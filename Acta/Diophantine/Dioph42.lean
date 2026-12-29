import Radical42
import Mathlib.Algebra.MvPolynomial.Monad
open NumberField MvPolynomial IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

/-- One polynomial, two free field coordinates (first restricted to nonzero),
and a fixed finite set of existential field coordinates. -/
def D2 (R : Kˣ → K → Prop) : Prop :=
  ∃ (W : Type) (_ : Finite W) (f : MvPolynomial (Bool ⊕ W) K),
    ∀ z x, R z x ↔ ∃ w : W → K, aeval (Sum.elim (fun i => if i then (z : K) else x) w) f = 0

def pairEq {V : Type} (d : K) (f g : MvPolynomial V K) := f^2 - C d*g^2

omit [NumberField K] in
theorem pair_zero {V : Type} {d : K} (hd : ¬IsSquare d) (v : V → K)
    (f g : MvPolynomial V K) :
    aeval v (pairEq d f g) = 0 ↔ aeval v f = 0 ∧ aeval v g = 0 := by
  simp only [pairEq, map_sub, map_pow, map_mul,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero]
  constructor
  · intro h
    by_cases hg : aeval v g = 0
    · simp [hg] at h
      exact ⟨h,hg⟩
    exact False.elim (hd ⟨aeval v f / aeval v g,by
      rw [← pow_two,div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero 2 hg)]⟩)
  · rintro ⟨h,k⟩; simp [h,k]

theorem nonsq (K : Type) [Field K] [NumberField K] : ∃ d : K, ¬IsSquare d := by
  obtain ⟨_,S,a,b,_,_,_,sep⟩ := setup K
  exact ⟨a,ns_at_odd _ S (sep a (by simp))⟩

def plug {W V : Type} (f : MvPolynomial (Bool ⊕ W) K)
    (z x : MvPolynomial V K) (i : W → V) :=
  bind₁ (Sum.elim (fun b => if b then z else x) (fun w => X (i w))) f

omit [NumberField K] in
theorem plug_eval {W V : Type} (f : MvPolynomial (Bool ⊕ W) K)
    (z x : MvPolynomial V K) (i : W → V) (v : V → K) :
    aeval v (plug f z x i) =
      aeval (Sum.elim (fun b => if b then aeval v z else aeval v x) (fun w => v (i w))) f := by
  rw [plug,aeval_bind₁]
  congr 2
  funext a
  rcases a with b|w
  · cases b <;> simp
  · simp

theorem radical_dioph {T : Kˣ → Set (Place K)}
    (ht : ∀ z, (T z).Finite) (ho : ∀ z, ∀ p ∈ T z, Odd (p.ord z).toAdd)
    (hr : D2 (fun z x => x ∈ semi (T z))) :
    D2 (fun z x => small (T z) x) := by
  classical
  obtain ⟨W,hw,f,hf⟩ := hr
  obtain ⟨d,hd⟩ := nonsq K
  let V := Fin 3 ⊕ W ⊕ W
  let Z : MvPolynomial (Bool ⊕ V) K := X (.inl true)
  let A : MvPolynomial (Bool ⊕ V) K := X (.inl false)
  let U : Fin 3 → MvPolynomial (Bool ⊕ V) K := fun j => X (.inr (.inl j))
  let B := Z * U 0 ^ 2
  let L : W → Bool ⊕ V := fun w => .inr (.inr (.inl w))
  let R : W → Bool ⊕ V := fun w => .inr (.inr (.inr w))
  refine ⟨V,inferInstance,pairEq d (pairEq d (U 0 * U 1 - 1) (A - B * U 2))
    (pairEq d (plug f Z B L) (plug f Z (U 2) R)),?_⟩
  intro z x
  dsimp only
  rw [radical_formula (ht z) z (ho z)]
  simp only [pair_zero hd,plug_eval,B,Z,A,U,L,R,map_sub,map_mul,map_one,map_pow,aeval_X,
    Sum.elim_inl,Sum.elim_inr, ite_true,Bool.false_eq_true,ite_false,sub_eq_zero]
  constructor
  · rintro ⟨t,h1,y,h2,h3⟩
    obtain ⟨l,hl⟩ := (hf z _).mp h1
    obtain ⟨r,hr'⟩ := (hf z _).mp h2
    exact ⟨Sum.elim ![(t : K),(t : K)⁻¹,y] (Sum.elim l r),
      ⟨mul_inv_cancel₀ t.ne_zero,h3⟩,hl,hr'⟩
  · rintro ⟨w,⟨h1,h2⟩,hl,hr'⟩
    have hn : w (.inl 0) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    exact ⟨Units.mk0 _ hn,(hf z _).mpr ⟨_,hl⟩,w (.inl 2),(hf z _).mpr ⟨_,hr'⟩,h2⟩
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
theorem D2.and {R T : Kˣ → K → Prop} (hR : D2 R) (hT : D2 T) :
    D2 (fun z x => R z x ∧ T z x) := by
  obtain ⟨W,hw,f,hf⟩ := hR
  obtain ⟨V,hv,g,hg⟩ := hT
  obtain ⟨d,hd⟩ := nonsq K
  let Z : MvPolynomial (Bool ⊕ W ⊕ V) K := X (.inl true)
  let A : MvPolynomial (Bool ⊕ W ⊕ V) K := X (.inl false)
  refine ⟨W ⊕ V,inferInstance,pairEq d
    (plug f Z A fun w => .inr (.inl w)) (plug g Z A fun v => .inr (.inr v)),?_⟩
  intro z x
  dsimp only
  rw [hf,hg]
  simp only [pair_zero hd,plug_eval,Z,A,aeval_X,Sum.elim_inl,Sum.elim_inr,
    ite_true,Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv'⟩⟩
    exact ⟨Sum.elim u v,hu,hv'⟩
  · rintro ⟨w,hu,hv'⟩
    exact ⟨⟨fun i => w (.inl i),hu⟩,⟨fun i => w (.inr i),hv'⟩⟩

theorem D2.at_one {R : Kˣ → K → Prop} (hr : D2 R) : D2 (fun z _ => R z 1) := by
  obtain ⟨W,hw,f,hf⟩ := hr
  refine ⟨W,hw,plug f (X (.inl true)) 1 Sum.inr,?_⟩
  intro z x
  dsimp only
  rw [hf]
  simp only [plug_eval,aeval_X,map_one,Sum.elim_inl,Sum.elim_inr,ite_true]

def locus (H : I K → Prop) (z : Kˣ) : Set (Place K) :=
  {p | p.asIdeal ∈ OddSupport z ∧ H p.asIdeal}

theorem small_dioph (H : I K → Prop)
    (h : D2 (fun z x => x ∈ semi (locus H z))) :
    D2 (fun z x => small (locus H z) x) := by
  apply radical_dioph _ _ h
  · intro z
    exact ((finite_support z).preimage HeightOneSpectrum.asIdeal_injective.injOn).subset
      (fun p hp => hp.1)
  · intro z p hp
    have hh := hp.1.2.2
    rw [places_eq] at hh
    exact hh

def forbidden (a b : Kˣ) (r : I K) :=
  ¬ ((places K r).v a = 1 ∧ SplitAt r b)

def rayTest (S : Finset (I K)) (a z : Kˣ) :=
  (∀ r ∈ S, (places K r).v z = 1) ∧ symbol a z = -1

theorem phi_iff (S : Finset (I K)) (a b z : Kˣ) :
    z ∈ Phi S a b ↔ rayTest S a z ∧ small (locus (forbidden a b) z) 1 := by
  constructor
  · rintro ⟨hs,hb,ha⟩
    exact ⟨⟨hs,ha⟩,fun p hp => False.elim (hp.2 (hb p.asIdeal hp.1))⟩
  · rintro ⟨⟨hs,ha⟩,h⟩
    refine ⟨hs,?_,ha⟩
    intro r hr
    by_contra he
    have hh := h ⟨r,hr.1,hr.2.1⟩ ⟨hr,he⟩
    simp at hh
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
theorem phi_dioph (S : Finset (I K)) (a b : Kˣ)
    (ray : D2 (fun z _ => rayTest S a z))
    (localRing : D2 (fun z x => x ∈ semi (locus (forbidden a b) z))) :
    D2 (fun z _ => z ∈ Phi S a b) := by
  simp_rw [phi_iff]
  exact ray.and (small_dioph _ localRing).at_one

def JacGraph (S : Finset (I K)) (a b z : Kˣ) (x : K) :=
  z ∈ Phi S a b ∧ ∃ y : semi (primes (P S a b z)),
    y ∈ Ring.jacobson (semi (primes (P S a b z))) ∧ (y : K) = x

theorem jac_graph_iff (S : Finset (I K)) (a b z : Kˣ) (x : K) :
    JacGraph S a b z x ↔ z ∈ Phi S a b ∧ small (locus (· ∈ Target (places K) S a b) z) x := by
  refine and_congr_right fun hz => ?_
  have h := (supported S a b z hz).1
  have ht : ∀ q ∈ P S a b z, q.IsPrime ∧ q ≠ ⊥ := fun _ hq => ⟨hq.1.1,hq.1.2.1⟩
  exact (intersection_jac _ ht h x).symm.trans (intersection_iff _ ht x)

theorem jac_dioph (S : Finset (I K)) (a b : Kˣ)
    (ray : D2 (fun z _ => rayTest S a z))
    (forbidRing : D2 (fun z x => x ∈ semi (locus (forbidden a b) z)))
    (targetRing : D2 (fun z x => x ∈ semi (primes (P S a b z)))) :
    D2 (JacGraph S a b) := by
  have he : JacGraph S a b = (fun z x => z ∈ Phi S a b ∧
      small (locus (· ∈ Target (places K) S a b) z) x) :=
    funext fun z => funext fun x => propext (jac_graph_iff S a b z x)
  rw [he]
  exact (phi_dioph S a b ray forbidRing).and (small_dioph _ targetRing)
#print axioms intersection_jac
#print axioms radical_formula
#print axioms phi_dioph
#print axioms jac_dioph
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
def inert (S : Finset (I K)) (c : Kˣ) (r : I K) :=
  r ∉ S ∧ ¬ IsSquare ((places K r).ac c : (places K r).F)

def InertRing (S : Finset (I K)) (c : Kˣ) (z : Kˣ) (x : K) :=
  x ∈ semi (locus (inert S c) z)

theorem odd_away {S : Finset (I K)} {a z : Kˣ} (hr : rayTest S a z)
    {r : I K} (ho : r ∈ OddSupport z) : r ∉ S := by
  intro hs
  have hh := ho.2.2
  rw [hr.1 r hs,toAdd_one] at hh
  exact (by simp : ¬ Odd (0 : ℤ)) hh

theorem phi_inert {S : Finset (I K)} {a b : Kˣ}
    (ha : GoodOutside S a) (hb : GoodOutside S b) (z : Kˣ) :
    z ∈ Phi S a b ↔ rayTest S a z ∧ small (locus (inert S b) z) 1 := by
  rw [phi_iff]
  apply and_congr_right
  intro hr
  have he : locus (forbidden a b) z = locus (inert S b) z := by
    ext p
    change (_ ∧ forbidden a b p.asIdeal) ↔ (_ ∧ inert S b p.asIdeal)
    apply and_congr_right
    intro ho
    have hu := odd_away hr ho
    simp [forbidden,SplitAt,inert,hu,(ha _ p.isPrime p.ne_bot hu).1,
      (hb _ p.isPrime p.ne_bot hu).1]
  rw [he]

theorem jac_inert {S : Finset (I K)} {a b : Kˣ}
    (z : Kˣ) (x : K) :
    JacGraph S a b z x ↔ z ∈ Phi S a b ∧ small (locus (inert S a) z) x := by
  rw [jac_graph_iff]
  apply and_congr_right
  intro hz
  have he : locus (· ∈ Target (places K) S a b) z = locus (inert S a) z := by
    ext p
    change (_ ∧ p.asIdeal ∈ Target (places K) S a b) ↔ (_ ∧ inert S a p.asIdeal)
    apply and_congr_right
    intro ho
    obtain ⟨h1,h2,h3⟩ := hz.2.1 _ ho
    exact ⟨fun h => ⟨h.1,h.2.2.2.1.2⟩,
      fun h => ⟨h.1,p.isPrime,p.ne_bot,⟨h1,h.2⟩,h2,h3⟩⟩
  rw [he]

theorem park_reduction {S : Finset (I K)} {a b : Kˣ}
    (ha : GoodOutside S a) (hb : GoodOutside S b)
    (ray : D2 (fun z _ => rayTest S a z))
    (ra : D2 (InertRing S a)) (rb : D2 (InertRing S b)) :
    D2 (fun z _ => z ∈ Phi S a b) ∧ D2 (JacGraph S a b) := by
  have hp : D2 (fun z _ => z ∈ Phi S a b) := by
    simp_rw [phi_inert ha hb]
    exact ray.and (small_dioph (inert S b) rb).at_one
  refine ⟨hp,?_⟩
  rw [show JacGraph S a b = (fun z x => z ∈ Phi S a b ∧ small (locus (inert S a) z) x)
    from funext fun z => funext fun x => propext (jac_inert z x)]
  exact hp.and (small_dioph (inert S a) ra)

#print axioms park_reduction
end EM18.Park
