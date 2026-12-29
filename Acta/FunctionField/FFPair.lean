import FFNorm
open AlgebraicCurve FunctionField FunctionField.IdeleGroup
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L]
    [IsGalois K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]
variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

abbrev NQ (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors k L] :=
  IdeleClassGroup k K ⧸ (IdeleClassGroup.norm (k := k) (K := K) (L := L)).range

variable (L) in
def nc : IdeleGroup k K →* NQ k K L :=
  (QuotientGroup.mk' (IdeleClassGroup.norm (k := k) (K := K) (L := L)).range).comp
    IdeleClassGroup.mk

theorem principal_of_trivial {a : IdeleGroup k K} (ha : nc L a = 1) :
    ∃ b : Kˣ, a / principalIdele k K b ∈ (FunctionField.IdeleGroup.norm (k := k) (K := K) (L := L)).range := by
  have hm : IdeleClassGroup.mk a ∈
      (IdeleClassGroup.norm (k := k) (K := K) (L := L)).range :=
    (QuotientGroup.eq_one_iff _).mp ha
  obtain ⟨z,hz⟩ := hm
  obtain ⟨w,rfl⟩ := IdeleClassGroup.mk_surjective (k := k) (K := L) z
  let t := FunctionField.IdeleGroup.norm (K := K) w
  change IdeleClassGroup.mk t = _ at hz
  have he : a / t ∈ principalSubgroup k K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change IdeleClassGroup.mk (a/t) = 1
    rw [map_div,hz,div_self']
  obtain ⟨b,hb⟩ := he
  exact ⟨b,w,by change t = _; rw [hb,div_div_cancel]⟩

theorem principal_pattern {c : K} (h2 : (2 : K) ≠ 0)
    (hu : ∀ p : Place k K, p.adicValuation c = 1)
    (u : L) (he : u*u = algebraMap K L c)
    {a : IdeleGroup k K} (ha : nc L a = 1) (f : Place k K → Kˣ)
    (hf : ∀ p, component p a = component p (principalIdele k K (f p))) :
    ∃ b : Kˣ, ∀ p : Place k K, ¬IsSquare (j p c) → Even (p.ord (f p) - p.ord b) := by
  obtain ⟨b,w,hw⟩ := principal_of_trivial ha
  refine ⟨b,fun p hn => ?_⟩
  obtain ⟨v,rfl⟩ := Place.exists_restrict_eq (M := L) p
  let q := v.restrict K
  obtain ⟨y,hy⟩ := norm_component_mem_localNorm_range (K := K) v w
  rw [hw] at hy
  change _ = component q (a / principalIdele k K b) at hy
  rw [map_div,hf,← map_div,← map_div] at hy
  have h := (local_iff v hn u he ((f q / b : Kˣ) : K)).mp ⟨y,congrArg Units.val hy⟩
  have hh := even_of_norm q h2 (hu q) hn (f q / b).ne_zero h
  rw [Units.val_div_eq_div_val,div_eq_mul_inv,q.ord_mul (f q).ne_zero (inv_ne_zero b.ne_zero),
    q.ord_inv,← sub_eq_add_neg] at hh
  exact hh
#print axioms principal_pattern

open scoped Classical
def point (p : Place k K) (z : Kˣ) : IdeleGroup k K :=
  placeIdele p (component p (principalIdele k K z))

def atP (p : Place k K) (z : Kˣ) (q : Place k K) := if q = p then z else (1 : Kˣ)

theorem point_eq (p : Place k K) (z : Kˣ) (q : Place k K) :
    component q (point p z) = component q (principalIdele k K (atP p z q)) := by
  by_cases h : q = p
  · subst q; simp only [point,component_placeIdele_same,atP,ite_eq_left]
  · simp only [point,component_placeIdele_of_ne _ _ _ h,atP,ite_eq_right h,map_one]

omit [HasPrincipalDivisors k K] in
theorem Data.val_one (A : Data k K) (p : Place k K) : p.adicValuation (A.c : K) = 1 := by
  let C := algebraicClosure k K
  let q := p.extendConstants C
  have hn : algebraMap C K A.c ≠ 0 := by
    change (A.c : K) ≠ 0
    exact fun h => A.nonsq (h ▸ IsSquare.zero)
  change q.adicValuation (algebraMap C K A.c) = 1
  rw [q.adicValuation_eq_exp_neg_ord hn,q.ord_algebraMap,neg_zero,WithZero.exp_zero]

theorem point_nontrivial (A : Data k K) (h2 : (2 : K) ≠ 0)
    (u : L) (he : u*u = algebraMap K L (A.c : K))
    (p : Place k K) (hp : ¬IsSquare (j p (A.c : K))) (z : Kˣ) (hz : p.ord z = 1) :
    nc L (point p z) ≠ 1 := by
  intro h
  obtain ⟨b,hb⟩ := principal_pattern h2 A.val_one u he h _ (point_eq p z)
  have he' := hb p hp
  simp only [atP,ite_eq_left,hz] at he'
  have ho : Odd (p.ord b) := by
    obtain ⟨n,hn⟩ := he'
    exact ⟨-n,by omega⟩
  obtain ⟨q,hq,hc,hodd⟩ := companion p h2 A.hc hp b.ne_zero ho
  have hq' := hb q hc
  simp only [atP,ite_eq_right hq,Units.val_one,q.ord_one] at hq'
  obtain ⟨n,hn⟩ := hodd
  obtain ⟨m,hm⟩ := hq'
  omega

def Pattern (A : Data k K) (p : Place k K) (b : Kˣ) : Prop :=
  Odd (A.s.ord b) ∧ Odd (p.ord b) ∧
  ∀ q : Place k K, q ≠ A.s → q ≠ p → ¬IsSquare (j q (A.c : K)) → Even (q.ord b)

theorem pair_of_index (A : Data k K) (h2 : (2 : K) ≠ 0)
    (u : L) (he : u*u = algebraMap K L (A.c : K)) (hi : Nat.card (NQ k K L) = 2)
    (p : Place k K) (hp : ¬IsSquare (j p (A.c : K))) (hne : p ≠ A.s) :
    ∃ b : Kˣ, Pattern A p b := by
  obtain ⟨x,hx⟩ := p.exists_ord_eq_one
  let z := Units.mk0 x (by intro e; rw [e,p.ord_zero] at hx; omega)
  let m := Units.mk0 A.m A.hm
  have h : nc L (point p z / point A.s m) = 1 := by
    rw [map_div,div_eq_one]
    exact ((Nat.card_eq_two_iff' 1).mp hi).unique
      (point_nontrivial A h2 u he p hp z hx)
      (point_nontrivial A h2 u he A.s A.hs m A.ho)
  obtain ⟨b,hb⟩ := principal_pattern h2 A.val_one u he h
    (fun q => atP p z q / atP A.s m q) (by
      intro q
      rw [map_div,point_eq,point_eq,map_div,map_div])
  refine ⟨b,?_,?_,?_⟩
  · have h' := hb A.s A.hs
    simp only [atP,ite_eq_right (Ne.symm hne),ite_eq_left,one_div,Units.val_inv_eq_inv_val,
      A.s.ord_inv,show A.s.ord m = 1 from A.ho] at h'
    obtain ⟨n,hn⟩ := h'
    exact ⟨-n-1,by omega⟩
  · have h' := hb p hp
    simp only [atP,ite_eq_left,ite_eq_right hne,div_one,show p.ord z = 1 from hx] at h'
    obtain ⟨n,hn⟩ := h'
    exact ⟨-n,by omega⟩
  · intro q hq hq' hc
    have h' := hb q hc
    simpa [atP,hq,hq',q.ord_one] using h'
#print axioms pair_of_index

end Acta.FF
