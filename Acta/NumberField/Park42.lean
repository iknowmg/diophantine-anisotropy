import Local42
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization

open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
abbrev I (K : Type) [Field K] [NumberField K] := Ideal (𝓞 K)
def unitOf (z : 𝓞 K) (h : z ≠ 0) : Kˣ :=
  Units.mk0 _ (mt RingOfIntegers.coe_eq_zero_iff.mp h)

theorem val_one (p : Place K) {z : 𝓞 K} (hn : z ≠ 0)
    (hv : p.intValuation z = WithZero.exp (-1 : ℤ)) :
    ((places K p.asIdeal).v (unitOf z hn)).toAdd = 1 := by
  rw [places_eq]
  change (p.ord (unitOf z hn)).toAdd = 1
  suffices p.ord (unitOf z hn) = Multiplicative.ofAdd 1 by rw [this]; rfl
  change (WithZero.unzero ((map_ne_zero (p.valuation K)).mpr (unitOf z hn).ne_zero))⁻¹ = _
  rw [inv_eq_iff_eq_inv]
  apply WithZero.coe_injective
  rw [WithZero.coe_unzero]
  exact (p.valuation_of_algebraMap (K := K) z).trans hv

theorem make_coeff (M : I K) (hm : M ≠ ⊥) :
    ∃ (z : 𝓞 K) (p : Place K), z ≠ 0 ∧ z - 1 ∈ M ∧
      p.intValuation z = WithZero.exp (-1 : ℤ) := by
  classical
  obtain ⟨d,hd,hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨p,hp⟩ := fresh (finite_divisors d hd0).toFinset
  have hn : ¬ M ≤ p.asIdeal := fun h =>
    hp ((finite_divisors d hd0).mem_toFinset.mpr ⟨p.isPrime,p.ne_bot,h hd⟩)
  have hc : IsCoprime p.asIdeal M := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra ht
    exact hn ((le_sup_right : M ≤ p.asIdeal ⊔ M).trans_eq
      (p.isMaximal.eq_of_le ht le_sup_left).symm)
  obtain ⟨u,hu,v,hv,he⟩ := Ideal.isCoprime_iff_exists.mp (hc.pow_left (m := 2))
  obtain ⟨t,ht⟩ := p.intValuation_exists_uniformizer
  let z := t + u*(1-t)
  have hz : p.intValuation z = WithZero.exp (-1 : ℤ) := by
    refine (p.intValuation.map_eq_of_sub_lt (x := t) (y := z) ?_).trans ht
    rw [ht]
    apply lt_of_le_of_lt ((p.intValuation_le_pow_iff_mem _ 2).mpr ?_)
    · rw [WithZero.exp_lt_exp]; norm_num
    · rw [show z - t = u*(1-t) by unfold z; ring]
      exact Ideal.mul_mem_right _ _ hu
  refine ⟨z,p,?_,?_,hz⟩
  · intro h
    rw [h,map_zero] at hz
    exact WithZero.coe_ne_zero hz.symm
  · rw [show z - 1 = v*(t-1) by unfold z; linear_combination (1-t)*he]
    exact Ideal.mul_mem_right _ _ hv

theorem val_product (p : Place K) (J : I K) (hj : ¬ J ≤ p.asIdeal)
    {z : 𝓞 K} (he : J * p.asIdeal = Ideal.span {z}) :
    p.intValuation z = WithZero.exp (-1 : ℤ) := by
  have hm : z ∈ p.asIdeal := by
    rw [← Ideal.span_singleton_le_iff_mem, ← he]
    exact Ideal.mul_le_right
  have hn : z ∉ p.asIdeal ^ 2 := by
    intro h
    rw [← Ideal.span_singleton_le_iff_mem, ← he,pow_two,← Ideal.dvd_iff_le] at h
    exact hj (Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_right (show p.asIdeal ≠ 0 from p.ne_bot)).mp h))
  have hl := (p.intValuation_le_pow_iff_mem z 1).mpr (by simpa using hm)
  have hh := lt_of_not_ge (mt (p.intValuation_le_pow_iff_mem z 2).mp hn)
  have hv : p.intValuation z ≠ 0 := ne_of_gt (lt_of_le_of_lt (by exact zero_le) hh)
  rw [← WithZero.coe_unzero hv] at hl hh ⊢
  generalize WithZero.unzero hv = w at *
  change WithZero.exp (-↑(2 : ℕ) : ℤ) < WithZero.exp w.toAdd at hh
  change WithZero.exp w.toAdd ≤ WithZero.exp (-↑(1 : ℕ) : ℤ) at hl
  rw [WithZero.exp_lt_exp] at hh
  rw [WithZero.exp_le_exp] at hl
  have hw : w.toAdd = -1 := by omega
  exact congrArg WithZero.exp hw
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
def SplitAt (r : I K) (z : Kˣ) :=
  (places K r).v z = 1 ∧ IsSquare ((places K r).ac z : (places K r).F)

theorem split_of_one {r : I K} (hr : r.IsPrime) (hn : r ≠ ⊥)
    {z : 𝓞 K} (h : z ≠ 0) (h1 : z-1 ∈ r) :
    z ∉ r ∧ SplitAt r (unitOf z h) := by
  have he : Ideal.Quotient.mk r z = 1 := by
    simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr h1
  have : r.IsPrime := hr
  have hz : z ∉ r := fun hm => one_ne_zero (he.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
  obtain ⟨i,hi⟩ := model K r hr hn
  obtain ⟨hv,ha⟩ := hi (unitOf z h) z rfl hz
  exact ⟨hz,hv,1,i.injective (by rw [← ha,he,one_mul,map_one])⟩

def Aux (M : I K) (S : Finset (I K)) (a b : Kˣ) :=
  ∀ r : I K, r.IsPrime → r ≠ ⊥ → M ≤ r →
    r ∉ S ∧ SplitAt r a ∧ SplitAt r b

def Reps (M : I K) :=
  ∀ c : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = c ∧ M ≤ J.val

theorem representatives (K : Type) [Field K] [NumberField K] :
    ∃ M : I K, M ≠ ⊥ ∧ Reps M ∧ IsCoprime M (Ideal.span {(2 : 𝓞 K)}) := by
  classical
  have hn : Ideal.span {(2 : 𝓞 K)} ≠ ⊥ := by simp
  choose J hj hc using fun c : ClassGroup (𝓞 K) => ClassGroup.exists_mk0_eq_and_isCoprime c hn
  refine ⟨∏ c, (J c).val, Finset.prod_ne_zero_iff.mpr (fun c _ => nonZeroDivisors.ne_zero (J c).2),?_,?_⟩
  · intro c
    exact ⟨J c,hj c,Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))⟩
  · exact IsCoprime.prod_left fun i _ => hc i

def GoodOutside (S : Finset (I K)) (c : Kˣ) :=
  ∀ r : I K, r.IsPrime → r ≠ ⊥ → r ∉ S →
    (places K r).v c = 1 ∧ (2 : 𝓞 K) ∉ r

theorem setup_good (K : Type) [Field K] [NumberField K] :
    ∃ (M : I K) (S : Finset (I K)) (a b : Kˣ), Reps M ∧ Aux M S a b ∧
      (∀ r ∈ S, r.IsPrime ∧ r ≠ ⊥) ∧
      GoodOutside S a ∧ GoodOutside S b ∧
      (∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt (places K) S y) := by
  classical
  obtain ⟨M,hm,hrep,h2⟩ := representatives K
  obtain ⟨B,p,hB,hB1,hp⟩ := make_coeff M hm
  obtain ⟨A,q,hA,hA1,hq⟩ := make_coeff (M * Ideal.span {B})
    (mul_ne_zero hm (by simpa using hB))
  let S := (finite_divisors (2*A*B) (mul_ne_zero (mul_ne_zero (by norm_num) hA) hB)).toFinset
  have mem : ∀ r, r ∈ S ↔ r.IsPrime ∧ r ≠ ⊥ ∧ 2*A*B ∈ r := by
    intro r; simp [S]
  have hpm : B ∈ p.asIdeal := (p.intValuation_lt_one_iff_mem _).mp (by
    rw [hp]; exact WithZero.exp_lt_exp.mpr (show (-1 : ℤ) < 0 by decide))
  have hqm : A ∈ q.asIdeal := (q.intValuation_lt_one_iff_mem _).mp (by
    rw [hq]; exact WithZero.exp_lt_exp.mpr (show (-1 : ℤ) < 0 by decide))
  have hbq : B ∉ q.asIdeal := by
    intro h
    exact (split_of_one q.isPrime q.ne_bot hA
      ((Ideal.mul_le_right.trans ((Ideal.span_singleton_le_iff_mem _).mpr h)) hA1)).1 hqm
  refine ⟨M,S,unitOf A hA,unitOf B hB,hrep,?_,fun r hr =>
    ⟨((mem r).mp hr).1,((mem r).mp hr).2.1⟩,?_,?_,?_⟩
  · intro r hr hn hmr
    obtain ⟨ha,sa⟩ := split_of_one hr hn hA (hmr (Ideal.mul_le_left hA1))
    obtain ⟨hb,sb⟩ := split_of_one hr hn hB (hmr hB1)
    refine ⟨?_,sa,sb⟩
    intro hin
    have hh := ((mem r).mp hin).2.2
    have ht := (hr.mem_or_mem ((hr.mem_or_mem hh).resolve_right hb)).resolve_right ha
    exact hr.ne_top (top_unique ((Ideal.isCoprime_iff_sup_eq.mp h2).symm.le.trans
      (sup_le hmr ((Ideal.span_singleton_le_iff_mem _).mpr ht))))
  · intro r hr hn h
    obtain ⟨_,hi⟩ := model K r hr hn
    have h' : 2*A ∉ r := fun ha => h ((mem r).mpr ⟨hr,hn,Ideal.mul_mem_right _ _ ha⟩)
    exact ⟨(hi _ A rfl (fun ha => h' (Ideal.mul_mem_left _ _ ha))).1,
      fun ht => h' (Ideal.mul_mem_right _ _ ht)⟩
  · intro r hr hn h
    obtain ⟨_,hi⟩ := model K r hr hn
    have h' : 2*A*B ∉ r := fun ha => h ((mem r).mpr ⟨hr,hn,ha⟩)
    exact ⟨(hi _ B rfl (fun hb => h' (Ideal.mul_mem_left _ _ hb))).1,
      fun ht => h' (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ht))⟩
  · obtain ⟨i,hi⟩ := model K q.asIdeal q.isPrime q.ne_bot
    refine separated_of_two_places _ ((mem q.asIdeal).mpr ⟨q.isPrime,q.ne_bot,?_⟩)
      ((mem p.asIdeal).mpr ⟨p.isPrime,p.ne_bot,?_⟩) ?_ ?_ (hi _ B rfl hbq).1
    all_goals first | exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hqm)
                    | exact Ideal.mul_mem_left _ _ hpm
                    | rw [val_one q hA hq]; exact ⟨0,by decide⟩
                    | rw [val_one p hB hp]; exact ⟨0,by decide⟩

theorem setup (K : Type) [Field K] [NumberField K] :
    ∃ (M : I K) (S : Finset (I K)) (a b : Kˣ), Reps M ∧ Aux M S a b ∧
      (∀ r ∈ S, r.IsPrime ∧ r ≠ ⊥) ∧
      (∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt (places K) S y) := by
  obtain ⟨M,S,a,b,rep,aux,bad,_,_,sep⟩ := setup_good K
  exact ⟨M,S,a,b,rep,aux,bad,sep⟩

def OddSupport (z : Kˣ) : Set (I K) :=
  {r | r.IsPrime ∧ r ≠ ⊥ ∧ Odd ((places K r).v z).toAdd}

theorem finite_support (z : Kˣ) : (OddSupport z).Finite := by
  obtain ⟨T,hT⟩ := reduction_data (model K) z
  apply T.finite_toSet.subset
  rintro r ⟨hp,hn,ho⟩
  by_contra ht
  rw [(hT r ht hp hn).1,toAdd_one] at ho
  exact (by simp : ¬ Odd (0 : ℤ)) ho

def P (S : Finset (I K)) (a b z : Kˣ) :=
  OddSupport z ∩ Target (places K) S a b

open Classical in
def sign (a : Kˣ) (r : I K) : ℤ :=
  if IsSquare ((places K r).ac a : (places K r).F) then 1 else -1

def symbol (a z : Kˣ) : ℤ :=
  ∏ r ∈ (finite_support z).toFinset, sign a r

/-- The (-,+) residue-symbol version of Park's parameter conditions.
All odd factors have second sign +, and the product of first signs is -. -/
def Phi (S : Finset (I K)) (a b : Kˣ) : Set Kˣ :=
  {z | (∀ r ∈ S, (places K r).v z = 1) ∧
    (∀ r ∈ OddSupport z, (places K r).v a = 1 ∧ SplitAt r b) ∧ symbol a z = -1}

theorem supported (S : Finset (I K)) (a b : Kˣ) :
    ∀ z ∈ Phi S a b, (P S a b z).Nonempty ∧ P S a b z ⊆ Target (places K) S a b := by
  rintro z ⟨hs,hb,hm⟩
  refine ⟨?_,fun _ h => h.2⟩
  by_contra h
  have he : symbol a z = 1 := by
    apply Finset.prod_eq_one
    intro r hr
    have hu := (finite_support z).mem_toFinset.mp hr
    have ha := hb r hu
    unfold sign
    split
    · rfl
    next hn =>
      exfalso
      refine h ⟨r,hu,?_,hu.1,hu.2.1,⟨ha.1,hn⟩,ha.2⟩
      intro hin
      have ho := hu.2.2
      rw [hs r hin,toAdd_one] at ho
      exact (by simp : ¬ Odd (0 : ℤ)) ho
  omega

theorem encode {M : I K} {S : Finset (I K)} {a b : Kˣ}
    (reps : Reps M) (aux : Aux M S a b) (bad : ∀ r ∈ S, r.IsPrime ∧ r ≠ ⊥) :
    ∀ q ∈ Target (places K) S a b, ∃ z ∈ Phi S a b, P S a b z = {q} := by
  classical
  intro q hq
  obtain ⟨hs,hp,hn,ha,hb⟩ := hq
  let Q : (Ideal (𝓞 K))⁰ := ⟨q,mem_nonZeroDivisors_of_ne_zero hn⟩
  obtain ⟨J,hJ,hM⟩ := reps (ClassGroup.mk0 Q)⁻¹
  obtain ⟨z,hz,he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hJ
  change J.val * q = Ideal.span {z} at he
  let u := unitOf z hz
  have hnot : ¬ J.val ≤ q := fun h =>
    ha.2 (aux q hp hn (hM.trans h)).2.1.2
  let p : Place K := ⟨q,hp,hn⟩
  have hv : ((places K q).v u).toAdd = 1 := val_one p hz (val_product p J.val hnot he)
  have hodd : q ∈ OddSupport u := ⟨hp,hn,by rw [hv]; exact ⟨0,by decide⟩⟩
  have other : ∀ r : I K, r.IsPrime → r ≠ ⊥ → r ≠ q → z ∈ r →
      r ∉ S ∧ SplitAt r a ∧ SplitAt r b := by
    intro r hr hr0 hne hzr
    have hle : J.val * q ≤ r := he.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr hzr)
    exact aux r hr hr0 (hM.trans ((hr.mul_le.mp hle).resolve_right
      (fun h => hne (p.isMaximal.eq_of_le hr.ne_top h).symm)))
  have unit : ∀ r : I K, r.IsPrime → r ≠ ⊥ → z ∉ r → (places K r).v u = 1 := by
    intro r hr hr0 hzr
    obtain ⟨_,hi⟩ := model K r hr hr0
    exact (hi u z rfl hzr).1
  have rest : ∀ r ∈ OddSupport u, r ≠ q → r ∉ S ∧ SplitAt r a ∧ SplitAt r b := by
    rintro r ⟨hr,hr0,ho⟩ hne
    apply other r hr hr0 hne
    by_contra hzr
    rw [unit r hr hr0 hzr,toAdd_one] at ho
    exact (by simp : ¬ Odd (0 : ℤ)) ho
  refine ⟨u,⟨?_,?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨hrp,hrn⟩ := bad r hr
    exact unit r hrp hrn fun h => (other r hrp hrn (by rintro rfl; contradiction) h).1 hr
  · intro r hr
    by_cases h : r = q
    · subst r; exact ⟨ha.1,hb⟩
    exact ⟨(rest r hr h).2.1.1,(rest r hr h).2.2⟩
  · unfold symbol
    rw [Finset.prod_eq_single_of_mem q ((finite_support u).mem_toFinset.mpr hodd)]
    · simp [sign,ha.2]
    · intro r hr hne
      simp [sign,(rest r ((finite_support u).mem_toFinset.mp hr) hne).2.1.2]
  · ext r
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr,ht⟩
      exact by_contra fun hne => ht.2.2.2.1.2 (rest r hr hne).2.1.2
    · rintro rfl
      exact ⟨hodd,hs,hp,hn,ha,hb⟩
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

/-- Park 3.22(b), nonemptiness only, and the singleton strengthening of (c)
for the residue-symbol family in the (-1,+1) case. -/
theorem parameter_family (K : Type) [Field K] [NumberField K] :
    ∃ (S : Finset (I K)) (a b : Kˣ),
      (∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt (places K) S y) ∧
      (∀ z ∈ Phi S a b, (P S a b z).Nonempty ∧ P S a b z ⊆ Target (places K) S a b) ∧
      ∀ q ∈ Target (places K) S a b, ∃ z ∈ Phi S a b, P S a b z = {q} := by
  obtain ⟨M,S,a,b,rep,aux,bad,sep⟩ := setup K
  exact ⟨S,a,b,sep,supported S a b,encode rep aux bad⟩

/-- Arithmetic equivalence only. No Diophantine definability assertion. -/
theorem lemma42 (K : Type) [Field K] [NumberField K] :
    ∃ (S : Finset (I K)) (a b : Kˣ), ∀ x : Kˣ,
      (¬ ∃ y : K, y ^ 2 = (x : K)) ↔ Negative x ∨ OddAt (places K) S x ∨
      ∃ z ∈ Phi S a b, ∃ s : Kˣ, ∃ j : K, InIntersection (places K) (P S a b z) j ∧
        (x : K) = (a : K) * (s : K) ^ 2 * (1 + j) := by
  obtain ⟨S,a,b,sep,supp,enc⟩ := parameter_family K
  exact ⟨S,a,b,lemma42_without_kummer (places K) S a b (Phi S a b) (P S a b)
    (model K) sep supp enc⟩

#print axioms supported
#print axioms encode
#print axioms parameter_family
#print axioms lemma42
end EM18.Park
