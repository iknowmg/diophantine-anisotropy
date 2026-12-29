import Dioph42

open MvPolynomial NumberField
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem D2.or {R T : Kˣ → K → Prop} (hR : D2 R) (hT : D2 T) :
    D2 (fun z x => R z x ∨ T z x) := by
  obtain ⟨W,hw,f,hf⟩ := hR
  obtain ⟨V,hv,g,hg⟩ := hT
  let Z : MvPolynomial (Bool ⊕ W ⊕ V) K := X (.inl true)
  let A : MvPolynomial (Bool ⊕ W ⊕ V) K := X (.inl false)
  refine ⟨W ⊕ V,inferInstance,
    (plug f Z A fun w => .inr (.inl w)) * (plug g Z A fun v => .inr (.inr v)),?_⟩
  intro z x
  dsimp only
  rw [hf,hg]
  simp only [map_mul,mul_eq_zero,plug_eval,Z,A,aeval_X,Sum.elim_inl,Sum.elim_inr,
    ite_true,Bool.false_eq_true,ite_false]
  constructor
  · rintro (⟨u,hu⟩|⟨v,hv'⟩)
    · exact ⟨Sum.elim u 0,Or.inl hu⟩
    · exact ⟨Sum.elim 0 v,Or.inr hv'⟩
  · rintro ⟨w,hu|hv'⟩
    · exact Or.inl ⟨fun i => w (.inl i),hu⟩
    · exact Or.inr ⟨fun i => w (.inr i),hv'⟩

omit [NumberField K] in
theorem D2.translate {U : Kˣ → Prop} (h : D2 (fun z _ => U z)) (c : Kˣ) :
    D2 (fun z _ => U (z / c)) := by
  obtain ⟨W,hw,f,hf⟩ := h
  refine ⟨W,hw,plug f (X (.inl true) * C ((c : K)⁻¹)) (X (.inl false)) Sum.inr,?_⟩
  intro z x
  dsimp only
  dsimp only at hf
  rw [hf _ x]
  simp only [plug_eval,aeval_X,map_mul,aeval_C,Algebra.algebraMap_self_apply,
    Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,Units.val_mul,Units.val_inv_eq_inv_val,div_eq_mul_inv]

omit [NumberField K] in
theorem D2.union {U : Kˣ → Prop} (h : D2 (fun z _ => U z)) (F : Finset Kˣ) :
    D2 (fun z _ => ∃ c ∈ F, U (z / c)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Empty,inferInstance,1,?_⟩
    simp
  | @insert c F _ ih =>
    simp only [Finset.exists_mem_insert]
    exact (h.translate c).or ih
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
open Classical in
def factor (a z : Kˣ) (r : I K) : ℤ := if r ∈ OddSupport z then sign a r else 1

theorem symbol_prod (a z : Kˣ) (T : Finset (I K)) (h : OddSupport z ⊆ T) :
    symbol a z = ∏ r ∈ T, factor a z r := by
  classical
  unfold symbol
  rw [← Finset.prod_subset (s₁ := (finite_support z).toFinset) (s₂ := T)
    (f := factor a z) (fun r hr => h ((finite_support z).mem_toFinset.mp hr))
    (fun r _ hr => by simp [factor,mt (finite_support z).mem_toFinset.mpr hr])]
  exact Finset.prod_congr rfl fun r hr => by simp [factor,(finite_support z).mem_toFinset.mp hr]

theorem factor_mul (a z w : Kˣ) (r : I K) :
    factor a (z*w) r = factor a z r * factor a w r := by
  classical
  have hh : sign a r * sign a r = 1 := by unfold sign; split <;> norm_num
  by_cases hp : r.IsPrime ∧ r ≠ ⊥
  · simp only [factor,OddSupport,Set.mem_ofPred_eq,hp.1,show (r ≠ ⊥) ↔ True from iff_true_intro hp.2,true_and,map_mul,toAdd_mul]
    simp only [Int.odd_add, ← Int.not_odd_iff_even]
    by_cases hz : Odd ((places K r).v z).toAdd <;>
      by_cases hw : Odd ((places K r).v w).toAdd <;> simp only [hz,hw,not_true_eq_false,not_false_eq_true,iff_true,iff_false,ite_true,ite_false,hh,one_mul,mul_one]
  · have h : ∀ t : Kˣ, r ∉ OddSupport t := fun _ h => hp ⟨h.1,h.2.1⟩
    simp [factor,h]

theorem symbol_mul (a z w : Kˣ) : symbol a (z*w) = symbol a z * symbol a w := by
  classical
  let T := (((finite_support z).union (finite_support w)).union (finite_support (z*w))).toFinset
  rw [symbol_prod a (z*w) T (by intro r h; simp [T,h]),
    symbol_prod a z T (by intro r h; simp [T,h]),symbol_prod a w T (by intro r h; simp [T,h]),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ => factor_mul a z w r

def atUnits (S : Finset (I K)) : Subgroup Kˣ where
  carrier := {z | ∀ q ∈ S, (places K q).v z = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := fun {z w} hz hw q hq => by rw [map_mul,hz q hq,hw q hq,one_mul]
  inv_mem' := fun {z} hz q hq => by rw [map_inv,hz q hq,inv_one]

/-- It suffices to define a finite-index congruence subgroup of the S-units
on which the quadratic symbol is trivial. -/
theorem ray_from_congruence (S : Finset (I K)) (a : Kˣ)
    {G : Type} [Group G] [Finite G] (χ : atUnits S →* G)
    (trivial : ∀ u ∈ χ.ker, symbol a u.val = 1)
    (kernel : D2 (fun z _ => ∃ u ∈ χ.ker, u.val = z)) :
    D2 (fun z _ => rayTest S a z) := by
  classical
  let B := {g : G | ∃ u : atUnits S, χ u = g ∧ symbol a u.val = -1}
  choose f hf using fun g : B => g.property
  let C := (Set.finite_range (fun g : B => (f g).val)).toFinset
  have he : ∀ z, rayTest S a z ↔ ∃ c ∈ C, ∃ u ∈ χ.ker, u.val = z / c := by
    intro z
    constructor
    · rintro ⟨hs,hneg⟩
      let v : atUnits S := ⟨z,hs⟩
      let g : B := ⟨χ v,v,rfl,hneg⟩
      refine ⟨(f g).val,by simp [C],v / f g,?_,rfl⟩
      rw [MonoidHom.mem_ker,map_div,(hf g).1]; exact div_self' (χ v)
    · rintro ⟨c,hc,u,hu,heq⟩
      simp only [C,Set.Finite.mem_toFinset,Set.mem_range] at hc
      obtain ⟨g,rfl⟩ := hc
      rw [← (eq_div_iff_mul_eq'.mp heq)]
      exact ⟨(atUnits S).mul_mem u.property (f g).property,
        by rw [symbol_mul,trivial u hu,(hf g).2,one_mul]⟩
  simp_rw [he]
  exact kernel.union C
end EM18.Park
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem park_from_congruence {S : Finset (I K)} {a b : Kˣ}
    (ha : GoodOutside S a) (hb : GoodOutside S b)
    {G : Type} [Group G] [Finite G] (χ : atUnits S →* G)
    (trivial : ∀ u ∈ χ.ker, symbol a u.val = 1)
    (kernel : D2 (fun z _ => ∃ u ∈ χ.ker, u.val = z))
    (ra : D2 (InertRing S a)) (rb : D2 (InertRing S b)) :
    D2 (fun z _ => z ∈ Phi S a b) ∧ D2 (JacGraph S a b) :=
  park_reduction ha hb (ray_from_congruence S a χ trivial kernel) ra rb

#print axioms park_from_congruence
end EM18.Park
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem D2.allFinite {ι : Type} [Finite ι] (R : ι → Kˣ → K → Prop)
    (h : ∀ i, D2 (R i)) : D2 (fun z x => ∀ i, R i z x) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ F : Finset ι, D2 (fun z x => ∀ i ∈ F, R i z x) by
    simpa using this Finset.univ
  intro F
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Empty,inferInstance,0,?_⟩
    simp
  | @insert i F _ ih =>
    simp only [Finset.forall_mem_insert]
    exact (h i).and ih

omit [NumberField K] in
theorem D2.affine {U : K → Prop} (h : D2 (fun (_ : Kˣ) x => U x)) (c d : K) :
    D2 (fun (z : Kˣ) _ => U (((z : K) - c) / d)) := by
  obtain ⟨W,hw,f,hf⟩ := h
  refine ⟨W,hw,plug f (X (.inl true)) ((X (.inl true) - C c) * C d⁻¹) Sum.inr,?_⟩
  intro z x
  dsimp only at hf ⊢
  rw [hf z]
  simp only [plug_eval,aeval_X,map_mul,map_sub,aeval_C,Algebra.algebraMap_self_apply,
    Sum.elim_inl,Sum.elim_inr,ite_true,div_eq_mul_inv]

/-- Local integrality of (z-1)/d and positivity at selected real places. -/
theorem ray_kernel_local {S : Finset (I K)} {G : Type} [Group G]
    (χ : atUnits S →* G) {ι τ : Type} [Finite ι] [Finite τ]
    (O : ι → K → Prop) (d : ι → Kˣ) (positive : τ → K → Prop)
    (localRing : ∀ i, D2 (fun (_ : Kˣ) x => O i x))
    (realPlace : ∀ j, D2 (fun (_ : Kˣ) x => positive j x))
    (spec : ∀ z : Kˣ, (∃ u ∈ χ.ker, u.val = z) ↔
      (∀ i, O i (((z : K) - 1) / (d i : K))) ∧ (∀ j, positive j z)) :
    D2 (fun z _ => ∃ u ∈ χ.ker, u.val = z) := by
  simp_rw [spec]
  apply D2.and
  · exact D2.allFinite (fun i (z : Kˣ) _ => O i (((z : K) - 1) / (d i : K)))
      (fun i => (localRing i).affine 1 (d i))
  · exact D2.allFinite (fun j (z : Kˣ) _ => positive j z)
      (fun j => by simpa using (realPlace j).affine 0 1)

#print axioms ray_kernel_local
end EM18.Park
