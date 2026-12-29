import FunctionHigh
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Constants
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve
import Nyll.AlgebraicCurves.Places.Completion
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
theorem two_up (h2 : (2 : k) ≠ 0) : (2 : K) ≠ 0 := by
  simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr h2

theorem constant_nonsquare (h2 : (2 : k) ≠ 0) :
    ∃ c : Kˣ, ¬IsSquare (c : K) ∧ ∀ p : Place k K, p.ord c = 0 := by
  let C := algebraicClosure k K
  let : Algebra.EssFiniteType k K := FunctionField.essFiniteType k K
  let : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  obtain ⟨x,hx⟩ := discr_nonsquare (two_up (K := C) h2) (d := 1) one_ne_zero
  let z := x^2-1
  have h0 : z ≠ 0 := fun h => hx (by change IsSquare z; rw [h]; exact IsSquare.zero)
  let u := Units.mk0 z h0
  let c := Units.map (algebraMap C K).toMonoidHom u
  refine ⟨c,?_,?_⟩
  · rintro ⟨y,hy⟩
    change (z : K) = y*y at hy
    have ha : IsAlgebraic k (y^2) := by
      rw [pow_two,← hy]
      exact mem_algebraicClosure_iff.mp z.property
    let w : C := ⟨y,mem_algebraicClosure_iff.mpr (ha.of_pow (by decide : 0 < 2))⟩
    exact hx ⟨w,Subtype.ext hy⟩
  · intro p
    have e : (c : K)^Nat.card Cˣ = 1 := by
      have hh := congrArg (Units.map (algebraMap C K).toMonoidHom) (pow_card_eq_one' (x := u))
      rw [map_pow,map_one] at hh
      exact congrArg Units.val hh
    have h := p.ord_zpow c (Nat.card Cˣ : ℤ)
    rw [zpow_natCast,e,p.ord_one] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast (Nat.card_pos (α := Cˣ)).ne')

section Local
omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
variable (p : Place k K)

abbrev j := algebraMap K p.adicCompletion

theorem val_j (x : K) : Valued.v (j p x) = p.adicValuation x :=
  AlgebraicCurve.valued_algebraMap_adicCompletion p x

theorem val_four (h2 : (2 : K) ≠ 0) : p.adicValuation 4 = 1 := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2^2 by ring]; exact pow_ne_zero _ h2
  rw [p.adicValuation_eq_exp_neg_ord h4,show (4 : K) = ((4 : ℕ) : K) by norm_num,
    p.ord_natCast,neg_zero,WithZero.exp_zero]

theorem near_square (h2 : (2 : K) ≠ 0) (x : K)
    (hx : p.adicValuation (x-1) < 1) : IsSquare (j p x) := by
  let R := p.adicCompletionIntegers
  let : IsAdicComplete (IsLocalRing.maximalIdeal R) R :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
  have hv : Valued.v (j p ((x-1)/4)) < 1 := by
    rw [val_j,map_div₀,val_four p h2,div_one]; exact hx
  let a : R := ⟨_,hv.le⟩
  have hm : a ∈ IsLocalRing.maximalIdeal R :=
    (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr hv
  have h := (hensel_four _ a hm).map R.subtype
  rw [map_add,map_one,map_mul,map_ofNat] at h
  convert h using 1
  change j p x = 1+4*j p ((x-1)/4)
  have he : (4 : K) ≠ 0 := by rw [show (4 : K) = 2^2 by ring]; exact pow_ne_zero _ h2
  rw [← map_ofNat (j p) 4,← map_mul,mul_div_cancel₀ _ he,map_sub,map_one]
  ring

theorem odd_not_square (x : Kˣ) (ho : Odd (p.ord x)) : ¬ IsSquare (x : K) := by
  rintro ⟨y,hy⟩
  have hn : y ≠ 0 := by intro e; exact x.ne_zero (by rw [hy,e,zero_mul])
  rw [hy,p.ord_mul hn hn] at ho
  obtain ⟨m,hm⟩ := ho
  omega

end Local
#print axioms constant_nonsquare
#print axioms near_square

section Transfer
omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

theorem survives_product_extension (h2 : (2 : K) ≠ 0) {c x : K}
    (hc : ¬IsSquare c) (hx : ¬IsSquare x) :
    ¬IsSquare (algebraMap K (QuadraticAlgebra K (c*x) 0) c) := by
  rintro ⟨⟨a,b⟩,h⟩
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp at hr hi
  have e : 2*a*b = 0 := by linear_combination -hi
  rcases mul_eq_zero.mp e with ha | hb
  · have ha' := (mul_eq_zero.mp ha).resolve_left h2
    subst a
    have cn : c ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
    have h1 : x*b*b = 1 := by
      apply mul_left_cancel₀ cn
      linear_combination -hr
    exact hx ⟨x*b,by linear_combination -x*h1⟩
  · subst b
    exact hc ⟨a,by simpa using hr⟩

theorem simultaneous {L : Type} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] (w : Place k L) {c x : K}
    (hc : ¬IsSquare (j w (algebraMap K L c)))
    (hn : x ≠ 0) (hp : IsSquare (algebraMap K L (c*x))) :
    ¬IsSquare (j (w.restrict K) c) ∧ ¬IsSquare (j (w.restrict K) x) := by
  have transfer (a : K) (h : IsSquare (j (w.restrict K) a)) :
      IsSquare (j w (algebraMap K L a)) := by
    unfold j
    rw [Place.adicCompletionComap_algebraMap_algebraMap K w]
    exact h.map _
  refine ⟨fun h => hc (transfer c h),fun h => hc ?_⟩
  have he := (hp.map (j w)).div (transfer x h)
  rwa [map_mul,map_mul,mul_div_cancel_right₀ _ ((map_ne_zero (j w)).mpr ((map_ne_zero (algebraMap K L)).mpr hn))] at he

end Transfer
#print axioms survives_product_extension
#print axioms simultaneous

open MvPolynomial in
/-- The part of the binary locus whose negative product has constant square class. -/
theorem binary_constant_classes :
    diophantine (fun a : Fin 2 → K => anisotropicCoefficients a ∧
      ∃ y : K, y ≠ 0 ∧ IsAlgebraic k (-a 0 * a 1 * y^2)) := by
  classical
  let : Algebra.EssFiniteType k K := FunctionField.essFiniteType k K
  let C := algebraicClosure k K
  let : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  let : Fintype C := Fintype.ofFinite C
  let S := Finset.univ.filter (fun c : C => ¬IsSquare (c : K))
  let P : MvPolynomial (Fin 2 ⊕ Fin 1) K :=
    -X (.inl 0) * X (.inl 1) * X (.inr 0)^2
  refine ⟨1,∏ c ∈ S, (P - MvPolynomial.C (c : K)),fun a => ?_⟩
  have he (z : Fin 1 → K) :
      eval (Sum.elim a z) (∏ c ∈ S, (P - MvPolynomial.C (c : K))) = 0 ↔
      ∃ c : C, ¬IsSquare (c : K) ∧ -a 0 * a 1 * z 0 ^ 2 = (c : K) := by
    simp [map_prod,Finset.prod_eq_zero_iff,S,P,sub_eq_zero]
  constructor
  · rintro ⟨ha,y,hy,hyc⟩
    refine ⟨fun _ => y,(he _).mpr ⟨⟨_,mem_algebraicClosure_iff.mpr hyc⟩,?_,rfl⟩⟩
    rintro ⟨t,ht⟩
    apply (anisotropic_two_iff_nonsquare a (ha.1 0) (ha.1 1)).mp ha.2
    change -a 0 * a 1 * y^2 = t*t at ht
    exact ⟨t/y,by rw [div_pow,pow_two t,← ht,mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]⟩
  · rintro ⟨z,hz⟩
    obtain ⟨c,hc,e⟩ := (he z).mp hz
    rw [← e] at hc
    have hn : -a 0 * a 1 * z 0 ^ 2 ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
    have h0 : a 0 ≠ 0 := by intro h; simp [h] at hn
    have h1 : a 1 ≠ 0 := by intro h; simp [h] at hn
    refine ⟨⟨fun i => by fin_cases i; exact h0; exact h1,
      (anisotropic_two_iff_nonsquare a h0 h1).mpr ?_⟩,z 0,?_,?_⟩
    · rintro ⟨u,hu⟩
      exact hc ⟨u*z 0,by rw [← hu]; ring⟩
    · intro h; simp [h] at hn
    · rw [e]; exact mem_algebraicClosure_iff.mp c.property

#print axioms binary_constant_classes

end Acta.FF
