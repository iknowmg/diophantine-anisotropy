import FQEncode
import FunctionHigh

namespace Acta
noncomputable section

theorem FF.small_four (k K : Type) [Field k] [Finite k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (fun a : Fin 4 → K => anisotropicCoefficients a) := by
  let : Algebra k K := ((algebraMap (RatFunc k) K).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact FF.four_dio h2

/-- Quaternary diagonal forms over global function fields of odd characteristic. -/
theorem main_function_field_four
    (k K : Type*) [Field k] [Finite k] [Field K] [Algebra (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (fun a : Fin 4 → K => anisotropicCoefficients a) := by
  let : Countable (RatFunc k) := Function.Injective.countable
    (f := fun x : RatFunc k => (x.num,x.denom)) (by
      intro x y he
      simp only [Prod.mk.injEq] at he
      calc
        x = _ := (RatFunc.num_div_denom x).symm
        _ = y := by rw [he.1,he.2,RatFunc.num_div_denom])
  let : Countable K := Countable.of_moduleFinite (R := RatFunc k)
  let F := Shrink.{0} k
  let L := Shrink.{0} K
  let e : F ≃+* k := Shrink.ringEquiv.{0} k
  let E : L ≃+* K := Shrink.ringEquiv.{0} K
  let f : RatFunc F ≃+* RatFunc k :=
    IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)
  let : Algebra (RatFunc F) L :=
    (E.symm.toRingHom.comp ((algebraMap (RatFunc k) K).comp f.toRingHom)).toAlgebra
  let : Module.Finite (RatFunc F) L := Module.Finite.of_equiv_equiv f.symm E.symm (by
    apply RingHom.ext
    intro x
    change E.symm (algebraMap (RatFunc k) K (f (f.symm x))) = _
    rw [f.apply_symm_apply]
    rfl)
  let : Finite F := Finite.of_injective _ e.injective
  apply coeff_dioph_equiv E (FF.small_four F L _)
  intro h
  exact h2 (by simpa only [map_ofNat,map_zero] using congrArg e h)

/-- The function field statement for every dimension, with the original Acta hypotheses. -/
theorem main_function_field
    (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra (RatFunc F) K] [FiniteDimensional (RatFunc F) K]
    (h2 : (2 : F) ≠ 0) (m : ℕ) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) := by
  by_cases hm : 5 ≤ m
  · exact function_field_high_dimension_diophantine F K m hm
  interval_cases m
  · exact main_dimension_zero
  · exact main_dimension_one
  · exact main_function_field_two F K h2
  · exact main_function_field_three F K h2
  · exact main_function_field_four F K h2

#print axioms main_function_field_four
#print axioms main_function_field
#print axioms main_number_field
end
end Acta
