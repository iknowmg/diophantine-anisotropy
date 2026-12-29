import FFGlobal
import FFLift
import Nyll.ClassFieldTheory.Theorems.FunctionField.HasseNorm
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Cohomology.CyclicClassFieldAxiom

open AlgebraicCurve
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta
namespace FF
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

theorem hasse (k : Type) [Field k] [Finite k] : Hasse k := by
  intro F E _ _ _ _ _ _ _ _ _ _ _ _ a h
  exact (ClassFieldTheory.FunctionField.cyclicHasseNormTheorem k F E a).mpr h

theorem indexTwo (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] :
    IndexTwo k K := by
  intro L _ _ _ _ _ _ _ _ _
  let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
  let : Algebra (RatFunc k) L := pres.val
  let : IsScalarTower k (RatFunc k) L := pres.property.1
  let : FunctionField k L := pres.property.2
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  exact (FunctionField.IdeleClassGroup.card_normQuotient_eq_finrank (k := k) g hg).trans
    (Algebra.IsQuadraticExtension.finrank_eq_two K L)

/-- The polynomial certificate is exact for every admissible choice of parameters. -/
theorem test_iff {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (A : Data k K) (h2 : (2 : k) ≠ 0) (x : K) : ¬IsSquare x ↔ A.test x :=
  A.reduction h2 (pair A (indexTwo k K) h2) (ball A (hasse k) h2) x

theorem small_nonsquares (k K : Type) [Field k] [Finite k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (fun b : Fin 1 → K => ¬ ∃ u : K, u ^ 2 = b 0) := by
  let : Algebra k K := ((algebraMap (RatFunc k) K).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact nonsquares_of_cft (hasse k) (indexTwo k K) h2
end FF

/-- Nonsquares over finite extensions of a rational function field in odd characteristic. -/
theorem function_field_nonsquares (k K : Type*) [Field k] [Finite k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (fun b : Fin 1 → K => ¬ ∃ u : K, u ^ 2 = b 0) :=
  FF.lift_nonsquares FF.small_nonsquares k K h2

/-- The binary case of the original function-field statement. -/
theorem main_function_field_two (k K : Type*) [Field k] [Finite k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (fun a : Fin 2 → K => anisotropicCoefficients a) :=
  binary_diophantine_of_nonsquares (function_field_nonsquares k K h2)

#print axioms FF.test_iff
#print axioms function_field_nonsquares
#print axioms main_function_field_two
end Acta

