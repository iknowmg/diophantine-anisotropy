import FTLift
import FTCount
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.LocalGlobalCompatibility

open AlgebraicCurve FunctionField
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta
namespace FF
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- At every place of a quadratic extension the local norm condition agrees
with the norm condition for the class of the corresponding one-place idele. -/
theorem reciprocity (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] :
    Reciprocity k K := by
  intro L _ _ _ _ _ _ _ _ _ w x
  let : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  rw [← abelianFiniteArtin_eq_one_iff_mem_norm,
    ← localArtin_eq_abelianFiniteArtin_placeIdele k K L w x,localArtin_eq_one_iff]

/-- Both local obstruction lemmas hold without any additional hypotheses. -/
theorem obstruction_places (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (h2 : (2 : k) ≠ 0) : Companion k K ∧ TwoPlaces k K :=
  places_of_reciprocity h2 (reciprocity k K)

/-- A fixed bound on the witnesses for the two-parameter predicate. -/
theorem nonnorms56 (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (h2 : (2 : k) ≠ 0) :
    ∃ P : MvPolynomial (Fin 2 ⊕ Fin 56) K, ∀ x : Fin 2 → K, nonNormPair x ↔
      ∃ z, MvPolynomial.eval (Sum.elim x z) P = 0 := by
  obtain ⟨comp,pair⟩ := obstruction_places k K h2
  exact polynomial56 h2 pair comp

theorem small_nonnorms (k K : Type) [Field k] [Finite k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (nonNormPair (K := K)) := by
  apply small_of_reciprocity k K h2
  intro _ _
  exact reciprocity k K

end FF

/-- The two-parameter quadratic non-norm locus over a global function field. -/
theorem function_field_nonnorms (k K : Type*) [Field k] [Finite k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (nonNormPair (K := K)) :=
  FF.lift_nonnorms FF.small_nonnorms k K h2

/-- The ternary case of the original function-field theorem. -/
theorem main_function_field_three (k K : Type*) [Field k] [Finite k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (fun a : Fin 3 → K => anisotropicCoefficients a) := by
  have hn : (2 : RatFunc k) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (RatFunc k))).mpr h2
  have hK : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap (RatFunc k) K)).mpr hn
  exact ternary_diophantine_of_nonnorms hK (function_field_nonnorms k K h2)

#print axioms FF.reciprocity
#print axioms FF.nonnorms56
#print axioms FF.obstruction_places
#print axioms function_field_nonnorms
#print axioms main_function_field_three
end Acta

