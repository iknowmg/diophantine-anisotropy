import FTEncode
open MvPolynomial
noncomputable section
namespace Acta.FF
variable {k K : Type} [Field k] [Field K] [Finite k] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

/-- The two branches share all six scalar and fifty quadratic witnesses. -/
theorem polynomial56 (h2 : (2:k) ≠ 0) (pair : TwoPlaces k K) (comp : Companion k K) :
    ∃ P : MvPolynomial (Fin 2 ⊕ Fin 56) K, ∀ x : Fin 2 → K, nonNormPair x ↔
      ∃ z, eval (Sum.elim x z) P = 0 := by
  have hn : Fintype.card Vars = 56 := by simp [Vars]
  rw [← hn]
  obtain ⟨A⟩ := data_exists (K := K) h2
  obtain ⟨B,hB⟩ := other_data A h2
  obtain ⟨P,hP⟩ := proof_poly A
  obtain ⟨Q,hQ⟩ := proof_poly B
  refine ⟨P*Q,fun x => ?_⟩
  rw [two_cert A B h2 hB pair comp x,hP x,hQ x]
  simp only [map_mul,mul_eq_zero,exists_or]
#print axioms polynomial56

end Acta.FF
