import Acta
import Lean.Util.CollectAxioms

/- Check the original coefficient predicates by definitional equality. -/
namespace OriginalActa
variable {K : Type*} [Field K]

def diagonalQuadratic {m : ℕ} (a x : Fin m → K) : K :=
  ∑ i : Fin m, a i * (x i)^2

def anisotropic {m : ℕ} (a : Fin m → K) : Prop :=
  ∀ x : Fin m → K, diagonalQuadratic a x = 0 → x = 0

def diophantine {R : Type*} [CommRing R] {ι : Type*}
    (S : (ι → R) → Prop) : Prop :=
  ∃ n : ℕ, ∃ p : MvPolynomial (Sum ι (Fin n)) R,
    ∀ a : ι → R, S a ↔
      ∃ z : Fin n → R, MvPolynomial.eval (Sum.elim a z) p = 0

def anisotropicCoefficients {m : ℕ} (a : Fin m → K) : Prop :=
  (∀ i, a i ≠ 0) ∧ anisotropic a


example (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (m : ℕ) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) :=
  Acta.main_number_field K m

example (F K : Type*) [Field F] [Finite F] [Field K] [Algebra (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] (h2 : (2 : F) ≠ 0) (m : ℕ) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) :=
  Acta.main_function_field F K h2 m

end OriginalActa

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Acta.main_number_field, ``Acta.main_function_field] do
    let used ← collectAxioms decl
    let extra := used.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "Unexpected axioms for {decl}: {extra}"
    logInfo m!"Checked {decl} with axioms {used}"
