import FFBinary
noncomputable section
namespace Acta.FF

theorem lift_nonsquares
    (H : ∀ (k K : Type) [Field k] [Finite k] [Field K]
      [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K], (2:k) ≠ 0 →
      diophantine (fun b : Fin 1 → K => ¬ ∃ u : K, u ^ 2 = b 0))
    (k K : Type*) [Field k] [Finite k] [Field K] [Algebra (RatFunc k) K]
    [FiniteDimensional (RatFunc k) K] (h2 : (2 : k) ≠ 0) :
    diophantine (fun b : Fin 1 → K => ¬ ∃ u : K, u ^ 2 = b 0) := by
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
  apply nonsquares_of_equiv E (H F L _)
  intro h
  exact h2 (by simpa only [map_ofNat,map_zero] using congrArg e h)
#print axioms lift_nonsquares

end Acta.FF
