import CebotarevDensity.Main

open NumberField Chebotarev Filter Topology

theorem prime_outside_with_frobenius
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (σ : Gal(L/K)) (bad : Finset (Ideal (𝓞 K))) :
    ∃ p : Ideal (𝓞 K), p ∉ bad ∧ p.IsPrime ∧ UnramifiedIn K L p ∧
      frobeniusClass K L p = ConjClasses.mk σ := by
  let S := {p : Ideal (𝓞 K) | p.IsPrime ∧ UnramifiedIn K L p ∧
    frobeniusClass K L p = ConjClasses.mk σ}
  have hd : HasDirichletDensity S ((Nat.card Gal(L/K) : ℝ)⁻¹) :=
    chebotarev_abelian K L σ
  by_contra h
  have hs : S.Finite := bad.finite_toSet.subset (by
    intro p hp
    by_contra hn
    exact h ⟨p, hn, hp⟩)
  have hz := hasDirichletDensity_of_finite (K := K) hs
  unfold HasDirichletDensity at hd hz
  have hn : (Nat.card Gal(L/K) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact inv_ne_zero hn (tendsto_nhds_unique hd hz)

#print axioms prime_outside_with_frobenius
#print axioms Chebotarev.chebotarev_density
