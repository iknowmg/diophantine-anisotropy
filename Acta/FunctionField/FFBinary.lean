import FFDetector
import FFLocal
open AlgebraicCurve
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

private theorem detect_extension (h2 : (2 : K) ≠ 0) {L : Type}
    [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L]
    {u : L} (hu : ¬IsSquare u) : ∃ w : Place k L, ¬IsSquare (j w u) := by
  let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
  let : Algebra (RatFunc k) L := pres.val
  let : IsScalarTower k (RatFunc k) L := pres.property.1
  let : FunctionField k L := pres.property.2
  have hL : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap K L)).mpr h2
  exact (nonsquare_iff_local (k := k) hL _).mp hu

set_option maxHeartbeats 800000 in
theorem common_place (h2 : (2 : K) ≠ 0) {c x : K}
    (hc : ¬IsSquare c) (hx : ¬IsSquare x) :
    ∃ p : Place k K, ¬IsSquare (j p c) ∧ ¬IsSquare (j p x) := by
  have hn : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
  by_cases hp : IsSquare (c*x)
  · obtain ⟨p,hp'⟩ := (nonsquare_iff_local (k := k) h2 c).mp hc
    refine ⟨p,hp',fun h => hp' ?_⟩
    have e := (hp.map (j p)).div h
    rwa [map_mul,mul_div_cancel_right₀ _ ((map_ne_zero (j p)).mpr hn)] at e
  let : Fact (¬IsSquare (c*x)) := ⟨hp⟩
  obtain ⟨w,hw⟩ := detect_extension (k := k) h2
    (survives_product_extension h2 hc hx)
  refine ⟨w.restrict K,simultaneous w hw hn ⟨QuadraticAlgebra.omega,?_⟩⟩
  ext <;> simp [QuadraticAlgebra.omega]

theorem binary_iff_common_place (h2 : (2 : K) ≠ 0) {c : K} (hc : ¬IsSquare c)
    (a : Fin 2 → K) :
    anisotropicCoefficients a ↔
      ∃ p : Place k K, ¬IsSquare (j p c) ∧ ¬IsSquare (j p (-a 0 * a 1)) := by
  have e : IsSquare (-a 0 * a 1) ↔ ∃ u : K, u^2 = -a 0 * a 1 := by
    rw [isSquare_iff_exists_sq]; exact exists_congr fun _ => eq_comm
  constructor
  · intro ha
    apply common_place h2 hc
    rw [e]
    exact (anisotropic_two_iff_nonsquare a (ha.1 0) (ha.1 1)).mp ha.2
  · rintro ⟨p,_,hp⟩
    have hn : ¬IsSquare (-a 0 * a 1) := fun hs => hp (hs.map _)
    have h0 : a 0 ≠ 0 := by intro h; exact hn (by rw [h,neg_zero,zero_mul]; exact IsSquare.zero)
    have h1 : a 1 ≠ 0 := by intro h; exact hn (by rw [h,mul_zero]; exact IsSquare.zero)
    exact ⟨fun i => by fin_cases i; exact h0; exact h1,
      (anisotropic_two_iff_nonsquare a h0 h1).mpr (fun h => hn (e.mpr h))⟩

#print axioms common_place
#print axioms binary_iff_common_place

/-- One constant works simultaneously for the entire binary coefficient locus. -/
theorem binary_uniform_detector (h2 : (2 : k) ≠ 0) :
    ∃ c : Kˣ, ¬IsSquare (c : K) ∧ (∀ p : Place k K, p.ord c = 0) ∧
      ∀ a : Fin 2 → K, anisotropicCoefficients a ↔
        ∃ p : Place k K, ¬IsSquare (j p c) ∧ ¬IsSquare (j p (-a 0 * a 1)) := by
  obtain ⟨c,hc,hu⟩ := constant_nonsquare (K := K) h2
  exact ⟨c,hc,hu,binary_iff_common_place (k := k) (two_up h2) hc⟩

#print axioms binary_uniform_detector

end Acta.FF
