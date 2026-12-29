import Encode42
open NumberField EM18 EM18.Park
namespace Acta

theorem tameOutside_dioph {K : Type} [Field K] [NumberField K]
    {T : Finset (I K)} {d : Kˣ} (hd : GoodOutside T d)
    (ht : ∀ i ∈ T, i.IsPrime ∧ i ≠ ⊥) (s : Place K)
    (hs : (s.ord d).toAdd = 1) (hs2 : (2 : 𝓞 K) ∉ s.asIdeal) :
    D2 (tameOutside T) := by
  have hm : s.asIdeal ∈ T := by
    by_contra h
    have e := (hd _ s.isPrime s.ne_bot h).1
    rw [places_eq] at e
    change s.ord d = 1 at e
    rw [e,toAdd_one] at hs
    contradiction
  have he (a b : Kˣ) : (∃ p : Place K, p.asIdeal ∉ T ∧ tameWitness p a b) ↔
      cert T s d a b :=
    ⟨fun ⟨_,hp,hw⟩ => cert_complete hd hs hs2 hp hw,cert_sound hd⟩
  unfold tameOutside
  simp_rw [he]
  exact cert_dioph hd ht s hm

theorem ternary_small (K : Type) [Field K] [NumberField K] :
    diophantine (fun a : Fin 3 → K => anisotropicCoefficients a) := by
  obtain ⟨U,hu,_⟩ := good_set (1 : Kˣ)
  obtain ⟨s,hs⟩ := fresh U
  obtain ⟨d,hd⟩ := s.uniformizer
  obtain ⟨T,ht,hg⟩ := good_set d
  exact ternary_of_tame ht hg (tameOutside_dioph ht hg s (by rw [hd,toAdd_ofAdd])
    (hu _ s.isPrime s.ne_bot hs).2)

theorem nonnorms_of_equiv {K L : Type*} [Field K] [Field L] (e : L ≃+* K)
    (h : diophantine (nonNormPair (K := L))) :
    diophantine (nonNormPair (K := K)) := by
  obtain ⟨n,p,hp⟩ := h
  refine ⟨n, MvPolynomial.map e.toRingHom p, fun a => ?_⟩
  let b := e.symm ∘ a
  have sq : nonNormPair a ↔ nonNormPair b := by
    unfold nonNormPair
    have h0 : b 0 ≠ 0 ↔ a 0 ≠ 0 := (map_ne_zero e.symm).trans Iff.rfl
    rw [h0]
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨x,y,hxy⟩
      exact ⟨e.symm x,e.symm y,by simpa [b] using congrArg e.symm hxy⟩
    · rintro ⟨x,y,hxy⟩
      exact ⟨e x,e y,by simpa [b] using congrArg e hxy⟩
  have ev (w : Fin n → L) :
      MvPolynomial.eval (Sum.elim a (e ∘ w)) (MvPolynomial.map e.toRingHom p) =
        e (MvPolynomial.eval (Sum.elim b w) p) := by
    have hv : e.toRingHom ∘ Sum.elim b w = Sum.elim a (e ∘ w) := by
      funext i
      cases i <;> simp [b]
    change _ = e.toRingHom _
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_comp, hv]
  rw [sq, hp b]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨e ∘ w, by rw [ev, hw, map_zero]⟩
  · rintro ⟨w, hw⟩
    refine ⟨e.symm ∘ w, e.injective ?_⟩
    rw [map_zero, ← ev, show e ∘ (e.symm ∘ w) = w by funext i; simp]
    exact hw

/-- Uniform failure of representation by the binary norm form over any number field. -/
theorem number_field_nonnorms (K : Type*) [Field K] [NumberField K] :
    diophantine (fun b : Fin 2 → K =>
      b 0 ≠ 0 ∧ ¬ ∃ x y : K, x^2 - b 0 * y^2 = b 1) := by
  let : Small.{0} K := ClassFieldTheory.numberField_small K
  let : NumberField (Shrink.{0} K) := ClassFieldTheory.numberField_shrink K
  apply nonnorms_of_equiv (Shrink.ringEquiv K)
  exact (ternary_iff_nonnorms (by norm_num : (2 : Shrink.{0} K) ≠ 0)).mp
    (ternary_small (Shrink.{0} K))

theorem ternary_number_field (K : Type*) [Field K] [NumberField K] :
    diophantine (fun a : Fin 3 → K => anisotropicCoefficients a) :=
  ternary_diophantine_of_nonnorms (by norm_num) (number_field_nonnorms K)

/-- Dimension three in the original Acta number field interface. -/
theorem main_number_field_three (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] :
    diophantine (fun a : Fin 3 → K => anisotropicCoefficients a) := by
  let : NumberField K := NumberField.of_module_finite ℚ K
  exact ternary_number_field K

#print axioms tameOutside_dioph
#print axioms number_field_nonnorms
#print axioms ternary_number_field
#print axioms main_number_field_three

end Acta
