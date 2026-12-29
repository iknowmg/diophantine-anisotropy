import FourDio
open EM18 EM18.Park
namespace Acta

/-- The norm form itself is covered directly by uniform non-norm definability. -/
theorem norm_form_dioph (K : Type) [Field K] [NumberField K] :
    diophantine (fun b : Fin 2 → K =>
      anisotropicCoefficients ![1,-b 0,-b 1,b 0*b 1]) := by
  have he (b : Fin 2 → K) : anisotropicCoefficients ![1,-b 0,-b 1,b 0*b 1] ↔
      nonNormPair b := by
    constructor
    · rintro ⟨hb,ha⟩
      have h0 : b 0 ≠ 0 := fun h => hb 1 (by simp [h])
      have h1 : b 1 ≠ 0 := fun h => hb 2 (by simp [h])
      refine ⟨h0,?_⟩
      rintro ⟨x,y,h⟩
      exact (four_aniso _ _ _).mp ha (four_of_norm h1 ⟨x,y,h.symm⟩)
    · rintro ⟨h0,hn⟩
      have h1 : b 1 ≠ 0 := fun h => hn ⟨0,0,by simp [h]⟩
      refine ⟨fun i => ?_,(four_aniso _ _ _).mpr ?_⟩
      · fin_cases i <;> simp [h0,h1]
      · intro h
        obtain ⟨x,y,e⟩ := norm_of_four one_ne_zero h0 IsSquare.one h
        exact hn ⟨x,y,e.symm⟩
  simp_rw [he]
  exact number_field_nonnorms K

theorem quad_criterion {K : Type} [Field K] (a : Fin 4 → K) :
    anisotropic a ↔ ¬ QuadZero (RingHom.id K) (a 0) (-a 1) (-a 2) (-a 3) := by
  constructor
  · rintro h ⟨t,y,u,v,hn,he⟩
    simp only [RingHom.id_apply] at he
    have hv : (![t,y,u,v] : Fin 4 → K) = 0 := by
      apply h
      simp [diagonalQuadratic,Fin.sum_univ_succ]
      linear_combination he
    exact hn.elim (fun h => h (congrFun hv 0)) (fun h => h.elim
      (fun h => h (congrFun hv 1)) (fun h => h.elim
      (fun h => h (congrFun hv 2)) (fun h => h (congrFun hv 3))))
  · intro h x hx
    by_contra hn
    apply h
    refine ⟨x 0,x 1,x 2,x 3,?_,?_⟩
    · by_contra! e
      apply hn
      funext i
      fin_cases i
      · exact e.1
      · exact e.2.1
      · exact e.2.2.1
      · exact e.2.2.2
    · simp [diagonalQuadratic,Fin.sum_univ_succ] at hx
      simp only [RingHom.id_apply]
      linear_combination hx

theorem quaternary_small (K : Type) [Field K] [NumberField K] :
    diophantine (fun a : Fin 4 → K => anisotropicCoefficients a) := by
  let k := fun x : Vec 4 K => x 3 / (x 1*x 2)
  have hk : Reg k := (Reg.var 3).div ((Reg.var 1).mul (Reg.var 2))
  have h := four_ud (hk.mul (Reg.var 0)) (hk.mul (Reg.var 1).neg) (hk.mul (Reg.var 2).neg)
  apply UD.toActa (R := fun a : Fin 4 → K => anisotropic a)
  convert h using 1
  funext x
  apply propext
  rw [quad_criterion]
  apply not_congr
  have he : -(x 3 : K) = -((k x : K)* -(x 1 : K)* -(x 2 : K)) := by
    unfold k
    rw [Units.val_div_eq_div_val,Units.val_mul]
    field_simp
  simpa only [RingHom.id_apply,Units.val_mul,Units.val_neg] using
    (scale_four (RingHom.id K) (x 0) (-x 1) (-x 2) (-x 3) (k x) (k x).ne_zero he)

theorem coeff_equiv {K L : Type*} [Field K] [Field L] (e : L ≃+* K)
    {m : ℕ} (a : Fin m → K) :
    anisotropicCoefficients a ↔ anisotropicCoefficients (e.symm ∘ a) := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨fun i => (map_ne_zero e.symm).mpr (ha i),fun x hx => ?_⟩
    have he : e ∘ x = 0 := h _ (by
      simpa [diagonalQuadratic] using congrArg e hx)
    funext i
    exact (map_eq_zero_iff e e.injective).mp (congrFun he i)
  · rintro ⟨ha,h⟩
    refine ⟨fun i => (map_ne_zero e.symm).mp (ha i),fun x hx => ?_⟩
    have he : e.symm ∘ x = 0 := h _ (by
      simpa [diagonalQuadratic] using congrArg e.symm hx)
    funext i
    exact (map_eq_zero_iff e.symm e.symm.injective).mp (congrFun he i)

theorem coeff_dioph_equiv {K L : Type*} [Field K] [Field L] (e : L ≃+* K)
    {m : ℕ} (h : diophantine (fun b : Fin m → L => anisotropicCoefficients b)) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) := by
  obtain ⟨n,p,hp⟩ := h
  refine ⟨n, MvPolynomial.map e.toRingHom p, fun a => ?_⟩
  let b := e.symm ∘ a
  have sq : anisotropicCoefficients a ↔ anisotropicCoefficients b := coeff_equiv e a
  dsimp only at hp ⊢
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


theorem quaternary_number_field (K : Type*) [Field K] [NumberField K] :
    diophantine (fun a : Fin 4 → K => anisotropicCoefficients a) := by
  let : Small.{0} K := ClassFieldTheory.numberField_small K
  let : NumberField (Shrink.{0} K) := ClassFieldTheory.numberField_shrink K
  exact coeff_dioph_equiv (Shrink.ringEquiv K) (quaternary_small (Shrink.{0} K))

theorem main_number_field_four (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] :
    diophantine (fun a : Fin 4 → K => anisotropicCoefficients a) := by
  let : NumberField K := NumberField.of_module_finite ℚ K
  exact quaternary_number_field K

#print axioms norm_form_dioph
#print axioms quaternary_number_field
#print axioms main_number_field_four

end Acta
