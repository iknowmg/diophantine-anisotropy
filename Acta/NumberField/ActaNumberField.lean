import HighCriterion
open EM18 EM18.Park
namespace Acta
section
variable {K : Type*} [Field K]
/-- Nonvanishing of finitely many coefficients is diophantine over every field.
Explicit witness polynomial: (∏ᵢ aᵢ) * z - 1. -/
theorem coeffs_nonzero_diophantine (m : ℕ) :
    diophantine (fun a : Fin m → K => ∀ i, a i ≠ 0) := by
  classical
  let p : MvPolynomial (Sum (Fin m) (Fin 1)) K :=
    (∏ i : Fin m, MvPolynomial.X (Sum.inl i)) *
      MvPolynomial.X (Sum.inr 0) - 1
  refine ⟨1, p, ?_⟩
  intro a
  have heval (z : Fin 1 → K) :
      MvPolynomial.eval (Sum.elim a z) p =
        (∏ i : Fin m, a i) * z 0 - 1 := by
    simp [p]
  constructor
  · intro hn
    have hprod : (∏ i : Fin m, a i) ≠ 0 := by
      apply (Finset.prod_ne_zero_iff).2
      intro i hi
      exact hn i
    refine ⟨fun _ => (∏ i : Fin m, a i)⁻¹, ?_⟩
    rw [heval]
    simp [hprod]
  · rintro ⟨z, hz⟩ i hi
    rw [heval] at hz
    have hprod : (∏ j : Fin m, a j) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hprod] at hz

theorem anisotropic_zero (a : Fin 0 → K) : anisotropic a := by
  intro x _
  funext i
  exact Fin.elim0 i

theorem anisotropic_one (a : Fin 1 → K) (ha : a 0 ≠ 0) :
    anisotropic a := by
  intro x hx
  have h0 : a 0 * (x 0)^2 = 0 := by
    simpa [diagonalQuadratic] using hx
  have hx0 : x 0 = 0 := by
    have hsq : (x 0)^2 = 0 := (mul_eq_zero.mp h0).resolve_left ha
    by_contra hn
    exact (pow_ne_zero 2 hn) hsq
  funext i
  fin_cases i
  simpa using hx0

/-- Dimension zero: empty tuple (and thus empty-dimensional anisotropy). -/
theorem main_dimension_zero :
    diophantine (fun a : Fin 0 → K => anisotropicCoefficients a) := by
  obtain ⟨n, p, hp⟩ := coeffs_nonzero_diophantine (K := K) 0
  refine ⟨n, p, ?_⟩
  intro a
  change ((∀ i : Fin 0, a i ≠ 0) ∧ anisotropic a) ↔ _
  exact ⟨fun h => (hp a).mp h.1,
    fun h => ⟨(hp a).mpr h, anisotropic_zero a⟩⟩

/-- Dimension one, with a complete polynomial certificate. -/
theorem main_dimension_one :
    diophantine (fun a : Fin 1 → K => anisotropicCoefficients a) := by
  obtain ⟨n, p, hp⟩ := coeffs_nonzero_diophantine (K := K) 1
  refine ⟨n, p, ?_⟩
  intro a
  change ((∀ i : Fin 1, a i ≠ 0) ∧ anisotropic a) ↔ _
  constructor
  · intro h
    exact (hp a).mp h.1
  · intro h
    have hn : ∀ i : Fin 1, a i ≠ 0 := (hp a).mpr h
    exact ⟨hn, anisotropic_one a (hn 0)⟩
/-- In dimensions where every nondegenerate form is isotropic, the
anisotropic coefficient set is empty, hence diophantine via 1 = 0. -/
theorem diophantine_of_universal_isotropy (m : ℕ)
    (h : ∀ a : Fin m → K, (∀ i, a i ≠ 0) → ¬ anisotropic a) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) := by
  refine ⟨0, 1, ?_⟩
  intro a
  constructor
  · intro ha
    exact False.elim (h a ha.1 ha.2)
  · rintro ⟨z,hz⟩
    simp at hz

end

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem ud_all {ι : Type} [Finite ι] (R : ι → Vec n K → Prop)
    (h : ∀ i, UD (R i)) : UD (fun x => ∀ i, R i x) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, UD (fun x => ∀ i ∈ S, R i x) by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,0,by simp⟩
  | @insert i S _ ih => simp only [Finset.forall_mem_insert]; exact (h i).and ih

theorem definite_ud (K : Type) [Field K] [NumberField K] (m : ℕ) :
    UD (fun x : Vec m K => definite (fun i => (x i : K))) := by
  obtain ⟨T,hd,ht⟩ := good_set (1 : Kˣ)
  let χ := signSquare T
  let G := SignSquareGroup T
  let J := {g : Fin m → G // ∃ y : Vec m K, (∀ i, χ (y i) = g i) ∧
    definite (fun i => (y i : K))}
  have fibre (g : G) : D2 (fun z _ => χ z = g) :=
    D2.fibres χ (square_kernel_dioph hd ht) _ (fun _ _ h e => h.trans e)
  have he (x : Vec m K) : definite (fun i => (x i : K)) ↔
      ∃ g : J, ∀ i, χ (x i) = g.val i := by
    constructor
    · intro h
      exact ⟨⟨fun i => χ (x i),x,fun _ => rfl,h⟩,fun _ => rfl⟩
    · rintro ⟨g,hg⟩
      obtain ⟨y,hy,σ,hσ⟩ := g.property
      have hp (i : Fin m) : 0 < σ ((x i / y i : Kˣ) : K) := by
        apply ((signSquare_one T _).mp _).1 σ
        change χ (x i / y i) = 1
        rw [map_div,hg,hy,div_self']
      refine ⟨σ,?_⟩
      rcases hσ with h|h
      · left
        intro i
        have h1 := mul_pos (hp i) (h i)
        rwa [← map_mul,← Units.val_mul,div_mul_cancel] at h1
      · right
        intro i
        have h1 := mul_neg_of_pos_of_neg (hp i) (h i)
        rwa [← map_mul,← Units.val_mul,div_mul_cancel] at h1
  simp_rw [he]
  exact UD.some _ (fun g : J => ud_all _ (fun i => (Reg.var i).pull (fibre (g.val i))))

theorem high_small (K : Type) [Field K] [NumberField K] (m : ℕ) :
    diophantine (fun a : Fin (m+5) → K => anisotropicCoefficients a) := by
  apply UD.toActa (R := fun a : Fin (m+5) → K => anisotropic a)
  convert definite_ud K (m+5) using 1
  funext x
  exact propext (high_criterion _ (fun i => (x i).ne_zero))
end

/-- All dimensions at least five, with the original coefficient convention. -/
theorem high_number_field (K : Type*) [Field K] [NumberField K] (m : ℕ) (hm : 5 ≤ m) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) := by
  let : Small.{0} K := ClassFieldTheory.numberField_small K
  let : NumberField (Shrink.{0} K) := ClassFieldTheory.numberField_shrink K
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  exact coeff_dioph_equiv (Shrink.ringEquiv K) (high_small (Shrink.{0} K) r)

/-- Anisotropic diagonal coefficient tuples over a number field in every dimension. -/
theorem anisotropy_number_field (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) := by
  by_cases hm : 5 ≤ m
  · exact high_number_field K m hm
  interval_cases m
  · exact main_dimension_zero
  · exact main_dimension_one
  · exact binary_number_field K
  · exact ternary_number_field K
  · exact quaternary_number_field K

/-- The number field theorem in the original Acta interface. -/
theorem main_number_field
    (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (m : ℕ) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) := by
  let : NumberField K := NumberField.of_module_finite ℚ K
  exact anisotropy_number_field K m

#print axioms definite_ud
#print axioms high_number_field
#print axioms anisotropy_number_field
#print axioms main_number_field

end Acta
