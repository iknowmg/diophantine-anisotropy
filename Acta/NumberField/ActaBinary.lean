import Nonsquare42
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.SmallModel

/-! Binary diagonal forms over number fields. The definitions and algebraic
reductions are ported from Acta.lean to Lean 4.36. -/

namespace Acta

variable {K : Type*} [Field K]

/-- The diagonal form with coefficient vector a. -/
def diagonalQuadratic {m : ℕ} (a x : Fin m → K) : K :=
  ∑ i : Fin m, a i * (x i) ^ 2

/-- Only the zero vector represents zero. -/
def anisotropic {m : ℕ} (a : Fin m → K) : Prop :=
  ∀ x : Fin m → K, diagonalQuadratic a x = 0 → x = 0

/-- A single polynomial equation with finitely many existential coordinates. -/
def diophantine {R : Type*} [CommRing R] {ι : Type*}
    (S : (ι → R) → Prop) : Prop :=
  ∃ n : ℕ, ∃ p : MvPolynomial (Sum ι (Fin n)) R,
    ∀ a : ι → R, S a ↔
      ∃ z : Fin n → R, MvPolynomial.eval (Sum.elim a z) p = 0

/-- Nonzero coefficients whose diagonal form is anisotropic. -/
def anisotropicCoefficients {m : ℕ} (a : Fin m → K) : Prop :=
  (∀ i, a i ≠ 0) ∧ anisotropic a


/-- The arithmetic-free reduction behind the m = 2 case of Hu's theorem.
Nontrivial isotropy of <a,b> is equivalent to -ab being a square. -/
theorem binary_isotropic_iff_square
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = 0) ↔
      ∃ u : K, u ^ 2 = -a * b := by
  constructor
  · rintro ⟨x, y, hne, hq⟩
    have hx : x ≠ 0 := by
      intro hx0
      have hby : b * y ^ 2 = 0 := by simpa [hx0] using hq
      have hy2 : y ^ 2 = 0 := (mul_eq_zero.mp hby).resolve_left hb
      have hy : y = 0 := by
        by_contra hy0
        exact (pow_ne_zero 2 hy0) hy2
      rcases hne with hxn | hyn
      · exact hxn hx0
      · exact hyn hy
    refine ⟨b * y / x, ?_⟩
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hx)).2
    calc
      (b * y) ^ 2 = b * (b * y ^ 2) := by ring
      _ = b * (-(a * x ^ 2)) := by rw [eq_neg_of_add_eq_zero_right hq]
      _ = (-a * b) * x ^ 2 := by ring
  · rintro ⟨u, hu⟩
    refine ⟨u, a, Or.inr ha, ?_⟩
    calc
      a * u ^ 2 + b * a ^ 2 = a * (a * b + u ^ 2) := by ring
      _ = 0 := by rw [hu]; ring


/-- The diagonal two-variable form is anisotropic exactly when -a₀a₁ is
not a square. This is the precise m = 2 reduction in Hu's proof. -/
theorem anisotropic_two_iff_nonsquare
    (a : Fin 2 → K) (ha : a 0 ≠ 0) (hb : a 1 ≠ 0) :
    anisotropic a ↔ ¬ ∃ u : K, u ^ 2 = -(a 0) * (a 1) := by
  constructor
  · intro h hsq
    obtain ⟨x, y, hne, hq⟩ :=
      (binary_isotropic_iff_square (a 0) (a 1) ha hb).mpr hsq
    have hv : (![x, y] : Fin 2 → K) = 0 := by
      apply h
      simpa [diagonalQuadratic] using hq
    have hx0 : x = 0 := by
      have hh := congrArg (fun w : Fin 2 → K => w 0) hv
      simpa using hh
    have hy0 : y = 0 := by
      have hh := congrArg (fun w : Fin 2 → K => w 1) hv
      simpa using hh
    exact hne.elim (fun h => h hx0) (fun h => h hy0)
  · intro hn x hx
    by_contra hv
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_cases h0 : x 0 = 0
      · right
        intro h1
        apply hv
        funext i
        fin_cases i
        · simpa using h0
        · simpa using h1
      · exact Or.inl h0
    have hq : a 0 * (x 0) ^ 2 + a 1 * (x 1) ^ 2 = 0 := by
      simpa [diagonalQuadratic] using hx
    exact hn ((binary_isotropic_iff_square (a 0) (a 1) ha hb).mp
      ⟨x 0, x 1, hne, hq⟩)

#print axioms Acta.binary_isotropic_iff_square
#print axioms Acta.anisotropic_two_iff_nonsquare

/-- Substitute the negative coefficient product into the nonsquare polynomial. -/
theorem binary_diophantine_of_nonsquares
    (hn : diophantine (fun b : Fin 1 → K => ¬ ∃ u : K, u ^ 2 = b 0)) :
    diophantine (fun a : Fin 2 → K => anisotropicCoefficients a) := by
  classical
  rcases hn with ⟨n, p, hp⟩
  let f : Sum (Fin 1) (Fin n) →
      MvPolynomial (Sum (Fin 2) (Fin n)) K
    | .inl _ => -(MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl 1))
    | .inr j => MvPolynomial.X (.inr j)
  let q : MvPolynomial (Sum (Fin 2) (Fin n)) K :=
    MvPolynomial.aeval f p
  refine ⟨n, q, ?_⟩
  intro a
  let b : Fin 1 → K := fun _ => -(a 0 * a 1)
  have heval (z : Fin n → K) :
      MvPolynomial.eval (Sum.elim a z) q =
        MvPolynomial.eval (Sum.elim b z) p := by
    change (MvPolynomial.aeval (Sum.elim a z)) ((MvPolynomial.aeval f) p) =
      (MvPolynomial.aeval (Sum.elim b z)) p
    rw [MvPolynomial.comp_aeval_apply]
    have hvars :
        (fun j : Sum (Fin 1) (Fin n) =>
          (MvPolynomial.aeval (Sum.elim a z)) (f j)) = Sum.elim b z := by
      funext j
      cases j with
      | inl i =>
          fin_cases i
          simp [f, b]
      | inr i =>
          simp [f]
    rw [hvars]
  have hiff : anisotropicCoefficients a ↔
      (¬ ∃ u : K, u ^ 2 = b 0) := by
    constructor
    · intro h
      have hs := (anisotropic_two_iff_nonsquare a (h.1 0) (h.1 1)).mp h.2
      simpa [b, neg_mul] using hs
    · intro hs
      have ha : a 0 ≠ 0 := by
        intro hz
        apply hs
        refine ⟨0, ?_⟩
        simp [b, hz]
      have hb : a 1 ≠ 0 := by
        intro hz
        apply hs
        refine ⟨0, ?_⟩
        simp [b, hz]
      have hnonzero : ∀ i : Fin 2, a i ≠ 0 := by
        intro i
        fin_cases i
        · exact ha
        · exact hb
      refine ⟨hnonzero, ?_⟩
      apply (anisotropic_two_iff_nonsquare a ha hb).mpr
      simpa [b, neg_mul] using hs
  change anisotropicCoefficients a ↔ ∃ z, MvPolynomial.eval (Sum.elim a z) q = 0
  rw [hiff]
  constructor
  · intro hs
    obtain ⟨z, hz⟩ := (hp b).mp hs
    exact ⟨z, (heval z).trans hz⟩
  · rintro ⟨z, hz⟩
    apply (hp b).mpr
    exact ⟨z, (heval z).symm.trans hz⟩

#print axioms Acta.binary_diophantine_of_nonsquares


/-- If the binary form is isotropic, it represents every scalar
in characteristic different from two. -/
theorem binary_represents_of_square (a b t u : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : K) ≠ 0)
    (hu : u ^ 2 = -a * b) :
    ∃ x y : K, a * x ^ 2 + b * y ^ 2 = t := by
  have hu0 : u ≠ 0 := by
    intro h
    have hh : -a * b = 0 := by simpa [h] using hu.symm
    exact (mul_ne_zero (neg_ne_zero.mpr ha) hb) hh
  let x := (t / a + 1) / 2
  let y := a * (t / a - 1) / (2 * u)
  refine ⟨x, y, ?_⟩
  have hy : (2 * u) * y = a * (t / a - 1) := by
    dsimp [y]
    field_simp
  have hx : 2 * x = t / a + 1 := by
    dsimp [x]
    field_simp
  have hcalc : (4 * u ^ 2) * (a * x ^ 2 + b * y ^ 2 - t) = 0 := by
    calc
      _ = a * u ^ 2 * (2 * x)^2 + b * ((2 * u) * y)^2 - 4 * u^2 * t := by ring
      _ = 0 := by rw [hx, hy, hu]; field_simp; ring
  have h4 : (4 : K) ≠ 0 := by
    have hh : (4 : K) = 2 * 2 := by ring
    rw [hh]
    exact mul_ne_zero h2 h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcalc).resolve_left (mul_ne_zero h4 (pow_ne_zero 2 hu0)))


/-- Transfer a single polynomial defining nonsquares along a field isomorphism. -/
theorem nonsquares_of_equiv {L : Type*} [Field L] (e : L ≃+* K)
    (h : diophantine (fun b : Fin 1 → L => ¬ ∃ u : L, u ^ 2 = b 0)) :
    diophantine (fun b : Fin 1 → K => ¬ ∃ u : K, u ^ 2 = b 0) := by
  obtain ⟨n, p, hp⟩ := h
  refine ⟨n, MvPolynomial.map e.toRingHom p, fun a => ?_⟩
  let b := e.symm ∘ a
  have sq : (∃ u : K, u ^ 2 = a 0) ↔ ∃ u : L, u ^ 2 = b 0 := by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨e.symm u, by rw [← map_pow, hu]; rfl⟩
    · rintro ⟨u, hu⟩
      exact ⟨e u, by rw [← map_pow, hu]; exact e.apply_symm_apply _⟩
  have ev (w : Fin n → L) :
      MvPolynomial.eval (Sum.elim a (e ∘ w)) (MvPolynomial.map e.toRingHom p) =
        e (MvPolynomial.eval (Sum.elim b w) p) := by
    have hv : e.toRingHom ∘ Sum.elim b w = Sum.elim a (e ∘ w) := by
      funext i
      cases i <;> simp [b]
    change _ = e.toRingHom _
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_comp, hv]
  change (¬ ∃ u : K, u ^ 2 = a 0) ↔ _
  dsimp only at hp
  rw [sq, hp b]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨e ∘ w, by rw [ev, hw, map_zero]⟩
  · rintro ⟨w, hw⟩
    refine ⟨e.symm ∘ w, e.injective ?_⟩
    rw [map_zero, ← ev, show e ∘ (e.symm ∘ w) = w by funext i; simp]
    exact hw

/-- Nonsquares in the original Acta single-polynomial format, in any universe. -/
theorem number_field_nonsquares (K : Type*) [Field K] [NumberField K] :
    diophantine (fun b : Fin 1 → K => ¬ ∃ u : K, u ^ 2 = b 0) := by
  let : Small.{0} K := ClassFieldTheory.numberField_small K
  let : NumberField (Shrink.{0} K) := ClassFieldTheory.numberField_shrink K
  exact nonsquares_of_equiv (Shrink.ringEquiv K)
    (EM18.Park.nonsquares_diophantine (Shrink.{0} K))

/-- The anisotropic binary coefficient locus over every number field. -/
theorem binary_number_field (K : Type*) [Field K] [NumberField K] :
    diophantine (fun a : Fin 2 → K => anisotropicCoefficients a) :=
  binary_diophantine_of_nonsquares (number_field_nonsquares K)

/-- Dimension two in the original number-field interface. -/
theorem main_number_field_two (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] :
    diophantine (fun a : Fin 2 → K => anisotropicCoefficients a) := by
  let : NumberField K := NumberField.of_module_finite ℚ K
  exact binary_number_field K

#print axioms Acta.binary_represents_of_square
#print axioms Acta.nonsquares_of_equiv
#print axioms Acta.number_field_nonsquares
#print axioms Acta.binary_number_field
#print axioms Acta.main_number_field_two

end Acta
