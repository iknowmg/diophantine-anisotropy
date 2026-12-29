import ActaNumberField
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.RatFunc.Basic
namespace Acta
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem not_dvd_singleton_card {α : Type*} [Fintype α]
    {p : ℕ} (hp : 1 < p) (a : α) (h : ∀ b : α, b = a)
    (hd : p ∣ Fintype.card α) : False := by
  let : Unique α := ⟨⟨a⟩, h⟩
  have hc : Fintype.card α = 1 := Fintype.card_unique
  rw [hc] at hd
  exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd Nat.one_pos hd)

/-- Chevalley–Warning gives a nonzero common zero when zero is a common
zero and the sum of degrees is strictly smaller than the variable count. -/
theorem finite_field_nonzero_common_zero
    {F σ ι : Type*} [Field F] [Fintype F] [Fintype σ] [Fintype ι]
    (p : ℕ) [CharP F p] (hp : 1 < p)
    (f : ι → MvPolynomial σ F)
    (hd : (∑ i, (f i).totalDegree) < Fintype.card σ)
    (hz : ∀ i, MvPolynomial.eval 0 (f i) = 0) :
    ∃ x : σ → F, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0 := by
  classical
  by_contra hn
  let S := { x : σ → F // ∀ i, MvPolynomial.eval x (f i) = 0 }
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt p (f := f) hd
  refine not_dvd_singleton_card hp (α := S) ⟨0, hz⟩ ?_ hdvd
  intro x
  apply Subtype.ext
  by_contra hne
  exact hn ⟨x.val, hne, x.property⟩

/-- Numerical dimension count for the polynomial ansatz over F(t).
For m ≥ 5, m(D+1) unknown coefficients exceed twice the number
of coefficient equations for a quadratic form of coefficient degree ≤ A. -/
theorem function_field_coefficient_count (m A : ℕ) (hm : 5 ≤ m) :
    ∃ D : ℕ, 2 * (A + 2 * D + 1) < m * (D + 1) := by
  refine ⟨2 * A, ?_⟩
  have h := Nat.mul_le_mul_right (2 * A + 1) hm
  omega

#print axioms Acta.finite_field_nonzero_common_zero
#print axioms Acta.function_field_coefficient_count


/-- Dimension count with an additional finite extension basis of size r.
Each coefficient equation in the extension produces r scalar equations. -/
theorem extension_coefficient_count (m A r : ℕ) (hm : 5 ≤ m)
    (hr : 0 < r) :
    ∃ D : ℕ, 2 * (r * (A + 2 * D + 1)) < r * (m * (D + 1)) := by
  obtain ⟨D, hD⟩ := function_field_coefficient_count m A hm
  refine ⟨D, ?_⟩
  calc
    2 * (r * (A + 2 * D + 1)) = r * (2 * (A + 2 * D + 1)) := by ring
    _ < r * (m * (D + 1)) := Nat.mul_lt_mul_of_pos_left hD hr

/-- A nonzero vector of polynomial coefficients yields a nonzero family
of polynomials, provided the coefficient extraction recovers that vector. -/
theorem nonzero_of_coeff_recovery {F : Type*} [Field F]
    {m d : ℕ} (x : Fin m × Fin d → F)
    (hx : x ≠ 0) (P : Fin m → Polynomial F)
    (hcoeff : ∀ i j, (P i).coeff j.val = x (i,j)) :
    P ≠ 0 := by
  intro hP
  apply hx
  funext ij
  have hi := congrArg (fun Q : Fin m → Polynomial F => Q ij.1) hP
  have hi' : P ij.1 = 0 := hi
  rw [← hcoeff ij.1 ij.2, hi']
  simp

#print axioms Acta.extension_coefficient_count
#print axioms Acta.nonzero_of_coeff_recovery


/-- The generic coefficient equation for a diagonal quadratic form:
each summand is a scalar times a product of two coefficient variables. -/
noncomputable def quadraticCoefficientEquation {F σ : Type*} [Field F]
    {n : ℕ} (c : Fin n → F) (u v : Fin n → σ) :
    MvPolynomial σ F :=
  ∑ i, MvPolynomial.C (c i) * MvPolynomial.X (u i) * MvPolynomial.X (v i)

theorem eval_quadraticCoefficientEquation {F σ : Type*} [Field F]
    {n : ℕ} (c : Fin n → F) (u v : Fin n → σ) (x : σ → F) :
    MvPolynomial.eval x (quadraticCoefficientEquation c u v) =
      ∑ i, c i * x (u i) * x (v i) := by
  simp [quadraticCoefficientEquation]

theorem quadraticCoefficientEquation_zero {F σ : Type*} [Field F]
    {n : ℕ} (c : Fin n → F) (u v : Fin n → σ) :
    MvPolynomial.eval 0 (quadraticCoefficientEquation c u v) = 0 := by
  rw [eval_quadraticCoefficientEquation]
  simp

/-- Each coefficient equation has total degree at most two. -/
theorem quadraticCoefficientEquation_degree {F σ : Type*} [Field F]
    {n : ℕ} (c : Fin n → F) (u v : Fin n → σ) :
    (quadraticCoefficientEquation c u v).totalDegree ≤ 2 := by
  classical
  unfold quadraticCoefficientEquation
  have hsummand (i : Fin n) :
      (MvPolynomial.C (c i) * MvPolynomial.X (u i) *
        MvPolynomial.X (v i)).totalDegree ≤ 2 := by
    calc
      _ ≤ (MvPolynomial.C (c i) * MvPolynomial.X (u i)).totalDegree +
          (MvPolynomial.X (v i) : MvPolynomial σ F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 := by
        have h := MvPolynomial.totalDegree_mul
          (MvPolynomial.C (c i)) (MvPolynomial.X (u i))
        simp at h ⊢
        omega
  have hsum (s : Finset (Fin n)) :
      (∑ i ∈ s, MvPolynomial.C (c i) * MvPolynomial.X (u i) *
        MvPolynomial.X (v i)).totalDegree ≤ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
        rw [Finset.sum_insert hi]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (hsummand i) ih)
  simpa using hsum Finset.univ

#print axioms Acta.eval_quadraticCoefficientEquation
#print axioms Acta.quadraticCoefficientEquation_zero
#print axioms Acta.quadraticCoefficientEquation_degree


/-- Simultaneous homogeneous quadratic equations over a finite field
have a nonzero solution if there are more than twice as many variables
as equations. The number of summands may vary with the equation. -/
theorem finite_field_quadratic_system
    {F σ ι : Type*} [Field F] [Fintype F] [Fintype σ] [Fintype ι]
    (p : ℕ) [CharP F p] (hp : 1 < p)
    (n : ι → ℕ) (c : (i : ι) → Fin (n i) → F)
    (u v : (i : ι) → Fin (n i) → σ)
    (hcount : 2 * Fintype.card ι < Fintype.card σ) :
    ∃ x : σ → F, x ≠ 0 ∧
      ∀ i, (∑ j, c i j * x (u i j) * x (v i j)) = 0 := by
  classical
  let f : ι → MvPolynomial σ F :=
    fun i => quadraticCoefficientEquation (c i) (u i) (v i)
  have hd : (∑ i, (f i).totalDegree) < Fintype.card σ := by
    calc
      _ ≤ ∑ _i : ι, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        exact quadraticCoefficientEquation_degree (c i) (u i) (v i)
      _ = 2 * Fintype.card ι := by simp [Nat.mul_comm]
      _ < _ := hcount
  have hz : ∀ i, MvPolynomial.eval 0 (f i) = 0 :=
    fun i => quadraticCoefficientEquation_zero (c i) (u i) (v i)
  obtain ⟨x, hx, hsol⟩ :=
    finite_field_nonzero_common_zero p hp f hd hz
  refine ⟨x, hx, ?_⟩
  intro i
  have h := hsol i
  change MvPolynomial.eval x
    (quadraticCoefficientEquation (c i) (u i) (v i)) = 0 at h
  rwa [eval_quadraticCoefficientEquation] at h

#print axioms Acta.finite_field_quadratic_system


/-- The bounded-degree polynomial ansatz used in Chevalley–Warning:
the variable indexed by (i,j) is the coefficient of t^j in x_i(t). -/
noncomputable def polynomialAnsatz {F : Type*} [Field F]
    {m d : ℕ} (x : Fin m × Fin d → F) (i : Fin m) :
    Polynomial F :=
  ∑ j : Fin d, Polynomial.monomial j.val (x (i, j))

/-- Coefficient extraction recovers every variable of the ansatz. -/
theorem polynomialAnsatz_coeff {F : Type*} [Field F]
    {m d : ℕ} (x : Fin m × Fin d → F) (i : Fin m)
    (j : Fin d) :
    (polynomialAnsatz x i).coeff j.val = x (i, j) := by
  classical
  unfold polynomialAnsatz
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single j]
  · simp [Polynomial.coeff_monomial]
  · intro k hk hkj
    simp [Polynomial.coeff_monomial, Finsupp.single_apply,
      Fin.val_inj, hkj, Ne.symm hkj]
  · intro hj
    exact (hj (Finset.mem_univ _)).elim

/-- A nonzero coefficient vector yields a nonzero polynomial vector. -/
theorem polynomialAnsatz_ne_zero {F : Type*} [Field F]
    {m d : ℕ} (x : Fin m × Fin d → F) (hx : x ≠ 0) :
    (fun i => polynomialAnsatz x i) ≠ 0 := by
  exact nonzero_of_coeff_recovery x hx (fun i => polynomialAnsatz x i)
    (fun i j => polynomialAnsatz_coeff x i j)

#print axioms Acta.polynomialAnsatz_coeff
#print axioms Acta.polynomialAnsatz_ne_zero


/-- Chevalley–Warning implies every diagonal form in at least
three variables over a finite field has a nontrivial zero. -/
theorem finite_field_high_dimension_isotropic
    {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : 1 < p)
    (m : ℕ) (hm : 3 ≤ m) (a : Fin m → F) :
    ∃ x : Fin m → F, x ≠ 0 ∧ diagonalQuadratic a x = 0 := by
  have hcount : 2 * Fintype.card (Fin 1) <
      Fintype.card (Fin m) := by
    simp
    omega
  obtain ⟨x, hx, hsol⟩ :=
    finite_field_quadratic_system (F := F) (σ := Fin m) (ι := Fin 1)
      p hp (fun _ => m) (fun _ j => a j)
      (fun _ j => j) (fun _ j => j) hcount
  refine ⟨x, hx, ?_⟩
  simpa [diagonalQuadratic, pow_two, mul_assoc] using hsol 0

/-- An unconditional finite-field companion result, assuming the usual
positive-characteristic instance, proved via Chevalley–Warning. -/
theorem finite_field_high_dimension_diophantine
    {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : 1 < p)
    (m : ℕ) (hm : 3 ≤ m) :
    diophantine (fun a : Fin m → F => anisotropicCoefficients a) := by
  apply diophantine_of_universal_isotropy (K := F) m
  intro a _ ha
  obtain ⟨x, hx, hq⟩ :=
    finite_field_high_dimension_isotropic p hp m hm a
  exact hx (ha x hq)

#print axioms Acta.finite_field_high_dimension_isotropic
#print axioms Acta.finite_field_high_dimension_diophantine

section PolynomialSystem
open Polynomial

private theorem coeff_pair {F : Type*} [Field F] (a : Polynomial F)
    (x y : F) (k l n : ℕ) :
    (a * monomial k x * monomial l y).coeff n =
      (a * X^k * X^l).coeff n * x * y := by
  have he : a * monomial k x * monomial l y =
      C x * (C y * (a * X^k * X^l)) := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    ring
  rw [he, coeff_C_mul, coeff_C_mul]
  ring

/-- Solve r simultaneous homogeneous quadratic equations over F[t]
in at least 5r variables. Mixed products allow restriction of scalars. -/
theorem polynomial_quadratic_system {F τ : Type*} [Field F] [Fintype F]
    [Fintype τ] (p : ℕ) [CharP F p] (hp : 1 < p)
    {r m : ℕ} (hr : 0 < r) (hm : 5 * r ≤ m)
    (a : Fin r → τ → Polynomial F) (u v : τ → Fin m) :
    ∃ y : Fin m → Polynomial F, y ≠ 0 ∧
      ∀ i, (∑ j, a i j * y (u j) * y (v j)) = 0 := by
  classical
  let A := Finset.univ.sup (fun ij : Fin r × τ => (a ij.1 ij.2).natDegree)
  obtain ⟨D, hD⟩ := extension_coefficient_count 5 A r (by decide) hr
  let N := A + 2 * D + 1
  let T := τ × Fin (D+1) × Fin (D+1)
  let e := (Fintype.equivFin T).symm
  let b (i : Fin r) (t : T) : Polynomial F :=
    a i t.1 * X^t.2.1.val * X^t.2.2.val
  let U (t : T) := (u t.1, t.2.1)
  let V (t : T) := (v t.1, t.2.2)
  have hc : 2 * Fintype.card (Fin r × Fin N) <
      Fintype.card (Fin m × Fin (D+1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    apply lt_of_lt_of_le hD
    rw [← Nat.mul_assoc, Nat.mul_comm r 5]
    exact Nat.mul_le_mul_right _ hm
  obtain ⟨x, hx, hs⟩ := finite_field_quadratic_system (F := F)
    (σ := Fin m × Fin (D+1)) (ι := Fin r × Fin N) p hp
    (fun _ => Fintype.card T)
    (fun i j => (b i.1 (e j)).coeff i.2.val)
    (fun _ j => U (e j)) (fun _ j => V (e j)) hc
  refine ⟨polynomialAnsatz x, polynomialAnsatz_ne_zero x hx, ?_⟩
  intro i
  apply AddMonoidAlgebra.ext; apply Finsupp.ext
  intro n
  let g (t : T) := (b i t).coeff n * x (U t) * x (V t)
  have hg : ∑ t, g t = 0 := by
    by_cases hn : n < N
    · rw [← e.sum_comp g]
      exact hs (i, ⟨n, hn⟩)
    apply Finset.sum_eq_zero
    rintro ⟨j,k,l⟩ _
    have ha : (a i j).natDegree ≤ A :=
      Finset.le_sup (f := fun ij : Fin r × τ => (a ij.1 ij.2).natDegree)
        (Finset.mem_univ (i,j))
    have hb : (b i (j,k,l)).natDegree < n := by
      have hb' : (b i (j,k,l)).natDegree ≤ A + k.val + l.val :=
        natDegree_mul_le_of_le
          (natDegree_mul_le_of_le ha (le_of_eq (natDegree_X_pow _)))
          (le_of_eq (natDegree_X_pow _))
      unfold N at hn
      omega
    unfold g
    rw [coeff_eq_zero_of_natDegree_lt hb, zero_mul, zero_mul]
  rw [coeff_zero]
  refine Eq.trans ?_ hg
  simp only [g, b, U, V, T]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  unfold polynomialAnsatz
  simp only [Finset.mul_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  exact coeff_pair _ _ _ _ _ _

#print axioms Acta.polynomial_quadratic_system

theorem polynomial_diagonal_isotropic {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : 1 < p)
    {m : ℕ} (hm : 5 ≤ m) (a : Fin m → Polynomial F) :
    ∃ y : Fin m → Polynomial F, y ≠ 0 ∧ ∑ j, a j * (y j)^2 = 0 := by
  obtain ⟨y, hy, hs⟩ := polynomial_quadratic_system (r := 1) (m := m)
    p hp Nat.one_pos (by simpa using hm) (fun _ => a) id id
  exact ⟨y, hy, by simpa [pow_two, mul_assoc] using hs 0⟩

#print axioms Acta.polynomial_diagonal_isotropic
end PolynomialSystem
theorem ratFunc_quadratic_system {F τ : Type*} [Field F] [Fintype F]
    [Fintype τ] (p : ℕ) [CharP F p] (hp : 1 < p)
    {r m : ℕ} (hr : 0 < r) (hm : 5 * r ≤ m)
    (a : Fin r → τ → RatFunc F) (u v : τ → Fin m) :
    ∃ y : Fin m → RatFunc F, y ≠ 0 ∧
      ∀ i, (∑ j, a i j * y (u j) * y (v j)) = 0 := by
  classical
  let f := algebraMap (Polynomial F) (RatFunc F)
  let d (i : Fin r) (j : τ) := (a i j).denom
  let D (i : Fin r) := ∏ j, d i j
  let b (i : Fin r) (j : τ) :=
    (a i j).num * ∏ k ∈ Finset.univ.erase j, d i k
  have hb (i : Fin r) (j : τ) : f (b i j) = f (D i) * a i j := by
    have h : f (a i j).num = a i j * f (d i j) :=
      (div_eq_iff (RatFunc.algebraMap_ne_zero (a i j).denom_ne_zero)).mp
        (RatFunc.num_div_denom (a i j))
    unfold b D
    rw [← Finset.mul_prod_erase Finset.univ (d i) (Finset.mem_univ j),
      map_mul, map_mul, h]
    ring
  obtain ⟨x, hx, hs⟩ := polynomial_quadratic_system p hp hr hm b u v
  refine ⟨fun j => f (x j), ?_, ?_⟩
  · intro he
    apply hx
    funext j
    apply RatFunc.algebraMap_injective F
    change f (x j) = f 0
    rw [map_zero]
    exact congrFun he j
  intro i
  have hd : f (D i) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun j _ => (a i j).denom_ne_zero))
  apply mul_left_cancel₀ hd
  rw [mul_zero, Finset.mul_sum]
  have h := congrArg f (hs i)
  simpa only [map_sum, map_mul, map_zero, hb, mul_assoc] using h

#print axioms Acta.ratFunc_quadratic_system

theorem extension_isotropic_of_basis {F : Type*} [Field F] [Fintype F]
    [Algebra (RatFunc F) K] (p : ℕ) [CharP F p] (hp : 1 < p)
    {r m : ℕ} (hr : 0 < r) (hm : 5 ≤ m)
    (B : Module.Basis (Fin r) (RatFunc F) K) (a : Fin m → K) :
    ∃ x : Fin m → K, x ≠ 0 ∧ diagonalQuadratic a x = 0 := by
  classical
  let T := Fin m × Fin r × Fin r
  let e : Fin m × Fin r ≃ Fin (m*r) := finProdFinEquiv
  let c (t : T) := a t.1 * B t.2.1 * B t.2.2
  let u (t : T) := e (t.1, t.2.1)
  let v (t : T) := e (t.1, t.2.2)
  obtain ⟨y, hy, hs⟩ := ratFunc_quadratic_system p hp hr
    (Nat.mul_le_mul_right r hm) (fun i (t : T) => B.equivFun (c t) i) u v
  let z (j : Fin m) (k : Fin r) := y (e (j,k))
  let x (j : Fin m) := B.equivFun.symm (z j)
  refine ⟨x, ?_, ?_⟩
  · intro hx
    apply hy
    funext w
    obtain ⟨⟨j,k⟩, rfl⟩ := e.surjective w
    have hj : B.equivFun.symm (z j) = 0 := congrFun hx j
    have hz : z j = 0 := by
      rw [← B.equivFun.apply_symm_apply (z j), hj, map_zero]
    exact congrFun hz k
  have he : diagonalQuadratic a x =
      ∑ t : T, (y (u t) * y (v t)) • c t := by
    unfold diagonalQuadratic
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    change a j * (B.equivFun.symm (z j))^2 = _
    rw [B.equivFun_symm_apply, pow_two]
    simp only [Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [z, u, v, c, Algebra.smul_def, map_mul]
    ring
  rw [he]
  apply B.equivFun.injective
  rw [map_zero, map_sum]
  funext i
  simp only [Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  refine Eq.trans ?_ (hs i)
  apply Finset.sum_congr rfl
  intro t _
  ring

#print axioms Acta.extension_isotropic_of_basis

theorem function_field_high_dimension_diophantine
    (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra (RatFunc F) K] [FiniteDimensional (RatFunc F) K]
    (m : ℕ) (hm : 5 ≤ m) :
    diophantine (fun a : Fin m → K => anisotropicCoefficients a) := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  apply diophantine_of_universal_isotropy
  intro a _ ha
  obtain ⟨x, hx, hq⟩ := extension_isotropic_of_basis (F := F)
    p (CharP.char_is_prime F p).one_lt Module.finrank_pos hm
    (Module.finBasis (RatFunc F) K) a
  exact hx (ha x hq)

#print axioms Acta.function_field_high_dimension_diophantine


end Acta
