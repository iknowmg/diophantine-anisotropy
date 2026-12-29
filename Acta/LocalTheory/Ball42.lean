import ProbeLocal42
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

/-- A quadratic-form test which bounds x at every nonsplit place. -/
def testBall (b c : Kˣ) (x : K) := Four ((b : K)+x^2) b c

theorem ball_large (p : Place K) (b c : Kˣ) (hn : ¬LocalNorm p b c)
    (x : K) (hx : x ≠ 0) (h : p.valuation K (((b : K)/4)*(x⁻¹)^2) < 1) :
    ¬ testBall b c x := by
  intro ht
  let : CharZero (p.adicCompletion K) := charZero_of_injective_algebraMap (emb p).injective
  let d := ((b : K)+x^2)/x^2
  have he : (d-1)/4 = ((b : K)/4)*(x⁻¹)^2 := by unfold d; field_simp; ring
  have hs := close_square p d (he.symm ▸ h)
  have hd : d ≠ 0 := by
    intro e
    rw [← he, e, zero_sub, map_div₀, Valuation.map_neg, map_one,
      div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (by norm_num)))] at h
    exact h.not_ge (by simpa only [map_ofNat] using p.valuation_le_one (4 : 𝓞 K))
  have eq : (b : K)+x^2 = d*x^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hx)).symm
  apply hn
  apply norm_of_four ((map_ne_zero (emb p)).mpr (by rw [eq]; exact mul_ne_zero hd (pow_ne_zero 2 hx)))
    ((map_ne_zero _).mpr b.ne_zero) _ (four_map (emb p) ht)
  rw [eq, map_mul, map_pow]
  exact hs.mul ⟨_, pow_two _⟩

theorem ball_small (b c : Kˣ) (hb : ∀ σ : K →+* ℝ, 0 < σ b) (x : K)
    (h : ∀ p : Place K, ¬LocalNorm p b c →
      p.valuation K ((1/(4*(b : K)))*x^2) < 1) : testBall b c x := by
  by_cases hd : (b : K)+x^2 = 0
  · exact ⟨1, 0, 0, 0, Or.inl one_ne_zero, by simp [hd]⟩
  apply four_lg hd b.ne_zero c.ne_zero
  · intro σ
    exact four_of_norm ((map_ne_zero _).mpr c.ne_zero)
      (binary_square ((map_ne_zero _).mpr b.ne_zero) (Real.isSquare_iff.mpr (hb σ).le))
  · intro σ
    exact four_of_norm ((map_ne_zero _).mpr c.ne_zero)
      (binary_square ((map_ne_zero _).mpr b.ne_zero) (Complex.isSquare _))
  intro p
  by_cases hn : LocalNorm p b c
  · exact four_of_norm ((map_ne_zero _).mpr c.ne_zero) hn
  have hh := close_square p (1+x^2/(b : K)) (by
    rw [show (1+x^2/(b : K)-1)/4 = (1/(4*(b : K)))*x^2 by field_simp; ring]
    exact h p hn)
  obtain ⟨y, hy⟩ := hh
  refine ⟨1, y, 0, 0, Or.inl one_ne_zero, ?_⟩
  rw [one_pow, pow_two y, ← hy, ← map_mul,
      show (b : K)*(1+x^2/(b : K)) = (b : K)+x^2 by field_simp]
  ring

theorem ball_scale (A : Set (Place K)) (ha : A.Finite) (b : Kˣ) :
    ∃ m : Kˣ, ∀ p ∈ A, p.valuation K ((1/(4*(b : K)))*(m : K)^2) < 1 ∧
      p.valuation K (((b : K)/4)*(m : K)^2) < 1 := by
  let u := Units.mk0 (1/(4*(b : K))) (by simp [b.ne_zero])
  let v := Units.mk0 ((b : K)/4) (by simp [b.ne_zero])
  obtain ⟨m, hm⟩ := prescribe ha (fun p => 1+max 0 (max (-(p.ord u).toAdd) (-(p.ord v).toAdd)))
  refine ⟨m, fun p hp => ?_⟩
  change p.valuation K ((u : K)*_) < 1 ∧ p.valuation K ((v : K)*_) < 1
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ord_lt, ord_lt,
    map_mul (p.ord), map_mul (p.ord), map_pow (p.ord), toAdd_mul, toAdd_mul, pow_two, toAdd_mul, hm p hp]
  omega

theorem scale_est (p : Place K) {a m y : K} (h : p.valuation K (a*m^2) < 1)
    (hy : p.valuation K y ≤ p.valuation K m) : p.valuation K (a*y^2) < 1 := by
  rw [map_mul, map_pow] at h ⊢
  exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h

theorem ball_pair (p : Place K) :
    ∃ b c d m : Kˣ, ∀ x : K,
      (p.valuation K x ≤ p.valuation K m →
        ∃ y, testBall b c y ∧ testBall b d (x-y)) ∧
      ((∃ y, testBall b c y ∧ testBall b d (x-y)) → p.valuation K (x*m) ≤ 1) := by
  obtain ⟨b, hb, ho⟩ := positive_odd p
  obtain ⟨c, hc⟩ := nonsplit_at p b ho
  let A := {q : Place K | ¬LocalNorm q b c}
  have ha := finite_nonsplit b c
  obtain ⟨d, hd, hs⟩ := separate_nonsplit p b ho A ha
  have ht := finite_nonsplit b d
  obtain ⟨m, hm⟩ := ball_scale _ (ha.union ht) b
  have bound (z : Kˣ) (hz : ¬LocalNorm p b z) (x : K) (hx : testBall b z x) :
      p.valuation K (x*m) ≤ 1 := by
    by_contra! h
    have hn : x ≠ 0 := by intro e; simp [e] at h
    apply ball_large p b z hz x hn _ hx
    apply scale_est p (hm p (Or.inl hc)).2
    rw [map_inv₀, ← one_div, div_le_iff₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hn)), mul_comm]
    rw [map_mul] at h
    exact h.le
  refine ⟨b, c, d, m, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hi : x/(m : K) ∈ semi (A ∩ {q | ¬LocalNorm q b d}) := by
      intro q hq
      have eq : q = p := by_contra fun e => hq.2 (hs q hq.1 e)
      rw [eq, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr m.ne_zero))]
      exact hx
    obtain ⟨t, hu, hv⟩ := semi_split ha ht hi
    refine ⟨t*m, ball_small b c hb _ ?_, ball_small b d hb _ ?_⟩
    · intro q hq
      apply scale_est q (hm q (Or.inl hq)).1
      rw [map_mul]
      exact mul_le_of_le_one_left zero_le (hu q hq)
    · intro q hq
      apply scale_est q (hm q (Or.inr hq)).1
      rw [show x-t*m = (x/(m : K)-t)*m by field_simp, map_mul]
      exact mul_le_of_le_one_left zero_le (hv q hq)
  · rintro ⟨y, hy, hz⟩
    have he := ((p.valuation K).map_add _ _).trans (max_le (bound c hc _ hy) (bound d hd _ hz))
    rwa [← add_mul, add_sub_cancel] at he

#print axioms ball_pair

open MvPolynomial
theorem four_dioph (b c : K) (P : MvPolynomial (Bool ⊕ Fin 5) K)
    (f : Kˣ → K → K)
    (hp : ∀ (z : Kˣ) (x : K) (w : Fin 5 → K),
      aeval (Sum.elim (fun i : Bool => if i then (z : K) else x) w) P = f z x) :
    D2 (fun z x => Four (f z x) b c) := by
  obtain ⟨d, hd⟩ := nonsq K
  let U : Fin 5 → MvPolynomial (Bool ⊕ Fin 5) K := fun i => X (.inr i)
  refine ⟨Fin 5, inferInstance, pairEq d
    (P*U 0^2-(C b*U 1^2+C c*(U 2^2-C b*U 3^2)))
    ((U 0*U 4-1)*(U 1*U 4-1)*(U 2*U 4-1)*(U 3*U 4-1)), ?_⟩
  intro z x
  simp only [pair_zero hd, hp, U, map_mul, map_sub, map_one, map_add, map_pow, aeval_C,
    Algebra.algebraMap_self_apply, aeval_X, Sum.elim_inr, sub_eq_zero, mul_eq_zero]
  constructor
  · rintro ⟨t, y, u, v, hn, h⟩
    rcases hn with ht|hy|hu|hv
    · exact ⟨![t, y, u, v, t⁻¹], h, Or.inl (Or.inl (Or.inl (mul_inv_cancel₀ ht)))⟩
    · exact ⟨![t, y, u, v, y⁻¹], h, Or.inl (Or.inl (Or.inr (mul_inv_cancel₀ hy)))⟩
    · exact ⟨![t, y, u, v, u⁻¹], h, Or.inl (Or.inr (mul_inv_cancel₀ hu))⟩
    · exact ⟨![t, y, u, v, v⁻¹], h, Or.inr (mul_inv_cancel₀ hv)⟩
  · rintro ⟨w, h, hn⟩
    refine ⟨w 0, w 1, w 2, w 3, ?_, h⟩
    by_contra! e
    simp [e.1, e.2.1, e.2.2.1, e.2.2.2] at hn

theorem ball_dioph (b c : Kˣ) : D2 (fun (_ : Kˣ) x => testBall b c x) :=
  four_dioph (b : K) (c : K) (C (b : K) + X (.inl false)^2) (fun _ x => (b : K)+x^2)
    (by intros; simp)

omit [NumberField K] in
theorem D2.power_arg {P : Kˣ → K → Prop} (h : D2 P) (m : K) (n : ℕ) :
    D2 (fun z x => P z (m*x^n)) := by
  obtain ⟨W, hw, f, hf⟩ := h
  refine ⟨W, hw, plug f (X (.inl true)) (C m * X (.inl false)^n) Sum.inr, ?_⟩
  intro z x
  dsimp only
  rw [hf]
  simp only [plug_eval, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_self_apply, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false]

theorem valuation_dioph (p : Place K) :
    D2 (fun (_ : Kˣ) x => p.valuation K x ≤ 1) := by
  obtain ⟨b, c, d, m, h⟩ := ball_pair p
  let n := (2*(p.ord m).toAdd).toNat + 1
  let P := plusRel (fun (_ : Kˣ) x => testBall b c x) (fun _ x => testBall b d x)
  have he (z : Kˣ) (x : K) : p.valuation K x ≤ 1 ↔ P z ((m : K)*x^n) := by
    constructor
    · intro hx
      apply (h _).1
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)
    intro hx
    by_contra! hn
    have hu : x ≠ 0 := by intro e; simp [e] at hn
    let u := Units.mk0 _ hu
    have hv := (h _).2 hx
    have ht : p.valuation K ((m*u^n*m : Kˣ) : K) ≤ 1 := by
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
      exact hv
    have hl : (p.ord u).toAdd < 0 := lt_of_not_ge (fun e => hn.not_ge ((ord_le p u).mpr e))
    rw [ord_le, map_mul (p.ord), map_mul (p.ord), map_pow (p.ord), toAdd_mul, toAdd_mul, toAdd_pow] at ht
    have hn' : 2*(p.ord m).toAdd < (n : ℤ) := by unfold n; omega
    rw [nsmul_eq_mul] at ht
    nlinarith
  have eq : (fun (_ : Kˣ) x => p.valuation K x ≤ 1) =
      (fun z x => P z ((m : K)*x^n)) := funext fun z => funext fun x => propext (he z x)
  rw [eq]
  exact ((ball_dioph b c).plus (ball_dioph b d)).power_arg m n

#print axioms valuation_dioph

end EM18.Park
