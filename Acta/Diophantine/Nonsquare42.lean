import RayAll42

open NumberField IsDedekindDomain MvPolynomial
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

/-- The kernel records total positivity and the chosen local square classes. -/
theorem square_kernel_dioph {T : Finset (I K)} {a : Kˣ} (ha : GoodOutside T a)
    (ht : ∀ r ∈ T, r.IsPrime ∧ r ≠ ⊥) :
    D2 (fun z _ => signSquare T z = 1) := by
  simp_rw [signSquare_saturation ht]
  exact D2.squares (ray_kernel_dioph ha)

/-- A predicate constant on the fibres of a finite character is a finite
union of translates of its kernel. -/
theorem D2.fibres {G : Type} [Group G] [Finite G] (χ : Kˣ →* G)
    (hk : D2 (fun z _ => χ z = 1)) (U : Kˣ → Prop)
    (stable : ∀ x y, χ x = χ y → U y → U x) : D2 (fun z _ => U z) := by
  classical
  let B := {g : G // ∃ y : Kˣ, χ y = g ∧ U y}
  choose c hc using fun g : B => g.property
  have he (z : Kˣ) : U z ↔ ∃ g : B, χ (z / c g) = 1 := by
    constructor
    · intro hz
      let g : B := ⟨χ z, z, rfl, hz⟩
      exact ⟨g, by rw [map_div, (hc g).1]; exact div_self' _⟩
    · rintro ⟨g, hg⟩
      rw [map_div, div_eq_one] at hg
      exact stable _ _ hg (hc g).2
  simp_rw [he]
  exact D2.someFinite _ (fun g : B => hk.translate (c g))

/-- The kernel is positive at every real embedding, so negativity at some
embedding is constant on its cosets. This includes the totally imaginary case. -/
theorem negative_dioph (K : Type) [Field K] [NumberField K] :
    D2 (fun (x : Kˣ) _ => Negative x) := by
  obtain ⟨T, ha, ht⟩ := good_set (1 : Kˣ)
  apply D2.fibres (signSquare T) (square_kernel_dioph ha ht) Negative
  rintro x y he ⟨σ, hy⟩
  have h : signSquare T (x / y) = 1 := by rw [map_div, he, div_self']
  have hp := ((signSquare_one T _).mp h).1 σ
  refine ⟨σ, ?_⟩
  have hh := mul_neg_of_pos_of_neg hp hy
  rwa [← map_mul, ← Units.val_mul, div_mul_cancel] at hh

/-- An odd order becomes zero after division by one uniformizer and
multiplication by a suitable square. -/
theorem odd_place_dioph (p : Place K) :
    D2 (fun (x : Kˣ) _ => Odd (p.ord x).toAdd) := by
  obtain ⟨π, hπ⟩ := p.uniformizer
  have hu : D2 (fun (x : Kˣ) _ => p.ord x = 1) :=
    local_dioph p _ (fun _ h => h) (fun _ _ _ h _ => h)
  have he (x : Kˣ) : Odd (p.ord x).toAdd ↔ ∃ y : Kˣ, p.ord (x / π * y^2) = 1 := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨π ^ (-k), Multiplicative.toAdd.injective ?_⟩
      rw [map_mul, map_div, map_pow, map_zpow, hπ, pow_two, toAdd_mul, toAdd_div,
        toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_one, hk]
      simp
      omega
    · rintro ⟨y, hy⟩
      rw [map_mul, map_div, map_pow, hπ, pow_two] at hy
      have hh := congrArg Multiplicative.toAdd hy
      simp only [toAdd_mul, toAdd_div, toAdd_ofAdd, toAdd_one] at hh
      exact ⟨-(p.ord y).toAdd, by omega⟩
  simp_rw [he]
  exact hu.squares.translate π

theorem oddAt_dioph (S : Finset (I K)) :
    D2 (fun (x : Kˣ) _ => OddAt (places K) S x) := by
  have he (x : Kˣ) : OddAt (places K) S x ↔
      ∃ q : S, Odd ((places K q.val).v x).toAdd := by
    simp [OddAt]
  simp_rw [he]
  apply D2.someFinite (fun q : S => fun x _ => Odd ((places K q.val).v x).toAdd)
  intro q
  unfold places
  split <;> exact odd_place_dioph _

#print axioms negative_dioph
#print axioms oddAt_dioph

/-- Project out a unit coordinate. Its inverse is an additional witness. -/
theorem D2.project_unit {R : Kˣ → K → Prop} (h : D2 R) :
    D2 (fun (_ : Kˣ) j => ∃ z : Kˣ, R z j) := by
  obtain ⟨W, hw, f, hf⟩ := h
  obtain ⟨d, hd⟩ := nonsq K
  let Z : MvPolynomial (Bool ⊕ Bool ⊕ W) K := X (.inr (.inl true))
  let V : MvPolynomial (Bool ⊕ Bool ⊕ W) K := X (.inr (.inl false))
  let J : MvPolynomial (Bool ⊕ Bool ⊕ W) K := X (.inl false)
  refine ⟨Bool ⊕ W, inferInstance, pairEq d (Z * V - 1)
    (plug f Z J (fun w => .inr (.inr w))), ?_⟩
  intro x j
  simp only [pair_zero hd, plug_eval, Z, V, J, map_sub, map_mul, map_one, aeval_X,
    Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, ite_false, sub_eq_zero]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := (hf z j).mp hz
    exact ⟨Sum.elim (fun i => if i then (z : K) else (z : K)⁻¹) w,
      mul_inv_cancel₀ z.ne_zero, hw⟩
  · rintro ⟨w, hw, he⟩
    let z := Units.mk0 _ (left_ne_zero_of_mul_eq_one hw)
    exact ⟨z, (hf z j).mpr ⟨fun i => w (.inr i), he⟩⟩

/-- The third disjunct of Lemma 4.2, with the original intersection condition. -/
def parkWitness (S : Finset (I K)) (a b x : Kˣ) :=
  ∃ z ∈ Phi S a b, ∃ s : Kˣ, ∃ j : K, InIntersection (places K) (P S a b z) j ∧
    (x : K) = (a : K) * (s : K) ^ 2 * (1 + j)

theorem parkWitness_iff (S : Finset (I K)) (a b x : Kˣ) :
    parkWitness S a b x ↔
      ∃ y : Kˣ, ∃ z : Kˣ, JacGraph S a b z (((x / a * y^2 : Kˣ) : K) - 1) := by
  have hj (z : Kˣ) (hz : z ∈ Phi S a b) := intersection_jac (P S a b z)
    (fun _ h => ⟨h.1.1, h.1.2.1⟩) (supported S a b z hz).1
  constructor
  · rintro ⟨z, hz, s, j, hi, hx⟩
    refine ⟨s⁻¹, z, hz, (hj z hz _).mp ?_⟩
    have e : ((x / a * (s⁻¹)^2 : Kˣ) : K) - 1 = j := by
      rw [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val, hx]
      field_simp
      ring
    rwa [e]
  · rintro ⟨y, z, hz, h⟩
    refine ⟨z, hz, y⁻¹, _, (hj z hz _).mpr h, ?_⟩
    rw [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val, add_sub_cancel]
    field_simp

theorem parkWitness_dioph {S : Finset (I K)} {a b : Kˣ} (hj : D2 (JacGraph S a b)) :
    D2 (fun x _ => parkWitness S a b x) := by
  simp_rw [parkWitness_iff]
  have h : D2 (fun (t : Kˣ) _ => ∃ z : Kˣ, JacGraph S a b z ((t : K) - 1)) := by
    simpa only [div_one] using hj.project_unit.affine 1 1
  exact h.squares.translate a

#print axioms parkWitness_dioph

/-- The nonzero-coordinate version of the nonsquare predicate. -/
theorem nonsquare_units_dioph (K : Type) [Field K] [NumberField K] :
    D2 (fun (x : Kˣ) _ => ¬ ∃ y : K, y ^ 2 = (x : K)) := by
  obtain ⟨S, a, b, _, _, hj, he⟩ := lemma42_with_dioph K
  simp_rw [he]
  exact (negative_dioph K).or ((oddAt_dioph S).or (parkWitness_dioph hj))

#print axioms nonsquare_units_dioph

/-- Extend a predicate on units by false at zero. The first auxiliary
coordinate witnesses invertibility, and the remaining coordinates are
the witnesses from D2. -/
theorem D2.to_field {U : K → Prop} (h : D2 (fun (x : Kˣ) _ => U x)) (h0 : ¬ U 0) :
    ∃ n : ℕ, ∃ p : MvPolynomial (Fin 1 ⊕ Fin n) K,
      ∀ a : Fin 1 → K, U (a 0) ↔ ∃ z : Fin n → K, eval (Sum.elim a z) p = 0 := by
  classical
  obtain ⟨W, hw, f, hf⟩ := h
  obtain ⟨d, hd⟩ := nonsq K
  let := Fintype.ofFinite (Option W)
  let n := Fintype.card (Option W)
  let e : Option W ≃ Fin n := Fintype.equivFin _
  let A : MvPolynomial (Fin 1 ⊕ Fin n) K := X (.inl 0)
  let V : MvPolynomial (Fin 1 ⊕ Fin n) K := X (.inr (e none))
  let p := pairEq d (A * V - 1) (plug f A 0 (fun w => .inr (e (some w))))
  refine ⟨n, p, fun a => ?_⟩
  change U (a 0) ↔ ∃ z : Fin n → K, aeval (Sum.elim a z) p = 0
  simp only [p, pair_zero hd, A, V, plug_eval, aeval_X, map_zero, map_mul, map_one,
    map_sub, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  dsimp only at hf
  constructor
  · intro hu
    have hn : a 0 ≠ 0 := fun h => h0 (h ▸ hu)
    obtain ⟨w, hw⟩ := (hf (Units.mk0 _ hn) 0).mp hu
    let v : Option W → K := fun i => Option.elim i (a 0)⁻¹ w
    refine ⟨v ∘ e.symm, ?_, ?_⟩
    · simp [v, hn]
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply, v, Option.elim_some,
        Units.val_mk0] using hw
  · rintro ⟨z, hz, he⟩
    let x := Units.mk0 _ (left_ne_zero_of_mul_eq_one hz)
    exact (hf x 0).mpr ⟨fun i => z (e (some i)), he⟩

/-- Nonsquares in the entire field, in the single-polynomial format with
one free coordinate and a finite tuple of existential witnesses. -/
theorem nonsquares_diophantine (K : Type) [Field K] [NumberField K] :
    ∃ n : ℕ, ∃ p : MvPolynomial (Fin 1 ⊕ Fin n) K,
      ∀ a : Fin 1 → K, (¬ ∃ y : K, y ^ 2 = a 0) ↔
        ∃ z : Fin n → K, eval (Sum.elim a z) p = 0 :=
  D2.to_field (U := fun x => ¬ ∃ y : K, y ^ 2 = x) (nonsquare_units_dioph K)
    (fun h => h ⟨0, by simp⟩)

#print axioms nonsquares_diophantine

end EM18.Park
