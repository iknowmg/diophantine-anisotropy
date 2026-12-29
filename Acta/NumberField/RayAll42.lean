import Congruence42
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

/-- Saturation of a Diophantine predicate by global squares. -/
theorem D2.squares {U : Kˣ → Prop} (h : D2 (fun z _ => U z)) :
    D2 (fun z _ => ∃ y : Kˣ, U (z*y^2)) := by
  obtain ⟨W, hw, f, hf⟩ := h
  obtain ⟨d, hd⟩ := nonsq K
  let Z : MvPolynomial (Bool ⊕ Bool ⊕ W) K := X (.inl true)
  let A : MvPolynomial (Bool ⊕ Bool ⊕ W) K := X (.inl false)
  let Y : MvPolynomial (Bool ⊕ Bool ⊕ W) K := X (.inr (.inl true))
  let V : MvPolynomial (Bool ⊕ Bool ⊕ W) K := X (.inr (.inl false))
  refine ⟨Bool ⊕ W, inferInstance, pairEq d (Y*V-1)
    (plug f (Z*Y^2) A (fun w => .inr (.inr w))), ?_⟩
  intro z x
  dsimp only at hf ⊢
  simp only [pair_zero hd, plug_eval, Y, V, Z, A, map_sub, map_one, map_mul, map_pow, aeval_X,
    Sum.elim_inr, Sum.elim_inl, ite_true, Bool.false_eq_true, ite_false, sub_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (hf _ x).mp hy
    rw [Units.val_mul, Units.val_pow_eq_pow_val] at hw
    exact ⟨Sum.elim (fun i => if i then (y : K) else (y : K)⁻¹) w, mul_inv_cancel₀ y.ne_zero, hw⟩
  · rintro ⟨w, hw, he⟩
    let y := Units.mk0 _ (left_ne_zero_of_mul_eq_one hw)
    refine ⟨y, (hf _ x).mpr ⟨fun i => w (.inr i), ?_⟩⟩
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact he

theorem good_set (a : Kˣ) : ∃ T : Finset (I K), GoodOutside T a ∧
    ∀ r ∈ T, r.IsPrime ∧ r ≠ ⊥ := by
  classical
  obtain ⟨U, hU⟩ := reduction_data (model K) a
  let T := (U ∪ (finite_divisors (2 : 𝓞 K) (by norm_num)).toFinset).filter
    (fun r => r.IsPrime ∧ r ≠ ⊥)
  refine ⟨T, ?_, fun _ h => (Finset.mem_filter.mp h).2⟩
  intro r hp hn h
  have he : r ∉ U := fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ e, hp, hn⟩)
  refine ⟨(hU _ he hp hn).1, fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, hp, hn⟩)⟩
  exact (finite_divisors (2 : 𝓞 K) (by norm_num)).mem_toFinset.mpr ⟨hp, hn, e⟩

theorem signSquare_saturation {T : Finset (I K)} (ht : ∀ r ∈ T, r.IsPrime ∧ r ≠ ⊥)
    (z : Kˣ) : signSquare T z = 1 ↔
      ∃ y : Kˣ, ∃ u ∈ (rayMap T).ker, u.val = z*y^2 := by
  have square (y : Kˣ) : signSquare T (y^2) = 1 := by
    apply (signSquare_one T _).mpr
    rw [Units.val_pow_eq_pow_val]
    exact ⟨fun σ => by rw [map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero _).mpr y.ne_zero),
      fun p _ => by rw [map_pow]; exact ⟨_, pow_two _⟩⟩
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := prescribe (T.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn)
      (fun p => -((p.ord z).toAdd / 2))
    have hu : z*y^2 ∈ atUnits T := by
      intro r hr
      let p : Place K := ⟨r, (ht r hr).1, (ht r hr).2⟩
      have hn : ¬Odd (p.ord z).toAdd := fun e =>
        odd_nonsquare p z e (((signSquare_one T z).mp hz).2 p hr)
      rw [Int.not_odd_iff_even] at hn
      obtain ⟨k, hk⟩ := hn
      rw [show places K r = p.data from places_eq p]
      change p.ord (z*y^2) = 1
      apply Multiplicative.toAdd.injective
      rw [map_mul, map_pow, pow_two, toAdd_mul, toAdd_mul, hy p hr, toAdd_one]
      omega
    refine ⟨y, ⟨_, hu⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
    change signSquare T (z*y^2) = 1
    rw [map_mul, hz, square, one_mul]
  · rintro ⟨y, u, hu, he⟩
    have hh : signSquare T u.val = 1 := MonoidHom.mem_ker.mp hu
    rwa [he, map_mul, square, mul_one] at hh

/-- The ray test is Diophantine for arbitrary S and a. The auxiliary T
contains all dyadic primes and the support of a. -/
theorem rayTest_dioph (S : Finset (I K)) (a : Kˣ) :
    D2 (fun z _ => rayTest S a z) := by
  obtain ⟨T, ha, ht⟩ := good_set a
  let χ := (signSquare T).comp (atUnits S).subtype
  apply ray_from_congruence S a χ
  · intro u hu
    obtain ⟨y, v, hv, he⟩ := (signSquare_saturation ht u.val).mp (MonoidHom.mem_ker.mp hu)
    obtain ⟨hr, hs⟩ := (signSquare_one T v.val).mp (MonoidHom.mem_ker.mp hv)
    have h := symbol_trivial ha v.property hr hs
    have hsq : symbol a (y^2) = 1 := by
      have hh : OddSupport (y^2) = ∅ := by
        ext r
        simp only [OddSupport, Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
        intro e
        have hodd := e.2.2
        rw [map_pow, pow_two, toAdd_mul] at hodd
        exact (Int.not_odd_iff_even.mpr ⟨_, rfl⟩) hodd
      exact (symbol_prod a (y^2) ∅ (by simp [hh])).trans (Finset.prod_empty)
    rwa [he, symbol_mul, hsq, mul_one] at h
  · have eq (z : Kˣ) : (∃ u ∈ χ.ker, u.val = z) ↔ z ∈ atUnits S ∧
        ∃ y : Kˣ, ∃ v ∈ (rayMap T).ker, v.val = z*y^2 := by
      rw [← signSquare_saturation ht]
      exact ⟨fun ⟨u, hu, he⟩ => he ▸ And.intro u.property (MonoidHom.mem_ker.mp hu),
        fun ⟨hz, h⟩ => ⟨⟨z, hz⟩, MonoidHom.mem_ker.mpr h, rfl⟩⟩
    simp_rw [eq]
    exact (at_units_dioph S).and (D2.squares (ray_kernel_dioph ha))

/-- One parameter family simultaneously satisfies the arithmetic and
Diophantine assertions used in Lemma 4.2. -/
theorem lemma42_with_dioph (K : Type) [Field K] [NumberField K] :
    ∃ (S : Finset (I K)) (a b : Kˣ),
      D2 (fun z _ => rayTest S a z) ∧ D2 (fun z _ => z ∈ Phi S a b) ∧
      D2 (JacGraph S a b) ∧ ∀ x : Kˣ,
      (¬ ∃ y : K, y ^ 2 = (x : K)) ↔ Negative x ∨ OddAt (places K) S x ∨
      ∃ z ∈ Phi S a b, ∃ s : Kˣ, ∃ j : K, InIntersection (places K) (P S a b z) j ∧
        (x : K) = (a : K) * (s : K) ^ 2 * (1 + j) := by
  obtain ⟨M, S, a, b, rep, aux, bad, ha, hb, sep⟩ := setup_good K
  obtain ⟨phi, jac⟩ := park_dioph ha hb
  exact ⟨S, a, b, rayTest_dioph S a, phi, jac, lemma42_without_kummer (places K) S a b
    (Phi S a b) (P S a b) (model K) sep (supported S a b) (encode rep aux bad)⟩

#print axioms signSquare_saturation
#print axioms rayTest_dioph
#print axioms lemma42_with_dioph

end EM18.Park
