import Ball42
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem real_four {z : Kˣ} (h : Four (-(z : K)) (-1) (-1)) (σ : K →+* ℝ) :
    0 < σ z := by
  obtain ⟨t, y, u, v, hn, he⟩ := four_map σ h
  rw [map_neg, map_neg, map_one] at he
  by_contra! hle
  have hnz := lt_of_le_of_ne hle ((map_ne_zero _).mpr z.ne_zero)
  have ht := mul_nonneg (neg_pos.mpr hnz).le (sq_nonneg t)
  have hh : -(σ z)*t^2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg u, sq_nonneg v]
  have tz : t = 0 := by simpa [hnz.ne] using hh
  rw [hh] at he
  rcases hn with h|h|h|h
  · exact h tz
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg u, sq_nonneg v]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y, sq_nonneg v]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y, sq_nonneg u]

omit [NumberField K] in
theorem four_neg_square {x : K} (h : IsSquare x) : Four (-x) (-1) (-1) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨1, y, 0, 0, Or.inl one_ne_zero, by ring⟩

theorem positive_four {S : Finset (I K)} {a z : Kˣ} (ha : GoodOutside S a)
    (hr : ∀ σ : K →+* ℝ, 0 < σ z)
    (hs : ∀ p : Place K, p.asIdeal ∈ S → IsSquare (emb p z)) :
    Four (-(z : K)) (-1) (-1) := by
  apply four_lg (neg_ne_zero.mpr z.ne_zero) (by simp) (by simp)
  · intro σ
    rw [map_neg, map_neg, map_one]
    exact four_neg_square (Real.isSquare_iff.mpr (hr σ).le)
  · intro σ
    rw [map_neg, map_neg, map_one]
    exact four_neg_square (Complex.isSquare _)
  intro p
  by_cases hp : p.asIdeal ∈ S
  · rw [map_neg, map_neg, map_one]
    exact four_neg_square (hs p hp)
  obtain ⟨f, sur, ker⟩ := residue_map p
  have hu : p.ord (-1) = 1 := (p.ord_one _).mpr (by simp)
  have he := even_norm f sur ker (two_res (ha _ p.isPrime p.ne_bot hp).2) (-1) (-1) hu
    (by rw [hu, toAdd_one]; exact ⟨0, rfl⟩)
  exact four_of_norm ((map_ne_zero _).mpr (by simp)) he

open MvPolynomial in
theorem real_four_dioph : D2 (fun (z : Kˣ) _ => Four (-(z : K)) (-1) (-1)) :=
  four_dioph (-1 : K) (-1) (-X (.inl true)) (fun z _ => -(z : K)) (by intros; simp)


theorem val_chain (p : Place K) {x y z d : K}
    (h : p.valuation K (x-y) ≤ p.valuation K d)
    (k : p.valuation K (y-z) ≤ p.valuation K d) :
    p.valuation K (x-z) ≤ p.valuation K d := by
  rw [← sub_add_sub_cancel x y z]
  exact ((p.valuation K).map_add _ _).trans (max_le h k)

theorem local_cover (p : Place K) (P : Kˣ → Prop) (hP : ∀ z, P z → p.ord z = 1)
    (d : 𝓞 K) (hd : d ≠ 0) :
    ∃ C : Finset Kˣ, (∀ c ∈ C, P c) ∧ ∀ z : Kˣ, P z →
      ∃ c ∈ C, p.valuation K ((z : K)-c) ≤ p.valuation K d := by
  classical
  let J := Ideal.span ({d} : Set (𝓞 K))
  let : Finite (𝓞 K ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot _
    (mt Ideal.span_singleton_eq_bot.mp hd)
  let U := {z : Kˣ // P z}
  have hn : (d : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp hd
  let γ := Units.mk0 _ ((map_ne_zero (p.valuation K)).mpr hn)
  choose r hr using fun z : U => p.exists_valuation_sub_lt_of_integer
    ((p.ord_one z.val).mp (hP _ z.property)).le γ
  let g (z : U) := Ideal.Quotient.mk J (r z)
  choose f hf using fun t : Set.range g => t.property
  have hf' := Set.finite_range (fun t => (f t).val)
  let C := hf'.toFinset
  refine ⟨C, ?_, ?_⟩
  · intro c hc
    obtain ⟨t, rfl⟩ := hf'.mem_toFinset.mp hc
    exact (f t).property
  intro z hz
  let u : U := ⟨z, hz⟩
  let v := f ⟨g u, u, rfl⟩
  refine ⟨v.val, hf'.mem_toFinset.mpr ⟨⟨g u, u, rfl⟩, rfl⟩, ?_⟩
  have he : g u = g v := (hf ⟨g u, u, rfl⟩).symm
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  apply val_chain p (y := (r u : K))
  · rw [Valuation.map_sub_swap]; exact (hr u).le
  apply val_chain p (y := (r v : K)) _ (hr v).le
  change p.valuation K (algebraMap (𝓞 K) K (r u) - algebraMap (𝓞 K) K (r v)) ≤ _
  rw [← map_sub, hw, map_mul (algebraMap (𝓞 K) K), map_mul]
  exact mul_le_of_le_one_right zero_le (p.valuation_le_one w)

theorem local_dioph (p : Place K) (P : Kˣ → Prop) (hP : ∀ z, P z → p.ord z = 1)
    (stable : ∀ z c : Kˣ, P c → p.ord z = 1 → IsSquare (emb p z / emb p c) → P z) :
    D2 (fun z _ => P z) := by
  classical
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
  let d : 𝓞 K := 4*w
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) hn
  have hd' : (d : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp hd
  obtain ⟨C, hC, cover⟩ := local_cover p P hP d hd
  have he (z : Kˣ) : P z ↔ ∃ c : C, p.valuation K (((z : K)-c.val)/(d : K)) ≤ 1 := by
    constructor
    · intro hz
      obtain ⟨c, hc, h⟩ := cover z hz
      exact ⟨⟨c, hc⟩, by rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hd'))]; exact h⟩
    rintro ⟨c, h⟩
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hd'))] at h
    have hc := hC _ c.property
    have hu := (p.ord_one _).mp (hP _ hc)
    have h4 : p.valuation K 4 ≤ 1 := by simpa only [map_ofNat] using p.valuation_le_one (4 : 𝓞 K)
    have hl : p.valuation K (d : K) < p.valuation K 4 := by
      change p.valuation K (algebraMap (𝓞 K) K (4*w)) < _
      rw [map_mul (algebraMap (𝓞 K) K), map_ofNat, map_mul]
      simpa using mul_lt_mul_of_pos_left ((p.valuation_lt_one_iff_mem (K := K) w).mpr hw)
        (zero_lt_iff.mpr ((map_ne_zero (p.valuation K)).mpr (by norm_num : (4 : K) ≠ 0)))
    have hh := h.trans_lt hl
    apply stable z c.val hc
    · apply (p.ord_one _).mpr
      exact ((p.valuation K).map_eq_of_sub_lt (hu.symm ▸ hh.trans_le h4 :
        p.valuation K ((z : K)-c.val) < p.valuation K c.val)).trans hu
    rw [← map_div₀]
    apply close_square
    rw [div_sub_one c.val.ne_zero, map_div₀, map_div₀, hu, div_one,
      div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (by norm_num)))]
    exact hh
  simp_rw [he]
  exact D2.someFinite _ (fun c : C => (valuation_dioph p).affine c.val d)

#print axioms local_dioph
#print axioms real_four
#print axioms positive_four

theorem at_units_dioph (S : Finset (I K)) : D2 (fun (z : Kˣ) _ => z ∈ atUnits S) := by
  have he (z : Kˣ) : z ∈ atUnits S ↔ ∀ r : S, (places K r.val).v z = 1 :=
    ⟨fun h r => h _ r.property, fun h r hr => h ⟨r, hr⟩⟩
  simp_rw [he]
  apply D2.allFinite (fun r : S => fun z _ => (places K r.val).v z = 1)
  intro r
  unfold places
  split <;> exact local_dioph _ (fun z => _ = 1) (fun _ h => h) (fun _ _ _ h _ => h)

theorem local_square_dioph (p : Place K) :
    D2 (fun (z : Kˣ) _ => p.ord z = 1 ∧ IsSquare (emb p z)) := by
  apply local_dioph p _ (fun _ h => h.1)
  intro z c hc hz hs
  have he := hs.mul hc.2
  rw [div_mul_cancel₀ _ ((map_ne_zero _).mpr c.ne_zero)] at he
  exact ⟨hz, he⟩

/-- Sign and square classes restricted to elements of order zero on S. -/
def rayMap (S : Finset (I K)) : atUnits S →* SignSquareGroup S :=
  (signSquare S).comp (atUnits S).subtype

theorem ray_kernel_dioph {S : Finset (I K)} {a : Kˣ} (ha : GoodOutside S a) :
    D2 (fun z _ => ∃ u ∈ (rayMap S).ker, u.val = z) := by
  let : Finite (BadPlaces S) :=
    (S.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn).to_subtype
  have he (z : Kˣ) : (∃ u ∈ (rayMap S).ker, u.val = z) ↔
      z ∈ atUnits S ∧ Four (-(z : K)) (-1) (-1) ∧
        ∀ p : BadPlaces S, p.val.ord z = 1 ∧ IsSquare (emb p.val z) := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hr, hs⟩ := (signSquare_one S u.val).mp (MonoidHom.mem_ker.mp hu)
      refine ⟨u.property, positive_four ha hr hs, fun p => ⟨?_, hs _ p.property⟩⟩
      have hh := u.property _ p.property
      rw [places_eq] at hh
      exact hh
    · rintro ⟨hz, hr, hs⟩
      exact ⟨⟨z, hz⟩, MonoidHom.mem_ker.mpr ((signSquare_one S z).mpr
        ⟨real_four hr, fun p hp => (hs ⟨p, hp⟩).2⟩), rfl⟩
  simp_rw [he]
  exact (at_units_dioph S).and (real_four_dioph.and
    (D2.allFinite _ (fun p : BadPlaces S => local_square_dioph p.val)))

theorem ray_dioph {S : Finset (I K)} {a : Kˣ} (ha : GoodOutside S a) :
    D2 (fun z _ => rayTest S a z) := by
  apply ray_from_congruence S a (rayMap S) _ (ray_kernel_dioph ha)
  intro u hu
  obtain ⟨hr, hs⟩ := (signSquare_one S u.val).mp (MonoidHom.mem_ker.mp hu)
  exact symbol_trivial ha u.property hr hs

theorem park_dioph {S : Finset (I K)} {a b : Kˣ}
    (ha : GoodOutside S a) (hb : GoodOutside S b) :
    D2 (fun z _ => z ∈ Phi S a b) ∧ D2 (JacGraph S a b) :=
  park_from_ray ha hb (ray_dioph ha)

#print axioms at_units_dioph
#print axioms ray_kernel_dioph
#print axioms ray_dioph
#print axioms park_dioph

end EM18.Park
