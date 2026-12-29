import Bridge42
open NumberField IsDedekindDomain ClassFieldTheory
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem positive_odd (p : Place K) :
    ∃ b : Kˣ, (∀ σ : K →+* ℝ, 0 < σ b) ∧ Odd (p.ord b).toAdd := by
  obtain ⟨t, ht⟩ := prescribe (Set.finite_singleton p) (fun _ => -1)
  obtain ⟨n, hn, hi⟩ := clear_den (t : K)
  have he := adjust_val p (hi p) (by rw [← not_le, ord_le, ht p rfl]; decide)
  have hu : adjust n (t : K) ≠ 0 := by
    intro e
    rw [e, map_zero] at he
    exact (map_ne_zero _ |>.mpr t.ne_zero) he.symm
  let b := Units.mk0 _ hu
  have hb : p.ord (b/t) = 1 := by
    apply (p.ord_one _).mpr
    rw [Units.val_div_eq_div_val, map_div₀, show p.valuation K b = p.valuation K t from he, div_self ((map_ne_zero _).mpr t.ne_zero)]
  rw [map_div, div_eq_one] at hb
  exact ⟨b, adjust_pos n hn _, by rw [hb, ht p rfl]; exact ⟨-1, by decide⟩⟩

theorem local_close (p : Place K) (x : p.adicCompletion K)
    (hx : Valued.v ((x-1)/4) < 1) : IsSquare x := by
  let R := p.adicCompletionIntegers K
  let : CharZero (p.adicCompletion K) := charZero_of_injective_algebraMap (emb p).injective
  let : IsAdicComplete (IsLocalRing.maximalIdeal R) R :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
  let a : R := ⟨(x-1)/4, hx.le⟩
  have hm : a ∈ IsLocalRing.maximalIdeal R :=
    (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr hx
  have h := (hensel_four _ a hm).map R.subtype
  rw [map_add, map_one, map_mul, map_ofNat] at h
  convert h using 1
  change x = 1+4*((x-1)/4)
  ring

theorem approx_class (p : Place K) (z : (p.adicCompletion K)ˣ) :
    ∃ t : Kˣ, IsSquare (emb p t / z) := by
  let F := p.adicCompletion K
  let : CharZero F := charZero_of_injective_algebraMap (emb p).injective
  obtain ⟨w, hw⟩ := p.uniformizer
  let g : F → F := fun t => ((t/z-1)/4)/emb p w
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨t, ht⟩ := (p.denseRange_algebraMap K).exists_mem_open
    (((Valued.isOpen_valuationSubring F).preimage hg).inter
      (isOpen_ne_fun continuous_id (continuous_const (y := (0 : F)))))
    ⟨z, by change Valued.v (g z) ≤ 1; simp [g, z.ne_zero], z.ne_zero⟩
  have hn : emb p t ≠ 0 := ht.2
  refine ⟨Units.mk0 t ((map_ne_zero _).mp hn), local_close p _ ?_⟩
  have hv : Valued.v (((emb p t/z-1)/4)/emb p w) ≤ 1 := ht.1
  rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr
    ((map_ne_zero _).mpr w.ne_zero)))] at hv
  apply hv.trans_lt
  change Valued.v ((w : K) : p.adicCompletion K) < 1
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ord_lt, hw]
  exact one_pos

theorem odd_nonsquare (p : Place K) (b : Kˣ) (hb : Odd (p.ord b).toAdd) :
    ¬ IsSquare (emb p b) := by
  rintro ⟨x, hx⟩
  have hn : x ≠ 0 := fun e => (map_ne_zero _).mpr b.ne_zero (by rw [hx, e, zero_mul])
  obtain ⟨w, hw⟩ := p.uniformizer
  let g := fun t : p.adicCompletion K => (t/x-1)/emb p w
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨t, ht⟩ := (p.denseRange_algebraMap K).exists_mem_open
    ((Valued.isOpen_valuationSubring _).preimage hg)
    ⟨x, by change Valued.v (g x) ≤ 1; simp [g, hn]⟩
  have hv : Valued.v ((emb p t/x-1)/emb p w) ≤ 1 := ht
  rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr
    ((map_ne_zero _).mpr w.ne_zero)))] at hv
  have hl : Valued.v (emb p t/x-1) < Valued.v (1 : p.adicCompletion K) := hv.trans_lt (by
    rw [map_one]
    change Valued.v ((w : K) : p.adicCompletion K) < 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ord_lt, hw]; exact one_pos)
  have he := Valued.v.map_eq_of_sub_lt hl
  rw [map_one, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr hn)] at he
  have eq : p.valuation K t ^ 2 = p.valuation K b := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := p) (b : K)]
    change Valued.v (emb p t)^2 = Valued.v (emb p b)
    rw [he, hx, map_mul, pow_two]
  exact val_parity p b hb t 1 (by intro e; simp [e] at eq; exact ((map_ne_zero _).mpr b.ne_zero) eq.symm) (by simpa using eq)

theorem nonsplit_at (p : Place K) (b : Kˣ) (hb : Odd (p.ord b).toAdd) :
    ∃ c : Kˣ, ¬ LocalNorm p b c := by
  obtain ⟨B, hB, _⟩ := exists_globalHilbertPairingFamily_productFormula K 2 (mu_two K)
  let F := p.adicCompletion K
  let i := Units.map (emb p).toMonoidHom
  let q := powerClass F 2
  have hn : q (i b) ≠ 1 := fun e => odd_nonsquare p b hb ((squareClass_one p b).mp e)
  by_contra! h
  apply hn
  apply (hB p).2.2.1.1
  intro u
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (powMonoidHom 2 : Fˣ →* Fˣ).range u
  obtain ⟨t, x, hx⟩ := approx_class p z
  have he : q (i t) = q z := by
    rw [← div_eq_one, ← map_div]
    change QuotientGroup.mk (i t / z) = (1 : LocalClasses p)
    rw [QuotientGroup.eq_one_iff]
    have hn' : x ≠ 0 := by
      intro e
      exact div_ne_zero ((map_ne_zero _).mpr t.ne_zero) z.ne_zero (by rw [hx, e, zero_mul])
    refine ⟨Units.mk0 x hn', Units.ext ?_⟩
    change ((Units.mk0 x hn' ^ 2 : Fˣ) : F) = ((i t/z : Fˣ) : F)
    rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, pow_two]
    exact hx.symm
  change B p (q (i b)) (q z) = 1
  rw [← he]
  exact ((hB p).2.2.2 (i b) (i t)).mpr ((kummer_two_iff _ _).mpr (h t))

#print axioms nonsplit_at

theorem match_classes (A : Set (Place K)) (ha : A.Finite) (p : Place K) (hp : p ∈ A)
    (u : Place K → Kˣ) : ∃ t : Kˣ, ∀ q ∈ A, IsSquare (emb q t / emb q (u q)) := by
  let P (q : Place K) (t : K) := t ≠ 0 ∧ IsSquare (emb q t / emb q (u q))
  have hl (q : Place K) (_ : q ∈ A) : ∃ a : K, ∃ m : Kˣ, ∀ t : K,
      q.valuation K ((t-a)/(m : K)) ≤ 1 → P q t := by
    obtain ⟨w, hw⟩ := q.uniformizer
    let m := Units.mk0 (4*(u q : K)*w) (mul_ne_zero (mul_ne_zero (by norm_num) (u q).ne_zero) w.ne_zero)
    refine ⟨u q, m, fun t ht => ?_⟩
    change q.valuation K ((t-u q)/(4*(u q : K)*w)) ≤ 1 at ht
    rw [show (t-u q)/(4*(u q : K)*w) = ((t/u q-1)/4)/w by field_simp,
      map_div₀, div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr w.ne_zero))] at ht
    have hh := ht.trans_lt ((ord_lt q w).mpr (by rw [hw]; exact one_pos))
    refine ⟨?_, by rw [← map_div₀]; exact close_square q _ hh⟩
    intro e
    have h4 : q.valuation K 4 ≤ 1 := by simpa only [map_ofNat] using q.valuation_le_one (4 : 𝓞 K)
    rw [e, zero_div, zero_sub, map_div₀, Valuation.map_neg, map_one,
      div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (by norm_num)))] at hh
    exact hh.not_ge h4
  obtain ⟨t, ht⟩ := patch_local A ha P hl
  exact ⟨Units.mk0 t (ht p hp).1, fun q hq => (ht q hq).2⟩

theorem separate_nonsplit (p : Place K) (b : Kˣ) (hb : Odd (p.ord b).toAdd)
    (A : Set (Place K)) (ha : A.Finite) :
    ∃ c : Kˣ, ¬ LocalNorm p b c ∧ ∀ q ∈ A, q ≠ p → LocalNorm q b c := by
  classical
  obtain ⟨z, hz⟩ := nonsplit_at p b hb
  obtain ⟨c, hc⟩ := match_classes _ (ha.insert p) p (Set.mem_insert _ _)
    (fun q => if q = p then z else 1)
  refine ⟨c, ?_, ?_⟩
  · have hs := hc p (Set.mem_insert _ _)
    rw [ite_eq_left rfl] at hs
    obtain ⟨r, hr⟩ := hs
    have hn : r ≠ 0 := by
      intro e
      exact div_ne_zero ((map_ne_zero _).mpr c.ne_zero) ((map_ne_zero _).mpr z.ne_zero)
        (by rw [hr, e, zero_mul])
    rw [div_eq_iff ((map_ne_zero _).mpr z.ne_zero)] at hr
    rintro ⟨x, y, h⟩
    apply hz
    refine ⟨x/r, y/r, ?_⟩
    rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, ← h, hr, pow_two r]
    field_simp
  · intro q hq ne
    have hs := hc q (Set.mem_insert_of_mem _ hq)
    rw [ite_eq_right ne, Units.val_one, map_one, div_one] at hs
    obtain ⟨r, hr⟩ := hs
    exact ⟨r, 0, by simp [pow_two, hr]⟩

theorem finite_nonsplit (b c : Kˣ) : {p : Place K | ¬LocalNorm p b c}.Finite := by
  obtain ⟨S, hS⟩ := reduction_data (model K) b
  have ht := ((S.finite_toSet.union (finite_support c)).union (finite_divisors (2 : 𝓞 K) (by norm_num))).preimage
    HeightOneSpectrum.asIdeal_injective.injOn
  apply ht.subset
  intro p hp
  by_contra hn
  have hs : p.asIdeal ∉ S := fun h => hn (Or.inl (Or.inl h))
  have hg := hS p.asIdeal hs p.isPrime p.ne_bot
  rw [places_eq] at hg
  apply hp
  apply split_local hs hg.1
  · exact fun e => hn (Or.inr ⟨p.isPrime, p.ne_bot, e⟩)
  · exact fun h => hn (Or.inl (Or.inr h.1))

#print axioms separate_nonsplit
#print axioms finite_nonsplit

end EM18.Park
