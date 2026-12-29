import Twist42
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
variable {G : Type} [Group G]

theorem clear_den (t : K) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p : Place K, p.valuation K (n*t) ≤ 1 := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (𝓞 K) t
  have hn := nonZeroDivisors.ne_zero hb
  let J := Ideal.span ({b} : Set (𝓞 K))
  refine ⟨J.absNorm,by rw [Ne,Ideal.absNorm_eq_zero_iff]; exact mt Ideal.span_singleton_eq_bot.mp hn,?_⟩
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp J.absNorm_mem
  intro p
  have he := congrArg (algebraMap (𝓞 K) K) hu
  rw [map_natCast,map_mul] at he
  rw [← h,he]
  have hb' : (b : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp hn
  convert p.valuation_le_one (u*a) using 2
  change (b : K) * u * ((a : K)/b) = (u : K)*a
  field_simp

def adjust (n : ℕ) (t : K) : K := 1 + (n*t)^2 + t

theorem adjust_pos (n : ℕ) (hn : n ≠ 0) (t : K) (σ : K →+* ℝ) :
    0 < σ (adjust n t) := by
  simp only [adjust,map_add,map_one,map_pow,map_mul,map_natCast]
  have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (n : ℝ)^2 by nlinarith)
    (sq_nonneg (σ t)),sq_nonneg (σ t + 1)]

theorem adjust_val {t : K} {n : ℕ} (p : Place K)
    (hn : p.valuation K (n*t) ≤ 1) (ht : 1 < p.valuation K t) :
    p.valuation K (adjust n t) = p.valuation K t := by
  apply (p.valuation K).map_add_eq_of_lt_right
  apply lt_of_le_of_lt _ ht
  apply ((p.valuation K).map_add _ _).trans
  rw [map_one,map_pow]
  exact max_le le_rfl (pow_le_one₀ zero_le hn)

def OpenAtS (S : Finset (I K)) (χ : Kˣ →* G) :=
  ∃ m : Kˣ, ∀ u : Kˣ, (∀ σ : K →+* ℝ, 0 < σ u) →
    (∀ p : Place K, p.asIdeal ∈ S → p.valuation K ((u : K)-1) ≤
      p.valuation K m) → χ u = 1


theorem kernel_negative {S : Finset (I K)} {χ : Kˣ →* G} (hop : OpenAtS S χ)
    {F : Set (Place K)} (hf : F.Finite) (hne : F.Nonempty)
    (hs : ∀ p ∈ F, p.asIdeal ∉ S) (f : Place K → ℤ) (neg : ∀ p ∈ F, f p < 0) :
    ∃ u ∈ χ.ker, ∀ p ∈ F, (p.ord u).toAdd = f p := by
  classical
  obtain ⟨m,hm⟩ := hop
  have ht := S.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn
  obtain ⟨t,h⟩ := prescribe (hf.union ht) (fun p =>
    if p ∈ F then f p else max 0 (p.ord m).toAdd)
  obtain ⟨n,hn,hi⟩ := clear_den (t : K)
  have he : ∀ p ∈ F, p.valuation K (adjust n (t : K)) = p.valuation K t := by
    intro p hp
    apply adjust_val p (hi p)
    rw [← not_le,ord_le,h p (Or.inl hp),ite_eq_left hp]
    exact not_le.mpr (neg p hp)
  obtain ⟨q,hq⟩ := hne
  have hu : adjust n (t : K) ≠ 0 := by
    intro e
    have hh := he q hq
    rw [e,map_zero] at hh
    exact (map_ne_zero _ |>.mpr t.ne_zero) hh.symm
  let u := Units.mk0 _ hu
  refine ⟨u,MonoidHom.mem_ker.mpr (hm u (adjust_pos n hn (t : K)) ?_),?_⟩
  · intro p hp
    have ht' := h p (Or.inr hp)
    rw [ite_eq_right (fun hpf => hs p hpf hp)] at ht'
    have h1 : p.valuation K t ≤ 1 := by rw [ord_le,ht']; exact le_max_left _ _
    have h2 : p.valuation K t ≤ p.valuation K m := by
      have hh : p.valuation K (↑(t/m) : K) ≤ 1 := by
        rw [ord_le,map_div,toAdd_div,ht']
        omega
      rw [Units.val_div_eq_div_val,map_div₀,div_le_one₀
        (zero_lt_iff.mpr ((map_ne_zero _).mpr m.ne_zero))] at hh
      exact hh
    change p.valuation K (adjust n (t : K) - 1) ≤ _
    rw [adjust,show 1 + ((n : K)*t)^2 + (t : K) - 1 = ((n : K)*t)^2 + (t : K) by ring]
    apply ((p.valuation K).map_add _ _).trans
    apply max_le _ h2
    have hnat : p.valuation K (n : K) ≤ 1 := by
      simpa using p.valuation_le_one (n : 𝓞 K)
    have hl : p.valuation K ((n : K)*t) ≤ p.valuation K t := by
      rw [map_mul]
      exact mul_le_of_le_one_left zero_le hnat
    rw [map_pow,pow_two]
    exact (mul_le_of_le_one_left zero_le (hi p)).trans (hl.trans h2)
  · intro p hp
    have hh : p.ord (u/t) = 1 := by
      rw [p.ord_one,Units.val_div_eq_div_val,map_div₀]
      change p.valuation K (adjust n (t : K)) / _ = _
      rw [he p hp,div_self ((map_ne_zero _).mpr t.ne_zero)]
    rw [map_div,div_eq_one] at hh
    rw [hh,h p (Or.inl hp),ite_eq_left hp]


theorem avoidance {S : Finset (I K)} {χ : Kˣ →* G} (sur : Function.Surjective χ)
    (hop : OpenAtS S χ) : ClassAvoidance S χ := by
  intro g F hf
  obtain ⟨d,rfl⟩ := sur g
  let T := {p ∈ F | p.asIdeal ∉ S}
  have ht : T.Finite := hf.subset (fun _ h => h.1)
  by_cases he : T.Nonempty
  · let f := fun p : Place K => (p.ord d).toAdd
    let m := fun p => max (f p) 0 + 1
    have hh := kernel_negative hop ht he (fun _ h => h.2)
    obtain ⟨u,hu,h1⟩ := hh (fun p => -m p) (by intro p _; unfold m; omega)
    obtain ⟨v,hv,h2⟩ := hh (fun p => f p - m p) (by intro p _; unfold m; omega)
    refine ⟨d*u/v,?_,?_⟩
    · rw [map_div,map_mul,MonoidHom.mem_ker.mp hu,MonoidHom.mem_ker.mp hv,mul_one,div_one]
    intro p hp hs
    apply Multiplicative.toAdd.injective
    rw [map_div,map_mul,toAdd_div,toAdd_mul,h1 p ⟨hp,hs⟩,h2 p ⟨hp,hs⟩,toAdd_one]
    unfold f
    omega
  · exact ⟨d,rfl,fun p hp hs => (he ⟨p,hp,hs⟩).elim⟩

theorem park_from_open_classes [Finite G] {S : Finset (I K)} {a b : Kˣ}
    (ha : GoodOutside S a) (hb : GoodOutside S b)
    (ray : D2 (fun z _ => rayTest S a z))
    {χ : Kˣ →* G} (sur : Function.Surjective χ) (hop : OpenAtS S χ)
    (cover : ∀ c : Kˣ, GoodOutside S c → TraceCover S χ c) :
    D2 (fun z _ => z ∈ Phi S a b) ∧ D2 (JacGraph S a b) :=
  park_from_traces ha hb ray (avoidance sur hop) cover

#print axioms avoidance
#print axioms park_from_open_classes
end EM18.Park
