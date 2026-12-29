import Twist42
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
variable {G : Type} [Group G] {S : Finset (I K)} {χ : Kˣ →* G} {c z : Kˣ}

omit [NumberField K] in
theorem half_of_norm [CharZero K] (h : ∃ a b : K, (z : K) = a^2 - ↑c*b^2) (x : K) :
    HalfTrace c z x := by
  obtain ⟨a,b,h⟩ := h
  let d := (x^2-1)/(c : K)
  let k := (d-1)/(2*(z : K))
  refine ⟨(d+1)/2, ↑c*b*k, a*k, ?_⟩
  have he : ((c : K)*b*k)^2 - ↑c*(a*k)^2 = -↑c*↑z*k^2 := by rw [h]; ring
  rw [he]
  unfold k d
  field_simp
  ring

theorem cover_of_norm (h : ∀ z : Kˣ, χ z = 1 → ∃ a b : K, (z : K) = a^2 - ↑c*b^2) :
    TraceCover S χ c := by
  intro z hz x _
  exact ⟨0,half_of_norm (h z hz) _,half_of_norm (h z hz) _⟩

theorem cover_of_square (hc : IsSquare (c : K)) : TraceCover S χ c := by
  obtain ⟨a,ha⟩ := hc
  have hn : a ≠ 0 := by intro e; exact c.ne_zero (by rw [ha,e,zero_mul])
  apply cover_of_norm
  intro z _
  refine ⟨((z : K)+1)/2, ((z : K)-1)/(2*a), ?_⟩
  rw [ha]
  field_simp
  ring

omit [NumberField K] in
theorem half_real_le (σ : K →+* ℝ) (hc : σ c < 0) (hz : σ z < 0)
    {x : K} (hx : HalfTrace c z x) : σ x ≤ 1 := by
  obtain ⟨y,u,v,h⟩ := hx
  have e := congrArg σ h
  simp only [map_sub,map_mul,map_pow,map_one] at e
  have hu : 0 ≤ σ u ^ 2 - σ c * σ v ^ 2 :=
    sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)).trans (sq_nonneg _))
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hz.le hu,
    mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg (σ y))]

theorem TraceCover.real_nonneg (h : TraceCover S χ c) (σ : K →+* ℝ)
    (hc : σ c < 0) (hz : χ z = 1) : 0 ≤ σ z := by
  by_contra! hn
  let R := semi (locus (inert S c) z)
  have hi : InertRing S c z (1+1+1) := R.add_mem (R.add_mem R.one_mem R.one_mem) R.one_mem
  obtain ⟨t,ht,hu⟩ := h z hz _ hi
  have he := half_real_le σ hc hn hu
  rw [map_sub,map_add,map_add,map_one] at he
  linarith [half_real_le σ hc hn ht]

#print axioms cover_of_norm
#print axioms cover_of_square
#print axioms TraceCover.real_nonneg

omit [NumberField K] in
theorem half_iff_isotropic [CharZero K] (x : K) :
    HalfTrace c z x ↔ ∃ t y u v : K,
      (t ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) ∧
      (x^2-1)*t^2 = ↑c*y^2 + ↑z*(u^2 - ↑c*v^2) := by
  constructor
  · rintro ⟨y,u,v,h⟩
    exact ⟨1,y,u,v,Or.inl one_ne_zero,by linear_combination h⟩
  rintro ⟨t,y,u,v,hn,h⟩
  by_cases ht : t ≠ 0
  · refine ⟨y/t,u/t,v/t,?_⟩
    field_simp
    linear_combination h
  push Not at ht
  subst t
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h
  apply half_of_norm
  by_cases hy : y ≠ 0
  · refine ⟨↑z*v/y,↑z*u/(↑c*y),?_⟩
    field_simp
    linear_combination -h
  push Not at hy
  subst y
  have he : u^2 = (c : K)*v^2 := by
    simpa [sub_eq_zero,z.ne_zero] using h.symm
  have hv : v ≠ 0 := by
    intro e
    have hu : u = 0 := by simpa [e] using he
    simp [e,hu] at hn
  have hu : u ≠ 0 := by intro e; simp [e,hv,c.ne_zero] at he
  refine ⟨((z : K)+1)/2, ((z : K)-1)*v/(2*u), ?_⟩
  field_simp
  rw [he]
  ring

#print axioms half_iff_isotropic


theorem TraceCover.locus_subset (h : TraceCover S χ c) (hz : χ z = 1)
    {T : Finset (I K)} (hc : GoodOutside T c) :
    locus (inert T c) z ⊆ locus (inert S c) z := by
  classical
  intro p hp
  by_contra hn
  obtain ⟨t,ht⟩ := prescribe ((finite_locus S c z).insert p)
    (fun q => if q = p then -1 else 0)
  have hi : InertRing S c z (t : K) := by
    intro q hq
    have ne : q ≠ p := fun e => hn (e ▸ hq)
    rw [ord_le,ht q (Set.mem_insert_of_mem _ hq),ite_eq_right ne]
  have he := (ord_le p t).mp (traces_integral hc (h z hz t hi) p hp)
  rw [ht p (Set.mem_insert _ _),ite_eq_left rfl] at he
  omega

#print axioms TraceCover.locus_subset

/-- Even for a finite quotient, a negative element in the kernel obstructs coverage. -/
theorem not_cover_neg_one (σ : K →+* ℝ) (hz : χ z = 1) (hn : σ z < 0) :
    ¬ TraceCover S χ (-1) := by
  intro h
  exact hn.not_ge (h.real_nonneg σ (by simp) hz)

/-- At every real embedding, the uniform cover hypothesis forces a positive kernel. -/
theorem positive_kernel (σ : K →+* ℝ) (hs : GoodOutside S (-1))
    (h : ∀ a : Kˣ, GoodOutside S a → TraceCover S χ a) (hz : χ z = 1) :
    0 < σ z := by
  exact lt_of_le_of_ne ((h _ hs).real_nonneg σ (by simp) hz)
    ((map_ne_zero σ).mpr z.ne_zero).symm

#print axioms not_cover_neg_one
#print axioms positive_kernel
end EM18.Park

