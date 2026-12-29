import Ray42
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem norm_val (p : Place K) (c : Kˣ) (hc : p.ord c = 1)
    (hn : ¬ IsSquare (p.ac c : p.Res)) (x y : K) :
    p.valuation K (x^2 - ↑c*y^2) = max (p.valuation K x ^ 2) (p.valuation K y ^ 2) := by
  let v := p.valuation K
  have he : v ((c : K)*y^2) = v y ^ 2 := by rw [map_mul,map_pow,(p.ord_one c).mp hc,one_mul]
  change v _ = max (v x ^ 2) (v y ^ 2)
  rw [← he, ← map_pow]
  rcases lt_trichotomy (v (x^2)) (v ((c : K)*y^2)) with h|h|h
  · rw [max_eq_right h.le,v.map_sub_eq_of_lt_right h]
  · rw [← h,max_self]
    apply le_antisymm (v.map_sub_le le_rfl h.ge)
    by_contra! hlt
    have hx : x ≠ 0 := by intro e; simp [e] at hlt
    have hy : y ≠ 0 := by intro e; rw [h,e] at hlt; simp at hlt
    let u := Units.mk0 (y/x) (div_ne_zero hy hx)
    have ht : OneMod (places K p.asIdeal) (c*u^2) := by
      apply (oneMod_iff p _).mpr
      change v ((c : K) * (y/x)^2 - 1) < 1
      rw [div_pow, ← mul_div_assoc,div_sub_one (pow_ne_zero 2 hx),map_div₀,
        v.map_sub_swap,div_lt_one₀ ((zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hx))))]
      exact hlt
    rw [places_eq] at ht
    have hr : p.ac (c*u^2) = 1 := ht.2
    rw [map_mul,map_pow,← eq_inv_iff_mul_eq_one] at hr
    apply hn
    rw [hr,← inv_pow,Units.val_pow_eq_pow_val]
    exact ⟨_,pow_two _⟩
  · rw [max_eq_left h.le,v.map_sub_eq_of_lt_left h]


theorem val_parity (p : Place K) (z : Kˣ) (hz : Odd (p.ord z).toAdd)
    (x y : K) (hx : x ≠ 0) (h : p.valuation K x ^ 2 = p.valuation K z * p.valuation K y ^ 2) :
    False := by
  have hy : y ≠ 0 := by
    intro e
    simp [e,hx] at h
  let u := Units.mk0 x hx
  let w := Units.mk0 y hy
  have he : p.ord (u^2 / (z*w^2)) = 1 := by
    apply (p.ord_one _).mpr
    simp only [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Units.val_mul,map_div₀,map_pow,map_mul]
    change p.valuation K x ^ 2 / (p.valuation K z * p.valuation K y ^ 2) = 1
    rw [← h,div_self (pow_ne_zero 2 ((map_ne_zero _).mpr hx))]
  rw [map_div,map_mul,map_pow,map_pow,div_eq_one] at he
  have ht := congrArg Multiplicative.toAdd he
  simp only [pow_two,toAdd_mul] at ht
  obtain ⟨k,hk⟩ := hz
  omega


/-- Half of the reduced trace on the norm-one locus of (c,z). -/
def HalfTrace (c z : Kˣ) (x : K) :=
  ∃ y u w : K, x^2 - ↑c*y^2 - ↑z*(u^2 - ↑c*w^2) = 1

theorem half_integral {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c)
    {z : Kˣ} {x : K} (h : HalfTrace c z x) : InertRing S c z x := by
  obtain ⟨y,u,w,h⟩ := h
  intro p hp
  obtain ⟨ho,hs,hn⟩ := hp
  have hodd := ho.2.2
  have hunit := (hc p.asIdeal p.isPrime p.ne_bot hs).1
  rw [places_eq] at hodd hn hunit
  have hv := norm_val p c hunit hn
  let v := p.valuation K
  by_contra! hbad
  have hbig : 1 < v (x^2 - ↑c*y^2) := by
    rw [show v = p.valuation K from rfl,hv]
    exact lt_of_lt_of_le (one_lt_pow₀ hbad (by decide : (2 : ℕ) ≠ 0)) (le_max_left _ _)
  have he : v (x^2 - ↑c*y^2) = v ((z : K)*(u^2 - ↑c*w^2)) := by
    rw [show (z : K)*(u^2 - ↑c*w^2) = x^2 - ↑c*y^2 - 1 by linear_combination -h]
    exact (v.map_sub_eq_of_lt_left (by rw [map_one]; exact hbig)).symm
  dsimp only [v] at he hbig
  rw [map_mul,hv,hv] at he
  rw [hv] at hbig
  rcases max_choice (p.valuation K x ^ 2) (p.valuation K y ^ 2) with e|e <;>
    rw [e] at he hbig <;>
    rcases max_choice (p.valuation K u ^ 2) (p.valuation K w ^ 2) with f|f <;>
    rw [f] at he <;>
    exact val_parity p z hodd _ _ (by intro eq; simp [eq] at hbig) he


omit [NumberField K] in
theorem half_dioph (c : Kˣ) : D2 (HalfTrace c) := by
  let U : Fin 3 → MvPolynomial (Bool ⊕ Fin 3) K := fun i => X (.inr i)
  let A : MvPolynomial (Bool ⊕ Fin 3) K := X (.inl false)
  let Z : MvPolynomial (Bool ⊕ Fin 3) K := X (.inl true)
  refine ⟨Fin 3,inferInstance,A^2 - C (c : K)*U 0^2 -
    Z*(U 1^2 - C (c : K)*U 2^2) - 1,?_⟩
  intro z x
  simp only [HalfTrace,U,A,Z,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C,
    Algebra.algebraMap_self_apply,Sum.elim_inl,Sum.elim_inr,ite_true,
    Bool.false_eq_true,ite_false,sub_eq_zero]
  exact ⟨fun ⟨y,u,w,h⟩ => ⟨![y,u,w],h⟩,fun ⟨f,h⟩ => ⟨f 0,f 1,f 2,h⟩⟩

/-- Addition of two sets with the same free parameter. -/
def plusRel (P Q : Kˣ → K → Prop) (z : Kˣ) (x : K) :=
  ∃ t, P z t ∧ Q z (x-t)

theorem D2.plus {P Q : Kˣ → K → Prop} (hp : D2 P) (hq : D2 Q) :
    D2 (plusRel P Q) := by
  obtain ⟨W,hw,f,hf⟩ := hp
  obtain ⟨V,hv,g,hg⟩ := hq
  obtain ⟨d,hd⟩ := nonsq K
  let T := Bool ⊕ Unit ⊕ W ⊕ V
  let Z : MvPolynomial T K := X (.inl true)
  let A : MvPolynomial T K := X (.inl false)
  let B : MvPolynomial T K := X (.inr (.inl ()))
  refine ⟨Unit ⊕ W ⊕ V,inferInstance,pairEq d
    (plug f Z B (fun i => .inr (.inr (.inl i))))
    (plug g Z (A-B) (fun i => .inr (.inr (.inr i)))),?_⟩
  intro z x
  simp only [plusRel,hf,hg,pair_zero hd,plug_eval,Z,A,B,map_sub,aeval_X,
    Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨t,⟨l,hl⟩,r,hr⟩
    exact ⟨Sum.elim (fun _ => t) (Sum.elim l r),hl,hr⟩
  · rintro ⟨w,hl,hr⟩
    exact ⟨w (.inl ()),⟨fun i => w (.inr (.inl i)),hl⟩,
      fun i => w (.inr (.inr i)),hr⟩


/-- Sums of two half-traces; 2 is a unit away from S. -/
def traces (c : Kˣ) := plusRel (HalfTrace c) (HalfTrace c)

theorem traces_integral {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c)
    {z : Kˣ} {x : K} (h : traces c z x) : InertRing S c z x := by
  obtain ⟨t,ht,hu⟩ := h
  have he := (semi (locus (inert S c) z)).add_mem (half_integral hc hu) (half_integral hc ht)
  simpa only [InertRing,sub_add_cancel] using he

omit [NumberField K] in
theorem D2.twist {P : Kˣ → K → Prop} (h : D2 P) (d : Kˣ) :
    D2 (fun z x => P (z*d) x) := by
  obtain ⟨W,hw,f,hf⟩ := h
  refine ⟨W,hw,plug f (X (.inl true) * C (d : K)) (X (.inl false)) Sum.inr,?_⟩
  intro z x
  dsimp only
  rw [hf]
  simp only [plug_eval,aeval_X,map_mul,aeval_C,Algebra.algebraMap_self_apply,
    Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,Units.val_mul]

#print axioms traces_integral
#print axioms half_dioph
end EM18.Park
