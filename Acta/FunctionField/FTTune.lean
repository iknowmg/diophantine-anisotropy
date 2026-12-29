import FTLocal
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 1200000
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FunctionField k K]
open scoped Classical

def Close (p : Place k K) (m x : K) := p.adicValuation (x-1) < 1 ∧
  p.adicValuation ((x-1)^2/m) < 1

theorem close_one {p : Place k K} {m x : K} (h : Close p m x) : p.adicValuation x = 1 := by
  have hh := p.adicValuation.map_add_eq_of_lt_right
    (show p.adicValuation (x-1) < p.adicValuation 1 by rw [map_one]; exact h.1)
  rwa [sub_add_cancel,map_one] at hh

theorem tune {S : Set (Place k K)} (hS : S.Finite) (m : K)
    (F : ∀ q : Place k K, (q.adicCompletion × q.adicCompletion) → q.adicCompletion)
    (hc : ∀ q, Continuous (F q)) (hn : ∀ q ∈ S, ∃ z, F q z = 1)
    (f : Place k K → K → K → K)
    (he : ∀ q x y, j q (f q x y) = F q (j q x,j q y)) :
    ∃ x y : K, ∀ q ∈ S, Close q m (f q x y) := by
  let U (q : Place k K) := {z | Valued.v (F q z-1) < 1 ∧
    Valued.v ((F q z-1)^2/j q m) < 1}
  have ho (q : Place k K) (_ : q ∈ S) : IsOpen (U q) := by
    have hh := (hc q).sub (continuous_const (y := (1:q.adicCompletion)))
    exact ((open_small q).preimage hh).inter
      ((open_small q).preimage ((hh.pow 2).div_const _))
  have hu (q : Place k K) (hq : q ∈ S) : (U q).Nonempty := by
    obtain ⟨z,hz⟩ := hn q hq
    exact ⟨z,by simp [U,hz]⟩
  obtain ⟨x,y,h⟩ := weak hS U ho hu
  refine ⟨x,y,fun q hq => ?_⟩
  simp only [Close,← val_j,map_div₀ (j q),map_pow (j q),map_sub (j q),map_one (j q),he]
  exact h q hq

theorem choose_first (A : Data k K) (p : Place k K) (hp : ¬Bad A A.m p)
    (a : Kˣ) : ∃ u : Kˣ, Close p A.m ((u:K)/a) ∧
      ∀ q : Place k K, Bad A A.m q → Close q A.m ((u:K)/(A.c:K)) := by
  let D (q : Place k K) := if q = p then (a:K) else (A.c:K)
  have hn (q : Place k K) : D q ≠ 0 := by
    unfold D
    split
    · exact a.ne_zero
    · exact fun h => A.nonsq (h ▸ IsSquare.zero)
  obtain ⟨x,_,hx⟩ := tune ((bad_finite A A.hm).insert p) A.m
    (fun q z => z.1 / j q (D q)) (fun q => continuous_fst.div_const _)
    (fun q _ => ⟨(j q (D q),0),div_self ((map_ne_zero _).mpr (hn q))⟩)
    (fun q x _ => x / D q) (fun q x _ => map_div₀ _ _ _)
  have h : Close p A.m (x/a) := by simpa [D] using hx p (Or.inl rfl)
  have h0 : x ≠ 0 := by intro e; have hh := close_one h; simp [e] at hh
  refine ⟨Units.mk0 x h0,h,fun q hq => ?_⟩
  have e : q ≠ p := by intro he; subst q; contradiction
  simpa [D,e] using hx q (Or.inr hq)
#print axioms choose_first

theorem scale_left {p : Place k K} {u a : K} (hu : u ≠ 0) (ha : a ≠ 0)
    (h2 : (2:k) ≠ 0) (h : p.adicValuation (u/a-1) < 1) (b : Kˣ) :
    Ob p u b ↔ Ob p a b := by
  apply ob_close p h2 hu b.ne_zero ha b.ne_zero h
  simp [b.ne_zero]

theorem Data.bad_s (A : Data k K) : Bad A A.m A.s :=
  ⟨A.hs,by rw [A.ho]; exact odd_one⟩

theorem Data.c0 (A : Data k K) : (A.c:K) ≠ 0 := fun h => A.nonsq (h ▸ IsSquare.zero)

theorem Data.mark_ob (A : Data k K) (h2 : (2:k) ≠ 0) : Ob A.s (A.c:K) A.r⁻¹ := by
  intro h
  have he := even_of_norm A.s (two_up h2) (A.val_one A.s) A.hs (inv_ne_zero A.hr) h
  rw [A.s.ord_inv,A.hrs] at he
  exact (by decide : ¬ Even (-(-1:ℤ))) he

def TwoPlaces (k K : Type) [Field k] [Field K] [Algebra k K] :=
  ∀ (s p : Place k K) (u l b : Kˣ), p ≠ s → Ob s u l → Ob p u b →
    ∃ v : Kˣ, ∀ q : Place k K, BinaryNorm (j q u)
      (j q ((if q = p then (b:K) else if q = s then (l:K) else 1) / v))

theorem choose_second (A : Data k K) (h2 : (2:k) ≠ 0) (pair : TwoPlaces k K)
    (p : Place k K) (hp : ¬Bad A A.m p)
    (u b : Kˣ) (hu : ∀ q : Place k K, Bad A A.m q → Close q A.m ((u:K)/(A.c:K)))
    (hb : Ob p u b) :
    ∃ v : Kˣ, Close p A.m ((v:K)/b) ∧
      (∀ q : Place k K, Bad A A.m q → Close q A.m ((v:K)*A.r)) ∧
      ∀ q : Place k K, Ob q u v → q = A.s ∨ q = p := by
  let l := Units.mk0 _ (inv_ne_zero A.hr)
  have he : p ≠ A.s := fun h => hp (h.symm ▸ A.bad_s)
  have hs : Ob A.s u l := (scale_left u.ne_zero A.c0 h2 (hu A.s A.bad_s).1 l).mpr
    (A.mark_ob h2)
  obtain ⟨w,hw⟩ := pair A.s p u l b he hs hb
  let D (q : Place k K) := if q = p then (b:K) else A.r⁻¹
  have hn (q : Place k K) : D q ≠ 0 := by
    unfold D
    split
    · exact b.ne_zero
    · exact inv_ne_zero A.hr
  have hnorm (q : Place k K) (hq : q = p ∨ Bad A A.m q) :
      BinaryNorm (j q u) (j q (D q / w)) := by
    by_cases h : q = p
    · simpa [D,h] using hw q
    by_cases e : q = A.s
    · simpa [D,h,e,l,he.symm] using hw q
    have hbad := hq.resolve_left h
    have hr := A.hrp q e (by obtain ⟨n,hn⟩ := hbad.2; omega)
    have hc : ¬IsSquare (j q u) := by
      have hh := near_square q (two_up h2) _ (hu q hbad).1
      rw [map_div₀] at hh
      intro hsq
      have hh' := hsq.div hh
      rw [div_div_cancel₀ ((map_ne_zero _).mpr u.ne_zero)] at hh'
      exact hbad.1 hh'
    have hv := close_one (hu q hbad)
    rw [map_div₀,A.val_one,div_one] at hv
    have hD : q.adicValuation (D q) = 1 := by
      simp only [D,ite_eq_right h,map_inv₀,q.adicValuation_eq_exp_neg_ord A.hr,hr,
        neg_zero,WithZero.exp_zero,inv_one]
    have hw' := hw q
    rw [ite_eq_right h,ite_eq_right e] at hw'
    rw [show D q / (w:K) = D q * (1/w) by ring,map_mul]
    exact norm_mul (unit_norm q h2 hv hc hD) hw'
  let F (q : Place k K) (z : q.adicCompletion × q.adicCompletion) :=
    j q w*(z.1^2-j q u*z.2^2)/j q (D q)
  have ht (q : Place k K) (hq : q = p ∨ Bad A A.m q) : ∃ z, F q z = 1 := by
    obtain ⟨x,y,hxy⟩ := hnorm q hq
    refine ⟨(x,y),?_⟩
    unfold F
    dsimp only
    rw [← hxy,map_div₀,mul_div_cancel₀ _ ((map_ne_zero _).mpr w.ne_zero),
      div_self ((map_ne_zero _).mpr (hn q))]
  have hf (q : Place k K) : Continuous (F q) :=
    (continuous_const.mul ((continuous_fst.pow 2).sub
      (continuous_const.mul (continuous_snd.pow 2)))).div_const _
  obtain ⟨x,y,hxy⟩ := tune ((bad_finite A A.hm).insert p) A.m F hf ht
    (fun q x y => (w:K)*(x^2-(u:K)*y^2)/D q) (by intro q x y; simp [F])
  let N := x^2-(u:K)*y^2
  have hx : Close p A.m ((w:K)*N/b) := by simpa [D,N] using hxy p (Or.inl rfl)
  have h0 : (w:K)*N ≠ 0 := by intro e; have hh := close_one hx; simp [e] at hh
  refine ⟨Units.mk0 _ h0,hx,?_,?_⟩
  · intro q hq
    have e : q ≠ p := by intro he; subst q; contradiction
    simpa [D,e,div_inv_eq_mul,N] using hxy q (Or.inr hq)
  · intro q hq
    by_contra! h
    have hw' := hw q
    rw [ite_eq_right h.2,ite_eq_right h.1,one_div,map_inv₀] at hw'
    have hh := norm_inv (inv_ne_zero ((map_ne_zero _).mpr w.ne_zero)) hw'
    rw [inv_inv] at hh
    apply hq
    change BinaryNorm _ (j q ((w:K)*N))
    rw [map_mul]
    exact norm_mul hh ⟨j q x,j q y,by simp [N]⟩
#print axioms choose_second

theorem val_ord (p : Place k K) {x : K} (h : p.adicValuation x = 1) : p.ord x = 0 := by
  have hn : x ≠ 0 := by intro e; simp [e] at h
  rw [p.adicValuation_eq_exp_neg_ord hn,← WithZero.exp_zero,WithZero.exp_inj] at h
  omega

theorem link (A : Data k K) (h2 : (2:k) ≠ 0) {p : Place k K} (hne : p ≠ A.s)
    {u v : Kˣ} (hu : A.s.ord u = 0) (hv : A.s.ord v = 1)
    (hs : ∀ q : Place k K, Ob q u v → q = A.s ∨ q = p)
    {x : K} (ht : ∃ t : p.adicCompletion, j p x*t^2 = 1) :
    ∃ t : K, Strong (u:K) v (A.d*(x*t^2-1)) := by
  let F (q : Place k K) (z : q.adicCompletion × q.adicCompletion) :=
    (j q A.d*(j q x*z.1^2-1))^2
  let V (q : Place k K) (b : Kˣ) := {z | Valued.v (F q z / j q b) < 1 ∧
    Valued.v (F q z / (j q b)⁻¹) < 1}
  let U (q : Place k K) := V q u ∩ V q v
  have ho (q : Place k K) (b : Kˣ) : IsOpen (V q b) := by
    have hc : Continuous (F q) :=
      (continuous_const.mul ((continuous_const.mul (continuous_fst.pow 2)).sub
        continuous_const)).pow 2
    exact ((open_small q).preimage (hc.div_const _)).inter
      ((open_small q).preimage (hc.div_const _))
  have hn (q : Place k K) (hq : q ∈ ({A.s,p} : Set _)) : (U q).Nonempty := by
    rcases (show q = A.s ∨ q = p from hq) with rfl|rfl
    · refine ⟨(0,0),?_⟩
      have hd : A.d ≠ 0 := by
        intro e
        have h := A.hdp p hne
        simp [e] at h
      have hh := A.hds
      rw [A.s.adicValuation_eq_exp_neg_ord hd,← WithZero.exp_zero,WithZero.exp_lt_exp] at hh
      have h1 (a : K) (ha : a ≠ 0) (hle : A.s.ord a ≤ 1) :
          Valued.v (j A.s A.d ^ 2 / j A.s a) < 1 := by
        rw [← map_pow,← map_div₀,val_j,A.s.adicValuation_eq_exp_neg_ord
          (div_ne_zero (pow_ne_zero _ hd) ha),div_eq_mul_inv,
          A.s.ord_mul (pow_ne_zero _ hd) (inv_ne_zero ha),A.s.ord_inv,pow_two,
          A.s.ord_mul hd hd,← WithZero.exp_zero,WithZero.exp_lt_exp]
        omega
      have hh' (b : Kˣ) (h : 0 ≤ A.s.ord b) (h' : A.s.ord b ≤ 1) :
          ((0,0) : A.s.adicCompletion × A.s.adicCompletion) ∈ V A.s b := by
        have h3 := h1 _ (inv_ne_zero b.ne_zero) (by rw [A.s.ord_inv]; omega)
        rw [map_inv₀] at h3
        simpa [V,F] using And.intro (h1 _ b.ne_zero h') h3
      exact ⟨hh' u hu.ge (by omega),hh' v (by omega) hv.le⟩
    · obtain ⟨t,he⟩ := ht
      exact ⟨(t,0),by simp [U,V,F,he]⟩
  obtain ⟨t,w,h⟩ := weak ((Set.finite_singleton p).insert A.s) U
    (fun q _ => (ho q u).inter (ho q v)) hn
  refine ⟨t,strong_of_tight h2 u.ne_zero v.ne_zero (fun q hq => ?_)⟩
  simp only [Tight,← val_j,map_div₀ (j q),map_pow (j q),map_one (j q),map_mul (j q),
    map_sub (j q),map_inv₀ (j q)]
  exact h q (hs q hq)

theorem root_ratio (p : Place k K) (h2 : (2:k) ≠ 0) (u a : Kˣ)
    (h : p.adicValuation ((u:K)/a-1) < 1) :
    ∃ t : p.adicCompletion, j p ((a:K)/u)*t^2 = 1 := by
  obtain ⟨t,ht⟩ := near_square p (two_up h2) _ h
  refine ⟨t,?_⟩
  rw [pow_two,← ht,← map_mul,div_mul_div_cancel₀ u.ne_zero,div_self a.ne_zero,map_one]

theorem link_sound (A : Data k K) (h2 : (2:k) ≠ 0) {p : Place k K} (hp : p ≠ A.s)
    {u v : Kˣ} (h : Ob p u v) {x t : K} (hf : Strong (u:K) v (A.d*(x*t^2-1))) :
    IsSquare (j p x) ∧ x ≠ 0 := by
  have he := strict_strong p h2 u.ne_zero v.ne_zero h hf
  rw [map_mul] at he
  have hh := lt_of_le_of_lt (le_mul_of_one_le_left zero_le (A.hdp p hp)) he
  have hn : x*t^2 ≠ 0 := by
    intro e
    rw [e,zero_sub,Valuation.map_neg,map_one] at hh
    exact lt_irrefl _ hh
  have ht := (near_square p (two_up h2) _ hh).div ((IsSquare.sq t).map (j p))
  rw [map_mul,mul_div_cancel_right₀ _ ((map_ne_zero _).mpr (right_ne_zero_of_mul hn))] at ht
  exact ⟨ht,left_ne_zero_of_mul hn⟩
#print axioms link
#print axioms link_sound

end Acta.FF
