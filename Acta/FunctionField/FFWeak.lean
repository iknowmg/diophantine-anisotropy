import FFPair
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 1000000
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem weak {S : Set (Place k K)} (hS : S.Finite)
    (U : ∀ p : Place k K, Set (p.adicCompletion × p.adicCompletion))
    (ho : ∀ p ∈ S, IsOpen (U p)) (hn : ∀ p ∈ S, (U p).Nonempty) :
    ∃ a b : K, ∀ p ∈ S, (j p a,j p b) ∈ U p := by
  classical
  let : Finite S := hS
  let T := ∀ p : S, p.val.adicCompletion
  let V (p : S) : Set (T × T) := (fun z => (z.1 p,z.2 p)) ⁻¹' U p
  have hh : IsOpen (⋂ p : S, V p) := by
    apply isOpen_iInter_of_finite
    intro p
    exact (ho _ p.property).preimage (((continuous_apply p).comp continuous_fst).prodMk
      ((continuous_apply p).comp continuous_snd))
  choose f hf using fun p : S => hn p p.property
  have he : (⋂ p : S, V p).Nonempty :=
    ⟨(fun p => (f p).1,fun p => (f p).2),Set.mem_iInter.mpr hf⟩
  have hd := FunctionField.denseRange_pi_placeCompletion (fun p : S => p.val) Subtype.val_injective
  obtain ⟨⟨a,b⟩,hab⟩ := (hd.prodMap hd).exists_mem_open hh he
  exact ⟨a,b,fun p hp => Set.mem_iInter.mp hab ⟨p,hp⟩⟩

theorem open_small (p : Place k K) : IsOpen {z : p.adicCompletion | Valued.v z < 1} := by
  simpa only [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball p.adicCompletion 1

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

def Bad (A : Data k K) (m : K) (p : Place k K) :=
  ¬IsSquare (j p (A.c : K)) ∧ Odd (p.ord m)

theorem bad_finite (A : Data k K) {m : K} (hm : m ≠ 0) : {p | Bad A m p}.Finite := by
  let : IsCurveOver k K := FunctionField.isCurveOver k K
  obtain ⟨D,hD,_⟩ := HasPrincipalDivisors.exists_divisor (K := k) m hm
  refine D.support.finite_toSet.subset fun p hp => Finsupp.mem_support_iff.mpr ?_
  rw [hD]
  obtain ⟨n,e⟩ := hp.2
  omega

def SmallAt (A : Data k K) (m z : K) := ∀ p : Place k K, Bad A m p →
  p.adicValuation (z^2/m) < 1
#print axioms weak

theorem adjust_marker (A : Data k K) (h2 : (2 : k) ≠ 0) {p : Place k K}
    (hpc : ¬IsSquare (j p (A.c:K))) (hp : p.ord A.m = 0) {b : Kˣ} (hb : Pattern A p b) :
    ∃ B : Kˣ, Pattern A p B ∧ A.s.ord B = 1 ∧ SmallAt A A.m ((B:K)*A.r-1) := by
  let c : K := A.c
  let F (q : Place k K) (z : q.adicCompletion × q.adicCompletion) :=
    j q b * (z.1^2-j q c*z.2^2)*j q A.r-1
  let U (q : Place k K) := {z | Valued.v (F q z) < 1 ∧
    Valued.v ((F q z)^2/j q A.m) < 1}
  have ho (q : Place k K) (_ : Bad A A.m q) : IsOpen (U q) := by
    have hc : Continuous (F q) := by
      have h1 : Continuous (fun z : q.adicCompletion × q.adicCompletion => z.1^2-j q c*z.2^2) :=
        (continuous_fst.pow 2).sub (continuous_const.mul (continuous_snd.pow 2))
      exact ((continuous_const.mul h1).mul continuous_const).sub continuous_const
    exact ((open_small q).preimage hc).inter
      ((open_small q).preimage ((hc.pow 2).div_const _))
  have hn (q : Place k K) (hq : Bad A A.m q) : (U q).Nonempty := by
    have he : Even (q.ord (((b:K)*A.r)⁻¹)) := by
      rw [q.ord_inv,q.ord_mul b.ne_zero A.hr]
      by_cases e : q = A.s
      · subst q
        obtain ⟨n,h⟩ := hb.1
        rw [A.hrs,h]
        exact ⟨-n,by ring⟩
      have hq0 : q.ord A.m ≠ 0 := by obtain ⟨n,h⟩ := hq.2; omega
      have hqp : q ≠ p := by intro e; subst q; contradiction
      rw [A.hrp q e hq0,add_zero]
      exact (hb.2.2 q e hqp hq.1).neg
    obtain ⟨x,y,hxy⟩ := even_norm q h2 (A.val_one q) hq.1
      (inv_ne_zero (mul_ne_zero b.ne_zero A.hr)) he
    have hF : F q (x,y) = 0 := by
      change j q b * (x^2-j q (A.c:K)*y^2)*j q A.r-1 = 0
      rw [← hxy, map_inv₀, map_mul]
      have h1 := (map_ne_zero (j q)).mpr b.ne_zero
      have h2' := (map_ne_zero (j q)).mpr A.hr
      field_simp
      ring
    exact ⟨(x,y),by unfold U; simp [hF]⟩
  obtain ⟨x,y,hxy⟩ := weak (bad_finite A A.hm) U ho hn
  let N := x^2-c*y^2
  have hh (q : Place k K) (hq : Bad A A.m q) :
      q.adicValuation ((b:K)*N*A.r-1) < 1 ∧
      q.adicValuation (((b:K)*N*A.r-1)^2/A.m) < 1 := by
    simp only [← val_j,map_div₀ (j q),map_pow (j q),map_sub (j q),map_one (j q),map_mul (j q),N]
    exact hxy q hq
  have hs := (hh A.s ⟨A.hs,by rw [A.ho]; exact odd_one⟩).1
  have he : A.s.adicValuation ((b:K)*N*A.r) = 1 := by
    have e := A.s.adicValuation.map_add_eq_of_lt_right
      (show A.s.adicValuation ((b:K)*N*A.r-1) < A.s.adicValuation 1 by rwa [map_one])
    rwa [sub_add_cancel,map_one] at e
  have hN : N ≠ 0 := by intro e; simp [e] at he
  let B := Units.mk0 _ (mul_ne_zero b.ne_zero hN)
  have he' : A.s.ord B = 1 := by
    change A.s.adicValuation ((B:K)*A.r) = 1 at he
    rw [A.s.adicValuation_eq_exp_neg_ord (mul_ne_zero B.ne_zero A.hr),← WithZero.exp_zero,
      WithZero.exp_inj,A.s.ord_mul B.ne_zero A.hr,A.hrs] at he
    omega
  have hev (q : Place k K) (h : ¬IsSquare (j q (A.c:K))) : Even (q.ord N) := by
    apply even_of_norm q (two_up h2) (A.val_one q) h hN
    exact ⟨j q x,j q y,by simp [N,c]⟩
  refine ⟨B,⟨by rw [he']; exact odd_one,?_,?_⟩,he',fun q hq => (hh q hq).2⟩
  · change Odd (p.ord ((b:K)*N))
    rw [p.ord_mul b.ne_zero hN]
    exact hb.2.1.add_even (hev p hpc)
  · intro q e e' h
    change Even (q.ord ((b:K)*N))
    rw [q.ord_mul b.ne_zero hN]
    exact (hb.2.2 q e e' h).add (hev q h)
#print axioms adjust_marker

theorem approx_test (A : Data k K) {p : Place k K} {x : K}
    (hne : p ≠ A.s) (ht : ∃ t : p.adicCompletion, j p (A.c:K)*j p x*t^2 = 1)
    {b : Kˣ} (hb : Pattern A p b) (hs : A.s.ord b = 1) :
    ∃ t : K, SmallAt A b (A.d*((A.c:K)*x*t^2-1)) ∧
      SmallAt A (b:K)⁻¹ (A.d*((A.c:K)*x*t^2-1)) := by
  let F (q : Place k K) (z : q.adicCompletion × q.adicCompletion) :=
    (j q A.d*(j q (A.c:K)*j q x*z.1^2-1))^2
  let U (q : Place k K) := {z | Valued.v (F q z / j q b) < 1 ∧
    Valued.v (F q z / (j q b)⁻¹) < 1}
  have ho (q : Place k K) (_ : q ∈ ({A.s,p} : Set _)) : IsOpen (U q) := by
    have hc : Continuous (F q) := by
      exact (continuous_const.mul ((continuous_const.mul (continuous_fst.pow 2)).sub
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
      have hv := A.hds
      rw [A.s.adicValuation_eq_exp_neg_ord hd,← WithZero.exp_zero,WithZero.exp_lt_exp] at hv
      have h1 (a : K) (ha : a ≠ 0) (hle : A.s.ord a ≤ 1) :
          Valued.v (j A.s A.d ^ 2 / j A.s a) < 1 := by
        rw [← map_pow,← map_div₀,val_j,A.s.adicValuation_eq_exp_neg_ord
          (div_ne_zero (pow_ne_zero _ hd) ha),div_eq_mul_inv,
          A.s.ord_mul (pow_ne_zero _ hd) (inv_ne_zero ha),A.s.ord_inv,pow_two,
          A.s.ord_mul hd hd,← WithZero.exp_zero,WithZero.exp_lt_exp]
        omega
      have h2 := h1 _ (inv_ne_zero b.ne_zero) (by rw [A.s.ord_inv,hs]; decide)
      rw [map_inv₀] at h2
      simpa [U,F] using And.intro (h1 _ b.ne_zero hs.le) h2
    · obtain ⟨t,he⟩ := ht
      exact ⟨(t,0),by simp [U,F,he]⟩
  obtain ⟨t,_,h⟩ := weak ((Set.finite_singleton p).insert A.s) U ho hn
  have he (q : Place k K) (hc : ¬IsSquare (j q (A.c:K))) (hq : Odd (q.ord b)) :
      q ∈ ({A.s,p} : Set _) := by
    by_cases h1 : q = A.s
    · exact Or.inl h1
    by_cases h2 : q = p
    · exact Or.inr h2
    exact (Int.not_odd_iff_even.mpr (hb.2.2 q h1 h2 hc) hq).elim
  refine ⟨t,?_,?_⟩
  · intro q hq
    simp only [← val_j,map_div₀ (j q),map_pow (j q),map_one (j q),map_mul (j q),map_sub (j q)]
    exact (h q (he q hq.1 hq.2)).1
  · intro q hq
    have ho' := hq.2
    rw [q.ord_inv] at ho'
    simp only [← val_j,map_div₀ (j q),map_pow (j q),map_one (j q),map_mul (j q),map_sub (j q),map_inv₀ (j q)]
    exact (h q (he q hq.1 (by simpa using ho'.neg))).2
#print axioms approx_test

theorem Data.reduction (A : Data k K) (h2 : (2 : k) ≠ 0)
    (pair : ∀ p : Place k K, ¬IsSquare (j p (A.c:K)) → p ≠ A.s → ∃ b : Kˣ, Pattern A p b)
    (ball : ∀ m z : K, m ≠ 0 → SmallAt A m z → Four (m+z^2) (A.c:K) m)
    (x : K) : ¬IsSquare x ↔ A.test x := by
  classical
  refine ⟨fun hx => ?_,A.sound (two_up h2)⟩
  let : IsCurveOver k K := FunctionField.isCurveOver k K
  obtain ⟨D,hD,_⟩ := HasPrincipalDivisors.exists_divisor (K := k) A.m A.hm
  let c := Units.mk0 (A.c : K) (by intro h; exact A.nonsq (h ▸ IsSquare.zero))
  have hu (q : Place k K) : q.ord c = 0 :=
    (q.extendConstants (algebraicClosure k K)).ord_algebraMap A.c
  obtain ⟨t,p,hp,hpc,h⟩ := (nonsquare_test D.support.finite_toSet
    (two_up h2) (c := c) A.nonsq hu x).mp hx
  have hm : p.ord A.m = 0 := (hD p).symm.trans (Finsupp.notMem_support_iff.mp hp)
  have hne : p ≠ A.s := by intro e; rw [e,A.ho] at hm; contradiction
  obtain ⟨b,hb⟩ := pair p hpc hne
  obtain ⟨B,hB,hs,hmark⟩ := adjust_marker A h2 hpc hm hb
  have ht : ∃ t : p.adicCompletion, j p (A.c:K)*j p x*t^2 = 1 := by
    obtain ⟨u,he⟩ := near_square p (two_up h2) _ h
    have hn : (c:K)*x*t^2 ≠ 0 := by
      intro e
      rw [e,zero_sub,Valuation.map_neg,map_one] at h
      exact lt_irrefl _ h
    have hu0 : u ≠ 0 := by
      intro e
      rw [e,zero_mul] at he
      exact (map_ne_zero _).mpr hn he
    refine ⟨j p t/u,?_⟩
    rw [div_pow,← mul_div_assoc,← map_mul,← map_pow,← map_mul,div_eq_one_iff_eq
      (pow_ne_zero _ hu0),pow_two u]
    exact he
  obtain ⟨y,h1,h2'⟩ := approx_test A hne ht hB hs
  exact ⟨B,y,B.ne_zero,ball _ _ A.hm hmark,ball _ _ B.ne_zero h1,
    ball _ _ (inv_ne_zero B.ne_zero) h2'⟩
#print axioms Data.reduction

end Acta.FF
