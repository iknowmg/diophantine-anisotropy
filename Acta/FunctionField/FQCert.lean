import FQLocal
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 2500000
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FunctionField k K]

def QProof (A : Data k K) (D a b : K) : Prop :=
  ∃ (u v : Kˣ) (t y z : K), Mark A ((u:K)/(A.c:K)) ∧ Mark A ((v:K)*A.r) ∧
    Check A u v (a/u) t ∧ Check A u v (b/v) y ∧ Check A u v D z

theorem qproof_sound (A : Data k K) (h2 : (2:k) ≠ 0) (comp : Companion k K)
    {D a b : K} (h : QProof A D a b) : D ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ ¬ Four D a b := by
  obtain ⟨u,v,t,y,z,h1,h2',ha,hb,hd⟩ := h
  have he := mark_small A h2 h2'
  rw [← div_inv_eq_mul] at he
  have hs := (ob_close A.s h2 u.ne_zero v.ne_zero A.c0 (inv_ne_zero A.hr)
    (mark_small A h2 h1) he).mpr (A.mark_ob h2)
  obtain ⟨p,hp,hq⟩ := comp A.s u v hs
  obtain ⟨ha',ha0⟩ := link_sound A h2 hp hq ha
  obtain ⟨hb',hb0⟩ := link_sound A h2 hp hq hb
  have an : a ≠ 0 := by intro e; simp [e] at ha0
  have bn : b ≠ 0 := by intro e; simp [e] at hb0
  rw [map_div₀] at ha' hb'
  obtain ⟨hsq,dn⟩ := link_sound A h2 hp hq hd
  refine ⟨dn,an,bn,(four_iff h2 (Units.mk0 D dn) (Units.mk0 a an) (Units.mk0 b bn)).mpr
    ⟨p,fun hn => hq ?_,hsq⟩⟩
  exact (transport ((map_ne_zero _).mpr an) ((map_ne_zero _).mpr bn)
    ((map_ne_zero _).mpr u.ne_zero) ((map_ne_zero _).mpr v.ne_zero) ha' hb').mp hn

theorem qproof_complete (A : Data k K) (h2 : (2:k) ≠ 0) (pair : TwoPlaces k K)
    {p : Place k K} (hp : ¬Bad A A.m p) (D a b : Kˣ) (h : Ob p a b) (hd : IsSquare (j p D)) :
    QProof A D a b := by
  obtain ⟨u,hu,hu'⟩ := choose_first A p hp a
  obtain ⟨v,hv,hv',hs⟩ := choose_second A h2 pair p hp u b hu'
    ((scale_left u.ne_zero a.ne_zero h2 hu.1 b).mpr h)
  have he : p ≠ A.s := fun e => hp (e.symm ▸ A.bad_s)
  have h0 := close_one (hu' A.s A.bad_s)
  rw [map_div₀,A.val_one,div_one] at h0
  have ho : A.s.ord v = 1 := by
    have hh := val_ord A.s (close_one (hv' A.s A.bad_s))
    rw [A.s.ord_mul v.ne_zero A.hr,A.hrs] at hh
    omega
  obtain ⟨t,ht⟩ := link A h2 he (val_ord _ h0) ho hs (root_ratio p h2 u a hu.1)
  obtain ⟨y,hy⟩ := link A h2 he (val_ord _ h0) ho hs (root_ratio p h2 v b hv.1)
  obtain ⟨r,hr⟩ := hd
  have hr0 := (map_ne_zero (j p)).mpr D.ne_zero
  rw [hr] at hr0
  have hr' := left_ne_zero_of_mul hr0
  obtain ⟨z,hz⟩ := link A h2 he (val_ord _ h0) ho hs (x := (D:K))
    ⟨r⁻¹,by rw [hr,← pow_two,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hr')]⟩
  exact ⟨u,v,t,y,z,mark_of_close A h2 hu',mark_of_close A h2 hv',ht,hy,hz⟩

def QBranch (A : Data k K) (x : Fin 4 → K) :=
  ∃ l : K, l*x 1*x 2 = x 3 ∧ QProof A (l*x 0) (l* -x 1) (l* -x 2)

theorem qbranches (A B : Data k K) (h2 : (2:k) ≠ 0)
    (hd : ∀ p : Place k K, Bad A A.m p → ¬Bad B B.m p) (x : Fin 4 → K) :
    anisotropicCoefficients x ↔ QBranch A x ∨ QBranch B x := by
  obtain ⟨comp,pair⟩ := obstruction_places k K h2
  have eq (l : K) (hl : l ≠ 0) (he : l*x 1*x 2 = x 3) :
      anisotropic x ↔ ¬ Four (l*x 0) (l* -x 1) (l* -x 2) := by
    rw [quad_criterion]
    exact not_congr (scale_four (RingHom.id K) (x 0) (-x 1) (-x 2) (-x 3) l hl
      (by rw [← he]; ring))
  have sound (C : Data k K) (h : QBranch C x) : anisotropicCoefficients x := by
    obtain ⟨l,he,h⟩ := h
    obtain ⟨h0,h1,h2',hn⟩ := qproof_sound C h2 comp h
    have hl := left_ne_zero_of_mul h0
    have h1' := neg_ne_zero.mp (right_ne_zero_of_mul h1)
    have h2'' := neg_ne_zero.mp (right_ne_zero_of_mul h2')
    refine ⟨fun i => ?_,(eq l hl he).mpr hn⟩
    fin_cases i
    · exact right_ne_zero_of_mul h0
    · exact h1'
    · exact h2''
    · exact he ▸ mul_ne_zero (mul_ne_zero hl h1') h2''
  refine ⟨?_,Or.rec (sound A) (sound B)⟩
  rintro ⟨hx,hn⟩
  let l := x 3 / (x 1*x 2)
  have hl := div_ne_zero (hx 3) (mul_ne_zero (hx 1) (hx 2))
  have he : l*x 1*x 2 = x 3 := by rw [mul_assoc]; exact div_mul_cancel₀ _ (mul_ne_zero (hx 1) (hx 2))
  let D := Units.mk0 _ (mul_ne_zero hl (hx 0))
  let a := Units.mk0 _ (mul_ne_zero hl (neg_ne_zero.mpr (hx 1)))
  let b := Units.mk0 _ (mul_ne_zero hl (neg_ne_zero.mpr (hx 2)))
  obtain ⟨p,hp,hs⟩ := (four_iff h2 D a b).mp ((eq l hl he).mp hn)
  by_cases h : Bad A A.m p
  · exact Or.inr ⟨l,he,qproof_complete B h2 pair (hd p h) D a b hp hs⟩
  · exact Or.inl ⟨l,he,qproof_complete A h2 pair h D a b hp hs⟩
#print axioms qbranches
end Acta.FF
