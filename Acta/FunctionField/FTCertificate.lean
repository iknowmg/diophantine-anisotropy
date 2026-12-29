import FTTune
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 1500000
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FunctionField k K]
open scoped Classical

def Companion (k K : Type) [Field k] [Field K] [Algebra k K] :=
  ∀ (s : Place k K) (u v : Kˣ), Ob s u v → ∃ p : Place k K, p ≠ s ∧ Ob p u v

def Mark (A : Data k K) (x : K) := Four (A.m+(x-1)^2) (A.c:K) A.m

def Check (A : Data k K) (u v : Kˣ) (x t : K) :=
  Strong (u:K) v (A.d*(x*t^2-1))

def ProofPair (A : Data k K) (a b : K) : Prop :=
  ∃ (u v : Kˣ) (t y : K), Mark A ((u:K)/(A.c:K)) ∧ Mark A ((v:K)*A.r) ∧
    Check A u v (a/u) t ∧ Check A u v (b/v) y

theorem mark_small (A : Data k K) (h2 : (2:k) ≠ 0) {x : K} (h : Mark A x) :
    A.s.adicValuation (x-1) < 1 := by
  apply ball_small A.s (two_up h2) (A.val_one _) A.hs A.hm A.bad_s.2 _ h
  rw [A.s.adicValuation_eq_exp_neg_ord A.hm,A.ho,← WithZero.exp_zero,WithZero.exp_lt_exp]
  decide

theorem mark_of_close (A : Data k K) (h2 : (2:k) ≠ 0) {x : K}
    (h : ∀ q : Place k K, Bad A A.m q → Close q A.m x) : Mark A x :=
  ball A (hasse k) h2 _ _ A.hm (fun q hq => (h q hq).2)

theorem proof_sound (A : Data k K) (h2 : (2:k) ≠ 0) (comp : Companion k K)
    {a b : K} (h : ProofPair A a b) : a ≠ 0 ∧ ¬BinaryNorm a b := by
  obtain ⟨u,v,t,y,h1,h2',ha,hb⟩ := h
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
  refine ⟨an,(ob_iff h2 an bn).mpr ⟨p,fun hn => hq ?_⟩⟩
  exact (transport ((map_ne_zero _).mpr an) ((map_ne_zero _).mpr bn)
    ((map_ne_zero _).mpr u.ne_zero) ((map_ne_zero _).mpr v.ne_zero) ha' hb').mp hn

theorem proof_complete (A : Data k K) (h2 : (2:k) ≠ 0) (pair : TwoPlaces k K)
    {p : Place k K} (hp : ¬Bad A A.m p) (a b : Kˣ) (h : Ob p a b) :
    ProofPair A a b := by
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
  exact ⟨u,v,t,y,mark_of_close A h2 hu',mark_of_close A h2 hv',ht,hy⟩
#print axioms proof_complete
#print axioms proof_sound

theorem other_data (A : Data k K) (h2 : (2:k) ≠ 0) :
    ∃ B : Data k K, ∀ p : Place k K, Bad A A.m p → ¬Bad B B.m p := by
  let : IsCurveOver k K := FunctionField.isCurveOver k K
  obtain ⟨D,hD,_⟩ := HasPrincipalDivisors.exists_divisor (K := k) A.m A.hm
  obtain ⟨s,hs,hc⟩ := (nonsquare_iff_away D.support.finite_toSet (two_up h2) _).mp A.nonsq
  have he : s ≠ A.s := by
    intro e
    subst s
    exact hs (Finsupp.mem_support_iff.mpr (by rw [hD,A.ho]; decide))
  obtain ⟨d,hds,hdp⟩ := single_zero s A.s he
  obtain ⟨m,hm,ho⟩ := Place.exists_forall_ord_eq_finset (insert s D.support)
    (fun p => if p = s then 1 else 0)
  obtain ⟨E,hE,_⟩ := HasPrincipalDivisors.exists_divisor (K := k) m hm
  obtain ⟨r,hr,h⟩ := Place.exists_forall_ord_eq_finset (insert s E.support)
    (fun p => if p = s then -1 else 0)
  have hrp (p : Place k K) (hp : p ≠ s) (hpm : p.ord m ≠ 0) : p.ord r = 0 := by
    simpa [hp] using h p (Finset.mem_insert_of_mem
      (Finsupp.mem_support_iff.mpr (by rwa [hE])))
  let B : Data k K := ⟨A.c,A.hc,s,hc,m,hm,by simpa using ho s (by simp),
    r,hr,by simpa using h s (by simp),hrp,d,hds,hdp⟩
  refine ⟨B,fun p hp hq => ?_⟩
  have hm' : p ∈ D.support := by
    rw [Finsupp.mem_support_iff,hD]
    obtain ⟨n,hn⟩ := hp.2
    omega
  have hn : p ≠ s := fun e => hs (e ▸ hm')
  have hh : p.ord m = 0 := by simpa [hn] using ho p (Finset.mem_insert_of_mem hm')
  obtain ⟨n,h'⟩ := hq.2
  change p.ord m = _ at h'
  omega

theorem two_cert (A B : Data k K) (h2 : (2:k) ≠ 0)
    (hd : ∀ p : Place k K, Bad A A.m p → ¬Bad B B.m p)
    (pair : TwoPlaces k K) (comp : Companion k K) (x : Fin 2 → K) :
    nonNormPair x ↔ ProofPair A (x 0) (x 1) ∨ ProofPair B (x 0) (x 1) := by
  have he : nonNormPair x ↔ x 0 ≠ 0 ∧ ¬BinaryNorm (x 0) (x 1) := by
    unfold nonNormPair BinaryNorm
    exact and_congr_right fun _ => not_congr (exists_congr fun _ =>
      exists_congr fun _ => eq_comm)
  rw [he]
  constructor
  · rintro ⟨ha,hb⟩
    have hn : x 1 ≠ 0 := fun h => hb ⟨0,0,by rw [h]; ring⟩
    obtain ⟨p,hp⟩ := (ob_iff h2 ha hn).mp hb
    by_cases h : Bad A A.m p
    · exact Or.inr (proof_complete B h2 pair (hd p h) (Units.mk0 _ ha) (Units.mk0 _ hn) hp)
    · exact Or.inl (proof_complete A h2 pair h (Units.mk0 _ ha) (Units.mk0 _ hn) hp)
  · exact Or.rec (proof_sound A h2 comp) (proof_sound B h2 comp)
#print axioms other_data
#print axioms two_cert

end Acta.FF
