import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset
import FFParity
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Adele.StrongApproximation
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
set_option maxHeartbeats 800000

theorem single_zero (s q : Place k K) (hne : s ≠ q) :
    ∃ d : K, s.adicValuation d < 1 ∧ ∀ p : Place k K, p ≠ s → 1 ≤ p.adicValuation d := by
  classical
  let : IsCurveOver k K := FunctionField.isCurveOver k K
  obtain ⟨t,ht⟩ := q.exists_ord_eq_one
  have ht0 : t ≠ 0 := by intro e; rw [e,q.ord_zero] at ht; omega
  obtain ⟨a,ha,hout⟩ := FunctionField.AdeleRing.exists_approx_integral_away
    {q} (fun p => j p t) (fun _ => -2) s (by simpa)
  have he : q.adicValuation (t-a) < q.adicValuation t := by
    have hh := ha q (by simp)
    change Valued.v (j q t-j q a) ≤ _ at hh
    rw [← map_sub,val_j] at hh
    apply lt_of_le_of_lt hh
    rw [q.adicValuation_eq_exp_neg_ord ht0,ht,WithZero.exp_lt_exp]
    decide
  have hv : q.adicValuation a = q.adicValuation t := by
    rw [q.adicValuation.map_sub_swap] at he
    simpa using q.adicValuation.map_add_eq_of_lt_right he
  have ha0 : a ≠ 0 := by
    intro e
    rw [e,map_zero] at hv
    exact (map_ne_zero q.adicValuation).mpr ht0 hv.symm
  have hq : q.ord a = 1 := by
    rwa [q.adicValuation_eq_exp_neg_ord ha0,q.adicValuation_eq_exp_neg_ord ht0,
      WithZero.exp_inj,neg_inj,ht] at hv
  have hpos (p : Place k K) (hp : p ≠ s) : 0 ≤ p.ord a := by
    by_cases h : p = q
    · rw [h,hq]; decide
    have h' : Valued.v (j p a) ≤ 1 := hout p (by simpa) hp
    rw [val_j] at h'
    exact p.ord_nonneg_of_mem (p.mem_iff_adicValuation_le_one.mpr h')
  have hs : s.ord a < 0 := by
    by_contra! h
    obtain ⟨D,hD,hd⟩ := HasPrincipalDivisors.exists_divisor (K := k) a ha0
    rw [Divisor.degree,Finsupp.liftAddHom_apply] at hd
    apply (ne_of_gt _ : _ ≠ (0:ℤ)) hd
    apply Finset.sum_pos'
    · intro p _
      change 0 ≤ D p * (p.deg : ℤ)
      rw [hD]
      exact mul_nonneg (if e : p = s then e.symm ▸ h else hpos p e) (by positivity)
    · refine ⟨q,Finsupp.mem_support_iff.mpr (by rw [hD,hq]; decide),?_⟩
      change 0 < D q * (q.deg : ℤ)
      rw [hD,hq,one_mul]
      let : Module.Finite k q.ResidueField := IsCurveOver.finiteResidue q
      exact_mod_cast (Module.finrank_pos (R := k) (M := q.ResidueField))
  refine ⟨a⁻¹,?_,fun p hp => ?_⟩
  · rw [s.adicValuation_eq_exp_neg_ord (inv_ne_zero ha0),s.ord_inv,← WithZero.exp_zero,
      WithZero.exp_lt_exp]
    omega
  · rw [p.adicValuation_eq_exp_neg_ord (inv_ne_zero ha0),p.ord_inv,← WithZero.exp_zero,
      WithZero.exp_le_exp,neg_neg]
    exact hpos p hp
#print axioms single_zero

structure Data (k K : Type) [Field k] [Field K] [Algebra k K] where
  c : algebraicClosure k K
  hc : ¬IsSquare c
  s : Place k K
  hs : ¬IsSquare (j s (c : K))
  m : K
  hm : m ≠ 0
  ho : s.ord m = 1
  r : K
  hr : r ≠ 0
  hrs : s.ord r = -1
  hrp : ∀ p : Place k K, p ≠ s → p.ord m ≠ 0 → p.ord r = 0
  d : K
  hds : s.adicValuation d < 1
  hdp : ∀ p : Place k K, p ≠ s → 1 ≤ p.adicValuation d

theorem data_exists (h2 : (2 : k) ≠ 0) : Nonempty (Data k K) := by
  classical
  let : Algebra.EssFiniteType k K := FunctionField.essFiniteType k K
  let C := algebraicClosure k K
  let : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  obtain ⟨x,hx⟩ := discr_nonsquare (two_up (K := C) h2) (d := 1) one_ne_zero
  let c := x^2-1
  have hc : ¬IsSquare (c : K) := by
    rintro ⟨y,hy⟩
    have ha : IsAlgebraic k (y^2) := by
      rw [pow_two,← hy]
      exact mem_algebraicClosure_iff.mp c.property
    let w : C := ⟨y,mem_algebraicClosure_iff.mpr (ha.of_pow (by decide : 0 < 2))⟩
    exact hx ⟨w,Subtype.ext hy⟩
  obtain ⟨s,hs⟩ := (nonsquare_iff_local (k := k) (two_up h2) _).mp hc
  obtain ⟨q,hq,_⟩ := (nonsquare_iff_away (Set.finite_singleton s) (two_up h2) _).mp hc
  obtain ⟨d,hds,hdp⟩ := single_zero s q (Ne.symm (show q ≠ s from hq))
  obtain ⟨m,ho⟩ := s.exists_ord_eq_one
  have hm : m ≠ 0 := by intro e; rw [e,s.ord_zero] at ho; omega
  let : IsCurveOver k K := FunctionField.isCurveOver k K
  obtain ⟨D,hD,_⟩ := HasPrincipalDivisors.exists_divisor (K := k) m hm
  obtain ⟨r,hr,h⟩ := Place.exists_forall_ord_eq_finset (insert s D.support)
    (fun p => if p = s then -1 else 0)
  refine ⟨⟨c,hx,s,hs,m,hm,ho,r,hr,by simpa using h s (by simp),?_,d,hds,hdp⟩⟩
  intro p hp hpm
  simpa [hp] using h p (Finset.mem_insert_of_mem
    (Finsupp.mem_support_iff.mpr (by rwa [hD])))

def Data.test (A : Data k K) (x : K) := Cert (A.c : K) A.m A.r A.d x

theorem Data.sound (A : Data k K) (h2 : (2 : K) ≠ 0) {x : K} (h : A.test x) :
    ¬IsSquare x := by
  refine cert_sound A.s h2 A.hc A.hs A.hm (by rw [A.ho]; exact odd_one) ?_ ?_ A.hdp h
  · rw [A.s.adicValuation_eq_exp_neg_ord A.hm,A.ho,← WithZero.exp_zero,WithZero.exp_lt_exp]
    decide
  · rw [A.hrs]; exact odd_one.neg

theorem Data.nonsq (A : Data k K) : ¬IsSquare (A.c : K) := fun h => A.hs (h.map _)

theorem Data.dioph (A : Data k K) : diophantine (fun a : Fin 1 → K => A.test (a 0)) :=
  cert_dioph A.nonsq _ _ _

theorem Data.of_square (A : Data k K) (x : K) (h : IsSquare ((A.c : K)*x))
    (hx : x ≠ 0) : A.test x := by
  obtain ⟨y,hy⟩ := h
  have hc : (A.c : K) ≠ 0 := fun h => A.nonsq (h ▸ IsSquare.zero)
  have hy0 : y ≠ 0 := by intro e; rw [e,zero_mul] at hy; exact mul_ne_zero hc hx hy
  have hh (b : K) : Four b (A.c : K) b :=
    ⟨1,0,1,0,Or.inl one_ne_zero,by ring⟩
  refine ⟨A.r⁻¹,y⁻¹,inv_ne_zero A.hr,?_,?_⟩
  · rw [inv_mul_cancel₀ A.hr,sub_self]; simpa using hh A.m
  · rw [hy,← pow_two,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hy0),sub_self,mul_zero]
    simpa [BallPair] using And.intro (hh A.r⁻¹) (hh A.r)
#print axioms data_exists
#print axioms Data.sound
#print axioms Data.dioph
#print axioms Data.of_square

end Acta.FF
