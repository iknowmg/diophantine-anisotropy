import FFBall
import Mathlib.FieldTheory.Finite.GaloisField
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
set_option maxHeartbeats 600000
omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
theorem finite_odd [Finite K] {c : k} (hc : ¬IsSquare c) :
    ¬IsSquare (algebraMap k K c) ↔ Odd (Module.finrank k K) := by
  let f := Algebra.norm k (S := K)
  have he : f (algebraMap k K c) = c ^ Module.finrank k K := Algebra.norm_algebraMap _
  constructor
  · intro hn
    obtain ⟨y,hy⟩ := FiniteField.norm_surjective k K c
    have hny : ¬IsSquare y := fun h => hc (hy ▸ h.map f)
    have h := (nonsq_mul hn hny).map f
    change f y = c at hy
    rw [map_mul,he,hy,← pow_succ] at h
    by_contra! hbad
    obtain ⟨n,e⟩ := hbad
    rw [e,pow_succ,pow_add] at h
    have h0 : c ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
    have ht := h.div (show IsSquare (c^n*c^n) from ⟨_,rfl⟩)
    rw [mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero n h0) (pow_ne_zero n h0))] at ht
    exact hc ht
  · rintro ⟨n,e⟩ h
    have ht := h.map f
    rw [he,e,pow_succ,pow_mul] at ht
    have h0 : c ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
    have hh := ht.div ((IsSquare.sq c).pow n)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero n (pow_ne_zero 2 h0))] at hh
    exact hc hh

theorem approx_root (p : Place k K) {x : K} (hs : IsSquare (j p x)) :
    ∃ a : K, p.adicValuation (a*a-x) < 1 := by
  obtain ⟨y,hy⟩ := hs
  have ho : IsOpen {z : p.adicCompletion | Valued.v z < 1} := by
    simpa only [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball p.adicCompletion 1
  let U := {z : Unit → p.adicCompletion | Valued.v (z ()*z ()-j p x) < 1}
  have hu : IsOpen U := ho.preimage (show Continuous (fun z : Unit → p.adicCompletion =>
    z ()*z ()-j p x) by fun_prop)
  have hn : U.Nonempty := ⟨fun _ => y,by change Valued.v (y*y-j p x) < 1; simp [hy]⟩
  obtain ⟨a,ha⟩ := (FunctionField.denseRange_pi_placeCompletion (fun _ : Unit => p)
    (fun _ _ _ => Subsingleton.elim _ _)).exists_mem_open hu hn
  refine ⟨a,?_⟩
  rw [← val_j,map_sub,map_mul]
  exact ha

theorem local_square_residue (p : Place k K) (u : p.toValuationSubring)
    (hu : p.adicValuation (u : K) = 1) (hs : IsSquare (j p u)) :
    IsSquare (IsLocalRing.residue _ u) := by
  obtain ⟨a,ha⟩ := approx_root p hs
  have he : p.adicValuation (a*a) = 1 := by
    have hh := p.adicValuation.map_add_eq_of_lt_right
      (show p.adicValuation (a*a-(u:K)) < p.adicValuation (u:K) by rwa [hu])
    rwa [sub_add_cancel,hu] at hh
  have hm : p.adicValuation a ≤ 1 := by
    by_contra! h
    rw [map_mul] at he
    exact (one_lt_mul_of_lt_of_le h h.le).ne he.symm
  let b : p.toValuationSubring := ⟨a,p.mem_iff_adicValuation_le_one.mpr hm⟩
  refine ⟨IsLocalRing.residue _ b,?_⟩
  rw [← map_mul,eq_comm,← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff]
  exact fun h => ha.ne ((p.adicValuation_coe_eq_one_iff (b*b-u)).mpr h)
#print axioms finite_odd
#print axioms local_square_residue

abbrev weight (p : Place k K) := (p.extendConstants (algebraicClosure k K)).deg

theorem odd_iff (p : Place k K) (h2 : (2 : K) ≠ 0) {c : algebraicClosure k K}
    (hc : ¬IsSquare c) : ¬IsSquare (j p (c : K)) ↔ Odd (weight p) := by
  let C := algebraicClosure k K
  let : Algebra.EssFiniteType k K := FunctionField.essFiniteType k K
  let : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  let q := p.extendConstants C
  let : Module.Finite k p.ResidueField := (FunctionField.isCurveOver k K).finiteResidue p
  let : Finite q.ResidueField := Module.finite_of_finite k (M := p.ResidueField)
  let a := algebraMap C q.toValuationSubring c
  have hn : c ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
  have he : p.adicValuation (a : K) = 1 := by
    change q.adicValuation (algebraMap C K c) = 1
    rw [q.adicValuation_eq_exp_neg_ord ((map_ne_zero _).mpr hn),q.ord_algebraMap,
      neg_zero,WithZero.exp_zero]
  rw [show weight p = Module.finrank C q.ResidueField from rfl,← finite_odd hc]
  exact ⟨residue_nonsq p h2 a he,fun h hs => h (local_square_residue p a he hs)⟩
#print axioms odd_iff

theorem companion (s : Place k K) (h2 : (2 : K) ≠ 0) {c : algebraicClosure k K}
    (hc : ¬IsSquare c) (hs : ¬IsSquare (j s (c : K))) {b : K} (hb : b ≠ 0)
    (ho : Odd (s.ord b)) :
    ∃ p : Place k K, p ≠ s ∧ ¬IsSquare (j p (c : K)) ∧ Odd (p.ord b) := by
  classical
  let : HasPrincipalDivisors k K := (FunctionField.isCurveOver k K).toHasPrincipalDivisors
  obtain ⟨D,hD,hd⟩ := HasPrincipalDivisors.exists_divisor (K := k) b hb
  let f (p : Place k K) : ℤ := p.ord b * (weight p : ℤ)
  have he : ∑ p ∈ D.support, f p = 0 := by
    have hn : (Module.finrank k (algebraicClosure k K) : ℤ) ≠ 0 := by
      exact_mod_cast (FunctionField.fullConstants_degree_pos k K).ne'
    apply mul_left_cancel₀ hn
    rw [mul_zero,Finset.mul_sum,← hd,Divisor.degree,Finsupp.liftAddHom_apply]
    apply Finset.sum_congr rfl
    intro p _
    change _ = D p * (p.deg : ℤ)
    have hdeg : p.deg = Module.finrank k (algebraicClosure k K) * weight p :=
      Place.deg_forgetConstants (K := k) (p.extendConstants (algebraicClosure k K))
    rw [hdeg,Nat.cast_mul,hD]
    unfold f
    ring
  have hm : s ∈ D.support := Finsupp.mem_support_iff.mpr (by rw [hD]; obtain ⟨m,hm⟩ := ho; omega)
  have hso : Odd (f s) := Int.odd_mul.mpr ⟨ho,by exact_mod_cast (odd_iff s h2 hc).mp hs⟩
  by_contra! h
  have hv : (2 : ℤ) ∣ ∑ p ∈ D.support.erase s, f p := by
    apply Finset.dvd_sum
    intro p hp
    rw [← even_iff_two_dvd,← Int.not_odd_iff_even]
    intro hp'
    obtain ⟨h1,h2'⟩ := Int.odd_mul.mp hp'
    exact Int.not_odd_iff_even.mpr (h p (Finset.mem_erase.mp hp).1 ((odd_iff p h2 hc).mpr (by exact_mod_cast h2'))) h1
  rw [← Finset.sum_erase_add _ _ hm] at he
  obtain ⟨n,hn⟩ := hso
  omega
#print axioms companion

theorem cert_sound (s : Place k K) (h2 : (2 : K) ≠ 0) {c : algebraicClosure k K}
    (hc : ¬IsSquare c) (hs : ¬IsSquare (j s (c : K)))
    {m r d x : K} (hm : m ≠ 0) (ho : Odd (s.ord m)) (hm' : s.adicValuation m < 1)
    (hr : Odd (s.ord r)) (hd : ∀ p : Place k K, p ≠ s → 1 ≤ p.adicValuation d)
    (h : Cert (c : K) m r d x) : ¬IsSquare x := by
  obtain ⟨b,t,hb,hmark,hpair⟩ := h
  have hn : (c : K) ≠ 0 := by
    intro e
    exact hs (by rw [e,map_zero]; exact IsSquare.zero)
  have hv (p : Place k K) : p.adicValuation (c : K) = 1 := by
    let C := algebraicClosure k K
    let q := p.extendConstants C
    change q.adicValuation (algebraMap C K c) = 1
    rw [q.adicValuation_eq_exp_neg_ord (show algebraMap C K c ≠ 0 from hn),q.ord_algebraMap,neg_zero,WithZero.exp_zero]
  have hsmall := ball_small s h2 (hv s) hs hm ho hm' hmark
  have he : s.adicValuation (b*r) = 1 := by
    have e := s.adicValuation.map_add_eq_of_lt_right
      (show s.adicValuation (b*r-1) < s.adicValuation 1 by rwa [map_one])
    rwa [sub_add_cancel,map_one] at e
  have hr0 : r ≠ 0 := by intro e; simp [e] at he
  rw [s.adicValuation_eq_exp_neg_ord (mul_ne_zero hb hr0),← WithZero.exp_zero,
    WithZero.exp_inj,s.ord_mul hb hr0] at he
  have hob : Odd (s.ord b) := by
    obtain ⟨n,e⟩ := hr
    exact ⟨-n-1,by omega⟩
  obtain ⟨p,hp,hpc,hpo⟩ := companion s h2 hc hs hb hob
  have hh := pair_small p h2 (hv p) hpc hb hpo hpair
  rw [map_mul] at hh
  have hlt := lt_of_le_of_lt (le_mul_of_one_le_left zero_le (hd p hp)) hh
  let u := Units.mk0 (c : K) hn
  have hu (q : Place k K) : q.ord u = 0 := (q.extendConstants (algebraicClosure k K)).ord_algebraMap c
  have hn' : ¬IsSquare (u : K) := fun h => hs (h.map _)
  exact (nonsquare_test (k := k) Set.finite_empty h2 hn' hu x).mpr
    ⟨t,p,Set.notMem_empty _,hpc,hlt⟩
#print axioms cert_sound

end Acta.FF
