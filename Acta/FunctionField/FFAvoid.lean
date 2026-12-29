import FFBinary
open AlgebraicCurve
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

private theorem detect_extension_away {S : Set (Place k K)} (hS : S.Finite) (h2 : (2 : K) ≠ 0) {L : Type}
    [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]
    {u : L} (hu : ¬IsSquare u) : ∃ w : Place k L, w.restrict K ∉ S ∧ ¬IsSquare (j w u) := by
  let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
  let : Algebra (RatFunc k) L := pres.val
  let : IsScalarTower k (RatFunc k) L := pres.property.1
  let : FunctionField k L := pres.property.2
  have hL : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap K L)).mpr h2
  exact (nonsquare_iff_away (finite_above (L := L) hS) hL _).mp hu

set_option maxHeartbeats 800000 in
theorem common_place_away {S : Set (Place k K)} (hS : S.Finite) (h2 : (2 : K) ≠ 0) {c x : K}
    (hc : ¬IsSquare c) (hx : ¬IsSquare x) :
    ∃ p : Place k K, p ∉ S ∧ ¬IsSquare (j p c) ∧ ¬IsSquare (j p x) := by
  have hn : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
  by_cases hp : IsSquare (c*x)
  · obtain ⟨p,hs,hp'⟩ := (nonsquare_iff_away hS h2 c).mp hc
    refine ⟨p,hs,hp',fun h => hp' ?_⟩
    have e := (hp.map (j p)).div h
    rwa [map_mul,mul_div_cancel_right₀ _ ((map_ne_zero (j p)).mpr hn)] at e
  let : Fact (¬IsSquare (c*x)) := ⟨hp⟩
  let : IsGalois K (QuadraticAlgebra K (c*x) 0) := quadratic_galois h2 _
  obtain ⟨w,hs,hw⟩ := detect_extension_away hS h2
    (survives_product_extension h2 hc hx)
  refine ⟨w.restrict K,hs,simultaneous w hw hn ⟨QuadraticAlgebra.omega,?_⟩⟩
  ext <;> simp [QuadraticAlgebra.omega]


theorem common_unit_away {S : Set (Place k K)} (hS : S.Finite) (h2 : (2 : K) ≠ 0)
    {c x : K} (hc : ¬IsSquare c) (hx : ¬IsSquare x) :
    ∃ p : Place k K, p ∉ S ∧ p.ord x = 0 ∧ ¬IsSquare (j p c) ∧ ¬IsSquare (j p x) := by
  classical
  let : HasPrincipalDivisors k K := (FunctionField.isCurveOver k K).toHasPrincipalDivisors
  have hn : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
  obtain ⟨D,hD,_⟩ := HasPrincipalDivisors.exists_divisor (K := k) x hn
  obtain ⟨p,hp,hpc,hpx⟩ := common_place_away (hS.union D.support.finite_toSet) h2 hc hx
  exact ⟨p,fun h => hp (Or.inl h), (hD p).symm.trans
    (Finsupp.notMem_support_iff.mp (fun h => hp (Or.inr h))),hpc,hpx⟩
#print axioms common_unit_away

section Residue
omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
variable (p : Place k K)

theorem residue_small (u : p.toValuationSubring) (h : IsLocalRing.residue _ u = 0) :
    p.adicValuation (u : K) < 1 := by
  apply lt_of_le_of_ne (p.mem_iff_adicValuation_le_one.mp u.property)
  intro he
  exact ((IsLocalRing.residue_eq_zero_iff u).mp h : ¬ IsUnit u)
    ((p.adicValuation_coe_eq_one_iff u).mp he)

theorem residue_nonsq (h2 : (2 : K) ≠ 0) (u : p.toValuationSubring)
    (hu : p.adicValuation (u : K) = 1) (hn : ¬IsSquare (j p u)) :
    ¬IsSquare (IsLocalRing.residue _ u) := by
  rintro ⟨z,hz⟩
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective z
  have he := residue_small p (u-a*a) (by rw [map_sub,map_mul,hz,sub_self])
  change p.adicValuation ((u : K) - (a:K)*a) < 1 at he
  have h0 : (u : K) ≠ 0 := by intro e; rw [e,map_zero] at hu; exact zero_ne_one hu
  have ha : (a : K) ≠ 0 := by intro e; rw [e,zero_mul,sub_zero,hu] at he; exact lt_irrefl _ he
  have h := near_square p h2 ((a:K)*a/u) (by
    rw [div_sub_one h0,map_div₀,hu,div_one,← neg_sub,Valuation.map_neg]; exact he)
  rw [map_div₀,map_mul] at h
  have hh := (show IsSquare (j p a * j p a) from ⟨_,rfl⟩).div h
  rw [div_div_cancel₀ (mul_ne_zero ((map_ne_zero (j p)).mpr ha) ((map_ne_zero (j p)).mpr ha))] at hh
  exact hn hh
end Residue

set_option maxHeartbeats 1000000 in
theorem nonsquare_test {S : Set (Place k K)} (hS : S.Finite) (h2 : (2 : K) ≠ 0)
    {c : Kˣ} (hc : ¬IsSquare (c : K)) (hu : ∀ p : Place k K, p.ord c = 0) (x : K) :
    ¬IsSquare x ↔ ∃ t : K, ∃ p : Place k K, p ∉ S ∧ ¬IsSquare (j p c) ∧
      p.adicValuation ((c : K)*x*t^2-1) < 1 := by
  constructor
  · intro hx
    obtain ⟨p,hp,ho,hpc,hpx⟩ := common_unit_away hS h2 hc hx
    have hv : p.adicValuation (c : K) = 1 := by
      rw [p.adicValuation_eq_exp_neg_ord c.ne_zero,hu,neg_zero,WithZero.exp_zero]
    have hn : x ≠ 0 := fun h => hx (h ▸ IsSquare.zero)
    have hw : p.adicValuation x = 1 := by
      rw [p.adicValuation_eq_exp_neg_ord hn,ho,neg_zero,WithZero.exp_zero]
    let a : p.toValuationSubring := ⟨_,p.mem_iff_adicValuation_le_one.mpr hv.le⟩
    let b : p.toValuationSubring := ⟨_,p.mem_iff_adicValuation_le_one.mpr hw.le⟩
    let : Module.Finite k p.ResidueField := (FunctionField.isCurveOver k K).finiteResidue p
    let : Finite p.ResidueField := Module.finite_of_finite k
    let f := IsLocalRing.residue p.toValuationSubring
    have ha : ¬IsSquare (f a) := residue_nonsq p h2 a hv hpc
    have hb : ¬IsSquare (f b) := residue_nonsq p h2 b hw hpx
    obtain ⟨z,hz⟩ := EM18.Park.nonsq_mul ha hb
    have h0 : z ≠ 0 := by
      intro e
      rw [e,zero_mul] at hz
      exact (mul_ne_zero (fun e : f a = 0 => ha (e ▸ IsSquare.zero)) (fun e : f b = 0 => hb (e ▸ IsSquare.zero))) hz
    obtain ⟨t,ht⟩ := IsLocalRing.residue_surjective (R := p.toValuationSubring) z⁻¹
    refine ⟨t,p,hp,hpc,?_⟩
    have he : (c : K)*x*(t:K)^2-1 = ((a*b*t^2-1 : p.toValuationSubring) : K) := by simp [a,b]
    rw [he]
    apply residue_small
    change f t = _ at ht
    change f _ = _
    rw [map_sub,map_one,map_mul,map_mul,map_pow,hz,ht,← pow_two,inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ h0),sub_self]
  · rintro ⟨t,p,_,hp,ht⟩ hx
    have h := near_square p h2 _ ht
    have hn : (c : K)*x*t^2 ≠ 0 := by
      intro e
      rw [e,zero_sub,Valuation.map_neg,map_one] at ht
      exact lt_irrefl _ ht
    rw [mul_assoc] at hn h
    have he := h.div ((hx.mul (IsSquare.sq t)).map (j p))
    rw [map_mul,mul_div_cancel_right₀ _ ((map_ne_zero (j p)).mpr (right_ne_zero_of_mul hn))] at he
    exact hp he
#print axioms nonsquare_test

end Acta.FF
