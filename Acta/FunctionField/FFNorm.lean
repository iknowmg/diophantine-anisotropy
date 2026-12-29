import FFParameters
open AlgebraicCurve EM18.Park FunctionField.IdeleGroup
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 800000
variable {K : Type} [Field K]

theorem quad_norm_iff (c b : K) :
    (∃ z : QuadraticAlgebra K c 0, Algebra.norm K z = b) ↔ BinaryNorm c b := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    refine ⟨x,y,?_⟩
    rw [qa_norm,QuadraticAlgebra.norm_def]
    simp
    ring
  · rintro ⟨x,y,rfl⟩
    refine ⟨⟨x,y⟩,?_⟩
    rw [qa_norm,QuadraticAlgebra.norm_def]
    simp
    ring

theorem norm_iff_of_root {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ 2) {c : K} (hc : ¬IsSquare c)
    (u : L) (hu : u*u = algebraMap K L c) (b : K) :
    (∃ z : L, Algebra.norm K z = b) ↔ BinaryNorm c b := by
  let : Fact (¬IsSquare c) := ⟨hc⟩
  let f : QuadraticAlgebra K c 0 →ₐ[K] L := QuadraticAlgebra.lift
    ⟨u,by rw [hu,zero_smul,add_zero,Algebra.smul_def,mul_one]⟩
  have he : Module.finrank K (QuadraticAlgebra K c 0) = Module.finrank K L :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (show Function.Injective f.toLinearMap from f.injective))
      (by rwa [QuadraticAlgebra.finrank_eq_two])
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
      (show Function.Injective f.toLinearMap from f.injective)
  let e := AlgEquiv.ofBijective f ⟨f.injective,hs⟩
  rw [← quad_norm_iff]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨e.symm z,Algebra.norm_eq_of_algEquiv _ _⟩
  · rintro ⟨z,rfl⟩
    exact ⟨e z,Algebra.norm_eq_of_algEquiv _ _⟩


variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L]
    [IsGalois K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]

theorem local_iff (w : Place k L) {c : K} (hc : ¬IsSquare (j (w.restrict K) c))
    (u : L) (hu : u*u = algebraMap K L c) (b : K) :
    (∃ z : w.adicCompletion, Algebra.norm (w.restrict K).adicCompletion z =
      j (w.restrict K) b) ↔ BinaryNorm (j (w.restrict K) c) (j (w.restrict K) b) := by
  have hd := (decompositionGroup (K := K) w).card_le_card_group
  rw [decompositionGroup_card_eq_completion_finrank,IsGalois.card_aut_eq_finrank,
    Algebra.IsQuadraticExtension.finrank_eq_two K L] at hd
  refine norm_iff_of_root hd hc (j w u) ?_ _
  rw [← map_mul,hu]
  exact Place.adicCompletionComap_algebraMap_algebraMap K w c
#print axioms local_iff

section Units
omit [HasPrincipalDivisors k K]
variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FunctionField k K] (p : Place k K)

theorem unit_norm (h2 : (2 : k) ≠ 0) {c b : K} (hc : p.adicValuation c = 1)
    (hn : ¬IsSquare (j p c)) (hb : p.adicValuation b = 1) :
    BinaryNorm (j p c) (j p b) := by
  let : Module.Finite k p.ResidueField := (FunctionField.isCurveOver k K).finiteResidue p
  let : Finite p.ResidueField := Module.finite_of_finite k
  let R := p.toValuationSubring
  let f := IsLocalRing.residue R
  let u : R := ⟨_,p.mem_iff_adicValuation_le_one.mpr hc.le⟩
  let v : R := ⟨_,p.mem_iff_adicValuation_le_one.mpr hb.le⟩
  have hu : ¬IsSquare (f u) := residue_nonsq p (two_up h2) u hc hn
  have hv : f v ≠ 0 := fun h => (residue_small p v h).ne hb
  obtain ⟨x,hx⟩ := discr_nonsquare (two_up (K := p.ResidueField) h2) hv
  obtain ⟨a,ha⟩ := IsLocalRing.residue_surjective (R := R) x
  let w := a^2-v
  have hw : ¬IsSquare (f w) := by
    change f a = _ at ha
    unfold w
    rwa [map_sub,map_pow,ha]
  have hw' : p.adicValuation (w : K) = 1 := by
    apply (p.adicValuation_coe_eq_one_iff w).mpr
    by_contra e
    have h : f w = 0 := (IsLocalRing.residue_eq_zero_iff w).mpr e
    exact hw (by rw [h]; exact IsSquare.zero)
  have he : IsSquare (j p ((w*u : R) : K)) := by
    by_contra h
    apply residue_nonsq p (two_up h2) (w*u) _ h
    · rw [map_mul]; exact nonsq_mul hw hu
    · change p.adicValuation ((w:K)*c) = 1
      rw [map_mul,hw',hc,one_mul]
  change IsSquare (j p (((a:K)^2-b)*c)) at he
  rw [map_mul,map_sub,map_pow] at he
  obtain ⟨y,hy⟩ := he
  have h0 : j p c ≠ 0 := fun e => hn (by rw [e]; exact IsSquare.zero)
  refine ⟨j p a,y/j p c,?_⟩
  field_simp
  linear_combination -hy

theorem even_norm (h2 : (2 : k) ≠ 0) {c b : K} (hc : p.adicValuation c = 1)
    (hn : ¬IsSquare (j p c)) (hb : b ≠ 0) (ho : Even (p.ord b)) :
    BinaryNorm (j p c) (j p b) := by
  obtain ⟨π,hπ⟩ := p.exists_ord_eq_one
  have hp : π ≠ 0 := by intro e; rw [e,p.ord_zero] at hπ; omega
  obtain ⟨n,h⟩ := ho
  let t := π ^ (-n)
  have ht : t ≠ 0 := zpow_ne_zero _ hp
  have he : p.ord (b*t^2) = 0 := by
    rw [p.ord_mul hb (pow_ne_zero _ ht),pow_two,p.ord_mul ht ht]
    unfold t
    rw [p.ord_zpow,hπ,h]
    ring
  have hv : p.adicValuation (b*t^2) = 1 := by
    rw [p.adicValuation_eq_exp_neg_ord (mul_ne_zero hb (pow_ne_zero _ ht)),he,
      neg_zero,WithZero.exp_zero]
  obtain ⟨x,y,hxy⟩ := unit_norm p h2 hc hn hv
  rw [map_mul,map_pow] at hxy
  refine ⟨x/j p t,y/j p t,?_⟩
  have ht' := (map_ne_zero (j p)).mpr ht
  field_simp
  linear_combination hxy
end Units
#print axioms even_norm

section Parity
omit [HasPrincipalDivisors k K]
variable (p : Place k K)

theorem even_of_norm (h2 : (2 : K) ≠ 0) {c b : K} (hc : p.adicValuation c = 1)
    (hn : ¬IsSquare (j p c)) (hb : b ≠ 0) (h : BinaryNorm (j p c) (j p b)) :
    Even (p.ord b) := by
  obtain ⟨x,y,hxy⟩ := h
  have hd : DenseRange (j p) := by
    have hh := FunctionField.denseRange_pi_placeCompletion (fun _ : Unit => p)
      (fun _ _ _ => Subsingleton.elim _ _)
    exact (Function.surjective_eval ()).denseRange.comp hh (continuous_apply ())
  let f (z : p.adicCompletion × p.adicCompletion) :=
    (z.1^2-j p c*z.2^2-j p b)/j p b
  have ho : IsOpen {z : p.adicCompletion | Valued.v z < 1} := by
    simpa only [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball p.adicCompletion 1
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨u,v⟩,hu⟩ := (hd.prodMap hd).exists_mem_open (ho.preimage hf)
    ⟨(x,y),by change Valued.v (f (x,y)) < 1; simp [f,← hxy]⟩
  change Valued.v (((j p u)^2-j p c*(j p v)^2-j p b)/j p b) < 1 at hu
  rw [← map_pow,← map_pow,← map_mul,← map_sub,← map_sub,← map_div₀,val_j,map_div₀,
    div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hb))] at hu
  have he := p.adicValuation.map_add_eq_of_lt_right hu
  rw [sub_add_cancel,norm_val p h2 hc hn] at he
  have aux (a : K) (ha : p.adicValuation a ^ 2 = p.adicValuation b) : Even (p.ord b) := by
    have h0 : a ≠ 0 := by intro e; rw [e,map_zero,zero_pow (by decide : 2 ≠ 0)] at ha; exact (map_ne_zero _).mpr hb ha.symm
    rw [← map_pow,p.adicValuation_eq_exp_neg_ord (pow_ne_zero _ h0),
      p.adicValuation_eq_exp_neg_ord hb,WithZero.exp_inj,neg_inj,pow_two,p.ord_mul h0 h0] at ha
    exact ⟨_,ha.symm⟩
  rcases max_choice (p.adicValuation u^2) (p.adicValuation v^2) with e|e
  · exact aux u (e.symm.trans he)
  · exact aux v (e.symm.trans he)
end Parity
#print axioms even_of_norm

end Acta.FF
