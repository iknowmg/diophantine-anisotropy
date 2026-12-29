import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.Approximation
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Cohomology.ClassHerbrand
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.NormLocalCriterion
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.ClassGroupNorm
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.SplitGenerator
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
open AlgebraicCurve FunctionField
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

section Generator
omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
theorem generator_lift {L : Type} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] (w : Place k L) {x : K}
    (b : L) (hb : b*b = algebraMap K L x)
    (hs : IsSquare (algebraMap K (w.restrict K).adicCompletion x)) :
    ∃ t : (w.restrict K).adicCompletion,
      algebraMap (w.restrict K).adicCompletion w.adicCompletion t = (algebraMap L w.adicCompletion) b := by
  obtain ⟨t,ht⟩ := hs
  let f := algebraMap (w.restrict K).adicCompletion w.adicCompletion
  have he : (f t)^2 = ((algebraMap L w.adicCompletion) b)^2 := by
    rw [sq,sq,← map_mul,← ht,← map_mul,hb]
    exact (Place.adicCompletionComap_algebraMap_algebraMap K w x).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨t,h⟩
  · exact ⟨-t,by change f (-t) = _; rw [map_neg,h,neg_neg]⟩
end Generator
#print axioms generator_lift

section Split
omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
theorem split_norm {L : Type} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]
    (w : Place k L) {x : K} (b : L) (hb : b*b = algebraMap K L x)
    (hg : Algebra.adjoin K {b} = ⊤)
    (hs : IsSquare (algebraMap K (w.restrict K).adicCompletion x)) :
    Function.Surjective (IdeleGroup.localNorm (K := K) w) := by
  obtain ⟨t,ht⟩ := generator_lift w b hb hs
  exact IdeleGroup.localNorm_surjective_of_completion_finrank_eq_one w
    (IdeleGroup.completion_finrank_eq_one_of_generator w b hg t ht)
end Split
#print axioms split_norm

theorem quadratic_galois (h2 : (2 : K) ≠ 0) (x : K) [Fact (¬IsSquare x)] :
    IsGalois K (QuadraticAlgebra K x 0) := by
  let L := QuadraticAlgebra K x 0
  exact show IsGalois K L from by
    apply IsGalois.of_card_aut_eq_finrank
    have hu : Nat.card (L ≃ₐ[K] L) ≤ Module.finrank K L := by
      rw [Nat.card_eq_fintype_card]
      exact AlgEquiv.card_le
    have hd : (QuadraticAlgebra.starAlgEquiv : L ≃ₐ[K] L) ≠ 1 := by
      intro he
      have h := congrArg (fun f : L ≃ₐ[K] L => (f QuadraticAlgebra.omega).im) he
      change -(1:K) = 1 at h
      exact h2 (by linear_combination -h)
    let : Nontrivial (L ≃ₐ[K] L) := ⟨_,_,hd⟩
    have hl := Finite.one_lt_card (α := L ≃ₐ[K] L)
    rw [QuadraticAlgebra.finrank_eq_two] at hu ⊢
    omega

theorem detect_away
    (S : Set (Place k K)) (h2 : (2 : K) ≠ 0) {x : K} (hx : ¬IsSquare x)
    (h : ∀ (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
      [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L] [IsGalois K L]
      [HasPrincipalDivisors k K] [HasPrincipalDivisors k L],
      ∃ w : Place k L, w.restrict K ∉ S ∧ ¬ Function.Surjective (IdeleGroup.localNorm (K := K) w)) :
    ∃ p : Place k K, p ∉ S ∧ ¬IsSquare (algebraMap K p.adicCompletion x) := by
  let : NeZero (2 : K) := ⟨h2⟩
  let : Fact (¬IsSquare x) := ⟨hx⟩
  let L := QuadraticAlgebra K x 0
  let : Algebra.IsQuadraticExtension K L := ⟨QuadraticAlgebra.finrank_eq_two x 0⟩
  let : IsGalois K L := quadratic_galois h2 x
  let : HasPrincipalDivisors k K := (FunctionField.isCurveOver k K).toHasPrincipalDivisors
  let : HasPrincipalDivisors k L :=
    (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K L).toHasPrincipalDivisors
  obtain ⟨w,hw',hw⟩ := h L
  refine ⟨w.restrict K,hw',fun hs => hw (split_norm w QuadraticAlgebra.omega ?_
    QuadraticAlgebra.adjoin_omega_eq_top hs)⟩
  ext <;> simp [L,QuadraticAlgebra.omega]
#print axioms detect_away

theorem detect_of_nonsplit
    (h2 : (2 : K) ≠ 0) {x : K} (hx : ¬IsSquare x)
    (h : ∀ (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
      [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L] [IsGalois K L]
      [HasPrincipalDivisors k K] [HasPrincipalDivisors k L],
      ∃ w : Place k L, ¬ Function.Surjective (IdeleGroup.localNorm (K := K) w)) :
    ∃ p : Place k K, ¬IsSquare (algebraMap K p.adicCompletion x) := by
  obtain ⟨p,_,hp⟩ := detect_away (k := k) ∅ h2 hx (by
    intro L _ _ _ _ _ _ _ _ _
    obtain ⟨w,hw⟩ := h L
    exact ⟨w,by simp,hw⟩)
  exact ⟨p,hp⟩

private theorem trivial_card {G H : Type*} [CommGroup G] [CommGroup H] (N : G →* H)
    (hs : Function.Surjective N) : Nat.card (H ⧸ N.range) = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun y => ?_⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N.range y
  exact (QuotientGroup.eq_one_iff a).mpr (hs a)
set_option maxHeartbeats 800000 in

omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
theorem nonsplit_of_index {L : Type} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L]
    [IsGalois K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]
    (hi : Module.finrank K L ≤ Nat.card
      (IdeleClassGroup k K ⧸ (IdeleClassGroup.norm (k := k) (K := K) (L := L)).range))
    (hl : ∀ a : IdeleGroup k K,
      (∀ w : Place k L, a (w.restrict K) ∈ (IdeleGroup.localNorm (K := K) w).range) →
      a ∈ (IdeleGroup.norm (k := k) (K := K) (L := L)).range) :
    ∃ w : Place k L, ¬ Function.Surjective (IdeleGroup.localNorm (K := K) w) := by
  by_contra! h
  let N := IdeleClassGroup.norm (k := k) (K := K) (L := L)
  have hs : Function.Surjective N := by
    intro a
    obtain ⟨b,rfl⟩ := IdeleClassGroup.mk_surjective (k := k) (K := K) a
    obtain ⟨u,hu⟩ := hl b (fun w => h w _)
    exact ⟨IdeleClassGroup.mk u,by rw [← hu]; rfl⟩
  have he := trivial_card (G := IdeleClassGroup k L) (H := IdeleClassGroup k K) N hs
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K L,he] at hi
  exact (by decide : ¬ (2:ℕ) ≤ 1) hi
#print axioms nonsplit_of_index

set_option maxHeartbeats 900000 in
theorem nonsquare_iff_local (h2 : (2 : K) ≠ 0) (x : K) :
    ¬IsSquare x ↔ ∃ p : Place k K, ¬IsSquare (algebraMap K p.adicCompletion x) := by
  constructor
  · intro hx
    apply detect_of_nonsplit h2 hx
    intro L _ _ _ _ _ _ _ _ _
    let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
    let : Algebra (RatFunc k) L := pres.val
    let : IsScalarTower k (RatFunc k) L := pres.property.1
    let : FunctionField k L := pres.property.2
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
    exact nonsplit_of_index (IdeleClassGroup.finrank_le_card_normQuotient (k := k) g hg)
      (fun a => (IdeleGroup.mem_norm_range_iff_forall_localNorm (L := L) a).mpr)
  · rintro ⟨p,hp⟩ hs
    exact hp (hs.map _)
#print axioms nonsquare_iff_local

section Avoid
variable {L : Type} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] [IsGalois K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]
set_option maxHeartbeats 900000
open IdeleGroup

omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L] in
theorem finite_above {S : Set (Place k K)} (hS : S.Finite) :
    {w : Place k L | w.restrict K ∈ S}.Finite := by
  have hf (p : Place k K) : {w : Place k L | w.restrict K = p}.Finite :=
    Place.finite_setOf_restrict_eq p
  exact (hS.biUnion (fun p _ => hf p)).subset fun w hw =>
    Set.mem_biUnion hw rfl

theorem adjust (S : Set (Place k K)) (hS : S.Finite) (a : IdeleGroup k K) :
    ∃ x : Kˣ, ∀ w : Place k L, w.restrict K ∈ S →
      (a / principalIdele k K x) (w.restrict K) ∈ (localNorm (K := K) w).range := by
  classical
  let : Finite S := hS
  let T := {w : Place k L | w.restrict K ∈ S}
  let : Finite T := finite_above hS
  let P := ∀ p : S, p.val.adicCompletionˣ
  let U (w : T) : Set P := {y | a (w.val.restrict K) / y ⟨_,w.property⟩ ∈
    (localNorm (K := K) w.val).range}
  have ho : IsOpen (⋂ w : T, U w) := by
    apply isOpen_iInter_of_finite
    intro w
    have hc : Continuous (fun y : P => a (w.val.restrict K) / y ⟨_,w.property⟩) :=
      continuous_const.div' (continuous_apply _)
    exact (isOpen_localNorm_range (K := K) w.val).preimage hc
  have hn : (⋂ w : T, U w).Nonempty := by
    refine ⟨fun p => a p.val,Set.mem_iInter.mpr fun w => ?_⟩
    change a _ / a _ ∈ (localNorm (K := K) w.val).range
    rw [div_self']
    exact Subgroup.one_mem _
  obtain ⟨x,hx⟩ := (denseRange_pi_placeCompletionUnits (fun p : S => p.val)
    Subtype.val_injective).exists_mem_open ho hn
  exact ⟨x,fun w hw => Set.mem_iInter.mp hx ⟨w,hw⟩⟩

end Avoid
open IdeleGroup
set_option maxHeartbeats 800000 in

theorem nonsplit_away {L : Type} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L]
    [IsGalois K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]
    {S : Set (Place k K)} (hS : S.Finite)
    (hi : Module.finrank K L ≤ Nat.card
      (IdeleClassGroup k K ⧸ (IdeleClassGroup.norm (k := k) (K := K) (L := L)).range))
    (hl : ∀ a : IdeleGroup k K,
      (∀ w : Place k L, a (w.restrict K) ∈ (IdeleGroup.localNorm (K := K) w).range) →
      a ∈ (IdeleGroup.norm (k := k) (K := K) (L := L)).range) :
    ∃ w : Place k L, w.restrict K ∉ S ∧ ¬ Function.Surjective (IdeleGroup.localNorm (K := K) w) := by
  by_contra! h
  let N := IdeleClassGroup.norm (k := k) (K := K) (L := L)
  have hs : Function.Surjective N := by
    intro a
    obtain ⟨b,rfl⟩ := IdeleClassGroup.mk_surjective (k := k) (K := K) a
    obtain ⟨x,hx⟩ := adjust (L := L) S hS b
    obtain ⟨u,hu⟩ := hl (b / principalIdele k K x) (by
      intro w
      by_cases hw : w.restrict K ∈ S
      · exact hx w hw
      · exact h w hw _)
    have he : IdeleClassGroup.mk (principalIdele k K x) = 1 :=
      (QuotientGroup.eq_one_iff (N := principalSubgroup k K) _).mpr ⟨x,rfl⟩
    refine ⟨IdeleClassGroup.mk u,?_⟩
    change IdeleClassGroup.mk (IdeleGroup.norm (K := K) u) = _
    rw [hu,map_div,he,div_one]
  have he := trivial_card (G := IdeleClassGroup k L) (H := IdeleClassGroup k K) N hs
  rw [Algebra.IsQuadraticExtension.finrank_eq_two K L,he] at hi
  exact (by decide : ¬ (2:ℕ) ≤ 1) hi
#print axioms nonsplit_away


set_option maxHeartbeats 900000 in
theorem nonsquare_iff_away {S : Set (Place k K)} (hS : S.Finite) (h2 : (2 : K) ≠ 0) (x : K) :
    ¬IsSquare x ↔ ∃ p : Place k K, p ∉ S ∧ ¬IsSquare (algebraMap K p.adicCompletion x) := by
  constructor
  · intro hx
    apply detect_away S h2 hx
    intro L _ _ _ _ _ _ _ _ _
    let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
    let : Algebra (RatFunc k) L := pres.val
    let : IsScalarTower k (RatFunc k) L := pres.property.1
    let : FunctionField k L := pres.property.2
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
    exact nonsplit_away hS (IdeleClassGroup.finrank_le_card_normQuotient (k := k) g hg)
      (fun a => (IdeleGroup.mem_norm_range_iff_forall_localNorm (L := L) a).mpr)
  · rintro ⟨p,_,hp⟩ hs
    exact hp (hs.map _)
#print axioms nonsquare_iff_away

end Acta.FF
