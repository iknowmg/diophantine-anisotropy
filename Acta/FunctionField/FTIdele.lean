import FTCertificate
open AlgebraicCurve FunctionField FunctionField.IdeleGroup EM18.Park
open scoped AlgebraicCurve.Place Classical
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L]
    [IsGalois K L] [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]
variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

def Compatible (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors k L] :=
  ∀ (w : Place k L) (x : (w.restrict K).adicCompletionˣ),
    IdeleClassGroup.mk (placeIdele (w.restrict K) x) ∈
      (IdeleClassGroup.norm (k := k) (K := K) (L := L)).range ↔
      x ∈ (localNorm (K := K) w).range

theorem point_bad (h2 : (2:k) ≠ 0) (H : Compatible k K L)
    {c : Kˣ} (u : L) (hu : u*u = algebraMap K L (c:K))
    (p : Place k K) {b : Kˣ} (h : Ob p c b) : nc L (point p b) ≠ 1 := by
  intro e
  obtain ⟨w,rfl⟩ := Place.exists_restrict_eq (M := L) p
  let q := w.restrict K
  obtain ⟨z,hz⟩ := (H w (component q (principalIdele k K b))).mp
    ((QuotientGroup.eq_one_iff _).mp e)
  exact h ((local_iff w (ob_ns q h2 c.ne_zero h) u hu b).mp ⟨z,congrArg Units.val hz⟩)

theorem local_of_pattern (h2 : (2:k) ≠ 0)
    {c : Kˣ} (u : L) (hu : u*u = algebraMap K L (c:K))
    {a : IdeleGroup k K} (ha : nc L a = 1) (f : Place k K → Kˣ)
    (hf : ∀ p, component p a = component p (principalIdele k K (f p))) :
    ∃ b : Kˣ, ∀ p : Place k K, BinaryNorm (j p c) (j p ((f p:K) / b)) := by
  obtain ⟨b,v,hv⟩ := principal_of_trivial ha
  refine ⟨b,fun p => ?_⟩
  obtain ⟨w,rfl⟩ := Place.exists_restrict_eq (M := L) p
  let q := w.restrict K
  by_cases h : IsSquare (j q c)
  · exact split_binary (two_up (K := q.adicCompletion) h2)
      ((map_ne_zero _).mpr c.ne_zero) h
  obtain ⟨z,hz⟩ := norm_component_mem_localNorm_range (K := K) w v
  rw [hv] at hz
  change _ = component q (a / principalIdele k K b) at hz
  rw [map_div,hf,← map_div,← map_div] at hz
  simpa only [Units.val_div_eq_div_val] using (local_iff w h u hu ((f q / b : Kˣ) : K)).mp ⟨z,congrArg Units.val hz⟩

theorem trivial_of_local {c : Kˣ} (u : L) (hu : u*u = algebraMap K L (c:K))
    (hg : Algebra.adjoin K {u} = ⊤)
    (a : IdeleGroup k K) (f : Place k K → Kˣ)
    (hf : ∀ p, component p a = component p (principalIdele k K (f p)))
    (hn : ∀ p : Place k K, BinaryNorm (j p c) (j p (f p))) :
    nc L a = 1 := by
  let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
  let : Algebra (RatFunc k) L := pres.val
  let : IsScalarTower k (RatFunc k) L := pres.property.1
  let : FunctionField k L := pres.property.2
  have he : a ∈ (FunctionField.IdeleGroup.norm (K := K) (L := L)).range := by
    apply (mem_norm_range_iff_forall_localNorm (L := L) a).mpr
    intro w
    let q := w.restrict K
    by_cases h : IsSquare (j q c)
    · exact split_norm w u hu hg h _
    change component q a ∈ _
    rw [hf]
    obtain ⟨z,hz⟩ := (local_iff w h u hu (f q)).mpr (hn q)
    have h0 : z ≠ 0 := by
      intro e
      rw [e,Algebra.norm_zero] at hz
      exact (map_ne_zero (j q)).mpr (f q).ne_zero hz.symm
    exact ⟨Units.mk0 z h0,Units.ext hz⟩
  obtain ⟨b,hb⟩ := he
  exact (QuotientGroup.eq_one_iff (IdeleClassGroup.mk a)).mpr
    ⟨IdeleClassGroup.mk b,by rw [← hb]; rfl⟩
#print axioms point_bad
#print axioms local_of_pattern
#print axioms trivial_of_local

theorem another (h2 : (2:k) ≠ 0) (H : Compatible k K L)
    {c : Kˣ} (u : L) (hu : u*u = algebraMap K L (c:K))
    (hg : Algebra.adjoin K {u} = ⊤)
    (s : Place k K) {b : Kˣ} (h : Ob s c b) : ∃ p : Place k K, p ≠ s ∧ Ob p c b := by
  by_contra! hbad
  have he : nc L (principalIdele k K b) = 1 := by
    have e : IdeleClassGroup.mk (principalIdele k K b) = 1 :=
      (QuotientGroup.eq_one_iff (N := principalSubgroup k K) _).mpr ⟨b,rfl⟩
    unfold nc
    rw [MonoidHom.comp_apply,e,map_one]
  have ht := trivial_of_local (c := c) u hu hg (principalIdele k K b / point s b)
    (fun p => b / atP s b p) (by intro p; rw [map_div,point_eq,map_div,map_div])
    (by
      intro p
      by_cases hp : p = s
      · simp only [atP,ite_eq_left hp,div_self',Units.val_one,map_one]
        exact ⟨1,0,by ring⟩
      simp only [atP,ite_eq_right hp,div_one]
      by_contra e
      exact hbad p hp e)
  rw [map_div,he,div_eq_one] at ht
  exact point_bad h2 H u hu s h ht.symm

theorem prescribe (h2 : (2:k) ≠ 0) (H : Compatible k K L)
    {c : Kˣ} (u : L) (hu : u*u = algebraMap K L (c:K))
    (s p : Place k K) (l b : Kˣ) (he : p ≠ s) (hs : Ob s c l) (hp : Ob p c b) :
    ∃ v : Kˣ, ∀ q : Place k K, BinaryNorm (j q c)
      (j q ((if q = p then (b:K) else if q = s then (l:K) else 1) / v)) := by
  have h0 := point_bad h2 H u hu s hs
  have h1 := point_bad h2 H u hu p hp
  have hi : Nat.card (NQ k K L) = 2 := indexTwo k K L
  have eq : nc L (point p b * point s l) = 1 := by
    rw [map_mul,← eq_inv_iff_mul_eq_one]
    exact ((Nat.card_eq_two_iff' 1).mp hi).unique h1 (inv_ne_one.mpr h0)
  obtain ⟨v,hv⟩ := local_of_pattern (c := c) h2 u hu eq
    (fun q => atP p b q * atP s l q) (by
      intro q
      rw [map_mul,point_eq,point_eq,map_mul,map_mul])
  refine ⟨v,fun q => ?_⟩
  by_cases e : q = p
  · subst q; simpa [atP,he] using hv p
  by_cases h : q = s
  · subst q; simpa [atP,he.symm] using hv s
  simpa [atP,e,h] using hv q
#print axioms another
#print axioms prescribe

def Reciprocity (k K : Type) [Field k] [Field K] [Algebra k K] :=
  ∀ (L : Type) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L] [IsGalois K L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors k L], Compatible k K L

omit [HasPrincipalDivisors k K] in
theorem places_of_reciprocity (h2 : (2:k) ≠ 0) (H : Reciprocity k K) :
    Companion k K ∧ TwoPlaces k K := by
  let : HasPrincipalDivisors k K := (FunctionField.isCurveOver k K).toHasPrincipalDivisors
  have aux (s : Place k K) (c l : Kˣ) (hs : Ob s c l) :
      (∃ p : Place k K, p ≠ s ∧ Ob p c l) ∧
      ∀ (p : Place k K) (b : Kˣ), p ≠ s → Ob p c b →
      ∃ v : Kˣ, ∀ q : Place k K, BinaryNorm (j q c)
        (j q ((if q = p then (b:K) else if q = s then (l:K) else 1) / v)) := by
    let : Fact (¬IsSquare (c:K)) := ⟨fun h => ob_ns s h2 c.ne_zero hs (h.map _)⟩
    let E := QuadraticAlgebra K (c:K) 0
    let : Algebra.IsQuadraticExtension K E := ⟨QuadraticAlgebra.finrank_eq_two _ 0⟩
    let : IsGalois K E := quadratic_galois (two_up h2) _
    let : HasPrincipalDivisors k E :=
      (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K E).toHasPrincipalDivisors
    let u : E := QuadraticAlgebra.omega
    have hu : u*u = algebraMap K E (c:K) := by ext <;> simp [E,u,QuadraticAlgebra.omega]
    exact ⟨another h2 (H E) u hu QuadraticAlgebra.adjoin_omega_eq_top s hs,
      fun p b h hp => prescribe h2 (H E) u hu s p l b h hs hp⟩
  exact ⟨fun s c l hs => (aux s c l hs).1,
    fun s p c l b h hs hp => (aux s c l hs).2 p b h hp⟩
#print axioms places_of_reciprocity

end Acta.FF
