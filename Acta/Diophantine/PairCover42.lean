import Pair42
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K] {a b : Kˣ}

omit [NumberField K] in
theorem realSplit.half (hr : realSplit a b) (σ : K →+* ℝ) (x : ℝ) :
    HalfAt σ a b x := by
  let φ := Complex.ofRealHom.comp σ
  have hφ : ComplexEmbedding.IsReal φ := by
    apply ComplexEmbedding.isReal_iff.mpr
    ext t
    simp [ComplexEmbedding.conjugate,φ]
  have hv := InfinitePlace.isReal_mk_iff.mpr hφ
  have ee : InfinitePlace.embedding_of_isReal hv = σ := by
    ext t
    apply Complex.ofReal_injective
    rw [InfinitePlace.embedding_of_isReal_apply,InfinitePlace.embedding_mk_eq_of_isReal hφ]
    rfl
  have h := hr _ hv
  rw [ee] at h
  by_cases hb : 0 ≤ σ b
  · exact halfAt_square σ (Real.isSquare_iff.mpr hb) x
  apply half_of_norm
  exact binary_square ((map_ne_zero σ).mpr a.ne_zero)
    (Real.isSquare_iff.mpr (le_of_not_gt (fun ha => h ⟨ha,lt_of_not_ge hb⟩)))

theorem half_at_tame (p : Place K) (h2 : (2 : 𝓞 K) ∉ p.asIdeal)
    (ha : p.ord a = 1) (hn : ¬IsSquare (p.ac a : p.Res))
    (hb : Odd (p.ord b).toAdd) {x : K} (hx : HalfTrace a b x) : x ∈ AtRing p := by
  classical
  obtain ⟨S,hs,_⟩ := good_set a
  have hg : GoodOutside (S.erase p.asIdeal) a := by
    intro r hp hr he
    by_cases h : r = p.asIdeal
    · subst r
      rw [places_eq]
      exact ⟨ha,h2⟩
    exact hs r hp hr (fun e => he (Finset.mem_erase.mpr ⟨h,e⟩))
  apply (at_mem p x).mpr
  apply half_integral hg hx p
  refine ⟨⟨p.isPrime,p.ne_bot,?_⟩,Finset.notMem_erase _ _,?_⟩
  · rw [places_eq]; exact hb
  · rw [places_eq]; exact hn

theorem half_from_nonsplit (hr : realSplit a b) (t : K)
    (hf : ∀ p : Place K, ¬LocalNorm p a b → FinHalf a b p t) : HalfTrace a b t := by
  have he : QuadZero (RingHom.id K) (t^2-1) a b (-(b : K)*a) := by
    apply diagonal_lg K
    · exact fun σ => (quad_half σ t).mpr (hr.half σ _)
    · exact fun σ => (quad_half σ t).mpr (halfAt_complex σ _)
    · intro p
      let : CharZero (p.adicCompletion K) :=
        charZero_of_injective_algebraMap (emb p).injective
      apply (quad_half _ t).mpr
      by_cases h : LocalNorm p a b
      · apply half_of_norm
        exact h
      exact hf p h
  exact (quad_half (RingHom.id K) t).mp he

/-- Half-traces of norm-one elements for the pair (a,b). -/
def halfSet (a b : Kˣ) : Set K := {x | HalfTrace a b x}

omit [NumberField K] in
theorem mem_half_sum (x : K) :
    x ∈ halfSet a b + halfSet a b ↔ plusRel (HalfTrace a) (HalfTrace a) b x := by
  rw [Set.mem_add]
  constructor
  · rintro ⟨t,ht,u,hu,rfl⟩
    exact ⟨t,ht,by rwa [add_sub_cancel_left]⟩
  · rintro ⟨t,ht,hu⟩
    exact ⟨t,ht,x-t,hu,add_sub_cancel _ _⟩

/-- Only the nonsplit places need Hensel lifting. The set may be empty. -/
theorem tame_trace_cover (hr : realSplit a b)
    (ht : ∀ p : Place K, ¬LocalNorm p a b →
      (2 : 𝓞 K) ∉ p.asIdeal ∧ p.ord a = 1 ∧
        ¬IsSquare (p.ac a : p.Res) ∧ Odd (p.ord b).toAdd) :
    halfSet a b + halfSet a b = (semi {p : Place K | ¬LocalNorm p a b} : Set K) := by
  have integral {x : K} (h : x ∈ halfSet a b) :
      x ∈ semi {p : Place K | ¬LocalNorm p a b} := by
    intro p hp
    obtain ⟨h2,ha,hn,hb⟩ := ht p hp
    exact (at_mem p x).mp (half_at_tame p h2 ha hn hb h)
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht',u,hu,rfl⟩ := Set.mem_add.mp hx
    exact Subring.add_mem _ (integral ht') (integral hu)
  · intro hx
    have balls : ∀ p ∈ {r : Place K | ¬LocalNorm r a b}, ∃ c : K, ∃ m : Kˣ,
        ∀ t : K, p.valuation K ((t-c)/(m : K)) ≤ 1 →
          FinHalf a b p t ∧ FinHalf a b p (x-t) := by
      intro p hp
      obtain ⟨h2,ha,_,hb⟩ := ht p hp
      apply at_ball p h2 (FinHalf a b p) _ x (hx p hp)
      intro f sur ker π w e hw y hy
      exact lift_local f sur ker (two_res h2) ha hb π w e hw y hy
    obtain ⟨t,ht'⟩ := patch_local _ (finite_nonsplit a b)
      (fun p t => FinHalf a b p t ∧ FinHalf a b p (x-t)) balls
    exact (mem_half_sum x).mpr ⟨t,half_from_nonsplit hr t (fun p hp => (ht' p hp).1),
      half_from_nonsplit hr (x-t) (fun p hp => (ht' p hp).2)⟩

theorem pair_trace_cover (p q : Place K)
    (hp : (2 : 𝓞 K) ∉ p.asIdeal) (hq : (2 : 𝓞 K) ∉ q.asIdeal)
    (hr : realSplit a b) (hf : ∀ r : Place K, ¬LocalNorm r a b ↔ r = p ∨ r = q)
    (ht : ∀ r : Place K, r = p ∨ r = q →
        r.ord a = 1 ∧ ¬ IsSquare (r.ac a : r.Res) ∧ Odd (r.ord b).toAdd) :
    halfSet a b + halfSet a b = (AtRing p : Set K) ∩ (AtRing q : Set K) := by
  rw [tame_trace_cover hr (fun r h => ⟨?_,ht r ((hf r).mp h)⟩)]
  · ext x
    change (∀ r : Place K, ¬LocalNorm r a b → r.valuation K x ≤ 1) ↔
      x ∈ AtRing p ∧ x ∈ AtRing q
    rw [at_mem,at_mem]
    simp_rw [hf]
    constructor
    · exact fun h => ⟨h p (Or.inl rfl),h q (Or.inr rfl)⟩
    · rintro ⟨h,k⟩ r (rfl|rfl)
      · exact h
      · exact k
  · rcases (hf r).mp h with rfl|rfl
    · exact hp
    · exact hq

/-- For any two distinct nondyadic places, a single pair realizes their intersection. -/
theorem exists_pair_trace_cover (p q : Place K) (hpq : p ≠ q)
    (hp : (2 : 𝓞 K) ∉ p.asIdeal) (hq : (2 : 𝓞 K) ∉ q.asIdeal) :
    ∃ a b : Kˣ, realSplit a b ∧ (∀ r : Place K, ¬LocalNorm r a b ↔ r = p ∨ r = q) ∧
      halfSet a b + halfSet a b = (AtRing p : Set K) ∩ (AtRing q : Set K) := by
  obtain ⟨a,b,hr,hf,ht⟩ := tame_pair p q hpq hp hq
  exact ⟨a,b,hr,hf,pair_trace_cover p q hp hq hr hf ht⟩

#print axioms tame_trace_cover
#print axioms pair_trace_cover
#print axioms exists_pair_trace_cover

open MvPolynomial

omit [NumberField K] in
/-- Fix the unit argument without excluding zero from the other coordinate. -/
theorem D2.specialize_first {P : Kˣ → K → Prop} (h : D2 P) (u : Kˣ) :
    Acta.diophantine (fun x : Fin 1 → K => P u (x 0)) := by
  classical
  obtain ⟨W,hw,f,hf⟩ := h
  let := Fintype.ofFinite W
  let n := Fintype.card W
  let e : W ≃ Fin n := Fintype.equivFin _
  let g : MvPolynomial (Fin 1 ⊕ Fin n) K :=
    plug f (C (u : K)) (X (.inl 0)) (fun w => .inr (e w))
  refine ⟨n,g,fun x => ?_⟩
  change P u (x 0) ↔ ∃ z, aeval (Sum.elim x z) g = 0
  rw [hf]
  simp only [g,plug_eval,aeval_C,Algebra.algebraMap_self_apply,aeval_X,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨w,hw'⟩
    exact ⟨w ∘ e.symm,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hw'⟩
  · rintro ⟨w,hw'⟩
    exact ⟨w ∘ e,hw'⟩

theorem pair_intersection_dioph (p q : Place K) (hpq : p ≠ q)
    (hp : (2 : 𝓞 K) ∉ p.asIdeal) (hq : (2 : 𝓞 K) ∉ q.asIdeal) :
    Acta.diophantine (fun x : Fin 1 → K => x 0 ∈ AtRing p ∧ x 0 ∈ AtRing q) := by
  obtain ⟨a,b,_,_,he⟩ := exists_pair_trace_cover p q hpq hp hq
  have eq (x : K) : (x ∈ AtRing p ∧ x ∈ AtRing q) ↔
      plusRel (HalfTrace a) (HalfTrace a) b x := by
    rw [← mem_half_sum,he]
    rfl
  simp_rw [eq]
  exact ((half_dioph a).plus (half_dioph a)).specialize_first b

#print axioms pair_intersection_dioph

end EM18.Park
