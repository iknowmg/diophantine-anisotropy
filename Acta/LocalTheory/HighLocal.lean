import ActaFour
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
open EM18 EM18.Park NumberField IsDedekindDomain RayClass
noncomputable section
namespace Acta
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

set_option maxHeartbeats 600000 in
/-- Simultaneous weak approximation for tuples in open local sets. -/
theorem mixed (S : Finset (Place K))
    (U : ∀ p : Place K, Set (Fin n → p.adicCompletion K))
    (V : ∀ w : InfinitePlace K, Set (Fin n → w.Completion))
    (hu : ∀ p, IsOpen (U p) ∧ (U p).Nonempty)
    (hv : ∀ w, IsOpen (V w) ∧ (V w).Nonempty) :
    ∃ x : Fin n → K, (∀ p ∈ S, (fun i => emb p (x i)) ∈ U p) ∧
      ∀ w : InfinitePlace K, (fun i => algebraMap K w.Completion (x i)) ∈ V w := by
  classical
  let m : Modulus K := ⟨Finsupp.onFinset S (fun p => if p ∈ S then 1 else 0)
    (by intro p; simp),∅⟩
  let A := ApproximationPlace m
  let C := approximationCompletion m
  let W : ∀ j : A, Set (Fin n → C j) := fun j => match j with
    | .inl p => U p.val
    | .inr w => V w
  have hw (j : A) : IsOpen (W j) ∧ (W j).Nonempty := by
    cases j with
    | inl p => exact hu p.val
    | inr w => exact hv w
  choose t ht using fun j => (hw j).2
  let X := Fin n → (j : A) → C j
  let B (j : A) := {y : X | (fun i => y i j) ∈ W j}
  have ho : IsOpen (⋂ j, B j) := by
    apply isOpen_iInter_of_finite
    intro j
    exact (hw j).1.preimage (show Continuous (fun y : X => fun i => y i j) from
      continuous_pi fun i => (continuous_apply j).comp (continuous_apply i))
  have hd := DenseRange.piMap (fun _ : Fin n => denseRange_approximationEmbedding m)
  obtain ⟨x,hx⟩ := hd.exists_mem_open ho ⟨fun i j => t j i,Set.mem_iInter.mpr ht⟩
  refine ⟨x,fun p hp => ?_,fun w => Set.mem_iInter.mp hx (.inr w)⟩
  have he : p ∈ m.finitePart.support := by
    rw [Finsupp.mem_support_iff]
    change (if p ∈ S then (1 : ℕ) else 0) ≠ 0
    simp [hp]
  exact Set.mem_iInter.mp hx (.inl ⟨p,he⟩)

attribute [local instance] resField resFinite

theorem nonsquare_sum (p : Place K) :
    ∃ x y : p.adicCompletion K, ¬IsSquare (x^2+y^2) := by
  let F := p.adicCompletion K
  let : CharZero F := charZero_of_injective_algebraMap (emb p).injective
  by_contra! h
  have hn (m : ℕ) : IsSquare (m : F) := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨x,hx⟩ := ih
      rw [Nat.cast_succ,hx,← pow_two]
      simpa using h x 1
  let := Fintype.ofFinite p.Res
  let N := Fintype.card p.Res
  have hn0 : 0 < N := Fintype.card_pos
  have hN : p.valuation K (N : K) < 1 := by
    have hm : (N : 𝓞 K) ∈ p.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
      exact Nat.cast_card_eq_zero p.Res
    simpa only [map_natCast] using (p.valuation_lt_one_iff_mem (K := K) _).mpr hm
  have he : IsSquare (emb p (1-4*(N : K))) := by
    apply close_square
    rw [show (1-4*(N : K)-1)/4 = -(N : K) by ring,Valuation.map_neg]
    exact hN
  rw [map_sub,map_one,map_mul,map_ofNat,map_natCast] at he
  have hh := hn (4*N-1)
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hh
  have h4 : 4*(N : F)-1 ≠ 0 := by
    have e : ((4*N-1 : ℕ) : F) ≠ 0 := by exact_mod_cast (show 4*N-1 ≠ 0 by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at e
    exact e
  have hm : IsSquare (-1 : F) := by
    rw [show (-1 : F) = (1-4*(N : F))/(4*N-1) by field_simp; ring]
    exact he.div hh
  obtain ⟨z,hz⟩ := hm
  obtain ⟨u,hu⟩ := p.uniformizer
  apply odd_nonsquare p u (by rw [hu,toAdd_ofAdd]; exact odd_one)
  let a := emb p u
  have eq : a = ((a+1)/2)^2 + (z*((a-1)/2))^2 := by
    rw [mul_pow,pow_two z,← hz]
    ring
  change IsSquare a
  rw [eq]; exact h _ _

theorem nonsquare_open (p : Place K) :
    IsOpen {z : p.adicCompletion K | ¬IsSquare z} := by
  let F := p.adicCompletion K
  let : CharZero F := charZero_of_injective_algebraMap (emb p).injective
  obtain ⟨u,hu⟩ := p.uniformizer
  have hv : Valued.v (emb p u) < 1 := by
    change Valued.v ((u : K) : p.adicCompletion K) < 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',ord_lt,hu]
    exact one_pos
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have hn : z ≠ 0 := fun e => hz (e.symm ▸ IsSquare.zero)
  let f : F → F := fun t => ((t/z-1)/4)/emb p u
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨_,?_,
    ((Valued.isOpen_valuationSubring F).preimage hf).inter (isClosed_singleton (X := F) (x := 0)).isOpen_compl,?_⟩
  · intro t ht
    have hh : Valued.v (((t/z-1)/4)/emb p u) ≤ 1 := ht.1
    rw [map_div₀,div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr
      ((map_ne_zero (emb p)).mpr u.ne_zero)))] at hh
    have hs := local_close p (t/z) (hh.trans_lt hv)
    intro e
    apply hz
    rw [show z = t/(t/z) by have h0 : t ≠ 0 := ht.2; field_simp]
    exact e.div hs
  · exact ⟨by change Valued.v (f z) ≤ 1; simp [f,hn],hn⟩

theorem finite_tail (p : Place K) (c : Fin (n+2) → K)
    (hc : ∀ i, c i ≠ 0) :
    IsOpen {x : Fin (n+2) → p.adicCompletion K |
      ¬IsSquare (diagonalQuadratic (emb p ∘ c) x)} ∧
    ∃ x, ¬IsSquare (diagonalQuadratic (emb p ∘ c) x) := by
  constructor
  · apply (nonsquare_open p).preimage
      (show Continuous (diagonalQuadratic (emb p ∘ c)) from ?_)
    unfold diagonalQuadratic
    fun_prop
  by_contra! h
  have hh (x y : p.adicCompletion K) :
      IsSquare (emb p (c 0)*x^2 + emb p (c 1)*y^2) := by
    simpa [diagonalQuadratic,Fin.sum_univ_succ] using
      h (Fin.cons x (Fin.cons y (fun _ : Fin n => 0)))
  obtain ⟨a,ha⟩ := (show IsSquare (emb p (c 0)) by simpa using hh 1 0)
  obtain ⟨b,hb⟩ := (show IsSquare (emb p (c 1)) by simpa using hh 0 1)
  have h0 : a ≠ 0 := by intro e; exact ((map_ne_zero _).mpr (hc 0)) (by rw [ha,e,zero_mul])
  have h1 : b ≠ 0 := by intro e; exact ((map_ne_zero _).mpr (hc 1)) (by rw [hb,e,zero_mul])
  obtain ⟨x,y,hxy⟩ := nonsquare_sum p
  apply hxy
  have e := hh (x/a) (y/b)
  rw [ha,hb,← pow_two,← pow_two,div_pow,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 h0),
    mul_div_cancel₀ _ (pow_ne_zero 2 h1)] at e
  exact e

omit [NumberField K] in
theorem diag_map {F : Type} [Field F] (f : K →+* F) (c x : Fin n → K) :
    f (diagonalQuadratic c x) = diagonalQuadratic (f ∘ c) (f ∘ x) := by
  simp [diagonalQuadratic]

/-- At each real place, require a negative value whenever a negative coefficient exists. -/
def archSet (w : InfinitePlace K) (c : Fin n → K) : Set (Fin n → w.Completion) :=
  {x | ∀ hw : w.IsReal, (∃ i, InfinitePlace.embedding_of_isReal hw (c i) < 0) →
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (diagonalQuadratic (algebraMap K w.Completion ∘ c) x) < 0}

omit [NumberField K] in
theorem arch_map (w : InfinitePlace K) (hw : w.IsReal) (x : K) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (algebraMap K w.Completion x) =
      InfinitePlace.embedding_of_isReal hw x := by
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (↑((WithAbs.equiv w.1).symm x) : w.Completion) = _
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]

theorem arch_tail (w : InfinitePlace K) (c : Fin n → K) :
    IsOpen (archSet w c) ∧ (archSet w c).Nonempty := by
  by_cases h : ∃ hw : w.IsReal, ∃ i, InfinitePlace.embedding_of_isReal hw (c i) < 0
  · obtain ⟨hw,i,hi⟩ := h
    have e : archSet w c = {x | InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (diagonalQuadratic (algebraMap K w.Completion ∘ c) x) < 0} := by
      ext x
      exact ⟨fun hx => hx hw ⟨i,hi⟩,fun hx _ _ => hx⟩
    rw [e]
    constructor
    · exact isOpen_lt ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).continuous.comp
        (show Continuous (diagonalQuadratic (algebraMap K w.Completion ∘ c)) by
          unfold diagonalQuadratic; fun_prop)) continuous_const
    · refine ⟨fun j => if j = i then 1 else 0,?_⟩
      simp [diagonalQuadratic,arch_map,hi]
  · have e : archSet w c = Set.univ := Set.eq_univ_of_forall (fun _ hw hi => (h ⟨hw,hi⟩).elim)
    rw [e]
    exact ⟨isOpen_univ,Set.univ_nonempty⟩

/-- Choose one global tail avoiding squares at the nonsplit places and controlling signs. -/
theorem choose_tail (a b : Kˣ) (c : Fin (n+2) → K) (hc : ∀ i, c i ≠ 0) :
    ∃ x : Fin (n+2) → K, diagonalQuadratic c x ≠ 0 ∧
      (∀ p : Place K, ¬LocalNorm p a b → ¬IsSquare (emb p (diagonalQuadratic c x))) ∧
      ∀ σ : K →+* ℝ, (∃ i, σ (c i) < 0) → σ (diagonalQuadratic c x) < 0 := by
  classical
  obtain ⟨q,_⟩ := fresh (K := K) ∅
  let S := (finite_nonsplit a b).toFinset
  obtain ⟨x,hx,hr⟩ := mixed (insert q S)
    (fun p => {x | ¬IsSquare (diagonalQuadratic (emb p ∘ c) x)})
    (fun w => archSet w c) (fun p => finite_tail p c hc) (fun w => arch_tail w c)
  have he (p : Place K) (hp : p ∈ insert q S) : ¬IsSquare (emb p (diagonalQuadratic c x)) := by
    rw [diag_map]
    exact hx p hp
  refine ⟨x,fun h => he q (by simp) (by rw [h,map_zero]; exact IsSquare.zero),
    fun p hp => he p (Finset.mem_insert_of_mem (by simpa [S] using hp)),?_⟩
  intro σ hi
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
  have hh := hr _ hv (by rw [ee]; exact hi)
  rw [← ee,← arch_map _ hv,diag_map]
  exact hh

#print axioms choose_tail

end Acta
