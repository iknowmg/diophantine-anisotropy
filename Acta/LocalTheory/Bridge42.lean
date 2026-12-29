import Quotient42
import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.IsLocalHilbertPairing
import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.GlobalHilbertPairingProperties
import Nyll.ClassFieldTheory.Theorems.HilbertSymbols.HilbertProductFormula
open NumberField IsDedekindDomain ClassFieldTheory
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K]

open Polynomial in
/-- Identify the quadratic Kummer algebra used by Nyll with the coordinate algebra. -/
def kummerTwo (a : Kˣ) : KummerAlgebra K 2 a ≃ₐ[K] QuadraticAlgebra K (a : K) 0 := by
  let P := X^2 - C (a : K)
  let A := QuadraticAlgebra K (a : K) 0
  let w : A := QuadraticAlgebra.omega
  have hw : w*w = algebraMap K A a := by
    ext <;> simp [A, w, QuadraticAlgebra.omega]
  let i := Algebra.ofId K A
  have h : P.eval₂ i w = 0 := by simp [P, pow_two, hw, i]
  let f := AdjoinRoot.liftAlgHom P i w h
  have he : AdjoinRoot.root P * AdjoinRoot.root P =
      (a : K) • (1 : AdjoinRoot P) + (0 : K) • AdjoinRoot.root P := by
    have e := AdjoinRoot.eval₂_root P
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, AdjoinRoot.algebraMap_eq]
    simpa only [P, eval₂_sub, eval₂_mul, eval₂_X, eval₂_C, sub_eq_zero, pow_two] using e
  let g : A →ₐ[K] AdjoinRoot P := QuadraticAlgebra.lift ⟨_, he⟩
  have fg : f.comp g = AlgHom.id K A := by
    apply QuadraticAlgebra.algHom_ext
    simp [f, g, w, A]
  have gf : g.comp f = AlgHom.id K (AdjoinRoot P) := by
    apply AdjoinRoot.algHom_ext
    simp [f, g, w, A]
  exact AlgEquiv.ofAlgHom f g fg gf

theorem kummer_two_iff (a z : Kˣ) : IsKummerNorm K 2 a z ↔ BinaryNorm (a : K) z := by
  let e := kummerTwo a
  constructor
  · rintro ⟨u, hu⟩
    rw [← Algebra.norm_eq_of_algEquiv e, qa_norm, QuadraticAlgebra.norm_def] at hu
    exact ⟨(e u).re, (e u).im, by rw [← hu]; ring⟩
  · rintro ⟨x, y, h⟩
    let t : QuadraticAlgebra K (a : K) 0 := ⟨x, y⟩
    have ht : t.norm = z := by
      rw [QuadraticAlgebra.norm_def]
      change x*x+0*x*y-(a : K)*y*y = _
      rw [h]; ring
    have hi := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (ht.symm ▸ z.isUnit : IsUnit t.norm)
    obtain ⟨u, hu⟩ := hi.map e.symm
    exact ⟨u, by rw [hu, Algebra.norm_eq_of_algEquiv, qa_norm, ht]⟩

variable [NumberField K]

theorem norm_approx (p : Place K) (a z : Kˣ) (h : LocalNorm p a z) :
    ∃ x y : K, p.valuation K (x^2-(a : K)*y^2) = p.valuation K z := by
  obtain ⟨x, y, h⟩ := h
  obtain ⟨w, hw⟩ := p.uniformizer
  let F := p.adicCompletion K
  let g : F × F → F := fun t => ((t.1^2-emb p a*t.2^2)/emb p z-1)/emb p w
  have hg : Continuous g := by unfold g; fun_prop
  have hd : DenseRange (Prod.map (emb p) (emb p)) :=
    (p.denseRange_algebraMap K).prodMap (p.denseRange_algebraMap K)
  have he : g (x, y) = 0 := by
    change ((x^2-emb p a*y^2)/emb p z-1)/emb p w = 0
    rw [← h, div_self ((map_ne_zero _).mpr z.ne_zero), sub_self, zero_div]
  obtain ⟨⟨u, v⟩, hu⟩ := hd.exists_mem_open ((Valued.isOpen_valuationSubring F).preimage hg)
    ⟨(x, y), by change Valued.v (g (x, y)) ≤ 1; simp [he]⟩
  let r := u^2-(a : K)*v^2
  have ht : p.valuation K ((r/z-1)/w) ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    change Valued.v (emb p ((r/z-1)/w)) ≤ 1
    unfold r
    rw [map_div₀, map_sub, map_one, map_div₀ (emb p), map_sub (emb p), map_mul (emb p), map_pow (emb p), map_pow (emb p)]
    exact hu
  rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr w.ne_zero))] at ht
  have hlt := ht.trans_lt ((ord_lt p w).mpr (by rw [hw]; exact one_pos))
  rw [← (p.valuation K).map_one] at hlt
  have hv := (p.valuation K).map_eq_of_sub_lt hlt
  rw [map_one, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr z.ne_zero)] at hv
  exact ⟨u, v, hv⟩

theorem no_local_norm (p : Place K) (a z : Kˣ) (ha : p.ord a = 1)
    (hn : ¬ IsSquare (p.ac a : p.Res)) (hz : Odd (p.ord z).toAdd) : ¬ LocalNorm p a z := by
  intro h
  obtain ⟨x, y, he⟩ := norm_approx p a z h
  rw [norm_val p a ha hn] at he
  rcases max_choice (p.valuation K x ^ 2) (p.valuation K y ^ 2) with e|e <;> rw [e] at he
  · exact val_parity p z hz x 1 (by intro eq; simp [eq] at he; exact ((map_ne_zero _).mpr z.ne_zero) he.symm) (by simpa using he)
  · exact val_parity p z hz y 1 (by intro eq; simp [eq] at he; exact ((map_ne_zero _).mpr z.ne_zero) he.symm) (by simpa using he)

#print axioms no_local_norm
#print axioms kummer_two_iff

open GlobalHilbertPairingFamily
theorem finite_one (B : GlobalHilbertPairingFamily K 2) (hB : IsLocallyHilbert K B)
    (hmu : (primitiveRoots 2 K).Nonempty) (p : Place K) (a z : Kˣ) :
    finiteFactor K B hmu p a z = 1 ↔ LocalNorm p a z := by
  unfold finiteFactor
  dsimp only
  rw [map_eq_one_iff _ (MulEquiv.injective _)]
  exact ((hB p).2.2.2 (Units.map (emb p).toMonoidHom a)
    (Units.map (emb p).toMonoidHom z)).trans (kummer_two_iff _ _)


theorem mu_two (K : Type) [Field K] [NumberField K] : (primitiveRoots 2 K).Nonempty :=
  ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩

/-- Underlying field value of a quadratic Hilbert factor. -/
def rootVal (K : Type) [Field K] : rootsOfUnity ((2 : ℕ+) : ℕ) K →* K :=
  (Units.coeHom K).comp (rootsOfUnity ((2 : ℕ+) : ℕ) K).subtype

theorem finite_sign (B : GlobalHilbertPairingFamily K 2) (hB : IsLocallyHilbert K B)
    {S : Finset (I K)} {a z : Kˣ} (ha : GoodOutside S a)
    (hz : z ∈ atUnits S) (p : Place K) (hp : p.asIdeal ∈ OddSupport z) :
    rootVal K (finiteFactor K B (mu_two K) p a z) = (sign a p.asIdeal : K) := by
  classical
  have hs : p.asIdeal ∉ S := by
    intro e
    have hh := hp.2.2
    rw [hz _ e, toAdd_one] at hh
    simp at hh
  have hu := ha p.asIdeal p.isPrime p.ne_bot hs
  have ho := hp.2.2
  rw [places_eq] at hu ho
  let r := finiteFactor K B (mu_two K) p a z
  have iff1 : rootVal K r = 1 ↔ LocalNorm p a z := by
    rw [← finite_one B hB (mu_two K)]
    exact ⟨fun h => Subtype.ext (Units.ext h), fun h => by rw [show r = 1 from h];rfl⟩
  unfold sign
  split
  next h =>
    rw [Int.cast_one]
    apply iff1.mpr
    exact split_local hs hu.1 hu.2 (fun e => e.2.2 h)
  next h =>
    rw [places_eq] at h
    have hne := mt iff1.mp (no_local_norm p a z hu.1 h ho)
    have hsq : rootVal K r ^ 2 = 1 := congrArg Units.val (show r.val^2 = 1 from r.property) |>.trans
      (by rfl)
    rw [Int.cast_neg, Int.cast_one]
    exact (sq_eq_one_iff.mp hsq).resolve_left hne

theorem finite_product (B : GlobalHilbertPairingFamily K 2) (hB : IsLocallyHilbert K B)
    {S : Finset (I K)} {a z : Kˣ} (ha : GoodOutside S a) (hz : z ∈ atUnits S)
    (hsq : ∀ p : Place K, p.asIdeal ∈ S → IsSquare (emb p z)) :
    rootVal K (∏ᶠ p : Place K, finiteFactor K B (mu_two K) p a z) = (symbol a z : K) := by
  classical
  let T := (finite_support z).toFinset
  let F := T.preimage HeightOneSpectrum.asIdeal HeightOneSpectrum.asIdeal_injective.injOn
  have mem (p : Place K) : p ∈ F ↔ p.asIdeal ∈ OddSupport z := by simp [F, T]
  have sub : Function.mulSupport (fun p => finiteFactor K B (mu_two K) p a z) ⊆ (F : Set _) := by
    intro p hp
    by_contra hn
    apply hp
    apply (finite_one B hB (mu_two K) p a z).mpr
    by_cases h : p.asIdeal ∈ S
    · obtain ⟨x, hx⟩ := hsq p h
      exact ⟨x, 0, by simp [hx, pow_two]⟩
    have hu := ha p.asIdeal p.isPrime p.ne_bot h
    rw [places_eq] at hu
    exact split_local h hu.1 hu.2 (fun e => hn ((mem p).mpr e.1))
  rw [finprod_eq_prod_of_mulSupport_subset _ sub, map_prod, symbol, Int.cast_prod]
  apply Finset.prod_bij (fun p _ => p.asIdeal)
  · exact fun p hp => (finite_support z).mem_toFinset.mpr ((mem p).mp hp)
  · exact fun _ _ _ _ h => HeightOneSpectrum.asIdeal_injective h
  · intro r hr
    have e := (finite_support z).mem_toFinset.mp hr
    exact ⟨⟨r, e.1, e.2.1⟩, (mem _).mpr e, rfl⟩
  · exact fun p hp => finite_sign B hB ha hz p ((mem p).mp hp)

#print axioms finite_product

theorem symbol_trivial {S : Finset (I K)} {a z : Kˣ} (ha : GoodOutside S a)
    (hz : z ∈ atUnits S) (hr : ∀ σ : K →+* ℝ, 0 < σ z)
    (hsq : ∀ p : Place K, p.asIdeal ∈ S → IsSquare (emb p z)) : symbol a z = 1 := by
  obtain ⟨B, hB, _, h⟩ := exists_globalHilbertPairingFamily_productFormula K 2 (mu_two K)
  have he (v : InfinitePlace K) : globalInfinitePlaceHilbertSymbol K 2 v a z = 1 := by
    unfold globalInfinitePlaceHilbertSymbol
    split
    · split
      next hv =>
        split
        · split
          next hn => exact ((hr (InfinitePlace.embedding_of_isReal hv)).not_gt hn).elim
          · rfl
        · rfl
      · rfl
    · rfl
  have hp := h a z
  rw [Finset.prod_eq_one (fun v _ => he v), one_mul] at hp
  have hh := finite_product B hB ha hz hsq
  rw [hp, map_one] at hh
  exact_mod_cast hh.symm

#print axioms symbol_trivial

end EM18.Park
