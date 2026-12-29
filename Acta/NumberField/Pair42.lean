import ActaTernary
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.CyclicIdeleClassNormIndex
open NumberField IsDedekindDomain ClassFieldTheory GlobalClassFieldTheory.ClassFieldAxiom
open scoped TensorProduct
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

section
variable (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Class of an idele modulo principal ideles and relative norms. -/
def normClass : IdeleGroup K →* RelativeIdeleGroup.ClassNormQuotient K L :=
  (QuotientGroup.mk' (RelativeIdeleGroup.classNorm K L).range).comp
    (IdeleGroup.toStandardClass K)

theorem normClass_cancel [IsCyclic (L ≃ₐ[K] L)] (hd : Module.finrank K L = 2)
    (x y : IdeleGroup K) (hx : normClass L x ≠ 1) (hy : normClass L y ≠ 1) :
    normClass L (x/y) = 1 := by
  have hc : Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) = 2 :=
    (relativeIdeleClassNorm_index_eq_finrank_cyclic K L).trans hd
  rw [map_div,div_eq_one]
  exact ((Nat.card_eq_two_iff' 1).mp hc).unique hx hy

omit [IsGalois K L] in
theorem normClass_principal (x : IdeleGroup K) (hx : normClass L x = 1) :
    ∃ b : Kˣ, x / IdeleGroup.principalIdele K b ∈ (RelativeIdeleGroup.norm K L).range := by
  have hm : IdeleGroup.toStandardClass K x ∈ (RelativeIdeleGroup.classNorm K L).range :=
    (QuotientGroup.eq_one_iff _).mp hx
  obtain ⟨z,hz⟩ := hm
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (RelativeIdeleGroup.principalSubgroup K L) z
  rw [RelativeIdeleGroup.classNorm_mk] at hz
  obtain ⟨b,hb⟩ := (IdeleGroup.toStandardClass_eq_iff K _ _).mp hz
  exact ⟨b,w,by rw [hb,div_eq_mul_inv,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul]⟩

end

omit [NumberField K] in
theorem tensor_binary (F : Type) [Field F] [Algebra K F] (a b : K)
    (h : ∃ y : (F ⊗[K] QuadraticAlgebra K a 0)ˣ,
      Algebra.norm F (y : F ⊗[K] QuadraticAlgebra K a 0) = algebraMap K F b) :
    BinaryNorm (algebraMap K F a) (algebraMap K F b) := by
  obtain ⟨y,hy⟩ := h
  let e := QuadraticAlgebra.baseChangeEquiv F a 0
  let z := e y
  have hz : Algebra.norm F z = algebraMap K F b := by
    unfold z
    rw [Algebra.norm_eq_of_algEquiv,hy]
  rw [qa_norm,QuadraticAlgebra.norm_def] at hz
  refine ⟨z.re,z.im,?_⟩
  rw [← hz]
  generalize z.re = x
  generalize z.im = y
  rw [map_zero]
  ring

section
variable (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

theorem norm_profile (x : IdeleGroup K) (hx : normClass L x = 1)
    (hi : ∀ w : InfinitePlace K, IdeleGroup.infiniteComponent w x = 1) :
    ∃ b : Kˣ, (∀ w : InfinitePlace K, IsNormAtInfinitePlace K L w b) ∧
      ∀ (p : Place K) (z : Kˣ), IdeleGroup.finiteComponent p x =
        IdeleGroup.finiteComponent p (IdeleGroup.principalIdele K z) →
        (IsNormAtFinitePlace K L p b ↔ IsNormAtFinitePlace K L p z) := by
  obtain ⟨b,hb⟩ := normClass_principal L x hx
  obtain ⟨hf,hr⟩ := relativeIdeleNorm_range_le_allPlaceLocalNormCondition hb
  refine ⟨b,?_,?_⟩
  · intro w
    rw [isNormAtInfinitePlace_iff]
    rw [allInfinitePlaceLocalNormCondition] at hr
    have e := Subgroup.mem_iInf.mp hr w
    rw [Subgroup.mem_comap,map_div,hi,one_div,Subgroup.inv_mem_iff] at e
    exact e
  · intro p z hz
    rw [isNormAtFinitePlace_iff,isNormAtFinitePlace_iff]
    rw [allFinitePlaceLocalNormCondition] at hf
    have e := Subgroup.mem_iInf.mp hf p
    rw [Subgroup.mem_comap,map_div,hz] at e
    constructor
    · intro h
      simpa using Subgroup.mul_mem _ e h
    · intro h
      simpa using Subgroup.div_mem _ h e
end

open GlobalHilbertPairingFamily
/-- No simultaneous negative entries at a real place. -/
def realSplit (a b : Kˣ) : Prop :=
  ∀ (v : InfinitePlace K) (hv : v.IsReal),
    ¬ (InfinitePlace.embedding_of_isReal hv a < 0 ∧ InfinitePlace.embedding_of_isReal hv b < 0)

theorem no_single (a b : Kˣ) (hr : realSplit a b) (p : Place K)
    (hs : ∀ q : Place K, q ≠ p → LocalNorm q a b) : LocalNorm p a b := by
  classical
  obtain ⟨B,hB,_,h⟩ := exists_globalHilbertPairingFamily_productFormula K 2 (mu_two K)
  have he (v : InfinitePlace K) : globalInfinitePlaceHilbertSymbol K 2 v a b = 1 := by
    unfold globalInfinitePlaceHilbertSymbol
    split
    · split
      next hv =>
        split
        next ha =>
          split
          next hb => exact (hr v hv ⟨ha,hb⟩).elim
          · rfl
        · rfl
      · rfl
    · rfl
  have hp := h a b
  have sub : Function.mulSupport (fun q => finiteFactor K B (mu_two K) q a b) ⊆
      (↑({p} : Finset (Place K)) : Set _) := by
    intro q hq
    by_contra hn
    exact hq ((finite_one B hB _ q a b).mpr (hs q (by simpa using hn)))
  rw [Finset.prod_eq_one (fun v _ => he v),one_mul,
    finprod_eq_prod_of_mulSupport_subset _ sub,Finset.prod_singleton] at hp
  exact (finite_one B hB _ p a b).mp hp

omit [NumberField K] in
theorem real_of_tensor (a b : Kˣ)
    (h : ∀ w : InfinitePlace K, ∃ y : (w.Completion ⊗[K] QuadraticAlgebra K (a : K) 0)ˣ,
      Algebra.norm w.Completion (y : w.Completion ⊗[K] QuadraticAlgebra K (a : K) 0) =
        algebraMap K w.Completion (b : K)) : realSplit a b := by
  rintro v hv ⟨ha,hb⟩
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  have ee (x : K) : e (algebraMap K v.Completion x) = InfinitePlace.embedding_of_isReal hv x := by
    change InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
      (↑((WithAbs.equiv v.1).symm x) : v.Completion) = _
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]
  obtain ⟨x,y,hxy⟩ := tensor_binary v.Completion (a : K) (b : K) (h v)
  have eq := congrArg e hxy
  rw [ee,map_sub,map_pow,map_mul,ee,map_pow] at eq
  exact hb.not_ge (eq.symm ▸ sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (e y))).trans (sq_nonneg (e x))))

/-- The idele supported at p with component z. -/
def atOnly (p : Place K) (z : Kˣ) : IdeleGroup K :=
  IdeleGroup.ofAdicCompletion (𝓞 K) K p
    (IdeleGroup.finiteComponent p (IdeleGroup.principalIdele K z))

theorem atOnly_self (p : Place K) (z : Kˣ) :
    IdeleGroup.finiteComponent p (atOnly p z) =
    IdeleGroup.finiteComponent p (IdeleGroup.principalIdele K z) := by
  rw [atOnly,IdeleGroup.finiteComponent_ofAdicCompletion_same]

theorem atOnly_other {p q : Place K} (z : Kˣ) (h : q ≠ p) :
    IdeleGroup.finiteComponent q (atOnly p z) = 1 := by
  rw [atOnly,IdeleGroup.finiteComponent_ofAdicCompletion_of_ne _ _ _ h]

theorem atOnly_infty (p : Place K) (z : Kˣ) (w : InfinitePlace K) :
    IdeleGroup.infiniteComponent w (atOnly p z) = 1 := by
  rw [atOnly,IdeleGroup.infiniteComponent_ofAdicCompletion]

theorem prescribed_pair (a : Kˣ) (p q : Place K) (hpq : p ≠ q)
    (z t : Kˣ) (hz : ¬LocalNorm p a z) (ht : ¬LocalNorm q a t) :
    ∃ b : Kˣ, realSplit a b ∧ ∀ r : Place K, ¬LocalNorm r a b ↔ r = p ∨ r = q := by
  have ha : ¬IsSquare (a : K) := fun h => hz (norm_square_left _ _ (h.map (emb p)))
  let : Fact (¬ IsSquare (a : K)) := ⟨ha⟩
  let L := QuadraticAlgebra K (a : K) 0
  let : Algebra.IsQuadraticExtension K L := ⟨QuadraticAlgebra.finrank_eq_two _ _⟩
  let : NumberField L := NumberField.of_module_finite K L
  have eq (r : Place K) (b : Kˣ) : IsNormAtFinitePlace K L r b ↔ LocalNorm r a b :=
    ⟨fun h => tensor_binary (r.adicCompletion K) (a : K) (b : K) h,fun h => tensor_norm (r.adicCompletion K) (a : K) (b : K) b.ne_zero h⟩
  have profile (x : IdeleGroup K) (hx : normClass L x = 1)
      (hi : ∀ w : InfinitePlace K, IdeleGroup.infiniteComponent w x = 1) :
      ∃ b : Kˣ, realSplit a b ∧ ∀ (r : Place K) (c : Kˣ), IdeleGroup.finiteComponent r x =
        IdeleGroup.finiteComponent r (IdeleGroup.principalIdele K c) →
        (LocalNorm r a b ↔ LocalNorm r a c) := by
    obtain ⟨b,hr,hf⟩ := norm_profile L x hx hi
    refine ⟨b,real_of_tensor a b hr,fun r c h => ?_⟩
    rw [← eq,← eq,hf r c h]
  have one (r : Place K) : LocalNorm r a 1 := ⟨1,0,by simp⟩
  have nontriv (r : Place K) (c : Kˣ) (hc : ¬ LocalNorm r a c) :
      normClass L (atOnly r c) ≠ 1 := by
    intro he
    obtain ⟨b,hr,hf⟩ := profile _ he (atOnly_infty r c)
    apply hc
    apply (hf r c (atOnly_self r c)).mp
    apply no_single a b hr r
    intro s hs
    exact (hf s 1 (by rw [atOnly_other c hs,map_one,map_one])).mpr (one s)
  have he := normClass_cancel L (K := K) (QuadraticAlgebra.finrank_eq_two _ _)
    (atOnly p z) (atOnly q t)⁻¹ (nontriv p z hz)
    (by rw [map_inv,inv_ne_one]; exact nontriv q t ht)
  rw [div_inv_eq_mul] at he
  obtain ⟨b,hr,hf⟩ := profile _ he (fun w => by rw [map_mul,atOnly_infty,atOnly_infty,one_mul])
  refine ⟨b,hr,fun r => ?_⟩
  constructor
  · intro hn
    by_contra! h
    exact hn ((hf r 1 (by rw [map_mul,atOnly_other z h.1,atOnly_other t h.2,one_mul,
      map_one,map_one])).mpr (one r))
  · rintro (rfl|rfl)
    · exact mt (hf _ z (by rw [map_mul,atOnly_self,atOnly_other t hpq,mul_one])).mp hz
    · exact mt (hf _ t (by rw [map_mul,atOnly_self,atOnly_other z hpq.symm,one_mul])).mp ht

#print axioms prescribed_pair

/-- A quaternion ramified precisely at two distinct finite places, split at infinity. -/
theorem two_places (p q : Place K) (hpq : p ≠ q) :
    ∃ a b : Kˣ, (p.ord a).toAdd = 1 ∧ (q.ord a).toAdd = 1 ∧ realSplit a b ∧
      ∀ r : Place K, ¬LocalNorm r a b ↔ r = p ∨ r = q := by
  obtain ⟨a,ha⟩ := prescribe ((Set.finite_singleton q).insert p) (fun _ => 1)
  have hp := ha p (by simp)
  have hq := ha q (by simp)
  obtain ⟨z,hz⟩ := nonsplit_at p a (by rw [hp]; exact odd_one)
  obtain ⟨t,ht⟩ := nonsplit_at q a (by rw [hq]; exact odd_one)
  obtain ⟨b,hb⟩ := prescribed_pair a p q hpq z t hz ht
  exact ⟨a,b,hp,hq,hb⟩

#print axioms two_places

attribute [local instance] resField resFinite

theorem unit_pair (p q : Place K) (hpq : p ≠ q)
    (hp : (2 : 𝓞 K) ∉ p.asIdeal) (hq : (2 : 𝓞 K) ∉ q.asIdeal) :
    ∃ a : Kˣ, (p.ord a = 1 ∧ ¬ IsSquare (p.ac a : p.Res)) ∧
      (q.ord a = 1 ∧ ¬ IsSquare (q.ac a : q.Res)) := by
  obtain ⟨x,hx⟩ := discr_nonsquare (two_res hp) (d := 1) one_ne_zero
  obtain ⟨y,hy⟩ := discr_nonsquare (two_res hq) (d := 1) one_ne_zero
  have hc : IsCoprime p.asIdeal q.asIdeal :=
    Ideal.isCoprime_of_isMaximal (fun h => hpq (HeightOneSpectrum.asIdeal_injective h))
  obtain ⟨w,hw⟩ := (Ideal.quotientInfEquivQuotientProd _ _ hc).surjective (x^2-1,y^2-1)
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
  have he : Ideal.Quotient.mk p.asIdeal z = x^2-1 := congrArg Prod.fst hw
  have hf : Ideal.Quotient.mk q.asIdeal z = y^2-1 := congrArg Prod.snd hw
  have hn : z ∉ p.asIdeal := fun h => hx (by rw [← he,Ideal.Quotient.eq_zero_iff_mem.mpr h]; exact IsSquare.zero)
  have hm : z ∉ q.asIdeal := fun h => hy (by rw [← hf,Ideal.Quotient.eq_zero_iff_mem.mpr h]; exact IsSquare.zero)
  let a := Units.mk0 (z : K) (fun h => hn (by rw [RingOfIntegers.coe_eq_zero_iff.mp h]; exact p.asIdeal.zero_mem))
  obtain ⟨ha,hb⟩ := p.ac_int a z rfl hn
  obtain ⟨hd,hg⟩ := q.ac_int a z rfl hm
  exact ⟨a,⟨ha,by rw [← hb,he]; exact hx⟩,⟨hd,by rw [← hg,hf]; exact hy⟩⟩

theorem odd_of_unit (p : Place K) (hp : (2 : 𝓞 K) ∉ p.asIdeal) (a b : Kˣ)
    (ha : p.ord a = 1) (hn : ¬LocalNorm p a b) : Odd (p.ord b).toAdd := by
  obtain ⟨f,sur,ker⟩ := residue_map p
  exact Int.not_even_iff_odd.mp (fun h => hn (even_norm f sur ker (two_res hp) a b ha h))

/-- The two ramified places can both have unramified first slot and odd second slot. -/
theorem tame_pair (p q : Place K) (hpq : p ≠ q)
    (hp : (2 : 𝓞 K) ∉ p.asIdeal) (hq : (2 : 𝓞 K) ∉ q.asIdeal) :
    ∃ a b : Kˣ, realSplit a b ∧ (∀ r : Place K, ¬LocalNorm r a b ↔ r = p ∨ r = q) ∧
      ∀ r : Place K, r = p ∨ r = q →
        r.ord a = 1 ∧ ¬ IsSquare (r.ac a : r.Res) ∧ Odd (r.ord b).toAdd := by
  obtain ⟨a,⟨ha,hx⟩,⟨hc,hy⟩⟩ := unit_pair p q hpq hp hq
  obtain ⟨z,hz⟩ := p.uniformizer
  obtain ⟨t,ht⟩ := q.uniformizer
  obtain ⟨b,hr,hf⟩ := prescribed_pair a p q hpq z t
    (no_local_norm p a z ha hx (by rw [hz,toAdd_ofAdd]; exact odd_one))
    (no_local_norm q a t hc hy (by rw [ht,toAdd_ofAdd]; exact odd_one))
  refine ⟨a,b,hr,hf,?_⟩
  rintro r (rfl|rfl)
  · exact ⟨ha,hx,odd_of_unit _ hp a b ha ((hf _).mpr (Or.inl rfl))⟩
  · exact ⟨hc,hy,odd_of_unit _ hq a b hc ((hf _).mpr (Or.inr rfl))⟩

#print axioms tame_pair

end EM18.Park
