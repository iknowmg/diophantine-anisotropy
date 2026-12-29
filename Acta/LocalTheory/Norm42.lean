import Hensel42
import Avoid42
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.AdicCompletionMap
import Nyll.ClassFieldTheory.Theorems.NormTheorems.CyclicHasseNormTheorem
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K]

def BinaryNorm {F : Type} [Field F] (b c : F) := ∃ x y : F, c = x^2-b*y^2

theorem qa_norm {a b : K} (z : QuadraticAlgebra K a b) :
    Algebra.norm K z = z.norm := by
  rw [Algebra.norm_apply]
  exact QuadraticAlgebra.det_toLinearMap_eq_norm z

theorem tensor_norm (F : Type) [Field F] [Algebra K F] (b c : K)
    (hc : c ≠ 0) (h : BinaryNorm (algebraMap K F b) (algebraMap K F c)) :
    ∃ y : (F ⊗[K] QuadraticAlgebra K b 0)ˣ,
      Algebra.norm F (y : F ⊗[K] QuadraticAlgebra K b 0) = algebraMap K F c := by
  obtain ⟨x,y,h⟩ := h
  let e := QuadraticAlgebra.baseChangeEquiv F b 0
  let z : QuadraticAlgebra F (algebraMap K F b) (algebraMap K F 0) := ⟨x,y⟩
  have he : z.norm = algebraMap K F c := by
    rw [QuadraticAlgebra.norm_def]
    change x*x+algebraMap K F 0*x*y-algebraMap K F b * y * y = _
    rw [map_zero,h]
    ring
  have hu : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (he.symm ▸ isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hc))
  obtain ⟨w,hw⟩ := hu.map e.symm
  exact ⟨w,by rw [hw,Algebra.norm_eq_of_algEquiv,qa_norm,he]⟩

theorem norm_equiv {F L : Type} [Field F] [Field L] (e : F ≃+* L)
    {b c : F} (h : BinaryNorm (e b) (e c)) : BinaryNorm b c := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨e.symm x,e.symm y,e.injective (by rw [map_sub,map_mul,map_pow,map_pow,
    e.apply_symm_apply,e.apply_symm_apply,h])⟩


theorem binary_square [CharZero K] {b c : K} (hb : b ≠ 0) (hs : IsSquare b) :
    BinaryNorm b c := by
  obtain ⟨r,rfl⟩ := hs
  have hn := left_ne_zero_of_mul hb
  refine ⟨(c+1)/2,(c-1)/(2*r),?_⟩
  field_simp
  ring

theorem binary_lg [NumberField K] {b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : ∀ σ : K →+* ℝ, BinaryNorm (σ b) (σ c))
    (hi : ∀ σ : K →+* ℂ, BinaryNorm (σ b) (σ c))
    (hf : ∀ p : Place K, BinaryNorm (emb p b) (emb p c)) : BinaryNorm b c := by
  by_cases hs : IsSquare b
  · exact binary_square hb hs
  let : Fact (¬ IsSquare b) := ⟨hs⟩
  let L := QuadraticAlgebra K b 0
  let : Algebra.IsQuadraticExtension K L := ⟨QuadraticAlgebra.finrank_eq_two b 0⟩
  let : NumberField L := NumberField.of_module_finite K L
  let u := Units.mk0 c hc
  have h : ClassFieldTheory.IsEverywhereLocalNorm K L u := by
    constructor
    · intro p
      exact tensor_norm _ b c hc (hf p)
    · intro w
      apply tensor_norm w.Completion b c hc
      rcases w.isReal_or_isComplex with h|h
      · let e := InfinitePlace.Completion.ringEquivRealOfIsReal h
        exact norm_equiv e (hr (e.toRingHom.comp (algebraMap K w.Completion)))
      · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex h
        exact norm_equiv e (hi (e.toRingHom.comp (algebraMap K w.Completion)))
  obtain ⟨z,hz⟩ := (ClassFieldTheory.cyclicHasseNormTheorem K L u).mpr h
  have he : Algebra.norm K (z : L) = c := congrArg Units.val hz
  rw [qa_norm,QuadraticAlgebra.norm_def] at he
  exact ⟨(z : L).re,(z : L).im,by rw [← he]; ring⟩

#print axioms ClassFieldTheory.cyclicHasseNormTheorem
#print axioms binary_lg

def Four (d b c : K) :=
  ∃ t y u v : K, (t ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) ∧
    d*t^2 = b*y^2+c*(u^2-b*v^2)

theorem four_map {F : Type} [Field F] (f : K →+* F) {d b c : K}
    (h : Four d b c) : Four (f d) (f b) (f c) := by
  obtain ⟨t,y,u,v,hn,he⟩ := h
  refine ⟨f t,f y,f u,f v,by simpa only [ne_eq,map_eq_zero_iff f f.injective] using hn,?_⟩
  simpa only [map_add,map_mul,map_sub,map_pow] using congrArg f he

theorem four_of_norm {d b c : K} (hc : c ≠ 0) (h : BinaryNorm b c) : Four d b c := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨0,c,b*y,x,Or.inr (Or.inl hc),by rw [h]; ring⟩

theorem norm_aniso {b : K} (hb : ¬IsSquare b) {x y : K} (h : x^2-b*y^2 = 0) :
    x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · exact ⟨by simpa [hy] using h,hy⟩
  apply False.elim
  apply hb
  refine ⟨x/y,?_⟩
  rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero 2 hy)]
  linear_combination -h

theorem norm_of_four [CharZero K] {d b c : K} (hd : d ≠ 0) (hb : b ≠ 0)
    (hs : IsSquare d) (h : Four d b c) : BinaryNorm b c := by
  by_cases hsq : IsSquare b
  · exact binary_square hb hsq
  obtain ⟨r,hr⟩ := hs
  obtain ⟨t,y,u,v,hn,he⟩ := h
  have h0 : (r*t)^2-b*y^2 = c*(u^2-b*v^2) := by rw [hr] at he; linear_combination he
  have hm : u^2-b*v^2 ≠ 0 := by
    intro e
    obtain ⟨hu,hv⟩ := norm_aniso hsq e
    rw [e,mul_zero] at h0
    obtain ⟨ht,hy⟩ := norm_aniso hsq h0
    have hr' : r ≠ 0 := left_ne_zero_of_mul (hr ▸ hd : r*r ≠ 0)
    simp [hu,hv,hy,(mul_eq_zero.mp ht).resolve_left hr'] at hn
  refine ⟨(r*t*u-b*y*v)/(u^2-b*v^2),(y*u-r*t*v)/(u^2-b*v^2),?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,eq_div_iff (pow_ne_zero 2 hm)]
  linear_combination -(u^2-b*v^2)*h0

theorem descend_four [CharZero K] {d b c : K} [Fact (¬ IsSquare d)] (hc : c ≠ 0)
    (h : BinaryNorm (algebraMap K (QuadraticAlgebra K d 0) b)
      (algebraMap K (QuadraticAlgebra K d 0) c)) : Four d b c := by
  obtain ⟨x,y,h⟩ := h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp only [pow_two,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im,zero_mul,mul_zero,add_zero] at hr hi
  have he : c = x.re^2-b*y.re^2+d*(x.im^2-b*y.im^2) := by linear_combination hr
  have ho : x.re*x.im-b*y.re*y.im = 0 := by linear_combination -hi / 2
  by_cases hn : x.im^2-b*y.im^2 = 0
  · rw [hn,mul_zero,add_zero] at he
    exact four_of_norm hc ⟨_,_,he⟩
  refine ⟨x.im^2-b*y.im^2,x.re*y.im-x.im*y.re,x.im,y.im,Or.inl hn,?_⟩
  linear_combination -(x.im^2-b*y.im^2)*he - (x.re*x.im-b*y.re*y.im)*ho

#print axioms descend_four
#print axioms norm_of_four

theorem norm_over_square [NumberField K] {d b c : K} (hd : d ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : ∀ σ : K →+* ℝ, Four (σ d) (σ b) (σ c))
    (hi : ∀ σ : K →+* ℂ, Four (σ d) (σ b) (σ c))
    (hf : ∀ p : Place K, Four (emb p d) (emb p b) (emb p c))
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (hs : IsSquare (algebraMap K L d)) :
    BinaryNorm (algebraMap K L b) (algebraMap K L c) := by
  let i := algebraMap K L
  have hd' := (map_ne_zero i).mpr hd
  have hb' := (map_ne_zero i).mpr hb
  apply binary_lg hb' ((map_ne_zero i).mpr hc)
  · intro σ
    exact norm_of_four ((map_ne_zero σ).mpr hd') ((map_ne_zero σ).mpr hb')
      (hs.map σ) (hr (σ.comp i))
  · intro σ
    exact norm_of_four ((map_ne_zero σ).mpr hd') ((map_ne_zero σ).mpr hb')
      (hs.map σ) (hi (σ.comp i))
  · intro q
    let : CharZero (q.adicCompletion L) := charZero_of_injective_algebraMap (emb q).injective
    apply norm_of_four ((map_ne_zero (emb q)).mpr hd') ((map_ne_zero (emb q)).mpr hb')
      (hs.map (emb q))
    let p := finitePlaceBelow (K := K) q
    let g := finitePlaceAdicCompletionMap K L p ⟨q,rfl⟩
    have eq (x : K) : g (emb p x) = emb q (i x) :=
      finitePlaceAdicCompletionMap_coe K L p ⟨q,rfl⟩ x
    have h := four_map g (hf p)
    rw [eq,eq,eq] at h
    exact h

theorem four_lg [NumberField K] {d b c : K} (hd : d ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : ∀ σ : K →+* ℝ, Four (σ d) (σ b) (σ c))
    (hi : ∀ σ : K →+* ℂ, Four (σ d) (σ b) (σ c))
    (hf : ∀ p : Place K, Four (emb p d) (emb p b) (emb p c)) : Four d b c := by
  by_cases hs : IsSquare d
  · exact four_of_norm hc (norm_over_square hd hb hc hr hi hf K hs)
  let : Fact (¬ IsSquare d) := ⟨hs⟩
  let L := QuadraticAlgebra K d 0
  let : NumberField L := NumberField.of_module_finite K L
  apply descend_four hc
  apply norm_over_square hd hb hc hr hi hf L
  refine ⟨QuadraticAlgebra.omega,?_⟩
  ext <;> simp [L,QuadraticAlgebra.omega]

#print axioms four_lg

theorem scale_four {F : Type} [Field F] (f : K →+* F) (a b d e k : K)
    (hk : k ≠ 0) (he : e = -(k*b*d)) :
    QuadZero f a b d e ↔ Four (f (k*a)) (f (k*b)) (f (k*d)) := by
  subst e
  simp only [QuadZero,Four,map_neg,map_mul]
  have hn := (map_ne_zero f).mpr hk
  constructor
  · rintro ⟨t,y,u,v,h,hq⟩
    exact ⟨t,y,u,v,h,by linear_combination f k * hq⟩
  · rintro ⟨t,y,u,v,h,hq⟩
    refine ⟨t,y,u,v,h,mul_left_cancel₀ hn ?_⟩
    linear_combination hq

theorem diagonal_lg (K : Type) [Field K] [NumberField K] : DiagonalLG K := by
  intro a b d e hr hi hf
  by_cases ha : a = 0
  · exact ⟨1,0,0,0,Or.inl one_ne_zero,by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨0,1,0,0,Or.inr (Or.inl one_ne_zero),by simp [hb]⟩
  by_cases hd : d = 0
  · exact ⟨0,0,1,0,Or.inr (Or.inr (Or.inl one_ne_zero)),by simp [hd]⟩
  by_cases he : e = 0
  · exact ⟨0,0,0,1,Or.inr (Or.inr (Or.inr one_ne_zero)),by simp [he]⟩
  let k := -e/(b*d)
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr he) (mul_ne_zero hb hd)
  have eq : e = -(k*b*d) := by unfold k; field_simp
  apply (scale_four _ a b d e k hk eq).mpr
  exact four_lg (mul_ne_zero hk ha) (mul_ne_zero hk hb) (mul_ne_zero hk hd)
    (fun σ => (scale_four σ a b d e k hk eq).mp (hr σ))
    (fun σ => (scale_four σ a b d e k hk eq).mp (hi σ))
    (fun p => (scale_four (emb p) a b d e k hk eq).mp (hf p))

theorem traceCover_of_goodKernel [NumberField K] {G : Type} [Group G] {χ : Kˣ →* G}
    {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c) (h : GoodKernel S χ) :
    TraceCover S χ c :=
  traceCover_of_diagonalLG hc h (diagonal_lg K)

#print axioms diagonal_lg
#print axioms traceCover_of_goodKernel

theorem park_from_goodKernel [NumberField K] {G : Type} [Group G] [Finite G]
    {S : Finset (I K)} {a b : Kˣ} (ha : GoodOutside S a) (hb : GoodOutside S b)
    (ray : D2 (fun z _ => rayTest S a z))
    {χ : Kˣ →* G} (sur : Function.Surjective χ) (hop : OpenAtS S χ)
    (h : GoodKernel S χ) :
    D2 (fun z _ => z ∈ Phi S a b) ∧ D2 (JacGraph S a b) :=
  park_from_open_classes ha hb ray sur hop (fun _ hc => traceCover_of_goodKernel hc h)

#print axioms park_from_goodKernel

end EM18.Park
