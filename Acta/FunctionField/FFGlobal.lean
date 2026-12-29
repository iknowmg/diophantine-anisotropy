import FFWeak
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {K : Type} [Field K]
theorem descend (h2 : (2 : K) ≠ 0) {d b c : K} [Fact (¬ IsSquare d)] (hc : c ≠ 0)
    (h : BinaryNorm (algebraMap K (QuadraticAlgebra K d 0) b)
      (algebraMap K (QuadraticAlgebra K d 0) c)) : Four d b c := by
  obtain ⟨x,y,h⟩ := h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp only [pow_two,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im,zero_mul,mul_zero,add_zero] at hr hi
  have he : c = x.re^2-b*y.re^2+d*(x.im^2-b*y.im^2) := by linear_combination hr
  have ho : x.re*x.im-b*y.re*y.im = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination -hi
  by_cases hn : x.im^2-b*y.im^2 = 0
  · rw [hn,mul_zero,add_zero] at he
    exact four_of_norm hc ⟨_,_,he⟩
  refine ⟨x.im^2-b*y.im^2,x.re*y.im-x.im*y.re,x.im,y.im,Or.inl hn,?_⟩
  linear_combination -(x.im^2-b*y.im^2)*he - (x.re*x.im-b*y.re*y.im)*ho


theorem split_binary (h2 : (2 : K) ≠ 0) {b c : K} (hb : b ≠ 0) (hs : IsSquare b) :
    BinaryNorm b c := by
  obtain ⟨r,rfl⟩ := hs
  have hn := left_ne_zero_of_mul hb
  refine ⟨(c+1)/2,(c-1)/(2*r),?_⟩
  field_simp
  ring

def Hasse (k : Type) [Field k] := ∀ (F E : Type) [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    [FiniteDimensional F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] (a : Fˣ),
    (∀ w : Place k E, ∃ z : w.adicCompletion, Algebra.norm (w.restrict F).adicCompletion z =
      j (w.restrict F) a) → ∃ z : E, Algebra.norm F z = (a : F)

variable {k : Type} [Field k] [Finite k] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FunctionField k K]

theorem binary_global (H : Hasse k) (h2 : (2 : k) ≠ 0) {c b : K} (hc : c ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : Place k K, BinaryNorm (j p c) (j p b)) : BinaryNorm c b := by
  by_cases hs : IsSquare c
  · exact split_binary (two_up h2) hc hs
  let : Fact (¬IsSquare c) := ⟨hs⟩
  let L := QuadraticAlgebra K c 0
  let : Algebra.IsQuadraticExtension K L := ⟨QuadraticAlgebra.finrank_eq_two c 0⟩
  let : IsGalois K L := quadratic_galois (two_up h2) c
  let : HasPrincipalDivisors k K := (FunctionField.isCurveOver k K).toHasPrincipalDivisors
  let : HasPrincipalDivisors k L :=
    (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K L).toHasPrincipalDivisors
  apply (quad_norm_iff c b).mp
  apply H K L (Units.mk0 b hb)
  intro w
  have he : (QuadraticAlgebra.omega : L)*QuadraticAlgebra.omega = algebraMap K L c := by
    ext <;> simp [L,QuadraticAlgebra.omega]
  by_cases hsq : IsSquare (j (w.restrict K) c)
  · obtain ⟨z,hz⟩ := split_norm w _ he QuadraticAlgebra.adjoin_omega_eq_top hsq
      (Units.map (j (w.restrict K)).toMonoidHom (Units.mk0 b hb))
    exact ⟨z,congrArg Units.val hz⟩
  exact (local_iff w hsq _ he b).mpr (h _)

theorem local_ball (A : Data k K) (h2 : (2 : k) ≠ 0) {m z : K} (hm : m ≠ 0)
    (h : SmallAt A m z) (p : Place k K) :
    BinaryNorm (j p (A.c:K)) (j p m) ∨ IsSquare (j p ((m+z^2)/m)) := by
  by_cases hc : IsSquare (j p (A.c:K))
  · have hn : (A.c:K) ≠ 0 := fun e => A.nonsq (e ▸ IsSquare.zero)
    exact Or.inl (split_binary (two_up (K := p.adicCompletion) h2)
      ((map_ne_zero _).mpr hn) hc)
  by_cases he : Even (p.ord m)
  · exact Or.inl (even_norm p h2 (A.val_one p) hc hm he)
  right
  apply near_square p (two_up h2)
  rw [div_sub_one hm,add_sub_cancel_left]
  exact h p ⟨hc,Int.not_even_iff_odd.mp he⟩
#print axioms local_ball
#print axioms binary_global
#print axioms descend

theorem ball_extension (A : Data k K) (H : Hasse k) (h2 : (2 : k) ≠ 0)
    {m z : K} (hm : m ≠ 0) (hd : m+z^2 ≠ 0) (h : SmallAt A m z)
    (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] (hs : IsSquare (algebraMap K L (m+z^2))) :
    BinaryNorm (algebraMap K L (A.c:K)) (algebraMap K L m) := by
  let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
  let : Algebra (RatFunc k) L := pres.val
  let : IsScalarTower k (RatFunc k) L := pres.property.1
  let : FunctionField k L := pres.property.2
  have hc : (A.c:K) ≠ 0 := fun e => A.nonsq (e ▸ IsSquare.zero)
  apply binary_global H h2 ((map_ne_zero _).mpr hc) ((map_ne_zero _).mpr hm)
  intro w
  let p := w.restrict K
  let f := algebraMap p.adicCompletion w.adicCompletion
  have e (x : K) : j w (algebraMap K L x) = f (j p x) :=
    Place.adicCompletionComap_algebraMap_algebraMap K w x
  rcases local_ball A h2 hm h p with hn|hn
  · obtain ⟨x,y,hxy⟩ := hn
    refine ⟨f x,f y,?_⟩
    rw [e,e,hxy,map_sub,map_mul,map_pow,map_pow]
  · have hh := (hs.map (j w)).div (hn.map f)
    rw [← e,map_div₀,map_div₀,div_div_cancel₀
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr hd))] at hh
    obtain ⟨x,hx⟩ := hh
    exact ⟨x,0,by rw [hx]; ring⟩

theorem ball (A : Data k K) (H : Hasse k) (h2 : (2 : k) ≠ 0)
    (m z : K) (hm : m ≠ 0) (h : SmallAt A m z) : Four (m+z^2) (A.c:K) m := by
  by_cases hd : m+z^2 = 0
  · exact ⟨1,0,0,0,Or.inl one_ne_zero,by rw [hd]; ring⟩
  by_cases hs : IsSquare (m+z^2)
  · apply four_of_norm hm
    simpa using ball_extension A H h2 hm hd h K (by simpa)
  let : Fact (¬IsSquare (m+z^2)) := ⟨hs⟩
  apply descend (two_up h2) hm
  apply ball_extension A H h2 hm hd h
  exact ⟨QuadraticAlgebra.omega,by ext <;> simp [QuadraticAlgebra.omega]⟩
#print axioms ball

def IndexTwo (k K : Type) [Field k] [Field K] [Algebra k K] :=
  ∀ (L : Type) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsQuadraticExtension K L] [IsGalois K L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors k L], Nat.card (NQ k K L) = 2

theorem pair (A : Data k K) (I : IndexTwo k K) (h2 : (2 : k) ≠ 0)
    (p : Place k K) (hp : ¬IsSquare (j p (A.c:K))) (hne : p ≠ A.s) :
    ∃ b : Kˣ, Pattern A p b := by
  let : Fact (¬IsSquare (A.c:K)) := ⟨A.nonsq⟩
  let L := QuadraticAlgebra K (A.c:K) 0
  let : Algebra.IsQuadraticExtension K L := ⟨QuadraticAlgebra.finrank_eq_two _ 0⟩
  let : IsGalois K L := quadratic_galois (two_up h2) _
  let : HasPrincipalDivisors k K := (FunctionField.isCurveOver k K).toHasPrincipalDivisors
  let : HasPrincipalDivisors k L :=
    (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K L).toHasPrincipalDivisors
  exact pair_of_index A (two_up h2) (QuadraticAlgebra.omega : L)
    (by ext <;> simp [L,QuadraticAlgebra.omega]) (I L) p hp hne

theorem nonsquares_of_cft (H : Hasse k) (I : IndexTwo k K) (h2 : (2 : k) ≠ 0) :
    diophantine (fun a : Fin 1 → K => ¬ ∃ y : K, y^2 = a 0) := by
  obtain ⟨A⟩ := data_exists (K := K) h2
  obtain ⟨n,P,hP⟩ := A.dioph
  refine ⟨n,P,fun a => ?_⟩
  rw [← hP a]
  change (¬∃ y : K, y^2 = a 0) ↔ A.test (a 0)
  rw [← A.reduction h2 (pair A I h2) (ball A H h2),isSquare_iff_exists_sq]
  exact not_congr (exists_congr fun _ => eq_comm)

theorem binary_of_cft (H : Hasse k) (I : IndexTwo k K) (h2 : (2 : k) ≠ 0) :
    diophantine (fun a : Fin 2 → K => anisotropicCoefficients a) :=
  binary_diophantine_of_nonsquares (nonsquares_of_cft H I h2)
#print axioms binary_of_cft

end Acta.FF
