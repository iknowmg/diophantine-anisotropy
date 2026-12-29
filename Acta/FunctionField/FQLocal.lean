import ActaFunctionTernary
import ActaFour
import Nyll.ClassFieldTheory.Theorems.HilbertSymbols.LocalHilbertPairingExists
open ClassFieldTheory
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 2500000
variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FunctionField k K]

theorem square_of_failure (p : Place k K) (h2 : (2:k) ≠ 0) (D a b : Kˣ)
    (hn : ¬ Four (j p D) (j p a) (j p b)) : IsSquare (j p D) := by
  let : ValuativeRel p.adicCompletion := FunctionField.placeCompletionValuativeRel p
  let : IsNonarchimedeanLocalField p.adicCompletion :=
    FunctionField.placeCompletion_isNonarchimedeanLocalField p
  have ht := two_up (K := p.adicCompletion) h2
  obtain ⟨r,hr⟩ := CharP.exists p.adicCompletion
  have hr' : r ≠ 2 := by
    rintro rfl
    exact ht (by simpa using CharP.cast_eq_zero p.adicCompletion 2)
  obtain ⟨B,hB⟩ := exists_localHilbertPairing p.adicCompletion 2 (by simpa using ht)
    ⟨-1,(mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one r hr')⟩
  obtain ⟨P⟩ := local_pairing B hB
  let i := Units.map (j p).toMonoidHom
  let x := ![i D,-i a,-i b,i a*i b]
  have h : anisotropic (fun l => (x l : p.adicCompletion)) := by
    rw [show (fun l => (x l : p.adicCompletion)) =
      ![j p D,-j p a,-j p b,j p a*j p b] by
        funext l; fin_cases l <;> simp [x,i]]
    exact (four_aniso _ _ _).mpr hn
  obtain ⟨⟨t,he⟩,_⟩ := (P.quaternary ht x).mp h
  change t^2 = j p D * -(j p a) * -(j p b) * (j p a * j p b) at he
  rw [isSquare_iff_exists_sq]
  refine ⟨t/(j p a*j p b),?_⟩
  rw [div_pow,he]
  have ha := (map_ne_zero (j p)).mpr a.ne_zero
  have hb := (map_ne_zero (j p)).mpr b.ne_zero
  field_simp

theorem four_extension (h2 : (2:k) ≠ 0) (D a b : Kˣ)
    (h : ∀ p : Place k K, Four (j p D) (j p a) (j p b))
    (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] (hs : IsSquare (algebraMap K L (D:K))) :
    BinaryNorm (algebraMap K L (a:K)) (algebraMap K L (b:K)) := by
  let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
  let : Algebra (RatFunc k) L := pres.val
  let : IsScalarTower k (RatFunc k) L := pres.property.1
  let : FunctionField k L := pres.property.2
  apply binary_global (hasse k) h2 ((map_ne_zero _).mpr a.ne_zero) ((map_ne_zero _).mpr b.ne_zero)
  intro w
  let p := w.restrict K
  let f := algebraMap p.adicCompletion w.adicCompletion
  have e (x : K) : j w (algebraMap K L x) = f (j p x) :=
    Place.adicCompletionComap_algebraMap_algebraMap K w x
  by_contra hn
  have ha := (map_ne_zero (algebraMap K L)).mpr a.ne_zero
  apply hn
  refine norm_four ((map_ne_zero (j w)).mpr ((map_ne_zero _).mpr D.ne_zero))
    (ob_ns w h2 ha hn) (hs.map (j w)) ?_
  rw [e,e,e]
  exact four_map f (h p)

theorem four_iff (h2 : (2:k) ≠ 0) (D a b : Kˣ) :
    ¬ Four (D:K) a b ↔ ∃ p : Place k K, Ob p a b ∧ IsSquare (j p D) := by
  constructor
  · intro hn
    by_contra! h
    have H (p : Place k K) : Four (j p D) (j p a) (j p b) := by
      by_contra hf
      exact h p (fun n => hf (four_of_norm ((map_ne_zero _).mpr b.ne_zero) n))
        (square_of_failure p h2 D a b hf)
    apply hn
    by_cases hs : IsSquare (D:K)
    · apply four_of_norm b.ne_zero
      simpa using four_extension h2 D a b H K (hs.map (algebraMap K K))
    let : Fact (¬IsSquare (D:K)) := ⟨hs⟩
    apply descend (two_up h2) b.ne_zero
    apply four_extension h2 D a b H
    exact ⟨QuadraticAlgebra.omega,by ext <;> simp [QuadraticAlgebra.omega]⟩
  · rintro ⟨p,hp,hs⟩ hf
    exact hp (norm_four ((map_ne_zero _).mpr D.ne_zero) (ob_ns p h2 a.ne_zero hp)
      hs (four_map (j p) hf))
#print axioms four_iff
end Acta.FF


