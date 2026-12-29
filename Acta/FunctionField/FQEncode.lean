import FQCert
open EM18.Park MvPolynomial
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 4500000
variable {K V : Type} [Field K]
def qtriples {R : Type} [CommRing R] (c ci m r d a b D : R) (w : Fin 8 → R) :
    Fin 14 → R × R × R :=
  let u := w 0
  let v := w 1
  let i := w 2
  let l := w 3
  let X := (d*(a*i*w 4^2-1))^2
  let Y := (d*(b*l*w 5^2-1))^2
  let Z := (d*(D*w 6^2-1))^2
  ![(c,m+(u*ci-1)^2,m),(c,m+(v*r-1)^2,m),
    (u,v+X,v),(u,l+X,l),(v,u+X,u),(v,i+X,i),
    (u,v+Y,v),(u,l+Y,l),(v,u+Y,u),(v,i+Y,i),
    (u,v+Z,v),(u,l+Z,l),(v,u+Z,u),(v,i+Z,i)]

theorem qtriple_eval (z : V → K) (c ci m r d a b D : MvPolynomial V K)
    (w : Fin 8 → MvPolynomial V K) (i : Fin 14) :
    let T := qtriples c ci m r d a b D w i
    (aeval z T.1,aeval z T.2.1,aeval z T.2.2) =
    qtriples (aeval z c) (aeval z ci) (aeval z m) (aeval z r) (aeval z d)
      (aeval z a) (aeval z b) (aeval z D) (fun j => aeval z (w j)) i := by
  fin_cases i <;> simp [qtriples]

variable {k : Type} [Field k] [Algebra k K]

def qtri (A : Data k K) (x : Fin 4 → K) (w : Fin 8 → K) :=
  qtriples (A.c:K) (A.c:K)⁻¹ A.m A.r A.d (w 7* -x 1) (w 7* -x 2) (w 7*x 0) w

theorem qbranch_iff (A : Data k K) (x : Fin 4 → K) :
    QBranch A x ↔ ∃ w : Fin 8 → K, w 0*w 2=1 ∧ w 1*w 3=1 ∧ w 7*x 1*x 2=x 3 ∧
      ∀ i, eachFour (qtri A x w i) := by
  have he (u v : Kˣ) (t y z l : K) :
      (∀ i, eachFour (qtri A x ![u,v,(u:K)⁻¹,(v:K)⁻¹,t,y,z,l] i)) ↔
      Mark A ((u:K)/(A.c:K)) ∧ Mark A ((v:K)*A.r) ∧ Check A u v (l* -x 1/u) t ∧ Check A u v (l* -x 2/v) y ∧ Check A u v (l*x 0) z := by
    simp [Fin.forall_fin_succ,qtri,qtriples,eachFour,Mark,Check,Strong,BallPair,div_eq_mul_inv,and_assoc]
  constructor
  · rintro ⟨l,hl,u,v,t,y,z,h⟩
    exact ⟨_,mul_inv_cancel₀ u.ne_zero,mul_inv_cancel₀ v.ne_zero,hl,(he u v t y z l).mpr h⟩
  · rintro ⟨w,hu,hv,hl,h⟩
    let u := Units.mk0 _ (left_ne_zero_of_mul_eq_one hu)
    let v := Units.mk0 _ (left_ne_zero_of_mul_eq_one hv)
    refine ⟨w 7,hl,u,v,w 4,w 5,w 6,(he u v _ _ _ _).mp ?_⟩
    have e : ![(u:K),(v:K),(u:K)⁻¹,(v:K)⁻¹,w 4,w 5,w 6,w 7] = w := by
      funext i
      fin_cases i <;> simp [u,v,inv_eq_of_mul_eq_one_right hu,inv_eq_of_mul_eq_one_right hv]
    rwa [e]
#print axioms qbranch_iff
variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

abbrev QVars := Fin 8 ⊕ Fin 14 × Fin 5
abbrev QInputs := Fin 4 ⊕ Fin (Fintype.card QVars)

theorem qbranch_poly (A : Data k K) :
    ∃ P : MvPolynomial QInputs K, ∀ x : Fin 4 → K, QBranch A x ↔
      ∃ z, eval (Sum.elim x z) P = 0 := by
  let e := Fintype.equivFin QVars
  let W (j : Fin 8) : MvPolynomial QInputs K := X (.inr (e (.inl j)))
  let Y (i : Fin 14) (j : Fin 5) : MvPolynomial QInputs K := X (.inr (e (.inr (i,j))))
  let T := qtriples (C (A.c:K)) (C (A.c:K)⁻¹) (C A.m) (C A.r) (C A.d)
    (W 7* -X (.inl 1)) (W 7* -X (.inl 2)) (W 7*X (.inl 0)) W
  let f (i : Fin 14) := testPoly (A.c:K) (T i).1 (T i).2.1 (T i).2.2 (Y i)
  obtain ⟨g,hg⟩ := pack A.nonsq f
  let P := pairEq (A.c:K) (W 0*W 2-1) (pairEq (A.c:K) (W 1*W 3-1)
    (pairEq (A.c:K) (W 7*X (.inl 1)*X (.inl 2)-X (.inl 3)) g))
  refine ⟨P,fun x => ?_⟩
  let w (z : Fin (Fintype.card QVars) → K) (j : Fin 8) := z (e (.inl j))
  let y (z : Fin (Fintype.card QVars) → K) (i : Fin 14) (j : Fin 5) := z (e (.inr (i,j)))
  have he (z : Fin (Fintype.card QVars) → K) : eval (Sum.elim x z) P = 0 ↔
      w z 0*w z 2 = 1 ∧ w z 1*w z 3 = 1 ∧ w z 7*x 1*x 2=x 3 ∧
        ∀ i, eachWitness (qtri A x (w z) i) (y z i) := by
    let l := Sum.elim x z
    change aeval l P = 0 ↔ _
    simp only [P,pair_zero A.nonsq,hg,map_sub,map_one,map_mul,sub_eq_zero]
    have hw (j : Fin 8) : aeval l (W j) = w z j := by simp [l,W,w]
    simp only [hw]
    have hx (i : Fin 4) : aeval l (X (.inl i) : MvPolynomial QInputs K) = x i := by simp [l]
    simp only [hx]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun i => ?_
    have ht : (aeval l (T i).1,aeval l (T i).2.1,aeval l (T i).2.2) =
        qtri A x (w z) i := by
      unfold T
      rw [qtriple_eval]
      simp [qtri,W,w,l]
    rw [← ht]
    unfold f
    rw [test_eval A.nonsq]
    simp [eachWitness,Y,y,l]
  simp_rw [he,qbranch_iff]
  constructor
  · rintro ⟨u,hu,hv,hl,ht⟩
    have hh (i : Fin 14) : ∃ t, eachWitness (qtri A x u i) t :=
      (four_witness _ _ _).mp (ht i)
    choose t h using hh
    let z := (Sum.elim u (fun ij : Fin 14 × Fin 5 => t ij.1 ij.2)) ∘ e.symm
    have hw : w z = u := by funext j; simp [w,z]
    have hy : y z = t := by funext i j; simp [y,z]
    exact ⟨z,by rw [hw,hy]; exact ⟨hu,hv,hl,h⟩⟩
  · rintro ⟨z,hu,hv,hl,h⟩
    exact ⟨w z,hu,hv,hl,fun i => (four_witness _ _ _).mpr ⟨y z i,h i⟩⟩


theorem four_dio (h2 : (2:k) ≠ 0) :
    diophantine (fun x : Fin 4 → K => anisotropicCoefficients x) := by
  obtain ⟨A⟩ := data_exists (K := K) h2
  obtain ⟨B,hB⟩ := other_data A h2
  obtain ⟨P,hP⟩ := qbranch_poly A
  obtain ⟨Q,hQ⟩ := qbranch_poly B
  refine ⟨_,P*Q,fun x => ?_⟩
  change anisotropicCoefficients x ↔ _
  rw [qbranches A B h2 hB x,hP x,hQ x]
  simp only [map_mul,mul_eq_zero,exists_or]
#print axioms four_dio
end Acta.FF



