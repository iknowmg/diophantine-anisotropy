import FTCertificate
open EM18.Park MvPolynomial
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 2500000
variable {K V : Type} [Field K]
theorem pack {r : K} (hr : ¬IsSquare r) {ι : Type} [Finite ι] (f : ι → MvPolynomial V K) :
    ∃ g : MvPolynomial V K, ∀ z : V → K, aeval z g = 0 ↔ ∀ i, aeval z (f i) = 0 := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, ∃ g : MvPolynomial V K,
      ∀ z : V → K, aeval z g = 0 ↔ ∀ i ∈ S, aeval z (f i) = 0 by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨pairEq r (f i) g,by simp only [pair_zero hr,hg,Finset.forall_mem_insert]; simp⟩

def triples {R : Type} [CommRing R] (c ci m r d a b : R) (w : Fin 6 → R) :
    Fin 10 → R × R × R :=
  let u := w 0
  let v := w 1
  let i := w 2
  let l := w 3
  let X := (d*(a*i*w 4^2-1))^2
  let Y := (d*(b*l*w 5^2-1))^2
  ![(c,m+(u*ci-1)^2,m),(c,m+(v*r-1)^2,m),
    (u,v+X,v),(u,l+X,l),(v,u+X,u),(v,i+X,i),
    (u,v+Y,v),(u,l+Y,l),(v,u+Y,u),(v,i+Y,i)]

def eachFour (t : K × K × K) := Four t.2.1 t.1 t.2.2
def eachWitness (t : K × K × K) := Witness t.1 t.2.1 t.2.2

theorem triple_eval (z : V → K) (c ci m r d a b : MvPolynomial V K)
    (w : Fin 6 → MvPolynomial V K) (i : Fin 10) :
    let T := triples c ci m r d a b w i
    (aeval z T.1,aeval z T.2.1,aeval z T.2.2) =
    triples (aeval z c) (aeval z ci) (aeval z m) (aeval z r) (aeval z d)
      (aeval z a) (aeval z b) (fun j => aeval z (w j)) i := by
  fin_cases i <;> simp [triples]

variable {k : Type} [Field k] [Algebra k K]

def tri (A : Data k K) (a b : K) (w : Fin 6 → K) :=
  triples (A.c:K) (A.c:K)⁻¹ A.m A.r A.d a b w

theorem proof_iff (A : Data k K) (a b : K) :
    ProofPair A a b ↔ ∃ w : Fin 6 → K, w 0*w 2=1 ∧ w 1*w 3=1 ∧
      ∀ i, eachFour (tri A a b w i) := by
  have he (u v : Kˣ) (t y : K) :
      (∀ i, eachFour (tri A a b ![u,v,(u:K)⁻¹,(v:K)⁻¹,t,y] i)) ↔
      Mark A ((u:K)/(A.c:K)) ∧ Mark A ((v:K)*A.r) ∧ Check A u v (a/u) t ∧ Check A u v (b/v) y := by
    simp [Fin.forall_fin_succ,tri,triples,eachFour,Mark,Check,Strong,BallPair,div_eq_mul_inv,and_assoc]
  constructor
  · rintro ⟨u,v,t,y,h⟩
    exact ⟨_,mul_inv_cancel₀ u.ne_zero,mul_inv_cancel₀ v.ne_zero,(he u v t y).mpr h⟩
  · rintro ⟨w,hu,hv,h⟩
    let u := Units.mk0 _ (left_ne_zero_of_mul_eq_one hu)
    let v := Units.mk0 _ (left_ne_zero_of_mul_eq_one hv)
    refine ⟨u,v,w 4,w 5,(he u v _ _).mp ?_⟩
    have e : ![(u:K),(v:K),(u:K)⁻¹,(v:K)⁻¹,w 4,w 5] = w := by
      funext i
      fin_cases i <;> simp [u,v,inv_eq_of_mul_eq_one_right hu,inv_eq_of_mul_eq_one_right hv]
    rwa [e]
#print axioms proof_iff
variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

abbrev Vars := Fin 6 ⊕ Fin 10 × Fin 5
abbrev Inputs := Fin 2 ⊕ Fin (Fintype.card Vars)

theorem proof_poly (A : Data k K) :
    ∃ P : MvPolynomial Inputs K, ∀ x : Fin 2 → K, ProofPair A (x 0) (x 1) ↔
      ∃ z, eval (Sum.elim x z) P = 0 := by
  let e := Fintype.equivFin Vars
  let W (j : Fin 6) : MvPolynomial Inputs K := X (.inr (e (.inl j)))
  let Y (i : Fin 10) (j : Fin 5) : MvPolynomial Inputs K := X (.inr (e (.inr (i,j))))
  let T := triples (C (A.c:K)) (C (A.c:K)⁻¹) (C A.m) (C A.r) (C A.d)
    (X (.inl 0)) (X (.inl 1)) W
  let f (i : Fin 10) := testPoly (A.c:K) (T i).1 (T i).2.1 (T i).2.2 (Y i)
  obtain ⟨g,hg⟩ := pack A.nonsq f
  let P := pairEq (A.c:K) (W 0*W 2-1) (pairEq (A.c:K) (W 1*W 3-1) g)
  refine ⟨P,fun x => ?_⟩
  let w (z : Fin (Fintype.card Vars) → K) (j : Fin 6) := z (e (.inl j))
  let y (z : Fin (Fintype.card Vars) → K) (i : Fin 10) (j : Fin 5) := z (e (.inr (i,j)))
  have he (z : Fin (Fintype.card Vars) → K) : eval (Sum.elim x z) P = 0 ↔
      w z 0*w z 2 = 1 ∧ w z 1*w z 3 = 1 ∧
        ∀ i, eachWitness (tri A (x 0) (x 1) (w z) i) (y z i) := by
    let l := Sum.elim x z
    change aeval l P = 0 ↔ _
    simp only [P,pair_zero A.nonsq,hg,map_sub,map_one,map_mul,sub_eq_zero]
    have hw (j : Fin 6) : aeval l (W j) = w z j := by simp [l,W,w]
    simp only [hw]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
    have ht : (aeval l (T i).1,aeval l (T i).2.1,aeval l (T i).2.2) =
        tri A (x 0) (x 1) (w z) i := by
      unfold T
      rw [triple_eval]
      simp [tri,W,w,l]
    rw [← ht]
    unfold f
    rw [test_eval A.nonsq]
    simp [eachWitness,Y,y,l]
  simp_rw [he,proof_iff]
  constructor
  · rintro ⟨u,hu,hv,ht⟩
    have hh (i : Fin 10) : ∃ t, eachWitness (tri A (x 0) (x 1) u i) t :=
      (four_witness _ _ _).mp (ht i)
    choose t h using hh
    let z := (Sum.elim u (fun ij : Fin 10 × Fin 5 => t ij.1 ij.2)) ∘ e.symm
    have hw : w z = u := by funext j; simp [w,z]
    have hy : y z = t := by funext i j; simp [y,z]
    exact ⟨z,by rw [hw,hy]; exact ⟨hu,hv,h⟩⟩
  · rintro ⟨z,hu,hv,h⟩
    exact ⟨w z,hu,hv,fun i => (four_witness _ _ _).mpr ⟨y z i,h i⟩⟩


theorem nonnorms_of_places (h2 : (2:k) ≠ 0) (pair : TwoPlaces k K) (comp : Companion k K) :
    diophantine (nonNormPair (K := K)) := by
  obtain ⟨A⟩ := data_exists (K := K) h2
  obtain ⟨B,hB⟩ := other_data A h2
  obtain ⟨P,hP⟩ := proof_poly A
  obtain ⟨Q,hQ⟩ := proof_poly B
  refine ⟨_,P*Q,fun x => ?_⟩
  rw [two_cert A B h2 hB pair comp x,hP x,hQ x]
  simp only [map_mul,mul_eq_zero,exists_or]
#print axioms proof_poly
#print axioms nonnorms_of_places

end Acta.FF
