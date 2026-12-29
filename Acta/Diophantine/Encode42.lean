import Common42
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

open MvPolynomial
variable {V : Type}

/-- Fold a finite family of equations into one equation. -/
theorem pack_eq {ι : Type} [Finite ι] (f : ι → MvPolynomial V K) :
    ∃ g : MvPolynomial V K, ∀ z : V → K, aeval z g = 0 ↔ ∀ i, aeval z (f i) = 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨d,hd⟩ := nonsq K
  suffices ∀ S : Finset ι, ∃ g : MvPolynomial V K,
      ∀ z : V → K, aeval z g = 0 ↔ ∀ i ∈ S, aeval z (f i) = 0 by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨pairEq d (f i) g,by simp only [pair_zero hd,hg,Finset.forall_mem_insert]; simp⟩

/-- Coordinates are b,u,v,t,y,r and their inverses. -/
def args {R : Type} [CommRing R] (d a : R) (z : Fin 6 × Bool → R) : Fin 6 → R :=
  let B := z (0,true)*z (4,true)^2
  let R' := z (0,true)*z (2,false)*z (5,true)^2
  ![z (1,true), z (1,false), d*B, d*R', d*(z (0,false)*z (2,true)*z (5,false)^2),
    d*(a*z (3,true)^2-z (1,true))*(z (0,false)*z (4,false)^2)]

def coords (z : Fin 6 → Kˣ) (i : Fin 6 × Bool) : K :=
  if i.2 then ↑(z i.1) else (↑(z i.1) : K)⁻¹

omit [NumberField K] in
theorem args_iff (d a : Kˣ) (z : Fin 6 → Kˣ) :
    (∀ i, plusRel (HalfTrace (z 1)) (HalfTrace (z 1)) (z 2)
      (args (d : K) (a : K) (coords z) i)) ↔
    tests d (z 1) (z 2) (a*z 3^2) (z 0*z 4^2) (z 0/z 2*z 5^2) := by
  simp_rw [← mem_half_sum]
  simp [Fin.forall_fin_succ,args,coords,tests,
    Units.val_pow_eq_pow_val,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

omit [NumberField K] in
theorem args_eval (z : V → K) (d a : MvPolynomial V K)
    (w : Fin 6 × Bool → MvPolynomial V K) (i : Fin 6) :
    aeval z (args d a w i) = args (aeval z d) (aeval z a) (fun j => aeval z (w j)) i := by
  fin_cases i <;> simp [args]

def halfPoly {R : Type} [CommRing R] (u v x y m n : R) :=
  x^2-u*y^2-v*(m^2-u*n^2)-1

omit [NumberField K] in
theorem halfsum_iff (u v : Kˣ) (x : K) :
    plusRel (HalfTrace u) (HalfTrace u) v x ↔ ∃ w : Fin 7 → K,
      halfPoly (u : K) v (w 0) (w 1) (w 2) (w 3) = 0 ∧
      halfPoly (u : K) v (x-w 0) (w 4) (w 5) (w 6) = 0 := by
  simp only [halfPoly,sub_eq_zero]
  constructor
  · rintro ⟨t,⟨a,b,c,h⟩,e,f,g,k⟩
    exact ⟨![t,a,b,c,e,f,g],h,k⟩
  · rintro ⟨w,h,k⟩
    exact ⟨w 0,⟨w 1,w 2,w 3,h⟩,w 4,w 5,w 6,k⟩

theorem test_poly (d : Kˣ) (A : MvPolynomial V K)
    (Z : Fin 6 × Bool → MvPolynomial V K) (Y : Fin 6 → Fin 7 → MvPolynomial V K) :
    ∃ g : MvPolynomial V K, ∀ e : V → K,
      aeval e g = 0 ↔ ∀ i : Fin 6,
        let w := fun j => aeval e (Y i j)
        let z := fun j => aeval e (Z j)
        let x := args (d : K) (aeval e A) z i
        halfPoly (z (1,true)) (z (2,true)) (w 0) (w 1) (w 2) (w 3) = 0 ∧
        halfPoly (z (1,true)) (z (2,true)) (x-w 0) (w 4) (w 5) (w 6) = 0 := by
  obtain ⟨c,hc⟩ := nonsq K
  let f (i : Fin 6) :=
    let w := Y i
    let x := args (C (d : K)) A Z i
    pairEq c (halfPoly (Z (1,true)) (Z (2,true)) (w 0) (w 1) (w 2) (w 3))
      (halfPoly (Z (1,true)) (Z (2,true)) (x-w 0) (w 4) (w 5) (w 6))
  obtain ⟨g,hg⟩ := pack_eq f
  refine ⟨g,fun e => ?_⟩
  rw [hg]
  simp only [f,pair_zero hc,halfPoly,map_sub,map_mul,map_pow,map_one,args_eval,aeval_C,
    Algebra.algebraMap_self_apply]

set_option maxHeartbeats 1500000 in
theorem cert_dioph {T : Finset (I K)} {d : Kˣ} (hd : GoodOutside T d)
    (ht : ∀ i ∈ T, i.IsPrime ∧ i ≠ ⊥) (s : Place K) (hs : s.asIdeal ∈ T) :
    D2 (fun a x => ∃ b : Kˣ, ↑b = x ∧ cert T s d a b) := by
  classical
  obtain ⟨W,hw,f,hf⟩ := marker_dioph hd ht s hs
  obtain ⟨c,hc⟩ := nonsq K
  let U := (Fin 6 × Bool) ⊕ W ⊕ (Fin 6 × Fin 7)
  let A : MvPolynomial (Bool ⊕ U) K := X (.inl true)
  let B : MvPolynomial (Bool ⊕ U) K := X (.inl false)
  let Z (i : Fin 6 × Bool) : MvPolynomial (Bool ⊕ U) K := X (.inr (.inl i))
  let Y (i : Fin 6) (j : Fin 7) : MvPolynomial (Bool ⊕ U) K := X (.inr (.inr (.inr (i,j))))
  obtain ⟨g,hg⟩ := test_poly d A Z Y
  obtain ⟨k,hk⟩ := pack_eq (fun i : Fin 6 => Z (i,true)*Z (i,false)-1)
  let m := plug f (Z (1,true)) (Z (2,true)) (fun w => Sum.inr (.inr (.inl w)))
  let P := pairEq c k (pairEq c (Z (0,true)-B) (pairEq c m g))
  refine ⟨U,inferInstance,P,?_⟩
  intro a x
  simp only [P,pair_zero hc,hk,hg,m,plug_eval,A,B,Z,Y,aeval_X,map_sub,map_mul,map_one,
    Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,sub_eq_zero]
  constructor
  · rintro ⟨b,rfl,u,v,t,y,r,hm,htest⟩
    let z : Fin 6 → Kˣ := ![b,u,v,t,y,r]
    obtain ⟨w,hw'⟩ := (hf u v).mp ⟨v,rfl,hm⟩
    have h := (args_iff d a z).mpr htest
    simp_rw [halfsum_iff] at h
    choose l hl using h
    refine ⟨Sum.elim (coords z) (Sum.elim w (fun i => l i.1 i.2)),?_,rfl,hw',hl⟩
    intro i
    exact mul_inv_cancel₀ (z i).ne_zero
  · rintro ⟨w,hw',hb,hm,hl⟩
    let z : Fin 6 → Kˣ := fun i => Units.mk0 _ (left_ne_zero_of_mul_eq_one (hw' i))
    obtain ⟨v,hv,hv'⟩ := (hf (z 1) (z 2)).mpr ⟨fun i => w (.inr (.inl i)),hm⟩
    obtain rfl : v = z 2 := Units.ext hv
    refine ⟨z 0,hb,z 1,z 2,z 3,z 4,z 5,hv',(args_iff d a z).mp ?_⟩
    have he : coords z = fun i => w (.inl i) := by
      funext i
      rcases i with ⟨j,_|_⟩
      · exact inv_eq_of_mul_eq_one_right (hw' j)
      · rfl
    rw [he]
    intro i
    exact (halfsum_iff _ _ _).mpr ⟨fun j => w (.inr (.inr (i,j))),hl i⟩

#print axioms cert_dioph

end EM18.Park
