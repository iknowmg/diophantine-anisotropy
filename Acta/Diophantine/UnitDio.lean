import FourCert
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

open MvPolynomial
variable {n : ℕ}
abbrev Vec (n : ℕ) (K : Type) [Field K] := Fin n → Kˣ
abbrev Slots (n : ℕ) := Fin n × Bool

def vals (x : Vec n K) (i : Slots n) : K :=
  if i.2 then ↑(x i.1) else (↑(x i.1) : K)⁻¹

def UD (P : Vec n K → Prop) : Prop :=
  ∃ (W : Type) (_ : Finite W) (f : MvPolynomial (Slots n ⊕ W) K),
    ∀ x, P x ↔ ∃ w : W → K, aeval (Sum.elim (vals x) w) f = 0

def Reg (f : Vec n K → Kˣ) : Prop :=
  ∃ p q : MvPolynomial (Slots n) K, ∀ x,
    aeval (vals x) p = (f x : K) ∧ aeval (vals x) q = (↑(f x) : K)⁻¹

variable {f g : Vec n K → Kˣ}

omit [NumberField K] in
theorem Reg.var (i : Fin n) : Reg (K := K) (fun x => x i) :=
  ⟨X (i,true), X (i,false), by simp [vals]⟩

omit [NumberField K] in
theorem Reg.neg (h : Reg f) : Reg (fun x => -f x) := by
  obtain ⟨p,q,h⟩ := h
  exact ⟨-p,-q,fun x => by simp only [map_neg,(h x).1,(h x).2]; simp⟩

omit [NumberField K] in
theorem Reg.mul (h : Reg f) (k : Reg g) : Reg (fun x => f x * g x) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  exact ⟨p*r,q*s,fun x => by simp only [map_mul,(h x).1,(h x).2,(k x).1,(k x).2]; simp [mul_comm]⟩

omit [NumberField K] in
theorem Reg.div (h : Reg f) (k : Reg g) : Reg (fun x => f x / g x) := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  exact ⟨p*s,q*r,fun x => by simp only [map_mul,(h x).1,(h x).2,(k x).1,(k x).2]; simp [div_eq_mul_inv,mul_comm]⟩

omit [NumberField K] in
theorem ren_eval {V W : Type} (p : MvPolynomial V K) (f : V → W) (x : W → K) :
    aeval x (rename f p) = aeval (x ∘ f) p := by
  rw [aeval_rename]

variable {P Q : Vec n K → Prop}

theorem UD.combine (h : UD P) (k : UD Q) (b : Bool) :
    UD (fun x => if b then P x ∧ Q x else P x ∨ Q x) := by
  obtain ⟨U,hu,p,hp⟩ := h
  obtain ⟨V,hv,q,hq⟩ := k
  obtain ⟨d,hd⟩ := nonsq K
  let l : Slots n ⊕ U → Slots n ⊕ U ⊕ V := Sum.map id Sum.inl
  let r : Slots n ⊕ V → Slots n ⊕ U ⊕ V := Sum.map id Sum.inr
  let F := rename l p
  let G := rename r q
  refine ⟨U ⊕ V,inferInstance,if b then pairEq d F G else F*G,fun x => ?_⟩
  have e (w : U ⊕ V → K) : Sum.elim (vals x) w ∘ l = Sum.elim (vals x) (w ∘ Sum.inl) :=
    by funext i; cases i <;> rfl
  have t (w : U ⊕ V → K) : Sum.elim (vals x) w ∘ r = Sum.elim (vals x) (w ∘ Sum.inr) :=
    by funext i; cases i <;> rfl
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,pair_zero hd,map_mul,
    mul_eq_zero,F,G,ren_eval,e,t,hp,hq]
  · constructor
    · rintro (⟨u,h⟩|⟨v,h⟩)
      · exact ⟨Sum.elim u 0,Or.inl h⟩
      · exact ⟨Sum.elim 0 v,Or.inr h⟩
    · rintro ⟨w,h|h⟩
      · exact Or.inl ⟨w ∘ Sum.inl,h⟩
      · exact Or.inr ⟨w ∘ Sum.inr,h⟩
  · constructor
    · rintro ⟨⟨u,h⟩,⟨v,k⟩⟩
      exact ⟨Sum.elim u v,h,k⟩
    · rintro ⟨w,h,k⟩
      exact ⟨⟨w ∘ Sum.inl,h⟩,⟨w ∘ Sum.inr,k⟩⟩

theorem UD.and (h : UD P) (k : UD Q) : UD (fun x => P x ∧ Q x) := h.combine k true
theorem UD.or (h : UD P) (k : UD Q) : UD (fun x => P x ∨ Q x) := h.combine k false

theorem UD.some {ι : Type} [Finite ι] (R : ι → Vec n K → Prop)
    (h : ∀ i, UD (R i)) : UD (fun x => ∃ i, R i x) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, UD (fun x => ∃ i ∈ S, R i x) by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Empty,inferInstance,1,by simp⟩
  | @insert i S _ ih => simp only [Finset.exists_mem_insert]; exact (h i).or ih

omit [NumberField K] in
theorem Reg.pull (hf : Reg f) {R : Kˣ → Prop} (h : D2 (fun z _ => R z)) :
    UD (fun x => R (f x)) := by
  obtain ⟨W,hw,p,hp⟩ := h
  obtain ⟨F,_,hF⟩ := hf
  refine ⟨W,hw,plug p (rename Sum.inl F) 0 Sum.inr,fun x => ?_⟩
  have e (w : W → K) : Sum.elim (vals x) w ∘ Sum.inl = vals x := rfl
  simp only [plug_eval,ren_eval,e,(hF x).1,map_zero,Sum.elim_inr]
  exact hp _ 0

theorem UD.toActa {R : (Fin n → K) → Prop}
    (h : UD (fun x : Vec n K => R (fun i => x i))) :
    Acta.diophantine (fun a : Fin n → K => (∀ i, a i ≠ 0) ∧ R a) := by
  classical
  obtain ⟨W,hw,f,hf⟩ := h
  obtain ⟨d,hd⟩ := nonsq K
  let := Fintype.ofFinite (Fin n ⊕ W)
  let m := Fintype.card (Fin n ⊕ W)
  let e : (Fin n ⊕ W) ≃ Fin m := Fintype.equivFin _
  let A (i : Fin n) : MvPolynomial (Fin n ⊕ Fin m) K := X (.inl i)
  let B (i : Fin n) : MvPolynomial (Fin n ⊕ Fin m) K := X (.inr (e (.inl i)))
  obtain ⟨g,hg⟩ := pack_eq (fun i => A i * B i - 1)
  let l : Slots n ⊕ W → Fin n ⊕ Fin m :=
    Sum.elim (fun i => if i.2 then .inl i.1 else .inr (e (.inl i.1))) (fun w => .inr (e (.inr w)))
  let p := pairEq d g (rename l f)
  refine ⟨m,p,fun a => ?_⟩
  change _ ↔ ∃ z, aeval (Sum.elim a z) p = 0
  simp only [p,pair_zero hd,hg,A,B,map_sub,map_mul,map_one,aeval_X,Sum.elim_inl,
    Sum.elim_inr,sub_eq_zero,ren_eval]
  constructor
  · rintro ⟨ha,hr⟩
    let x := fun i => Units.mk0 _ (ha i)
    obtain ⟨w,hw'⟩ := (hf x).mp hr
    let z := Sum.elim (fun i => (a i)⁻¹) w ∘ e.symm
    refine ⟨z,fun i => by simp [z,ha i],?_⟩
    rw [show Sum.elim a z ∘ l = Sum.elim (vals x) w by
      funext i
      rcases i with ⟨i,_|_⟩|j <;> simp [l,z,vals,x]]
    exact hw'
  · rintro ⟨z,hz,he⟩
    have ha := fun i => left_ne_zero_of_mul_eq_one (hz i)
    let x := fun i => Units.mk0 _ (ha i)
    refine ⟨ha,(hf x).mpr ⟨fun i => z (e (.inr i)),?_⟩⟩
    rw [← show Sum.elim a z ∘ l = Sum.elim (vals x) (fun i => z (e (.inr i))) by
      funext i
      rcases i with ⟨i,_|_⟩|j
      · exact (inv_eq_of_mul_eq_one_right (hz i)).symm
      · rfl
      · rfl]
    exact he

omit [NumberField K] in
theorem eval_half {V : Type} (x : V → K) (u v t y r s : MvPolynomial V K) :
    aeval x (halfPoly u v t y r s) = halfPoly (aeval x u) (aeval x v) (aeval x t)
      (aeval x y) (aeval x r) (aeval x s) := by
  simp only [halfPoly,map_sub,map_mul,map_pow,map_one]

set_option maxHeartbeats 2000000 in
theorem marked_ud {T : Finset (I K)} {d : Kˣ} (hd : GoodOutside T d)
    (ht : ∀ i ∈ T, i.IsPrime ∧ i ≠ ⊥) (s : Place K) (hs : s.asIdeal ∈ T)
    {D a b : Vec n K → Kˣ} (hD : Reg D) (ha : Reg a) (hb : Reg b) :
    UD (fun x => markedFour T s d (D x) (a x) (b x)) := by
  classical
  obtain ⟨W,hw,f,hf⟩ := marker_dioph hd ht s hs
  obtain ⟨c,hc⟩ := nonsq K
  obtain ⟨pd,_,ed⟩ := hD
  obtain ⟨pa,_,ea⟩ := ha
  obtain ⟨pb,_,eb⟩ := hb
  let U := (Fin 6 × Bool) ⊕ W ⊕ (Fin 6 × Fin 7) ⊕ (Unit ⊕ Fin 7)
  let A : MvPolynomial (Slots n ⊕ U) K := rename Sum.inl pa
  let B : MvPolynomial (Slots n ⊕ U) K := rename Sum.inl pb
  let E : MvPolynomial (Slots n ⊕ U) K := rename Sum.inl pd
  let Z (i : Slots 6) : MvPolynomial (Slots n ⊕ U) K := X (.inr (.inl i))
  let Y (i : Fin 6) (j : Fin 7) : MvPolynomial (Slots n ⊕ U) K :=
    X (.inr (.inr (.inr (.inl (i,j)))))
  let L (i : Unit ⊕ Fin 7) : MvPolynomial (Slots n ⊕ U) K :=
    X (.inr (.inr (.inr (.inr i))))
  let w (i : Fin 7) := L (.inr i)
  let R := C (d : K)*(E*L (.inl ())^2-1)*(Z (0,false)*Z (4,false)^2)
  let H := halfPoly (Z (1,true)) (Z (2,true))
  let J := pairEq c (H (w 0) (w 1) (w 2) (w 3)) (H (R-w 0) (w 4) (w 5) (w 6))
  obtain ⟨g,hg⟩ := test_poly d A Z Y
  obtain ⟨k,hk⟩ := pack_eq (fun i : Fin 6 => Z (i,true)*Z (i,false)-1)
  let m := plug f (Z (1,true)) (Z (2,true)) (fun w => Sum.inr (.inr (.inl w)))
  let P := pairEq c k (pairEq c (Z (0,true)-B) (pairEq c m (pairEq c g J)))
  refine ⟨U,inferInstance,P,?_⟩
  intro x
  have ee (l : U → K) : Sum.elim (vals x) l ∘ Sum.inl = vals x := rfl
  simp only [P,pair_zero hc,hk,hg,m,plug_eval,A,B,Z,Y,J,H,w,R,L,E,eval_half,
    aeval_X,map_sub,map_mul,map_one,map_pow,aeval_C,Algebra.algebraMap_self_apply,
    Sum.elim_inr,sub_eq_zero,ren_eval,ee,(ea x).1,(eb x).1,(ed x).1]
  have eq (z : Fin 6 → Kˣ) (j : K) :
      (d : K)*((D x : K)*j^2-1)/((z 0*z 4^2 : Kˣ) : K) =
      (d : K)*((D x : K)*j^2-1)*(coords z (0,false)*coords z (4,false)^2) := by
    simp [coords,div_eq_mul_inv,Units.val_pow_eq_pow_val,mul_comm]
  constructor
  · rintro ⟨u,v,t,y,r,hm,htest,j,hj⟩
    let z : Fin 6 → Kˣ := ![b x,u,v,t,y,r]
    obtain ⟨l,hl⟩ := (hf u v).mp ⟨v,rfl,hm⟩
    have h := (args_iff d (a x) z).mpr htest
    simp_rw [halfsum_iff] at h
    choose o ho using h
    obtain ⟨q,hq⟩ := (halfsum_iff _ _ _).mp hj
    change halfPoly _ _ _ _ _ _ = 0 ∧ halfPoly _ _ (_ - _) _ _ _ = 0 at hq
    have e := eq z j
    change (d : K)*((D x : K)*j^2-1)/((b x*y^2 : Kˣ) : K) = _ at e
    rw [e] at hq
    refine ⟨Sum.elim (coords z) (Sum.elim l (Sum.elim (fun i => o i.1 i.2)
      (Sum.elim (fun _ => j) q))),?_,rfl,hl,ho,hq⟩
    intro i
    exact mul_inv_cancel₀ (z i).ne_zero
  · rintro ⟨l,hl,hb,hm,ho,hq⟩
    let z : Fin 6 → Kˣ := fun i => Units.mk0 _ (left_ne_zero_of_mul_eq_one (hl i))
    obtain ⟨v,hv,hv'⟩ := (hf (z 1) (z 2)).mpr ⟨fun i => l (.inr (.inl i)),hm⟩
    obtain rfl : v = z 2 := Units.ext hv
    have he : coords z = fun i => l (.inl i) := by
      funext i
      rcases i with ⟨j,_|_⟩
      · exact inv_eq_of_mul_eq_one_right (hl j)
      · rfl
    have hz : z 0 = b x := Units.ext hb
    let j := l (.inr (.inr (.inr (.inl ()))))
    refine ⟨z 1,z 2,z 3,z 4,z 5,hv',?_,j,?_⟩
    · rw [← hz]
      apply (args_iff d (a x) z).mp
      rw [he]
      intro i
      exact (halfsum_iff _ _ _).mpr ⟨fun k => l (.inr (.inr (.inl (i,k)))),ho i⟩
    · rw [← hz,eq z j,he,halfsum_iff]
      exact ⟨fun i => l (.inr (.inr (.inr (.inr i)))),hq⟩

#print axioms marked_ud

end EM18.Park
