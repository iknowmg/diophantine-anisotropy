import FFAvoid
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
variable {k K : Type} [Field k] [Field K] [Algebra k K] (p : Place k K)
set_option maxHeartbeats 600000

theorem norm_val (h2 : (2 : K) ≠ 0) {c : K} (hc : p.adicValuation c = 1)
    (hn : ¬ IsSquare (j p c)) (x y : K) :
    p.adicValuation (x^2 - c*y^2) = max (p.adicValuation x ^ 2) (p.adicValuation y ^ 2) := by
  let v := p.adicValuation
  have he : v (c*y^2) = v y ^ 2 := by rw [map_mul,map_pow,hc,one_mul]
  change v _ = max (v x ^ 2) (v y ^ 2)
  rw [← he, ← map_pow]
  rcases lt_trichotomy (v (x^2)) (v (c*y^2)) with h|h|h
  · rw [max_eq_right h.le,v.map_sub_eq_of_lt_right h]
  · rw [← h,max_self]
    apply le_antisymm (v.map_sub_le le_rfl h.ge)
    by_contra! hlt
    have hx : x ≠ 0 := by intro e; simp [e] at hlt
    have hy : y ≠ 0 := by intro e; rw [h,e] at hlt; simp at hlt
    have ht : v (c*(y/x)^2 - 1) < 1 := by
      rw [div_pow, ← mul_div_assoc,div_sub_one (pow_ne_zero 2 hx),map_div₀,
        v.map_sub_swap,div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hx)))]
      exact hlt
    have hs := (near_square p h2 _ ht).div ((IsSquare.sq (y/x)).map (j p))
    rw [map_mul,mul_div_cancel_right₀ _ ((map_ne_zero (j p)).mpr
      (pow_ne_zero 2 (div_ne_zero hy hx)))] at hs
    exact hn hs
  · rw [max_eq_left h.le,v.map_sub_eq_of_lt_left h]

theorem parity {b x y : K} (hb : b ≠ 0) (ho : Odd (p.ord b)) (hx : x ≠ 0)
    (h : p.adicValuation x ^ 2 = p.adicValuation b * p.adicValuation y ^ 2) : False := by
  have hy : y ≠ 0 := by
    intro e
    simp [e,hx] at h
  rw [← map_pow,← map_pow,← map_mul,
    p.adicValuation_eq_exp_neg_ord (pow_ne_zero 2 hx),
    p.adicValuation_eq_exp_neg_ord (mul_ne_zero hb (pow_ne_zero 2 hy)),
    WithZero.exp_inj,neg_inj,p.ord_mul hb (pow_ne_zero 2 hy),pow_two,pow_two,
    p.ord_mul hx hx,p.ord_mul hy hy] at h
  obtain ⟨m,hm⟩ := ho
  omega
#print axioms norm_val
#print axioms parity

theorem ball_small (h2 : (2 : K) ≠ 0) {c b z : K} (hc : p.adicValuation c = 1)
    (hn : ¬IsSquare (j p c)) (hb : b ≠ 0) (ho : Odd (p.ord b))
    (hl : p.adicValuation b < 1) (hf : Four (b+z^2) c b) :
    p.adicValuation z < 1 := by
  let v := p.adicValuation
  by_contra! hz
  have hz0 : z ≠ 0 := by intro e; simp [e] at hz
  obtain ⟨t,y,u,w,hne,he⟩ := hf
  let A := (z*t)^2-c*y^2
  have eq : A + b*t^2 = b*(u^2-c*w^2) := by unfold A; linear_combination he
  have hv : v A = max ((v (z*t))^2) ((v y)^2) := norm_val p h2 hc hn _ _
  have ha : A ≠ 0 := by
    intro e
    rw [e,map_zero] at hv
    have hty := max_le_iff.mp hv.ge
    have ht : t = 0 := by simpa [hz0] using hty.1
    have hy : y = 0 := by simpa using hty.2
    rw [e,ht,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at eq
    have hu := (mul_eq_zero.mp eq.symm).resolve_left hb
    have hv' := norm_val p h2 hc hn u w
    rw [hu,map_zero] at hv'
    have hw := max_le_iff.mp hv'.ge
    exact hne.elim (· ht) fun h => h.elim (· hy) fun h =>
      h.elim (· (by simpa using hw.1)) (· (by simpa using hw.2))
  have hs : v (b*t^2) < v A := by
    by_cases ht : t = 0
    · simp [ht]; exact zero_lt_iff.mpr ((map_ne_zero v).mpr ha)
    rw [map_mul,map_pow]
    have hlt := mul_lt_mul_of_pos_right hl (pow_pos (zero_lt_iff.mpr ((map_ne_zero v).mpr ht)) 2)
    rw [one_mul] at hlt
    apply lt_of_lt_of_le hlt
    rw [hv,map_mul,mul_pow]
    exact le_max_of_le_left (le_mul_of_one_le_left zero_le (one_le_pow₀ hz))
  have hh := congrArg (fun a => v a) eq
  change v (A+b*t^2) = v (b*(u^2-c*w^2)) at hh
  rw [v.map_add_eq_of_lt_left hs,map_mul,show v (u^2-c*w^2) = _ from norm_val p h2 hc hn u w] at hh
  have hpos : v A ≠ 0 := (map_ne_zero v).mpr ha
  rw [hv] at hh hpos
  rcases max_choice (v (z*t)^2) (v y^2) with e|e <;> rw [e] at hh hpos <;>
    rcases max_choice (v u^2) (v w^2) with f|f <;> rw [f] at hh <;>
    exact parity p hb ho (by intro h; simp [h] at hpos) hh
#print axioms ball_small

def BallPair (c b z : K) : Prop :=
  Four (b+z^2) c b ∧ Four (b⁻¹+z^2) c b⁻¹

theorem pair_small (h2 : (2 : K) ≠ 0) {c b z : K} (hc : p.adicValuation c = 1)
    (hn : ¬IsSquare (j p c)) (hb : b ≠ 0) (ho : Odd (p.ord b))
    (hf : BallPair c b z) : p.adicValuation z < 1 := by
  by_cases h : 0 < p.ord b
  · apply ball_small p h2 hc hn hb ho _ hf.1
    rw [p.adicValuation_eq_exp_neg_ord hb,← WithZero.exp_zero,WithZero.exp_lt_exp]
    omega
  · have hi : p.ord b⁻¹ = -p.ord b := by
      have e := p.ord_mul hb (inv_ne_zero hb)
      rw [mul_inv_cancel₀ hb,p.ord_one] at e
      omega
    apply ball_small p h2 hc hn (inv_ne_zero hb) (by rw [hi]; exact ho.neg) _ hf.2
    rw [p.adicValuation_eq_exp_neg_ord (inv_ne_zero hb),← WithZero.exp_zero,
      WithZero.exp_lt_exp,hi]
    obtain ⟨m,hm⟩ := ho
    omega
#print axioms pair_small

open MvPolynomial
variable {V : Type}

def testPoly (r : K) (c d b : MvPolynomial V K) (w : Fin 5 → MvPolynomial V K) :=
  pairEq r (d*w 0^2-c*w 1^2-b*(w 2^2-c*w 3^2))
    ((w 0*w 4-1)*(w 1*w 4-1)*(w 2*w 4-1)*(w 3*w 4-1))

def Witness {R : Type} [CommRing R] (c d b : R) (w : Fin 5 → R) : Prop :=
  d*w 0^2 = c*w 1^2+b*(w 2^2-c*w 3^2) ∧
  (w 0*w 4=1 ∨ w 1*w 4=1 ∨ w 2*w 4=1 ∨ w 3*w 4=1)

theorem test_eval {r : K} (hr : ¬IsSquare r) (z : V → K)
    (c d b : MvPolynomial V K) (w : Fin 5 → MvPolynomial V K) :
    aeval z (testPoly r c d b w) = 0 ↔
      Witness (aeval z c) (aeval z d) (aeval z b) (fun i => aeval z (w i)) := by
  simp only [testPoly,pair_zero hr,Witness,map_sub,map_mul,map_pow,map_one,
    mul_eq_zero,zero_add,or_assoc,sub_eq_iff_eq_add]
  rw [add_comm (aeval z b * _)]

theorem four_witness (d c b : K) : Four d c b ↔ ∃ w, Witness c d b w := by
  constructor
  · rintro ⟨t,y,u,v,h,e⟩
    rcases h with ht|hy|hu|hv
    · exact ⟨![t,y,u,v,t⁻¹],e,Or.inl (mul_inv_cancel₀ ht)⟩
    · exact ⟨![t,y,u,v,y⁻¹],e,Or.inr (Or.inl (mul_inv_cancel₀ hy))⟩
    · exact ⟨![t,y,u,v,u⁻¹],e,Or.inr (Or.inr (Or.inl (mul_inv_cancel₀ hu)))⟩
    · exact ⟨![t,y,u,v,v⁻¹],e,Or.inr (Or.inr (Or.inr (mul_inv_cancel₀ hv)))⟩
  · rintro ⟨w,e,h⟩
    exact ⟨w 0,w 1,w 2,w 3,h.imp left_ne_zero_of_mul_eq_one
      (Or.imp left_ne_zero_of_mul_eq_one (Or.imp left_ne_zero_of_mul_eq_one
        left_ne_zero_of_mul_eq_one)),e⟩

def Cert (c m r d x : K) : Prop :=
  ∃ b t : K, b ≠ 0 ∧ Four (m+(b*r-1)^2) c m ∧ BallPair c b (d*(c*x*t^2-1))

theorem cert_dioph {c : K} (hc : ¬IsSquare c) (m r d : K) :
    diophantine (fun a : Fin 1 → K => Cert c m r d (a 0)) := by
  let V := Fin 1 ⊕ Fin 18
  let w (i : Fin 18) : MvPolynomial V K := X (.inr i)
  let a : MvPolynomial V K := X (.inl 0)
  let z := C d*(C c*a*w 2^2-1)
  let P := pairEq c (w 0*w 1-1)
    (pairEq c (testPoly c (C c) (C m+(w 0*C r-1)^2) (C m) ![w 3,w 4,w 5,w 6,w 7])
      (pairEq c (testPoly c (C c) (w 0+z^2) (w 0) ![w 8,w 9,w 10,w 11,w 12])
        (testPoly c (C c) (w 1+z^2) (w 1) ![w 13,w 14,w 15,w 16,w 17])))
  refine ⟨18,P,fun x => ?_⟩
  let Z (t : K) := d*(c*x 0*t^2-1)
  have he (y : Fin 18 → K) : eval (Sum.elim x y) P = 0 ↔
      y 0*y 1 = 1 ∧ Witness c (m+(y 0*r-1)^2) m ![y 3,y 4,y 5,y 6,y 7] ∧
      Witness c (y 0+(Z (y 2))^2) (y 0) ![y 8,y 9,y 10,y 11,y 12] ∧
      Witness c (y 1+(Z (y 2))^2) (y 1) ![y 13,y 14,y 15,y 16,y 17] := by
    change aeval (Sum.elim x y) P = 0 ↔ _
    simp only [P,pair_zero hc,test_eval hc]
    simp [Witness,w,a,z,Z,sub_eq_zero]
  simp_rw [he]
  unfold Cert BallPair
  simp_rw [four_witness]
  constructor
  · rintro ⟨b,t,hb,⟨u,hu⟩,⟨v,hv⟩,⟨q,hq⟩⟩
    refine ⟨![b,b⁻¹,t,u 0,u 1,u 2,u 3,u 4,v 0,v 1,v 2,v 3,v 4,q 0,q 1,q 2,q 3,q 4],
      mul_inv_cancel₀ hb,?_,?_,?_⟩
    · exact hu
    · exact hv
    · exact hq
  · rintro ⟨y,hb,hu,hv,hq⟩
    refine ⟨y 0,y 2,left_ne_zero_of_mul_eq_one hb,⟨_,hu⟩,⟨_,hv⟩,?_⟩
    rw [inv_eq_of_mul_eq_one_right hb]
    exact ⟨_,hq⟩
#print axioms cert_dioph

end Acta.FF
