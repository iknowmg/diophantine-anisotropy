import HighLocal
open EM18 EM18.Park NumberField IsDedekindDomain RayClass
noncomputable section
namespace Acta
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem diag_cons (a : Fin (n+1) → K) (u : K) (x : Fin n → K) :
    diagonalQuadratic a (Fin.cons u x) =
    a 0*u^2 + diagonalQuadratic (fun i => a i.succ) x := by
  simp [diagonalQuadratic,Fin.sum_univ_succ]

omit [NumberField K] in
theorem diag_scale (c x : Fin n → K) (t : K) :
    diagonalQuadratic c (fun i => t*x i) = diagonalQuadratic c x*t^2 := by
  unfold diagonalQuadratic
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [NumberField K] in
theorem compress (c : Fin (n+3) → K) (a b : K)
    (h0 : c 0 = -a) (h1 : c 1 = -b) (h2 : c 2 = a*b)
    (h : anisotropic c) (x : Fin n → K)
    (hx : diagonalQuadratic (fun i : Fin n => c i.succ.succ.succ) x ≠ 0) :
    ¬ Four (diagonalQuadratic (fun i : Fin n => c i.succ.succ.succ) x) a b := by
  rintro ⟨t,y,u,v,hn,he⟩
  let w : Fin (n+3) → K := Fin.cons y (Fin.cons u (Fin.cons v (fun i => t*x i)))
  have hw : w = 0 := by
    apply h
    unfold w
    rw [diag_cons,diag_cons,diag_cons,diag_scale,h0]
    change -a*y^2 + (c 1*u^2 + (c 2*v^2 + _)) = 0
    rw [h1,h2]
    linear_combination he
  have hy : y = 0 := congrFun hw 0
  have hu : u = 0 := congrFun hw 1
  have hv : v = 0 := congrFun hw 2
  have ht := hn.resolve_right (by simp [hy,hu,hv])
  have ex : x = 0 := by
    funext i
    have e : t*x i = 0 := by simpa [w] using congrFun hw i.succ.succ.succ
    exact (mul_eq_zero.mp e).resolve_left ht
  exact hx (by simp [ex,diagonalQuadratic])

/-- All coefficients have the same strict sign at some real embedding. -/
def definite (c : Fin n → K) :=
  ∃ σ : K →+* ℝ, (∀ i, 0 < σ (c i)) ∨ (∀ i, σ (c i) < 0)

omit [NumberField K] in
theorem definite_aniso (c : Fin n → K) (h : definite c) : anisotropic c := by
  obtain ⟨σ,hσ⟩ := h
  intro x hx
  have e := congrArg σ hx
  simp only [map_zero,diagonalQuadratic,map_sum,map_mul,map_pow] at e
  funext i
  by_contra hn
  have hp := sq_pos_of_ne_zero ((map_ne_zero σ).mpr (show x i ≠ 0 from hn))
  rcases hσ with h|h
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (h j).le (sq_nonneg (σ (x j))))).mp e i (Finset.mem_univ _)
    exact (mul_pos (h i) hp).ne hi.symm
  · have hi := (Finset.sum_eq_zero_iff_of_nonpos
      (fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j).le (sq_nonneg (σ (x j))))).mp e i (Finset.mem_univ _)
    exact (mul_neg_of_neg_of_pos (h i) hp).ne hi

/-- For nonzero coefficients in dimension at least five, only real definiteness obstructs isotropy. -/
theorem high_criterion (c : Fin (n+5) → K) (hc : ∀ i, c i ≠ 0) :
    anisotropic c ↔ definite c := by
  refine ⟨fun h => ?_,definite_aniso c⟩
  let k := c 2/(c 0*c 1)
  have hk : k ≠ 0 := div_ne_zero (hc 2) (mul_ne_zero (hc 0) (hc 1))
  let C := fun i => k*c i
  have hC (i) : C i ≠ 0 := mul_ne_zero hk (hc i)
  let a := Units.mk0 (-C 0) (neg_ne_zero.mpr (hC 0))
  let b := Units.mk0 (-C 1) (neg_ne_zero.mpr (hC 1))
  have ha : C 0 = -(a : K) := (neg_neg _).symm
  have hb : C 1 = -(b : K) := (neg_neg _).symm
  have hab : C 2 = (a : K)*b := by
    change k*c 2 = -(k*c 0)* -(k*c 1)
    unfold k
    have h0 := hc 0
    have h1 := hc 1
    field_simp
  have H : anisotropic C := by
    intro x hx
    apply h
    have eq : k*diagonalQuadratic c x = diagonalQuadratic C x := by
      simp only [diagonalQuadratic,Finset.mul_sum,C,mul_assoc]
    exact (mul_eq_zero.mp (eq.trans hx)).resolve_left hk
  let d := fun i : Fin (n+2) => C i.succ.succ.succ
  obtain ⟨x,hx,hf,hr⟩ := choose_tail a b d (fun i => hC _)
  let D := Units.mk0 _ hx
  have hn := compress C a b ha hb hab H x hx
  rcases (four_bad D a b).mp hn with ⟨σ,hd,h1,h2⟩|⟨p,hp,he⟩
  · have pos (i : Fin (n+5)) : 0 < σ (C i) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [ha,map_neg]; exact neg_pos.mpr h1
      refine Fin.cases ?_ (fun l => ?_) j
      · change 0 < σ (C 1); rw [hb,map_neg]; exact neg_pos.mpr h2
      refine Fin.cases ?_ (fun m => ?_) l
      · change 0 < σ (C 2); rw [hab,map_mul]; exact mul_pos_of_neg_of_neg h1 h2
      · exact lt_of_le_of_ne (le_of_not_gt (fun hm => hd.not_gt (hr σ ⟨m,hm⟩)))
          ((map_ne_zero σ).mpr (hC _)).symm
    refine ⟨σ,?_⟩
    simp only [C,map_mul] at pos
    rcases lt_or_gt_of_ne ((map_ne_zero σ).mpr hk) with hk'|hk'
    · right
      intro i
      exact lt_of_not_ge (fun e => (pos i).not_ge (mul_nonpos_of_nonpos_of_nonneg hk'.le e))
    · left
      intro i
      exact pos_of_mul_pos_right (pos i) hk'.le
  · exact (hf p he hp).elim

#print axioms high_criterion

end Acta
