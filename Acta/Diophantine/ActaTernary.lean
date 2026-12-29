import Tame42
namespace Acta
variable {K : Type*} [Field K]

/-- The ternary case reduces to failure of an affine binary representation.
This is the algebraic step before applying a non-norm theorem. -/
theorem ternary_anisotropic_iff_no_representation
    (a : Fin 3 → K) (ha : a 0 ≠ 0) (hb : a 1 ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    anisotropic a ↔ ¬ ∃ x y : K, a 0 * x^2 + a 1 * y^2 = -a 2 := by
  constructor
  · intro h
    rintro ⟨x,y,hxy⟩
    have hv : (![x,y,1] : Fin 3 → K) = 0 := by
      apply h
      simp [diagonalQuadratic, Fin.sum_univ_succ, ← add_assoc, hxy]
    have hh := congrArg (fun w : Fin 3 → K => w 2) hv
    simp at hh
  · intro hn v hv
    by_contra hne
    have hq : a 0 * (v 0)^2 + a 1 * (v 1)^2 + a 2 * (v 2)^2 = 0 := by
      simpa [diagonalQuadratic, Fin.sum_univ_succ, add_assoc] using hv
    by_cases hz : v 2 = 0
    · have hxy : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hh
        push Not at hh
        apply hne
        funext i
        fin_cases i
        · simpa using hh.1
        · simpa using hh.2
        · simpa using hz
      have hbin : a 0 * (v 0)^2 + a 1 * (v 1)^2 = 0 := by
        simpa [hz] using hq
      obtain ⟨u,hu⟩ := (binary_isotropic_iff_square (a 0) (a 1) ha hb).mp
        ⟨v 0,v 1,hxy,hbin⟩
      exact hn (binary_represents_of_square (a 0) (a 1) (-a 2) u ha hb h2 hu)
    · apply hn
      refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩
      rw [div_pow, div_pow]
      have hq' : a 0 * (v 0)^2 + a 1 * (v 1)^2 = -(a 2 * (v 2)^2) :=
        eq_neg_of_add_eq_zero_left hq
      calc
        _ = (a 0 * (v 0)^2 + a 1 * (v 1)^2) / (v 2)^2 := by ring
        _ = -a 2 := by rw [hq']; field_simp

theorem ternary_diophantine_of_nonnorms
    (h2 : (2 : K) ≠ 0)
    (hn : diophantine (fun b : Fin 2 → K =>
      b 0 ≠ 0 ∧ ¬ ∃ x y : K, x^2 - b 0 * y^2 = b 1)) :
    diophantine (fun a : Fin 3 → K => anisotropicCoefficients a) := by
  classical
  rcases hn with ⟨n, p, hp⟩
  let f : Sum (Fin 2) (Fin n) →
      MvPolynomial (Sum (Fin 3) (Fin n)) K
    | .inl i => -(MvPolynomial.X (.inl 0) * MvPolynomial.X (.inl i.succ))
    | .inr j => MvPolynomial.X (.inr j)
  let q : MvPolynomial (Sum (Fin 3) (Fin n)) K :=
    MvPolynomial.aeval f p
  refine ⟨n, q, ?_⟩
  intro a
  let b : Fin 2 → K := fun i => -(a 0 * a i.succ)
  have heval (z : Fin n → K) :
      MvPolynomial.eval (Sum.elim a z) q =
        MvPolynomial.eval (Sum.elim b z) p := by
    change (MvPolynomial.aeval (Sum.elim a z)) ((MvPolynomial.aeval f) p) =
      (MvPolynomial.aeval (Sum.elim b z)) p
    rw [MvPolynomial.comp_aeval_apply]
    have hvars :
        (fun j : Sum (Fin 2) (Fin n) =>
          (MvPolynomial.aeval (Sum.elim a z)) (f j)) = Sum.elim b z := by
      funext j
      cases j with
      | inl i =>
          simp [f, b]
      | inr i =>
          simp [f]
    rw [hvars]
  have hiff : anisotropicCoefficients a ↔
      (b 0 ≠ 0 ∧ ¬ ∃ x y : K, x^2 - b 0 * y^2 = b 1) := by
    change anisotropicCoefficients a ↔
      (-(a 0 * a 1) ≠ 0 ∧ ¬ ∃ x y : K, x^2 - -(a 0 * a 1) * y^2 = -(a 0 * a 2))
    constructor
    · rintro ⟨ha, han⟩
      refine ⟨neg_ne_zero.mpr (mul_ne_zero (ha 0) (ha 1)), ?_⟩
      rintro ⟨x,y,hxy⟩
      apply (ternary_anisotropic_iff_no_representation a (ha 0) (ha 1) h2).mp han
      refine ⟨x / a 0, y, ?_⟩
      have ha0 := ha 0
      field_simp
      linear_combination hxy
    · rintro ⟨hd, hn'⟩
      have ha : a 0 ≠ 0 := fun h => hd (by rw [h, zero_mul, neg_zero])
      have hb : a 1 ≠ 0 := fun h => hd (by rw [h, mul_zero, neg_zero])
      have hc : a 2 ≠ 0 := by
        intro h
        exact hn' ⟨0, 0, by simp [h]⟩
      constructor
      · intro i
        fin_cases i
        · exact ha
        · exact hb
        · exact hc
      apply (ternary_anisotropic_iff_no_representation a ha hb h2).mpr
      rintro ⟨x,y,hxy⟩
      apply hn'
      refine ⟨a 0 * x, y, ?_⟩
      linear_combination a 0 * hxy
  change anisotropicCoefficients a ↔ ∃ z, MvPolynomial.eval (Sum.elim a z) q = 0
  rw [hiff]
  constructor
  · intro hs
    obtain ⟨z, hz⟩ := (hp b).mp hs
    exact ⟨z, (heval z).trans hz⟩
  · rintro ⟨z, hz⟩
    apply (hp b).mpr
    exact ⟨z, (heval z).symm.trans hz⟩

/-- The uniform non-norm predicate includes the guard on the first coordinate. -/
def nonNormPair (b : Fin 2 → K) : Prop :=
  b 0 ≠ 0 ∧ ¬ ∃ x y : K, x^2 - b 0 * y^2 = b 1

theorem normalized_ternary (h2 : (2 : K) ≠ 0) (b : Fin 2 → K) :
    anisotropicCoefficients ![1, -b 0, -b 1] ↔ nonNormPair b := by
  by_cases h : b 0 = 0
  · exact iff_of_false (fun ha => ha.1 1 (by simp [h])) (fun hb => hb.1 h)
  have e := ternary_anisotropic_iff_no_representation
    ![(1 : K), -b 0, -b 1] one_ne_zero (neg_ne_zero.mpr h) h2
  change anisotropic _ ↔ ¬ ∃ x y : K, 1*x^2 + -b 0*y^2 = - -b 1 at e
  simp only [one_mul, neg_mul, neg_neg, ← sub_eq_add_neg] at e
  constructor
  · exact fun ha => ⟨h, e.mp ha.2⟩
  · intro hn
    have hc : b 1 ≠ 0 := fun he => hn.2 ⟨0, 0, by simp [he]⟩
    refine ⟨?_, e.mpr hn.2⟩
    intro i
    fin_cases i <;> simp [h, hc]

/-- Restriction to (1,-b,-c) recovers the full two-variable non-norm problem. -/
theorem ternary_iff_nonnorms (h2 : (2 : K) ≠ 0) :
    diophantine (fun a : Fin 3 → K => anisotropicCoefficients a) ↔
      diophantine (nonNormPair (K := K)) := by
  refine ⟨?_, ternary_diophantine_of_nonnorms h2⟩
  rintro ⟨n,p,hp⟩
  let f : Sum (Fin 3) (Fin n) → MvPolynomial (Sum (Fin 2) (Fin n)) K :=
    Sum.elim ![1, -MvPolynomial.X (.inl 0), -MvPolynomial.X (.inl 1)]
      (fun i => MvPolynomial.X (.inr i))
  refine ⟨n, MvPolynomial.aeval f p, ?_⟩
  intro b
  dsimp only at hp
  rw [← normalized_ternary h2, hp]
  apply exists_congr
  intro z
  change (MvPolynomial.aeval (Sum.elim ![1, -b 0, -b 1] z)) p = 0 ↔
    (MvPolynomial.aeval (Sum.elim b z)) (MvPolynomial.aeval f p) = 0
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun j => MvPolynomial.aeval (Sum.elim b z) (f j)) =
      Sum.elim ![1, -b 0, -b 1] z := by
    funext j
    cases j with
    | inl i => fin_cases i <;> simp [f]
    | inr i => simp [f]
  rw [he]

open EM18 EM18.Park
theorem nonNormPair_iff_local {F : Type} [Field F] [NumberField F] (b : Fin 2 → F) :
    nonNormPair b ↔ b 0 ≠ 0 ∧
      ((∃ σ : F →+* ℝ, σ (b 0) < 0 ∧ σ (b 1) < 0) ∨
       ∃ p : Place F, ¬ BinaryNorm (emb p (b 0)) (emb p (b 1))) := by
  constructor
  · rintro ⟨hb,hn⟩
    refine ⟨hb, ?_⟩
    by_contra! h
    have hc : b 1 ≠ 0 := fun he => hn ⟨0,0,by simp [he]⟩
    apply hn
    suffices BinaryNorm (b 0) (b 1) from
      this.imp fun _ he => he.imp fun _ eq => eq.symm
    apply binary_lg hb hc
    · intro σ
      by_cases hs : 0 ≤ σ (b 0)
      · exact binary_square ((map_ne_zero σ).mpr hb) (Real.isSquare_iff.mpr hs)
      · exact ⟨Real.sqrt (σ (b 1)), 0, by rw [Real.sq_sqrt (h.1 σ (lt_of_not_ge hs))]; ring⟩
    · intro σ
      exact binary_square ((map_ne_zero σ).mpr hb) (Complex.isSquare _)
    · exact h.2
  · rintro ⟨hb,ho⟩
    refine ⟨hb, ?_⟩
    rintro ⟨x,y,he⟩
    rcases ho with ⟨σ,hs,ht⟩ | ⟨p,hp⟩
    · rw [← he, map_sub, map_pow, map_mul, map_pow] at ht
      exact ht.not_ge (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hs.le
        (sq_nonneg _)).trans (sq_nonneg _)))
    · exact hp ⟨emb p x, emb p y, by rw [← he, map_sub, map_pow, map_mul, map_pow]⟩

#print axioms ternary_iff_nonnorms
#print axioms nonNormPair_iff_local
open MvPolynomial
variable {F : Type} [Field F] [NumberField F]

theorem pair_to_field {U : F → F → Prop} (h : D2 (fun z x => U z x))
    (h0 : ∀ x, ¬ U 0 x) :
    diophantine (fun b : Fin 2 → F => U (b 0) (b 1)) := by
  classical
  obtain ⟨W, hw, f, hf⟩ := h
  obtain ⟨d, hd⟩ := nonsq F
  let := Fintype.ofFinite (Option W)
  let n := Fintype.card (Option W)
  let e : Option W ≃ Fin n := Fintype.equivFin _
  let A : MvPolynomial (Fin 2 ⊕ Fin n) F := X (.inl 0)
  let B : MvPolynomial (Fin 2 ⊕ Fin n) F := X (.inl 1)
  let V : MvPolynomial (Fin 2 ⊕ Fin n) F := X (.inr (e none))
  let p := pairEq d (A * V - 1) (plug f A B (fun w => .inr (e (some w))))
  refine ⟨n, p, fun a => ?_⟩
  change U (a 0) (a 1) ↔ ∃ z : Fin n → F, aeval (Sum.elim a z) p = 0
  simp only [p, pair_zero hd, A, B, V, plug_eval, aeval_X, map_mul, map_one,
    map_sub, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  dsimp only at hf
  constructor
  · intro hu
    have hn : a 0 ≠ 0 := fun h => h0 _ (h ▸ hu)
    obtain ⟨w, hw⟩ := (hf (Units.mk0 _ hn) (a 1)).mp hu
    let v : Option W → F := fun i => Option.elim i (a 0)⁻¹ w
    refine ⟨v ∘ e.symm, ?_, ?_⟩
    · simp [v, hn]
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply, v, Option.elim_some,
        Units.val_mk0] using hw
  · rintro ⟨z, hz, he⟩
    let x := Units.mk0 _ (left_ne_zero_of_mul_eq_one hz)
    exact (hf x (a 1)).mpr ⟨fun i => z (e (some i)), he⟩

/-- A finite norm obstruction outside T. -/
def outsideObstruction (T : Finset (I F)) (a : Fˣ) (x : F) : Prop :=
  ∃ p : Place F, p.asIdeal ∉ T ∧ ¬BinaryNorm (emb p a) (emb p x)

theorem ternary_of_outside {T : Finset (I F)} {u : Fˣ} (hu : GoodOutside T u)
    (ht : ∀ r ∈ T, r.IsPrime ∧ r ≠ ⊥)
    (hout : D2 (outsideObstruction T)) :
    diophantine (fun a : Fin 3 → F => anisotropicCoefficients a) := by
  apply (ternary_iff_nonnorms (by norm_num : (2 : F) ≠ 0)).mpr
  apply pair_to_field (U := fun a x => a ≠ 0 ∧ ¬ ∃ y z : F, y^2 - a*z^2 = x)
    _ (fun _ h => h.1 rfl)
  have he (a : Fˣ) (x : F) : ((a : F) ≠ 0 ∧ ¬ ∃ y z : F, y^2 - (a : F)*z^2 = x) ↔
      (∃ b : Fˣ, ↑b = x ∧ boundedObstruction T a b) ∨ outsideObstruction T a x := by
    change nonNormPair ![(a : F), x] ↔ _
    have hx : nonNormPair ![(a : F), x] → x ≠ 0 :=
      fun h e => h.2 ⟨0,0,by simp [e]⟩
    rw [nonNormPair_iff_local] at hx ⊢
    constructor
    · intro h
      let b := Units.mk0 x (hx h)
      rcases h.2 with hr | ⟨p,hp⟩
      · exact Or.inl ⟨b,rfl,Or.inl hr⟩
      by_cases hm : p.asIdeal ∈ T
      · exact Or.inl ⟨b,rfl,Or.inr ⟨p,hm,hp⟩⟩
      · exact Or.inr ⟨p,hm,hp⟩
    · intro h
      refine ⟨a.ne_zero,?_⟩
      rcases h with ⟨b,rfl,hr | ⟨p,_,hp⟩⟩ | ⟨p,_,hp⟩
      · exact Or.inl hr
      · exact Or.inr ⟨p,hp⟩
      · exact Or.inr ⟨p,hp⟩
  simp_rw [he]
  exact (bounded_dioph hu ht).or hout

#print axioms ternary_of_outside
open NumberField

/-- The oriented residue and parity test at a common place outside T. -/
def tameOutside (T : Finset (I F)) (a : Fˣ) (x : F) : Prop :=
  ∃ b : Fˣ, ↑b = x ∧ ∃ p : Place F, p.asIdeal ∉ T ∧ tameWitness p a b

theorem swap_input {R : Fˣ → F → Prop} (h : D2 R) (t : Bool) :
    D2 (fun a x => ∃ b : Fˣ, (b : F) = x ∧ R ((if t then -a else 1)*b) a) := by
  let g : Fˣ → Fˣ := fun a => if t then -a else 1
  obtain ⟨W,hw,f,hf⟩ := h
  obtain ⟨d,hd⟩ := nonsq F
  let A : MvPolynomial (Bool ⊕ Option W) F := X (.inl true)
  let B : MvPolynomial (Bool ⊕ Option W) F := X (.inl false)
  let G := if t then -A else 1
  refine ⟨Option W,inferInstance,pairEq d (B * X (.inr none) - 1)
    (plug f (G*B) A fun i => .inr (some i)),?_⟩
  intro a x
  have eg : ∀ w : Option W → F, aeval (Sum.elim (fun i : Bool => if i then (a : F) else x) w) G =
      ↑(g a) := by intro w; cases t <;> simp [G,A,g]
  simp only [pair_zero hd,plug_eval,eg,A,B,aeval_X,Sum.elim_inl,Sum.elim_inr,
    ite_true,Bool.false_eq_true,ite_false,map_mul,map_sub,map_one,sub_eq_zero]
  constructor
  · rintro ⟨b,rfl,hb⟩
    obtain ⟨w,he⟩ := (hf _ _).mp hb
    rw [Units.val_mul] at he
    exact ⟨fun i => Option.elim i (↑b)⁻¹ w, mul_inv_cancel₀ b.ne_zero, he⟩
  · rintro ⟨w,hw',he⟩
    let b := Units.mk0 _ (left_ne_zero_of_mul_eq_one hw')
    refine ⟨b,rfl,(hf _ _).mpr ⟨fun i => w (some i),?_⟩⟩
    rw [Units.val_mul]
    exact he

theorem ternary_of_tame {T : Finset (I F)} {u : Fˣ} (hu : GoodOutside T u)
    (ht : ∀ r ∈ T, r.IsPrime ∧ r ≠ ⊥) (h : D2 (tameOutside T)) :
    diophantine (fun a : Fin 3 → F => anisotropicCoefficients a) := by
  apply ternary_of_outside hu ht
  have hh := h.or ((swap_input h false).or (swap_input h true))
  simp only [Bool.false_eq_true,ite_false,ite_true,one_mul] at hh
  suffices outsideObstruction T = (fun a x => tameOutside T a x ∨
      (∃ b : Fˣ, (b : F) = x ∧ tameOutside T b a) ∨
      ∃ b : Fˣ, (b : F) = x ∧ tameOutside T (-a*b) a) by rw [this]; exact hh
  funext a x
  apply propext
  have h2 (p : Place F) (hp : p.asIdeal ∉ T) := (hu _ p.isPrime p.ne_bot hp).2
  constructor
  · rintro ⟨p,hp,hn⟩
    have hx : x ≠ 0 := fun e => hn ⟨0,0,by simp [e]⟩
    let b := Units.mk0 x hx
    rcases (tame_iff p a b (h2 p hp)).mp hn with e|e|e
    · exact Or.inl ⟨b,rfl,p,hp,e⟩
    · exact Or.inr (Or.inl ⟨b,rfl,a,rfl,p,hp,e⟩)
    · exact Or.inr (Or.inr ⟨b,rfl,a,rfl,p,hp,e⟩)
  · rintro (⟨b,rfl,p,hp,e⟩|⟨b,rfl,c,hc,p,hp,e⟩|⟨b,rfl,c,hc,p,hp,e⟩)
    · exact ⟨p,hp,tame_sound p a b e⟩
    · obtain rfl : c = a := Units.ext hc
      exact ⟨p,hp,(tame_iff p c b (h2 p hp)).mpr (Or.inr (Or.inl e))⟩
    · obtain rfl : c = a := Units.ext hc
      exact ⟨p,hp,(tame_iff p c b (h2 p hp)).mpr (Or.inr (Or.inr e))⟩

#print axioms ternary_of_tame
end Acta
