import ActaThree
open EM18 EM18.Park NumberField IsDedekindDomain ClassFieldTheory
namespace Acta
variable {K : Type*} [Field K]
/-- Lemma 2.1 in fiber form. The target has at most two elements.
Choosing representatives allows trivial characters as well. -/
theorem disjoint_character_fibers_iff {G H : Type*} [Monoid G] [Group H]
    (two : ∀ a b c : H, a ≠ b → a ≠ c → b = c)
    (f g : G →* H) (x y : G) :
    (¬ ∃ z, f z = f x ∧ g z = g y) ↔ f = g ∧ f x ≠ g y := by
  constructor
  · intro hn
    have hf : f y ≠ f x := fun e => hn ⟨y, e, rfl⟩
    have hg : g x ≠ g y := fun e => hn ⟨x, rfl, e⟩
    have he : f = g := by
      ext z
      by_cases h : f z = 1
      · by_contra hne
        have hgz : g z ≠ 1 := fun e => hne (h.trans e.symm)
        have e : g x * g z ≠ g x := fun eq =>
          hgz (mul_left_cancel (eq.trans (mul_one _).symm))
        exact hn ⟨x * z, by rw [map_mul, h, mul_one],
          by rw [map_mul]; exact two _ _ _ (Ne.symm e) hg⟩
      · have k : g z ≠ 1 := by
          intro hgz
          have e : f y * f z ≠ f y := fun eq =>
            h (mul_left_cancel (eq.trans (mul_one _).symm))
          exact hn ⟨y * z, by rw [map_mul]; exact two _ _ _ (Ne.symm e) hf,
            by rw [map_mul, hgz, mul_one]⟩
        exact two 1 _ _ (Ne.symm h) (Ne.symm k)
    exact ⟨he, by rw [he]; exact hg⟩
  · rintro ⟨rfl, h⟩ ⟨z, hx, hy⟩
    exact h (hx.symm.trans hy)

/-- Lemma 2.2. The two binary forms have no common nonzero value.
If both partial values vanish, either nontrivial block is universal. -/
theorem quaternary_anisotropic_iff_no_common_value
    (a : Fin 4 → K) (ha : ∀ i, a i ≠ 0) (h2 : (2 : K) ≠ 0) :
    anisotropic a ↔ ¬ ∃ t : K, t ≠ 0 ∧
      (∃ x y : K, a 0 * x^2 + a 1 * y^2 = t) ∧
      (∃ z w : K, (-a 2) * z^2 + (-a 3) * w^2 = t) := by
  constructor
  · rintro h ⟨t, ht, ⟨x, y, hxy⟩, ⟨z, w, hzw⟩⟩
    have hv : (![x,y,z,w] : Fin 4 → K) = 0 := by
      apply h
      simp [diagonalQuadratic, Fin.sum_univ_succ]
      linear_combination hxy - hzw
    have hx : x = 0 := congrFun hv 0
    have hy : y = 0 := congrFun hv 1
    exact ht (by simpa [hx, hy] using hxy.symm)
  · intro hn v hv
    simp [diagonalQuadratic, Fin.sum_univ_succ] at hv
    have eq : a 0 * (v 0)^2 + a 1 * (v 1)^2 =
        (-a 2) * (v 2)^2 + (-a 3) * (v 3)^2 := by
      linear_combination hv
    have hl : a 0 * (v 0)^2 + a 1 * (v 1)^2 = 0 := by
      by_contra h
      exact hn ⟨_, h, ⟨v 0, v 1, rfl⟩, ⟨v 2, v 3, eq.symm⟩⟩
    have hr := eq.symm.trans hl
    have hc := neg_ne_zero.mpr (ha 2)
    have hd := neg_ne_zero.mpr (ha 3)
    by_cases h : v 0 ≠ 0 ∨ v 1 ≠ 0
    · obtain ⟨u, hu⟩ := (binary_isotropic_iff_square _ _ (ha 0) (ha 1)).mp
        ⟨v 0, v 1, h, hl⟩
      exact (hn ⟨_, hc, binary_represents_of_square _ _ _ u (ha 0) (ha 1) h2 hu,
        ⟨1, 0, by simp⟩⟩).elim
    by_cases k : v 2 ≠ 0 ∨ v 3 ≠ 0
    · obtain ⟨u, hu⟩ := (binary_isotropic_iff_square _ _ hc hd).mp
        ⟨v 2, v 3, k, hr⟩
      exact (hn ⟨_, ha 0, ⟨1, 0, by simp⟩,
        binary_represents_of_square _ _ _ u hc hd h2 hu⟩).elim
    push Not at h k
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
    · exact k.1
    · exact k.2

#print axioms Acta.disjoint_character_fibers_iff
#print axioms Acta.quaternary_anisotropic_iff_no_common_value

/-- A binary value is a scaled norm. This holds even for split discriminant. -/
theorem binary_value_iff_scaled_norm (a b t : K) (ha : a ≠ 0) :
    (∃ x y : K, a * x^2 + b * y^2 = t) ↔
      ∃ x y : K, x^2 - (-a * b) * y^2 = t / a := by
  have scale (x y : K) :
      a * x^2 + b * (a * y)^2 = (x^2 - (-a * b) * y^2) * a := by ring
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x, y / a, (eq_div_iff ha).mpr ?_⟩
    rw [← scale, mul_div_cancel₀ _ ha]
    exact h
  · rintro ⟨x, y, h⟩
    exact ⟨x, a * y, (scale x y).trans ((eq_div_iff ha).mp h)⟩

/-- A character whose kernel is the group of nonzero norm values. -/
def detectsNorm {H : Type*} [Group H] (d : K) (f : Kˣ →* H) : Prop :=
  ∀ t : Kˣ, (∃ x y : K, x^2 - d * y^2 = (t : K)) ↔ f t = 1

theorem binary_value_iff_character {H : Type*} [Group H]
    (a b : K) (ha : a ≠ 0) (t : Kˣ) (f : Kˣ →* H)
    (hf : detectsNorm (-a * b) f) :
    (∃ x y : K, a * x^2 + b * y^2 = (t : K)) ↔ f t = f (Units.mk0 a ha) := by
  rw [binary_value_iff_scaled_norm a b _ ha]
  have h := hf (t / Units.mk0 a ha)
  rw [map_div, div_eq_one] at h
  simpa only [Units.val_div_eq_div_val, Units.val_mk0] using h

/-- Character step of the local criterion. Existence of norm characters
is a separate arithmetic input, explicit in the two kernel hypotheses. -/
theorem quaternary_iff_norm_characters {H : Type*} [Group H]
    (two : ∀ a b c : H, a ≠ b → a ≠ c → b = c)
    (a : Fin 4 → K) (ha : ∀ i, a i ≠ 0) (h2 : (2 : K) ≠ 0)
    (f g : Kˣ →* H)
    (hf : detectsNorm (-(a 0) * a 1) f)
    (hg : detectsNorm (-(a 2) * a 3) g) :
    anisotropic a ↔ f = g ∧
      f (Units.mk0 (a 0) (ha 0)) ≠ g (Units.mk0 (-a 2) (neg_ne_zero.mpr (ha 2))) := by
  have l := fun t => binary_value_iff_character (a 0) (a 1) (ha 0) t f hf
  have hg' : detectsNorm (-(-a 2) * (-a 3)) g := by
    rw [neg_neg, mul_neg, ← neg_mul]
    exact hg
  have r := fun t => binary_value_iff_character (-a 2) (-a 3)
    (neg_ne_zero.mpr (ha 2)) t g hg'
  rw [quaternary_anisotropic_iff_no_common_value a ha h2,
    ← disjoint_character_fibers_iff two f g]
  apply not_congr
  constructor
  · rintro ⟨t, ht, hl, hr⟩
    exact ⟨Units.mk0 t ht, (l (Units.mk0 t ht)).mp hl, (r (Units.mk0 t ht)).mp hr⟩
  · rintro ⟨t, hl, hr⟩
    exact ⟨t, t.ne_zero, (l t).mpr hl, (r t).mpr hr⟩

#print axioms Acta.quaternary_iff_norm_characters

/-- Nonzero values of the quadratic norm, including the split case. -/
def normValues (d : K) : Subgroup Kˣ where
  carrier := {t | ∃ x y : K, x^2 - d * y^2 = (t : K)}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, y, hx⟩ ⟨z, w, hz⟩
    refine ⟨x*z + d*y*w, x*w + y*z, ?_⟩
    rw [Units.val_mul, ← hx, ← hz]
    ring
  inv_mem' := by
    rintro a ⟨x, y, hx⟩
    refine ⟨x / (a : K), y / (a : K), ?_⟩
    rw [Units.val_inv_eq_inv_val]
    have ha := a.ne_zero
    rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, hx, pow_two]
    field_simp

theorem norm_swap (d t : Kˣ) (h2 : (2 : K) ≠ 0)
    (h : t ∈ normValues (d : K)) : d ∈ normValues (t : K) := by
  obtain ⟨x, y, hxy⟩ := h
  by_cases hy : y = 0
  · have hs : x^2 = (t : K) := by simpa [hy] using hxy
    obtain ⟨u, v, huv⟩ := binary_represents_of_square 1 (-(t : K)) (d : K) x
      one_ne_zero (neg_ne_zero.mpr t.ne_zero) h2 (by simpa using hs)
    exact ⟨u, v, by simpa [sub_eq_add_neg] using huv⟩
  · refine ⟨x / y, 1 / y, ?_⟩
    rw [div_pow, div_pow, one_pow, ← mul_div_assoc, mul_one, ← sub_div]
    apply (div_eq_iff (pow_ne_zero 2 hy)).mpr
    linear_combination hxy

/-- Only the norm-character property and separation of nonsquares are
arithmetic inputs. Symmetry and multiplicativity in the first slot follow. -/
structure NormPairing (K H : Type*) [Field K] [Group H] where
  two : ∀ a b c : H, a ≠ b → a ≠ c → b = c
  symbol : Kˣ → Kˣ →* H
  kernel : ∀ d : Kˣ, detectsNorm (d : K) (symbol d)
  separates : ∀ d : Kˣ, (∀ t, symbol d t = 1) → ∃ x : K, x^2 = (d : K)

namespace NormPairing

variable {H : Type*} [Group H] (B : NormPairing K H)

theorem symm_apply (h2 : (2 : K) ≠ 0) (d t : Kˣ) :
    B.symbol d t = B.symbol t d := by
  have e : B.symbol d t = 1 ↔ B.symbol t d = 1 := by
    rw [← B.kernel d t, ← B.kernel t d]
    exact ⟨norm_swap d t h2, norm_swap t d h2⟩
  by_cases h : B.symbol d t = 1
  · exact h.trans (e.mp h).symm
  · exact B.two 1 _ _ (Ne.symm h) (Ne.symm (mt e.mpr h))

theorem mul_left (h2 : (2 : K) ≠ 0) (d e t : Kˣ) :
    B.symbol (d * e) t = B.symbol d t * B.symbol e t := by
  rw [B.symm_apply h2 (d * e) t, map_mul, B.symm_apply h2 t d, B.symm_apply h2 t e]

theorem eq_iff_square (h2 : (2 : K) ≠ 0) (d e : Kˣ) :
    B.symbol d = B.symbol e ↔ ∃ x : K, x^2 = (d : K) * (e : K) := by
  have self (t : Kˣ) : B.symbol e t * B.symbol e t = 1 := by
    rw [B.symm_apply h2 e t, ← map_mul, ← B.kernel t (e * e)]
    exact ⟨(e : K), 0, by simp [pow_two]⟩
  constructor
  · intro h
    apply B.separates (d * e)
    intro t
    rw [B.mul_left h2, h, self]
  · rintro ⟨x, hx⟩
    ext t
    suffices he : B.symbol d t * B.symbol e t = B.symbol e t * B.symbol e t from
      mul_right_cancel he
    rw [self, ← B.mul_left h2, B.symm_apply h2, ← B.kernel]
    exact ⟨x, 0, by simpa using hx⟩

theorem block (h2 : (2 : K) ≠ 0) (a b : Kˣ) :
    B.symbol ((-a) * b) a = B.symbol a b := by
  have h : B.symbol a (-a) = 1 := by
    apply (B.kernel a (-a)).mp
    exact ⟨0, 1, by simp⟩
  rw [B.symm_apply h2, map_mul, h, one_mul]

/-- Theorem 2.3(3) for fields equipped with a separating norm pairing.
Different values in the two-element target express opposite signs. -/
theorem quaternary (h2 : (2 : K) ≠ 0) (a : Fin 4 → Kˣ) :
    anisotropic (fun i => (a i : K)) ↔
      (∃ x : K, x^2 = (a 0 : K) * (a 1 : K) * (a 2 : K) * (a 3 : K)) ∧
      B.symbol (a 0) (a 1) ≠ B.symbol (-a 2) (-a 3) := by
  have hr : -(-a 2) * (-a 3) = -a 2 * a 3 := by
    apply Units.ext
    simp
  have hb := B.block h2 (-a 2) (-a 3)
  rw [hr] at hb
  have hf : detectsNorm (-(a 0 : K) * (a 1 : K)) (B.symbol (-a 0 * a 1)) := by
    simpa using B.kernel (-a 0 * a 1)
  have hg : detectsNorm (-(a 2 : K) * (a 3 : K)) (B.symbol (-a 2 * a 3)) := by
    simpa using B.kernel (-a 2 * a 3)
  rw [quaternary_iff_norm_characters B.two _ (fun i => (a i).ne_zero) h2 _ _ hf hg]
  have h0 : Units.mk0 (a 0 : K) (a 0).ne_zero = a 0 := Units.ext rfl
  have h2' : Units.mk0 (-(a 2 : K)) (neg_ne_zero.mpr (a 2).ne_zero) = -a 2 := Units.ext rfl
  rw [h0, h2', B.eq_iff_square h2, B.block h2, hb]
  simp [mul_assoc]

end NormPairing

#print axioms Acta.normValues
#print axioms Acta.NormPairing.quaternary

section
variable {F : Type} [Field F]

theorem local_pairing (B : HilbertPairing F 2) (h : B.IsLocalHilbertPairing) :
    Nonempty (NormPairing F (rootsOfUnity 2 F)) := by
  let q := powerClass F 2
  refine ⟨⟨?_,fun d => (B (q d)).comp q,?_,?_⟩⟩
  · intro a b c hab hac
    have e (x : rootsOfUnity 2 F) : (x.val : F)^2 = 1 :=
      congrArg Units.val (show x.val^2 = 1 from x.property)
    have f (x : rootsOfUnity 2 F) (hx : a ≠ x) : (a.val : F) = -(x.val : F) :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp ((e a).trans (e x).symm)).resolve_left
        (fun he => hx (Subtype.ext (Units.ext he)))
    exact Subtype.ext (Units.ext (neg_injective ((f b hab).symm.trans (f c hac))))
  · intro d t
    change _ ↔ B (q d) (q t) = 1
    refine Iff.trans ?_ ((h.2.2.2 d t).trans (kummer_two_iff _ _)).symm
    simp only [BinaryNorm,eq_comm]
  · intro d hd
    have he : q d = 1 := by
      apply h.2.2.1.1
      intro u
      obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (powMonoidHom 2 : Fˣ →* Fˣ).range u
      exact hd t
    change QuotientGroup.mk d = (1 : Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range) at he
    obtain ⟨x,hx⟩ := (QuotientGroup.eq_one_iff _).mp he
    exact ⟨x,congrArg Units.val (show x^2 = d from hx)⟩

theorem four_aniso (D a b : F) :
    anisotropic ![D,-a,-b,a*b] ↔ ¬ Four D a b := by
  constructor
  · rintro h ⟨t,y,u,v,hn,he⟩
    have hv : (![t,y,u,v] : Fin 4 → F) = 0 := by
      apply h
      simp [diagonalQuadratic,Fin.sum_univ_succ]
      linear_combination he
    exact hn.elim (fun h => h (congrFun hv 0)) (fun h => h.elim
      (fun h => h (congrFun hv 1)) (fun h => h.elim
      (fun h => h (congrFun hv 2)) (fun h => h (congrFun hv 3))))
  · intro h x hx
    by_contra hn
    apply h
    refine ⟨x 0,x 1,x 2,x 3,?_,?_⟩
    · by_contra! e
      apply hn
      funext i
      fin_cases i
      · exact e.1
      · exact e.2.1
      · exact e.2.2.1
      · exact e.2.2.2
    · simp [diagonalQuadratic,Fin.sum_univ_succ] at hx
      linear_combination hx

theorem finite_four [NumberField F] (p : Place F) (D a b : Fˣ) :
    ¬ Four (emb p D) (emb p a) (emb p b) ↔ IsSquare (emb p D) ∧ ¬LocalNorm p a b := by
  let : CharZero (p.adicCompletion F) := charZero_of_injective_algebraMap (emb p).injective
  constructor
  · intro hn
    refine ⟨?_,fun h => hn (four_of_norm ((map_ne_zero _).mpr b.ne_zero) h)⟩
    obtain ⟨B,hB,_⟩ := exists_globalHilbertPairingFamily_productFormula F 2 (mu_two F)
    obtain ⟨P⟩ := local_pairing (B p) (hB p)
    let i := Units.map (emb p).toMonoidHom
    let x := ![i D,-i a,-i b,i a*i b]
    have h : anisotropic (fun j => (x j : p.adicCompletion F)) := by
      rw [show (fun j => (x j : p.adicCompletion F)) =
        ![emb p D,-emb p a,-emb p b,emb p a*emb p b] by
          funext j; fin_cases j <;> simp [x,i,emb]]
      exact (four_aniso _ _ _).mpr hn
    obtain ⟨⟨t,ht⟩,_⟩ := (P.quaternary (by norm_num) x).mp h
    change t^2 = emb p D * -(emb p a) * -(emb p b) * (emb p a * emb p b) at ht
    rw [isSquare_iff_exists_sq]
    refine ⟨t/(emb p a*emb p b),?_⟩
    rw [div_pow,ht]
    have ha := (map_ne_zero (emb p)).mpr a.ne_zero
    have hb := (map_ne_zero (emb p)).mpr b.ne_zero
    field_simp

  · exact fun ⟨hs,hn⟩ h => hn (norm_of_four ((map_ne_zero _).mpr D.ne_zero)
      ((map_ne_zero _).mpr a.ne_zero) hs h)
end

section
variable {F : Type} [Field F] [NumberField F]

def badReal (D a b : Fˣ) := ∃ σ : F →+* ℝ, 0 < σ D ∧ σ a < 0 ∧ σ b < 0

theorem four_bad (D a b : Fˣ) :
    ¬ Four (D : F) a b ↔ badReal D a b ∨
      ∃ p : Place F, IsSquare (emb p D) ∧ ¬LocalNorm p a b := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    apply four_lg D.ne_zero a.ne_zero b.ne_zero
    · intro σ
      have ha := (map_ne_zero σ).mpr a.ne_zero
      have hb := (map_ne_zero σ).mpr b.ne_zero
      by_cases h1 : 0 ≤ σ a
      · exact four_of_norm hb (binary_square ha (Real.isSquare_iff.mpr h1))
      by_cases h2 : 0 ≤ σ b
      · exact four_of_norm hb ⟨Real.sqrt (σ b),0,by rw [Real.sq_sqrt h2]; ring⟩
      have hd : σ D ≤ 0 := le_of_not_gt (fun e => h.1 ⟨σ,e,lt_of_not_ge h1,lt_of_not_ge h2⟩)
      have hh := div_nonneg_of_nonpos hd (lt_of_not_ge h1).le
      refine ⟨1,Real.sqrt (σ D / σ a),0,0,Or.inl one_ne_zero,?_⟩
      rw [Real.sq_sqrt hh,mul_div_cancel₀ _ ha]
      ring
    · intro σ
      exact four_of_norm ((map_ne_zero _).mpr b.ne_zero)
        (binary_square ((map_ne_zero _).mpr a.ne_zero) (Complex.isSquare _))
    · intro p
      by_contra he
      obtain ⟨hs,hp⟩ := (finite_four p D a b).mp he
      exact hp (h.2 p hs)
  · rintro (⟨σ,hd,ha,hb⟩|⟨p,hp⟩) he
    · obtain ⟨x,y,h⟩ := norm_of_four hd.ne' ha.ne (Real.isSquare_iff.mpr hd.le) (four_map σ he)
      exact hb.not_ge (h.symm ▸ sub_nonneg.mpr
        ((mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg y)).trans (sq_nonneg x)))
    · exact (finite_four p D a b).mpr hp (four_map (emb p) he)
end

#print axioms four_bad

end Acta
