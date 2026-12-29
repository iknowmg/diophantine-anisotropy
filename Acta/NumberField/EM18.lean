import PrimeWitness
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Conditional number-field reduction for EM18, §4.1.
The local data, Park's parameter coding and Kummer input are explicit arguments.
No claim that these arguments have been constructed for every number field. -/
namespace EM18
open NumberField Chebotarev
variable {K : Type} [Field K]

/-- Local coordinates on nonzero elements. The angular component is the residue
after removal of the uniformizer power. Only its restriction to units is used
to define congruence modulo the maximal ideal. -/
structure LocalData (K : Type) [Field K] where
  F : Type
  [fieldF : Field F]
  [finiteF : Fintype F]
  v : Kˣ →* Multiplicative ℤ
  ac : Kˣ →* Fˣ
  lift : ∀ u : Fˣ, ∃ t : Kˣ, v t = 1 ∧ ac t = u

attribute [instance] LocalData.fieldF LocalData.finiteF

def OneMod (d : LocalData K) (z : Kˣ) : Prop := d.v z = 1 ∧ d.ac z = 1

def ResidueNS (d : LocalData K) (x : Kˣ) : Prop :=
  d.v x = 1 ∧ ¬ IsSquare (d.ac x : d.F)

theorem ratio_square {F : Type} [Field F] [Fintype F] (u w : Fˣ)
    (hu : ¬ IsSquare (u : F)) (hw : ¬ IsSquare (w : F)) :
    ∃ t : Fˣ, u = w * t ^ 2 := by
  classical
  have h : IsSquare ((u : F) * w) := by
    apply (quadraticChar_one_iff_isSquare (mul_ne_zero u.ne_zero w.ne_zero)).mp
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hu,
      quadraticChar_neg_one_iff_not_isSquare.mpr hw]
    norm_num
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    intro he
    exact mul_ne_zero u.ne_zero w.ne_zero (by rw [hr, he, zero_mul])
  refine ⟨Units.mk0 r hr0 / w, ?_⟩
  have h' : u * w = Units.mk0 r hr0 ^ 2 := by
    apply Units.ext
    simpa [pow_two] using hr
  rw [div_pow, ← h']
  rw [← mul_div_assoc, mul_comm w (u * w), mul_assoc, ← pow_two, mul_div_cancel_right]

theorem local_forward (d : LocalData K) {x a : Kˣ}
    (hx : ResidueNS d x) (ha : ResidueNS d a) :
    ∃ s : Kˣ, OneMod d (x / (a * s ^ 2)) := by
  obtain ⟨t, ht⟩ := ratio_square (d.ac x) (d.ac a) hx.2 ha.2
  obtain ⟨s, hs, hs'⟩ := d.lift t
  exact ⟨s, by simp [OneMod, map_div, hx.1, ha.1, hs, hs', ht]⟩

theorem local_reverse (d : LocalData K) {x a s : Kˣ}
    (ha : ResidueNS d a) (hz : OneMod d (x / (a * s ^ 2))) :
    ¬ IsSquare x := by
  rintro ⟨y, rfl⟩
  have h := hz.2
  rw [map_div, map_mul, map_mul, map_pow, div_eq_one] at h
  apply ha.2
  have he : d.ac a = (d.ac y / d.ac s) * (d.ac y / d.ac s) := by
    rw [div_mul_div_comm, ← pow_two (d.ac s), h, mul_div_cancel_right]
  exact ⟨↑(d.ac y / d.ac s), by rw [he, Units.val_mul]⟩

variable [NumberField K]

/-- Product of a square class and the principal units at all selected places. -/
def Certificate (D : Ideal (𝓞 K) → LocalData K) (a x : Kˣ)
    (Phi : Set Kˣ) (P : Kˣ → Set (Ideal (𝓞 K))) : Prop :=
  ∃ p ∈ Phi, ∃ s : Kˣ, ∀ q ∈ P p, OneMod (D q) (x / (a * s ^ 2))

def Negative (x : Kˣ) := ∃ σ : K →+* ℝ, σ x < 0

def OddAt (D : Ideal (𝓞 K) → LocalData K) (bad : Finset (Ideal (𝓞 K))) (x : Kˣ) :=
  ∃ q ∈ bad, Odd (Multiplicative.toAdd ((D q).v x))

/-- Kummer input: an automorphism acting by the desired signs, and the
compatibility of Frobenius with reduction away from a finite exceptional set.
No prime-existence assumption is included. -/
def SignData (D : Ideal (𝓞 K) → LocalData K) (target : Set (Ideal (𝓞 K)))
    (x : Kˣ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
    (_ : IsGalois K L) (_ : IsMulCommutative Gal(L/K))
    (σ : Gal(L/K)) (avoid : Finset (Ideal (𝓞 K))),
    ∀ q ∉ avoid, q.IsPrime → UnramifiedIn K L q →
      frobeniusClass K L q = ConjClasses.mk σ → q ∈ target ∧ ResidueNS (D q) x

theorem lemma42_conditional
    (D : Ideal (𝓞 K) → LocalData K) (a : Kˣ)
    (bad : Finset (Ideal (𝓞 K))) (target : Set (Ideal (𝓞 K)))
    (Phi : Set Kˣ) (P : Kˣ → Set (Ideal (𝓞 K)))
    (fixedSign : ∀ q ∈ target, ResidueNS (D q) a)
    (supported : ∀ p ∈ Phi, (P p).Nonempty ∧ P p ⊆ target)
    (encode : ∀ q ∈ target, ∃ p ∈ Phi, P p = {q})
    (kummer : ∀ x : Kˣ, ¬ IsSquare x → ¬ Negative x → ¬ OddAt D bad x →
      SignData D target x) (x : Kˣ) :
    ¬ IsSquare x ↔ Negative x ∨ OddAt D bad x ∨ Certificate D a x Phi P := by
  constructor
  · intro hx
    by_cases hn : Negative x
    · exact Or.inl hn
    by_cases ho : OddAt D bad x
    · exact Or.inr (Or.inl ho)
    obtain ⟨L, f, nf, alg, gal, ab, σ, avoid, compat⟩ := kummer x hx hn ho
    obtain ⟨q, hq, hp, hu, hf⟩ := prime_outside_with_frobenius K L σ avoid
    obtain ⟨ht, hr⟩ := compat q hq hp hu hf
    obtain ⟨p, hphi, hsingle⟩ := encode q ht
    obtain ⟨s, hs⟩ := local_forward (D q) hr (fixedSign q ht)
    refine Or.inr (Or.inr ⟨p, hphi, s, ?_⟩)
    simpa [hsingle] using hs
  · rintro (⟨σ, hn⟩ | ⟨q, _, ho⟩ | ⟨p, hp, s, hs⟩)
    · rintro ⟨y, rfl⟩
      rw [Units.val_mul, map_mul] at hn
      exact (mul_self_nonneg _).not_gt hn
    · rintro ⟨y, rfl⟩
      rw [map_mul, toAdd_mul] at ho
      obtain ⟨k, hk⟩ := ho
      omega
    · obtain ⟨⟨q, hq⟩, hsub⟩ := supported p hp
      exact local_reverse (D q) (fixedSign q (hsub hq)) (hs q hq)

/-- The intersection of the local maximal ideals, in angular coordinates.
This definition does not require the semilocal Jacobson radical theorem. -/
def InIntersection (D : Ideal (𝓞 K) → LocalData K)
    (T : Set (Ideal (𝓞 K))) (j : K) : Prop :=
  ∀ q ∈ T, ∃ z : Kˣ, (z : K) = 1 + j ∧ OneMod (D q) z

omit [NumberField K] in
theorem certificate_iff_product (D : Ideal (𝓞 K) → LocalData K) (a x : Kˣ)
    (Phi : Set Kˣ) (P : Kˣ → Set (Ideal (𝓞 K))) :
    Certificate D a x Phi P ↔
      ∃ p ∈ Phi, ∃ s : Kˣ, ∃ j : K, InIntersection D (P p) j ∧
        (x : K) = (a : K) * (s : K) ^ 2 * (1 + j) := by
  constructor
  · rintro ⟨p, hp, s, h⟩
    let z := x / (a * s ^ 2)
    refine ⟨p, hp, s, (z : K) - 1, fun q hq => ⟨z, by ring, h q hq⟩, ?_⟩
    rw [add_sub_cancel, show (z : K) = (x : K) / ((a : K) * (s : K)^2) by
      simp [z]]
    exact (mul_div_cancel₀ _ (mul_ne_zero a.ne_zero (pow_ne_zero 2 s.ne_zero))).symm
  · rintro ⟨p, hp, s, j, hj, he⟩
    refine ⟨p, hp, s, fun q hq => ?_⟩
    obtain ⟨z, hz, h⟩ := hj q hq
    have heq : x / (a * s ^ 2) = z := by
      apply div_eq_iff_eq_mul.mpr
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, he, hz, mul_comm (1 + j)]
    rwa [heq]

theorem lemma42_product_conditional
    (D : Ideal (𝓞 K) → LocalData K) (a : Kˣ)
    (bad : Finset (Ideal (𝓞 K))) (target : Set (Ideal (𝓞 K)))
    (Phi : Set Kˣ) (P : Kˣ → Set (Ideal (𝓞 K)))
    (fixedSign : ∀ q ∈ target, ResidueNS (D q) a)
    (supported : ∀ p ∈ Phi, (P p).Nonempty ∧ P p ⊆ target)
    (encode : ∀ q ∈ target, ∃ p ∈ Phi, P p = {q})
    (kummer : ∀ x : Kˣ, ¬ IsSquare x → ¬ Negative x → ¬ OddAt D bad x →
      SignData D target x) (x : Kˣ) :
    (¬ ∃ y : K, y ^ 2 = (x : K)) ↔ Negative x ∨ OddAt D bad x ∨
      ∃ p ∈ Phi, ∃ s : Kˣ, ∃ j : K, InIntersection D (P p) j ∧
        (x : K) = (a : K) * (s : K) ^ 2 * (1 + j) := by
  rw [← certificate_iff_product, ← lemma42_conditional D a bad target Phi P
    fixedSign supported encode kummer x]
  apply not_congr
  constructor
  · rintro ⟨y, hy⟩
    have hn : y ≠ 0 := by
      intro h
      exact x.ne_zero (by rw [← hy, h]; simp)
    exact ⟨Units.mk0 y hn, Units.ext (by simpa [pow_two] using hy.symm)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp [pow_two]⟩

#print axioms lemma42_product_conditional
#print axioms certificate_iff_product
#print axioms lemma42_conditional
end EM18
