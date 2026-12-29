import EM18
import Mathlib.FieldTheory.SplittingField.Construction

namespace EM18
open Polynomial NumberField Chebotarev
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem sign_of_sq {x : K} {u : L} (hu : u^2 = algebraMap K L x) (g : Gal(L/K)) :
    g u = u ∨ g u = -u := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hu, g.commutes]

theorem flip [IsGalois K L] [FiniteDimensional K L] {x : K} {u : L}
    (hu : u^2 = algebraMap K L x) (hx : ¬IsSquare x) :
    ∃ g : Gal(L/K), g u = -u := by
  by_contra! h
  obtain ⟨y, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) u).mpr
    (fun g => (sign_of_sq hu g).resolve_right (h g))
  exact hx ⟨y, (algebraMap K L).injective (by rw [map_mul, ← pow_two, hu])⟩

theorem flip_fix [IsGalois K L] [FiniteDimensional K L] {x b : K} {u v : L}
    (hu : u^2 = algebraMap K L x) (hv : v^2 = algebraMap K L b) (hu0 : u ≠ 0)
    (hx : ¬IsSquare x) (hxb : ¬IsSquare (x*b)) :
    ∃ g : Gal(L/K), g u = -u ∧ g v = v := by
  obtain ⟨g, hg⟩ := flip hu hx
  rcases sign_of_sq hv g with h | h
  · exact ⟨g,hg,h⟩
  obtain ⟨f, hf⟩ := flip (show (u*v)^2 = algebraMap K L (x*b) by
    rw [mul_pow, hu, hv, map_mul]) hxb
  rw [map_mul] at hf
  rcases sign_of_sq hu f with k | k
  · rw [k, ← mul_neg] at hf
    exact ⟨g*f, by simp [k,hg], by simp [mul_left_cancel₀ hu0 hf,h]⟩
  · rw [k, neg_mul, neg_inj] at hf
    exact ⟨f,k,mul_left_cancel₀ hu0 hf⟩

theorem signs [IsGalois K L] [FiniteDimensional K L] {x a b : K} {u w v : L}
    (hu : u^2 = algebraMap K L x) (hw : w^2 = algebraMap K L a)
    (hv : v^2 = algebraMap K L b)
    (hx : ¬IsSquare x) (hxb : ¬IsSquare (x*b))
    (ha : ¬IsSquare a) (hab : ¬IsSquare (a*b)) :
    ∃ g : Gal(L/K), g u = -u ∧ g w = -w ∧ g v = v := by
  have nz : ∀ {y : K} {z : L}, z^2 = algebraMap K L y → ¬IsSquare y → z ≠ 0 := by
    rintro y z hy hn rfl
    exact hn ⟨0, (algebraMap K L).injective (by simp [← hy])⟩
  obtain ⟨g,gu,gv⟩ := flip_fix hu hv (nz hu hx) hx hxb
  obtain ⟨f,fw,fv⟩ := flip_fix hw hv (nz hw ha) ha hab
  rcases sign_of_sq hw g with gw | gw
  · rcases sign_of_sq hu f with fu | fu
    · exact ⟨g*f, by simp [fu,gu], by simp [fw,gw], by simp [fv,gv]⟩
    · exact ⟨f,fu,fw,fv⟩
  · exact ⟨g,gu,gw,gv⟩
end EM18
namespace EM18
open Polynomial NumberField Chebotarev
variable {K L : Type} [Field K] [Field L] [Algebra K L]
noncomputable def tri (x a b : K) := (X^2-C x)*(X^2-C a)*(X^2-C b)
theorem tri_ne (x a b : K) : tri x a b ≠ 0 :=
  mul_ne_zero (mul_ne_zero (X_pow_sub_C_ne_zero (by decide) x)
    (X_pow_sub_C_ne_zero (by decide) a)) (X_pow_sub_C_ne_zero (by decide) b)

theorem tri_comm (x a b : K) [IsSplittingField K L (tri x a b)] :
    IsMulCommutative Gal(L/K) := by
  apply IsMulCommutative.of_comm
  intro g h
  have H : Algebra.adjoin K ((tri x a b).rootSet L : Set L) ≤
      AlgHom.equalizer (g*h).toAlgHom (h*g).toAlgHom := by
    apply Algebra.adjoin_le_iff.mpr
    intro z hz
    change g (h z) = h (g z)
    have aux {c : K} (hc : z^2 = algebraMap K L c) : g (h z) = h (g z) := by
      rcases sign_of_sq hc g with e|e <;> rcases sign_of_sq hc h with t|t <;> simp [e,t]
    rw [mem_rootSet_of_ne (tri_ne x a b)] at hz
    simp only [tri, map_mul, map_sub, map_pow, aeval_X, aeval_C, mul_eq_zero,
      sub_eq_zero] at hz
    rcases hz with (e|e)|e <;> exact aux e
  rw [IsSplittingField.adjoin_rootSet] at H
  exact AlgEquiv.ext (fun z => H (Algebra.mem_top (R := K) (x := z)))

theorem tri_root (L : Type) [Field L] [Algebra K L] (x a b c : K)
    [IsSplittingField K L (tri x a b)] (hc : X^2-C c ∣ tri x a b) :
    ∃ z : L, z^2 = algebraMap K L c := by
  have h := (IsSplittingField.splits L (tri x a b)).of_dvd
    (Polynomial.map_ne_zero (tri_ne x a b)) (Polynomial.map_dvd (algebraMap K L) hc)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at h
  obtain ⟨z,hz⟩ := h.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide)]; norm_num)
  exact ⟨z, by simpa [sub_eq_zero] using hz⟩

theorem tri_galois [NumberField K] (x a b : K) : IsGalois K (tri x a b).SplittingField := by
  let : NumberField (tri x a b).SplittingField := NumberField.of_module_finite K _
  exact IsGalois.mk
end EM18
