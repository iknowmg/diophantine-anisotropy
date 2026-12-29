import Residue
import Independence
namespace EM18
open NumberField Chebotarev Polynomial
variable {K : Type} [Field K] [NumberField K]

def Target (D : Ideal (𝓞 K) → LocalData K) (S : Finset (Ideal (𝓞 K)))
    (a b : Kˣ) : Set (Ideal (𝓞 K)) :=
  {q | q ∉ S ∧ q.IsPrime ∧ q ≠ ⊥ ∧ ResidueNS (D q) a ∧
    (D q).v b = 1 ∧ IsSquare ((D q).ac b : (D q).F)}

def ReductionData (D : Ideal (𝓞 K) → LocalData K) :=
  ∀ x : Kˣ, ∃ T : Finset (Ideal (𝓞 K)), ∀ q ∉ T, q.IsPrime → q ≠ ⊥ → Good (D q) q x

theorem construct_sign_data (D : Ideal (𝓞 K) → LocalData K) (S : Finset (Ideal (𝓞 K)))
    {x a b : Kˣ} (hx : ¬IsSquare x) (even : ¬OddAt D S x)
    (sep : ∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt D S y) (red : ReductionData D) :
    SignData D (Target D S a b) x := by
  classical
  let L := (tri (x : K) (a : K) (b : K)).SplittingField
  let : NumberField L := NumberField.of_module_finite K L
  have : IsGalois K L := tri_galois _ _ _
  have : IsMulCommutative Gal(L/K) := tri_comm (x : K) a b
  obtain ⟨u,hu⟩ := tri_root L (x : K) a b x (by unfold tri; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨w,hw⟩ := tri_root L (x : K) a b a (by unfold tri; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨v,hv⟩ := tri_root L (x : K) a b b (by unfold tri; exact dvd_mul_left _ _)
  have ind := independent D S hx even sep
  obtain ⟨g,gu,gw,gv⟩ := signs hu hw hv (ind x (by simp))
    (ind (x*b) (by simp)) (ind a (by simp)) (ind (a*b) (by simp))
  obtain ⟨X,hX⟩ := red x
  obtain ⟨A,hA⟩ := red a
  obtain ⟨B,hB⟩ := red b
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    g, S ∪ X ∪ A ∪ B, ?_⟩
  intro q hq hp hn hf
  simp only [Finset.mem_union, not_or] at hq
  have := hp
  obtain ⟨Q,hmax,hlo,hfrob⟩ := at_prime q hn g hf
  have := hmax
  have := hlo
  have gx := hX q hq.1.1.2 hp hn.1
  have ga := hA q hq.1.2 hp hn.1
  have gb := hB q hq.2 hp hn.1
  have neg : ∀ {y : Kˣ} {z : L}, Good (D q) q y → z^2 = algebraMap K L (y : K) →
      g z = -z → ResidueNS (D q) y := by
    intro y z hy hz hneg
    refine ⟨hy.1, fun hsq => ?_⟩
    have he := (residue_test hy hz Q g hfrob).mp hsq
    have hzero : z = 0 := by
      have hh : (2 : L)*z = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact hneg.symm.trans he
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    exact y.ne_zero ((algebraMap K L).injective (by rw [← hz, hzero, map_zero]; simp))
  exact ⟨⟨hq.1.1.1,hp,hn.1,neg ga hw gw,gb.1,(residue_test gb hv Q g hfrob).mpr gv⟩,
    neg gx hu gu⟩
end EM18

namespace EM18
open NumberField Chebotarev
variable {K : Type} [Field K] [NumberField K]

/-- Compatibility with ordinary reduction, on integral elements prime to q. -/
def LocalModel (D : Ideal (𝓞 K) → LocalData K) : Prop :=
  ∀ q : Ideal (𝓞 K), q.IsPrime → q ≠ ⊥ →
    ∃ i : (D q).F ≃+* (𝓞 K ⧸ q), ∀ (u : Kˣ) (z : 𝓞 K), (u : K) = (z : K) →
      z ∉ q → (D q).v u = 1 ∧ Ideal.Quotient.mk q z = i ((D q).ac u : (D q).F)

theorem finite_divisors (z : 𝓞 K) (hz : z ≠ 0) :
    {q : Ideal (𝓞 K) | q.IsPrime ∧ q ≠ ⊥ ∧ z ∈ q}.Finite := by
  classical
  have hf := Ideal.finite_factors (R := 𝓞 K)
    (show Ideal.span {z} ≠ 0 by simpa using hz)
  apply (hf.image (fun v => v.asIdeal)).subset
  rintro q ⟨hp,hn,hm⟩
  exact ⟨⟨q,hp,hn⟩,Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm),rfl⟩

theorem reduction_data {D : Ideal (𝓞 K) → LocalData K} (model : LocalModel D) :
    ReductionData D := by
  classical
  intro x
  obtain ⟨m,n,hn,h⟩ := IsFractionRing.div_surjective (𝓞 K) (x : K)
  have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
  have hnK : (n : K) ≠ 0 := mt RingOfIntegers.coe_eq_zero_iff.mp hn0
  have hm0 : m ≠ 0 := by
    intro he
    exact x.ne_zero (by rw [← h,he]; simp)
  have h2 := finite_divisors (2 : 𝓞 K) (by norm_num)
  refine ⟨((h2.union (finite_divisors m hm0)).union (finite_divisors n hn0)).toFinset, ?_⟩
  intro q hq hp hne
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, hp,
    true_and, not_or] at hq
  obtain ⟨i,hi⟩ := model q hp hne
  let t := Units.mk0 (n : K) hnK
  have hy : ((m*n : 𝓞 K) : K) = (x : K) * (n : K)^2 := by
    change (m : K)*(n : K) = _
    change (m : K)/(n : K) = (x : K) at h
    rw [← h]
    field_simp
  have ht := hi t n rfl (fun he => hq.2 ⟨hne,he⟩)
  have hu := hi (x*t^2) (m*n) (by simpa [t] using hy.symm)
    (fun hm => (hp.mem_or_mem hm).elim (fun he => hq.1.2 ⟨hne,he⟩) (fun he => hq.2 ⟨hne,he⟩))
  refine ⟨by simpa [ht.1] using hu.1, ?_, i, n, m*n, (D q).ac t, hy, ?_⟩
  · intro hc
    refine hq.1.1 ⟨hne,?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh : (2 : (D q).F) = 0 := by
      have hh' : (↑(ringChar (D q).F) : (D q).F) = 0 := ringChar.Nat.cast_ringChar
      simpa [hc] using hh'
    simpa only [map_ofNat,map_zero] using congrArg i hh
  · simpa only [map_mul,map_pow] using hu.2
end EM18

namespace EM18
open NumberField
variable {K : Type} [Field K] [NumberField K]

theorem lemma42_without_kummer
    (D : Ideal (𝓞 K) → LocalData K) (S : Finset (Ideal (𝓞 K))) (a b : Kˣ)
    (Phi : Set Kˣ) (P : Kˣ → Set (Ideal (𝓞 K)))
    (model : LocalModel D)
    (sep : ∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt D S y)
    (supported : ∀ p ∈ Phi, (P p).Nonempty ∧ P p ⊆ Target D S a b)
    (encode : ∀ q ∈ Target D S a b, ∃ p ∈ Phi, P p = {q})
    (x : Kˣ) :
    (¬ ∃ y : K, y ^ 2 = (x : K)) ↔ Negative x ∨ OddAt D S x ∨
      ∃ p ∈ Phi, ∃ s : Kˣ, ∃ j : K, InIntersection D (P p) j ∧
        (x : K) = (a : K) * (s : K) ^ 2 * (1 + j) :=
  lemma42_product_conditional D a S (Target D S a b) Phi P
    (fun _ h => h.2.2.2.1) supported encode
    (fun _ hx _ he => construct_sign_data D S hx he sep (reduction_data model)) x

#print axioms independent
#print axioms signs
#print axioms residue_test
#print axioms construct_sign_data
#print axioms lemma42_without_kummer
end EM18
