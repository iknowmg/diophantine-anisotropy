import Park42
import Mathlib.RingTheory.Jacobson.Ideal
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
def semi (T : Set (Place K)) : Subring K where
  carrier := {x | ∀ p ∈ T, p.valuation K x ≤ 1}
  one_mem' := fun p _ => by simp
  zero_mem' := fun p _ => by simp
  add_mem' := fun {x y} hx hy p hp =>
    ((p.valuation K).map_add _ _).trans (max_le (hx p hp) (hy p hp))
  mul_mem' := fun {x y} hx hy p hp => by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hy p hp)).trans (hx p hp)
  neg_mem' := fun {x} hx p hp => by rw [Valuation.map_neg]; exact hx p hp

def small (T : Set (Place K)) (x : K) := ∀ p ∈ T, p.valuation K x < 1

theorem unit_val {T : Set (Place K)} {x : semi T} (h : IsUnit x) (p : Place K) (hp : p ∈ T) :
    p.valuation K (x : K) = 1 := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h
  have he : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
  exact le_antisymm (x.property p hp) (calc
    1 = p.valuation K (x : K) * p.valuation K (y : K) := by rw [← map_mul,he,map_one]
    _ ≤ _ := mul_le_of_le_one_right zero_le (y.property p hp))

theorem jac_iff {T : Set (Place K)} (ht : T.Nonempty) (x : semi T) :
    x ∈ Ring.jacobson (semi T) ↔ small T (x : K) := by
  rw [Ring.mem_jacobson_iff]
  constructor
  · intro h p hp
    by_contra hn
    have he := le_antisymm (x.property p hp) (le_of_not_gt hn)
    have hi : p.valuation K (-(x : K)⁻¹) ≤ 1 := by rw [Valuation.map_neg,map_inv₀,he,inv_one]
    obtain ⟨a,ha⟩ := p.exists_valuation_sub_lt_of_integer hi 1
    let y : semi T := ⟨algebraMap (𝓞 K) K a,fun q _ => q.valuation_le_one a⟩
    have hv := unit_val (h y) p hp
    change p.valuation K ((x : K) * (a : K) + 1) = 1 at hv
    have hx : (x : K) ≠ 0 := by intro e; rw [e,map_zero] at he; exact zero_ne_one he
    rw [show (x : K)*(a : K)+1 = (x : K)*((a : K) - -(x : K)⁻¹) by
      rw [sub_neg_eq_add,mul_add,mul_inv_cancel₀ hx],map_mul,he,one_mul] at hv
    exact ha.ne hv
  · intro h y
    have he : ∀ p ∈ T, p.valuation K ((x : K)*(y : K)+1) = 1 := by
      intro p hp
      rw [(p.valuation K).map_add_eq_of_lt_right, map_one]
      rw [map_one,map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (y.property p hp)) (h p hp)
    obtain ⟨p,hp⟩ := ht
    have hn : (x : K)*(y : K)+1 ≠ 0 := by
      intro e
      have hh := he p hp
      rw [e,map_zero] at hh
      exact zero_ne_one hh
    refine isUnit_iff_exists_inv.mpr ⟨⟨((x : K)*(y : K)+1)⁻¹,?_⟩,?_⟩
    · exact fun q hq => by rw [map_inv₀,he q hq,inv_one]
    · exact Subtype.ext (mul_inv_cancel₀ hn)
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
theorem oneMod_iff (p : Place K) (z : Kˣ) :
    OneMod (places K p.asIdeal) z ↔ p.valuation K ((z : K)-1) < 1 := by
  rw [places_eq]
  change p.ord z = 1 ∧ p.ac z = 1 ↔ _
  by_cases ho : p.ord z = 1
  · rw [and_iff_right ho]
    have hr := (p.exists_rep _ (p.norm_one p.uniformizer.choose_spec z)).choose_spec
    change p.Represents (z / p.uniformizer.choose ^ (p.ord z).toAdd) (p.ac z) at hr
    rw [ho,toAdd_one,zpow_zero,div_one] at hr
    obtain ⟨n,d,hd,hn,hred⟩ := hr
    have hu := (p.valuation_eq_one_iff_notMem (K := K)).mpr hd
    have he : p.valuation K ((z : K)-1) = p.valuation K (algebraMap (𝓞 K) K (n-d)) := by
      rw [map_sub (algebraMap (𝓞 K) K),← show (z : K)*algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K n from hn,
        ← sub_one_mul,map_mul,hu,mul_one]
    rw [he,p.valuation_lt_one_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero,← hred]
    have hd' : Ideal.Quotient.mk p.asIdeal d ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hd
    constructor
    · intro h; rw [h,Units.val_one,one_mul]
    · intro h
      exact Units.ext (mul_right_cancel₀ hd' (h.trans (one_mul _).symm))
  · simp only [ho,false_and,false_iff]
    intro h
    apply ho
    apply (p.ord_one z).mpr
    rw [← (p.valuation K).map_one] at h ⊢
    exact (p.valuation K).map_eq_of_sub_lt h

def primes (U : Set (I K)) : Set (Place K) := {p | p.asIdeal ∈ U}

theorem intersection_iff (U : Set (I K)) (hu : ∀ q ∈ U, q.IsPrime ∧ q ≠ ⊥) (j : K) :
    InIntersection (places K) U j ↔ small (primes U) j := by
  constructor
  · intro h p hp
    obtain ⟨z,hz,h1⟩ := h p.asIdeal hp
    simpa [hz] using (oneMod_iff p z).mp h1
  · intro h q hq
    let p : Place K := ⟨q,hu q hq |>.1,hu q hq |>.2⟩
    have hj := h p hq
    have hn : 1+j ≠ 0 := by
      intro he
      rw [show j = -1 by linear_combination he,Valuation.map_neg,map_one] at hj
      exact lt_irrefl _ hj
    refine ⟨Units.mk0 _ hn,rfl,(oneMod_iff p _).mpr ?_⟩
    simpa using hj

theorem intersection_jac (U : Set (I K)) (hu : ∀ q ∈ U, q.IsPrime ∧ q ≠ ⊥)
    (hne : U.Nonempty) (j : K) :
    InIntersection (places K) U j ↔
      ∃ x : semi (primes U), x ∈ Ring.jacobson (semi (primes U)) ∧ (x : K) = j := by
  obtain ⟨q,hq⟩ := hne
  have ht : (primes U).Nonempty := ⟨⟨q,(hu q hq).1,(hu q hq).2⟩,hq⟩
  rw [intersection_iff U hu]
  constructor
  · intro h
    exact ⟨⟨j,fun p hp => (h p hp).le⟩,(jac_iff ht _).mpr h,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (jac_iff ht x).mp hx
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
theorem delta (T : Finset (Place K)) (p : Place K) (hp : p ∈ T) :
    ∃ t : Kˣ, p.ord t = Multiplicative.ofAdd 1 ∧ ∀ q ∈ T, q ≠ p → q.ord t = 1 := by
  classical
  obtain ⟨π,hπ⟩ := p.intValuation_exists_uniformizer
  obtain ⟨z,hz⟩ := exists_forall_sub_mem_ideal (s := T) (fun q => q.asIdeal) (fun _ => 2)
    (fun q _ => q.prime) (fun _ _ _ _ h => HeightOneSpectrum.asIdeal_injective.ne h)
    (fun q => if q.val = p then π else 1)
  have he : p.intValuation z = WithZero.exp (-1 : ℤ) := by
    refine (p.intValuation.map_eq_of_sub_lt (x := π) (y := z) ?_).trans hπ
    rw [hπ]
    apply lt_of_le_of_lt ((p.intValuation_le_pow_iff_mem _ 2).mpr ?_)
    · rw [WithZero.exp_lt_exp]; norm_num
    · simpa using hz p hp
  have hn : z ≠ 0 := by
    intro e
    rw [e,map_zero] at he
    exact WithZero.coe_ne_zero he.symm
  refine ⟨unitOf z hn,?_,?_⟩
  · have h := val_one p hn he
    rw [places_eq] at h
    exact Multiplicative.toAdd.injective h
  · intro q hq hne
    have hh : z - 1 ∈ q.asIdeal ^ 2 := by simpa [hne] using hz q hq
    rw [pow_two] at hh
    have h := (split_of_one q.isPrime q.ne_bot hn (Ideal.mul_le_left hh)).2.1
    rw [places_eq] at h
    exact h

theorem prescribe {T : Set (Place K)} (ht : T.Finite) (n : Place K → ℤ) :
    ∃ t : Kˣ, ∀ p ∈ T, (p.ord t).toAdd = n p := by
  classical
  choose f hf hg using fun p : ht.toFinset => delta ht.toFinset p.val p.property
  refine ⟨∏ p : ht.toFinset, f p ^ n p, ?_⟩
  intro p hp
  let i : ht.toFinset := ⟨p,ht.mem_toFinset.mpr hp⟩
  rw [map_prod,Finset.prod_eq_single i]
  · change (i.val.ord (f i ^ n i)).toAdd = n i
    rw [map_zpow,hf i]; simp
  · intro j _ hne
    rw [map_zpow,hg j p i.property (fun e => hne (Subtype.ext e.symm)),one_zpow]
  · simp

theorem ord_le (p : Place K) (x : Kˣ) :
    p.valuation K x ≤ 1 ↔ 0 ≤ (p.ord x).toAdd := by
  rw [← WithZero.coe_unzero ((map_ne_zero (p.valuation K)).mpr x.ne_zero)]
  let n := (WithZero.unzero ((map_ne_zero (p.valuation K)).mpr x.ne_zero)).toAdd
  change WithZero.exp n ≤ WithZero.exp (0 : ℤ) ↔ 0 ≤ -n
  rw [WithZero.exp_le_exp]; omega

theorem ord_lt (p : Place K) (x : Kˣ) :
    p.valuation K x < 1 ↔ 0 < (p.ord x).toAdd := by
  rw [lt_iff_le_and_ne,ord_le,ne_eq,← p.ord_one,← ne_eq]
  rw [show p.ord x ≠ 1 ↔ (p.ord x).toAdd ≠ 0 from
    not_congr (Multiplicative.toAdd.injective.eq_iff.symm : (p.ord x = 1) ↔ _)]
  omega
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
theorem radical_formula {T : Set (Place K)} (ht : T.Finite) (z : Kˣ)
    (ho : ∀ p ∈ T, Odd (p.ord z).toAdd) (x : K) :
    small T x ↔ ∃ t : Kˣ, (z : K) * (t : K)^2 ∈ semi T ∧
      ∃ y : K, y ∈ semi T ∧ x = (z : K) * (t : K)^2 * y := by
  constructor
  · intro hx
    obtain ⟨t,ht'⟩ := prescribe ht (fun p => -((p.ord z).toAdd / 2))
    let w := z * t^2
    have hw : ∀ p ∈ T, (p.ord w).toAdd = 1 := by
      intro p hp
      obtain ⟨m,hm⟩ := ho p hp
      unfold w
      rw [pow_two,map_mul (p.ord),map_mul (p.ord),toAdd_mul,toAdd_mul,ht' p hp]
      omega
    refine ⟨t,?_, x / (w : K), ?_, ?_⟩
    · intro p hp
      change p.valuation K (↑(z * t^2) : K) ≤ 1
      rw [ord_le,hw p hp]; decide
    · intro p hp
      by_cases h : x = 0
      · simp [h]
      let u := Units.mk0 x h
      have hh := (ord_lt p u).mp (hx p hp)
      rw [show x / (w : K) = (↑(u / w) : K) by simp [u]]
      rw [ord_le,map_div,toAdd_div,hw p hp]
      omega
    · change x = (w : K) * (x / (w : K))
      exact (mul_div_cancel₀ _ w.ne_zero).symm
  · rintro ⟨t,hw,y,hy,rfl⟩ p hp
    have hwv : p.valuation K (↑(z*t^2) : K) ≤ 1 := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val]; exact hw p hp
    have hl := (ord_le p (z*t^2)).mp hwv
    obtain ⟨k,hk⟩ := ho p hp
    have hh : 0 < (p.ord (z*t^2)).toAdd := by
      rw [pow_two,map_mul (p.ord),map_mul (p.ord),toAdd_mul,toAdd_mul] at hl ⊢
      omega
    rw [map_mul]
    have hhx := (ord_lt p _).mpr hh
    rw [Units.val_mul,Units.val_pow_eq_pow_val] at hhx
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hy p hp)) hhx
end EM18.Park
