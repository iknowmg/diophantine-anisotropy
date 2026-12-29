import Kummer42
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
open NumberField IsDedekindDomain
noncomputable section
namespace EM18
variable {K : Type} [Field K] [NumberField K]
abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

namespace Place
variable (p : Place K)
def ord (p : Place K) : Kˣ →* Multiplicative ℤ where
  toFun x := (WithZero.unzero ((map_ne_zero (p.valuation K)).mpr x.ne_zero))⁻¹
  map_one' := by
    rw [inv_eq_one]; apply WithZero.coe_injective; rw [WithZero.coe_unzero, Units.val_one, map_one, WithZero.coe_one]
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, WithZero.unzero_mul, mul_inv]

theorem ord_one (x : Kˣ) : p.ord x = 1 ↔ p.valuation K x = 1 := by
  change (WithZero.unzero ((map_ne_zero (p.valuation K)).mpr x.ne_zero))⁻¹ = 1 ↔ _
  rw [inv_eq_one]
  constructor
  · intro h
    rw [← WithZero.coe_unzero ((map_ne_zero (p.valuation K)).mpr x.ne_zero), h, WithZero.coe_one]
  · intro h
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero, h, WithZero.coe_one]

theorem uniformizer : ∃ t : Kˣ, p.ord t = Multiplicative.ofAdd 1 := by
  obtain ⟨z,hz⟩ := p.valuation_exists_uniformizer K
  have hn : z ≠ 0 := by intro e; rw [e,map_zero] at hz; exact WithZero.coe_ne_zero hz.symm
  refine ⟨Units.mk0 z hn, ?_⟩
  change (WithZero.unzero ((map_ne_zero (p.valuation K)).mpr hn))⁻¹ = _
  rw [inv_eq_iff_eq_inv]
  apply WithZero.coe_injective
  rw [WithZero.coe_unzero,hz]
  rfl

def normalize (t : Kˣ) : Kˣ →* Kˣ where
  toFun x := x / t ^ (p.ord x).toAdd
  map_one' := by simp
  map_mul' x y := by rw [map_mul,toAdd_mul,zpow_add,mul_div_mul_comm]

theorem norm_one {t : Kˣ} (ht : p.ord t = Multiplicative.ofAdd 1) (x : Kˣ) :
    p.ord (p.normalize t x) = 1 := by
  change p.ord (x / t ^ (p.ord x).toAdd) = 1
  rw [map_div,map_zpow,ht,div_eq_one]
  apply Multiplicative.toAdd.injective
  simp

abbrev Res := 𝓞 K ⧸ p.asIdeal
local instance fieldRes : Field p.Res := Ideal.Quotient.field _
local instance fintypeRes : Fintype p.Res := by
  have : Finite p.Res := Ideal.finiteQuotientOfFreeOfNeBot _ p.ne_bot
  exact Fintype.ofFinite _

def Represents (x : Kˣ) (u : p.Resˣ) : Prop :=
  ∃ n d : 𝓞 K, d ∉ p.asIdeal ∧ (x : K) * d = n ∧
    (u : p.Res) * Ideal.Quotient.mk p.asIdeal d = Ideal.Quotient.mk p.asIdeal n

theorem exists_rep (x : Kˣ) (hx : p.ord x = 1) : ∃ u, p.Represents x u := by
  have hv := (p.ord_one x).mp hx
  obtain ⟨n,d,hd⟩ := p.exists_primeCompl_mul_eq_of_integer (x : K) hv.le
  have hd0 : (d : 𝓞 K) ∉ p.asIdeal := d.property
  have hn : n ∉ p.asIdeal := by
    rw [← p.valuation_eq_one_iff_notMem (K := K), ← hd, map_mul,hv,
      p.valuation_eq_one_iff_notMem.mpr hd0,one_mul]
  let r := Ideal.Quotient.mk p.asIdeal
  have dn : r d ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hd0
  have nn : r n ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  exact ⟨Units.mk0 (r n / r d) (div_ne_zero nn dn),n,d,hd0,hd,div_mul_cancel₀ _ dn⟩


theorem unique_rep {x : Kˣ} {u w : p.Resˣ} (hu : p.Represents x u)
    (hw : p.Represents x w) : u = w := by
  obtain ⟨m,d,hd,hm,hu⟩ := hu
  obtain ⟨n,e,he,hn,hw⟩ := hw
  have h : m * e = n * d := by
    apply RingOfIntegers.ext
    change (m : K) * e = (n : K) * d
    rw [← hm,← hn,mul_right_comm]
  let r := Ideal.Quotient.mk p.asIdeal
  have hd' : r d ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hd
  have he' : r e ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp he
  apply Units.ext
  apply mul_right_cancel₀ (mul_ne_zero hd' he')
  change (u : p.Res) * (r d * r e) = (w : p.Res) * (r d * r e)
  change (u : p.Res) * r d = r m at hu
  change (w : p.Res) * r e = r n at hw
  rw [← mul_assoc,hu,mul_comm (r d),← mul_assoc,hw,← map_mul,← map_mul,h]

theorem rep_mul {x y : Kˣ} {u w : p.Resˣ} (hu : p.Represents x u)
    (hw : p.Represents y w) : p.Represents (x*y) (u*w) := by
  obtain ⟨m,d,hd,hm,hu⟩ := hu
  obtain ⟨n,e,he,hn,hw⟩ := hw
  refine ⟨m*n,d*e,fun h => (p.isPrime.mem_or_mem h).elim hd he,?_,?_⟩
  · change (x : K) * y * ((d : K)*e) = (m : K)*n
    rw [mul_mul_mul_comm,hm,hn]
  · rw [Units.val_mul,map_mul,map_mul,mul_mul_mul_comm,hu,hw]

def ac : Kˣ →* p.Resˣ :=
  let t := p.uniformizer.choose
  let f := p.normalize t
  let g := fun x => (p.exists_rep (f x) (p.norm_one p.uniformizer.choose_spec x)).choose
  have hg : ∀ x, p.Represents (f x) (g x) :=
    fun x => (p.exists_rep (f x) (p.norm_one p.uniformizer.choose_spec x)).choose_spec
  { toFun := g
    map_one' := p.unique_rep (hg 1) (by rw [map_one]; exact ⟨1,1,p.isPrime.one_notMem,by simp,by simp⟩)
    map_mul' := fun x y => p.unique_rep (hg (x*y)) (by rw [map_mul]; exact p.rep_mul (hg x) (hg y)) }

theorem ac_int (x : Kˣ) (z : 𝓞 K) (hx : (x : K) = z) (hz : z ∉ p.asIdeal) :
    p.ord x = 1 ∧ Ideal.Quotient.mk p.asIdeal z = (p.ac x : p.Res) := by
  have ho : p.ord x = 1 := (p.ord_one x).mpr (hx.symm ▸ p.valuation_eq_one_iff_notMem.mpr hz)
  have hn := (p.exists_rep _ (p.norm_one p.uniformizer.choose_spec x)).choose_spec
  change p.Represents (x / p.uniformizer.choose ^ (p.ord x).toAdd) (p.ac x) at hn
  rw [ho,toAdd_one,zpow_zero,div_one] at hn
  have hr : Ideal.Quotient.mk p.asIdeal z ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hz
  have he := p.unique_rep hn (u := p.ac x) (w := Units.mk0 _ hr)
    ⟨z,1,p.isPrime.one_notMem,by simpa using hx,by simp⟩
  exact ⟨ho,by rw [he]; rfl⟩
def data : LocalData K where
  F := p.Res
  v := p.ord
  ac := p.ac
  lift u := by
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (u : p.Res)
    have hn : z ∉ p.asIdeal := fun h => u.ne_zero (hz.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
    have h0 : (z : K) ≠ 0 := fun h => hn (by rw [RingOfIntegers.coe_eq_zero_iff.mp h]; exact p.asIdeal.zero_mem)
    obtain ⟨hv,hr⟩ := p.ac_int (Units.mk0 z h0) z rfl hn
    exact ⟨_,hv,Units.ext (hr.symm.trans hz)⟩
end Place

theorem fresh (S : Finset (Ideal (𝓞 K))) :
    ∃ p : Place K, p.asIdeal ∉ S := by
  have : IsMulCommutative Gal(K/K) := .of_comm fun _ _ => Subsingleton.elim _ _
  obtain ⟨q,hq,hp,hu,_⟩ := prime_outside_with_frobenius K K 1 S
  exact ⟨⟨q,hp,hu.1⟩,hq⟩

open Classical in
def places (K : Type) [Field K] [NumberField K] (q : Ideal (𝓞 K)) : LocalData K :=
  if h : q.IsPrime ∧ q ≠ ⊥ then Place.data (K := K) ⟨q,h.1,h.2⟩
  else Place.data (fresh (K := K) ∅).choose

theorem places_eq (p : Place K) : places K p.asIdeal = p.data := by
  rw [places,dite_eq_left ⟨p.isPrime,p.ne_bot⟩]

theorem model (K : Type) [Field K] [NumberField K] : LocalModel (places K) := by
  intro q hp hn
  let p : Place K := ⟨q,hp,hn⟩
  rw [show places K q = p.data from places_eq p]
  exact ⟨RingEquiv.refl _, p.ac_int⟩

theorem choose_parameters (avoid : Finset (Ideal (𝓞 K))) :
    ∃ (a b : Kˣ) (S : Finset (Ideal (𝓞 K))), avoid ⊆ S ∧
      ∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt (places K) S y := by
  classical
  obtain ⟨p,hp⟩ := fresh avoid
  obtain ⟨b,hb⟩ := p.uniformizer
  obtain ⟨T,hT⟩ := reduction_data (model K) b
  obtain ⟨q,hq⟩ := fresh (insert p.asIdeal (avoid ∪ T))
  obtain ⟨a,ha⟩ := q.uniformizer
  have hqT : q.asIdeal ∉ T := by simp at hq; tauto
  have hunit := (hT q.asIdeal hqT q.isPrime q.ne_bot).1
  refine ⟨a,b,insert q.asIdeal (insert p.asIdeal (avoid ∪ T)),by intro r hr; simp [hr],?_⟩
  apply separated_of_two_places (p := q.asIdeal) (q := p.asIdeal) _ (by simp) (by simp) _ _ hunit
  · rw [places_eq]
    change Odd (q.ord a).toAdd
    rw [ha]
    exact ⟨0,by decide⟩
  · rw [places_eq]
    change Odd (p.ord b).toAdd
    rw [hb]
    exact ⟨0,by decide⟩
end EM18

namespace EM18
open NumberField Chebotarev
variable {K : Type} [Field K] [NumberField K]

/-- Enlarge the exceptional set so both coefficients have good reduction.
The odd valuation witnesses persist under further enlargements. -/
theorem good_parameters (avoid : Finset (Ideal (𝓞 K))) :
    ∃ (a b : Kˣ) (S : Finset (Ideal (𝓞 K))), avoid ⊆ S ∧
      (∀ q ∉ S, q.IsPrime → q ≠ ⊥ →
        Good (places K q) q a ∧ Good (places K q) q b) ∧
      (∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt (places K) S y) := by
  classical
  obtain ⟨a,b,T,hT,sep⟩ := choose_parameters avoid
  obtain ⟨A,hA⟩ := reduction_data (model K) a
  obtain ⟨B,hB⟩ := reduction_data (model K) b
  refine ⟨a,b,T ∪ A ∪ B,fun q hq => by simp [hT hq],?_,?_⟩
  · intro q hq hp hn
    simp only [Finset.mem_union,not_or] at hq
    exact ⟨hA q hq.1.2 hp hn,hB q hq.2 hp hn⟩
  · intro y hy
    obtain ⟨q,hq,ho⟩ := sep y hy
    exact ⟨q,by simp [hq],ho⟩

/-- An arithmetic criterion with actual prime ideals, before parameter encoding.
In the last branch the detecting prime may avoid any additional finite set. -/
theorem prime_criterion (avoid : Finset (Ideal (𝓞 K))) :
    ∃ (a b : Kˣ) (S : Finset (Ideal (𝓞 K))), avoid ⊆ S ∧
    ∀ (x : Kˣ) (extra : Finset (Ideal (𝓞 K))),
      ¬ IsSquare x ↔ OddAt (places K) S x ∨
      ∃ q ∈ Target (places K) S a b, q ∉ extra ∧ ResidueNS (places K q) x := by
  classical
  obtain ⟨a,b,S,hS,_,sep⟩ := good_parameters avoid
  refine ⟨a,b,S,hS,?_⟩
  intro x extra
  constructor
  · intro hx
    by_cases ho : OddAt (places K) S x
    · exact Or.inl ho
    obtain ⟨L,f,nf,alg,gal,ab,g,T,hg⟩ :=
      construct_sign_data (places K) S hx ho sep (reduction_data (model K))
    obtain ⟨q,hq,hp,hn,hf⟩ := prime_outside_with_frobenius K L g (T ∪ extra)
    simp only [Finset.mem_union,not_or] at hq
    obtain ⟨ht,hr⟩ := hg q hq.1 hp hn hf
    exact Or.inr ⟨q,ht,hq.2,hr⟩
  · rintro (ho | ⟨q,_,_,hr⟩) ⟨y,rfl⟩
    · exact ns_at_odd _ _ ho ⟨y,Units.val_mul _ _⟩
    · exact hr.2 ⟨(places K q).ac y,by rw [map_mul,Units.val_mul]⟩

theorem lemma42_local_parameters (avoid : Finset (Ideal (𝓞 K))) :
    ∃ (a b : Kˣ) (S : Finset (Ideal (𝓞 K))), avoid ⊆ S ∧
    (∀ q ∉ S, q.IsPrime → q ≠ ⊥ →
      Good (places K q) q a ∧ Good (places K q) q b) ∧
    ∀ (Phi : Set Kˣ) (P : Kˣ → Set (Ideal (𝓞 K))),
      (∀ p ∈ Phi, (P p).Nonempty ∧ P p ⊆ Target (places K) S a b) →
      (∀ q ∈ Target (places K) S a b, ∃ p ∈ Phi, P p = {q}) →
      ∀ x : Kˣ, (¬ ∃ y : K, y ^ 2 = (x : K)) ↔ Negative x ∨ OddAt (places K) S x ∨
        ∃ p ∈ Phi, ∃ s : Kˣ, ∃ j : K, InIntersection (places K) (P p) j ∧
          (x : K) = (a : K) * (s : K) ^ 2 * (1 + j) := by
  obtain ⟨a,b,S,hS,hgood,sep⟩ := good_parameters avoid
  exact ⟨a,b,S,hS,hgood,fun Phi P =>
    lemma42_without_kummer (places K) S a b Phi P (model K) sep⟩

#print axioms model
#print axioms good_parameters
#print axioms prime_criterion
#print axioms lemma42_local_parameters
end EM18
