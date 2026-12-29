import Kernel42
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
abbrev AtRing (p : Place K) := semi {p}
local instance resField (p : Place K) : Field p.Res := Ideal.Quotient.field _
local instance resFinite (p : Place K) : Finite p.Res :=
  Ideal.finiteQuotientOfFreeOfNeBot _ p.ne_bot

theorem at_mem (p : Place K) (x : K) :
    x ∈ AtRing p ↔ p.valuation K x ≤ 1 := by
  simp [AtRing,semi]

theorem residue_map (p : Place K) :
    ∃ f : AtRing p →+* p.Res, Function.Surjective f ∧
      ∀ a : AtRing p, f a = 0 ↔ p.valuation K (a : K) < 1 := by
  let J := Ring.jacobson (AtRing p)
  let q := Ideal.Quotient.mk J
  let i : 𝓞 K →+* AtRing p := (algebraMap (𝓞 K) K).codRestrict (AtRing p)
    (fun a => (at_mem p _).mpr (p.valuation_le_one a))
  have ker (a : AtRing p) : q a = 0 ↔ p.valuation K (a : K) < 1 := by
    rw [Ideal.Quotient.eq_zero_iff_mem,jac_iff (Set.singleton_nonempty p)]
    simp [small]
  let g : p.Res →+* (AtRing p ⧸ J) := Ideal.Quotient.lift p.asIdeal (q.comp i)
    (fun a ha => (ker _).mpr ((p.valuation_lt_one_iff_mem (K := K) a).mpr ha))
  have sur : Function.Surjective g := by
    intro b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨n,hn⟩ := p.exists_valuation_sub_lt_of_integer (a.property p rfl) 1
    refine ⟨Ideal.Quotient.mk _ n,?_⟩
    change q (i n) = q a
    rw [← sub_eq_zero,← map_sub,ker]
    exact hn
  have inj : Function.Injective g := by
    intro a b e
    obtain ⟨n,hn⟩ := Ideal.Quotient.mk_surjective (a-b)
    have he : q (i n) = 0 := by
      change g (Ideal.Quotient.mk _ n) = 0
      rw [hn,map_sub,e,sub_self]
    apply sub_eq_zero.mp
    rw [← hn,Ideal.Quotient.eq_zero_iff_mem]
    exact (p.valuation_lt_one_iff_mem (K := K) n).mp ((ker _).mp he)
  let E := (RingEquiv.ofBijective g ⟨inj,sur⟩).symm
  refine ⟨E.toRingHom.comp q,E.surjective.comp Ideal.Quotient.mk_surjective,fun a => ?_⟩
  change E (q a) = 0 ↔ _
  rw [← map_zero E,E.injective.eq_iff,ker]

#print axioms residue_map

theorem at_div (p : Place K) (w : Kˣ) (hw : p.ord w = Multiplicative.ofAdd 1)
    (π : AtRing p) (e : (π : K) = w) (a : AtRing p)
    (ha : p.valuation K (a : K) < 1) : π ∣ a := by
  by_cases hn : (a : K) = 0
  · rw [show a = 0 from Subtype.ext hn]; exact dvd_zero _
  let u := Units.mk0 _ hn
  have ht := (ord_lt p u).mp ha
  have hi : p.valuation K ((a : K)/w) ≤ 1 := by
    rw [show (a : K)/w = ((u/w : Kˣ) : K) by rw [Units.val_div_eq_div_val]; rfl]
    rw [ord_le,map_div,toAdd_div,hw]
    change 0 ≤ (p.ord u).toAdd - 1
    omega
  refine ⟨⟨_,(at_mem p _).mpr hi⟩,Subtype.ext ?_⟩
  change (a : K) = (π : K) * ((a : K)/w)
  rw [e,mul_div_cancel₀ _ w.ne_zero]

#print axioms at_div


theorem at_ball (p : Place K) (h2 : (2 : 𝓞 K) ∉ p.asIdeal) (P : K → Prop)
    (lift : ∀ f : AtRing p →+* p.Res, Function.Surjective f →
      (∀ a : AtRing p, f a = 0 ↔ p.valuation K (a : K) < 1) →
      ∀ π : AtRing p, ∀ w : Kˣ, (π : K) = w → p.ord w = Multiplicative.ofAdd 1 →
      ∀ a : AtRing p, LiftOK f π a → P a)
    (x : K) (hx : p.valuation K x ≤ 1) :
    ∃ a : K, ∃ m : Kˣ, ∀ t : K, p.valuation K ((t-a)/(m : K)) ≤ 1 →
      P t ∧ P (x-t) := by
  obtain ⟨f,sur,ker⟩ := residue_map p
  obtain ⟨w,hw⟩ := p.uniformizer
  have hw' : p.valuation K w < 1 := (ord_lt p w).mpr (by rw [hw]; exact one_pos)
  let π : AtRing p := ⟨w,(at_mem p _).mpr hw'.le⟩
  let X : AtRing p := ⟨x,(at_mem p _).mpr hx⟩
  have hn : (2 : p.Res) ≠ 0 := by
    simpa only [map_ofNat] using (mt Ideal.Quotient.eq_zero_iff_mem.mp h2 :
      Ideal.Quotient.mk p.asIdeal 2 ≠ 0)
  obtain ⟨a,ha⟩ := lift_pair f sur π ((ker π).mpr hw')
    (fun b hb => at_div p w hw π rfl b ((ker b).mp hb)) hn X
  refine ⟨a,w^2,fun t ht => ?_⟩
  let d : AtRing p := ⟨_,(at_mem p _).mpr ht⟩
  have he : ((a+π^2*d : AtRing p) : K) = t := by
    change (a : K)+(w : K)^2*((t-a)/((w^2 : Kˣ) : K)) = t
    rw [Units.val_pow_eq_pow_val,mul_div_cancel₀ _ (pow_ne_zero 2 w.ne_zero)]
    ring
  have h := lift f sur ker π w rfl hw
  have h1 := h _ (ha d).1
  have h2' := h _ (ha d).2
  change P (x-((a+π^2*d : AtRing p) : K)) at h2'
  rw [he] at h1 h2'
  exact ⟨h1,h2'⟩

#print axioms at_ball


theorem traceCover_of_lifting {G : Type} [Group G] {χ : Kˣ →* G}
    {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c) (h : GoodKernel S χ)
    (lg : DiagonalLG K)
    (split : ∀ (z : Kˣ) (p : Place K), p.asIdeal ∉ S → p.ord c = 1 →
      (2 : 𝓞 K) ∉ p.asIdeal → p ∉ locus (inert S c) z →
      ∃ a b : p.adicCompletion K, algebraMap K (p.adicCompletion K) (z : K) =
        a^2 - algebraMap K (p.adicCompletion K) (c : K)*b^2)
    (lift : ∀ (z : Kˣ) (p : Place K), p ∈ locus (inert S c) z →
      p.ord c = 1 → (2 : 𝓞 K) ∉ p.asIdeal →
      ∀ f : AtRing p →+* p.Res, Function.Surjective f →
      (∀ a : AtRing p, f a = 0 ↔ p.valuation K (a : K) < 1) →
      ∀ π : AtRing p, ∀ w : Kˣ, (π : K) = w → p.ord w = Multiplicative.ofAdd 1 →
      ∀ a : AtRing p, LiftOK f π a → FinHalf c z p a) :
    TraceCover S χ c :=
  traceCover_of_local_data hc h lg split
    (fun z p hp hu h2 => at_ball p h2 (FinHalf c z p) (lift z p hp hu h2))

#print axioms traceCover_of_lifting

end EM18.Park
