import Norm42
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PowerClassFiniteness
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.LocalField
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

/-- Multiplicative square classes of the completion at a finite place. -/
abbrev LocalClasses (p : Place K) :=
  (p.adicCompletion K)ˣ ⧸ (powMonoidHom 2 : (p.adicCompletion K)ˣ →* (p.adicCompletion K)ˣ).range

theorem finite_classes (p : Place K) : Finite (LocalClasses p) := by
  let : ValuativeRel (p.adicCompletion K) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel K p
  let : IsNonarchimedeanLocalField (p.adicCompletion K) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField K p
  let : CharZero (p.adicCompletion K) := charZero_of_injective_algebraMap (emb p).injective
  exact LocalFieldTheory.finite_nthPowerQuotient_of_natCast_ne_zero
    (p.adicCompletion K) 2 (by norm_num)

/-- Local square class of a global unit. -/
def squareClass (p : Place K) : Kˣ →* LocalClasses p :=
  (QuotientGroup.mk' (powMonoidHom 2 : (p.adicCompletion K)ˣ →* (p.adicCompletion K)ˣ).range).comp
    (Units.map (emb p).toMonoidHom)

theorem squareClass_one (p : Place K) (z : Kˣ) :
    squareClass p z = 1 ↔ IsSquare (emb p z) := by
  rw [squareClass, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨u, hu⟩
    change u^2 = _ at hu
    exact ⟨(u : p.adicCompletion K), by rw [← pow_two, ← Units.val_pow_eq_pow_val, hu]; rfl⟩
  · rintro ⟨x, hx⟩
    have hn : x ≠ 0 := fun e => (map_ne_zero (emb p)).mpr z.ne_zero (by rw [hx, e, zero_mul])
    refine ⟨Units.mk0 x hn, Units.ext ?_⟩
    change ((Units.mk0 x hn ^ 2 : (p.adicCompletion K)ˣ) : p.adicCompletion K) = emb p z
    rw [Units.val_pow_eq_pow_val, pow_two]
    exact hx.symm

/-- Primes of the number field whose underlying ideal belongs to S. -/
abbrev BadPlaces (S : Finset (I K)) := {p : Place K // p.asIdeal ∈ S}

/-- Tuple of real signs and exceptional square classes. -/
abbrev TupleGroup (S : Finset (I K)) :=
  ((K →+* ℝ) → SignTypeˣ) × ((p : BadPlaces S) → LocalClasses p.val)

/-- Record the sign of each real embedding and the local class at each prime in S. -/
def localTuple (S : Finset (I K)) : Kˣ →* TupleGroup S :=
  (MonoidHom.pi fun σ : K →+* ℝ =>
    (Units.map signHom.toMonoidHom).comp (Units.map σ.toMonoidHom)).prod
    (MonoidHom.pi fun p : BadPlaces S => squareClass p.val)

/-- Only simultaneous tuples realized by global elements are retained. -/
abbrev SignSquareGroup (S : Finset (I K)) : Type :=
  ↥(MonoidHom.range (G := Kˣ) (N := TupleGroup S) (localTuple S))

instance signSquareFinite (S : Finset (I K)) : Finite (SignSquareGroup S) := by
  let : Finite (BadPlaces S) :=
    (S.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn).to_subtype
  let : ∀ p : BadPlaces S, Finite (LocalClasses p.val) := fun p => finite_classes p.val
  unfold SignSquareGroup
  infer_instance

/-- Canonical projection to the realized sign and square classes. -/
def signSquare (S : Finset (I K)) : Kˣ →* SignSquareGroup S :=
  MonoidHom.rangeRestrict (G := Kˣ) (N := TupleGroup S) (localTuple S)

theorem signSquare_surjective (S : Finset (I K)) : Function.Surjective (signSquare S) := by
  rintro ⟨y, z, hz⟩
  exact ⟨z, Subtype.ext hz⟩

theorem signSquare_one (S : Finset (I K)) (z : Kˣ) :
    signSquare S z = 1 ↔ (∀ σ : K →+* ℝ, 0 < σ z) ∧
      ∀ p : Place K, p.asIdeal ∈ S → IsSquare (emb p z) := by
  constructor
  · intro h
    have e : localTuple S z = 1 := congrArg Subtype.val h
    constructor
    · intro σ
      exact sign_eq_one_iff.mp (congrArg Units.val (congrFun (congrArg Prod.fst e) σ))
    · intro p hp
      exact (squareClass_one p z).mp (congrFun (congrArg Prod.snd e) ⟨p, hp⟩)
  · rintro ⟨hr, hp⟩
    apply Subtype.ext
    apply Prod.ext
    · funext σ
      exact Units.ext (sign_eq_one_iff.mpr (hr σ))
    · funext p
      exact (squareClass_one p.val z).mpr (hp p.val p.property)

theorem signSquare_good (S : Finset (I K)) : GoodKernel S (signSquare S) :=
  ⟨fun z hz => ((signSquare_one S z).mp hz).1, fun z hz => ((signSquare_one S z).mp hz).2⟩

#print axioms signSquareFinite
#print axioms signSquare_good
#print axioms signSquare_surjective

open Polynomial IsLocalRing

/-- This simple-root form works even in residue characteristic two. -/
theorem hensel_four {R : Type} [CommRing R] [Nontrivial R] (J : Ideal R)
    [HenselianRing R J] (a : R) (ha : a ∈ J) : IsSquare (1 + 4*a) := by
  obtain ⟨b, hb, _⟩ := HenselianRing.is_henselian (I := J) (X^2+(X-C a))
    (monic_X_pow_add (by rw [degree_X_sub_C]; norm_num)) 0
    (by simpa using ha) (by simp)
  have he : b^2 + (b-a) = 0 := by simpa [Polynomial.IsRoot] using hb
  exact ⟨1+2*b, by linear_combination -4*he⟩

theorem close_square (p : Place K) (u : K)
    (hu : p.valuation K ((u - 1) / 4) < 1) : IsSquare (emb p u) := by
  let R := p.adicCompletionIntegers K
  let : IsAdicComplete (maximalIdeal R) R :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
  let a : AtRing p := ⟨(u - 1) / 4, (at_mem p _).mpr hu.le⟩
  have hs := hensel_four (maximalIdeal R) (completeMap p a) ((complete_mem p a).mpr hu)
  have he : u = 1+4*(a : K) := by
    change u = 1+4*((u - 1) / 4)
    ring
  rw [he, map_add, map_one, map_mul, map_ofNat]
  have h := hs.map (p.adicCompletionIntegers K).subtype
  rw [map_add, map_one, map_mul, map_ofNat] at h
  exact h

theorem signSquare_open (S : Finset (I K)) : OpenAtS S (signSquare S) := by
  have ht := S.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn
  obtain ⟨t, ht⟩ := prescribe ht (fun _ => 1)
  let m := Units.mk0 (4*(t : K)) (mul_ne_zero (by norm_num) t.ne_zero)
  refine ⟨m, fun u hr hu => (signSquare_one S u).mpr ⟨hr, ?_⟩⟩
  intro p hp
  have h : p.valuation K t < 1 := (ord_lt p t).mpr (by rw [ht p hp]; exact one_pos)
  have he := hu p hp
  change p.valuation K ((u : K)-1) ≤ p.valuation K (4*(t : K)) at he
  rw [map_mul] at he
  apply close_square
  have h4 : 0 < p.valuation K 4 :=
    zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (by norm_num))
  rw [map_div₀, div_lt_one₀ h4]
  exact lt_of_le_of_lt he (by simpa only [mul_one] using mul_lt_mul_of_pos_left h h4)

#print axioms hensel_four
#print axioms signSquare_open

/-- The same finite quotient works for every admissible coefficient. -/
theorem signSquare_cover {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c) :
    TraceCover S (signSquare S) c :=
  traceCover_of_goodKernel hc (signSquare_good S)

theorem signSquare_avoidance (S : Finset (I K)) : ClassAvoidance S (signSquare S) :=
  avoidance (signSquare_surjective S) (signSquare_open S)

theorem inert_dioph {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c) :
    D2 (InertRing S c) :=
  inert_from_classes hc (signSquare_avoidance S) (signSquare_cover hc)

/-- The finite quotient and trace hypotheses are now discharged. -/
theorem park_from_ray {S : Finset (I K)} {a b : Kˣ}
    (ha : GoodOutside S a) (hb : GoodOutside S b)
    (ray : D2 (fun z _ => rayTest S a z)) :
    D2 (fun z _ => z ∈ Phi S a b) ∧ D2 (JacGraph S a b) :=
  park_from_goodKernel ha hb ray (signSquare_surjective S) (signSquare_open S)
    (signSquare_good S)

#print axioms signSquare_one
#print axioms signSquare_cover
#print axioms signSquare_avoidance
#print axioms inert_dioph
#print axioms park_from_ray

end EM18.Park
