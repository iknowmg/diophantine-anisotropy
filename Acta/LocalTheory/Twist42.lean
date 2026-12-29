import Trace42
import Split42
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem D2.someFinite {ι : Type} [Finite ι] (R : ι → Kˣ → K → Prop)
    (h : ∀ i, D2 (R i)) : D2 (fun z x => ∃ i, R i z x) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ F : Finset ι, D2 (fun z x => ∃ i ∈ F, R i z x) by
    simpa using this Finset.univ
  intro F
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Empty,inferInstance,1,?_⟩
    simp
  | @insert i F _ ih =>
    simp only [Finset.exists_mem_insert]
    exact (h i).or ih

theorem finite_locus (S : Finset (I K)) (c z : Kˣ) :
    (locus (inert S c) z).Finite :=
  ((finite_support z).preimage HeightOneSpectrum.asIdeal_injective.injOn).subset
    (fun _ hp => hp.1)

theorem unchanged {S : Finset (I K)} {c z d : Kˣ} {p : Place K}
    (hd : p.ord d = 1) :
    p ∈ locus (inert S c) (z*d) ↔ p ∈ locus (inert S c) z := by
  change (_ ∧ _ ∧ Odd ((places K p.asIdeal).v (z*d)).toAdd) ∧ _ ↔
    (_ ∧ _ ∧ Odd ((places K p.asIdeal).v z).toAdd) ∧ _
  have he : (places K p.asIdeal).v d = 1 := by rw [places_eq]; exact hd
  rw [map_mul,he,mul_one]

/-- At each prime outside S at most one multiplier may be a nonunit. -/
def Separated (S : Finset (I K)) (d : Bool → Bool → Kˣ) :=
  ∀ p : Place K, p.asIdeal ∉ S → ∀ i j k l : Bool,
    (i,j) ≠ (k,l) → p.ord (d i j) = 1 ∨ p.ord (d k l) = 1

def testRow (c : Kˣ) (d : Bool → Kˣ) :=
  plusRel (fun z => traces c (z*d true)) (fun z => traces c (z*d false))


theorem row_sound {S : Finset (I K)} {c z : Kˣ} (hc : GoodOutside S c)
    {d : Bool → Bool → Kˣ} (hd : Separated S d) {x : K}
    (h : ∀ i, testRow c (d i) z x) : InertRing S c z x := by
  intro p hp
  have good : ∃ i, ∀ j, p.ord (d i j) = 1 := by
    by_cases h0 : ∀ j, p.ord (d false j) = 1
    · exact ⟨false,h0⟩
    push Not at h0
    obtain ⟨j,hj⟩ := h0
    exact ⟨true,fun k => (hd p hp.2.1 false j true k (by simp)).resolve_left hj⟩
  obtain ⟨i,hi⟩ := good
  obtain ⟨t,ht,hu⟩ := h i
  have h2 := traces_integral hc ht p ((unchanged (hi true)).mpr hp)
  have h3 := traces_integral hc hu p ((unchanged (hi false)).mpr hp)
  simpa only [sub_add_cancel] using
    ((p.valuation K).map_add (x-t) t).trans (max_le h3 h2)

theorem row_complete {S : Finset (I K)} {c z : Kˣ}
    {d : Bool → Bool → Kˣ} (hd : Separated S d)
    (cover : ∀ i j x, InertRing S c (z*d i j) x → traces c (z*d i j) x)
    {x : K} (hx : InertRing S c z x) (i : Bool) : testRow c (d i) z x := by
  have he : x ∈ semi (locus (inert S c) (z*d i true) ∩ locus (inert S c) (z*d i false)) := by
    intro p hp
    apply hx p
    rcases hd p hp.1.2.1 i true i false (by simp) with e|e
    · exact (unchanged e).mp hp.1
    · exact (unchanged e).mp hp.2
  obtain ⟨t,h1,h2⟩ := semi_split (finite_locus _ _ _) (finite_locus _ _ _) he
  exact ⟨t,cover i true _ h1,cover i false _ h2⟩


/-- Only trace representation at the chosen twists is needed. The index need
not be computable from z, nor are its fibres required to be Diophantine. -/
theorem inert_dioph_of_twists {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c)
    {ι : Type} [Finite ι] (d : ι → Bool → Bool → Kˣ)
    (hd : ∀ k, Separated S (d k))
    (cover : ∀ z : Kˣ, ∃ k, ∀ i j x, InertRing S c (z*d k i j) x →
      traces c (z*d k i j) x) : D2 (InertRing S c) := by
  have he : InertRing S c = fun z x => ∃ k, ∀ i, testRow c (d k i) z x := by
    funext z x
    apply propext
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := cover z
      exact ⟨k,row_complete (hd k) hk hx⟩
    · rintro ⟨k,hk⟩
      exact row_sound hc (hd k) hk
  rw [he]
  have ht : D2 (traces c) := (half_dioph c).plus (half_dioph c)
  exact D2.someFinite (fun k z x => ∀ i, testRow c (d k i) z x) fun k =>
    D2.allFinite (fun i => testRow c (d k i)) fun i =>
      (ht.twist (d k i true)).plus (ht.twist (d k i false))

#print axioms inert_dioph_of_twists
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem finite_bad (d : Kˣ) : {p : Place K | p.ord d ≠ 1}.Finite := by
  obtain ⟨T,hT⟩ := reduction_data (model K) d
  apply (T.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset
  intro p hp
  by_contra ht
  have he := (hT p.asIdeal ht p.isPrime p.ne_bot).1
  rw [places_eq] at he
  exact hp he

/-- Choose arbitrarily many representatives with pairwise disjoint bad
support away from S by repeated finite avoidance. -/
theorem disjoint_reps {S : Finset (I K)} (U : Kˣ → Prop)
    (avoid : ∀ F : Set (Place K), F.Finite → ∃ d, U d ∧
      ∀ p ∈ F, p.asIdeal ∉ S → p.ord d = 1)
    {α : Type} [Finite α] :
    ∃ d : α → Kˣ, (∀ i, U (d i)) ∧ ∀ p : Place K, p.asIdeal ∉ S →
      ∀ i j, i ≠ j → p.ord (d i) = 1 ∨ p.ord (d j) = 1 := by
  classical
  let := Fintype.ofFinite α
  suffices ∀ T : Finset α, ∃ d : α → Kˣ, (∀ i ∈ T, U (d i)) ∧
      ∀ p : Place K, p.asIdeal ∉ S → ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        p.ord (d i) = 1 ∨ p.ord (d j) = 1 by
    simpa using this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨d,hd,hs⟩ := ih
    obtain ⟨e,he,havoid⟩ := avoid _ (T.finite_toSet.biUnion (fun i _ => finite_bad (d i)))
    refine ⟨Function.update d a e,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simpa using he
      · rw [Function.update_of_ne (show i ≠ a by grind)]
        exact hd i hi
    intro p hp i hi j hj hij
    have hg : ∀ k ∈ T, p.ord e = 1 ∨ p.ord (d k) = 1 := by
      intro k hk
      apply or_iff_not_imp_right.mpr
      exact fun h => havoid p (Set.mem_iUnion₂.mpr ⟨k,hk,h⟩) hp
    by_cases hia : i = a
    · subst i
      rw [Function.update_self,Function.update_of_ne (Ne.symm hij)]
      exact hg j (by grind)
    rw [Function.update_of_ne hia]
    by_cases hja : j = a
    · subst j
      rw [Function.update_self]
      exact (hg i (by grind)).symm
    rw [Function.update_of_ne hja]
    exact hs p hp i (by grind) j (by grind) hij
end EM18.Park

namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
variable {G : Type} [Group G] [Finite G]

/-- Approximation in the finite quotient of local classes at exceptional places. -/
def ClassAvoidance (S : Finset (I K)) (χ : Kˣ →* G) :=
  ∀ g : G, ∀ F : Set (Place K), F.Finite → ∃ d : Kˣ, χ d = g ∧
    ∀ p ∈ F, p.asIdeal ∉ S → p.ord d = 1

/-- Arithmetic representation, required only on the identity class. -/
def TraceCover (S : Finset (I K)) (χ : Kˣ →* G) (c : Kˣ) :=
  ∀ w : Kˣ, χ w = 1 → ∀ x : K, InertRing S c w x → traces c w x

theorem inert_from_classes {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c)
    {χ : Kˣ →* G} (avoid : ClassAvoidance S χ) (cover : TraceCover S χ c) :
    D2 (InertRing S c) := by
  classical
  choose d hd hs using fun g : G =>
    disjoint_reps (α := Bool × Bool) (S := S) (fun u => χ u = g) (avoid g)
  apply inert_dioph_of_twists hc (fun g i j => d g (i,j))
  · exact fun g p hp i j k l => hs g p hp (i,j) (k,l)
  · intro z
    refine ⟨(χ z)⁻¹,fun i j => cover _ ?_⟩
    rw [map_mul,hd,mul_inv_cancel]

theorem park_from_traces {S : Finset (I K)} {a b : Kˣ}
    (ha : GoodOutside S a) (hb : GoodOutside S b)
    (ray : D2 (fun z _ => rayTest S a z))
    {χ : Kˣ →* G} (avoid : ClassAvoidance S χ)
    (cover : ∀ c : Kˣ, GoodOutside S c → TraceCover S χ c) :
    D2 (fun z _ => z ∈ Phi S a b) ∧ D2 (JacGraph S a b) :=
  park_reduction ha hb ray (inert_from_classes ha avoid (cover a ha))
    (inert_from_classes hb avoid (cover b hb))

#print axioms park_from_traces
end EM18.Park
