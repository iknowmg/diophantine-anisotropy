import Cover42
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
variable {G : Type} [Group G] {S : Finset (I K)} {χ : Kˣ →* G} {c z : Kˣ}

structure GoodKernel (S : Finset (I K)) (χ : Kˣ →* G) : Prop where
  positive : ∀ z : Kˣ, χ z = 1 → ∀ σ : K →+* ℝ, 0 < σ z
  square : ∀ z : Kˣ, χ z = 1 → ∀ p : Place K, p.asIdeal ∈ S →
    IsSquare (algebraMap K (p.adicCompletion K) (z : K))

section
variable {F : Type} [Field F]
def HalfAt (f : K →+* F) (c z : Kˣ) :=
  HalfTrace (Units.map f.toMonoidHom c) (Units.map f.toMonoidHom z)

omit [NumberField K] in
theorem halfAt_square [CharZero F] (f : K →+* F) (h : IsSquare (f z)) (x : F) :
    HalfAt f c z x := by
  obtain ⟨a,ha⟩ := h
  apply half_of_norm
  exact ⟨a,0,by change f z = _; simp [ha,pow_two]⟩

omit [NumberField K] in
theorem halfAt_discriminant (f : K →+* F) (x : F)
    (h : IsSquare ((x^2-1)/f c)) : HalfAt f c z x := by
  obtain ⟨a,ha⟩ := h
  have he := (div_eq_iff ((map_ne_zero f).mpr c.ne_zero)).mp ha
  refine ⟨a,0,0,?_⟩
  change x^2 - f c*a^2 - f z*(0^2 - f c*0^2) = 1
  linear_combination he
end

theorem GoodKernel.real (h : GoodKernel S χ) (hz : χ z = 1)
    (σ : K →+* ℝ) (x : ℝ) : HalfAt σ c z x :=
  halfAt_square σ (Real.isSquare_iff.mpr (h.positive z hz σ).le) x

omit [NumberField K] in
theorem halfAt_complex (σ : K →+* ℂ) (x : ℂ) : HalfAt σ c z x :=
  halfAt_square σ (Complex.isSquare _) x

abbrev FinHalf (c z : Kˣ) (p : Place K) (t : K) :=
  HalfAt (algebraMap K (p.adicCompletion K)) c z (algebraMap K (p.adicCompletion K) t)

theorem GoodKernel.exceptional (h : GoodKernel S χ) (hz : χ z = 1)
    (p : Place K) (hp : p.asIdeal ∈ S) (x : p.adicCompletion K) :
    HalfAt (algebraMap K (p.adicCompletion K)) c z x :=
  by
    let : CharZero (p.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
    exact halfAt_square _ (h.square z hz p hp) x

#print axioms GoodKernel.exceptional
#print axioms GoodKernel.real
#print axioms halfAt_complex
#print axioms halfAt_discriminant

/-- Simultaneous approximation with a common nonzero scale. -/
theorem patch_balls (A : Set (Place K)) (ha : A.Finite) (a : Place K → K) (m : Kˣ) :
    ∃ t : K, ∀ p ∈ A, p.valuation K ((t-a p)/(m : K)) ≤ 1 := by
  classical
  induction A, ha using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p A hp ha ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨y,hy,hp'⟩ := semi_split ha (Set.finite_singleton p)
      (x := (a p-t)/(m : K)) (by
        intro q hq
        have eq : q = p := hq.2
        exact (hp (eq ▸ hq.1)).elim)
    refine ⟨t + (m : K)*y, ?_⟩
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · rw [show (t + (m : K)*y - a q)/(m : K) = -((a q-t)/(m : K)-y) by
        field_simp; ring]
      exact (semi {q}).neg_mem hp' q rfl
    · rw [show (t + (m : K)*y - a q)/(m : K) = (t-a q)/(m : K) + y by
        field_simp; ring]
      exact ((q.valuation K).map_add _ _).trans (max_le (ht q hq) (hy q hq))

theorem patch_local (A : Set (Place K)) (ha : A.Finite) (P : Place K → K → Prop)
    (h : ∀ p ∈ A, ∃ a : K, ∃ m : Kˣ, ∀ t : K,
      p.valuation K ((t-a)/(m : K)) ≤ 1 → P p t) :
    ∃ t : K, ∀ p ∈ A, P p t := by
  classical
  have hh : ∀ p : Place K, ∃ a : K, ∃ m : Kˣ, p ∈ A → ∀ t : K,
      p.valuation K ((t-a)/(m : K)) ≤ 1 → P p t := by
    intro p
    by_cases hp : p ∈ A
    · obtain ⟨a,m,hm⟩ := h p hp
      exact ⟨a,m,fun _ => hm⟩
    exact ⟨0,1,fun e => (hp e).elim⟩
  choose a m hm using hh
  obtain ⟨d,hd⟩ := prescribe ha (fun p => (p.ord (m p)).toAdd)
  obtain ⟨t,ht⟩ := patch_balls A ha a d
  refine ⟨t,fun p hp => hm p hp t ?_⟩
  have he : p.valuation K ((d/(m p) : Kˣ) : K) = 1 := by
    apply (p.ord_one _).mp
    rw [map_div,div_eq_one]
    exact Multiplicative.toAdd.injective (hd p hp)
  rw [show (t-a p)/(m p : K) = (t-a p)/(d : K) * ((d/m p : Kˣ) : K) by
    rw [Units.val_div_eq_div_val]; field_simp, map_mul,he,mul_one]
  exact ht p hp

#print axioms patch_local


/-- A nontrivial zero of a diagonal form with four coefficients. -/
def QuadZero {F : Type} [Field F] (f : K →+* F) (a b d e : K) :=
  ∃ t y u v : F, (t ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) ∧
    f a*t^2 = f b*y^2 + f d*u^2 + f e*v^2

omit [NumberField K] in
theorem quad_half {F : Type} [Field F] [CharZero F] (f : K →+* F) (t : K) :
    QuadZero f (t^2-1) c z (-(z : K)*c) ↔ HalfAt f c z (f t) := by
  unfold HalfAt
  rw [half_iff_isotropic]
  simp only [QuadZero,map_sub,map_pow,map_one,map_mul,map_neg,Units.coe_map]
  simp only [mul_add,mul_neg,neg_mul,mul_assoc,sub_eq_add_neg,add_assoc]
  rfl

/-- Local-global principle for arbitrary diagonal forms, left as a hypothesis. -/
def DiagonalLG (K : Type) [Field K] [NumberField K] :=
  ∀ a b d e : K, (∀ σ : K →+* ℝ, QuadZero σ a b d e) →
    (∀ σ : K →+* ℂ, QuadZero σ a b d e) →
    (∀ p : Place K, QuadZero (algebraMap K (p.adicCompletion K)) a b d e) →
    QuadZero (RingHom.id K) a b d e

theorem GoodKernel.lift_half (h : GoodKernel S χ) (hz : χ z = 1)
    (lg : DiagonalLG K) (t : K)
    (hf : ∀ p : Place K, p.asIdeal ∉ S → FinHalf c z p t) : HalfTrace c z t := by
  have he : QuadZero (RingHom.id K) (t^2-1) c z (-(z : K)*c) := by
    apply lg
    · exact fun σ => (quad_half σ t).mpr (h.real hz σ _)
    · exact fun σ => (quad_half σ t).mpr (halfAt_complex σ _)
    · intro p
      let : CharZero (p.adicCompletion K) :=
        charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
      apply (quad_half _ t).mpr
      by_cases hp : p.asIdeal ∈ S
      · exact h.exceptional hz p hp _
      exact hf p hp
  exact (quad_half (RingHom.id K) t).mp he

#print axioms GoodKernel.lift_half


/-- The two remaining finite-place questions involve just one place at a time. -/
theorem traceCover_of_local_data (hc : GoodOutside S c) (h : GoodKernel S χ)
    (lg : DiagonalLG K)
    (split : ∀ (z : Kˣ) (p : Place K), p.asIdeal ∉ S → p.ord c = 1 →
      (2 : 𝓞 K) ∉ p.asIdeal → p ∉ locus (inert S c) z →
      ∃ a b : p.adicCompletion K, algebraMap K (p.adicCompletion K) (z : K) =
        a^2 - algebraMap K (p.adicCompletion K) (c : K)*b^2)
    (balls : ∀ (z : Kˣ) (p : Place K), p ∈ locus (inert S c) z →
      p.ord c = 1 → (2 : 𝓞 K) ∉ p.asIdeal → ∀ x : K, p.valuation K x ≤ 1 →
      ∃ a : K, ∃ m : Kˣ, ∀ t : K, p.valuation K ((t-a)/(m : K)) ≤ 1 →
        FinHalf c z p t ∧ FinHalf c z p (x-t)) :
    TraceCover S χ c := by
  intro z hz x hx
  have good (p : Place K) (hp : p.asIdeal ∉ S) :
      p.ord c = 1 ∧ (2 : 𝓞 K) ∉ p.asIdeal := by
    have e := hc p.asIdeal p.isPrime p.ne_bot hp
    rw [places_eq] at e
    exact e
  obtain ⟨t,ht⟩ := patch_local _ (finite_locus S c z)
    (fun p t => FinHalf c z p t ∧ FinHalf c z p (x-t))
    (fun p hp => balls z p hp (good p hp.2.1).1 (good p hp.2.1).2 x (hx p hp))
  have both (p : Place K) (hp : p.asIdeal ∉ S) :
      FinHalf c z p t ∧ FinHalf c z p (x-t) := by
    by_cases he : p ∈ locus (inert S c) z
    · exact ht p he
    let : CharZero (p.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
    have hn := split z p hp (good p hp).1 (good p hp).2 he
    constructor <;> apply half_of_norm <;> exact hn
  exact ⟨t,h.lift_half hz lg t (fun p hp => (both p hp).1),
    h.lift_half hz lg (x-t) (fun p hp => (both p hp).2)⟩

#print axioms traceCover_of_local_data


/-- The zero discriminant is allowed. It needs a separate lift at the next precision. -/
def ResidueOK {F : Type} [Field F] (a : F) :=
  a^2-1 = 0 ∨ ¬ IsSquare (a^2-1)

theorem residue_pair {F : Type} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (x : F) :
    ∃ a : F, ResidueOK a ∧ ResidueOK (x-a) := by
  classical
  by_contra! h
  let B := {a : F // ¬ ResidueOK a}
  have root : ∀ a : B, ∃ y : F, y^2 = a.val^2-1 ∧ y ≠ 0 := by
    intro a
    have ha := a.property
    unfold ResidueOK at ha
    push Not at ha
    obtain ⟨y,hy⟩ := ha.2
    exact ⟨y,by rw [pow_two,hy],fun e => ha.1 (by rw [hy,e,zero_mul])⟩
  choose r hr using root
  let f : B × Bool → F := fun b => b.1.val + (if b.2 then r b.1 else -r b.1)
  have prod (b : B × Bool) : f b * (2*b.1.val - f b) = 1 := by
    obtain ⟨a,i⟩ := b
    cases i <;> simp only [f,Bool.false_eq_true,ite_false,ite_true] <;>
      linear_combination -(hr a).1
  have hn (b : B × Bool) : f b ≠ 0 := fun e => by
    have he := prod b
    simp [e] at he
  have inj : Function.Injective f := by
    intro b d e
    have he := prod d
    rw [← e,← prod b] at he
    have ha : b.1 = d.1 := Subtype.ext (mul_left_cancel₀ h2
      (sub_left_injective (mul_left_cancel₀ (hn b) he.symm)))
    obtain ⟨a,i⟩ := b
    obtain ⟨a',j⟩ := d
    change a = a' at ha
    subst a'
    have ne : r a ≠ -r a := fun eq => (mul_ne_zero h2 (hr a).2) (by linear_combination eq)
    cases i <;> cases j <;> simp [f,ne,Ne.symm ne] at e ⊢
  let g : F → B × Bool := fun a =>
    if ha : ResidueOK a then (⟨x-a,h a ha⟩,true) else (⟨a,ha⟩,false)
  have hg : Function.Injective g := by
    intro a b e
    by_cases ha : ResidueOK a <;> by_cases hb : ResidueOK b <;>
      simp [g,ha,hb] at e <;> simpa using congrArg Subtype.val e
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective (inj.comp hg) 0
  exact hn (g a) ha

#print axioms residue_pair


section
variable {R F : Type} [CommRing R] [Field F]

def LiftOK (f : R →+* F) (π a : R) :=
  ¬ IsSquare (f a ^ 2 - 1) ∨ ∃ u : R, a^2-1 = π*u ∧ f u ≠ 0

theorem lift_except (f : R →+* F) (π : R) (hπ : f π = 0)
    (div : ∀ a, f a = 0 → π ∣ a) (h2 : (2 : F) ≠ 0)
    (a : R) (ha : ResidueOK (f a)) :
    ∃ b : F, ∀ t : R, f t ≠ b → LiftOK f π (a+π*t) := by
  rcases ha with ha|ha
  · obtain ⟨u,hu⟩ := div (a^2-1) (by rw [map_sub,map_pow,map_one,ha])
    have hn : f a ≠ 0 := by intro e; simp [e] at ha
    refine ⟨-f u/(2*f a),fun t ht => Or.inr ⟨u+2*a*t+π*t^2,?_,?_⟩⟩
    · linear_combination hu
    simp only [map_add,map_mul,hπ,zero_mul,add_zero,map_ofNat]
    intro he
    apply ht
    rw [eq_div_iff (mul_ne_zero h2 hn)]
    linear_combination he
  · refine ⟨0,fun t _ => Or.inl ?_⟩
    simpa [map_add,map_mul,hπ] using ha

theorem lift_pair [Finite F] (f : R →+* F) (sur : Function.Surjective f)
    (π : R) (hπ : f π = 0) (div : ∀ a, f a = 0 → π ∣ a)
    (h2 : (2 : F) ≠ 0) (x : R) :
    ∃ a : R, ∀ t : R, LiftOK f π (a+π^2*t) ∧ LiftOK f π (x-(a+π^2*t)) := by
  obtain ⟨b,hb,hb'⟩ := residue_pair h2 (f x)
  obtain ⟨a,rfl⟩ := sur b
  obtain ⟨i,hi⟩ := lift_except f π hπ div h2 a hb
  obtain ⟨j,hj⟩ := lift_except f π hπ div h2 (x-a) (by rwa [map_sub])
  have avoid : ∃ k : F, k ≠ i ∧ -k ≠ j := by
    by_cases h : -i = j
    · exact ⟨i+1,by simp,by simp [← h]⟩
    refine ⟨(i-j)/2,fun e => h ?_,fun e => h ?_⟩
    · have he := (div_eq_iff h2).mp e
      linear_combination he
    · have he := (div_eq_iff h2).mp (neg_eq_iff_eq_neg.mp e)
      linear_combination -he
  obtain ⟨k,hk,hk'⟩ := avoid
  obtain ⟨s,rfl⟩ := sur k
  refine ⟨a+π*s,fun t => ?_⟩
  rw [show a+π*s+π^2*t = a+π*(s+π*t) by ring,
      show x-(a+π*(s+π*t)) = (x-a)+π*(-(s+π*t)) by ring]
  exact ⟨hi _ (by simpa [hπ] using hk),hj _ (by simpa [hπ] using hk')⟩
end

#print axioms lift_pair

end EM18.Park
