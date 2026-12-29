import Lift42
import Nyll.ValuedFieldTheory.Valuation.ValuedAdicComplete
import Mathlib.RingTheory.Henselian
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
open NumberField IsDedekindDomain Polynomial IsLocalRing
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]
attribute [local instance] resField resFinite

theorem discr_nonsquare {F : Type} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    {d : F} (hd : d ≠ 0) : ∃ a : F, ¬IsSquare (a^2-d) := by
  classical
  by_contra! h
  choose r hr using h
  let g (a : F) := a + r a
  have prod (a : F) : g a * (2*a - g a) = d := by
    unfold g
    linear_combination hr a
  have hn (a : F) : g a ≠ 0 := fun e => hd (by rw [← prod a,e,zero_mul])
  have inj : Function.Injective g := by
    intro a b e
    have he := prod b
    rw [← e,← prod a] at he
    exact mul_left_cancel₀ h2 (sub_left_injective (mul_left_cancel₀ (hn a) he.symm))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj 0
  exact hn a ha

theorem nonsq_mul {F : Type} [Field F] [Finite F] {a b : F}
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) : IsSquare (a*b) := by
  classical
  let := Fintype.ofFinite F
  have hn : a*b ≠ 0 := mul_ne_zero (fun e => ha (e.symm ▸ IsSquare.zero))
    (fun e => hb (e.symm ▸ IsSquare.zero))
  rw [← quadraticChar_one_iff_isSquare hn,map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr ha,
      quadraticChar_neg_one_iff_not_isSquare.mpr hb,neg_one_mul,neg_neg]

theorem hensel_sq {R : Type} [CommRing R] (I : Ideal R) [HenselianRing R I]
    (x a : R) (h : a^2-x ∈ I) (hu : IsUnit (2*a)) : IsSquare x := by
  obtain ⟨b,hb,_⟩ := HenselianRing.is_henselian (I := I) (X^2-C x)
    (monic_X_pow_sub_C x (by decide : (2 : ℕ) ≠ 0)) a
    (by simpa using h) (by
      apply IsUnit.map
      simpa [derivative_X_pow,one_add_one_eq_two] using hu)
  refine ⟨b,?_⟩
  symm
  simpa [Polynomial.IsRoot,sub_eq_zero,pow_two] using hb

variable (p : Place K)
abbrev emb := algebraMap K (p.adicCompletion K)

def completeMap : AtRing p →+* p.adicCompletionIntegers K :=
  ((emb p).comp (AtRing p).subtype).codRestrict (p.adicCompletionIntegers K)
    (fun x => by
      change Valued.v ((x : K) : p.adicCompletion K) ≤ 1
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact x.property p rfl)

theorem complete_mem (a : AtRing p) :
    completeMap p a ∈ maximalIdeal (p.adicCompletionIntegers K) ↔
      p.valuation K (a : K) < 1 := by
  refine (Valuation.mem_maximalIdeal_iff (p.adicCompletion K) Valued.v (a := completeMap p a)).trans ?_
  change Valued.v ((a : K) : p.adicCompletion K) < 1 ↔ _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

variable {p} (f : AtRing p →+* p.Res) (sur : Function.Surjective f)
    (ker : ∀ a : AtRing p, f a = 0 ↔ p.valuation K (a : K) < 1)
    (h2 : (2 : p.Res) ≠ 0)
include sur ker h2 in
theorem lift_square (x : AtRing p) (hn : f x ≠ 0) (hs : IsSquare (f x)) :
    IsSquare (emb p x) := by
  let R := p.adicCompletionIntegers K
  let : IsAdicComplete (maximalIdeal R) R :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
  obtain ⟨b,hb⟩ := hs
  obtain ⟨a,rfl⟩ := sur b
  have ha : f a ≠ 0 := by intro e; simp [e] at hb; exact hn hb
  have hh : IsSquare (completeMap p x) := by
    apply hensel_sq (maximalIdeal R) _ (completeMap p a)
    · rw [← map_pow,← map_sub,complete_mem,← ker,map_sub,map_pow,hb,pow_two,sub_self]
    · rw [← notMem_maximalIdeal,← map_ofNat (completeMap p) 2,← map_mul,
        complete_mem,← ker,map_mul,map_ofNat]
      exact mul_ne_zero h2 ha
  exact hh.map (p.adicCompletionIntegers K).subtype

include ker in
theorem red_unit (a : AtRing p) : f a ≠ 0 ↔ p.valuation K (a : K) = 1 := by
  rw [Ne,ker,not_lt]
  exact ⟨fun h => le_antisymm (a.property p rfl) h,fun h => h.ge⟩

include sur ker h2 in
theorem lift_ratio {a b : AtRing p} (ha : ¬IsSquare (f a)) (hb : ¬IsSquare (f b)) :
    IsSquare (emb p a / emb p b) := by
  have hn : f b ≠ 0 := by intro e; exact hb (by rw [e]; exact IsSquare.zero)
  have hm : f a ≠ 0 := by intro e; exact ha (by rw [e]; exact IsSquare.zero)
  have he := lift_square f sur ker h2 (a*b) (by rw [map_mul]; exact mul_ne_zero hm hn)
    (by rw [map_mul]; exact nonsq_mul ha hb)
  change IsSquare (emb p ((a : K)*b)) at he
  rw [map_mul] at he
  have hbn : emb p b ≠ 0 := (_root_.map_ne_zero _).mpr (by
    intro e
    exact hn (by rw [show b = 0 from Subtype.ext e,map_zero]))
  rw [show emb p a / emb p b = emb p a * emb p b / (emb p b * emb p b) by field_simp]
  exact he.div ⟨_,rfl⟩

include sur ker h2 in
theorem norm_unit (b d : AtRing p) (hb : f b ≠ 0) (hd : f d ≠ 0) :
    ∃ x y : p.adicCompletion K, emb p d = x^2 - emb p b*y^2 := by
  let : CharZero (p.adicCompletion K) :=
    charZero_of_injective_algebraMap (emb p).injective
  by_cases hs : IsSquare (f b)
  · obtain ⟨r,hr⟩ := lift_square f sur ker h2 b hb hs
    have hn : r ≠ 0 := by
      intro e
      rw [e,zero_mul] at hr
      have he := (map_eq_zero_iff _ (emb p).injective).mp hr
      exact hb (by rw [show b = 0 from Subtype.ext he,map_zero])
    refine ⟨(emb p d+1)/2,(emb p d-1)/(2*r),?_⟩
    rw [hr]
    field_simp
    ring
  obtain ⟨x,hx⟩ := discr_nonsquare h2 hd
  obtain ⟨a,rfl⟩ := sur x
  have hn : ¬IsSquare (f (a^2-d)) := by rwa [map_sub,map_pow]
  obtain ⟨y,hy⟩ := lift_ratio f sur ker h2 hn hs
  have hb' : emb p b ≠ 0 := (_root_.map_ne_zero _).mpr (by
    intro e
    exact hb (by rw [show b = 0 from Subtype.ext e,map_zero]))
  change emb p ((a : K)^2-d) / emb p b = y*y at hy
  rw [map_sub,map_pow,div_eq_iff hb'] at hy
  exact ⟨emb p a,y,by linear_combination -hy⟩

def LocalNorm (p : Place K) (c z : Kˣ) :=
  ∃ x y : p.adicCompletion K, emb p z = x^2 - emb p c*y^2

def atUnit (c : Kˣ) (hc : p.ord c = 1) : AtRing p :=
  ⟨c,(at_mem p _).mpr ((p.ord_one _).mp hc).le⟩

include sur ker h2 in
theorem even_norm (c z : Kˣ) (hc : p.ord c = 1) (hz : Even (p.ord z).toAdd) :
    LocalNorm p c z := by
  obtain ⟨w,hw⟩ := p.uniformizer
  obtain ⟨k,hk⟩ := hz
  let t := w^k
  have hd : p.ord (z/t^2) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [t,_root_.map_div,map_pow,map_zpow,hw,toAdd_div,toAdd_pow,toAdd_zpow,
      toAdd_ofAdd,toAdd_one,hk]
    simp
    omega
  obtain ⟨x,y,h⟩ := norm_unit f sur ker h2 (atUnit c hc) (atUnit _ hd)
    ((red_unit f ker _).mpr ((p.ord_one _).mp hc))
    ((red_unit f ker _).mpr ((p.ord_one _).mp hd))
  change emb p ((z/t^2 : Kˣ) : K) = x^2 - emb p c*y^2 at h
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,_root_.map_div₀,map_pow,
    div_eq_iff (pow_ne_zero 2 ((_root_.map_ne_zero _).mpr t.ne_zero))] at h
  exact ⟨x*emb p t,y*emb p t,by rw [h]; ring⟩

theorem norm_square_left (c z : Kˣ) (hs : IsSquare (emb p c)) : LocalNorm p c z := by
  let : CharZero (p.adicCompletion K) :=
    charZero_of_injective_algebraMap (emb p).injective
  obtain ⟨r,hr⟩ := hs
  have hn : r ≠ 0 := by
    intro e
    exact ((_root_.map_ne_zero (emb p)).mpr c.ne_zero) (by rw [hr,e,zero_mul])
  refine ⟨(emb p z+1)/2,(emb p z-1)/(2*r),?_⟩
  rw [hr]
  field_simp
  ring

include ker in
theorem red_square (c : Kˣ) (hc : p.ord c = 1) (hs : IsSquare (p.ac c : p.Res)) :
    IsSquare (f (atUnit c hc)) := by
  obtain ⟨r,hr⟩ := hs
  have hn : r ≠ 0 := fun e => (p.ac c).ne_zero (by rw [hr,e,zero_mul])
  obtain ⟨u,hu,he⟩ := p.data.lift (Units.mk0 r hn)
  change p.ord u = 1 at hu
  change p.ac u = Units.mk0 r hn at he
  have ho : OneMod (places K p.asIdeal) (c/u^2) := by
    rw [places_eq]
    change p.ord (c/u^2) = 1 ∧ p.ac (c/u^2) = 1
    rw [_root_.map_div,map_pow,hc,hu,one_pow,div_one,_root_.map_div,map_pow,he,div_eq_one]
    exact ⟨rfl,Units.ext (by rw [Units.val_pow_eq_pow_val,pow_two]; exact hr)⟩
  have hv := (oneMod_iff p _).mp ho
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,div_sub_one (pow_ne_zero 2 u.ne_zero),
    _root_.map_div₀,map_pow,(p.ord_one _).mp hu,one_pow,div_one] at hv
  have ht := (ker (atUnit c hc - atUnit u hu ^ 2)).mpr hv
  rw [map_sub,map_pow,sub_eq_zero] at ht
  exact ⟨_,ht.trans (pow_two _)⟩

theorem two_res (h : (2 : 𝓞 K) ∉ p.asIdeal) : (2 : p.Res) ≠ 0 := by
  simpa only [map_ofNat] using (mt Ideal.Quotient.eq_zero_iff_mem.mp h :
    Ideal.Quotient.mk p.asIdeal 2 ≠ 0)

theorem split_local {S : Finset (I K)} {c z : Kˣ} (hs : p.asIdeal ∉ S)
    (hc : p.ord c = 1) (ht : (2 : 𝓞 K) ∉ p.asIdeal)
    (ho : p ∉ locus (inert S c) z) : LocalNorm p c z := by
  obtain ⟨f,sur,ker⟩ := residue_map p
  by_cases he : Even (p.ord z).toAdd
  · exact even_norm f sur ker (two_res ht) c z hc he
  have ha : IsSquare (p.ac c : p.Res) := by
    by_contra hn
    apply ho
    refine ⟨⟨p.isPrime,p.ne_bot,?_⟩,hs,?_⟩
    · rw [places_eq]
      exact Int.not_even_iff_odd.mp he
    · rw [places_eq]; exact hn
  exact norm_square_left c z (lift_square f sur ker (two_res ht) (atUnit c hc)
    ((red_unit f ker _).mpr ((p.ord_one _).mp hc)) (red_square f ker c hc ha))

include sur ker h2 in
theorem lift_local {c z : Kˣ} (hc : p.ord c = 1) (hz : Odd (p.ord z).toAdd)
    (π : AtRing p) (w : Kˣ) (e : (π : K) = w) (hw : p.ord w = Multiplicative.ofAdd 1)
    (a : AtRing p) (ha : LiftOK f π a) : FinHalf c z p a := by
  let : CharZero (p.adicCompletion K) :=
    charZero_of_injective_algebraMap (emb p).injective
  by_cases hs : IsSquare (f (atUnit c hc))
  · have hn := norm_square_left c z (lift_square f sur ker h2 (atUnit c hc)
      ((red_unit f ker _).mpr ((p.ord_one _).mp hc)) hs)
    apply half_of_norm
    exact hn
  rcases ha with ha|⟨u,hu,hn⟩
  · apply halfAt_discriminant
    have hh := lift_ratio f sur ker h2 (a := a^2-1) (by rwa [map_sub,map_pow,map_one]) hs
    change IsSquare (emb p ((a : K)^2-1) / emb p c) at hh
    rw [map_sub,map_pow,map_one] at hh
    exact hh
  have hv := (red_unit f ker u).mp hn
  have un : (u : K) ≠ 0 := by intro h; simp [h] at hv
  let v := Units.mk0 _ un
  have hvo : p.ord v = 1 := (p.ord_one _).mpr hv
  have he : Even (p.ord (w*v/z)).toAdd := by
    rw [_root_.map_div,map_mul,hw,hvo,mul_one,toAdd_div,toAdd_ofAdd]
    obtain ⟨n,hn'⟩ := hz
    exact ⟨-n,by omega⟩
  obtain ⟨x,y,h⟩ := even_norm f sur ker h2 c (w*v/z) hc he
  rw [Units.val_div_eq_div_val,Units.val_mul,map_div₀,map_mul,
    div_eq_iff ((_root_.map_ne_zero _).mpr z.ne_zero)] at h
  have h' : (a : K)^2-1 = (π : K)*(u : K) := congrArg Subtype.val hu
  rw [e] at h'
  have ee := congrArg (emb p) h'
  rw [map_sub,map_pow,map_one,map_mul] at ee
  refine ⟨0,x,y,?_⟩
  change emb p a ^ 2 - emb p c*0^2 - emb p z*(x^2-emb p c*y^2) = 1
  change emb p w * emb p u = _ at h
  linear_combination ee + h

#print axioms lift_square
#print axioms split_local
#print axioms lift_local

/-- The finite-place norm and lifting conditions are discharged by Hensel's lemma.
The diagonal local-global principle remains explicit. -/
theorem traceCover_of_diagonalLG {G : Type} [Group G] {χ : Kˣ →* G}
    {S : Finset (I K)} {c : Kˣ} (hc : GoodOutside S c) (h : GoodKernel S χ)
    (lg : DiagonalLG K) : TraceCover S χ c := by
  apply traceCover_of_lifting hc h lg
  · intro z q hs hu ht ho
    exact split_local hs hu ht ho
  · intro z q hq hu ht g sg kg π w e hw a ha
    have hz := hq.1.2.2
    rw [places_eq] at hz
    exact lift_local g sg kg (two_res ht) hu hz π w e hw a ha

#print axioms hensel_sq
#print axioms norm_unit
#print axioms even_norm
#print axioms traceCover_of_diagonalLG
end EM18.Park
