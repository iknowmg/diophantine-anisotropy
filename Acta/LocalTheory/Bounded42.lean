import ActaBinary
open NumberField MvPolynomial IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem D2.second_unit {U : Kˣ → Prop} (h : D2 (fun z _ => U z)) :
    D2 (fun _ (x : K) => ∃ y : Kˣ, ↑y = x ∧ U y) := by
  obtain ⟨W,hw,f,hf⟩ := h
  obtain ⟨d,hd⟩ := nonsq K
  let A : MvPolynomial (Bool ⊕ Option W) K := X (.inl false)
  refine ⟨Option W,inferInstance,pairEq d (A * X (.inr none) - 1)
    (plug f A 0 fun i => .inr (some i)),?_⟩
  intro z x
  simp only [pair_zero hd,plug_eval,A,aeval_X,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,ite_false,map_zero,map_mul,map_sub,map_one,sub_eq_zero]
  constructor
  · rintro ⟨y,rfl,hy⟩
    obtain ⟨w,he⟩ := (hf y 0).mp hy
    exact ⟨fun i => Option.elim i (↑y)⁻¹ w, mul_inv_cancel₀ y.ne_zero, he⟩
  · rintro ⟨w,hw',he⟩
    let y := Units.mk0 _ (left_ne_zero_of_mul_eq_one hw')
    exact ⟨y,rfl,(hf y 0).mpr ⟨fun i => w (some i),he⟩⟩

theorem D2.two_fibres {G : Type} [Group G] [Finite G] (χ : Kˣ →* G)
    (hk : D2 (fun z _ => χ z = 1)) (U : Kˣ → Kˣ → Prop)
    (stable : ∀ a b c d, χ a = χ c → χ b = χ d → U c d → U a b) :
    D2 (fun a x => ∃ b : Kˣ, ↑b = x ∧ U a b) := by
  let B := {g : G × G // ∃ a b, χ a = g.1 ∧ χ b = g.2 ∧ U a b}
  have fibre (g : G) : D2 (fun z _ => χ z = g) :=
    D2.fibres χ hk _ (fun _ _ h e => h.trans e)
  have he (a : Kˣ) (x : K) : (∃ b : Kˣ, ↑b = x ∧ U a b) ↔
      ∃ g : B, χ a = g.val.1 ∧ ∃ b : Kˣ, ↑b = x ∧ χ b = g.val.2 := by
    constructor
    · rintro ⟨b,rfl,h⟩
      exact ⟨⟨(χ a, χ b),a,b,rfl,rfl,h⟩,rfl,b,rfl,rfl⟩
    · rintro ⟨g,ha,b,rfl,hb⟩
      obtain ⟨c,d,hc,hd,h⟩ := g.property
      exact ⟨b,rfl,stable a b c d (ha.trans hc.symm) (hb.trans hd.symm) h⟩
  simp_rw [he]
  exact D2.someFinite _ (fun g : B => (fibre g.val.1).and (fibre g.val.2).second_unit)

/-- A real obstruction or a finite obstruction in T. -/
def boundedObstruction (T : Finset (I K)) (a b : Kˣ) : Prop :=
  (∃ σ : K →+* ℝ, σ a < 0 ∧ σ b < 0) ∨
  ∃ p : Place K, p.asIdeal ∈ T ∧ ¬LocalNorm p a b

theorem bounded_dioph {T : Finset (I K)} {u : Kˣ} (hu : GoodOutside T u)
    (ht : ∀ r ∈ T, r.IsPrime ∧ r ≠ ⊥) :
    D2 (fun a x => ∃ b : Kˣ, ↑b = x ∧ boundedObstruction T a b) := by
  apply D2.two_fibres (signSquare T) (square_kernel_dioph hu ht)
  intro a b c d ha hb h
  have hc := (signSquare_one T (a / c)).mp (by rw [map_div,ha,div_self'])
  have hd := (signSquare_one T (b / d)).mp (by rw [map_div,hb,div_self'])
  rcases h with ⟨σ,hc',hd'⟩ | ⟨p,hp,hn⟩
  · left
    have e := mul_neg_of_pos_of_neg (hc.1 σ) hc'
    have f := mul_neg_of_pos_of_neg (hd.1 σ) hd'
    rw [← map_mul, ← Units.val_mul, div_mul_cancel] at e f
    exact ⟨σ,e,f⟩
  · right
    refine ⟨p,hp,?_⟩
    rintro ⟨x,y,hxy⟩
    obtain ⟨r,hr⟩ := hc.2 p hp
    obtain ⟨s,hs⟩ := hd.2 p hp
    have ea : emb p a = r*r*emb p c := by
      rw [← hr, ← map_mul, ← Units.val_mul, div_mul_cancel]
    have eb : emb p b = s*s*emb p d := by
      rw [← hs, ← map_mul, ← Units.val_mul, div_mul_cancel]
    have hs0 : s ≠ 0 := by
      intro e
      exact ((map_ne_zero (emb p)).mpr b.ne_zero) (by rw [eb,e,zero_mul,zero_mul])
    apply hn
    refine ⟨x/s,r*y/s,?_⟩
    rw [ea,eb] at hxy
    field_simp
    linear_combination hxy

#print axioms bounded_dioph
end EM18.Park
