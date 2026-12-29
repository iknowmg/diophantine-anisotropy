import UnitDio
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

variable {n : ℕ} {D a b : Vec n K → Kˣ}

def fixedFour (T : Finset (I K)) (z u v : Kˣ) :=
  Acta.badReal z u v ∨ ∃ p : Place K, p.asIdeal ∈ T ∧ IsSquare (emb p z) ∧ ¬LocalNorm p u v

theorem fixed_stable (T : Finset (I K)) {z u v l c e : Kˣ}
    (hz : signSquare T z = signSquare T l)
    (hu : signSquare T u = signSquare T c)
    (hv : signSquare T v = signSquare T e) (h : fixedFour T l c e) : fixedFour T z u v := by
  have H (x y : Kˣ) (he : signSquare T x = signSquare T y) :=
    (signSquare_one T (x/y)).mp (by rw [map_div,he,div_self'])
  rcases h with ⟨σ,hl,hc,he⟩|⟨p,hp,hs,hn⟩
  · have h1 := mul_pos ((H _ _ hz).1 σ) hl
    have h2 := mul_neg_of_pos_of_neg ((H _ _ hu).1 σ) hc
    have h3 := mul_neg_of_pos_of_neg ((H _ _ hv).1 σ) he
    rw [← map_mul,← Units.val_mul,div_mul_cancel] at h1 h2 h3
    exact Or.inl ⟨σ,h1,h2,h3⟩
  · have h1 := ((H _ _ hz).2 p hp).mul hs
    rw [← map_mul,← Units.val_mul,div_mul_cancel] at h1
    refine Or.inr ⟨p,hp,h1,?_⟩
    rintro ⟨x,y,hxy⟩
    obtain ⟨r,hr⟩ := (H _ _ hu).2 p hp
    obtain ⟨t,ht⟩ := (H _ _ hv).2 p hp
    have ea : emb p u = r*r*emb p c := by
      rw [← hr, ← map_mul, ← Units.val_mul, div_mul_cancel]
    have eb : emb p v = t*t*emb p e := by
      rw [← ht, ← map_mul, ← Units.val_mul, div_mul_cancel]
    have ht0 : t ≠ 0 := by
      intro h0
      exact ((map_ne_zero (emb p)).mpr v.ne_zero) (by rw [eb,h0,zero_mul,zero_mul])
    apply hn
    refine ⟨x/t,r*y/t,?_⟩
    rw [ea,eb] at hxy
    field_simp
    linear_combination hxy

theorem fixed_ud {T : Finset (I K)} {d : Kˣ} (hd : GoodOutside T d)
    (ht : ∀ i ∈ T, i.IsPrime ∧ i ≠ ⊥)
    (hD : Reg D) (ha : Reg a) (hb : Reg b) :
    UD (fun x => fixedFour T (D x) (a x) (b x)) := by
  let G := SignSquareGroup T
  let χ := signSquare T
  let J := {g : G × G × G // ∃ l c e, χ l = g.1 ∧ χ c = g.2.1 ∧ χ e = g.2.2 ∧ fixedFour T l c e}
  have fibre (g : G) : D2 (fun z _ => χ z = g) :=
    D2.fibres χ (square_kernel_dioph hd ht) _ (fun _ _ h e => h.trans e)
  have he (x : Vec n K) : fixedFour T (D x) (a x) (b x) ↔
      ∃ g : J, χ (D x) = g.val.1 ∧ χ (a x) = g.val.2.1 ∧ χ (b x) = g.val.2.2 := by
    constructor
    · intro h
      exact ⟨⟨(χ (D x),χ (a x),χ (b x)),D x,a x,b x,rfl,rfl,rfl,h⟩,rfl,rfl,rfl⟩
    · rintro ⟨g,h1,h2,h3⟩
      obtain ⟨l,c,e,hl,hc,he,h⟩ := g.property
      exact fixed_stable T (h1.trans hl.symm) (h2.trans hc.symm) (h3.trans he.symm) h
  simp_rw [he]
  exact UD.some _ (fun g : J => (hD.pull (fibre g.val.1)).and
    ((ha.pull (fibre g.val.2.1)).and (hb.pull (fibre g.val.2.2))))

theorem four_ud (hD : Reg D) (ha : Reg a) (hb : Reg b) :
    UD (fun x => ¬ Four (D x : K) (a x) (b x)) := by
  obtain ⟨U,hu,_⟩ := good_set (1 : Kˣ)
  obtain ⟨s,hs⟩ := fresh U
  have hs2 := (hu _ s.isPrime s.ne_bot hs).2
  obtain ⟨d,hd⟩ := s.uniformizer
  obtain ⟨T,ht,hg⟩ := good_set d
  have hs1 : (s.ord d).toAdd = 1 := by rw [hd,toAdd_ofAdd]
  have hm : s.asIdeal ∈ T := by
    by_contra h
    have e := (ht _ s.isPrime s.ne_bot h).1
    rw [places_eq] at e
    change s.ord d = 1 at e
    rw [e,toAdd_one] at hs1
    contradiction
  have out {f g : Vec n K → Kˣ} (hf : Reg f) (hgg : Reg g) :
      UD (fun x => ∃ p : Place K, p.asIdeal ∉ T ∧ IsSquare (emb p (D x)) ∧ tameWitness p (f x) (g x)) := by
    simp_rw [← marked_iff ht hs1 hs2]
    exact marked_ud ht hg s hm hD hf hgg
  have h := (fixed_ud ht hg hD ha hb).or ((out ha hb).or
    ((out hb ha).or (out (ha.neg.mul hb) ha)))
  convert h using 1
  funext x
  apply propext
  rw [Acta.four_bad]
  constructor
  · rintro (hr|⟨p,hp,hn⟩)
    · exact Or.inl (Or.inl hr)
    by_cases he : p.asIdeal ∈ T
    · exact Or.inl (Or.inr ⟨p,he,hp,hn⟩)
    right
    rcases (tame_iff p _ _ (ht _ p.isPrime p.ne_bot he).2).mp hn with h1|h2|h3
    · exact Or.inl ⟨p,he,hp,h1⟩
    · exact Or.inr (Or.inl ⟨p,he,hp,h2⟩)
    · exact Or.inr (Or.inr ⟨p,he,hp,h3⟩)
  · rintro ((hr|⟨p,_,hp,hn⟩)|⟨p,_,hp,hn⟩|⟨p,he,hp,hn⟩|⟨p,he,hp,hn⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨p,hp,hn⟩
    · exact Or.inr ⟨p,hp,tame_sound p _ _ hn⟩
    · exact Or.inr ⟨p,hp,(tame_iff p _ _ (ht _ p.isPrime p.ne_bot he).2).mpr (Or.inr (Or.inl hn))⟩
    · exact Or.inr ⟨p,hp,(tame_iff p _ _ (ht _ p.isPrime p.ne_bot he).2).mpr (Or.inr (Or.inr hn))⟩

#print axioms four_ud

end EM18.Park
