import Bounded42
open NumberField IsDedekindDomain
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K] (p : Place K)

theorem local_swap_aux (a b : Kˣ) (h : LocalNorm p a b) : LocalNorm p b a := by
  obtain ⟨x,y,hxy⟩ := h
  by_cases hy : y = 0
  · apply norm_square_left
    exact ⟨x,by simpa [hy,pow_two] using hxy⟩
  refine ⟨x/y,1/y,?_⟩
  rw [hxy]
  field_simp
  ring

theorem local_swap (a b : Kˣ) : LocalNorm p a b ↔ LocalNorm p b a :=
  ⟨local_swap_aux p a b,local_swap_aux p b a⟩

theorem local_twist (a b : Kˣ) : LocalNorm p a b ↔ LocalNorm p a (-a*b) := by
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨emb p a*y,x,?_⟩
    rw [Units.val_mul,Units.val_neg,map_mul,map_neg,h]
    ring
  · rintro ⟨x,y,h⟩
    have ha := (map_ne_zero (emb p)).mpr a.ne_zero
    rw [Units.val_mul,Units.val_neg,map_mul,map_neg] at h
    refine ⟨y,x/emb p a,?_⟩
    field_simp
    linear_combination -h

/-- A square multiple is a nonsquare residue unit and the second input has odd order. -/
def tameWitness (a b : Kˣ) : Prop :=
  ∃ t : Kˣ, p.ord (a*t^2) = 1 ∧ ¬ IsSquare (p.ac (a*t^2) : p.Res) ∧ Odd (p.ord b).toAdd

theorem local_scale (a b t : Kˣ) : LocalNorm p (a*t^2) b ↔ LocalNorm p a b := by
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨x,emb p t*y,?_⟩
    rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow] at h
    rw [h]; ring
  · rintro ⟨x,y,h⟩
    have ht := (map_ne_zero (emb p)).mpr t.ne_zero
    refine ⟨x,y/emb p t,?_⟩
    rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,h]
    field_simp

theorem tame_sound (a b : Kˣ) (h : tameWitness p a b) : ¬LocalNorm p a b := by
  obtain ⟨t,ht,hn,ho⟩ := h
  exact fun e => no_local_norm p _ _ ht hn ho ((local_scale p a b t).mpr e)

theorem tame_even (a b : Kˣ) (h2 : (2 : 𝓞 K) ∉ p.asIdeal)
    (he : Even (p.ord a).toAdd) (hn : ¬LocalNorm p a b) : tameWitness p a b := by
  obtain ⟨π,hπ⟩ := p.uniformizer
  obtain ⟨k,hk⟩ := he
  let t := π ^ (-k)
  have ht : p.ord (a*t^2) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [t,map_mul,map_zpow,hπ,pow_two,toAdd_mul,toAdd_zpow,toAdd_ofAdd,toAdd_one,hk]
    ring
  have hh : p ∈ locus (inert ∅ (a*t^2)) b := by
    by_contra h
    exact hn ((local_scale p a b t).mp (split_local (S := ∅) (p := p) (by simp) ht h2 h))
  obtain ⟨⟨_,_,ho⟩,_,hs⟩ := hh
  rw [places_eq] at ho hs
  exact ⟨t,ht,hs,ho⟩

theorem tame_iff (a b : Kˣ) (h2 : (2 : 𝓞 K) ∉ p.asIdeal) :
    ¬LocalNorm p a b ↔ tameWitness p a b ∨ tameWitness p b a ∨ tameWitness p (-a*b) a := by
  constructor
  · intro hn
    by_cases ha : Even (p.ord a).toAdd
    · exact Or.inl (tame_even p a b h2 ha hn)
    by_cases hb : Even (p.ord b).toAdd
    · exact Or.inr (Or.inl (tame_even p b a h2 hb (mt (local_swap p a b).mpr hn)))
    right; right
    apply tame_even p _ _ h2 _ (mt ((local_twist p a b).trans (local_swap p a _)).mpr hn)
    have hu : p.ord (-1) = 1 := (p.ord_one _).mpr (by simp)
    rw [← neg_one_mul a,map_mul (p.ord),map_mul (p.ord),hu,one_mul,toAdd_mul]
    obtain ⟨i,hi⟩ := Int.not_even_iff_odd.mp ha
    obtain ⟨j,hj⟩ := Int.not_even_iff_odd.mp hb
    exact ⟨i+j+1,by omega⟩
  · rintro (h|h|h) he
    · exact tame_sound p a b h he
    · exact tame_sound p b a h ((local_swap p a b).mp he)
    · exact tame_sound p _ _ h ((local_swap p a _).mp ((local_twist p a b).mp he))

#print axioms tame_iff
end EM18.Park
