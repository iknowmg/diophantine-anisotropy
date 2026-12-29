import EM18

namespace EM18
open NumberField
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K] in
theorem ns_at_odd (D : Ideal (𝓞 K) → LocalData K) (S : Finset (Ideal (𝓞 K)))
    {y : Kˣ} (hy : OddAt D S y) : ¬IsSquare (y : K) := by
  obtain ⟨q,_,k,hk⟩ := hy
  rintro ⟨r,hr⟩
  have hn : r ≠ 0 := by intro e; exact y.ne_zero (by simp [hr,e])
  have he : y = Units.mk0 r hn * Units.mk0 r hn := Units.ext hr
  rw [he,map_mul,toAdd_mul] at hk
  omega

omit [NumberField K] in
theorem separated_of_two_places (D : Ideal (𝓞 K) → LocalData K)
    {S : Finset (Ideal (𝓞 K))} {a b : Kˣ} {p q : Ideal (𝓞 K)}
    (hp : p ∈ S) (hq : q ∈ S)
    (ha : Odd ((D p).v a).toAdd) (hb : Odd ((D q).v b).toAdd)
    (hbp : (D p).v b = 1) :
    ∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt D S y := by
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨p,hp,ha⟩
  · exact ⟨q,hq,hb⟩
  · exact ⟨p,hp,by rw [map_mul,hbp,mul_one]; exact ha⟩

theorem independent (D : Ideal (𝓞 K) → LocalData K) (S : Finset (Ideal (𝓞 K)))
    {x a b : Kˣ} (hx : ¬IsSquare x) (even : ¬OddAt D S x)
    (sep : ∀ y ∈ ({a,b,a*b} : Set Kˣ), OddAt D S y) :
    ∀ y ∈ ({x,a,b,a*b,x*a,x*b,x*(a*b)} : Set Kˣ), ¬IsSquare (y : K) := by
  have aux : ∀ y ∈ ({a,b,a*b} : Set Kˣ), ¬IsSquare (↑(x*y) : K) := by
    intro y hy
    obtain ⟨q,hq,k,hk⟩ := sep y hy
    have hn : ¬Odd ((D q).v x).toAdd := fun h => even ⟨q,hq,h⟩
    apply ns_at_odd D S
    refine ⟨q,hq,?_⟩
    rw [map_mul,toAdd_mul]
    obtain ⟨m, hm⟩ := Int.not_odd_iff_even.mp hn
    exact ⟨m+k, by omega⟩
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rintro ⟨r,hr⟩
    have hn : r ≠ 0 := by intro e; exact y.ne_zero (by simp [hr,e])
    exact hx ⟨Units.mk0 r hn,Units.ext hr⟩
  · exact ns_at_odd D S (sep _ (by simp))
  · exact ns_at_odd D S (sep _ (by simp))
  · exact ns_at_odd D S (sep _ (by simp))
  · exact aux _ (by simp)
  · exact aux _ (by simp)
  · exact aux _ (by simp)
end EM18
