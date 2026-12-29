import Ray42
open NumberField IsDedekindDomain
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

/-- Additive decomposition for two finite intersections of valuation rings. -/
theorem semi_split {A B : Set (Place K)} (ha : A.Finite) (hb : B.Finite)
    {x : K} (hx : x ∈ semi (A ∩ B)) :
    ∃ y : K, y ∈ semi A ∧ x-y ∈ semi B := by
  classical
  by_cases hz : x = 0
  · exact ⟨0,(semi A).zero_mem,by simp [hz]⟩
  by_cases he : A = ∅
  · exact ⟨x,by intro p hp; simp [he] at hp,by simp⟩
  let u := Units.mk0 x hz
  obtain ⟨t,ht⟩ := prescribe (ha.union hb) (fun p =>
    if p ∈ A then 1 + max (p.ord u).toAdd (-(p.ord u).toAdd) else -(1 + max (p.ord u).toAdd (-(p.ord u).toAdd)))
  have va : ∀ p ∈ A, p.valuation K (1 + (t : K)) = 1 := by
    intro p hp
    have hl : p.valuation K t < 1 := by
      rw [ord_lt,ht p (Or.inl hp),ite_eq_left hp]
      omega
    rw [(p.valuation K).map_add_eq_of_lt_left,map_one]
    simpa using hl
  obtain ⟨p,hp⟩ := Set.nonempty_iff_ne_empty.mpr he
  have hn : 1 + (t : K) ≠ 0 := by
    intro e
    have h := va p hp
    simp [e] at h
  refine ⟨x * ↑t / (1 + (t : K)),?_,?_⟩
  · intro q hq
    rw [map_div₀,va q hq,div_one]
    change q.valuation K (↑(u*t) : K) ≤ 1
    rw [ord_le,map_mul,toAdd_mul,ht q (Or.inl hq),ite_eq_left hq]
    omega
  · rw [show x - x * ↑t / (1 + (t : K)) = x / (1 + (t : K)) by field_simp; ring]
    intro q hq
    rw [map_div₀]
    by_cases h : q ∈ A
    · rw [va q h,div_one]
      exact hx q ⟨h,hq⟩
    have hl : 1 < q.valuation K t := by
      rw [← not_le,ord_le,ht q (Or.inr hq),ite_eq_right h]
      omega
    rw [(q.valuation K).map_add_eq_of_lt_right (by simpa using hl),← map_div₀]
    rw [show x / (t : K) = (↑(u/t) : K) by simp [u]]
    rw [ord_le,map_div,toAdd_div,ht q (Or.inr hq),ite_eq_right h]
    omega
end EM18.Park
