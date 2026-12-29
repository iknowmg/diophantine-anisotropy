import FourLocal
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 450000 in
theorem sq_near (p s : Place K) (hp : p ≠ s) (D : Kˣ) (hs : IsSquare (emb p D)) :
    ∃ x : K, p.valuation K ((D : K)*x^2-1) < 1 ∧ s.valuation K ((D : K)*x^2-1) ≤ 1 := by
  classical
  obtain ⟨z,hz⟩ := hs
  have hn : z ≠ 0 := by intro e; exact ((map_ne_zero (emb p)).mpr D.ne_zero) (by rw [hz,e,zero_mul])
  obtain ⟨π,hπ⟩ := p.uniformizer
  let g : p.adicCompletion K → p.adicCompletion K := fun t => (emb p D*t^2-1)/emb p π
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨a,ha⟩ := (p.denseRange_algebraMap K).exists_mem_open
    ((Valued.isOpen_valuationSubring _).preimage hg)
    ⟨z⁻¹,by
      change Valued.v (g z⁻¹) ≤ 1
      have e : g z⁻¹ = 0 := by unfold g; rw [hz,← pow_two,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 hn)]; simp
      simp [e]⟩
  have he : p.valuation K (((D : K)*a^2-1)/π) ≤ 1 := by
    have ev (w : K) : Valued.v (emb p w) = p.valuation K w :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p w
    rw [← ev]
    rw [map_div₀ (emb p),map_sub (emb p),map_mul (emb p),map_pow (emb p),map_one (emb p)]
    exact ha
  rw [map_div₀,div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr π.ne_zero))] at he
  have hπ' := (ord_lt p π).mpr (by rw [hπ]; exact one_pos)
  have he' := he.trans_lt hπ'
  have hu := (p.valuation K).map_eq_of_sub_lt (x := 1) (y := (D : K)*a^2) (by rw [map_one]; exact he')
  rw [map_one] at hu
  have ha0 : a ≠ 0 := by intro e; simp [e] at hu
  let P (r : Place K) (x : K) := (r = p → r.valuation K ((D : K)*x^2-1) < 1) ∧
    (r = s → r.valuation K ((D : K)*x^2-1) ≤ 1)
  have h : ∀ r ∈ ({p,s} : Set (Place K)), ∃ b : K, ∃ m : Kˣ, ∀ x : K,
      r.valuation K ((x-b)/(m : K)) ≤ 1 → P r x := by
    intro r hr
    rcases (show r = p ∨ r = s from hr) with rfl|rfl
    · refine ⟨a,Units.mk0 (a*π) (mul_ne_zero ha0 π.ne_zero),fun x hx => ⟨fun _ => ?_,fun e => (hp e).elim⟩⟩
      change r.valuation K ((x-a)/(a*π)) ≤ 1 at hx
      rw [← div_div,← div_sub_one ha0,map_div₀,
        div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr π.ne_zero))] at hx
      have h1 := hx.trans_lt hπ'
      have h2 := (r.valuation K).map_eq_of_sub_lt (x := 1) (y := x/a) (by rw [map_one]; exact h1)
      rw [map_one] at h2
      have h3 := (r.valuation K).map_add (x/a) 1
      rw [h2,map_one,max_self] at h3
      rw [show (D : K)*x^2-1 = D*a^2*((x/a-1)*(x/a+1))+(D*a^2-1) by field_simp; ring]
      apply lt_of_le_of_lt ((r.valuation K).map_add _ _) (max_lt _ he')
      rw [map_mul,hu,one_mul,map_mul]
      exact (mul_le_of_le_one_right zero_le h3).trans_lt h1
    · obtain ⟨m,hm⟩ := prescribe (Set.finite_singleton r) (fun _ => max 0 (-(r.ord D).toAdd))
      refine ⟨0,m,fun x hx => ⟨fun e => (hp e.symm).elim,fun _ => ?_⟩⟩
      rw [sub_zero] at hx
      have hdm : r.valuation K ((D*m^2 : Kˣ) : K) ≤ 1 := by
        rw [ord_le,map_mul,map_pow,pow_two,toAdd_mul,toAdd_mul,hm r rfl]; omega
      apply (r.valuation K).map_sub_le _ (map_one _).le
      rw [show (D : K)*x^2 = ((D*m^2 : Kˣ) : K)*(x/m)^2 by
        rw [Units.val_mul,Units.val_pow_eq_pow_val]; field_simp,map_mul,map_pow]
      exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans hdm
  obtain ⟨x,hx⟩ := patch_local _ ((Set.finite_singleton s).insert p) P h
  exact ⟨x,(hx p (by simp)).1 rfl,(hx s (by simp)).2 rfl⟩

def markedFour (T : Finset (I K)) (s : Place K) (d D a b : Kˣ) :=
  ∃ u v t y r : Kˣ, marker T s u v ∧ tests d u v (a*t^2) (b*y^2) (b/v*r^2) ∧
    ∃ x : K, plusRel (HalfTrace u) (HalfTrace u) v
      ((d : K)*((D : K)*x^2-1)/((b*y^2 : Kˣ) : K))

theorem marked_iff {T : Finset (I K)} {s : Place K} {d : Kˣ}
    (hd : GoodOutside T d) (hs : (s.ord d).toAdd = 1) (hs2 : (2 : 𝓞 K) ∉ s.asIdeal)
    (D a b : Kˣ) :
    markedFour T s d D a b ↔
    ∃ p : Place K, p.asIdeal ∉ T ∧ IsSquare (emb p D) ∧ tameWitness p a b := by
  constructor
  · rintro ⟨u,v,t,y,r,hm,ht,x,hx⟩
    obtain ⟨p,hp,hw,hn,hlt⟩ := tests_sound hd hm ht
    have gd := hd _ p.isPrime p.ne_bot hp
    rw [places_eq] at gd
    have he : p.ord d = 1 := gd.1
    refine ⟨p,hp,?_,hw⟩
    have hi {z : K} (hz : plusRel (HalfTrace u) (HalfTrace u) v z) :
        p.valuation K z ≤ 1 := by
      obtain ⟨l,hl,m,hm,rfl⟩ := Set.mem_add.mp ((mem_half_sum z).mpr hz)
      exact ((p.valuation K).map_add _ _).trans (max_le
        (integral_ns p gd.2 hn hl) (integral_ns p gd.2 hn hm))
    have hh := hi hx
    rw [map_div₀,map_mul,(p.ord_one _).mp he,one_mul,
      div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero))] at hh
    have h := hh.trans_lt hlt
    have h2 : p.valuation K (2 : K) = 1 := by
      simpa only [map_ofNat] using (p.valuation_eq_one_iff_notMem (K := K)).mpr gd.2
    have hx0 : x ≠ 0 := by intro e; simp [e] at h
    have hh' := close_square p ((D : K)*x^2) (by
      rw [map_div₀,show (4 : K) = 2^2 by norm_num,map_pow,h2,one_pow,div_one]; exact h)
    rw [map_mul,map_pow] at hh'
    obtain ⟨z,hz⟩ := hh'
    refine ⟨z/emb p x,?_⟩
    rw [div_mul_div_comm,← hz,← pow_two,mul_div_cancel_right₀ _ (pow_ne_zero 2 ((map_ne_zero _).mpr hx0))]
  · rintro ⟨p,hp,hD,hw⟩
    obtain ⟨u,v,t,y,r,hm,ho,hv,hc,ht⟩ := tests_complete hd hs hs2 hp hw
    have gd := (hd _ p.isPrime p.ne_bot hp).1
    rw [places_eq] at gd
    change p.ord d = 1 at gd
    have hps : p ≠ s := by intro e; subst s; rw [gd,toAdd_one] at hs; contradiction
    obtain ⟨x,hx,hy⟩ := sq_near p s hps D hD
    refine ⟨u,v,t,y,r,hm,ht,x,?_⟩
    rw [← mem_half_sum,hc,Set.mem_inter_iff]
    constructor
    · rw [SetLike.mem_coe,at_mem,map_div₀,map_mul,(p.ord_one _).mp gd,one_mul,
        div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero))]
      by_cases hz : (D : K)*x^2-1 = 0
      · rw [hz,map_zero]; exact zero_le
      let w := Units.mk0 _ hz
      have hw' := (ord_lt p w).mp hx
      change p.valuation K w ≤ _
      rw [← div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero)),
        ← map_div₀,← Units.val_div_eq_div_val,ord_le,map_div,toAdd_div,ho]
      omega
    · rw [SetLike.mem_coe,at_mem,map_div₀,map_mul,
        div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero))]
      exact (mul_le_of_le_one_right zero_le hy).trans hv

#print axioms marked_iff

end EM18.Park
