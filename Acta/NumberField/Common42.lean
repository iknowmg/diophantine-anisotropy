import PairCover42
open scoped Pointwise
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace EM18.Park
variable {K : Type} [Field K] [NumberField K]

theorem integral_ns (p : Place K) (h2 : (2 : 𝓞 K) ∉ p.asIdeal) {u v : Kˣ}
    (hn : ¬LocalNorm p u v) {x : K} (hx : HalfTrace u v x) : p.valuation K x ≤ 1 := by
  by_contra! h
  have hx0 : x ≠ 0 := by intro e; simp [e] at h
  have h4 : p.valuation K (4 : K) = 1 := by
    have e : p.valuation K (2 : K) = 1 := by
      simpa only [map_ofNat] using (p.valuation_eq_one_iff_notMem (K := K)).mpr h2
    rw [show (4 : K) = 2^2 by norm_num,map_pow,e,one_pow]
  have hs := close_square p (1-1/x^2) (by
    rw [sub_right_comm,sub_self,zero_sub,map_div₀,Valuation.map_neg,map_div₀,
      map_one,map_pow,h4,div_one]
    rw [one_div]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h (by decide : (2 : ℕ) ≠ 0)))
  have he : x^2-1 = (1-1/x^2)*x^2 := by field_simp
  have hd : x^2-1 ≠ 0 := by
    intro e
    have hh := one_lt_pow₀ h (by decide : (2 : ℕ) ≠ 0)
    rw [← map_pow,sub_eq_zero.mp e,map_one] at hh
    exact lt_irrefl _ hh
  let : CharZero (p.adicCompletion K) := charZero_of_injective_algebraMap (emb p).injective
  apply hn
  apply norm_of_four ((map_ne_zero (emb p)).mpr hd) ((map_ne_zero _).mpr u.ne_zero)
  · rw [he,map_mul,map_pow]
    exact hs.mul ⟨_,pow_two _⟩
  apply four_map (emb p)
  obtain ⟨y,r,s,e⟩ := hx
  exact ⟨1,y,r,s,Or.inl one_ne_zero,by linear_combination e⟩

/-- Auxiliary pairs with only the marker nonsplit inside T. -/
def marker (T : Finset (I K)) (s : Place K) (u v : Kˣ) :=
  realSplit u v ∧ ¬LocalNorm s u v ∧ ∀ p : Place K, p.asIdeal ∈ T → p ≠ s → LocalNorm p u v

def tests (d u v A B R : Kˣ) : Prop :=
  let H := halfSet u v + halfSet u v
  (u : K) ∈ H ∧ ((u : K)⁻¹ ∈ H) ∧ ((d*B : Kˣ) : K) ∈ H ∧
  ((d*R : Kˣ) : K) ∈ H ∧ ((d/R : Kˣ) : K) ∈ H ∧
  (d : K)*((A : K)-u)/B ∈ H

def cert (T : Finset (I K)) (s : Place K) (d a b : Kˣ) :=
  ∃ u v t y r : Kˣ, marker T s u v ∧ tests d u v (a*t^2) (b*y^2) (b/v*r^2)


theorem tests_sound {T : Finset (I K)} {s : Place K} {d a b u v t y r : Kˣ}
    (hd : GoodOutside T d) (hm : marker T s u v)
    (h : tests d u v (a*t^2) (b*y^2) (b/v*r^2)) :
    ∃ p : Place K, p.asIdeal ∉ T ∧ tameWitness p a b ∧ ¬LocalNorm p u v ∧
      p.valuation K ((b*y^2 : Kˣ) : K) < 1 := by
  obtain ⟨hr,hs,hf⟩ := hm
  obtain ⟨p,hp,hn⟩ : ∃ p : Place K, p.asIdeal ∉ T ∧ ¬LocalNorm p u v := by
    by_contra! hh
    exact hs (no_single u v hr s (fun q hq => by
      by_cases he : q.asIdeal ∈ T
      · exact hf q he hq
      exact hh q he))
  have gd := hd _ p.isPrime p.ne_bot hp
  rw [places_eq] at gd
  have hd' : p.ord d = 1 := gd.1
  have hi {x : K} (hx : x ∈ halfSet u v + halfSet u v) : p.valuation K x ≤ 1 := by
    obtain ⟨l,hl,m,hm,rfl⟩ := Set.mem_add.mp hx
    exact ((p.valuation K).map_add _ _).trans (max_le
      (integral_ns p gd.2 hn hl) (integral_ns p gd.2 hn hm))
  obtain ⟨hu,hu',hB,hR,hR',hA⟩ := h
  have eu : p.valuation K u = 1 := by
    have e := hi hu'
    rw [map_inv₀,inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr u.ne_zero))] at e
    exact le_antisymm (hi hu) e
  have ou := (p.ord_one _).mpr eu
  have hv := odd_of_unit p gd.2 u v ou hn
  have hns : ¬IsSquare (p.ac u : p.Res) := by
    by_contra hh
    apply hn
    apply split_local (S := ∅) (by simp) ou gd.2
    intro e
    have en := e.2.2
    rw [places_eq] at en
    exact en hh
  have h1 := (ord_le p _).mp (hi hR)
  have h2 := (ord_le p _).mp (hi hR')
  have h3 := (ord_le p _).mp (hi hB)
  simp only [map_mul,map_div,hd',pow_two,toAdd_mul,toAdd_div,toAdd_one] at h1 h2 h3
  obtain ⟨k,hk⟩ := hv
  have ho : Odd (p.ord b).toAdd := ⟨k-(p.ord r).toAdd,by omega⟩
  have hlt : p.valuation K ((b*y^2 : Kˣ) : K) < 1 := by
    rw [ord_lt,map_mul,map_pow,pow_two,toAdd_mul,toAdd_mul]
    omega
  have ha := hi hA
  rw [map_div₀,map_mul,(p.ord_one d).mp hd',one_mul,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero))] at ha
  have hm := (oneMod_iff p (a*t^2/u)).mpr (by
    rw [Units.val_div_eq_div_val,div_sub_one u.ne_zero,map_div₀,eu,div_one]
    exact ha.trans_lt hlt)
  rw [places_eq] at hm
  have he : p.ord (a*t^2/u) = 1 ∧ p.ac (a*t^2/u) = 1 := hm
  rw [map_div,map_div,div_eq_one,div_eq_one] at he
  exact ⟨p,hp,⟨t,he.1.trans ou,by rw [he.2]; exact hns,ho⟩,hn,hlt⟩

theorem cert_sound {T : Finset (I K)} {s : Place K} {d a b : Kˣ}
    (hd : GoodOutside T d) (hc : cert T s d a b) :
    ∃ p : Place K, p.asIdeal ∉ T ∧ tameWitness p a b := by
  obtain ⟨u,v,t,y,r,hm,h⟩ := hc
  obtain ⟨p,hp,hw,_⟩ := tests_sound hd hm h
  exact ⟨p,hp,hw⟩

attribute [local instance] resField resFinite

theorem match_pair (p q : Place K) (hpq : p ≠ q)
    (A : Kˣ) (hp : ¬ IsSquare (p.ac A : p.Res)) (hq : (2 : 𝓞 K) ∉ q.asIdeal) :
    ∃ a : Kˣ, (p.ord a = 1 ∧ p.ac a = p.ac A) ∧
      (q.ord a = 1 ∧ ¬ IsSquare (q.ac a : q.Res)) := by
  have hx := hp
  obtain ⟨y,hy⟩ := discr_nonsquare (two_res hq) (d := 1) one_ne_zero
  have hc : IsCoprime p.asIdeal q.asIdeal :=
    Ideal.isCoprime_of_isMaximal (fun h => hpq (HeightOneSpectrum.asIdeal_injective h))
  obtain ⟨w,hw⟩ := (Ideal.quotientInfEquivQuotientProd _ _ hc).surjective ((p.ac A : p.Res),y^2-1)
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
  have he : Ideal.Quotient.mk p.asIdeal z = (p.ac A : p.Res) := congrArg Prod.fst hw
  have hf : Ideal.Quotient.mk q.asIdeal z = y^2-1 := congrArg Prod.snd hw
  have hn : z ∉ p.asIdeal := fun h => hx (by rw [← he,Ideal.Quotient.eq_zero_iff_mem.mpr h]; exact IsSquare.zero)
  have hm : z ∉ q.asIdeal := fun h => hy (by rw [← hf,Ideal.Quotient.eq_zero_iff_mem.mpr h]; exact IsSquare.zero)
  let a := Units.mk0 (z : K) (fun h => hn (by rw [RingOfIntegers.coe_eq_zero_iff.mp h]; exact p.asIdeal.zero_mem))
  obtain ⟨ha,hb⟩ := p.ac_int a z rfl hn
  obtain ⟨hd,hg⟩ := q.ac_int a z rfl hm
  exact ⟨a,⟨ha,Units.ext (hb.symm.trans he)⟩,⟨hd,by rw [← hg,hf]; exact hy⟩⟩


theorem normalize_two (p q : Place K) (x : Kˣ) :
    ∃ t : Kˣ, ∀ r : Place K, r = p ∨ r = q →
      (r.ord (x*t^2)).toAdd = (r.ord x).toAdd % 2 := by
  obtain ⟨t,ht⟩ := prescribe ((Set.finite_singleton q).insert p)
    (fun r => -((r.ord x).toAdd / 2))
  refine ⟨t,fun r h => ?_⟩
  rw [map_mul,map_pow,pow_two,toAdd_mul,toAdd_mul,ht r h]
  omega

theorem tests_complete {T : Finset (I K)} {s p : Place K} {d a b : Kˣ}
    (hd : GoodOutside T d) (hs : (s.ord d).toAdd = 1)
    (hs2 : (2 : 𝓞 K) ∉ s.asIdeal) (hp : p.asIdeal ∉ T) (hw : tameWitness p a b) :
    ∃ u v t y r : Kˣ, marker T s u v ∧
      (p.ord (b*y^2)).toAdd = 1 ∧ s.valuation K d ≤ s.valuation K ((b*y^2 : Kˣ) : K) ∧
      halfSet u v + halfSet u v = (AtRing p : Set K) ∩ (AtRing s : Set K) ∧
      tests d u v (a*t^2) (b*y^2) (b/v*r^2) := by
  have gd := hd _ p.isPrime p.ne_bot hp
  rw [places_eq] at gd
  have hd' : p.ord d = 1 := gd.1
  have hps : p ≠ s := by intro e; subst s; rw [hd',toAdd_one] at hs; contradiction
  obtain ⟨t₀,he,hn,ho⟩ := hw
  obtain ⟨t,ht⟩ := normalize_two p s a
  let A := a*t^2
  have hA : p.ord A = 1 := by
    apply Multiplicative.toAdd.injective
    have hh := congrArg Multiplicative.toAdd he
    simp only [map_mul,pow_two,toAdd_mul,toAdd_one] at hh
    rw [ht p (Or.inl rfl),toAdd_one]
    omega
  have hns : ¬ IsSquare (p.ac A : p.Res) := by
    intro h
    apply hn
    have eq : a*t₀^2 = A*(t₀/t)^2 := by unfold A; rw [div_pow]; simp [mul_assoc]
    rw [eq,map_mul,map_pow,Units.val_mul,Units.val_pow_eq_pow_val]
    exact h.mul ⟨_,pow_two _⟩
  obtain ⟨u,⟨hu,hu'⟩,⟨hsu,hnsu⟩⟩ := match_pair p s hps A hns hs2
  have hnu : ¬ IsSquare (p.ac u : p.Res) := by rw [hu']; exact hns
  obtain ⟨π,hπ⟩ := p.uniformizer
  obtain ⟨ρ,hρ⟩ := s.uniformizer
  obtain ⟨v,hr,hf⟩ := prescribed_pair u p s hps π ρ
    (no_local_norm p u π hu hnu (by rw [hπ,toAdd_ofAdd]; exact odd_one))
    (no_local_norm s u ρ hsu hnsu (by rw [hρ,toAdd_ofAdd]; exact odd_one))
  have hv := odd_of_unit p gd.2 u v hu ((hf p).mpr (Or.inl rfl))
  have hsv := odd_of_unit s hs2 u v hsu ((hf s).mpr (Or.inr rfl))
  have hc := pair_trace_cover p s gd.2 hs2 hr hf (by
    rintro r (rfl|rfl)
    · exact ⟨hu,hnu,hv⟩
    · exact ⟨hsu,hnsu,hsv⟩)
  obtain ⟨y,hy⟩ := normalize_two p s b
  obtain ⟨r,hr'⟩ := normalize_two p s (b/v)
  refine ⟨u,v,t,y,r,⟨hr,(hf s).mpr (Or.inr rfl),?_⟩,?_⟩
  · intro l hl hls
    by_contra h
    exact ((hf l).mp h).elim (fun e => hp (e ▸ hl)) hls
  have hem := (oneMod_iff p (A/u)).mp (by
    rw [places_eq]
    change p.ord (A/u) = 1 ∧ p.ac (A/u) = 1
    rw [map_div,map_div,hu,hA,hu',div_self',div_self']
    exact ⟨rfl,rfl⟩)
  rw [Units.val_div_eq_div_val,div_sub_one u.ne_zero,map_div₀,(p.ord_one _).mp hu,div_one] at hem
  have hsub : s.valuation K ((A : K)-u) ≤ 1 :=
    (s.valuation K).map_sub_le ((ord_le s A).mpr (by rw [ht s (Or.inr rfl)]; omega))
      ((s.ord_one _).mp hsu).le
  obtain ⟨i,hi⟩ := ho
  obtain ⟨j,hj⟩ := hv
  have heq : p.ord (b*y^2) = Multiplicative.ofAdd 1 := by
    apply Multiplicative.toAdd.injective
    rw [hy p (Or.inl rfl),toAdd_ofAdd]; omega
  have hval : p.valuation K ((A : K)-u) ≤ p.valuation K ((b*y^2 : Kˣ) : K) := by
    by_cases hz : (A : K)-u = 0
    · rw [hz,map_zero]; exact zero_le
    let w := Units.mk0 _ hz
    have hw := (ord_lt p w).mp hem
    change p.valuation K w ≤ _
    rw [← div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero)),
      ← map_div₀,← Units.val_div_eq_div_val,ord_le,map_div,toAdd_div,heq,toAdd_ofAdd]
    omega
  have hR := hr' p (Or.inl rfl)
  rw [map_div,toAdd_div] at hR
  have hRs := hr' s (Or.inr rfl)
  have hBs := hy s (Or.inr rfl)
  have hsd : s.valuation K d ≤ s.valuation K ((b*y^2 : Kˣ) : K) := by
    rw [← div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero)),
      ← map_div₀,← Units.val_div_eq_div_val,ord_le,map_div,toAdd_div]; omega
  refine ⟨by rw [heq,toAdd_ofAdd],hsd,hc,?_⟩
  unfold tests
  rw [hc]
  simp only [Set.mem_inter_iff,SetLike.mem_coe,at_mem,map_inv₀,(p.ord_one _).mp hu,
    (s.ord_one _).mp hsu,inv_one,le_refl,true_and]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals try first
    | (rw [ord_le,map_mul,toAdd_mul]; try simp only [hd',toAdd_one,heq,toAdd_ofAdd]
       omega)
    | (rw [ord_le,map_div,toAdd_div]; try rw [hd',toAdd_one]
       omega)

  · rw [map_div₀,map_mul,(p.ord_one _).mp hd',one_mul,
      div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero))]
    exact hval
  · rw [map_div₀,map_mul,div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (b*y^2).ne_zero))]
    exact (mul_le_of_le_one_right zero_le hsub).trans hsd

theorem cert_complete {T : Finset (I K)} {s p : Place K} {d a b : Kˣ}
    (hd : GoodOutside T d) (hs : (s.ord d).toAdd = 1)
    (hs2 : (2 : 𝓞 K) ∉ s.asIdeal) (hp : p.asIdeal ∉ T) (hw : tameWitness p a b) :
    cert T s d a b := by
  obtain ⟨u,v,t,y,r,hm,_,_,_,h⟩ := tests_complete hd hs hs2 hp hw
  exact ⟨u,v,t,y,r,hm,h⟩

theorem marker_dioph {T : Finset (I K)} {d : Kˣ} (hd : GoodOutside T d)
    (ht : ∀ i ∈ T, i.IsPrime ∧ i ≠ ⊥) (s : Place K) (hs : s.asIdeal ∈ T) :
    D2 (fun u x => ∃ v : Kˣ, ↑v = x ∧ marker T s u v) := by
  apply D2.two_fibres (signSquare T) (square_kernel_dioph hd ht)
  have tr (p : Place K) (hp : p.asIdeal ∈ T) (a b c d : Kˣ)
      (ha : signSquare T a = signSquare T c) (hb : signSquare T b = signSquare T d)
      (h : LocalNorm p a b) : LocalNorm p c d := by
    have hc := (signSquare_one T (a / c)).mp (by rw [map_div,ha,div_self'])
    have hd' := (signSquare_one T (b / d)).mp (by rw [map_div,hb,div_self'])
    obtain ⟨x,y,hxy⟩ := h
    obtain ⟨r,hr⟩ := hc.2 p hp
    obtain ⟨t,ht'⟩ := hd'.2 p hp
    have ea : emb p a = r*r*emb p c := by
      rw [← hr, ← map_mul, ← Units.val_mul, div_mul_cancel]
    have eb : emb p b = t*t*emb p d := by
      rw [← ht', ← map_mul, ← Units.val_mul, div_mul_cancel]
    have hn : t ≠ 0 := by
      intro e
      exact ((map_ne_zero (emb p)).mpr b.ne_zero) (by rw [eb,e,zero_mul,zero_mul])
    refine ⟨x/t,r*y/t,?_⟩
    rw [ea,eb] at hxy
    field_simp
    linear_combination hxy
  rintro a b c e ha hb ⟨hr,hn,hf⟩
  refine ⟨?_,fun h => hn (tr s hs a b c e ha hb h),
    fun p hp h => tr p hp c e a b ha.symm hb.symm (hf p hp h)⟩
  rintro w hw ⟨h1,h2⟩
  have neg (x y : Kˣ) (he : signSquare T x = signSquare T y)
      (hx : InfinitePlace.embedding_of_isReal hw x < 0) :
      InfinitePlace.embedding_of_isReal hw y < 0 := by
    have h := (signSquare_one T (y/x)).mp (by rw [map_div,he,div_self'])
    have hh := mul_neg_of_pos_of_neg (h.1 (InfinitePlace.embedding_of_isReal hw)) hx
    rwa [← map_mul, ← Units.val_mul, div_mul_cancel] at hh
  exact hr w hw ⟨neg a c ha h1,neg b e hb h2⟩

#print axioms cert_sound
#print axioms cert_complete
#print axioms marker_dioph


end EM18.Park
