import ActaFunctionBinary
open AlgebraicCurve EM18.Park
open scoped AlgebraicCurve.Place
noncomputable section
namespace Acta.FF
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] {a b u v : K}

theorem swap_aux (h2 : (2:K) ≠ 0) (hb : b ≠ 0) (h : BinaryNorm a b) : BinaryNorm b a := by
  obtain ⟨x,y,h⟩ := h
  by_cases hy : y = 0
  · rw [hy,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    exact split_binary h2 hb (h.symm ▸ IsSquare.sq x)
  exact ⟨x/y,1/y,by rw [h]; field_simp; ring⟩

theorem swap (h2 : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) : BinaryNorm a b ↔ BinaryNorm b a :=
  ⟨swap_aux h2 hb,swap_aux h2 ha⟩

theorem transport (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : IsSquare (a/u)) (ht : IsSquare (b/v)) : BinaryNorm a b ↔ BinaryNorm u v := by
  obtain ⟨m,hm⟩ := hs
  obtain ⟨n,hn⟩ := ht
  have hm0 : m ≠ 0 := by intro e; rw [e,zero_mul] at hm; exact div_ne_zero ha hu hm
  have hn0 : n ≠ 0 := by intro e; rw [e,zero_mul] at hn; exact div_ne_zero hb hv hn
  rw [div_eq_iff hu] at hm
  rw [div_eq_iff hv] at hn
  constructor
  · rintro ⟨x,y,h⟩
    rw [hm,hn] at h
    refine ⟨x/n,m*y/n,?_⟩
    field_simp
    linear_combination h
  · rintro ⟨x,y,h⟩
    exact ⟨n*x,n*y/m,by rw [hm,hn,h]; field_simp⟩

theorem norm_mul (h : BinaryNorm a b) (g : BinaryNorm a v) : BinaryNorm a (b*v) := by
  obtain ⟨x,y,rfl⟩ := h
  obtain ⟨z,w,rfl⟩ := g
  exact ⟨x*z+a*y*w,x*w+y*z,by ring⟩

theorem norm_inv (hb : b ≠ 0) (h : BinaryNorm a b) : BinaryNorm a b⁻¹ := by
  obtain ⟨x,y,e⟩ := h
  refine ⟨x/b,y/b,?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,← e]
  field_simp

theorem norm_four {d : K} (hd : d ≠ 0) (hn : ¬IsSquare a) (hs : IsSquare d)
    (h : Four d a b) : BinaryNorm a b := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨t,y,u,v,hnz,he⟩ := h
  have h0 : (r*t)^2-a*y^2 = b*(u^2-a*v^2) := by rw [hr] at he; linear_combination he
  have hm : u^2-a*v^2 ≠ 0 := by
    intro e
    obtain ⟨hu,hv⟩ := norm_aniso hn e
    rw [e,mul_zero] at h0
    obtain ⟨ht,hy⟩ := norm_aniso hn h0
    have hr' : r ≠ 0 := left_ne_zero_of_mul (hr ▸ hd : r*r ≠ 0)
    simp [hu,hv,hy,(mul_eq_zero.mp ht).resolve_left hr'] at hnz
  refine ⟨(r*t*u-a*y*v)/(u^2-a*v^2),(y*u-r*t*v)/(u^2-a*v^2),?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,eq_div_iff (pow_ne_zero 2 hm)]
  linear_combination -(u^2-a*v^2)*h0

variable {k : Type} [Field k] [Finite k] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FunctionField k K]

def Ob (p : Place k K) (a b : K) := ¬BinaryNorm (j p a) (j p b)

theorem ob_iff (h2 : (2:k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬BinaryNorm a b ↔ ∃ p : Place k K, Ob p a b := by
  constructor
  · intro hn
    by_contra! h
    exact hn (binary_global (hasse k) h2 ha hb (fun p => by by_contra e; exact h p e))
  · rintro ⟨p,hp⟩ ⟨x,y,e⟩
    exact hp ⟨j p x,j p y,by rw [e,map_sub,map_mul,map_pow,map_pow]⟩
#print axioms ob_iff

theorem gen_extension {c : K} (hc : c ≠ 0) (H : Hasse k) (h2 : (2 : k) ≠ 0)
    {m z : K} (hm : m ≠ 0) (hd : m+z^2 ≠ 0) (h : ∀ p : Place k K, Ob p c m → p.adicValuation (z^2/m) < 1)
    (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] (hs : IsSquare (algebraMap K L (m+z^2))) :
    BinaryNorm (algebraMap K L c) (algebraMap K L m) := by
  let pres := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K L
  let : Algebra (RatFunc k) L := pres.val
  let : IsScalarTower k (RatFunc k) L := pres.property.1
  let : FunctionField k L := pres.property.2
  apply binary_global H h2 ((map_ne_zero _).mpr hc) ((map_ne_zero _).mpr hm)
  intro w
  let p := w.restrict K
  let f := algebraMap p.adicCompletion w.adicCompletion
  have e (x : K) : j w (algebraMap K L x) = f (j p x) :=
    Place.adicCompletionComap_algebraMap_algebraMap K w x
  by_cases hn : BinaryNorm (j p c) (j p m)
  · obtain ⟨x,y,hxy⟩ := hn
    refine ⟨f x,f y,?_⟩
    rw [e,e,hxy,map_sub,map_mul,map_pow,map_pow]
  · have hn := near_square p (two_up h2) ((m+z^2)/m) (by
      rw [div_sub_one hm,add_sub_cancel_left]; exact h p hn)
    have hh := (hs.map (j w)).div (hn.map f)
    rw [← e,map_div₀,map_div₀,div_div_cancel₀
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr hd))] at hh
    obtain ⟨x,hx⟩ := hh
    exact ⟨x,0,by rw [hx]; ring⟩

theorem gen_ball {c : K} (hc : c ≠ 0) (H : Hasse k) (h2 : (2 : k) ≠ 0)
    (m z : K) (hm : m ≠ 0) (h : ∀ p : Place k K, Ob p c m → p.adicValuation (z^2/m) < 1) : Four (m+z^2) c m := by
  by_cases hd : m+z^2 = 0
  · exact ⟨1,0,0,0,Or.inl one_ne_zero,by rw [hd]; ring⟩
  by_cases hs : IsSquare (m+z^2)
  · apply four_of_norm hm
    simpa using gen_extension hc H h2 hm hd h K (by simpa)
  let : Fact (¬IsSquare (m+z^2)) := ⟨hs⟩
  apply descend (two_up h2) hm
  apply gen_extension hc H h2 hm hd h
  exact ⟨QuadraticAlgebra.omega,by ext <;> simp [QuadraticAlgebra.omega]⟩
#print axioms gen_ball

variable (p : Place k K)
theorem ob_ns (h2 : (2:k) ≠ 0) (ha : a ≠ 0) (h : Ob p a b) :
    ¬IsSquare (j p a) := fun hs =>
  h (split_binary (two_up (K := p.adicCompletion) h2) ((map_ne_zero _).mpr ha) hs)

theorem ob_swap (h2 : (2:k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Ob p a b ↔ Ob p b a := not_congr (swap (two_up (K := p.adicCompletion) h2)
      ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb))

theorem ob_inv (hb : b ≠ 0) : Ob p a b⁻¹ ↔ Ob p a b := by
  unfold Ob
  rw [map_inv₀]
  apply not_congr
  have hn := (map_ne_zero (j p)).mpr hb
  exact ⟨fun h => by simpa using norm_inv (inv_ne_zero hn) h,norm_inv hn⟩

theorem ob_close (h2 : (2:k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : p.adicValuation (a/u-1) < 1) (ht : p.adicValuation (b/v-1) < 1) :
    Ob p a b ↔ Ob p u v := by
  have h1 := near_square p (two_up h2) _ hs
  have h2' := near_square p (two_up h2) _ ht
  rw [map_div₀] at h1 h2'
  exact not_congr (transport ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)
    ((map_ne_zero _).mpr hu) ((map_ne_zero _).mpr hv) h1 h2')

theorem strict (h2 : (2:k) ≠ 0) (ha : a ≠ 0) (h : Ob p a b) {z : K}
    (hb : p.adicValuation b < 1) (hf : Four (b+z^2) a b) :
    p.adicValuation z < 1 := by
  by_contra! hz
  have hz0 : z ≠ 0 := by intro e; simp [e] at hz
  have hs : p.adicValuation ((b+z^2)/z^2-1) < 1 := by
    rw [div_sub_one (pow_ne_zero _ hz0),add_sub_cancel_right,map_div₀,map_pow,
      div_lt_one₀ (pow_pos (zero_lt_iff.mpr ((map_ne_zero _).mpr hz0)) _)]
    exact lt_of_lt_of_le hb (one_le_pow₀ hz)
  have he : b+z^2 ≠ 0 := by
    intro e
    rw [e,zero_div,zero_sub,Valuation.map_neg,map_one] at hs
    exact lt_irrefl _ hs
  have hh := (near_square p (two_up h2) _ hs).mul ((IsSquare.sq z).map (j p))
  rw [← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ hz0)] at hh
  exact h (norm_four ((map_ne_zero _).mpr he) (ob_ns p h2 ha h) hh (four_map (j p) hf))
#print axioms strict

def Strong (u v z : K) := BallPair u v z ∧ BallPair v u z

theorem strict_pair (h2 : (2:k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : Ob p a b)
    {z : K} (hv : p.adicValuation b ≠ 1) (hf : BallPair a b z) : p.adicValuation z < 1 := by
  rcases hv.lt_or_gt with hl|hl
  · exact strict p h2 ha h hl hf.1
  · exact strict p h2 ha ((ob_inv p hb).mpr h) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hl) hf.2

theorem strict_strong (h2 : (2:k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : Ob p a b)
    {z : K} (hf : Strong a b z) : p.adicValuation z < 1 := by
  by_cases hv : p.adicValuation b = 1
  · by_cases hu : p.adicValuation a = 1
    · exact (h (unit_norm p h2 hu (ob_ns p h2 ha h) hv)).elim
    exact strict_pair p h2 hb ha ((ob_swap p h2 ha hb).mp h) hu hf.2
  exact strict_pair p h2 ha hb h hv hf.1

def Tight (p : Place k K) (u v z : K) :=
  (p.adicValuation (z^2/u) < 1 ∧ p.adicValuation (z^2/u⁻¹) < 1) ∧
  (p.adicValuation (z^2/v) < 1 ∧ p.adicValuation (z^2/v⁻¹) < 1)

theorem strong_of_tight (h2 : (2:k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) {z : K}
    (h : ∀ q : Place k K, Ob q a b → Tight q a b z) : Strong a b z := by
  refine ⟨⟨gen_ball ha (hasse k) h2 b z hb (fun q hq => (h q hq).2.1),
    gen_ball ha (hasse k) h2 _ _ (inv_ne_zero hb) (fun q hq =>
      (h q ((ob_inv q hb).mp hq)).2.2)⟩,?_,?_⟩
  · exact gen_ball hb (hasse k) h2 a z ha (fun q hq => (h q ((ob_swap q h2 ha hb).mpr hq)).1.1)
  · exact gen_ball hb (hasse k) h2 _ _ (inv_ne_zero ha) (fun q hq =>
      (h q ((ob_swap q h2 ha hb).mpr ((ob_inv q ha).mp hq))).1.2)
#print axioms strong_of_tight

end Acta.FF
