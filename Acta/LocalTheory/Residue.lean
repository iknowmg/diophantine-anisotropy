import Signs
open NumberField Chebotarev
namespace EM18

theorem finite_test {F E : Type} [Field F] [Fintype F] [Field E]
    (i : F →+* E) (h : ringChar F ≠ 2) {y : F} (hy : y ≠ 0)
    {z : E} (hz : z^2 = i y) :
    IsSquare y ↔ z ^ Fintype.card F = z := by
  have hn : z ≠ 0 := by
    intro he
    exact (map_ne_zero_of_mem_nonZeroDivisors i i.injective (mem_nonZeroDivisors_of_ne_zero hy))
      (by rw [← hz, he]; simp)
  have hc := FiniteField.odd_card_of_char_ne_two h
  have he : z ^ Fintype.card F = i (y ^ (Fintype.card F / 2)) * z := by
    rw [map_pow, ← hz, ← pow_mul, ← pow_succ]
    congr 1
    omega
  rw [FiniteField.isSquare_iff h hy, he, mul_eq_right₀ hn, map_eq_one_iff i i.injective]

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def Good (d : LocalData K) (q : Ideal (𝓞 K)) (x : Kˣ) : Prop :=
  d.v x = 1 ∧ ringChar d.F ≠ 2 ∧
  ∃ (i : d.F ≃+* (𝓞 K ⧸ q)) (t : K) (y : 𝓞 K) (c : d.Fˣ),
    (y : K) = (x : K) * t^2 ∧ Ideal.Quotient.mk q y = i (↑(d.ac x * c^2))

theorem at_prime [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (q : Ideal (𝓞 K)) [q.IsPrime] (hu : UnramifiedIn K L q)
    (g : Gal(L/K)) (hg : frobeniusClass K L q = ConjClasses.mk g) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver q ∧ IsArithFrobAt (𝓞 K) g Q := by
  obtain ⟨Q,hQ,hlo,hne⟩ := exists_prime_liesOver K L q hu.1
  have := hQ
  have := hlo
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hne
  have hf := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q
  have he := (frobeniusClass_eq_mk_of_isArithFrobAt K L q hu _ Q hf hlo).symm.trans hg
  have eq := ConjClasses.mk_eq_mk_iff_isConj.mp he
  have e : arithFrobAt (𝓞 K) Gal(L/K) Q = g := by
    obtain ⟨w, hw⟩ := eq
    unfold SemiconjBy at hw
    rw [mul_comm' (↑w : Gal(L/K))] at hw
    exact mul_right_cancel hw
  exact ⟨Q,hQ.isMaximal hne,hlo,e ▸ hf⟩

theorem residue_test [IsGalois K L] {d : LocalData K} {q : Ideal (𝓞 K)} {x : Kˣ}
    (good : Good d q x) {u : L} (h : u^2 = algebraMap K L (x : K))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver q]
    (g : Gal(L/K)) (hf : IsArithFrobAt (𝓞 K) g Q) :
    IsSquare (d.ac x : d.F) ↔ g u = u := by
  classical
  obtain ⟨hv,hchar,i,t,y,c,hy,hi⟩ := good
  let r := u * algebraMap K L t
  have hr : r^2 = algebraMap K L (y : K) := by
    rw [hy, map_mul, map_pow, ← h, ← mul_pow]
  let z : 𝓞 L := ⟨r, IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hr]; exact y.isIntegral.algebraMap)⟩
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field _
  let j := (algebraMap (𝓞 K ⧸ q) (𝓞 L ⧸ Q)).comp i.toRingHom
  let Z := Ideal.Quotient.mk Q z
  have hz : z^2 = algebraMap (𝓞 K) (𝓞 L) y := by
    apply RingOfIntegers.ext
    exact hr
  have hZ : Z^2 = j (↑(d.ac x * c^2)) := by
    change (Ideal.Quotient.mk Q z)^2 = algebraMap _ _ (i _)
    rw [← map_pow, hz, ← Ideal.Quotient.algebraMap_mk_of_liesOver Q q, hi]
  have hF : Ideal.Quotient.mk Q (g • z) = Z ^ Fintype.card d.F := by
    have hc : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Fintype.card d.F := by
      rw [← (show Q.LiesOver q from inferInstance).over, Nat.card_congr i.symm.toEquiv,
        Nat.card_eq_fintype_card]
    rw [← hc]
    exact hf.mk_apply z
  have ht := finite_test j hchar (d.ac x * c^2).ne_zero hZ
  have hs : IsSquare (d.ac x : d.F) ↔ IsSquare (↑(d.ac x * c^2) : d.F) := by
    rw [← quadraticChar_one_iff_isSquare (d.ac x).ne_zero,
      ← quadraticChar_one_iff_isSquare (d.ac x * c^2).ne_zero, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, quadraticChar_sq_one' c.ne_zero, mul_one]
  rw [hs, ht, ← hF]
  constructor
  · intro he
    rcases sign_of_sq h g with e|e
    · exact e
    have hn : g • z = -z := by
      apply RingOfIntegers.ext
      change g (u * algebraMap K L t) = -(u * algebraMap K L t)
      rw [map_mul, e, g.commutes, neg_mul]
    rw [hn, map_neg] at he
    have hne : Z ≠ 0 := by
      intro hz0
      exact (d.ac x * c^2).ne_zero (j.injective (by rw [← hZ, hz0, map_zero]; simp))
    have h2 : (2 : d.F) ≠ 0 := by
      exact fun he2 => hchar (by
        have := (ringChar.spec d.F 2).mp (by simpa using he2)
        exact (Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left (by intro he1; have : (↑(ringChar d.F) : d.F) = 0 := ringChar.Nat.cast_ringChar; rw [he1, Nat.cast_one] at this; exact one_ne_zero this))
    exact False.elim ((mul_ne_zero (show (2 : 𝓞 L ⧸ Q) ≠ 0 by
      simpa only [map_ofNat] using (map_ne_zero_of_mem_nonZeroDivisors j j.injective (mem_nonZeroDivisors_of_ne_zero h2))) hne)
      (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp he))
  · intro e
    have hn : g • z = z := by
      apply RingOfIntegers.ext
      change g (u * algebraMap K L t) = u * algebraMap K L t
      rw [map_mul, e, g.commutes]
    rw [hn]
end EM18
