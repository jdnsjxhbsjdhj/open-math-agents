import OMAReductions.R_oeis_a078615_R1_H1_R1

-- Step oeis-a078615.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a078615.R1.H1.R1
-- Credit: @masmt555
-- H1 := ∀ h j : ℕ, Odd h → (∀ q ∈ h.primeFactors, q = 3 ∨ q^2 ∣ h) →     let D := (2^(j+2)-1) * sigma 1 (h^2)     ∀ p : ℕ, p.Prime → p%8 = 3 → p^13 * a (h^2)^14 ≤ 2*D^15 →     ∀ B : Finset ℕ, (∀ q ∈ B, q.Prime ∧ q%3 = 2 ∧ 5 ≤ q) →       let b := ∏ q ∈ B, q       let T := D * (∏ q ∈ B, (q^2+q+1))       let Z := 4 * a (h^2) * b^2       b^2 ∣ (p+1)*D → h.Coprime b → ¬p ∣ (h*b)^2 → 2 ≤ ((h*b)^2).primeFactors.card →       p = 1 + T/Z → Z*p^2 ≠ (p+1)*T
--
-- The equation `4 a(h²) b² p² = (p+1) M σ(h²) ∏_{q∈B} (q²+q+1)` with `M = 2^(j+2)-1` is
-- impossible. A direct, elementary product comparison; suggested by the prime-supplier
-- argument of Yamada (arXiv:1906.10001), but no result of that paper is used.
-- No novelty is claimed. Paper proof: a draft by Miko (26 Dec 2026). Lean formalization:
-- Claude Code (Claude Opus 5.5, claude-opus-5-5).
--
-- * `p = 3` is impossible (size comparison), so `p ≥ 11`.
-- * Let `S = {q ∈ B : p ∣ q²+q+1}`, `w = ∏_S q`, `X = ∏_S (q²+q+1)`. A prime `q ≡ 2 (mod 3)`
--   divides no `x²+x+1`, and `q ∈ S` does not divide `p+1` (else `4q ∣ p+1` and the cofactor
--   `(q²+q+1)/p` would be `≡ -1 (mod q)` but smaller than `q - 1`).
-- * Write `h = 3^k m` with `3 ∤ m`; every prime of `m` is repeated, so `rad(m)² ≤ m` and
--   `σ(m²) ≥ m² ≥ rad(m)⁴`. Put into `H` the factors that may share primes with `p w`
--   (always `σ(m²)`; `σ(3^(2k))` if `k ≥ 2`; `M` if `j ≥ 3`), and keep the rest in `C`
--   (each coprime to `p w`). Then `p² w² ∣ H X`, while `H ≥ (rad part)²` and `X ≥ w²`.
--   Squaring avoids square roots: `(H X)² ≥ p² R_H² w⁴`, so `H X ≥ p R_H w²`, and the
--   equation leaves `p R_C ≥ (p+1) C`, false since `C ≥ R_C` in every case with `j ≥ 1`.
-- * For `j = 0` (`M = 3`) the residues mod 3 force `3 ∣ h`. If `k = 1`: `C = 3·13 > 36`.
--   If `k ≥ 3`: `σ(3^(2k)) ≥ 9·81` gives a factor 9. If `k = 2` (`σ(3⁴) = 121 = 11²`):
--   for `p = 11` the equation becomes `rad(m)² b² = σ(m²) ∏ (q²+q+1)`, forcing `h = 9`,
--   `B = ∅` (the solution 1782), excluded by the card hypothesis; for `p ≠ 11, 11 ∉ S`
--   move `121` into `C`; for `11 ∈ S` we get `p ∣ 133`, `p = 19`, and
--   `81 (HX)² ≥ 133 p² R_H² w⁴` contradicts the equation since `25·133 > 57²`.

namespace OMA.A078615Ratio

open ArithmeticFunction OMA.S_oeis_a078615 OMA.R_oeis_a078615_R1

-- ### Residues modulo three (from the earlier exploration of this step)

lemma sq_mod_three {n : ℕ} (h : ¬ 3 ∣ n) : n ^ 2 % 3 = 1 := by
  have h1 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [Nat.pow_mod]
  rcases h1 with h1 | h1 <;> rw [h1]

lemma two_pow_mod_three (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ with h1 h2 h2 <;> omega

lemma mersenne_mod_three (j : ℕ) :
    ((2 ^ (j + 2) - 1) % 3 = 0 ∧ j % 2 = 0) ∨ ((2 ^ (j + 2) - 1) % 3 = 1 ∧ j % 2 = 1) := by
  have h1 := two_pow_mod_three (j + 2)
  have h2 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
  split_ifs at h1 with h3 <;> omega

/-- The prime three divides no product of primes different from three. -/
lemma not_three_dvd_prod {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 3) :
    ¬ 3 ∣ ∏ q ∈ S, q := by
  intro hd
  obtain ⟨q, hq, h3q⟩ := (Nat.prime_iff.mp Nat.prime_three).exists_mem_finset_dvd hd
  exact (hS q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS q hq).1).mp h3q).symm

lemma a_sq_mod_three {h : ℕ} (h3 : ¬ 3 ∣ h) : a (h ^ 2) % 3 = 1 := by
  apply sq_mod_three
  apply not_three_dvd_prod
  intro q hq
  have hq' : q ∈ h.primeFactors := by rwa [Nat.primeFactors_pow _ (by norm_num : 2 ≠ 0)] at hq
  refine ⟨Nat.prime_of_mem_primeFactors hq', ?_⟩
  rintro rfl
  exact h3 (Nat.dvd_of_mem_primeFactors hq')

lemma b_sq_mod_three {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) :
    (∏ q ∈ B, q) ^ 2 % 3 = 1 := by
  apply sq_mod_three
  apply not_three_dvd_prod
  intro q hq
  refine ⟨(hB q hq).1, ?_⟩
  have := (hB q hq).2.1
  omega

lemma phi_prod_mod_three {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) :
    (∏ q ∈ B, (q ^ 2 + q + 1)) % 3 = 1 := by
  apply Nat.ModEq.prod_one
  intro q hq
  have h2 := (hB q hq).2.1
  have hsq : q ^ 2 % 3 = 1 := sq_mod_three (by omega)
  show (q ^ 2 + q + 1) % 3 = 1 % 3
  omega

/-- The balance modulo three when three divides neither `A`, `c` nor `p`. -/
lemma mod_three_core {A c p M S X : ℕ} (hA : A % 3 = 1) (hc : c % 3 = 1) (hp : p % 3 ≠ 0)
    (hM : M % 3 = 0 ∨ M % 3 = 1) (hX : X % 3 = 1)
    (e : 4 * A * c * p ^ 2 = (p + 1) * (M * S * X)) :
    p % 3 = 1 ∧ M % 3 = 1 ∧ S % 3 = 2 := by
  have key : 4 * (A % 3) * (c % 3) * (p % 3) ^ 2 % 3 =
      (p % 3 + 1) * ((M % 3) * (S % 3) * (X % 3)) % 3 := by
    have h1 : 4 * (A % 3) * (c % 3) * (p % 3) ^ 2 ≡ 4 * A * c * p ^ 2 [MOD 3] :=
      (((Nat.ModEq.refl 4).mul (Nat.mod_modEq A 3)).mul (Nat.mod_modEq c 3)).mul
        ((Nat.mod_modEq p 3).pow 2)
    have h2 : (p % 3 + 1) * ((M % 3) * (S % 3) * (X % 3)) ≡ (p + 1) * (M * S * X) [MOD 3] :=
      ((Nat.mod_modEq p 3).add_right 1).mul
        (((Nat.mod_modEq M 3).mul (Nat.mod_modEq S 3)).mul (Nat.mod_modEq X 3))
    exact h1.trans (by rw [e]; exact h2.symm)
  rw [hA, hc, hX] at key
  have hp' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  obtain ⟨s, hs⟩ : ∃ s, S % 3 = s := ⟨_, rfl⟩
  have hs3 : s < 3 := hs ▸ Nat.mod_lt _ (by norm_num)
  rw [hs] at key ⊢
  rcases hp' with h1 | h1 <;> rcases hM with h2 | h2 <;> rw [h1, h2] at key <;>
    interval_cases s <;> simp_all

/-- If `3 ∤ h` and `p ≠ 3`, the equation forces `p ≡ 1`, `j` odd and `σ(h^2) ≡ 2 (mod 3)`. -/
theorem mod_three_residues {h j p : ℕ} (h3 : ¬ 3 ∣ h) (hp : p.Prime) (hp3 : p ≠ 3)
    (B : Finset ℕ) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (e : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * p ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1))) :
    p % 3 = 1 ∧ j % 2 = 1 ∧ sigma 1 (h ^ 2) % 3 = 2 := by
  have hp0 : p % 3 ≠ 0 := fun h0 =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hM := mersenne_mod_three j
  obtain ⟨h1, h2, h4⟩ := mod_three_core (a_sq_mod_three h3) (b_sq_mod_three hB) hp0
    (by omega) (phi_prod_mod_three hB) e
  exact ⟨h1, by omega, h4⟩

-- ### The prime three as the simple prime (from the earlier exploration of this step)

/-- The case `p = 3` is impossible for every admissible `h`. -/
theorem not_p_three {h j : ℕ} (hh : Odd h) (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h)
    (B : Finset ℕ) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hbd : (∏ q ∈ B, q) ^ 2 ∣ (3 + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)))
    (hn : ¬ 3 ∣ (h * ∏ q ∈ B, q) ^ 2)
    (hcard : 2 ≤ ((h * ∏ q ∈ B, q) ^ 2).primeFactors.card)
    (e : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * 3 ^ 2 =
      (3 + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1))) :
    False := by
  have hM3 : 3 ≤ 2 ^ (j + 2) - 1 := by
    have : 4 ≤ 2 ^ (j + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hXb : (∏ q ∈ B, q) ^ 2 ≤ ∏ q ∈ B, (q ^ 2 + q + 1) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' (fun q _ => by nlinarith)
  have hb0 : 0 < ∏ q ∈ B, q := Finset.prod_pos fun q hq => (hB q hq).1.pos
  have e2 : 9 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 =
      (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1) := by
    have : 4 * (9 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2) =
        4 * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1)) := by
      rw [show 4 * (9 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2) =
        4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * 3 ^ 2 by ring, e]
    omega
  have h3 : ¬ 3 ∣ h := fun hd => hn (dvd_pow (Dvd.dvd.mul_right hd _) (by norm_num))
  rcases Nat.lt_or_ge 1 h with hgt | hle
  · have hh0 : h ≠ 0 := hh.pos.ne'
    have hA : a (h ^ 2) ≤ h := by
      have heq : a (h ^ 2) = a h := by
        simp only [a, rad, Nat.primeFactors_pow _ (by norm_num : 2 ≠ 0)]
      rw [heq]
      apply Nat.le_of_dvd hh.pos
      apply a_dvd_of_no_simple_prime hh0
      intro q hq
      rcases hshape q hq with rfl | hq2
      · exact absurd (Nat.dvd_of_mem_primeFactors hq) h3
      · have := ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hh0).mp hq2
        omega
    have hS : h ^ 2 < sigma 1 (h ^ 2) := lt_sigma (by nlinarith)
    have hb2 : 0 < (∏ q ∈ B, q) ^ 2 := by positivity
    have hlow : 3 * sigma 1 (h ^ 2) * (∏ q ∈ B, q) ^ 2 ≤
        (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hM3) hXb
    rw [← e2] at hlow
    have hS3 : sigma 1 (h ^ 2) ≤ 3 * a (h ^ 2) := by
      have : 3 * sigma 1 (h ^ 2) * (∏ q ∈ B, q) ^ 2 ≤ (9 * a (h ^ 2)) * (∏ q ∈ B, q) ^ 2 := by
        simpa [mul_assoc] using hlow
      have := Nat.le_of_mul_le_mul_right this hb2
      omega
    have h5 : h ^ 2 < 3 * h := lt_of_lt_of_le hS (hS3.trans (by omega))
    have h6 : 3 ≤ h := by have := Nat.odd_iff.mp hh; omega
    nlinarith
  · have h1 : h = 1 := by have := hh.pos; omega
    subst h1
    have ha1 : a (1 ^ 2) = 1 := by simp [a, rad]
    have hs1 : sigma 1 (1 ^ 2) = 1 := by simp
    rw [ha1, hs1] at e2
    rw [hs1] at hbd
    have hBne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hcard
    obtain ⟨q₀, hq₀⟩ := hBne
    have hX31 : 31 ≤ ∏ q ∈ B, (q ^ 2 + q + 1) := by
      have h5 := (hB q₀ hq₀).2.2
      have := Finset.single_le_prod' (f := fun q => q ^ 2 + q + 1) (fun q _ => by omega) hq₀
      nlinarith
    have hbodd : (∏ q ∈ B, q).Coprime 2 := by
      apply Nat.Coprime.prod_left
      intro q hq
      apply (Nat.coprime_primes (hB q hq).1 Nat.prime_two).mpr
      have := (hB q hq).2.2
      omega
    have hcop : ((∏ q ∈ B, q) ^ 2).Coprime 4 := by
      simpa using Nat.Coprime.pow 2 2 hbodd
    have hbM : (∏ q ∈ B, q) ^ 2 ∣ 2 ^ (j + 2) - 1 := by
      have := hcop.dvd_of_dvd_mul_left hbd
      simpa using this
    have hbM' := Nat.le_of_dvd (by omega) hbM
    have hb2 : 0 < (∏ q ∈ B, q) ^ 2 := by positivity
    nlinarith

-- ### Two supplier facts

/-- A prime `q ≡ 2 (mod 3)` divides no `x² + x + 1`. -/
lemma not_dvd_phi_of_mod_three_eq_two {q x : ℕ} (hq : q.Prime) (h2 : q % 3 = 2) :
    ¬ q ∣ x ^ 2 + x + 1 := by
  intro hd
  have : Fact q.Prime := ⟨hq⟩
  have hz : (x : ZMod q) ^ 2 + x + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hx0 : (x : ZMod q) ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  have h3 : (x : ZMod q) ^ 3 = 1 := by
    linear_combination ((x : ZMod q) - 1) * hz
  have hf : (x : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hk : q - 1 = 3 * (q / 3) + 1 := by omega
  rw [hk, pow_succ, pow_mul, h3, one_pow, one_mul] at hf
  rw [hf] at hz
  have h30 : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination hz
  have hd3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3
  omega

/-- If `p ≡ 3 (mod 8)` divides `q² + q + 1` with `q ≥ 5` prime, then `q ∤ p + 1`. -/
lemma not_dvd_succ_of_dvd_phi {p q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hp8 : p % 8 = 3)
    (hpq : p ∣ q ^ 2 + q + 1) : ¬ q ∣ p + 1 := by
  intro hqp
  obtain ⟨u, hu⟩ := hpq
  obtain ⟨s, hs⟩ := hqp
  have hodd : q % 2 = 1 := Nat.odd_iff.1 (hq.odd_of_ne_two (by omega))
  have hs4 : 4 ≤ s := by
    by_contra hlt
    have hlt' : s < 4 := by omega
    interval_cases s <;> omega
  have hp1 : 1 ≤ p := by omega
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, mul_zero] at hu
      omega
    · exact h0
  have hqu : q ∣ u + 1 := by
    have h1 : (p + 1) * u = q * (q + 1) + (u + 1) := by
      calc (p + 1) * u = p * u + u := by ring
        _ = q ^ 2 + q + 1 + u := by rw [← hu]
        _ = q * (q + 1) + (u + 1) := by ring
    have h2 : q ∣ (p + 1) * u := ⟨s * u, by rw [hs]; ring⟩
    rw [h1] at h2
    exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).1 h2
  obtain ⟨t, ht⟩ := hqu
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht
      omega
    · exact h0
  have hA : 4 * q ≤ p + 1 := by
    rw [hs]
    calc 4 * q = q * 4 := by ring
      _ ≤ q * s := Nat.mul_le_mul_left q hs4
  have hB : q ≤ u + 1 := by
    rw [ht]
    exact Nat.le_mul_of_pos_right q ht1
  have hpu : p + u ≤ p * u + 1 := by nlinarith
  nlinarith [Nat.mul_le_mul hA hB, Nat.mul_le_mul_right q hq5]

-- ### The product comparison, without square roots

/-- The core inequality: `p² w² ∣ H X` and `n R_H² w² ≤ d H X` contradict the equation. -/
theorem core {p RH RC w v H C X Y n d : ℕ}
    (hp : 0 < p) (hRH : 0 < RH) (hw : 0 < w) (hv : 0 < v) (hHX : 0 < H * X)
    (e : p ^ 2 * RH * RC * w ^ 2 * v ^ 2 = (p + 1) * H * C * X * Y)
    (hdiv : p ^ 2 * w ^ 2 ∣ H * X)
    (hbHX : n * RH ^ 2 * w ^ 2 ≤ d * (H * X))
    (hY : v ^ 2 ≤ Y)
    (hineq : d * p ^ 2 * RC ^ 2 < n * (p + 1) ^ 2 * C ^ 2) : False := by
  have hP1 : p ^ 2 * w ^ 2 ≤ H * X := Nat.le_of_dvd hHX hdiv
  have h1 : (p + 1) * C * (H * X) ≤ p ^ 2 * RH * RC * w ^ 2 := by
    have hv2 : 0 < v ^ 2 := by positivity
    have : (p + 1) * C * (H * X) * v ^ 2 ≤ p ^ 2 * RH * RC * w ^ 2 * v ^ 2 := by
      calc (p + 1) * C * (H * X) * v ^ 2 ≤ (p + 1) * C * (H * X) * Y :=
            Nat.mul_le_mul_left _ hY
        _ = p ^ 2 * RH * RC * w ^ 2 * v ^ 2 := by rw [e]; ring
    exact Nat.le_of_mul_le_mul_right this hv2
  have h2 : n * RH ^ 2 * w ^ 2 * (p ^ 2 * w ^ 2) ≤ d * (H * X) * (H * X) :=
    calc n * RH ^ 2 * w ^ 2 * (p ^ 2 * w ^ 2) ≤ d * (H * X) * (p ^ 2 * w ^ 2) :=
          Nat.mul_le_mul_right _ hbHX
      _ ≤ d * (H * X) * (H * X) := Nat.mul_le_mul_left _ hP1
  have h3 : ((p + 1) * C * (H * X)) ^ 2 ≤ (p ^ 2 * RH * RC * w ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have h4 : (p ^ 2 * RH ^ 2 * w ^ 4) * (n * (p + 1) ^ 2 * C ^ 2) ≤
      (p ^ 2 * RH ^ 2 * w ^ 4) * (d * p ^ 2 * RC ^ 2) :=
    calc (p ^ 2 * RH ^ 2 * w ^ 4) * (n * (p + 1) ^ 2 * C ^ 2)
        = (n * RH ^ 2 * w ^ 2 * (p ^ 2 * w ^ 2)) * ((p + 1) ^ 2 * C ^ 2) := by ring
      _ ≤ (d * (H * X) * (H * X)) * ((p + 1) ^ 2 * C ^ 2) := Nat.mul_le_mul_right _ h2
      _ = d * ((p + 1) * C * (H * X)) ^ 2 := by ring
      _ ≤ d * (p ^ 2 * RH * RC * w ^ 2) ^ 2 := Nat.mul_le_mul_left _ h3
      _ = (p ^ 2 * RH ^ 2 * w ^ 4) * (d * p ^ 2 * RC ^ 2) := by ring
  have hpos : 0 < p ^ 2 * RH ^ 2 * w ^ 4 := by positivity
  have := Nat.le_of_mul_le_mul_left h4 hpos
  omega

/-- The equation split as `4 A₃ A_m (w v)² p² = (p+1) M S₃ S_m X Y`, with the factors of
`4 A₃` and `M S₃` distributed between the high part and the part coprime to `p w`. -/
theorem mid {p A3 Am w v M S3 Sm X Y : ℕ} (hp : p.Prime)
    (e : 4 * (A3 * Am) * (w * v) ^ 2 * p ^ 2 = (p + 1) * (M * (S3 * Sm) * (X * Y)))
    (hSm : Am ^ 2 ≤ Sm) (hAm : 0 < Am) (hYv : v ^ 2 ≤ Y)
    (hw : 0 < w) (hv : 0 < v) (hX : 0 < X)
    (hc1 : Nat.Coprime (p * w) (p + 1)) (hcY : Nat.Coprime (p * w) Y) :
    ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 →
      False := by
  intro RH0 RC H0 C n d nX dX hsA hsS hbH hXw hH0 hRH0 hcC hineq
  have hSm0 : 0 < Sm := lt_of_lt_of_le (by positivity) hSm
  have e' : p ^ 2 * (RH0 * Am) * RC * w ^ 2 * v ^ 2 = (p + 1) * (H0 * Sm) * C * X * Y := by
    calc p ^ 2 * (RH0 * Am) * RC * w ^ 2 * v ^ 2 = (RH0 * RC) * Am * (w * v) ^ 2 * p ^ 2 := by
          ring
      _ = 4 * (A3 * Am) * (w * v) ^ 2 * p ^ 2 := by rw [← hsA]; ring
      _ = (p + 1) * (M * (S3 * Sm) * (X * Y)) := e
      _ = (p + 1) * ((M * S3) * Sm) * X * Y := by ring
      _ = (p + 1) * (H0 * Sm) * C * X * Y := by rw [hsS]; ring
  have hdiv : p ^ 2 * w ^ 2 ∣ (H0 * Sm) * X := by
    have hcop : Nat.Coprime (p ^ 2 * w ^ 2) ((p + 1) * C * Y) := by
      rw [← mul_pow]
      exact Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right (Nat.Coprime.mul_right hc1 hcC) hcY)
    apply hcop.dvd_of_dvd_mul_right
    refine ⟨RH0 * Am * RC * v ^ 2, ?_⟩
    calc (H0 * Sm) * X * ((p + 1) * C * Y) = (p + 1) * (H0 * Sm) * C * X * Y := by ring
      _ = p ^ 2 * (RH0 * Am) * RC * w ^ 2 * v ^ 2 := e'.symm
      _ = p ^ 2 * w ^ 2 * (RH0 * Am * RC * v ^ 2) := by ring
  have hbHX : (n * nX) * (RH0 * Am) ^ 2 * w ^ 2 ≤ (d * dX) * ((H0 * Sm) * X) := by
    have h1 : n * (RH0 * Am) ^ 2 ≤ d * (H0 * Sm) :=
      calc n * (RH0 * Am) ^ 2 = (n * RH0 ^ 2) * Am ^ 2 := by ring
        _ ≤ (d * H0) * Sm := Nat.mul_le_mul hbH hSm
        _ = d * (H0 * Sm) := by ring
    calc (n * nX) * (RH0 * Am) ^ 2 * w ^ 2 = (n * (RH0 * Am) ^ 2) * (nX * w ^ 2) := by ring
      _ ≤ (d * (H0 * Sm)) * (dX * X) := Nat.mul_le_mul h1 hXw
      _ = (d * dX) * ((H0 * Sm) * X) := by ring
  refine core hp.pos (by positivity) hw hv (by positivity) e' hdiv hbHX hYv ?_
  calc (d * dX) * p ^ 2 * RC ^ 2 = d * dX * p ^ 2 * RC ^ 2 := by ring
    _ < n * nX * (p + 1) ^ 2 * C ^ 2 := hineq
    _ = (n * nX) * (p + 1) ^ 2 * C ^ 2 := by ring

-- ### Splitting `B` and `h`

/-- Split `B` along `S = {q ∈ B : p ∣ q² + q + 1}`. -/
lemma split_B {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (B : Finset ℕ)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) :
    ∃ S : Finset ℕ, ∃ v Y : ℕ,
      (∀ q ∈ S, q ∈ B ∧ p ∣ q ^ 2 + q + 1) ∧
      (∏ q ∈ B, q) = (∏ q ∈ S, q) * v ∧
      (∏ q ∈ B, (q ^ 2 + q + 1)) = (∏ q ∈ S, (q ^ 2 + q + 1)) * Y ∧
      0 < v ∧ v ^ 2 ≤ Y ∧
      Nat.Coprime (p * ∏ q ∈ S, q) Y ∧ Nat.Coprime (p * ∏ q ∈ S, q) (p + 1) := by
  refine ⟨B.filter (fun q => p ∣ q ^ 2 + q + 1),
    (∏ q ∈ B.filter (fun q => ¬ p ∣ q ^ 2 + q + 1), q),
    (∏ q ∈ B.filter (fun q => ¬ p ∣ q ^ 2 + q + 1), (q ^ 2 + q + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact Finset.mem_filter.1 hq
  · exact (Finset.prod_filter_mul_prod_filter_not B _ _).symm
  · exact (Finset.prod_filter_mul_prod_filter_not B _ _).symm
  · exact Finset.prod_pos fun q hq => (hB q (Finset.mem_filter.1 hq).1).1.pos
  · rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ => by nlinarith
  · apply Nat.Coprime.mul_left
    · exact Nat.Coprime.prod_right fun q hq =>
        (Nat.Prime.coprime_iff_not_dvd hp).2 (Finset.mem_filter.1 hq).2
    · apply Nat.Coprime.prod_left
      intro q hq
      apply Nat.Coprime.prod_right
      intro q' _
      have hqB := hB q (Finset.mem_filter.1 hq).1
      exact (Nat.Prime.coprime_iff_not_dvd hqB.1).2
        (not_dvd_phi_of_mod_three_eq_two hqB.1 hqB.2.1)
  · apply Nat.Coprime.mul_left
    · simp
    · apply Nat.Coprime.prod_left
      intro q hq
      obtain ⟨hqB, hpq⟩ := Finset.mem_filter.1 hq
      have hq' := hB q hqB
      exact (Nat.Prime.coprime_iff_not_dvd hq'.1).2
        (not_dvd_succ_of_dvd_phi hq'.1 hq'.2.2 hp8 hpq)

/-- Split `h = 3^k m` with `3 ∤ m`; every prime of `m` is repeated. -/
lemma split_h {h : ℕ} (hh : Odd h) (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) :
    ∃ k m : ℕ, h = 3 ^ k * m ∧ ¬ 3 ∣ m ∧ 0 < m ∧
      sigma 1 (h ^ 2) = sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2) ∧
      a (h ^ 2) = a (3 ^ (2 * k)) * a (m ^ 2) ∧
      a (m ^ 2) ≤ m ∧ m ^ 2 ≤ sigma 1 (m ^ 2) ∧ 0 < a (m ^ 2) := by
  obtain ⟨k, m, hm3, hhm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh.pos.ne' 3 (by norm_num)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hhm
      exact absurd hhm hh.pos.ne'
    · exact h0
  have hc : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm3
  have hc2 : Nat.Coprime (3 ^ (2 * k)) (m ^ 2) := Nat.Coprime.pow _ _ hc
  have hh2 : h ^ 2 = 3 ^ (2 * k) * m ^ 2 := by rw [hhm]; ring
  refine ⟨k, m, hhm, hm3, hm0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh2]
    exact isMultiplicative_sigma.map_mul_of_coprime hc2
  · rw [hh2]
    exact a_mul_of_coprime hc2
  · have heq : a (m ^ 2) = a m := by
      simp only [a, rad, Nat.primeFactors_pow _ (by norm_num : 2 ≠ 0)]
    rw [heq]
    apply Nat.le_of_dvd hm0
    apply a_dvd_of_no_simple_prime hm0.ne'
    intro l hl
    have hlp := Nat.prime_of_mem_primeFactors hl
    have hlm := Nat.dvd_of_mem_primeFactors hl
    have hlh : l ∈ h.primeFactors := by
      apply hlp.mem_primeFactors _ hh.pos.ne'
      rw [hhm]
      exact Dvd.dvd.mul_left hlm _
    rcases hshape l hlh with rfl | hl2
    · exact absurd hlm hm3
    · have hcl : Nat.Coprime (l ^ 2) (3 ^ k) := by
        apply Nat.Coprime.pow
        exact (Nat.coprime_primes hlp Nat.prime_three).2 (fun h3 => hm3 (h3 ▸ hlm))
      have hl2m : l ^ 2 ∣ m := by
        apply hcl.dvd_of_dvd_mul_left
        rw [← hhm]
        exact hl2
      have := (hlp.pow_dvd_iff_le_factorization hm0.ne').mp hl2m
      omega
  · rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact (lt_sigma (by nlinarith)).le
    · have : m = 1 := by omega
      subst this
      simp
  · exact pow_pos (rad_pos _) 2

-- ### Small values

lemma a_three_zero : a (3 ^ (2 * 0)) = 1 := by simp [a, rad]

lemma sigma_three_zero : sigma 1 (3 ^ (2 * 0)) = 1 := by simp

lemma a_three_pos (k : ℕ) (hk : 1 ≤ k) : a (3 ^ (2 * k)) = 9 := by
  rw [a_prime_pow Nat.prime_three (by omega)]
  norm_num

lemma sigma_three_one : sigma 1 (3 ^ (2 * 1)) = 13 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  simp [Finset.sum_range_succ]

lemma sigma_three_two : sigma 1 (3 ^ (2 * 2)) = 121 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  simp [Finset.sum_range_succ]

lemma sigma_three_gt (k c : ℕ) (hk : c ≤ k) (hc : 1 ≤ c) : 3 ^ (2 * c) < sigma 1 (3 ^ (2 * k)) := by
  have h1 : 1 < 3 ^ (2 * k) := Nat.one_lt_pow (by omega) (by norm_num)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) (lt_sigma h1)

lemma sigma_three_ge81 (k : ℕ) (hk : 2 ≤ k) : 81 ≤ sigma 1 (3 ^ (2 * k)) := by
  have := sigma_three_gt k 2 hk (by norm_num)
  norm_num at this
  omega

lemma sigma_three_ge729 (k : ℕ) (hk : 3 ≤ k) : 729 ≤ sigma 1 (3 ^ (2 * k)) := by
  have := sigma_three_gt k 3 hk (by norm_num)
  norm_num at this
  omega

/-- The three possibilities for the factor of `3` in `h`. -/
lemma k_cases (k : ℕ) : (a (3 ^ (2 * k)) = 1 ∧ sigma 1 (3 ^ (2 * k)) = 1) ∨
    (a (3 ^ (2 * k)) = 9 ∧ sigma 1 (3 ^ (2 * k)) = 13) ∨
    (a (3 ^ (2 * k)) = 9 ∧ 81 ≤ sigma 1 (3 ^ (2 * k))) := by
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
  · exact Or.inl ⟨a_three_zero, sigma_three_zero⟩
  · exact Or.inr (Or.inl ⟨a_three_pos 1 le_rfl, sigma_three_one⟩)
  · exact Or.inr (Or.inr ⟨a_three_pos k (by omega), sigma_three_ge81 k hk⟩)

lemma mersenne_ge {j : ℕ} (hj : 3 ≤ j) : 31 ≤ 2 ^ (j + 2) - 1 := by
  have : 32 ≤ 2 ^ (j + 2) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `p w` is coprime to a prime `r` different from `p` and from every `q ∈ S`. -/
lemma coprime_pw_prime {p r : ℕ} {S : Finset ℕ} (hp : p.Prime) (hS : ∀ q ∈ S, q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hqr : ∀ q ∈ S, q ≠ r) : Nat.Coprime (p * ∏ q ∈ S, q) r :=
  Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 hpr)
    (Nat.Coprime.prod_left fun q hq => (Nat.coprime_primes (hS q hq) hr).2 (hqr q hq))

/-- `133 w² ≤ 121 X` when `11 ∈ S`. -/
lemma prod_bound_eleven {S : Finset ℕ} (h11 : 11 ∈ S) :
    133 * (∏ q ∈ S, q) ^ 2 ≤ 121 * ∏ q ∈ S, (q ^ 2 + q + 1) := by
  have e1 := Finset.mul_prod_erase S (fun q => q) h11
  have e2 := Finset.mul_prod_erase S (fun q => q ^ 2 + q + 1) h11
  have hle : (∏ q ∈ S.erase 11, q) ^ 2 ≤ ∏ q ∈ S.erase 11, (q ^ 2 + q + 1) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ => by nlinarith
  rw [← e1, ← e2]
  nlinarith

/-- If `p ≡ 3 (mod 8)` is a prime divisor of `11² + 11 + 1 = 7 · 19`, then `p = 19`. -/
lemma p_eq_19 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hd : p ∣ 11 ^ 2 + 11 + 1) : p = 19 := by
  have h133 : p ∣ 7 * 19 := by
    norm_num at hd ⊢
    exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h133 with h7 | h19
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h7
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h19

/-- The case `h = 9 m`, `p = 11`, `j = 0`: the equation forces `m = 1`, `B = ∅`. -/
lemma eleven_case {m : ℕ} (B : Finset ℕ) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (ham : a (m ^ 2) ≤ m)
    (hcard : 2 ≤ ((3 ^ 2 * m * ∏ q ∈ B, q) ^ 2).primeFactors.card)
    (e : a (m ^ 2) * (∏ q ∈ B, q) ^ 2 = sigma 1 (m ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1)) :
    False := by
  have hb0 : 0 < ∏ q ∈ B, q := Finset.prod_pos fun q hq => (hB q hq).1.pos
  have hXb : (∏ q ∈ B, q) ^ 2 ≤ ∏ q ∈ B, (q ^ 2 + q + 1) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ => by nlinarith
  rcases Nat.lt_or_ge 1 m with hm1 | hm1
  · have hs : m ^ 2 < sigma 1 (m ^ 2) := lt_sigma (by nlinarith)
    have hlt : a (m ^ 2) < sigma 1 (m ^ 2) := by nlinarith
    have hb2 : 0 < (∏ q ∈ B, q) ^ 2 := by positivity
    have : a (m ^ 2) * (∏ q ∈ B, q) ^ 2 < sigma 1 (m ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1) :=
      calc a (m ^ 2) * (∏ q ∈ B, q) ^ 2 < sigma 1 (m ^ 2) * (∏ q ∈ B, q) ^ 2 :=
            mul_lt_mul_of_pos_right hlt hb2
        _ ≤ sigma 1 (m ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1) := Nat.mul_le_mul_left _ hXb
    exact (ne_of_lt this) e
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hcard
    have hm : m = 1 := by omega
    subst hm
    have ha1 : a (1 ^ 2) = 1 := by simp [a, rad]
    have hs1 : sigma 1 (1 ^ 2) = 1 := by simp
    rw [ha1, hs1, one_mul, one_mul] at e
    rcases B.eq_empty_or_nonempty with hB0 | hBne
    · subst hB0
      rw [Finset.prod_empty] at hcard
      have h81 : (3 ^ 2 * 1 * 1) ^ 2 = 3 ^ 4 := by norm_num
      rw [h81, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three] at hcard
      simp at hcard
    · have hlt : (∏ q ∈ B, q) ^ 2 < ∏ q ∈ B, (q ^ 2 + q + 1) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_lt_prod_of_nonempty (fun q hq => pow_pos (hB q hq).1.pos 2)
          (fun q _ => by nlinarith) hBne
      exact (ne_of_lt hlt) e

/-- The equation for `p = 11`, `j = 0`, `h = 9 m` after cancelling `4 · 9 · 121 = 12 · 3 · 121`. -/
lemma eleven_reduce {A Sg b2 XB Am Sm : ℕ} (hA : A = 9 * Am) (hS : Sg = 121 * Sm)
    (e : 4 * A * b2 * 11 ^ 2 = (11 + 1) * ((2 ^ (0 + 2) - 1) * Sg * XB)) : Am * b2 = Sm * XB := by
  subst hA hS
  have : 4356 * (Am * b2) = 4356 * (Sm * XB) := by
    calc 4356 * (Am * b2) = 4 * (9 * Am) * b2 * 11 ^ 2 := by ring
      _ = (11 + 1) * ((2 ^ (0 + 2) - 1) * (121 * Sm) * XB) := e
      _ = 4356 * (Sm * XB) := by
          rw [show (2 : ℕ) ^ (0 + 2) - 1 = 3 by norm_num]
          ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

-- ### The cases

/-- The shape of the final inequality: `K₁ p² < K₂ (p+1)²` from `K₁ ≤ K₂`, `K₂ > 0`. -/
lemma ineq_shape {p d dX RC n nX C : ℕ} (hK : d * dX * RC ^ 2 ≤ n * nX * C ^ 2)
    (hK2 : 0 < n * nX * C ^ 2) : d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 := by
  have h1 : p ^ 2 < (p + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self p) (by norm_num)
  calc d * dX * p ^ 2 * RC ^ 2 = (d * dX * RC ^ 2) * p ^ 2 := by ring
    _ ≤ (n * nX * C ^ 2) * p ^ 2 := Nat.mul_le_mul_right _ hK
    _ < (n * nX * C ^ 2) * (p + 1) ^ 2 := mul_lt_mul_of_pos_left h1 hK2
    _ = n * nX * (p + 1) ^ 2 * C ^ 2 := by ring

/-- `j ∈ {1, 2}`: the factor `M ∈ {7, 15}` of the prime two is coprime to `p w`. -/
theorem case_low {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : 7 ≤ M) (cM : Nat.Coprime (p * w) M)
    (c13 : Nat.Coprime (p * w) 13)
    (hk : (A3 = 1 ∧ S3 = 1) ∨ (A3 = 9 ∧ S3 = 13) ∨ (A3 = 9 ∧ 81 ≤ S3)) : False := by
  have hM2 : 49 ≤ M ^ 2 := by nlinarith
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hS⟩
  · exact key 1 4 1 M 1 1 1 1 (by norm_num) (by ring) (by norm_num) hXw (by norm_num)
      (by norm_num) cM (ineq_shape (by linarith) (by linarith))
  · exact key 1 36 1 (13 * M) 1 1 1 1 (by norm_num) (by ring) (by norm_num) hXw (by norm_num)
      (by norm_num) (Nat.Coprime.mul_right c13 cM) (ineq_shape (by nlinarith) (by nlinarith))
  · exact key 9 4 S3 M 1 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by omega)
      (by norm_num) cM (ineq_shape (by linarith) (by linarith))

/-- `j ≥ 3`: the factor `M ≥ 31` of the prime two joins the high part. -/
theorem case_high {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : 31 ≤ M) (c13 : Nat.Coprime (p * w) 13)
    (hk : (A3 = 1 ∧ S3 = 1) ∨ (A3 = 9 ∧ S3 = 13) ∨ (A3 = 9 ∧ 81 ≤ S3)) : False := by
  have c1 : Nat.Coprime (p * w) 1 := Nat.coprime_one_right _
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hS⟩
  · exact key 4 1 M 1 1 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by omega)
      (by norm_num) c1 (ineq_shape (by norm_num) (by norm_num))
  · exact key 4 9 M 13 1 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by omega)
      (by norm_num) c13 (ineq_shape (by norm_num) (by norm_num))
  · have hMS : 31 * 81 ≤ M * S3 := Nat.mul_le_mul hM hS
    exact key 36 1 (M * S3) 1 1 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by linarith)
      (by norm_num) c1 (ineq_shape (by norm_num) (by norm_num))

/-- `j = 0`, `3 ∥ h`: `C = 3 · 13` against `R_C = 4 · 9`. -/
theorem case_j0_k1 {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : M = 3) (hA : A3 = 9) (hS : S3 = 13)
    (c3 : Nat.Coprime (p * w) 3) (c13 : Nat.Coprime (p * w) 13) : False := by
  subst hM hA hS
  exact key 1 36 1 (3 * 13) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) hXw (by norm_num)
    (by norm_num) (Nat.Coprime.mul_right c3 c13) (ineq_shape (by norm_num) (by norm_num))

/-- `j = 0`, `3³ ∣ h`: the high factor `σ(3^(2k)) ≥ 9 · 81` gains a factor `9`. -/
theorem case_j0_k3 {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : M = 3) (hA : A3 = 9) (hS : 729 ≤ S3)
    (c3 : Nat.Coprime (p * w) 3) : False := by
  subst hM hA
  exact key 9 4 S3 3 9 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by omega)
    (by norm_num) c3 (ineq_shape (by norm_num) (by norm_num))

/-- `j = 0`, `3² ∥ h`, `p ≠ 11`, `11 ∉ S`: `σ(3⁴) = 11²` is coprime to `p w`. -/
theorem case_j0_k2_far {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : M = 3) (hA : A3 = 9) (hS : S3 = 121)
    (c3 : Nat.Coprime (p * w) 3) (c11 : Nat.Coprime (p * w) 11) : False := by
  subst hM hA hS
  exact key 1 36 1 (3 * (11 * 11)) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) hXw
    (by norm_num) (by norm_num) (Nat.Coprime.mul_right c3 (Nat.Coprime.mul_right c11 c11))
    (ineq_shape (by norm_num) (by norm_num))

/-- `j = 0`, `3² ∥ h`, `11 ∈ S`, so `p = 19`: `81 (HX)² ≥ 133 p² R² w⁴` and `25 · 133 > 57²`. -/
theorem case_j0_k2_19 {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hX133 : 133 * w ^ 2 ≤ 121 * X) (hp : p = 19) (hM : M = 3) (hA : A3 = 9) (hS : S3 = 121)
    (c3 : Nat.Coprime (p * w) 3) : False := by
  subst hp hM hA hS
  exact key 9 4 121 3 121 81 133 121 (by norm_num) (by norm_num) (by norm_num) hX133
    (by norm_num) (by norm_num) c3 (by norm_num)

-- ### The statement

theorem solution_proof : OMA.R_oeis_a078615_R1_H1_R1.H1 := by
  intro h j hh hshape D p hp hp8 _ B hB b T Z hbd _ hn hcard _ e
  have e0 : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * p ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1)) := e
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact not_p_three hh hshape B hB hbd hn hcard e0
  have hp11 : 11 ≤ p := by have := hp.two_le; omega
  obtain ⟨k, m, hhm, hm3, -, hσ, ha, ham, hsm, ham0⟩ := split_h hh hshape
  obtain ⟨S, v, Y, hS1, hb, hXY, hv0, hYv, hcY, hc1⟩ := split_B hp hp8 B hB
  have hSp : ∀ q ∈ S, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q := fun q hq => hB q (hS1 q hq).1
  have hSpr : ∀ q ∈ S, q.Prime := fun q hq => (hSp q hq).1
  have hw0 : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hSp q hq).1.pos
  have hX0 : 0 < ∏ q ∈ S, (q ^ 2 + q + 1) := Finset.prod_pos fun q _ => by positivity
  have hXw1 : 1 * (∏ q ∈ S, q) ^ 2 ≤ 1 * ∏ q ∈ S, (q ^ 2 + q + 1) := by
    rw [one_mul, one_mul, ← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ => by nlinarith
  have e1 : 4 * (a (3 ^ (2 * k)) * a (m ^ 2)) * ((∏ q ∈ S, q) * v) ^ 2 * p ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * (sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2)) *
        ((∏ q ∈ S, (q ^ 2 + q + 1)) * Y)) := by
    rw [← ha, ← hσ, ← hb, ← hXY]
    exact e0
  have hSm : a (m ^ 2) ^ 2 ≤ sigma 1 (m ^ 2) := le_trans (Nat.pow_le_pow_left ham 2) hsm
  have key := mid hp e1 hSm ham0 hYv hw0 hv0 hX0 hc1 hcY
  -- coprimality of `p w` with the small primes
  have hq3 : ∀ q ∈ S, q ≠ 3 := fun q hq h3 => by have := (hSp q hq).2.2; omega
  have hq7 : ∀ q ∈ S, q ≠ 7 := fun q hq h7 => by have := (hSp q hq).2.1; omega
  have hq13 : ∀ q ∈ S, q ≠ 13 := fun q hq h13 => by have := (hSp q hq).2.1; omega
  have hq5 : ∀ q ∈ S, q ≠ 5 := by
    intro q hq h5
    have hd := (hS1 q hq).2
    rw [h5] at hd
    have h31 : p ∣ 31 := by
      norm_num at hd
      exact hd
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h31
    omega
  have c3 : Nat.Coprime (p * ∏ q ∈ S, q) 3 :=
    coprime_pw_prime hp hSpr Nat.prime_three hp3 hq3
  have c5 : Nat.Coprime (p * ∏ q ∈ S, q) 5 :=
    coprime_pw_prime hp hSpr (by norm_num) (by omega) hq5
  have c7 : Nat.Coprime (p * ∏ q ∈ S, q) 7 :=
    coprime_pw_prime hp hSpr (by norm_num) (by omega) hq7
  have c13 : Nat.Coprime (p * ∏ q ∈ S, q) 13 :=
    coprime_pw_prime hp hSpr (by norm_num) (by omega) hq13
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
  · -- `j = 0`, `M = 3`: three divides `h`
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h3 : ¬ 3 ∣ h := by
        rw [hhm, pow_zero, one_mul]
        exact hm3
      have := (mod_three_residues h3 hp hp3 B hB e0).2.1
      omega
    have hM : (2 : ℕ) ^ (0 + 2) - 1 = 3 := by norm_num
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk
    · exact case_j0_k1 key hXw1 hM (a_three_pos 1 le_rfl) sigma_three_one c3 c13
    · by_cases hp11' : p = 11
      · subst hp11'
        refine eleven_case B hB ham (by rw [hhm] at hcard; exact hcard) ?_
        refine eleven_reduce ?_ ?_ e0
        · rw [ha, a_three_pos 2 (by norm_num)]
        · rw [hσ, sigma_three_two]
      · by_cases h11 : 11 ∈ S
        · exact case_j0_k2_19 key (prod_bound_eleven h11) (p_eq_19 hp hp8 (hS1 11 h11).2) hM
            (a_three_pos 2 (by norm_num)) sigma_three_two c3
        · exact case_j0_k2_far key hXw1 hM (a_three_pos 2 (by norm_num)) sigma_three_two c3
            (coprime_pw_prime hp hSpr (by norm_num) hp11' (fun q hq hq11 => h11 (hq11 ▸ hq)))
    · exact case_j0_k3 key hXw1 hM (a_three_pos k (by omega)) (sigma_three_ge729 k hk) c3
  · -- `j = 1`, `M = 7`
    refine case_low key hXw1 (by norm_num) ?_ c13 (k_cases k)
    rw [show (2 : ℕ) ^ (1 + 2) - 1 = 7 by norm_num]
    exact c7
  · -- `j = 2`, `M = 15 = 3 · 5`
    refine case_low key hXw1 (by norm_num) ?_ c13 (k_cases k)
    rw [show (2 : ℕ) ^ (2 + 2) - 1 = 3 * 5 by norm_num]
    exact Nat.Coprime.mul_right c3 c5
  · -- `j ≥ 3`, `M ≥ 31`
    exact case_high key hXw1 (mersenne_ge hj) c13 (k_cases k)

end OMA.A078615Ratio

theorem OMA.solution : OMA.R_oeis_a078615_R1_H1_R1.H1 := OMA.A078615Ratio.solution_proof
