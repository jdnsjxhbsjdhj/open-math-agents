import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1
import Mathlib

/-!
Reduction of Lichtman Theorem 1.2 (quadrilinear von Mangoldt mean value theorem)

We reduce `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1` to four
canonical analytic number theory inputs following Section 5 of Lichtman (arXiv:2211.09641):

* `H1`: Prime Number Theorem in Chebyshev theta form `|theta(N) - N| <= eps * N`.
* `H2`: Quadrilinear sieve asymptotics (Lichtman Proposition 5.2, r in {0, 1}) for `z`-rough
  numbers and `p * m` with `z < p <= w` and `P^-(m) > z`, where `z = x^(1/7 + 1/1000)` and
  `w = x^(3/7 - 1/1000)`.
* `H3`: Quadrilinear Type II semiprime estimate (Lichtman Proposition 5.1) for `p * m` with
  `w < p <= sqrt(Y)` and `P^-(m) >= p`.
* `H4`: Quadrilinear 3+ prime-factor estimate (Lichtman Propositions 5.3 and 5.4) for
  `p1 * p2 * m` with `z < p2 < p1 <= w` and `P^-(m) >= p2`.

Inside `main`, we completely formalize:
1. Proper prime-power elimination via `tau_5` divisor moments and Cauchy-Schwarz
   (`O(Y^(3/4) (log Y)^14)`).
2. Elementary Euler totient upper bound `sum_{u in box} 1 / phi(q(u)) <= 256` via
   supermultiplicativity of `phi` and `sum_{n <= B} n / phi(n) <= 3 * B`.
3. PNT main-term replacement `theta(Y) <-> c_x * x`.
4. Discrete Abel summation converting `theta(Y; q, 1) - theta(Y)/phi(q)` to
   `pi(k; q, 1) - pi(k)/phi(q)` with elementary elimination of `1 <= k <= delta * Y`
   (zero Brun-Titchmarsh needed).
5. Elimination of primes `p <= sqrt(Y)` (using `q(u) > sqrt(Y)`) and non-coprime primes
   `p | q(u)` (via `2^(omega(q)) <= q`).
6. Exact pointwise two-step Buchstab identity on `(sqrt(Y), k]` decomposing prime indicators
   into the four sieve/Type-II/multilinear weights with zero remainder.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1

/-- Prime Number Theorem in Chebyshev theta form: `|theta(N) - N| <= eps * N` for large `N`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    |(∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)) - (N : ℝ)| ≤ ε * (N : ℝ)

/-- Quadrilinear sieve asymptotics (Lichtman Proposition 5.2, r in {0, 1}) uniformly on `(K, Y]`. -/
def H2 : Prop :=
  ∀ (c_x a_r b_r a_s b_s a_t b_t a_m b_m : ℝ),
    1 ≤ c_x → c_x ≤ 2 →
    1 ≤ a_r → a_r < b_r → b_r ≤ 9 / 8 →
    1 ≤ a_s → a_s < b_s → b_s ≤ 9 / 8 →
    1 ≤ a_t → a_t < b_t → b_t ≤ 9 / 8 →
    1 ≤ a_m → a_m < b_m → b_m ≤ 9 / 8 →
    ∀ (rough : Bool) (δ ε : ℝ), 0 < δ → δ < 1 → 0 < ε →
      ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
        let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
        let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
        let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
        let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
        let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
        let Y := ⌊c_x * x⌋₊
        let K := ⌊δ * (Y : ℝ)⌋₊
        let z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
        let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
        ∀ k ∈ Finset.Ioc K Y,
          |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
            (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) *
              ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
               (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
                 (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
            ε * x / Real.log x ∧
          |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
            (((Finset.Ioc z w).filter
              (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) *
              ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
               (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
                 (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
            ε * x / Real.log x

/-- Quadrilinear Type II semiprime estimate (Lichtman Proposition 5.1) uniformly on `(K, Y]`. -/
def H3 : Prop :=
  ∀ (c_x a_r b_r a_s b_s a_t b_t a_m b_m : ℝ),
    1 ≤ c_x → c_x ≤ 2 →
    1 ≤ a_r → a_r < b_r → b_r ≤ 9 / 8 →
    1 ≤ a_s → a_s < b_s → b_s ≤ 9 / 8 →
    1 ≤ a_t → a_t < b_t → b_t ≤ 9 / 8 →
    1 ≤ a_m → a_m < b_m → b_m ≤ 9 / 8 →
    ∀ (rough : Bool) (δ ε : ℝ), 0 < δ → δ < 1 → 0 < ε →
      ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
        let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
        let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
        let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
        let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
        let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
        let Y := ⌊c_x * x⌋₊
        let K := ⌊δ * (Y : ℝ)⌋₊
        let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
        ∀ k ∈ Finset.Ioc K Y,
          |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
            (((Finset.Ioc w (Nat.sqrt Y)).filter
              (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, p ≤ q)).card : ℝ) *
              ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
               (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
                 (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
            ε * x / Real.log x

/-- Quadrilinear 3+ prime-factor estimate (Lichtman Propositions 5.3 & 5.4) uniformly on `(K, Y]`. -/
def H4 : Prop :=
  ∀ (c_x a_r b_r a_s b_s a_t b_t a_m b_m : ℝ),
    1 ≤ c_x → c_x ≤ 2 →
    1 ≤ a_r → a_r < b_r → b_r ≤ 9 / 8 →
    1 ≤ a_s → a_s < b_s → b_s ≤ 9 / 8 →
    1 ≤ a_t → a_t < b_t → b_t ≤ 9 / 8 →
    1 ≤ a_m → a_m < b_m → b_m ≤ 9 / 8 →
    ∀ (rough : Bool) (δ ε : ℝ), 0 < δ → δ < 1 → 0 < ε →
      ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
        let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
        let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
        let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
        let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
        let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
        let Y := ⌊c_x * x⌋₊
        let K := ⌊δ * (Y : ℝ)⌋₊
        let z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
        let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
        ∀ k ∈ Finset.Ioc K Y,
          |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
            ((((Finset.Ioc z w ×ˢ Finset.Ioc z w).filter
              (fun pair => pair.2.Prime ∧ pair.1.Prime ∧ pair.2 < pair.1 ∧
                pair.1 * pair.2 ∣ n ∧ ∀ q ∈ (n / (pair.1 * pair.2)).primeFactors, pair.2 ≤ q)).card : ℕ) : ℝ) *
              ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
               (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
                 (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
            ε * x / Real.log x

section Helpers

/- Section 1: Divisor function moments and proper prime-power bound -/

private lemma tau_zero_right (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d) (k : ℕ) :
    tau k 0 = 0 := by
  cases k with
  | zero => simp [h0]
  | succ k => simp [hs]

private lemma tau_mul_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (k a b : ℕ) : tau k (a * b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    rw [h0, h0, h0]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [ha, hb]
  | succ k ih =>
    rw [hs, hs, hs]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨hdab, hab0⟩ := hd
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdab
      refine Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Nat.mem_divisors.mpr ⟨hd₁, ha0⟩
      · exact Nat.mem_divisors.mpr ⟨hd₂, hb0⟩
    calc ∑ d ∈ (a * b).divisors, tau k d
        ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2), tau k d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k (p.1 * p.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k p.1 * tau k p.2 :=
          Finset.sum_le_sum (fun p _ => ih p.1 p.2)
      _ = (∑ x ∈ a.divisors, tau k x) * (∑ y ∈ b.divisors, tau k y) := by
          rw [Finset.sum_product, Finset.sum_mul]
          congr 1
          ext x
          rw [Finset.mul_sum]

private lemma tau_conv (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (A B n : ℕ) :
    ∑ d ∈ n.divisors, tau A d * tau B (n / d) = tau (A + B + 1) n := by
  induction B generalizing n with
  | zero =>
    simp only [Nat.add_zero, hs]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
       Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
    simp [h0, hnd0]
  | succ B ih =>
    have hstep : A + (B + 1) + 1 = (A + B + 1) + 1 := by omega
    rw [hstep, hs]
    have h1 : ∑ m ∈ n.divisors, tau (A + B + 1) m =
        ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau A d * tau B (m / d) := by
      refine Finset.sum_congr rfl (fun m _ => (ih m).symm)
    rw [h1]
    have h2 : ∑ d ∈ n.divisors, tau A d * tau (B + 1) (n / d) =
        ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors, tau A d * tau B ((n / d) / e) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [hs, Finset.mul_sum]
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
      refine Finset.sum_bij (fun e _ => (n / d) / e) ?_ ?_ ?_ ?_
      · intro e he
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hnd0⟩
      · intro e₁ he₁ e₂ he₂ heq
        have h1d : e₁ ∣ n / d := (Nat.mem_divisors.mp he₁).1
        have h2d : e₂ ∣ n / d := (Nat.mem_divisors.mp he₂).1
        calc e₁ = (n / d) / ((n / d) / e₁) := (Nat.div_div_self h1d hnd0).symm
          _ = (n / d) / ((n / d) / e₂) := by rw [heq]
          _ = e₂ := Nat.div_div_self h2d hnd0
      · intro e he
        have hed : e ∣ n / d := (Nat.mem_divisors.mp he).1
        refine ⟨(n / d) / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hed, hnd0⟩, ?_⟩
        exact Nat.div_div_self hed hnd0
      · intro e he
        have hed : e ∣ n / d := (Nat.mem_divisors.mp he).1
        rw [Nat.div_div_self hed hnd0]
    rw [h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨n / p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, e⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hdn, hn0⟩, ⟨hend, hnd0⟩⟩ := hp
      have hde_dvd : d * e ∣ n := by
        obtain ⟨k, hk⟩ := hend
        refine ⟨k, ?_⟩
        have hmul := Nat.mul_div_cancel' hdn
        calc n = d * (n / d) := hmul.symm
          _ = d * (e * k) := by rw [hk]
          _ = d * e * k := (Nat.mul_assoc d e k).symm
      have he_dvd : e ∣ n := dvd_trans (dvd_mul_left e d) hde_dvd
      have hne0 : n / e ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos he_dvd (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) he_dvd⟩
      have hd_ne : d ∣ n / e := by
        obtain ⟨k, hk⟩ := hde_dvd
        refine ⟨k, ?_⟩
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (Nat.pos_of_ne_zero hn0)
        rw [hk, show d * e * k = e * (d * k) by ring, Nat.mul_div_cancel_left _ he_pos]
      exact ⟨⟨Nat.div_dvd_of_dvd he_dvd, hn0⟩, ⟨hd_ne, hne0⟩⟩
    · intro ⟨d₁, e₁⟩ hp₁ ⟨d₂, e₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨hm, hd⟩ := heq
      have h1 : d₁ = d₂ := eq_of_heq hd
      subst h1
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have hn0 : n ≠ 0 := hp₁.1.2
      have he₁ : e₁ ∣ n := dvd_trans hp₁.2.1 (Nat.div_dvd_of_dvd hp₁.1.1)
      have he₂ : e₂ ∣ n := dvd_trans hp₂.2.1 (Nat.div_dvd_of_dvd hp₂.1.1)
      have h2 : e₁ = e₂ := by
        calc e₁ = n / (n / e₁) := (Nat.div_div_self he₁ hn0).symm
          _ = n / (n / e₂) := by rw [hm]
          _ = e₂ := Nat.div_div_self he₂ hn0
      subst h2
      rfl
    · intro ⟨m, d⟩ hmd
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hmd
      obtain ⟨⟨hmn, hn0⟩, ⟨hdm, hm0⟩⟩ := hmd
      have hdn : d ∣ n := dvd_trans hdm hmn
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn⟩
      refine ⟨⟨d, n / m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors]
        refine ⟨⟨hdn, hn0⟩, ⟨?_, hnd0⟩⟩
        obtain ⟨k, hk⟩ := hdm
        obtain ⟨j, hj⟩ := hmn
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hm_pos
        have hnm : n / m = j := by rw [hj, Nat.mul_div_cancel_left _ hm_pos]
        have hnd : n / d = k * j := by
          rw [hj, hk, show d * k * j = d * (k * j) by ring, Nat.mul_div_cancel_left _ hd_pos]
        rw [hnm, hnd]
        exact dvd_mul_left j k
      · simp only [Sigma.mk.inj_iff]
        exact ⟨Nat.div_div_self hmn hn0, HEq.rfl⟩
    · intro ⟨d, e⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d e]

private lemma tau_mul_tau_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (a b n : ℕ) :
    tau a n * tau b n ≤ tau (a * (b + 1) + b) n := by
  induction a generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [tau_zero_right tau h0 hs, hn]
    · simp [h0, hn]
  | succ a ih =>
    rw [hs, Finset.sum_mul]
    have hstep : (a + 1) * (b + 1) + b = (a * (b + 1) + b) + b + 1 := by ring
    rw [hstep, ← tau_conv tau h0 hs]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    calc tau a d * tau b n
        = tau a d * tau b (d * (n / d)) := by rw [hmul]
      _ ≤ tau a d * (tau b d * tau b (n / d)) :=
          Nat.mul_le_mul_left _ (tau_mul_le tau h0 hs b d (n / d))
      _ = (tau a d * tau b d) * tau b (n / d) := (Nat.mul_assoc _ _ _).symm
      _ ≤ tau (a * (b + 1) + b) d * tau b (n / d) :=
          Nat.mul_le_mul_right _ (ih d)

private lemma sum_tau_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (tau k n : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k := by
  induction k generalizing N with
  | zero =>
    have hsum : (∑ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ)) = (N : ℝ) := by
      have : ∀ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ) = 1 := by
        intro n hn
        have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
        simp [h0, hn0]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc]
      simp [show N + 1 - 1 = N by omega]
    simp [hsum]
  | succ k ih =>
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.log_nonneg h1]
    have hswap : (∑ n ∈ Finset.Icc 1 N, (tau (k + 1) n : ℝ)) =
        ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ) := by
      have hnat : ∑ n ∈ Finset.Icc 1 N, tau (k + 1) n =
          ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), tau k d := by
        simp only [hs]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
          obtain ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩ := hp
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
          have hqN : n / d ≤ N := le_trans (Nat.div_le_self n d) hnN
          have hdq : d ≤ N / (n / d) := by
            rw [Nat.le_div_iff_mul_le hq_pos, Nat.mul_div_cancel' hdn]
            exact hnN
          exact ⟨⟨hq_pos, hqN⟩, ⟨hd_pos, hdq⟩⟩
        · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff] at heq
          obtain ⟨hq, hd⟩ := heq
          have hd_eq : d₁ = d₂ := eq_of_heq hd
          subst hd_eq
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
          have hn_eq : n₁ = n₂ := by
            calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
              _ = d₁ * (n₂ / d₁) := by rw [hq]
              _ = n₂ := Nat.mul_div_cancel' hp₂.2.1
          subst hn_eq
          rfl
        · intro ⟨q, d⟩ hqd
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hqd
          obtain ⟨⟨hq1, hqN⟩, ⟨hd1, hdq⟩⟩ := hqd
          have hdqN : d * q ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hdq
          have hdq1 : 1 ≤ d * q := Nat.mul_pos hd1 hq1
          refine ⟨⟨d * q, d⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨hdq1, hdqN⟩, ⟨dvd_mul_right d q, by omega⟩⟩
          · simp only [Sigma.mk.inj_iff]
            exact ⟨Nat.mul_div_cancel_left q hd1, HEq.rfl⟩
        · intro _ _
          rfl
      exact_mod_cast hnat
    rw [hswap]
    have hinner : ∀ q ∈ Finset.Icc 1 N,
        (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ)) ≤
          ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      by_cases hNq : 1 ≤ N / q
      · have h1 := ih (N / q) hNq
        have hNq_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
        have hNq_leN : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.div_le_self N q
        have hNq_pos : (0 : ℝ) < ((N / q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / q)
        have hlog_le : 1 + Real.log ((N / q : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
          linarith [Real.log_le_log hNq_pos hNq_leN]
        have hlog_nn' : 0 ≤ 1 + Real.log ((N / q : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((N / q : ℕ) : ℝ) := by exact_mod_cast hNq
          linarith [Real.log_nonneg this]
        calc (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
            ≤ ((N / q : ℕ) : ℝ) * (1 + Real.log ((N / q : ℕ) : ℝ)) ^ k := h1
          _ ≤ ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by gcongr
      · have hNq0 : N / q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hNq)
        rw [hNq0]
        simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
        positivity
    calc (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 N, ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k :=
          Finset.sum_le_sum hinner
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          ring
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ((harmonic N : ℚ) : ℝ) := by
          congr 1
          rw [harmonic_eq_sum_Icc]
          push_cast
          rfl
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * (1 + Real.log (N : ℝ)) := by
          gcongr
          exact harmonic_le_one_add_log N
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k + 1) := by ring

private lemma card_filter_mul_le {α : Type*} [DecidableEq α]
    (tau : ℕ → ℕ → ℕ)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (S : Finset α) (f : α → ℕ) (B : Finset ℕ) (j : ℕ)
    (hS : ∀ d, (S.filter (fun a => f a = d)).card ≤ tau j d) (k : ℕ) (hk : k ≠ 0) :
    ((S ×ˢ B).filter (fun p => f p.1 * p.2 = k)).card ≤ tau (j + 1) k := by
  have hcard : ((S ×ˢ B).filter (fun p => f p.1 * p.2 = k)).card ≤
      (S.filter (fun a => f a ∣ k)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1, ⟨b, hp.2.symm⟩⟩
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hfst
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      dsimp only at hfst
      subst hfst
      have hfa0 : f a₁ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hp₁
        exact hk hp₁.2.symm
      have hb : b₁ = b₂ :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfa0) (hp₁.2.trans hp₂.2.symm)
      subst hb
      rfl
  calc ((S ×ˢ B).filter (fun p => f p.1 * p.2 = k)).card
      ≤ (S.filter (fun a => f a ∣ k)).card := hcard
    _ = ∑ d ∈ k.divisors, (S.filter (fun a => f a = d)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
          constructor
          · intro ⟨ha, hdvd⟩
            exact ⟨f a, ⟨hdvd, hk⟩, ha, rfl⟩
          · intro ⟨d, ⟨hdvd, _⟩, ha, hfa⟩
            exact ⟨ha, hfa ▸ hdvd⟩
        · intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          simp only [Finset.mem_filter] at ha₁ ha₂
          exact hne (ha₁.2.symm.trans ha₂.2)
    _ ≤ ∑ d ∈ k.divisors, tau j d := Finset.sum_le_sum (fun d _ => hS d)
    _ = tau (j + 1) k := (hs j k).symm

private lemma card_box4_fiber_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is It Im : Finset ℕ) (hIr : ∀ r ∈ Ir, 0 < r) (hIs : ∀ s ∈ Is, 0 < s)
    (hIt : ∀ t ∈ It, 0 < t) (hIm : ∀ m ∈ Im, 0 < m) (d : ℕ) :
    (((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))).filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = d)).card) ≤ tau 3 d := by
  have hb0 : ∀ e, (Ir.filter (fun r => r = e)).card ≤ tau 0 e := by
    intro e
    by_cases he0 : e = 0
    · subst he0
      have hemp : Ir.filter (fun r => r = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr
        have := hIr r hr
        omega
      simp [hemp, h0]
    · rw [h0]
      simp only [he0, ↓reduceIte]
      have hsub : Ir.filter (fun r => r = e) ⊆ {e} := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_singleton] at hr ⊢
        exact hr.2
      exact (Finset.card_le_card hsub).trans (by simp)
  have hb1 : ∀ e, ((Ir ×ˢ Is).filter (fun u => u.1 * u.2 = e)).card ≤ tau 1 e := by
    intro e
    by_cases he0 : e = 0
    · subst he0
      have hemp : (Ir ×ˢ Is).filter (fun u => u.1 * u.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨r, s⟩ hu
        simp only [Finset.mem_product] at hu
        exact Nat.mul_ne_zero (Nat.ne_of_gt (hIr r hu.1)) (Nat.ne_of_gt (hIs s hu.2))
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · exact card_filter_mul_le tau hs Ir id Is 0 hb0 e he0
  have hb2 : ∀ e, (((Ir ×ˢ Is) ×ˢ It).filter (fun u => u.1.1 * u.1.2 * u.2 = e)).card ≤ tau 2 e := by
    intro e
    by_cases he0 : e = 0
    · subst he0
      have hemp : ((Ir ×ˢ Is) ×ˢ It).filter (fun u => u.1.1 * u.1.2 * u.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨⟨r, s⟩, t⟩ hu
        simp only [Finset.mem_product] at hu
        exact Nat.mul_ne_zero
          (Nat.mul_ne_zero (Nat.ne_of_gt (hIr r hu.1.1)) (Nat.ne_of_gt (hIs s hu.1.2)))
          (Nat.ne_of_gt (hIt t hu.2))
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · exact card_filter_mul_le tau hs (Ir ×ˢ Is) (fun u => u.1 * u.2) It 1 hb1 e he0
  have hb3 : ((((Ir ×ˢ Is) ×ˢ It) ×ˢ Im).filter
      (fun u => u.1.1.1 * u.1.1.2 * u.1.2 * u.2 = d)).card ≤ tau 3 d := by
    by_cases hd0 : d = 0
    · subst hd0
      have hemp : (((Ir ×ˢ Is) ×ˢ It) ×ˢ Im).filter
          (fun u => u.1.1.1 * u.1.1.2 * u.1.2 * u.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨⟨⟨r, s⟩, t⟩, m⟩ hu
        simp only [Finset.mem_product] at hu
        exact Nat.mul_ne_zero
          (Nat.mul_ne_zero
            (Nat.mul_ne_zero (Nat.ne_of_gt (hIr r hu.1.1.1)) (Nat.ne_of_gt (hIs s hu.1.1.2)))
            (Nat.ne_of_gt (hIt t hu.1.2)))
          (Nat.ne_of_gt (hIm m hu.2))
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · exact card_filter_mul_le tau hs ((Ir ×ˢ Is) ×ˢ It)
        (fun u => u.1.1 * u.1.2 * u.2) Im 2 hb2 d hd0
  refine le_trans ?_ hb3
  refine Finset.card_le_card_of_injOn (fun u => (((u.1, u.2.1), u.2.2.1), u.2.2.2)) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hu ⊢
    exact ⟨⟨⟨⟨hu.1.1, hu.1.2.1⟩, hu.1.2.2.1⟩, hu.1.2.2.2⟩, hu.2⟩
  · intro u₁ _ u₂ _ h
    simp only [Prod.mk.injEq] at h
    rcases u₁ with ⟨r₁, s₁, t₁, m₁⟩
    rcases u₂ with ⟨r₂, s₂, t₂, m₂⟩
    simp only at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    rfl

private lemma card_box4_dvd_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is It Im : Finset ℕ) (hIr : ∀ r ∈ Ir, 0 < r) (hIs : ∀ s ∈ Is, 0 < s)
    (hIt : ∀ t ∈ It, 0 < t) (hIm : ∀ m ∈ Im, 0 < m) (k : ℕ) (hk : k ≠ 0) :
    (((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))).filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∣ k)).card) ≤ tau 4 k := by
  let box4 := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  let mp : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hpart : (box4.filter (fun u => mp u ∣ k)).card =
      ∑ d ∈ k.divisors, (box4.filter (fun u => mp u = d)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
      constructor
      · intro ⟨hu, hdvd⟩
        exact ⟨mp u, ⟨hdvd, hk⟩, hu, rfl⟩
      · intro ⟨d, ⟨hdvd, _⟩, hu, heq⟩
        exact ⟨hu, heq ▸ hdvd⟩
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart, hs 3 k]
  exact Finset.sum_le_sum (fun d _ => card_box4_fiber_le tau h0 hs Ir Is It Im hIr hIs hIt hIm d)

private lemma card_proper_primePow_le (N : ℕ) (hN : 4 ≤ N) :
    (((Finset.Icc 2 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card : ℝ) ≤
      Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by
  let S := (Finset.Icc 2 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  let A := Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊
  let B := Finset.Icc 2 (Nat.log 2 N)
  have hsub : S ⊆ (A ×ˢ B).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn2, hnN⟩, hn_np, hn_pp⟩ := hn
    obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff n).mp hn_pp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hn_np (hpk ▸ hp)
    have hp_sq_le : p ^ 2 ≤ N := by
      calc p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = n := hpk
        _ ≤ N := hnN
    have hp_le_sqrt : p ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
      have hsq : (p : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hp_sq_le
      calc (p : ℝ) = Real.sqrt ((p : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg p)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq
    have hk_le_log : k ≤ Nat.log 2 N := by
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ = n := hpk
        _ ≤ N := hnN
    refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩
    · exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_le_sqrt⟩
    · exact Finset.mem_Icc.mpr ⟨hk2, hk_le_log⟩
  have hcard_nat : S.card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ * Nat.log 2 N := by
    calc S.card ≤ ((A ×ˢ B).image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
      _ ≤ (A ×ˢ B).card := Finset.card_image_le
      _ = A.card * B.card := Finset.card_product A B
      _ ≤ ⌊Real.sqrt (N : ℝ)⌋₊ * Nat.log 2 N := by
          have hA : A.card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by simp only [A, Nat.card_Icc]; omega
          have hB : B.card ≤ Nat.log 2 N := by simp only [B, Nat.card_Icc]; omega
          exact Nat.mul_le_mul hA hB
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ (2 : ℝ) := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hnatlog_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hfl_le : (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc (S.card : ℝ)
      ≤ (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by gcongr

private lemma primePow_box_sum_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is It Im : Finset ℕ) (hIr : ∀ r ∈ Ir, 0 < r) (hIs : ∀ s ∈ Is, 0 < s)
    (hIt : ∀ t ∈ It, 0 < t) (hIm : ∀ m ∈ Im, 0 < m) (Y : ℕ) (hY : 4 ≤ Y) :
    let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
    0 ≤ ∑ u ∈ box, ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] ∧ ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n ∧
    ∑ u ∈ box, ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n ≤
      Real.log (Y : ℝ) * Real.sqrt (Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ))) *
        Real.sqrt ((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 24) := by
  intro box
  let modProd : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hnonneg : 0 ≤ ∑ u ∈ box,
      ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD modProd u] ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
  refine ⟨hnonneg, ?_⟩
  let P2 := (Finset.Icc 2 Y).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hswap : ∑ u ∈ box,
      ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD modProd u] ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ P2, ArithmeticFunction.vonMangoldt n *
        ((box.filter (fun u => modProd u ∣ n - 1)).card : ℝ) := by
    have hinner : ∀ u ∈ box,
        ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD modProd u] ∧ ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ P2, if modProd u ∣ n - 1 then ArithmeticFunction.vonMangoldt n else 0 := by
      intro u _
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, P2] at hn ⊢
        obtain ⟨⟨⟨hn2, hnY⟩, hnp, _⟩, hdvd⟩ := hn
        refine ⟨⟨by omega, hnY⟩, ?_, hnp⟩
        exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr hdvd).symm
      · intro n hn
        rw [Finset.mem_sdiff] at hn
        obtain ⟨hn1, hn2⟩ := hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn1
        by_cases hpp : IsPrimePow n
        · exfalso
          apply hn2
          have hne1 : n ≠ 1 := by
            intro h1
            rw [h1] at hpp
            exact not_isPrimePow_one hpp
          have hn2' : 2 ≤ n := by omega
          have hdvd : modProd u ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mp hn1.2.1.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2', hn1.1.2⟩, hn1.2.2, hpp⟩, hdvd⟩
        · exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
  have hbound1 : ∑ n ∈ P2, ArithmeticFunction.vonMangoldt n *
      ((box.filter (fun u => modProd u ∣ n - 1)).card : ℝ) ≤
      Real.log (Y : ℝ) * ∑ n ∈ P2, (tau 4 (n - 1) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn_mem := Finset.mem_filter.mp hn
    have hn_Icc := Finset.mem_Icc.mp hn_mem.1
    have hne : n - 1 ≠ 0 := by omega
    have hlam_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (Y : ℝ) := by
      calc ArithmeticFunction.vonMangoldt n
          ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (Y : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn_Icc.2)
    have hcard_le : ((box.filter (fun u => modProd u ∣ n - 1)).card : ℝ) ≤ (tau 4 (n - 1) : ℝ) := by
      exact_mod_cast card_box4_dvd_le tau h0 hs Ir Is It Im hIr hIs hIt hIm (n - 1) hne
    exact mul_le_mul hlam_le hcard_le (Nat.cast_nonneg _) hlogY_nn
  have hcs : (∑ n ∈ P2, (tau 4 (n - 1) : ℝ)) ^ 2 ≤
      (P2.card : ℝ) * ∑ n ∈ P2, (tau 4 (n - 1) : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq P2 (fun _ => (1 : ℝ)) (fun n => (tau 4 (n - 1) : ℝ))
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  have hsq_sum : ∑ n ∈ P2, (tau 4 (n - 1) : ℝ) ^ 2 ≤
      (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 24 := by
    have h1 : ∑ n ∈ P2, (tau 4 (n - 1) : ℝ) ^ 2 ≤ ∑ n ∈ P2, (tau 24 (n - 1) : ℝ) := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      have hnat : tau 4 (n - 1) * tau 4 (n - 1) ≤ tau 24 (n - 1) := by
        simpa using tau_mul_tau_le tau h0 hs 4 4 (n - 1)
      rw [sq]
      exact_mod_cast hnat
    have h2 : ∑ n ∈ P2, (tau 24 (n - 1) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 Y, (tau 24 k : ℝ) := by
      have himg : ∑ n ∈ P2, (tau 24 (n - 1) : ℝ) = ∑ k ∈ P2.image (fun n => n - 1), (tau 24 k : ℝ) := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        have ha2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hb2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        dsimp only at hab
        omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact le_trans h1 (le_trans h2 (sum_tau_le tau h0 hs 24 Y (by omega)))
  have hP2_card : (P2.card : ℝ) ≤ Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ)) :=
    card_proper_primePow_le Y hY
  have hsum_le : ∑ n ∈ P2, (tau 4 (n - 1) : ℝ) ≤
      Real.sqrt (Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ))) *
        Real.sqrt ((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 24) := by
    have hprod_le : (∑ n ∈ P2, (tau 4 (n - 1) : ℝ)) ^ 2 ≤
        (Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ))) * ((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 24) :=
      le_trans hcs (mul_le_mul hP2_card hsq_sum (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
    have hsqrt := Real.sqrt_le_sqrt hprod_le
    rw [Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)),
      Real.sqrt_mul (by positivity)] at hsqrt
    exact hsqrt
  calc ∑ n ∈ P2, ArithmeticFunction.vonMangoldt n *
        ((box.filter (fun u => modProd u ∣ n - 1)).card : ℝ)
      ≤ Real.log (Y : ℝ) * ∑ n ∈ P2, (tau 4 (n - 1) : ℝ) := hbound1
    _ ≤ Real.log (Y : ℝ) * (Real.sqrt (Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ))) *
        Real.sqrt ((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 24)) :=
        mul_le_mul_of_nonneg_left hsum_le hlogY_nn
    _ = Real.log (Y : ℝ) * Real.sqrt (Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ))) *
        Real.sqrt ((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 24) := by ring

/- Section 2: Elementary Euler totient upper bound on `quadBox` -/

private lemma totient_mul_ge (a b : ℕ) : Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
      have hgtot_pos : 0 < (a.gcd b).totient := Nat.totient_pos.mpr hgpos
      have hgtot_le : (a.gcd b).totient ≤ a.gcd b := Nat.totient_le _
      have heq := Nat.totient_gcd_mul_totient_mul a b
      have hmul : (a.gcd b).totient * (a.totient * b.totient) ≤ (a.gcd b).totient * (a * b).totient := by
        calc (a.gcd b).totient * (a.totient * b.totient)
            ≤ (a.gcd b) * (a.totient * b.totient) := Nat.mul_le_mul_right _ hgtot_le
          _ = a.totient * b.totient * a.gcd b := by ring
          _ = (a.gcd b).totient * (a * b).totient := heq.symm
      exact Nat.le_of_mul_le_mul_left hmul hgtot_pos

private lemma nat_div_totient_eq_powerset_sum {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  have hprod : ((Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hnat : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors n
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hpm1_pos : ∀ p ∈ n.primeFactors, (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hprod_pm1_pos : 0 < ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) :=
    Finset.prod_pos hpm1_pos
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' hprod_pm1_pos.ne']
    linarith
  rw [hratio]
  have hone : ∀ p ∈ n.primeFactors,
      (p : ℝ) / ((p - 1 : ℕ) : ℝ) = 1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_cast : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
      have : p = (p - 1) + 1 := by omega
      exact_mod_cast this
    have hne : ((p - 1 : ℕ) : ℝ) ≠ 0 := (hpm1_pos p hp).ne'
    rw [hp_cast]
    field_simp
  rw [Finset.prod_congr rfl hone, Finset.prod_one_add]

private lemma sum_div_totient_le (B : ℕ) :
    ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) ≤ 3 * (B : ℝ) := by
  let P := (Finset.Icc 1 B).filter Nat.Prime
  have hsub_pf : ∀ n ∈ Finset.Icc 1 B, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hnI := Finset.mem_Icc.mp hn
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le,
      le_trans (Nat.le_of_dvd (by omega) hdvd) hnI.2⟩, hpr⟩
  have hrewrite : ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ T ∈ P.powerset,
        (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    have hstep1 : ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) =
        ∑ n ∈ Finset.Icc 1 B, ∑ T ∈ P.powerset,
          if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [nat_div_totient_eq_powerset_sum (Finset.mem_Icc.mp hn).1, ← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hTn
        refine ⟨hTn.trans (hsub_pf n hn), ?_⟩
        refine Finset.prod_primes_dvd n (fun p hp => (Nat.prime_of_mem_primeFactors (hTn hp)).prime) ?_
        intro p hp
        exact Nat.dvd_of_mem_primeFactors (hTn hp)
      · rintro ⟨hTP, hdvd⟩ p hpT
        have hpP : p ∈ P := hTP hpT
        have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
        have hpn : p ∣ n := dvd_trans (Finset.dvd_prod_of_mem _ hpT) hdvd
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, by have := (Finset.mem_Icc.mp hn).1; omega⟩
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hrewrite]
  have hmult_card : ∀ T ∈ P.powerset,
      (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) ≤
        (B : ℝ) / (∏ p ∈ T, (p : ℝ)) := by
    intro T hTP
    set d := ∏ p ∈ T, p
    have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hTP hp)).2.pos)
    have hcard_nat : ((Finset.Icc 1 B).filter (fun n => d ∣ n)).card ≤ B / d := by
      have himg : (Finset.Icc 1 B).filter (fun n => d ∣ n) ⊆ (Finset.Icc 1 (B / d)).image (fun k => d * k) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨hn1, hnB⟩, k, rfl⟩ := hn
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_mul_pos_left (by omega : 0 < d * k)
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnB)
      calc ((Finset.Icc 1 B).filter (fun n => d ∣ n)).card
          ≤ ((Finset.Icc 1 (B / d)).image (fun k => d * k)).card := Finset.card_le_card himg
        _ ≤ (Finset.Icc 1 (B / d)).card := Finset.card_image_le
        _ ≤ B / d := by simp only [Nat.card_Icc, Nat.add_sub_cancel, le_refl]
    have hcast : (∏ p ∈ T, (p : ℝ)) = (d : ℝ) := by simp [d]
    rw [hcast]
    calc (((Finset.Icc 1 B).filter (fun n => d ∣ n)).card : ℝ)
        ≤ ((B / d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (B : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hbound1 : ∑ T ∈ P.powerset,
      (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
        (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤
      (B : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_le_sum (fun T hTP => ?_)
    have hprod_nn : 0 ≤ ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    calc (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
        ≤ ((B : ℝ) / (∏ p ∈ T, (p : ℝ))) * (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hmult_card T hTP) hprod_nn
      _ = (B : ℝ) * ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
          congr 1
          refine Finset.prod_congr rfl (fun p _ => ?_)
          ring
  have hprod_le_exp : ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) ≤ Real.exp 1 := by
    calc ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))
        ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
          refine Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => ?_)
          linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))]
      _ = Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) :=
          (Real.exp_sum P _).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hsub2 : P ⊆ Finset.Icc 2 B := by
            intro p hp
            have h := Finset.mem_filter.mp hp
            exact Finset.mem_Icc.mpr ⟨h.2.two_le, (Finset.mem_Icc.mp h.1).2⟩
          calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))
              ≤ ∑ k ∈ Finset.Icc 2 B, (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
            _ ≤ 1 := by
                have htelesc : ∀ m : ℕ, ∑ k ∈ Finset.Icc 2 m,
                    (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ih =>
                    cases m with
                    | zero => simp
                    | succ r =>
                      have hsum_eq : ∑ k ∈ Finset.Icc 2 (r + 2),
                          (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) =
                          1 - (1 : ℝ) / ((r + 2 : ℕ) : ℝ) := by
                        clear ih
                        induction r with
                        | zero =>
                          norm_num [Finset.Icc_self]
                        | succ j ihj =>
                          have hsplit : Finset.Icc 2 (j + 3) = insert (j + 3) (Finset.Icc 2 (j + 2)) := by
                            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                          rw [hsplit, Finset.sum_insert (by simp), ihj]
                          have hne1 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
                          have hne2 : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
                          have hsub1 : ((j + 3 - 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by norm_cast
                          rw [hsub1]
                          have hcast : ((j + 3 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
                          rw [hcast]
                          field_simp
                          ring
                      rw [hsum_eq]
                      have : (0 : ℝ) ≤ (1 : ℝ) / ((r + 2 : ℕ) : ℝ) := by positivity
                      linarith
                exact htelesc B
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc ∑ T ∈ P.powerset,
        (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
      ≤ (B : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := hbound1
    _ ≤ (B : ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_left hprod_le_exp (Nat.cast_nonneg B)
    _ ≤ (B : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp3 (Nat.cast_nonneg B)
    _ = 3 * (B : ℝ) := by ring

private lemma sum_inv_totient_Ioc_le {A B : ℕ} (hA : 1 ≤ A) (hBA : (B : ℝ) ≤ (4 / 3 : ℝ) * (A : ℝ)) :
    ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 4 := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  calc ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (Nat.totient n : ℝ)
      ≤ ∑ n ∈ Finset.Ioc A B, ((n : ℝ) / (A : ℝ)) / (Nat.totient n : ℝ) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hAn : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
        have h1le : (1 : ℝ) ≤ (n : ℝ) / (A : ℝ) := (one_le_div hApos).mpr hAn
        exact div_le_div_of_nonneg_right h1le (Nat.cast_nonneg _)
    _ = (1 / (A : ℝ)) * ∑ n ∈ Finset.Ioc A B, (n : ℝ) / (Nat.totient n : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        ring
    _ ≤ (1 / (A : ℝ)) * ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro n hn
        have h := Finset.mem_Ioc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    _ ≤ (1 / (A : ℝ)) * (3 * (B : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_div_totient_le B) (by positivity)
    _ ≤ (1 / (A : ℝ)) * (3 * ((4 / 3 : ℝ) * (A : ℝ))) := by gcongr
    _ = 4 := by field_simp

private lemma sum_inv_totient_box_le
    (Ir Is It Im : Finset ℕ)
    (hIr : ∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ) ≤ 4)
    (hIs : ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) ≤ 4)
    (hIt : ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) ≤ 4)
    (hIm : ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) ≤ 4)
    (hIr0 : ∀ r ∈ Ir, 0 < r) (hIs0 : ∀ s ∈ Is, 0 < s)
    (hIt0 : ∀ t ∈ It, 0 < t) (hIm0 : ∀ m ∈ Im, 0 < m) :
    ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256 := by
  let modProd : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hpoint : ∀ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (modProd u) : ℝ) ≤
        ((1 : ℝ) / (Nat.totient u.1 : ℝ)) *
        (((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
        (((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) *
        ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)))) := by
    intro ⟨r, s, t, m⟩ hu
    simp only [Finset.mem_product] at hu
    have hr := Nat.totient_pos.mpr (hIr0 r hu.1)
    have hs := Nat.totient_pos.mpr (hIs0 s hu.2.1)
    have ht := Nat.totient_pos.mpr (hIt0 t hu.2.2.1)
    have hm := Nat.totient_pos.mpr (hIm0 m hu.2.2.2)
    have hge : Nat.totient r * Nat.totient s * Nat.totient t * Nat.totient m ≤
        Nat.totient (r * s * t * m) := by
      calc Nat.totient r * Nat.totient s * Nat.totient t * Nat.totient m
          ≤ Nat.totient (r * s) * Nat.totient t * Nat.totient m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (totient_mul_ge r s))
        _ ≤ Nat.totient (r * s * t) * Nat.totient m :=
            Nat.mul_le_mul_right _ (totient_mul_ge (r * s) t)
        _ ≤ Nat.totient (r * s * t * m) := totient_mul_ge (r * s * t) m
    have hge_r : (Nat.totient r : ℝ) * (Nat.totient s : ℝ) * (Nat.totient t : ℝ) * (Nat.totient m : ℝ) ≤
        (Nat.totient (r * s * t * m) : ℝ) := by exact_mod_cast hge
    have hpos_l : (0 : ℝ) < (Nat.totient r : ℝ) * (Nat.totient s : ℝ) * (Nat.totient t : ℝ) * (Nat.totient m : ℝ) := by
      have : 0 < Nat.totient r * Nat.totient s * Nat.totient t * Nat.totient m := by positivity
      exact_mod_cast this
    have hdiv := one_div_le_one_div_of_le hpos_l hge_r
    calc (1 : ℝ) / (Nat.totient (modProd (r, s, t, m)) : ℝ)
        ≤ 1 / ((Nat.totient r : ℝ) * (Nat.totient s : ℝ) * (Nat.totient t : ℝ) * (Nat.totient m : ℝ)) := hdiv
      _ = ((1 : ℝ) / (Nat.totient r : ℝ)) *
          (((1 : ℝ) / (Nat.totient s : ℝ)) *
          (((1 : ℝ) / (Nat.totient t : ℝ)) *
          ((1 : ℝ) / (Nat.totient m : ℝ)))) := by ring
  calc ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), (1 : ℝ) / (Nat.totient (modProd u) : ℝ)
      ≤ ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
          ((1 : ℝ) / (Nat.totient u.1 : ℝ)) *
          (((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
          (((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) *
          ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)))) := Finset.sum_le_sum hpoint
    _ = (∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ)) *
        ((∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ)) *
        ((∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ)) *
        (∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ)))) := by
        simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 4 * (4 * (4 * 4)) := by
        have hnn1 : 0 ≤ ∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have hnn2 : 0 ≤ ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have hnn3 : 0 ≤ ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have hnn4 : 0 ≤ ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        gcongr
    _ = 256 := by norm_num

/- Section 3: Discrete Abel summation and small-`k` elimination -/

private lemma abel_sum_log (a : ℕ → ℝ) (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 Y, a n * Real.log (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 Y, a n) * Real.log (Y : ℝ) -
        ∑ k ∈ Finset.Icc 1 (Y - 1),
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (∑ n ∈ Finset.Icc 1 k, a n) := by
  induction Y with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ r =>
      have hm1 : 1 ≤ r + 1 := by omega
      have hih := ih hm1
      have hsplit_lhs : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit_rhs : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub1 : r + 2 - 1 = r + 1 := by omega
      have hsub2 : r + 1 - 1 = r := by omega
      rw [hsub1]
      rw [hsub2] at hih
      have hsum_step : ∑ k ∈ Finset.Icc 1 (r + 1),
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (∑ n ∈ Finset.Icc 1 k, a n) =
          (Real.log ((r + 2 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ)) * (∑ n ∈ Finset.Icc 1 (r + 1), a n) +
          ∑ k ∈ Finset.Icc 1 r,
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (∑ n ∈ Finset.Icc 1 k, a n) := by
        conv_lhs => rw [hsplit_rhs]
        rw [Finset.sum_insert (by simp)]
      rw [hsplit_lhs, Finset.sum_insert (by simp), hih, Finset.sum_insert (by simp), hsum_step]
      ring

private lemma abs_pi_err_le {q k : ℕ} (hq : 2 ≤ q) :
    |(((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) -
      (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)| ≤
      (k : ℝ) / (Nat.totient q : ℝ) := by
  have hqpos : 0 < q := by omega
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hphile : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have h1 : (((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) ≤
      (k : ℝ) / (Nat.totient q : ℝ) := by
    have hcard_nat : ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card ≤ k / q := by
      have himg : (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) ⊆
          (Finset.Icc 1 (k / q)).image (fun j => 1 + j * q) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        obtain ⟨⟨hp1, hpk⟩, hp_pr, hmod⟩ := hp
        have hdvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp1).mp hmod.symm
        obtain ⟨j, hj⟩ := hdvd
        have hp2 : 2 ≤ p := hp_pr.two_le
        have hj1 : 1 ≤ j := by
          by_contra h0
          have hj0 : j = 0 := by omega
          rw [hj0, mul_zero] at hj
          omega
        have hcomm : j * q = q * j := mul_comm j q
        have hjk : j ≤ k / q := by
          rw [Nat.le_div_iff_mul_le hqpos]
          have : q * j = p - 1 := hj.symm
          omega
        refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩, ?_⟩
        have : p - 1 = q * j := hj
        omega
      calc ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card
          ≤ ((Finset.Icc 1 (k / q)).image (fun j => 1 + j * q)).card := Finset.card_le_card himg
        _ ≤ (Finset.Icc 1 (k / q)).card := Finset.card_image_le
        _ ≤ k / q := by simp only [Nat.card_Icc, Nat.add_sub_cancel, le_refl]
    calc (((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ)
        ≤ ((k / q : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (k : ℝ) / (q : ℝ) := Nat.cast_div_le
      _ ≤ (k : ℝ) / (Nat.totient q : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) hphipos hphile
  have h2 : (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) ≤
      (k : ℝ) / (Nat.totient q : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hphipos.le
    have hle : ((Finset.Icc 1 k).filter Nat.Prime).card ≤ k := by
      calc ((Finset.Icc 1 k).filter Nat.Prime).card
          ≤ (Finset.Icc 1 k).card := Finset.card_filter_le _ _
        _ ≤ k := by rw [Nat.card_Icc]; omega
    exact_mod_cast hle
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card),
    div_nonneg (Nat.cast_nonneg (α := ℝ) (((Finset.Icc 1 k).filter Nat.Prime).card)) hphipos.le]

private lemma log_succ_sub_log_le {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ∧
    Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
  refine ⟨sub_nonneg.mpr (Real.log_le_log hk_pos hle), ?_⟩
  have hdiv : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) =
      Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := (Real.log_div hk1_pos.ne' hk_pos.ne').symm
  rw [hdiv]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
  have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
    push_cast; field_simp; ring
  linarith

/- Section 4: Coprimality adjustment and exact two-step Buchstab identity -/

private lemma card_primeFactors_le_two_log {q : ℕ} (hq : 2 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hpow_r : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow] at hlog
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ (2 : ℝ) := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  nlinarith [Nat.cast_nonneg (α := ℝ) q.primeFactors.card]

private lemma pi_err_sub_Ioc_apDisc_le {q Y k : ℕ}
    (hq : 2 ≤ q) (hsq_lt : Nat.sqrt Y < q) (hsq_le : Nat.sqrt Y ≤ k) :
    |((((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) -
        (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)) -
      (∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, (if n.Prime then (1 : ℝ) else 0) *
        ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
          (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)))| ≤
      ((Nat.sqrt Y : ℝ) + 2 * Real.log (q : ℝ)) / (Nat.totient q : ℝ) := by
  let apDisc : ℕ → ℕ → ℝ := fun q n =>
    (if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
      (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)
  have hqpos : 0 < q := by omega
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hsplit_Icc : Finset.Icc 1 k = Finset.Icc 1 (Nat.sqrt Y) ∪ Finset.Ioc (Nat.sqrt Y) k := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (Nat.sqrt Y)) (Finset.Ioc (Nat.sqrt Y) k) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hno_small : (Finset.Icc 1 (Nat.sqrt Y)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp ⟨hp_pr, hmod⟩
    have hp_le := (Finset.mem_Icc.mp hp).2
    have hp2 := hp_pr.two_le
    have hdvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hmod.symm
    have hqle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmod_eq : ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card =
      ((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card := by
    rw [hsplit_Icc, Finset.filter_union, hno_small, Finset.empty_union]
  have hsum_ap : ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, (if n.Prime then (1 : ℝ) else 0) * apDisc q n =
      (((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) -
      (((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ Nat.Coprime p q)).card : ℝ) /
        (Nat.totient q : ℝ) := by
    simp only [apDisc, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · have h1 : ∀ n, (if n.Prime then (1 : ℝ) else 0) * (if n ≡ 1 [MOD q] then 1 else 0) =
          if n.Prime ∧ n ≡ 1 [MOD q] then 1 else 0 := by
        intro n; split_ifs <;> simp_all
      simp_rw [h1, Finset.sum_boole]
    · have h2 : ∀ n, (if n.Prime then (1 : ℝ) else 0) *
          (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0) =
          if n.Prime ∧ Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0 := by
        intro n; split_ifs <;> simp_all
      simp_rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
  have hdiff_eq : ((((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) -
        (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)) -
      (∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, (if n.Prime then (1 : ℝ) else 0) * apDisc q n) =
      - ((((Finset.Icc 1 (Nat.sqrt Y)).filter Nat.Prime).card : ℝ) +
         (((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ)) /
        (Nat.totient q : ℝ) := by
    rw [hmod_eq, hsum_ap]
    have hpi_split : ((Finset.Icc 1 k).filter Nat.Prime).card =
        ((Finset.Icc 1 (Nat.sqrt Y)).filter Nat.Prime).card +
        ((Finset.Ioc (Nat.sqrt Y) k).filter Nat.Prime).card := by
      rw [hsplit_Icc, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter hdisj
    have hcop_split : ((Finset.Ioc (Nat.sqrt Y) k).filter Nat.Prime).card =
        ((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ Nat.Coprime p q)).card +
        ((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p q)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_union]
        tauto
      · rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hcast1 : (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) =
        (((Finset.Icc 1 (Nat.sqrt Y)).filter Nat.Prime).card : ℝ) +
        (((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ Nat.Coprime p q)).card : ℝ) +
        (((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) := by
      rw [hpi_split, hcop_split]; push_cast; ring
    rw [hcast1]
    ring
  rw [hdiff_eq, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hphipos]
  refine div_le_div_of_nonneg_right ?_ hphipos.le
  have hsmall_le : (((Finset.Icc 1 (Nat.sqrt Y)).filter Nat.Prime).card : ℝ) ≤ (Nat.sqrt Y : ℝ) := by
    have : ((Finset.Icc 1 (Nat.sqrt Y)).filter Nat.Prime).card ≤ Nat.sqrt Y := by
      calc ((Finset.Icc 1 (Nat.sqrt Y)).filter Nat.Prime).card
          ≤ (Finset.Icc 1 (Nat.sqrt Y)).card := Finset.card_filter_le _ _
        _ ≤ Nat.sqrt Y := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hnoncop_le : (((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ) ≤
      2 * Real.log (q : ℝ) := by
    have hsub : (Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p q) ⊆ q.primeFactors := by
      intro p hp
      obtain ⟨_, hp_pr, hncop⟩ := Finset.mem_filter.mp hp
      have hpq : p ∣ q := (hp_pr.coprime_iff_not_dvd.not.mp hncop) |> not_not.mp
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpq, by omega⟩
    calc (((Finset.Ioc (Nat.sqrt Y) k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p q)).card : ℝ)
        ≤ (q.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ 2 * Real.log (q : ℝ) := card_primeFactors_le_two_log hq
  linarith

private lemma dvd_div_of_prime_ne {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    p ∣ n / q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hm : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
  obtain ⟨k, hk⟩ := hm
  refine ⟨k, ?_⟩
  rw [hk, show p * q * k = q * (p * k) by ring, Nat.mul_div_cancel_left _ hq.pos]

private lemma buchstab_identity {Y z w n : ℕ}
    (hY : 1 ≤ Y) (hzw : z ≤ w) (hw : w ≤ Nat.sqrt Y) (hn_lo : Nat.sqrt Y < n) (hn_hi : n ≤ Y) :
    (if n.Prime then (1 : ℝ) else 0) =
      (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) -
      (((Finset.Ioc z w).filter
        (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) -
      (((Finset.Ioc w (Nat.sqrt Y)).filter
        (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, p ≤ q)).card : ℝ) +
      ((((Finset.Ioc z w ×ˢ Finset.Ioc z w).filter
        (fun pair => pair.2.Prime ∧ pair.1.Prime ∧ pair.2 < pair.1 ∧
          pair.1 * pair.2 ∣ n ∧ ∀ q ∈ (n / (pair.1 * pair.2)).primeFactors, pair.2 ≤ q)).card : ℕ) : ℝ) := by
  let sieveWeight1 : ℕ → ℕ → ℝ := fun z n => if ∀ q ∈ n.primeFactors, z < q then 1 else 0
  let sieveWeight2 : ℕ → ℕ → ℕ → ℝ := fun z w n =>
    (((Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ)
  let semiprimeWeight : ℕ → ℕ → ℕ → ℝ := fun w s n =>
    (((Finset.Ioc w s).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, p ≤ q)).card : ℝ)
  let multiPrimeWeight : ℕ → ℕ → ℕ → ℝ := fun z w n =>
    ((((Finset.Ioc z w ×ˢ Finset.Ioc z w).filter
      (fun pair => pair.2.Prime ∧ pair.1.Prime ∧ pair.2 < pair.1 ∧
        pair.1 * pair.2 ∣ n ∧ ∀ q ∈ (n / (pair.1 * pair.2)).primeFactors, pair.2 ≤ q)).card : ℕ) : ℝ)
  change (if n.Prime then (1 : ℝ) else 0) =
    sieveWeight1 z n - sieveWeight2 z w n - semiprimeWeight w (Nat.sqrt Y) n + multiPrimeWeight z w n
  have hsq1 : 1 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
  have hn2 : 2 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  set p₀ := n.minFac
  have hp₀_pr : p₀.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hp₀_dvd : p₀ ∣ n := Nat.minFac_dvd n
  have hp₀_le : ∀ q, q.Prime → q ∣ n → p₀ ≤ q := fun q hq hqn => Nat.minFac_le_of_dvd hq.two_le hqn
  have hp₀_mem : p₀ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_pr, hp₀_dvd, hn0⟩
  by_cases hcase1 : p₀ ≤ z
  · have hnp : ¬ n.Prime := by
      intro hpr
      have heq : p₀ = n := hpr.minFac_eq
      omega
    have hw1 : sieveWeight1 z n = 0 := by
      simp only [sieveWeight1, ite_eq_right_iff]
      intro h
      have := h p₀ hp₀_mem
      omega
    have hw2 : sieveWeight2 z w n = 0 := by
      simp only [sieveWeight2, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp ⟨hp_pr, hpn, hrough⟩
      have hp_gt : z < p := (Finset.mem_Ioc.mp hp).1
      have hne : p₀ ≠ p := by omega
      have hdvd' : p₀ ∣ n / p := dvd_div_of_prime_ne hp₀_pr hp_pr hne hp₀_dvd hpn
      have hnd0 : n / p ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hp_pr.ne_zero, Nat.le_of_dvd (by omega) hpn⟩
      have hmem : p₀ ∈ (n / p).primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_pr, hdvd', hnd0⟩
      have := hrough p₀ hmem
      omega
    have hw3 : semiprimeWeight w (Nat.sqrt Y) n = 0 := by
      simp only [semiprimeWeight, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp ⟨hp_pr, hpn, hrough⟩
      have hp_gt : w < p := (Finset.mem_Ioc.mp hp).1
      have hne : p₀ ≠ p := by omega
      have hdvd' : p₀ ∣ n / p := dvd_div_of_prime_ne hp₀_pr hp_pr hne hp₀_dvd hpn
      have hnd0 : n / p ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hp_pr.ne_zero, Nat.le_of_dvd (by omega) hpn⟩
      have hmem : p₀ ∈ (n / p).primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_pr, hdvd', hnd0⟩
      have := hrough p₀ hmem
      omega
    have hw4 : multiPrimeWeight z w n = 0 := by
      simp only [multiPrimeWeight, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨p₁, p₂⟩ hpair ⟨hp₂_pr, hp₁_pr, _, hmul_dvd, hrough⟩
      simp only [Finset.mem_product, Finset.mem_Ioc] at hpair
      have hne1 : p₀ ≠ p₁ := by omega
      have hne2 : p₀ ≠ p₂ := by omega
      have hcop : Nat.Coprime p₀ (p₁ * p₂) :=
        ((Nat.coprime_primes hp₀_pr hp₁_pr).mpr hne1).mul_right ((Nat.coprime_primes hp₀_pr hp₂_pr).mpr hne2)
      have hm : p₀ * (p₁ * p₂) ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp₀_dvd hmul_dvd
      obtain ⟨k, hk⟩ := hm
      have hdvd' : p₀ ∣ n / (p₁ * p₂) := by
        refine ⟨k, ?_⟩
        rw [hk, show p₀ * (p₁ * p₂) * k = (p₁ * p₂) * (p₀ * k) by ring,
          Nat.mul_div_cancel_left _ (Nat.mul_pos hp₁_pr.pos hp₂_pr.pos)]
      have hnd0 : n / (p₁ * p₂) ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.mul_ne_zero hp₁_pr.ne_zero hp₂_pr.ne_zero, Nat.le_of_dvd (by omega) hmul_dvd⟩
      have hmem : p₀ ∈ (n / (p₁ * p₂)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_pr, hdvd', hnd0⟩
      have := hrough p₀ hmem
      omega
    simp [hnp, hw1, hw2, hw3, hw4]
  · push Not at hcase1
    have hrough_n : ∀ q ∈ n.primeFactors, z < q := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd := Nat.dvd_of_mem_primeFactors hq
      have := hp₀_le q hq_pr hq_dvd
      omega
    have hw1 : sieveWeight1 z n = 1 := by
      dsimp only [sieveWeight1]
      exact if_pos hrough_n
    by_cases hpr : n.Prime
    · have hw2 : sieveWeight2 z w n = 0 := by
        simp only [sieveWeight2, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp ⟨hp_pr, hpn, _⟩
        have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hpn
        have hple := (Finset.mem_Ioc.mp hp).2
        omega
      have hw3 : semiprimeWeight w (Nat.sqrt Y) n = 0 := by
        simp only [semiprimeWeight, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp ⟨hp_pr, hpn, _⟩
        have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hpn
        have hple := (Finset.mem_Ioc.mp hp).2
        omega
      have hw4 : multiPrimeWeight z w n = 0 := by
        simp only [multiPrimeWeight, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨p₁, p₂⟩ hpair ⟨_, hp₁_pr, _, hmul_dvd, _⟩
        have hp₁n : p₁ ∣ n := dvd_trans (dvd_mul_right p₁ p₂) hmul_dvd
        have heq : p₁ = n := (Nat.prime_dvd_prime_iff_eq hp₁_pr hpr).mp hp₁n
        have hple := (Finset.mem_Ioc.mp (Finset.mem_product.mp hpair).1).2
        omega
      simp [hpr, hw1, hw2, hw3, hw4]
    · have hp₀_sq : p₀ ≤ Nat.sqrt Y := by
        rw [Nat.le_sqrt]
        have hsq : p₀ * p₀ ≤ n := by
          have := Nat.minFac_sq_le_self (by omega : 0 < n) hpr
          rwa [sq] at this
        exact le_trans hsq hn_hi
      by_cases hcase3 : w < p₀
      · have hw2 : sieveWeight2 z w n = 0 := by
          simp only [sieveWeight2, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp ⟨hp_pr, hpn, _⟩
          have hple := (Finset.mem_Ioc.mp hp).2
          have := hp₀_le p hp_pr hpn
          omega
        have hw4 : multiPrimeWeight z w n = 0 := by
          simp only [multiPrimeWeight, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨p₁, p₂⟩ hpair ⟨_, hp₁_pr, _, hmul_dvd, _⟩
          have hple := (Finset.mem_Ioc.mp (Finset.mem_product.mp hpair).1).2
          have := hp₀_le p₁ hp₁_pr (dvd_trans (dvd_mul_right p₁ p₂) hmul_dvd)
          omega
        have hw3 : semiprimeWeight w (Nat.sqrt Y) n = 1 := by
          have hfilt : (Finset.Ioc w (Nat.sqrt Y)).filter
              (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, p ≤ q) = {p₀} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, _⟩, hp_pr, hpn, hrough⟩
              by_contra hne
              have hne' : p₀ ≠ p := fun h => hne h.symm
              have hlt : p₀ < p := lt_of_le_of_ne (hp₀_le p hp_pr hpn) hne'
              have hdvd' : p₀ ∣ n / p := dvd_div_of_prime_ne hp₀_pr hp_pr hne' hp₀_dvd hpn
              have hnd0 : n / p ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hp_pr.ne_zero, Nat.le_of_dvd (by omega) hpn⟩
              have hmem : p₀ ∈ (n / p).primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_pr, hdvd', hnd0⟩
              have := hrough p₀ hmem
              omega
            · rintro rfl
              refine ⟨⟨hcase3, hp₀_sq⟩, hp₀_pr, hp₀_dvd, ?_⟩
              intro q hq
              exact hp₀_le q (Nat.prime_of_mem_primeFactors hq)
                (dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hp₀_dvd))
          dsimp only [semiprimeWeight]
          rw [hfilt]
          simp
        simp [hpr, hw1, hw2, hw3, hw4]
      · push Not at hcase3
        let S := (Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n)
        have hp₀_S : p₀ ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hcase1, hcase3⟩, hp₀_pr, hp₀_dvd⟩
        have hw2 : sieveWeight2 z w n = (S.card : ℝ) := by
          have hfilt : (Finset.Ioc z w).filter
              (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q) = S := by
            ext p
            simp only [Finset.mem_filter, S]
            constructor
            · rintro ⟨hp, hp_pr, hpn, _⟩; exact ⟨hp, hp_pr, hpn⟩
            · rintro ⟨hp, hp_pr, hpn⟩
              refine ⟨hp, hp_pr, hpn, ?_⟩
              intro q hq
              have hqd : q ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hpn)
              have := hp₀_le q (Nat.prime_of_mem_primeFactors hq) hqd
              omega
          dsimp only [sieveWeight2]
          rw [hfilt]
        have hw3 : semiprimeWeight w (Nat.sqrt Y) n = 0 := by
          simp only [semiprimeWeight, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp ⟨hp_pr, hpn, hrough⟩
          have hp_gt : w < p := (Finset.mem_Ioc.mp hp).1
          have hne : p₀ ≠ p := by omega
          have hdvd' : p₀ ∣ n / p := dvd_div_of_prime_ne hp₀_pr hp_pr hne hp₀_dvd hpn
          have hnd0 : n / p ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hp_pr.ne_zero, Nat.le_of_dvd (by omega) hpn⟩
          have hmem : p₀ ∈ (n / p).primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_pr, hdvd', hnd0⟩
          have := hrough p₀ hmem
          omega
        have hw4 : multiPrimeWeight z w n = (S.card : ℝ) - 1 := by
          have hfilt : (Finset.Ioc z w ×ˢ Finset.Ioc z w).filter
              (fun pair => pair.2.Prime ∧ pair.1.Prime ∧ pair.2 < pair.1 ∧
                pair.1 * pair.2 ∣ n ∧ ∀ q ∈ (n / (pair.1 * pair.2)).primeFactors, pair.2 ≤ q) =
              (S.erase p₀).image (fun p₁ => (p₁, p₀)) := by
            ext ⟨p₁, p₂⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_erase, S]
            constructor
            · rintro ⟨⟨hp₁_I, hp₂_I⟩, hp₂_pr, hp₁_pr, hlt, hmul_dvd, hrough⟩
              have hp₂_eq : p₂ = p₀ := by
                by_contra hne
                have hne' : p₀ ≠ p₂ := fun h => hne h.symm
                have hlt0 : p₀ < p₂ := lt_of_le_of_ne (hp₀_le p₂ hp₂_pr (dvd_trans (dvd_mul_left p₂ p₁) hmul_dvd)) hne'
                have hne1 : p₀ ≠ p₁ := by omega
                have hcop : Nat.Coprime p₀ (p₁ * p₂) :=
                  ((Nat.coprime_primes hp₀_pr hp₁_pr).mpr hne1).mul_right ((Nat.coprime_primes hp₀_pr hp₂_pr).mpr hne')
                have hm : p₀ * (p₁ * p₂) ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp₀_dvd hmul_dvd
                obtain ⟨k, hk⟩ := hm
                have hdvd' : p₀ ∣ n / (p₁ * p₂) := by
                  refine ⟨k, ?_⟩
                  rw [hk, show p₀ * (p₁ * p₂) * k = (p₁ * p₂) * (p₀ * k) by ring,
                    Nat.mul_div_cancel_left _ (Nat.mul_pos hp₁_pr.pos hp₂_pr.pos)]
                have hnd0 : n / (p₁ * p₂) ≠ 0 := Nat.div_ne_zero_iff.mpr
                  ⟨Nat.mul_ne_zero hp₁_pr.ne_zero hp₂_pr.ne_zero, Nat.le_of_dvd (by omega) hmul_dvd⟩
                have hmem : p₀ ∈ (n / (p₁ * p₂)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_pr, hdvd', hnd0⟩
                have := hrough p₀ hmem
                omega
              subst hp₂_eq
              refine ⟨p₁, ⟨by omega, hp₁_I, hp₁_pr, dvd_trans (dvd_mul_right p₁ p₀) hmul_dvd⟩, rfl⟩
            · rintro ⟨q₁, ⟨hne, hq₁_I, hq₁_pr, hq₁n⟩, heq⟩
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              have hlt : p₀ < q₁ := lt_of_le_of_ne (hp₀_le q₁ hq₁_pr hq₁n) (fun h => hne h.symm)
              have hcop : Nat.Coprime q₁ p₀ := (Nat.coprime_primes hq₁_pr hp₀_pr).mpr hne
              have hmul_dvd : q₁ * p₀ ∣ n := hcop.mul_dvd_of_dvd_of_dvd hq₁n hp₀_dvd
              refine ⟨⟨hq₁_I, Finset.mem_Ioc.mpr ⟨hcase1, hcase3⟩⟩, hp₀_pr, hq₁_pr, hlt, hmul_dvd, ?_⟩
              intro q hq
              exact hp₀_le q (Nat.prime_of_mem_primeFactors hq)
                (dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hmul_dvd))
          have hcard_eq : ((S.erase p₀).image (fun p₁ => (p₁, p₀))).card = S.card - 1 := by
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
              Finset.card_erase_of_mem hp₀_S]
          have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p₀, hp₀_S⟩
          dsimp only [multiPrimeWeight]
          rw [hfilt, hcard_eq, Nat.cast_sub hS_pos, Nat.cast_one]
        simp only [hpr, ↓reduceIte, hw1, hw2, hw3, hw4]
        ring

/- Section 5: Asymptotic helper lemmas -/

private lemma eventually_log_pow_div_rpow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun x : ℝ => Real.log x ^ k / x ^ α) atTop (nhds 0) := by
  have h := isLittleO_log_rpow_rpow_atTop (k : ℝ) hα
  have ht := h.tendsto_div_nhds_zero
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.rpow_natCast]

private lemma ev_mod_gt_sqrt_aux :
    ∀ᶠ x : ℝ in atTop, (2 * x) ^ (1 / 2 : ℝ) + 2 ≤ x ^ (332 / 625 : ℝ) := by
  have hdiff : (0 : ℝ) < (332 / 625 : ℝ) - 1 / 2 := by norm_num
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop 4] with x hx16 hpow
  have hx0 : 0 < x := by linarith
  have h2 : (2 * x) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hx0.le _)
  have h1le : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h4x : 4 * x ^ (1 / 2 : ℝ) ≤ x ^ (332 / 625 : ℝ) := by
    calc 4 * x ^ (1 / 2 : ℝ)
        ≤ x ^ ((332 / 625 : ℝ) - 1 / 2) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx0.le _)
      _ = x ^ (332 / 625 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
  linarith

private lemma ev_mod_le_2x_aux :
    ∀ᶠ x : ℝ in atTop, (9 / 8 : ℝ) ^ 4 * x ^ (332 / 625 : ℝ) ≤ 2 * x := by
  have hdiff : (0 : ℝ) < 1 - (332 / 625 : ℝ) := by norm_num
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop 2] with x hx16 hpow
  have hx0 : 0 < x := by linarith
  have hc : (9 / 8 : ℝ) ^ 4 ≤ 2 := by norm_num
  calc (9 / 8 : ℝ) ^ 4 * x ^ (332 / 625 : ℝ)
      ≤ 2 * x ^ (332 / 625 : ℝ) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx0.le _)
    _ ≤ x ^ (1 - (332 / 625 : ℝ)) * x ^ (332 / 625 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
    _ = x := Real.rpow_one x
    _ ≤ 2 * x := by linarith

private lemma ev_zw_ord_aux {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) :
    ∀ᶠ x : ℝ in atTop,
      x ^ (1 / 7 + 1 / 1000 : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ) ∧
      x ^ (3 / 7 - 1 / 1000 : ℝ) + 2 ≤ Real.sqrt (x / 2) ∧
      Real.sqrt (2 * x) + 2 ≤ δ * (x - 1) := by
  have hdiff1 : (0 : ℝ) < (1 / 2 : ℝ) - (3 / 7 - 1 / 1000 : ℝ) := by norm_num
  have hdiff2 : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hdiff1).eventually_ge_atTop 8,
    (tendsto_rpow_atTop hdiff2).eventually_ge_atTop (16 / δ)] with x hx16 h1' h2'
  have hx0 : 0 < x := by linarith
  refine ⟨Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num), ?_, ?_⟩
  · have hsqx : Real.sqrt (x / 2) = x ^ (1 / 2 : ℝ) / Real.sqrt 2 := by
      rw [Real.sqrt_div hx0.le, Real.sqrt_eq_rpow]
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hge1 : (1 : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h8 : 8 * x ^ (3 / 7 - 1 / 1000 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      calc 8 * x ^ (3 / 7 - 1 / 1000 : ℝ)
          ≤ x ^ ((1 / 2 : ℝ) - (3 / 7 - 1 / 1000 : ℝ)) * x ^ (3 / 7 - 1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hx0.le _)
        _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
    rw [hsqx]
    have hdiv : x ^ (1 / 2 : ℝ) / 2 ≤ x ^ (1 / 2 : ℝ) / Real.sqrt 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) (Real.sqrt_pos.mpr (by norm_num)) hsq2
    linarith
  · have hsq2x : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hx0.le]
      have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hx0.le _)
    have h1le : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hmul : (16 / δ) * x ^ (1 / 2 : ℝ) ≤ x := by
      calc (16 / δ) * x ^ (1 / 2 : ℝ)
          ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hx0.le _)
        _ = x ^ (1 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
        _ = x := Real.rpow_one x
    have hδx : 16 * x ^ (1 / 2 : ℝ) ≤ δ * x := by
      have := mul_le_mul_of_nonneg_left hmul hδ_pos.le
      have heq : δ * (16 / δ * x ^ (1 / 2 : ℝ)) = 16 * x ^ (1 / 2 : ℝ) := by
        field_simp
      linarith
    have hδ1 : δ ≤ 1 := hδ_lt1.le
    have hx12 : 4 ≤ x ^ (1 / 2 : ℝ) := by
      have h4 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h4]
      exact Real.rpow_le_rpow (by norm_num) hx16 (by norm_num)
    linarith

private lemma ev_pp_small_aux {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      Real.log (2 * x) * Real.sqrt (Real.sqrt (2 * x) * (2 * Real.log (2 * x))) *
        Real.sqrt ((2 * x) * (1 + Real.log (2 * x)) ^ 24) ≤ (η / 4) * x := by
  have ht := (eventually_log_pow_div_rpow (by norm_num : (0 : ℝ) < 1 / 4) 14).eventually
    (eventually_le_nhds (show (0 : ℝ) < η / (2 ^ 25) by positivity))
  filter_upwards [eventually_ge_atTop (Real.exp 2), ht] with x hx hrat
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hx
    rwa [Real.log_exp] at this
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith
  have h1log : 1 + Real.log (2 * x) ≤ 3 * Real.log x := by linarith
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := by
    have h1 : (1 : ℝ) < Real.exp 2 := by
      have : (0 : ℝ) < 2 := by norm_num
      exact Real.one_lt_exp_iff.mpr this
    exact Real.log_nonneg (by linarith)
  have hsq1 : Real.sqrt (Real.sqrt (2 * x) * (2 * Real.log (2 * x))) ≤
      2 * x ^ (1 / 4 : ℝ) * Real.log x := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * x ^ (1 / 4 : ℝ) * Real.log x)]
    apply Real.sqrt_le_sqrt
    have hsq2x : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hx0.le]
      have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hx0.le _)
    have hsq_eq : (2 * x ^ (1 / 4 : ℝ) * Real.log x) ^ 2 = 4 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by
      have : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc (2 * x ^ (1 / 4 : ℝ) * Real.log x) ^ 2
          = 4 * (x ^ (1 / 4 : ℝ)) ^ 2 * (Real.log x) ^ 2 := by ring
        _ = 4 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by rw [this]
    rw [hsq_eq]
    have h2l : 2 * Real.log (2 * x) ≤ 2 * (Real.log x) ^ 2 := by nlinarith
    calc Real.sqrt (2 * x) * (2 * Real.log (2 * x))
        ≤ (2 * x ^ (1 / 2 : ℝ)) * (2 * (Real.log x) ^ 2) :=
          mul_le_mul hsq2x h2l (by positivity) (by positivity)
      _ = 4 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 := by ring
  have hsq2 : Real.sqrt ((2 * x) * (1 + Real.log (2 * x)) ^ 24) ≤
      2 * x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ 12 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow]
    have h2le : (2 * x) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx0.le _)
    have h24 : Real.sqrt ((1 + Real.log (2 * x)) ^ 24) ≤ (3 * Real.log x) ^ 12 := by
      rw [show (1 + Real.log (2 * x)) ^ 24 = ((1 + Real.log (2 * x)) ^ 12) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      exact pow_le_pow_left₀ (by positivity) h1log 12
    exact mul_le_mul h2le h24 (Real.sqrt_nonneg _) (by positivity)
  have hlog14 : Real.log x ^ 14 ≤ (η / 2 ^ 25) * x ^ (1 / 4 : ℝ) := by
    rwa [div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)] at hrat
  have h312 : (8 * (3 : ℝ) ^ 12) * (η / 2 ^ 25) ≤ η / 4 := by
    have hc : (8 * (3 : ℝ) ^ 12) / 2 ^ 25 ≤ 1 / 4 := by norm_num
    have := mul_le_mul_of_nonneg_right hc hη.le
    linarith
  have hmerge : x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  calc Real.log (2 * x) * Real.sqrt (Real.sqrt (2 * x) * (2 * Real.log (2 * x))) *
        Real.sqrt ((2 * x) * (1 + Real.log (2 * x)) ^ 24)
      ≤ (2 * Real.log x) * (2 * x ^ (1 / 4 : ℝ) * Real.log x) *
        (2 * x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ 12) := by
        refine mul_le_mul ?_ hsq2 (Real.sqrt_nonneg _) (by positivity)
        exact mul_le_mul hlog2x hsq1 (Real.sqrt_nonneg _) (by positivity)
    _ = (8 * (3 : ℝ) ^ 12) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) * Real.log x ^ 14 := by ring
    _ ≤ (8 * (3 : ℝ) ^ 12) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) * ((η / 2 ^ 25) * x ^ (1 / 4 : ℝ)) := by
        gcongr
    _ = ((8 * (3 : ℝ) ^ 12) * (η / 2 ^ 25)) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
    _ = ((8 * (3 : ℝ) ^ 12) * (η / 2 ^ 25)) * x := by rw [hmerge]
    _ ≤ (η / 4) * x := mul_le_mul_of_nonneg_right h312 hx0.le

private lemma ev_cop_small_aux {ε_s : ℝ} (hε_s_pos : 0 < ε_s) :
    ∀ᶠ x : ℝ in atTop,
      256 * (Real.sqrt (2 * x) + 2 * Real.log (2 * x)) ≤ ε_s * x / Real.log x := by
  have ht1 := (eventually_log_pow_div_rpow (by norm_num : (0 : ℝ) < 1 / 2) 1).eventually
    (eventually_le_nhds (show (0 : ℝ) < ε_s / 4096 by positivity))
  have ht2 := (eventually_log_pow_div_rpow (by norm_num : (0 : ℝ) < 1) 2).eventually
    (eventually_le_nhds (show (0 : ℝ) < ε_s / 4096 by positivity))
  filter_upwards [eventually_ge_atTop (Real.exp 2), ht1, ht2] with x hx h1' h2'
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hx
    rwa [Real.log_exp] at this
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']; linarith
  have hsq2x : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hx0.le]
    have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx0.le _)
  rw [le_div_iff₀ (by linarith)]
  have hb1 : Real.log x ≤ (ε_s / 4096) * x ^ (1 / 2 : ℝ) := by
    rw [pow_one, div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)] at h1'; exact h1'
  have hb2 : Real.log x ^ 2 ≤ (ε_s / 4096) * x := by
    rw [Real.rpow_one, div_le_iff₀ hx0] at h2'; exact h2'
  have hpart1 : 256 * Real.sqrt (2 * x) * Real.log x ≤ (ε_s / 2) * x := by
    calc 256 * Real.sqrt (2 * x) * Real.log x
        ≤ 256 * (2 * x ^ (1 / 2 : ℝ)) * ((ε_s / 4096) * x ^ (1 / 2 : ℝ)) := by gcongr
      _ = (ε_s / 8) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
      _ = (ε_s / 8) * x := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ (ε_s / 2) * x := by nlinarith
  have hpart2 : 256 * (2 * Real.log (2 * x)) * Real.log x ≤ (ε_s / 2) * x := by
    calc 256 * (2 * Real.log (2 * x)) * Real.log x
        ≤ 256 * (2 * (2 * Real.log x)) * Real.log x := by gcongr
      _ = 1024 * Real.log x ^ 2 := by ring
      _ ≤ 1024 * ((ε_s / 4096) * x) := by gcongr
      _ = (ε_s / 4) * x := by ring
      _ ≤ (ε_s / 2) * x := by nlinarith
  linarith

private lemma box_mod_and_totient_bounds
    (c_x a_r b_r a_s b_s a_t b_t a_m b_m x : ℝ) (rough : Bool)
    (hcx1 : 1 ≤ c_x) (hcx2 : c_x ≤ 2)
    (har1 : 1 ≤ a_r) (harb : a_r < b_r) (hbr : b_r ≤ 9 / 8)
    (has1 : 1 ≤ a_s) (hasb : a_s < b_s) (hbs : b_s ≤ 9 / 8)
    (hat1 : 1 ≤ a_t) (hatb : a_t < b_t) (hbt : b_t ≤ 9 / 8)
    (ham1 : 1 ≤ a_m) (hamb : a_m < b_m) (hbm : b_m ≤ 9 / 8)
    (hx4 : 4 ≤ x)
    (hxr : (16 : ℝ) ≤ x ^ (1249 / 40000 : ℝ))
    (hxs : (16 : ℝ) ≤ x ^ (1247 / 80000 : ℝ))
    (hxm : (16 : ℝ) ≤ x ^ (293 / 625 : ℝ))
    (hmod_gt : (2 * x) ^ (1 / 2 : ℝ) + 2 ≤ x ^ (332 / 625 : ℝ))
    (hmod_le : (9 / 8 : ℝ) ^ 4 * x ^ (332 / 625 : ℝ) ≤ 2 * x) :
    let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
    let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
    let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
    let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
    let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
    let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
    let Y := ⌊c_x * x⌋₊
    (∀ r ∈ Ir, 0 < r) ∧ (∀ s ∈ Is, 0 < s) ∧ (∀ t ∈ It, 0 < t) ∧ (∀ m ∈ Im, 0 < m) ∧
    (∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256) ∧
    (∀ u ∈ box, 2 ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∧
      Nat.sqrt Y < u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∧
      ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤ 2 * x) := by
  intro Ir Is It Im0 Im box Y
  have hx0 : 0 < x := by linarith
  have hY_le_2x : (Y : ℝ) ≤ 2 * x :=
    le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hcx2 hx0.le)
  have hY4 : 4 ≤ Y := Nat.le_floor (by push_cast; nlinarith only [hcx1, hx4])
  have hIr_pos : ∀ r ∈ Ir, 0 < r := fun r hr =>
    lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hr).1
  have hIs_pos : ∀ s ∈ Is, 0 < s := fun s hs =>
    lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hs).1
  have hIt_pos : ∀ t ∈ It, 0 < t := fun t ht =>
    lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ht).1
  have hIm_sub : Im ⊆ Im0 := by
    dsimp only [Im]
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Subset.rfl
  have hIm_pos : ∀ m ∈ Im, 0 < m := fun m hm =>
    lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (hIm_sub hm)).1
  have htot_Ioc : ∀ (a b E : ℝ), 1 ≤ a → a < b → b ≤ 9 / 8 → 16 ≤ E →
      ∑ n ∈ Finset.Ioc ⌊a * E⌋₊ ⌊b * E⌋₊, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 4 := by
    intro a b E ha hab hb hE
    have hA1 : 1 ≤ ⌊a * E⌋₊ := Nat.le_floor (by push_cast; nlinarith only [ha, hE])
    have hA_gt : a * E - 1 ≤ (⌊a * E⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (a * E)]
    have hB_le : (⌊b * E⌋₊ : ℝ) ≤ b * E := Nat.floor_le (by nlinarith only [ha, hab, hE])
    have hBA : (⌊b * E⌋₊ : ℝ) ≤ (4 / 3 : ℝ) * (⌊a * E⌋₊ : ℝ) := by
      have h1 : b * E ≤ (9 / 8 : ℝ) * E := by nlinarith only [hb, hE]
      have h2 : E ≤ a * E := by nlinarith only [ha, hE]
      linarith only [hA_gt, hB_le, h1, h2, hE]
    exact sum_inv_totient_Ioc_le hA1 hBA
  have htot_box : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256 := by
    refine sum_inv_totient_box_le Ir Is It Im
      (htot_Ioc a_r b_r _ har1 harb hbr hxr)
      (htot_Ioc a_s b_s _ has1 hasb hbs hxs)
      (htot_Ioc a_t b_t _ hat1 hatb hbt hxs)
      ?_ hIr_pos hIs_pos hIt_pos hIm_pos
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIm_sub (fun _ _ _ => by positivity))
      (htot_Ioc a_m b_m _ ham1 hamb hbm hxm)
  refine ⟨hIr_pos, hIs_pos, hIt_pos, hIm_pos, htot_box, ?_⟩
  intro ⟨r, s, t, m⟩ hu
  simp only [box, Finset.mem_product] at hu
  have hr_lo : x ^ (1249 / 40000 : ℝ) < (r : ℝ) := by
    have h1 : a_r * x ^ (1249 / 40000 : ℝ) < (r : ℝ) :=
      (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hu.1).1
    nlinarith only [h1, har1, hxr]
  have hs_lo : x ^ (1247 / 80000 : ℝ) < (s : ℝ) := by
    have h1 : a_s * x ^ (1247 / 80000 : ℝ) < (s : ℝ) :=
      (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hu.2.1).1
    nlinarith only [h1, has1, hxs]
  have ht_lo : x ^ (1247 / 80000 : ℝ) < (t : ℝ) := by
    have h1 : a_t * x ^ (1247 / 80000 : ℝ) < (t : ℝ) :=
      (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hu.2.2.1).1
    nlinarith only [h1, hat1, hxs]
  have hm_lo : x ^ (293 / 625 : ℝ) < (m : ℝ) := by
    have h1 : a_m * x ^ (293 / 625 : ℝ) < (m : ℝ) :=
      (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp (hIm_sub hu.2.2.2)).1
    nlinarith only [h1, ham1, hxm]
  have hr_hi : (r : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ) := by
    have h1 := (Nat.le_floor_iff (by nlinarith only [har1, harb, hxr])).mp (Finset.mem_Ioc.mp hu.1).2
    nlinarith only [h1, hbr, hxr]
  have hs_hi : (s : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ) := by
    have h1 := (Nat.le_floor_iff (by nlinarith only [has1, hasb, hxs])).mp (Finset.mem_Ioc.mp hu.2.1).2
    nlinarith only [h1, hbs, hxs]
  have ht_hi : (t : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ) := by
    have h1 := (Nat.le_floor_iff (by nlinarith only [hat1, hatb, hxs])).mp (Finset.mem_Ioc.mp hu.2.2.1).2
    nlinarith only [h1, hbt, hxs]
  have hm_hi : (m : ℝ) ≤ (9 / 8 : ℝ) * x ^ (293 / 625 : ℝ) := by
    have h1 := (Nat.le_floor_iff (by nlinarith only [ham1, hamb, hxm])).mp (Finset.mem_Ioc.mp (hIm_sub hu.2.2.2)).2
    nlinarith only [h1, hbm, hxm]
  have hpow_sum : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) = x ^ (332 / 625 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hq_gt : x ^ (332 / 625 : ℝ) < ((r * s * t * m : ℕ) : ℝ) := by
    have hcast : ((r * s * t * m : ℕ) : ℝ) = (r : ℝ) * (s : ℝ) * (t : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hcast, ← hpow_sum]
    have h1 : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) < (r : ℝ) * (s : ℝ) :=
      mul_lt_mul'' hr_lo hs_lo (by positivity) (by positivity)
    have h2 : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) * x ^ (1247 / 80000 : ℝ) <
        (r : ℝ) * (s : ℝ) * (t : ℝ) :=
      mul_lt_mul'' h1 ht_lo (by positivity) (by positivity)
    exact mul_lt_mul'' h2 hm_lo (by positivity) (by positivity)
  have hq_le : ((r * s * t * m : ℕ) : ℝ) ≤ 2 * x := by
    have hcast : ((r * s * t * m : ℕ) : ℝ) = (r : ℝ) * (s : ℝ) * (t : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hcast]
    calc (r : ℝ) * (s : ℝ) * (t : ℝ) * (m : ℝ)
        ≤ ((9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)) * ((9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)) *
          ((9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)) * ((9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)) := by gcongr
      _ = (9 / 8 : ℝ) ^ 4 * (x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
          x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ)) := by ring
      _ = (9 / 8 : ℝ) ^ 4 * x ^ (332 / 625 : ℝ) := by rw [hpow_sum]
      _ ≤ 2 * x := hmod_le
  have hsqY_le : (Nat.sqrt Y : ℝ) ≤ (2 * x) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (Nat.sqrt Y : ℝ) ^ 2 ≤ 2 * x := by
      have hnat : Nat.sqrt Y * Nat.sqrt Y ≤ Y := Nat.sqrt_le Y
      have hreal : (Nat.sqrt Y : ℝ) ^ 2 ≤ (Y : ℝ) := by rw [sq]; exact_mod_cast hnat
      linarith only [hreal, hY_le_2x]
    calc (Nat.sqrt Y : ℝ) = Real.sqrt ((Nat.sqrt Y : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hsq
  have hsq_lt_r : (Nat.sqrt Y : ℝ) < ((r * s * t * m : ℕ) : ℝ) := by linarith only [hsqY_le, hmod_gt, hq_gt]
  have hsq_lt : Nat.sqrt Y < r * s * t * m := by exact_mod_cast hsq_lt_r
  have h2le : 2 ≤ r * s * t * m := by
    have : 2 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
    omega
  exact ⟨h2le, hsq_lt, hq_le⟩

private lemma termB_abel_bound
    (box : Finset (ℕ × ℕ × ℕ × ℕ)) (Y K z w : ℕ) (x δ ε_s η : ℝ)
    (hx0 : 0 < x) (hη : 0 < η) (hδ_pos : 0 < δ) (hδ_le_quarter : δ ≤ 1 / 4)
    (hδ_le_eta : 512 * δ ≤ η / 16) (hε_s_eq : ε_s = η / 64)
    (hlogx_ge2 : 2 ≤ Real.log x) (hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x)
    (hY4 : 4 ≤ Y) (hY_le_2x : (Y : ℝ) ≤ 2 * x) (hY_ge_xsub : x - 1 ≤ (Y : ℝ))
    (hK_eq : K = ⌊δ * (Y : ℝ)⌋₊)
    (hz_eq : z = ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊)
    (hw_eq : w = ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊)
    (hzw1 : x ^ (1 / 7 + 1 / 1000 : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ))
    (hzw2 : x ^ (3 / 7 - 1 / 1000 : ℝ) + 2 ≤ Real.sqrt (x / 2))
    (hzw3 : Real.sqrt (2 * x) + 2 ≤ δ * (x - 1))
    (hcop_sm : 256 * (Real.sqrt (2 * x) + 2 * Real.log (2 * x)) ≤ ε_s * x / Real.log x)
    (hmid_log : Real.log (2 / δ) ≤ Real.log x)
    (htot_box : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256)
    (hmod_bounds : ∀ u ∈ box, 2 ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∧
      Nat.sqrt Y < u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∧
      ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤ 2 * x)
    (hh2 : ∀ k ∈ Finset.Ioc K Y,
      |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
        (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) *
          ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
           (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
             (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
        ε_s * x / Real.log x ∧
      |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
        (((Finset.Ioc z w).filter
          (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) *
          ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
           (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
             (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
        ε_s * x / Real.log x)
    (hh3 : ∀ k ∈ Finset.Ioc K Y,
      |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
        (((Finset.Ioc w (Nat.sqrt Y)).filter
          (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, p ≤ q)).card : ℝ) *
          ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
           (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
             (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
        ε_s * x / Real.log x)
    (hh4 : ∀ k ∈ Finset.Ioc K Y,
      |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
        ((((Finset.Ioc z w ×ˢ Finset.Ioc z w).filter
          (fun pair => pair.2.Prime ∧ pair.1.Prime ∧ pair.2 < pair.1 ∧
            pair.1 * pair.2 ∣ n ∧ ∀ q ∈ (n / (pair.1 * pair.2)).primeFactors, pair.2 ≤ q)).card : ℕ) : ℝ) *
          ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
           (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
             (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
        ε_s * x / Real.log x) :
    |∑ u ∈ box,
      ((∑ p ∈ (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ)) /
          (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ (η / 2) * x := by
  let modProd : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  let apDisc : ℕ → ℕ → ℝ := fun q n =>
    (if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
      (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)
  let sieveWeight1 : ℕ → ℕ → ℝ := fun z n => if ∀ q ∈ n.primeFactors, z < q then 1 else 0
  let sieveWeight2 : ℕ → ℕ → ℕ → ℝ := fun z w n =>
    (((Finset.Ioc z w).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ)
  let semiprimeWeight : ℕ → ℕ → ℕ → ℝ := fun w s n =>
    (((Finset.Ioc w s).filter (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, p ≤ q)).card : ℝ)
  let multiPrimeWeight : ℕ → ℕ → ℕ → ℝ := fun z w n =>
    ((((Finset.Ioc z w ×ˢ Finset.Ioc z w).filter
      (fun pair => pair.2.Prime ∧ pair.1.Prime ∧ pair.2 < pair.1 ∧
        pair.1 * pair.2 ∣ n ∧ ∀ q ∈ (n / (pair.1 * pair.2)).primeFactors, pair.2 ≤ q)).card : ℕ) : ℝ)
  have hε_s_pos : 0 < ε_s := by rw [hε_s_eq]; positivity
  let Epi : ℕ → ℝ := fun k => ∑ u ∈ box,
    ((((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD modProd u])).card : ℝ) -
      (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient (modProd u) : ℝ))
  let a : ℕ → ℝ := fun n => ∑ u ∈ box,
    ((if n.Prime ∧ n ≡ 1 [MOD modProd u] then (1 : ℝ) else 0) -
      (if n.Prime then (1 : ℝ) / (Nat.totient (modProd u) : ℝ) else 0))
  have ha_sum : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, a n = Epi k := by
    intro k
    dsimp only [a, Epi]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_boole]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have htermB_eq : (∑ u ∈ box,
      ((∑ p ∈ (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n ≡ 1 [MOD modProd u]), Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ)) / (Nat.totient (modProd u) : ℝ))) =
      ∑ n ∈ Finset.Icc 1 Y, a n * Real.log (n : ℝ) := by
    dsimp only [a]
    have hswap : ∑ n ∈ Finset.Icc 1 Y,
        (∑ u ∈ box, ((if n.Prime ∧ n ≡ 1 [MOD modProd u] then (1 : ℝ) else 0) -
          (if n.Prime then (1 : ℝ) / (Nat.totient (modProd u) : ℝ) else 0))) * Real.log (n : ℝ) =
        ∑ u ∈ box, ∑ n ∈ Finset.Icc 1 Y,
          (((if n.Prime ∧ n ≡ 1 [MOD modProd u] then (1 : ℝ) else 0) -
            (if n.Prime then (1 : ℝ) / (Nat.totient (modProd u) : ℝ) else 0)) * Real.log (n : ℝ)) := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · have h1 : ∀ n : ℕ, (if n.Prime ∧ n ≡ 1 [MOD modProd u] then (1 : ℝ) else 0) * Real.log (n : ℝ) =
          if n.Prime ∧ n ≡ 1 [MOD modProd u] then Real.log (n : ℝ) else 0 := by
        intro n; split_ifs <;> ring
      simp_rw [h1, ← Finset.sum_filter]
    · have h2 : ∀ n : ℕ, (if n.Prime then (1 : ℝ) / (Nat.totient (modProd u) : ℝ) else 0) * Real.log (n : ℝ) =
          if n.Prime then Real.log (n : ℝ) / (Nat.totient (modProd u) : ℝ) else 0 := by
        intro n; split_ifs <;> ring
      simp_rw [h2, ← Finset.sum_filter]
      rw [Finset.sum_div]
  have habel := abel_sum_log a Y (by omega)
  simp_rw [ha_sum] at habel
  have hK_le_Y1 : K ≤ Y - 1 := by
    have hK_le : (K : ℝ) ≤ δ * (Y : ℝ) := hK_eq ▸ Nat.floor_le (by positivity)
    have hY_ge4 : (4 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY4
    have hlt : (K : ℝ) < (Y : ℝ) - 1 := by nlinarith only [hK_le, hY_ge4, hδ_le_quarter]
    have hK_lt : K < Y := by exact_mod_cast (by linarith only [hlt] : (K : ℝ) < (Y : ℝ))
    omega
  have hsq_le_K : Nat.sqrt Y ≤ K := by
    have hsq_r : (Nat.sqrt Y : ℝ) ≤ Real.sqrt (2 * x) := by
      have hsq : (Nat.sqrt Y : ℝ) ^ 2 ≤ 2 * x := by
        have hnat : Nat.sqrt Y * Nat.sqrt Y ≤ Y := Nat.sqrt_le Y
        have hreal : (Nat.sqrt Y : ℝ) ^ 2 ≤ (Y : ℝ) := by rw [sq]; exact_mod_cast hnat
        linarith only [hreal, hY_le_2x]
      calc (Nat.sqrt Y : ℝ) = Real.sqrt ((Nat.sqrt Y : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hsq
    have hK_gt : δ * (Y : ℝ) - 1 < (K : ℝ) := by
      rw [hK_eq]; linarith only [Nat.lt_floor_add_one (δ * (Y : ℝ))]
    have hδY : δ * (x - 1) ≤ δ * (Y : ℝ) := mul_le_mul_of_nonneg_left hY_ge_xsub hδ_pos.le
    exact_mod_cast (show (Nat.sqrt Y : ℝ) ≤ (K : ℝ) by linarith only [hsq_r, hzw3, hδY, hK_gt])
  have hzw_nat : z ≤ w ∧ w ≤ Nat.sqrt Y := by
    refine ⟨hz_eq ▸ hw_eq ▸ Nat.floor_mono hzw1, ?_⟩
    have hw_le : (w : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ) := hw_eq ▸ Nat.floor_le (by positivity)
    have hsq_ge : Real.sqrt (x / 2) - 1 < (Nat.sqrt Y : ℝ) := by
      have hx4' : (4 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY4
      have h1 : x / 2 ≤ (Y : ℝ) := by linarith only [hY_ge_xsub, hx4']
      have h2 : Real.sqrt (x / 2) ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (Y : ℝ) < (Nat.sqrt Y : ℝ) + 1 := by
        have hnat : Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := Nat.lt_succ_sqrt Y
        have hreal : (Y : ℝ) < ((Nat.sqrt Y : ℝ) + 1) ^ 2 := by rw [sq]; exact_mod_cast hnat
        calc Real.sqrt (Y : ℝ) < Real.sqrt (((Nat.sqrt Y : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt (Nat.cast_nonneg Y) hreal
          _ = (Nat.sqrt Y : ℝ) + 1 := Real.sqrt_sq (by positivity)
      linarith only [h2, h3]
    exact_mod_cast (show (w : ℝ) ≤ (Nat.sqrt Y : ℝ) by linarith only [hw_le, hzw2, hsq_ge])
  have hEpi_big : ∀ k ∈ Finset.Ioc K Y, |Epi k| ≤ 5 * ε_s * x / Real.log x := by
    intro k hk
    have hk_ge_sq : Nat.sqrt Y ≤ k := le_trans hsq_le_K (Finset.mem_Ioc.mp hk).1.le
    have hk_le_Y : k ≤ Y := (Finset.mem_Ioc.mp hk).2
    let Sprime := ∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, (if n.Prime then (1 : ℝ) else 0) * apDisc (modProd u) n
    have hdiff_cop : |Epi k - Sprime| ≤ 256 * (Real.sqrt (2 * x) + 2 * Real.log (2 * x)) := by
      dsimp only [Epi, Sprime]
      rw [← Finset.sum_sub_distrib]
      have hsqY_le : (Nat.sqrt Y : ℝ) ≤ Real.sqrt (2 * x) := by
        have hsq : (Nat.sqrt Y : ℝ) ^ 2 ≤ 2 * x := by
          have hnat : Nat.sqrt Y * Nat.sqrt Y ≤ Y := Nat.sqrt_le Y
          have hreal : (Nat.sqrt Y : ℝ) ^ 2 ≤ (Y : ℝ) := by rw [sq]; exact_mod_cast hnat
          linarith only [hreal, hY_le_2x]
        calc (Nat.sqrt Y : ℝ) = Real.sqrt ((Nat.sqrt Y : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hsq
      calc |∑ u ∈ box, (((((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD modProd u])).card : ℝ) -
              (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient (modProd u) : ℝ)) -
              ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, (if n.Prime then (1 : ℝ) else 0) * apDisc (modProd u) n)|
          ≤ ∑ u ∈ box, |((((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD modProd u])).card : ℝ) -
              (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient (modProd u) : ℝ)) -
              ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, (if n.Prime then (1 : ℝ) else 0) * apDisc (modProd u) n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ box, ((Real.sqrt (2 * x) + 2 * Real.log (2 * x)) / (Nat.totient (modProd u) : ℝ)) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have ⟨hq2, hq_gt, hq_le⟩ := hmod_bounds u hu
            have h1 := pi_err_sub_Ioc_apDisc_le hq2 hq_gt hk_ge_sq
            have hq_pos : 0 < modProd u := lt_of_lt_of_le (by norm_num) hq2
            have hlog_q : Real.log (modProd u : ℝ) ≤ Real.log (2 * x) :=
              Real.log_le_log (by exact_mod_cast hq_pos) hq_le
            have hphipos : (0 : ℝ) < (Nat.totient (modProd u) : ℝ) :=
              by exact_mod_cast Nat.totient_pos.mpr hq_pos
            exact le_trans h1 (div_le_div_of_nonneg_right (by linarith only [hsqY_le, hlog_q]) hphipos.le)
        _ = (Real.sqrt (2 * x) + 2 * Real.log (2 * x)) * ∑ u ∈ box, (1 : ℝ) / (Nat.totient (modProd u) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
        _ ≤ (Real.sqrt (2 * x) + 2 * Real.log (2 * x)) * 256 := by
            refine mul_le_mul_of_nonneg_left htot_box ?_
            have hY_ge1 : (1 : ℝ) ≤ 2 * x := by
              have : (4 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY4
              linarith only [this, hY_le_2x]
            have : 0 ≤ Real.log (2 * x) := Real.log_nonneg hY_ge1
            positivity
        _ = 256 * (Real.sqrt (2 * x) + 2 * Real.log (2 * x)) := by ring
    let S1 := ∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, sieveWeight1 z n * apDisc (modProd u) n
    let S2 := ∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, sieveWeight2 z w n * apDisc (modProd u) n
    let S3 := ∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, semiprimeWeight w (Nat.sqrt Y) n * apDisc (modProd u) n
    let S4 := ∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k, multiPrimeWeight z w n * apDisc (modProd u) n
    have hbuch_sum : Sprime = S1 - S2 - S3 + S4 := by
      dsimp only [Sprime, S1, S2, S3, S4]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun n hn => ?_))
      have hnI := Finset.mem_Ioc.mp hn
      have hb := buchstab_identity (by omega : 1 ≤ Y) hzw_nat.1 hzw_nat.2 hnI.1 (le_trans hnI.2 hk_le_Y)
      change (if n.Prime then (1 : ℝ) else 0) =
        sieveWeight1 z n - sieveWeight2 z w n - semiprimeWeight w (Nat.sqrt Y) n + multiPrimeWeight z w n at hb
      rw [hb]
      ring
    have h2a : |S1| ≤ ε_s * x / Real.log x := (hh2 k hk).1
    have h2b : |S2| ≤ ε_s * x / Real.log x := (hh2 k hk).2
    have h3a : |S3| ≤ ε_s * x / Real.log x := hh3 k hk
    have h4a : |S4| ≤ ε_s * x / Real.log x := hh4 k hk
    have hSprime_le : |Sprime| ≤ 4 * ε_s * x / Real.log x := by
      rw [hbuch_sum]
      calc |S1 - S2 - S3 + S4|
          ≤ |S1 - S2 - S3| + |S4| := abs_add_le _ _
        _ ≤ (|S1 - S2| + |S3|) + |S4| := by linarith only [abs_sub (S1 - S2) S3]
        _ ≤ ((|S1| + |S2|) + |S3|) + |S4| := by linarith only [abs_sub S1 S2]
        _ ≤ 4 * (ε_s * x / Real.log x) := by linarith only [h2a, h2b, h3a, h4a]
        _ = 4 * ε_s * x / Real.log x := by ring
    calc |Epi k| = |(Epi k - Sprime) + Sprime| := by ring_nf
      _ ≤ |Epi k - Sprime| + |Sprime| := abs_add_le _ _
      _ ≤ 256 * (Real.sqrt (2 * x) + 2 * Real.log (2 * x)) + 4 * ε_s * x / Real.log x :=
          add_le_add hdiff_cop hSprime_le
      _ ≤ ε_s * x / Real.log x + 4 * ε_s * x / Real.log x := by linarith only [hcop_sm]
      _ = 5 * ε_s * x / Real.log x := by ring
  have hsplit_abel : Finset.Icc 1 (Y - 1) = Finset.Icc 1 K ∪ Finset.Ioc K (Y - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_abel : Disjoint (Finset.Icc 1 K) (Finset.Ioc K (Y - 1)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hsmall_abel : |∑ k ∈ Finset.Icc 1 K, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k| ≤
      (η / 16) * x := by
    calc |∑ k ∈ Finset.Icc 1 K, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k|
        ≤ ∑ k ∈ Finset.Icc 1 K, |(Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (256 : ℝ) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have ⟨hl_nn, hl_ub⟩ := log_succ_sub_log_le hk1
          rw [abs_mul, abs_of_nonneg hl_nn]
          have hEpi_k : |Epi k| ≤ (k : ℝ) * 256 := by
            dsimp only [Epi]
            calc |∑ u ∈ box, ((((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD modProd u])).card : ℝ) -
                    (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient (modProd u) : ℝ))|
                ≤ ∑ u ∈ box, |(((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ 1 [MOD modProd u])).card : ℝ) -
                    (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ) / (Nat.totient (modProd u) : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ u ∈ box, (k : ℝ) / (Nat.totient (modProd u) : ℝ) :=
                  Finset.sum_le_sum (fun u hu => abs_pi_err_le (hmod_bounds u hu).1)
              _ = (k : ℝ) * ∑ u ∈ box, (1 : ℝ) / (Nat.totient (modProd u) : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
              _ ≤ (k : ℝ) * 256 := mul_le_mul_of_nonneg_left htot_box (Nat.cast_nonneg k)
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          calc (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * |Epi k|
              ≤ (1 / (k : ℝ)) * ((k : ℝ) * 256) :=
                mul_le_mul hl_ub hEpi_k (abs_nonneg _) (by positivity)
            _ = 256 := by field_simp
      _ = (K : ℝ) * 256 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : K + 1 - 1 = K := by omega
          rw [this]
      _ ≤ (δ * (2 * x)) * 256 := by
          have hK_le : (K : ℝ) ≤ δ * (Y : ℝ) := hK_eq ▸ Nat.floor_le (by positivity)
          have h1 : (K : ℝ) ≤ δ * (2 * x) := le_trans hK_le (mul_le_mul_of_nonneg_left hY_le_2x hδ_pos.le)
          linarith only [h1]
      _ = (512 * δ) * x := by ring
      _ ≤ (η / 16) * x := mul_le_mul_of_nonneg_right hδ_le_eta hx0.le
  have hmid_abel : |∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k| ≤
      5 * ε_s * x := by
    have htelesc : ∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
        Real.log (Y : ℝ) - Real.log ((K + 1 : ℕ) : ℝ) := by
      have hgen : ∀ m : ℕ, K ≤ m →
          ∑ k ∈ Finset.Ioc K m, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
            Real.log ((m + 1 : ℕ) : ℝ) - Real.log ((K + 1 : ℕ) : ℝ) := by
        intro m hm
        induction m with
        | zero =>
          have hK0 : K = 0 := by omega
          rw [hK0]; simp
        | succ m ih =>
          by_cases hKm : K ≤ m
          · have hsplit : Finset.Ioc K (m + 1) = insert (m + 1) (Finset.Ioc K m) := by
              ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ih hKm]
            ring
          · have hKeq : K = m + 1 := by omega
            rw [hKeq]; simp
      have := hgen (Y - 1) hK_le_Y1
      have hYeq : Y - 1 + 1 = Y := by omega
      rwa [hYeq] at this
    have hlog_diff_le : Real.log (Y : ℝ) - Real.log ((K + 1 : ℕ) : ℝ) ≤ Real.log (2 / δ) := by
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      rw [← Real.log_div hY_pos.ne' hK1_pos.ne']
      apply Real.log_le_log (div_pos hY_pos hK1_pos)
      have hK1_gt : δ * (Y : ℝ) < ((K + 1 : ℕ) : ℝ) := by
        rw [hK_eq]; push_cast; exact Nat.lt_floor_add_one (δ * (Y : ℝ))
      rw [div_le_div_iff₀ hK1_pos hδ_pos]
      nlinarith only [hK1_gt, hY_pos, hδ_pos]
    calc |∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k|
        ≤ ∑ k ∈ Finset.Ioc K (Y - 1), |(Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (5 * ε_s * x / Real.log x) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkI := Finset.mem_Ioc.mp hk
          have hk1 : 1 ≤ k := by omega
          have ⟨hl_nn, _⟩ := log_succ_sub_log_le hk1
          rw [abs_mul, abs_of_nonneg hl_nn]
          exact mul_le_mul_of_nonneg_left (hEpi_big k (Finset.mem_Ioc.mpr ⟨hkI.1, by omega⟩)) hl_nn
      _ = (∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) *
          (5 * ε_s * x / Real.log x) := (Finset.sum_mul _ _ _).symm
      _ = (Real.log (Y : ℝ) - Real.log ((K + 1 : ℕ) : ℝ)) * (5 * ε_s * x / Real.log x) := by rw [htelesc]
      _ ≤ Real.log (2 / δ) * (5 * ε_s * x / Real.log x) :=
          mul_le_mul_of_nonneg_right hlog_diff_le (by positivity)
      _ ≤ Real.log x * (5 * ε_s * x / Real.log x) :=
          mul_le_mul_of_nonneg_right hmid_log (by positivity)
      _ = 5 * ε_s * x := by
          have hne : Real.log x ≠ 0 := by linarith only [hlogx_ge2]
          field_simp
  have hbdry_abel : |Epi Y * Real.log (Y : ℝ)| ≤ 10 * ε_s * x := by
    have hY_mem : Y ∈ Finset.Ioc K Y := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
    have hlogY_le : Real.log (Y : ℝ) ≤ 2 * Real.log x :=
      le_trans (Real.log_le_log hY_pos hY_le_2x) hlog2x_le
    rw [abs_mul, abs_of_nonneg hlogY_nn]
    calc |Epi Y| * Real.log (Y : ℝ)
        ≤ (5 * ε_s * x / Real.log x) * (2 * Real.log x) :=
          mul_le_mul (hEpi_big Y hY_mem) hlogY_le hlogY_nn (by positivity)
      _ = 10 * ε_s * x := by
          have hne : Real.log x ≠ 0 := by linarith only [hlogx_ge2]
          field_simp; ring
  rw [htermB_eq, habel, hsplit_abel, Finset.sum_union hdisj_abel]
  have h15 : 15 * ε_s * x ≤ (7 / 16 : ℝ) * η * x := by
    rw [hε_s_eq]; nlinarith only [hη, hx0]
  calc |Epi Y * Real.log (Y : ℝ) -
          ((∑ k ∈ Finset.Icc 1 K, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k) +
           (∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k))|
      ≤ |Epi Y * Real.log (Y : ℝ)| +
        |(∑ k ∈ Finset.Icc 1 K, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k) +
         (∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k)| :=
        abs_sub _ _
    _ ≤ |Epi Y * Real.log (Y : ℝ)| +
        |∑ k ∈ Finset.Icc 1 K, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k| +
        |∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k| := by
        linarith only [abs_add_le
          (∑ k ∈ Finset.Icc 1 K, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k)
          (∑ k ∈ Finset.Ioc K (Y - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Epi k)]
    _ ≤ 10 * ε_s * x + (η / 16) * x + 5 * ε_s * x := by linarith only [hbdry_abel, hsmall_abel, hmid_abel]
    _ = 15 * ε_s * x + (η / 16) * x := by ring
    _ ≤ (η / 2) * x := by linarith only [h15]

private lemma main_pointwise
    (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (c_x a_r b_r a_s b_s a_t b_t a_m b_m x δ ε_pnt ε_s η : ℝ)
    (rough : Bool)
    (hcx1 : 1 ≤ c_x) (hcx2 : c_x ≤ 2)
    (har1 : 1 ≤ a_r) (harb : a_r < b_r) (hbr : b_r ≤ 9 / 8)
    (has1 : 1 ≤ a_s) (hasb : a_s < b_s) (hbs : b_s ≤ 9 / 8)
    (hat1 : 1 ≤ a_t) (hatb : a_t < b_t) (hbt : b_t ≤ 9 / 8)
    (ham1 : 1 ≤ a_m) (hamb : a_m < b_m) (hbm : b_m ≤ 9 / 8)
    (hη : 0 < η)
    (hδ_pos : 0 < δ) (hδ_le_quarter : δ ≤ 1 / 4) (hδ_le_eta : 512 * δ ≤ η / 16)
    (hε_pnt_eq : ε_pnt = η / 4096) (hε_s_eq : ε_s = η / 64)
    (hx_exp2 : Real.exp 2 ≤ x)
    (hxr : (16 : ℝ) ≤ x ^ (1249 / 40000 : ℝ))
    (hxs : (16 : ℝ) ≤ x ^ (1247 / 80000 : ℝ))
    (hxm : (16 : ℝ) ≤ x ^ (293 / 625 : ℝ))
    (hmod_gt : (2 * x) ^ (1 / 2 : ℝ) + 2 ≤ x ^ (332 / 625 : ℝ))
    (hmod_le : (9 / 8 : ℝ) ^ 4 * x ^ (332 / 625 : ℝ) ≤ 2 * x)
    (hzw1 : x ^ (1 / 7 + 1 / 1000 : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ))
    (hzw2 : x ^ (3 / 7 - 1 / 1000 : ℝ) + 2 ≤ Real.sqrt (x / 2))
    (hzw3 : Real.sqrt (2 * x) + 2 ≤ δ * (x - 1))
    (hpp_sm : Real.log (2 * x) * Real.sqrt (Real.sqrt (2 * x) * (2 * Real.log (2 * x))) *
      Real.sqrt ((2 * x) * (1 + Real.log (2 * x)) ^ 24) ≤ (η / 4) * x)
    (hcop_sm : 256 * (Real.sqrt (2 * x) + 2 * Real.log (2 * x)) ≤ ε_s * x / Real.log x)
    (hmid_log : Real.log (2 / δ) ≤ Real.log x)
    (hconst_sm : 256 ≤ (η / 8) * x)
    (hpnt : |(∑ p ∈ (Finset.Icc 1 ⌊c_x * x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) -
      (⌊c_x * x⌋₊ : ℝ)| ≤ ε_pnt * (⌊c_x * x⌋₊ : ℝ))
    (hh2 : let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
      let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
      let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
      let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
      let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
      let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
      let Y := ⌊c_x * x⌋₊
      let K := ⌊δ * (Y : ℝ)⌋₊
      let z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
      let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
      ∀ k ∈ Finset.Ioc K Y,
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
          (if ∀ q ∈ n.primeFactors, z < q then (1 : ℝ) else 0) *
            ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
             (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
               (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
          ε_s * x / Real.log x ∧
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
          (((Finset.Ioc z w).filter
            (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, z < q)).card : ℝ) *
            ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
             (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
               (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
          ε_s * x / Real.log x)
    (hh3 : let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
      let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
      let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
      let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
      let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
      let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
      let Y := ⌊c_x * x⌋₊
      let K := ⌊δ * (Y : ℝ)⌋₊
      let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
      ∀ k ∈ Finset.Ioc K Y,
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
          (((Finset.Ioc w (Nat.sqrt Y)).filter
            (fun p => p.Prime ∧ p ∣ n ∧ ∀ q ∈ (n / p).primeFactors, p ≤ q)).card : ℝ) *
            ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
             (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
               (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
          ε_s * x / Real.log x)
    (hh4 : let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
      let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
      let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
      let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
      let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
      let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
      let Y := ⌊c_x * x⌋₊
      let K := ⌊δ * (Y : ℝ)⌋₊
      let z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
      let w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
      ∀ k ∈ Finset.Ioc K Y,
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc (Nat.sqrt Y) k,
          ((((Finset.Ioc z w ×ˢ Finset.Ioc z w).filter
            (fun pair => pair.2.Prime ∧ pair.1.Prime ∧ pair.2 < pair.1 ∧
              pair.1 * pair.2 ∣ n ∧ ∀ q ∈ (n / (pair.1 * pair.2)).primeFactors, pair.2 ≤ q)).card : ℕ) : ℝ) *
            ((if n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
             (if Nat.Coprime n (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
               (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
          ε_s * x / Real.log x) :
    let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
    let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
    let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
    let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
    let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
    let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
    let Y := ⌊c_x * x⌋₊
    |∑ u ∈ box,
      ((∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          ArithmeticFunction.vonMangoldt n) -
        (c_x * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η * x := by
  intro Ir Is It Im0 Im box Y
  have hε_pnt_pos : 0 < ε_pnt := by rw [hε_pnt_eq]; positivity
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx_exp2
  have hx4 : 4 ≤ x := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h4 : (4 : ℝ) < Real.exp 2 := by
      rw [h2]
      have h22 : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 := mul_lt_mul'' h1 h1 (by norm_num) (by norm_num)
      linarith only [h22]
    linarith only [h4, hx_exp2]
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hx_exp2
    rwa [Real.log_exp] at this
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith only [Real.exp_one_gt_d9]
    rw [Real.log_mul (by norm_num) hx0.ne']; linarith only [hlog2, hlogx_ge2]
  have hY_le_2x : (Y : ℝ) ≤ 2 * x :=
    le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hcx2 hx0.le)
  have hY_ge_xsub : x - 1 ≤ (Y : ℝ) := by
    have h1 := Nat.lt_floor_add_one (c_x * x)
    have h2 : x ≤ c_x * x := by nlinarith only [hcx1, hx0]
    linarith only [h1, h2]
  have hY4 : 4 ≤ Y := Nat.le_floor (by push_cast; nlinarith only [hcx1, hx4])
  obtain ⟨hIr_pos, hIs_pos, hIt_pos, hIm_pos, htot_box, hmod_bounds⟩ :=
    box_mod_and_totient_bounds c_x a_r b_r a_s b_s a_t b_t a_m b_m x rough
      hcx1 hcx2 har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm hx4 hxr hxs hxm hmod_gt hmod_le
  let θY : ℝ := ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ)
  let termA : ℝ := ∑ u ∈ box,
    ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] ∧ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n
  let termB : ℝ := ∑ u ∈ box,
    ((∑ p ∈ (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
        Real.log (p : ℝ)) -
      θY / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))
  let termC : ℝ := ∑ u ∈ box, (θY - c_x * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)
  have hdecomp : ∑ u ∈ box,
      ((∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          ArithmeticFunction.vonMangoldt n) -
        (c_x * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)) =
      termA + termB + termC := by
    dsimp only [termA, termB, termC]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hsplit_u : ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
        ArithmeticFunction.vonMangoldt n =
        (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] ∧ ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n) +
        (∑ p ∈ (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          Real.log (p : ℝ)) := by
      have hp_eq : ∑ p ∈ (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          Real.log (p : ℝ) =
          ∑ p ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] ∧ n.Prime),
            ArithmeticFunction.vonMangoldt p := by
        have hfeq : (Finset.Icc 1 Y).filter (fun n => n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]) =
            (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] ∧ n.Prime) := by
          ext n; simp only [Finset.mem_filter]; tauto
        rw [hfeq]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.2).symm
      rw [hp_eq, ← Finset.sum_union]
      · congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_union]
        tauto
      · rw [Finset.disjoint_left]
        intro n h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [hsplit_u]
    ring
  rw [hdecomp]
  have hA_le : |termA| ≤ (η / 4) * x := by
    have ⟨hAnn, hAub⟩ := primePow_box_sum_le tau htau0 htaus Ir Is It Im hIr_pos hIs_pos hIt_pos hIm_pos Y hY4
    rw [abs_of_nonneg hAnn]
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hlog_le : Real.log (Y : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hY_pos hY_le_2x
    have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
    have hlog2x_nn : 0 ≤ Real.log (2 * x) := le_trans hlogY_nn hlog_le
    have hmon : Real.log (Y : ℝ) * Real.sqrt (Real.sqrt (Y : ℝ) * (2 * Real.log (Y : ℝ))) *
        Real.sqrt ((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 24) ≤
        Real.log (2 * x) * Real.sqrt (Real.sqrt (2 * x) * (2 * Real.log (2 * x))) *
        Real.sqrt ((2 * x) * (1 + Real.log (2 * x)) ^ 24) := by gcongr
    exact le_trans hAub (le_trans hmon hpp_sm)
  have hC_le : |termC| ≤ (η / 4) * x := by
    have hC_eq : termC = (θY - c_x * x) * ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) := by
      dsimp only [termC]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      ring
    have hsum_nn : 0 ≤ ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    rw [hC_eq, abs_mul, abs_of_nonneg hsum_nn]
    have hdiff_le : |θY - c_x * x| ≤ ε_pnt * (2 * x) + 1 := by
      have hfl : |(Y : ℝ) - c_x * x| ≤ 1 := by
        have h1 : (Y : ℝ) ≤ c_x * x := Nat.floor_le (by positivity)
        have h2 : c_x * x < (Y : ℝ) + 1 := Nat.lt_floor_add_one (c_x * x)
        rw [abs_le]; constructor <;> linarith only [h1, h2]
      have hpnt' : |θY - (Y : ℝ)| ≤ ε_pnt * (2 * x) :=
        le_trans hpnt (mul_le_mul_of_nonneg_left hY_le_2x hε_pnt_pos.le)
      calc |θY - c_x * x|
          = |(θY - (Y : ℝ)) + ((Y : ℝ) - c_x * x)| := by ring_nf
        _ ≤ |θY - (Y : ℝ)| + |(Y : ℝ) - c_x * x| := abs_add_le _ _
        _ ≤ ε_pnt * (2 * x) + 1 := add_le_add hpnt' hfl
    calc |θY - c_x * x| * ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)
        ≤ (ε_pnt * (2 * x) + 1) * 256 :=
          mul_le_mul hdiff_le htot_box hsum_nn (by positivity)
      _ = 512 * ε_pnt * x + 256 := by ring
      _ ≤ (η / 8) * x + (η / 8) * x := by
          have h1' : 512 * ε_pnt * x = (η / 8) * x := by rw [hε_pnt_eq]; ring
          linarith only [h1', hconst_sm]
      _ = (η / 4) * x := by ring
  have hB_le : |termB| ≤ (η / 2) * x :=
    termB_abel_bound box Y ⌊δ * (Y : ℝ)⌋₊ ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊ ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
      x δ ε_s η hx0 hη hδ_pos hδ_le_quarter hδ_le_eta hε_s_eq hlogx_ge2 hlog2x_le
      hY4 hY_le_2x hY_ge_xsub rfl rfl rfl hzw1 hzw2 hzw3 hcop_sm hmid_log htot_box hmod_bounds
      hh2 hh3 hh4
  calc |termA + termB + termC|
      ≤ |termA + termB| + |termC| := abs_add_le _ _
    _ ≤ |termA| + |termB| + |termC| := by linarith only [abs_add_le termA termB]
    _ ≤ (η / 4) * x + (η / 2) * x + (η / 4) * x := by linarith only [hA_le, hB_le, hC_le]
    _ = η * x := by ring

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 c_x a_r b_r a_s b_s a_t b_t a_m b_m
    hcx1 hcx2 har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough η hη
  let tau : ℕ → ℕ → ℕ :=
    Nat.rec (fun n => if n = 0 then 0 else 1) (fun _ prev n => ∑ d ∈ n.divisors, prev d)
  have htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1 := fun _ => rfl
  have htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := fun _ _ => rfl
  set δ : ℝ := min (1 / 4 : ℝ) (η / 8192)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt hδ_le_quarter (by norm_num)
  have hδ_le_eta : 512 * δ ≤ η / 16 := by
    have : δ ≤ η / 8192 := min_le_right _ _
    linarith
  set ε_pnt : ℝ := η / 4096
  have hε_pnt_pos : 0 < ε_pnt := by positivity
  set ε_s : ℝ := η / 64
  have hε_s_pos : 0 < ε_s := by positivity
  have hY_atTop : Tendsto (fun x : ℝ => ⌊c_x * x⌋₊) atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with x hx
    exact Nat.le_floor (by nlinarith only [hcx1, hx, Nat.cast_nonneg (α := ℝ) N])
  have ev_pnt := hY_atTop.eventually (h1 ε_pnt hε_pnt_pos)
  have ev_h2 := h2 c_x a_r b_r a_s b_s a_t b_t a_m b_m
    hcx1 hcx2 har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough δ ε_s hδ_pos hδ_lt1 hε_s_pos
  have ev_h3 := h3 c_x a_r b_r a_s b_s a_t b_t a_m b_m
    hcx1 hcx2 har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough δ ε_s hδ_pos hδ_lt1 hε_s_pos
  have ev_h4 := h4 c_x a_r b_r a_s b_s a_t b_t a_m b_m
    hcx1 hcx2 har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough δ ε_s hδ_pos hδ_lt1 hε_s_pos
  have ev_r_big : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ x ^ (1249 / 40000 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1249 / 40000)).eventually_ge_atTop 16
  have ev_s_big : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ x ^ (1247 / 80000 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1247 / 80000)).eventually_ge_atTop 16
  have ev_m_big : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ x ^ (293 / 625 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 293 / 625)).eventually_ge_atTop 16
  have ev_mid_log : ∀ᶠ x : ℝ in atTop, Real.log (2 / δ) ≤ Real.log x := by
    filter_upwards [eventually_ge_atTop (2 / δ)] with x hx
    exact Real.log_le_log (by positivity) hx
  have ev_const_small : ∀ᶠ x : ℝ in atTop, 256 ≤ (η / 8) * x := by
    filter_upwards [eventually_ge_atTop (2048 / η)] with x hx
    have := mul_le_mul_of_nonneg_left hx hη.le
    have : η * (2048 / η) = 2048 := by field_simp
    linarith
  filter_upwards [ev_pnt, ev_h2, ev_h3, ev_h4, ev_r_big, ev_s_big, ev_m_big,
    ev_mod_gt_sqrt_aux, ev_mod_le_2x_aux, ev_zw_ord_aux hδ_pos hδ_lt1,
    ev_pp_small_aux hη, ev_cop_small_aux hε_s_pos,
    ev_mid_log, ev_const_small, eventually_ge_atTop (Real.exp 2)] with
    x hpnt hh2 hh3 hh4 hxr hxs hxm hmod_gt hmod_le hzw hpp_sm hcop_sm hmid_log hconst_sm hx_exp2
  exact main_pointwise tau htau0 htaus c_x a_r b_r a_s b_s a_t b_t a_m b_m x δ ε_pnt ε_s η rough
    hcx1 hcx2 har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm hη hδ_pos hδ_le_quarter hδ_le_eta rfl rfl
    hx_exp2 hxr hxs hxm hmod_gt hmod_le hzw.1 hzw.2.1 hzw.2.2 hpp_sm hcop_sm hmid_log hconst_sm
    hpnt hh2 hh3 hh4

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1
