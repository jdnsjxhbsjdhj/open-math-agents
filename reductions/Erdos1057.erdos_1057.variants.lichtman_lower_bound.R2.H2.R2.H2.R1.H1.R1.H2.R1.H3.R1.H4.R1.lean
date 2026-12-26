import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.H4`
(Quadrilinear Type II bilinear estimate at level `332 / 625` with optional `x ^ 0.2844`-roughness
filter on `Im`).

We reduce `H4` to three clean inputs following Sections 6, 8, and 9 of Lichtman (arXiv:2211.09641):
1. `H1`: Rankin `z₀`-smooth-part density bound (Lichtman Lemma 6.5 / Maynard I Lemma 13.10) showing
   that integers in `[1, B]` with `z₀`-smooth part at least `y₁` have density `<= (log x)^(-K)`,
   where `z₀ = floor(x^(1 / (log log x)^3))` and `y₁ = floor(x^(1 / (4 * log log x)))`.
2. `H2`: Balanced Lichtman-Zhang quadrilinear Type II bilinear estimate (Lichtman Proposition 8.3)
   on `z₀`-smooth-part-bounded moduli (`sm(f; z₀) < y₁` for each factor `r, s, t, m`), with
   `1`-bounded `α, β`, `x / (log x)^(A + 20) < M' * N' <= 2 * x`, and
   `x^(293 / 625 + 1 / 100000) <= N <= x^(1 / 2)`.
3. `H3`: Unbalanced quadrilinear Type II bilinear estimate on `z₀`-smooth-part-bounded moduli, with
   `1`-bounded `α, β`, `x / (log x)^(A + 20) < M' * N' <= 2 * x`, and either
   `N < x^(293 / 625 + 1 / 100000)` or `x^(1 / 2) < N`.

Inside `main`, we completely formalize:
1. Normalization of `|α a| <= C` to `1`-bounded weights `|α' a| <= 1`.
2. Complete elimination of small-product pairs `M' * N' <= x / (log x)^(A + 22)` via divisor-moment
   Cauchy-Schwarz (`tau_1`, `tau_4`) and the Euler totient box bound `sum_{u in box} 1/phi(q(u)) <= 256`.
3. Complete elimination of `z₀`-smooth-heavy moduli (`u in box \ box_good`) via `H1` combined with
   an elementary divisor-moment Cauchy-Schwarz modulus-subset bound (`modulus_small_set_bound`)
   using `n / phi(n) <= d(n)` and `tau_4` / `tau_1` second and fourth moments.
4. Case split between the balanced (`H2`) and unbalanced (`H3`) bilinear regimes.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1

/-- Rankin `z₀`-smooth-part density bound (Lichtman Lemma 6.5 / Maynard I Lemma 13.10):
integers in `[1, B]` whose `z₀`-smooth part is at least `y₁` have density `<= (log x)^(-K)`. -/
def H1 : Prop :=
  ∀ K : ℕ, 1 ≤ K →
    ∀ᶠ x : ℝ in atTop,
      let z₀ := ⌊x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3)⌋₊
      let y₁ := ⌊x ^ ((1 : ℝ) / (4 * Real.log (Real.log x)))⌋₊
      ∀ B : ℕ, x ^ ((1 : ℝ) / 100) ≤ (B : ℝ) → (B : ℝ) ≤ 2 * x →
        (((Finset.Icc 1 B).filter
          (fun n => y₁ ≤ ∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p)).card : ℝ) ≤
          (B : ℝ) / Real.log x ^ K

/-- Balanced Lichtman-Zhang quadrilinear Type II bilinear estimate (Lichtman Proposition 8.3)
on `z₀`-smooth-part-bounded moduli, `1`-bounded `α, β`, `x / (log x)^(A + 20) < M' * N' <= 2 * x`,
and `x^(293 / 625 + 1 / 100000) <= N <= x^(1 / 2)`. -/
def H2 : Prop :=
  ∀ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool) (A : ℕ), ∃ B A' : ℕ, ∀ᶠ x : ℝ in atTop,
      let z₀ := ⌊x ^ ((1 : ℝ) / log (log x) ^ 3)⌋₊
      let y₁ := ⌊x ^ ((1 : ℝ) / (4 * log (log x)))⌋₊
      let g (n : ℕ) := (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁
      let I (a b α : ℝ) := (Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊).filter g
      let Im0 := I m₁ m₂ (293 / 625)
      let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
      let box := I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))
      let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
      let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
        (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
        (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
      ∀ (M M' N N' : ℕ) (α β : ℕ → ℝ),
        x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
        N ≤ N' → N' ≤ 2 * N → x / log x ^ (A + 20) < ((M' * N' : ℕ) : ℝ) → ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
        (∀ a ∈ Ioc M M', |α a| ≤ 1) → (∀ b ∈ Ioc N N', |β b| ≤ 1) →
        (∀ d r k : ℕ, 1 ≤ d → (d : ℝ) ≤ log x ^ B → Nat.Coprime r d → 1 ≤ k → (k : ℝ) ≤ 2 * x →
          |(∑ b ∈ (Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
            ((1 : ℝ) / (Nat.totient d : ℝ)) *
              (∑ b ∈ (Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
            (k.divisors.card : ℝ) * (N' : ℝ) / log x ^ A') →
        |∑ u ∈ box, ∑ a ∈ Ioc M M', α a * ∑ b ∈ Ioc N N', β b * Δ (a * b) u| ≤ x / log x ^ A

/-- Unbalanced quadrilinear Type II bilinear estimate on `z₀`-smooth-part-bounded moduli, with
`1`-bounded `α, β`, `x / (log x)^(A + 20) < M' * N' <= 2 * x`, and either
`N < x^(293 / 625 + 1 / 100000)` or `x^(1 / 2) < N`. -/
def H3 : Prop :=
  ∀ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool) (A : ℕ), ∃ B A' : ℕ, ∀ᶠ x : ℝ in atTop,
      let z₀ := ⌊x ^ ((1 : ℝ) / log (log x) ^ 3)⌋₊
      let y₁ := ⌊x ^ ((1 : ℝ) / (4 * log (log x)))⌋₊
      let g (n : ℕ) := (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁
      let I (a b α : ℝ) := (Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊).filter g
      let Im0 := I m₁ m₂ (293 / 625)
      let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
      let box := I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))
      let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
      let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
        (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
        (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
      ∀ (M M' N N' : ℕ) (α β : ℕ → ℝ),
        x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (N : ℝ) → N ≤ N' → N' ≤ 2 * N →
        ((N : ℝ) < x ^ (293 / 625 + 1 / 100000 : ℝ) ∨ x ^ ((1 : ℝ) / 2) < (N : ℝ)) →
        x / log x ^ (A + 20) < ((M' * N' : ℕ) : ℝ) → ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
        (∀ a ∈ Ioc M M', |α a| ≤ 1) → (∀ b ∈ Ioc N N', |β b| ≤ 1) →
        (∀ d r k : ℕ, 1 ≤ d → (d : ℝ) ≤ log x ^ B → Nat.Coprime r d → 1 ≤ k → (k : ℝ) ≤ 2 * x →
          |(∑ b ∈ (Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
            ((1 : ℝ) / (Nat.totient d : ℝ)) *
              (∑ b ∈ (Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
            (k.divisors.card : ℝ) * (N' : ℝ) / log x ^ A') →
        |∑ u ∈ box, ∑ a ∈ Ioc M M', α a * ∑ b ∈ Ioc N N', β b * Δ (a * b) u| ≤ x / log x ^ A

section Helpers

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma sum_prod_mul_four (A B C D : Finset ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ A ×ˢ (B ×ˢ (C ×ˢ D)), f u.1 * f u.2.1 * f u.2.2.1 * f u.2.2.2 =
      (∑ a ∈ A, f a) * (∑ b ∈ B, f b) * (∑ c ∈ C, f c) * (∑ d ∈ D, f d) := by
  rw [Finset.sum_product]
  have h1 : ∀ a : ℕ, ∑ x ∈ B ×ˢ (C ×ˢ D), f a * f x.1 * f x.2.1 * f x.2.2 =
      f a * ((∑ b ∈ B, f b) * (∑ c ∈ C, f c) * (∑ d ∈ D, f d)) := by
    intro a
    rw [Finset.sum_product]
    have h2 : ∀ b : ℕ, ∑ y ∈ C ×ˢ D, f a * f b * f y.1 * f y.2 =
        f a * f b * ((∑ c ∈ C, f c) * (∑ d ∈ D, f d)) := by
      intro b
      rw [Finset.sum_product]
      have h3 : ∀ c : ℕ, ∑ d ∈ D, f a * f b * f c * f d =
          (f a * f b * f c) * (∑ d ∈ D, f d) := fun c => (Finset.mul_sum D _ _).symm
      rw [Finset.sum_congr rfl (fun c _ => h3 c), ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl (fun b _ => h2 b)]
    have h4 : ∑ b ∈ B, f a * f b * ((∑ c ∈ C, f c) * (∑ d ∈ D, f d)) =
        (f a * ((∑ c ∈ C, f c) * (∑ d ∈ D, f d))) * ∑ b ∈ B, f b := by
      rw [Finset.mul_sum B]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    rw [h4]; ring
  rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.sum_mul]
  ring

/- Section 1: Iterated divisor function moments and factorization fibers -/

private lemma tau_zero_right (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (k : ℕ) : tau k 0 = 0 := by
  cases k with
  | zero => simp [htau0]
  | succ k => simp [htaus]

private lemma tau_one_eq_card_divisors (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (n : ℕ) : tau 1 n = n.divisors.card := by
  by_cases hn : n = 0
  · subst hn; simp [htaus]
  · rw [htaus 0 n, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn))
    simp [htau0, hd0]

private lemma tau_mul_le (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (k a b : ℕ) : tau k (a * b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    rw [htau0, htau0, htau0]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [ha, hb]
  | succ k ih =>
    rw [htaus, htaus, htaus]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨hdab, hab0⟩ := hd
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdab
      exact Finset.mem_image.mpr ⟨(d₁, d₂),
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, ha0⟩, Nat.mem_divisors.mpr ⟨hd₂, hb0⟩⟩, rfl⟩
    calc ∑ d ∈ (a * b).divisors, tau k d
        ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2), tau k d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k (p.1 * p.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k p.1 * tau k p.2 :=
          Finset.sum_le_sum (fun p _ => ih p.1 p.2)
      _ = (∑ x ∈ a.divisors, tau k x) * (∑ y ∈ b.divisors, tau k y) := by
          rw [Finset.sum_product, Finset.sum_mul]
          congr 1; ext x; rw [Finset.mul_sum]

private lemma tau_conv (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (A B n : ℕ) :
    ∑ d ∈ n.divisors, tau A d * tau B (n / d) = tau (A + B + 1) n := by
  induction B generalizing n with
  | zero =>
    rw [Nat.add_zero, htaus]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
       Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
    simp [htau0, hnd0]
  | succ B ih =>
    have hstep : A + (B + 1) + 1 = (A + B + 1) + 1 := by omega
    rw [hstep, htaus]
    have h1 : ∑ m ∈ n.divisors, tau (A + B + 1) m =
        ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau A d * tau B (m / d) :=
      Finset.sum_congr rfl (fun m _ => (ih m).symm)
    rw [h1]
    have h2 : ∑ d ∈ n.divisors, tau A d * tau (B + 1) (n / d) =
        ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors, tau A d * tau B ((n / d) / e) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [htaus, Finset.mul_sum]
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
      refine Finset.sum_bij (fun e _ => (n / d) / e) ?_ ?_ ?_ ?_
      · intro e he
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hnd0⟩
      · intro e₁ he₁ e₂ he₂ heq
        calc e₁ = (n / d) / ((n / d) / e₁) := (Nat.div_div_self (Nat.mem_divisors.mp he₁).1 hnd0).symm
          _ = (n / d) / ((n / d) / e₂) := by rw [heq]
          _ = e₂ := Nat.div_div_self (Nat.mem_divisors.mp he₂).1 hnd0
      · intro e he
        have hed : e ∣ n / d := (Nat.mem_divisors.mp he).1
        exact ⟨(n / d) / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hed, hnd0⟩, Nat.div_div_self hed hnd0⟩
      · intro e he
        rw [Nat.div_div_self (Nat.mem_divisors.mp he).1 hnd0]
    rw [h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨n / p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, e⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hdn, hn0⟩, ⟨hend, hnd0⟩⟩ := hp
      have hde_dvd : d * e ∣ n := by
        obtain ⟨k, hk⟩ := hend
        refine ⟨k, ?_⟩
        calc n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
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
      subst h2; rfl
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
        rw [hnm, hnd]; exact dvd_mul_left j k
      · simp only [Sigma.mk.inj_iff]
        exact ⟨Nat.div_div_self hmn hn0, HEq.rfl⟩
    · intro ⟨d, e⟩ _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d e]

private lemma tau_mul_tau_le (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (a b n : ℕ) :
    tau a n * tau b n ≤ tau (a * (b + 1) + b) n := by
  induction a generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [tau_zero_right tau htau0 htaus, hn]
    · simp [htau0, hn]
  | succ a ih =>
    rw [htaus, Finset.sum_mul]
    have hstep : (a + 1) * (b + 1) + b = (a * (b + 1) + b) + b + 1 := by ring
    rw [hstep, ← tau_conv tau htau0 htaus]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    calc tau a d * tau b n
        = tau a d * tau b (d * (n / d)) := by rw [hmul]
      _ ≤ tau a d * (tau b d * tau b (n / d)) := Nat.mul_le_mul_left _ (tau_mul_le tau htau0 htaus b d (n / d))
      _ = (tau a d * tau b d) * tau b (n / d) := (Nat.mul_assoc _ _ _).symm
      _ ≤ tau (a * (b + 1) + b) d * tau b (n / d) := Nat.mul_le_mul_right _ (ih d)

private lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      have heq : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [inv_div]
        have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [this]; field_simp; ring
      linarith
    linarith

private lemma sum_tau_le (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (tau k n : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k := by
  induction k generalizing N with
  | zero =>
    have hsum : (∑ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ)) = (N : ℝ) := by
      have : ∀ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ) = 1 := by
        intro n hn
        have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
        simp [htau0, hn0]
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
        simp only [htaus]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
          obtain ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩ := hp
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
          have hqN : n / d ≤ N := le_trans (Nat.div_le_self n d) hnN
          have hdq : d ≤ N / (n / d) := by
            rw [Nat.le_div_iff_mul_le hq_pos, Nat.mul_div_cancel' hdn]; exact hnN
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
          subst hn_eq; rfl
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
        · intro _ _; rfl
      exact_mod_cast hnat
    rw [hswap]
    have hinner : ∀ q ∈ Finset.Icc 1 N,
        (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ)) ≤
          ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqN : q ≤ N := (Finset.mem_Icc.mp hq).2
      have hnq1 : 1 ≤ N / q := Nat.div_pos hqN (by omega)
      have hih := ih (N / q) hnq1
      have hdiv_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
      have hnq_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N q
      have hnq_pos : (0 : ℝ) < ((N / q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / q)
      have hlog_le : 1 + Real.log ((N / q : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
        linarith [Real.log_le_log hnq_pos hnq_le]
      have hlog_nn' : 0 ≤ 1 + Real.log ((N / q : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((N / q : ℕ) : ℝ) := by exact_mod_cast hnq1
        linarith [Real.log_nonneg this]
      calc ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ)
          ≤ ((N / q : ℕ) : ℝ) * (1 + Real.log ((N / q : ℕ) : ℝ)) ^ k := hih
        _ ≤ ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k :=
            mul_le_mul hdiv_le (pow_le_pow_left₀ hlog_nn' hlog_le k) (pow_nonneg hlog_nn' k) (by positivity)
    calc ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ)
        ≤ ∑ q ∈ Finset.Icc 1 N, ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := Finset.sum_le_sum hinner
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => by ring)
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le N hN) (by positivity)
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k + 1) := by ring

private lemma card_mul_pair_le_tau1 (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (A B : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) :
    ((A ×ˢ B).filter (fun p => p.1 * p.2 = n)).card ≤ tau 1 n := by
  rw [tau_one_eq_card_divisors tau htau0 htaus]
  refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have h1pos : 0 < p₁.1 := by
      by_contra h0
      have : p₁.1 = 0 := by omega
      rw [this, zero_mul] at hp₁; omega
    have h2eq : p₁.2 = p₂.2 := by
      have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [hp₁.2, ← hp₂.2, heq]
      exact Nat.eq_of_mul_eq_mul_left h1pos hmul
    exact Prod.ext heq h2eq

private lemma card_quad_dvd_le_tau4 (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (A B C D : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) :
    ((A ×ˢ (B ×ˢ (C ×ˢ D))).filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∣ n)).card ≤ tau 4 n := by
  have h1 : ∀ m : ℕ, 1 ≤ m →
      ((C ×ˢ D).filter (fun p => p.1 * p.2 ∣ m)).card ≤ tau 2 m := by
    intro m hm
    have hsub : (C ×ˢ D).filter (fun p => p.1 * p.2 ∣ m) ⊆
        m.divisors.biUnion (fun d => (C ×ˢ D).filter (fun p => p.1 * p.2 = d)) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      exact Finset.mem_biUnion.mpr ⟨p.1 * p.2, Nat.mem_divisors.mpr ⟨hp.2, by omega⟩,
        Finset.mem_filter.mpr ⟨hp.1, rfl⟩⟩
    calc ((C ×ˢ D).filter (fun p => p.1 * p.2 ∣ m)).card
        ≤ (m.divisors.biUnion (fun d => (C ×ˢ D).filter (fun p => p.1 * p.2 = d))).card := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ m.divisors, ((C ×ˢ D).filter (fun p => p.1 * p.2 = d)).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ m.divisors, tau 1 d := Finset.sum_le_sum (fun d hd =>
          card_mul_pair_le_tau1 tau htau0 htaus C D d (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)))
      _ = tau 2 m := (htaus 1 m).symm
  have h2 : ∀ m : ℕ, 1 ≤ m →
      ((B ×ˢ (C ×ˢ D)).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ m)).card ≤ tau 3 m := by
    intro m hm
    have hsub : (B ×ˢ (C ×ˢ D)).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ m) ⊆
        m.divisors.biUnion (fun b => ((C ×ˢ D).filter (fun q => q.1 * q.2 ∣ m / b)).image (fun q => (b, q))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      have hb_dvd : p.1 ∣ m := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right p.1 p.2.1) p.2.2) hp.2
      have hb_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
      have hq_dvd : p.2.1 * p.2.2 ∣ m / p.1 := by
        obtain ⟨k, hk⟩ := hp.2
        refine ⟨k, ?_⟩
        rw [hk, show p.1 * p.2.1 * p.2.2 * k = p.1 * (p.2.1 * p.2.2 * k) by ring, Nat.mul_div_cancel_left _ hb_pos]
      exact Finset.mem_biUnion.mpr ⟨p.1, Nat.mem_divisors.mpr ⟨hb_dvd, by omega⟩,
        Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp.1.2, hq_dvd⟩, rfl⟩⟩
    calc ((B ×ˢ (C ×ˢ D)).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ m)).card
        ≤ (m.divisors.biUnion (fun b =>
            ((C ×ˢ D).filter (fun q => q.1 * q.2 ∣ m / b)).image (fun q => (b, q)))).card := Finset.card_le_card hsub
      _ ≤ ∑ b ∈ m.divisors, (((C ×ˢ D).filter (fun q => q.1 * q.2 ∣ m / b)).image (fun q => (b, q))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b ∈ m.divisors, ((C ×ˢ D).filter (fun q => q.1 * q.2 ∣ m / b)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ b ∈ m.divisors, tau 2 (m / b) := Finset.sum_le_sum (fun b hb => by
          have hbd := (Nat.mem_divisors.mp hb).1
          have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbd (by omega)
          exact h1 (m / b) (Nat.div_pos (Nat.le_of_dvd (by omega) hbd) hbpos))
      _ = ∑ d ∈ m.divisors, tau 2 d := by
          refine Finset.sum_bij (fun b _ => m / b) ?_ ?_ ?_ ?_
          · intro b hb; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1, by omega⟩
          · intro b₁ hb₁ b₂ hb₂ heq
            calc b₁ = m / (m / b₁) := (Nat.div_div_self (Nat.mem_divisors.mp hb₁).1 (by omega)).symm
              _ = m / (m / b₂) := by rw [heq]
              _ = b₂ := Nat.div_div_self (Nat.mem_divisors.mp hb₂).1 (by omega)
          · intro d hd
            exact ⟨m / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩,
              Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)⟩
          · intro _ _; rfl
      _ = tau 3 m := (htaus 2 m).symm
  have hsub : (A ×ˢ (B ×ˢ (C ×ˢ D))).filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∣ n) ⊆
      n.divisors.biUnion (fun a =>
        ((B ×ˢ (C ×ˢ D)).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ n / a)).image (fun p => (a, p))) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_product] at hu
    have ha_dvd : u.1 ∣ n :=
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right u.1 u.2.1) u.2.2.1) u.2.2.2) hu.2
    have ha_pos : 0 < u.1 := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have hp_dvd : u.2.1 * u.2.2.1 * u.2.2.2 ∣ n / u.1 := by
      obtain ⟨k, hk⟩ := hu.2
      refine ⟨k, ?_⟩
      rw [hk, show u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * k = u.1 * (u.2.1 * u.2.2.1 * u.2.2.2 * k) by ring,
        Nat.mul_div_cancel_left _ ha_pos]
    exact Finset.mem_biUnion.mpr ⟨u.1, Nat.mem_divisors.mpr ⟨ha_dvd, by omega⟩,
      Finset.mem_image.mpr ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu.1.2.1, Finset.mem_product.mpr hu.1.2.2⟩, hp_dvd⟩, rfl⟩⟩
  calc ((A ×ˢ (B ×ˢ (C ×ˢ D))).filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∣ n)).card
      ≤ (n.divisors.biUnion (fun a =>
          ((B ×ˢ (C ×ˢ D)).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ n / a)).image (fun p => (a, p)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a ∈ n.divisors, (((B ×ˢ (C ×ˢ D)).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ n / a)).image (fun p => (a, p))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ a ∈ n.divisors, ((B ×ˢ (C ×ˢ D)).filter (fun p => p.1 * p.2.1 * p.2.2 ∣ n / a)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ ≤ ∑ a ∈ n.divisors, tau 3 (n / a) := Finset.sum_le_sum (fun a ha => by
        have had := (Nat.mem_divisors.mp ha).1
        have hapos : 0 < a := Nat.pos_of_dvd_of_pos had (by omega)
        exact h2 (n / a) (Nat.div_pos (Nat.le_of_dvd (by omega) had) hapos))
    _ = ∑ d ∈ n.divisors, tau 3 d := by
        refine Finset.sum_bij (fun a _ => n / a) ?_ ?_ ?_ ?_
        · intro a ha; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp ha).1, by omega⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          calc a₁ = n / (n / a₁) := (Nat.div_div_self (Nat.mem_divisors.mp ha₁).1 (by omega)).symm
            _ = n / (n / a₂) := by rw [heq]
            _ = a₂ := Nat.div_div_self (Nat.mem_divisors.mp ha₂).1 (by omega)
        · intro d hd
          exact ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩,
            Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)⟩
        · intro _ _; rfl
    _ = tau 4 n := (htaus 3 n).symm

private lemma card_quad_mul_k_le_tau4 (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (A B C D K : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (((A ×ˢ (B ×ˢ (C ×ˢ D))) ×ˢ K).filter
      (fun p => p.2 * (p.1.1 * p.1.2.1 * p.1.2.2.1 * p.1.2.2.2) = n)).card ≤ tau 4 n := by
  refine le_trans ?_ (card_quad_dvd_le_tau4 tau htau0 htaus A B C D n hn)
  refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨hp.1.1, ⟨p.2, by rw [mul_comm, hp.2]⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hq_pos : 0 < p₁.1.1 * p₁.1.2.1 * p₁.1.2.2.1 * p₁.1.2.2.2 := by
      by_contra h0
      have : p₁.1.1 * p₁.1.2.1 * p₁.1.2.2.1 * p₁.1.2.2.2 = 0 := by omega
      rw [this, mul_zero] at hp₁; omega
    have hk_eq : p₁.2 = p₂.2 := by
      have hmul : p₁.2 * (p₁.1.1 * p₁.1.2.1 * p₁.1.2.2.1 * p₁.1.2.2.2) =
          p₂.2 * (p₁.1.1 * p₁.1.2.1 * p₁.1.2.2.1 * p₁.1.2.2.2) := by
        rw [hp₁.2, ← hp₂.2, heq]
      exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
    exact Prod.ext heq hk_eq

/- Section 2: Elementary Euler totient bounds -/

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

private lemma nat_div_totient_le_divisors_card {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) ≤ (n.divisors.card : ℝ) := by
  have hprod : ((Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hnat : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors n
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hpm1_pos : ∀ p ∈ n.primeFactors, (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' (Finset.prod_pos hpm1_pos).ne']
    linarith
  have hle2 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ n.primeFactors.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => by positivity [hpm1_pos p hp]) (fun p hp => ?_)
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_le_iff₀ (hpm1_pos p hp)]
    have hcast : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
      have : p ≤ 2 * (p - 1) := by omega
      exact_mod_cast this
    exact hcast
  have h2pow_le : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    have hcard_ps : (n.primeFactors.powerset).card = 2 ^ n.primeFactors.card := Finset.card_powerset _
    rw [← hcard_ps]
    refine Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p) ?_ ?_
    · intro T hT
      have hTn : T ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
      exact Nat.mem_divisors.mpr ⟨Finset.prod_primes_dvd n
        (fun p hp => (Nat.prime_of_mem_primeFactors (hTn hp)).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hTn hp)), by omega⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have h1 : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁)
      have h2 : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂)
      ext p
      constructor
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors (h1 hp)
        have hdvd : p ∣ ∏ q ∈ T₂, q := heq ▸ Finset.dvd_prod_of_mem (fun q => q) hp
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpr.prime (fun q => q)).mp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (h2 hq))).mp hpq]
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors (h2 hp)
        have hdvd : p ∣ ∏ q ∈ T₁, q := heq.symm ▸ Finset.dvd_prod_of_mem (fun q => q) hp
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpr.prime (fun q => q)).mp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (h1 hq))).mp hpq]
  have h2pow_r : (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := by exact_mod_cast h2pow_le
  rw [hratio]
  exact le_trans hle2 h2pow_r

private lemma sum_div_totient_sq_le (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (B : ℕ) (hB : 1 ≤ B) :
    ∑ n ∈ Finset.Icc 1 B, ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2 ≤
      (B : ℝ) * (1 + Real.log (B : ℝ)) ^ 3 := by
  calc ∑ n ∈ Finset.Icc 1 B, ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 B, ((n.divisors.card : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnn : 0 ≤ (n : ℝ) / (Nat.totient n : ℝ) := by positivity
          exact pow_le_pow_left₀ hnn (nat_div_totient_le_divisors_card hn1) 2
    _ ≤ ∑ n ∈ Finset.Icc 1 B, (tau 3 n : ℝ) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          have h1 : (n.divisors.card) ^ 2 ≤ tau 3 n := by
            rw [sq, ← tau_one_eq_card_divisors tau htau0 htaus]
            exact tau_mul_tau_le tau htau0 htaus 1 1 n
          exact_mod_cast h1
    _ ≤ (B : ℝ) * (1 + Real.log (B : ℝ)) ^ 3 := sum_tau_le tau htau0 htaus 3 B hB

private lemma sum_inv_totient_sq_box_le (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is It Im : Finset ℕ) (Br Bs Bt Bm : ℕ) (Q : ℝ)
    (hQ : 0 < Q) (hBr : 1 ≤ Br) (hBs : 1 ≤ Bs) (hBt : 1 ≤ Bt) (hBm : 1 ≤ Bm)
    (hIr : Ir ⊆ Finset.Icc 1 Br) (hIs : Is ⊆ Finset.Icc 1 Bs)
    (hIt : It ⊆ Finset.Icc 1 Bt) (hIm : Im ⊆ Finset.Icc 1 Bm)
    (hQ_lb : ∀ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), Q ≤ ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ)) :
    let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
    let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    ∑ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 ≤
      ((Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) / Q ^ 2) *
        (1 + Real.log (Br : ℝ)) ^ 3 * (1 + Real.log (Bs : ℝ)) ^ 3 *
        (1 + Real.log (Bt : ℝ)) ^ 3 * (1 + Real.log (Bm : ℝ)) ^ 3 := by
  intro box q
  have hterm : ∀ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 ≤
      (1 / Q ^ 2) *
        (((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) ^ 2 *
         ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) ^ 2 *
         ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) ^ 2 *
         ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) ^ 2) := by
    intro u hu
    have hu1 := Finset.mem_Icc.mp (hIr (Finset.mem_product.mp hu).1)
    have hu2 := Finset.mem_Icc.mp (hIs (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1)
    have hu3 := Finset.mem_Icc.mp (hIt (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1)
    have hu4 := Finset.mem_Icc.mp (hIm (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2)
    have hq_ge : Q ≤ (q u : ℝ) := hQ_lb u hu
    have hphi_pos : (0 : ℝ) < (Nat.totient (q u) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by
        dsimp [q]; positivity [Nat.pos_of_ne_zero (by omega : u.1 ≠ 0),
          Nat.pos_of_ne_zero (by omega : u.2.1 ≠ 0),
          Nat.pos_of_ne_zero (by omega : u.2.2.1 ≠ 0),
          Nat.pos_of_ne_zero (by omega : u.2.2.2 ≠ 0)])
    have hphi_mul : (Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
        (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ) ≤ (Nat.totient (q u) : ℝ) := by
      have h1 : u.1.totient * u.2.1.totient ≤ (u.1 * u.2.1).totient := totient_mul_ge _ _
      have h2 : (u.1 * u.2.1).totient * u.2.2.1.totient ≤ (u.1 * u.2.1 * u.2.2.1).totient := totient_mul_ge _ _
      have h3 : (u.1 * u.2.1 * u.2.2.1).totient * u.2.2.2.totient ≤ (q u).totient := totient_mul_ge _ _
      have h4 : u.1.totient * u.2.1.totient * u.2.2.1.totient * u.2.2.2.totient ≤ (q u).totient := by
        calc u.1.totient * u.2.1.totient * u.2.2.1.totient * u.2.2.2.totient
            ≤ (u.1 * u.2.1).totient * u.2.2.1.totient * u.2.2.2.totient :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
          _ ≤ (u.1 * u.2.1 * u.2.2.1).totient * u.2.2.2.totient := Nat.mul_le_mul_right _ h2
          _ ≤ (q u).totient := h3
      exact_mod_cast h4
    have hp1 : (0 : ℝ) < (Nat.totient u.1 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hp2 : (0 : ℝ) < (Nat.totient u.2.1 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hp3 : (0 : ℝ) < (Nat.totient u.2.2.1 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hp4 : (0 : ℝ) < (Nat.totient u.2.2.2 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hq_ratio : (q u : ℝ) / (Nat.totient (q u) : ℝ) ≤
        ((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
        ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) := by
      have hq_cast : (q u : ℝ) = (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) := by
        dsimp [q]; push_cast; ring
      rw [hq_cast]
      have hrhs : ((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
          ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) =
          ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) /
          ((Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) * (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ)) := by
        ring
      rw [hrhs]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hphi_mul
    have hinv : (1 : ℝ) / (Nat.totient (q u) : ℝ) ≤
        (1 / Q) * ((q u : ℝ) / (Nat.totient (q u) : ℝ)) := by
      rw [show (1 / Q) * ((q u : ℝ) / (Nat.totient (q u) : ℝ)) =
        ((q u : ℝ) / Q) * (1 / (Nat.totient (q u) : ℝ)) by ring]
      have h1le : 1 ≤ (q u : ℝ) / Q := (one_le_div hQ).mpr hq_ge
      nlinarith [div_pos (zero_lt_one' ℝ) hphi_pos]
    have hcomb : (1 : ℝ) / (Nat.totient (q u) : ℝ) ≤
        (1 / Q) * (((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
          ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ))) :=
      le_trans hinv (mul_le_mul_of_nonneg_left hq_ratio (by positivity))
    have hsq := pow_le_pow_left₀ (by positivity) hcomb 2
    calc ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2
        ≤ ((1 / Q) * (((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
            ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ)))) ^ 2 := hsq
      _ = (1 / Q ^ 2) *
          (((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) ^ 2 *
           ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) ^ 2 *
           ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) ^ 2 *
           ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) ^ 2) := by ring
  have hfact : ∑ u ∈ box,
      (((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) ^ 2 *
       ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) ^ 2 *
       ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) ^ 2 *
       ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) ^ 2) =
      (∑ r ∈ Ir, ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2) *
      (∑ s ∈ Is, ((s : ℝ) / (Nat.totient s : ℝ)) ^ 2) *
      (∑ t ∈ It, ((t : ℝ) / (Nat.totient t : ℝ)) ^ 2) *
      (∑ m ∈ Im, ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2) :=
    sum_prod_mul_four Ir Is It Im (fun n => ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2)
  have hsr : ∑ r ∈ Ir, ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2 ≤ (Br : ℝ) * (1 + Real.log (Br : ℝ)) ^ 3 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIr (fun _ _ _ => by positivity)) (sum_div_totient_sq_le tau htau0 htaus Br hBr)
  have hss : ∑ s ∈ Is, ((s : ℝ) / (Nat.totient s : ℝ)) ^ 2 ≤ (Bs : ℝ) * (1 + Real.log (Bs : ℝ)) ^ 3 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIs (fun _ _ _ => by positivity)) (sum_div_totient_sq_le tau htau0 htaus Bs hBs)
  have hst : ∑ t ∈ It, ((t : ℝ) / (Nat.totient t : ℝ)) ^ 2 ≤ (Bt : ℝ) * (1 + Real.log (Bt : ℝ)) ^ 3 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIt (fun _ _ _ => by positivity)) (sum_div_totient_sq_le tau htau0 htaus Bt hBt)
  have hsm : ∑ m ∈ Im, ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 ≤ (Bm : ℝ) * (1 + Real.log (Bm : ℝ)) ^ 3 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIm (fun _ _ _ => by positivity)) (sum_div_totient_sq_le tau htau0 htaus Bm hBm)
  have hprod_le :
      (∑ r ∈ Ir, ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2) *
      (∑ s ∈ Is, ((s : ℝ) / (Nat.totient s : ℝ)) ^ 2) *
      (∑ t ∈ It, ((t : ℝ) / (Nat.totient t : ℝ)) ^ 2) *
      (∑ m ∈ Im, ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2) ≤
      ((Br : ℝ) * (1 + Real.log (Br : ℝ)) ^ 3) *
      ((Bs : ℝ) * (1 + Real.log (Bs : ℝ)) ^ 3) *
      ((Bt : ℝ) * (1 + Real.log (Bt : ℝ)) ^ 3) *
      ((Bm : ℝ) * (1 + Real.log (Bm : ℝ)) ^ 3) := by
    have hnn1 : 0 ≤ ∑ r ∈ Ir, ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hnn2 : 0 ≤ ∑ s ∈ Is, ((s : ℝ) / (Nat.totient s : ℝ)) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hnn3 : 0 ≤ ∑ t ∈ It, ((t : ℝ) / (Nat.totient t : ℝ)) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hnn4 : 0 ≤ ∑ m ∈ Im, ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have h12 := mul_le_mul hsr hss hnn2 (le_trans hnn1 hsr)
    have h123 := mul_le_mul h12 hst hnn3 (le_trans (mul_nonneg hnn1 hnn2) h12)
    exact mul_le_mul h123 hsm hnn4 (le_trans (mul_nonneg (mul_nonneg hnn1 hnn2) hnn3) h123)
  calc ∑ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2
      ≤ ∑ u ∈ box, (1 / Q ^ 2) *
          (((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) ^ 2 *
           ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) ^ 2 *
           ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) ^ 2 *
           ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) ^ 2) := Finset.sum_le_sum hterm
    _ = (1 / Q ^ 2) * ∑ u ∈ box,
          (((u.1 : ℝ) / (Nat.totient u.1 : ℝ)) ^ 2 *
           ((u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ)) ^ 2 *
           ((u.2.2.1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) ^ 2 *
           ((u.2.2.2 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ = (1 / Q ^ 2) *
          ((∑ r ∈ Ir, ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2) *
           (∑ s ∈ Is, ((s : ℝ) / (Nat.totient s : ℝ)) ^ 2) *
           (∑ t ∈ It, ((t : ℝ) / (Nat.totient t : ℝ)) ^ 2) *
           (∑ m ∈ Im, ((m : ℝ) / (Nat.totient m : ℝ)) ^ 2)) := by rw [hfact]
    _ ≤ (1 / Q ^ 2) *
          (((Br : ℝ) * (1 + Real.log (Br : ℝ)) ^ 3) *
           ((Bs : ℝ) * (1 + Real.log (Bs : ℝ)) ^ 3) *
           ((Bt : ℝ) * (1 + Real.log (Bt : ℝ)) ^ 3) *
           ((Bm : ℝ) * (1 + Real.log (Bm : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = ((Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) / Q ^ 2) *
          (1 + Real.log (Br : ℝ)) ^ 3 * (1 + Real.log (Bs : ℝ)) ^ 3 *
          (1 + Real.log (Bt : ℝ)) ^ 3 * (1 + Real.log (Bm : ℝ)) ^ 3 := by ring

/- Section 3: Small-product bound and small-modulus-set bound -/

private lemma small_product_bilinear_bound (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is It Im : Finset ℕ) (Br Bs Bt Bm : ℕ) (Q x : ℝ)
    (hQ : 0 < Q) (hx1 : 1 ≤ x)
    (hBr : 1 ≤ Br) (hBs : 1 ≤ Bs) (hBt : 1 ≤ Bt) (hBm : 1 ≤ Bm)
    (hBr_le : (Br : ℝ) ≤ 2 * x) (hBs_le : (Bs : ℝ) ≤ 2 * x)
    (hBt_le : (Bt : ℝ) ≤ 2 * x) (hBm_le : (Bm : ℝ) ≤ 2 * x)
    (hBprod : (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) ≤ 4 * Q)
    (hIr : Ir ⊆ Finset.Icc 1 Br) (hIs : Is ⊆ Finset.Icc 1 Bs)
    (hIt : It ⊆ Finset.Icc 1 Bt) (hIm : Im ⊆ Finset.Icc 1 Bm)
    (hQ_lb : ∀ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), Q ≤ ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ))
    (M M' N N' : ℕ) (α β : ℕ → ℝ)
    (hM1 : 1 ≤ M) (hN1 : 1 ≤ N) (hMM' : M ≤ M') (hNN' : N ≤ N')
    (hMN_le : ((M' * N' : ℕ) : ℝ) ≤ 2 * x)
    (hα : ∀ a ∈ Finset.Ioc M M', |α a| ≤ 1)
    (hβ : ∀ b ∈ Finset.Ioc N N', |β b| ≤ 1) :
    let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
    let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
      (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
      (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
    |∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
      5 * ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14 := by
  intro box q Δ
  have hMN1 : 1 ≤ M' * N' := Nat.mul_pos (by omega) (by omega)
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have h1log2x_ge1 : 1 ≤ 1 + Real.log (2 * x) := by linarith
  have htri : |∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
      (∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
        if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) +
      (∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * ((M' * N' : ℕ) : ℝ) := by
    have hstep1 : |∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
        ∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N', |Δ (a * b) u| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun u _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun a ha => ?_))
      rw [abs_mul]
      calc |α a| * |∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
          ≤ 1 * |∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| :=
            mul_le_mul_of_nonneg_right (hα a ha) (abs_nonneg _)
        _ = |∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| := one_mul _
        _ ≤ ∑ b ∈ Finset.Ioc N N', |β b * Δ (a * b) u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ Finset.Ioc N N', |Δ (a * b) u| := Finset.sum_le_sum (fun b hb => by
            rw [abs_mul]
            calc |β b| * |Δ (a * b) u| ≤ 1 * |Δ (a * b) u| := mul_le_mul_of_nonneg_right (hβ b hb) (abs_nonneg _)
              _ = |Δ (a * b) u| := one_mul _)
    have hΔ_le : ∀ n u, |Δ n u| ≤ (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient (q u) : ℝ) := by
      intro n u
      dsimp [Δ]
      have h1 : |((if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
          (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0))| ≤
          |if n ≡ 1 [MOD q u] then (1 : ℝ) else 0| +
          |if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0| := abs_sub _ _
      have h2 : |if n ≡ 1 [MOD q u] then (1 : ℝ) else 0| = if n ≡ 1 [MOD q u] then (1 : ℝ) else 0 :=
        abs_of_nonneg (by split_ifs <;> norm_num)
      have h3 : |if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0| ≤
          (1 : ℝ) / (Nat.totient (q u) : ℝ) := by
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_zero]; positivity
      linarith
    have hcard_le : ((Finset.Ioc M M').card : ℝ) * ((Finset.Ioc N N').card : ℝ) ≤ ((M' * N' : ℕ) : ℝ) := by
      have h1 : (Finset.Ioc M M').card ≤ M' := by rw [Nat.card_Ioc]; omega
      have h2 : (Finset.Ioc N N').card ≤ N' := by rw [Nat.card_Ioc]; omega
      exact_mod_cast Nat.mul_le_mul h1 h2
    calc |∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
        ≤ ∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N', |Δ (a * b) u| := hstep1
      _ ≤ ∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
            ((if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient (q u) : ℝ)) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hΔ_le (a * b) u)))
      _ = (∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
            if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) +
          ∑ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) * (((Finset.Ioc M M').card : ℝ) * ((Finset.Ioc N N').card : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; refine Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ (∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
            if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) +
          (∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * ((M' * N' : ℕ) : ℝ) := by
          rw [Finset.sum_mul]
          gcongr
  -- Bound the totient sum via Cauchy-Schwarz on box
  have hbox_card_le : (box.card : ℝ) ≤ 4 * Q := by
    have h1 : box.card ≤ Br * Bs * Bt * Bm := by
      dsimp [box]
      simp only [Finset.card_product]
      have c1 : Ir.card ≤ Br := le_trans (Finset.card_le_card hIr) (by simp)
      have c2 : Is.card ≤ Bs := le_trans (Finset.card_le_card hIs) (by simp)
      have c3 : It.card ≤ Bt := le_trans (Finset.card_le_card hIt) (by simp)
      have c4 : Im.card ≤ Bm := le_trans (Finset.card_le_card hIm) (by simp)
      calc Ir.card * (Is.card * (It.card * Im.card))
          ≤ Br * (Bs * (Bt * Bm)) := Nat.mul_le_mul c1 (Nat.mul_le_mul c2 (Nat.mul_le_mul c3 c4))
        _ = Br * Bs * Bt * Bm := by ring
    exact le_trans (by exact_mod_cast h1) hBprod
  have htot_sq := sum_inv_totient_sq_box_le tau htau0 htaus Ir Is It Im Br Bs Bt Bm Q hQ hBr hBs hBt hBm
    hIr hIs hIt hIm hQ_lb
  have hlog_Br : 1 + Real.log (Br : ℝ) ≤ 1 + Real.log (2 * x) := by
    linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Br)) hBr_le]
  have hlog_Bs : 1 + Real.log (Bs : ℝ) ≤ 1 + Real.log (2 * x) := by
    linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Bs)) hBs_le]
  have hlog_Bt : 1 + Real.log (Bt : ℝ) ≤ 1 + Real.log (2 * x) := by
    linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Bt)) hBt_le]
  have hlog_Bm : 1 + Real.log (Bm : ℝ) ≤ 1 + Real.log (2 * x) := by
    linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Bm)) hBm_le]
  have htot_sq_simp : ∑ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 ≤
      (4 / Q) * (1 + Real.log (2 * x)) ^ 12 := by
    have hnnBr : 0 ≤ 1 + Real.log (Br : ℝ) := by
      have : (1 : ℝ) ≤ (Br : ℝ) := by exact_mod_cast hBr
      linarith [Real.log_nonneg this]
    have hnnBs : 0 ≤ 1 + Real.log (Bs : ℝ) := by
      have : (1 : ℝ) ≤ (Bs : ℝ) := by exact_mod_cast hBs
      linarith [Real.log_nonneg this]
    have hnnBt : 0 ≤ 1 + Real.log (Bt : ℝ) := by
      have : (1 : ℝ) ≤ (Bt : ℝ) := by exact_mod_cast hBt
      linarith [Real.log_nonneg this]
    have hnnBm : 0 ≤ 1 + Real.log (Bm : ℝ) := by
      have : (1 : ℝ) ≤ (Bm : ℝ) := by exact_mod_cast hBm
      linarith [Real.log_nonneg this]
    have hdiv_le : (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) / Q ^ 2 ≤ 4 / Q := by
      rw [div_le_div_iff₀ (pow_pos hQ 2) hQ]
      nlinarith only [hBprod, hQ]
    calc ∑ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2
        ≤ ((Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) / Q ^ 2) *
            (1 + Real.log (Br : ℝ)) ^ 3 * (1 + Real.log (Bs : ℝ)) ^ 3 *
            (1 + Real.log (Bt : ℝ)) ^ 3 * (1 + Real.log (Bm : ℝ)) ^ 3 := htot_sq
      _ ≤ (4 / Q) * (1 + Real.log (2 * x)) ^ 3 * (1 + Real.log (2 * x)) ^ 3 *
            (1 + Real.log (2 * x)) ^ 3 * (1 + Real.log (2 * x)) ^ 3 := by gcongr
      _ = (4 / Q) * (1 + Real.log (2 * x)) ^ 12 := by ring
  have htot_sum : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ) ≤ 4 * (1 + Real.log (2 * x)) ^ 6 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq box (fun _ => (1 : ℝ)) (fun u => (1 : ℝ) / (Nat.totient (q u) : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_le : (∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 ≤
        (4 * (1 + Real.log (2 * x)) ^ 6) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have h4Q_nn : 0 ≤ 4 * Q := by linarith only [hQ]
      calc (∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2
          ≤ (box.card : ℝ) * ∑ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 := hcs
        _ ≤ (4 * Q) * ((4 / Q) * (1 + Real.log (2 * x)) ^ 12) :=
            mul_le_mul hbox_card_le htot_sq_simp hsum_nn h4Q_nn
        _ = (4 * (1 + Real.log (2 * x)) ^ 6) ^ 2 := by
            have hQne : Q ≠ 0 := hQ.ne'
            field_simp
    exact le_of_sq_le_sq (by positivity) hsq_le
  -- Bound the congruence sum via tau_1 and tau_4 Cauchy-Schwarz
  have hcong_le : ∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
      (if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) ≤
      ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14 := by
    have hswap2 : ∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
        (if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) =
        ∑ p ∈ Finset.Ioc M M' ×ˢ Finset.Ioc N N',
          ((box.filter (fun u => p.1 * p.2 ≡ 1 [MOD q u])).card : ℝ) := by
      have h1 : ∀ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
          (if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) =
          ∑ p ∈ Finset.Ioc M M' ×ˢ Finset.Ioc N N', if p.1 * p.2 ≡ 1 [MOD q u] then (1 : ℝ) else 0 :=
        fun u _ => (Finset.sum_product (Finset.Ioc M M') (Finset.Ioc N N')
          (fun p => if p.1 * p.2 ≡ 1 [MOD q u] then (1 : ℝ) else 0)).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_boole]
    rw [hswap2]
    have hinner_tau4 : ∀ p ∈ Finset.Ioc M M' ×ˢ Finset.Ioc N N',
        ((box.filter (fun u => p.1 * p.2 ≡ 1 [MOD q u])).card : ℝ) ≤ (tau 4 (p.1 * p.2 - 1) : ℝ) := by
      intro p hp
      have hp1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1
      have hp2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).2).1
      have hab_ge4 : 4 ≤ p.1 * p.2 := by nlinarith only [hp1, hp2, hM1, hN1]
      have hsub : box.filter (fun u => p.1 * p.2 ≡ 1 [MOD q u]) ⊆
          box.filter (fun u => q u ∣ p.1 * p.2 - 1) := by
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, (Nat.modEq_iff_dvd' (by omega : 1 ≤ p.1 * p.2)).mp hu.2.symm⟩
      have hnat : (box.filter (fun u => p.1 * p.2 ≡ 1 [MOD q u])).card ≤ tau 4 (p.1 * p.2 - 1) :=
        le_trans (Finset.card_le_card hsub) (card_quad_dvd_le_tau4 tau htau0 htaus Ir Is It Im (p.1 * p.2 - 1) (by omega))
      exact_mod_cast hnat
    have hgroup : ∑ p ∈ Finset.Ioc M M' ×ˢ Finset.Ioc N N', (tau 4 (p.1 * p.2 - 1) : ℝ) ≤
        ∑ n ∈ Finset.Icc 2 (M' * N'), (tau 1 n : ℝ) * (tau 4 (n - 1) : ℝ) := by
      have hmaps : ∀ p ∈ Finset.Ioc M M' ×ˢ Finset.Ioc N N', p.1 * p.2 ∈ Finset.Icc 2 (M' * N') := by
        intro p hp
        have ha := Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1
        have hb := Finset.mem_Ioc.mp (Finset.mem_product.mp hp).2
        exact Finset.mem_Icc.mpr ⟨by nlinarith only [ha.1, hb.1, hM1, hN1], Nat.mul_le_mul ha.2 hb.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum (fun n hn => ?_)
      have hconst : ∑ p ∈ (Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 = n),
          (tau 4 (p.1 * p.2 - 1) : ℝ) =
          (((Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 = n)).card : ℝ) *
            (tau 4 (n - 1) : ℝ) := by
        have hcongr : ∑ p ∈ (Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 = n),
            (tau 4 (p.1 * p.2 - 1) : ℝ) =
            ∑ _p ∈ (Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 = n),
              (tau 4 (n - 1) : ℝ) :=
          Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast card_mul_pair_le_tau1 tau htau0 htaus (Finset.Ioc M M') (Finset.Ioc N N') n (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hcs_n := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 (M' * N'))
      (fun n => (tau 1 n : ℝ)) (fun n => (tau 4 (n - 1) : ℝ))
    have htau1_sq : ∑ n ∈ Finset.Icc 2 (M' * N'), (tau 1 n : ℝ) ^ 2 ≤
        ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 3 := by
      have hlog_mn : 1 + Real.log ((M' * N' : ℕ) : ℝ) ≤ 1 + Real.log (2 * x) := by
        linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < M' * N')) hMN_le]
      have hlog_mn_nn : 0 ≤ 1 + Real.log ((M' * N' : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((M' * N' : ℕ) : ℝ) := by exact_mod_cast hMN1
        linarith [Real.log_nonneg this]
      calc ∑ n ∈ Finset.Icc 2 (M' * N'), (tau 1 n : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.Icc 1 (M' * N'), (tau 1 n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega)) (fun _ _ _ => by positivity)
        _ ≤ ∑ n ∈ Finset.Icc 1 (M' * N'), (tau 3 n : ℝ) := Finset.sum_le_sum (fun n _ => by
            have : (tau 1 n) ^ 2 ≤ tau 3 n := by rw [sq]; exact tau_mul_tau_le tau htau0 htaus 1 1 n
            exact_mod_cast this)
        _ ≤ ((M' * N' : ℕ) : ℝ) * (1 + Real.log ((M' * N' : ℕ) : ℝ)) ^ 3 := sum_tau_le tau htau0 htaus 3 (M' * N') hMN1
        _ ≤ ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_mn_nn hlog_mn 3) (Nat.cast_nonneg _)
    have htau4_sq : ∑ n ∈ Finset.Icc 2 (M' * N'), (tau 4 (n - 1) : ℝ) ^ 2 ≤
        ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 24 := by
      have hshift : ∑ n ∈ Finset.Icc 2 (M' * N'), (tau 4 (n - 1) : ℝ) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 (M' * N'), (tau 4 k : ℝ) ^ 2 := by
        have hinj : ∑ n ∈ Finset.Icc 2 (M' * N'), (tau 4 (n - 1) : ℝ) ^ 2 =
            ∑ k ∈ (Finset.Icc 2 (M' * N')).image (fun n => n - 1), (tau 4 k : ℝ) ^ 2 := by
          rw [Finset.sum_image]
          intro a ha b hb heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        simp only [Finset.mem_Icc] at hn ⊢; omega
      have hlog_mn : 1 + Real.log ((M' * N' : ℕ) : ℝ) ≤ 1 + Real.log (2 * x) := by
        linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < M' * N')) hMN_le]
      have hlog_mn_nn : 0 ≤ 1 + Real.log ((M' * N' : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((M' * N' : ℕ) : ℝ) := by exact_mod_cast hMN1
        linarith [Real.log_nonneg this]
      calc ∑ n ∈ Finset.Icc 2 (M' * N'), (tau 4 (n - 1) : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 (M' * N'), (tau 4 k : ℝ) ^ 2 := hshift
        _ ≤ ∑ k ∈ Finset.Icc 1 (M' * N'), (tau 24 k : ℝ) := Finset.sum_le_sum (fun k _ => by
            have : (tau 4 k) ^ 2 ≤ tau 24 k := by rw [sq]; exact tau_mul_tau_le tau htau0 htaus 4 4 k
            exact_mod_cast this)
        _ ≤ ((M' * N' : ℕ) : ℝ) * (1 + Real.log ((M' * N' : ℕ) : ℝ)) ^ 24 := sum_tau_le tau htau0 htaus 24 (M' * N') hMN1
        _ ≤ ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 24 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_mn_nn hlog_mn 24) (Nat.cast_nonneg _)
    have hpow27 : (1 + Real.log (2 * x)) ^ 27 ≤ (1 + Real.log (2 * x)) ^ 28 :=
      pow_le_pow_right₀ h1log2x_ge1 (by omega)
    have hcs_fin : (∑ n ∈ Finset.Icc 2 (M' * N'), (tau 1 n : ℝ) * (tau 4 (n - 1) : ℝ)) ^ 2 ≤
        (((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14) ^ 2 := by
      calc (∑ n ∈ Finset.Icc 2 (M' * N'), (tau 1 n : ℝ) * (tau 4 (n - 1) : ℝ)) ^ 2
          ≤ (∑ n ∈ Finset.Icc 2 (M' * N'), (tau 1 n : ℝ) ^ 2) *
            (∑ n ∈ Finset.Icc 2 (M' * N'), (tau 4 (n - 1) : ℝ) ^ 2) := hcs_n
        _ ≤ (((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 3) *
            (((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 24) :=
            mul_le_mul htau1_sq htau4_sq (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        _ = ((M' * N' : ℕ) : ℝ) ^ 2 * (1 + Real.log (2 * x)) ^ 27 := by ring
        _ ≤ ((M' * N' : ℕ) : ℝ) ^ 2 * (1 + Real.log (2 * x)) ^ 28 :=
            mul_le_mul_of_nonneg_left hpow27 (by positivity)
        _ = (((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14) ^ 2 := by ring
    have hsum_le : ∑ n ∈ Finset.Icc 2 (M' * N'), (tau 1 n : ℝ) * (tau 4 (n - 1) : ℝ) ≤
        ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14 :=
      le_of_sq_le_sq (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hlog2x_nn]) 14)) hcs_fin
    exact le_trans (Finset.sum_le_sum hinner_tau4) (le_trans hgroup hsum_le)
  have hpow6 : (1 + Real.log (2 * x)) ^ 6 ≤ (1 + Real.log (2 * x)) ^ 14 :=
    pow_le_pow_right₀ h1log2x_ge1 (by omega)
  calc |∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
      ≤ (∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
          if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) +
        (∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * ((M' * N' : ℕ) : ℝ) := htri
    _ ≤ ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14 +
        (4 * (1 + Real.log (2 * x)) ^ 6) * ((M' * N' : ℕ) : ℝ) := by
          gcongr
    _ ≤ ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14 +
        (4 * (1 + Real.log (2 * x)) ^ 14) * ((M' * N' : ℕ) : ℝ) := by
          gcongr
    _ = 5 * ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14 := by ring

private lemma modulus_small_set_bound (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is It Im : Finset ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (Br Bs Bt Bm : ℕ) (Q x : ℝ)
    (hS_sub : S ⊆ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)))
    (hQ : 1 ≤ Q) (hx1 : 2 ≤ x)
    (hBr : 1 ≤ Br) (hBs : 1 ≤ Bs) (hBt : 1 ≤ Bt) (hBm : 1 ≤ Bm)
    (hBr_le : (Br : ℝ) ≤ 2 * x) (hBs_le : (Bs : ℝ) ≤ 2 * x)
    (hBt_le : (Bt : ℝ) ≤ 2 * x) (hBm_le : (Bm : ℝ) ≤ 2 * x)
    (hBprod : (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) ≤ 4 * Q)
    (hIr : Ir ⊆ Finset.Icc 1 Br) (hIs : Is ⊆ Finset.Icc 1 Bs)
    (hIt : It ⊆ Finset.Icc 1 Bt) (hIm : Im ⊆ Finset.Icc 1 Bm)
    (hQ_lb : ∀ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), Q ≤ ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ))
    (hQ_ub : ∀ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤ 2 * Q)
    (M M' N N' : ℕ) (α β : ℕ → ℝ)
    (hM1 : 1 ≤ M) (hN1 : 1 ≤ N) (hMM' : M ≤ M') (hNN' : N ≤ N')
    (hMN_le : ((M' * N' : ℕ) : ℝ) ≤ 2 * x)
    (hα : ∀ a ∈ Finset.Ioc M M', |α a| ≤ 1)
    (hβ : ∀ b ∈ Finset.Ioc N N', |β b| ≤ 1) :
    let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
      (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
      (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
    |∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
      12 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10 := by
  intro q Δ
  let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  have hQ0 : 0 < Q := by linarith
  have hlog5x_nn : 0 ≤ Real.log (5 * x) := Real.log_nonneg (by linarith)
  have h1log5x_ge1 : 1 ≤ 1 + Real.log (5 * x) := by linarith
  have htri : |∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
      (∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
        if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) +
      (∑ u ∈ S, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * (2 * x) := by
    have hstep1 : |∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
        ∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N', |Δ (a * b) u| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun u _ => ?_))
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun a ha => ?_))
      rw [abs_mul]
      calc |α a| * |∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
          ≤ 1 * |∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| :=
            mul_le_mul_of_nonneg_right (hα a ha) (abs_nonneg _)
        _ = |∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| := one_mul _
        _ ≤ ∑ b ∈ Finset.Ioc N N', |β b * Δ (a * b) u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ Finset.Ioc N N', |Δ (a * b) u| := Finset.sum_le_sum (fun b hb => by
            rw [abs_mul]
            calc |β b| * |Δ (a * b) u| ≤ 1 * |Δ (a * b) u| := mul_le_mul_of_nonneg_right (hβ b hb) (abs_nonneg _)
              _ = |Δ (a * b) u| := one_mul _)
    have hΔ_le : ∀ n u, |Δ n u| ≤ (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient (q u) : ℝ) := by
      intro n u; dsimp [Δ]
      have h1 := abs_sub (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0)
        (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
      have h2 : |if n ≡ 1 [MOD q u] then (1 : ℝ) else 0| = if n ≡ 1 [MOD q u] then (1 : ℝ) else 0 :=
        abs_of_nonneg (by split_ifs <;> norm_num)
      have h3 : |if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0| ≤
          (1 : ℝ) / (Nat.totient (q u) : ℝ) := by
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_zero]; positivity
      linarith
    have hcard_le : ((Finset.Ioc M M').card : ℝ) * ((Finset.Ioc N N').card : ℝ) ≤ 2 * x := by
      have h1 : (Finset.Ioc M M').card ≤ M' := by rw [Nat.card_Ioc]; omega
      have h2 : (Finset.Ioc N N').card ≤ N' := by rw [Nat.card_Ioc]; omega
      exact le_trans (by exact_mod_cast Nat.mul_le_mul h1 h2) hMN_le
    calc |∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
        ≤ ∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N', |Δ (a * b) u| := hstep1
      _ ≤ ∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
            ((if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient (q u) : ℝ)) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hΔ_le (a * b) u)))
      _ = (∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
            if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) +
          ∑ u ∈ S, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) * (((Finset.Ioc M M').card : ℝ) * ((Finset.Ioc N N').card : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1; refine Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ (∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
            if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) +
          (∑ u ∈ S, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * (2 * x) := by
          rw [Finset.sum_mul]; gcongr
  -- Term 2: totient sum over S via Cauchy-Schwarz
  have htot_S : (∑ u ∈ S, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * (2 * x) ≤
      4 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 6 := by
    have htot_sq := sum_inv_totient_sq_box_le tau htau0 htaus Ir Is It Im Br Bs Bt Bm Q hQ0 hBr hBs hBt hBm
      hIr hIs hIt hIm hQ_lb
    have hlog_Br : 1 + Real.log (Br : ℝ) ≤ 1 + Real.log (5 * x) := by
      linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Br)) (by linarith : (Br : ℝ) ≤ 5 * x)]
    have hlog_Bs : 1 + Real.log (Bs : ℝ) ≤ 1 + Real.log (5 * x) := by
      linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Bs)) (by linarith : (Bs : ℝ) ≤ 5 * x)]
    have hlog_Bt : 1 + Real.log (Bt : ℝ) ≤ 1 + Real.log (5 * x) := by
      linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Bt)) (by linarith : (Bt : ℝ) ≤ 5 * x)]
    have hlog_Bm : 1 + Real.log (Bm : ℝ) ≤ 1 + Real.log (5 * x) := by
      linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Bm)) (by linarith : (Bm : ℝ) ≤ 5 * x)]
    have hdiv_le : (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) / Q ^ 2 ≤ 4 / Q := by
      rw [div_le_div_iff₀ (pow_pos hQ0 2) hQ0]; nlinarith only [hBprod, hQ0]
    have htot_sq_S : ∑ u ∈ S, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 ≤
        (4 / Q) * (1 + Real.log (5 * x)) ^ 12 := by
      calc ∑ u ∈ S, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2
          ≤ ∑ u ∈ box, ((1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
        _ ≤ ((Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) / Q ^ 2) *
              (1 + Real.log (Br : ℝ)) ^ 3 * (1 + Real.log (Bs : ℝ)) ^ 3 *
              (1 + Real.log (Bt : ℝ)) ^ 3 * (1 + Real.log (Bm : ℝ)) ^ 3 := htot_sq
        _ ≤ (4 / Q) * (1 + Real.log (5 * x)) ^ 3 * (1 + Real.log (5 * x)) ^ 3 *
              (1 + Real.log (5 * x)) ^ 3 * (1 + Real.log (5 * x)) ^ 3 := by
            have hnn1 : 0 ≤ 1 + Real.log (Br : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hBr : (1 : ℝ) ≤ Br)]
            have hnn2 : 0 ≤ 1 + Real.log (Bs : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hBs : (1 : ℝ) ≤ Bs)]
            have hnn3 : 0 ≤ 1 + Real.log (Bt : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hBt : (1 : ℝ) ≤ Bt)]
            have hnn4 : 0 ≤ 1 + Real.log (Bm : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hBm : (1 : ℝ) ≤ Bm)]
            gcongr
        _ = (4 / Q) * (1 + Real.log (5 * x)) ^ 12 := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun u => (1 : ℝ) / (Nat.totient (q u) : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq : (∑ u ∈ S, (1 : ℝ) / (Nat.totient (q u) : ℝ)) ^ 2 ≤
        (2 * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 6) ^ 2 := by
      have hsq_r : (2 * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 6) ^ 2 =
          (S.card : ℝ) * ((4 / Q) * (1 + Real.log (5 * x)) ^ 12) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsq_r]
      exact le_trans hcs (mul_le_mul_of_nonneg_left htot_sq_S (Nat.cast_nonneg _))
    have hsum_le : ∑ u ∈ S, (1 : ℝ) / (Nat.totient (q u) : ℝ) ≤
        2 * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 6 :=
      le_of_sq_le_sq (by positivity) hsq
    calc (∑ u ∈ S, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * (2 * x)
        ≤ (2 * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 6) * (2 * x) :=
          mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = 4 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 6 := by ring
  -- Term 1: congruence sum over S via k = (ab - 1) / q(u) and Cauchy-Schwarz
  let Kmax := ⌊2 * x / Q⌋₊
  have hcong_S : ∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
      (if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) ≤
      8 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10 := by
    have hper_u : ∀ u ∈ S,
        ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N', (if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) ≤
        ∑ k ∈ Finset.Icc 1 Kmax, (tau 1 (k * q u + 1) : ℝ) := by
      intro u hu
      have hqu_ge : Q ≤ (q u : ℝ) := hQ_lb u (hS_sub hu)
      have hqu_pos : 0 < q u := by
        have : (0 : ℝ) < (q u : ℝ) := lt_of_lt_of_le hQ0 hqu_ge
        exact_mod_cast this
      have h1 : ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N', (if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) =
          (((Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 ≡ 1 [MOD q u])).card : ℝ) := by
        rw [← Finset.sum_product (f := fun p : ℕ × ℕ => if p.1 * p.2 ≡ 1 [MOD q u] then (1 : ℝ) else 0), Finset.sum_boole]
      rw [h1]
      have hsub : (Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 ≡ 1 [MOD q u]) ⊆
          (Finset.Icc 1 Kmax).biUnion (fun k =>
            (Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 = k * q u + 1)) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp
        have hab_ge4 : 4 ≤ p.1 * p.2 := by nlinarith only [hp.1.1.1, hp.1.2.1, hM1, hN1]
        have hdvd : q u ∣ p.1 * p.2 - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p.1 * p.2)).mp hp.2.symm
        let k := (p.1 * p.2 - 1) / q u
        have hk_mul : k * q u = p.1 * p.2 - 1 := by
          rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
        have hk_eq : p.1 * p.2 = k * q u + 1 := by omega
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => by rw [hk0, zero_mul] at hk_mul; omega)
        have hk_le : k ≤ Kmax := by
          apply Nat.le_floor
          rw [le_div_iff₀ hQ0]
          have hkq_le : ((k * q u : ℕ) : ℝ) ≤ 2 * x := by
            have hnat : k * q u ≤ M' * N' := by
              have : p.1 * p.2 ≤ M' * N' := Nat.mul_le_mul hp.1.1.2 hp.1.2.2
              omega
            exact le_trans (by exact_mod_cast hnat) hMN_le
          have hcast : ((k * q u : ℕ) : ℝ) = (k : ℝ) * (q u : ℝ) := Nat.cast_mul _ _
          nlinarith only [hkq_le, hqu_ge, hcast, Nat.cast_nonneg (α := ℝ) k]
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr hp.1.1, Finset.mem_Ioc.mpr hp.1.2⟩, hk_eq⟩⟩
      have hcard : ((Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 ≡ 1 [MOD q u])).card ≤
          ∑ k ∈ Finset.Icc 1 Kmax, tau 1 (k * q u + 1) := by
        calc _ ≤ ((Finset.Icc 1 Kmax).biUnion (fun k =>
              (Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 = k * q u + 1))).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ k ∈ Finset.Icc 1 Kmax,
              ((Finset.Ioc M M' ×ˢ Finset.Ioc N N').filter (fun p => p.1 * p.2 = k * q u + 1)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ k ∈ Finset.Icc 1 Kmax, tau 1 (k * q u + 1) := Finset.sum_le_sum (fun k _ =>
              card_mul_pair_le_tau1 tau htau0 htaus (Finset.Ioc M M') (Finset.Ioc N N') (k * q u + 1) (by omega))
      exact_mod_cast hcard
    have hsum_uk : ∑ u ∈ S, ∑ k ∈ Finset.Icc 1 Kmax, (tau 1 (k * q u + 1) : ℝ) =
        ∑ p ∈ S ×ˢ Finset.Icc 1 Kmax, (tau 1 (p.2 * q p.1 + 1) : ℝ) :=
      (Finset.sum_product S (Finset.Icc 1 Kmax) (fun p => (tau 1 (p.2 * q p.1 + 1) : ℝ))).symm
    have hcs_uk := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ Finset.Icc 1 Kmax)
      (fun _ => (1 : ℝ)) (fun p => (tau 1 (p.2 * q p.1 + 1) : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_uk
    -- Bound the L2 sum over box × Icc 1 Kmax
    let Mmax := ⌊4 * x⌋₊
    have hMmax1 : 1 ≤ Mmax := Nat.le_floor (by push_cast; linarith only [hx1])
    have hMmax_le : ((Mmax + 1 : ℕ) : ℝ) ≤ 5 * x := by
      have : (Mmax : ℝ) ≤ 4 * x := Nat.floor_le (by linarith only [hx1])
      push_cast; linarith only [this, hx1]
    have hl2_le : ∑ p ∈ S ×ˢ Finset.Icc 1 Kmax, (tau 1 (p.2 * q p.1 + 1) : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 Mmax, (tau 4 m : ℝ) * (tau 1 (m + 1) : ℝ) ^ 2 := by
      have h1 : ∑ p ∈ S ×ˢ Finset.Icc 1 Kmax, (tau 1 (p.2 * q p.1 + 1) : ℝ) ^ 2 ≤
          ∑ p ∈ box ×ˢ Finset.Icc 1 Kmax, (tau 1 (p.2 * q p.1 + 1) : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product_left hS_sub) (fun _ _ _ => by positivity)
      refine le_trans h1 ?_
      have hmaps : ∀ p ∈ box ×ˢ Finset.Icc 1 Kmax, p.2 * q p.1 ∈ Finset.Icc 1 Mmax := by
        intro p hp
        have hu := (Finset.mem_product.mp hp).1
        have hk := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
        have hqu_ge : Q ≤ (q p.1 : ℝ) := hQ_lb p.1 hu
        have hqu_le : (q p.1 : ℝ) ≤ 2 * Q := hQ_ub p.1 hu
        have hqu_pos : 0 < q p.1 := by
          have : (0 : ℝ) < (q p.1 : ℝ) := lt_of_lt_of_le hQ0 hqu_ge
          exact_mod_cast this
        refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hk.1 hqu_pos, Nat.le_floor ?_⟩
        have hk_le_r : (p.2 : ℝ) ≤ 2 * x / Q :=
          le_trans (by exact_mod_cast hk.2) (Nat.floor_le (by positivity))
        have hprod_le : (p.2 : ℝ) * (q p.1 : ℝ) ≤ (2 * x / Q) * (2 * Q) :=
          mul_le_mul hk_le_r hqu_le (by positivity) (by positivity)
        have h4x : (2 * x / Q) * (2 * Q) = 4 * x := by field_simp; ring
        push_cast; linarith
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hconst : ∑ p ∈ (box ×ˢ Finset.Icc 1 Kmax).filter (fun p => p.2 * q p.1 = m),
          (tau 1 (p.2 * q p.1 + 1) : ℝ) ^ 2 =
          (((box ×ˢ Finset.Icc 1 Kmax).filter (fun p => p.2 * q p.1 = m)).card : ℝ) *
            (tau 1 (m + 1) : ℝ) ^ 2 := by
        have hcongr : ∑ p ∈ (box ×ˢ Finset.Icc 1 Kmax).filter (fun p => p.2 * q p.1 = m),
            (tau 1 (p.2 * q p.1 + 1) : ℝ) ^ 2 =
            ∑ _p ∈ (box ×ˢ Finset.Icc 1 Kmax).filter (fun p => p.2 * q p.1 = m),
              (tau 1 (m + 1) : ℝ) ^ 2 :=
          Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_quad_mul_k_le_tau4 tau htau0 htaus Ir Is It Im (Finset.Icc 1 Kmax) m (Finset.mem_Icc.mp hm).1
    -- Cauchy-Schwarz on m in Icc 1 Mmax
    have hcs_m := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Mmax)
      (fun m => (tau 4 m : ℝ)) (fun m => (tau 1 (m + 1) : ℝ) ^ 2)
    have htau4_m : ∑ m ∈ Finset.Icc 1 Mmax, (tau 4 m : ℝ) ^ 2 ≤
        (4 * x) * (1 + Real.log (5 * x)) ^ 24 := by
      have hMmax_r : (Mmax : ℝ) ≤ 4 * x := Nat.floor_le (by linarith)
      have hlog_le : 1 + Real.log (Mmax : ℝ) ≤ 1 + Real.log (5 * x) := by
        linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Mmax)) (by linarith : (Mmax : ℝ) ≤ 5 * x)]
      have hlog_nn : 0 ≤ 1 + Real.log (Mmax : ℝ) := by
        linarith [Real.log_nonneg (by exact_mod_cast hMmax1 : (1 : ℝ) ≤ Mmax)]
      calc ∑ m ∈ Finset.Icc 1 Mmax, (tau 4 m : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Icc 1 Mmax, (tau 24 m : ℝ) := Finset.sum_le_sum (fun m _ => by
              have : (tau 4 m) ^ 2 ≤ tau 24 m := by rw [sq]; exact tau_mul_tau_le tau htau0 htaus 4 4 m
              exact_mod_cast this)
        _ ≤ (Mmax : ℝ) * (1 + Real.log (Mmax : ℝ)) ^ 24 := sum_tau_le tau htau0 htaus 24 Mmax hMmax1
        _ ≤ (4 * x) * (1 + Real.log (5 * x)) ^ 24 :=
            mul_le_mul hMmax_r (pow_le_pow_left₀ hlog_nn hlog_le 24) (pow_nonneg hlog_nn 24) (by positivity)
    have htau1_4m : ∑ m ∈ Finset.Icc 1 Mmax, ((tau 1 (m + 1) : ℝ) ^ 2) ^ 2 ≤
        (5 * x) * (1 + Real.log (5 * x)) ^ 15 := by
      have hshift : ∑ m ∈ Finset.Icc 1 Mmax, ((tau 1 (m + 1) : ℝ) ^ 2) ^ 2 ≤
          ∑ k ∈ Finset.Icc 1 (Mmax + 1), (tau 15 k : ℝ) := by
        have hinj : ∑ m ∈ Finset.Icc 1 Mmax, ((tau 1 (m + 1) : ℝ) ^ 2) ^ 2 =
            ∑ k ∈ (Finset.Icc 1 Mmax).image (fun m => m + 1), ((tau 1 k : ℝ) ^ 2) ^ 2 := by
          rw [Finset.sum_image]; intro a _ b _ heq; dsimp only at heq; omega
        rw [hinj]
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
          (Finset.sum_le_sum (fun k _ => ?_))
        · intro k hk
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
          simp only [Finset.mem_Icc] at hm ⊢; omega
        · have h1 : (tau 1 k) ^ 2 ≤ tau 3 k := by rw [sq]; exact tau_mul_tau_le tau htau0 htaus 1 1 k
          have h2 : ((tau 1 k) ^ 2) ^ 2 ≤ (tau 3 k) ^ 2 := Nat.pow_le_pow_left h1 2
          have h3 : (tau 3 k) ^ 2 ≤ tau 15 k := by rw [sq]; exact tau_mul_tau_le tau htau0 htaus 3 3 k
          exact_mod_cast le_trans h2 h3
      have hlog_le : 1 + Real.log ((Mmax + 1 : ℕ) : ℝ) ≤ 1 + Real.log (5 * x) := by
        linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < Mmax + 1)) hMmax_le]
      have hlog_nn : 0 ≤ 1 + Real.log ((Mmax + 1 : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Mmax + 1) : (1 : ℝ) ≤ (Mmax + 1 : ℕ))]
      calc ∑ m ∈ Finset.Icc 1 Mmax, ((tau 1 (m + 1) : ℝ) ^ 2) ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 (Mmax + 1), (tau 15 k : ℝ) := hshift
        _ ≤ ((Mmax + 1 : ℕ) : ℝ) * (1 + Real.log ((Mmax + 1 : ℕ) : ℝ)) ^ 15 := sum_tau_le tau htau0 htaus 15 (Mmax + 1) (by omega)
        _ ≤ (5 * x) * (1 + Real.log (5 * x)) ^ 15 :=
            mul_le_mul hMmax_le (pow_le_pow_left₀ hlog_nn hlog_le 15) (pow_nonneg hlog_nn 15) (by positivity)
    have hpow39 : (1 + Real.log (5 * x)) ^ 39 ≤ (1 + Real.log (5 * x)) ^ 40 :=
      pow_le_pow_right₀ h1log5x_ge1 (by omega)
    have hsum_m_le : ∑ m ∈ Finset.Icc 1 Mmax, (tau 4 m : ℝ) * (tau 1 (m + 1) : ℝ) ^ 2 ≤
        5 * x * (1 + Real.log (5 * x)) ^ 20 := by
      have hsq : (∑ m ∈ Finset.Icc 1 Mmax, (tau 4 m : ℝ) * (tau 1 (m + 1) : ℝ) ^ 2) ^ 2 ≤
          (5 * x * (1 + Real.log (5 * x)) ^ 20) ^ 2 := by
        calc _ ≤ (∑ m ∈ Finset.Icc 1 Mmax, (tau 4 m : ℝ) ^ 2) *
                (∑ m ∈ Finset.Icc 1 Mmax, ((tau 1 (m + 1) : ℝ) ^ 2) ^ 2) := hcs_m
          _ ≤ ((4 * x) * (1 + Real.log (5 * x)) ^ 24) * ((5 * x) * (1 + Real.log (5 * x)) ^ 15) :=
              mul_le_mul htau4_m htau1_4m (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          _ = 20 * x ^ 2 * (1 + Real.log (5 * x)) ^ 39 := by ring
          _ ≤ 25 * x ^ 2 * (1 + Real.log (5 * x)) ^ 40 := by
              nlinarith only [pow_nonneg (by linarith only [hlog5x_nn] : 0 ≤ 1 + Real.log (5 * x)) 39, hpow39, sq_nonneg x]
          _ = (5 * x * (1 + Real.log (5 * x)) ^ 20) ^ 2 := by ring
      exact le_of_sq_le_sq (by positivity) hsq
    have hcard_uk : ((S ×ˢ Finset.Icc 1 Kmax).card : ℝ) ≤ (S.card : ℝ) * (2 * x / Q) := by
      rw [Finset.card_product, Nat.card_Icc]
      have hsub : Kmax + 1 - 1 = Kmax := by omega
      rw [hsub, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
    have hsq_uk : (∑ p ∈ S ×ˢ Finset.Icc 1 Kmax, (tau 1 (p.2 * q p.1 + 1) : ℝ)) ^ 2 ≤
        (8 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10) ^ 2 := by
      have hnn_sr : 0 ≤ (S.card : ℝ) / Q := div_nonneg (Nat.cast_nonneg _) hQ0.le
      have hsr : (8 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10) ^ 2 =
          64 * x ^ 2 * ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 20 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hnn_sr]; ring
      rw [hsr]
      calc (∑ p ∈ S ×ˢ Finset.Icc 1 Kmax, (tau 1 (p.2 * q p.1 + 1) : ℝ)) ^ 2
          ≤ ((S ×ˢ Finset.Icc 1 Kmax).card : ℝ) *
            ∑ p ∈ S ×ˢ Finset.Icc 1 Kmax, (tau 1 (p.2 * q p.1 + 1) : ℝ) ^ 2 := hcs_uk
        _ ≤ ((S.card : ℝ) * (2 * x / Q)) * (5 * x * (1 + Real.log (5 * x)) ^ 20) :=
            mul_le_mul hcard_uk (le_trans hl2_le hsum_m_le)
              (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        _ = 10 * x ^ 2 * ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 20 := by ring
        _ ≤ 64 * x ^ 2 * ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 20 := by
            have hnn_t : 0 ≤ x ^ 2 * ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 20 := by positivity
            linarith only [hnn_t]
    have hsum_uk_le : ∑ p ∈ S ×ˢ Finset.Icc 1 Kmax, (tau 1 (p.2 * q p.1 + 1) : ℝ) ≤
        8 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10 :=
      le_of_sq_le_sq (by positivity) hsq_uk
    exact le_trans (Finset.sum_le_sum hper_u) (by rw [hsum_uk]; exact hsum_uk_le)
  have hpow6 : (1 + Real.log (5 * x)) ^ 6 ≤ (1 + Real.log (5 * x)) ^ 10 :=
    pow_le_pow_right₀ h1log5x_ge1 (by omega)
  calc |∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
      ≤ (∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', ∑ b ∈ Finset.Ioc N N',
          if a * b ≡ 1 [MOD q u] then (1 : ℝ) else 0) +
        (∑ u ∈ S, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * (2 * x) := htri
    _ ≤ 8 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10 +
        4 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 6 := add_le_add hcong_S htot_S
    _ ≤ 8 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10 +
        4 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10 := by gcongr
    _ = 12 * x * Real.sqrt ((S.card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10 := by ring

/- Section 4: Bad-modulus cardinality bound from H1 -/

private lemma card_sdiff_quad_filter_le
    (Ir Is It Im : Finset ℕ) (good : ℕ → Prop) [DecidablePred good] :
    ((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))) \
      (Ir.filter good ×ˢ (Is.filter good ×ˢ (It.filter good ×ˢ Im.filter good)))).card ≤
    (Ir.filter (fun n => ¬ good n)).card * Is.card * It.card * Im.card +
    Ir.card * (Is.filter (fun n => ¬ good n)).card * It.card * Im.card +
    Ir.card * Is.card * (It.filter (fun n => ¬ good n)).card * Im.card +
    Ir.card * Is.card * It.card * (Im.filter (fun n => ¬ good n)).card := by
  let S1 := Ir.filter (fun n => ¬ good n) ×ˢ (Is ×ˢ (It ×ˢ Im))
  let S2 := Ir ×ˢ (Is.filter (fun n => ¬ good n) ×ˢ (It ×ˢ Im))
  let S3 := Ir ×ˢ (Is ×ˢ (It.filter (fun n => ¬ good n) ×ˢ Im))
  let S4 := Ir ×ˢ (Is ×ˢ (It ×ˢ Im.filter (fun n => ¬ good n)))
  have hsub : (Ir ×ˢ (Is ×ˢ (It ×ˢ Im))) \
      (Ir.filter good ×ˢ (Is.filter good ×ˢ (It.filter good ×ˢ Im.filter good))) ⊆
      S1 ∪ (S2 ∪ (S3 ∪ S4)) := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_filter,
      Finset.mem_union, S1, S2, S3, S4] at hu ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, hng⟩ := hu
    by_cases g1 : good u.1
    · by_cases g2 : good u.2.1
      · by_cases g3 : good u.2.2.1
        · by_cases g4 : good u.2.2.2
          · exact False.elim (hng ⟨⟨h1, g1⟩, ⟨h2, g2⟩, ⟨h3, g3⟩, ⟨h4, g4⟩⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, g4⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, ⟨h3, g3⟩, h4⟩))
      · exact Or.inr (Or.inl ⟨h1, ⟨h2, g2⟩, h3, h4⟩)
    · exact Or.inl ⟨⟨h1, g1⟩, h2, h3, h4⟩
  have hc1 : S1.card = (Ir.filter (fun n => ¬ good n)).card * Is.card * It.card * Im.card := by
    dsimp [S1]; simp only [Finset.card_product]; ring
  have hc2 : S2.card = Ir.card * (Is.filter (fun n => ¬ good n)).card * It.card * Im.card := by
    dsimp [S2]; simp only [Finset.card_product]; ring
  have hc3 : S3.card = Ir.card * Is.card * (It.filter (fun n => ¬ good n)).card * Im.card := by
    dsimp [S3]; simp only [Finset.card_product]; ring
  have hc4 : S4.card = Ir.card * Is.card * It.card * (Im.filter (fun n => ¬ good n)).card := by
    dsimp [S4]; simp only [Finset.card_product]; ring
  calc _ ≤ (S1 ∪ (S2 ∪ (S3 ∪ S4))).card := Finset.card_le_card hsub
    _ ≤ S1.card + (S2 ∪ (S3 ∪ S4)).card := Finset.card_union_le _ _
    _ ≤ S1.card + (S2.card + (S3 ∪ S4).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ S1.card + (S2.card + (S3.card + S4.card)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
    _ = (Ir.filter (fun n => ¬ good n)).card * Is.card * It.card * Im.card +
        Ir.card * (Is.filter (fun n => ¬ good n)).card * It.card * Im.card +
        Ir.card * Is.card * (It.filter (fun n => ¬ good n)).card * Im.card +
        Ir.card * Is.card * It.card * (Im.filter (fun n => ¬ good n)).card := by
        rw [hc1, hc2, hc3, hc4]; omega

private lemma mul4_le_mul4 {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (ha1 : 0 ≤ a₁) (hb1 : 0 ≤ b₁) (hc1 : 0 ≤ c₁) (hd1 : 0 ≤ d₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    a₁ * b₁ * c₁ * d₁ ≤ a₂ * b₂ * c₂ * d₂ := by
  have h1 : a₁ * b₁ ≤ a₂ * b₂ := mul_le_mul ha hb hb1 (le_trans ha1 ha)
  have h2 : a₁ * b₁ * c₁ ≤ a₂ * b₂ * c₂ := mul_le_mul h1 hc hc1 (le_trans (mul_nonneg ha1 hb1) h1)
  exact mul_le_mul h2 hd hd1 (le_trans (mul_nonneg (mul_nonneg ha1 hb1) hc1) h2)

private lemma filter_filter_comm {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (s.filter p).filter q = (s.filter q).filter p := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩

private lemma bad_box_card_le
    (Ir Is It Im : Finset ℕ) (good : ℕ → Prop) [DecidablePred good]
    (Br Bs Bt Bm : ℕ) (Q D : ℝ)
    (hD : 0 < D)
    (hBprod : (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) ≤ 2 * Q)
    (hIr : Ir ⊆ Finset.Icc 1 Br) (hIs : Is ⊆ Finset.Icc 1 Bs)
    (hIt : It ⊆ Finset.Icc 1 Bt) (hIm : Im ⊆ Finset.Icc 1 Bm)
    (hbr : ((Ir.filter (fun n => ¬ good n)).card : ℝ) ≤ (Br : ℝ) / D)
    (hbs : ((Is.filter (fun n => ¬ good n)).card : ℝ) ≤ (Bs : ℝ) / D)
    (hbt : ((It.filter (fun n => ¬ good n)).card : ℝ) ≤ (Bt : ℝ) / D)
    (hbm : ((Im.filter (fun n => ¬ good n)).card : ℝ) ≤ (Bm : ℝ) / D) :
    (((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))) \
      (Ir.filter good ×ˢ (Is.filter good ×ˢ (It.filter good ×ˢ Im.filter good)))).card : ℝ) ≤
      8 * Q / D := by
  have hcr : (Ir.card : ℝ) ≤ (Br : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hIr) (by rw [Nat.card_Icc]; omega)
  have hcs : (Is.card : ℝ) ≤ (Bs : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hIs) (by rw [Nat.card_Icc]; omega)
  have hct : (It.card : ℝ) ≤ (Bt : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hIt) (by rw [Nat.card_Icc]; omega)
  have hcm : (Im.card : ℝ) ≤ (Bm : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hIm) (by rw [Nat.card_Icc]; omega)
  have h1r : (((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))) \
      (Ir.filter good ×ˢ (Is.filter good ×ˢ (It.filter good ×ˢ Im.filter good)))).card : ℝ) ≤
      ((Ir.filter (fun n => ¬ good n)).card : ℝ) * (Is.card : ℝ) * (It.card : ℝ) * (Im.card : ℝ) +
      (Ir.card : ℝ) * ((Is.filter (fun n => ¬ good n)).card : ℝ) * (It.card : ℝ) * (Im.card : ℝ) +
      (Ir.card : ℝ) * (Is.card : ℝ) * ((It.filter (fun n => ¬ good n)).card : ℝ) * (Im.card : ℝ) +
      (Ir.card : ℝ) * (Is.card : ℝ) * (It.card : ℝ) * ((Im.filter (fun n => ¬ good n)).card : ℝ) := by
    exact_mod_cast card_sdiff_quad_filter_le Ir Is It Im good
  have t1 : ((Ir.filter (fun n => ¬ good n)).card : ℝ) * (Is.card : ℝ) * (It.card : ℝ) * (Im.card : ℝ) ≤
      ((Br : ℝ) / D) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) :=
    mul4_le_mul4 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hbr hcs hct hcm
  have t2 : (Ir.card : ℝ) * ((Is.filter (fun n => ¬ good n)).card : ℝ) * (It.card : ℝ) * (Im.card : ℝ) ≤
      (Br : ℝ) * ((Bs : ℝ) / D) * (Bt : ℝ) * (Bm : ℝ) :=
    mul4_le_mul4 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hcr hbs hct hcm
  have t3 : (Ir.card : ℝ) * (Is.card : ℝ) * ((It.filter (fun n => ¬ good n)).card : ℝ) * (Im.card : ℝ) ≤
      (Br : ℝ) * (Bs : ℝ) * ((Bt : ℝ) / D) * (Bm : ℝ) :=
    mul4_le_mul4 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hcr hcs hbt hcm
  have t4 : (Ir.card : ℝ) * (Is.card : ℝ) * (It.card : ℝ) * ((Im.filter (fun n => ¬ good n)).card : ℝ) ≤
      (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * ((Bm : ℝ) / D) :=
    mul4_le_mul4 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hcr hcs hct hbm
  have hsum_eq :
      ((Br : ℝ) / D) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) +
      (Br : ℝ) * ((Bs : ℝ) / D) * (Bt : ℝ) * (Bm : ℝ) +
      (Br : ℝ) * (Bs : ℝ) * ((Bt : ℝ) / D) * (Bm : ℝ) +
      (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * ((Bm : ℝ) / D) =
      4 * ((Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ)) / D := by ring
  have hsum4 : (((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))) \
      (Ir.filter good ×ˢ (Is.filter good ×ˢ (It.filter good ×ˢ Im.filter good)))).card : ℝ) ≤
      4 * ((Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ)) / D := by
    linarith only [h1r, t1, t2, t3, t4, hsum_eq]
  calc (((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))) \
        (Ir.filter good ×ˢ (Is.filter good ×ˢ (It.filter good ×ˢ Im.filter good)))).card : ℝ)
      ≤ 4 * ((Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ)) / D := hsum4
    _ ≤ 4 * (2 * Q) / D := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBprod (by norm_num)) hD.le
    _ = 8 * Q / D := by ring

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ C
    hr1 hr12 hr2 hs1 hs12 hs2 ht1 ht12 ht2 hm1 hm12 hm2 hC rough A
  let tau : ℕ → ℕ → ℕ :=
    Nat.rec (fun n => if n = 0 then 0 else 1) (fun _ prev n => ∑ d ∈ n.divisors, prev d)
  have htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1 := fun _ => rfl
  have htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := fun _ _ => rfl
  obtain ⟨B₂, A'₂, hh2⟩ := h2 r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂
    hr1 hr12 hr2 hs1 hs12 hs2 ht1 ht12 ht2 hm1 hm12 hm2 rough (A + 2)
  obtain ⟨B₃, A'₃, hh3⟩ := h3 r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂
    hr1 hr12 hr2 hs1 hs12 hs2 ht1 ht12 ht2 hm1 hm12 hm2 rough (A + 2)
  refine ⟨max B₂ B₃, max A'₂ A'₃, ?_⟩
  have h1_ev := h1 (2 * A + 30) (by omega)
  have hCpos : 0 < C := by linarith
  have hlog_big : ∀ᶠ x : ℝ in atTop, max 10 (max (4 * C) (2000 * C * 2 ^ 14)) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have hpow_r : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (1249 / 40000 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1249 / 40000)).eventually_ge_atTop 2
  have hpow_s : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (1247 / 80000 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1247 / 80000)).eventually_ge_atTop 2
  have hpow_m : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (293 / 625 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 293 / 625)).eventually_ge_atTop 2
  have hpow_mn : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (3 / 7 - 1 / 500 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 7 - 1 / 500)).eventually_ge_atTop 2
  have hpow_s_100 : ∀ᶠ x : ℝ in atTop, x ^ ((1 : ℝ) / 100) + 1 ≤ x ^ (1247 / 80000 : ℝ) := by
    have hdiff : (0 : ℝ) < 1247 / 80000 - (1 : ℝ) / 100 := by norm_num
    filter_upwards [(tendsto_rpow_atTop hdiff).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop 1,
      eventually_gt_atTop (1 : ℝ)] with x hd h100 hx1
    have hx0 : 0 < x := by linarith
    have hm : 2 * x ^ ((1 : ℝ) / 100) ≤ x ^ (1247 / 80000 : ℝ) := by
      calc 2 * x ^ ((1 : ℝ) / 100)
          ≤ x ^ (1247 / 80000 - (1 : ℝ) / 100) * x ^ ((1 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = x ^ (1247 / 80000 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
    linarith
  have hpow_m_x : ∀ᶠ x : ℝ in atTop, (9 / 8 : ℝ) * x ^ (293 / 625 : ℝ) ≤ 2 * x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hle : x ^ (293 / 625 : ℝ) ≤ x := by
      calc x ^ (293 / 625 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    linarith
  have hlog5x_le : ∀ᶠ x : ℝ in atTop, 1 + Real.log (5 * x) ≤ 2 * Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 + Real.log 5),
      eventually_gt_atTop (1 : ℝ)] with x hlog hx1
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  filter_upwards [h1_ev, hh2, hh3, hlog_big, hpow_r, hpow_s, hpow_m, hpow_mn,
    hpow_s_100, hpow_m_x, hlog5x_le, eventually_ge_atTop (4 : ℝ)] with
    x hx1 hx2 hx3 hlog_x hxr hxs hxm hxmn hxs100 hxmx hlog5x hx4
  have hx0 : 0 < x := by linarith
  have hx1_ge : 1 ≤ x := by linarith
  have hlog10 : 10 ≤ Real.log x := le_trans (le_max_left _ _) hlog_x
  have hlog4C : 4 * C ≤ Real.log x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_x
  have hlog_bigC : 2000 * C * 2 ^ 14 ≤ Real.log x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_x
  have hlog_pos : 0 < Real.log x := by linarith
  let z₀ := ⌊x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3)⌋₊
  let y₁ := ⌊x ^ ((1 : ℝ) / (4 * Real.log (Real.log x)))⌋₊
  let good (n : ℕ) := (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁
  let I0 (a b α : ℝ) := Finset.Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊
  let Ir := I0 r₁ r₂ (1249 / 40000)
  let Is := I0 s₁ s₂ (1247 / 80000)
  let It := I0 t₁ t₂ (1247 / 80000)
  let Im0 := I0 m₁ m₂ (293 / 625)
  let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
    (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
    (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
  -- Endpoints and box bounds
  let Br := ⌊r₂ * x ^ (1249 / 40000 : ℝ)⌋₊
  let Bs := ⌊s₂ * x ^ (1247 / 80000 : ℝ)⌋₊
  let Bt := ⌊t₂ * x ^ (1247 / 80000 : ℝ)⌋₊
  let Bm := ⌊m₂ * x ^ (293 / 625 : ℝ)⌋₊
  let Q := x ^ (332 / 625 : ℝ)
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hx0 _
  have hQ_ge1 : 1 ≤ Q := Real.one_le_rpow hx1_ge (by norm_num)
  have hBr_ge : x ^ ((1 : ℝ) / 100) ≤ (Br : ℝ) := by
    have h1 : x ^ (1247 / 80000 : ℝ) ≤ x ^ (1249 / 40000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1_ge (by norm_num)
    have h2 : x ^ (1249 / 40000 : ℝ) ≤ r₂ * x ^ (1249 / 40000 : ℝ) :=
      le_mul_of_one_le_left (by positivity) (by linarith only [hr1, hr12])
    have h3 : r₂ * x ^ (1249 / 40000 : ℝ) < (Br : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hxs100, h1, h2, h3]
  have hBs_ge : x ^ ((1 : ℝ) / 100) ≤ (Bs : ℝ) := by
    have h2 : x ^ (1247 / 80000 : ℝ) ≤ s₂ * x ^ (1247 / 80000 : ℝ) :=
      le_mul_of_one_le_left (by positivity) (by linarith only [hs1, hs12])
    have h3 : s₂ * x ^ (1247 / 80000 : ℝ) < (Bs : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hxs100, h2, h3]
  have hBt_ge : x ^ ((1 : ℝ) / 100) ≤ (Bt : ℝ) := by
    have h2 : x ^ (1247 / 80000 : ℝ) ≤ t₂ * x ^ (1247 / 80000 : ℝ) :=
      le_mul_of_one_le_left (by positivity) (by linarith only [ht1, ht12])
    have h3 : t₂ * x ^ (1247 / 80000 : ℝ) < (Bt : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hxs100, h2, h3]
  have hBm_ge : x ^ ((1 : ℝ) / 100) ≤ (Bm : ℝ) := by
    have h1 : x ^ (1247 / 80000 : ℝ) ≤ x ^ (293 / 625 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1_ge (by norm_num)
    have h2 : x ^ (293 / 625 : ℝ) ≤ m₂ * x ^ (293 / 625 : ℝ) :=
      le_mul_of_one_le_left (by positivity) (by linarith only [hm1, hm12])
    have h3 : m₂ * x ^ (293 / 625 : ℝ) < (Bm : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hxs100, h1, h2, h3]
  have hBr1 : 1 ≤ Br := Nat.le_floor (by nlinarith only [hr1, hr12, hxr])
  have hBs1 : 1 ≤ Bs := Nat.le_floor (by nlinarith only [hs1, hs12, hxs])
  have hBt1 : 1 ≤ Bt := Nat.le_floor (by nlinarith only [ht1, ht12, hxs])
  have hBm1 : 1 ≤ Bm := Nat.le_floor (by nlinarith only [hm1, hm12, hxm])
  have hr2_nn : 0 ≤ r₂ := by linarith only [hr1, hr12]
  have hs2_nn : 0 ≤ s₂ := by linarith only [hs1, hs12]
  have ht2_nn : 0 ≤ t₂ := by linarith only [ht1, ht12]
  have hm2_nn : 0 ≤ m₂ := by linarith only [hm1, hm12]
  have hBr_le_r : (Br : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ) :=
    le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hr2 (by positivity))
  have hBs_le_r : (Bs : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ) :=
    le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hs2 (by positivity))
  have hBt_le_r : (Bt : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ) :=
    le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right ht2 (by positivity))
  have hBm_le_r : (Bm : ℝ) ≤ (9 / 8 : ℝ) * x ^ (293 / 625 : ℝ) :=
    le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hm2 (by positivity))
  have hBr_le2x : (Br : ℝ) ≤ 2 * x := le_trans hBr_le_r (le_trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1_ge (by norm_num)) (by norm_num)) hxmx)
  have hBs_le2x : (Bs : ℝ) ≤ 2 * x := le_trans hBs_le_r (le_trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1_ge (by norm_num)) (by norm_num)) hxmx)
  have hBt_le2x : (Bt : ℝ) ≤ 2 * x := le_trans hBt_le_r (le_trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1_ge (by norm_num)) (by norm_num)) hxmx)
  have hBm_le2x : (Bm : ℝ) ≤ 2 * x := le_trans hBm_le_r hxmx
  have hpow_Q : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) = Q := by
    dsimp [Q]
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have hBprod_le : (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) ≤ 2 * Q := by
    have h1 : (Br : ℝ) * (Bs : ℝ) * (Bt : ℝ) * (Bm : ℝ) ≤
        ((9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)) * ((9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)) *
        ((9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)) * ((9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)) :=
      mul4_le_mul4 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        hBr_le_r hBs_le_r hBt_le_r hBm_le_r
    have h2 : ((9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)) * ((9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)) *
        ((9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)) * ((9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)) =
        (9 / 8 : ℝ) ^ 4 * Q := by rw [← hpow_Q]; ring
    have h98 : (9 / 8 : ℝ) ^ 4 ≤ 2 := by norm_num
    nlinarith only [h1, h2, h98, hQ_pos]
  have hIm_sub_Im0 : Im ⊆ Im0 := by
    dsimp [Im]; split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.Subset.rfl
  have hIr_sub : Ir ⊆ Finset.Icc 1 Br := fun r hr => by
    have h := Finset.mem_Ioc.mp hr
    have hlo : 1 ≤ ⌊r₁ * x ^ (1249 / 40000 : ℝ)⌋₊ := Nat.le_floor (by nlinarith only [hr1, hxr])
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hIs_sub : Is ⊆ Finset.Icc 1 Bs := fun s hs => by
    have h := Finset.mem_Ioc.mp hs
    have hlo : 1 ≤ ⌊s₁ * x ^ (1247 / 80000 : ℝ)⌋₊ := Nat.le_floor (by nlinarith only [hs1, hxs])
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hIt_sub : It ⊆ Finset.Icc 1 Bt := fun t ht => by
    have h := Finset.mem_Ioc.mp ht
    have hlo : 1 ≤ ⌊t₁ * x ^ (1247 / 80000 : ℝ)⌋₊ := Nat.le_floor (by nlinarith only [ht1, hxs])
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hIm_sub : Im ⊆ Finset.Icc 1 Bm := fun m hm => by
    have h := Finset.mem_Ioc.mp (hIm_sub_Im0 hm)
    have hlo : 1 ≤ ⌊m₁ * x ^ (293 / 625 : ℝ)⌋₊ := Nat.le_floor (by nlinarith only [hm1, hxm])
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hQ_lb : ∀ u ∈ box, Q ≤ (q u : ℝ) := by
    intro u hu
    have hu1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hu).1).1
    have hu2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1).1
    have hu3 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1).1
    have hu4 := (Finset.mem_Ioc.mp (hIm_sub_Im0 (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2)).1
    have h1 : x ^ (1249 / 40000 : ℝ) ≤ (u.1 : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) hr1) ((Nat.floor_lt (by positivity)).mp hu1).le
    have h2 : x ^ (1247 / 80000 : ℝ) ≤ (u.2.1 : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) hs1) ((Nat.floor_lt (by positivity)).mp hu2).le
    have h3 : x ^ (1247 / 80000 : ℝ) ≤ (u.2.2.1 : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) ht1) ((Nat.floor_lt (by positivity)).mp hu3).le
    have h4 : x ^ (293 / 625 : ℝ) ≤ (u.2.2.2 : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) hm1) ((Nat.floor_lt (by positivity)).mp hu4).le
    have hcast : (q u : ℝ) = (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) := by
      dsimp [q]; push_cast; ring
    rw [hcast, ← hpow_Q]
    exact mul4_le_mul4 (by positivity) (by positivity) (by positivity) (by positivity) h1 h2 h3 h4
  have hQ_ub : ∀ u ∈ box, (q u : ℝ) ≤ 2 * Q := by
    intro u hu
    have hu1 : (u.1 : ℝ) ≤ (Br : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hIr_sub (Finset.mem_product.mp hu).1)).2
    have hu2 : (u.2.1 : ℝ) ≤ (Bs : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hIs_sub (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1)).2
    have hu3 : (u.2.2.1 : ℝ) ≤ (Bt : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hIt_sub (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1)).2
    have hu4 : (u.2.2.2 : ℝ) ≤ (Bm : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hIm_sub (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2)).2
    have hcast : (q u : ℝ) = (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) := by
      dsimp [q]; push_cast; ring
    rw [hcast]
    exact le_trans (mul4_le_mul4 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hu1 hu2 hu3 hu4) hBprod_le
  -- Now prove the universal statement over M, M', N, N', α, β
  dsimp only
  intro M M' N N' α β hM hMM' hM'2M hN hNN' hN'2N hMN_le hα hβ hSW
  have hM1 : 1 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := le_trans hxmn hM
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
  have hN1 : 1 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := le_trans hxmn hN
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  -- Normalize α by C
  let α' : ℕ → ℝ := fun a => α a / C
  have hα' : ∀ a ∈ Finset.Ioc M M', |α' a| ≤ 1 := by
    intro a ha
    dsimp [α']
    rw [abs_div, abs_of_pos hCpos, div_le_one hCpos]
    exact hα a ha
  have hscale : ∀ S : Finset (ℕ × ℕ × ℕ × ℕ),
      ∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', α a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u =
      C * ∑ u ∈ S, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u := by
    intro S
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    dsimp [α']; field_simp
  -- Case 1: small product M' * N' <= x / (log x)^(A + 22)
  by_cases hMN_small : ((M' * N' : ℕ) : ℝ) ≤ x / Real.log x ^ (A + 22)
  · rw [hscale box, abs_mul, abs_of_pos hCpos]
    have hsp := small_product_bilinear_bound tau htau0 htaus Ir Is It Im Br Bs Bt Bm Q x hQ_pos hx1_ge
      hBr1 hBs1 hBt1 hBm1 hBr_le2x hBs_le2x hBt_le2x hBm_le2x (by linarith only [hBprod_le, hQ_pos])
      hIr_sub hIs_sub hIt_sub hIm_sub hQ_lb M M' N N' α' β hM1 hN1 hMM' hNN' hMN_le hα' hβ
    have hlog2x_le : 1 + Real.log (2 * x) ≤ 2 * Real.log x := by
      have : Real.log (2 * x) ≤ Real.log (5 * x) := Real.log_le_log (by linarith) (by linarith)
      linarith
    have hlog_nn : 0 ≤ 1 + Real.log (2 * x) := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * x)]
    have hpow14 : (1 + Real.log (2 * x)) ^ 14 ≤ 2 ^ 14 * Real.log x ^ 14 := by
      calc (1 + Real.log (2 * x)) ^ 14 ≤ (2 * Real.log x) ^ 14 := pow_le_pow_left₀ hlog_nn hlog2x_le 14
        _ = 2 ^ 14 * Real.log x ^ 14 := by ring
    calc C * |∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
        ≤ C * (5 * ((M' * N' : ℕ) : ℝ) * (1 + Real.log (2 * x)) ^ 14) := mul_le_mul_of_nonneg_left hsp hCpos.le
      _ ≤ C * (5 * (x / Real.log x ^ (A + 22)) * (2 ^ 14 * Real.log x ^ 14)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hMN_small (by norm_num)) hpow14
              (pow_nonneg hlog_nn 14) (by positivity))
            hCpos.le
      _ = (5 * C * 2 ^ 14 / Real.log x ^ 8) * (x / Real.log x ^ A) := by
          have hne : Real.log x ≠ 0 := hlog_pos.ne'
          have hpow_split : Real.log x ^ (A + 22) = Real.log x ^ A * Real.log x ^ 14 * Real.log x ^ 8 := by
            rw [← pow_add, ← pow_add]
          rw [hpow_split]; field_simp
      _ ≤ 1 * (x / Real.log x ^ A) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]
          have h8 : Real.log x ≤ Real.log x ^ 8 := le_self_pow₀ (by linarith only [hlog10]) (by norm_num)
          linarith only [h8, hlog_bigC, hCpos]
      _ = x / Real.log x ^ A := one_mul _
  · -- Case 2: large product x / (log x)^(A + 22) < M' * N' <= 2 * x
    push Not at hMN_small
    let box_good := Ir.filter good ×ˢ (Is.filter good ×ˢ (It.filter good ×ˢ Im.filter good))
    have hgood_sub : box_good ⊆ box :=
      Finset.product_subset_product (Finset.filter_subset _ _)
        (Finset.product_subset_product (Finset.filter_subset _ _)
          (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
    have hsplit_box :
        ∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u =
        (∑ u ∈ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u) +
        (∑ u ∈ box \ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hgood_sub]
    -- Part 2a: bound box \ box_good using H1 + modulus_small_set_bound
    have hbad_card : ((box \ box_good).card : ℝ) ≤ 8 * Q / Real.log x ^ (2 * A + 30) := by
      have hbad_sub : ∀ (J : Finset ℕ) (B : ℕ), J ⊆ Finset.Icc 1 B →
          (J.filter (fun n => ¬ good n)).card ≤
            ((Finset.Icc 1 B).filter (fun n => y₁ ≤ ∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p)).card := by
        intro J B hJB
        refine Finset.card_le_card (fun n hn => ?_)
        simp only [Finset.mem_filter, good, not_lt] at hn ⊢
        exact ⟨hJB hn.1, hn.2⟩
      exact bad_box_card_le Ir Is It Im good Br Bs Bt Bm Q (Real.log x ^ (2 * A + 30))
        (pow_pos hlog_pos _) hBprod_le hIr_sub hIs_sub hIt_sub hIm_sub
        (le_trans (by exact_mod_cast hbad_sub Ir Br hIr_sub) (hx1 Br hBr_ge hBr_le2x))
        (le_trans (by exact_mod_cast hbad_sub Is Bs hIs_sub) (hx1 Bs hBs_ge hBs_le2x))
        (le_trans (by exact_mod_cast hbad_sub It Bt hIt_sub) (hx1 Bt hBt_ge hBt_le2x))
        (le_trans (by exact_mod_cast hbad_sub Im Bm hIm_sub) (hx1 Bm hBm_ge hBm_le2x))
    have hbad_bound : C * |∑ u ∈ box \ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
        (1 / 2 : ℝ) * (x / Real.log x ^ A) := by
      have hmsb := modulus_small_set_bound tau htau0 htaus Ir Is It Im (box \ box_good) Br Bs Bt Bm Q x
        Finset.sdiff_subset hQ_ge1 (by linarith only [hx4]) hBr1 hBs1 hBt1 hBm1 hBr_le2x hBs_le2x hBt_le2x hBm_le2x
        (by linarith only [hBprod_le, hQ_pos]) hIr_sub hIs_sub hIt_sub hIm_sub hQ_lb hQ_ub M M' N N' α' β hM1 hN1 hMM' hNN' hMN_le hα' hβ
      have hsqrt_le : Real.sqrt (((box \ box_good).card : ℝ) / Q) ≤ 3 / Real.log x ^ (A + 15) := by
        have hdiv : ((box \ box_good).card : ℝ) / Q ≤ (3 / Real.log x ^ (A + 15)) ^ 2 := by
          have h1 : ((box \ box_good).card : ℝ) / Q ≤ 8 / Real.log x ^ (2 * A + 30) := by
            rw [div_le_iff₀ hQ_pos]
            calc ((box \ box_good).card : ℝ) ≤ 8 * Q / Real.log x ^ (2 * A + 30) := hbad_card
              _ = 8 / Real.log x ^ (2 * A + 30) * Q := by ring
          have h2 : (3 / Real.log x ^ (A + 15)) ^ 2 = 9 / Real.log x ^ (2 * A + 30) := by
            rw [div_pow, ← pow_mul, show (A + 15) * 2 = 2 * A + 30 by ring]; norm_num
          rw [h2]
          exact le_trans h1 (div_le_div_of_nonneg_right (by norm_num) (by positivity))
        calc Real.sqrt (((box \ box_good).card : ℝ) / Q)
            ≤ Real.sqrt ((3 / Real.log x ^ (A + 15)) ^ 2) := Real.sqrt_le_sqrt hdiv
          _ = 3 / Real.log x ^ (A + 15) := Real.sqrt_sq (by positivity)
      have hlog5_nn : 0 ≤ 1 + Real.log (5 * x) := by linarith only [Real.log_nonneg (by linarith only [hx4] : (1 : ℝ) ≤ 5 * x)]
      have hpow10 : (1 + Real.log (5 * x)) ^ 10 ≤ 2 ^ 10 * Real.log x ^ 10 := by
        calc (1 + Real.log (5 * x)) ^ 10 ≤ (2 * Real.log x) ^ 10 := pow_le_pow_left₀ hlog5_nn hlog5x 10
          _ = 2 ^ 10 * Real.log x ^ 10 := by ring
      calc C * |∑ u ∈ box \ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
          ≤ C * (12 * x * Real.sqrt (((box \ box_good).card : ℝ) / Q) * (1 + Real.log (5 * x)) ^ 10) :=
            mul_le_mul_of_nonneg_left hmsb hCpos.le
        _ ≤ C * (12 * x * (3 / Real.log x ^ (A + 15)) * (2 ^ 10 * Real.log x ^ 10)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hpow10
                (pow_nonneg hlog5_nn 10) (by positivity))
              hCpos.le
        _ = (36 * C * 2 ^ 10 / Real.log x ^ 5) * (x / Real.log x ^ A) := by
            have hne : Real.log x ≠ 0 := hlog_pos.ne'
            have hpow_split : Real.log x ^ (A + 15) = Real.log x ^ A * Real.log x ^ 10 * Real.log x ^ 5 := by
              rw [← pow_add, ← pow_add]
            rw [hpow_split]; field_simp; ring
        _ ≤ (1 / 2 : ℝ) * (x / Real.log x ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            have h5 : Real.log x ≤ Real.log x ^ 5 := le_self_pow₀ (by linarith only [hlog10]) (by norm_num)
            have h210 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 14 := by norm_num
            nlinarith only [h5, h210, hlog_bigC, hCpos]
    -- Part 2b: bound box_good via H2 (balanced) or H3 (unbalanced)
    have hbox_good_eq :
        box_good = (Ir.filter good) ×ˢ ((Is.filter good) ×ˢ ((It.filter good) ×ˢ
          (if rough then (Im0.filter good).filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)
           else Im0.filter good))) := by
      dsimp only [box_good, Im]
      refine congrArg (Ir.filter good ×ˢ ·)
        (congrArg (Is.filter good ×ˢ ·) (congrArg (It.filter good ×ˢ ·) ?_))
      cases rough
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        exact filter_filter_comm Im0 (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) good
    have hSW2 : ∀ (d r k : ℕ), 1 ≤ d → (d : ℝ) ≤ Real.log x ^ B₂ → Nat.Coprime r d →
        1 ≤ k → (k : ℝ) ≤ 2 * x →
        |(∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
          (k.divisors.card : ℝ) * (N' : ℝ) / Real.log x ^ A'₂ := by
      intro d r k hd1 hdB hrd hk1 hkx
      have hd_max : (d : ℝ) ≤ Real.log x ^ max B₂ B₃ :=
        le_trans hdB (pow_le_pow_right₀ (by linarith only [hlog10]) (le_max_left _ _))
      have hbase := hSW d r k hd1 hd_max hrd hk1 hkx
      refine le_trans hbase (div_le_div_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_pos hlog_pos A'₂) ?_)
      exact pow_le_pow_right₀ (by linarith only [hlog10]) (le_max_left _ _)
    have hSW3 : ∀ (d r k : ℕ), 1 ≤ d → (d : ℝ) ≤ Real.log x ^ B₃ → Nat.Coprime r d →
        1 ≤ k → (k : ℝ) ≤ 2 * x →
        |(∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
          (k.divisors.card : ℝ) * (N' : ℝ) / Real.log x ^ A'₃ := by
      intro d r k hd1 hdB hrd hk1 hkx
      have hd_max : (d : ℝ) ≤ Real.log x ^ max B₂ B₃ :=
        le_trans hdB (pow_le_pow_right₀ (by linarith only [hlog10]) (le_max_right _ _))
      have hbase := hSW d r k hd1 hd_max hrd hk1 hkx
      refine le_trans hbase (div_le_div_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_pos hlog_pos A'₃) ?_)
      exact pow_le_pow_right₀ (by linarith only [hlog10]) (le_max_right _ _)
    have hMN_small' : x / Real.log x ^ ((A + 2) + 20) < ((M' * N' : ℕ) : ℝ) := by
      rwa [show (A + 2) + 20 = A + 22 by omega]
    have hgood_bound_raw :
        |∑ u ∈ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
        x / Real.log x ^ (A + 2) := by
      rw [hbox_good_eq]
      by_cases hbal : x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ x ^ ((1 : ℝ) / 2)
      · exact hx2 M M' N N' α' β hM hMM' hM'2M hbal.1 hbal.2 hNN' hN'2N hMN_small' hMN_le hα' hβ hSW2
      · have hunbal : (N : ℝ) < x ^ (293 / 625 + 1 / 100000 : ℝ) ∨ x ^ ((1 : ℝ) / 2) < (N : ℝ) := by
          by_contra h
          push Not at h
          exact hbal h
        exact hx3 M M' N N' α' β hM hMM' hM'2M hN hNN' hN'2N hunbal hMN_small' hMN_le hα' hβ hSW3
    have hgood_bound :
        C * |∑ u ∈ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
        (1 / 2 : ℝ) * (x / Real.log x ^ A) := by
      calc C * |∑ u ∈ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u|
          ≤ C * (x / Real.log x ^ (A + 2)) := mul_le_mul_of_nonneg_left hgood_bound_raw hCpos.le
        _ = (C / Real.log x ^ 2) * (x / Real.log x ^ A) := by
            rw [pow_add, div_mul_eq_div_div]; ring
        _ ≤ (1 / 2 : ℝ) * (x / Real.log x ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            have hsq : Real.log x ≤ Real.log x ^ 2 := le_self_pow₀ (by linarith only [hlog10]) (by norm_num)
            linarith only [hsq, hlog4C, hCpos]
    rw [hscale box, abs_mul, abs_of_pos hCpos, hsplit_box]
    have htri2 := abs_add_le
      (∑ u ∈ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u)
      (∑ u ∈ box \ box_good, ∑ a ∈ Finset.Ioc M M', α' a * ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u)
    have hmul_tri := mul_le_mul_of_nonneg_left htri2 hCpos.le
    rw [mul_add] at hmul_tri
    linarith only [hmul_tri, hgood_bound, hbad_bound]

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
