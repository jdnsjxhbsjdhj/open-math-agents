import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the conditional multidimensional Maynard-Tao sieve and 1D Selberg
upper bound (`OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1.H3`)
into four independent components using the explicit Maynard-Tao sieve weights:

* `H1`: Prime Number Theorem on shifted dyadic intervals `(N + h, 2 * N + h]` uniformly
  for `0 <= h <= N`.
* `H2`: Unconditional asymptotic evaluation of the total sieve weight `S_1 = sum_{n in S} w(n)`
  via CRT counting, Maynard cross-coprimality decoupling, and multidimensional smooth
  sum-to-integral evaluation.
* `H3`: Conditional Bombieri-Vinogradov lower bound for the single-prime sieve sum
  `S_2^(a) = sum_{n in S, (n + h a).Prime} w(n)`, expressed directly in terms of the
  unshifted prime count in `(N + h a, 2 * N + h a]`.
* `H4`: Conditional Bombieri-Vinogradov + 1D Selberg upper bound for the same-block
  prime-pair sieve sum `S_3^(a, b) = sum_{n in S, (n + h a).Prime /\ (n + h b).Prime} w(n)`.

`main` combines the four estimates by taking `delta = min delta_3 delta_4`,
`A = max A_3 A_4`, and `eps = min 1 (min eps_2 (min eps_3 eps_4))`, using monotonicity
of the Bombieri-Vinogradov hypothesis in `delta` and `A`, the coprime totient identity
`phi(W * Z) / (W * Z) * (W / phi(W)) = phi(Z) / Z -> 1`, and `log floor(N^theta) / log N -> theta`.
-/

open Filter Real Finset MeasureTheory
open ArithmeticFunction (moebius)
open Nat (Coprime ModEq)
open scoped Topology BigOperators Classical

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1_H3_R1

/-- Hypothesis 1: Prime Number Theorem on shifted dyadic intervals `(N + h, 2N + h]`
uniformly for `0 <= h <= N`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h ≤ N →
    |(((Ioc (N + h) (2 * N + h)).filter Nat.Prime).card : ℝ) / ((N : ℝ) / log (N : ℝ)) - 1| ≤ η

/-- Hypothesis 2: Unconditional asymptotic for the total Maynard-Tao sieve weight `S_1`. -/
def H2 : Prop :=
  ∀ (K' : ℕ) (θ : ℝ) (F : (Fin (9 * (K' + 1)) → ℝ) → ℝ),
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let I := ∫ t : Fin (9 * (K' + 1)) → ℝ, (F t) ^ 2 ∂Measure.pi fun _ => μ
  0 < θ → θ < 1 / 4 → ContDiff ℝ (⊤ : ℕ∞) F → (∀ t, 0 ≤ F t) →
  (∀ σ : Equiv.Perm _, ∀ t, F (t ∘ σ) = F t) → (∀ t, (∀ i, 0 ≤ t i) → 1 ≤ ∑ i, t i → F t = 0) →
  0 < I → ∀ c η : ℝ, 0 < c → 0 < η →
  ∃ ε_max : ℝ, 0 < ε_max ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_max → ∀ᶠ N : ℕ in atTop,
  ∀ Z : ℕ, (Z = 1 ∨ Z.Prime ∧ c * log (log (N : ℝ)) ≤ Z) →
  let W := ∏ p ∈ (Iic ⌊ε * log (N : ℝ)⌋₊).filter fun p => p.Prime ∧ p ≠ Z, p
  let R := ⌊(N : ℝ) ^ θ⌋₊
  let D := (Fintype.piFinset fun _ : Fin (9 * (K' + 1)) => Icc 1 R).filter fun d =>
    (∏ i, d i) ≤ R ∧ Squarefree (∏ i, d i) ∧ Coprime (∏ i, d i) (W * Z)
  let lam d := if d ∈ D then (moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
    ∑ r ∈ D.filter fun r => ∀ i, d i ∣ r i, F (fun i => log (r i) / log R) / (∏ i, r i).totient else 0
  ∀ h : Fin 9 × Fin (K' + 1) → ℕ, h.Injective → (∀ a, h a ≤ N) →
  (∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ ε * log N) →
  ∀ v₀ : ℕ, (∀ a, Coprime (v₀ + h a) W) →
  let w n := (∑ d ∈ D.filter fun d => ∀ i, d i ∣ n + h (finProdFinEquiv.symm i), lam d) ^ 2
  let S := (Ioc N (2 * N)).filter (ModEq W · v₀)
  let M1 := ((N : ℝ) / W) * ((((W * Z).totient : ℝ) / (W * Z : ℕ) * log R) ^ (9 * (K' + 1))) * I
  |(∑ n ∈ S, w n) / M1 - 1| ≤ η

/-- Hypothesis 3: Conditional Bombieri-Vinogradov lower bound for each single-prime
sieve sum `S_2^(a)`. -/
def H3 : Prop :=
∀ (K' : ℕ) (θ : ℝ) (F : (Fin (9 * (K' + 1)) → ℝ) → ℝ),
let μ := volume.restrict (Set.Ici (0 : ℝ))
let J := ∫ t : Fin (9 * K' + 8) → ℝ, (∫ s, F (Fin.cons s t) ∂μ) ^ 2 ∂Measure.pi fun _ => μ
0 < θ → θ < 1/4 → ContDiff ℝ (⊤ : ℕ∞) F → (∀ t, 0 ≤ F t) →
(∀ σ : Equiv.Perm _, ∀ t, F (t ∘ σ) = F t) → (∀ t, (∀ i, 0 ≤ t i) → 1 ≤ ∑ i, t i → F t = 0) →
∀ c η : ℝ, 0 < c → 0 < η → ∃ δ A : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < A ∧
∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε_max : ℝ, 0 < ε_max ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_max → ∀ᶠ N : ℕ in atTop,
∀ Z : ℕ, (Z = 1 ∨ Z.Prime ∧ c * log (log N) ≤ Z) →
let P (x : ℕ) := (Ioc (N + x) (2 * N + x)).filter Nat.Prime
(∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ (N : ℝ) ^ ε₀ → Coprime W Z →
∀ x : ℕ, x ≤ N → ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Coprime (a d) (W * d)) →
∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ (1/2 - δ)⌋₊).filter (Coprime · (W * Z)),
|(((P x).filter (ModEq (W * d) · (a d))).card : ℝ) - ((P x).card : ℝ) / (W * d).totient| ≤
N / (W.totient * (log N) ^ A)) →
let W := ∏ p ∈ (Iic ⌊ε * log N⌋₊).filter fun p => p.Prime ∧ p ≠ Z, p
let R := ⌊(N : ℝ) ^ θ⌋₊
let D := (Fintype.piFinset fun _ : Fin (9 * (K' + 1)) => Icc 1 R).filter fun d =>
(∏ i, d i) ≤ R ∧ Squarefree (∏ i, d i) ∧ Coprime (∏ i, d i) (W * Z)
let lam d := if d ∈ D then (moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
∑ r ∈ D.filter fun r => ∀ i, d i ∣ r i, F (fun i => log (r i) / log R) / (∏ i, r i).totient else 0
∀ h : Fin 9 × Fin (K' + 1) → ℕ, h.Injective → (∀ a, h a ≤ N) →
(∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ ε * log N) →
∀ v₀ : ℕ, (∀ a, Coprime (v₀ + h a) W) →
let w n := (∑ d ∈ D.filter fun d => ∀ i, d i ∣ n + h (finProdFinEquiv.symm i), lam d) ^ 2
let S := (Ioc N (2 * N)).filter (ModEq W · v₀)
let L := (((W * Z).totient : ℝ) / (W * Z : ℕ) * log R) ^ (9 * (K' + 1) + 1)
∀ a, ((P (h a)).card : ℝ) / W.totient * L * J - η * (N / (W.totient * log N)) * L ≤
∑ n ∈ S, if (n + h a).Prime then w n else 0

/-- Hypothesis 4: Conditional Bombieri-Vinogradov + 1D Selberg upper bound for each
same-block prime-pair sieve sum `S_3^(a, b)`. -/
def H4 : Prop :=
∀ (K' : ℕ) (θ : ℝ) (F : (Fin (9 * (K' + 1)) → ℝ) → ℝ),
let μ := volume.restrict (Set.Ici (0 : ℝ))
let K := ∫ t : Fin (9 * K' + 7) → ℝ,
(∫ s₁, ∫ s₂, F (Fin.cons s₁ (Fin.cons s₂ t)) ∂μ ∂μ) ^ 2 ∂Measure.pi fun _ => μ
0 < θ → θ < 1/4 → ContDiff ℝ (⊤ : ℕ∞) F → (∀ t, 0 ≤ F t) →
(∀ σ : Equiv.Perm _, ∀ t, F (t ∘ σ) = F t) → (∀ t, (∀ i, 0 ≤ t i) → 1 ≤ ∑ i, t i → F t = 0) →
∀ c η : ℝ, 0 < c → 0 < η → ∃ δ A : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < A ∧
∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε_max : ℝ, 0 < ε_max ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_max → ∀ᶠ N : ℕ in atTop,
∀ Z : ℕ, (Z = 1 ∨ Z.Prime ∧ c * log (log N) ≤ Z) →
let P (x : ℕ) := (Ioc (N + x) (2 * N + x)).filter Nat.Prime
(∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ (N : ℝ) ^ ε₀ → Coprime W Z →
∀ x : ℕ, x ≤ N → ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Coprime (a d) (W * d)) →
∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ (1/2 - δ)⌋₊).filter (Coprime · (W * Z)),
|(((P x).filter (ModEq (W * d) · (a d))).card : ℝ) - ((P x).card : ℝ) / (W * d).totient| ≤
N / (W.totient * (log N) ^ A)) →
let W := ∏ p ∈ (Iic ⌊ε * log N⌋₊).filter fun p => p.Prime ∧ p ≠ Z, p
let R := ⌊(N : ℝ) ^ θ⌋₊
let D := (Fintype.piFinset fun _ : Fin (9 * (K' + 1)) => Icc 1 R).filter fun d =>
(∏ i, d i) ≤ R ∧ Squarefree (∏ i, d i) ∧ Coprime (∏ i, d i) (W * Z)
let lam d := if d ∈ D then (moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
∑ r ∈ D.filter fun r => ∀ i, d i ∣ r i, F (fun i => log (r i) / log R) / (∏ i, r i).totient else 0
∀ h : Fin 9 × Fin (K' + 1) → ℕ, h.Injective → (∀ a, h a ≤ N) →
(∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ ε * log N) →
∀ v₀ : ℕ, (∀ a, Coprime (v₀ + h a) W) →
let w n := (∑ d ∈ D.filter fun d => ∀ i, d i ∣ n + h (finProdFinEquiv.symm i), lam d) ^ 2
let S := (Ioc N (2 * N)).filter (ModEq W · v₀)
let L := (((W * Z).totient : ℝ) / (W * Z : ℕ) * log R) ^ (9 * (K' + 1) + 1)
∀ a b, a.1 = b.1 → a.2 < b.2 →
(∑ n ∈ S, if (n + h a).Prime ∧ (n + h b).Prime then w n else 0) ≤
((P (h a)).card : ℝ) / W.totient * L * (θ / (1/4 - θ) * K) + η * (N / (W.totient * log N)) * L

section Helpers

private lemma smallProd_pos (ε : ℝ) (N Z : ℕ) :
    0 < ∏ p ∈ (Iic ⌊ε * log (N : ℝ)⌋₊).filter (fun p => p.Prime ∧ p ≠ Z), p :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.1.pos

private lemma smallProd_coprime (ε : ℝ) (N Z : ℕ) (hZ : Z = 1 ∨ Z.Prime) :
    Coprime (∏ p ∈ (Iic ⌊ε * log (N : ℝ)⌋₊).filter (fun p => p.Prime ∧ p ≠ Z), p) Z := by
  rcases hZ with rfl | hZp
  · exact Nat.coprime_one_right _
  · refine Nat.Coprime.prod_left fun p hp => ?_
    have hmem := (Finset.mem_filter.mp hp).2
    exact (Nat.coprime_primes hmem.1 hZp).mpr hmem.2

private lemma totient_ratio_ge (Z : ℕ) (c L : ℝ) (hc : 0 < c) (hL : 0 < L)
    (hZ : Z = 1 ∨ (Z.Prime ∧ c * L ≤ (Z : ℝ))) :
    1 - 1 / (c * L) ≤ (Z.totient : ℝ) / (Z : ℝ) := by
  rcases hZ with rfl | ⟨hZp, hZge⟩
  · simp only [Nat.totient_one, Nat.cast_one, div_one]
    have hpos : 0 < 1 / (c * L) := by positivity
    linarith
  · rw [Nat.totient_prime hZp, Nat.cast_sub (Nat.Prime.one_lt hZp).le, Nat.cast_one, sub_div,
      div_self (by exact_mod_cast Nat.Prime.ne_zero hZp : (Z : ℝ) ≠ 0)]
    have hinv : 1 / (Z : ℝ) ≤ 1 / (c * L) :=
      one_div_le_one_div_of_le (mul_pos hc hL) hZge
    linarith

private lemma totient_ratio_le_one (Z : ℕ) (hZ : 0 < Z) :
    (Z.totient : ℝ) / (Z : ℝ) ≤ 1 := by
  have hle : (Z.totient : ℝ) ≤ (Z : ℝ) := by exact_mod_cast Nat.totient_le Z
  exact (div_le_one (by exact_mod_cast hZ : (0 : ℝ) < Z)).mpr hle

private lemma log_floor_rpow_ratio {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun N : ℕ => log (⌊(N : ℝ) ^ θ⌋₊ : ℝ) / log (N : ℝ)) atTop (𝓝 θ) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun N : ℕ => (N : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun N : ℕ => θ - log 2 / log (N : ℝ)) atTop (𝓝 θ) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := θ)).sub (tendsto_const_nhds.div_atTop hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hrpow.eventually_ge_atTop (2 : ℝ), eventually_ge_atTop 2] with N hN2 hNge2
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < log (N : ℝ) := log_pos hN1
    have hfl : (N : ℝ) ^ θ / 2 ≤ (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := by
      have h1 : (N : ℝ) ^ θ - 1 < (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hlog_le : log ((N : ℝ) ^ θ / 2) ≤ log (⌊(N : ℝ) ^ θ⌋₊ : ℝ) :=
      log_le_log (by positivity) hfl
    rw [log_div (by positivity) (by norm_num), log_rpow (by linarith : (0 : ℝ) < N)] at hlog_le
    rw [le_div_iff₀ hlogN, sub_mul, div_mul_cancel₀ _ hlogN.ne']
    linarith
  · filter_upwards [hrpow.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop 2] with N hN1' hNge2
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < log (N : ℝ) := log_pos hN1
    have hfl_pos : (0 : ℝ) < (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := by
      have h1 : 1 ≤ ⌊(N : ℝ) ^ θ⌋₊ := Nat.le_floor (by simpa using hN1')
      exact_mod_cast (by omega : 0 < ⌊(N : ℝ) ^ θ⌋₊)
    have hfl_le : (⌊(N : ℝ) ^ θ⌋₊ : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
    have hlog_le : log (⌊(N : ℝ) ^ θ⌋₊ : ℝ) ≤ log ((N : ℝ) ^ θ) :=
      log_le_log hfl_pos hfl_le
    rw [log_rpow (by linarith : (0 : ℝ) < N)] at hlog_le
    exact (div_le_iff₀ hlogN).mpr (by linarith)

private lemma bv_mono {N Z : ℕ} {δ₁ δ₂ A₁ A₂ ε₀ : ℝ}
    (hδ : δ₁ ≤ δ₂) (hA : A₂ ≤ A₁) (hN3 : 3 ≤ N)
    (hBV : ∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ (N : ℝ) ^ ε₀ → Coprime W Z →
      ∀ h ≤ N, ∀ a : ℕ → ℕ, (∀ d, 1 ≤ d → Coprime (a d) (W * d)) →
        ∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ (1 / 2 - δ₁)⌋₊).filter (Coprime · (W * Z)),
          |(((Ioc (N + h) (2 * N + h)).filter (fun p => p.Prime ∧ ModEq (W * d) p (a d))).card : ℝ) -
            (((Ioc (N + h) (2 * N + h)).filter Nat.Prime).card : ℝ) / (W * d).totient| ≤
          N / (W.totient * (log N) ^ A₁)) :
    ∀ W : ℕ, 1 ≤ W → (W : ℝ) ≤ (N : ℝ) ^ ε₀ → Coprime W Z →
      ∀ x : ℕ, x ≤ N → ∀ a : ℕ → ℕ, (∀ d : ℕ, 1 ≤ d → Coprime (a d) (W * d)) →
        ∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ (1 / 2 - δ₂)⌋₊).filter (Coprime · (W * Z)),
          |(((((Ioc (N + x) (2 * N + x)).filter Nat.Prime).filter (ModEq (W * d) · (a d)))).card : ℝ) -
            (((Ioc (N + x) (2 * N + x)).filter Nat.Prime).card : ℝ) / (W * d).totient| ≤
          N / (W.totient * (log N) ^ A₂) := by
  intro W hW1 hWle hWZ x hx a ha
  have hsub :
      (Icc 1 ⌊(N : ℝ) ^ (1 / 2 - δ₂)⌋₊).filter (Coprime · (W * Z)) ⊆
      (Icc 1 ⌊(N : ℝ) ^ (1 / 2 - δ₁)⌋₊).filter (Coprime · (W * Z)) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    refine ⟨⟨hd.1.1, hd.1.2.trans ?_⟩, hd.2⟩
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith))
  have hfilt : ∀ d, ((Ioc (N + x) (2 * N + x)).filter Nat.Prime).filter (ModEq (W * d) · (a d)) =
      (Ioc (N + x) (2 * N + x)).filter (fun p => p.Prime ∧ ModEq (W * d) p (a d)) := by
    intro d; rw [Finset.filter_filter]
  simp_rw [hfilt]
  have hsum_le :
      ∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ (1 / 2 - δ₂)⌋₊).filter (Coprime · (W * Z)),
        |(((Ioc (N + x) (2 * N + x)).filter (fun p => p.Prime ∧ ModEq (W * d) p (a d))).card : ℝ) -
          (((Ioc (N + x) (2 * N + x)).filter Nat.Prime).card : ℝ) / (W * d).totient| ≤
      ∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ (1 / 2 - δ₁)⌋₊).filter (Coprime · (W * Z)),
        |(((Ioc (N + x) (2 * N + x)).filter (fun p => p.Prime ∧ ModEq (W * d) p (a d))).card : ℝ) -
          (((Ioc (N + x) (2 * N + x)).filter Nat.Prime).card : ℝ) / (W * d).totient| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hlog_ge1 : 1 ≤ log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < N))]
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  have hrpow_le : (log (N : ℝ)) ^ A₂ ≤ (log (N : ℝ)) ^ A₁ :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 hA
  have hphi_pos : (0 : ℝ) < (W.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < W)
  have hpow2_pos : 0 < (log (N : ℝ)) ^ A₂ := Real.rpow_pos_of_pos (by linarith) A₂
  have hdiv_le : (N : ℝ) / ((W.totient : ℝ) * (log (N : ℝ)) ^ A₁) ≤
      (N : ℝ) / ((W.totient : ℝ) * (log (N : ℝ)) ^ A₂) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hphi_pos hpow2_pos)
      (mul_le_mul_of_nonneg_left hrpow_le hphi_pos.le)
  exact (hsum_le.trans (hBV W hW1 hWle hWZ x hx a ha)).trans hdiv_le

private lemma s2_combine {θ I J τ η α M1 S1 Pa L Wphi N logN S2 : ℝ}
    (hθ0 : 0 < θ) (hIpos : 0 < I) (hJnn : 0 ≤ J) (hτpos : 0 < τ) (hτ18 : τ ≤ 1 / 8)
    (hη_ctrl : (4 * (θ * (J / I)) + 2 * (θ / I)) * τ ≤ η)
    (hα_pos : 0 < α) (hα_le : α ≤ θ) (hα_ge : (1 - τ) ^ 2 * θ ≤ α)
    (hM1pos : 0 < M1) (hS1_lo : (1 - τ) * M1 ≤ S1) (hS1_hi : S1 ≤ (1 + τ) * M1)
    (hWphi : 0 < Wphi) (hNpos : 0 < N) (hlogN : 0 < logN) (hLnn : 0 ≤ L)
    (hNL_eq : (N / (Wphi * logN)) * L = (α / I) * M1)
    (hPa_lo : (1 - τ) * (N / logN) ≤ Pa)
    (hS2_raw : (Pa / Wphi) * L * J - τ * (N / (Wphi * logN)) * L ≤ S2) :
    (θ * (J / I) - η) * S1 ≤ S2 := by
  have hS1_pos : 0 < S1 := lt_of_lt_of_le (mul_pos (by linarith) hM1pos) hS1_lo
  have h1 : (1 - τ) * (N / (Wphi * logN)) ≤ Pa / Wphi := by
    have h2 := div_le_div_of_nonneg_right hPa_lo hWphi.le
    have h3 : (1 - τ) * (N / logN) / Wphi = (1 - τ) * (N / (Wphi * logN)) := by
      field_simp [hWphi.ne', hlogN.ne']
    linarith
  have hPa_div : (1 - τ) * ((N / (Wphi * logN)) * L) * J ≤ (Pa / Wphi) * L * J := by
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg hLnn hJnn)
    have hL1 : (1 - τ) * (N / (Wphi * logN)) * (L * J) = (1 - τ) * ((N / (Wphi * logN)) * L) * J := by ring
    have hR1 : Pa / Wphi * (L * J) = (Pa / Wphi) * L * J := by ring
    linarith
  have hS2_step : (α / I) * M1 * ((1 - τ) * J - τ) ≤ S2 := by
    have hrew : (1 - τ) * ((N / (Wphi * logN)) * L) * J - τ * (N / (Wphi * logN)) * L =
        (α / I) * M1 * ((1 - τ) * J - τ) := by
      rw [show τ * (N / (Wphi * logN)) * L = τ * ((N / (Wphi * logN)) * L) by ring, hNL_eq]; ring
    linarith
  have hM1_ge : S1 / (1 + τ) ≤ M1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hM1_le : M1 ≤ S1 / (1 - τ) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hterm1 : ((1 - τ) ^ 3 / (1 + τ)) * (θ * (J / I)) * S1 ≤ (α / I) * M1 * ((1 - τ) * J) := by
    have h1a : (1 - τ) ^ 3 * θ ≤ α * (1 - τ) := by
      have hmul := mul_le_mul_of_nonneg_right hα_ge (show 0 ≤ 1 - τ by linarith)
      have heq : (1 - τ) ^ 2 * θ * (1 - τ) = (1 - τ) ^ 3 * θ := by ring
      linarith
    have h2a : (1 - τ) ^ 3 * θ * (J / I) ≤ (α / I) * ((1 - τ) * J) := by
      have hmul := mul_le_mul_of_nonneg_right h1a (div_nonneg hJnn hIpos.le)
      have heq : α * (1 - τ) * (J / I) = (α / I) * ((1 - τ) * J) := by ring
      linarith
    have h3a := mul_le_mul h2a hM1_ge (div_nonneg hS1_pos.le (by linarith))
      (mul_nonneg (div_nonneg hα_pos.le hIpos.le) (mul_nonneg (by linarith) hJnn))
    have hL1 : ((1 - τ) ^ 3 * θ * (J / I)) * (S1 / (1 + τ)) =
        ((1 - τ) ^ 3 / (1 + τ)) * (θ * (J / I)) * S1 := by ring
    have hR1 : ((α / I) * ((1 - τ) * J)) * M1 = (α / I) * M1 * ((1 - τ) * J) := by ring
    linarith
  have hterm2 : (α / I) * M1 * τ ≤ (τ / (1 - τ)) * (θ / I) * S1 := by
    have h2a := mul_le_mul (div_le_div_of_nonneg_right hα_le hIpos.le) hM1_le hM1pos.le
      (div_nonneg hθ0.le hIpos.le)
    have h3a := mul_le_mul_of_nonneg_right h2a hτpos.le
    have hR1 : (θ / I) * (S1 / (1 - τ)) * τ = (τ / (1 - τ)) * (θ / I) * S1 := by ring
    linarith
  have hcoef_gap : θ * (J / I) - η ≤
      ((1 - τ) ^ 3 / (1 + τ)) * (θ * (J / I)) - (τ / (1 - τ)) * (θ / I) := by
    have hfrac1 : 1 - 4 * τ ≤ (1 - τ) ^ 3 / (1 + τ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg τ]
    have hfrac2 : τ / (1 - τ) ≤ 2 * τ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right hfrac1 (mul_nonneg hθ0.le (div_nonneg hJnn hIpos.le))
    have h5 := mul_le_mul_of_nonneg_right hfrac2 (div_nonneg hθ0.le hIpos.le)
    have h4' : (1 - 4 * τ) * (θ * (J / I)) = θ * (J / I) - 4 * (θ * (J / I)) * τ := by ring
    have h5' : (2 * τ) * (θ / I) = 2 * (θ / I) * τ := by ring
    have h6' : (4 * (θ * (J / I)) + 2 * (θ / I)) * τ = 4 * (θ * (J / I)) * τ + 2 * (θ / I) * τ := by ring
    linarith
  have hmul_S1 := mul_le_mul_of_nonneg_right hcoef_gap hS1_pos.le
  have hdist1 : (α / I) * M1 * ((1 - τ) * J - τ) =
      (α / I) * M1 * ((1 - τ) * J) - (α / I) * M1 * τ := by ring
  have hdist2 : (((1 - τ) ^ 3 / (1 + τ)) * (θ * (J / I)) - (τ / (1 - τ)) * (θ / I)) * S1 =
      ((1 - τ) ^ 3 / (1 + τ)) * (θ * (J / I)) * S1 - (τ / (1 - τ)) * (θ / I) * S1 := by ring
  linarith

private lemma s3_combine {θ I K τ η α M1 S1 Pa L Wphi N logN S3 : ℝ}
    (hθ0 : 0 < θ) (hθ14 : θ < 1 / 4) (hIpos : 0 < I) (hKnn : 0 ≤ K) (hτpos : 0 < τ) (hτ18 : τ ≤ 1 / 8)
    (hη_ctrl : (4 * (θ ^ 2 / (1 / 4 - θ) * (K / I)) + 2 * (θ / I)) * τ ≤ η)
    (hα_le : α ≤ θ) (hM1pos : 0 < M1) (hS1_lo : (1 - τ) * M1 ≤ S1)
    (hWphi : 0 < Wphi) (hNpos : 0 < N) (hlogN : 0 < logN) (hLnn : 0 ≤ L)
    (hNL_eq : (N / (Wphi * logN)) * L = (α / I) * M1)
    (hPa_hi : Pa ≤ (1 + τ) * (N / logN))
    (hS3_raw : S3 ≤ (Pa / Wphi) * L * (θ / (1 / 4 - θ) * K) + τ * (N / (Wphi * logN)) * L) :
    S3 ≤ (θ ^ 2 / (1 / 4 - θ) * (K / I) + η) * S1 := by
  have h14θ : 0 < 1 / 4 - θ := by linarith
  have hS1_pos : 0 < S1 := lt_of_lt_of_le (mul_pos (by linarith) hM1pos) hS1_lo
  have h1 : Pa / Wphi ≤ (1 + τ) * (N / (Wphi * logN)) := by
    have h2 := div_le_div_of_nonneg_right hPa_hi hWphi.le
    have h3 : (1 + τ) * (N / logN) / Wphi = (1 + τ) * (N / (Wphi * logN)) := by
      field_simp [hWphi.ne', hlogN.ne']
    linarith
  have hPa_div : (Pa / Wphi) * L * (θ / (1 / 4 - θ) * K) ≤
      (1 + τ) * ((N / (Wphi * logN)) * L) * (θ / (1 / 4 - θ) * K) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg hLnn (mul_nonneg (div_nonneg hθ0.le h14θ.le) hKnn))
    have hL1 : Pa / Wphi * (L * (θ / (1 / 4 - θ) * K)) = (Pa / Wphi) * L * (θ / (1 / 4 - θ) * K) := by ring
    have hR1 : (1 + τ) * (N / (Wphi * logN)) * (L * (θ / (1 / 4 - θ) * K)) =
        (1 + τ) * ((N / (Wphi * logN)) * L) * (θ / (1 / 4 - θ) * K) := by ring
    linarith
  have hS3_step : S3 ≤ (α / I) * M1 * ((1 + τ) * (θ / (1 / 4 - θ) * K) + τ) := by
    have hrew : (1 + τ) * ((N / (Wphi * logN)) * L) * (θ / (1 / 4 - θ) * K) +
        τ * (N / (Wphi * logN)) * L = (α / I) * M1 * ((1 + τ) * (θ / (1 / 4 - θ) * K) + τ) := by
      rw [show τ * (N / (Wphi * logN)) * L = τ * ((N / (Wphi * logN)) * L) by ring, hNL_eq]; ring
    linarith
  have hM1_le : M1 ≤ S1 / (1 - τ) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hfactor_le : (α / I) * M1 ≤ (θ / I) * (S1 / (1 - τ)) :=
    mul_le_mul (div_le_div_of_nonneg_right hα_le hIpos.le) hM1_le hM1pos.le (div_nonneg hθ0.le hIpos.le)
  have hbr_nn : 0 ≤ (1 + τ) * (θ / (1 / 4 - θ) * K) + τ := by
    have h1a : 0 ≤ (1 + τ) * (θ / (1 / 4 - θ) * K) :=
      mul_nonneg (by linarith) (mul_nonneg (div_nonneg hθ0.le h14θ.le) hKnn)
    linarith
  have hS3_ub1 :
      (α / I) * M1 * ((1 + τ) * (θ / (1 / 4 - θ) * K) + τ) ≤
      (((1 + τ) / (1 - τ)) * (θ ^ 2 / (1 / 4 - θ) * (K / I)) + (τ / (1 - τ)) * (θ / I)) * S1 := by
    have hmul := mul_le_mul_of_nonneg_right hfactor_le hbr_nn
    have hrew : (θ / I) * (S1 / (1 - τ)) * ((1 + τ) * (θ / (1 / 4 - θ) * K) + τ) =
        (((1 + τ) / (1 - τ)) * (θ ^ 2 / (1 / 4 - θ) * (K / I)) + (τ / (1 - τ)) * (θ / I)) * S1 := by
      ring
    linarith
  have hcoef_ub :
      ((1 + τ) / (1 - τ)) * (θ ^ 2 / (1 / 4 - θ) * (K / I)) + (τ / (1 - τ)) * (θ / I) ≤
      θ ^ 2 / (1 / 4 - θ) * (K / I) + η := by
    have hfrac1 : (1 + τ) / (1 - τ) ≤ 1 + 4 * τ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hfrac2 : τ / (1 - τ) ≤ 2 * τ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right hfrac1
      (mul_nonneg (div_nonneg (sq_nonneg θ) h14θ.le) (div_nonneg hKnn hIpos.le))
    have h5 := mul_le_mul_of_nonneg_right hfrac2 (div_nonneg hθ0.le hIpos.le)
    have h4' : (1 + 4 * τ) * (θ ^ 2 / (1 / 4 - θ) * (K / I)) =
        θ ^ 2 / (1 / 4 - θ) * (K / I) + 4 * (θ ^ 2 / (1 / 4 - θ) * (K / I)) * τ := by ring
    have h5' : (2 * τ) * (θ / I) = 2 * (θ / I) * τ := by ring
    have h6' : (4 * (θ ^ 2 / (1 / 4 - θ) * (K / I)) + 2 * (θ / I)) * τ =
        4 * (θ ^ 2 / (1 / 4 - θ) * (K / I)) * τ + 2 * (θ / I) * τ := by ring
    linarith
  have hmul_S1 := mul_le_mul_of_nonneg_right hcoef_ub hS1_pos.le
  linarith

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1.H3 := by
  intro hPNT hS1 hS2 hS3
  intro K' θ F μ I J K hθ0 hθ14 hFsmooth hFnn hFsym hFsupp hIpos c η hc hη
  have hJnn : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hKnn : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have h14θ : 0 < 1 / 4 - θ := by linarith
  set B : ℝ := 1 + θ * (J / I) + (θ ^ 2 / (1 / 4 - θ)) * (K / I) + θ / I
  have hBpos : 0 < B := by
    have h1 : 0 ≤ θ * (J / I) := mul_nonneg hθ0.le (div_nonneg hJnn hIpos.le)
    have h2 : 0 ≤ (θ ^ 2 / (1 / 4 - θ)) * (K / I) :=
      mul_nonneg (div_nonneg (sq_nonneg θ) h14θ.le) (div_nonneg hKnn hIpos.le)
    have h3 : 0 ≤ θ / I := div_nonneg hθ0.le hIpos.le
    dsimp only [B]; linarith
  set τ : ℝ := min (1 / 8) (η / (16 * B))
  have hτpos : 0 < τ := lt_min (by norm_num) (div_pos hη (by linarith))
  have hτ18 : τ ≤ 1 / 8 := min_le_left _ _
  have hτB : 16 * B * τ ≤ η := by
    have hle : τ ≤ η / (16 * B) := min_le_right _ _
    have := (le_div_iff₀ (show 0 < 16 * B by linarith)).mp hle
    linarith
  have hη2 : (4 * (θ * (J / I)) + 2 * (θ / I)) * τ ≤ η := by
    have h1 : 4 * (θ * (J / I)) + 2 * (θ / I) ≤ 16 * B := by
      have hKterm : 0 ≤ (θ ^ 2 / (1 / 4 - θ)) * (K / I) :=
        mul_nonneg (div_nonneg (sq_nonneg θ) h14θ.le) (div_nonneg hKnn hIpos.le)
      have hJterm : 0 ≤ θ * (J / I) := mul_nonneg hθ0.le (div_nonneg hJnn hIpos.le)
      have hθI : 0 ≤ θ / I := div_nonneg hθ0.le hIpos.le
      dsimp only [B]; linarith
    exact (mul_le_mul_of_nonneg_right h1 hτpos.le).trans hτB
  have hη3 : (4 * (θ ^ 2 / (1 / 4 - θ) * (K / I)) + 2 * (θ / I)) * τ ≤ η := by
    have h1 : 4 * (θ ^ 2 / (1 / 4 - θ) * (K / I)) + 2 * (θ / I) ≤ 16 * B := by
      have hKterm : 0 ≤ (θ ^ 2 / (1 / 4 - θ)) * (K / I) :=
        mul_nonneg (div_nonneg (sq_nonneg θ) h14θ.le) (div_nonneg hKnn hIpos.le)
      have hJterm : 0 ≤ θ * (J / I) := mul_nonneg hθ0.le (div_nonneg hJnn hIpos.le)
      have hθI : 0 ≤ θ / I := div_nonneg hθ0.le hIpos.le
      dsimp only [B]; linarith
    exact (mul_le_mul_of_nonneg_right h1 hτpos.le).trans hτB
  obtain ⟨δ₃, A₃, hδ₃0, hδ₃12, hA₃0, hS2'⟩ :=
    hS2 K' θ F hθ0 hθ14 hFsmooth hFnn hFsym hFsupp c τ hc hτpos
  obtain ⟨δ₄, A₄, hδ₄0, hδ₄12, hA₄0, hS3'⟩ :=
    hS3 K' θ F hθ0 hθ14 hFsmooth hFnn hFsym hFsupp c τ hc hτpos
  refine ⟨min δ₃ δ₄, max A₃ A₄, lt_min hδ₃0 hδ₄0, (min_le_left _ _).trans_lt hδ₃12,
    lt_max_of_lt_left hA₃0, ?_⟩
  intro ε₀ hε₀
  obtain ⟨ε₂, hε₂, hS1'⟩ :=
    hS1 K' θ F hθ0 hθ14 hFsmooth hFnn hFsym hFsupp hIpos c τ hc hτpos
  obtain ⟨ε₃, hε₃, hS2''⟩ := hS2' ε₀ hε₀
  obtain ⟨ε₄, hε₄, hS3''⟩ := hS3' ε₀ hε₀
  set ε : ℝ := min 1 (min ε₂ (min ε₃ ε₄))
  have hεpos : 0 < ε := lt_min (by norm_num) (lt_min hε₂ (lt_min hε₃ hε₄))
  have hεle1 : ε ≤ 1 := min_le_left _ _
  have hεle2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hεle3 : ε ≤ ε₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεle4 : ε ≤ ε₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hεpos, hεle1, ?_⟩
  have hloglog : Tendsto (fun N : ℕ => c * log (log (N : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hc
  have hZinv : ∀ᶠ N : ℕ in atTop, 1 / (c * log (log (N : ℝ))) ≤ τ ∧ 0 < log (log (N : ℝ)) := by
    filter_upwards [hloglog.eventually_ge_atTop (max 1 (1 / τ)),
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0]
      with N hge hll
    refine ⟨?_, hll⟩
    have h1 : 1 / τ ≤ c * log (log (N : ℝ)) := (le_max_right _ _).trans hge
    have hpos : 0 < c * log (log (N : ℝ)) := mul_pos hc hll
    exact (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hτpos).mp h1)
  have hRratio : ∀ᶠ N : ℕ in atTop,
      (1 - τ) * θ ≤ log (⌊(N : ℝ) ^ θ⌋₊ : ℝ) / log (N : ℝ) ∧
      log (⌊(N : ℝ) ^ θ⌋₊ : ℝ) / log (N : ℝ) ≤ θ ∧
      2 ≤ ⌊(N : ℝ) ^ θ⌋₊ := by
    have hlim := log_floor_rpow_ratio hθ0
    have hlo := hlim.eventually (Ici_mem_nhds (show (1 - τ) * θ < θ by nlinarith))
    have hrpow : Tendsto (fun N : ℕ => (N : ℝ) ^ θ) atTop atTop :=
      (tendsto_rpow_atTop hθ0).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlo, hrpow.eventually_ge_atTop (2 : ℝ), eventually_ge_atTop 2] with N hloN hN2 hNge2
    have hR2 : 2 ≤ ⌊(N : ℝ) ^ θ⌋₊ := Nat.le_floor hN2
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlogN : 0 < log (N : ℝ) := log_pos hN1
    have hfl_pos : (0 : ℝ) < (⌊(N : ℝ) ^ θ⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊(N : ℝ) ^ θ⌋₊)
    have hlog_le : log (⌊(N : ℝ) ^ θ⌋₊ : ℝ) ≤ log ((N : ℝ) ^ θ) :=
      log_le_log hfl_pos (Nat.floor_le (by positivity))
    rw [log_rpow (by linarith : (0 : ℝ) < N)] at hlog_le
    exact ⟨hloN, (div_le_iff₀ hlogN).mpr (by linarith), hR2⟩
  filter_upwards [hPNT τ hτpos, hS1' ε hεpos hεle2, hS2'' ε hεpos hεle3, hS3'' ε hεpos hεle4,
    hZinv, hRratio, eventually_ge_atTop 3] with N hPNT_N hS1_N hS2_N hS3_N hZinv_N hR_N hN3
  intro Z hZ hBV
  have hBV3 := bv_mono (min_le_left δ₃ δ₄) (le_max_left A₃ A₄) hN3 hBV
  have hBV4 := bv_mono (min_le_right δ₃ δ₄) (le_max_right A₃ A₄) hN3 hBV
  intro W
  let R := ⌊(N : ℝ) ^ θ⌋₊
  let D := (Fintype.piFinset fun _ : Fin (9 * (K' + 1)) => Icc 1 R).filter fun d =>
    (∏ i, d i) ≤ R ∧ Squarefree (∏ i, d i) ∧ Coprime (∏ i, d i) (W * Z)
  let lam d := if d ∈ D then (moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
    ∑ r ∈ D.filter fun r => ∀ i, d i ∣ r i, F (fun i => log (r i) / log R) / (∏ i, r i).totient else 0
  intro h hinj hle _hadm hsmooth v₀ hv₀
  let w n := (∑ d ∈ D.filter fun d => ∀ i, d i ∣ n + h (finProdFinEquiv.symm i), lam d) ^ 2
  let S := (Ioc N (2 * N)).filter (ModEq W · v₀)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < log (N : ℝ) := log_pos hN1
  have hWpos_nat : 0 < W := smallProd_pos ε N Z
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos_nat
  have hZpos_nat : 0 < Z := by
    rcases hZ with rfl | ⟨hZp, _⟩
    · omega
    · exact Nat.Prime.pos hZp
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZpos_nat
  have hWZpos_nat : 0 < W * Z := Nat.mul_pos hWpos_nat hZpos_nat
  have hWZpos : (0 : ℝ) < ((W * Z : ℕ) : ℝ) := by exact_mod_cast hWZpos_nat
  have hphiW_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hWpos_nat
  have hphiZ_pos : (0 : ℝ) < (Z.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hZpos_nat
  have hphiWZ_pos : (0 : ℝ) < ((W * Z).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hWZpos_nat
  have hlogR_pos : 0 < log (R : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < R))
  have hWZcop : Coprime W Z := smallProd_coprime ε N Z (hZ.imp id And.left)
  have hphi_mul : ((W * Z).totient : ℝ) = (W.totient : ℝ) * (Z.totient : ℝ) := by
    exact_mod_cast Nat.totient_mul hWZcop
  let ρ : ℝ := ((W * Z).totient : ℝ) / ((W * Z : ℕ) : ℝ) * log (R : ℝ)
  have hρpos : 0 < ρ := mul_pos (div_pos hphiWZ_pos hWZpos) hlogR_pos
  let M1 : ℝ := ((N : ℝ) / (W : ℝ)) * ρ ^ (9 * (K' + 1)) * I
  have hM1pos : 0 < M1 := mul_pos (mul_pos (div_pos hNpos hWpos) (pow_pos hρpos _)) hIpos
  let L : ℝ := ρ ^ (9 * (K' + 1) + 1)
  let α : ℝ := ((Z.totient : ℝ) / (Z : ℝ)) * (log (R : ℝ) / log (N : ℝ))
  have hZratio_lo : 1 - τ ≤ (Z.totient : ℝ) / (Z : ℝ) :=
    le_trans (sub_le_sub_left hZinv_N.1 1) (totient_ratio_ge Z c (log (log (N : ℝ))) hc hZinv_N.2 hZ)
  have hZratio_hi : (Z.totient : ℝ) / (Z : ℝ) ≤ 1 := totient_ratio_le_one Z hZpos_nat
  have hα_pos : 0 < α := mul_pos (div_pos hphiZ_pos hZpos) (div_pos hlogR_pos hlogN_pos)
  have hα_le : α ≤ θ := by
    have h1 := mul_le_mul hZratio_hi hR_N.2.1 (div_nonneg hlogR_pos.le hlogN_pos.le) zero_le_one
    simpa only [one_mul] using h1
  have hα_ge : (1 - τ) ^ 2 * θ ≤ α := by
    have h1 := mul_le_mul hZratio_lo hR_N.1
      (mul_nonneg (sub_nonneg.mpr (by linarith only [hτ18])) hθ0.le)
      (div_nonneg hphiZ_pos.le hZpos.le)
    have heq : (1 - τ) ^ 2 * θ = (1 - τ) * ((1 - τ) * θ) := by ring
    exact heq.le.trans h1
  have hNL_eq : ((N : ℝ) / ((W.totient : ℝ) * log (N : ℝ))) * L = (α / I) * M1 := by
    change ((N : ℝ) / ((W.totient : ℝ) * log (N : ℝ))) * (ρ ^ (9 * (K' + 1) + 1)) =
      (((Z.totient : ℝ) / (Z : ℝ)) * (log (R : ℝ) / log (N : ℝ)) / I) *
      (((N : ℝ) / (W : ℝ)) * ρ ^ (9 * (K' + 1)) * I)
    rw [pow_succ]
    change ((N : ℝ) / ((W.totient : ℝ) * log (N : ℝ))) *
      (ρ ^ (9 * (K' + 1)) * (((W * Z).totient : ℝ) / ((W * Z : ℕ) : ℝ) * log (R : ℝ))) = _
    rw [hphi_mul, Nat.cast_mul]
    field_simp [hWpos.ne', hZpos.ne', hphiW_pos.ne', hlogN_pos.ne', hIpos.ne']
  have hS1_abs : |(∑ n ∈ S, w n) / M1 - 1| ≤ τ :=
    hS1_N Z hZ h hinj hle hsmooth v₀ hv₀
  have hS1_lo : (1 - τ) * M1 ≤ ∑ n ∈ S, w n :=
    (le_div_iff₀ hM1pos).mp (by linarith only [(abs_le.mp hS1_abs).1])
  have hS1_hi : ∑ n ∈ S, w n ≤ (1 + τ) * M1 :=
    (div_le_iff₀ hM1pos).mp (by linarith only [(abs_le.mp hS1_abs).2])
  refine ⟨w, fun n => sq_nonneg _, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (mul_pos (sub_pos.mpr (by linarith only [hτ18])) hM1pos) hS1_lo
  · intro a
    have hS2_raw := hS2_N Z hZ hBV3 h hinj hle hsmooth v₀ hv₀ a
    have hPNT_a := (abs_le.mp (hPNT_N (h a) (hle a))).1
    have hPa_lo : (1 - τ) * ((N : ℝ) / log (N : ℝ)) ≤
        (((Ioc (N + h a) (2 * N + h a)).filter Nat.Prime).card : ℝ) :=
      (le_div_iff₀ (div_pos hNpos hlogN_pos)).mp (by linarith only [hPNT_a])
    exact s2_combine hθ0 hIpos hJnn hτpos hτ18 hη2 hα_pos hα_le hα_ge hM1pos hS1_lo hS1_hi
      hphiW_pos hNpos hlogN_pos (pow_nonneg hρpos.le _) hNL_eq hPa_lo hS2_raw
  · intro a b hab1 hab2
    have hS3_raw := hS3_N Z hZ hBV4 h hinj hle hsmooth v₀ hv₀ a b hab1 hab2
    have hPNT_a := (abs_le.mp (hPNT_N (h a) (hle a))).2
    have hPa_hi : (((Ioc (N + h a) (2 * N + h a)).filter Nat.Prime).card : ℝ) ≤
        (1 + τ) * ((N : ℝ) / log (N : ℝ)) :=
      (div_le_iff₀ (div_pos hNpos hlogN_pos)).mp (by linarith only [hPNT_a])
    exact s3_combine hθ0 hθ14 hIpos hKnn hτpos hτ18 hη3 hα_le hM1pos hS1_lo
      hphiW_pos hNpos hlogN_pos (pow_nonneg hρpos.le _) hNL_eq hPa_hi hS3_raw

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2_H1_R1_H3_R1
