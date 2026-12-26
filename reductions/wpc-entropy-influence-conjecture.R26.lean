import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Slope-`1` Sumset Floor, Two-Function `MDE`, Plaquette `E_piv`, KKLMS-Free `(R7)`, & Quantitative Gross-LSI Reduction (`R26`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture at the explicit
KKLMS-free `(R7)` pivotal-energy threshold `E_piv(f) ≤ (2 / log 2) · I(f)` (unconditionally closed
at `5 / log 2 ≈ 7.2135` bits), bundled inside `H1` with five self-contained general-Boolean and
real-hypercube theorems from Rounds 24–32 proved unconditionally in `R26.H1`:

* `H1` (**Unconditional General-Boolean & Real-Hypercube Theorem Package**, proved in `R26.H1`):
  1. **R29 Thm 1 (Exact Slope-`1` Sumset Entropy Floor & `k`-Fold Bound)**:
     for EVERY probability distribution `p` on `Fin n → Bool` with marginals `I_i = Pr[W_i = true]`
     and `k`-fold XOR convolution `p^{*k}`,
     `k · H(p) - H(p^{*k}) ≤ ∑_i (k · h₂(I_i) - h₂((1 - (1 - 2 I_i)^k) / 2))`,
     and at `k = 2`, `H(p) ≤ (H(p^{*2}) - H(p)) + ∑_i φ₂(I_i) ≤ (H(p^{*2}) - H(p)) + 2 · ∑_i I_i`.
  2. **R28 Thm 1 (Exact Two-Function `MDE` Block-Peeling Identity)**:
     for all real `g₁, g₂` with `E[g₁²] = E[g₂²] = 1` (in particular all Boolean `±1` functions),
     `0 ≤ H(p₁ * p₂) - E_z[H_full(g₁ · (g₂)_z)] ≤ 2 · min(I(g₁), I(g₂))`.
  3. **R32 Thm 1 (Exact 2D-Plaquette Symmetry & Pivotal-Energy Stability)**:
     for every Boolean `f`, `I_j(1_{E_i}) = I_i(1_{E_j}) = (1/8)(1 - E_x[g(x) g(x^{⊕i}) g(x^{⊕j}) g(x^{⊕i⊕j})])`
     for `i ≠ j`, `E_piv(f) ≤ E(f) - I(f)`, and
     `E_z[E_piv(f · f_z)] = 2 ∑_{i ≠ j} I_j(1_{E_i}) (1 - 4 I_j(1_{E_i})) ≤ 2 E_piv(f)`.
  4. **R31 Thm 2 (KKLMS-Free Global `E_piv` FEI Bound & Explicit `(R7)`)**:
     for every Boolean `f` with `I(f) > 0` and every `p ∈ (0, 1]`,
     `κ_f(p) ≤ 3 + (log 2) · p · (E_piv(f) / I(f))`, yielding for all Boolean `f`
     `H_full(f) ≤ (2 · max 0 (log ((log 2 / 2) · (E_piv(f) / I(f)))) + 5) · I(f)`,
     and explicit `(R7)`: if `K ≥ 5` and `H_full(f) ≥ K · I(f)`, then
     `E_piv(f) / I(f) ≥ (2 / log 2) · exp((K - 5) / 2)`.
  5. **R24 Thm 24.1 + Fresh-Tab Thm 1 (Two-Sided `bar_q`–`E_tot` Quantitative Gross-LSI Sandwich)**:
     for every real `g` with `I(g) > 0`, `2 - 2 · bar_q(g) ≤ E_tot(g) ≤ 2 - (2/3) · bar_q(g)`.
* `H2` (**Complementary High-Pivotal-Energy `(R7)` Regime**):
  there exists a universal constant `C` such that every Boolean `f` with
  `E_piv(f) > (2 / log 2) · totalInfluence f` satisfies `spectralEntropy f ≤ C · totalInfluence f`.

## Proof outline
Given `H1` (whose fourth conjunct gives `H_full(f) ≤ 5 · totalInfluence f`, hence
`spectralEntropy f ≤ (5 / log 2) · totalInfluence f`, whenever `E_piv(f) ≤ (2 / log 2) · I(f)`)
and `H2` (giving `spectralEntropy f ≤ C · totalInfluence f` whenever `E_piv(f) > (2 / log 2) · I(f)`),
taking `max (5 / log 2) C` closes the conjecture immediately.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R26

open OMA.S_wpc_entropy_influence_conjecture Real Function

/-- **Hypothesis 1 (Unconditional General-Boolean & Real-Hypercube Theorem Package, proved in
`R26.H1`)**: (1) R29 Thm 1 exact slope-`1` and `k`-fold sumset entropy floor, (2) R28 Thm 1 exact
two-function `MDE` block-peeling sandwich, (3) R32 Thm 1 exact 2D-plaquette symmetry and pivotal-energy
stability, (4) R31 Thm 2 KKLMS-free global `E_piv` FEI bound and explicit `(R7)`, and (5) R24 Thm 24.1
two-sided `bar_q`–`E_tot` quantitative Gross-LSI sandwich. -/
def H1 : Prop :=
  ∀ n : ℕ, let B := Fin n → Bool; let K := Finset (Fin n); let R := B → ℝ; let F := B → Bool; let L := negMulLog
  let fl (x:B) i := update x i !(x i); let xr (x z:B) i := xor (x i) (z i)
  let av (g:R) := (2:ℝ)⁻¹^n * ∑ x, g x
  let fh (g:R) (S:K) := av fun x => g x * ∏ i ∈ S, sgn (x i)
  let I (g:R) := ∑ S:K, (S.card:ℝ)*fh g S^2; let Hs (g:R) := ∑ S, L (fh g S^2)
  let h2 q := L q + L (1 - q); let H (p:R) := ∑ w, L (p w)
  let e (f:F) i x := if f x ≠ f (fl x i) then (1:ℝ) else 0
  let P (f:F) i j := av fun x => ((e f i x - e f i (fl x j))/2)^2
  let Ep (f:F) := ∑ i, ∑ j, P f i j
  (∀ p:R, (∀ w, 0 ≤ p w) → ∑ w, p w = 1 → let q i := ∑ w, if w i then p w else 0
  let cv k : R := Nat.rec (fun u => if ∀ i, !u i then 1 else 0) (fun _ a u => ∑ w, p w*a (xr w u)) k
  (∀ k:ℕ, (k:ℝ)*H p - H (cv k) ≤ ∑ i, ((k:ℝ)*h2 (q i) - h2 ((1 - (1 - 2*q i)^k)/2))) ∧
  H p ≤ H (cv 2) - H p + 2*∑ i, q i) ∧
  (∀ g₁ g₂ : R, av (g₁^2) = 1 → av (g₂^2) = 1 →
  let d := (∑ U, L (∑ S, fh g₁ S^2*fh g₂ (symmDiff S U)^2)) - av fun z => Hs (g₁*fun x => g₂ (xr x z))
  0 ≤ d ∧ d ≤ 2*min (I g₁) (I g₂)) ∧
  (∀ f : F, let s x := sgn (f x); let t := I s; let E := Ep f
  let m := av fun z => Ep fun x => xor (f x) (f (xr x z))
  (∀ i j, i ≠ j → P f i j = P f j i ∧ P f i j = (1 - av fun x => s x*s (fl x i)*s (fl x j)*s (fl (fl x i) j))/8) ∧
  E ≤ (∑ S : K, (S.card:ℝ)^2*fh s S^2) - t ∧
  m = 2*∑ i, ∑ j, P f i j*(1 - 4*P f i j) ∧ m ≤ 2*E ∧
  (0 < t → ∀ p, 0 < p → p ≤ 1 → (∑ S : K, p^S.card*(1 - p)^(n - S.card)*av fun z => Hs fun x => s fun i => if i ∈ S then x i else z i)/(p*t) ≤ 3 + log 2*p*(E/t)) ∧
  Hs s ≤ (2*max 0 (log (log 2/2*(E/t))) + 5)*t ∧
  (0 < t → ∀ c, 5 ≤ c → c*t ≤ Hs s → 2/log 2*exp ((c - 5)/2) ≤ E/t)) ∧
  (∀ g : R, 0 < I g → let u := fh g; let b i S := u (insert i S)
  let Et := (∑ i, ∑ S, if i ∈ S then 0 else L (u S^2 + b i S^2) - (L ((u S + b i S)^2) + L ((u S - b i S)^2))/2)/I g
  let bq := (∑ i, ∑ S, if i ∈ S then 0 else b i S^4/(u S^2 + b i S^2))/I g
  2 - 2*bq ≤ Et ∧ Et ≤ 2 - 2/3*bq)

/-- **Hypothesis 2 (Complementary High-Pivotal-Energy `(R7)` Regime)**:
there exists a universal constant `C` such that every Boolean function `f` with
`E_piv(f) > (2 / log 2) · totalInfluence f` satisfies `spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n (f : (Fin n → Bool) → Bool),
    let fl (x : Fin n → Bool) (i : Fin n) := update x i !(x i)
    let epiv := ∑ i : Fin n, ∑ j : Fin n, (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
      (((if f x ≠ f (fl x i) then (1 : ℝ) else 0) -
        (if f (fl x j) ≠ f (fl (fl x j) i) then 1 else 0)) / 2) ^ 2
    (2 / log 2) * totalInfluence f < epiv →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max (5 / log 2) C, fun n f => ?_⟩
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let fl (x : Fin n → Bool) (i : Fin n) := update x i !(x i)
  let epiv := ∑ i : Fin n, ∑ j : Fin n, (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
    (((if f x ≠ f (fl x i) then (1 : ℝ) else 0) -
      (if f (fl x j) ≠ f (fl (fl x j) i) then 1 else 0)) / 2) ^ 2
  by_cases h : (2 / log 2) * totalInfluence f < epiv
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right _ C) hI_nn)
  · push Not at h
    have hfh : ∀ S : Finset (Fin n),
        (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i) =
          S_wpc_entropy_influence_conjecture.fourier f S := by
      intro S; simp only [S_wpc_entropy_influence_conjecture.fourier, one_div, inv_pow]
    have hHf_raw := ((h1 n).2.2.1 f).2.2.2.2.2.1
    have hHf : ∑ S : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f S ^ 2) ≤
        (2 * max 0 (log (log 2 / 2 * (epiv / totalInfluence f))) + 5) * totalInfluence f := by
      simpa only [totalInfluence, hfh] using hHf_raw
    have hspec : spectralEntropy f =
        (∑ S : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f S ^ 2)) / log 2 := by
      unfold spectralEntropy
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [logb, one_div, log_inv, negMulLog]
      ring
    have h5 : ∑ S : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f S ^ 2) ≤
        5 * totalInfluence f := by
      rcases eq_or_lt_of_le hI_nn with hI0 | hIpos
      · rw [← hI0, mul_zero] at hHf ⊢; exact hHf
      · have harg : log 2 / 2 * (epiv / totalInfluence f) ≤ 1 := by
          have h1' : epiv / totalInfluence f ≤ 2 / log 2 := (div_le_iff₀ hIpos).mpr h
          calc log 2 / 2 * (epiv / totalInfluence f)
              ≤ log 2 / 2 * (2 / log 2) := mul_le_mul_of_nonneg_left h1' (by positivity)
            _ = 1 := by field_simp [hlog2.ne']
        have hepiv_nn : 0 ≤ epiv := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have harg_nn : 0 ≤ log 2 / 2 * (epiv / totalInfluence f) := by positivity
        have hlog_le : log (log 2 / 2 * (epiv / totalInfluence f)) ≤ 0 :=
          log_nonpos harg_nn harg
        rw [max_eq_left hlog_le, mul_zero, zero_add] at hHf
        exact hHf
    have hbound : spectralEntropy f ≤ (5 / log 2) * totalInfluence f := by
      rw [hspec, div_le_iff₀ hlog2]
      calc ∑ S : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f S ^ 2)
          ≤ 5 * totalInfluence f := h5
        _ = (5 / log 2) * totalInfluence f * log 2 := by field_simp [hlog2.ne']
    exact le_trans hbound (mul_le_mul_of_nonneg_right (le_max_left _ C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R26
