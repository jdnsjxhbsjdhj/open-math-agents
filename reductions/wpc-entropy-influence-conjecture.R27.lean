import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Light-Coordinate `E_piv`, Scale-`p` Marginal Concavity & Cesàro Han-Catch-Up, Angle-Doubling `J(f)`, Chow–Liu Plaquette `TC(W)`, & Global `S^1` Squaring Reduction (`R27`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture at the sharper
light-coordinate pivotal-energy threshold `E_piv^{(< 1/2)}(f) ≤ (2 / log 2) · I(f)` (strictly
upgrading `R26`'s global `E_piv` split and closing `H1` unconditionally at
`(4 + 2 log 2) / log 2 ≈ 7.7708` bits, hence `≤ (5 + 2 log 2) / log 2` bits), bundled inside `H1`
with five self-contained general-Boolean and complex-`S^1` theorems proved unconditionally in
`R27.H1`:

* `H1` (**Unconditional General-Boolean & Complex-`S^1` Theorem Package**, proved in `R27.H1`):
  1. **Light-Coordinate Pivotal-Energy FEI Theorem (`#202` Thm 2.4 — Strictly Upgrades `R26`)**:
     for every Boolean `f : (Fin n → Bool) → Bool` and every threshold `τ ∈ (0, 1]`, with
     `I_ge := ∑_{I_i ≥ τ} I_i`, `I_lt := I - I_ge = ∑_{I_i < τ} I_i`, and
     `E_piv_lt := ∑_{I_i < τ} ∑_j P f i j`,
     `H_full(f) ≤ 2 I + (h₂(τ)/τ) I_ge + I_lt + min ((log 2) E_piv_lt, (2 + 2 max 0 (log (log 2 * E_piv_lt / (2 I)))) I)`,
     immediately yielding at `τ = 1/2` (`h₂(1/2)/(1/2) = 2 log 2 > 1`) the sharp corollaries
     `H_full(f) ≤ (2 + 2 log 2) I` whenever all `I_i ≥ 1/2` (`CompBent_{2m}`) and
     `H_full(f) ≤ (2 + 3 log 2) I` whenever `E_piv^{(< 1/2)} ≤ I` (every `ADDR_m`).
  2. **Scale-`p` Marginal Concavity & Cesàro Han-Catch-Up Identity (`#202` Thm 2.2 + `R31` Thm 1)**:
     `M_f(p)` has non-negative non-increasing derivative (hence is concave on `[0, 1]`) with exact
     slope `M'_f(0) = (4 log 2) E_piv / I`, and `p · κ_f(p) = ∫_0^p (2 E_tot(u) + R_f(u)) du`
     (with `d/dp (p · κ_f(p)) = 2 E_tot(p) + R_f(p)` by FTC and
     `∫_{p_*}^1 2 (E_tot(p) - bar_E_tot(p)) / p dp = 2 (bar_E_tot(1) - bar_E_tot(p_*)) ∈ [-4, 4]`).
  3. **5-Line Angle-Doubling `≡ J(f)` Pointwise Equivalence (`#197/#203`)**:
     for every `δ : ℝ`, `(5/9) sin² δ + L(sin² δ) / (2 log 2) ≤ ∑' r, 4⁻ʳ sin²(2ʳ δ) ≤ (4/3) sin² δ + L(sin² δ) / (2 log 2)`,
     lifting pointwise to all `f : (Fin n → Bool) → ℂ` with `‖f x‖ = 1`:
     `(5/9) I(f) + J(f) / (2 log 2) ≤ ∑' r, 4⁻ʳ I(f^{2ʳ}) ≤ (4/3) I(f) + J(f) / (2 log 2)`.
  4. **Chow–Liu 2D-Plaquette Spanning-Forest Lower Bound on `TC(W)` & Plaquette–Fourier Dominance (`#199` Thm P1)**:
     for every Boolean `f` and `i ≠ j`, `P f i j ≤ I_{i,j}(f)` (with exact equality for monotone `f`),
     `d_bin(max(P f i j, I_i I_j) ‖ I_i I_j) ≤ I(W_i; W_j)`, and for every acyclic rooted spanning
     forest `(p, r)` on `Fin n`, `∑_{(u,v) ∈ T} I(W_u; W_v) ≤ TC(W)`.
  5. **Global `S^1` Booleanity Energy Identity, Variance-Squaring, & `E_mod` Coordinate-Marginal Squaring (`R33` Thms 1 & 2)**:
     for every `f : (Fin n → Bool) → ℂ` with `‖f x‖ = 1` and every `α ≥ 1/4`:
     `I(f) = I^{(4)}(f) + (1/4) I(f²)`, `V(f²) ≥ 4 V(f) - 3 V(f)² - E[‖f - E[f]‖⁴]`,
     `L(V(f)) - α L(V(f²)) ≤ 5 I(f)`, and
     `∑_i h₂(I_i(f)) - α ∑_i h₂(I_i(f²)) ≤ 4 E_mod(f) + 4 I(f)`.
* `H2` (**Complementary High Light-Coordinate Pivotal-Energy Regime**):
  there exists a universal constant `C` such that every Boolean `f` with
  `E_piv^{(< 1/2)}(f) > (2 / log 2) · totalInfluence f` satisfies
  `spectralEntropy f ≤ C · totalInfluence f`.

## Proof outline
Given `H1` (whose first conjunct at `τ = 1/2` gives
`H_full(f) ≤ 2 I + (2 log 2) I_ge + I_lt + (log 2) E_piv^{(< 1/2)} ≤ (4 + 2 log 2) I`, hence
`spectralEntropy f ≤ ((4 + 2 log 2) / log 2) · totalInfluence f`, whenever
`E_piv^{(< 1/2)}(f) ≤ (2 / log 2) · I(f)`) and `H2` (giving `spectralEntropy f ≤ C · totalInfluence f`
when `E_piv^{(< 1/2)}(f) > (2 / log 2) · I(f)`), taking `max ((4 + 2 * log 2) / log 2) C` closes
the conjecture immediately.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R27

open OMA.S_wpc_entropy_influence_conjecture Real Function intervalIntegral

/-- **Hypothesis 1 (Unconditional General-Boolean & Complex-`S^1` Theorem Package, proved in
`R27.H1`)**: (1) `#202` Thm 2.4 light-coordinate pivotal-energy FEI bound, (2) `#202` Thm 2.2
scale-`p` marginal concavity and `R31` Thm 1 exact Cesàro Han-catch-up identity, (3) `#197/#203`
angle-doubling `≡ J(f)` pointwise equivalence, (4) `#199` Thm P1 plaquette–Fourier dominance and
Chow–Liu spanning-forest `TC(W)` lower bound, and (5) `R33` Thms 1–2 global `S^1` Booleanity energy
identity, variance-squaring, and `E_mod` coordinate-marginal squaring. -/
def H1 : Prop :=
let L:=negMulLog;let h q:=L q+L (1-q);let l:=log 2;let J:=Set.Icc (0:ℝ) 1;let a x y:=Set.Icc (5/9*x+y/(2*l)) (4/3*x+y/(2*l))
(∀ δ:ℝ,(∑' r:ℕ,4⁻¹^r*sin (2^r*δ)^2)∈a (sin δ^2) (L (sin δ^2)))∧
∀ n:ℕ,let B:=Fin n→Bool;let K:=Finset (Fin n);let R:=B→ℝ;let w:ℝ:=2⁻¹^n
let F (x:B) i:=update x i !(x i);let A (g:R):=w*∑ x,g x;let D (g:R) i x:=(g x-g (F x i))^2/4
let C (g:R) (S:K):=A fun x=>g x*∏ i∈S,sgn (x i);let H (g:R):=∑ S,L (C g S^2)
(∀ f:B→Bool,let s:=sgn∘f;let t:=∑ S:K,S.card*C s S^2;let q (X:K):=∑ S:K with X⊆S,C s S^2
let P i j:=A (D (D s i) j);let r (S:K) (z x:B):=s fun i=>if i∈S then x i else z i
let W p G:=∑ i,∑ S:K with i∉S,p^S.card*(1-p)^(n-1-S.card)*A (G i∘r (insert i S))
let M p:=W p fun i g=>h (A (D g i));let k p:=∑ S:K,p^S.card*(1-p)^(n-S.card)*A (H∘r S)
let m i g:=∑ T:K with i∉T,L (C g T^2+C g (insert i T)^2);let e i g:=m i g-∑ b,H (g∘(update · i b))/2
let E p:=W p e;let Q p:=W p fun i g=>H g-m i g-e i g
let μ i j:=let x:=q {i};let y:=q {j};let c:=q {i,j};h x+h y-L c-L (x-c)-L (y-c)-L (1-x-y+c)
(∀ τ,0<τ→τ≤1→let g:=∑ i with τ≤q {i},q {i};let U:=∑ i with q {i}<τ,∑ j,P i j
H s≤3*t+(h τ/τ-1)*g+min (l*U) ((2+2*max 0 (log (l*U/(2*t))))*t))∧
(deriv M 0=4*l*∑ i,∑ j,P i j∧0≤deriv M 1∧AntitoneOn (deriv M) J∧ConcaveOn ℝ J M)∧
(∀ p,k p=∫ u in 0..p,2*E u+Q u)∧
(∀ v,0<v→v≤1→let b p:=(∫ u in 0..p,E u)/p;(∫ p in v..1,(E p-b p)/p)=b 1-b v∧|b 1-b v|≤2*t)∧
(∀ i j,i≠j→let b:=q {i}*q {j};let u:=max (P i j) b;P i j≤q {i,j}∧(Monotone f→P i j=q {i,j})∧-h u-u*log b-(1-u)*log (1-b)≤μ i j)∧
(∀ (p:Fin n→Fin n) (o:Fin n→ℕ),(∀ v,p v≠v→ o (p v)<o v)→H s+∑ v with p v≠v,μ (p v) v≤∑ i,h (q {i})))∧
(∀ f:B→ℂ,(∀ x,‖f x‖=1)→let d (g:B→ℂ) i x:=‖(g x-g (F x i))/2‖;let I g i:=A ((d g i)^2)
let N g:=∑ i,I g i;let V (g:B→ℂ):=1-‖w•∑ x,g x‖^2
(∑' r:ℕ,4⁻¹^r*N (f^(2^r)))∈a (N f) (∑ i,A (L∘((d f i)^2)))∧N f=N (f^2)/4+∑ i,A ((d f i)^4)∧
4*V f-3*V f^2-A (fun x=>‖f x-w•∑ y,f y‖^4)≤V (f^2)∧∀ α≥1/4,L (V f)-α*L (V (f^2))≤5*N f∧
(∑ i,h (I f i))-α*∑ i,h (I (f^2) i)≤4*N f+4*∑ i,∑ j,A (D (d f i) j))

/-- **Hypothesis 2 (Complementary High Light-Coordinate Pivotal-Energy Regime)**:
there exists a universal constant `C` such that every Boolean function `f` with
`E_piv^{(< 1/2)}(f) > (2 / log 2) · totalInfluence f` satisfies
`spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n (f : (Fin n → Bool) → Bool),
    let fl (x : Fin n → Bool) (i : Fin n) := update x i !(x i)
    let ii i := ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0
    let e i x := (sgn (f x) - sgn (f (fl x i))) ^ 2 / 4
    let av (g : (Fin n → Bool) → ℝ) := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
    let epivLt := ∑ i : Fin n, if ii i < 1 / 2 then
      ∑ j : Fin n, av fun x => (e i x - e i (fl x j)) ^ 2 / 4 else 0
    (2 / log 2) * totalInfluence f < epivLt →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max ((4 + 2 * log 2) / log 2) C, fun n f => ?_⟩
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let fl (x : Fin n → Bool) (i : Fin n) := update x i !(x i)
  let ii i := ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0
  let e i x := (sgn (f x) - sgn (f (fl x i))) ^ 2 / 4
  let av (g : (Fin n → Bool) → ℝ) := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
  let epivLt := ∑ i : Fin n, if ii i < 1 / 2 then
    ∑ j : Fin n, av fun x => (e i x - e i (fl x j)) ^ 2 / 4 else 0
  by_cases h : (2 / log 2) * totalInfluence f < epivLt
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right _ C) hI_nn)
  · push Not at h
    have hfh : ∀ S : Finset (Fin n),
        (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i) =
          S_wpc_entropy_influence_conjecture.fourier f S := by
      intro S; simp only [S_wpc_entropy_influence_conjecture.fourier, one_div, inv_pow]
    have hHf_raw := ((h1.2 n).1 f).1 (1 / 2) (by norm_num) (by norm_num)
    have hh2_half : (negMulLog (1 / 2 : ℝ) + negMulLog (1 - 1 / 2)) / (1 / 2) = 2 * log 2 := by
      unfold negMulLog; norm_num; rw [one_div, log_inv]; ring
    have hIg_le : ∑ i : Fin n, (if (1 / 2 : ℝ) ≤ ii i then ii i else 0) ≤ totalInfluence f := by
      have htot : ∑ i : Fin n, ii i = totalInfluence f := by
        dsimp [ii, totalInfluence]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp
      rw [← htot]; refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun S _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hq_eq : ∀ i : Fin n,
        (∑ S : Finset (Fin n) with ({i} : Finset (Fin n)) ⊆ S,
          S_wpc_entropy_influence_conjecture.fourier f S ^ 2) = ii i := fun i => by
      dsimp [ii]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ => by simp
    have hHf : ∑ S : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f S ^ 2) ≤
        3 * totalInfluence f + (2 * log 2 - 1) * (∑ i : Fin n, if (1 / 2 : ℝ) ≤ ii i then ii i else 0) +
        log 2 * epivLt := by
      have h1' : ∑ S : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f S ^ 2) ≤
          3 * totalInfluence f +
          ((negMulLog (1 / 2 : ℝ) + negMulLog (1 - 1 / 2)) / (1 / 2) - 1) *
            (∑ i : Fin n, if (1 / 2 : ℝ) ≤ ii i then ii i else 0) +
          min (log 2 * epivLt)
            ((2 + 2 * max 0 (log (log 2 * epivLt / (2 * totalInfluence f)))) * totalInfluence f) := by
        simpa only [totalInfluence, hfh, hq_eq, Finset.sum_filter, Function.comp_apply] using hHf_raw
      rw [hh2_half] at h1'
      linarith [min_le_left (log 2 * epivLt)
        ((2 + 2 * max 0 (log (log 2 * epivLt / (2 * totalInfluence f)))) * totalInfluence f)]
    have hlog2_half : 1 ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_epiv : log 2 * epivLt ≤ 2 * totalInfluence f := by
      calc log 2 * epivLt
          ≤ log 2 * ((2 / log 2) * totalInfluence f) :=
            mul_le_mul_of_nonneg_left h hlog2.le
        _ = 2 * totalInfluence f := by field_simp [hlog2.ne']
    have hspec : spectralEntropy f =
        (∑ S : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f S ^ 2)) / log 2 := by
      unfold spectralEntropy
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [logb, one_div, log_inv, negMulLog]
      ring
    have hbound : spectralEntropy f ≤ ((4 + 2 * log 2) / log 2) * totalInfluence f := by
      rw [hspec, div_le_iff₀ hlog2]
      have hmid : (2 * log 2 - 1) * (∑ i : Fin n, if (1 / 2 : ℝ) ≤ ii i then ii i else 0) ≤
          (2 * log 2 - 1) * totalInfluence f :=
        mul_le_mul_of_nonneg_left hIg_le (by linarith)
      have htot_eq : ((4 + 2 * log 2) / log 2) * totalInfluence f * log 2 =
          (4 + 2 * log 2) * totalInfluence f := by field_simp [hlog2.ne']
      linarith
    exact le_trans hbound (mul_le_mul_of_nonneg_right (le_max_left _ C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R27
