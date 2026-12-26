import Mathlib

/-!
# Chern–Simons Theory, $SU(2)_k$ Modular $S$-Matrix, Verlinde Formula, and 2D/3D TQFT (MO 361940)

This file formalizes core mathematical theorems of 3-dimensional $SU(2)$ Chern–Simons theory
at level $k \in \mathbb{N}$ and its associated Witten–Reshetikhin–Turaev topological quantum
field theory (MathOverflow 361940):

1. **$SU(2)_k$ Modular $S$-Matrix Orthonormality & Quantum Dimensions (Witten 1989 / Verlinde 1988):**
   - For every level $k \in \mathbb{N}$, the modular $S$-matrix
     $$S_{j, \ell} = \sqrt{\frac{2}{k + 2}} \sin\!\left(\frac{\pi (j + 1)(\ell + 1)}{k + 2}\right)
       \qquad (0 \le j, \ell \le k)$$
     is real symmetric ($S_{j,\ell} = S_{\ell,j}$) and orthogonal ($S^2 = I$, i.e.
     $\sum_{m=0}^k S_{j,m} S_{m,\ell} = \delta_{j,\ell}$).
   - Every vacuum entry $S_{0,j}$ and quantum dimension $d_j = S_{0,j} / S_{0,0}$ is strictly
     positive, and the total quantum dimension satisfies
     $$\mathcal{D}^2 = \sum_{j=0}^k d_j^2 = S_{0,0}^{-2} = \frac{k + 2}{2 \sin^2(\pi / (k + 2))}.$$

2. **Exact Verlinde Fusion Ring & $A_{k+1}$ Truncated Clebsch–Gordan Theorem:**
   - The Verlinde fusion coefficients $N_{i, j}^m = \sum_{r=0}^k \frac{S_{i,r} S_{j,r} S_{m,r}}{S_{0,r}}$
     satisfy commutativity, vacuum unit ($N_{0,j}^m = \delta_{j,m}$), associativity
     ($\sum_p N_{i,j}^p N_{p,\ell}^m = \sum_p N_{j,\ell}^p N_{i,p}^m$), and simultaneous
     diagonalization by $S$:
     $$\sum_{j, m} S_{r, j} N_{i, j}^m S_{m, s} = \frac{S_{i, r}}{S_{0, r}} \delta_{r, s}.$$
   - For $k \ge 1$, the fundamental spin-$\frac{1}{2}$ fusion matrix $N_1$ is exactly the
     adjacency matrix of the $A_{k+1}$ Dynkin diagram:
     $N_{1, j}^m = 1$ if $|j - m| = 1$, and $0$ otherwise.

3. **Verlinde Genus-$g$ Hilbert Space Dimension & Semisimple Frobenius TQFT Formula:**
   - The Chern–Simons Hilbert space dimension on a closed genus-$g$ surface $\Sigma_g$,
     $$Z_k(\Sigma_g) = \sum_{r=0}^k S_{0, r}^{2 - 2g},$$
     satisfies $Z_k(\Sigma_0) = 1$ (unique vacuum on $S^2$), $Z_k(\Sigma_1) = k + 1$
     ($k+1$ integrable representations on $T^2$), and $Z_k(\Sigma_g) > 0$ for all $g \in \mathbb{N}$.
   - In any semisimple commutative Frobenius algebra $\mathbb{R}^{k+1}$ with counit weights
     $\lambda_r = S_{0,r}^2$, the handle-attaching operator $h = (\lambda_r^{-1})_r$ yields
     $\varepsilon(h^g) = Z_k(\Sigma_g)$ for every genus $g \in \mathbb{N}$.

4. **Chern–Simons Level Quantization:**
   - For $k \in \mathbb{R}$, the quantum Chern–Simons phase $e^{i k (2\pi n)}$ is invariant
     under all large gauge transformations of winding number $n \in \mathbb{Z}$ if and only if
     $k \in \mathbb{Z}$.

Source: https://mathoverflow.net/questions/361940
-/

noncomputable section

namespace OMA.S_mo_361940

/-! ### Part 1: $SU(2)_k$ Modular $S$-Matrix & Quantum Dimensions -/

/-- The modular $S$-matrix of $SU(2)$ Chern–Simons theory at level $k \in \mathbb{N}$. -/
def su2S (k : ℕ) (j l : Fin (k + 1)) : ℝ :=
  Real.sqrt (2 / ((k : ℝ) + 2)) *
    Real.sin (Real.pi * ((j.val : ℝ) + 1) * ((l.val : ℝ) + 1) / ((k : ℝ) + 2))

/-- The quantum dimension $d_j = S_{0, j} / S_{0, 0}$ of the spin-$j/2$ integrable representation. -/
def quantumDim (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  su2S k ⟨0, Nat.zero_lt_succ k⟩ j / su2S k ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩

/-! ### Part 2: Verlinde Fusion Coefficients & Genus-$g$ Dimension -/

/-- The Verlinde fusion coefficient $N_{i, j}^m = \sum_{r=0}^k \frac{S_{i,r} S_{j,r} S_{m,r}}{S_{0,r}}$. -/
def verlindeFusion (k : ℕ) (i j m : Fin (k + 1)) : ℝ :=
  ∑ r : Fin (k + 1),
    su2S k i r * su2S k j r * su2S k m r / su2S k ⟨0, Nat.zero_lt_succ k⟩ r

/-- Verlinde dimension $Z_k(\Sigma_g) = \sum_{r=0}^k S_{0,r}^{2 - 2g}$ of the $SU(2)_k$
Chern–Simons Hilbert space on a closed oriented surface of genus $g$. -/
def verlindeDim (k g : ℕ) : ℝ :=
  ∑ r : Fin (k + 1), (su2S k ⟨0, Nat.zero_lt_succ k⟩ r) ^ (2 - 2 * (g : ℤ))

/-- Semisimple commutative Frobenius algebra partition function $\varepsilon(h^g) =
\sum_r \lambda_r \cdot (\lambda_r^{-1})^g$ for nonzero counit weights $\lambda_r$. -/
def frobeniusGenusPartition {n : ℕ} (lam : Fin n → ℝ) (g : ℕ) : ℝ :=
  ∑ r : Fin n, lam r * (lam r)⁻¹ ^ g

/-! ### Main Theorem -/

/-- Main theorem combining:
1. Symmetry, exact orthogonality ($S^2 = I$), strict positivity of $S_{0,j}$ and $d_j$,
   and total quantum dimension formula $\sum d_j^2 = (k+2) / (2 \sin^2(\pi/(k+2)))$
   for the $SU(2)_k$ modular $S$-matrix at every level $k \in \mathbb{N}$;
2. Exact Verlinde fusion ring axioms (commutativity, vacuum unit, associativity),
   simultaneous diagonalization by $S$, and the exact $A_{k+1}$ Dynkin adjacency formula
   for the fundamental spin-$\frac{1}{2}$ fusion matrix $N_1$ ($k \ge 1$);
3. Verlinde genus-$g$ Hilbert space dimensions ($Z_k(\Sigma_0) = 1$, $Z_k(\Sigma_1) = k+1$,
   $Z_k(\Sigma_g) > 0$) and exact identification with the semisimple Frobenius TQFT partition
   function for $\lambda_r = S_{0,r}^2$;
4. Exact Chern–Simons level quantization: $e^{i k (2\pi n)} = 1$ for all $n \in \mathbb{Z}$
   if and only if $k \in \mathbb{Z}$. -/
theorem main :
    -- (1) SU(2)_k modular S-matrix unitarity & quantum dimensions
    (∀ k : ℕ,
      (∀ j l : Fin (k + 1), su2S k j l = su2S k l j) ∧
      (∀ j l : Fin (k + 1),
        ∑ m : Fin (k + 1), su2S k j m * su2S k m l = if j = l then 1 else 0) ∧
      (∀ j : Fin (k + 1), 0 < su2S k ⟨0, Nat.zero_lt_succ k⟩ j ∧ 0 < quantumDim k j) ∧
      (∑ j : Fin (k + 1), (quantumDim k j) ^ 2 =
        ((k : ℝ) + 2) / (2 * (Real.sin (Real.pi / ((k : ℝ) + 2))) ^ 2))) ∧
    -- (2) Verlinde fusion ring axioms, diagonalization, & A_{k+1} fundamental fusion rule
    ((∀ (k : ℕ) (i j l m : Fin (k + 1)),
        verlindeFusion k i j m = verlindeFusion k j i m ∧
        verlindeFusion k ⟨0, Nat.zero_lt_succ k⟩ j m = (if j = m then 1 else 0) ∧
        (∑ p : Fin (k + 1), verlindeFusion k i j p * verlindeFusion k p l m =
          ∑ p : Fin (k + 1), verlindeFusion k j l p * verlindeFusion k i p m)) ∧
     (∀ (k : ℕ) (i r s : Fin (k + 1)),
        ∑ j : Fin (k + 1), ∑ m : Fin (k + 1),
          su2S k r j * verlindeFusion k i j m * su2S k m s =
            if r = s then su2S k i r / su2S k ⟨0, Nat.zero_lt_succ k⟩ r else 0) ∧
     (∀ (k : ℕ) (hk : 1 ≤ k) (j m : Fin (k + 1)),
        verlindeFusion k ⟨1, by omega⟩ j m =
          if j.val + 1 = m.val ∨ m.val + 1 = j.val then 1 else 0)) ∧
    -- (3) Verlinde genus-g Hilbert space dimension & semisimple Frobenius TQFT match
    (∀ k : ℕ,
      verlindeDim k 0 = 1 ∧
      verlindeDim k 1 = (k : ℝ) + 1 ∧
      (∀ g : ℕ, 0 < verlindeDim k g) ∧
      (∀ g : ℕ, frobeniusGenusPartition (fun r => (su2S k ⟨0, Nat.zero_lt_succ k⟩ r) ^ 2) g =
        verlindeDim k g)) ∧
    -- (4) Exact Chern–Simons level quantization
    (∀ k : ℝ,
      (∀ n : ℤ, Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi * (n : ℂ))) = 1) ↔
        ∃ m : ℤ, k = (m : ℝ)) := by
  sorry

end OMA.S_mo_361940
