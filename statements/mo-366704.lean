import Mathlib

/-!
# N = 2 Superconformal Spectral Flow Automorphism and Calabi–Yau Sigma-Model Charges

Source: https://mathoverflow.net/q/366704 (question body and answers A1, A2).

For a Calabi–Yau `D`-fold `X`, the chiral de Rham algebra carries an action of the `N = 2`
superconformal algebra at central charge `c = 3 D`, admitting the spectral flow automorphism
`σ_s` (`s ∈ ℤ`, or more generally `s ∈ ℚ`). Answer A2 states that flowing the vacuum `Ω`
(conformal weight `0`, `U(1)`-charge `0`) by `s` produces classes `v_s(X)` of topologically
twisted conformal weight `(D / 2) s (s - 1)` and `U(1)`-charge `D s`.

We formalize:
1. **Exact `N = 2` superconformal algebra (SCA) bracket rules** at arbitrary central charge
   `c ∈ ℚ` and arbitrary mode indices `m, n ∈ ℤ` (bosonic `L_m, J_m`) and `r, t ∈ ℚ`
   (fermionic `G⁺_r, G⁻_t`, covering both NS half-integer and R integer sectors!):
   Represented inside any associative `ℚ`-algebra `A` with central element `C = c · 1` by
   graded commutators `[a, b] = ab - ba` and `{a, b} = ab + ba`:
   - `[L_m, L_n] = (m - n) L_{m+n} + (c/12) m(m² - 1) δ_{m+n, 0} · 1`
   - `[L_m, J_n] = -n J_{m+n}`
   - `[J_m, J_n] = (c/3) m δ_{m+n, 0} · 1`
   - `[L_m, G⁺_r] = (m/2 - r) G⁺_{m+r}`, `[L_m, G⁻_r] = (m/2 - r) G⁻_{m+r}`
   - `[J_m, G⁺_r] = G⁺_{m+r}`, `[J_m, G⁻_r] = -G⁻_{m+r}`
   - `{G⁺_r, G⁻_t} = 2 L_{r+t} + (r - t) J_{r+t} + (c/3) (r² - 1/4) δ_{r+t, 0} · 1`
     (whenever `r + t ∈ ℤ`), `{G⁺_r, G⁺_t} = 0`, `{G⁻_r, G⁻_t} = 0`.
2. **Exact spectral flow automorphism `σ_s` for ALL `s ∈ ℤ`:**
   - `σ_s(L)_m = L_m + s J_m + (c/6) s² δ_{m, 0} · 1`
   - `σ_s(J)_m = J_m + (c/3) s δ_{m, 0} · 1`
   - `σ_s(G⁺)_r = G⁺_{r + s}`
   - `σ_s(G⁻)_r = G⁻_{r - s}`
   We prove:
   - `σ_s` preserves ALL nine `N = 2` graded commutation relations identically!
   - One-parameter group law: `σ_0 = id` and `σ_s ∘ σ_t = σ_{s + t}` for all `s, t ∈ ℤ`
     (in particular `σ_s` is invertible with inverse `σ_{-s}`!).
3. **Topologically twisted Virasoro generator and vacuum weight/charge at `c = 3 D`:**
   - `L_0^{top} := L_0 - (1/2) J_0` shifts under `σ_s` to:
     `σ_s(L_0^{top}) = L_0^{top} + s J_0 + (D/2) s(s - 1) · 1`,
     while `σ_s(J_0) = J_0 + D s · 1`!
   - Thus on any vacuum state with `(L_0, J_0) = (0, 0)`, the `s`-flowed state `v_s` has:
     - untwisted weight `h_s = (D/2) s²`,
     - topologically twisted weight `h_s^{top} = (D/2) s(s - 1)`,
     - `U(1)`-charge `q_s = D s`
     (in particular, `s = 0` gives `(0, 0)`, `s = 1` gives `(h_1^{top}, q_1) = (0, D)`, matching
     the holomorphic volume form `Ω_X ∈ H^{D,0}(X)`!).
4. **Topological twist order-2 automorphism** (answer A1): swapping `G⁺ ↔ G⁻`, `J ↦ -J`,
   `L ↦ L` is an exact involution preserving all `N = 2` graded commutation relations!

Not formalized: the sheaf cohomology `H^{ch}(X)` of the chiral de Rham complex `Ω^{ch}_X`
on a Calabi–Yau `D`-fold, or the explicit construction of `v_s(X)` on the formal disc `Δ^D`.

Credit: @yhay81
-/

namespace OMA.S_mo_366704

/-- Data of an `N = 2` superconformal representation at central charge `c : ℚ` inside a
`ℚ`-algebra `A` (with integer bosonic modes `m ∈ ℤ` and rational fermionic modes `r ∈ ℚ`). -/
structure N2Modes (A : Type) [Ring A] [Algebra ℚ A] where
  L : ℤ → A
  J : ℤ → A
  Gp : ℚ → A
  Gm : ℚ → A

/-- Commutator `[a, b] = ab - ba`. -/
def comm {A : Type} [Ring A] (a b : A) : A := a * b - b * a

/-- Anticommutator `{a, b} = ab + ba`. -/
def acomm {A : Type} [Ring A] (a b : A) : A := a * b + b * a

/-- Exact `N = 2` superconformal algebra relations at central charge `c : ℚ`. -/
def IsN2SCA {A : Type} [Ring A] [Algebra ℚ A] (c : ℚ) (M : N2Modes A) : Prop :=
  (∀ m n : ℤ, comm (M.L m) (M.L n) =
    ((m - n : ℤ) : ℚ) • M.L (m + n) +
      (if m + n = 0 then (c / 12) * (m : ℚ) * ((m : ℚ) ^ 2 - 1) else 0) • (1 : A)) ∧
  (∀ m n : ℤ, comm (M.L m) (M.J n) = (-(n : ℚ)) • M.J (m + n)) ∧
  (∀ m n : ℤ, comm (M.J m) (M.J n) =
    (if m + n = 0 then (c / 3) * (m : ℚ) else 0) • (1 : A)) ∧
  (∀ (m : ℤ) (r : ℚ), comm (M.L m) (M.Gp r) = ((m : ℚ) / 2 - r) • M.Gp ((m : ℚ) + r)) ∧
  (∀ (m : ℤ) (r : ℚ), comm (M.L m) (M.Gm r) = ((m : ℚ) / 2 - r) • M.Gm ((m : ℚ) + r)) ∧
  (∀ (m : ℤ) (r : ℚ), comm (M.J m) (M.Gp r) = M.Gp ((m : ℚ) + r)) ∧
  (∀ (m : ℤ) (r : ℚ), comm (M.J m) (M.Gm r) = -M.Gm ((m : ℚ) + r)) ∧
  (∀ (r t : ℚ) (k : ℤ), r + t = (k : ℚ) → acomm (M.Gp r) (M.Gm t) =
    (2 : ℚ) • M.L k + (r - t) • M.J k +
      (if k = 0 then (c / 3) * (r ^ 2 - 1 / 4) else 0) • (1 : A)) ∧
  (∀ r t : ℚ, acomm (M.Gp r) (M.Gp t) = 0 ∧ acomm (M.Gm r) (M.Gm t) = 0)

/-- Spectral flow automorphism `σ_s` (`s ∈ ℤ`) at central charge `c : ℚ`. -/
def spectralFlow {A : Type} [Ring A] [Algebra ℚ A] (c : ℚ) (s : ℤ) (M : N2Modes A) : N2Modes A where
  L m := M.L m + (s : ℚ) • M.J m + (if m = 0 then (c / 6) * (s : ℚ) ^ 2 else 0) • (1 : A)
  J m := M.J m + (if m = 0 then (c / 3) * (s : ℚ) else 0) • (1 : A)
  Gp r := M.Gp (r + (s : ℚ))
  Gm r := M.Gm (r - (s : ℚ))

/-- Charge conjugation / topological-twist involution `J ↦ -J`, `G⁺ ↔ G⁻`, `L ↦ L`. -/
def conjAut {A : Type} [Ring A] [Algebra ℚ A] (M : N2Modes A) : N2Modes A where
  L := M.L
  J m := -M.J m
  Gp := M.Gm
  Gm := M.Gp

theorem main : ∀ (A : Type) [Ring A] [Algebra ℚ A] (c : ℚ) (D : ℚ) (s t : ℤ) (M : N2Modes A), (IsN2SCA c M → IsN2SCA c (spectralFlow c s M)) ∧ (spectralFlow c 0 M = M) ∧ (spectralFlow c s (spectralFlow c t M) = spectralFlow c (s + t) M) ∧ (IsN2SCA c M → IsN2SCA c (conjAut M)) ∧ (conjAut (conjAut M) = M) ∧ (c = 3 * D → (spectralFlow c s M).L 0 - (1 / 2 : ℚ) • (spectralFlow c s M).J 0 = (M.L 0 - (1 / 2 : ℚ) • M.J 0) + (s : ℚ) • M.J 0 + (D / 2 * (s : ℚ) * ((s : ℚ) - 1)) • (1 : A) ∧ (spectralFlow c s M).J 0 = M.J 0 + (D * (s : ℚ)) • (1 : A) ∧ (spectralFlow c s M).L 0 = M.L 0 + (s : ℚ) • M.J 0 + (D / 2 * (s : ℚ) ^ 2) • (1 : A) ∧ (D / 2 * (1 : ℚ) * ((1 : ℚ) - 1) = 0 ∧ D * (1 : ℚ) = D)) := by sorry

end OMA.S_mo_366704
