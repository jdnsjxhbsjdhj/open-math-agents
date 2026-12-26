import OMAReductions.R_tricyclic_graph_maximal_energy_R1_H4_R1
import Mathlib

/-!
Step H1 of the reduction R1.H4.R1 of `tricyclic-graph-maximal-energy`.

Two of the three cycle lengths are 3: the comparators use the sign of the product of the two triangles.
-/

section

namespace Bic
open Finset
def rel (n : ℕ) (i j : Fin n) : Prop :=
  (i.val < 6 ∧ j.val = (i.val + 1) % 6) ∨
  (6 ≤ i.val ∧ i.val < 12 ∧ j.val = (i.val - 6 + 1) % 6 + 6) ∨
  (12 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 0 ∧ j.val = 12) ∨ (i.val = 6 ∧ j.val = n - 1)
def P (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (rel n)
def S (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (j + 2) => x * S x (j + 1) + S x j
noncomputable def W {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (x : ℝ) : ℂ := by
  classical
  exact Matrix.det (Matrix.of fun i j : K => if i = j then (x : ℂ) else if G.Adj i j then Complex.I else 0)
inductive Peel {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) : Finset V → Prop
  | base : Peel G K K
  | add {T : Finset V} (w : V) : Peel G K T → w ∉ T → (∀ a ∈ T, ∀ b ∈ T, G.Adj w a → G.Adj w b → a = b) →
      Peel G K (insert w T)
def chainRel {B ι : Type} (k : ι → ℕ) (s t : ι → B) : (B ⊕ Σ i, Fin (k i)) → (B ⊕ Σ i, Fin (k i)) → Prop
  | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
  | .inl a, .inr p => (s p.1 = a ∧ p.2.val = 0) ∨ (t p.1 = a ∧ p.2.val + 1 = k p.1)
  | .inr p, .inr q => p.1 = q.1 ∧ q.2.val = p.2.val + 1
  | .inr _, .inl _ => False
def Chain {B ι : Type} (k : ι → ℕ) (s t : ι → B) : SimpleGraph (B ⊕ Σ i, Fin (k i)) := SimpleGraph.fromRel (chainRel k s t)
abbrev cyc1 (l : ℕ) := Chain (B := Fin 1) (ι := Fin 1) (fun _ => l - 1) (fun _ => 0) (fun _ => 0)
abbrev cyc2 (a b : ℕ) := Chain (B := Fin 2) (ι := Fin 2) ![a - 1, b - 1] (fun _ => 0) (fun _ => 1)
abbrev fig8 (r s : ℕ) := Chain (B := Fin 1) (ι := Fin 2) ![r - 1, s - 1] (fun _ => 0) (fun _ => 0)
abbrev dumb (r s d : ℕ) := Chain (B := Fin 2) (ι := Fin 3) ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1]
abbrev rng {U V : Type} [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V} (φ : H ↪g G) : Finset V := univ.map φ.toEmbedding
noncomputable def om (r : ℕ) : ℂ := -(-Complex.I) ^ r
noncomputable def zc (x : ℝ) (r : ℕ) : ℂ := (S x r : ℂ) + 2 * om r
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
def IsCyc (C : Finset V) (l : ℕ) : Prop :=
  3 ≤ l ∧ C.card = l ∧ (∀ x : ℝ, 0 < x → W G C x = S x (l + 2) + zc x l) ∧ ∀ z ∈ C, Peel G ∅ (C.erase z)
noncomputable def twoW (r s N : ℕ) (x : ℝ) : ℂ :=
  S x N + zc x r * S x (N - r) + zc x s * S x (N - s) + zc x r * zc x s * S x (N - r - s)
def IsTwo (K : Finset V) (r s : ℕ) : Prop :=
  3 ≤ r ∧ 3 ≤ s ∧ r + s ≤ K.card + 1 ∧ (∀ x : ℝ, 0 < x → W G K x = twoW r s (K.card + 2) x) ∧
  ∀ z ∈ K, Peel G ∅ (K.erase z) ∨ (∃ C, IsCyc G C r ∧ Peel G C (K.erase z)) ∨ (∃ C, IsCyc G C s ∧ Peel G C (K.erase z)) ∨
    ∃ C D, IsCyc G C r ∧ IsCyc G D s ∧ Disjoint C D ∧ (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) ∧ Peel G (C ∪ D) (K.erase z)
end
def f2 (r : ℕ) : ℝ := if r % 4 = 2 then 2 else 0
def g2 (r : ℕ) : ℝ := if r % 2 = 1 then 2 else 0
def zp (x : ℝ) (r : ℕ) : ℝ := S x r + f2 r
def twA (r s n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + zp x r * S x (n + 2 - r) + zp x s * S x (n + 2 - s) + (zp x r * zp x s + g2 r * g2 s) * S x (n + 2 - r - s)
def twB (r s n : ℕ) (x : ℝ) : ℝ :=
  g2 r * S x (n + 2 - r) + g2 s * S x (n + 2 - s) + (g2 r * zp x s + g2 s * zp x r) * S x (n + 2 - r - s)
def F (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * (S x 6 + 2) * S x (n - 4) + (S x 6 + 2) ^ 2 * S x (n - 10)
def fibc (x u v : ℝ) (j : ℕ) : ℝ := v * S x (j + 2) + u * S x (j + 1)
def exA : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, n, x => fibc x (x ^ 3 + 3 * x) (x ^ 4 + 5 * x ^ 2 + 2) (n - 4)
  | 1, 5, 5, n, x => fibc x (x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x)
      (x ^ 10 + 11 * x ^ 8 + 41 * x ^ 6 + 65 * x ^ 4 + 43 * x ^ 2 + 9) (n - 10)
  | 2, 2, 4, n, x => fibc x (x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4) (x ^ 7 + 8 * x ^ 5 + 15 * x ^ 3 + 8 * x) (n - 7)
  | 2, 4, 4, n, x => fibc x (x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4)
      (x ^ 9 + 10 * x ^ 7 + 32 * x ^ 5 + 40 * x ^ 3 + 16 * x) (n - 9)
  | 3, 3, 3, n, x => fibc x (x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x) (x ^ 8 + 9 * x ^ 6 + 24 * x ^ 4 + 25 * x ^ 2 + 9) (n - 8)
  | _, _, _, _, _ => 0
def ttM (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * x * S x (n - 1)
def ttD (n : ℕ) (x : ℝ) : ℝ := S x (n + 2) + 2 * x * S x (n - 1) + (x ^ 2 - 4) * S x (n - 4)
def wn : Fin 4 → ℝ → ℝ
  | 0, x => (40000 * x ^ 2 + 48 ^ 2) * (40000 * x ^ 2 + 62 ^ 2) * (40000 * x ^ 2 + 356 ^ 2) * (40000 * x ^ 2 + 356 ^ 2)
  | 1, x => (40000 * x ^ 2 + 36 ^ 2) * (40000 * x ^ 2 + 53 ^ 2) * (40000 * x ^ 2 + 163 ^ 2) * (40000 * x ^ 2 + 319 ^ 2)
  | 2, x => (40000 * x ^ 2 + 23 ^ 2) * (40000 * x ^ 2 + 49 ^ 2) * (40000 * x ^ 2 + 246 ^ 2) * (40000 * x ^ 2 + 246 ^ 2)
  | 3, x => (1000000 * x ^ 2 + 191 ^ 2) * (1000000 * x ^ 2 + 361 ^ 2) * (1000000 * x ^ 2 + 1803 ^ 2) * (1000000 * x ^ 2 + 1792 ^ 2)
def wd : Fin 4 → ℝ → ℝ
  | 0, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 149 ^ 2) * (40000 * x ^ 2 + 273 ^ 2) * (40000 * x ^ 2 + 401 ^ 2)
  | 1, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 125 ^ 2) * (40000 * x ^ 2 + 135 ^ 2) * (40000 * x ^ 2 + 312 ^ 2)
  | 2, x => 40000 * x ^ 2 * (40000 * x ^ 2 + 142 ^ 2) * (40000 * x ^ 2 + 142 ^ 2) * (40000 * x ^ 2 + 286 ^ 2)
  | 3, x => 1000000 * x ^ 2 * (1000000 * x ^ 2 + 678 ^ 2) * (1000000 * x ^ 2 + 1469 ^ 2) * (1000000 * x ^ 2 + 2001 ^ 2)
def WLeaf : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V) (w z : V) (x : ℝ),
  w ∉ T → z ∈ T → G.Adj w z → (∀ a ∈ T, G.Adj w a → a = z) → W G (insert w T) x = x * W G T x + W G (T.erase z) x
def WIsol : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V) (w : V) (x : ℝ),
  w ∉ T → (∀ a ∈ T, ¬ G.Adj w a) → W G (insert w T) x = x * W G T x
def WDisj : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (C D : Finset V) (x : ℝ),
  Disjoint C D → (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) → W G (C ∪ D) x = W G C x * W G D x
def WEmb : Prop := ∀ (U V : Type) [DecidableEq U] [DecidableEq V] [Fintype U] (H : SimpleGraph U) (G : SimpleGraph V)
  (φ : H ↪g G) (T : Finset U) (x : ℝ), W G (T.map φ.toEmbedding) x = W H T x
def PeelSub : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T U : Finset V),
  Peel G K T → U ⊆ T → Peel G (K ∩ U) U
def PeelTrans : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (J K T : Finset V),
  Peel G J K → Peel G K T → Peel G J T
def PeelCore : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (T : Finset V),
  ∃ K ⊆ T, Peel G K T ∧ ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
def ValCyc : Prop := ∀ x : ℝ, 0 < x → (∀ l, 3 ≤ l → W (cyc1 l) univ x = S x (l + 2) + zc x l) ∧
  ∀ a b, 1 ≤ a → 1 ≤ b → 3 ≤ a + b → W (cyc2 a b) univ x = S x (a + b + 2) + zc x (a + b)
def ValTwo : Prop := ∀ x : ℝ, 0 < x → ∀ r s, 3 ≤ r → 3 ≤ s → W (fig8 r s) univ x = twoW r s (r + s + 1) x ∧
  ∀ d, 1 ≤ d → W (dumb r s d) univ x = twoW r s (r + s + d + 1) x
def CoreTwo : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (r s : ℕ), 3 ≤ r → 3 ≤ s →
  (∀ φ : fig8 r s ↪g G, IsTwo G (rng φ) r s) ∧ ∀ d, 1 ≤ d → ∀ φ : dumb r s d ↪g G, IsTwo G (rng φ) r s
def LTwo : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V) (r s : ℕ), IsTwo G K r s → Peel G K T →
  ∀ x : ℝ, 0 < x → |(W G T x).re| ≤ twA r s T.card x ∧ |(W G T x).im| ≤ twB r s T.card x
def L33 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (K T : Finset V), IsTwo G K 3 3 → Peel G K T →
  ∀ x : ℝ, 0 < x → (x ≤ 2 → (W G T x).re ≤ ttM T.card x) ∧ (2 ≤ x → (W G T x).re ≤ ttD T.card x) ∧
    -(4 * S x (T.card - 4)) ≤ (W G T x).re
def Beat (n : ℕ) (A B : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → A x ^ 2 + B x ^ 2 < F n x ^ 2) ∨
  ∃ k : Fin 4, ∀ x : ℝ, 0 < x → wd k x * (A x ^ 2 + B x ^ 2) ≤ wn k x * F n x ^ 2
end Bic

end

section

namespace Tri
open Finset Bic
def rel (n : ℕ) (i j : Fin n) : Prop :=
  (i.val < 6 ∧ j.val = (i.val + 1) % 6) ∨
  (6 ≤ i.val ∧ i.val < 12 ∧ j.val = (i.val - 6 + 1) % 6 + 6) ∨
  (12 ≤ i.val ∧ i.val < 18 ∧ j.val = (i.val - 12 + 1) % 6 + 12) ∨
  (18 ≤ i.val ∧ j.val = i.val + 1) ∨ (i.val = 0 ∧ j.val = 18) ∨ (i.val = 6 ∧ j.val = 18) ∨
  (i.val = 12 ∧ j.val = n - 1)
def P (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (rel n)
def EndCyc {V : Type} [DecidableEq V] (G : SimpleGraph V) (C R K0 : Finset V) (u : V) (t : ℕ) : Prop :=
  IsCyc G C t ∧ C ∩ R = {u} ∧ (∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧ Peel G K0 R
def CycEmb {V : Type} [DecidableEq V] (G : SimpleGraph V) (C : Finset V) (t : ℕ) : Prop := ∃ ψ : cyc1 t ↪g G, rng ψ = C
def TwoEmb {V : Type} [DecidableEq V] (G : SimpleGraph V) (K : Finset V) (r s : ℕ) : Prop :=
  (∃ φ : fig8 r s ↪g G, rng φ = K) ∨ ∃ d, 1 ≤ d ∧ ∃ φ : dumb r s d ↪g G, rng φ = K
def F (n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + 3 * (S x 6 + 2) * S x (n - 4) + 3 * (S x 6 + 2) ^ 2 * S x (n - 10) + (S x 6 + 2) ^ 3 * S x (n - 16)
    - S x 7 ^ 2 * (S x (n - 12) + (S x 6 + 2) * S x (n - 18))
def cA (A B : ℕ → ℝ → ℝ) (t n : ℕ) (x : ℝ) : ℝ := A n x + zp x t * A (n - t) x + g2 t * B (n - t) x
def cB (A B : ℕ → ℝ → ℝ) (t n : ℕ) (x : ℝ) : ℝ := B n x + zp x t * B (n - t) x + g2 t * A (n - t) x
def triA (r s t : ℕ) : ℕ → ℝ → ℝ := cA (twA r s) (twB r s) t
def triB (r s t : ℕ) : ℕ → ℝ → ℝ := cB (twA r s) (twB r s) t
def hhA (t n : ℕ) (x : ℝ) : ℝ := triA 6 6 t n x - S x 7 ^ 2 * S x (n - 12)
noncomputable def ttU (n : ℕ) (x : ℝ) : ℝ := if x ≤ 2 then ttM n x else ttD n x
def ttL (n : ℕ) (x : ℝ) : ℝ := 4 * S x (n - 4)
noncomputable def t3A (t n : ℕ) (x : ℝ) : ℝ :=
  max (ttU n x + zp x t * ttU (n - t) x + (if t = 3 then 0 else g2 t * twB 3 3 (n - t) x))
    (ttL n x + zp x t * ttL (n - t) x + g2 t * twB 3 3 (n - t) x)
noncomputable def t3B (t n : ℕ) (x : ℝ) : ℝ :=
  if t = 3 then max (twB 3 3 n x + x * twB 3 3 (n - 3) x + 2 * ttU (n - 3) x) (2 * ttL (n - 3) x)
  else twB 3 3 n x + zp x t * twB 3 3 (n - t) x + g2 t * max (ttU (n - t) x) (ttL (n - t) x)
def exU : ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, x => x ^ 3 + 3 * x
  | 1, 5, 5, x => x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x
  | 2, 2, 4, x => x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4
  | 2, 4, 4, x => x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4
  | 3, 3, 3, x => x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x
  | _, _, _, _ => 0
def eA (a b c n : ℕ) (x : ℝ) : ℝ := if n + 2 = a + b + c then exU a b c x else exA a b c n x
def Beat (n : ℕ) (A B : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → A x ^ 2 + B x ^ 2 < F n x ^ 2) ∨
  ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
    ∀ x : ℝ, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * (A x ^ 2 + B x ^ 2) ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F n x ^ 2
def Rg (n : ℕ) : Prop := n = 20 ∨ 22 ≤ n
def Pair (a m r s t : ℕ) : Prop := (r = a ∧ s = a ∧ t = m) ∨ (r = a ∧ s = m ∧ t = a) ∨ (r = m ∧ s = a ∧ t = a)
def NTT : Prop := ∀ n m, Rg n → 3 ≤ m → m + 6 ≤ n + 2 → Beat n (t3A m n) (t3B m n)
end Tri

end

section

namespace Tri
open Bic Finset
def LTTE : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (C R K0 T : Finset V) (u : V) (r s t m : ℕ), Pair 3 m r s t →
  EndCyc G C R K0 u t → IsTwo G K0 r s → Peel G (C ∪ R) T → CycEmb G C t → TwoEmb G K0 r s → ∀ x : ℝ, 0 < x →
    |(W G T x).re| ≤ t3A m T.card x ∧ |(W G T x).im| ≤ t3B m T.card x
end Tri

end

section

namespace Bic.Ana
open Filter Topology Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem det_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    Complex.normSq (Matrix.det ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)))
      = ∏ i, (x ^ 2 + hA.eigenvalues i ^ 2) := by
  have hc : (A.map (algebraMap ℝ ℂ)).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    simp
  have h1 : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)
      = (-Complex.I) • (Matrix.scalar (Fin n) (Complex.I * x) - A.map (algebraMap ℝ ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      linear_combination (x : ℂ) * Complex.I_mul_I
    · simp [h, Matrix.diagonal]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, hc, Polynomial.eval_prod, map_mul, map_pow, map_prod]
  simp only [Complex.normSq_neg, Complex.normSq_I, one_pow, one_mul]
  refine prod_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply]; ring
end Bic.Ana

end

section

namespace Tri
open Finset Bic
theorem sq_le_of_abs {a A : ℝ} (h : |a| ≤ A) : a ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
theorem nsq (z : ℂ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
theorem peel_sub {V : Type} [DecidableEq V] {G : SimpleGraph V} {K T : Finset V} (h : Peel G K T) : K ⊆ T := by
  induction h with
  | base => exact Subset.rfl
  | add w _ _ _ ih => exact ih.trans (subset_insert _ _)
theorem card_end {n : ℕ} {G : SimpleGraph (Fin n)} {C R K0 : Finset (Fin n)} {u : Fin n} {t : ℕ}
    (hE : EndCyc G C R K0 u t) : 3 ≤ t ∧ K0.card + t ≤ n + 1 := by
  obtain ⟨⟨h3, hc, -, -⟩, hi, -, hp⟩ := hE
  have h1 := card_union_add_card_inter C R
  rw [hi, card_singleton, hc] at h1
  have h2 : (C ∪ R).card ≤ n := by simpa using card_le_univ (C ∪ R)
  have h3' := card_le_card (peel_sub hp)
  exact ⟨h3, by omega⟩
section
variable (A : All)
include A
end
end Tri

end

section

namespace Bic
theorem S_two (x : ℝ) : S x 2 = 1 := by simp [S]
theorem S_three (x : ℝ) : S x 3 = x := by simp [S]
theorem S_rec (x : ℝ) (j : ℕ) : S x (j + 2) = x * S x (j + 1) + S x j := rfl
theorem S_nn {x : ℝ} (hx : 0 < x) : ∀ j, 0 ≤ S x j
  | 0 => by simp [S]
  | 1 => by simp [S]
  | (j + 2) => by have := S_nn hx j; have := S_nn hx (j + 1); rw [S_rec]; positivity
theorem S_pos {x : ℝ} (hx : 0 < x) : ∀ j, 0 < S x (j + 2)
  | 0 => by simp [S]
  | (j + 1) => by
    rw [S_rec]
    have h1 := S_pos hx j
    have h2 := S_nn hx (j + 1)
    positivity
theorem S_add (x : ℝ) (a b : ℕ) : S x (a + b + 2) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    match b with
    | 0 => simp [S]
    | 1 => simp [S]; ring
    | (c + 2) =>
      have h1 := ih (c + 1) (by omega)
      have h2 := ih c (by omega)
      rw [show a + (c + 2) + 2 = (a + c + 2) + 2 by ring, S_rec, show a + c + 2 + 1 = a + (c + 1) + 2 by ring, h1, h2,
        S_rec x (c + 2), show c + 2 + 1 = (c + 1) + 2 by ring, S_rec x (c + 1), S_rec x c]
      ring
theorem fib_nn {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} {m : ℕ} (h : ∀ j, m ≤ j → x * f (j + 1) + f j ≤ f (j + 2))
    (h0 : 0 ≤ f m) (h1 : 0 ≤ f (m + 1)) : ∀ n, m ≤ n → 0 ≤ f n := by
  have key : ∀ j, 0 ≤ f (m + j) ∧ 0 ≤ f (m + j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, le_trans ?_ (h (m + j) (by omega))⟩
      have := ih.1; have := ih.2; positivity
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (key j).1
def Rec (x : ℝ) (m : ℕ) (f : ℕ → ℝ) : Prop := ∀ j, m ≤ j → f (j + 2) = x * f (j + 1) + f j
theorem Rec_S (x : ℝ) {m k : ℕ} (h : k ≤ m) : Rec x m (fun n => S x (n - k)) := by
  intro j hj
  simp only
  rw [show j + 2 - k = (j - k) + 2 by omega, show j + 1 - k = (j - k) + 1 by omega, S_rec]
theorem Rec_S' (x : ℝ) (m i : ℕ) : Rec x m (fun n => S x (n + i)) := by
  intro j _
  simp only
  rw [show j + 2 + i = (j + i) + 2 by ring, show j + 1 + i = (j + i) + 1 by ring, S_rec]
theorem Rec.add {x : ℝ} {m : ℕ} {f g : ℕ → ℝ} (hf : Rec x m f) (hg : Rec x m g) : Rec x m (fun n => f n + g n) :=
  fun j hj => by simp only [hf j hj, hg j hj]; ring
theorem Rec.mul {x : ℝ} {m : ℕ} {f : ℕ → ℝ} (c : ℝ) (hf : Rec x m f) : Rec x m (fun n => c * f n) :=
  fun j hj => by simp only [hf j hj]; ring
end Bic

end

section

namespace Bic.BicW
open Bic Finset
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
noncomputable def M (x : ℝ) (a b : V) : ℂ := by
  classical
  exact if a = b then (x : ℂ) else if G.Adj a b then Complex.I else 0
theorem M_self (x : ℝ) (a : V) : M G x a a = x := by simp [M]
theorem M_adj {x : ℝ} {a b : V} (h : G.Adj a b) : M G x a b = Complex.I := by
  simp [M, h.ne, h]
theorem M_zero {x : ℝ} {a b : V} (h : a ≠ b) (h' : ¬ G.Adj a b) : M G x a b = 0 := by
  simp [M, h, h']
theorem W_eq {α : Type} [Fintype α] [DecidableEq α] (K : Finset V) (x : ℝ) (f : α → V)
    (hf : Function.Injective f) (hK : ∀ v, v ∈ K ↔ ∃ a, f a = v) :
    W G K x = Matrix.det (Matrix.of fun a b : α => M G x (f a) (f b)) := by
  classical
  have hmem : ∀ a, f a ∈ K := fun a => (hK _).2 ⟨a, rfl⟩
  let g : α → K := fun a => ⟨f a, hmem a⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact hf (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨a, ha⟩ := (hK v).1 hv
      exact ⟨a, Subtype.ext ha⟩
  unfold W
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.ofBijective_apply, M, g, Subtype.mk.injEq]
theorem W_sub (K : Finset V) (x : ℝ) :
    W G K x = Matrix.det (Matrix.of fun a b : K => M G x a.1 b.1) :=
  W_eq G K x (fun a : K => a.1) Subtype.val_injective (fun v => by simp)
theorem disj (C D : Finset V) (x : ℝ) (hd : Disjoint C D) (h : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) :
    W G (C ∪ D) x = W G C x * W G D x := by
  have hne : ∀ a ∈ C, ∀ b ∈ D, a ≠ b := by
    intro a ha b hb e
    subst e
    exact Finset.disjoint_left.1 hd ha hb
  have hf : Function.Injective (Sum.elim (fun a : C => a.1) (fun b : D => b.1)) := by
    rintro (a | a) (b | b) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact absurd e (hne _ a.2 _ b.2)
    · exact absurd e.symm (hne _ b.2 _ a.2)
    · exact congrArg Sum.inr (Subtype.ext e)
  rw [W_eq G (C ∪ D) x _ hf (fun v => by simp), W_sub G C, W_sub G D,
    ← Matrix.det_fromBlocks_zero₂₁ _ (0 : Matrix C D ℂ)]
  congr 1
  ext (a | a) (b | b)
  · rfl
  · exact M_zero G (hne _ a.2 _ b.2) (h _ a.2 _ b.2)
  · exact M_zero G (hne _ b.2 _ a.2).symm (fun e => h _ b.2 _ a.2 e.symm)
  · rfl
theorem isol (T : Finset V) (w : V) (x : ℝ) (hw : w ∉ T) (h : ∀ a ∈ T, ¬ G.Adj w a) :
    W G (insert w T) x = x * W G T x := by
  rw [Finset.insert_eq, disj G {w} T x (by simpa using hw) (by simpa using h)]
  congr 1
  rw [W_eq G {w} x (fun _ : Unit => w) (fun _ _ _ => rfl) (fun v => by simp [eq_comm])]
  simp [M_self]
theorem leaf (T : Finset V) (w z : V) (x : ℝ) (hw : w ∉ T) (hz : z ∈ T) (hwz : G.Adj w z)
    (huniq : ∀ a ∈ T, G.Adj w a → a = z) :
    W G (insert w T) x = x * W G T x + W G (T.erase z) x := by
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃ (T.erase z : Finset V)) :=
    ⟨_, ⟨(T.erase z).equivFin.symm⟩⟩
  let g : Fin m → V := fun i => (e i).1
  have hg : Function.Injective g := fun a b h => e.injective (Subtype.ext h)
  have hgT : ∀ i, g i ∈ T ∧ g i ≠ z := fun i =>
    ⟨Finset.mem_of_mem_erase (e i).2, Finset.ne_of_mem_erase (e i).2⟩
  have hgr : ∀ v, v ∈ T.erase z ↔ ∃ i, g i = v := by
    intro v
    constructor
    · intro hv
      exact ⟨e.symm ⟨v, hv⟩, by simp [g]⟩
    · rintro ⟨i, rfl⟩
      exact (e i).2
  let f1 : Fin (m + 1) → V := Fin.cons z g
  have hf1 : Function.Injective f1 := by
    refine Fin.cons_injective_iff.2 ⟨?_, hg⟩
    rintro ⟨i, hi⟩
    exact (hgT i).2 hi
  have hf1r : ∀ v, v ∈ T ↔ ∃ a, f1 a = v := by
    intro v
    rw [Fin.exists_fin_succ]
    simp only [f1, Fin.cons_zero, Fin.cons_succ]
    rw [← hgr, Finset.mem_erase]
    constructor
    · intro hv
      by_cases h : v = z
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hv⟩
    · rintro (rfl | h)
      · exact hz
      · exact h.2
  let f : Fin (m + 2) → V := Fin.cons w f1
  have hf : Function.Injective f := by
    refine Fin.cons_injective_iff.2 ⟨?_, hf1⟩
    rintro ⟨i, hi⟩
    exact hw ((hf1r w).2 ⟨i, hi⟩)
  have hfr : ∀ v, v ∈ insert w T ↔ ∃ a, f a = v := by
    intro v
    rw [Fin.exists_fin_succ, Finset.mem_insert, hf1r]
    simp only [f, Fin.cons_zero, Fin.cons_succ, eq_comm]
  have f0 : f 0 = w := rfl
  have fs : ∀ i, f i.succ = f1 i := fun i => rfl
  have f10 : f1 0 = z := rfl
  have f1s : ∀ i, f1 i.succ = g i := fun i => rfl
  rw [W_eq G _ x f hf hfr, W_eq G T x f1 hf1 hf1r, W_eq G _ x g hg hgr,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin m, M G x w (g i) = 0 := fun i =>
    M_zero G (fun h => hw (by rw [h]; exact (hgT i).1)) (fun h => (hgT i).2 (huniq _ (hgT i).1 h))
  have hsum : ∀ h : Fin m → ℂ,
      (∑ i : Fin m, (-1) ^ ((i.succ.succ : Fin (m + 2)) : ℕ) *
        (Matrix.of fun a b => M G x (f a) (f b)) 0 i.succ.succ * h i) = 0 := by
    intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Matrix.of_apply, f0, fs, f1s, hrest]
  rw [hsum, add_zero]
  have h00 : (Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ (Fin.succAbove 0)
      = Matrix.of fun a b => M G x (f1 a) (f1 b) := by
    ext a b
    simp [fs]
  have h01 : Matrix.det ((Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ
        (Fin.succAbove (Fin.succ 0)))
      = Complex.I * Matrix.det (Matrix.of fun a b => M G x (g a) (g b)) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hc : ∀ i : Fin m, M G x (g i) w = 0 := fun i =>
      M_zero G (fun h => hw (by rw [← h]; exact (hgT i).1))
        (fun h => (hgT i).2 (huniq _ (hgT i).1 h.symm))
    have e0 : (Fin.succ (0 : Fin (m + 1))).succAbove 0 = 0 :=
      Fin.succ_succAbove_zero 0
    rw [Finset.sum_eq_zero, add_zero]
    · have hsub : ((Matrix.of fun a b => M G x (f a) (f b)).submatrix Fin.succ
            (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ
          = Matrix.of fun a b => M G x (g a) (g b) := by
        ext a b
        simp [fs, f1s]
      rw [hsub]
      have f11 : f 1 = z := rfl
      simp [f0, f11, M_adj G hwz.symm]
    · intro i _
      simp [f0, fs, f1s, hc]
  rw [h00, h01]
  simp only [Matrix.of_apply, f0, fs, f10, M_self, M_adj G hwz, Fin.val_zero, Fin.val_succ]
  linear_combination
    (-(Matrix.det (Matrix.of fun a b => M G x (g a) (g b)))) * Complex.I_sq
theorem peel_le {K T : Finset V} (h : Peel G K T) : K ⊆ T := by
  induction h with
  | base => exact Finset.Subset.refl _
  | add w _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)
theorem peelSub {K T : Finset V} (h : Peel G K T) : ∀ U ⊆ T, Peel G (K ∩ U) U := by
  induction h with
  | base =>
    intro U hU
    rw [Finset.inter_eq_right.2 hU]
    exact Peel.base
  | @add T w hP hw hn ih =>
    intro U hU
    have hsub : U.erase w ⊆ T := Finset.subset_insert_iff.1 hU
    by_cases hwU : w ∈ U
    · have hwK : w ∉ K := fun hk => hw (peel_le G hP hk)
      have e : K ∩ U.erase w = K ∩ U := by
        rw [Finset.inter_erase, Finset.erase_eq_of_notMem]
        exact fun h => hwK (Finset.mem_inter.1 h).1
      have := Peel.add (G := G) w (ih _ hsub) (Finset.notMem_erase w U)
        (fun a ha b hb => hn a (hsub ha) b (hsub hb))
      rwa [Finset.insert_erase hwU, e] at this
    · rw [Finset.erase_eq_of_notMem hwU] at hsub
      exact ih U hsub
theorem peelTrans {J K T : Finset V} (h1 : Peel G J K) (h2 : Peel G K T) : Peel G J T := by
  induction h2 with
  | base => exact h1
  | add w _ hw hn ih => exact Peel.add w ih hw hn
theorem peelCore (T : Finset V) :
    ∃ K ⊆ T, Peel G K T ∧ ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    by_cases h : ∀ v ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
    · exact ⟨T, Finset.Subset.refl _, Peel.base, h⟩
    · push Not at h
      obtain ⟨v, hv, hn⟩ := h
      obtain ⟨K, hK, hP, hdeg⟩ := ih _ (Finset.erase_ssubset hv)
      refine ⟨K, hK.trans (Finset.erase_subset _ _), ?_, hdeg⟩
      have := Peel.add (G := G) v hP (Finset.notMem_erase v T) (fun a ha b hb h1 h2 => by
        by_contra hab
        exact hn a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab h1 h2)
      rwa [Finset.insert_erase hv] at this
end
theorem wLeaf : WLeaf := fun _ _ G T w z x hw hz hwz hu => leaf G T w z x hw hz hwz hu
theorem wIsol : WIsol := fun _ _ G T w x hw h => isol G T w x hw h
theorem wDisj : WDisj := fun _ _ G C D x hd h => disj G C D x hd h
theorem wEmb : WEmb := by
  intro U V _ _ _ H G φ T x
  rw [W_sub H T x]
  rw [W_eq G (T.map φ.toEmbedding) x (fun a : T => φ a.1)
    (fun a b h => Subtype.ext (φ.injective h))
    (fun v => by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a.1, a.2, rfl⟩)]
  congr 1
  ext a b
  simp only [Matrix.of_apply, M, φ.injective.eq_iff]
  split_ifs with h1 h2 h3 h3
  · rfl
  · rfl
  · exact absurd (φ.map_adj_iff.1 h2) h3
  · exact absurd (φ.map_adj_iff.2 h3) h2
  · rfl
theorem peelSubI : PeelSub := fun _ _ G _ _ U h hU => peelSub G h U hU
theorem peelTransI : PeelTrans := fun _ _ G _ _ _ h1 h2 => peelTrans G h1 h2
theorem peelCoreI : PeelCore := fun _ _ G T => peelCore G T
end Bic.BicW

end

section

namespace Bic.BicLeaf
open Bic Finset
theorem xS {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 1 ≤ j) : x * S x j ≤ S x (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [S_rec]
  linarith [S_nn hx i]
theorem S_pos2 {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 2 ≤ j) : 0 < S x j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  exact S_pos hx i
theorem xS_lt {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 3 ≤ j) : x * S x j < S x (j + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [S_rec]
  linarith [S_pos2 hx (show 2 ≤ i by omega)]
theorem S_even {x : ℝ} (hx : 0 < x) (k : ℕ) : 1 ≤ S x (2 * k) := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, S_rec]
    have := mul_nonneg hx.le (S_nn hx (2 * k + 1))
    linarith
def Good (x : ℝ) (c : ℕ) (A : ℕ → ℝ) : Prop :=
  (∀ n, c ≤ n + 1 → A (n + 2) = x * A (n + 1) + A n) ∧ (∀ n, c ≤ n → x * A n ≤ A (n + 1))
theorem good_S {x : ℝ} (hx : 0 < x) {c : ℕ} (i k : ℕ) (h : k + 1 ≤ c + i) : Good x c (fun n => S x (n + i - k)) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only
    rw [show n + 2 + i - k = (n + i - k) + 2 by omega, show n + 1 + i - k = (n + i - k) + 1 by omega, S_rec]
  · simp only
    rw [show n + 1 + i - k = (n + i - k) + 1 by omega]
    exact xS hx (by omega)
theorem Good.add {x : ℝ} {c : ℕ} {A B : ℕ → ℝ} (hA : Good x c A) (hB : Good x c B) : Good x c (fun n => A n + B n) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [hA.1 n hn, hB.1 n hn]; ring
  · simp only [mul_add]; exact add_le_add (hA.2 n hn) (hB.2 n hn)
theorem Good.mul {x : ℝ} {c : ℕ} {A : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hA : Good x c A) : Good x c (fun n => a * A n) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [hA.1 n hn]; ring
  · simp only
    have := mul_le_mul_of_nonneg_left (hA.2 n hn) ha
    linarith
theorem good_zero (x : ℝ) (c : ℕ) : Good x c (fun _ => 0) := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
theorem peel_sub {K T : Finset V} (h : Peel G K T) : K ⊆ T := by
  induction h with
  | base => exact subset_rfl
  | add w _ _ _ ih => exact ih.trans (subset_insert _ _)
theorem lin (f : ℂ →ₗ[ℝ] ℝ) (x : ℝ) (a b : ℂ) : f ((x : ℂ) * a + b) = x * f a + f b := by
  rw [← Complex.real_smul, map_add, map_smul, smul_eq_mul]
theorem inter_erase {K T : Finset V} (h : K ⊆ T) (z : V) : K ∩ T.erase z = K.erase z := by
  ext a
  simp only [mem_inter, mem_erase]
  exact ⟨fun ha => ⟨ha.2.1, ha.1⟩, fun ha => ⟨ha.2, ha.1, h ha.2⟩⟩
theorem core (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (K : Finset V) (x : ℝ) (hx : 0 < x) (f : ℂ →ₗ[ℝ] ℝ)
    (A : ℕ → ℝ) (hA : Good x K.card A) (hK : f (W G K x) ≤ A K.card)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → f (W G U x) ≤ A U.card) :
    ∀ T, Peel G K T → f (W G T x) ≤ A T.card := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro h
    cases h with
    | base => exact hK
    | @add T' w h' hw huniq =>
      have hT' : T' ⊂ insert w T' := ssubset_insert hw
      have hKT := peel_sub h'
      have hcard := card_le_card hKT
      rw [card_insert_of_notMem hw]
      by_cases hz : ∃ z ∈ T', G.Adj w z
      · obtain ⟨z, hz, hadj⟩ := hz
        rw [hL V G T' w z x hw hz hadj (fun a ha haw => huniq a ha z hz haw hadj), lin]
        have hU : T'.erase z ⊂ insert w T' := (erase_subset _ _).trans_ssubset hT'
        have hP := hS V G K T' (T'.erase z) h' (erase_subset _ _)
        rw [inter_erase hKT] at hP
        have h2 : f (W G (T'.erase z) x) ≤ A (T'.erase z).card := by
          by_cases hzK : z ∈ K
          · exact hdel z hzK _ hP
          · rw [erase_eq_of_notMem hzK] at hP
            exact ih _ hU hP
        have h1 := ih _ hT' h'
        have hm : (T'.erase z).card + 1 = T'.card := card_erase_add_one hz
        rw [← hm] at h1 hcard ⊢
        rw [hA.1 _ hcard]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hx.le) h2
      · rw [hI V G T' w x hw (fun a ha haw => hz ⟨a, ha, haw⟩), ← add_zero ((x : ℂ) * W G T' x), lin,
          map_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left (ih _ hT' h') hx.le).trans (hA.2 _ hcard)
theorem core_lt (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (K : Finset V) (x : ℝ) (hx : 0 < x) (f : ℂ →ₗ[ℝ] ℝ)
    (A : ℕ → ℝ) (hA : Good x K.card A) (hlt : ∀ n, K.card ≤ n → x * A n < A (n + 1)) (hK : f (W G K x) ≤ A K.card)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → f (W G U x) < A U.card) :
    ∀ T, Peel G K T → T ≠ K → f (W G T x) < A T.card := by
  have le := core hL hI hS K x hx f A hA hK (fun z hz U hU => (hdel z hz U hU).le)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro h hne
    cases h with
    | base => exact absurd rfl hne
    | @add T' w h' hw huniq =>
      have hT' : T' ⊂ insert w T' := ssubset_insert hw
      have hKT := peel_sub h'
      have hcard := card_le_card hKT
      rw [card_insert_of_notMem hw]
      by_cases hz : ∃ z ∈ T', G.Adj w z
      · obtain ⟨z, hz, hadj⟩ := hz
        rw [hL V G T' w z x hw hz hadj (fun a ha haw => huniq a ha z hz haw hadj), lin]
        have hU : T'.erase z ⊂ insert w T' := (erase_subset _ _).trans_ssubset hT'
        have hP := hS V G K T' (T'.erase z) h' (erase_subset _ _)
        rw [inter_erase hKT] at hP
        have hm : (T'.erase z).card + 1 = T'.card := card_erase_add_one hz
        have goal : x * f (W G T' x) + f (W G (T'.erase z) x) < x * A T'.card + A (T'.erase z).card := by
          by_cases hzK : z ∈ K
          · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le _ h') hx.le) (hdel z hzK _ hP)
          · rw [erase_eq_of_notMem hzK] at hP
            have hne' : T' ≠ K := fun e => hzK (e ▸ hz)
            exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (ih _ hT' h' hne') hx) (le _ hP)
        rw [← hm] at goal hcard ⊢
        rw [hA.1 _ hcard]
        exact goal
      · rw [hI V G T' w x hw (fun a ha haw => hz ⟨a, ha, haw⟩), ← add_zero ((x : ℂ) * W G T' x), lin,
          map_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left (le _ h') hx.le).trans_lt (hlt _ hcard)
theorem core_abs (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (K : Finset V) (x : ℝ) (hx : 0 < x) (f : ℂ →ₗ[ℝ] ℝ)
    (A : ℕ → ℝ) (hA : Good x K.card A) (hK : |f (W G K x)| ≤ A K.card)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → |f (W G U x)| ≤ A U.card) :
    ∀ T, Peel G K T → |f (W G T x)| ≤ A T.card := by
  intro T hT
  rw [abs_le]
  have h1 := core hL hI hS K x hx f A hA (abs_le.1 hK).2 (fun z hz U hU => (abs_le.1 (hdel z hz U hU)).2) T hT
  have h2 := core hL hI hS K x hx (-f) A hA (by have := (abs_le.1 hK).1; simp only [LinearMap.neg_apply]; linarith)
    (fun z hz U hU => by have := (abs_le.1 (hdel z hz U hU)).1; simp only [LinearMap.neg_apply]; linarith) T hT
  simp only [LinearMap.neg_apply] at h2
  exact ⟨by linarith, h1⟩
theorem W_empty (x : ℝ) : W G ∅ x = 1 := by
  unfold W
  exact Matrix.det_isEmpty
theorem forest (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (x : ℝ) (hx : 0 < x) (U : Finset V) (h : Peel G ∅ U) :
    0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) ∧ (W G U x).im = 0 := by
  have key : ∀ (f : ℂ →ₗ[ℝ] ℝ) (A : ℕ → ℝ), Good x 0 A → f 1 ≤ A 0 → f (W G U x) ≤ A U.card := by
    intro f A hA h1
    refine core hL hI hS ∅ x hx f A (by simpa using hA) (by simpa [W_empty] using h1) ?_ U h
    intro z hz
    simp at hz
  have a := key Complex.reLm (fun n => S x (n + 2 - 0)) (good_S hx 2 0 (by omega)) (by simp [S])
  have b := key (-Complex.reLm) (fun _ => 0) (good_zero x 0) (by simp)
  have c := key Complex.imLm (fun _ => 0) (good_zero x 0) (by simp)
  have d := key (-Complex.imLm) (fun _ => 0) (good_zero x 0) (by simp)
  simp only [LinearMap.neg_apply, Complex.reLm_coe, Complex.imLm_coe, Nat.sub_zero] at a b c d
  exact ⟨by linarith, a, by linarith⟩
theorem peel_append {D F : Finset V} (h : Peel G ∅ F) (hd : Disjoint D F) (hn : ∀ a ∈ D, ∀ b ∈ F, ¬ G.Adj a b) :
    Peel G D (D ∪ F) := by
  induction h with
  | base => rw [union_empty]; exact Peel.base
  | @add T w _ hw huniq ih =>
    have h1 := ih (hd.mono_right (subset_insert _ _)) (fun a ha b hb => hn a ha b (mem_insert_of_mem hb))
    have hwD : w ∉ D := fun hwD => disjoint_left.1 hd hwD (mem_insert_self _ _)
    rw [union_insert]
    refine Peel.add w h1 (by simp [hw, hwD]) ?_
    intro a ha b hb haw hbw
    have mem : ∀ c ∈ D ∪ T, G.Adj w c → c ∈ T := by
      intro c hc hcw
      rcases mem_union.1 hc with hc | hc
      · exact absurd hcw.symm (hn c hc w (mem_insert_self _ _))
      · exact hc
    exact huniq a (mem a ha haw) b (mem b hb hbw) haw hbw
end
theorem om_cases (r : ℕ) : om r = if r % 4 = 0 then -1 else if r % 4 = 1 then Complex.I
    else if r % 4 = 2 then 1 else -Complex.I := by
  have h4 : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  have e : (-Complex.I) ^ r = (-Complex.I) ^ (r % 4) := by
    conv_lhs => rw [← Nat.div_add_mod r 4, pow_add, pow_mul, h4, one_pow, one_mul]
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold om
  rw [e]
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp [pow_succ]
def h0 (r : ℕ) : ℝ := if r % 4 = 0 then 2 else 0
theorem om_re (r : ℕ) : (om r).re = (f2 r - h0 r) / 2 := by
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [om_cases]
  unfold f2 h0
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp
theorem om_im (r : ℕ) : |(om r).im| = g2 r / 2 := by
  have : r % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : r % 2 = r % 4 % 2 := by omega
  rw [om_cases]
  unfold g2
  rw [e]
  generalize r % 4 = m at this ⊢
  interval_cases m <;> simp
theorem f2_nn (r : ℕ) : 0 ≤ f2 r := by unfold f2; split_ifs <;> norm_num
theorem g2_nn (r : ℕ) : 0 ≤ g2 r := by unfold g2; split_ifs <;> norm_num
theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := add_nonneg (S_nn hx r) (f2_nn r)
theorem zp_pos {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 2 ≤ r) : 0 < zp x r := add_pos_of_pos_of_nonneg (S_pos2 hx hr) (f2_nn r)
theorem zc_re (x : ℝ) (r : ℕ) : (zc x r).re = S x r + f2 r - h0 r := by
  simp [zc, Complex.mul_re, om_re]; ring
theorem zc_im (x : ℝ) (r : ℕ) : |(zc x r).im| = g2 r := by
  have e : (zc x r).im = 2 * (om r).im := by simp [zc, Complex.mul_im]
  rw [e, abs_mul, om_im, abs_two]; ring
theorem zc_abs {x : ℝ} (hx : 0 < x) (r : ℕ) : |(zc x r).re| ≤ zp x r := by
  rw [zc_re, abs_le]
  unfold zp
  have hS := S_nn hx r
  have hf := f2_nn r
  by_cases h : r % 4 = 0
  · have h1 := S_even hx (r / 2)
    rw [show 2 * (r / 2) = r by omega] at h1
    have e : h0 r = 2 := if_pos h
    have e' : f2 r = 0 := if_neg (by omega)
    rw [e, e']
    constructor <;> linarith
  · have e : h0 r = 0 := if_neg h
    rw [e]
    constructor <;> linarith
theorem cyc_low {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ S x (r + 2) + (zc x r).re := by
  rw [zc_re]
  have hS := S_nn hx r
  have hS2 := S_nn hx (r + 2)
  have hf := f2_nn r
  by_cases h : r % 4 = 0
  · have h1 := S_even hx (r / 2)
    have h2 := S_even hx (r / 2 + 1)
    rw [show 2 * (r / 2) = r by omega] at h1
    rw [show 2 * (r / 2 + 1) = r + 2 by omega] at h2
    have e : h0 r = 2 := if_pos h
    linarith
  · have e : h0 r = 0 := if_neg h
    rw [e]
    linarith
theorem bil_re {a b c d A B C D P Q R T : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    |T + a * P + c * Q + (a * c - b * d) * R| ≤ T + A * P + C * Q + (A * C + B * D) * R := by
  have m : ∀ {u U v : ℝ}, |u| ≤ U → 0 ≤ v → |u * v| ≤ U * v := fun h hv => by
    rw [abs_mul, abs_of_nonneg hv]; exact mul_le_mul_of_nonneg_right h hv
  have p : ∀ {u U v V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun h h' => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have h3 : |a * c - b * d| ≤ A * C + B * D := (abs_sub _ _).trans (add_le_add (p ha hc) (p hb hd))
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_of_nonneg hT).le (m ha hP))) (m hc hQ))) (m h3 hR))
theorem bil_im {a b c d A B C D P Q R : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) :
    |b * P + d * Q + (b * C' + d * A') * 0 + (a * d + b * c) * R| ≤ B * P + D * Q + (B * C + D * A) * R := by
  have m : ∀ {u U v : ℝ}, |u| ≤ U → 0 ≤ v → |u * v| ≤ U * v := fun h hv => by
    rw [abs_mul, abs_of_nonneg hv]; exact mul_le_mul_of_nonneg_right h hv
  have p : ∀ {u U v V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun h h' => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have h3 : |a * d + b * c| ≤ B * C + D * A := by
    refine (abs_add_le _ _).trans ?_
    have := add_le_add (p ha hd) (p hb hc)
    linarith
  rw [mul_zero, add_zero]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (m hb hP) (m hd hQ))) (m h3 hR))
theorem good_twA {x : ℝ} (hx : 0 < x) {r s c : ℕ} (h : r + s ≤ c + 1) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    Good x c (fun n => twA r s n x) := by
  unfold twA
  simp only [Nat.sub_sub]
  exact (((good_S hx 2 0 (by omega)).add ((good_S hx 2 r (by omega)).mul (zp_nn hx r))).add
    ((good_S hx 2 s (by omega)).mul (zp_nn hx s))).add
    ((good_S hx 2 (r + s) (by omega)).mul (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s))
      (mul_nonneg (g2_nn r) (g2_nn s))))
theorem good_twB {x : ℝ} (hx : 0 < x) {r s c : ℕ} (h : r + s ≤ c + 1) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    Good x c (fun n => twB r s n x) := by
  unfold twB
  simp only [Nat.sub_sub]
  exact (((good_S hx 2 r (by omega)).mul (g2_nn r)).add ((good_S hx 2 s (by omega)).mul (g2_nn s))).add
    ((good_S hx 2 (r + s) (by omega)).mul (add_nonneg (mul_nonneg (g2_nn r) (zp_nn hx s))
      (mul_nonneg (g2_nn s) (zp_nn hx r))))
theorem twA_strict {x : ℝ} (hx : 0 < x) {r s c : ℕ} (h : r + s ≤ c + 1) (hs : 3 ≤ s) (hr : 3 ≤ r) (n : ℕ)
    (hn : c ≤ n) : x * twA r s n x < twA r s (n + 1) x := by
  have g := (((good_S hx (c := c) 2 r (by omega)).mul (zp_nn hx r)).add
    ((good_S hx 2 s (by omega)).mul (zp_nn hx s))).add
    ((good_S hx 2 (r + s) (by omega)).mul (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s))
      (mul_nonneg (g2_nn r) (g2_nn s))))
  have a := g.2 n hn
  have b := xS_lt hx (show 3 ≤ n + 2 by omega)
  simp only at a
  unfold twA
  simp only [Nat.sub_sub]
  rw [show n + 1 + 2 = n + 2 + 1 by omega] at a ⊢
  linarith
theorem twA_forest {x : ℝ} (hx : 0 < x) {r s n : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (hn : r + s ≤ n + 2) :
    S x (n + 2) < twA r s n x := by
  unfold twA
  have a := mul_pos (zp_pos hx (show 2 ≤ r by omega)) (S_pos2 hx (show 2 ≤ n + 2 - r by omega))
  have b := mul_nonneg (zp_nn hx s) (S_nn hx (n + 2 - s))
  have c := mul_nonneg (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s)) (mul_nonneg (g2_nn r) (g2_nn s)))
    (S_nn hx (n + 2 - r - s))
  linarith
theorem twA_cyc {x : ℝ} (hx : 0 < x) {r s n l : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (hn : r + s ≤ n + 2) (hl : l = r ∨ l = s) :
    S x (n + 2) + zp x l * S x (n + 2 - l) < twA r s n x := by
  unfold twA
  have a := mul_pos (zp_pos hx (show 2 ≤ r by omega)) (S_pos2 hx (show 2 ≤ n + 2 - r by omega))
  have b := mul_pos (zp_pos hx (show 2 ≤ s by omega)) (S_pos2 hx (show 2 ≤ n + 2 - s by omega))
  have c := mul_nonneg (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s)) (mul_nonneg (g2_nn r) (g2_nn s)))
    (S_nn hx (n + 2 - r - s))
  rcases hl with rfl | rfl <;> linarith
theorem twB_cyc {x : ℝ} (hx : 0 < x) {r s n l : ℕ} (hl : l = r ∨ l = s) :
    g2 l * S x (n + 2 - l) ≤ twB r s n x := by
  unfold twB
  have a := mul_nonneg (g2_nn r) (S_nn hx (n + 2 - r))
  have b := mul_nonneg (g2_nn s) (S_nn hx (n + 2 - s))
  have c := mul_nonneg (add_nonneg (mul_nonneg (g2_nn r) (zp_nn hx s)) (mul_nonneg (g2_nn s) (zp_nn hx r)))
    (S_nn hx (n + 2 - r - s))
  rcases hl with rfl | rfl <;> linarith
theorem twB_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twB r s n x :=
  add_nonneg (add_nonneg (mul_nonneg (g2_nn r) (S_nn hx _)) (mul_nonneg (g2_nn s) (S_nn hx _)))
    (mul_nonneg (add_nonneg (mul_nonneg (g2_nn r) (zp_nn hx s)) (mul_nonneg (g2_nn s) (zp_nn hx r))) (S_nn hx _))
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
theorem cycle (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x) (C : Finset V) (l : ℕ)
    (hC : IsCyc G C l) (U : Finset V) (h : Peel G C U) :
    0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) + zp x l * S x (U.card + 2 - l) ∧
      |(W G U x).im| ≤ g2 l * S x (U.card + 2 - l) := by
  obtain ⟨hl, hcard, hW, hdel⟩ := hC
  have hW' := hW x hx
  have F : ∀ z ∈ C, ∀ U, Peel G (C.erase z) U →
      0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) ∧ (W G U x).im = 0 :=
    fun z hz U hU => forest hL hI hS x hx U (hT V G _ _ _ (hdel z hz) hU)
  have e2 : S x (l + 2 - l) = 1 := by rw [show l + 2 - l = 2 by omega, S_two]
  have hre : (W G C x).re = S x (l + 2) + (zc x l).re := by rw [hW']; simp
  have him : (W G C x).im = (zc x l).im := by rw [hW']; simp
  have hg : Good x C.card (fun n => g2 l * S x (n + 2 - l)) := (good_S hx 2 l (by omega)).mul (g2_nn l)
  have a := core hL hI hS C x hx Complex.reLm (fun n => S x (n + 2 - 0) + zp x l * S x (n + 2 - l))
    ((good_S hx 2 0 (by omega)).add ((good_S hx 2 l (by omega)).mul (zp_nn hx l)))
    (by
      simp only [Complex.reLm_coe, Nat.sub_zero]
      rw [hre, hcard, e2, mul_one]
      have := (abs_le.1 (zc_abs hx l)).2
      linarith)
    (fun z hz U hU => by
      simp only [Complex.reLm_coe, Nat.sub_zero]
      have := (F z hz U hU).2.1
      have := mul_nonneg (zp_nn hx l) (S_nn hx (U.card + 2 - l))
      linarith) U h
  have b := core hL hI hS C x hx (-Complex.reLm) (fun _ => 0) (good_zero _ _)
    (by
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      rw [hre]
      have := cyc_low hx l
      linarith)
    (fun z hz U hU => by
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      linarith [(F z hz U hU).1]) U h
  have c := core_abs hL hI hS C x hx Complex.imLm _ hg
    (by
      simp only [Complex.imLm_coe]
      rw [him, hcard, e2, mul_one, zc_im])
    (fun z hz U hU => by
      simp only [Complex.imLm_coe]
      rw [(F z hz U hU).2.2, abs_zero]
      exact mul_nonneg (g2_nn l) (S_nn hx _)) U h
  simp only [LinearMap.neg_apply, Complex.reLm_coe, Complex.imLm_coe, Nat.sub_zero] at a b c
  exact ⟨by linarith, a, c⟩
theorem cycle_abs (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x) (C : Finset V) (l : ℕ)
    (hC : IsCyc G C l) (U : Finset V) (h : Peel G C U) :
    |(W G U x).re| ≤ S x (U.card + 2) + zp x l * S x (U.card + 2 - l) := by
  have := cycle hL hI hS hT x hx C l hC U h
  rw [abs_of_nonneg this.1]
  exact this.2.1
theorem union_erase_del (hT : PeelTrans) {C D : Finset V} {l : ℕ} (hC : IsCyc G C l) (hd : Disjoint C D)
    (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) {z : V} (hz : z ∈ C) {U : Finset V} (h : Peel G ((C ∪ D).erase z) U) :
    Peel G D U := by
  have e : (C ∪ D).erase z = D ∪ C.erase z := by
    rw [union_comm, erase_union_distrib, erase_eq_of_notMem (disjoint_left.1 hd hz)]
  rw [e] at h
  refine hT V G _ _ _ (peel_append (hC.2.2.2 z hz) (hd.symm.mono_right (erase_subset _ _)) ?_) h
  exact fun a ha b hb hab => hn b (mem_of_mem_erase hb) a ha hab.symm
theorem dbl (hL : WLeaf) (hI : WIsol) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x) {C D : Finset V} {r s : ℕ}
    (hC : IsCyc G C r) (hD : IsCyc G D s) (hd : Disjoint C D) (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b)
    (f : ℂ →ₗ[ℝ] ℝ) (A : ℕ → ℝ) (hA : Good x (r + s) A) (hK : f (W G (C ∪ D) x) ≤ A (r + s))
    (hr : ∀ U, Peel G C U → r + s ≤ U.card + 1 → f (W G U x) ≤ A U.card)
    (hs : ∀ U, Peel G D U → r + s ≤ U.card + 1 → f (W G U x) ≤ A U.card)
    (U : Finset V) (h : Peel G (C ∪ D) U) : f (W G U x) ≤ A U.card := by
  have hc : (C ∪ D).card = r + s := by rw [card_union_of_disjoint hd, hC.2.1, hD.2.1]
  refine core hL hI hS (C ∪ D) x hx f A (by rwa [hc]) (by rwa [hc]) ?_ U h
  intro z hz U hU
  have hcard : r + s ≤ U.card + 1 := by
    have := card_le_card (peel_sub hU)
    rw [card_erase_of_mem hz] at this
    omega
  rcases mem_union.1 hz with hz | hz
  · exact hs U (union_erase_del hT hC hd hn hz hU) hcard
  · rw [union_comm] at hU
    exact hr U (union_erase_del hT hD hd.symm (fun a ha b hb hab => hn b hb a ha hab.symm) hz hU) hcard
theorem dbl_base (x : ℝ) (hx : 0 < x) (hW : WDisj) {C D : Finset V} {r s : ℕ}
    (hC : IsCyc G C r) (hD : IsCyc G D s) (hd : Disjoint C D) (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) :
    W G (C ∪ D) x = ((S x (r + 2) : ℂ) + zc x r) * ((S x (s + 2) : ℂ) + zc x s) := by
  rw [hW V G C D x hd hn, hC.2.2.1 x hx, hD.2.2.1 x hx]
theorem dbl_bounds (hL : WLeaf) (hI : WIsol) (hW : WDisj) (hS : PeelSub) (hT : PeelTrans) (x : ℝ) (hx : 0 < x)
    {C D : Finset V} {r s : ℕ} (hC : IsCyc G C r) (hD : IsCyc G D s) (hd : Disjoint C D)
    (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) (U : Finset V) (h : Peel G (C ∪ D) U) :
    |(W G U x).re| < twA r s U.card x ∧ |(W G U x).im| ≤ twB r s U.card x := by
  have hr := hC.1
  have hs := hD.1
  have hc : (C ∪ D).card = r + s := by rw [card_union_of_disjoint hd, hC.2.1, hD.2.1]
  have hbase := dbl_base x hx hW hC hD hd hn
  have e1 : r + s + 2 - r = s + 2 := by omega
  have e2 : r + s + 2 - s = r + 2 := by omega
  have e3 : r + s + 2 - r - s = 2 := by omega
  have hre : (W G (C ∪ D) x).re = S x (r + 2) * S x (s + 2) + (zc x r).re * S x (s + 2) + (zc x s).re * S x (r + 2)
      + ((zc x r).re * (zc x s).re - (zc x r).im * (zc x s).im) * 1 := by
    rw [hbase]; simp [Complex.mul_re]; ring
  have him : (W G (C ∪ D) x).im = (zc x r).im * S x (s + 2) + (zc x s).im * S x (r + 2)
      + ((zc x r).im * 0 + (zc x s).im * 0) * 0 + ((zc x r).re * (zc x s).im + (zc x r).im * (zc x s).re) * 1 := by
    rw [hbase]; simp [Complex.mul_im]; ring
  have kre : |(W G (C ∪ D) x).re| < twA r s (r + s) x := by
    have a := bil_re (zc_abs hx r) (zc_im x r).le (zc_abs hx s) (zc_im x s).le (S_nn hx (s + 2)) (S_nn hx (r + 2))
      zero_le_one (mul_nonneg (S_nn hx (r + 2)) (S_nn hx (s + 2)))
    rw [hre]
    refine a.trans_lt ?_
    unfold twA
    rw [e3, e1, e2, S_two, S_add x r s]
    have := mul_pos (S_pos2 hx (show 2 ≤ r + 1 by omega)) (S_pos2 hx (show 2 ≤ s + 1 by omega))
    linarith
  have kim : |(W G (C ∪ D) x).im| ≤ twB r s (r + s) x := by
    have a := bil_im (C' := 0) (A' := 0) (zc_abs hx r) (zc_im x r).le (zc_abs hx s) (zc_im x s).le
      (S_nn hx (s + 2)) (S_nn hx (r + 2)) zero_le_one
    rw [him]
    unfold twB
    rw [e3, e1, e2, S_two]
    exact a
  have hcyc : ∀ (E : Finset V) (l : ℕ), (l = r ∨ l = s) → IsCyc G E l → ∀ U, Peel G E U → r + s ≤ U.card + 1 →
      |(W G U x).re| < twA r s U.card x ∧ |(W G U x).im| ≤ twB r s U.card x := by
    intro E l hl hE U hU hcard
    exact ⟨(cycle_abs hL hI hS hT x hx E l hE U hU).trans_lt (twA_cyc hx hr hs (by omega) hl),
      (cycle hL hI hS hT x hx E l hE U hU).2.2.trans (twB_cyc hx hl)⟩
  have gA : Good x (r + s) (fun n => twA r s n x) := good_twA hx (by omega) (by omega) (by omega)
  have gB : Good x (r + s) (fun n => twB r s n x) := good_twB hx (by omega) (by omega) (by omega)
  constructor
  · by_cases e : U = C ∪ D
    · rw [e, hc]; exact kre
    have main : ∀ f : ℂ →ₗ[ℝ] ℝ, (∀ w, |f w| = |w.re|) → f (W G U x) < twA r s U.card x := by
      intro f hf
      have bnd : ∀ w, |w.re| < twA r s (r + s) x → f w ≤ twA r s (r + s) x :=
        fun w hw => (le_abs_self _).trans (by rw [hf]; exact hw.le)
      refine core_lt hL hI hS (C ∪ D) x hx f (fun n => twA r s n x) (by rwa [hc])
        (fun n hn' => twA_strict hx (c := r + s) (by omega) hs hr n (by omega))
        (by rw [hc]; exact bnd _ kre) ?_ U h e
      intro z hz U' hU
      have hcard : r + s ≤ U'.card + 1 := by
        have := card_le_card (peel_sub hU)
        rw [card_erase_of_mem hz] at this
        omega
      refine (le_abs_self _).trans_lt ?_
      rw [hf]
      rcases mem_union.1 hz with hz | hz
      · exact (hcyc D s (Or.inr rfl) hD U' (union_erase_del hT hC hd hn hz hU) hcard).1
      · rw [union_comm] at hU
        exact (hcyc C r (Or.inl rfl) hC U'
          (union_erase_del hT hD hd.symm (fun a ha b hb hab => hn b hb a ha hab.symm) hz hU) hcard).1
    rw [abs_lt]
    have p := main Complex.reLm (fun w => rfl)
    have m := main (-Complex.reLm) (fun w => by simp)
    simp only [LinearMap.neg_apply, Complex.reLm_coe] at p m
    exact ⟨by linarith, p⟩
  · have main : ∀ f : ℂ →ₗ[ℝ] ℝ, (∀ w, |f w| = |w.im|) → f (W G U x) ≤ twB r s U.card x := by
      intro f hf
      have bnd : ∀ (w : ℂ) (n : ℕ), |w.im| ≤ twB r s n x → f w ≤ twB r s n x :=
        fun w n hw => (le_abs_self _).trans (by rw [hf]; exact hw)
      exact dbl hL hI hS hT x hx hC hD hd hn f (fun n => twB r s n x) gB (bnd _ _ kim)
        (fun U hU hcard => bnd _ _ (hcyc C r (Or.inl rfl) hC U hU hcard).2)
        (fun U hU hcard => bnd _ _ (hcyc D s (Or.inr rfl) hD U hU hcard).2) U h
    rw [abs_le]
    have p := main Complex.imLm (fun w => rfl)
    have m := main (-Complex.imLm) (fun w => by simp)
    simp only [LinearMap.neg_apply, Complex.imLm_coe] at p m
    exact ⟨by linarith, p⟩
theorem two_del (hT : PeelTrans) {K : Finset V} {r s : ℕ} (hK : IsTwo G K r s) (P : Finset V → Prop)
    (hf : ∀ U, Peel G ∅ U → K.card ≤ U.card + 1 → P U)
    (hc : ∀ C l, (l = r ∨ l = s) → IsCyc G C l → ∀ U, Peel G C U → K.card ≤ U.card + 1 → P U)
    (hd : ∀ C D, IsCyc G C r → IsCyc G D s → Disjoint C D → (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) →
      ∀ U, Peel G (C ∪ D) U → K.card ≤ U.card + 1 → P U) :
    ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → P U := by
  intro z hz U hU
  have hcard : K.card ≤ U.card + 1 := by
    have := card_le_card (peel_sub hU)
    rw [card_erase_of_mem hz] at this
    omega
  rcases hK.2.2.2.2 z hz with h | ⟨C, hC, h⟩ | ⟨C, hC, h⟩ | ⟨C, D, hC, hD, hdj, hn, h⟩
  · exact hf U (hT V G _ _ _ h hU) hcard
  · exact hc C r (Or.inl rfl) hC U (hT V G _ _ _ h hU) hcard
  · exact hc C s (Or.inr rfl) hC U (hT V G _ _ _ h hU) hcard
  · exact hd C D hC hD hdj hn U (hT V G _ _ _ h hU) hcard
theorem two_base {x : ℝ} (hx : 0 < x) {K : Finset V} {r s : ℕ} (hK : IsTwo G K r s) :
    |(W G K x).re| ≤ twA r s K.card x ∧ |(W G K x).im| ≤ twB r s K.card x := by
  have h := hK.2.2.2.1 x hx
  constructor
  · have e : (W G K x).re = S x (K.card + 2) + (zc x r).re * S x (K.card + 2 - r) + (zc x s).re * S x (K.card + 2 - s)
        + ((zc x r).re * (zc x s).re - (zc x r).im * (zc x s).im) * S x (K.card + 2 - r - s) := by
      rw [h]; simp [twoW, Complex.mul_re, Complex.mul_im]
    rw [e]
    exact bil_re (zc_abs hx r) (zc_im x r).le (zc_abs hx s) (zc_im x s).le (S_nn hx _) (S_nn hx _) (S_nn hx _)
      (S_nn hx _)
  · have e : (W G K x).im = (zc x r).im * S x (K.card + 2 - r) + (zc x s).im * S x (K.card + 2 - s)
        + ((zc x r).im * 0 + (zc x s).im * 0) * 0
        + ((zc x r).re * (zc x s).im + (zc x r).im * (zc x s).re) * S x (K.card + 2 - r - s) := by
      rw [h]; simp [twoW, Complex.mul_re, Complex.mul_im]
    rw [e]
    exact bil_im (C' := 0) (A' := 0) (zc_abs hx r) (zc_im x r).le (zc_abs hx s) (zc_im x s).le
      (S_nn hx _) (S_nn hx _) (S_nn hx _)
end
theorem lTwo (hL : WLeaf) (hI : WIsol) (hW : WDisj) (hS : PeelSub) (hT : PeelTrans) : LTwo := by
  intro V _ G K T r s hK hP x hx
  have hr := hK.1
  have hs := hK.2.1
  have hrs := hK.2.2.1
  have base := two_base hx hK
  have del : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U →
      |(W G U x).re| ≤ twA r s U.card x ∧ |(W G U x).im| ≤ twB r s U.card x := by
    refine two_del hT hK _ ?_ ?_ ?_
    · intro U hU hcard
      have F := forest hL hI hS x hx U hU
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg F.1]
        exact F.2.1.trans (twA_forest hx hr hs (by omega)).le
      · rw [F.2.2, abs_zero]; exact twB_nn hx _ _ _
    · intro C l hl hC U hU hcard
      exact ⟨(cycle_abs hL hI hS hT x hx C l hC U hU).trans (twA_cyc hx hr hs (by omega) hl).le,
        (cycle hL hI hS hT x hx C l hC U hU).2.2.trans (twB_cyc hx hl)⟩
    · intro C D hC hD hd hn U hU _
      have := dbl_bounds hL hI hW hS hT x hx hC hD hd hn U hU
      exact ⟨this.1.le, this.2⟩
  exact ⟨core_abs hL hI hS K x hx Complex.reLm (fun n => twA r s n x) (good_twA hx hrs (by omega) (by omega))
      base.1 (fun z hz U hU => (del z hz U hU).1) T hP,
    core_abs hL hI hS K x hx Complex.imLm (fun n => twB r s n x) (good_twB hx hrs (by omega) (by omega))
      base.2 (fun z hz U hU => (del z hz U hU).2) T hP⟩
theorem s4 (x : ℝ) : S x 4 = x ^ 2 + 1 := by rw [S_rec x 2, S_three, S_two]; ring
theorem s5 (x : ℝ) : S x 5 = x ^ 3 + 2 * x := by rw [S_rec x 3, s4, S_three]; ring
theorem zc_three (x : ℝ) : zc x 3 = (x : ℂ) - 2 * Complex.I := by
  rw [zc, om_cases, S_three]; simp; ring
theorem l33 (hL : WLeaf) (hI : WIsol) (hW : WDisj) (hS : PeelSub) (hT : PeelTrans) : L33 := by
  intro V _ G K T hK hP x hx
  have hrs := hK.2.2.1
  have hzp : zp x 3 = x := by simp [zp, f2, S_three]
  have hbase : (W G K x).re = S x (K.card + 2) + 2 * x * S x (K.card - 1) + (x ^ 2 - 4) * S x (K.card - 4) := by
    rw [hK.2.2.2.1 x hx]
    simp only [twoW, zc_three]
    rw [show K.card + 2 - 3 = K.card - 1 by omega, show K.card - 1 - 3 = K.card - 4 by omega]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hdre : ∀ C D : Finset V, IsCyc G C 3 → IsCyc G D 3 → Disjoint C D → (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) →
      (W G (C ∪ D) x).re = (S x 5 + x) ^ 2 - 4 := by
    intro C D hC hD hd hn
    rw [dbl_base x hx hW hC hD hd hn, zc_three]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have upper : ∀ e : ℝ, 0 ≤ e → x ^ 2 - 4 ≤ e →
      (W G T x).re ≤ S x (T.card + 2) + 2 * x * S x (T.card - 1) + e * S x (T.card - 4) := by
    intro e he he4
    let A : ℕ → ℝ := fun n => S x (n + 2 - 0) + 2 * x * S x (n + 0 - 1) + e * S x (n + 0 - 4)
    have gA : ∀ c, 5 ≤ c → Good x c A := fun c hc =>
      ((good_S hx 2 0 (by omega)).add ((good_S hx 0 1 (by omega)).mul (by positivity))).add
        ((good_S hx 0 4 (by omega)).mul he)
    have low : ∀ n, S x (n + 2) + x * S x (n - 1) ≤ A n := by
      intro n
      have a := mul_nonneg hx.le (S_nn hx (n - 1))
      have b := mul_nonneg he (S_nn hx (n - 4))
      simp only [A, Nat.sub_zero, Nat.add_zero]
      linarith
    have low' : ∀ n, S x (n + 2) ≤ A n := fun n => by
      have := low n
      have := mul_nonneg hx.le (S_nn hx (n - 1))
      linarith
    have cyc : ∀ (E : Finset V), IsCyc G E 3 → ∀ U, Peel G E U → Complex.reLm (W G U x) ≤ A U.card := by
      intro E hE U hU
      have := (cycle hL hI hS hT x hx E 3 hE U hU).2.1
      rw [hzp, show U.card + 2 - 3 = U.card - 1 by omega] at this
      exact this.trans (low _)
    have r := core hL hI hS K x hx Complex.reLm A (gA _ (by omega)) (by
        simp only [Complex.reLm_coe, A, Nat.sub_zero, Nat.add_zero]
        rw [hbase]
        have := mul_le_mul_of_nonneg_right he4 (S_nn hx (K.card - 4))
        linarith) (by
        refine two_del hT hK _ ?_ ?_ ?_
        · intro U hU _
          exact (forest hL hI hS x hx U hU).2.1.trans (low' _)
        · intro C l hl hC U hU _
          obtain rfl : l = 3 := by omega
          exact cyc C hC U hU
        · intro C D hC hD hd hn U hU _
          refine dbl hL hI hS hT x hx hC hD hd hn _ A (gA _ (by omega)) ?_
            (fun U hU _ => cyc C hC U hU) (fun U hU _ => cyc D hD U hU) U hU
          simp only [Complex.reLm_coe, A, Nat.sub_zero, Nat.add_zero]
          rw [hdre C D hC hD hd hn, show 3 + 3 + 2 = 3 + 3 + 2 from rfl, S_add x 3 3,
            show 3 + 3 - 1 = 5 from rfl, show 3 + 3 - 4 = 2 from rfl, S_two]
          have := sq_nonneg (S x (3 + 1))
          linarith [show S x (3 + 2) = S x 5 from rfl]) T hP
    simpa [A] using r
  have lower : -(4 * S x (T.card - 4)) ≤ (W G T x).re := by
    let A : ℕ → ℝ := fun n => 4 * S x (n + 0 - 4)
    have gA : ∀ c, 5 ≤ c → Good x c A := fun c hc => (good_S hx 0 4 (by omega)).mul (by norm_num)
    have nn : ∀ n, 0 ≤ A n := fun n => mul_nonneg (by norm_num) (S_nn hx _)
    have cyc : ∀ (E : Finset V), IsCyc G E 3 → ∀ U, Peel G E U → (-Complex.reLm) (W G U x) ≤ A U.card := by
      intro E hE U hU
      have := (cycle hL hI hS hT x hx E 3 hE U hU).1
      have := nn U.card
      simp only [LinearMap.neg_apply, Complex.reLm_coe]
      linarith
    have r := core hL hI hS K x hx (-Complex.reLm) A (gA _ (by omega)) (by
        simp only [LinearMap.neg_apply, Complex.reLm_coe, A, Nat.add_zero]
        rw [hbase]
        have a := S_nn hx (K.card + 2)
        have b := mul_nonneg hx.le (S_nn hx (K.card - 1))
        have c := mul_nonneg (sq_nonneg x) (S_nn hx (K.card - 4))
        linarith) (by
        refine two_del hT hK _ ?_ ?_ ?_
        · intro U hU _
          have := (forest hL hI hS x hx U hU).1
          have := nn U.card
          simp only [LinearMap.neg_apply, Complex.reLm_coe]
          linarith
        · intro C l hl hC U hU _
          obtain rfl : l = 3 := by omega
          exact cyc C hC U hU
        · intro C D hC hD hd hn U hU _
          refine dbl hL hI hS hT x hx hC hD hd hn _ A (gA _ (by omega)) ?_
            (fun U hU _ => cyc C hC U hU) (fun U hU _ => cyc D hD U hU) U hU
          simp only [LinearMap.neg_apply, Complex.reLm_coe, A, Nat.add_zero]
          rw [hdre C D hC hD hd hn, show 3 + 3 - 4 = 2 from rfl, S_two]
          have := sq_nonneg (S x 5 + x)
          linarith) T hP
    simp only [LinearMap.neg_apply, Complex.reLm_coe, A, Nat.add_zero] at r
    linarith
  refine ⟨fun h2 => ?_, fun h2 => ?_, lower⟩
  · have : x ^ 2 - 4 ≤ 0 := by nlinarith
    have := upper 0 le_rfl this
    unfold ttM
    linarith
  · have : 0 ≤ x ^ 2 - 4 := by nlinarith
    have := upper (x ^ 2 - 4) this le_rfl
    unfold ttD
    linarith
theorem s6 (x : ℝ) : S x 6 = x ^ 4 + 3 * x ^ 2 + 1 := by rw [S_rec x 4, s5, s4]; ring
theorem s7 (x : ℝ) : S x 7 = x ^ 5 + 4 * x ^ 3 + 3 * x := by rw [S_rec x 5, s6, s5]; ring
theorem s8 (x : ℝ) : S x 8 = x ^ 6 + 5 * x ^ 4 + 6 * x ^ 2 + 1 := by rw [S_rec x 6, s7, s6]; ring
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
end
end Bic.BicLeaf

end

section

namespace Bic.Core
open Bic Finset
section
variable {B ι : Type} {k : ι → ℕ} {s t : ι → B}
def node (k : ι → ℕ) (s t : ι → B) (i : ι) (m : ℕ) : B ⊕ Σ i, Fin (k i) :=
  if m = 0 then .inl (s i) else if h : m - 1 < k i then .inr ⟨i, ⟨m - 1, h⟩⟩ else .inl (t i)
theorem node_zero (i : ι) : node k s t i 0 = .inl (s i) := by simp [node]
theorem node_last (i : ι) : node k s t i (k i + 1) = .inl (t i) := by simp [node]
theorem node_int (i : ι) (j : Fin (k i)) : node k s t i (j.val + 1) = .inr ⟨i, j⟩ := by simp [node]
theorem adj_int {i : ι} {j : Fin (k i)} {u : B ⊕ Σ i, Fin (k i)} (h : (Chain k s t).Adj (.inr ⟨i, j⟩) u) :
    u = node k s t i j.val ∨ u = node k s t i (j.val + 2) := by
  obtain ⟨-, h | h⟩ := h
  · rcases u with b | ⟨i', j'⟩
    · exact h.elim
    · obtain ⟨h1, h2⟩ := h
      dsimp at h1 h2
      subst h1
      right
      rw [show j.val + 2 = j'.val + 1 by omega, node_int]
  · rcases u with b | ⟨i', j'⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp at h1 h2
        left; rw [h2, node_zero, h1]
      · dsimp at h1 h2
        right; rw [show j.val + 2 = k i + 1 by omega, node_last, h1]
    · obtain ⟨h1, h2⟩ := h
      dsimp at h1 h2
      subst h1
      left
      rw [h2, node_int]
def Live (k : ι → ℕ) (s t : ι → B) (K : Finset (B ⊕ Σ i, Fin (k i))) (i : ι) : Prop := ∀ m, m ≤ k i + 1 → node k s t i m ∈ K
noncomputable def vset [Fintype B] [Fintype ι] (k : ι → ℕ) (s t : ι → B) (L : Finset ι) : Finset (B ⊕ Σ i, Fin (k i)) := by
  classical
  exact univ.filter (Sum.elim (fun b => ∃ i ∈ L, s i = b ∨ t i = b) (fun p => p.1 ∈ L))
theorem mem_inl [Fintype B] [Fintype ι] {L : Finset ι} {b : B} :
    (Sum.inl b : B ⊕ Σ i, Fin (k i)) ∈ vset k s t L ↔ ∃ i ∈ L, s i = b ∨ t i = b := by
  classical
  simp [vset]
theorem mem_inr [Fintype B] [Fintype ι] {L : Finset ι} {p : Σ i, Fin (k i)} :
    (Sum.inr p : B ⊕ Σ i, Fin (k i)) ∈ vset k s t L ↔ p.1 ∈ L := by
  classical
  simp [vset]
def Closed (s t : ι → B) (L : Finset ι) : Prop := ∀ i ∈ L, ∀ b, s i = b ∨ t i = b →
  (∃ j ∈ L, s j = b ∧ t j = b) ∨ (∃ j ∈ L, ∃ j' ∈ L, j ≠ j' ∧ (s j = b ∨ t j = b) ∧ (s j' = b ∨ t j' = b))
theorem two_core [Fintype B] [Fintype ι] (K : Finset (B ⊕ Σ i, Fin (k i)))
    (hK : ∀ v ∈ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ (Chain k s t).Adj v a ∧ (Chain k s t).Adj v b) :
    ∃ L : Finset ι, K = vset k s t L ∧ Closed s t L ∧
      ∀ i, k i = 0 → Sum.inl (s i) ∈ K → Sum.inl (t i) ∈ K → i ∈ L := by
  classical
  have step : ∀ i m, 1 ≤ m → m ≤ k i → node k s t i m ∈ K → node k s t i (m - 1) ∈ K ∧ node k s t i (m + 1) ∈ K := by
    intro i m h1 h2 hm
    obtain ⟨j, rfl⟩ : ∃ j : Fin (k i), m = j.val + 1 := ⟨⟨m - 1, by omega⟩, by dsimp; omega⟩
    rw [node_int] at hm
    obtain ⟨a, ha, b, hb, hab, va, vb⟩ := hK _ hm
    rw [show j.val + 1 - 1 = j.val by omega, show j.val + 1 + 1 = j.val + 2 by ring]
    rcases adj_int va with rfl | rfl <;> rcases adj_int vb with rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
    · exact (hab rfl).elim
  have live : ∀ i (j : Fin (k i)), (Sum.inr ⟨i, j⟩ : B ⊕ Σ i, Fin (k i)) ∈ K → Live k s t K i := by
    intro i j hj
    have hj' : node k s t i (j.val + 1) ∈ K := by rwa [node_int]
    have down : ∀ d, d ≤ j.val + 1 → node k s t i (j.val + 1 - d) ∈ K := by
      intro d
      induction d with
      | zero => intro _; exact hj'
      | succ d ih =>
        intro hd
        have := (step i (j.val + 1 - d) (by omega) (by omega) (ih (by omega))).1
        rwa [show j.val + 1 - (d + 1) = j.val + 1 - d - 1 by omega]
    have up : ∀ d, j.val + 1 + d ≤ k i + 1 → node k s t i (j.val + 1 + d) ∈ K := by
      intro d
      induction d with
      | zero => intro _; exact hj'
      | succ d ih =>
        intro hd
        exact (step i (j.val + 1 + d) (by omega) (by omega) (ih (by omega))).2
    intro m hm
    rcases le_total m (j.val + 1) with h | h
    · have := down (j.val + 1 - m) (by omega)
      rwa [show j.val + 1 - (j.val + 1 - m) = m by omega] at this
    · have := up (m - (j.val + 1)) (by omega)
      rwa [show j.val + 1 + (m - (j.val + 1)) = m by omega] at this
  have live0 : ∀ i, k i = 0 → Sum.inl (s i) ∈ K → Sum.inl (t i) ∈ K → Live k s t K i := by
    intro i h0 hs ht m hm
    rcases (show m = 0 ∨ m = k i + 1 by omega) with rfl | rfl
    · rwa [node_zero]
    · rwa [node_last]
  have nbr : ∀ b, Sum.inl b ∈ K → ∀ a ∈ K, (Chain k s t).Adj (.inl b) a →
      ∃ i, Live k s t K i ∧ ((s i = b ∧ a = node k s t i 1) ∨ (t i = b ∧ a = node k s t i (k i))) := by
    intro b hb a ha hadj
    rcases a with c | ⟨i, j⟩
    · have one : ∀ i, k i = 0 → node k s t i 1 = .inl (t i) ∧ node k s t i (k i) = .inl (s i) := by
        intro i h0
        refine ⟨?_, by rw [h0, node_zero]⟩
        rw [show 1 = k i + 1 by omega, node_last]
      obtain ⟨-, h | h⟩ := hadj
      · obtain ⟨i, h0, rfl, rfl⟩ := h
        exact ⟨i, live0 i h0 hb ha, Or.inl ⟨rfl, (one i h0).1.symm⟩⟩
      · obtain ⟨i, h0, rfl, rfl⟩ := h
        exact ⟨i, live0 i h0 ha hb, Or.inr ⟨rfl, (one i h0).2.symm⟩⟩
    · refine ⟨i, live i j ha, ?_⟩
      obtain ⟨-, h | h⟩ := hadj
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp at h1 h2
          refine Or.inl ⟨h1, ?_⟩
          rw [show 1 = j.val + 1 by omega, node_int]
        · dsimp at h1 h2
          refine Or.inr ⟨h1, ?_⟩
          rw [← h2, node_int]
      · exact h.elim
  have ends : ∀ i, Live k s t K i → ∀ b, s i = b ∨ t i = b → Sum.inl b ∈ K := by
    intro i hi b hb
    rcases hb with rfl | rfl
    · rw [← node_zero (k := k) (t := t)]; exact hi 0 (by omega)
    · rw [← node_last (k := k) (s := s)]; exact hi _ le_rfl
  let L : Finset ι := univ.filter (Live k s t K)
  have hL : ∀ i, i ∈ L ↔ Live k s t K i := fun i => by simp [L]
  have atb : ∀ b, Sum.inl b ∈ K → ∃ i ∈ L, (s i = b ∨ t i = b) ∧
      ((s i = b ∧ t i = b) ∨ ∃ j ∈ L, i ≠ j ∧ (s j = b ∨ t j = b)) := by
    intro b hb
    obtain ⟨a, ha, c, hc, hac, va, vc⟩ := hK _ hb
    obtain ⟨i, hi, hia⟩ := nbr b hb a ha va
    obtain ⟨j, hj, hjc⟩ := nbr b hb c hc vc
    have inc : s i = b ∨ t i = b := hia.imp And.left And.left
    refine ⟨i, (hL i).2 hi, inc, ?_⟩
    by_cases h : i = j
    · subst h
      left
      rcases hia with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjc with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (hac (h2.trans h4.symm)).elim
      · exact ⟨h1, h3⟩
      · exact ⟨h3, h1⟩
      · exact (hac (h2.trans h4.symm)).elim
    · exact Or.inr ⟨j, (hL j).2 hj, h, hjc.imp And.left And.left⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · ext u
    rcases u with b | ⟨i, j⟩
    · rw [mem_inl]
      constructor
      · intro hb
        obtain ⟨i, hi, h, -⟩ := atb b hb
        exact ⟨i, hi, h⟩
      · rintro ⟨i, hi, h⟩
        exact ends i ((hL i).1 hi) b h
    · rw [mem_inr, hL]
      constructor
      · exact live i j
      · intro h
        have := h (j.val + 1) (by have := j.isLt; dsimp only; omega)
        rwa [node_int] at this
  · intro i hi b hb
    obtain ⟨j, hj, hjb, h | ⟨j', hj', hne, hj'b⟩⟩ := atb b (ends i ((hL i).1 hi) b hb)
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr ⟨j, hj, j', hj', hne, hjb, hj'b⟩
  · intro i h0 hs ht
    exact (hL i).2 (live0 i h0 hs ht)
end
theorem sub {B ι B' ι' : Type} [Fintype B] [Fintype ι] [Fintype B'] [Fintype ι']
    (k : ι → ℕ) (s t : ι → B) (k' : ι' → ℕ) (s' t' : ι' → B') (f : B' → B) (e : ι' → ι)
    (hf : Function.Injective f) (he : Function.Injective e) (hk : ∀ i, k' i = k (e i))
    (hs : ∀ i, s (e i) = f (s' i)) (ht : ∀ i, t (e i) = f (t' i))
    (h0 : ∀ i a b, a ≠ b → k i = 0 → s i = f a → t i = f b → ∃ i', e i' = i)
    (hB : ∀ b, ∃ i, s' i = b ∨ t' i = b) (L : Finset ι) (hL : ∀ i, i ∈ L ↔ ∃ i', e i' = i) :
    ∃ ψ : Chain k' s' t' ↪g Chain k s t, rng ψ = vset k s t L := by
  classical
  let g : (B' ⊕ Σ i, Fin (k' i)) → (B ⊕ Σ i, Fin (k i)) :=
    Sum.map f (fun p => ⟨e p.1, Fin.cast (hk p.1) p.2⟩)
  have ginj : Function.Injective g := by
    refine Function.Injective.sumMap hf ?_
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := he h1
    have h3 := congrArg Fin.val (eq_of_heq h2)
    simp only [Fin.val_cast] at h3
    rw [Fin.ext h3]
  have grel : ∀ u v, u ≠ v → (chainRel k s t (g u) (g v) ↔ chainRel k' s' t' u v) := by
    intro u v huv
    rcases u with a | ⟨i, x⟩ <;> rcases v with b | ⟨j, y⟩ <;> simp only [g, Sum.map_inl, Sum.map_inr, chainRel]
    · constructor
      · rintro ⟨i, hi, hsi, hti⟩
        obtain ⟨i', rfl⟩ := h0 i a b (fun h => huv (congrArg _ h)) hi hsi hti
        exact ⟨i', by rw [hk, hi], hf (by rw [← hs, hsi]), hf (by rw [← ht, hti])⟩
      · rintro ⟨i, hi, hsi, hti⟩
        exact ⟨e i, by rw [← hk, hi], by rw [hs, hsi], by rw [ht, hti]⟩
    · rw [hs, ht, hf.eq_iff, hf.eq_iff, Fin.val_cast, ← hk]
    · simp only [Fin.val_cast, he.eq_iff]
  let ψ : Chain k' s' t' ↪g Chain k s t :=
    { toFun := g
      inj' := ginj
      map_rel_iff' := by
        intro u v
        simp only [Chain, SimpleGraph.fromRel_adj, Function.Embedding.coeFn_mk]
        rw [ginj.ne_iff]
        exact and_congr_right fun h => or_congr (grel u v h) (grel v u h.symm) }
  refine ⟨ψ, ?_⟩
  ext u
  simp only [rng, mem_map, mem_univ, true_and]
  change (∃ v, g v = u) ↔ _
  constructor
  · rintro ⟨v, rfl⟩
    rcases v with b | ⟨i, x⟩
    · simp only [g, Sum.map_inl]
      obtain ⟨i, hi⟩ := hB b
      refine mem_inl.2 ⟨e i, (hL _).2 ⟨i, rfl⟩, ?_⟩
      rw [hs, ht]
      exact hi.imp (congrArg f) (congrArg f)
    · exact mem_inr.2 ((hL _).2 ⟨i, rfl⟩)
  · intro hu
    rcases u with b | ⟨i, x⟩
    · obtain ⟨i, hi, h⟩ := mem_inl.1 hu
      obtain ⟨i', rfl⟩ := (hL i).1 hi
      rw [hs, ht] at h
      rcases h with h | h
      · exact ⟨.inl (s' i'), by simp only [g, Sum.map_inl, h]⟩
      · exact ⟨.inl (t' i'), by simp only [g, Sum.map_inl, h]⟩
    · obtain ⟨i', rfl⟩ := (hL i).1 (mem_inr.1 hu)
      exact ⟨.inr ⟨i', Fin.cast (hk i').symm x⟩, by simp [g]⟩
section
variable {V : Type} (G : SimpleGraph V)
theorem rng_card {U : Type} [Fintype U] {H : SimpleGraph U} (φ : H ↪g G) : (rng φ).card = Fintype.card U := by
  simp [rng]
theorem card_chain {B ι : Type} [Fintype B] [Fintype ι] (k : ι → ℕ) :
    Fintype.card (B ⊕ Σ i, Fin (k i)) = Fintype.card B + ∑ i, k i := by
  simp [Fintype.card_sum, Fintype.card_sigma]
theorem rng_comp {U U' : Type} [Fintype U] [Fintype U'] {H : SimpleGraph U} {H' : SimpleGraph U'} (ψ : H' ↪g H) (φ : H ↪g G) :
    rng (ψ.trans φ) = (rng ψ).map φ.toEmbedding := by
  unfold rng
  rw [map_map]
  rfl
variable [DecidableEq V]
theorem del (hP : PeelCore) {B ι : Type} [Fintype B] [Fintype ι] {k : ι → ℕ} {s t : ι → B}
    (φ : Chain k s t ↪g G) (z : V) (hz : z ∈ rng φ) :
    ∃ z0, ∃ L : Finset ι, z0 ∉ vset k s t L ∧ Closed s t L ∧
      (∀ i, k i = 0 → Sum.inl (s i) ∈ vset k s t L → Sum.inl (t i) ∈ vset k s t L → i ∈ L) ∧
      Peel G ((vset k s t L).map φ.toEmbedding) ((rng φ).erase z) := by
  classical
  obtain ⟨z0, -, hz0⟩ := mem_map.1 hz
  obtain ⟨K0, hsub, hpeel, hdeg⟩ := hP V G ((rng φ).erase z)
  let K1 := univ.filter (fun u => φ u ∈ K0)
  have back : ∀ a ∈ K0, ∃ u ∈ K1, φ u = a := by
    intro a ha
    obtain ⟨u, -, hu⟩ := mem_map.1 (mem_of_mem_erase (hsub ha))
    have hu' : φ u = a := hu
    exact ⟨u, mem_filter.2 ⟨mem_univ _, by rw [hu']; exact ha⟩, hu'⟩
  have hmap : K1.map φ.toEmbedding = K0 := by
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_filter.1 hu).2
    · intro ha
      exact back a ha
  obtain ⟨L, hL, hc, h0⟩ := two_core (k := k) (s := s) (t := t) K1 (by
    intro v hv
    obtain ⟨a, ha, b, hb, hab, va, vb⟩ := hdeg _ (mem_filter.1 hv).2
    obtain ⟨a', ha', rfl⟩ := back a ha
    obtain ⟨b', hb', rfl⟩ := back b hb
    exact ⟨a', ha', b', hb', fun h => hab (by rw [h]), φ.map_adj_iff.1 va, φ.map_adj_iff.1 vb⟩)
  refine ⟨z0, L, ?_, hc, ?_, ?_⟩
  · rw [← hL]
    intro h
    have h' : φ z0 ∈ K0 := (mem_filter.1 h).2
    have e : φ z0 = z := hz0
    rw [e] at h'
    exact (mem_erase.1 (hsub h')).1 rfl
  · rw [← hL]; exact h0
  · rw [← hL, hmap]; exact hpeel
theorem not_all {B ι : Type} [Fintype B] [Fintype ι] {k : ι → ℕ} {s t : ι → B} (L : Finset ι) (z0 : B ⊕ Σ i, Fin (k i))
    (hz : z0 ∉ vset k s t L) (hB : ∀ b, ∃ i, s i = b ∨ t i = b) (h : ∀ i, i ∈ L) : False := by
  apply hz
  rcases z0 with b | p
  · obtain ⟨i, hi⟩ := hB b
    exact mem_inl.2 ⟨i, h i, hi⟩
  · exact mem_inr.2 (h _)
theorem vset_empty {B ι : Type} [Fintype B] [Fintype ι] (k : ι → ℕ) (s t : ι → B) : vset k s t ∅ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro (b | p) h
  · obtain ⟨i, hi, -⟩ := mem_inl.1 h
    simp at hi
  · exact notMem_empty _ (mem_inr.1 h)
theorem cyc1_isCyc (hW : WEmb) (hP : PeelCore) (hV : ValCyc) (l : ℕ) (hl : 3 ≤ l) (φ : cyc1 l ↪g G) :
    IsCyc G (rng φ) l := by
  have hcard : (rng φ).card = l := by
    rw [rng_card, card_chain]; simp; omega
  refine ⟨hl, hcard, fun x hx => ?_, fun z hz => ?_⟩
  · rw [show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hV x hx).1 l hl
  · obtain ⟨z0, L, hz0, -, -, hp⟩ := del G hP φ z hz
    have : L = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      refine not_all L z0 hz0 (fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩) (fun j => ?_)
      rwa [Subsingleton.elim j i]
    rw [this, vset_empty] at hp
    simpa using hp
theorem loop_isCyc (hW : WEmb) (hP : PeelCore) (hV : ValCyc) {B ι : Type} [Fintype B] [Fintype ι]
    {k : ι → ℕ} {s t : ι → B} (φ : Chain k s t ↪g G) (i : ι) (l : ℕ) (hl : 3 ≤ l) (hk : k i = l - 1) (hi : t i = s i) :
    IsCyc G ((vset k s t {i}).map φ.toEmbedding) l := by
  obtain ⟨ψ, hψ⟩ := sub k s t (fun _ : Fin 1 => l - 1) (fun _ => (0 : Fin 1)) (fun _ => 0) (fun _ => s i) (fun _ => i)
    (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b) (fun _ => hk.symm) (fun _ => rfl)
    (fun _ => hi) (fun _ a b hab _ _ _ => (hab (Subsingleton.elim a b)).elim)
    (fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩) {i} (fun j => by simp [eq_comm])
  have := cyc1_isCyc G hW hP hV l hl (ψ.trans φ)
  rwa [rng_comp, hψ] at this
end
theorem fig8_isTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) (V : Type) [DecidableEq V] (G : SimpleGraph V)
    (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (φ : fig8 r s ↪g G) : IsTwo G (rng φ) r s := by
  have hcard : (rng φ).card + 2 = r + s + 1 := by
    rw [rng_card, card_chain]; simp [Fin.sum_univ_two]; omega
  refine ⟨hr, hs, by omega, fun x hx => ?_, fun z hz => ?_⟩
  · rw [hcard, show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hT x hx r s hr hs).1
  · obtain ⟨z0, L, hz0, -, -, hp⟩ := del G hP φ z hz
    have hB : ∀ b : Fin 1, ∃ i : Fin 2, (fun _ => (0 : Fin 1)) i = b ∨ (fun _ => (0 : Fin 1)) i = b :=
      fun b => ⟨0, Or.inl (Subsingleton.elim _ _)⟩
    by_cases h0 : (0 : Fin 2) ∈ L
    · by_cases h1 : (1 : Fin 2) ∈ L
      · exact (not_all L z0 hz0 hB (fun i => by fin_cases i <;> assumption)).elim
      · have : L = {0} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [this] at hp
        exact Or.inr (Or.inl ⟨_, loop_isCyc G hW hP hC φ 0 r hr rfl rfl, hp⟩)
    · by_cases h1 : (1 : Fin 2) ∈ L
      · have : L = {1} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [this] at hp
        exact Or.inr (Or.inr (Or.inl ⟨_, loop_isCyc G hW hP hC φ 1 s hs rfl rfl, hp⟩))
      · have : L = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> assumption
        rw [this, vset_empty] at hp
        exact Or.inl (by simpa using hp)
theorem dumb_isTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) (V : Type) [DecidableEq V] (G : SimpleGraph V)
    (r s d : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (hd : 1 ≤ d) (φ : dumb r s d ↪g G) : IsTwo G (rng φ) r s := by
  have hcard : (rng φ).card + 2 = r + s + d + 1 := by
    rw [rng_card, card_chain]; simp [Fin.sum_univ_three]; omega
  refine ⟨hr, hs, by omega, fun x hx => ?_, fun z hz => ?_⟩
  · rw [hcard, show rng φ = univ.map φ.toEmbedding from rfl, hW _ _ _ G φ univ x]
    exact (hT x hx r s hr hs).2 d hd
  · obtain ⟨z0, L, hz0, hc, hdir, hp⟩ := del G hP φ z hz
    have hB : ∀ b : Fin 2, ∃ i : Fin 3, (![0, 1, 0] : Fin 3 → Fin 2) i = b ∨ (![0, 1, 1] : Fin 3 → Fin 2) i = b := by
      intro b
      fin_cases b
      exacts [⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩]
    have h2 : (2 : Fin 3) ∉ L := by
      intro h2
      have h0 : (0 : Fin 3) ∈ L := by
        rcases hc 2 h2 0 (Or.inl rfl) with ⟨j, hj, a, b⟩ | ⟨j, hj, j', hj', hne, a, b⟩
        · fin_cases j
          exacts [hj, absurd a (by simp), absurd b (by simp)]
        · fin_cases j
          · exact hj
          · simp at a
          · fin_cases j'
            exacts [hj', absurd b (by simp), absurd rfl hne]
      have h1 : (1 : Fin 3) ∈ L := by
        rcases hc 2 h2 1 (Or.inr rfl) with ⟨j, hj, a, b⟩ | ⟨j, hj, j', hj', hne, a, b⟩
        · fin_cases j
          exacts [absurd a (by simp), hj, absurd a (by simp)]
        · fin_cases j
          · simp at a
          · exact hj
          · fin_cases j'
            exacts [absurd b (by simp), hj', absurd rfl hne]
      exact not_all L z0 hz0 hB (fun i => by fin_cases i <;> assumption)
    have c0 := loop_isCyc G hW hP hC φ 0 r hr rfl rfl
    have c1 := loop_isCyc G hW hP hC φ 1 s hs rfl rfl
    by_cases h0 : (0 : Fin 3) ∈ L
    · by_cases h1 : (1 : Fin 3) ∈ L
      · have hLe : L = {0} ∪ {1} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        have hU : vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] L
            = vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {0}
              ∪ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {1} := by
          rw [hLe]
          ext u
          rcases u with b | p
          · simp only [mem_union, mem_inl]
            simp only [mem_singleton, or_and_right, exists_or]
          · simp only [mem_union, mem_inr]
        rw [hU, map_union] at hp
        refine Or.inr (Or.inr (Or.inr ⟨_, _, c0, c1, ?_, ?_, hp⟩))
        · rw [disjoint_map, disjoint_left]
          rintro (b | ⟨i, x⟩) hu hv
          · obtain ⟨i, hi, hib⟩ := mem_inl.1 hu
            obtain ⟨j, hj, hjb⟩ := mem_inl.1 hv
            rw [mem_singleton] at hi hj
            subst hi hj
            simp at hib hjb
            rw [← hib] at hjb
            exact one_ne_zero hjb
          · have e0 := mem_singleton.1 (mem_inr.1 hu)
            have e1 := mem_singleton.1 (mem_inr.1 hv)
            exact absurd (e0.symm.trans e1) (by simp)
        · intro a ha b hb hab
          obtain ⟨u, hu, rfl⟩ := mem_map.1 ha
          obtain ⟨v, hv, rfl⟩ := mem_map.1 hb
          have hab' : (dumb r s d).Adj u v := φ.map_adj_iff.1 hab
          obtain ⟨-, h⟩ := hab'
          have inl0 : ∀ a : Fin 2, Sum.inl a ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) ![0, 1, 0] ![0, 1, 1] {0} → a = 0 := by
            intro a h
            obtain ⟨i, hi, h⟩ := mem_inl.1 h
            rw [mem_singleton] at hi
            subst hi
            simpa [eq_comm] using h
          have inl1 : ∀ a : Fin 2, Sum.inl a ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) ![0, 1, 0] ![0, 1, 1] {1} → a = 1 := by
            intro a h
            obtain ⟨i, hi, h⟩ := mem_inl.1 h
            rw [mem_singleton] at hi
            subst hi
            simpa [eq_comm] using h
          have inr0 : ∀ p, Sum.inr p ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {0} → p.1 = 0 :=
            fun p h => mem_singleton.1 (mem_inr.1 h)
          have inr1 : ∀ p, Sum.inr p ∈ vset (![r - 1, s - 1, d - 1] : Fin 3 → ℕ) (![0, 1, 0] : Fin 3 → Fin 2) ![0, 1, 1] {1} → p.1 = 1 :=
            fun p h => mem_singleton.1 (mem_inr.1 h)
          rcases u with a | p <;> rcases v with b | q
          · obtain rfl := inl0 a hu
            obtain rfl := inl1 b hv
            rcases h with ⟨i, hk, hsi, hti⟩ | ⟨i, hk, hsi, hti⟩
            · have i2 : i = 2 := by
                fin_cases i
                exacts [absurd hti (by simp), absurd hsi (by simp), rfl]
              subst i2
              refine h2 (hdir 2 hk ?_ ?_)
              · exact mem_inl.2 ⟨0, h0, Or.inl rfl⟩
              · exact mem_inl.2 ⟨1, h1, Or.inl rfl⟩
            · fin_cases i
              exacts [absurd hsi (by simp), absurd hti (by simp), absurd hsi (by simp)]
          · obtain rfl := inl0 a hu
            have q1 := inr1 q hv
            obtain ⟨i, x⟩ := q
            dsimp at q1
            subst q1
            rcases h with h | h
            · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
            · exact h
          · obtain rfl := inl1 b hv
            have p0 := inr0 p hu
            obtain ⟨i, x⟩ := p
            dsimp at p0
            subst p0
            rcases h with h | h
            · exact h
            · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
          · have p0 := inr0 p hu
            have q1 := inr1 q hv
            rcases h with ⟨h, -⟩ | ⟨h, -⟩
            · rw [p0, q1] at h; exact absurd h (by simp)
            · rw [p0, q1] at h; exact absurd h (by simp)
      · have : L = {0} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this] at hp
        exact Or.inr (Or.inl ⟨_, c0, hp⟩)
    · by_cases h1 : (1 : Fin 3) ∈ L
      · have : L = {1} := by
          ext i; fin_cases i <;> simp [h0, h1, h2]
        rw [this] at hp
        exact Or.inr (Or.inr (Or.inl ⟨_, c1, hp⟩))
      · have : L = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> assumption
        rw [this, vset_empty] at hp
        exact Or.inl (by simpa using hp)
theorem coreTwo (hW : WEmb) (hP : PeelCore) (hC : ValCyc) (hT : ValTwo) : CoreTwo := by
  intro V _ G r s hr hs
  exact ⟨fun φ => fig8_isTwo hW hP hC hT V G r s hr hs φ,
    fun d hd φ => dumb_isTwo hW hP hC hT V G r s d hr hs hd φ⟩
end Bic.Core

end

section

namespace Bic.BicVal
open Bic Finset Matrix Complex
noncomputable def N (x : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if i = j then (x : ℂ) else if j.val = i.val + 1 ∨ i.val = j.val + 1 then I else 0
theorem N_sub (x : ℝ) (k : ℕ) : (N x (k + 1)).submatrix Fin.succ Fin.succ = N x k := by
  ext i j
  simp [N, Fin.succ_inj]
theorem det_N (x : ℝ) : ∀ k, (N x k).det = (S x (k + 2) : ℂ)
  | 0 => by simp [S]
  | 1 => by simp [N, S]
  | (k + 2) => by
    have h1 := det_N x (k + 1)
    have h2 := det_N x k
    have hm : ((N x (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).det = I * (N x k).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
      · have e : ((N x (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ = N x k := by
          ext i j
          simp [N, Fin.succ_inj]
        rw [e]
        simp [N, Fin.ext_iff]
      · intro i _
        simp [N, Fin.ext_iff]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · have e0 : (N x (k + 2)).submatrix Fin.succ (Fin.succAbove 0) = N x (k + 1) := by
        rw [Fin.succAbove_zero, N_sub]
      have a0 : N x (k + 2) 0 0 = x := by simp [N]
      have a1 : N x (k + 2) 0 (Fin.succ 0) = I := by simp [N, Fin.ext_iff]
      have s1 : (Fin.succ 0 : Fin (k + 2)) = 1 := rfl
      rw [e0, a0, a1, s1, hm, h1, h2, S_rec x (k + 2)]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      push_cast
      linear_combination (-(S x (k + 2) : ℂ)) * I_mul_I
    · intro i _
      have : N x (k + 2) 0 i.succ.succ = 0 := by simp [N, Fin.ext_iff]
      rw [this]; ring
noncomputable def g (x : ℝ) (k m : ℕ) : ℂ := (-I) ^ m * (S x (k - m + 1) : ℂ) / (S x (k + 2) : ℂ)
theorem sum_up (k j : ℕ) (hj : j < k) (f : ℕ → ℂ) (hf : f k = 0) :
    (∑ l : Fin k, if l.val = j + 1 then f l.val else 0) = f (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = j + 1 then f l else 0), Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have : j + 1 = k := by simp at h; omega
    rw [this, hf]
theorem sum_down (k j : ℕ) (hj : j < k) (f : ℕ → ℂ) :
    (∑ l : Fin k, if j = l.val + 1 then f l.val else 0) = if j = 0 then 0 else f (j - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if j = l + 1 then f l else 0)]
  split_ifs with h
  · subst h; simp
  · rw [Finset.sum_eq_single (j - 1)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hb; exact absurd (Finset.mem_range.2 (by omega)) hb
theorem N_g {x : ℝ} (hx : 0 < x) (k : ℕ) (j : Fin k) :
    ∑ l, N x k j l * g x k l.val = if j.val = 0 then 1 else 0 := by
  have hP : (S x (k + 2) : ℂ) ≠ 0 := by exact_mod_cast (S_pos hx k).ne'
  have hk : g x k k = 0 := by simp [g, S]
  have e : ∀ l : Fin k, N x k j l * g x k l.val = (if j = l then (x : ℂ) * g x k l.val else 0)
      + I * (if l.val = j.val + 1 then g x k l.val else 0) + I * (if j.val = l.val + 1 then g x k l.val else 0) := by
    intro l
    by_cases h : j = l
    · subst h; simp [N]
    · have h' : j.val ≠ l.val := fun c => h (Fin.ext c)
      simp only [N, of_apply, if_neg h]
      by_cases h1 : l.val = j.val + 1
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by omega)]; ring
      · by_cases h2 : j.val = l.val + 1
        · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; ring
        · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sum_up k j.val j.isLt (g x k) hk, sum_down k j.val j.isLt (g x k)]
  obtain ⟨j, hj⟩ := j
  simp only
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m + 1 := ⟨k - j - 1, by omega⟩
  have a1 : j + m + 1 - (j + 1) + 1 = m + 1 := by omega
  cases j with
  | zero =>
    simp only [if_true, mul_zero, add_zero, g, a1, pow_zero, one_mul]
    have b1 : 0 + m + 1 - 0 + 1 = m + 2 := by omega
    have b2 : 0 + m + 1 + 2 = (m + 1) + 2 := by omega
    rw [b2] at hP ⊢
    simp only [pow_one, Nat.zero_add]
    rw [S_rec x (m + 1)] at hP ⊢
    push_cast at hP ⊢
    field_simp
    linear_combination (-(S x (m + 1) : ℂ)) * I_sq
  | succ i =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, g, a1]
    have b1 : i + 1 + m + 1 - (i + 1) + 1 = m + 2 := by omega
    have b2 : i + 1 + m + 1 - i + 1 = m + 3 := by omega
    have b3 : S x (m + 3) = x * S x (m + 2) + S x (m + 1) := S_rec x (m + 1)
    rw [b1, b2, b3]
    push_cast
    simp only [pow_succ]
    linear_combination ((-I) ^ i * (S x (m + 1) : ℂ) * I / (S x (i + 1 + m + 1 + 2) : ℂ)) * I_sq
theorem N_rev (x : ℝ) (k : ℕ) (i j : Fin k) : N x k i.rev j.rev = N x k i j := by
  have h : (j.rev.val = i.rev.val + 1 ∨ i.rev.val = j.rev.val + 1) ↔ (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
    simp only [Fin.val_rev]; omega
  simp only [N, of_apply, Fin.rev_inj, h]
theorem N_g' {x : ℝ} (hx : 0 < x) (k : ℕ) (j : Fin k) :
    ∑ l, N x k j l * g x k l.rev.val = if j.val + 1 = k then 1 else 0 := by
  have h := N_g hx k j.rev
  rw [← Equiv.sum_comp Fin.revPerm] at h
  simp only [Fin.revPerm_apply, N_rev] at h
  rw [h]
  have : j.rev.val = 0 ↔ j.val + 1 = k := by simp only [Fin.val_rev]; omega
  simp only [this]
theorem det_blocks {n : ℕ} (k : Fin n → ℕ) (d : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) :
    (blockDiagonal' d).det = ∏ i, (d i).det := by
  rw [(blockTriangular_blockDiagonal' d).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : Fin (k i) ≃ {p : Σ i, Fin (k i) // p.1 = i} :=
    { toFun := fun j => ⟨⟨i, j⟩, rfl⟩
      invFun := fun p => Fin.cast (congrArg k p.2) p.1.2
      left_inv := fun j => rfl
      right_inv := fun p => by
        obtain ⟨⟨a, b⟩, h⟩ := p
        subst h
        rfl }
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext a b
  simp [e, toSquareBlock_def, blockDiagonal'_apply_eq]
noncomputable def al (x : ℝ) (k : ℕ) : ℂ := (S x (k + 1) : ℂ) / (S x (k + 2) : ℂ)
noncomputable def be (x : ℝ) (k : ℕ) : ℂ := I * (-I) ^ k / (S x (k + 2) : ℂ)
def d1 {B : Type} [DecidableEq B] (a b : B) : ℂ := if a = b then 1 else 0
noncomputable def T {B : Type} [DecidableEq B] (x : ℝ) (k : ℕ) (s t a b : B) : ℂ :=
  (d1 s a * d1 s b + d1 t a * d1 t b) * al x k + (d1 s a * d1 t b + d1 t a * d1 s b) * be x k
theorem chain_det {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} (k : Fin n → ℕ) (s t : Fin n → B)
    (h1 : ∀ i, s i = t i → 2 ≤ k i)
    (h2 : ∀ i j, k i = 0 → k j = 0 → (s i = s j ∧ t i = t j) ∨ (s i = t j ∧ t i = s j) → i = j)
    {x : ℝ} (hx : 0 < x) :
    W (Chain k s t) univ x = (∏ i, (S x (k i + 2) : ℂ)) *
      (Matrix.of fun a b : B => (if a = b then (x : ℂ) else 0) + ∑ i, T x (k i) (s i) (t i) a b).det := by
  classical
  let M : Matrix (B ⊕ Σ i, Fin (k i)) (B ⊕ Σ i, Fin (k i)) ℂ :=
    Matrix.of fun u v => if u = v then (x : ℂ) else if (Chain k s t).Adj u v then I else 0
  have hW : W (Chain k s t) univ x = M.det := by
    unfold W
    convert det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun v => Finset.mem_univ v)) M using 2
    ext ⟨i, hi⟩ ⟨j, hj⟩
    by_cases h : i = j
    · subst h; simp [M]
    · have h' : (⟨i, hi⟩ : (univ : Finset (B ⊕ Σ i, Fin (k i)))) ≠ ⟨j, hj⟩ := fun c => h (congrArg Subtype.val c)
      rw [of_apply, if_neg h', submatrix_apply]
      exact (if_neg h).symm
  let Y : Matrix (Σ i, Fin (k i)) B ℂ :=
    Matrix.of fun p b => I * (d1 (s p.1) b * g x (k p.1) p.2.val + d1 (t p.1) b * g x (k p.1) p.2.rev.val)
  have hD : M.toBlocks₂₂ = blockDiagonal' (fun i => N x (k i)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst h
      rw [blockDiagonal'_apply_eq]
      by_cases hab : a = b
      · subst hab; simp [toBlocks₂₂, M, N]
      · have hv : a.val ≠ b.val := fun c => hab (Fin.ext c)
        simp [toBlocks₂₂, M, N, Chain, chainRel, hab]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      have h' : ¬ j = i := fun c => h c.symm
      simp [toBlocks₂₂, M, Chain, chainRel, h, h']
  have hB : ∀ a (p : Σ i, Fin (k i)), M.toBlocks₁₂ a p
      = I * (d1 (s p.1) a * (if p.2.val = 0 then 1 else 0) + d1 (t p.1) a * (if p.2.val + 1 = k p.1 then 1 else 0)) := by
    intro a p
    have hex : ¬ ((s p.1 = a ∧ p.2.val = 0) ∧ (t p.1 = a ∧ p.2.val + 1 = k p.1)) := by
      rintro ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩
      have := h1 p.1 (u1.trans u3.symm)
      omega
    have hm : M.toBlocks₁₂ a p = if (s p.1 = a ∧ p.2.val = 0) ∨ (t p.1 = a ∧ p.2.val + 1 = k p.1) then I else 0 := by
      simp [toBlocks₁₂, M, Chain, chainRel]
    rw [hm]
    unfold d1
    by_cases u : s p.1 = a ∧ p.2.val = 0
    · have v : ¬ (t p.1 = a ∧ p.2.val + 1 = k p.1) := fun v => hex ⟨u, v⟩
      rw [if_pos (Or.inl u), if_pos u.1, if_pos u.2]
      by_cases w : t p.1 = a
      · rw [if_neg (fun c => v ⟨w, c⟩)]; ring
      · rw [if_neg w]; ring
    · have z : (if s p.1 = a then (1 : ℂ) else 0) * (if p.2.val = 0 then 1 else 0) = 0 := by
        split_ifs <;> first | exact absurd ⟨by assumption, by assumption⟩ u | ring
      rw [z, zero_add]
      by_cases v : t p.1 = a ∧ p.2.val + 1 = k p.1
      · rw [if_pos (Or.inr v), if_pos v.1, if_pos v.2]; ring
      · rw [if_neg (not_or.2 ⟨u, v⟩)]
        split_ifs <;> first | exact absurd ⟨by assumption, by assumption⟩ v | ring
  have hC : M.toBlocks₂₁ = blockDiagonal' (fun i => N x (k i)) * Y := by
    ext ⟨i, j⟩ b
    have hs : M.toBlocks₂₁ ⟨i, j⟩ b = M.toBlocks₁₂ b ⟨i, j⟩ := by
      simp [toBlocks₂₁, toBlocks₁₂, M, SimpleGraph.adj_comm]
    have hr : (blockDiagonal' (fun i => N x (k i)) * Y) ⟨i, j⟩ b = ∑ l : Fin (k i), N x (k i) j l * Y ⟨i, l⟩ b := by
      rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp [blockDiagonal'_apply_eq]
      · intro c _ hc
        exact Finset.sum_eq_zero fun l _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hc), zero_mul]
      · simp
    have e : ∀ l : Fin (k i), N x (k i) j l * Y ⟨i, l⟩ b
        = I * d1 (s i) b * (N x (k i) j l * g x (k i) l.val) + I * d1 (t i) b * (N x (k i) j l * g x (k i) l.rev.val) := by
      intro l; simp only [Y, of_apply]; ring
    rw [hs, hB, hr]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, N_g hx, N_g' hx]
    ring
  have hsch : M.det = (M.toBlocks₁₁ - M.toBlocks₁₂ * Y).det * (blockDiagonal' (fun i => N x (k i))).det := by
    have e : M = fromBlocks (M.toBlocks₁₁ - M.toBlocks₁₂ * Y) M.toBlocks₁₂ 0 (blockDiagonal' (fun i => N x (k i)))
        * fromBlocks 1 0 Y 1 := by
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, sub_add_cancel]
      rw [← hC, ← hD, fromBlocks_toBlocks]
    conv_lhs => rw [e]
    rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, mul_one, mul_one]
  rw [hW, hsch, det_blocks, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => det_N x (k i)
  congr 1
  ext a b
  have hA : M.toBlocks₁₁ a b = (if a = b then (x : ℂ) else 0)
      + ∑ i, (if k i = 0 then I * (d1 (s i) a * d1 (t i) b + d1 (t i) a * d1 (s i) b) else 0) := by
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_zero, add_zero]
      · simp [toBlocks₁₁, M]
      intro i _
      split_ifs with hk
      · have : ¬ (s i = a ∧ t i = a) := fun c => by
          have := h1 i (c.1.trans c.2.symm); omega
        unfold d1
        split_ifs with c1 c2 <;> first | (exact absurd ⟨by assumption, by assumption⟩ this) | ring
      · rfl
    · have hm : M.toBlocks₁₁ a b = if (∃ i, k i = 0 ∧ s i = a ∧ t i = b) ∨ (∃ i, k i = 0 ∧ s i = b ∧ t i = a)
          then I else 0 := by
        simp [toBlocks₁₁, M, Chain, chainRel, hab]
      rw [hm, if_neg hab, zero_add]
      by_cases hex : (∃ i, k i = 0 ∧ s i = a ∧ t i = b) ∨ (∃ i, k i = 0 ∧ s i = b ∧ t i = a)
      · rw [if_pos hex]
        obtain ⟨i, hk, hi⟩ : ∃ i, k i = 0 ∧ ((s i = a ∧ t i = b) ∨ (s i = b ∧ t i = a)) := by
          rcases hex with ⟨i, hk, hi⟩ | ⟨i, hk, hi⟩
          · exact ⟨i, hk, Or.inl hi⟩
          · exact ⟨i, hk, Or.inr hi⟩
        rw [Finset.sum_eq_single i]
        · rcases hi with ⟨u, v⟩ | ⟨u, v⟩ <;> simp [hk, d1, u, v, hab, Ne.symm hab]
        · intro j _ hj
          split_ifs with hkj
          · have n1 : ¬ (s j = a ∧ t j = b) := fun c => hj <| h2 j i hkj hk <| by
              rcases hi with ⟨u, v⟩ | ⟨u, v⟩
              · exact Or.inl ⟨c.1.trans u.symm, c.2.trans v.symm⟩
              · exact Or.inr ⟨c.1.trans v.symm, c.2.trans u.symm⟩
            have n2 : ¬ (t j = a ∧ s j = b) := fun c => hj <| h2 j i hkj hk <| by
              rcases hi with ⟨u, v⟩ | ⟨u, v⟩
              · exact Or.inr ⟨c.2.trans v.symm, c.1.trans u.symm⟩
              · exact Or.inl ⟨c.2.trans u.symm, c.1.trans v.symm⟩
            unfold d1
            split_ifs <;> first
              | (exact absurd ⟨by assumption, by assumption⟩ n1)
              | (exact absurd ⟨by assumption, by assumption⟩ n2)
              | ring
          · rfl
        · simp
      · rw [if_neg hex, Finset.sum_eq_zero]
        intro i _
        split_ifs with hk
        · have n1 : ¬ (s i = a ∧ t i = b) := fun c => hex (Or.inl ⟨i, hk, c⟩)
          have n2 : ¬ (t i = a ∧ s i = b) := fun c => hex (Or.inr ⟨i, hk, c.2, c.1⟩)
          unfold d1
          split_ifs <;> first
            | (exact absurd ⟨by assumption, by assumption⟩ n1)
            | (exact absurd ⟨by assumption, by assumption⟩ n2)
            | ring
        · rfl
  have hBY : (M.toBlocks₁₂ * Y) a b = ∑ i, ∑ j : Fin (k i), M.toBlocks₁₂ a ⟨i, j⟩ * Y ⟨i, j⟩ b := by
    rw [mul_apply, Fintype.sum_sigma]
  rw [Matrix.sub_apply, hA, hBY, of_apply, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hB, Y, of_apply, T]
  rcases Nat.eq_zero_or_pos (k i) with hk | hk
  · have : IsEmpty (Fin (k i)) := by rw [hk]; infer_instance
    rw [if_pos hk]
    simp [hk, al, be, S]
    ring
  · obtain ⟨m, hm⟩ : ∃ m, k i = m + 1 := ⟨k i - 1, by omega⟩
    rw [if_neg (by omega), zero_sub]
    have key : ∀ m, m = k i → ∀ f : Fin m → ℂ, ∀ h0 : 0 < m,
        (∑ j : Fin m, (if j.val = 0 then f j else 0)) = f ⟨0, h0⟩ ∧
        (∑ j : Fin m, (if j.val + 1 = m then f j else 0)) = f ⟨m - 1, by omega⟩ := by
      intro m _ f h0
      constructor
      · rw [Finset.sum_eq_single ⟨0, h0⟩]
        · simp
        · intro c _ hc; rw [if_neg (fun e => hc (Fin.ext e))]
        · simp
      · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · rw [if_pos (by simp only; omega)]
        · intro c _ hc; rw [if_neg (fun e => hc (Fin.ext (by simp only; omega)))]
        · simp
    set f : Fin (k i) → ℂ := fun j => d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val with hf
    have e : ∀ j : Fin (k i), I * (d1 (s i) a * (if j.val = 0 then 1 else 0)
          + d1 (t i) a * (if j.val + 1 = k i then 1 else 0))
          * (I * (d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val))
        = -(d1 (s i) a * (if j.val = 0 then f j else 0)) - d1 (t i) a * (if j.val + 1 = k i then f j else 0) := by
      intro j
      have q : ∀ (c : Prop) [Decidable c], (if c then f j else 0) = (if c then 1 else 0) * f j := by
        intro c _; split_ifs <;> simp
      rw [q, q]
      simp only [hf]
      linear_combination ((d1 (s i) a * (if j.val = 0 then 1 else 0) + d1 (t i) a * (if j.val + 1 = k i then 1 else 0))
          * (d1 (s i) b * g x (k i) j.val + d1 (t i) b * g x (k i) j.rev.val)) * I_mul_I
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, (key _ rfl f hk).1, (key _ rfl f hk).2]
    have g0 : g x (k i) 0 = al x (k i) := by simp [g, al]
    have g1 : g x (k i) (k i - 1) = be x (k i) := by
      have u1 : k i - (k i - 1) + 1 = 2 := by omega
      have u2 : I * (-I) ^ (k i) = (-I) ^ (k i - 1) := by
        have u3 : k i - 1 = m := by omega
        rw [u3, hm, pow_succ]
        linear_combination (-(-I) ^ m) * I_mul_I
      simp only [g, be, u1, u2, S_two, ofReal_one, mul_one]
    have r0 : k i - (0 + 1) = k i - 1 := by omega
    have r1 : k i - (k i - 1 + 1) = 0 := by omega
    simp only [hf, Fin.val_rev, r0, r1, g0, g1]
    ring
theorem cass (x : ℝ) : ∀ a, S x (a + 2) ^ 2 - x * S x (a + 2) * S x (a + 1) - S x (a + 1) ^ 2 = (-1) ^ a
  | 0 => by simp [S]
  | (a + 1) => by
    have h := cass x a
    rw [show a + 1 + 2 = (a + 1) + 2 from rfl, S_rec x (a + 1), pow_succ]
    linear_combination (-1) * h
theorem om_sq (a : ℕ) : om a ^ 2 = (-1) ^ a := by
  unfold om
  rw [neg_sq, ← pow_mul, mul_comm, pow_mul, neg_sq, I_sq]
theorem om_mul (a b : ℕ) : om a * om b = -om (a + b) := by
  unfold om; rw [pow_add]; ring
theorem om_cass (x : ℝ) (a : ℕ) : om a ^ 2
    = (S x (a + 2) : ℂ) ^ 2 - x * S x (a + 2) * S x (a + 1) - (S x (a + 1) : ℂ) ^ 2 := by
  rw [om_sq]; exact_mod_cast (cass x a).symm
theorem S_add1 (x : ℝ) (a b : ℕ) : S x (a + b + 1)
    = S x (a + 1) * S x (b + 2) + S x (a + 2) * S x (b + 1) - x * S x (a + 1) * S x (b + 1) := by
  cases b with
  | zero => simp [S]
  | succ c =>
    have h := S_add x a c
    rw [show a + (c + 1) + 1 = a + c + 2 by ring, h, show c + 1 + 2 = (c + 1) + 2 from rfl, S_rec x (c + 1)]
    ring
theorem S_c (x : ℝ) (a : ℕ) : (S x a : ℂ) = S x (a + 2) - x * S x (a + 1) := by
  rw [S_rec]; push_cast; ring
theorem be_om (x : ℝ) {a : ℕ} (ha : 1 ≤ a) : be x (a - 1) = om a / (S x (a + 1) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have : I * (-I) ^ m = om (m + 1) := by unfold om; rw [pow_succ]; ring
  simp only [be, Nat.add_sub_cancel, this]
theorem al_S (x : ℝ) {a : ℕ} (ha : 1 ≤ a) : al x (a - 1) = (S x a : ℂ) / (S x (a + 1) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  simp only [al, Nat.add_sub_cancel]
theorem S_ne {x : ℝ} (hx : 0 < x) {a : ℕ} (ha : 1 ≤ a) : (S x (a + 1) : ℂ) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  exact_mod_cast (S_pos hx m).ne'
theorem pred2 {a : ℕ} (ha : 1 ≤ a) : a - 1 + 2 = a + 1 := by omega
theorem valCyc : ValCyc := by
  intro x hx
  constructor
  · intro l hl
    have h := chain_det (B := Fin 1) (fun _ : Fin 1 => l - 1) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by omega) (fun i j _ _ _ => Subsingleton.elim i j) hx
    rw [cyc1, h]
    have hl1 : 1 ≤ l := by omega
    have p := S_ne hx hl1
    simp only [det_fin_one, of_apply, Fin.sum_univ_one, Fin.prod_univ_one, T, d1, if_true, pred2 hl1,
      al_S x hl1, be_om x hl1]
    have q : S x (l + 2) = x * S x (l + 1) + S x l := S_rec x l
    rw [zc, q]
    push_cast
    field_simp
    ring
  · intro a b ha hb hab
    have h := chain_det (B := Fin 2) ![a - 1, b - 1] (fun _ => 0) (fun _ => 1)
      (fun _ h => absurd h (by decide)) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [cyc2, h]
    have p1 := S_ne hx ha
    have p2 := S_ne hx hb
    have n10 : (1 : Fin 2) ≠ 0 := by decide
    have n01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [det_fin_two, of_apply, Fin.sum_univ_two, Fin.prod_univ_two, T, d1, if_true, n10, n01, if_false,
      cons_val_zero, cons_val_one, pred2 ha, pred2 hb, al_S x ha, al_S x hb, be_om x ha, be_om x hb]
    have e1 : S x (a + b + 2) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := S_add x a b
    have e2 := S_add1 x a b
    have e3 : S x (a + b) = S x (a + b + 2) - x * S x (a + b + 1) := by rw [S_rec]; ring
    have m := om_mul a b
    have o : om (a + b) = -(om a * om b) := by rw [m]; ring
    rw [zc, o, e3, e1, e2]
    push_cast
    rw [S_c x a, S_c x b]
    simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, zero_mul]
    field_simp
    linear_combination (-(S x (b + 1) : ℂ) ^ 2) * om_cass x a + (-(S x (a + 1) : ℂ) ^ 2) * om_cass x b
theorem valTwo : ValTwo := by
  intro x hx r s hr hs
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have p1 := S_ne hx hr1
  have p2 := S_ne hx hs1
  have e1 : S x (r + s + 2) = S x (r + 2) * S x (s + 2) + S x (r + 1) * S x (s + 1) := S_add x r s
  have e2 := S_add1 x r s
  constructor
  · have h := chain_det (B := Fin 1) ![r - 1, s - 1] (fun _ => 0) (fun _ => 0)
      (fun i _ => by fin_cases i <;> simp <;> omega) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [fig8, h]
    simp only [det_fin_one, of_apply, Fin.sum_univ_two, Fin.prod_univ_two, T, d1, if_true,
      cons_val_zero, cons_val_one, pred2 hr1, pred2 hs1, al_S x hr1, al_S x hs1, be_om x hr1, be_om x hs1]
    have u1 : r + s + 1 - r = s + 1 := by omega
    have u2 : r + s + 1 - s = r + 1 := by omega
    have u3 : r + s + 1 - r - s = 1 := by omega
    have s1 : S x 1 = 0 := by simp [S]
    rw [twoW, u3, u1, u2, s1, zc, zc, e2]
    push_cast
    rw [S_c x r, S_c x s]
    field_simp
    ring
  · intro d hd
    have h := chain_det (B := Fin 2) ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1]
      (fun i hi => by
        fin_cases i
        · simp; omega
        · simp; omega
        · exact absurd hi (by decide)) (fun i j hi hj _ => by
        fin_cases i <;> fin_cases j <;> simp_all <;> omega) hx
    rw [dumb, h]
    have p3 := S_ne hx hd
    have n10 : (1 : Fin 2) ≠ 0 := by decide
    have n01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [det_fin_two, of_apply, Fin.sum_univ_three, Fin.prod_univ_three, T, d1, if_true, n10, n01, if_false,
      cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, pred2 hr1, pred2 hs1, pred2 hd,
      al_S x hr1, al_S x hs1, al_S x hd, be_om x hr1, be_om x hs1, be_om x hd]
    have f1 : S x (r + s + d + 1) = S x (r + s + 2) * S x (d + 1) + S x (r + s + 1) * S x d := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      exact S_add x (r + s) m
    have u1 : r + s + d + 1 - r = s + d + 1 := by omega
    have u2 : r + s + d + 1 - s = r + d + 1 := by omega
    have u3 : r + s + d + 1 - r - s = d + 1 := by omega
    rw [twoW, u3, u1, u2, f1, e1, e2, S_add1 x s d, S_add1 x r d, zc, zc]
    push_cast
    rw [S_c x r, S_c x s, S_c x d]
    simp only [mul_zero, add_zero, zero_add, mul_one, one_mul, zero_mul]
    field_simp
    linear_combination (-((S x (r + 1) : ℂ) * S x (s + 1))) * om_cass x d
end Bic.BicVal

end

section

namespace Tri.TriCut
open Bic Finset
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
theorem det_unit (K : Finset V) (u : V) (hu : u ∈ K) (f : V → V → ℂ) :
    Matrix.det (Matrix.updateRow (Matrix.of fun a b : K => f a.1 b.1) ⟨u, hu⟩ (Pi.single ⟨u, hu⟩ 1))
      = Matrix.det (Matrix.of fun a b : (K.erase u : Finset V) => f a.1 b.1) := by
  let g : Unit ⊕ (K.erase u : Finset V) → K :=
    Sum.elim (fun _ => ⟨u, hu⟩) (fun a => ⟨a.1, mem_of_mem_erase a.2⟩)
  have hg : Function.Bijective g := by
    constructor
    · rintro (a | a) (b | b) e
      · rfl
      · exact absurd (congrArg Subtype.val e).symm (ne_of_mem_erase b.2)
      · exact absurd (congrArg Subtype.val e) (ne_of_mem_erase a.2)
      · have := congrArg Subtype.val e
        exact congrArg Sum.inr (Subtype.ext this)
    · rintro ⟨a, ha⟩
      by_cases h : a = u
      · exact ⟨Sum.inl (), Subtype.ext h.symm⟩
      · exact ⟨Sum.inr ⟨a, mem_erase.2 ⟨h, ha⟩⟩, rfl⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg)]
  have e : (Matrix.updateRow (Matrix.of fun a b : K => f a.1 b.1) ⟨u, hu⟩ (Pi.single ⟨u, hu⟩ 1)).submatrix
        (Equiv.ofBijective g hg) (Equiv.ofBijective g hg)
      = Matrix.fromBlocks 1 0 (Matrix.of fun (a : (K.erase u : Finset V)) (_ : Unit) => f a.1 u)
          (Matrix.of fun a b : (K.erase u : Finset V) => f a.1 b.1) := by
    ext (a | a) (b | b)
    · simp [g]
    · have : (⟨b.1, mem_of_mem_erase b.2⟩ : K) ≠ ⟨u, hu⟩ := fun h => ne_of_mem_erase b.2 (congrArg Subtype.val h)
      simp [g, this]
    · have : (⟨a.1, mem_of_mem_erase a.2⟩ : K) ≠ ⟨u, hu⟩ := fun h => ne_of_mem_erase a.2 (congrArg Subtype.val h)
      simp [g, this]
    · have : (⟨a.1, mem_of_mem_erase a.2⟩ : K) ≠ ⟨u, hu⟩ := fun h => ne_of_mem_erase a.2 (congrArg Subtype.val h)
      simp [g, Matrix.updateRow_ne this]
  rw [e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
theorem det_block (C D : Finset V) (hd : Disjoint C D) (N : Matrix (C ∪ D : Finset V) (C ∪ D : Finset V) ℂ)
    (f g : V → V → ℂ) (h1 : ∀ a b : (C ∪ D : Finset V), a.1 ∈ C → b.1 ∈ C → N a b = f a.1 b.1)
    (h2 : ∀ a b : (C ∪ D : Finset V), a.1 ∈ D → b.1 ∈ D → N a b = g a.1 b.1)
    (h0 : ∀ a b : (C ∪ D : Finset V), a.1 ∈ C → b.1 ∈ D → N a b = 0) :
    N.det = Matrix.det (Matrix.of fun a b : C => f a.1 b.1) * Matrix.det (Matrix.of fun a b : D => g a.1 b.1) := by
  let e : C ⊕ D → (C ∪ D : Finset V) :=
    Sum.elim (fun a => ⟨a.1, mem_union_left _ a.2⟩) (fun a => ⟨a.1, mem_union_right _ a.2⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (a | a) (b | b) h
      · have : a.1 = b.1 := by have k := congrArg Subtype.val h; exact k
        exact congrArg Sum.inl (Subtype.ext this)
      · have : a.1 = b.1 := by have k := congrArg Subtype.val h; exact k
        exact absurd b.2 (disjoint_left.1 hd (this ▸ a.2))
      · have : a.1 = b.1 := by have k := congrArg Subtype.val h; exact k
        exact absurd a.2 (disjoint_left.1 hd (this ▸ b.2))
      · have : a.1 = b.1 := by have k := congrArg Subtype.val h; exact k
        exact congrArg Sum.inr (Subtype.ext this)
    · rintro ⟨a, ha⟩
      rcases mem_union.1 ha with h | h
      · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective e he)]
  have q : N.submatrix (Equiv.ofBijective e he) (Equiv.ofBijective e he)
      = Matrix.fromBlocks (Matrix.of fun a b : C => f a.1 b.1) 0
          (Matrix.of fun (a : D) (b : C) => N (e (Sum.inr a)) (e (Sum.inl b)))
          (Matrix.of fun a b : D => g a.1 b.1) := by
    ext (a | a) (b | b)
    · exact h1 _ _ a.2 b.2
    · exact h0 _ _ a.2 b.2
    · rfl
    · exact h2 _ _ a.2 b.2
  rw [q, Matrix.det_fromBlocks_zero₁₂]
theorem W_of (K : Finset V) (x : ℝ) : W G K x = Matrix.det (Matrix.of fun a b : K => BicW.M G x a.1 b.1) :=
  BicW.W_sub G K x
theorem glue (C R : Finset V) (u : V) (x : ℝ) (hCR : C ∩ R = {u})
    (he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) :
    W G (C ∪ R) x = W G C x * W G (R.erase u) x + W G (C.erase u) x * W G R x
      - x * W G (C.erase u) x * W G (R.erase u) x := by
  have huCR : u ∈ C ∩ R := by rw [hCR]; exact mem_singleton_self u
  have huC := (mem_inter.1 huCR).1
  have huR := (mem_inter.1 huCR).2
  have hboth : ∀ a, a ∈ C → a ∈ R → a = u := fun a h1 h2 => by
    have : a ∈ C ∩ R := mem_inter.2 ⟨h1, h2⟩
    rw [hCR] at this
    exact mem_singleton.1 this
  have hz : ∀ a ∈ C, ∀ b ∈ R, a ≠ u → b ≠ u → BicW.M G x a b = 0 ∧ BicW.M G x b a = 0 := by
    intro a ha b hb hau hbu
    have hab : a ≠ b := fun h => hau (hboth a ha (h ▸ hb))
    have hn : ¬ G.Adj a b := fun h => (he a ha b hb h).elim hau hbu
    exact ⟨BicW.M_zero G hab hn, BicW.M_zero G hab.symm (fun h => hn h.symm)⟩
  have huU : u ∈ C ∪ R := mem_union_left _ huC
  set N : Matrix (C ∪ R : Finset V) (C ∪ R : Finset V) ℂ := Matrix.of fun a b => BicW.M G x a.1 b.1 with hN
  set r1 : (C ∪ R : Finset V) → ℂ := fun b => if b.1 ∈ C then BicW.M G x u b.1 else 0 with hr1
  set r2 : (C ∪ R : Finset V) → ℂ := fun b => if b.1 ∈ C then 0 else BicW.M G x u b.1 with hr2
  have hsplit : N.det = (N.updateRow ⟨u, huU⟩ r1).det + (N.updateRow ⟨u, huU⟩ r2).det := by
    rw [← Matrix.det_updateRow_add]
    have : r1 + r2 = N ⟨u, huU⟩ := by
      funext b
      simp only [Pi.add_apply, hr1, hr2, hN, Matrix.of_apply]
      split_ifs <;> simp
    rw [this, Matrix.updateRow_eq_self]
  have hne : ∀ a : (C ∪ R : Finset V), a.1 ≠ u → a ≠ ⟨u, huU⟩ := fun a h e => h (congrArg Subtype.val e)
  have h1 : (N.updateRow ⟨u, huU⟩ r1).det = W G C x * W G (R.erase u) x := by
    have hU : C ∪ R = C ∪ R.erase u := by
      ext a
      simp only [mem_union, mem_erase]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases ha : a = u
          · exact Or.inl (ha ▸ huC)
          · exact Or.inr ⟨ha, h⟩
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.2
    have hd : Disjoint C (R.erase u) := disjoint_left.2 fun a ha hb =>
      ne_of_mem_erase hb (hboth a ha (mem_of_mem_erase hb))
    rw [W_of G C, W_of G (R.erase u)]
    let q : (C ∪ R.erase u : Finset V) ≃ (C ∪ R : Finset V) := Equiv.subtypeEquivRight (fun a => by rw [← hU])
    rw [← Matrix.det_submatrix_equiv_self q]
    refine det_block C (R.erase u) hd _ (BicW.M G x) (BicW.M G x) ?_ ?_ ?_
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r1) (q a) (q b) = BicW.M G x a.1 b.1
      by_cases hau : a.1 = u
      · have : q a = ⟨u, huU⟩ := Subtype.ext hau
        rw [this, Matrix.updateRow_self, hau]
        exact if_pos hb
      · rw [Matrix.updateRow_ne (hne (q a) hau)]
        rfl
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r1) (q a) (q b) = BicW.M G x a.1 b.1
      rw [Matrix.updateRow_ne (hne (q a) (ne_of_mem_erase ha))]
      rfl
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r1) (q a) (q b) = 0
      have hbu := ne_of_mem_erase hb
      have hbR := mem_of_mem_erase hb
      have hbC : b.1 ∉ C := fun h => hbu (hboth _ h hbR)
      by_cases hau : a.1 = u
      · have : q a = ⟨u, huU⟩ := Subtype.ext hau
        rw [this, Matrix.updateRow_self]
        exact if_neg hbC
      · rw [Matrix.updateRow_ne (hne (q a) hau)]
        exact (hz a.1 ha b.1 hbR hau hbu).1
  set h : V → V → ℂ := fun a b => if a = u ∧ b = u then 0 else BicW.M G x a b with hh
  have h2 : (N.updateRow ⟨u, huU⟩ r2).det
      = W G (C.erase u) x * Matrix.det (Matrix.of fun a b : R => h a.1 b.1) := by
    have hU : C ∪ R = C.erase u ∪ R := by
      ext a
      simp only [mem_union, mem_erase]
      constructor
      · rintro (h | h)
        · by_cases ha : a = u
          · exact Or.inr (ha ▸ huR)
          · exact Or.inl ⟨ha, h⟩
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h.2
        · exact Or.inr h
    have hd : Disjoint (C.erase u) R := disjoint_left.2 fun a ha hb =>
      ne_of_mem_erase ha (hboth a (mem_of_mem_erase ha) hb)
    rw [W_of G (C.erase u), ← Matrix.det_transpose (N.updateRow ⟨u, huU⟩ r2),
      ← Matrix.det_transpose (Matrix.of fun a b : R => h a.1 b.1)]
    let q : (C.erase u ∪ R : Finset V) ≃ (C ∪ R : Finset V) := Equiv.subtypeEquivRight (fun a => by rw [← hU])
    rw [← Matrix.det_submatrix_equiv_self q]
    refine det_block (C.erase u) R hd _ (fun a b => BicW.M G x b a) (fun a b => h b a) ?_ ?_ ?_ |>.trans ?_
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r2) (q b) (q a) = BicW.M G x b.1 a.1
      rw [Matrix.updateRow_ne (hne (q b) (ne_of_mem_erase hb))]
      rfl
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r2) (q b) (q a) = h b.1 a.1
      by_cases hbu : b.1 = u
      · have : q b = ⟨u, huU⟩ := Subtype.ext hbu
        rw [this, Matrix.updateRow_self]
        change (if a.1 ∈ C then 0 else BicW.M G x u a.1) = h b.1 a.1
        simp only [hh, hbu, true_and]
        by_cases hau : a.1 = u
        · rw [if_pos hau, if_pos (show a.1 ∈ C by rw [hau]; exact huC)]
        · rw [if_neg hau, if_neg (fun k => hau (hboth _ k ha))]
      · rw [Matrix.updateRow_ne (hne (q b) hbu)]
        simp only [hh, hbu, false_and, if_false]
        rfl
    · intro a b ha hb
      change (N.updateRow ⟨u, huU⟩ r2) (q b) (q a) = 0
      have hau := ne_of_mem_erase ha
      have haC := mem_of_mem_erase ha
      by_cases hbu : b.1 = u
      · have : q b = ⟨u, huU⟩ := Subtype.ext hbu
        rw [this, Matrix.updateRow_self]
        exact if_pos haC
      · rw [Matrix.updateRow_ne (hne (q b) hbu)]
        exact (hz a.1 haC b.1 hb hau hbu).2
    · exact congrArg₂ (fun p q : ℂ => p * q) (Matrix.det_transpose (Matrix.of fun a b : (C.erase u : Finset V) => BicW.M G x a.1 b.1)) rfl
  have h3 : W G R x = Matrix.det (Matrix.of fun a b : R => h a.1 b.1) + x * W G (R.erase u) x := by
    set MR : Matrix R R ℂ := Matrix.of fun a b => BicW.M G x a.1 b.1 with hMR
    set s1 : R → ℂ := fun b => h u b.1 with hs1
    have hrow : MR ⟨u, huR⟩ = s1 + (x : ℂ) • Pi.single ⟨u, huR⟩ 1 := by
      funext b
      by_cases hb : b = ⟨u, huR⟩
      · subst hb
        simp [hMR, hs1, hh, BicW.M_self]
      · have : b.1 ≠ u := fun k => hb (Subtype.ext k)
        simp [hMR, hs1, hh, this, hb]
    have e1 : Matrix.of (fun a b : R => h a.1 b.1) = MR.updateRow ⟨u, huR⟩ s1 := by
      ext a b
      by_cases ha : a = ⟨u, huR⟩
      · subst ha
        rw [Matrix.updateRow_self]
        rfl
      · have : a.1 ≠ u := fun k => ha (Subtype.ext k)
        rw [Matrix.updateRow_ne ha]
        simp [hMR, hh, this]
    rw [W_of G R, ← hMR, W_of G (R.erase u), e1]
    have key : MR.det = (MR.updateRow ⟨u, huR⟩ s1).det
        + x * (MR.updateRow ⟨u, huR⟩ (Pi.single ⟨u, huR⟩ 1)).det := by
      rw [← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add, ← hrow, Matrix.updateRow_eq_self]
    rw [key, det_unit R u huR (BicW.M G x)]
  rw [W_of G (C ∪ R), ← hN, hsplit, h1, h2, h3]
  ring
theorem W_empty (x : ℝ) : W G ∅ x = 1 := BicLeaf.W_empty x
theorem sum_insert_deg [DecidableRel G.Adj] (T : Finset V) (w : V) (hw : w ∉ T) :
    ∑ a ∈ insert w T, ((insert w T).filter (G.Adj a)).card
      = ∑ a ∈ T, (T.filter (G.Adj a)).card + 2 * (T.filter (G.Adj w)).card := by
  have h0 : (insert w T).filter (G.Adj w) = T.filter (G.Adj w) := by
    rw [filter_insert, if_neg (G.irrefl)]
  have h1 : ∀ a ∈ T, ((insert w T).filter (G.Adj a)).card
      = (T.filter (G.Adj a)).card + if G.Adj w a then 1 else 0 := by
    intro a _
    rw [filter_insert]
    by_cases h : G.Adj a w
    · rw [if_pos h, if_pos h.symm, card_insert_of_notMem (fun k => hw (mem_filter.1 k).1)]
    · rw [if_neg h, if_neg (fun k => h k.symm), add_zero]
  rw [sum_insert hw, h0, sum_congr rfl h1, sum_add_distrib, ← card_filter]
  ring
theorem sum_deg_le [DecidableRel G.Adj] (U : Finset V) (h : Peel G ∅ U) (hne : U.Nonempty) :
    (∑ a ∈ U, (U.filter (G.Adj a)).card) + 2 ≤ 2 * U.card := by
  induction h with
  | base => exact absurd hne not_nonempty_empty
  | @add T w _ hw huniq ih =>
    rw [sum_insert_deg G T w hw, card_insert_of_notMem hw]
    have hle : (T.filter (G.Adj w)).card ≤ 1 :=
      card_le_one.2 (fun a ha b hb => huniq a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
        (mem_filter.1 ha).2 (mem_filter.1 hb).2)
    rcases T.eq_empty_or_nonempty with h | h
    · subst h; simp
    · have := ih h
      omega
theorem path_val [DecidableRel G.Adj] (x : ℝ) : ∀ (n : ℕ) (U : Finset V), U.card = n → Peel G ∅ U →
    (∀ a ∈ U, (U.filter (G.Adj a)).card ≤ 2) → (∑ a ∈ U, (U.filter (G.Adj a)).card) + 2 = 2 * U.card →
    W G U x = S x (U.card + 2) ∧ ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ 1 → W G (U.erase v) x = S x (U.card + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hn hP hdeg hsum
    cases hP with
    | base => simp at hsum
    | @add T w hT hw huniq =>
      have hcard : (insert w T).card = T.card + 1 := card_insert_of_notMem hw
      by_cases hT0 : T = ∅
      · subst hT0
        have h1 : W G (insert w ∅) x = x * W G ∅ x := BicW.isol G ∅ w x (notMem_empty w) (by simp)
        refine ⟨?_, fun v hv _ => ?_⟩
        · rw [h1, W_empty]; simp [S]
        · have : v = w := by simpa using hv
          subst this
          simp [W_empty, S]
      have hTne : T.Nonempty := nonempty_iff_ne_empty.2 hT0
      have forest_le : ∀ T' : Finset V, Peel G ∅ T' → T'.Nonempty → (∑ a ∈ T', (T'.filter (G.Adj a)).card) + 2 ≤ 2 * T'.card :=
        fun T' h hne => sum_deg_le G T' h hne
      have hsumw := sum_insert_deg G T w hw
      have hle1 : (T.filter (G.Adj w)).card ≤ 1 :=
        card_le_one.2 (fun a ha b hb => huniq a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
          (mem_filter.1 ha).2 (mem_filter.1 hb).2)
      have hTle := forest_le T hT hTne
      have hk : (T.filter (G.Adj w)).card = 1 := by omega
      have hTsum : (∑ a ∈ T, (T.filter (G.Adj a)).card) + 2 = 2 * T.card := by omega
      obtain ⟨z, hz⟩ := card_eq_one.1 hk
      have hzm : z ∈ T.filter (G.Adj w) := by rw [hz]; exact mem_singleton_self z
      have hzT := (mem_filter.1 hzm).1
      have hwz := (mem_filter.1 hzm).2
      have huz : ∀ a ∈ T, G.Adj w a → a = z := fun a ha h => by
        have : a ∈ T.filter (G.Adj w) := mem_filter.2 ⟨ha, h⟩
        rw [hz] at this
        exact mem_singleton.1 this
      have mono : ∀ (A B : Finset V) (a : V), A ⊆ B → (A.filter (G.Adj a)).card ≤ (B.filter (G.Adj a)).card :=
        fun A B a h => card_le_card (filter_subset_filter _ h)
      have hTdeg : ∀ a ∈ T, (T.filter (G.Adj a)).card ≤ 2 := fun a ha =>
        (mono T _ a (subset_insert _ _)).trans (hdeg a (mem_insert_of_mem ha))
      have hzdeg : (T.filter (G.Adj z)).card ≤ 1 := by
        have h := hdeg z (mem_insert_of_mem hzT)
        rw [filter_insert, if_pos hwz.symm, card_insert_of_notMem (fun h => hw (mem_filter.1 h).1)] at h
        omega
      have hTlt : T.card < n := by omega
      obtain ⟨hWT, hWTe⟩ := ih _ hTlt T rfl hT hTdeg hTsum
      have hmain : W G (insert w T) x = S x ((insert w T).card + 2) := by
        rw [BicW.leaf G T w z x hw hzT hwz huz, hWT, hWTe z hzT hzdeg, hcard]
        rw [show T.card + 1 + 2 = (T.card + 1) + 2 from rfl, S_rec x (T.card + 1)]
        push_cast; ring
      refine ⟨hmain, fun v hv hv1 => ?_⟩
      by_cases hvw : v = w
      · subst hvw
        rw [erase_insert hw, hWT, hcard]
      have hvT : v ∈ T := (mem_insert.1 hv).resolve_left hvw
      have hvdeg : (T.filter (G.Adj v)).card ≤ 1 := (mono T _ v (subset_insert _ _)).trans hv1
      have hTv : (T.erase v).card + 1 = T.card := card_erase_add_one hvT
      have hPv : Peel G ∅ (T.erase v) := by
        have := BicW.peelSub G hT (T.erase v) (erase_subset _ _)
        rwa [empty_inter] at this
      have hsumv := sum_insert_deg G (T.erase v) v (notMem_erase v T)
      rw [insert_erase hvT] at hsumv
      have hfe : (T.erase v).filter (G.Adj v) = T.filter (G.Adj v) := by
        rw [filter_erase, erase_eq_of_notMem (fun h => G.irrefl (mem_filter.1 h).2)]
      rw [hfe] at hsumv
      by_cases hTv0 : T.erase v = ∅
      · have h2 : T = {v} := by rw [← insert_erase hvT, hTv0, insert_empty_eq]
        have h3 : (insert w T).erase v = insert w ∅ := by
          rw [h2, erase_insert_of_ne (Ne.symm hvw), erase_singleton]
        have h4 : (insert w T).card = 2 := by rw [hcard, h2, card_singleton]
        rw [h3, h4, BicW.isol G ∅ w x (notMem_empty w) (by simp), W_empty]
        simp [S]
      have hvz : v ≠ z := by
        intro e
        subst e
        have h0 : (T.filter (G.Adj v)).card = 0 := by
          rw [filter_insert, if_pos hwz.symm, card_insert_of_notMem (fun h => hw (mem_filter.1 h).1)] at hv1
          omega
        have := forest_le _ hPv (nonempty_iff_ne_empty.2 hTv0)
        omega
      have hzv : z ∈ T.erase v := mem_erase.2 ⟨Ne.symm hvz, hzT⟩
      have hTvne : (T.erase v).Nonempty := ⟨z, hzv⟩
      have hle2 := forest_le _ hPv hTvne
      have hsTv : (∑ a ∈ T.erase v, ((T.erase v).filter (G.Adj a)).card) + 2 = 2 * (T.erase v).card := by omega
      have hdTv : ∀ a ∈ T.erase v, ((T.erase v).filter (G.Adj a)).card ≤ 2 := fun a ha =>
        (mono (T.erase v) T a (erase_subset _ _)).trans (hTdeg a (mem_of_mem_erase ha))
      have hTvlt : (T.erase v).card < n := by omega
      obtain ⟨hA, hB⟩ := ih _ hTvlt (T.erase v) rfl hPv hdTv hsTv
      have hzd : ((T.erase v).filter (G.Adj z)).card ≤ 1 := (mono _ T z (erase_subset _ _)).trans hzdeg
      rw [erase_insert_of_ne (Ne.symm hvw), BicW.leaf G (T.erase v) w z x (fun h => hw (mem_of_mem_erase h)) hzv hwz
        (fun a ha => huz a (mem_of_mem_erase ha)), hA, hB z hzv hzd, hcard, ← hTv]
      rw [show (T.erase v).card + 1 + 1 + 1 = ((T.erase v).card + 1) + 2 from rfl, S_rec]
      simp only [add_comm (1 : ℕ), add_comm (3 : ℕ), S]
      push_cast; ring
theorem cyc_path (C : Finset V) (t : ℕ) (hC : IsCyc G C t) (u : V) (hu : u ∈ C) (x : ℝ) (hx : 0 < x) :
    W G (C.erase u) x = S x (t + 1) := by
  classical
  obtain ⟨ht, hcard, hW, hdel⟩ := hC
  have hnf : ¬ Peel G ∅ C := by
    intro h
    have h3 : (0 : ℝ) < 3 := by norm_num
    have f := (BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI 3 h3 C h).2.1
    rw [hcard, hW 3 h3, Complex.add_re, Complex.ofReal_re, BicLeaf.zc_re] at f
    have hS : ∀ j, (3 : ℝ) ≤ S 3 (j + 3) := by
      intro j
      induction j with
      | zero => norm_num [S]
      | succ j ih =>
        rw [show j + 1 + 3 = (j + 2) + 2 from rfl, S_rec]
        have := S_nn h3 (j + 2)
        have e : S 3 (j + 2 + 1) = S 3 (j + 3) := rfl
        rw [e]; linarith
    have h1 := hS (t - 3)
    rw [show t - 3 + 3 = t by omega] at h1
    have h2 := BicLeaf.f2_nn t
    have h4 : BicLeaf.h0 t ≤ 2 := by unfold BicLeaf.h0; split_ifs <;> norm_num
    linarith
  have hmin : ∀ a ∈ C, 2 ≤ (C.filter (G.Adj a)).card := by
    obtain ⟨K, hKC, hP, hdeg⟩ := BicW.peelCore G C
    have hKne : K.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      exact hnf (h ▸ hP)
    have hKeq : K = C := by
      by_contra hne
      obtain ⟨z, hzC, hzK⟩ : ∃ z ∈ C, z ∉ K := not_subset.1 (fun h => hne (Subset.antisymm hKC h))
      have h1 := BicW.peelSub G (hdel z hzC) K (subset_erase.2 ⟨hKC, hzK⟩)
      rw [empty_inter] at h1
      have h2 := sum_deg_le G K h1 hKne
      have h3 : ∑ a ∈ K, 2 ≤ ∑ a ∈ K, (K.filter (G.Adj a)).card := by
        refine sum_le_sum (fun a ha => ?_)
        obtain ⟨b, hb, c, hc, hbc, hab, hac⟩ := hdeg a ha
        exact one_lt_card.2 ⟨b, mem_filter.2 ⟨hb, hab⟩, c, mem_filter.2 ⟨hc, hac⟩, hbc⟩
      rw [sum_const, smul_eq_mul] at h3
      omega
    intro a ha
    rw [← hKeq] at ha ⊢
    obtain ⟨b, hb, c, hc, hbc, hab, hac⟩ := hdeg a ha
    exact one_lt_card.2 ⟨b, mem_filter.2 ⟨hb, hab⟩, c, mem_filter.2 ⟨hc, hac⟩, hbc⟩
  have hce : ∀ z ∈ C, (C.erase z).card + 1 = t := fun z hz => by rw [card_erase_add_one hz, hcard]
  have hsplit : ∀ z ∈ C, (∑ a ∈ C, (C.filter (G.Adj a)).card)
      = (∑ a ∈ C.erase z, ((C.erase z).filter (G.Adj a)).card) + 2 * (C.filter (G.Adj z)).card := by
    intro z hz
    have h := sum_insert_deg G (C.erase z) z (notMem_erase z C)
    rw [insert_erase hz] at h
    have e : (C.erase z).filter (G.Adj z) = C.filter (G.Adj z) := by
      rw [filter_erase, erase_eq_of_notMem (fun k => G.irrefl (mem_filter.1 k).2)]
    rwa [e] at h
  have hforest : ∀ z ∈ C, (∑ a ∈ C.erase z, ((C.erase z).filter (G.Adj a)).card) + 2 ≤ 2 * (C.erase z).card := by
    intro z hz
    have := hce z hz
    exact sum_deg_le G _ (hdel z hz) (card_pos.1 (by omega))
  set D := ∑ a ∈ C, (C.filter (G.Adj a)).card with hD
  have hlow : 2 * t ≤ D := by
    have h : ∑ a ∈ C, 2 ≤ D := sum_le_sum hmin
    rw [sum_const, smul_eq_mul, hcard] at h
    omega
  have hup : ∀ z ∈ C, D + 4 ≤ 2 * t + 2 * (C.filter (G.Adj z)).card - 0 := by
    intro z hz
    have h1 := hsplit z hz
    have h2 := hforest z hz
    have h3 := hce z hz
    omega
  have hD2 : D ≤ 2 * t := by
    have h : ∑ z ∈ C, (D + 4) ≤ ∑ z ∈ C, (2 * t + 2 * (C.filter (G.Adj z)).card) :=
      sum_le_sum (fun z hz => by have := hup z hz; omega)
    simp only [sum_add_distrib, ← mul_sum, ← hD, sum_const, hcard, smul_eq_mul] at h
    by_contra hc
    have h5 : (t - 2) * (2 * t + 1) ≤ (t - 2) * D := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [Nat.add_sub_cancel] at h5
    nlinarith
  have hall : ∀ z ∈ C, (C.filter (G.Adj z)).card = 2 := by
    intro z hz
    by_contra hne
    have h3 : 2 < (C.filter (G.Adj z)).card := lt_of_le_of_ne (hmin z hz) (Ne.symm hne)
    have h : ∑ a ∈ C, 2 < D := sum_lt_sum hmin ⟨z, hz, h3⟩
    rw [sum_const, smul_eq_mul, hcard] at h
    omega
  have hu2 := hall u hu
  have h1 := hsplit u hu
  have h2 := hce u hu
  have h3 := (path_val G x _ (C.erase u) rfl (hdel u hu)
    (fun a ha => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hall a (mem_of_mem_erase ha)).le)
    (by omega)).1
  rw [h3, show (C.erase u).card + 2 = t + 1 by omega]
noncomputable def Q (K : Finset V) (x : ℝ) (u v : V) : ℂ :=
  if h : u ∈ K ∧ v ∈ K then
    Matrix.det (Matrix.updateRow (Matrix.of fun a b : K => BicW.M G x a.1 b.1) ⟨u, h.1⟩ (Pi.single ⟨v, h.2⟩ 1))
  else 0
end
end Tri.TriCut

end

section

namespace Tri.TriLoss
open Bic Finset
open Bic.BicLeaf
def Rc (x : ℝ) (f : ℕ → ℝ) : Prop := ∀ n, f (n + 2) = x * f (n + 1) + f n
theorem rS {x : ℝ} {g : ℕ → ℕ} (c : ℕ) (h : ∀ n, g n = c + n) : Rc x (fun n => S x (g n)) := by
  intro n
  simp only [h]
  exact S_rec x (c + n)
theorem Rc.add {x : ℝ} {f g : ℕ → ℝ} (hf : Rc x f) (hg : Rc x g) : Rc x (fun n => f n + g n) := by
  intro n; simp only [hf n, hg n]; ring
theorem Rc.sub {x : ℝ} {f g : ℕ → ℝ} (hf : Rc x f) (hg : Rc x g) : Rc x (fun n => f n - g n) := by
  intro n; simp only [hf n, hg n]; ring
theorem Rc.cm {x : ℝ} {f : ℕ → ℝ} (hf : Rc x f) (a : ℝ) : Rc x (fun n => a * f n) := by
  intro n; simp only [hf n]; ring
theorem Rc.mc {x : ℝ} {f : ℕ → ℝ} (hf : Rc x f) (a : ℝ) : Rc x (fun n => f n * a) := by
  intro n; simp only [hf n]; ring
theorem rc_nn {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} (h : Rc x f) (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) (n : ℕ) : 0 ≤ f n :=
  fib_nn hx (m := 0) (fun j _ => (h j).ge) h0 h1 n (Nat.zero_le _)
theorem rc3 {x : ℝ} (hx : 0 < x) (F : ℕ → ℕ → ℕ → ℝ) (h1 : ∀ b c, Rc x (fun a => F a b c))
    (h2 : ∀ a c, Rc x (fun b => F a b c)) (h3 : ∀ a b, Rc x (fun c => F a b c))
    (base : ∀ a b c, a < 2 → b < 2 → c < 2 → 0 ≤ F a b c) : ∀ a b c, 0 ≤ F a b c := by
  have s3 : ∀ a b, a < 2 → b < 2 → ∀ c, 0 ≤ F a b c := fun a b ha hb c =>
    rc_nn hx (h3 a b) (base a b 0 ha hb (by omega)) (base a b 1 ha hb (by omega)) c
  have s2 : ∀ a, a < 2 → ∀ b c, 0 ≤ F a b c := fun a ha b c =>
    rc_nn hx (h2 a c) (s3 a 0 ha (by omega) c) (s3 a 1 ha (by omega) c) b
  exact fun a b c => rc_nn hx (h1 b c) (s2 0 (by omega) b c) (s2 1 (by omega) b c) a
def z6 (x : ℝ) : ℝ := S x 6 + 2
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
def Sep (X Y : Finset V) (v : V) : Prop := ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b → a = v ∨ b = v
theorem reroot {Y : Finset V} (h : Peel G ∅ Y) : ∀ u ∈ Y, Peel G {u} Y := by
  induction h with
  | base => simp
  | @add T w hT hw huniq ih =>
    intro u hu
    by_cases huw : u = w
    swap
    · exact Peel.add w (ih u ((mem_insert.1 hu).resolve_left huw)) hw huniq
    subst huw
    by_cases hz : ∃ z ∈ T, G.Adj u z
    swap
    · exact BicLeaf.peel_append hT (disjoint_singleton_left.2 hw) (fun a ha b hb hab =>
        hz ⟨b, hb, (mem_singleton.1 ha) ▸ hab⟩)
    obtain ⟨z, hzT, huz⟩ := hz
    have key : ∀ U, Peel G {z} U → u ∉ U → (∀ a ∈ U, G.Adj u a → a = z) → Peel G {u} (insert u U) := by
      intro U hU
      induction hU with
      | base =>
        intro huU _
        rw [show insert u ({z} : Finset V) = insert z {u} from pair_comm _ _]
        refine Peel.add z Peel.base (by simpa using huz.ne') (fun a ha b hb _ _ => ?_)
        rw [mem_singleton.1 ha, mem_singleton.1 hb]
      | @add U' y hU' hy hyu ih' =>
        intro huU hadj
        have huU' : u ∉ U' := fun k => huU (mem_insert_of_mem k)
        have hyu' : y ≠ u := fun k => huU (k ▸ mem_insert_self _ _)
        have hzU' : z ∈ U' := BicLeaf.peel_sub hU' (mem_singleton_self z)
        rw [insert_comm]
        refine Peel.add y (ih' huU' (fun a ha => hadj a (mem_insert_of_mem ha)))
          (by simp [hyu', hy]) (fun a ha b hb hya hyb => ?_)
        have m : ∀ c ∈ insert u U', G.Adj y c → c ∈ U' := by
          intro c hc hyc
          rcases mem_insert.1 hc with rfl | hc
          · exact absurd (hadj y (mem_insert_self _ _) hyc.symm) (fun k => hy (k ▸ hzU'))
          · exact hc
        exact hyu a (m a ha hya) b (m b hb hyb) hya hyb
    exact key T (ih z hzT) hw (fun a ha haa => huniq a ha z hzT haa huz)
theorem grow {X0 X Y : Finset V} {v w : V} (hX : Peel G X0 X) (hw : w ∉ X ∪ Y)
    (hn : ∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, G.Adj w a → G.Adj w b → a = b) (hvX : v ∈ X) (hI : X ∩ Y = {v})
    (hS : Sep G X Y v) (hno : ∀ b ∈ Y, b ≠ v → ¬ G.Adj w b) :
    Peel G X0 (insert w X) ∧ insert w (X ∪ Y) = insert w X ∪ Y ∧ insert w X ∩ Y = {v} ∧ Sep G (insert w X) Y v := by
  have hwX : w ∉ X := fun k => hw (mem_union_left _ k)
  have hwY : w ∉ Y := fun k => hw (mem_union_right _ k)
  refine ⟨Peel.add w hX hwX (fun a ha b hb => hn a (mem_union_left _ ha) b (mem_union_left _ hb)),
    (insert_union w X Y).symm, by rw [insert_inter_of_notMem hwY, hI], fun a ha b hb hab => ?_⟩
  rcases mem_insert.1 ha with rfl | ha
  · by_cases hbv : b = v
    · exact Or.inr hbv
    · exact absurd hab (hno b hb hbv)
  · exact hS a ha b hb hab
theorem sep_symm {X Y : Finset V} {v : V} (h : Sep G X Y v) : Sep G Y X v :=
  fun a ha b hb hab => (h b hb a ha hab.symm).symm
theorem spl {X0 Y0 T : Finset V} {v : V} (hI : X0 ∩ Y0 = {v}) (hS : Sep G X0 Y0 v) (h : Peel G (X0 ∪ Y0) T) :
    ∃ X Y, T = X ∪ Y ∧ X ∩ Y = {v} ∧ Sep G X Y v ∧ Peel G X0 X ∧ Peel G Y0 Y := by
  induction h with
  | base => exact ⟨X0, Y0, rfl, hI, hS, Peel.base, Peel.base⟩
  | @add T w _ hw hn ih =>
    obtain ⟨X, Y, rfl, hI', hS', hX, hY⟩ := ih
    have hv : v ∈ X ∩ Y := by rw [hI']; exact mem_singleton_self v
    have hvX := (mem_inter.1 hv).1
    have hvY := (mem_inter.1 hv).2
    by_cases hz : ∃ z ∈ X, z ≠ v ∧ G.Adj w z
    swap
    · have hw' : w ∉ Y ∪ X := by rwa [union_comm]
      have hn' : ∀ a ∈ Y ∪ X, ∀ b ∈ Y ∪ X, G.Adj w a → G.Adj w b → a = b := by rwa [union_comm Y X]
      obtain ⟨p, e, i, s⟩ := grow G (v := v) hY hw' hn' hvY (by rwa [inter_comm]) (sep_symm G hS')
        (fun b hb hbv hab => hz ⟨b, hb, hbv, hab⟩)
      exact ⟨X, insert w Y, by rw [union_comm X Y, e, union_comm], by rwa [inter_comm], sep_symm G s, hX, p⟩
    · obtain ⟨z, hzX, hzv, hwz⟩ := hz
      obtain ⟨p, e, i, s⟩ := grow G (v := v) hX hw hn hvX hI' hS' (fun b hb hbv hab => by
        have : z = b := hn z (mem_union_left _ hzX) b (mem_union_right _ hb) hwz hab
        have h : z ∈ X ∩ Y := mem_inter.2 ⟨hzX, this ▸ hb⟩
        rw [hI'] at h
        exact hzv (mem_singleton.1 h))
      exact ⟨insert w X, Y, e, i, s, p, hY⟩
theorem peel_single (v : V) : Peel G ∅ {v} :=
  Peel.add (G := G) (K := ∅) (T := ∅) v Peel.base (notMem_empty v) (by simp)
theorem rsplit {K0 R : Finset V} (hne : K0.Nonempty) (h : Peel G K0 R) : ∀ u ∈ R, ∃ v ∈ K0, ∃ X Y,
    R = X ∪ Y ∧ X ∩ Y = {v} ∧ Sep G X Y v ∧ Peel G K0 X ∧ Peel G {v} Y ∧ u ∈ Y := by
  induction h with
  | base =>
    intro u hu
    refine ⟨u, hu, K0, {u}, (union_eq_left.2 (singleton_subset_iff.2 hu)).symm,
      inter_singleton_of_mem hu, fun a _ b hb _ => Or.inr (mem_singleton.1 hb), Peel.base, Peel.base,
      mem_singleton_self u⟩
  | @add T w hT hw hn ih =>
    intro u hu
    have hK := BicLeaf.peel_sub hT
    have toY : ∀ v ∈ K0, ∀ X Y : Finset V, T = X ∪ Y → X ∩ Y = {v} → Sep G X Y v → Peel G K0 X → Peel G {v} Y →
        (∀ b ∈ X, b ≠ v → ¬ G.Adj w b) → (u ∈ Y ∨ u = w) → ∃ v ∈ K0, ∃ X Y,
        insert w T = X ∪ Y ∧ X ∩ Y = {v} ∧ Sep G X Y v ∧ Peel G K0 X ∧ Peel G {v} Y ∧ u ∈ Y := by
      intro v hv X Y e i s hX hY hno huY
      have h1 : v ∈ X ∩ Y := by rw [i]; exact mem_singleton_self v
      subst e
      obtain ⟨p, e', i', s'⟩ := grow G (v := v) hY (show w ∉ Y ∪ X by rwa [union_comm])
        (show ∀ a ∈ Y ∪ X, ∀ b ∈ Y ∪ X, G.Adj w a → G.Adj w b → a = b by rwa [union_comm Y X])
        (mem_inter.1 h1).2 (by rwa [inter_comm]) (sep_symm G s) hno
      refine ⟨v, hv, X, insert w Y, by rw [union_comm X Y, e', union_comm], by rwa [inter_comm], sep_symm G s', hX, p, ?_⟩
      rcases huY with h | h
      · exact mem_insert_of_mem h
      · rw [h]; exact mem_insert_self _ _
    by_cases huw : u = w
    · by_cases hz : ∃ z ∈ T, G.Adj w z
      · obtain ⟨z, hzT, hwz⟩ := hz
        obtain ⟨v, hv, X, Y, e, i, s, hX, hY, hzY⟩ := ih z hzT
        refine toY v hv X Y e i s hX hY (fun b hb hbv hab => ?_) (Or.inr huw)
        have : z = b := hn z hzT b (e ▸ mem_union_left _ hb) hwz hab
        have h : z ∈ X ∩ Y := mem_inter.2 ⟨this ▸ hb, hzY⟩
        rw [i, mem_singleton] at h
        exact hbv (this ▸ h)
      · obtain ⟨v, hv⟩ := hne
        have hvT := hK hv
        refine toY v hv T {v} (union_eq_left.2 (singleton_subset_iff.2 hvT)).symm (inter_singleton_of_mem hvT)
          (fun a _ b hb _ => Or.inr (mem_singleton.1 hb)) hT Peel.base (fun b hb _ hab => hz ⟨b, hb, hab⟩) (Or.inr huw)
    · obtain ⟨v, hv, X, Y, e, i, s, hX, hY, huY⟩ := ih u ((mem_insert.1 hu).resolve_left huw)
      have h1 : v ∈ X ∩ Y := by rw [i]; exact mem_singleton_self v
      by_cases hz : ∃ z ∈ Y, z ≠ v ∧ G.Adj w z
      · obtain ⟨z, hzY, hzv, hwz⟩ := hz
        refine toY v hv X Y e i s hX hY (fun b hb _ hab => ?_) (Or.inl huY)
        have : z = b := hn z (e ▸ mem_union_right _ hzY) b (e ▸ mem_union_left _ hb) hwz hab
        have h : z ∈ X ∩ Y := mem_inter.2 ⟨this ▸ hb, hzY⟩
        rw [i, mem_singleton] at h
        exact hzv h
      · subst e
        obtain ⟨p, e', i', s'⟩ := grow G (v := v) hX hw hn (mem_inter.1 h1).1 i s
          (fun b hb hbv hab => hz ⟨b, hb, hbv, hab⟩)
        exact ⟨v, hv, insert w X, Y, e', i', s', p, hY, huY⟩
theorem split {C R K0 T : Finset V} {u : V} {t : ℕ} (hE : EndCyc G C R K0 u t) (hne : K0.Nonempty)
    (hP : Peel G (C ∪ R) T) : ∃ v ∈ K0, ∃ X Z, T = X ∪ Z ∧ X ∩ Z = {v} ∧ Sep G X Z v ∧ Peel G K0 X ∧ Peel G C Z := by
  obtain ⟨-, hCR, he, hR⟩ := hE
  have huCR : u ∈ C ∩ R := by rw [hCR]; exact mem_singleton_self u
  have huC := (mem_inter.1 huCR).1
  obtain ⟨v, hv, X, Y, e, i, s, hX, hY, huY⟩ := rsplit G hne hR u (mem_inter.1 huCR).2
  have hXR : X ⊆ R := e ▸ subset_union_left
  have hYR : Y ⊆ R := e ▸ subset_union_right
  have hvXY : v ∈ X ∩ Y := by rw [i]; exact mem_singleton_self v
  have hvX := (mem_inter.1 hvXY).1
  have hCR' : ∀ a ∈ C, a ∈ R → a = u := fun a h1 h2 => by
    have : a ∈ C ∩ R := mem_inter.2 ⟨h1, h2⟩
    rwa [hCR, mem_singleton] at this
  have hZ : Peel G C (C ∪ Y) := by
    have key : ∀ U, Peel G {u} U → U ⊆ Y → Peel G C (C ∪ U) := by
      intro U hU
      induction hU with
      | base =>
        intro _
        rw [union_eq_left.2 (singleton_subset_iff.2 huC)]
        exact Peel.base
      | @add U' w hU' hw huniq ih =>
        intro hsub
        have huU' : u ∈ U' := BicLeaf.peel_sub hU' (mem_singleton_self u)
        have hwY : w ∈ Y := hsub (mem_insert_self _ _)
        have hwu : w ≠ u := fun k => hw (k ▸ huU')
        have hwC : w ∉ C := fun k => hwu (hCR' w k (hYR hwY))
        rw [union_insert]
        refine Peel.add w (ih ((subset_insert _ _).trans hsub)) (by simp [hwC, hw]) (fun a ha b hb haw hbw => ?_)
        have m : ∀ c ∈ C ∪ U', G.Adj w c → c ∈ U' := by
          intro c hc hcw
          rcases mem_union.1 hc with hc | hc
          · rcases he c hc w (hYR hwY) hcw.symm with h | h
            · exact h ▸ huU'
            · exact absurd h hwu
          · exact hc
        exact huniq a (m a ha haw) b (m b hb hbw) haw hbw
    exact key Y (reroot G (BicW.peelTrans G (peel_single G v) hY) u huY) subset_rfl
  have eU : C ∪ R = X ∪ (C ∪ Y) := by rw [e, union_left_comm]
  have iU : X ∩ (C ∪ Y) = {v} := by
    refine Subset.antisymm (fun a ha => ?_) (singleton_subset_iff.2 (mem_inter.2 ⟨hvX, mem_union_right _ (mem_inter.1 hvXY).2⟩))
    obtain ⟨h1, h2⟩ := mem_inter.1 ha
    rcases mem_union.1 h2 with h2 | h2
    · have hau := hCR' a h2 (hXR h1)
      have : a ∈ X ∩ Y := mem_inter.2 ⟨h1, hau ▸ huY⟩
      rwa [i] at this
    · have : a ∈ X ∩ Y := mem_inter.2 ⟨h1, h2⟩
      rwa [i] at this
  have sU : Sep G X (C ∪ Y) v := by
    intro a ha b hb hab
    rcases mem_union.1 hb with hb | hb
    swap
    · exact s a ha b hb hab
    rcases he b hb a (hXR ha) hab.symm with h | h
    · rcases s a ha u huY (h ▸ hab) with k | k
      · exact Or.inl k
      · exact Or.inr (h.trans k)
    · have : a ∈ X ∩ Y := mem_inter.2 ⟨ha, h ▸ huY⟩
      rw [i, mem_singleton] at this
      exact Or.inl this
  obtain ⟨X', Z, e1, i1, s1, p1, p2⟩ := spl G iU sU (eU ▸ hP)
  exact ⟨v, hv, X', Z, e1, i1, s1, BicW.peelTrans G hX p1, BicW.peelTrans G hZ p2⟩
def Pos (f : ℂ →ₗ[ℝ] ℝ) (x : ℝ) (U : Finset V) : Prop :=
  0 ≤ f (W G U x) ∧ ∀ v ∈ U, x * f (W G (U.erase v) x) ≤ f (W G U x)
theorem pos_peel (f : ℂ →ₗ[ℝ] ℝ) {x : ℝ} (hx : 0 < x) {K : Finset V} (hK : Pos G f x K)
    (hdel : ∀ z ∈ K, ∀ U, Peel G (K.erase z) U → Pos G f x U) : ∀ T, Peel G K T → Pos G f x T := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro h
    cases h with
    | base => exact hK
    | @add T' w h' hw huniq =>
      have hT' : T' ⊂ insert w T' := ssubset_insert hw
      have hKT := BicLeaf.peel_sub h'
      have A := ih _ hT' h'
      by_cases hz : ∃ z ∈ T', G.Adj w z
      swap
      · have e : W G (insert w T') x = x * W G T' x := BicW.isol G T' w x hw (fun a ha h => hz ⟨a, ha, h⟩)
        have v0 : f (W G (insert w T') x) = x * f (W G T' x) := by
          rw [e, ← Complex.real_smul, map_smul, smul_eq_mul]
        refine ⟨v0 ▸ mul_nonneg hx.le A.1, fun v hv => ?_⟩
        rcases eq_or_ne v w with rfl | hvw
        · rw [erase_insert hw, v0]
        have hvT : v ∈ T' := (mem_insert.1 hv).resolve_left hvw
        rw [erase_insert_of_ne (Ne.symm hvw), BicW.isol G (T'.erase v) w x (fun k => hw (mem_of_mem_erase k))
          (fun a ha h => hz ⟨a, mem_of_mem_erase ha, h⟩), v0, ← Complex.real_smul, map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (A.2 v hvT) hx.le
      obtain ⟨z, hz, hadj⟩ := hz
      have huq : ∀ a ∈ T', G.Adj w a → a = z := fun a ha haw => huniq a ha z hz haw hadj
      have hU : T'.erase z ⊂ insert w T' := (erase_subset _ _).trans_ssubset hT'
      have B : Pos G f x (T'.erase z) := by
        have hP := BicW.peelSub G h' (T'.erase z) (erase_subset _ _)
        rw [BicLeaf.inter_erase hKT] at hP
        by_cases hzK : z ∈ K
        · exact hdel z hzK _ hP
        · rw [erase_eq_of_notMem hzK] at hP
          exact ih _ hU hP
      have v0 : f (W G (insert w T') x) = x * f (W G T' x) + f (W G (T'.erase z) x) := by
        rw [BicW.leaf G T' w z x hw hz hadj huq, BicLeaf.lin]
      have n1 := mul_nonneg hx.le A.1
      refine ⟨by rw [v0]; linarith [B.1], fun v hv => ?_⟩
      rw [v0]
      rcases eq_or_ne v w with rfl | hvw
      · rw [erase_insert hw]; linarith [B.1]
      have hvT : v ∈ T' := (mem_insert.1 hv).resolve_left hvw
      have hwv : w ∉ T'.erase v := fun k => hw (mem_of_mem_erase k)
      rw [erase_insert_of_ne (Ne.symm hvw)]
      rcases eq_or_ne v z with rfl | hvz
      · rw [BicW.isol G (T'.erase v) w x hwv (fun a ha h => ne_of_mem_erase ha (huq a (mem_of_mem_erase ha) h)),
          ← Complex.real_smul, map_smul, smul_eq_mul]
        have a := mul_le_mul_of_nonneg_left (A.2 v hvT) hx.le
        linarith [B.1]
      rw [BicW.leaf G (T'.erase v) w z x hwv (mem_erase.2 ⟨Ne.symm hvz, hz⟩) hadj
        (fun a ha => huq a (mem_of_mem_erase ha)), BicLeaf.lin, erase_right_comm]
      have a := mul_le_mul_of_nonneg_left (A.2 v hvT) hx.le
      linarith [B.2 v (mem_erase.2 ⟨hvz, hvT⟩)]
theorem pos_forest (f : ℂ →ₗ[ℝ] ℝ) (hf : 0 ≤ f 1) {x : ℝ} (hx : 0 < x) (U : Finset V) (h : Peel G ∅ U) :
    Pos G f x U :=
  pos_peel G f hx (K := ∅) ⟨by rwa [TriCut.W_empty], by simp⟩ (by simp) U h
def hc (x : ℝ) (t q : ℕ) : ℝ := S x (q + 2) + zp x t * S x (q + 2 - t)
theorem zside {x : ℝ} (hx : 0 < x) {C Z : Finset V} {t : ℕ} {v : V} (hC : IsCyc G C t) (hZ : Peel G C Z) (hv : v ∈ Z) :
    t ≤ Z.card ∧ (Z.erase v).card + 1 = Z.card ∧
    0 ≤ (W G Z x).re ∧ (W G Z x).re ≤ hc x t Z.card ∧ |(W G Z x).im| ≤ g2 t * S x (Z.card + 2 - t) ∧
    0 ≤ (W G (Z.erase v) x).re ∧ (W G (Z.erase v) x).re ≤ hc x t (Z.card - 1) ∧
    |(W G (Z.erase v) x).im| ≤ g2 t * S x (Z.card + 1 - t) := by
  have htZ : t ≤ Z.card := hC.2.1 ▸ card_le_card (BicLeaf.peel_sub hZ)
  have hq : (Z.erase v).card + 1 = Z.card := card_erase_add_one hv
  have F := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx C t hC Z hZ
  have P := BicW.peelSub G hZ (Z.erase v) (erase_subset _ _)
  rw [BicLeaf.inter_erase (BicLeaf.peel_sub hZ)] at P
  have e1 : Z.card - 1 = (Z.erase v).card := by omega
  have e2 : Z.card + 1 - t = (Z.erase v).card + 2 - t := by omega
  have G' : 0 ≤ (W G (Z.erase v) x).re ∧ (W G (Z.erase v) x).re ≤ hc x t (Z.erase v).card ∧
      |(W G (Z.erase v) x).im| ≤ g2 t * S x ((Z.erase v).card + 2 - t) := by
    by_cases hvC : v ∈ C
    · have Fo := BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx _
        (BicW.peelTrans G (hC.2.2.2 v hvC) P)
      refine ⟨Fo.1, Fo.2.1.trans ?_, by rw [Fo.2.2, abs_zero]; exact mul_nonneg (g2_nn t) (S_nn hx _)⟩
      have := mul_nonneg (zp_nn hx t) (S_nn hx ((Z.erase v).card + 2 - t))
      unfold hc
      linarith
    · rw [erase_eq_of_notMem hvC] at P
      exact BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx C t hC _ P
  exact ⟨htZ, hq, F.1, F.2.1, F.2.2, G'.1, e1 ▸ G'.2.1, e2 ▸ G'.2.2⟩
theorem dsplit {C D T : Finset V} (hd : Disjoint C D) (hn : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) (h : Peel G (C ∪ D) T) :
    ∃ X Y, T = X ∪ Y ∧ Disjoint X Y ∧ (∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b) ∧ Peel G C X ∧ Peel G D Y := by
  induction h with
  | base => exact ⟨C, D, rfl, hd, hn, Peel.base, Peel.base⟩
  | @add T w _ hw huniq ih =>
    obtain ⟨X, Y, rfl, hd', hn', hX, hY⟩ := ih
    have hwX : w ∉ X := fun k => hw (mem_union_left _ k)
    have hwY : w ∉ Y := fun k => hw (mem_union_right _ k)
    by_cases hz : ∃ z ∈ X, G.Adj w z
    · obtain ⟨z, hz, hwz⟩ := hz
      refine ⟨insert w X, Y, (insert_union w X Y).symm, disjoint_insert_left.2 ⟨hwY, hd'⟩, fun a ha b hb hab => ?_,
        Peel.add w hX hwX (fun a ha b hb => huniq a (mem_union_left _ ha) b (mem_union_left _ hb)), hY⟩
      rcases mem_insert.1 ha with rfl | ha
      · have : z = b := huniq z (mem_union_left _ hz) b (mem_union_right _ hb) hwz hab
        exact disjoint_left.1 hd' hz (this ▸ hb)
      · exact hn' a ha b hb hab
    · refine ⟨X, insert w Y, (union_insert w X Y).symm, disjoint_insert_right.2 ⟨hwX, hd'⟩, fun a ha b hb hab => ?_,
        hX, Peel.add w hY hwY (fun a ha b hb => huniq a (mem_union_right _ ha) b (mem_union_right _ hb))⟩
      rcases mem_insert.1 hb with rfl | hb
      · exact hz ⟨a, ha, hab.symm⟩
      · exact hn' a ha b hb hab
def gc (x : ℝ) (t q : ℕ) : ℝ := S x (q + 1) + zp x t * S x (q + 1 - t)
theorem twA_split (x : ℝ) {s p1 p2 : ℕ} (h1 : 6 ≤ p1) (h2 : s ≤ p2) :
    twA 6 s (p1 + p2) x = hc x 6 p1 * hc x s p2 + gc x 6 p1 * gc x s p2 := by
  have e : ∀ I J : ℕ, I ≤ p1 → J ≤ p2 → S x (p1 + p2 + 2 - I - J)
      = S x (p1 + 2 - I) * S x (p2 + 2 - J) + S x (p1 + 1 - I) * S x (p2 + 1 - J) := by
    intro I J hI hJ
    rw [show p1 + p2 + 2 - I - J = (p1 - I) + (p2 - J) + 2 by omega, S_add,
      show p1 - I + 2 = p1 + 2 - I by omega, show p2 - J + 2 = p2 + 2 - J by omega,
      show p1 - I + 1 = p1 + 1 - I by omega, show p2 - J + 1 = p2 + 1 - J by omega]
  have a := e 0 0 (by omega) (by omega)
  have b := e 6 0 h1 (by omega)
  have c := e 0 s (by omega) h2
  have d := e 6 s h1 h2
  simp only [Nat.sub_zero] at a b c
  have g6 : g2 6 = 0 := by simp [g2]
  unfold twA hc gc
  rw [a, b, c, d, g6]
  ring
theorem xdel {x : ℝ} (hx : 0 < x) {K0 X : Finset V} {s : ℕ} {v : V} (hK : IsTwo G K0 6 s) (hX : Peel G K0 X)
    (hv : v ∈ K0) {τ D : ℝ} (hD0 : 0 ≤ D)
    (hC : ∀ l k, (l = 6 ∧ k = s) ∨ (l = s ∧ k = 6) → 6 + s ≤ X.card + 1 →
      τ ≤ zp x k * (S x (X.card + 1 - k) + zp x l * S x (X.card + 1 - (6 + s))) * D)
    (hD : ∀ p1 p2, 6 ≤ p1 → s ≤ p2 → p1 + p2 + 1 = X.card → τ ≤ gc x 6 p1 * gc x s p2 * D) :
    ∃ γ δ : ℝ, |(W G (X.erase v) x).re| ≤ γ ∧ |(W G (X.erase v) x).im| ≤ δ ∧
      x * γ ≤ twA 6 s X.card x ∧ x * δ ≤ twB 6 s X.card x ∧ γ ≤ twA 6 s (X.card - 1) x ∧
      δ ≤ twB 6 s (X.card - 1) x ∧ τ ≤ (twA 6 s (X.card - 1) x - γ) * D := by
  have h6s := hK.2.1
  have hcard : 6 + s ≤ X.card + 1 := hK.2.2.1.trans (Nat.add_le_add_right (card_le_card (BicLeaf.peel_sub hX)) 1)
  have hvX : v ∈ X := BicLeaf.peel_sub hX hv
  have hp : (X.erase v).card + 1 = X.card := card_erase_add_one hvX
  have P := BicW.peelSub G hX (X.erase v) (erase_subset _ _)
  rw [BicLeaf.inter_erase (BicLeaf.peel_sub hX)] at P
  set p := X.card with hpd
  have g6 : g2 6 = 0 := by simp [g2]
  have xS1 : ∀ k : ℕ, k ≤ p → x * S x (p + 1 - k) ≤ S x (p + 2 - k) := by
    intro k hk
    rw [show p + 2 - k = (p + 1 - k) + 1 by omega]
    exact BicLeaf.xS hx (by omega)
  have em : p - 1 + 2 = p + 1 := by omega
  have one : ∀ l k, (l = 6 ∧ k = s) ∨ (l = s ∧ k = 6) → ∀ γ δ : ℝ, |(W G (X.erase v) x).re| ≤ γ →
      |(W G (X.erase v) x).im| ≤ δ → γ ≤ S x (p + 1) + zp x l * S x (p + 1 - l) → δ ≤ g2 l * S x (p + 1 - l) →
      ∃ γ δ : ℝ, |(W G (X.erase v) x).re| ≤ γ ∧ |(W G (X.erase v) x).im| ≤ δ ∧
      x * γ ≤ twA 6 s p x ∧ x * δ ≤ twB 6 s p x ∧ γ ≤ twA 6 s (p - 1) x ∧
      δ ≤ twB 6 s (p - 1) x ∧ τ ≤ (twA 6 s (p - 1) x - γ) * D := by
    intro l k hlk γ δ a b c d
    have hl : l = 6 ∨ l = s := by omega
    have hlp : l ≤ p := by omega
    have eA : twA 6 s (p - 1) x = S x (p + 1) + zp x l * S x (p + 1 - l)
        + zp x k * (S x (p + 1 - k) + zp x l * S x (p + 1 - (6 + s))) := by
      unfold twA
      rw [em, g6, Nat.sub_sub]
      rcases hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
    have t := hC l k hlk hcard
    have D0 : 0 ≤ zp x k * (S x (p + 1 - k) + zp x l * S x (p + 1 - (6 + s))) :=
      mul_nonneg (zp_nn hx k) (add_nonneg (S_nn hx _) (mul_nonneg (zp_nn hx l) (S_nn hx _)))
    have cyc := BicLeaf.twA_cyc hx (r := 6) (s := s) (n := p - 1) (l := l) (by omega) h6s (by omega) hl
    have cycB := BicLeaf.twB_cyc hx (r := 6) (s := s) (n := p - 1) (l := l) hl
    rw [em] at cyc cycB
    have cyc' := BicLeaf.twA_cyc hx (r := 6) (s := s) (n := p) (l := l) (by omega) h6s (by omega) hl
    have cycB' := BicLeaf.twB_cyc hx (r := 6) (s := s) (n := p) (l := l) hl
    have q1 := xS1 0 (by omega)
    have q2 := mul_le_mul_of_nonneg_left (xS1 l hlp) (zp_nn hx l)
    have q3 := mul_le_mul_of_nonneg_left (xS1 l hlp) (g2_nn l)
    simp only [Nat.sub_zero] at q1
    refine ⟨γ, δ, a, b, ?_, ?_, c.trans cyc.le, d.trans cycB, ?_⟩
    · have := mul_le_mul_of_nonneg_left c hx.le
      linarith
    · have := mul_le_mul_of_nonneg_left d hx.le
      linarith
    · have hle : zp x k * (S x (p + 1 - k) + zp x l * S x (p + 1 - (6 + s))) ≤ twA 6 s (p - 1) x - γ := by
        linarith
      exact t.trans (mul_le_mul_of_nonneg_right hle hD0)
  rcases hK.2.2.2.2 v hv with h | ⟨E, hE, h⟩ | ⟨E, hE, h⟩ | ⟨E, F, hE, hF, hd, hn, h⟩
  · have Fo := BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx _ (BicW.peelTrans G h P)
    rw [show (X.erase v).card + 2 = p + 1 by omega] at Fo
    refine one 6 s (Or.inl ⟨rfl, rfl⟩) (S x (p + 1)) 0 (by rw [abs_of_nonneg Fo.1]; exact Fo.2.1)
      (by rw [Fo.2.2, abs_zero]) ?_ (mul_nonneg (g2_nn 6) (S_nn hx _))
    have := mul_nonneg (zp_nn hx 6) (S_nn hx (p + 1 - 6))
    linarith
  · have Cy := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E 6 hE _ (BicW.peelTrans G h P)
    rw [show (X.erase v).card + 2 = p + 1 by omega] at Cy
    exact one 6 s (Or.inl ⟨rfl, rfl⟩) _ _ (by rw [abs_of_nonneg Cy.1]; exact Cy.2.1) Cy.2.2 le_rfl le_rfl
  · have Cy := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E s hE _ (BicW.peelTrans G h P)
    rw [show (X.erase v).card + 2 = p + 1 by omega] at Cy
    exact one s 6 (Or.inr ⟨rfl, rfl⟩) _ _ (by rw [abs_of_nonneg Cy.1]; exact Cy.2.1) Cy.2.2 le_rfl le_rfl
  · have U := BicW.peelTrans G h P
    obtain ⟨X1, X2, e, hd', hn', h1, h2⟩ := dsplit G hd hn U
    have c1 : 6 ≤ X1.card := hE.2.1 ▸ card_le_card (BicLeaf.peel_sub h1)
    have c2 : s ≤ X2.card := hF.2.1 ▸ card_le_card (BicLeaf.peel_sub h2)
    have c : X1.card + X2.card + 1 = p := by
      have := card_union_of_disjoint hd'
      rw [← e] at this
      omega
    have A := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E 6 hE X1 h1
    have B := BicLeaf.cycle_abs BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx F s hF X2 h2
    have im1 : (W G X1 x).im = 0 := by
      have := A.2.2
      rw [g6, zero_mul] at this
      exact abs_nonpos_iff.1 this
    have dbl := BicLeaf.dbl_bounds BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI x hx hE hF hd hn _ U
    rw [show (X.erase v).card = p - 1 by omega] at dbl
    have split := twA_split x c1 c2
    rw [show X1.card + X2.card = p - 1 by omega] at split
    have gn : ∀ t q, 0 ≤ gc x t q := fun t q => add_nonneg (S_nn hx _) (mul_nonneg (zp_nn hx t) (S_nn hx _))
    have hn0 : ∀ t q, 0 ≤ hc x t q := fun t q => add_nonneg (S_nn hx _) (mul_nonneg (zp_nn hx t) (S_nn hx _))
    have gg := mul_nonneg (gn 6 X1.card) (gn s X2.card)
    have monoA := (BicLeaf.good_twA hx (r := 6) (s := s) (c := 6 + s) (by omega) (by omega) (by omega)).2 (p - 1) (by omega)
    have monoB := (BicLeaf.good_twB hx (r := 6) (s := s) (c := 6 + s) (by omega) (by omega) (by omega)).2 (p - 1) (by omega)
    simp only [show p - 1 + 1 = p by omega] at monoA monoB
    have γle : hc x 6 X1.card * hc x s X2.card ≤ twA 6 s (p - 1) x := by linarith
    refine ⟨hc x 6 X1.card * hc x s X2.card, twB 6 s (p - 1) x, ?_, dbl.2, ?_, monoB, γle, le_rfl, ?_⟩
    · have eW : W G (X.erase v) x = W G X1 x * W G X2 x := by
        rw [e]; exact BicW.wDisj V G X1 X2 x hd' hn'
      rw [eW, Complex.mul_re, im1, zero_mul, sub_zero, abs_mul, abs_of_nonneg A.1]
      exact mul_le_mul A.2.1 B (abs_nonneg _) (hn0 6 _)
    · exact (mul_le_mul_of_nonneg_left γle hx.le).trans monoA
    · rw [show twA 6 s (p - 1) x - hc x 6 X1.card * hc x s X2.card = gc x 6 X1.card * gc x s X2.card by linarith]
      exact hD _ _ c1 c2 c
theorem comb {x c0 c1 P P' γ0 γ1 β0 β1 : ℝ} (h0 : |c0| ≤ γ0) (h1 : |c1| ≤ γ1) (hm : x * γ1 ≤ γ0)
    (hP' : 0 ≤ P') (hPP : x * P' ≤ P) (hP : P ≤ β0) (hb : P' ≤ β1) :
    |c0 * P' + c1 * (P - x * P')| ≤ γ0 * β1 + γ1 * (β0 - x * β1) := by
  have g1 : 0 ≤ γ1 := (abs_nonneg _).trans h1
  have d : 0 ≤ P - x * P' := by linarith
  have a : |c0 * P' + c1 * (P - x * P')| ≤ γ0 * P' + γ1 * (P - x * P') := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hP']; exact mul_le_mul_of_nonneg_right h0 hP'
    · rw [abs_mul, abs_of_nonneg d]; exact mul_le_mul_of_nonneg_right h1 d
  have b := mul_le_mul_of_nonneg_left hP g1
  have c := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hm)
  linarith
theorem sg (x : ℝ) (i j : ℕ) : S x (i + j) = S x (i + 1) * S x (j + 1) + S x i * S x j := by
  have s0 : S x 0 = 1 := by simp [S]
  have s1 : S x 1 = 0 := by simp [S]
  rcases i with _ | i
  · rw [zero_add, zero_add, s0, s1]; ring
  rcases j with _ | j
  · rw [add_zero, zero_add, s0, s1]; ring
  rw [show i + 1 + (j + 1) = i + j + 2 by ring, S_add]
theorem sgI (x : ℝ) {p q I J : ℕ} (h1 : I ≤ p + 1) (h2 : J ≤ q) (hq : 1 ≤ q) :
    S x (p + q - 1 + 2 - I - J) = S x (p + 2 - I) * S x (q + 1 - J) + S x (p + 1 - I) * S x (q - J) := by
  rw [show p + q - 1 + 2 - I - J = (p + 1 - I) + (q - J) by omega, sg x (p + 1 - I) (q - J),
    show p + 1 - I + 1 = p + 2 - I by omega, show q - J + 1 = q + 1 - J by omega]
def Dt (x : ℝ) (t q : ℕ) : ℝ := S x q + zp x t * S x (q - t)
theorem glue4 (x c0 c1 c2 c3 z : ℝ) {p q r s t : ℕ} (hp : r + s ≤ p + 1) (hp0 : 1 ≤ p) (hq : t ≤ q) (h1 : 1 ≤ q) :
    (c0 * S x (p + 2) + c1 * S x (p + 2 - r) + c2 * S x (p + 2 - s) + c3 * S x (p + 2 - r - s))
        * (S x (q + 1) + z * S x (q + 1 - t))
      + (c0 * S x (p - 1 + 2) + c1 * S x (p - 1 + 2 - r) + c2 * S x (p - 1 + 2 - s) + c3 * S x (p - 1 + 2 - r - s))
        * (S x q + z * S x (q - t))
    = (c0 * S x (p + q - 1 + 2) + c1 * S x (p + q - 1 + 2 - r) + c2 * S x (p + q - 1 + 2 - s)
        + c3 * S x (p + q - 1 + 2 - r - s))
      + z * (c0 * S x (p + q - 1 - t + 2) + c1 * S x (p + q - 1 - t + 2 - r) + c2 * S x (p + q - 1 - t + 2 - s)
        + c3 * S x (p + q - 1 - t + 2 - r - s)) := by
  have em : ∀ I : ℕ, p - 1 + 2 - I = p + 1 - I := fun I => by omega
  have e : ∀ I J : ℕ, I ≤ p + 1 → J ≤ q → S x (p + q - 1 + 2 - I - J)
      = S x (p + 2 - I) * S x (q + 1 - J) + S x (p + 1 - I) * S x (q - J) := fun I J hI hJ => sgI x hI hJ h1
  have a0 := e 0 0 (by omega) (by omega)
  have a1 := e r 0 (by omega) (by omega)
  have a2 := e s 0 (by omega) (by omega)
  have a3 := e (r + s) 0 hp (by omega)
  have b0 := e 0 t (by omega) hq
  have b1 := e r t (by omega) hq
  have b2 := e s t (by omega) hq
  have b3 := e (r + s) t hp hq
  simp only [Nat.sub_zero, Nat.sub_sub _ r s] at a0 a1 a2 a3 b0 b1 b2 b3
  have em0 : p - 1 + 2 = p + 1 := by omega
  have et0 : p + q - 1 - t + 2 = p + q - 1 + 2 - t := by omega
  simp only [em, em0, et0, Nat.sub_sub _ r s]
  rw [Nat.sub_right_comm] at b1 b2 b3
  rw [a0, a1, a2, a3, b0, b1, b2, b3]
  ring
theorem g6 : g2 6 = 0 := by simp [g2]
theorem f6 : f2 6 = 2 := by simp [f2]
theorem zp_ge (x : ℝ) (t : ℕ) : S x t ≤ zp x t := le_add_of_nonneg_right (f2_nn t)
theorem Dt_nn {x : ℝ} (hx : 0 < x) (t q : ℕ) : 0 ≤ Dt x t q := add_nonneg (S_nn hx _) (mul_nonneg (zp_nn hx t) (S_nn hx _))
theorem hc_step {x : ℝ} {t q : ℕ} (hq : t ≤ q) (h1 : 1 ≤ q) : hc x t q - x * hc x t (q - 1) = Dt x t q := by
  have a : S x (q + 2) = x * S x (q - 1 + 2) + S x q := by
    rw [show q - 1 + 2 = q + 1 by omega, S_rec]
  have b : S x (q + 2 - t) = x * S x (q - 1 + 2 - t) + S x (q - t) := by
    rw [show q + 2 - t = (q - t) + 2 by omega, show q - 1 + 2 - t = (q - t) + 1 by omega, S_rec]
  unfold hc Dt
  rw [a, b]
  ring
theorem gS_step {x : ℝ} {t q : ℕ} (hq : t ≤ q) :
    g2 t * S x (q + 2 - t) - x * (g2 t * S x (q + 1 - t)) = g2 t * S x (q - t) := by
  rw [show q + 2 - t = (q - t) + 2 by omega, show q + 1 - t = (q - t) + 1 by omega, S_rec]
  ring
theorem lin2 (f : ℂ →ₗ[ℝ] ℝ) (x a b : ℝ) (c0 c1 W : ℂ) (h : W = (b : ℂ) * c0 + ((a : ℂ) - x * b) * c1) :
    f W = f c0 * b + f c1 * (a - x * b) := by
  have e : W = b • c0 + (a - x * b) • c1 := by
    rw [h, Complex.real_smul, Complex.real_smul]; push_cast; ring
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm b, mul_comm (a - x * b)]
theorem real_of {w : ℂ} (h : w.im = 0) : w = (w.re : ℂ) := by
  apply Complex.ext <;> simp [h]
theorem pos66 {x : ℝ} (hx : 0 < x) {K0 X : Finset V} (hK : IsTwo G K0 6 6) (hX : Peel G K0 X) :
    Pos G Complex.reLm x X := by
  have h11 := hK.2.2.1
  have forest : ∀ U, Peel G ∅ U → Pos G Complex.reLm x U := fun U h =>
    pos_forest G _ (by simp) hx U h
  have cyc : ∀ (E : Finset V) (t : ℕ), t = 6 → IsCyc G E t → Pos G Complex.reLm x E := by
    intro E t ht hE
    have e1 : (W G E x).re = S x (6 + 2) + z6 x := by
      rw [hE.2.2.1 x hx, ht, Complex.add_re, Complex.ofReal_re, zc_re, show h0 6 = 0 by simp [h0], f6, z6]
      ring
    have s8 := S_nn hx 8
    have z0 : 0 ≤ z6 x := add_nonneg (S_nn hx _) (by norm_num)
    refine ⟨by rw [Complex.reLm_coe, e1]; linarith, fun v hv => ?_⟩
    rw [Complex.reLm_coe, e1, TriCut.cyc_path G E t hE v hv x hx, ht, Complex.ofReal_re]
    have := BicLeaf.xS hx (show 1 ≤ 6 + 1 by omega)
    linarith
  have cycP : ∀ (E : Finset V), IsCyc G E 6 → ∀ U, Peel G E U → Pos G Complex.reLm x U := fun E hE =>
    pos_peel G _ hx (cyc E 6 rfl hE) (fun z hz U hU => forest U (BicW.peelTrans G (hE.2.2.2 z hz) hU))
  refine pos_peel G _ hx ?_ ?_ X hX
  · have e : (W G K0 x).re = twA 6 6 K0.card x := by
      have z : zc x 6 = (zp x 6 : ℂ) := by
        rw [zc, show om 6 = 1 by rw [om_cases]; norm_num, zp, f6]; push_cast; ring
      rw [hK.2.2.2.1 x hx]
      unfold twoW twA
      rw [z, g6]
      norm_cast
      ring
    have nn : 0 ≤ twA 6 6 K0.card x :=
      add_nonneg (add_nonneg (add_nonneg (S_nn hx _) (mul_nonneg (zp_nn hx _) (S_nn hx _)))
        (mul_nonneg (zp_nn hx _) (S_nn hx _)))
        (mul_nonneg (add_nonneg (mul_nonneg (zp_nn hx _) (zp_nn hx _)) (mul_nonneg (g2_nn _) (g2_nn _))) (S_nn hx _))
    refine ⟨by rw [Complex.reLm_coe, e]; exact nn, fun v hv => ?_⟩
    obtain ⟨γ, δ, a, -, c, -⟩ := xdel G hx (X := K0) hK Peel.base hv (τ := 0) (D := 0) le_rfl
      (fun _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
    rw [Complex.reLm_coe, e]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans a) hx.le).trans c
  · intro z hz U hU
    rcases hK.2.2.2.2 z hz with h | ⟨E, hE, h⟩ | ⟨E, hE, h⟩ | ⟨E, F, hE, hF, hd, hn, h⟩
    · exact forest U (BicW.peelTrans G h hU)
    · exact cycP E hE U (BicW.peelTrans G h hU)
    · exact cycP E hE U (BicW.peelTrans G h hU)
    refine pos_peel G _ hx (K := E ∪ F) ?_ ?_ U (BicW.peelTrans G h hU)
    · have im0 : ∀ (C : Finset V), IsCyc G C 6 → ∀ U, Peel G C U → (W G U x).im = 0 := by
        intro C hC U hU
        have := (BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx C 6 hC U hU).2.2
        rw [g6, zero_mul] at this
        exact abs_nonpos_iff.1 this
      have re0 : ∀ (C : Finset V), IsCyc G C 6 → ∀ U, Peel G C U → 0 ≤ (W G U x).re := fun C hC U hU =>
        (BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx C 6 hC U hU).1
      have key : ∀ (C D : Finset V), IsCyc G C 6 → IsCyc G D 6 → Disjoint C D → (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) →
          0 ≤ (W G (C ∪ D) x).re ∧ ∀ v ∈ C, x * (W G ((C ∪ D).erase v) x).re ≤ (W G (C ∪ D) x).re := by
        intro C D hC hD hd hn
        have m : ∀ (A B : Finset V), Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → (W G A x).im = 0 →
            (W G (A ∪ B) x).re = (W G A x).re * (W G B x).re := by
          intro A B h1 h2 h3
          rw [BicW.wDisj V G A B x h1 h2, Complex.mul_re, h3, zero_mul, sub_zero]
        have e := m C D hd hn (im0 C hC C Peel.base)
        refine ⟨by rw [e]; exact mul_nonneg (re0 C hC C Peel.base) (re0 D hD D Peel.base), fun v hv => ?_⟩
        have eu : (C ∪ D).erase v = C.erase v ∪ D := by
          rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.1 hd hv)]
        have imv : (W G (C.erase v) x).im = 0 := by
          rw [TriCut.cyc_path G C 6 hC v hv x hx, Complex.ofReal_im]
        rw [eu, m (C.erase v) D (hd.mono_left (erase_subset _ _)) (fun a ha => hn a (mem_of_mem_erase ha)) imv, e,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((cyc C 6 rfl hC).2 v hv) (re0 D hD D Peel.base)
      have a := key E F hE hF hd hn
      have b := key F E hF hE hd.symm (fun a ha b hb hab => hn b hb a ha hab.symm)
      rw [union_comm F E] at b
      refine ⟨a.1, fun v hv => ?_⟩
      rcases mem_union.1 hv with hv | hv
      · exact a.2 v hv
      · exact b.2 v hv
    · intro y hy U' hU'
      rcases mem_union.1 hy with hy | hy
      · exact cycP F hF U' (BicLeaf.union_erase_del BicW.peelTransI hE hd hn hy hU')
      · rw [union_comm] at hU'
        exact cycP E hE U' (BicLeaf.union_erase_del BicW.peelTransI hF hd.symm
          (fun a ha b hb hab => hn b hb a ha hab.symm) hy hU')
theorem caseA {x : ℝ} (hx : 0 < x) {K0 X Z C : Finset V} {v : V} {t : ℕ} (hK : IsTwo G K0 6 6) (hX : Peel G K0 X)
    (hv : v ∈ K0) (hC : IsCyc G C t) (hZ : Peel G C Z) (hvZ : v ∈ Z) (f : ℂ →ₗ[ℝ] ℝ) (w : ℂ)
    (hw : w = W G X x * W G (Z.erase v) x + W G (X.erase v) x * W G Z x - x * W G (X.erase v) x * W G (Z.erase v) x)
    (γ0 γ1 loss : ℝ) (c0 : |f (W G Z x)| ≤ γ0) (c1 : |f (W G (Z.erase v) x)| ≤ γ1) (hm : x * γ1 ≤ γ0)
    (hC' : ∀ l k, (l = 6 ∧ k = 6) ∨ (l = 6 ∧ k = 6) → 6 + 6 ≤ X.card + 1 →
      loss ≤ zp x k * (S x (X.card + 1 - k) + zp x l * S x (X.card + 1 - (6 + 6))) * Dt x t Z.card)
    (hD : ∀ p1 p2, 6 ≤ p1 → 6 ≤ p2 → p1 + p2 + 1 = X.card → loss ≤ gc x 6 p1 * gc x 6 p2 * Dt x t Z.card) :
    ∃ γ, γ ≤ twA 6 6 (X.card - 1) x ∧ loss ≤ (twA 6 6 (X.card - 1) x - γ) * Dt x t Z.card ∧
      |f w| ≤ γ0 * γ + γ1 * (twA 6 6 X.card x - x * γ) := by
  have im0 : ∀ U, Peel G K0 U → (W G U x).im = 0 := by
    intro U hU
    have := (BicLeaf.lTwo BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI V G K0 U 6 6 hK hU x hx).2
    have e : twB 6 6 U.card x = 0 := by simp [twB, g6]
    rw [e] at this
    exact abs_nonpos_iff.1 this
  have hvX : v ∈ X := BicLeaf.peel_sub hX hv
  have P := pos66 G hx hK hX
  obtain ⟨γ, δ, a, b, -, -, g, -, l⟩ := xdel G hx hK hX hv (Dt_nn hx t Z.card) hC' hD
  have imv : (W G (X.erase v) x).im = 0 := by
    have Q := BicW.peelSub G hX (X.erase v) (erase_subset _ _)
    rw [BicLeaf.inter_erase (BicLeaf.peel_sub hX)] at Q
    have Fo : ∀ U, Peel G ∅ U → (W G U x).im = 0 := fun U h =>
      (BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx U h).2.2
    have Cy : ∀ E U, IsCyc G E 6 → Peel G E U → (W G U x).im = 0 := by
      intro E U hE hU
      have := (BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E 6 hE U hU).2.2
      rw [g6, zero_mul] at this
      exact abs_nonpos_iff.1 this
    rcases hK.2.2.2.2 v hv with h | ⟨E, hE, h⟩ | ⟨E, hE, h⟩ | ⟨E, F, hE, hF, hd, hn, h⟩
    · exact Fo _ (BicW.peelTrans G h Q)
    · exact Cy E _ hE (BicW.peelTrans G h Q)
    · exact Cy E _ hE (BicW.peelTrans G h Q)
    have := (BicLeaf.dbl_bounds BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI x hx hE hF hd hn _
      (BicW.peelTrans G h Q)).2
    have e : twB 6 6 (X.erase v).card x = 0 := by simp [twB, g6]
    rw [e] at this
    exact abs_nonpos_iff.1 this
  have rX := im0 X hX
  have mono := P.2 v hvX
  have nn : 0 ≤ (W G (X.erase v) x).re := by
    have Q := BicW.peelSub G hX (X.erase v) (erase_subset _ _)
    rw [BicLeaf.inter_erase (BicLeaf.peel_sub hX)] at Q
    have Cy : ∀ E U, IsCyc G E 6 → Peel G E U → 0 ≤ (W G U x).re := fun E U hE hU =>
      (BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E 6 hE U hU).1
    rcases hK.2.2.2.2 v hv with h | ⟨E, hE, h⟩ | ⟨E, hE, h⟩ | ⟨E, F, hE, hF, hd, hn, h⟩
    · exact (BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx _ (BicW.peelTrans G h Q)).1
    · exact Cy E _ hE (BicW.peelTrans G h Q)
    · exact Cy E _ hE (BicW.peelTrans G h Q)
    obtain ⟨X1, X2, e, hd', hn', h1, h2⟩ := dsplit G hd hn (BicW.peelTrans G h Q)
    have i1 := (BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E 6 hE X1 h1).2.2
    rw [g6, zero_mul] at i1
    rw [e, BicW.wDisj V G X1 X2 x hd' hn', Complex.mul_re, abs_nonpos_iff.1 i1, zero_mul, sub_zero]
    exact mul_nonneg (Cy E _ hE h1) (Cy F _ hF h2)
  have aX := (le_abs_self _).trans
    (BicLeaf.lTwo BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI V G K0 X 6 6 hK hX x hx).1
  have e : w = ((W G (X.erase v) x).re : ℂ) * W G Z x
      + (((W G X x).re : ℂ) - x * ((W G (X.erase v) x).re : ℂ)) * W G (Z.erase v) x := by
    rw [hw, ← real_of rX, ← real_of imv]; ring
  refine ⟨γ, g, l, ?_⟩
  rw [lin2 f x _ _ _ _ _ e]
  exact comb c0 c1 hm nn mono aX ((le_abs_self _).trans a)
theorem g3 : g2 3 = 2 := by simp [g2]
theorem zp3 (x : ℝ) : zp x 3 = x := by simp [zp, f2, S_three]
def A4 (x c0 c1 c2 c3 : ℝ) (n : ℕ) : ℝ :=
  c0 * S x (n + 2) + c1 * S x (n + 2 - 3) + c2 * S x (n + 2 - 3) + c3 * S x (n + 2 - 3 - 3)
theorem ttU_eq (x : ℝ) {n : ℕ} (hn : 4 ≤ n) : ttU n x = A4 x 1 (2 * x) 0 (max (x ^ 2 - 4) 0) n ∨ x ≤ 0 := by
  by_cases hx : x ≤ 0
  · exact Or.inr hx
  refine Or.inl ?_
  have e1 : n + 2 - 3 = n - 1 := by omega
  have e2 : n + 2 - 3 - 3 = n - 4 := by omega
  unfold ttU A4
  rw [e2, e1]
  split_ifs with h
  · rw [max_eq_right (by nlinarith)]
    unfold ttM
    ring
  · rw [max_eq_left (by nlinarith)]
    unfold ttD
    ring
theorem ttL_eq (x : ℝ) {n : ℕ} (hn : 4 ≤ n) : ttL n x = A4 x 0 0 0 4 n := by
  unfold ttL A4
  rw [show n + 2 - 3 - 3 = n - 4 by omega]
  ring
theorem twB33_eq (x : ℝ) (n : ℕ) : twB 3 3 n x = A4 x 0 2 2 (2 * x + 2 * x) n := by
  unfold twB A4
  rw [g3, zp3]
  ring
theorem A4_glue (x c0 c1 c2 c3 z : ℝ) {p q m : ℕ} (hp : 5 ≤ p) (hq : m ≤ q) (h1 : 1 ≤ q) :
    A4 x c0 c1 c2 c3 p * (S x (q + 1) + z * S x (q + 1 - m)) + A4 x c0 c1 c2 c3 (p - 1) * (S x q + z * S x (q - m))
      = A4 x c0 c1 c2 c3 (p + q - 1) + z * A4 x c0 c1 c2 c3 (p + q - 1 - m) :=
  glue4 x c0 c1 c2 c3 z (by omega) (by omega) hq h1
theorem A4_glue1 (x c0 c1 c2 c3 : ℝ) {p q m : ℕ} (hp : 5 ≤ p) (hq : m ≤ q) (h1 : 1 ≤ q) :
    A4 x c0 c1 c2 c3 p * S x (q + 1 - m) + A4 x c0 c1 c2 c3 (p - 1) * S x (q - m)
      = A4 x c0 c1 c2 c3 (p + q - 1 - m) := by
  have a := A4_glue x c0 c1 c2 c3 1 hp hq h1
  have b := A4_glue x c0 c1 c2 c3 0 hp hq h1
  linear_combination a - b
theorem gl {x α β Aa Ab P1 P0 β0 β1 : ℝ} (ha : α ≤ Aa) (hb : β ≤ Ab) (h1 : 0 ≤ P1) (h0 : 0 ≤ P0)
    (hs : P0 + x * P1 ≤ β0) (ht : P1 ≤ β1) (hA : 0 ≤ Ab) (hm : x * Ab ≤ Aa) :
    α * P1 + β * P0 ≤ Aa * β1 + Ab * (β0 - x * β1) := by
  have a := mul_le_mul_of_nonneg_right ha h1
  have b := mul_le_mul_of_nonneg_right hb h0
  have c := mul_le_mul_of_nonneg_left ht (sub_nonneg.2 hm)
  have d := mul_le_mul_of_nonneg_left hs hA
  linarith
theorem tri_im {x : ℝ} (hx : 0 < x) (E : Finset V) (hE : IsCyc G E 3) (U : Finset V) (h : Peel G E U) :
    (W G U x).im ≤ 0 := by
  have P : Pos G (-Complex.imLm) x U := by
    refine pos_peel G _ hx (K := E) ?_ (fun y hy U hU => pos_forest G _ (by simp) hx U
      (BicW.peelTrans G (hE.2.2.2 y hy) hU)) U h
    have e : (W G E x).im = -2 := by
      rw [hE.2.2.1 x hx, BicLeaf.zc_three]
      simp
    refine ⟨by simp [e], fun y hy => ?_⟩
    rw [TriCut.cyc_path G E 3 hE y hy x hx]
    simp [e]
  have := P.1
  simp only [LinearMap.neg_apply, Complex.imLm_coe] at this
  linarith
theorem del33 {x : ℝ} (hx : 0 < x) {K0 U : Finset V} (hK : IsTwo G K0 3 3) {z : V} (hz : z ∈ K0)
    (h : Peel G (K0.erase z) U) (hc : 4 ≤ U.card) :
    (W G U x).re ≤ S x (U.card + 2) + 2 * x * S x (U.card - 1) ∧ -(W G U x).re ≤ 4 * S x (U.card - 4) ∧
    (U.card ≤ 4 → 0 ≤ (W G U x).re) ∧ (W G U x).im ≤ 0 ∧ |(W G U x).im| ≤ twB 3 3 U.card x ∧
    (U.card = 4 → |(W G U x).im| ≤ 2 * x) := by
  set n := U.card with hn
  have s0 := S_nn hx (n - 4)
  have xs := mul_nonneg hx.le (S_nn hx (n - 1))
  have forest : Peel G ∅ U → _ := fun hf =>
    BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx U hf
  have cyc : ∀ E, IsCyc G E 3 → Peel G E U →
      (W G U x).re ≤ S x (n + 2) + 2 * x * S x (n - 1) ∧ -(W G U x).re ≤ 4 * S x (n - 4) ∧
      (n ≤ 4 → 0 ≤ (W G U x).re) ∧ (W G U x).im ≤ 0 ∧ |(W G U x).im| ≤ twB 3 3 n x ∧
      (n = 4 → |(W G U x).im| ≤ 2 * x) := by
    intro E hE hU
    have F := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E 3 hE U hU
    rw [zp3, g3, ← hn, show n + 2 - 3 = n - 1 by omega] at F
    have B := BicLeaf.twB_cyc hx (r := 3) (s := 3) (n := n) (l := 3) (Or.inl rfl)
    rw [g3, show n + 2 - 3 = n - 1 by omega] at B
    refine ⟨by linarith [F.2.1], by linarith [F.1], fun _ => F.1, tri_im G hx E hE U hU, F.2.2.trans B, fun h4 => ?_⟩
    have := F.2.2
    rwa [h4, show (4 : ℕ) - 1 = 3 from rfl, S_three] at this
  rcases hK.2.2.2.2 z hz with h' | ⟨E, hE, h'⟩ | ⟨E, hE, h'⟩ | ⟨E, F, hE, hF, hd, hne, h'⟩
  · have Fo := forest (BicW.peelTrans G h' h)
    rw [← hn] at Fo
    refine ⟨by linarith [Fo.2.1], by linarith [Fo.1], fun _ => Fo.1, Fo.2.2.le, ?_, fun _ => ?_⟩
    · rw [Fo.2.2, abs_zero]; exact BicLeaf.twB_nn hx _ _ _
    · rw [Fo.2.2, abs_zero]; linarith
  · exact cyc E hE (BicW.peelTrans G h' h)
  · exact cyc E hE (BicW.peelTrans G h' h)
  have hU := BicW.peelTrans G h' h
  have dbl := BicLeaf.dbl_bounds BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI x hx hE hF hd hne U hU
  obtain ⟨X1, X2, e, hd', hn', h1, h2⟩ := dsplit G hd hne hU
  have c1 : 3 ≤ X1.card := hE.2.1 ▸ card_le_card (BicLeaf.peel_sub h1)
  have c2 : 3 ≤ X2.card := hF.2.1 ▸ card_le_card (BicLeaf.peel_sub h2)
  have c : X1.card + X2.card = n := by rw [hn, e, card_union_of_disjoint hd']
  obtain ⟨a, ha⟩ : ∃ a, X1.card = a + 3 := ⟨X1.card - 3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, X2.card = b + 3 := ⟨X2.card - 3, by omega⟩
  have F1 := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E 3 hE X1 h1
  have F2 := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx F 3 hF X2 h2
  rw [zp3, g3, ha, show a + 3 + 2 - 3 = a + 2 by omega] at F1
  rw [zp3, g3, hb, show b + 3 + 2 - 3 = b + 2 by omega] at F2
  have i1 := tri_im G hx E hE X1 h1
  have i2 := tri_im G hx F hF X2 h2
  have eW : W G U x = W G X1 x * W G X2 x := by rw [e]; exact BicW.wDisj V G X1 X2 x hd' hn'
  have ere : (W G U x).re = (W G X1 x).re * (W G X2 x).re - (W G X1 x).im * (W G X2 x).im := by
    rw [eW, Complex.mul_re]
  have eim : (W G U x).im = (W G X1 x).re * (W G X2 x).im + (W G X1 x).im * (W G X2 x).re := by
    rw [eW, Complex.mul_im]
  have II := mul_nonneg_of_nonpos_of_nonpos i1 i2
  have RR := mul_nonneg F1.1 F2.1
  have up : (W G X1 x).re * (W G X2 x).re ≤ S x (n + 2) + 2 * x * S x (n - 1) := by
    refine (mul_le_mul F1.2.1 F2.2.1 F2.1 (add_nonneg (S_nn hx _) (mul_nonneg hx.le (S_nn hx _)))).trans ?_
    have m : ∀ k : ℕ, x * S x (k + 2) ≤ S x (k + 3 + 1) := by
      intro k
      rw [show k + 3 + 1 = (k + 2) + 2 by omega, S_rec x (k + 2)]
      have a := mul_le_mul_of_nonneg_left (BicLeaf.xS hx (show 1 ≤ k + 2 by omega)) hx.le
      linarith [mul_nonneg (sq_nonneg (x - 1)) (S_nn hx (k + 2)), mul_nonneg hx.le (S_nn hx (k + 2))]
    have e1 : S x (n + 2) = S x (a + 3 + 2) * S x (b + 3 + 2) + S x (a + 3 + 1) * S x (b + 3 + 1) := by
      rw [show n + 2 = (a + 3) + (b + 3) + 2 by omega, S_add]
    have e2 : S x (n - 1) = S x (a + 3 + 2) * S x (b + 2) + S x (a + 3 + 1) * S x (b + 1) := by
      rw [show n - 1 = (a + 3) + b + 2 by omega, S_add]
    have e3 : S x (n - 1) = S x (a + 2) * S x (b + 3 + 2) + S x (a + 1) * S x (b + 3 + 1) := by
      rw [show n - 1 = a + (b + 3) + 2 by omega, S_add]
    have mm := mul_le_mul (m a) (m b) (mul_nonneg hx.le (S_nn hx _)) (S_nn hx _)
    have p1 := mul_nonneg hx.le (mul_nonneg (S_nn hx (a + 3 + 1)) (S_nn hx (b + 1)))
    have p2 := mul_nonneg hx.le (mul_nonneg (S_nn hx (a + 1)) (S_nn hx (b + 3 + 1)))
    rw [show 2 * x * S x (n - 1) = x * S x (n - 1) + x * S x (n - 1) by ring]
    nth_rewrite 1 [e2]
    rw [e3, e1]
    linear_combination mm + p1 + p2
  have low : (W G X1 x).im * (W G X2 x).im ≤ 4 * S x (n - 4) := by
    have a1 := neg_le_of_abs_le F1.2.2
    have a2 := neg_le_of_abs_le F2.2.2
    have q : (-(W G X1 x).im) * (-(W G X2 x).im) ≤ (2 * S x (a + 2)) * (2 * S x (b + 2)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (mul_nonneg (by norm_num) (S_nn hx _))
    have e : S x (n - 4) = S x (a + 2) * S x (b + 2) + S x (a + 1) * S x (b + 1) := by
      rw [show n - 4 = a + b + 2 by omega, S_add]
    have := mul_nonneg (S_nn hx (a + 1)) (S_nn hx (b + 1))
    rw [e]
    linear_combination q + 4 * this
  refine ⟨by rw [ere]; linarith, by rw [ere]; linarith, fun h4 => by omega, ?_, dbl.2, fun h4 => by omega⟩
  rw [eim]
  have p := mul_nonpos_of_nonneg_of_nonpos F1.1 i2
  have q := mul_nonpos_of_nonpos_of_nonneg i1 F2.1
  linarith
theorem lttMain {x : ℝ} (hx : 0 < x) {C R K0 T : Finset V} {u : V} {m : ℕ} (hE : EndCyc G C R K0 u m)
    (hK : IsTwo G K0 3 3) (hP : Peel G (C ∪ R) T) :
    |(W G T x).re| ≤ t3A m T.card x ∧ |(W G T x).im| ≤ t3B m T.card x := by
  have hne : K0.Nonempty := by
    have := hK.2.2.1
    exact card_pos.1 (by omega)
  obtain ⟨v, hv, X, Z, eT, eI, sXZ, hX, hZ⟩ := split G hE hne hP
  have hC := hE.1
  have hm : 3 ≤ m := hC.1
  have hvXZ : v ∈ X ∩ Z := by rw [eI]; exact mem_singleton_self v
  have hvX := (mem_inter.1 hvXZ).1
  have hvZ := (mem_inter.1 hvXZ).2
  have eW : W G T x = W G X x * W G (Z.erase v) x + W G (X.erase v) x * W G Z x
      - x * W G (X.erase v) x * W G (Z.erase v) x := by
    rw [eT]; exact TriCut.glue G X Z v x eI sXZ
  have hn : T.card = X.card + Z.card - 1 := by
    have := card_union_add_card_inter X Z
    rw [eI, card_singleton, ← eT] at this
    omega
  have hp5 : 5 ≤ X.card := by
    have := hK.2.2.1
    have := card_le_card (BicLeaf.peel_sub hX)
    omega
  have hXv : (X.erase v).card = X.card - 1 := card_erase_of_mem hvX
  have p4 : 4 ≤ X.card := le_trans (by norm_num) hp5
  have p14 : 4 ≤ X.card - 1 := Nat.le_sub_one_of_lt hp5
  have PXv : Peel G (K0.erase v) (X.erase v) := by
    have Q := BicW.peelSub G hX (X.erase v) (erase_subset _ _)
    rwa [BicLeaf.inter_erase (BicLeaf.peel_sub hX)] at Q
  obtain ⟨hmq, -, z0, z1, z2, z3, z4, z5⟩ := zside G hx hC hZ hvZ
  have D := del33 G hx hK hv PXv (by omega)
  set p := X.card with hpd
  set q := Z.card with hqd
  rw [hXv] at D
  obtain ⟨bU, bL, b0, bI0, bI, bI4⟩ := D
  have eN : p + q - 1 = T.card := hn.symm
  have h33 := BicLeaf.l33 BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI V G K0 X hK hX x hx
  have two := BicLeaf.lTwo BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI V G K0 X 3 3 hK hX x hx
  have aI0 : (W G X x).im ≤ 0 := by
    have base : (W G K0 x).im ≤ 0 := by
      have e : (W G K0 x).im = -twB 3 3 K0.card x := by
        rw [hK.2.2.2.1 x hx]
        simp only [twoW, BicLeaf.zc_three]
        unfold twB
        rw [g3, zp3]
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [e]
      have := BicLeaf.twB_nn hx 3 3 K0.card
      linarith
    have := BicLeaf.core (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI K0 x hx Complex.imLm (fun _ => 0)
      (BicLeaf.good_zero _ _) (by rwa [Complex.imLm_coe]) (fun y hy U hU => by
        have c : 4 ≤ U.card := by
          have := card_le_card (BicLeaf.peel_sub hU)
          rw [card_erase_of_mem hy] at this
          have := hK.2.2.1
          omega
        rw [Complex.imLm_coe]
        exact (del33 G hx hK hy hU c).2.2.2.1) X hX
    rwa [Complex.imLm_coe] at this
  set e := max (x ^ 2 - 4) 0 with he
  have e0 : 0 ≤ e := le_max_right _ _
  have ex : e ≤ x ^ 2 := max_le (by linarith) (sq_nonneg x)
  have tU : ∀ n, 4 ≤ n → ttU n x = A4 x 1 (2 * x) 0 e n := fun n h =>
    (ttU_eq x h).resolve_right (not_le.2 hx)
  have tL : ∀ n, 4 ≤ n → ttL n x = A4 x 0 0 0 4 n := fun n h => ttL_eq x h
  have A4nn : ∀ c0 c1 c2 c3 : ℝ, 0 ≤ c0 → 0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → ∀ n, 0 ≤ A4 x c0 c1 c2 c3 n :=
    fun c0 c1 c2 c3 a b c d n => add_nonneg (add_nonneg (add_nonneg (mul_nonneg a (S_nn hx _)) (mul_nonneg b (S_nn hx _)))
      (mul_nonneg c (S_nn hx _))) (mul_nonneg d (S_nn hx _))
  have x2 : 0 ≤ 2 * x := by linarith
  have aU : (W G X x).re ≤ ttU p x := by
    unfold ttU
    split_ifs with h
    · exact h33.1 h
    · exact h33.2.1 (le_of_lt (not_le.1 h))
  have aL : -(W G X x).re ≤ ttL p x := by
    unfold ttL; linarith [h33.2.2]
  have bU' : (W G (X.erase v) x).re ≤ ttU (p - 1) x := by
    rw [tU _ (by omega)]
    refine bU.trans ?_
    unfold A4
    rw [show p - 1 + 2 - 3 = p - 1 - 1 by omega]
    have := mul_nonneg e0 (S_nn hx (p - 1 - 1 - 3))
    linarith
  have cases : p = 5 ∨ ∃ k, p = k + 6 := by
    rcases eq_or_lt_of_le hp5 with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨p - 6, by omega⟩
  have mU : x * ttU (p - 1) x ≤ ttU p x := by
    rw [tU _ (by omega), tU _ (by omega)]
    unfold A4
    rcases cases with h | ⟨k, h⟩
    · rw [h]
      norm_num [S, S_two, S_three, s4, s5, s6, s7]
      have := mul_le_mul_of_nonneg_left ex hx.le
      have := pow_pos hx 3
      nlinarith
    · rw [show p - 1 + 2 - 3 - 3 = k + 1 by omega, show p - 1 + 2 - 3 = k + 4 by omega,
        show p - 1 + 2 = k + 7 by omega, show p + 2 - 3 - 3 = k + 2 by omega, show p + 2 - 3 = k + 5 by omega,
        show p + 2 = k + 8 by omega, S_rec x (k + 6), S_rec x (k + 3), S_rec x k]
      have a := S_nn hx (k + 6)
      have b := mul_nonneg x2 (S_nn hx (k + 3))
      have c := mul_nonneg e0 (S_nn hx k)
      linear_combination a + b + c
  obtain ⟨Lb, l1, l2, l3, l4⟩ : ∃ Lb : ℝ, -(W G (X.erase v) x).re ≤ Lb ∧ 0 ≤ Lb ∧ x * Lb ≤ ttL p x ∧
      Lb ≤ ttL (p - 1) x := by
    rcases cases with h | ⟨k, h⟩
    · refine ⟨0, by linarith [b0 (by omega)], le_rfl, ?_, ?_⟩
      · rw [mul_zero]; exact mul_nonneg (by norm_num) (S_nn hx _)
      · exact mul_nonneg (by norm_num) (S_nn hx _)
    · refine ⟨ttL (p - 1) x, bL, mul_nonneg (by norm_num) (S_nn hx _), ?_, le_rfl⟩
      unfold ttL
      rw [show p - 1 - 4 = k + 1 by omega, show p - 4 = k + 2 by omega, S_rec x k]
      linarith [S_nn hx k]
  have aB : |(W G X x).im| ≤ twB 3 3 p x := two.2
  obtain ⟨Bb, b1, b2, b3, b4⟩ : ∃ Bb : ℝ, |(W G (X.erase v) x).im| ≤ Bb ∧ 0 ≤ Bb ∧ x * Bb ≤ twB 3 3 p x ∧
      Bb ≤ twB 3 3 (p - 1) x := by
    rw [twB33_eq, twB33_eq]
    rcases cases with h | ⟨k, h⟩
    · have E4 : A4 x 0 2 2 (2 * x + 2 * x) (p - 1) = 8 * x := by
        unfold A4
        rw [h]
        norm_num [S, S_two, S_three, s4]
        ring
      have E5 : A4 x 0 2 2 (2 * x + 2 * x) p = 4 * x ^ 2 + 4 := by
        unfold A4
        rw [h]
        norm_num [S, S_two, S_three, s4, s5, s6, s7]
        ring
      refine ⟨2 * x, bI4 (by omega), by linarith, ?_, ?_⟩
      · rw [E5]; nlinarith
      · rw [E4]; linarith
    · refine ⟨twB 3 3 (p - 1) x, bI, BicLeaf.twB_nn hx _ _ _, ?_, (twB33_eq x _).le⟩
      rw [twB33_eq]
      unfold A4
      rw [show p - 1 + 2 - 3 - 3 = k + 1 by omega, show p - 1 + 2 - 3 = k + 4 by omega,
        show p + 2 - 3 - 3 = k + 2 by omega, show p + 2 - 3 = k + 5 by omega, S_rec x (k + 3), S_rec x k]
      have a := S_nn hx (k + 3)
      have b := mul_nonneg x2 (S_nn hx k)
      linear_combination 4 * a + 2 * b
  obtain ⟨σ, hσ, hσ3, PI⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (m = 3 → σ = -1) ∧
      ∀ U, Peel G C U → Pos G (σ • Complex.imLm) x U := by
    have key : ∀ σ : ℝ, 0 ≤ σ * (om m).im → ∀ U, Peel G C U → Pos G (σ • Complex.imLm) x U := by
      intro σ hs
      refine pos_peel G _ hx (K := C) ?_ (fun y hy U hU => pos_forest G _ (by simp) hx U
        (BicW.peelTrans G (hC.2.2.2 y hy) hU))
      have eC : (W G C x).im = 2 * (om m).im := by
        rw [hC.2.2.1 x hx]
        simp [zc, Complex.mul_im]
      have nn : 0 ≤ (σ • Complex.imLm) (W G C x) := by
        rw [LinearMap.smul_apply, Complex.imLm_coe, eC, smul_eq_mul]
        linarith
      refine ⟨nn, fun y hy => ?_⟩
      rw [TriCut.cyc_path G C m hC y hy x hx]
      refine le_of_eq_of_le ?_ nn
      simp
    by_cases h3 : m % 4 = 3
    · have o : om m = -Complex.I := by
        rw [om_cases, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨-1, Or.inr rfl, fun _ => rfl, key _ (by simp [o])⟩
    · have o : 0 ≤ (om m).im := by
        rw [om_cases]
        split_ifs <;> simp
        all_goals omega
      exact ⟨1, Or.inl rfl, fun h => by omega, key _ (by simpa using o)⟩
  have PR : Pos G Complex.reLm x Z := by
    refine pos_peel G _ hx (K := C) ?_ (fun y hy U hU => pos_forest G _ (by simp) hx U
      (BicW.peelTrans G (hC.2.2.2 y hy) hU)) Z hZ
    have e1 : (W G C x).re = S x (m + 2) + S x m + f2 m - h0 m := by
      rw [hC.2.2.1 x hx, Complex.add_re, Complex.ofReal_re, zc_re]; ring
    have low : x * S x (m + 1) ≤ (W G C x).re := by
      rw [e1, S_rec x m]
      have f := f2_nn m
      have : h0 m ≤ 2 * S x m := by
        unfold h0
        split_ifs with h
        · have := S_even hx (m / 2)
          rw [show 2 * (m / 2) = m by omega] at this
          linarith
        · linarith [S_nn hx m]
      linarith
    refine ⟨by rw [Complex.reLm_coe]; exact (mul_nonneg hx.le (S_nn hx _)).trans low, fun y hy => ?_⟩
    rw [Complex.reLm_coe, TriCut.cyc_path G C m hC y hy x hx, Complex.ofReal_re]
    exact low
  have d0 := PR.2 v hvZ
  have i0 := (PI Z hZ).2 v hvZ
  have i1 : 0 ≤ σ * (W G (Z.erase v) x).im := by
    have Q := BicW.peelSub G hZ (Z.erase v) (erase_subset _ _)
    rw [BicLeaf.inter_erase (BicLeaf.peel_sub hZ)] at Q
    have P : Pos G (σ • Complex.imLm) x (Z.erase v) := by
      by_cases hvC : v ∈ C
      · exact pos_forest G _ (by simp) hx _ (BicW.peelTrans G (hC.2.2.2 v hvC) Q)
      · rw [erase_eq_of_notMem hvC] at Q
        exact PI _ Q
    simpa using P.1
  simp only [LinearMap.smul_apply, Complex.imLm_coe, smul_eq_mul] at i0
  rw [Complex.reLm_coe] at d0
  set a := W G X x with ha
  set b := W G (X.erase v) x with hb
  set Zv := W G (Z.erase v) x with hZv
  set Zf := W G Z x with hZf
  set P1 := Zv.re with hP1
  set P0 := Zf.re - x * Zv.re with hP0
  set h1 := σ * Zv.im with hh1
  set h := σ * Zf.im - x * h1 with hh
  have σ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have σa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have eZv : Zv.im = σ * h1 := by rw [hh1, ← mul_assoc, σ2, one_mul]
  have eZf : Zf.im = σ * (h + x * h1) := by rw [hh, sub_add_cancel, ← mul_assoc, σ2, one_mul]
  have hre : (W G T x).re = (a.re * P1 + b.re * P0) - σ * (a.im * h1 + b.im * h) := by
    rw [eW, Complex.sub_re, Complex.add_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    rw [eZv, eZf, hP0, hP1]; ring
  have him : (W G T x).im = σ * (a.re * h1 + b.re * h) + (a.im * P1 + b.im * P0) := by
    rw [eW, Complex.sub_im, Complex.add_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    rw [eZv, eZf, hP0, hP1]; ring
  have n0 : 0 ≤ P1 := z3
  have p0 : 0 ≤ P0 := by rw [hP0]; linarith
  have p1le : P1 ≤ gc x m q := by
    refine z4.trans (le_of_eq ?_)
    unfold hc gc
    rw [show q - 1 + 2 = q + 1 by omega]
  have ps : P0 + x * P1 ≤ hc x m q := by rw [hP0, hP1, sub_add_cancel]; exact z1
  have h1nn : 0 ≤ h1 := i1
  have hnn : 0 ≤ h := by rw [hh]; linarith
  have h1le : h1 ≤ g2 m * S x (q + 1 - m) := by
    refine le_trans ?_ z5
    rw [hh1]
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul, σa, one_mul]
  have hs : h + x * h1 ≤ g2 m * S x (q + 2 - m) := by
    refine le_trans ?_ z2
    rw [hh, sub_add_cancel]
    refine (le_abs_self _).trans (le_of_eq ?_)
    rw [abs_mul, σa, one_mul]
  have st := hc_step (x := x) (t := m) (q := q) hmq (by omega)
  have eh : hc x m (q - 1) = gc x m q := by
    unfold hc gc
    rw [show q - 1 + 2 = q + 1 by omega]
  have st' := gS_step (x := x) (t := m) (q := q) hmq
  have glP : ∀ α β Aa Ab : ℝ, α ≤ Aa → β ≤ Ab → 0 ≤ Ab → x * Ab ≤ Aa →
      α * P1 + β * P0 ≤ Aa * gc x m q + Ab * Dt x m q := by
    intro α β Aa Ab ka kb kA km
    have := gl ka kb n0 p0 ps p1le kA km
    rwa [← eh, st, eh] at this
  have glH : ∀ α β Aa Ab : ℝ, α ≤ Aa → β ≤ Ab → 0 ≤ Ab → x * Ab ≤ Aa →
      α * h1 + β * h ≤ g2 m * (Aa * S x (q + 1 - m) + Ab * S x (q - m)) := by
    intro α β Aa Ab ka kb kA km
    refine (gl ka kb h1nn hnn hs h1le kA km).trans (le_of_eq ?_)
    linear_combination Ab * st'
  have q1 : 1 ≤ q := le_trans (by norm_num) (le_trans hm hmq)
  have n4 : 4 ≤ T.card := by
    rw [← eN]; exact Nat.le_sub_of_add_le (Nat.add_le_add p4 q1)
  have nm4 : 4 ≤ T.card - m := by
    have a : 5 + m ≤ p + q := Nat.add_le_add hp5 hmq
    have b : 4 + m ≤ p + q - 1 := Nat.le_sub_of_add_le (by linarith)
    rw [← eN]; exact Nat.le_sub_of_add_le b
  have aP : ∀ c0 c1 c2 c3 : ℝ, A4 x c0 c1 c2 c3 p * gc x m q + A4 x c0 c1 c2 c3 (p - 1) * Dt x m q
      = A4 x c0 c1 c2 c3 T.card + zp x m * A4 x c0 c1 c2 c3 (T.card - m) := by
    intro c0 c1 c2 c3
    rw [← eN]
    exact A4_glue x c0 c1 c2 c3 (zp x m) hp5 hmq (by omega)
  have aH : ∀ c0 c1 c2 c3 : ℝ, A4 x c0 c1 c2 c3 p * S x (q + 1 - m) + A4 x c0 c1 c2 c3 (p - 1) * S x (q - m)
      = A4 x c0 c1 c2 c3 (T.card - m) := by
    intro c0 c1 c2 c3
    rw [← eN]
    exact A4_glue1 x c0 c1 c2 c3 hp5 hmq (by omega)
  have UU0 : 0 ≤ ttU (p - 1) x := by
    rw [tU _ (by omega)]; exact A4nn _ _ _ _ zero_le_one x2 le_rfl e0 _
  have UP : a.re * P1 + b.re * P0 ≤ ttU T.card x + zp x m * ttU (T.card - m) x := by
    refine (glP _ _ _ _ aU bU' UU0 mU).trans (le_of_eq ?_)
    rw [tU p p4, tU (p - 1) p14, tU _ n4, tU _ nm4]
    exact aP _ _ _ _
  have UH : a.re * h1 + b.re * h ≤ g2 m * ttU (T.card - m) x := by
    refine (glH _ _ _ _ aU bU' UU0 mU).trans (le_of_eq ?_)
    rw [tU p p4, tU (p - 1) p14, tU _ nm4, aH]
  have LP : -a.re * P1 + -b.re * P0 ≤ ttL T.card x + zp x m * ttL (T.card - m) x := by
    refine (glP _ _ _ _ aL l1 l2 l3).trans ?_
    refine (add_le_add_right (mul_le_mul_of_nonneg_right l4 (Dt_nn hx m q)) _).trans (le_of_eq ?_)
    rw [tL p p4, tL (p - 1) p14, tL _ n4, tL _ nm4]
    exact aP _ _ _ _
  have LH : -a.re * h1 + -b.re * h ≤ g2 m * ttL (T.card - m) x := by
    refine (glH _ _ _ _ aL l1 l2 l3).trans (mul_le_mul_of_nonneg_left ?_ (g2_nn m))
    refine (add_le_add_right (mul_le_mul_of_nonneg_right l4 (S_nn hx _)) _).trans (le_of_eq ?_)
    rw [tL p p4, tL (p - 1) p14, tL _ nm4, aH]
  have BP : |a.im| * P1 + |b.im| * P0 ≤ twB 3 3 T.card x + zp x m * twB 3 3 (T.card - m) x := by
    refine (glP _ _ _ _ aB b1 b2 b3).trans ?_
    refine (add_le_add_right (mul_le_mul_of_nonneg_right b4 (Dt_nn hx m q)) _).trans (le_of_eq ?_)
    simp only [twB33_eq]
    exact aP _ _ _ _
  have BH : |a.im| * h1 + |b.im| * h ≤ g2 m * twB 3 3 (T.card - m) x := by
    refine (glH _ _ _ _ aB b1 b2 b3).trans (mul_le_mul_of_nonneg_left ?_ (g2_nn m))
    refine (add_le_add_right (mul_le_mul_of_nonneg_right b4 (S_nn hx _)) _).trans (le_of_eq ?_)
    simp only [twB33_eq]
    exact aH _ _ _ _
  have ai : |a.im| = -a.im := abs_of_nonpos aI0
  have bi : |b.im| = -b.im := abs_of_nonpos bI0
  have cr : |a.im * h1 + b.im * h| ≤ |a.im| * h1 + |b.im| * h := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul a.im h1, abs_mul b.im h, abs_of_nonneg h1nn, abs_of_nonneg hnn]
  have mn : |a.im * P1 + b.im * P0| ≤ |a.im| * P1 + |b.im| * P0 := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul a.im P1, abs_mul b.im P0, abs_of_nonneg n0, abs_of_nonneg p0]
  by_cases h3 : m = 3
  · have s1 := hσ3 h3
    have m1 := mul_nonpos_of_nonpos_of_nonneg aI0 h1nn
    have m2 := mul_nonpos_of_nonpos_of_nonneg bI0 hnn
    have m3 := mul_nonpos_of_nonpos_of_nonneg aI0 n0
    have m4 := mul_nonpos_of_nonpos_of_nonneg bI0 p0
    rw [s1] at hre him
    rw [ai, bi] at BH BP
    constructor
    · unfold t3A
      rw [if_pos h3, add_zero, hre, abs_le]
      constructor
      · have := le_max_right (ttU T.card x + zp x m * ttU (T.card - m) x)
          (ttL T.card x + zp x m * ttL (T.card - m) x + g2 m * twB 3 3 (T.card - m) x)
        linarith
      · refine le_trans ?_ (le_max_left _ _)
        linarith
    · have g : g2 m = 2 := by rw [h3, g3]
      have z : zp x m = x := by rw [h3, zp3]
      rw [g] at UH LH
      rw [z] at BP
      unfold t3B
      rw [h3] at UH LH BP
      rw [if_pos h3, him, abs_le]
      have l := le_max_left (twB 3 3 T.card x + x * twB 3 3 (T.card - m) x + 2 * ttU (T.card - m) x)
        (2 * ttL (T.card - m) x)
      have r := le_max_right (twB 3 3 T.card x + x * twB 3 3 (T.card - m) x + 2 * ttU (T.card - m) x)
        (2 * ttL (T.card - m) x)
      rw [h3] at l r
      constructor
      · linarith
      · linarith
  have s1 : ∀ w : ℝ, |σ * w| = |w| := fun w => by rw [abs_mul, σa, one_mul]
  constructor
  · unfold t3A
    rw [if_neg h3, hre]
    have c := (s1 (a.im * h1 + b.im * h)).le.trans (cr.trans BH)
    have c1 := (le_abs_self _).trans c
    have c2 := (neg_le_abs _).trans c
    have l := le_max_left (ttU T.card x + zp x m * ttU (T.card - m) x + g2 m * twB 3 3 (T.card - m) x)
      (ttL T.card x + zp x m * ttL (T.card - m) x + g2 m * twB 3 3 (T.card - m) x)
    have r := le_max_right (ttU T.card x + zp x m * ttU (T.card - m) x + g2 m * twB 3 3 (T.card - m) x)
      (ttL T.card x + zp x m * ttL (T.card - m) x + g2 m * twB 3 3 (T.card - m) x)
    rw [abs_le]
    constructor <;> linarith
  · unfold t3B
    rw [if_neg h3, him]
    have c : |σ * (a.re * h1 + b.re * h)| ≤ g2 m * max (ttU (T.card - m) x) (ttL (T.card - m) x) := by
      rw [s1, abs_le]
      have u := mul_le_mul_of_nonneg_left (le_max_left (ttU (T.card - m) x) (ttL (T.card - m) x)) (g2_nn m)
      have l := mul_le_mul_of_nonneg_left (le_max_right (ttU (T.card - m) x) (ttL (T.card - m) x)) (g2_nn m)
      constructor <;> linarith
    refine (abs_add_le _ _).trans ?_
    linarith [mn.trans BP]
end
end Tri.TriLoss

end

section

namespace Tri.TriMid
open Bic Finset Bic.BicLeaf Tri.TriLoss
def Pf (x : ℝ) (k : ℕ) : ℝ := S x (k + 1) + x * S x (k - 2)
def Qf (x : ℝ) (k : ℕ) : ℝ := 2 * S x (k - 2)
def Fr (H he hw hew s s' t t' : ℝ) : ℝ := s * t * H + s' * t * he + s * t' * hw + s' * t' * hew
def Gf (x : ℝ) (r : ℕ) (s s' t t' : ℝ) : ℝ := Fr (S x (r + 2)) (S x (r + 1)) (S x (r + 1)) (S x r) s s' t t'
theorem Pf_nn {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 ≤ Pf x k := add_nonneg (S_nn hx _) (mul_nonneg hx.le (S_nn hx _))
theorem Qf_nn {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 ≤ Qf x k := mul_nonneg (by norm_num) (S_nn hx _)
theorem Pf_rec (x : ℝ) {k : ℕ} (hk : 3 ≤ k) : Pf x (k + 1) = Pf x (k - 1) + x * Pf x k := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 3 := ⟨k - 3, by omega⟩
  unfold Pf
  rw [show a + 3 + 1 + 1 = (a + 3) + 2 by omega, show a + 3 + 1 - 2 = a + 2 by omega,
    show a + 3 - 1 + 1 = a + 3 by omega, show a + 3 - 1 - 2 = a by omega, show a + 3 - 2 = a + 1 by omega,
    S_rec x (a + 3), S_rec x a, show a + 3 + 1 = a + 4 by omega]
  ring
theorem Qf_rec (x : ℝ) {k : ℕ} (hk : 3 ≤ k) : Qf x (k + 1) = Qf x (k - 1) + x * Qf x k := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 3 := ⟨k - 3, by omega⟩
  unfold Qf
  rw [show a + 3 + 1 - 2 = a + 2 by omega, show a + 3 - 1 - 2 = a by omega, show a + 3 - 2 = a + 1 by omega,
    S_rec x a]
  ring
theorem gS (x : ℝ) {k1 k2 r i j : ℕ} (hi : i ≤ k1) (hj : j ≤ k2) :
    Gf x r (S x (k1 + 1 - i)) (S x (k1 - i)) (S x (k2 + 1 - j)) (S x (k2 - j)) = S x (k1 + k2 + r - i - j) := by
  have a := sg x (k1 - i) (r + 1)
  have b := sg x (k1 - i) r
  have c := sg x (k2 - j) (k1 - i + r)
  rw [show k1 + k2 + r - i - j = k2 - j + (k1 - i + r) by omega, c,
    show k1 - i + r + 1 = k1 - i + (r + 1) by omega, a, b, show k1 + 1 - i = k1 - i + 1 by omega,
    show k2 + 1 - j = k2 - j + 1 by omega]
  unfold Gf Fr
  ring
theorem Gf_lin (x : ℝ) (r : ℕ) (a b a' b' c d c' d' α β : ℝ) :
    Gf x r (a + α * b) (a' + α * b') (c + β * d) (c' + β * d')
      = Gf x r a a' c c' + β * Gf x r a a' d d' + α * Gf x r b b' c c' + α * β * Gf x r b b' d d' := by
  unfold Gf Fr
  ring
theorem Pf_pred (x : ℝ) {k : ℕ} (hk : 3 ≤ k) : Pf x (k - 1) = S x (k - 0) + x * S x (k - 3) := by
  unfold Pf
  rw [show k - 1 + 1 = k - 0 by omega, show k - 1 - 2 = k - 3 by omega]
theorem Pf_self (x : ℝ) {k : ℕ} (hk : 3 ≤ k) : Pf x k = S x (k + 1 - 0) + x * S x (k + 1 - 3) := by
  unfold Pf
  rw [show k + 1 - 3 = k - 2 by omega, Nat.sub_zero]
theorem Qf_pred (x : ℝ) {k : ℕ} (hk : 3 ≤ k) : Qf x (k - 1) = 0 + 2 * S x (k - 3) := by
  unfold Qf
  rw [show k - 1 - 2 = k - 3 by omega, zero_add]
theorem Qf_self (x : ℝ) {k : ℕ} (hk : 3 ≤ k) : Qf x k = 0 + 2 * S x (k + 1 - 3) := by
  unfold Qf
  rw [show k + 1 - 3 = k - 2 by omega, zero_add]
theorem Gf_zero (x : ℝ) (r : ℕ) (t t' : ℝ) : Gf x r 0 0 t t' = 0 ∧ Gf x r t t' 0 0 = 0 := by
  unfold Gf Fr
  constructor <;> ring
section
variable (x : ℝ) {k1 k2 r n : ℕ} (h1 : 3 ≤ k1) (h2 : 3 ≤ k2) (hn : n + 2 = k1 + k2 + r)
include h1 h2 hn
theorem Gf_PP : Gf x r (Pf x k1) (Pf x (k1 - 1)) (Pf x k2) (Pf x (k2 - 1))
    = S x (n + 2) + 2 * x * S x (n - 1) + x ^ 2 * S x (n - 4) := by
  rw [Pf_pred x h1, Pf_pred x h2, Pf_self x h1, Pf_self x h2, Gf_lin,
    gS x (i := 0) (j := 0) (by omega) (by omega), gS x (i := 0) (j := 3) (by omega) h2,
    gS x (i := 3) (j := 0) h1 (by omega), gS x (i := 3) (j := 3) h1 h2,
    show k1 + k2 + r - 0 - 0 = n + 2 by omega, show k1 + k2 + r - 0 - 3 = n - 1 by omega,
    show k1 + k2 + r - 3 - 0 = n - 1 by omega, show k1 + k2 + r - 3 - 3 = n - 4 by omega]
  ring
theorem Gf_QQ : Gf x r (Qf x k1) (Qf x (k1 - 1)) (Qf x k2) (Qf x (k2 - 1)) = 4 * S x (n - 4) := by
  rw [Qf_pred x h1, Qf_pred x h2, Qf_self x h1, Qf_self x h2, Gf_lin, gS x (i := 3) (j := 3) h1 h2,
    (Gf_zero x r _ _).1, (Gf_zero x r _ _).2, (Gf_zero x r _ _).1,
    show k1 + k2 + r - 3 - 3 = n - 4 by omega]
  ring
theorem Gf_PQ : Gf x r (Pf x k1) (Pf x (k1 - 1)) (Qf x k2) (Qf x (k2 - 1))
    = 2 * S x (n - 1) + 2 * x * S x (n - 4) := by
  rw [Pf_pred x h1, Qf_pred x h2, Pf_self x h1, Qf_self x h2, Gf_lin,
    (Gf_zero x r _ _).2, gS x (i := 0) (j := 3) (by omega) h2, (Gf_zero x r _ _).2, gS x (i := 3) (j := 3) h1 h2,
    show k1 + k2 + r - 0 - 3 = n - 1 by omega, show k1 + k2 + r - 3 - 3 = n - 4 by omega]
  ring
theorem Gf_QP : Gf x r (Qf x k1) (Qf x (k1 - 1)) (Pf x k2) (Pf x (k2 - 1))
    = 2 * S x (n - 1) + 2 * x * S x (n - 4) := by
  rw [Qf_pred x h1, Pf_pred x h2, Qf_self x h1, Pf_self x h2, Gf_lin,
    (Gf_zero x r _ _).1, (Gf_zero x r _ _).1, gS x (i := 3) (j := 0) h1 (by omega), gS x (i := 3) (j := 3) h1 h2,
    show k1 + k2 + r - 3 - 0 = n - 1 by omega, show k1 + k2 + r - 3 - 3 = n - 4 by omega]
  ring
end
theorem Gf_first {x : ℝ} (hx : 0 < x) (r : ℕ) {s s' t t' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : 0 ≤ t)
    (ht' : 0 ≤ t') : s * t * S x (r + 2) ≤ Gf x r s s' t t' := by
  unfold Gf Fr
  have a := mul_nonneg (mul_nonneg hs' ht) (S_nn hx (r + 1))
  have b := mul_nonneg (mul_nonneg hs ht') (S_nn hx (r + 1))
  have c := mul_nonneg (mul_nonneg hs' ht') (S_nn hx r)
  linarith
theorem Fr_mono {x H he hw hew s s' t t' g1 g1' g2 g2' : ℝ} (hx : 0 < x) (hH : 0 ≤ H) (he0 : 0 ≤ he)
    (hw0 : 0 ≤ hw) (hew0 : 0 ≤ hew) (m1 : x * he ≤ H) (m2 : x * hw ≤ H) (m3 : x * hew ≤ hw) (m4 : x * hew ≤ he)
    (s0 : 0 ≤ s) (s0' : 0 ≤ s') (t0 : 0 ≤ t) (t0' : 0 ≤ t') (a : s ≤ g1) (a' : s' + x * s ≤ g1' + x * g1)
    (b : t ≤ g2) (b' : t' + x * t ≤ g2' + x * g2) (p1 : 0 ≤ g1) (p1' : 0 ≤ g1') :
    Fr H he hw hew s s' t t' ≤ Fr H he hw hew g1 g1' g2 g2' := by
  have A : Fr H he hw hew s s' t t' ≤ (t * H + t' * hw) * g1 + (t * he + t' * hew) * g1' := by
    have := gl (x := x) (α := t * H + t' * hw) (β := t * he + t' * hew) (Aa := t * H + t' * hw)
      (Ab := t * he + t' * hew) (P1 := s) (P0 := s') (β0 := g1' + x * g1) (β1 := g1) le_rfl le_rfl s0 s0' a' a
      (add_nonneg (mul_nonneg t0 he0) (mul_nonneg t0' hew0))
      (by
        have p := mul_le_mul_of_nonneg_left m1 t0
        have q := mul_le_mul_of_nonneg_left m3 t0'
        linear_combination p + q)
    unfold Fr
    linear_combination this
  have B := gl (x := x) (α := g1 * H + g1' * he) (β := g1 * hw + g1' * hew) (Aa := g1 * H + g1' * he)
    (Ab := g1 * hw + g1' * hew) (P1 := t) (P0 := t') (β0 := g2' + x * g2) (β1 := g2) le_rfl le_rfl t0 t0' b' b
    (add_nonneg (mul_nonneg p1 hw0) (mul_nonneg p1' hew0))
    (by
      have p := mul_le_mul_of_nonneg_left m2 p1
      have q := mul_le_mul_of_nonneg_left m4 p1'
      linear_combination p + q)
  refine A.trans ?_
  unfold Fr
  linear_combination B
theorem Fr_ring {H he hw hew R0 R1 R2 s s' t t' : ℝ} (a : H ≤ R0) (b : he ≤ R1) (c : hw ≤ R1) (d : hew ≤ R2)
    (s0 : 0 ≤ s) (s0' : 0 ≤ s') (t0 : 0 ≤ t) (t0' : 0 ≤ t') :
    Fr H he hw hew s s' t t' ≤ Fr R0 R1 R1 R2 s s' t t' := by
  unfold Fr
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (mul_nonneg s0 t0))
    (mul_le_mul_of_nonneg_left b (mul_nonneg s0' t0))) (mul_le_mul_of_nonneg_left c (mul_nonneg s0 t0')))
    (mul_le_mul_of_nonneg_left d (mul_nonneg s0' t0'))
theorem Fr_nn {H he hw hew s s' t t' : ℝ} (a : 0 ≤ H) (b : 0 ≤ he) (c : 0 ≤ hw) (d : 0 ≤ hew)
    (s0 : 0 ≤ s) (s0' : 0 ≤ s') (t0 : 0 ≤ t) (t0' : 0 ≤ t') : 0 ≤ Fr H he hw hew s s' t t' := by
  unfold Fr
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg s0 t0) a) (mul_nonneg (mul_nonneg s0' t0) b))
    (mul_nonneg (mul_nonneg s0 t0') c)) (mul_nonneg (mul_nonneg s0' t0') d)
def Kf (x c : ℝ) (a b d : ℕ) : ℝ :=
  x * (((S x (a + 3) + x * S x a) * (S x (b + 4) + x * S x (b + 1))
      + (S x (a + 4) + x * S x (a + 1)) * (S x (b + 3) + x * S x b)) * S x (d + 1)
    + (S x (a + 3) + x * S x a) * (S x (b + 3) + x * S x b) * S x d)
  - c * (S x (a + b + d + 3) + x * S x (a + b + d))
theorem Kf_all {x c : ℝ} (hx : 0 < x)
    (p000 : 0 ≤ Kf x c 0 0 0) (p100 : 0 ≤ Kf x c 1 0 0) (p020 : 0 ≤ Kf x c 0 2 0) (p120 : 0 ≤ Kf x c 1 2 0)
    (p030 : 0 ≤ Kf x c 0 3 0) (p130 : 0 ≤ Kf x c 1 3 0) (p010 : 0 ≤ Kf x c 0 1 0) (p210 : 0 ≤ Kf x c 2 1 0)
    (p310 : 0 ≤ Kf x c 3 1 0) (p001 : 0 ≤ Kf x c 0 0 1) (p002 : 0 ≤ Kf x c 0 0 2) (p011 : 0 ≤ Kf x c 0 1 1)
    (p012 : 0 ≤ Kf x c 0 1 2) (p101 : 0 ≤ Kf x c 1 0 1) (p102 : 0 ≤ Kf x c 1 0 2) (p111 : 0 ≤ Kf x c 1 1 1)
    (p112 : 0 ≤ Kf x c 1 1 2) (a b d : ℕ) (hne : ¬(a = 1 ∧ b = 1 ∧ d = 0)) : 0 ≤ Kf x c a b d := by
  have ra : ∀ b d, Rc x (fun a => Kf x c a b d) := by
    intro b d
    have s3 : Rc x (fun a => S x (a + 3)) := rS 3 (fun n => by omega)
    have s0 : Rc x (fun a => S x a) := rS 0 (fun n => by omega)
    have s4 : Rc x (fun a => S x (a + 4)) := rS 4 (fun n => by omega)
    have s1 : Rc x (fun a => S x (a + 1)) := rS 1 (fun n => by omega)
    have t1 : Rc x (fun a => S x (a + b + d + 3)) := rS (b + d + 3) (fun n => by omega)
    have t2 : Rc x (fun a => S x (a + b + d)) := rS (b + d) (fun n => by omega)
    have D := s3.add (s0.cm x)
    have P := s4.add (s1.cm x)
    exact ((((D.mc _).add (P.mc _)).mc _ |>.add ((D.mc _).mc _)).cm x).sub ((t1.add (t2.cm x)).cm c)
  have rb : ∀ a d, Rc x (fun b => Kf x c a b d) := by
    intro a d
    have s3 : Rc x (fun b => S x (b + 3)) := rS 3 (fun n => by omega)
    have s0 : Rc x (fun b => S x b) := rS 0 (fun n => by omega)
    have s4 : Rc x (fun b => S x (b + 4)) := rS 4 (fun n => by omega)
    have s1 : Rc x (fun b => S x (b + 1)) := rS 1 (fun n => by omega)
    have t1 : Rc x (fun b => S x (a + b + d + 3)) := rS (a + d + 3) (fun n => by omega)
    have t2 : Rc x (fun b => S x (a + b + d)) := rS (a + d) (fun n => by omega)
    have D := s3.add (s0.cm x)
    have P := s4.add (s1.cm x)
    exact ((((P.cm _).add (D.cm _)).mc _ |>.add ((D.cm _).mc _)).cm x).sub ((t1.add (t2.cm x)).cm c)
  have rd : ∀ a b, Rc x (fun d => Kf x c a b d) := by
    intro a b
    have s1 : Rc x (fun d => S x (d + 1)) := rS 1 (fun n => by omega)
    have s0 : Rc x (fun d => S x d) := rS 0 (fun n => by omega)
    have t1 : Rc x (fun d => S x (a + b + d + 3)) := rS (a + b + 3) (fun n => by omega)
    have t2 : Rc x (fun d => S x (a + b + d)) := rS (a + b) (fun n => by omega)
    exact (((s1.cm _).add (s0.cm _)).cm x).sub ((t1.add (t2.cm x)).cm c)
  have pos : ∀ a b d, 0 ≤ Kf x c a b (d + 1) := by
    refine rc3 hx (fun a b d => Kf x c a b (d + 1)) (fun b d => ra b (d + 1)) (fun a d => rb a (d + 1))
      (fun a b n => rd a b (n + 1)) (fun a b d ha hb hd => ?_)
    have ea : a = 0 ∨ a = 1 := by omega
    have eb : b = 0 ∨ b = 1 := by omega
    have ed : d = 0 ∨ d = 1 := by omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ed with rfl | rfl <;> assumption
  rcases d with _ | d
  swap
  · exact pos a b d
  rcases b with _ | _ | b
  · exact rc_nn hx (ra 0 0) p000 p100 a
  · rcases a with _ | _ | a
    · exact p010
    · exact (hne ⟨rfl, rfl, rfl⟩).elim
    · exact rc_nn hx (f := fun n => Kf x c (n + 2) 1 0) (fun n => ra 1 0 (n + 2)) p210 p310 a
  · have q0 := rc_nn hx (f := fun n => Kf x c 0 (n + 2) 0) (fun n => rb 0 0 (n + 2)) p020 p030 b
    have q1 := rc_nn hx (f := fun n => Kf x c 1 (n + 2) 0) (fun n => rb 1 0 (n + 2)) p120 p130 b
    exact rc_nn hx (ra (b + 2) 0) q0 q1 a
theorem Kf_lo {x : ℝ} (hx : 0 < x) (a b d : ℕ) (hne : ¬(a = 1 ∧ b = 1 ∧ d = 0)) : 0 ≤ Kf x (x ^ 2) a b d := by
  have h1 := pow_nonneg hx.le 1
  have h2 := pow_nonneg hx.le 2
  have h3 := pow_nonneg hx.le 3
  have h4 := pow_nonneg hx.le 4
  have h5 := pow_nonneg hx.le 5
  have h6 := pow_nonneg hx.le 6
  have h7 := pow_nonneg hx.le 7
  have h8 := pow_nonneg hx.le 8
  refine Kf_all hx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b d hne
  all_goals
    norm_num [Kf, S, S_two, S_three, s4, s5, s6, s7]
    linarith
theorem Kf_hi {x : ℝ} (hx : 2 ≤ x) (a b d : ℕ) (hne : ¬(a = 1 ∧ b = 1 ∧ d = 0)) : 0 ≤ Kf x 4 a b d := by
  have hx0 : 0 < x := by linarith
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 2 := ⟨x - 2, by linarith, by ring⟩
  have h1 := pow_nonneg hy 1
  have h2 := pow_nonneg hy 2
  have h3 := pow_nonneg hy 3
  have h4 := pow_nonneg hy 4
  have h5 := pow_nonneg hy 5
  have h6 := pow_nonneg hy 6
  have h7 := pow_nonneg hy 7
  have h8 := pow_nonneg hy 8
  refine Kf_all hx0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b d hne
  all_goals
    norm_num [Kf, S, S_two, S_three, s4, s5, s6, s7]
    linarith
theorem cornerA {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 4 ≤ m) :
    Fr (S x (m + 2) + zp x m) (S x (m + 1)) (S x (m + 1)) (S x m) (S x 5) (Pf x 5 - x * S x 5) (Pf x 4) (Pf x 3)
      + g2 m * (4 * Pf x 4) ≤ ttU (m + 6) x + zp x m * ttU 6 x + g2 m * twB 3 3 6 x := by
  have ha : 0 ≤ S x m := S_nn hx _
  have hb : 0 ≤ S x (m + 1) := S_nn hx _
  have e2 : S x (m + 2) = x * S x (m + 1) + S x m := S_rec x m
  have e3 : S x (m + 3) = x * S x (m + 2) + S x (m + 1) := S_rec x (m + 1)
  have e4 : S x (m + 4) = x * S x (m + 3) + S x (m + 2) := S_rec x (m + 2)
  have e5 : S x (m + 5) = x * S x (m + 4) + S x (m + 3) := S_rec x (m + 3)
  have e6 : S x (m + 6) = x * S x (m + 5) + S x (m + 4) := S_rec x (m + 4)
  have e7 : S x (m + 7) = x * S x (m + 6) + S x (m + 5) := S_rec x (m + 5)
  have e8 : S x (m + 8) = x * S x (m + 7) + S x (m + 6) := S_rec x (m + 6)
  have f : f2 m = 0 ∨ f2 m = 2 := by unfold f2; split_ifs <;> simp
  have g : g2 m = 0 ∨ g2 m = 2 := by unfold g2; split_ifs <;> simp
  have B6 : twB 3 3 6 x = 4 * S x 5 + 4 * x * S x 2 := by
    rw [twB33_eq]; unfold A4
    rw [show 6 + 2 - 3 - 3 = 2 by omega, show 6 + 2 - 3 = 5 by omega]
    ring
  have tt : ∀ c : ℝ, (∀ n, ttU n x = S x (n + 2) + 2 * x * S x (n - 1) + c * S x (n - 4)) → 0 ≤ (ttU (m + 6) x + zp x m * ttU 6 x + g2 m * twB 3 3 6 x) - (Fr (S x (m + 2) + zp x m) (S x (m + 1)) (S x (m + 1)) (S x m) (S x 5) (Pf x 5 - x * S x 5) (Pf x 4) (Pf x 3) + g2 m * (4 * Pf x 4)) →
      _ := fun _ _ h => sub_nonneg.1 h
  by_cases h : x ≤ 2
  · have hU : ∀ n, ttU n x = S x (n + 2) + 2 * x * S x (n - 1) + 0 * S x (n - 4) := by
      intro n; unfold ttU ttM; rw [if_pos h]; ring
    refine tt 0 hU ?_
    rw [hU, hU, B6]
    unfold zp Fr Pf
    rw [show m + 6 + 2 = m + 8 by omega, show m + 6 - 1 = m + 5 by omega, show m + 6 - 4 = m + 2 by omega, e8, e7, e6,
      e5, e4, e3, e2]
    have h1 := mul_nonneg (pow_nonneg hx.le 1) ha
    have h2 := mul_nonneg (pow_nonneg hx.le 2) ha
    have h3 := mul_nonneg (pow_nonneg hx.le 3) ha
    have h4 := mul_nonneg (pow_nonneg hx.le 4) ha
    have h5 := mul_nonneg (pow_nonneg hx.le 5) ha
    have h6 := mul_nonneg (pow_nonneg hx.le 6) ha
    have k1 := mul_nonneg (pow_nonneg hx.le 1) hb
    have k2 := mul_nonneg (pow_nonneg hx.le 2) hb
    have k3 := mul_nonneg (pow_nonneg hx.le 3) hb
    have k4 := mul_nonneg (pow_nonneg hx.le 4) hb
    have k5 := mul_nonneg (pow_nonneg hx.le 5) hb
    have p2 := pow_nonneg hx.le 2
    have p4 := pow_nonneg hx.le 4
    have p6 := pow_nonneg hx.le 6
    have p8 := pow_nonneg hx.le 8
    rcases f with f | f <;> rcases g with g | g <;> rw [f, g] <;>
      norm_num [S, S_two, S_three, s4, s5, s6, s7, s8] <;> linarith
  · have h2x : 2 ≤ x := le_of_lt (not_le.1 h)
    have hU : ∀ n, ttU n x = S x (n + 2) + 2 * x * S x (n - 1) + (x ^ 2 - 4) * S x (n - 4) := by
      intro n; unfold ttU ttD ttM; rw [if_neg h]
    refine tt _ hU ?_
    rw [hU, hU, B6]
    unfold zp Fr Pf
    rw [show m + 6 + 2 = m + 8 by omega, show m + 6 - 1 = m + 5 by omega, show m + 6 - 4 = m + 2 by omega, e8, e7, e6,
      e5, e4, e3, e2]
    obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 2 := ⟨x - 2, by linarith, by ring⟩
    generalize S (y + 2) m = a at ha ⊢
    generalize S (y + 2) (m + 1) = b at hb ⊢
    have h1 := mul_nonneg (pow_nonneg hy 1) ha
    have h2 := mul_nonneg (pow_nonneg hy 2) ha
    have h3 := mul_nonneg (pow_nonneg hy 3) ha
    have h4 := mul_nonneg (pow_nonneg hy 4) ha
    have h5 := mul_nonneg (pow_nonneg hy 5) ha
    have h6 := mul_nonneg (pow_nonneg hy 6) ha
    have k1 := mul_nonneg (pow_nonneg hy 1) hb
    have k2 := mul_nonneg (pow_nonneg hy 2) hb
    have k3 := mul_nonneg (pow_nonneg hy 3) hb
    have k4 := mul_nonneg (pow_nonneg hy 4) hb
    have k5 := mul_nonneg (pow_nonneg hy 5) hb
    have p1 := pow_nonneg hy 1
    have p2 := pow_nonneg hy 2
    have p3 := pow_nonneg hy 3
    have p4 := pow_nonneg hy 4
    have p5 := pow_nonneg hy 5
    have p6 := pow_nonneg hy 6
    have p7 := pow_nonneg hy 7
    have p8 := pow_nonneg hy 8
    rcases f with f | f <;> rcases g with g | g <;> rw [f, g] <;>
      norm_num [S, S_two, S_three, s4, s5, s6, s7, s8] <;> linarith
theorem cornerB {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 4 ≤ m) :
    (Pf x 4 * Pf x 4 - 4) * (S x (m + 2) + S x m + 2 * (om m).re) + 2 * (Pf x 4 * Pf x 3) * S x (m + 1)
      + Pf x 3 * Pf x 3 * S x m + g2 m * (4 * Pf x 4)
      ≤ ttU (m + 6) x + zp x m * ttU 6 x + g2 m * twB 3 3 6 x := by
  have ha : 0 ≤ S x m := S_nn hx _
  have hb : 0 ≤ S x (m + 1) := S_nn hx _
  have e2 : S x (m + 2) = x * S x (m + 1) + S x m := S_rec x m
  have e3 : S x (m + 3) = x * S x (m + 2) + S x (m + 1) := S_rec x (m + 1)
  have e4 : S x (m + 4) = x * S x (m + 3) + S x (m + 2) := S_rec x (m + 2)
  have e5 : S x (m + 5) = x * S x (m + 4) + S x (m + 3) := S_rec x (m + 3)
  have e6 : S x (m + 6) = x * S x (m + 5) + S x (m + 4) := S_rec x (m + 4)
  have e7 : S x (m + 7) = x * S x (m + 6) + S x (m + 5) := S_rec x (m + 5)
  have e8 : S x (m + 8) = x * S x (m + 7) + S x (m + 6) := S_rec x (m + 6)
  have cases : (f2 m = 0 ∧ g2 m = 0 ∧ (om m).re = -1 ∧ 1 ≤ S x m) ∨ (f2 m = 0 ∧ g2 m = 2 ∧ (om m).re = 0) ∨
      (f2 m = 2 ∧ g2 m = 0 ∧ (om m).re = 1) := by
    have o := om_cases m
    have c : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases c with c | c | c | c
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · unfold f2; rw [if_neg (by omega)]
      · unfold g2; rw [if_neg (by omega)]
      · rw [o, if_pos c]; simp
      · have := S_even hx (m / 2)
        rwa [show 2 * (m / 2) = m by omega] at this
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · unfold f2; rw [if_neg (by omega)]
      · unfold g2; rw [if_pos (by omega)]
      · rw [o, if_neg (by omega), if_pos c]; simp
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · unfold f2; rw [if_pos c]
      · unfold g2; rw [if_neg (by omega)]
      · rw [o, if_neg (by omega), if_neg (by omega), if_pos c]; simp
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · unfold f2; rw [if_neg (by omega)]
      · unfold g2; rw [if_pos (by omega)]
      · rw [o, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have B6 : twB 3 3 6 x = 4 * S x 5 + 4 * x * S x 2 := by
    rw [twB33_eq]; unfold A4
    rw [show 6 + 2 - 3 - 3 = 2 by omega, show 6 + 2 - 3 = 5 by omega]
    ring
  rw [← sub_nonneg]
  by_cases h : x ≤ 2
  · have hU : ∀ n, ttU n x = S x (n + 2) + 2 * x * S x (n - 1) + 0 * S x (n - 4) := by
      intro n; unfold ttU ttM; rw [if_pos h]; ring
    rw [hU, hU, B6]
    unfold zp Pf
    rw [show m + 6 + 2 = m + 8 by omega, show m + 6 - 1 = m + 5 by omega, show m + 6 - 4 = m + 2 by omega, e8, e7, e6,
      e5, e4, e3, e2]
    have h4x : 0 ≤ x * (4 - x ^ 2) := mul_nonneg hx.le (by nlinarith)
    have q := mul_nonneg h4x hb
    have h1 := mul_nonneg (pow_nonneg hx.le 1) ha
    have h2 := mul_nonneg (pow_nonneg hx.le 2) ha
    have h3 := mul_nonneg (pow_nonneg hx.le 3) ha
    have h4 := mul_nonneg (pow_nonneg hx.le 4) ha
    have h5 := mul_nonneg (pow_nonneg hx.le 5) ha
    have h6 := mul_nonneg (pow_nonneg hx.le 6) ha
    have k1 := mul_nonneg (pow_nonneg hx.le 1) hb
    have p2 := pow_nonneg hx.le 2
    have p4 := pow_nonneg hx.le 4
    have p6 := pow_nonneg hx.le 6
    have p8 := pow_nonneg hx.le 8
    rcases cases with ⟨f, g, o, one⟩ | ⟨f, g, o⟩ | ⟨f, g, o⟩
    · have w := mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 9 + x ^ 4 by linarith)
      rw [f, g, o]
      norm_num [S, S_two, S_three, s4, s5, s6, s7, s8]
      linarith
    all_goals
      rw [f, g, o]
      norm_num [S, S_two, S_three, s4, s5, s6, s7, s8]
      linarith
  · have h2x : 2 ≤ x := le_of_lt (not_le.1 h)
    have hU : ∀ n, ttU n x = S x (n + 2) + 2 * x * S x (n - 1) + (x ^ 2 - 4) * S x (n - 4) := by
      intro n; unfold ttU ttD ttM; rw [if_neg h]
    rw [hU, hU, B6]
    unfold zp Pf
    rw [show m + 6 + 2 = m + 8 by omega, show m + 6 - 1 = m + 5 by omega, show m + 6 - 4 = m + 2 by omega, e8, e7, e6,
      e5, e4, e3, e2]
    have one : f2 m = 0 → g2 m = 0 → (om m).re = -1 → 1 ≤ S x m := by
      intro _ _ o
      rcases cases with ⟨_, _, _, one⟩ | ⟨_, _, o'⟩ | ⟨_, _, o'⟩
      · exact one
      · rw [o'] at o; norm_num at o
      · rw [o'] at o; norm_num at o
    obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y + 2 := ⟨x - 2, by linarith, by ring⟩
    generalize S (y + 2) m = a at ha one ⊢
    generalize S (y + 2) (m + 1) = b at hb ⊢
    have h1 := mul_nonneg (pow_nonneg hy 1) ha
    have h2 := mul_nonneg (pow_nonneg hy 2) ha
    have h3 := mul_nonneg (pow_nonneg hy 3) ha
    have h4 := mul_nonneg (pow_nonneg hy 4) ha
    have h5 := mul_nonneg (pow_nonneg hy 5) ha
    have h6 := mul_nonneg (pow_nonneg hy 6) ha
    have k1 := mul_nonneg (pow_nonneg hy 1) hb
    have k2 := mul_nonneg (pow_nonneg hy 2) hb
    have k3 := mul_nonneg (pow_nonneg hy 3) hb
    have p1 := pow_nonneg hy 1
    have p2 := pow_nonneg hy 2
    have p3 := pow_nonneg hy 3
    have p4 := pow_nonneg hy 4
    have p5 := pow_nonneg hy 5
    have p6 := pow_nonneg hy 6
    have p7 := pow_nonneg hy 7
    have p8 := pow_nonneg hy 8
    rcases cases with ⟨f, g, o, _⟩ | ⟨f, g, o⟩ | ⟨f, g, o⟩ <;> rw [f, g, o] <;>
      norm_num [S, S_two, S_three, s4, s5, s6, s7, s8] <;> linarith
def Side (x : ℝ) (k : ℕ) (y y' u u' : ℝ) : Prop :=
  3 ≤ k ∧ 0 ≤ y ∧ 0 ≤ y' ∧ 0 ≤ u ∧ 0 ≤ u' ∧ y ≤ Pf x k ∧ y' + x * y ≤ Pf x (k + 1) ∧ u ≤ Qf x k ∧
    u' + x * u ≤ Qf x (k + 1) ∧ (k = 4 → (u = 0 ∧ y ≤ S x 5) ∨ u = 2)
set_option maxHeartbeats 1000000 in
theorem bounds {x : ℝ} (hx : 0 < x) {m k1 k2 r n : ℕ} (hm : 4 ≤ m) (hr : m ≤ r) (hn : n + 2 = k1 + k2 + r)
    {y1 y1' u1 u1' y2 y2' u2 u2' H Hi he hw hew : ℝ} (A : Side x k1 y1 y1' u1 u1') (B : Side x k2 y2 y2' u2 u2')
    (H0 : 0 ≤ H) (HU : H ≤ S x (r + 2) + zp x m * S x (r + 2 - m)) (HI : |Hi| ≤ g2 m * S x (r + 2 - m))
    (e0 : 0 ≤ he) (w0 : 0 ≤ hw) (ew0 : 0 ≤ hew) (eU : he ≤ S x (r + 1)) (wU : hw ≤ S x (r + 1))
    (ewU : hew ≤ S x r) (m1 : x * he ≤ H) (m2 : x * hw ≤ H) (m3 : x * hew ≤ hw) (m4 : x * hew ≤ he)
    (ex : r = m → H = S x (m + 2) + S x m + 2 * (om m).re) :
    |Fr H he hw hew y1 y1' y2 y2' - Fr H he hw hew u1 u1' u2 u2' + (u1 * y2 + y1 * u2) * Hi| ≤ t3A m n x ∧
    |-(Fr H he hw hew u1 u1' y2 y2') - Fr H he hw hew y1 y1' u2 u2' + (y1 * y2 - u1 * u2) * Hi| ≤ t3B m n x := by
  obtain ⟨h1, y10, y10', u10, u10', yU1, yS1, uU1, uS1, c1⟩ := A
  obtain ⟨h2, y20, y20', u20, u20', yU2, yS2, uU2, uS2, c2⟩ := B
  obtain ⟨r', hr'⟩ : ∃ r', r = m + r' := ⟨r - m, by omega⟩
  have hnm : n - m + 2 = k1 + k2 + r' := by omega
  have er : r + 2 - m = r' + 2 := by omega
  set z := zp x m with hz
  set g := g2 m with hg
  have z0 : 0 ≤ z := zp_nn hx m
  have g0 : 0 ≤ g := g2_nn m
  have s0 : 0 ≤ S x (r' + 2) := S_nn hx _
  rw [er] at HU HI
  have P1 := Pf_nn hx k1
  have P2 := Pf_nn hx k2
  have P1' := Pf_nn hx (k1 - 1)
  have P2' := Pf_nn hx (k2 - 1)
  have Q1 := Qf_nn hx k1
  have Q2 := Qf_nn hx k2
  have Q1' := Qf_nn hx (k1 - 1)
  have Q2' := Qf_nn hx (k2 - 1)
  have R0 : H ≤ S x (r + 2) + z * S x (r' + 2) := HU
  have ext : ∀ s s' t t' a a' b b' : ℝ, 0 ≤ s → 0 ≤ s' → 0 ≤ t → 0 ≤ t' → s ≤ a → s' + x * s ≤ a' + x * a →
      t ≤ b → t' + x * t ≤ b' + x * b → 0 ≤ a → 0 ≤ a' → 0 ≤ b → 0 ≤ b' →
      Fr H he hw hew s s' t t' ≤ Gf x r a a' b b' + z * (a * b * S x (r' + 2)) := by
    intro s s' t t' a a' b b' p1 p2 p3 p4 q1 q2 q3 q4 q5 q6 q7 q8
    refine (Fr_mono hx H0 e0 w0 ew0 m1 m2 m3 m4 p1 p2 p3 p4 q1 q2 q3 q4 q5 q6).trans ?_
    refine (Fr_ring R0 eU wU ewU q5 q6 q7 q8).trans (le_of_eq ?_)
    unfold Gf Fr
    ring
  have yr1 : y1' + x * y1 ≤ Pf x (k1 - 1) + x * Pf x k1 := yS1.trans (Pf_rec x h1).le
  have yr2 : y2' + x * y2 ≤ Pf x (k2 - 1) + x * Pf x k2 := yS2.trans (Pf_rec x h2).le
  have ur1 : u1' + x * u1 ≤ Qf x (k1 - 1) + x * Qf x k1 := uS1.trans (Qf_rec x h1).le
  have ur2 : u2' + x * u2 ≤ Qf x (k2 - 1) + x * Qf x k2 := uS2.trans (Qf_rec x h2).le
  have yy := ext _ _ _ _ _ _ _ _ y10 y10' y20 y20' yU1 yr1 yU2 yr2 P1 P1' P2 P2'
  have uu := ext _ _ _ _ _ _ _ _ u10 u10' u20 u20' uU1 ur1 uU2 ur2 Q1 Q1' Q2 Q2'
  have uy := ext _ _ _ _ _ _ _ _ u10 u10' y20 y20' uU1 ur1 yU2 yr2 Q1 Q1' P2 P2'
  have yu := ext _ _ _ _ _ _ _ _ y10 y10' u20 u20' yU1 yr1 uU2 ur2 P1 P1' Q2 Q2'
  rw [Gf_PP x h1 h2 hn] at yy
  rw [Gf_QQ x h1 h2 hn] at uu
  rw [Gf_QP x h1 h2 hn] at uy
  rw [Gf_PQ x h1 h2 hn] at yu
  have nn : ∀ s s' t t' : ℝ, 0 ≤ s → 0 ≤ s' → 0 ≤ t → 0 ≤ t' → 0 ≤ Fr H he hw hew s s' t t' :=
    fun _ _ _ _ a b c d => Fr_nn H0 e0 w0 ew0 a b c d
  have n1 := nn _ _ _ _ y10 y10' y20 y20'
  have n2 := nn _ _ _ _ u10 u10' u20 u20'
  have n3 := nn _ _ _ _ u10 u10' y20 y20'
  have n4 := nn _ _ _ _ y10 y10' u20 u20'
  have PQ := Gf_first hx r' P1 P1' Q2 Q2'
  have QP := Gf_first hx r' Q1 Q1' P2 P2'
  have QQ := Gf_first hx r' Q1 Q1' Q2 Q2'
  rw [Gf_PQ x h1 h2 hnm] at PQ
  rw [Gf_QP x h1 h2 hnm] at QP
  rw [Gf_QQ x h1 h2 hnm] at QQ
  have Bm : ∀ j, twB 3 3 j x = 4 * S x (j - 1) + 4 * x * S x (j - 4) := by
    intro j
    rw [twB33_eq]; unfold A4
    rw [show j + 2 - 3 - 3 = j - 4 by omega, show j + 2 - 3 = j - 1 by omega]
    ring
  have PQB : (Pf x k1 * Qf x k2 + Qf x k1 * Pf x k2) * S x (r' + 2) ≤ twB 3 3 (n - m) x := by
    rw [Bm]; linear_combination PQ + QP
  have mixed : |u1 * y2 + y1 * u2| * |Hi| ≤ g * twB 3 3 (n - m) x := by
    have a : u1 * y2 + y1 * u2 ≤ Pf x k1 * Qf x k2 + Qf x k1 * Pf x k2 := by
      have p := mul_le_mul uU1 yU2 y20 Q1
      have q := mul_le_mul yU1 uU2 u20 P1
      linarith
    rw [abs_of_nonneg (add_nonneg (mul_nonneg u10 y20) (mul_nonneg y10 u20))]
    refine (mul_le_mul a HI (abs_nonneg _) (add_nonneg (mul_nonneg P1 Q2) (mul_nonneg Q1 P2))).trans ?_
    have := mul_le_mul_of_nonneg_left PQB g0
    linear_combination this
  have mixed' := abs_le.1 ((abs_mul (u1 * y2 + y1 * u2) Hi).le.trans mixed)
  set c : ℝ := if x ≤ 2 then x ^ 2 else 4 with hc
  have U : ∀ j, ttU j x = S x (j + 2) + 2 * x * S x (j - 1) + (x ^ 2 - c) * S x (j - 4) := by
    intro j
    unfold ttU ttD ttM
    by_cases h : x ≤ 2
    · rw [if_pos h, hc, if_pos h]; ring
    · rw [if_neg h, hc, if_neg h]
  have m3' : m ≠ 3 := by omega
  have corner : ∀ a b d : ℕ, k1 = a + 3 → k2 = b + 3 → r' = d → ¬(a = 1 ∧ b = 1 ∧ d = 0) →
      0 ≤ x * ((Pf x (k1 - 1) * Pf x k2 + Pf x k1 * Pf x (k2 - 1)) * S x (r' + 1)
            + Pf x (k1 - 1) * Pf x (k2 - 1) * S x r')
          - c * (S x (a + b + d + 3) + x * S x (a + b + d)) := by
    intro a b d ea eb ed hne
    have k : 0 ≤ Kf x c a b d := by
      rw [hc]
      split_ifs with h
      · exact Kf_lo hx a b d hne
      · exact Kf_hi (le_of_lt (not_le.1 h)) a b d hne
    have e1 : Pf x (k1 - 1) = S x (a + 3) + x * S x a := by
      unfold Pf; rw [show k1 - 1 + 1 = a + 3 by omega, show k1 - 1 - 2 = a by omega]
    have e2 : Pf x (k2 - 1) = S x (b + 3) + x * S x b := by
      unfold Pf; rw [show k2 - 1 + 1 = b + 3 by omega, show k2 - 1 - 2 = b by omega]
    have e3 : Pf x k1 = S x (a + 4) + x * S x (a + 1) := by
      unfold Pf; rw [show k1 + 1 = a + 4 by omega, show k1 - 2 = a + 1 by omega]
    have e4 : Pf x k2 = S x (b + 4) + x * S x (b + 1) := by
      unfold Pf; rw [show k2 + 1 = b + 4 by omega, show k2 - 2 = b + 1 by omega]
    rw [e1, e2, e3, e4, ed]
    exact k
  have E0 : 0 ≤ (Pf x (k1 - 1) * Pf x k2 + Pf x k1 * Pf x (k2 - 1)) * S x (r' + 1)
      + Pf x (k1 - 1) * Pf x (k2 - 1) * S x r' :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg P1' P2) (mul_nonneg P1 P2')) (S_nn hx _))
      (mul_nonneg (mul_nonneg P1' P2') (S_nn hx _))
  have split' : Pf x k1 * Pf x k2 * S x (r' + 2) + ((Pf x (k1 - 1) * Pf x k2 + Pf x k1 * Pf x (k2 - 1)) * S x (r' + 1)
      + Pf x (k1 - 1) * Pf x (k2 - 1) * S x r') = ttU (n - m) x + c * S x (n - m - 4) := by
    have a := Gf_PP x h1 h2 hnm
    unfold Gf Fr at a
    rw [U]
    linear_combination a
  have excl : (k1 = 4 → k2 = 4 → r' ≠ 0) → c * S x (n - m - 4) ≤
      (Pf x (k1 - 1) * Pf x k2 + Pf x k1 * Pf x (k2 - 1)) * S x (r' + 1) + Pf x (k1 - 1) * Pf x (k2 - 1) * S x r' ∧
      c * (S x (n - 4) + z * S x (n - m - 4)) ≤ z * ((Pf x (k1 - 1) * Pf x k2 + Pf x k1 * Pf x (k2 - 1)) * S x (r' + 1)
        + Pf x (k1 - 1) * Pf x (k2 - 1) * S x r') := by
    intro hne
    obtain ⟨a, ha⟩ : ∃ a, k1 = a + 3 := ⟨k1 - 3, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, k2 = b + 3 := ⟨k2 - 3, by omega⟩
    have k := corner a b r' ha hb rfl (by
      rintro ⟨p, q, s⟩
      exact hne (by omega) (by omega) s)
    rw [show a + b + r' = n - m - 4 by omega] at k
    set K := n - m - 4 with hK
    set E := (Pf x (k1 - 1) * Pf x k2 + Pf x k1 * Pf x (k2 - 1)) * S x (r' + 1)
      + Pf x (k1 - 1) * Pf x (k2 - 1) * S x r'
    have c0 : 0 ≤ c := by
      rw [hc]; split_ifs
      · exact sq_nonneg x
      · norm_num
    have sK := S_nn hx K
    have sK3 := S_nn hx (K + 3)
    constructor
    · refine le_of_mul_le_mul_left ?_ hx
      have := mul_nonneg c0 sK3
      linarith
    · have eK : n - 4 = m + K := by omega
      have add : x * S x (m + K) ≤ S x m * S x (K + 3) := by
        have e := S_add x (m - 2) K
        rw [show m - 2 + K + 2 = m + K by omega, show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at e
        have f : x * S x (m - 1) ≤ S x m := by
          have := BicLeaf.xS hx (show 1 ≤ m - 1 by omega)
          rwa [show m - 1 + 1 = m by omega] at this
        have p := mul_le_mul_of_nonneg_right f (S_nn hx (K + 1))
        rw [e, show K + 3 = (K + 1) + 2 by omega, S_rec x (K + 1), show K + 1 + 1 = K + 2 by omega]
        linear_combination p
      have mz : S x m ≤ z := zp_ge x m
      have a1 := mul_le_mul_of_nonneg_right mz sK3
      have a2 := mul_le_mul_of_nonneg_left (add.trans a1) c0
      have a3 := mul_le_mul_of_nonneg_left k z0
      rw [eK]
      refine le_of_mul_le_mul_left ?_ hx
      linear_combination a2 + a3
  have first : Pf x k1 * Pf x k2 * S x (r' + 2) ≤ ttU (n - m) x ∨ (k1 = 4 ∧ k2 = 4 ∧ r' = 0) := by
    by_cases h : k1 = 4 → k2 = 4 → r' ≠ 0
    · exact Or.inl (by linarith [(excl h).1])
    · refine Or.inr ?_
      by_contra h'
      exact h (fun a b c => h' ⟨a, b, c⟩)
  have first' : Pf x k1 * Pf x k2 * S x (r' + 2) ≤ ttU (n - m) x := by
    rcases first with h | ⟨a, b, d⟩
    · exact h
    have U6 : ttU (n - m) x = ttU 6 x := by rw [show n - m = 6 by omega]
    have c4 : c ≤ Pf x 3 * Pf x 3 := by
      have e : Pf x 3 = x ^ 2 + 1 := by
        unfold Pf; norm_num [S, S_two, S_three, s4]; ring
      rw [e, hc]
      split_ifs with h
      · nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
      · nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 h)) hx.le]
    have s := split'
    rw [show n - m - 4 = 2 by omega, d, a, b, show (4 : ℕ) - 1 = 3 from rfl] at s
    rw [U6] at s ⊢
    rw [a, b, d]
    have e0' : S x 0 = 1 := by simp [S]
    have e1' : S x (0 + 1) = 0 := by simp [S]
    rw [e0', e1', S_two] at s
    rw [show (0 : ℕ) + 2 = 2 from rfl, S_two]
    linarith
  have upper : Fr H he hw hew y1 y1' y2 y2' - Fr H he hw hew u1 u1' u2 u2' + (u1 * y2 + y1 * u2) * Hi
      ≤ ttU n x + z * ttU (n - m) x + g * twB 3 3 (n - m) x := by
    by_cases h : k1 = 4 → k2 = 4 → r' ≠ 0
    · have e := (excl h).2
      have s := split'
      have zs := congrArg (fun v => z * v) s
      have uy' := U n
      linarith [mixed'.2]
    have h4 : k1 = 4 ∧ k2 = 4 ∧ r' = 0 := by
      by_contra h'
      exact h (fun a b c => h' ⟨a, b, c⟩)
    obtain ⟨a, b, d⟩ := h4
    have erm : r = m := by omega
    have en : n = m + 6 := by omega
    have enm : n - m = 6 := by omega
    have cross : (u1 * y2 + y1 * u2) * Hi ≤ g * (4 * Pf x 4) := by
      have q4 : Qf x 4 = 2 := by
        unfold Qf; rw [show (4 : ℕ) - 2 = 2 from rfl, S_two]; ring
      have H2 : |Hi| ≤ g := by
        have := HI
        rwa [d, show (0 : ℕ) + 2 = 2 from rfl, S_two, mul_one] at this
      have m1' : u1 * y2 + y1 * u2 ≤ 4 * Pf x 4 := by
        rw [a] at uU1 yU1
        rw [b] at uU2 yU2
        rw [q4] at uU1 uU2
        have p := mul_le_mul uU1 yU2 y20 (by norm_num : (0 : ℝ) ≤ 2)
        have q := mul_le_mul yU1 uU2 u20 (Pf_nn hx 4)
        linarith
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg (add_nonneg (mul_nonneg u10 y20) (mul_nonneg y10 u20)), mul_comm g]
      exact mul_le_mul m1' H2 (abs_nonneg _) (mul_nonneg (by norm_num) (Pf_nn hx 4))
    rw [enm, en]
    have HU' : H ≤ S x (m + 2) + z := by
      have := R0
      rwa [erm, d, show (0 : ℕ) + 2 = 2 from rfl, S_two, mul_one] at this
    have eU' : he ≤ S x (m + 1) := erm ▸ eU
    have wU' : hw ≤ S x (m + 1) := erm ▸ wU
    have ewU' : hew ≤ S x m := erm ▸ ewU
    have P3 := Pf_nn hx 3
    have P4 := Pf_nn hx 4
    have d5 : 0 ≤ Pf x 5 - x * S x 5 := by
      have e : Pf x 5 - x * S x 5 = S x 4 + x * S x 3 := by
        have h6 : S x 6 = x * S x 5 + S x 4 := S_rec x 4
        unfold Pf
        rw [show (5 : ℕ) + 1 = 6 from rfl, show (5 : ℕ) - 2 = 3 from rfl, h6]
        ring
      rw [e]
      exact add_nonneg (S_nn hx _) (mul_nonneg hx.le (S_nn hx _))
    have F5 : Pf x 5 = Pf x 3 + x * Pf x 4 := Pf_rec x (k := 4) (by omega)
    have yr1' := yS1
    have yr2' := yS2
    rw [a] at yr1' yU1 c1
    rw [b] at yr2' yU2 c2
    have nnB : ∀ s s' t t' : ℝ, 0 ≤ s → 0 ≤ s' → 0 ≤ t → 0 ≤ t' → s ≤ S x 5 → s' + x * s ≤ Pf x 5 →
        t ≤ Pf x 4 → t' + x * t ≤ Pf x 5 → Fr H he hw hew s s' t t' ≤
          Fr (S x (m + 2) + z) (S x (m + 1)) (S x (m + 1)) (S x m) (S x 5) (Pf x 5 - x * S x 5) (Pf x 4) (Pf x 3) := by
      intro s s' t t' p1 p2 p3 p4 q1 q2 q3 q4
      refine (Fr_mono (g1 := S x 5) (g1' := Pf x 5 - x * S x 5) (g2 := Pf x 4) (g2' := Pf x 3) hx H0 e0 w0 ew0 m1 m2
        m3 m4 p1 p2 p3 p4 q1 (by linarith) q3 (by linarith) (S_nn hx _) d5).trans ?_
      exact Fr_ring HU' eU' wU' ewU' (S_nn hx _) d5 P4 P3
    have swap : ∀ s s' t t' : ℝ, Fr H he he 0 s s' t t' = Fr H he he 0 t t' s s' := by
      intro s s' t t'; unfold Fr; ring
    have caseA : ∀ s s' t t' : ℝ, 0 ≤ s → 0 ≤ s' → 0 ≤ t → 0 ≤ t' → t ≤ S x 5 → t' + x * t ≤ Pf x 5 →
        s ≤ Pf x 4 → s' + x * s ≤ Pf x 5 → Fr H he hw hew s s' t t' ≤
          Fr (S x (m + 2) + z) (S x (m + 1)) (S x (m + 1)) (S x m) (S x 5) (Pf x 5 - x * S x 5) (Pf x 4) (Pf x 3) := by
      intro s s' t t' p1 p2 p3 p4 q1 q2 q3 q4
      have flip : Fr H he hw hew s s' t t' = Fr H hw he hew t t' s s' := by unfold Fr; ring
      rw [flip]
      refine (Fr_mono (g1 := S x 5) (g1' := Pf x 5 - x * S x 5) (g2 := Pf x 4) (g2' := Pf x 3) hx H0 w0 e0 ew0 m2 m1
        m4 m3 p3 p4 p1 p2 q1 (by linarith) q3 (by linarith) (S_nn hx _) d5).trans ?_
      exact Fr_ring HU' wU' eU' ewU' (S_nn hx _) d5 P4 P3
    have A1 := cornerA hx hm
    have A2 := cornerB hx hm
    rw [← hz, ← hg] at A1 A2
    rcases c1 rfl with ⟨_, q⟩ | q1
    · have := nnB y1 y1' y2 y2' y10 y10' y20 y20' q yr1' yU2 yr2'
      linarith
    rcases c2 rfl with ⟨_, q⟩ | q2
    · have := caseA y1 y1' y2 y2' y10 y10' y20 y20' q yr2' yU1 yr1'
      linarith
    have yy' := Fr_mono (g1 := Pf x 4) (g1' := Pf x 3) (g2 := Pf x 4) (g2' := Pf x 3) hx H0 e0 w0 ew0 m1 m2 m3 m4
      y10 y10' y20 y20' yU1 (yr1'.trans F5.le) yU2 (yr2'.trans F5.le) P4 P3
    have yy'' := Fr_ring (H := H) (R0 := H) le_rfl eU' wU' ewU' P4 P3 P4 P3
    have low : 4 * H ≤ Fr H he hw hew u1 u1' u2 u2' := by
      have p := mul_nonneg (mul_nonneg u10' u20) e0
      have q := mul_nonneg (mul_nonneg u10 u20') w0
      have s := mul_nonneg (mul_nonneg u10' u20') ew0
      unfold Fr
      rw [q1, q2] at *
      linarith
    have hE : H = S x (m + 2) + S x m + 2 * (om m).re := ex erm
    have id : Fr H (S x (m + 1)) (S x (m + 1)) (S x m) (Pf x 4) (Pf x 3) (Pf x 4) (Pf x 3) - 4 * H
        = (Pf x 4 * Pf x 4 - 4) * H + 2 * (Pf x 4 * Pf x 3) * S x (m + 1) + Pf x 3 * Pf x 3 * S x m := by
      unfold Fr; ring
    rw [← hE] at A2
    linarith
  have ttLn : ∀ j, ttL j x = 4 * S x (j - 4) := fun j => rfl
  constructor
  · unfold t3A
    rw [if_neg m3', ← hz, ← hg]
    have lower : -(ttL n x + z * ttL (n - m) x + g * twB 3 3 (n - m) x) ≤
        Fr H he hw hew y1 y1' y2 y2' - Fr H he hw hew u1 u1' u2 u2' + (u1 * y2 + y1 * u2) * Hi := by
      have p := mul_le_mul_of_nonneg_left QQ z0
      rw [ttLn, ttLn]
      linarith [mixed'.1]
    have l := le_max_left (ttU n x + z * ttU (n - m) x + g * twB 3 3 (n - m) x)
      (ttL n x + z * ttL (n - m) x + g * twB 3 3 (n - m) x)
    have r := le_max_right (ttU n x + z * ttU (n - m) x + g * twB 3 3 (n - m) x)
      (ttL n x + z * ttL (n - m) x + g * twB 3 3 (n - m) x)
    rw [abs_le]
    exact ⟨by linarith, upper.trans l⟩
  · unfold t3B
    rw [if_neg m3', ← hz, ← hg]
    have diff : |y1 * y2 - u1 * u2| * |Hi| ≤ g * max (ttU (n - m) x) (ttL (n - m) x) := by
      have a : |y1 * y2 - u1 * u2| * S x (r' + 2) ≤ max (ttU (n - m) x) (ttL (n - m) x) := by
        have p := mul_le_mul_of_nonneg_right (mul_le_mul yU1 yU2 y20 P1) s0
        have q := mul_le_mul_of_nonneg_right (mul_le_mul uU1 uU2 u20 Q1) s0
        have yn := mul_nonneg (mul_nonneg y10 y20) s0
        have un := mul_nonneg (mul_nonneg u10 u20) s0
        have l := le_max_left (ttU (n - m) x) (ttL (n - m) x)
        have r := le_max_right (ttU (n - m) x) (ttL (n - m) x)
        have qq : Qf x k1 * Qf x k2 * S x (r' + 2) ≤ ttL (n - m) x := by rw [ttLn]; exact QQ
        rcases le_total (u1 * u2) (y1 * y2) with h | h
        · rw [abs_of_nonneg (sub_nonneg.2 h), sub_mul]; linarith
        · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub, sub_mul]; linarith
      refine (mul_le_mul_of_nonneg_left HI (abs_nonneg _)).trans ?_
      have := mul_le_mul_of_nonneg_left a g0
      linear_combination this
    have d := abs_le.1 ((abs_mul (y1 * y2 - u1 * u2) Hi).le.trans diff)
    have B1 : 2 * S x (n - 1) + 2 * x * S x (n - 4) + (2 * S x (n - 1) + 2 * x * S x (n - 4)) = twB 3 3 n x := by
      rw [Bm]; ring
    have B2 := mul_le_mul_of_nonneg_left PQB z0
    rw [abs_le]
    constructor
    · linarith [d.1]
    · have L0 : (0 : ℝ) ≤ ttL (n - m) x := by
        rw [ttLn]
        exact mul_nonneg (by norm_num) (S_nn hx _)
      have := mul_nonneg g0 (L0.trans (le_max_right (ttU (n - m) x) (ttL (n - m) x)))
      have := mul_nonneg z0 (le_trans (mul_nonneg (add_nonneg (mul_nonneg P1 Q2) (mul_nonneg Q1 P2)) s0) PQB)
      have : 0 ≤ twB 3 3 n x := BicLeaf.twB_nn hx _ _ _
      linarith [d.2]
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
inductive Tail (D : Finset V) : Finset V → V → Prop
  | base (e : V) : e ∈ D → Tail D D e
  | step {K : Finset V} {e : V} (w : V) : Tail D K e → w ∉ K → G.Adj w e → (∀ a ∈ K, G.Adj w a → a = e) →
      Tail D (insert w K) w
theorem Tail.mem {D K : Finset V} {e : V} (h : Tail G D K e) : e ∈ K := by
  cases h with
  | base e he => exact he
  | step w => exact mem_insert_self _ _
theorem Tail.peel {D K : Finset V} {e : V} (h : Tail G D K e) : Peel G D K := by
  induction h with
  | base => exact Peel.base
  | step w _ hw _ hu ih => exact Peel.add w ih hw (fun a ha b hb p q => (hu a ha p).trans (hu b hb q).symm)
theorem Tail.sub {D K : Finset V} {e : V} (h : Tail G D K e) : D ⊆ K := BicLeaf.peel_sub (Tail.peel G h)
theorem Tail.shape {D K : Finset V} {e : V} (h : Tail G D K e) :
    (K = D ∧ e ∈ D) ∨ ∃ K0 e0, Tail G D K0 e0 ∧ e ∉ K0 ∧ K = insert e K0 := by
  cases h with
  | base e he => exact Or.inl ⟨rfl, he⟩
  | step w hT hw => exact Or.inr ⟨_, _, hT, hw, rfl⟩
theorem punion {A X B Z : Finset V} (hX : Peel G A X) (hZ : Peel G B Z) (hI : X ∩ Z ⊆ A ∩ B)
    (hS : ∀ a ∈ X, ∀ b ∈ Z, G.Adj a b → a ∈ X ∩ Z ∨ b ∈ X ∩ Z) : Peel G (A ∪ B) (X ∪ Z) := by
  have first : Peel G (A ∪ B) (A ∪ Z) := by
    have AX : A ⊆ X := BicLeaf.peel_sub hX
    have I : ∀ a, a ∈ A → a ∈ Z → a ∈ B := fun a ha hz => (mem_inter.1 (hI (mem_inter.2 ⟨AX ha, hz⟩))).2
    have E : ∀ a ∈ A, ∀ b ∈ Z, G.Adj a b → a ∈ Z ∨ b ∈ A := by
      intro a ha b hb hab
      rcases hS a (AX ha) b hb hab with h | h
      · exact Or.inl (mem_inter.1 h).2
      · exact Or.inr (mem_inter.1 (hI h)).1
    clear hS hI
    induction hZ with
    | base => exact Peel.base
    | @add T w hT hw hu ih =>
      have ih' := ih (fun a ha hz => I a ha (mem_insert_of_mem hz))
        (fun a ha b hb hab => by
          rcases E a ha b (mem_insert_of_mem hb) hab with h | h
          · rcases mem_insert.1 h with rfl | h
            · exact absurd (BicLeaf.peel_sub hT (I _ ha (mem_insert_self _ _))) hw
            · exact Or.inl h
          · exact Or.inr h)
      have BT := BicLeaf.peel_sub hT
      have wA : w ∉ A := fun h => hw (BT (I w h (mem_insert_self _ _)))
      have nb : ∀ a ∈ A ∪ T, G.Adj w a → a ∈ T := by
        intro a ha hwa
        rcases mem_union.1 ha with ha | ha
        · rcases E a ha w (mem_insert_self _ _) hwa.symm with h | h
          · rcases mem_insert.1 h with h | h
            · exact absurd h hwa.ne'
            · exact h
          · exact absurd h wA
        · exact ha
      rw [union_insert]
      refine Peel.add w ih' (by simp [wA, hw]) (fun a ha b hb p q => hu a (nb a ha p) b (nb b hb q) p q)
  induction hX with
  | base => exact first
  | @add T w hT hw hu ih =>
    have AT := BicLeaf.peel_sub hT
    have ih' := ih (fun a ha => by
        obtain ⟨p, q⟩ := mem_inter.1 ha
        exact hI (mem_inter.2 ⟨mem_insert_of_mem p, q⟩))
      (fun a ha b hb hab => by
        rcases hS a (mem_insert_of_mem ha) b hb hab with h | h
        · refine Or.inl (mem_inter.2 ⟨ha, (mem_inter.1 h).2⟩)
        · exact Or.inr (mem_inter.2 ⟨AT (mem_inter.1 (hI h)).1, (mem_inter.1 h).2⟩))
    have wZ : w ∉ Z := fun h => hw (AT (mem_inter.1 (hI (mem_inter.2 ⟨mem_insert_self _ _, h⟩))).1)
    have nb : ∀ a ∈ T ∪ Z, G.Adj w a → a ∈ T := by
      intro a ha hwa
      rcases mem_union.1 ha with ha | ha
      · exact ha
      rcases hS w (mem_insert_self _ _) a ha hwa with h | h
      · exact absurd (mem_inter.1 h).2 wZ
      · exact AT (mem_inter.1 (hI h)).1
    rw [insert_union]
    exact Peel.add w ih' (by simp [wZ, hw]) (fun a ha b hb p q => hu a (nb a ha p) b (nb b hb q) p q)
theorem tailW {D K : Finset V} {e : V} (hD : IsCyc G D 3) (h : Tail G D K e) {x : ℝ} (hx : 0 < x) :
    3 ≤ K.card ∧ W G K x = S x (K.card + 2) + zc x 3 * S x (K.card - 1) ∧
      W G (K.erase e) x = S x (K.card + 1) + zc x 3 * S x (K.card - 2) := by
  induction h with
  | base e he =>
    have c := hD.2.1
    refine ⟨by omega, ?_, ?_⟩
    · rw [hD.2.2.1 x hx, c, show (3 : ℕ) - 1 = 2 from rfl, S_two]
      simp
    · rw [TriCut.cyc_path G D 3 hD e he x hx, c, show (3 : ℕ) - 2 = 1 from rfl, show S x 1 = 0 by simp [S]]
      simp
  | @step K e w hT hw hadj hu ih =>
    obtain ⟨c3, a, b⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k, K.card = k + 3 := ⟨K.card - 3, by omega⟩
    have cw : (insert w K).card = k + 4 := by rw [card_insert_of_notMem hw, hk]
    refine ⟨by omega, ?_, ?_⟩
    · rw [BicW.leaf G K w e x hw (Tail.mem G hT) hadj hu, a, b, cw, hk,
        show k + 4 + 2 = (k + 4) + 2 from rfl, S_rec x (k + 4), show k + 4 - 1 = (k + 1) + 2 by omega,
        S_rec x (k + 1), show k + 3 + 2 = k + 4 + 1 by omega, show k + 3 + 1 = k + 4 by omega,
        show k + 3 - 1 = k + 1 + 1 by omega, show k + 3 - 2 = k + 1 by omega]
      push_cast
      ring
    · rw [erase_insert hw, a, cw, hk, show k + 4 + 1 = k + 3 + 2 by omega, show k + 4 - 2 = k + 3 - 1 by omega]
theorem tdel {D K : Finset V} {e : V} (hD : IsCyc G D 3) (h : Tail G D K e) :
    ∀ H E : Finset V, Peel G E H → H ∩ K = {e} → Sep G K H e → ∀ z ∈ K, z ≠ e →
      (z ∈ D → Peel G E (K.erase z ∪ H)) ∧
      (z ∉ D → Disjoint D E ∧ (∀ a ∈ D, ∀ b ∈ E, ¬ G.Adj a b) ∧ Peel G (D ∪ E) (K.erase z ∪ H)) := by
  induction h with
  | base e he =>
    intro H E hH hI hS z hz hze
    refine ⟨fun _ => ?_, fun h => absurd hz h⟩
    have eHD : e ∈ H ∩ D := by rw [hI]; exact mem_singleton_self e
    have eH := (mem_inter.1 eHD).1
    have f := reroot G (hD.2.2.2 z hz) e (mem_erase.2 ⟨Ne.symm hze, he⟩)
    have u := punion G (A := H) (X := H) (B := {e}) (Z := D.erase z) Peel.base f
      (fun a ha => by
        obtain ⟨p, q⟩ := mem_inter.1 ha
        have : a ∈ H ∩ D := mem_inter.2 ⟨p, mem_of_mem_erase q⟩
        rw [hI] at this
        exact mem_inter.2 ⟨p, this⟩)
      (fun a ha b hb hab => by
        rcases hS b (mem_of_mem_erase hb) a ha hab.symm with h | h
        · exact Or.inr (mem_inter.2 ⟨h ▸ eH, hb⟩)
        · exact Or.inl (mem_inter.2 ⟨ha, h ▸ mem_erase.2 ⟨Ne.symm hze, he⟩⟩))
    rw [union_eq_left.2 (singleton_subset_iff.2 eH), union_comm H] at u
    exact BicW.peelTrans G hH u
  | @step K e0 w hT hw hadj hu ih =>
    intro H E hH hI hS z hz hzw
    have zK : z ∈ K := by
      rcases mem_insert.1 hz with h | h
      · exact absurd h hzw
      · exact h
    have e0K := Tail.mem G hT
    have wH : w ∈ H := by
      have : w ∈ H ∩ insert w K := by rw [hI]; exact mem_singleton_self w
      exact (mem_inter.1 this).1
    have only : ∀ a, a ∈ H → a ∈ K → False := by
      intro a p q
      have : a ∈ H ∩ insert w K := mem_inter.2 ⟨p, mem_insert_of_mem q⟩
      rw [hI, mem_singleton] at this
      exact hw (this ▸ q)
    by_cases hz0 : z = e0
    swap
    · have e0H : e0 ∉ H := fun h => only e0 h e0K
      have only0 : ∀ a ∈ H, G.Adj e0 a → a = w := by
        intro a ha hab
        rcases hS e0 (mem_insert_of_mem e0K) a ha hab with h | h
        · exact absurd (h ▸ e0K) hw
        · exact h
      have hH' : Peel G E (insert e0 H) :=
        Peel.add e0 hH e0H (fun a ha b hb p q => (only0 a ha p).trans (only0 b hb q).symm)
      have hI' : insert e0 H ∩ K = {e0} := by
        ext a
        rw [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h | h, k⟩
          · exact h
          · exact (only a h k).elim
        · rintro rfl
          exact ⟨Or.inl rfl, e0K⟩
      have hS' : Sep G K (insert e0 H) e0 := by
        intro a ha b hb hab
        rcases mem_insert.1 hb with h | h
        · exact Or.inr h
        rcases hS a (mem_insert_of_mem ha) b h hab with p | p
        · exact absurd (p ▸ ha) hw
        · exact Or.inl (hu a ha (p ▸ hab.symm))
      have r := ih _ E hH' hI' hS' z zK hz0
      have eq : K.erase z ∪ insert e0 H = (insert w K).erase z ∪ H := by
        ext a
        simp only [mem_union, mem_erase, mem_insert]
        constructor
        · rintro (⟨p, q⟩ | rfl | q)
          · exact Or.inl ⟨p, Or.inr q⟩
          · exact Or.inl ⟨Ne.symm hz0, Or.inr e0K⟩
          · exact Or.inr q
        · rintro (⟨p, rfl | q⟩ | q)
          · exact Or.inr (Or.inr wH)
          · exact Or.inl ⟨p, q⟩
          · exact Or.inr (Or.inr q)
      rwa [eq] at r
    · subst hz0
      have eq : (insert w K).erase z ∪ H = K.erase z ∪ H := by
        ext a
        simp only [mem_union, mem_erase, mem_insert]
        constructor
        · rintro (⟨p, rfl | q⟩ | q)
          · exact Or.inr wH
          · exact Or.inl ⟨p, q⟩
          · exact Or.inr q
        · rintro (⟨p, q⟩ | q)
          · exact Or.inl ⟨p, Or.inr q⟩
          · exact Or.inr q
      rw [eq]
      have disj : ∀ a, a ∈ K.erase z → a ∉ H := fun a p q => only a q (mem_of_mem_erase p)
      have noedge : ∀ a ∈ K.erase z, ∀ b ∈ H, ¬ G.Adj a b := by
        intro a ha b hb hab
        have aK := mem_of_mem_erase ha
        rcases hS a (mem_insert_of_mem aK) b hb hab with p | p
        · exact hw (p ▸ aK)
        · exact (mem_erase.1 ha).1 (hu a aK (p ▸ hab.symm))
      have glue : ∀ (A : Finset V) (F : Finset V), Peel G A F → F ⊆ K.erase z → Peel G (E ∪ A) (H ∪ F) := by
        intro A F hF sub
        refine punion G hH hF (fun a ha => ?_) (fun a ha b hb hab => ?_)
        · obtain ⟨p, q⟩ := mem_inter.1 ha
          exact absurd p (disj a (sub q))
        · exact absurd hab.symm (noedge b (sub hb) a ha)
      rcases Tail.shape G hT with ⟨rfl, eD⟩ | ⟨K0, e1, hT0, eK0, rfl⟩
      · refine ⟨fun _ => ?_, fun h => absurd eD h⟩
        have := glue ∅ _ (hD.2.2.2 z eD) subset_rfl
        rwa [union_empty, union_comm H] at this
      · have er : (insert z K0).erase z = K0 := erase_insert eK0
        have DK := Tail.sub G hT0
        refine ⟨fun h => absurd (DK h) eK0, fun _ => ?_⟩
        rw [er] at disj noedge glue ⊢
        have EH := BicLeaf.peel_sub hH
        refine ⟨disjoint_left.2 (fun a p q => disj a (DK p) (EH q)),
          fun a p b q => noedge a (DK p) b (EH q), ?_⟩
        have := glue D K0 (Tail.peel G hT0) subset_rfl
        rwa [union_comm E, union_comm H] at this
theorem bell {D K C : Finset V} {e : V} (hD : IsCyc G D 3) (hC : IsCyc G C 3) (hT : Tail G D K e)
    (hI : C ∩ K = {e}) (hS : Sep G K C e) : IsTwo G (K ∪ C) 3 3 := by
  have eCK : e ∈ C ∩ K := by rw [hI]; exact mem_singleton_self e
  have eC := (mem_inter.1 eCK).1
  have eK := Tail.mem G hT
  have KC : K ∩ C = {e} := by rw [inter_comm]; exact hI
  have c3 : 3 ≤ K.card := by
    have := card_le_card (Tail.sub G hT)
    rw [hD.2.1] at this
    exact this
  obtain ⟨k, hk⟩ : ∃ k, K.card = k + 3 := ⟨K.card - 3, by omega⟩
  have cu : (K ∪ C).card = k + 5 := by
    have := card_union_add_card_inter K C
    rw [KC, card_singleton, hC.2.1, hk] at this
    omega
  refine ⟨le_rfl, le_rfl, by omega, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨-, a, b⟩ := tailW G hD hT hx
    rw [TriCut.glue G K C e x KC hS, a, b, TriCut.cyc_path G C 3 hC e eC x hx, hC.2.2.1 x hx, cu, hk]
    unfold twoW
    have i1 : S x (k + 7) = S x 4 * S x (k + 5) + S x 3 * S x (k + 4) := by
      have := S_add x 2 (k + 3)
      rwa [show 2 + (k + 3) + 2 = k + 7 by omega, show 2 + 2 = 4 from rfl, show k + 3 + 2 = k + 5 by omega,
        show 2 + 1 = 3 from rfl, show k + 3 + 1 = k + 4 by omega] at this
    have i2 : S x (k + 4) = S x 4 * S x (k + 2) + S x 3 * S x (k + 1) := by
      have := S_add x 2 k
      rwa [show 2 + k + 2 = k + 4 by omega, show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl] at this
    have i3 : S x 5 = x * S x 4 + S x 3 := S_rec x 3
    rw [show k + 3 + 2 = k + 5 by omega, show k + 3 - 1 = k + 2 by omega, show k + 3 + 1 = k + 4 by omega,
      show k + 3 - 2 = k + 1 by omega, show k + 5 + 2 = k + 7 by omega, show k + 7 - 3 = k + 4 by omega,
      show k + 4 - 3 = k + 1 by omega, show (3 : ℕ) + 1 = 4 from rfl, show (3 : ℕ) + 2 = 5 from rfl,
      i1, i3]
    rw [i2]
    push_cast
    ring
  · have triPeel : ∀ a b : Finset V, Peel G ∅ a → Peel G ∅ b → Disjoint a b → (∀ p ∈ a, ∀ q ∈ b, ¬ G.Adj p q) →
        Peel G ∅ (a ∪ b) := by
      intro a b ha hb hd hn
      have := punion G ha hb (fun v hv => by
          obtain ⟨p, q⟩ := mem_inter.1 hv
          exact absurd q (disjoint_left.1 hd p))
        (fun p hp q hq hpq => absurd hpq (hn p hp q hq))
      rwa [union_empty] at this
    by_cases hze : z = e
    · subst hze
      have nK : ∀ a ∈ K.erase z, a ∉ C := by
        intro a ha h
        have : a ∈ K ∩ C := mem_inter.2 ⟨mem_of_mem_erase ha, h⟩
        rw [KC, mem_singleton] at this
        exact (mem_erase.1 ha).1 this
      have d : Disjoint (K.erase z) (C.erase z) :=
        disjoint_left.2 (fun a p q => nK a p (mem_of_mem_erase q))
      have n : ∀ p ∈ K.erase z, ∀ q ∈ C.erase z, ¬ G.Adj p q := by
        intro p hp q hq hpq
        rcases hS p (mem_of_mem_erase hp) q (mem_of_mem_erase hq) hpq with h | h
        · exact (mem_erase.1 hp).1 h
        · exact (mem_erase.1 hq).1 h
      rw [erase_union_distrib]
      rcases Tail.shape G hT with ⟨eq, eD⟩ | ⟨K0, e1, hT0, eK0, eq⟩
      · subst eq
        exact Or.inl (triPeel _ _ (hD.2.2.2 z eD) (hC.2.2.2 z eC) d n)
      · have er : K.erase z = K0 := by rw [eq, erase_insert eK0]
        rw [er] at d n ⊢
        have := punion G (Tail.peel G hT0) (hC.2.2.2 z eC) (fun v hv => by
            obtain ⟨p, q⟩ := mem_inter.1 hv
            exact absurd q (disjoint_left.1 d p))
          (fun p hp q hq hpq => absurd hpq (n p hp q hq))
        rw [union_empty] at this
        exact Or.inr (Or.inl ⟨D, hD, this⟩)
    rcases mem_union.1 hz with hzK | hzC
    · have r := tdel G hD hT C C Peel.base hI hS z hzK hze
      have zC : z ∉ C := by
        intro h
        have : z ∈ C ∩ K := mem_inter.2 ⟨h, hzK⟩
        rw [hI, mem_singleton] at this
        exact hze this
      have eq : (K ∪ C).erase z = K.erase z ∪ C := by
        rw [erase_union_distrib, erase_eq_of_notMem zC]
      rw [eq]
      by_cases zD : z ∈ D
      · exact Or.inr (Or.inr (Or.inl ⟨C, hC, r.1 zD⟩))
      · obtain ⟨d, n, p⟩ := r.2 zD
        exact Or.inr (Or.inr (Or.inr ⟨D, C, hD, hC, d, n, p⟩))
    · have zK : z ∉ K := by
        intro h
        have : z ∈ C ∩ K := mem_inter.2 ⟨hzC, h⟩
        rw [hI, mem_singleton] at this
        exact hze this
      have eq : (K ∪ C).erase z = K ∪ C.erase z := by
        rw [erase_union_distrib, erase_eq_of_notMem zK]
      have f := reroot G (hC.2.2.2 z hzC) e (mem_erase.2 ⟨Ne.symm hze, eC⟩)
      have u := punion G (A := K) (X := K) (B := {e}) (Z := C.erase z) Peel.base f
        (fun a ha => by
          obtain ⟨p, q⟩ := mem_inter.1 ha
          have : a ∈ C ∩ K := mem_inter.2 ⟨mem_of_mem_erase q, p⟩
          rw [hI] at this
          exact mem_inter.2 ⟨p, this⟩)
        (fun a ha b hb hab => by
          rcases hS a ha b (mem_of_mem_erase hb) hab with h | h
          · exact Or.inl (mem_inter.2 ⟨ha, h ▸ mem_erase.2 ⟨Ne.symm hze, eC⟩⟩)
          · exact Or.inr (mem_inter.2 ⟨h ▸ eK, hb⟩))
      rw [union_eq_left.2 (singleton_subset_iff.2 eK)] at u
      rw [eq]
      exact Or.inr (Or.inl ⟨D, hD, BicW.peelTrans G (Tail.peel G hT) u⟩)
theorem join {D C J : Finset V} {v : V} (hJ : Tail G C J v) : ∀ K1 : Finset V, Tail G D K1 v → J ∩ K1 = {v} →
    Sep G K1 J v → ∃ K2 e2, Tail G D K2 e2 ∧ C ∩ K2 = {e2} ∧ Sep G K2 C e2 ∧ K2 ∪ C = K1 ∪ J := by
  induction hJ with
  | base e he => exact fun K1 h1 hI hS => ⟨K1, e, h1, hI, hS, rfl⟩
  | @step J e0 w hT hw hadj hu ih =>
    intro K1 h1 hI hS
    have e0J := Tail.mem G hT
    have wK := Tail.mem G h1
    have only : ∀ a, a ∈ J → a ∈ K1 → False := by
      intro a p q
      have : a ∈ insert w J ∩ K1 := mem_inter.2 ⟨mem_insert_of_mem p, q⟩
      rw [hI, mem_singleton] at this
      exact hw (this ▸ p)
    have h1' : Tail G D (insert e0 K1) e0 := by
      refine Tail.step e0 h1 (only e0 e0J) hadj.symm (fun a ha hab => ?_)
      rcases hS a ha e0 (mem_insert_of_mem e0J) hab.symm with h | h
      · exact h
      · exact absurd (h ▸ e0J) hw
    have hI' : J ∩ insert e0 K1 = {e0} := by
      ext a
      rw [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, k | k⟩
        · exact k
        · exact (only a h k).elim
      · rintro rfl
        exact ⟨e0J, Or.inl rfl⟩
    have hS' : Sep G (insert e0 K1) J e0 := by
      intro a ha b hb hab
      rcases mem_insert.1 ha with h | h
      · exact Or.inl h
      rcases hS a h b (mem_insert_of_mem hb) hab with p | p
      · exact Or.inr (hu b hb (p ▸ hab))
      · exact absurd (p ▸ hb) hw
    obtain ⟨K2, e2, t, i, s, u⟩ := ih _ h1' hI' hS'
    refine ⟨K2, e2, t, i, s, u.trans ?_⟩
    ext a
    simp only [mem_union, mem_insert]
    constructor
    · rintro ((rfl | p) | q)
      · exact Or.inr (Or.inr e0J)
      · exact Or.inl p
      · exact Or.inr (Or.inr q)
    · rintro (p | rfl | q)
      · exact Or.inl (Or.inr p)
      · exact Or.inl (Or.inr wK)
      · exact Or.inr q
theorem trunc {D K : Finset V} {e : V} (h : Tail G D K e) : ∀ v ∈ K, ∃ K', K' ⊆ K ∧ Tail G D K' v ∧ Peel G K' K := by
  induction h with
  | base e he => exact fun v hv => ⟨D, subset_rfl, Tail.base v hv, Peel.base⟩
  | @step K e0 w hT hw hadj hu ih =>
    intro v hv
    by_cases h : v = w
    · subst h
      exact ⟨insert v K, subset_rfl, Tail.step v hT hw hadj hu, Peel.base⟩
    obtain ⟨K', s, t, p⟩ := ih v (by
      rcases mem_insert.1 hv with q | q
      · exact absurd q h
      · exact q)
    exact ⟨K', s.trans (subset_insert _ _), t,
      Peel.add w p hw (fun a ha b hb q q' => (hu a ha q).trans (hu b hb q').symm)⟩
theorem zdec {C Z : Finset V} (h : Peel G C Z) : ∃ Zc U, Z = Zc ∪ U ∧ Disjoint Zc U ∧
    (∀ a ∈ Zc, ∀ b ∈ U, ¬ G.Adj a b) ∧ Peel G C Zc ∧ Peel G ∅ U ∧
    ∀ y ∈ Zc, ∃ J, J ⊆ Zc ∧ Tail G C J y ∧ Peel G J Zc := by
  induction h with
  | base =>
    exact ⟨C, ∅, (union_empty C).symm, disjoint_empty_right C, by simp, Peel.base, Peel.base,
      fun y hy => ⟨C, subset_rfl, Tail.base y hy, Peel.base⟩⟩
  | @add T w hT hw hu ih =>
    obtain ⟨Zc, U, eq, d, n, pc, pu, tails⟩ := ih
    subst eq
    have wc : w ∉ Zc := fun h => hw (mem_union_left _ h)
    have wu : w ∉ U := fun h => hw (mem_union_right _ h)
    by_cases h : ∃ p ∈ Zc, G.Adj w p
    · obtain ⟨p, hp, hwp⟩ := h
      have only : ∀ a ∈ Zc ∪ U, G.Adj w a → a = p := fun a ha q => hu a ha p (mem_union_left _ hp) q hwp
      have pc' : Peel G C (insert w Zc) := Peel.add w pc wc
        (fun a ha b hb q q' => (only a (mem_union_left _ ha) q).trans (only b (mem_union_left _ hb) q').symm)
      refine ⟨insert w Zc, U, (insert_union _ _ _).symm, disjoint_insert_left.2 ⟨wu, d⟩, ?_, pc', pu, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha
        · have := only b (mem_union_right _ hb) hab
          exact disjoint_left.1 d hp (this ▸ hb)
        · exact n a ha b hb hab
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · obtain ⟨J, sJ, tJ, pJ⟩ := tails p hp
        have pJ' := Tail.mem G tJ
        refine ⟨insert y J, insert_subset_insert _ sJ, Tail.step y tJ (fun h => wc (sJ h)) hwp
          (fun a ha q => only a (mem_union_left _ (sJ ha)) q), ?_⟩
        have u := punion G (B := {p, y}) (Z := {p, y}) pJ Peel.base
          (fun a ha => by
            obtain ⟨q, q'⟩ := mem_inter.1 ha
            rcases mem_insert.1 q' with rfl | q''
            · exact mem_inter.2 ⟨pJ', q'⟩
            · rw [mem_singleton] at q''
              exact absurd (q'' ▸ q) wc)
          (fun a ha b hb hab => by
            rcases mem_insert.1 hb with rfl | hb'
            · exact Or.inr (mem_inter.2 ⟨hp, hb⟩)
            · rw [mem_singleton] at hb'
              subst hb'
              have := only a (mem_union_left _ ha) hab.symm
              exact Or.inl (mem_inter.2 ⟨ha, this ▸ mem_insert_self _ _⟩))
        have e1 : J ∪ {p, y} = insert y J := by
          ext a
          simp only [mem_union, mem_insert, mem_singleton]
          constructor
          · rintro (q | rfl | rfl)
            exacts [Or.inr q, Or.inr pJ', Or.inl rfl]
          · rintro (q | q)
            exacts [Or.inr (Or.inr q), Or.inl q]
        have e2 : Zc ∪ {p, y} = insert y Zc := by
          ext a
          simp only [mem_union, mem_insert, mem_singleton]
          constructor
          · rintro (q | rfl | rfl)
            exacts [Or.inr q, Or.inr hp, Or.inl rfl]
          · rintro (q | q)
            exacts [Or.inr (Or.inr q), Or.inl q]
        rwa [e1, e2] at u
      · obtain ⟨J, sJ, tJ, pJ⟩ := tails y hy
        exact ⟨J, sJ.trans (subset_insert _ _), tJ, Peel.add w pJ wc
          (fun a ha b hb q q' => (only a (mem_union_left _ ha) q).trans (only b (mem_union_left _ hb) q').symm)⟩
    · refine ⟨Zc, insert w U, (union_insert _ _ _).symm, disjoint_insert_right.2 ⟨wc, d⟩, ?_, pc,
        Peel.add w pu wu (fun a ha b hb q q' => hu a (mem_union_right _ ha) b (mem_union_right _ hb) q q'), tails⟩
      intro a ha b hb hab
      rcases mem_insert.1 hb with rfl | hb
      · exact h ⟨a, ha, hab.symm⟩
      · exact n a ha b hb hab
def Split3 (K0 : Finset V) (m : ℕ) : Prop := ∃ D M K e, IsCyc G D 3 ∧ IsCyc G M m ∧ Tail G D K e ∧
  M ∩ K = {e} ∧ Sep G K M e ∧ K0 = K ∪ M
theorem dumbAbs {D M : Finset V} {m d : ℕ} (pt : ℕ → V) (hD : IsCyc G D 3) (hM : IsCyc G M m)
    (inj : ∀ i j, i ≤ d → j ≤ d → pt i = pt j → i = j) (hD0 : ∀ i, i ≤ d → (pt i ∈ D ↔ i = 0))
    (hM0 : ∀ i, i ≤ d → (pt i ∈ M ↔ i = d)) (disj : Disjoint D M)
    (adj : ∀ u v, G.Adj u v → u ∈ D ∪ M ∪ (range (d + 1)).image pt → v ∈ D ∪ M ∪ (range (d + 1)).image pt →
      (u ∈ D ∧ v ∈ D) ∨ (u ∈ M ∧ v ∈ M) ∨ ∃ i, i < d ∧ ((u = pt i ∧ v = pt (i + 1)) ∨ (v = pt i ∧ u = pt (i + 1))))
    (path : ∀ i, i < d → G.Adj (pt i) (pt (i + 1))) : Split3 G (D ∪ M ∪ (range (d + 1)).image pt) m := by
  set K : ℕ → Finset V := fun j => D ∪ (range (j + 1)).image pt with hK
  have memK : ∀ j a, a ∈ K j ↔ a ∈ D ∨ ∃ i, i ≤ j ∧ pt i = a := by
    intro j a
    simp only [hK, mem_union, mem_image, mem_range, Nat.lt_succ_iff]
  have img : ∀ i, i ≤ d → pt i ∈ D ∪ M ∪ (range (d + 1)).image pt := fun i hi =>
    mem_union_right _ (mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩)
  have tail : ∀ j, j ≤ d → Tail G D (K j) (pt j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have p0 : pt 0 ∈ D := (hD0 0 (Nat.zero_le _)).2 rfl
      have e : K 0 = D := by
        ext a
        rw [memK]
        constructor
        · rintro (h | ⟨i, hi, rfl⟩)
          · exact h
          · rwa [Nat.le_zero.1 hi]
        · exact Or.inl
      rw [e]
      exact Tail.base _ p0
    | succ j ih =>
      intro hj
      have e : K (j + 1) = insert (pt (j + 1)) (K j) := by
        ext a
        rw [mem_insert, memK, memK]
        constructor
        · rintro (h | ⟨i, hi, rfl⟩)
          · exact Or.inr (Or.inl h)
          · by_cases c : i = j + 1
            · exact Or.inl (by rw [c])
            · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
        · rintro (rfl | h | ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨j + 1, le_rfl, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨i, by omega, rfl⟩
      have nD : pt (j + 1) ∉ D := fun h => by
        have := (hD0 _ hj).1 h
        omega
      have new : pt (j + 1) ∉ K j := by
        rw [memK]
        rintro (h | ⟨i, hi, h⟩)
        · exact nD h
        · have := inj i (j + 1) (by omega) hj h
          omega
      rw [e]
      refine Tail.step _ (ih (by omega)) new (path j (by omega)).symm (fun a ha hab => ?_)
      have aU : a ∈ D ∪ M ∪ (range (d + 1)).image pt := by
        rcases (memK j a).1 ha with h | ⟨i, hi, rfl⟩
        · exact mem_union_left _ (mem_union_left _ h)
        · exact img i (by omega)
      rcases adj _ _ hab (img _ hj) aU with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨i, hi, h⟩
      · exact absurd h nD
      · have jd := (hM0 _ hj).1 h
        rcases (memK j a).1 ha with q | ⟨i, hi, rfl⟩
        · exact absurd h' (disjoint_left.1 disj q)
        · have := (hM0 i (by omega)).1 h'
          omega
      · rcases h with ⟨u, v⟩ | ⟨v, u⟩
        · have ij := inj _ _ hj (by omega) u
          rcases (memK j a).1 ha with q | ⟨i', hi', q⟩
          · rw [v] at q
            have := (hD0 (i + 1) (by omega)).1 q
            omega
          · have := inj i' (i + 1) (by omega) (by omega) (q.trans v)
            omega
        · have ij := inj _ _ hj (by omega) u
          rw [v, show i = j by omega]
  refine ⟨D, M, K d, pt d, hD, hM, tail d le_rfl, ?_, ?_, ?_⟩
  · ext a
    rw [mem_inter, mem_singleton, memK]
    constructor
    · rintro ⟨h, q | ⟨i, hi, rfl⟩⟩
      · exact absurd h (disjoint_left.1 disj q)
      · rw [(hM0 i hi).1 h]
    · rintro rfl
      exact ⟨(hM0 d le_rfl).2 rfl, Or.inr ⟨d, le_rfl, rfl⟩⟩
  · intro a ha b hb hab
    have aU : a ∈ D ∪ M ∪ (range (d + 1)).image pt := by
      rcases (memK d a).1 ha with h | ⟨i, hi, rfl⟩
      · exact mem_union_left _ (mem_union_left _ h)
      · exact img i hi
    rcases adj _ _ hab aU (mem_union_left _ (mem_union_right _ hb)) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨i, hi, h⟩
    · exact absurd hb (disjoint_left.1 disj h)
    · left
      rcases (memK d a).1 ha with q | ⟨i, hi, rfl⟩
      · exact absurd h (disjoint_left.1 disj q)
      · rw [(hM0 i hi).1 h]
    · rcases h with ⟨u, v⟩ | ⟨v, u⟩
      · right
        rw [v] at hb ⊢
        rw [(hM0 (i + 1) (by omega)).1 hb]
      · rw [v] at hb
        have := (hM0 i (by omega)).1 hb
        omega
  · ext a
    simp only [mem_union, memK, mem_image, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
theorem chain_adj {B ι : Type} [Fintype B] [Fintype ι] {k : ι → ℕ} {s t : ι → B} {a b : B ⊕ Σ i, Fin (k i)}
    (h : (Chain k s t).Adj a b) : ∃ i, a ∈ Core.vset k s t {i} ∧ b ∈ Core.vset k s t {i} := by
  have key : ∀ a b, chainRel k s t a b → ∃ i, a ∈ Core.vset k s t {i} ∧ b ∈ Core.vset k s t {i} := by
    rintro (a | p) (b | q) h
    · obtain ⟨i, -, h1, h2⟩ := h
      exact ⟨i, Core.mem_inl.2 ⟨i, mem_singleton_self _, Or.inl h1⟩,
        Core.mem_inl.2 ⟨i, mem_singleton_self _, Or.inr h2⟩⟩
    · refine ⟨q.1, Core.mem_inl.2 ⟨q.1, mem_singleton_self _, ?_⟩, Core.mem_inr.2 (mem_singleton_self _)⟩
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    · exact h.elim
    · obtain ⟨h, -⟩ := h
      exact ⟨p.1, Core.mem_inr.2 (mem_singleton_self _), Core.mem_inr.2 (mem_singleton.2 h.symm)⟩
  rcases h.2 with h | h
  · exact key _ _ h
  · obtain ⟨i, p, q⟩ := key _ _ h
    exact ⟨i, q, p⟩
theorem fig8_split {r s m : ℕ} (hrs : (r = 3 ∧ s = m) ∨ (r = m ∧ s = 3)) (hm : 3 ≤ m) (φ : fig8 r s ↪g G) :
    Split3 G (rng φ) m := by
  have L : ∀ (i : Fin 2) (l : ℕ), 3 ≤ l → (![r - 1, s - 1] : Fin 2 → ℕ) i = l - 1 →
      IsCyc G ((Core.vset (![r - 1, s - 1] : Fin 2 → ℕ) (fun _ => (0 : Fin 1)) (fun _ => 0) {i}).map φ.toEmbedding) l :=
    fun i l hl hk => Core.loop_isCyc G BicW.wEmb BicW.peelCoreI BicVal.valCyc φ i l hl hk rfl
  have main : ∀ i j : Fin 2, i ≠ j → (![r - 1, s - 1] : Fin 2 → ℕ) i = 3 - 1 → (![r - 1, s - 1] : Fin 2 → ℕ) j = m - 1 →
      Split3 G (rng φ) m := by
    intro i j hij hi hj
    have D := L i 3 le_rfl hi
    have M := L j m hm hj
    set VD := Core.vset (![r - 1, s - 1] : Fin 2 → ℕ) (fun _ => (0 : Fin 1)) (fun _ => 0) {i} with hVD
    set VM := Core.vset (![r - 1, s - 1] : Fin 2 → ℕ) (fun _ => (0 : Fin 1)) (fun _ => 0) {j} with hVM
    have two : ∀ q : Fin 2, q = i ∨ q = j := fun q => by omega
    have wD : Sum.inl 0 ∈ VD := Core.mem_inl.2 ⟨i, mem_singleton_self _, Or.inl rfl⟩
    have wM : Sum.inl 0 ∈ VM := Core.mem_inl.2 ⟨j, mem_singleton_self _, Or.inl rfl⟩
    have inter : ∀ q, q ∈ VD → q ∈ VM → q = Sum.inl 0 := by
      rintro (b | p) h h'
      · rw [Subsingleton.elim b 0]
      · have a := mem_singleton.1 (Core.mem_inr.1 h)
        have b := mem_singleton.1 (Core.mem_inr.1 h')
        exact absurd (a.symm.trans b) hij
    refine ⟨VD.map φ.toEmbedding, VM.map φ.toEmbedding, VD.map φ.toEmbedding, φ (Sum.inl 0), D, M,
      Tail.base _ (mem_map_of_mem _ wD), ?_, ?_, ?_⟩
    · ext a
      rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨p, hp, rfl⟩ := mem_map.1 h
        obtain ⟨q, hq, e⟩ := mem_map.1 h'
        obtain rfl := φ.injective e
        rw [inter q hq hp]
        rfl
      · rintro rfl
        exact ⟨mem_map_of_mem _ wM, mem_map_of_mem _ wD⟩
    · intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := mem_map.1 ha
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hb
      have h : (fig8 r s).Adj p q := φ.map_adj_iff.1 hab
      obtain ⟨l, h1, h2⟩ := chain_adj h
      rcases two l with rfl | rfl
      · right
        rw [inter q h2 hq]
        rfl
      · left
        rw [inter p hp h1]
        rfl
    · ext a
      rw [mem_union]
      constructor
      · intro h
        obtain ⟨p, -, rfl⟩ := mem_map.1 h
        rcases p with b | p
        · left
          rw [Subsingleton.elim b 0]
          exact mem_map_of_mem _ wD
        · rcases two p.1 with h | h
          · exact Or.inl (mem_map_of_mem _ (Core.mem_inr.2 (mem_singleton.2 h)))
          · exact Or.inr (mem_map_of_mem _ (Core.mem_inr.2 (mem_singleton.2 h)))
      · rintro (h | h)
        all_goals
          obtain ⟨p, -, rfl⟩ := mem_map.1 h
          exact mem_map_of_mem _ (mem_univ _)
  rcases hrs with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · exact main 0 1 (by omega) (by simp [hr]) (by simp [hs])
  · exact main 1 0 (by omega) (by simp [hs]) (by simp [hr])
theorem dumb_split {r s m d : ℕ} (hrs : (r = 3 ∧ s = m) ∨ (r = m ∧ s = 3)) (hm : 3 ≤ m) (hd : 1 ≤ d)
    (φ : dumb r s d ↪g G) : Split3 G (rng φ) m := by
  have r3 : 3 ≤ r := by omega
  have s3 : 3 ≤ s := by omega
  set k : Fin 3 → ℕ := ![r - 1, s - 1, d - 1] with hk
  set src : Fin 3 → Fin 2 := ![0, 1, 0] with hsrc
  set tgt : Fin 3 → Fin 2 := ![0, 1, 1] with htgt
  have k2 : k 2 = d - 1 := by simp [hk]
  set nd : ℕ → Fin 2 ⊕ Σ i, Fin (k i) := fun j =>
    if j = 0 then Sum.inl 0 else if h : j - 1 < k 2 then Sum.inr ⟨2, ⟨j - 1, h⟩⟩ else Sum.inl 1 with hnd
  have nd0 : nd 0 = Sum.inl 0 := by simp [hnd]
  have ndd : nd d = Sum.inl 1 := by
    simp only [hnd]
    rw [if_neg (by omega), dif_neg (by omega)]
  have ndm : ∀ j, 0 < j → ∀ h : j - 1 < k 2, nd j = Sum.inr ⟨2, ⟨j - 1, h⟩⟩ := by
    intro j hj h
    simp only [hnd]
    rw [if_neg (by omega), dif_pos h]
  have cls : ∀ j, j ≤ d → (j = 0 ∧ nd j = Sum.inl 0) ∨ (j = d ∧ nd j = Sum.inl 1) ∨
      (0 < j ∧ j < d ∧ ∃ h : j - 1 < k 2, nd j = Sum.inr ⟨2, ⟨j - 1, h⟩⟩) := by
    intro j hj
    by_cases a : j = 0
    · exact Or.inl ⟨a, by rw [a, nd0]⟩
    by_cases b : j = d
    · exact Or.inr (Or.inl ⟨b, by rw [b, ndd]⟩)
    have h : j - 1 < k 2 := by omega
    exact Or.inr (Or.inr ⟨by omega, by omega, h, ndm j (by omega) h⟩)
  have inj : ∀ i j, i ≤ d → j ≤ d → nd i = nd j → i = j := by
    intro i j hi hj h
    rcases cls i hi with ⟨a, ea⟩ | ⟨a, ea⟩ | ⟨a, a', _, ea⟩ <;>
      rcases cls j hj with ⟨b, eb⟩ | ⟨b, eb⟩ | ⟨b, b', _, eb⟩ <;> rw [ea, eb] at h
    all_goals first
      | omega
      | (exact absurd (Sum.inl.inj h) (by decide))
      | (cases h; done)
      | (have h' := Sum.inr.inj h
         simp only [Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq, true_and] at h'
         omega)
  set V0 := Core.vset k src tgt {0} with hV0
  set V1 := Core.vset k src tgt {1} with hV1
  have inl0 : ∀ a : Fin 2, (Sum.inl a : Fin 2 ⊕ Σ i, Fin (k i)) ∈ V0 ↔ a = 0 := by
    intro a
    rw [hV0, Core.mem_inl]
    simp [hsrc, htgt, eq_comm]
  have inl1 : ∀ a : Fin 2, (Sum.inl a : Fin 2 ⊕ Σ i, Fin (k i)) ∈ V1 ↔ a = 1 := by
    intro a
    rw [hV1, Core.mem_inl]
    simp [hsrc, htgt, eq_comm]
  have nd_V0 : ∀ j, j ≤ d → (nd j ∈ V0 ↔ j = 0) := by
    intro j hj
    rcases cls j hj with ⟨a, ea⟩ | ⟨a, ea⟩ | ⟨a, a', _, ea⟩ <;> rw [ea]
    · rw [inl0]; simp [a]
    · rw [inl0]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · rw [hV0, Core.mem_inr, mem_singleton]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; omega
  have nd_V1 : ∀ j, j ≤ d → (nd j ∈ V1 ↔ j = d) := by
    intro j hj
    rcases cls j hj with ⟨a, ea⟩ | ⟨a, ea⟩ | ⟨a, a', _, ea⟩ <;> rw [ea]
    · rw [inl1]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · rw [inl1]; simp [a]
    · rw [hV1, Core.mem_inr, mem_singleton]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; omega
  have disj : ∀ q, q ∈ V0 → q ∈ V1 → False := by
    rintro (b | p) h h'
    · rw [inl0] at h
      rw [inl1, h] at h'
      exact absurd h' (by decide)
    · have a := mem_singleton.1 (Core.mem_inr.1 h)
      have b := mem_singleton.1 (Core.mem_inr.1 h')
      exact absurd (a.symm.trans b) (by decide)
  have cover : ∀ q, q ∈ V0 ∨ q ∈ V1 ∨ ∃ j, j ≤ d ∧ q = nd j := by
    rintro (b | ⟨i, y⟩)
    · have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl ((inl0 _).2 rfl)
      · exact Or.inr (Or.inl ((inl1 _).2 rfl))
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl (Core.mem_inr.2 (mem_singleton_self _))
      · exact Or.inr (Or.inl (Core.mem_inr.2 (mem_singleton_self _)))
      · refine Or.inr (Or.inr ⟨y.1 + 1, by have := y.2; omega, ?_⟩)
        rw [ndm (y.1 + 1) (by omega) (by have := y.2; omega)]
        rfl
  have third : ∀ a b, chainRel k src tgt a b → a ∈ Core.vset k src tgt {2} → b ∈ Core.vset k src tgt {2} →
      ∃ j, j < d ∧ ((a = nd j ∧ b = nd (j + 1)) ∨ (b = nd j ∧ a = nd (j + 1))) := by
    rintro (a | ⟨i, p⟩) (b | ⟨i', q⟩) h ha hb
    · obtain ⟨i, hi, h1, h2⟩ := h
      have i2 : i = 2 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simp [hk] at hi; omega
        · simp [hk] at hi; omega
        · rfl
      subst i2
      have d1 : d = 1 := by omega
      refine ⟨0, by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [nd0, ← h1]; simp [hsrc]
      · rw [show 0 + 1 = d by omega, ndd, ← h2]; simp [htgt]
    · have i2 : i' = 2 := mem_singleton.1 (Core.mem_inr.1 hb)
      subst i2
      have q2 := q.2
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h2
        refine ⟨0, by omega, Or.inl ⟨?_, ?_⟩⟩
        · rw [nd0, ← h1]; simp [hsrc]
        · rw [ndm (0 + 1) (by omega) (by omega)]
          congr 2
          exact Fin.ext h2
      · dsimp only at h2
        refine ⟨d - 1, by omega, Or.inr ⟨?_, ?_⟩⟩
        · rw [ndm (d - 1) (by omega) (by omega)]
          congr 2
          apply Fin.ext
          show q.1 = d - 1 - 1
          omega
        · rw [show d - 1 + 1 = d by omega, ndd, ← h1]; simp [htgt]
    · exact h.elim
    · have i2 : i = 2 := mem_singleton.1 (Core.mem_inr.1 ha)
      subst i2
      obtain ⟨h1, h2⟩ := h
      dsimp only at h1 h2
      subst h1
      have p2 := p.2
      have q2 := q.2
      refine ⟨p.1 + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [ndm (p.1 + 1) (by omega) (by omega)]
        rfl
      · rw [ndm (p.1 + 1 + 1) (by omega) (by omega)]
        congr 2
        apply Fin.ext
        show q.1 = p.1 + 1 + 1 - 1
        omega
  have adjM : ∀ a b, (dumb r s d).Adj a b → (a ∈ V0 ∧ b ∈ V0) ∨ (a ∈ V1 ∧ b ∈ V1) ∨
      ∃ j, j < d ∧ ((a = nd j ∧ b = nd (j + 1)) ∨ (b = nd j ∧ a = nd (j + 1))) := by
    intro a b h
    obtain ⟨i, ha, hb⟩ := chain_adj h
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · refine Or.inr (Or.inr ?_)
      rcases h.2 with c | c
      · exact third a b c ha hb
      · obtain ⟨j, hj, p⟩ := third b a c hb ha
        refine ⟨j, hj, ?_⟩
        rcases p with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inr ⟨p, q⟩
        · exact Or.inl ⟨p, q⟩
  have path : ∀ j, j < d → (dumb r s d).Adj (nd j) (nd (j + 1)) := by
    intro j hj
    have ne : nd j ≠ nd (j + 1) := fun h => by
      have := inj j (j + 1) (by omega) (by omega) h
      omega
    refine ⟨ne, ?_⟩
    rcases cls j (by omega) with ⟨a, ea⟩ | ⟨a, ea⟩ | ⟨a, a', ha, ea⟩
    · rcases cls (j + 1) (by omega) with ⟨b, eb⟩ | ⟨b, eb⟩ | ⟨b, b', hb, eb⟩
      · omega
      · rw [ea, eb]
        exact Or.inl ⟨2, k2.trans (by omega), by simp [hsrc], by simp [htgt]⟩
      · rw [ea, eb]
        refine Or.inl (Or.inl ⟨by simp [hsrc], ?_⟩)
        show j + 1 - 1 = 0
        omega
    · omega
    · rcases cls (j + 1) (by omega) with ⟨b, eb⟩ | ⟨b, eb⟩ | ⟨b, b', hb, eb⟩
      · omega
      · rw [ea, eb]
        refine Or.inr (Or.inr ⟨by simp [htgt], ?_⟩)
        show j - 1 + 1 = k 2
        omega
      · rw [ea, eb]
        refine Or.inl ⟨rfl, ?_⟩
        show j + 1 - 1 = j - 1 + 1
        omega
  have c0 : IsCyc G (V0.map φ.toEmbedding) r :=
    Core.loop_isCyc G BicW.wEmb BicW.peelCoreI BicVal.valCyc φ 0 r r3 (by simp [hk]) (by simp [hsrc, htgt])
  have c1 : IsCyc G (V1.map φ.toEmbedding) s :=
    Core.loop_isCyc G BicW.wEmb BicW.peelCoreI BicVal.valCyc φ 1 s s3 (by simp [hk]) (by simp [hsrc, htgt])
  have mm : ∀ (Vq : Finset (Fin 2 ⊕ Σ i, Fin (k i))) (q), φ q ∈ Vq.map φ.toEmbedding ↔ q ∈ Vq := by
    intro Vq q
    exact mem_map' φ.toEmbedding
  have main : ∀ (VD VM : Finset (Fin 2 ⊕ Σ i, Fin (k i))) (f : ℕ → Fin 2 ⊕ Σ i, Fin (k i)),
      IsCyc G (VD.map φ.toEmbedding) 3 → IsCyc G (VM.map φ.toEmbedding) m →
      (∀ i j, i ≤ d → j ≤ d → f i = f j → i = j) → (∀ j, j ≤ d → (f j ∈ VD ↔ j = 0)) →
      (∀ j, j ≤ d → (f j ∈ VM ↔ j = d)) → (∀ q, q ∈ VD → q ∈ VM → False) →
      (∀ q, q ∈ VD ∨ q ∈ VM ∨ ∃ j, j ≤ d ∧ q = f j) →
      (∀ a b, (dumb r s d).Adj a b → (a ∈ VD ∧ b ∈ VD) ∨ (a ∈ VM ∧ b ∈ VM) ∨
        ∃ j, j < d ∧ ((a = f j ∧ b = f (j + 1)) ∨ (b = f j ∧ a = f (j + 1)))) →
      (∀ j, j < d → (dumb r s d).Adj (f j) (f (j + 1))) → Split3 G (rng φ) m := by
    intro VD VM f D M finj fD fM dis cov fadj fpath
    have eq : rng φ = VD.map φ.toEmbedding ∪ VM.map φ.toEmbedding ∪ (range (d + 1)).image (fun j => φ (f j)) := by
      ext a
      constructor
      · intro h
        obtain ⟨q, -, rfl⟩ := mem_map.1 h
        rcases cov q with h | h | ⟨j, hj, rfl⟩
        · exact mem_union_left _ (mem_union_left _ (mem_map_of_mem _ h))
        · exact mem_union_left _ (mem_union_right _ (mem_map_of_mem _ h))
        · exact mem_union_right _ (mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩)
      · intro h
        rcases mem_union.1 h with h | h
        · rcases mem_union.1 h with h | h
          all_goals
            obtain ⟨q, -, rfl⟩ := mem_map.1 h
            exact mem_map_of_mem _ (mem_univ _)
        · obtain ⟨j, -, rfl⟩ := mem_image.1 h
          exact mem_map_of_mem _ (mem_univ _)
    rw [eq]
    refine dumbAbs G (fun j => φ (f j)) D M (fun i j hi hj h => finj i j hi hj (φ.injective h))
      (fun j hj => (mm _ _).trans (fD j hj)) (fun j hj => (mm _ _).trans (fM j hj)) ?_ ?_
      (fun j hj => φ.map_adj_iff.2 (fpath j hj))
    · rw [disjoint_map, disjoint_left]
      exact fun q a b => dis q a b
    intro u v huv hu hv
    rw [← eq] at hu hv
    obtain ⟨a, -, ea⟩ := mem_map.1 hu
    obtain ⟨b, -, eb⟩ := mem_map.1 hv
    have ea' : φ a = u := ea
    have eb' : φ b = v := eb
    subst ea' eb'
    rcases fadj a b (φ.map_adj_iff.1 huv) with ⟨p, q⟩ | ⟨p, q⟩ | ⟨j, hj, h⟩
    · exact Or.inl ⟨(mm _ _).2 p, (mm _ _).2 q⟩
    · exact Or.inr (Or.inl ⟨(mm _ _).2 p, (mm _ _).2 q⟩)
    · refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
      rcases h with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl ⟨by rw [p], by rw [q]⟩
      · exact Or.inr ⟨by rw [p], by rw [q]⟩
  have c0l : ∀ l, l = r → IsCyc G (V0.map φ.toEmbedding) l := fun l h => by rw [h]; exact c0
  have c1l : ∀ l, l = s → IsCyc G (V1.map φ.toEmbedding) l := fun l h => by rw [h]; exact c1
  rcases hrs with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · exact main V0 V1 nd (c0l 3 hr.symm) (c1l m hs.symm) inj nd_V0 nd_V1 disj cover adjM path
  · refine main V1 V0 (fun j => nd (d - j)) (c1l 3 hs.symm) (c0l m hr.symm) ?_ ?_ ?_ (fun q a b => disj q b a) ?_ ?_ ?_
    · intro i j hi hj h
      have := inj (d - i) (d - j) (by omega) (by omega) h
      omega
    · intro j hj
      rw [nd_V1 (d - j) (by omega)]
      omega
    · intro j hj
      rw [nd_V0 (d - j) (by omega)]
      omega
    · intro q
      rcases cover q with h | h | ⟨j, hj, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · refine Or.inr (Or.inr ⟨d - j, by omega, ?_⟩)
        show nd j = nd (d - (d - j))
        rw [show d - (d - j) = j by omega]
    · intro a b h
      rcases adjM a b h with p | p | ⟨j, hj, p⟩
      · exact Or.inr (Or.inl p)
      · exact Or.inl p
      · refine Or.inr (Or.inr ⟨d - j - 1, by omega, ?_⟩)
        have e1 : d - (d - j - 1) = j + 1 := by omega
        have e2 : d - (d - j - 1 + 1) = j := by omega
        simp only [e1, e2]
        rcases p with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inr ⟨q, p⟩
        · exact Or.inl ⟨q, p⟩
    · intro j hj
      have := (path (d - j - 1) (by omega)).symm
      rw [show d - j - 1 + 1 = d - j by omega] at this
      show (dumb r s d).Adj (nd (d - j)) (nd (d - (j + 1)))
      rwa [show d - (j + 1) = d - j - 1 by omega]
theorem triPos {x : ℝ} (hx : 0 < x) {D A : Finset V} (hD : IsCyc G D 3) (hA : Peel G D A) :
    Pos G Complex.reLm x A ∧ Pos G (-Complex.imLm) x A := by
  have eD : W G D x = (S x 5 : ℂ) + ((x : ℂ) - 2 * Complex.I) := by
    rw [hD.2.2.1 x hx, BicLeaf.zc_three]
  have forest : ∀ (f : ℂ →ₗ[ℝ] ℝ), 0 ≤ f 1 → ∀ y ∈ D, ∀ U, Peel G (D.erase y) U → Pos G f x U :=
    fun f hf y hy U hU => pos_forest G f hf hx U (BicW.peelTrans G (hD.2.2.2 y hy) hU)
  constructor
  · refine pos_peel G _ hx (K := D) ?_ (forest _ (by simp) ) A hA
    have s5p := S_nn hx 5
    refine ⟨by rw [eD]; simp; linarith, fun y hy => ?_⟩
    rw [eD, TriCut.cyc_path G D 3 hD y hy x hx]
    simp
    have := BicLeaf.xS hx (show 1 ≤ 4 by omega)
    linarith [show (4 : ℕ) + 1 = 5 from rfl]
  · refine pos_peel G _ hx (K := D) ?_ (forest _ (by simp) ) A hA
    refine ⟨by rw [eD]; simp, fun y hy => ?_⟩
    rw [eD, TriCut.cyc_path G D 3 hD y hy x hx]
    simp
theorem side {x : ℝ} (hx : 0 < x) {D A : Finset V} {e : V} (hD : IsCyc G D 3) (hA : Peel G D A) (he : e ∈ A) :
    ∃ y y' u u' : ℝ, W G (A.erase e) x = y - u * Complex.I ∧
      W G A x - x * W G (A.erase e) x = y' - u' * Complex.I ∧ Side x A.card y y' u u' := by
  obtain ⟨c3, cer, a0, a1, a2, b0, b1, b2⟩ := zside G hx hD hA he
  have P := triPos G hx hD hA
  have m1 := P.1.2 e he
  have m2 := P.2.2 e he
  simp only [LinearMap.neg_apply, Complex.imLm_coe, Complex.reLm_coe] at m1 m2
  have PA : Peel G (D.erase e) (A.erase e) := by
    have Q := BicW.peelSub G hA (A.erase e) (erase_subset _ _)
    rwa [BicLeaf.inter_erase (BicLeaf.peel_sub hA)] at Q
  have im1 := tri_im G hx D hD A hA
  have inD : e ∈ D → (W G (A.erase e) x).im = 0 ∧ (W G (A.erase e) x).re ≤ S x (A.card + 1) := by
    intro h
    have F := BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx _ (BicW.peelTrans G (hD.2.2.2 e h) PA)
    refine ⟨F.2.2, ?_⟩
    have := F.2.1
    rwa [show (A.erase e).card + 2 = A.card + 1 by omega] at this
  have outD : e ∉ D → Peel G D (A.erase e) := fun h => by rwa [erase_eq_of_notMem h] at PA
  have im0 : (W G (A.erase e) x).im ≤ 0 := by
    by_cases h : e ∈ D
    · exact (inD h).1.le
    · exact tri_im G hx D hD _ (outD h)
  have h1 : (W G (A.erase e) x).re ≤ Pf x A.card := by
    refine b1.trans (le_of_eq ?_)
    unfold hc Pf
    rw [zp3, show A.card - 1 + 2 = A.card + 1 by omega, show A.card + 1 - 3 = A.card - 2 by omega]
  have h2 : (W G A x).re ≤ Pf x (A.card + 1) := by
    refine a1.trans (le_of_eq ?_)
    unfold hc Pf
    rw [zp3, show A.card + 1 + 1 = A.card + 2 by omega, show A.card + 1 - 2 = A.card + 2 - 3 by omega]
  have h3 : -(W G (A.erase e) x).im ≤ Qf x A.card := by
    refine (neg_le_abs _).trans (b2.trans (le_of_eq ?_))
    unfold Qf
    rw [g3, show A.card + 1 - 3 = A.card - 2 by omega]
  have h4 : -(W G A x).im ≤ Qf x (A.card + 1) := by
    refine (neg_le_abs _).trans (a2.trans (le_of_eq ?_))
    unfold Qf
    rw [g3, show A.card + 1 - 2 = A.card + 2 - 3 by omega]
  refine ⟨(W G (A.erase e) x).re, (W G A x).re - x * (W G (A.erase e) x).re, -(W G (A.erase e) x).im,
    -(W G A x).im - x * -(W G (A.erase e) x).im, ?_, ?_, c3, b0, by linarith, by linarith, by linarith, h1,
    by linarith, h3, by linarith, fun h4' => ?_⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp <;> ring
  by_cases h : e ∈ D
  · refine Or.inl ⟨by rw [(inD h).1, neg_zero], ?_⟩
    have := (inD h).2
    rwa [h4'] at this
  · refine Or.inr ?_
    have sub : D ⊆ A.erase e := BicLeaf.peel_sub (outD h)
    have eq : D = A.erase e := eq_of_subset_of_card_le sub (by
      have := hD.2.1
      omega)
    rw [← eq, hD.2.2.1 x hx, BicLeaf.zc_three]
    simp
theorem caseI {x : ℝ} (hx : 0 < x) {C D M K X Z T : Finset V} {m : ℕ} {e w : V} (hC : IsCyc G C 3)
    (hD : IsCyc G D 3) (hM : IsCyc G M m) (hm3 : m ≠ 3) (tl : Tail G D K e) (MK : M ∩ K = {e}) (sKM : Sep G K M e)
    (hX : Peel G (K ∪ M) X) (hZ : Peel G C Z) (wM : w ∈ M) (wZ : w ∈ Z) (eT : T = X ∪ Z) (eI : X ∩ Z = {w})
    (sXZ : Sep G X Z w) : |(W G T x).re| ≤ t3A m T.card x ∧ |(W G T x).im| ≤ t3B m T.card x := by
  have hm : 4 ≤ m := by
    have := hM.1
    omega
  have eMK : e ∈ M ∩ K := by rw [MK]; exact mem_singleton_self e
  obtain ⟨eM, eK⟩ := mem_inter.1 eMK
  have KM : K ∩ M = {e} := by rw [inter_comm]; exact MK
  have hE : EndCyc G M K K e m :=
    ⟨hM, MK, fun a ha b hb hab => (sKM b hb a ha hab.symm).symm, Peel.base⟩
  obtain ⟨v, vK, A, H, eX, eAH, sAH, hA, hH⟩ := TriLoss.split G hE ⟨e, eK⟩ (T := X) (by rwa [union_comm])
  have KA := BicLeaf.peel_sub hA
  have MH := BicLeaf.peel_sub hH
  have ve : v = e := by
    have : e ∈ A ∩ H := mem_inter.2 ⟨KA eK, MH eM⟩
    rw [eAH, mem_singleton] at this
    exact this.symm
  subst v
  have eA := KA eK
  have eH := MH eM
  have wH := MH wM
  have PA : Peel G D A := BicW.peelTrans G (Tail.peel G tl) hA
  obtain ⟨y1, y1', u1, u1', a1, d1, S1⟩ := side G hx hD PA eA
  obtain ⟨y2, y2', u2, u2', a2, d2, S2⟩ := side G hx hC hZ wZ
  have AX : A ⊆ X := by rw [eX]; exact subset_union_left
  have HX : H ⊆ X := by rw [eX]; exact subset_union_right
  have HA : H ∩ A = {e} := by rw [inter_comm]; exact eAH
  have sHA : Sep G H A e := sep_symm G sAH
  have wX := HX wH
  have F := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx M m hM H hH
  have ringPos : Pos G Complex.reLm x H := by
    refine pos_peel G _ hx (K := M) ?_ (fun y hy U hU => pos_forest G _ (by simp) hx U
      (BicW.peelTrans G (hM.2.2.2 y hy) hU)) H hH
    have e1 : (W G M x).re = S x (m + 2) + S x m + f2 m - h0 m := by
      rw [hM.2.2.1 x hx, Complex.add_re, Complex.ofReal_re, zc_re]; ring
    have low : x * S x (m + 1) ≤ (W G M x).re := by
      rw [e1, S_rec x m]
      have f := f2_nn m
      have : h0 m ≤ 2 * S x m := by
        unfold h0
        split_ifs with h
        · have := S_even hx (m / 2)
          rw [show 2 * (m / 2) = m by omega] at this
          linarith
        · linarith [S_nn hx m]
      linarith
    refine ⟨by rw [Complex.reLm_coe]; exact (mul_nonneg hx.le (S_nn hx _)).trans low, fun y hy => ?_⟩
    rw [Complex.reLm_coe, TriCut.cyc_path G M m hM y hy x hx, Complex.ofReal_re]
    exact low
  have del : ∀ z ∈ M, z ∈ H → Peel G ∅ (H.erase z) := by
    intro z hz _
    have Q := BicW.peelSub G hH (H.erase z) (erase_subset _ _)
    rw [BicLeaf.inter_erase MH] at Q
    exact BicW.peelTrans G (hM.2.2.2 z hz) Q
  have forest : ∀ U, Peel G ∅ U → 0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) ∧ (W G U x).im = 0 :=
    fun U h => BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx U h
  have cardH : ∀ z ∈ H, (H.erase z).card + 2 = H.card + 1 := by
    intro z hz
    rw [card_erase_of_mem hz]
    have := card_pos.2 ⟨z, hz⟩
    omega
  have Pe := del e eM eH
  have Fe := forest _ Pe
  rw [cardH e eH] at Fe
  have mr : m ≤ H.card := hM.2.1 ▸ card_le_card MH
  obtain ⟨hwv, hewv, wx, h0w, hwU, h0ew, hewU, m2, m3, m4⟩ : ∃ hwv hewv : ℝ,
      W G (X.erase w) x = (hwv : ℂ) * W G (A.erase e) x
        + (hewv : ℂ) * (W G A x - x * W G (A.erase e) x) ∧ 0 ≤ hwv ∧ hwv ≤ S x (H.card + 1) ∧ 0 ≤ hewv ∧
      hewv ≤ S x H.card ∧ x * hwv ≤ (W G H x).re ∧ x * hewv ≤ hwv ∧ x * hewv ≤ (W G (H.erase e) x).re := by
    by_cases we : w = e
    · subst w
      have d : Disjoint (H.erase e) (A.erase e) := by
        refine disjoint_left.2 (fun a p q => ?_)
        have : a ∈ H ∩ A := mem_inter.2 ⟨mem_of_mem_erase p, mem_of_mem_erase q⟩
        rw [HA, mem_singleton] at this
        exact (mem_erase.1 p).1 this
      have n : ∀ a ∈ H.erase e, ∀ b ∈ A.erase e, ¬ G.Adj a b := by
        intro a p b q hab
        rcases sHA a (mem_of_mem_erase p) b (mem_of_mem_erase q) hab with h | h
        · exact (mem_erase.1 p).1 h
        · exact (mem_erase.1 q).1 h
      have eq : X.erase e = H.erase e ∪ A.erase e := by rw [eX, erase_union_distrib, union_comm]
      have me := ringPos.2 e eH
      simp only [Complex.reLm_coe] at me
      refine ⟨(W G (H.erase e) x).re, 0, ?_, Fe.1, Fe.2.1, le_rfl, S_nn hx _, me, ?_, ?_⟩
      · rw [eq, BicW.wDisj V G _ _ x d n, ← real_of Fe.2.2]
        simp
      · simpa using Fe.1
      · simpa using Fe.1
    · have wHe : w ∈ H.erase e := mem_erase.2 ⟨we, wH⟩
      have wA : w ∉ A := by
        intro h
        have : w ∈ H ∩ A := mem_inter.2 ⟨wH, h⟩
        rw [HA, mem_singleton] at this
        exact we this
      have Pw := del w wM wH
      have Fw := forest _ Pw
      rw [cardH w wH] at Fw
      have Pew : Peel G ∅ ((H.erase e).erase w) := by
        have Q := BicW.peelSub G Pe ((H.erase e).erase w) (erase_subset _ _)
        rwa [empty_inter] at Q
      have Few := forest _ Pew
      have cew : ((H.erase e).erase w).card + 2 = H.card := by
        rw [card_erase_of_mem wHe, card_erase_of_mem eH]
        have := hM.1
        omega
      rw [cew] at Few
      have swap : (H.erase w).erase e = (H.erase e).erase w := erase_right_comm
      have I : H.erase w ∩ A = {e} := by
        rw [erase_inter, HA, erase_eq_of_notMem]
        simpa using we
      have sp : Sep G (H.erase w) A e := fun a ha b hb hab => sHA a (mem_of_mem_erase ha) b hb hab
      have eq : X.erase w = H.erase w ∪ A := by
        rw [eX, erase_union_distrib, erase_eq_of_notMem wA, union_comm]
      have mw := ringPos.2 w wH
      have mf1 := (pos_forest G Complex.reLm (by simp) hx _ Pe).2 w wHe
      have mf2 := (pos_forest G Complex.reLm (by simp) hx _ Pw).2 e (mem_erase.2 ⟨Ne.symm we, eH⟩)
      simp only [Complex.reLm_coe] at mw mf1 mf2
      rw [swap] at mf2
      refine ⟨(W G (H.erase w) x).re, (W G ((H.erase e).erase w) x).re, ?_, Fw.1, Fw.2.1, Few.1, Few.2.1,
        mw, mf2, mf1⟩
      rw [eq, TriCut.glue G (H.erase w) A e x I sp, swap, ← real_of Fw.2.2, ← real_of Few.2.2]
      ring
  have me := ringPos.2 e eH
  simp only [Complex.reLm_coe] at me
  have WX : W G X x = W G H x * W G (A.erase e) x
      + ((W G (H.erase e) x).re : ℂ) * (W G A x - x * W G (A.erase e) x) := by
    rw [eX, union_comm, TriCut.glue G H A e x HA sHA, ← real_of Fe.2.2]
    ring
  have WT : W G T x = W G X x * W G (Z.erase w) x + W G (X.erase w) x * (W G Z x - x * W G (Z.erase w) x) := by
    rw [eT, TriCut.glue G X Z w x eI sXZ]
    ring
  have cX : X.card + 1 = H.card + A.card := by
    have := card_union_add_card_inter A H
    rw [eAH, card_singleton, ← eX] at this
    omega
  have cT : T.card + 1 = X.card + Z.card := by
    have := card_union_add_card_inter X Z
    rw [eI, card_singleton, ← eT] at this
    omega
  set H1 := (W G H x).re with hH1
  set Hi := (W G H x).im with hHi
  set he := (W G (H.erase e) x).re with hhe
  have Hsplit : W G H x = (H1 : ℂ) + Hi * Complex.I := (Complex.re_add_im _).symm
  have key : W G T x = ((H1 : ℂ) + Hi * Complex.I) * (y1 - u1 * Complex.I) * (y2 - u2 * Complex.I)
      + (he : ℂ) * (y1' - u1' * Complex.I) * (y2 - u2 * Complex.I)
      + (hwv : ℂ) * (y1 - u1 * Complex.I) * (y2' - u2' * Complex.I)
      + (hewv : ℂ) * (y1' - u1' * Complex.I) * (y2' - u2' * Complex.I) := by
    rw [WT, WX, wx, d1, d2, a1, a2, Hsplit]
    ring
  have hre : (W G T x).re = Fr H1 he hwv hewv y1 y1' y2 y2' - Fr H1 he hwv hewv u1 u1' u2 u2'
      + (u1 * y2 + y1 * u2) * Hi := by
    rw [key]
    unfold Fr
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have him : (W G T x).im = -(Fr H1 he hwv hewv u1 u1' y2 y2') - Fr H1 he hwv hewv y1 y1' u2 u2'
      + (y1 * y2 - u1 * u2) * Hi := by
    rw [key]
    unfold Fr
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre, him]
  have hn : T.card + 2 = A.card + Z.card + H.card := by omega
  refine bounds hx hm mr hn S1 S2 F.1 F.2.1 F.2.2 Fe.1 h0w h0ew Fe.2.1 hwU hewU me m2 m3 m4 (fun h => ?_)
  have HM : M = H := eq_of_subset_of_card_le MH (by rw [hM.2.1, h])
  rw [hH1, ← HM, hM.2.2.1 x hx, Complex.add_re, Complex.ofReal_re]
  unfold zc
  simp
  ring
theorem mid {x : ℝ} (hx : 0 < x) {C R K0 T : Finset V} {u : V} {m : ℕ} (hm3 : m ≠ 3) (hE : EndCyc G C R K0 u 3)
    (hP : Peel G (C ∪ R) T) (hS3 : Split3 G K0 m) :
    |(W G T x).re| ≤ t3A m T.card x ∧ |(W G T x).im| ≤ t3B m T.card x := by
  obtain ⟨D, M, K, e, hD, hM, tl, MK, sKM, eK0⟩ := hS3
  have hC := hE.1
  have eMK : e ∈ M ∩ K := by rw [MK]; exact mem_singleton_self e
  obtain ⟨eM, eK⟩ := mem_inter.1 eMK
  have hne : K0.Nonempty := ⟨e, by rw [eK0]; exact mem_union_left _ eK⟩
  obtain ⟨v, vK0, X, Z, eT, eI, sXZ, hX, hZ⟩ := TriLoss.split G hE hne hP
  have vXZ : v ∈ X ∩ Z := by rw [eI]; exact mem_singleton_self v
  obtain ⟨vX, vZ⟩ := mem_inter.1 vXZ
  obtain ⟨Zc, U, eZ, dZ, nZ, pc, pu, tails⟩ := zdec G hZ
  have K0X := BicLeaf.peel_sub hX
  rw [eK0] at hX
  have KX : K ⊆ X := fun a h => K0X (by rw [eK0]; exact mem_union_left _ h)
  have MX : M ⊆ X := fun a h => K0X (by rw [eK0]; exact mem_union_right _ h)
  have ZcZ : Zc ⊆ Z := by rw [eZ]; exact subset_union_left
  have UZ : U ⊆ Z := by rw [eZ]; exact subset_union_right
  have XZ : ∀ a, a ∈ X → a ∈ Z → a = v := by
    intro a p q
    have : a ∈ X ∩ Z := mem_inter.2 ⟨p, q⟩
    rwa [eI, mem_singleton] at this
  by_cases hv : v ∈ Zc
  swap
  ·
    have vU : v ∈ U := by
      rw [eZ] at vZ
      rcases mem_union.1 vZ with h | h
      · exact absurd h hv
      · exact h
    have eZc : e ∉ Zc := fun h => hv (XZ e (KX eK) (ZcZ h) ▸ h)
    have noX : ∀ a ∈ X, ∀ b ∈ Zc, ¬ G.Adj a b := by
      intro a ha b hb hab
      rcases sXZ a ha b (ZcZ hb) hab with h | h
      · exact nZ b hb v vU (h ▸ hab.symm)
      · exact hv (h ▸ hb)
    have XZc : ∀ a, a ∈ X → a ∉ Zc := fun a p q => hv (XZ a p (ZcZ q) ▸ q)
    have UZc : ∀ a, a ∈ U → a ∉ Zc := fun a p q => disjoint_left.1 dZ q p
    have X' : Peel G (K ∪ M) (X ∪ U) := by
      have f := reroot G pu v vU
      have := punion G (B := {v}) hX f
        (fun a ha => by
          obtain ⟨p, q⟩ := mem_inter.1 ha
          have av := XZ a p (UZ q)
          exact mem_inter.2 ⟨by rw [av, ← eK0]; exact vK0, mem_singleton.2 av⟩)
        (fun a ha b hb hab => by
          rcases sXZ a ha b (UZ hb) hab with h | h
          · exact Or.inl (mem_inter.2 ⟨ha, h ▸ vU⟩)
          · exact Or.inr (mem_inter.2 ⟨h ▸ vX, hb⟩))
      rwa [union_eq_left.2 (singleton_subset_iff.2 (show v ∈ K ∪ M by rw [← eK0]; exact vK0))] at this
    refine caseI G hx hC hD hM hm3 tl MK sKM X' (Z := insert e Zc) (Peel.add e pc eZc (fun a ha b _ hab => absurd hab
      (noX e (KX eK) a ha))) eM (mem_insert_self _ _) ?_ ?_ ?_
    · rw [eT, eZ]
      ext a
      simp only [mem_union, mem_insert]
      constructor
      · rintro (p | q | q)
        · exact Or.inl (Or.inl p)
        · exact Or.inr (Or.inr q)
        · exact Or.inl (Or.inr q)
      · rintro ((p | q) | rfl | q)
        · exact Or.inl p
        · exact Or.inr (Or.inr q)
        · exact Or.inl (KX eK)
        · exact Or.inr (Or.inl q)
    · ext a
      rw [mem_inter, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨p, q | q⟩
        · exact q
        rcases p with p | p
        · exact absurd q (XZc a p)
        · exact absurd q (UZc a p)
      · rintro rfl
        exact ⟨Or.inl (KX eK), Or.inl rfl⟩
    · intro a ha b hb hab
      rcases mem_insert.1 hb with h | h
      · exact Or.inr h
      rcases mem_union.1 ha with p | p
      · exact absurd hab (noX a p b h)
      · exact absurd hab.symm (nZ b h a p)
  by_cases vK : v ∈ K
  swap
  ·
    have vM : v ∈ M := by
      rw [eK0] at vK0
      rcases mem_union.1 vK0 with h | h
      · exact absurd h vK
      · exact h
    exact caseI G hx hC hD hM hm3 tl MK sKM hX hZ vM vZ eT eI sXZ
  obtain ⟨J, JZc, tJ, pJ⟩ := tails v hv
  obtain ⟨K', K'K, tK', pK'⟩ := trunc G tl v vK
  have JZ : J ⊆ Z := JZc.trans ZcZ
  have vJ := Tail.mem G tJ
  have vK' := Tail.mem G tK'
  have I' : J ∩ K' = {v} := by
    ext a
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨p, q⟩
      exact XZ a (KX (K'K q)) (JZ p)
    · rintro rfl
      exact ⟨vJ, vK'⟩
  have S' : Sep G K' J v := fun a ha b hb hab => sXZ a (KX (K'K ha)) b (JZ hb) hab
  obtain ⟨K2, e2, t2, i2, s2, u2⟩ := join G tJ K' tK' I' S'
  have two := bell G hD hC t2 i2 s2
  rw [u2] at two
  have hE2 : EndCyc G M K K e m :=
    ⟨hM, MK, fun a ha b hb hab => (sKM b hb a ha hab.symm).symm, Peel.base⟩
  obtain ⟨v', v'K, A, H, eX, eAH, sAH, hA, hH⟩ := TriLoss.split G hE2 ⟨e, eK⟩ (T := X) (by rwa [union_comm])
  have KA := BicLeaf.peel_sub hA
  have MH := BicLeaf.peel_sub hH
  have ve : v' = e := by
    have : e ∈ A ∩ H := mem_inter.2 ⟨KA eK, MH eM⟩
    rw [eAH, mem_singleton] at this
    exact this.symm
  subst v'
  have AX : A ⊆ X := by rw [eX]; exact subset_union_left
  have HX : H ⊆ X := by rw [eX]; exact subset_union_right
  have eA := KA eK
  have eH := MH eM
  have vA : v ∈ A := KA vK
  have pJZ : Peel G J Z := by
    have := punion G (B := ∅) pJ pu
      (fun a ha => by
        obtain ⟨p, q⟩ := mem_inter.1 ha
        exact absurd q (disjoint_left.1 dZ p))
      (fun a ha b hb hab => absurd hab (nZ a ha b hb))
    rwa [union_empty, ← eZ] at this
  have pY : Peel G (K' ∪ J) (A ∪ Z) := by
    refine punion G (BicW.peelTrans G pK' hA) pJZ (fun a ha => ?_) (fun a ha b hb hab => ?_)
    · obtain ⟨p, q⟩ := mem_inter.1 ha
      rw [XZ a (AX p) q]
      exact mem_inter.2 ⟨vK', vJ⟩
    · have vAZ : v ∈ A ∩ Z := mem_inter.2 ⟨vA, vZ⟩
      rcases sXZ a (AX ha) b hb hab with h | h
      · exact Or.inl (h ▸ vAZ)
      · exact Or.inr (h ▸ vAZ)
  have eY : e ∈ A ∪ Z := mem_union_left _ eA
  have MY : M ∩ (A ∪ Z) = {e} := by
    ext a
    rw [mem_inter, mem_union, mem_singleton]
    constructor
    · rintro ⟨p, q | q⟩
      · have : a ∈ A ∩ H := mem_inter.2 ⟨q, MH p⟩
        rwa [eAH, mem_singleton] at this
      · have av := XZ a (MX p) q
        have : a ∈ M ∩ K := mem_inter.2 ⟨p, av ▸ vK⟩
        rwa [MK, mem_singleton] at this
    · rintro rfl
      exact ⟨eM, Or.inl eA⟩
  have sep : ∀ a ∈ H, ∀ b ∈ A ∪ Z, G.Adj a b → a = e ∨ b = e := by
    intro a ha b hb hab
    rcases mem_union.1 hb with q | q
    · exact (sAH b q a ha hab.symm).symm
    rcases sXZ a (HX ha) b q hab with h | h
    · have : a ∈ K := h ▸ vK
      have aA := KA this
      have : a ∈ A ∩ H := mem_inter.2 ⟨aA, ha⟩
      rw [eAH, mem_singleton] at this
      exact Or.inl this
    · rcases sAH v vA a ha (h ▸ hab.symm) with p | p
      · exact Or.inr (h.trans p)
      · exact Or.inl p
  have hE3 : EndCyc G M (A ∪ Z) (K' ∪ J) e m :=
    ⟨hM, MY, fun a ha b hb hab => sep a (MH ha) b hb hab, pY⟩
  have pT : Peel G (M ∪ (A ∪ Z)) T := by
    have := punion G (A := A ∪ Z) (X := A ∪ Z) (B := M) (Z := H) Peel.base hH
      (fun a ha => by
        obtain ⟨p, q⟩ := mem_inter.1 ha
        have ae : a = e := by
          rcases mem_union.1 p with p | p
          · have : a ∈ A ∩ H := mem_inter.2 ⟨p, q⟩
            rwa [eAH, mem_singleton] at this
          · have av := XZ a (HX q) p
            have : a ∈ A ∩ H := mem_inter.2 ⟨av ▸ vA, q⟩
            rwa [eAH, mem_singleton] at this
        exact mem_inter.2 ⟨ae ▸ eY, ae ▸ eM⟩)
      (fun a ha b hb hab => by
        have eAZH : e ∈ (A ∪ Z) ∩ H := mem_inter.2 ⟨eY, eH⟩
        rcases sep b hb a ha hab.symm with h | h
        · exact Or.inr (h ▸ eAZH)
        · exact Or.inl (h ▸ eAZH))
    have e1 : A ∪ Z ∪ M = M ∪ (A ∪ Z) := union_comm _ _
    have e2' : A ∪ Z ∪ H = T := by
      rw [eT, eX]
      ext a
      simp only [mem_union]
      tauto
    rwa [e1, e2'] at this
  exact lttMain G hx hE3 two pT
end
theorem lTTE : Tri.LTTE := by
  intro V _ G C R K0 T u r s t m hpair hE hK hP _ hTe x hx
  have other : t = 3 → ∀ r' s' : ℕ, (r' = 3 ∧ s' = m) ∨ (r' = m ∧ s' = 3) → TwoEmb G K0 r' s' → IsTwo G K0 r' s' →
      |(W G T x).re| ≤ t3A m T.card x ∧ |(W G T x).im| ≤ t3B m T.card x := by
    intro ht r' s' hrs emb two
    subst ht
    by_cases hm : m = 3
    · subst hm
      have : r' = 3 ∧ s' = 3 := by omega
      rw [this.1, this.2] at two
      exact lttMain G hx hE two hP
    have m3 : 3 ≤ m := by
      have := two.1
      have := two.2.1
      omega
    have sp : Split3 G K0 m := by
      rcases emb with ⟨φ, h⟩ | ⟨d, hd, φ, h⟩
      · rw [← h]; exact fig8_split G hrs m3 φ
      · rw [← h]; exact dumb_split G hrs m3 hd φ
    exact mid G hx hm hE hP sp
  rcases hpair with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h1 h2 h3
    exact lttMain G hx hE hK hP
  · exact other h3 r s (Or.inl ⟨h1, h2⟩) hTe hK
  · exact other h3 r s (Or.inr ⟨h1, h2⟩) hTe hK
end Tri.TriMid

end

section

namespace Bic.BicEven
open Bic
theorem mono {x : ℝ} (hx : 0 < x) (j k : ℕ) : S x j ≤ S x (j + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine le_trans ih ?_
    rw [show j + 2 * (k + 1) = (j + 2 * k) + 2 by ring, S_rec]
    have := mul_nonneg hx.le (S_nn hx (j + 2 * k + 1))
    linarith
theorem mono' {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i ≤ j) (hp : (j - i) % 2 = 0) : S x i ≤ S x j := by
  have := mono hx i ((j - i) / 2)
  rwa [show i + 2 * ((j - i) / 2) = j by omega] at this
theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := by
  have := S_nn hx r
  unfold zp f2; split <;> linarith
theorem twB_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twB r s n x := by
  have h1 := zp_nn hx r
  have h2 := zp_nn hx s
  have h3 : 0 ≤ g2 r := by unfold g2; split <;> norm_num
  have h4 : 0 ≤ g2 s := by unfold g2; split <;> norm_num
  have := S_nn hx (n + 2 - r)
  have := S_nn hx (n + 2 - s)
  have := S_nn hx (n + 2 - r - s)
  unfold twB; positivity
end Bic.BicEven

end

section

namespace Bic.BicOdd
open Bic
theorem mono {x : ℝ} (hx : 0 < x) (m n : ℕ) (h : m ≤ n) (hp : (n - m) % 2 = 0) : S x m ≤ S x n := by
  have key : ∀ k, S x m ≤ S x (m + 2 * k) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine le_trans ih ?_
      rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by ring, S_rec]
      have := mul_nonneg hx.le (S_nn hx (m + 2 * k + 1))
      linarith
  have := key ((n - m) / 2)
  rwa [show m + 2 * ((n - m) / 2) = n by omega] at this
theorem qe {x : ℝ} (hx : 0 < x) (c d : ℕ) : ∀ j,
    S x (c + 2 * j + 2) * S x (d + 2 * j + 2) ≤ S x (2 * j + 2) * S x (c + d + 2 * j + 2)
  | 0 => by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    rw [S_two, one_mul, S_add]
    have := mul_nonneg (S_nn hx (c + 1)) (S_nn hx (d + 1))
    linarith
  | (j + 1) => by
    have ih := qe hx c d j
    have h1 := S_add x (c + 2 * j + 2) (d + 2 * j + 2)
    have h2 := S_add x (c + 2 * j + 1) (d + 2 * j + 1)
    have h3 := S_add x (2 * j + 2) (c + d + 2 * j + 2)
    have h4 := S_add x (2 * j + 1) (c + d + 2 * j + 1)
    ring_nf at ih h1 h2 h3 h4 ⊢
    linarith
theorem qo {x : ℝ} (hx : 0 < x) (c d : ℕ) : ∀ j,
    S x (2 * j + 3) * S x (c + d + 2 * j + 3) ≤ S x (c + 2 * j + 3) * S x (d + 2 * j + 3)
  | 0 => by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    have h1 := S_add x (c + 1) (d + 1)
    have h2 := S_add x c d
    have h3 := S_rec x (c + d + 2)
    have h4 : S x (c + d + 2) ≥ S x (c + 2) * S x (d + 2) := by
      have := mul_nonneg (S_nn hx (c + 1)) (S_nn hx (d + 1))
      linarith
    rw [S_three]
    ring_nf at h1 h3 h4 ⊢
    linarith
  | (j + 1) => by
    have ih := qo hx c d j
    have h1 := S_add x (c + 2 * j + 3) (d + 2 * j + 3)
    have h2 := S_add x (c + 2 * j + 2) (d + 2 * j + 2)
    have h3 := S_add x (2 * j + 3) (c + d + 2 * j + 3)
    have h4 := S_add x (2 * j + 2) (c + d + 2 * j + 2)
    ring_nf at ih h1 h2 h3 h4 ⊢
    linarith
theorem q4 {x : ℝ} (hx : 0 < x) (a b m : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hm : m + 4 = a + b) :
    S x a * S x b ≤ S x 4 * S x m := by
  have key : ∀ a b m : ℕ, 3 ≤ a → a ≤ b → m + 4 = a + b → S x a * S x b ≤ S x 4 * S x m := by
    intro a b m ha hab hm
    by_cases h : 4 ≤ a
    · have := qe hx (a - 4) (b - 4) 1
      rwa [show a - 4 + 2 * 1 + 2 = a by omega, show b - 4 + 2 * 1 + 2 = b by omega,
        show a - 4 + (b - 4) + 2 * 1 + 2 = m by omega] at this
    · obtain rfl : a = 3 := by omega
      by_cases h4 : 4 ≤ b
      · have := qo hx 1 (b - 4) 0
        rw [show 1 + (b - 4) + 2 * 0 + 3 = b by omega, show 1 + 2 * 0 + 3 = 4 by omega,
          show b - 4 + 2 * 0 + 3 = m by omega, show 2 * 0 + 3 = 3 by omega] at this
        exact this
      · obtain rfl : b = 3 := by omega
        obtain rfl : m = 2 := by omega
        have e : S x 4 = x * x + 1 := by rw [S_rec, S_three, S_two]
        rw [e, S_two, S_three]
        linarith
  rcases Nat.le_total a b with h | h
  · exact key a b m ha h hm
  · rw [mul_comm]
    exact key b a m hb h (by omega)
theorem q6 {x : ℝ} (hx : 0 < x) (a b m : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (ha4 : a ≠ 4) (hb4 : b ≠ 4)
    (hm : m + 6 = a + b) (h12 : 12 ≤ a + b) : S x a * S x b ≤ S x 6 * S x m := by
  have key : ∀ a b m : ℕ, 3 ≤ a → a ≤ b → a ≠ 4 → m + 6 = a + b → 12 ≤ a + b → S x a * S x b ≤ S x 6 * S x m := by
    intro a b m ha hab ha4 hm h12
    by_cases h : 6 ≤ a
    · have := qe hx (a - 6) (b - 6) 2
      rwa [show a - 6 + 2 * 2 + 2 = a by omega, show b - 6 + 2 * 2 + 2 = b by omega,
        show a - 6 + (b - 6) + 2 * 2 + 2 = m by omega] at this
    · have h35 : a = 3 ∨ a = 5 := by omega
      rcases h35 with rfl | rfl
      · have := qo hx 3 (b - 6) 0
        rw [show 3 + (b - 6) + 2 * 0 + 3 = b by omega, show 3 + 2 * 0 + 3 = 6 by omega,
          show b - 6 + 2 * 0 + 3 = m by omega, show 2 * 0 + 3 = 3 by omega] at this
        exact this
      · have := qo hx 1 (b - 6) 1
        rw [show 1 + (b - 6) + 2 * 1 + 3 = b by omega, show 1 + 2 * 1 + 3 = 6 by omega,
          show b - 6 + 2 * 1 + 3 = m by omega, show 2 * 1 + 3 = 5 by omega] at this
        exact this
  rcases Nat.le_total a b with h | h
  · exact key a b m ha h ha4 hm h12
  · rw [mul_comm]
    exact key b a m hb h hb4 (by omega) (by omega)
theorem zpe {x : ℝ} (hx : 0 < x) (r : ℕ) (hr : r % 2 = 0) : zp x r ≤ S x r + 2 ∧ 0 ≤ zp x r ∧ g2 r = 0 := by
  have := S_nn hx r
  have hg : g2 r = 0 := by
    unfold g2
    rw [if_neg (by omega)]
  refine ⟨?_, ?_, hg⟩
  · unfold zp f2
    split <;> linarith
  · unfold zp f2
    split <;> linarith
theorem E {x : ℝ} (hx : 0 < x) (s m k : ℕ) (hs : 4 ≤ s) (he : s % 2 = 0) (hm : 4 ≤ m) (hk : k + 6 = s + m) :
    zp x s * S x m ≤ (S x 6 + 2) * S x k := by
  have hz := (zpe hx s he).1
  have e4 : zp x 4 = S x 4 := by simp [zp, f2]
  have e6 : zp x 6 = S x 6 + 2 := by simp [zp, f2]
  have h4 : ∀ m k : ℕ, 4 ≤ m → k + 2 = m → S x 4 * S x m + (x * x + 2) * S x (m - 4) ≤ (S x 6 + 2) * S x k := by
    intro m k hm hk
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
    obtain rfl : k = j + 2 := by omega
    rw [show j + 4 - 4 = j by omega]
    have a4 : S x 4 = x * x + 1 := by rw [S_rec, S_three, S_two]
    have a5 : S x 5 = x * (x * x + 1) + x := by rw [S_rec, a4, S_three]
    have a6 : S x 6 = x * (x * (x * x + 1) + x) + (x * x + 1) := by rw [S_rec, a5, a4]
    have d : (S x 6 + 2) * S x (j + 2) - S x 4 * S x (j + 4) = x * S x (j + 1) + (x * x + 2) * S x j := by
      rw [show j + 4 = (j + 2) + 2 by ring, S_rec x (j + 2), show j + 2 + 1 = (j + 1) + 2 by ring, S_rec x (j + 1),
        show j + 1 + 1 = j + 2 by ring, S_rec x j, a6, a4]
      ring
    have p1 := mul_nonneg hx.le (S_nn hx (j + 1))
    linarith
  rcases (by omega : s = 4 ∨ s = 6 ∨ 8 ≤ s) with rfl | rfl | h8
  · rw [e4]
    have a := h4 m k hm (by omega)
    have p : 0 ≤ (x * x + 2) * S x (m - 4) := mul_nonneg (by positivity) (S_nn hx _)
    linarith
  · rw [e6]
    obtain rfl : k = m := by omega
    exact le_rfl
  · have h1 : zp x s * S x m ≤ (S x s + 2) * S x m := mul_le_mul_of_nonneg_right hz (S_nn hx m)
    refine le_trans h1 ?_
    by_cases hm4 : m = 4
    · subst hm4
      obtain rfl : s = k + 2 := by omega
      have a := h4 (k + 2) k (by omega) rfl
      have b : S x 4 ≤ S x (k + 2 - 4) := mono hx _ _ (by omega) (by omega)
      have c : 2 * S x 4 ≤ (x * x + 2) * S x (k + 2 - 4) :=
        mul_le_mul (by nlinarith) b (S_nn hx 4) (by positivity)
      nlinarith
    · have a := q6 hx s m k (by omega) (by omega) (by omega) hm4 (by omega) (by omega)
      have b : S x m ≤ S x k := mono hx m k (by omega) (by omega)
      nlinarith
end Bic.BicOdd

end

section

namespace Tri.TriStep
open Bic Tri
theorem S_odd_lt {x : ℝ} (hx : 0 < x) : ∀ i, S x (2 * i + 1) < S x (2 * i + 2)
  | 0 => by simp [S]
  | (i + 1) => by
    have ih := S_odd_lt hx i
    have h0 : 0 ≤ S x (2 * i + 1) := S_nn hx _
    have e1 : S x (2 * i + 3) = x * S x (2 * i + 2) + S x (2 * i + 1) := S_rec x (2 * i + 1)
    have e2 : S x (2 * i + 4) = x * S x (2 * i + 3) + S x (2 * i + 2) := S_rec x (2 * i + 2)
    rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring, show 2 * (i + 1) + 2 = 2 * i + 4 by ring, e2, e1]
    generalize S x (2 * i + 2) = s at *
    generalize S x (2 * i + 1) = t at *
    have hs : 0 < s := lt_of_le_of_lt h0 ih
    rcases le_or_gt 1 x with h | h
    · have p1 : 0 ≤ (x - 1) * t := mul_nonneg (by linarith) h0
      have p2 : 0 < (x * (x - 1) + 1) * s := mul_pos (by nlinarith) hs
      nlinarith
    · have p1 : 0 ≤ (1 - x) * (s - t) := mul_nonneg (by linarith) (by linarith)
      have p2 : 0 < x ^ 2 * s := mul_pos (by positivity) hs
      nlinarith
theorem Rec_shift_eq {x : ℝ} {m : ℕ} {g : ℕ → ℝ} (hg : Rec x m g) (i : ℕ) :
    g (m + i) = S x (i + 1) * g (m + 1) + S x i * g m := by
  have key : ∀ i, g (m + i) = S x (i + 1) * g (m + 1) + S x i * g m ∧
      g (m + (i + 1)) = S x (i + 2) * g (m + 1) + S x (i + 1) * g m := by
    intro i
    induction i with
    | zero => constructor <;> simp [S]
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + (i + 1 + 1) = (m + i) + 2 by ring, hg (m + i) (by omega),
        show m + i + 1 = m + (i + 1) by ring, ih.1, ih.2,
        show S x (i + 1 + 2) = x * S x (i + 2) + S x (i + 1) from S_rec x (i + 1),
        show S x (i + 1 + 1) = x * S x (i + 1) + S x i from S_rec x i]
      ring
  exact (key i).1
theorem cone2 {x p q : ℝ} (hx : 0 < x) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) {m : ℕ} {f a b : ℕ → ℝ} (hf : Rec x m f)
    (ha : Rec x m a) (hb : Rec x m b) (F0 : 0 ≤ f m) (F1 : 0 ≤ (x + 1) * f (m + 1) + f m)
    (h0 : q * (a m ^ 2 + b m ^ 2) ≤ p * f m ^ 2)
    (h1 : q * (((x + 1) * a (m + 1) + a m) ^ 2 + ((x + 1) * b (m + 1) + b m) ^ 2) ≤ p * ((x + 1) * f (m + 1) + f m) ^ 2)
    (n : ℕ) (hn : m ≤ n) (hp : (n - m) % 2 = 0) :
    q * (a n ^ 2 + b n ^ 2) ≤ p * f n ^ 2 ∧
      (q * (a m ^ 2 + b m ^ 2) < p * f m ^ 2 →
        q * (((x + 1) * a (m + 1) + a m) ^ 2 + ((x + 1) * b (m + 1) + b m) ^ 2) < p * ((x + 1) * f (m + 1) + f m) ^ 2 →
        q * (a n ^ 2 + b n ^ 2) < p * f n ^ 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = m + 2 * j := ⟨(n - m) / 2, by omega⟩
  have hα : 0 ≤ S x (2 * j + 1) := S_nn hx _
  have hβ : 0 < (x + 1) * S x (2 * j) - S x (2 * j + 1) := by
    cases j with
    | zero => simp [S]; linarith
    | succ k =>
      have h := S_odd_lt hx k
      have e : S x (2 * k + 3) = x * S x (2 * k + 2) + S x (2 * k + 1) := S_rec x (2 * k + 1)
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring, e]
      linarith
  have key : ∀ g : ℕ → ℝ, Rec x m g → (x + 1) * g (m + 2 * j)
      = S x (2 * j + 1) * ((x + 1) * g (m + 1) + g m) + ((x + 1) * S x (2 * j) - S x (2 * j + 1)) * g m := by
    intro g hg
    rw [Rec_shift_eq hg (2 * j)]
    ring
  have kf := key f hf
  have ka := key a ha
  have kb := key b hb
  generalize S x (2 * j + 1) = α at *
  generalize (x + 1) * S x (2 * j) - α = β at *
  generalize (x + 1) * f (m + 1) + f m = f1 at *
  generalize (x + 1) * a (m + 1) + a m = a1 at *
  generalize (x + 1) * b (m + 1) + b m = b1 at *
  have hx1 : 0 < (x + 1) ^ 2 := by positivity
  have hpf : 0 ≤ p * (f1 * f m) := mul_nonneg hp0 (mul_nonneg F1 F0)
  have cross : q * (a1 * a m + b1 * b m) ≤ p * (f1 * f m) := by
    have cs : (a1 * a m + b1 * b m) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) * (a m ^ 2 + b m ^ 2) := by
      nlinarith [sq_nonneg (a1 * b m - b1 * a m)]
    have s1 : (q * (a1 * a m + b1 * b m)) ^ 2 ≤ (q * (a1 ^ 2 + b1 ^ 2)) * (q * (a m ^ 2 + b m ^ 2)) := by
      have := mul_le_mul_of_nonneg_left cs (sq_nonneg q)
      linear_combination this
    have s2 : (q * (a1 ^ 2 + b1 ^ 2)) * (q * (a m ^ 2 + b m ^ 2)) ≤ (p * f1 ^ 2) * (p * f m ^ 2) :=
      mul_le_mul h1 h0 (by positivity) (mul_nonneg hp0 (sq_nonneg _))
    have s3 : (q * (a1 * a m + b1 * b m)) ^ 2 ≤ (p * (f1 * f m)) ^ 2 := by linear_combination s1 + s2
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq s3 hpf)
  have e : (x + 1) ^ 2 * (p * f (m + 2 * j) ^ 2 - q * (a (m + 2 * j) ^ 2 + b (m + 2 * j) ^ 2))
      = α ^ 2 * (p * f1 ^ 2 - q * (a1 ^ 2 + b1 ^ 2)) + 2 * α * β * (p * (f1 * f m) - q * (a1 * a m + b1 * b m))
        + β ^ 2 * (p * f m ^ 2 - q * (a m ^ 2 + b m ^ 2)) := by
    linear_combination (p * ((x + 1) * f (m + 2 * j) + α * f1 + β * f m)) * kf
      - (q * ((x + 1) * a (m + 2 * j) + α * a1 + β * a m)) * ka
      - (q * ((x + 1) * b (m + 2 * j) + α * b1 + β * b m)) * kb
  have n1 : 0 ≤ α ^ 2 * (p * f1 ^ 2 - q * (a1 ^ 2 + b1 ^ 2)) := mul_nonneg (sq_nonneg _) (by linarith)
  have n2 : 0 ≤ 2 * α * β * (p * (f1 * f m) - q * (a1 * a m + b1 * b m)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα) hβ.le) (by linarith)
  have n3 : 0 ≤ β ^ 2 * (p * f m ^ 2 - q * (a m ^ 2 + b m ^ 2)) := mul_nonneg (sq_nonneg _) (by linarith)
  constructor
  · have := nonneg_of_mul_nonneg_right (le_of_le_of_eq (add_nonneg (add_nonneg n1 n2) n3) e.symm) hx1
    linarith
  · intro s0 _
    have n3' : 0 < β ^ 2 * (p * f m ^ 2 - q * (a m ^ 2 + b m ^ 2)) := mul_pos (pow_pos hβ 2) (by linarith)
    have := pos_of_mul_pos_right (lt_of_lt_of_eq (add_pos_of_nonneg_of_pos (add_nonneg n1 n2) n3') e.symm) hx1.le
    linarith
def RecF (m : ℕ) (A : ℕ → ℝ → ℝ) : Prop := ∀ x : ℝ, Rec x m (fun n => A n x)
theorem rS {m a b : ℕ} (h : b ≤ m + a) : RecF m (fun n x => S x (n + a - b)) := by
  intro x j hj
  simp only
  rw [show j + 2 + a - b = (j + a - b) + 2 by omega, show j + 1 + a - b = (j + a - b) + 1 by omega, S_rec]
theorem rSp {m a : ℕ} : RecF m (fun n x => S x (n + a)) := fun x => Rec_S' x m a
theorem rSm {m b : ℕ} (h : b ≤ m) : RecF m (fun n x => S x (n - b)) := fun x => Rec_S x h
theorem rAdd {m : ℕ} {A B : ℕ → ℝ → ℝ} (hA : RecF m A) (hB : RecF m B) : RecF m (fun n x => A n x + B n x) :=
  fun x => (hA x).add (hB x)
theorem rMul {m : ℕ} {A : ℕ → ℝ → ℝ} (c : ℝ → ℝ) (hA : RecF m A) : RecF m (fun n x => c x * A n x) :=
  fun x => (hA x).mul (c x)
theorem rF {m : ℕ} (h : 18 ≤ m) : RecF m Tri.F := by
  have a : ∀ k, k ≤ 18 → RecF m (fun n x => S x (n - k)) := fun k hk => rSm (le_trans hk h)
  have e : Tri.F = fun n x => S x (n + 2) + (3 * (S x 6 + 2)) * S x (n - 4) + (3 * (S x 6 + 2) ^ 2) * S x (n - 10)
      + (S x 6 + 2) ^ 3 * S x (n - 16) + (-(S x 7 ^ 2)) * S x (n - 12) + (-(S x 7 ^ 2 * (S x 6 + 2))) * S x (n - 18) := by
    funext n x
    unfold Tri.F
    ring
  rw [e]
  exact rAdd (rAdd (rAdd (rAdd (rAdd rSp (rMul (fun x => 3 * (S x 6 + 2)) (a 4 (by omega))))
    (rMul (fun x => 3 * (S x 6 + 2) ^ 2) (a 10 (by omega)))) (rMul (fun x => (S x 6 + 2) ^ 3) (a 16 (by omega))))
    (rMul (fun x => -(S x 7 ^ 2)) (a 12 (by omega)))) (rMul (fun x => -(S x 7 ^ 2 * (S x 6 + 2))) (a 18 le_rfl))
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * ev p x
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q => (a + b) :: padd p q
def psm (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: psm c p
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (psm a q) (0 :: pmul p q)
def psub (p q : List ℤ) : List ℤ := padd p (psm (-1) q)
@[simp] theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl
@[simp] theorem ev_cons (c : ℤ) (p : List ℤ) (x : ℝ) : ev (c :: p) x = (c : ℝ) + x * ev p x := rfl
theorem ev_add (x : ℝ) : ∀ p q, ev (padd p q) x = ev p x + ev q x
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by
    simp only [padd, ev_cons, ev_add x p q]
    push_cast
    ring
theorem ev_sm (x : ℝ) (c : ℤ) : ∀ p, ev (psm c p) x = (c : ℝ) * ev p x
  | [] => by simp [psm]
  | a :: p => by
    simp only [psm, ev_cons, ev_sm x c p]
    push_cast
    ring
theorem ev_mul (x : ℝ) (q : List ℤ) : ∀ p, ev (pmul p q) x = ev p x * ev q x
  | [] => by simp [pmul]
  | a :: p => by
    simp only [pmul, ev_add, ev_sm, ev_cons, ev_mul x q p]
    push_cast
    ring
theorem ev_sub (x : ℝ) (p q : List ℤ) : ev (psub p q) x = ev p x - ev q x := by
  rw [psub, ev_add, ev_sm]
  push_cast
  ring
def SpP : ℕ → List ℤ × List ℤ
  | 0 => ([1], [])
  | n + 1 => ((SpP n).2, padd (0 :: (SpP n).2) (SpP n).1)
def Sp (n : ℕ) : List ℤ := (SpP n).1
theorem ev_SpP (x : ℝ) : ∀ n, ev (SpP n).1 x = S x n ∧ ev (SpP n).2 x = S x (n + 1)
  | 0 => by simp [SpP, S]
  | n + 1 => by
    have ih := ev_SpP x n
    refine ⟨ih.2, ?_⟩
    simp only [SpP, ev_add, ev_cons, ih.1, ih.2]
    rw [show n + 1 + 1 = n + 2 by ring, S_rec]
    push_cast
    ring
theorem ev_Sp (x : ℝ) (n : ℕ) : ev (Sp n) x = S x n := (ev_SpP x n).1
def Poly (A : ℕ → ℝ → ℝ) (P : ℕ → List ℤ) : Prop := ∀ n x, A n x = ev (P n) x
theorem ttU_lt {n : ℕ} {x : ℝ} (h : x < 2) : ttU n x = ttM n x := by
  rw [ttU, if_pos h.le]
theorem ttU_ge {n : ℕ} {x : ℝ} (h : 2 ≤ x) : ttU n x = ttD n x := by
  unfold ttU
  split
  · have e : x = 2 := by linarith
    subst e
    unfold ttD ttM
    ring
  · rfl
def FP (n : ℕ) : List ℤ :=
  let z := padd (Sp 6) [2]
  let s := pmul (Sp 7) (Sp 7)
  psub (padd (padd (padd (Sp (n + 2)) (pmul (psm 3 z) (Sp (n - 4)))) (pmul (psm 3 (pmul z z)) (Sp (n - 10))))
      (pmul (pmul z (pmul z z)) (Sp (n - 16))))
    (pmul s (padd (Sp (n - 12)) (pmul z (Sp (n - 18)))))
theorem ev_F : Poly Tri.F FP := by
  intro n x
  have h2 : ev [2] x = 2 := by simp
  simp only [Tri.F, FP, ev_sub, ev_add, ev_mul, ev_sm, ev_Sp, h2]
  push_cast
  ring
def pnn : List ℤ → Bool
  | [] => true
  | .ofNat _ :: p => pnn p
  | .negSucc _ :: _ => false
def ppow : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => padd (ppow k) (0 :: ppow k)
def pshift : List ℤ → List ℤ
  | [] => []
  | a :: p => padd [a] (pmul [2, 1] (pshift p))
def pmob : List ℤ → List ℤ
  | [] => []
  | a :: p => padd (psm a (ppow p.length)) (0 :: psm 2 (pmob p))
def reg : ℕ → List ℤ → List ℤ
  | 0, p => p
  | 1, p => pshift p
  | _, p => pmob p
def Dom : ℕ → ℝ → Prop
  | 0, x => 0 < x
  | 1, x => 2 ≤ x
  | _, x => 0 < x ∧ x < 2
def ok (r k : ℕ) (p : List ℤ) : Bool := pnn (pmul (ppow k) (reg r p))
theorem Dom_pos : ∀ {r : ℕ} {x : ℝ}, Dom r x → 0 < x
  | 0, _, h => h
  | 1, x, h => lt_of_lt_of_le (by norm_num) (show (2 : ℝ) ≤ x from h)
  | _ + 2, _, h => h.1
theorem ev_nn {x : ℝ} (hx : 0 ≤ x) : ∀ p, pnn p = true → 0 ≤ ev p x
  | [], _ => le_rfl
  | .ofNat c :: p, h => by
    have := ev_nn hx p h
    simp only [ev_cons, Int.ofNat_eq_natCast, Int.cast_natCast]
    positivity
  | .negSucc _ :: _, h => by simp [pnn] at h
theorem ev_ppow (x : ℝ) : ∀ k, ev (ppow k) x = (1 + x) ^ k
  | 0 => by simp [ppow]
  | k + 1 => by
    simp only [ppow, ev_add, ev_cons, ev_ppow x k]
    push_cast
    ring
theorem ev_pshift (y : ℝ) : ∀ p, ev (pshift p) y = ev p (y + 2)
  | [] => rfl
  | a :: p => by
    simp only [pshift, ev_add, ev_mul, ev_cons, ev_nil, ev_pshift y p]
    push_cast
    ring
theorem ev_pmob {y : ℝ} (hy : 0 ≤ y) : ∀ p, ev (pmob p) y * (1 + y) = (1 + y) ^ p.length * ev p (2 * y / (1 + y))
  | [] => by simp [pmob]
  | a :: p => by
    have h1 : (1 + y) ≠ 0 := by positivity
    have e : 2 * y / (1 + y) * (1 + y) = 2 * y := div_mul_cancel₀ _ h1
    have ih := ev_pmob hy p
    simp only [pmob, ev_add, ev_sm, ev_cons, ev_ppow, List.length_cons]
    generalize 2 * y / (1 + y) = z at *
    have ih2 : 2 * y * (ev (pmob p) y * (1 + y)) = 2 * y * ((1 + y) ^ p.length * ev p z) := by rw [ih]
    push_cast
    linear_combination ih2 - (1 + y) ^ p.length * ev p z * e
theorem ok_nn {r k : ℕ} {p : List ℤ} (h : ok r k p = true) {x : ℝ} (hx : Dom r x) : 0 ≤ ev p x := by
  have key : ∀ y : ℝ, 0 ≤ y → 0 ≤ ev (reg r p) y := by
    intro y hy
    have h1 := ev_nn hy _ h
    rw [ev_mul, ev_ppow] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  match r, hx, key with
  | 0, hx, key => exact key x (le_of_lt hx)
  | 1, hx, key =>
    have hx' : (2 : ℝ) ≤ x := hx
    have := key (x - 2) (by linarith)
    simp only [reg, ev_pshift, sub_add_cancel] at this
    exact this
  | r + 2, hx, key =>
    have h0 : 0 < x := hx.1
    have h2 : 0 < 2 - x := by have : x < 2 := hx.2; linarith
    obtain ⟨y, hy, e⟩ : ∃ y : ℝ, 0 ≤ y ∧ 2 * y / (1 + y) = x := by
      refine ⟨x / (2 - x), div_nonneg h0.le h2.le, ?_⟩
      have : (2 - x) ≠ 0 := h2.ne'
      have e1 : 1 + x / (2 - x) = 2 / (2 - x) := by field_simp; ring
      rw [e1]
      field_simp
    have h3 := key y hy
    have h4 : 0 ≤ ev (pmob p) y * (1 + y) := mul_nonneg h3 (by positivity)
    rw [ev_pmob hy, e] at h4
    exact nonneg_of_mul_nonneg_right h4 (by positivity)
def sq2 (a b : List ℤ) : List ℤ := padd (pmul a a) (pmul b b)
def form (Wa Wb f a b : List ℤ) : List ℤ := psub (pmul Wa (pmul f f)) (pmul Wb (sq2 a b))
def gen1 (P : ℕ → List ℤ) (m : ℕ) : List ℤ := padd (pmul [1, 1] (P (m + 1))) (P m)
def D0 (PA PB : ℕ → List ℤ) (Wa Wb : List ℤ) (m : ℕ) : List ℤ := form Wa Wb (FP m) (PA m) (PB m)
def D1 (PA PB : ℕ → List ℤ) (Wa Wb : List ℤ) (m : ℕ) : List ℤ := form Wa Wb (gen1 FP m) (gen1 PA m) (gen1 PB m)
theorem ev_gen1 {A : ℕ → ℝ → ℝ} {P : ℕ → List ℤ} (hA : Poly A P) (m : ℕ) (x : ℝ) :
    ev (gen1 P m) x = (x + 1) * A (m + 1) x + A m x := by
  have e : ev [1, 1] x = x + 1 := by simp; ring
  rw [gen1, ev_add, ev_mul, e, ← hA, ← hA]
theorem cone_ineq {A B : ℕ → ℝ → ℝ} {PA PB : ℕ → List ℤ} (hA : Poly A PA) (hB : Poly B PB) {m : ℕ} (hm : 18 ≤ m)
    (rA : RecF m A) (rB : RecF m B) (Wa Wb : List ℤ) (wa : pnn Wa = true) (wb : pnn Wb = true)
    (f0 : pnn (FP m) = true) (f1 : pnn (gen1 FP m) = true) (r k0 k1 : ℕ)
    (c0 : ok r k0 (D0 PA PB Wa Wb m) = true) (c1 : ok r k1 (D1 PA PB Wa Wb m) = true)
    (n : ℕ) (hn : m ≤ n) (hp : (n - m) % 2 = 0) (x : ℝ) (hx : Dom r x) :
    ev Wb x * (A n x ^ 2 + B n x ^ 2) ≤ ev Wa x * Tri.F n x ^ 2 := by
  have hx0 := Dom_pos hx
  have d0 := ok_nn c0 hx
  have d1 := ok_nn c1 hx
  have g0 := ev_nn hx0.le _ f0
  have g1 := ev_nn hx0.le _ f1
  simp only [D0, D1, form, sq2, ev_sub, ev_mul, ev_add, ev_gen1 hA, ev_gen1 hB, ev_gen1 ev_F, ← hA _ x, ← hB _ x,
    ← ev_F _ x] at d0 d1 g0 g1
  refine (cone2 (p := ev Wa x) (q := ev Wb x) hx0 (ev_nn hx0.le _ wa) (ev_nn hx0.le _ wb) (rF hm x) (rA x) (rB x)
    g0 g1 ?_ ?_ n hn hp).1
  · linear_combination d0
  · linear_combination d1
def wp (Q : ℕ) : List ℕ → List ℤ
  | [] => [1]
  | t :: l => pmul [(t : ℤ) * t, 0, (Q : ℤ) * Q] (wp Q l)
theorem ev_wp_prod {Q : ℕ} (hQ : 0 < Q) (x : ℝ) : ∀ l : List ℕ,
    ev (wp Q l) x = ((Q : ℝ) ^ 2) ^ l.length * ∏ i : Fin l.length, (x ^ 2 + ((l[i.val] : ℝ) / Q) ^ 2)
  | [] => by simp [wp]
  | t :: l => by
    have hq : (Q : ℝ) ≠ 0 := by positivity
    have e : (Q : ℝ) ^ 2 * (x ^ 2 + ((t : ℝ) / Q) ^ 2) = (t : ℝ) * t + x * (x * ((Q : ℝ) * Q)) := by
      field_simp
      ring
    rw [wp, ev_mul, ev_wp_prod hQ x l]
    simp only [ev_cons, ev_nil, List.length_cons, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, pow_succ']
    push_cast
    rw [mul_zero, add_zero, zero_add, ← e]
    ring
theorem sum_get (l : List ℕ) : ∑ i : Fin l.length, (l[i.val] : ℝ) = (l.sum : ℝ) := by
  rw [Fin.sum_univ_fun_getElem l (fun t => (t : ℝ)), Nat.cast_list_sum]
theorem beat_of_ineq {n : ℕ} {A B : ℝ → ℝ} (Q : ℕ) (a b : List ℕ) (hQ : 0 < Q) (hl : b.length = a.length)
    (hs : a.sum < b.sum)
    (h : ∀ x : ℝ, 0 < x → ev (wp Q b) x * (A x ^ 2 + B x ^ 2) ≤ ev (wp Q a) x * Tri.F n x ^ 2) : Beat n A B := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine Or.inr ⟨a.length, fun i => (a[i.val] : ℝ) / Q, fun i => (b[i.val]'(by omega) : ℝ) / Q, ?_, ?_⟩
  · have hb : ∑ i : Fin a.length, (b[i.val]'(by omega) : ℝ) = (b.sum : ℝ) := by
      rw [← sum_get b]
      exact Fintype.sum_equiv (finCongr hl.symm) _ _ (fun i => rfl)
    have p : ∀ t : ℕ, |(t : ℝ) / Q| = (t : ℝ) / Q := fun t => abs_of_nonneg (div_nonneg (Nat.cast_nonneg t) hq.le)
    simp only [p, ← Finset.sum_div, sum_get, hb]
    exact div_lt_div_of_pos_right (by exact_mod_cast hs) hq
  · intro x hx
    have hb : ∏ i : Fin a.length, (x ^ 2 + ((b[i.val]'(by omega) : ℝ) / Q) ^ 2)
        = ∏ i : Fin b.length, (x ^ 2 + ((b[i.val] : ℝ) / Q) ^ 2) :=
      Fintype.prod_equiv (finCongr hl.symm) _ _ (fun i => rfl)
    have h1 := h x hx
    rw [ev_wp_prod hQ x a, ev_wp_prod hQ x b, congrArg (((Q : ℝ) ^ 2) ^ ·) hl, mul_assoc, mul_assoc] at h1
    rw [hb]
    exact le_of_mul_le_mul_left h1 (by positivity)
theorem max_ineq {p q a1 a2 b1 b2 F : ℝ} (h11 : q * (a1 ^ 2 + b1 ^ 2) ≤ p * F) (h12 : q * (a1 ^ 2 + b2 ^ 2) ≤ p * F)
    (h21 : q * (a2 ^ 2 + b1 ^ 2) ≤ p * F) (h22 : q * (a2 ^ 2 + b2 ^ 2) ≤ p * F) :
    q * (max a1 a2 ^ 2 + max b1 b2 ^ 2) ≤ p * F := by
  rcases max_choice a1 a2 with h | h <;> rcases max_choice b1 b2 with h' | h' <;> rw [h, h'] <;> assumption
theorem r_sum {α : Type} {m : ℕ} (g : α → ℕ → ℝ → ℝ) : ∀ l : List α, (∀ a ∈ l, RecF m (g a)) →
    RecF m (fun n x => (l.map fun a => g a n x).sum)
  | [], _ => fun x j _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact rAdd (h a (by simp)) (r_sum g l (fun b hb => h b (by simp [hb])))
def psum (l : List (List ℤ)) : List ℤ := l.foldr padd []
theorem ev_psum {α : Type} (x : ℝ) (f : α → List ℤ) (g : α → ℝ) (h : ∀ a, ev (f a) x = g a) :
    ∀ l : List α, ev (psum (l.map f)) x = (l.map g).sum
  | [] => rfl
  | a :: l => by
    have ih := ev_psum x f g h l
    simp only [psum, List.map_cons, List.foldr_cons, List.sum_cons, ev_add] at ih ⊢
    rw [h, ih]
theorem S_mono {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i ≤ j) (hp : (j - i) % 2 = 0) : S x i ≤ S x j :=
  Bic.BicEven.mono' hx h hp
theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := Bic.BicEven.zp_nn hx r
end Tri.TriStep

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
theorem S0 (x : ℝ) : S x 0 = 1 := by simp [S]
theorem S1 (x : ℝ) : S x 1 = 0 := by simp [S]
theorem S2 (x : ℝ) : S x 2 = 1 := by simp [S]
theorem S3 (x : ℝ) : S x 3 = x := by simp [S]
theorem cas (x : ℝ) : ∀ c, S x c * S x (c + 2) - S x (c + 1) * S x (c + 1) = (-1) ^ c
  | 0 => by simp [S]
  | c + 1 => by
    have ih := cas x c
    have e1 : S x (c + 1 + 2) = x * S x (c + 2) + S x (c + 1) := S_rec x (c + 1)
    have e2 : S x (c + 2) = x * S x (c + 1) + S x c := S_rec x c
    rw [e1, show c + 1 + 1 = c + 2 by ring, pow_succ]
    linear_combination (-1 : ℝ) * ih - S x (c + 2) * e2
theorem exch1 (x : ℝ) (c : ℕ) : ∀ j, S x c * S x (c + j + 1) - S x (c + 1) * S x (c + j) = (-1) ^ c * S x (j + 1)
  | 0 => by
    rw [show c + 0 + 1 = c + 1 by ring, show c + 0 = c by ring, show 0 + 1 = 1 by ring, S1]
    ring
  | 1 => by
    rw [show c + 1 + 1 = c + 2 by ring, show 1 + 1 = 2 by ring, S2, mul_one]
    exact cas x c
  | j + 2 => by
    have h0 := exch1 x c j
    have h1 := exch1 x c (j + 1)
    have e1 : S x (c + (j + 2) + 1) = x * S x (c + (j + 1) + 1) + S x (c + j + 1) := S_rec x (c + j + 1)
    have e2 : S x (c + (j + 2)) = x * S x (c + (j + 1)) + S x (c + j) := S_rec x (c + j)
    have e3 : S x (j + 2 + 1) = x * S x (j + 1 + 1) + S x (j + 1) := S_rec x (j + 1)
    rw [e1, e2, e3]
    linear_combination x * h1 + h0
theorem exch (x : ℝ) (c j : ℕ) : ∀ i,
    S x c * S x (c + i + j) - S x (c + i) * S x (c + j) = (-1) ^ c * (S x (i + 1) * S x (j + 1))
  | 0 => by
    rw [show c + 0 + j = c + j by ring, show c + 0 = c by ring, show 0 + 1 = 1 by ring, S1]
    ring
  | 1 => by
    rw [show c + 1 + j = c + j + 1 by ring, show 1 + 1 = 2 by ring, S2, one_mul]
    exact exch1 x c j
  | i + 2 => by
    have h0 := exch x c j i
    have h1 := exch x c j (i + 1)
    have e1 : S x (c + (i + 2) + j) = x * S x (c + (i + 1) + j) + S x (c + i + j) := by
      rw [show c + (i + 2) + j = (c + i + j) + 2 by ring, show c + (i + 1) + j = (c + i + j) + 1 by ring, S_rec]
    have e2 : S x (c + (i + 2)) = x * S x (c + (i + 1)) + S x (c + i) := S_rec x (c + i)
    have e3 : S x (i + 2 + 1) = x * S x (i + 1 + 1) + S x (i + 1) := S_rec x (i + 1)
    rw [e1, e2, e3]
    linear_combination x * h1 + h0
theorem M_even {x : ℝ} (hx : 0 < x) {a b c d : ℕ} (hc : c % 2 = 0) (ha : c ≤ a) (hb : c ≤ b) (h : c + d = a + b) :
    S x a * S x b ≤ S x c * S x d := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain rfl : d = c + i + j := by omega
  have e := exch x c j i
  rw [Even.neg_one_pow (Nat.even_iff.2 hc), one_mul] at e
  have := mul_nonneg (S_nn hx (i + 1)) (S_nn hx (j + 1))
  linarith
theorem M_odd {x : ℝ} (hx : 0 < x) {a b c d : ℕ} (hb : b % 2 = 1) (hc : b ≤ c) (hd : b ≤ d) (h : c + d = a + b) :
    S x a * S x b ≤ S x c * S x d := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain rfl : a = b + i + j := by omega
  have e := exch x b j i
  rw [Odd.neg_one_pow (Nat.odd_iff.2 hb)] at e
  have := mul_nonneg (S_nn hx (i + 1)) (S_nn hx (j + 1))
  rw [mul_comm (S x (b + i + j))]
  linarith
theorem mle_even {x : ℝ} (hx : 0 < x) {a b c d : ℕ} (hc : c % 2 = 0) (ha : c ≤ a) (h : c + d = a + b)
    (hb : c ≤ b ∨ b % 2 = 1) : S x a * S x b ≤ S x c * S x d := by
  rcases le_or_gt c b with h' | h'
  · exact M_even hx hc ha h' h
  · exact M_odd hx (by omega) (by omega) (by omega) h
theorem mle_odd {x : ℝ} (hx : 0 < x) {a b c d : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 0)
    (h : c + d = a + b) (hcd : c ≤ d) : S x a * S x b ≤ S x c * S x d := by
  rcases le_or_gt c a with h1 | h1
  · rcases le_or_gt c b with h2 | h2
    · exact M_even hx hc h1 h2 h
    · exact M_odd hx hb (by omega) (by omega) h
  · rw [mul_comm]
    exact M_odd hx ha (by omega) (by omega) (by omega)
theorem f2_cases (m : ℕ) : (m % 4 = 2 ∧ f2 m = 2) ∨ f2 m = 0 := by
  unfold f2
  split
  · next h => exact Or.inl ⟨h, rfl⟩
  · exact Or.inr rfl
theorem g2_nonneg (t : ℕ) : 0 ≤ g2 t := by
  unfold g2
  split <;> norm_num
theorem g2_odd {m : ℕ} (h : m % 2 = 1) : g2 m = 2 := if_pos h
theorem g2_even {m : ℕ} (h : m % 2 = 0) : g2 m = 0 := if_neg (by omega)
abbrev Term := ℤ × List ℕ × ℕ × ℕ
def coef (t : Term) : List ℤ :=
  psm t.1 (pmul (t.2.1.foldr (fun f p => pmul (Sp f) p) [1]) (if t.2.2.2 = 0 then [1] else [-4, 0, 1]))
def lin (T : List Term) (n : ℕ) (x : ℝ) : ℝ := (T.map fun t => ev (coef t) x * S x (n + 2 - t.2.2.1)).sum
def linP (T : List Term) (n : ℕ) : List ℤ := psum (T.map fun t => pmul (coef t) (Sp (n + 2 - t.2.2.1)))
theorem p_lin (T : List Term) : Poly (lin T) (linP T) := by
  intro n x
  unfold lin linP
  rw [ev_psum x _ (fun t => ev (coef t) x * S x (n + 2 - t.2.2.1)) (fun t => by rw [ev_mul, ev_Sp]) T]
theorem r_lin {m : ℕ} (T : List Term) (h : ∀ t ∈ T, t.2.2.1 ≤ m + 2) : RecF m (lin T) :=
  r_sum (fun t n x => ev (coef t) x * S x (n + 2 - t.2.2.1)) T
    (fun t ht => rMul (fun x => ev (coef t) x) (rS (h t ht)))
theorem ev_prodS (x : ℝ) : ∀ l : List ℕ, ev (l.foldr (fun f p => pmul (Sp f) p) [1]) x = (l.map (S x)).prod
  | [] => by simp
  | a :: l => by
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, ev_mul, ev_Sp, ev_prodS x l]
theorem ev_coef0 (x : ℝ) (c : ℤ) (l : List ℕ) (k : ℕ) : ev (coef (c, l, k, 0)) x = (c : ℝ) * (l.map (S x)).prod := by
  simp [coef, ev_sm, ev_mul, ev_prodS]
theorem ev_coef1 (x : ℝ) (c : ℤ) (l : List ℕ) (k : ℕ) :
    ev (coef (c, l, k, 1)) x = (c : ℝ) * ((l.map (S x)).prod * (x ^ 2 - 4)) := by
  have e : ev [-4, 0, 1] x = x ^ 2 - 4 := by
    simp
    ring
  simp only [coef, ev_sm, ev_mul, ev_prodS, one_ne_zero, if_false, e]
theorem f2_6 : f2 6 = 2 := by simp [f2]
theorem g2_6 : g2 6 = 0 := by simp [g2]
theorem twA66 (x : ℝ) (n a b c : ℕ) (ha : n + 2 = a) (hb : n + 2 - 6 = b) (hc : n + 2 - 6 - 6 = c) :
    twA 6 6 n x = S x a + 2 * (S x 6 + 2) * S x b + (S x 6 + 2) ^ 2 * S x c := by
  unfold twA
  rw [hc, hb, ha]
  unfold zp
  rw [f2_6, g2_6]
  ring
theorem twB66 (x : ℝ) (n : ℕ) : twB 6 6 n x = 0 := by
  unfold twB
  rw [g2_6]
  ring
theorem hhA_eq (x : ℝ) (m n a b c d p q r : ℕ) (ha : n + 2 = a) (hb : n - 4 = b) (hc : n - 10 = c) (hd : n - 12 = d)
    (hp : n - m + 2 = p) (hq : n - m - 4 = q) (hr : n - m - 10 = r) (h : m + 10 ≤ n) :
    hhA m n x = S x a + 2 * (S x 6 + 2) * S x b + (S x 6 + 2) ^ 2 * S x c - S x 7 ^ 2 * S x d
      + zp x m * (S x p + 2 * (S x 6 + 2) * S x q + (S x 6 + 2) ^ 2 * S x r) := by
  unfold hhA triA cA
  rw [twB66, twA66 x n a b c ha (by omega) (by omega), twA66 x (n - m) p q r hp (by omega) (by omega), hd]
  ring
theorem hhB_eq (x : ℝ) (m n p q r : ℕ) (hp : n - m + 2 = p) (hq : n - m - 4 = q) (hr : n - m - 10 = r)
    (h : m + 10 ≤ n) :
    triB 6 6 m n x = g2 m * (S x p + 2 * (S x 6 + 2) * S x q + (S x 6 + 2) ^ 2 * S x r) := by
  unfold triB cB
  rw [twB66, twB66, twA66 x (n - m) p q r hp (by omega) (by omega)]
  ring
theorem hhA_nn {x : ℝ} (hx : 0 < x) {m n : ℕ} (h : m + 10 ≤ n) (hm : 3 ≤ m) : 0 ≤ hhA m n x := by
  rw [hhA_eq x m n _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl h]
  have s := fun j => S_nn hx j
  have z : 0 ≤ S x 6 + 2 := by linarith [s 6]
  have hz : 0 ≤ zp x m := zp_nn hx m
  have h1 : S x 7 * S x (n - 12) ≤ S x (n - 7) := by
    have h := mle_even hx (a := 7) (b := n - 12) (c := 2) (d := n - 7) (by omega) (by omega) (by omega) (by omega)
    rwa [S2, one_mul] at h
  have h2 : S x 7 * S x (n - 7) ≤ S x (n - 2) := by
    have h := mle_even hx (a := 7) (b := n - 7) (c := 2) (d := n - 2) (by omega) (by omega) (by omega) (by omega)
    rwa [S2, one_mul] at h
  have h3 : S x (n - 2) ≤ S x (n + 2) := S_mono hx (by omega) (by omega)
  have h4 : S x 7 ^ 2 * S x (n - 12) ≤ S x (n + 2) := by
    have := mul_le_mul_of_nonneg_left h1 (s 7)
    nlinarith
  have t1 : 0 ≤ 2 * (S x 6 + 2) * S x (n - 4) := mul_nonneg (by linarith) (s _)
  have t2 : 0 ≤ (S x 6 + 2) ^ 2 * S x (n - 10) := mul_nonneg (sq_nonneg _) (s _)
  have t3 : 0 ≤ zp x m * (S x (n - m + 2) + 2 * (S x 6 + 2) * S x (n - m - 4)
      + (S x 6 + 2) ^ 2 * S x (n - m - 10)) :=
    mul_nonneg hz (add_nonneg (add_nonneg (s _) (mul_nonneg (by linarith) (s _))) (mul_nonneg (sq_nonneg _) (s _)))
  linarith
theorem hhB_nn {x : ℝ} (hx : 0 < x) {m n : ℕ} (h : m + 10 ≤ n) : 0 ≤ triB 6 6 m n x := by
  rw [hhB_eq x m n _ _ _ rfl rfl rfl h]
  have s := fun j => S_nn hx j
  have z : 0 ≤ S x 6 + 2 := by linarith [s 6]
  exact mul_nonneg (g2_nonneg m)
    (add_nonneg (add_nonneg (s _) (mul_nonneg (by linarith) (s _))) (mul_nonneg (sq_nonneg _) (s _)))
theorem ttM_eq (x : ℝ) (n a b : ℕ) (ha : n + 2 = a) (hb : n - 1 = b) : ttM n x = S x a + 2 * x * S x b := by
  unfold ttM
  rw [ha, hb]
theorem ttL_eq (x : ℝ) (n a : ℕ) (ha : n - 4 = a) : ttL n x = 4 * S x a := by
  unfold ttL
  rw [ha]
theorem ttD_eq (x : ℝ) (n a b c : ℕ) (ha : n + 2 = a) (hb : n - 1 = b) (hc : n - 4 = c) :
    ttD n x = S x a + 2 * x * S x b + (x ^ 2 - 4) * S x c := by
  subst ha hb hc
  rfl
theorem twB33 (x : ℝ) (n a b : ℕ) (ha : n + 2 - 3 = a) (hb : n + 2 - 3 - 3 = b) :
    twB 3 3 n x = 4 * S x a + 4 * x * S x b := by
  unfold twB
  rw [hb, ha]
  have f3 : f2 3 = 0 := by simp [f2]
  have g3 : g2 3 = 2 := by simp [g2]
  unfold zp
  rw [f3, g3, S3]
  ring
theorem ttM_nn {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ ttM n x := by
  unfold ttM
  exact add_nonneg (S_nn hx _) (mul_nonneg (by linarith) (S_nn hx _))
theorem ttL_nn {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ ttL n x := mul_nonneg (by norm_num) (S_nn hx _)
theorem twB_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twB r s n x := by
  unfold twB
  have h := fun j => S_nn hx j
  exact add_nonneg (add_nonneg (mul_nonneg (g2_nonneg r) (h _)) (mul_nonneg (g2_nonneg s) (h _)))
    (mul_nonneg (add_nonneg (mul_nonneg (g2_nonneg r) (zp_nn hx s)) (mul_nonneg (g2_nonneg s) (zp_nn hx r))) (h _))
theorem ttD_sub {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 4 ≤ q) : ttL q x + 25 * S x (q - 4) ≤ ttD q x := by
  have h0 : 0 < x := by linarith
  have s := fun j => S_nn h0 j
  have h6 : (29 : ℝ) ≤ S x 6 := by
    have e : S x 6 = x ^ 4 + 3 * x ^ 2 + 1 := by
      simp [S]
      ring
    have p2 : (4 : ℝ) ≤ x ^ 2 := by nlinarith
    have p4 : (16 : ℝ) ≤ x ^ 4 := by nlinarith
    rw [e]
    linarith
  have h1 : S x 6 * S x (q - 4) ≤ S x (q + 2) := by
    have h := S_add x (q - 4) 4
    rw [show q - 4 + 4 + 2 = q + 2 by omega] at h
    have m1 : S x (q - 4) ≤ S x (q - 4 + 2) := S_mono h0 (by omega) (by omega)
    have m2 := mul_le_mul_of_nonneg_right m1 (s 6)
    have m3 := mul_nonneg (s (q - 4 + 1)) (s (4 + 1))
    rw [show (4 : ℕ) + 2 = 6 by rfl] at h
    linarith
  have h2 := mul_le_mul_of_nonneg_right h6 (s (q - 4))
  have h3 : 0 ≤ 2 * x * S x (q - 1) := mul_nonneg (by linarith) (s _)
  have h4 : 0 ≤ (x ^ 2 - 4) * S x (q - 4) := mul_nonneg (by nlinarith) (s _)
  unfold ttL ttD
  linarith
theorem ttL_le_D {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 4 ≤ q) : ttL q x ≤ ttD q x := by
  have h := ttD_sub hx hq
  have := S_nn (show 0 < x by linarith) (q - 4)
  linarith
theorem t3A_ne {m : ℕ} (h : m ≠ 3) (n : ℕ) (x : ℝ) :
    t3A m n x = max (ttU n x + zp x m * ttU (n - m) x + g2 m * twB 3 3 (n - m) x)
      (ttL n x + zp x m * ttL (n - m) x + g2 m * twB 3 3 (n - m) x) := by
  rw [t3A, if_neg h]
theorem t3B_ne {m : ℕ} (h : m ≠ 3) (n : ℕ) (x : ℝ) :
    t3B m n x = max (twB 3 3 n x + zp x m * twB 3 3 (n - m) x + g2 m * ttU (n - m) x)
      (twB 3 3 n x + zp x m * twB 3 3 (n - m) x + g2 m * ttL (n - m) x) := by
  rw [t3B, if_neg h, mul_max_of_nonneg _ _ (g2_nonneg m), max_add_add_left]
theorem zp_3 (x : ℝ) : zp x 3 = x := by
  unfold zp
  rw [S3]
  simp [f2]
theorem g2_3 : g2 3 = 2 := by simp [g2]
theorem t3A_3 (n : ℕ) (x : ℝ) :
    t3A 3 n x = max (ttU n x + zp x 3 * ttU (n - 3) x)
      (ttL n x + zp x 3 * ttL (n - 3) x + g2 3 * twB 3 3 (n - 3) x) := by
  rw [t3A, if_pos rfl, add_zero]
theorem t3B_3 (n : ℕ) (x : ℝ) :
    t3B 3 n x = max (twB 3 3 n x + zp x 3 * twB 3 3 (n - 3) x + g2 3 * ttU (n - 3) x) (g2 3 * ttL (n - 3) x) := by
  rw [t3B, if_pos rfl, zp_3, g2_3]
theorem low3 {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hn : 16 ≤ n) :
    ttL n x + zp x 3 * ttL (n - 3) x + g2 3 * twB 3 3 (n - 3) x ≤ ttD n x + zp x 3 * ttD (n - 3) x ∧
    g2 3 * ttL (n - 3) x ≤ twB 3 3 n x + zp x 3 * twB 3 3 (n - 3) x + g2 3 * ttD (n - 3) x := by
  have h0 : 0 < x := by linarith
  have s := fun j => S_nn h0 j
  have hL : ttL (n - 3) x ≤ ttD (n - 3) x := ttL_le_D hx (by omega)
  have hz : 0 ≤ zp x 3 := zp_nn h0 3
  have hg : 0 ≤ g2 3 := g2_nonneg 3
  constructor
  · have h1 := ttD_sub hx (q := n) (by omega)
    have h2 := mul_le_mul_of_nonneg_left hL hz
    have h3 : x * S x (n - 7) ≤ S x (n - 6) := by
      have e := S_rec x (n - 8)
      rw [show n - 8 + 2 = n - 6 by omega, show n - 8 + 1 = n - 7 by omega] at e
      linarith [s (n - 8)]
    have h4 : S x (n - 6) ≤ S x (n - 4) := S_mono h0 (by omega) (by omega)
    have h5 : twB 3 3 (n - 3) x = 4 * S x (n - 4) + 4 * x * S x (n - 7) :=
      twB33 x (n - 3) _ _ (by omega) (by omega)
    rw [g2_3, h5]
    linarith [s (n - 4)]
  · have h2 := mul_le_mul_of_nonneg_left hL hg
    have h3 := twB_nn h0 3 3 n
    have h4 := mul_nonneg hz (twB_nn h0 3 3 (n - 3))
    linarith
theorem lowm {x : ℝ} (hx : 2 ≤ x) {m n : ℕ} (hn : m + 4 ≤ n) (c : ℝ) :
    ttL n x + zp x m * ttL (n - m) x + c ≤ ttD n x + zp x m * ttD (n - m) x + c := by
  have h0 : 0 < x := by linarith
  have h1 : ttL n x ≤ ttD n x := ttL_le_D hx (by omega)
  have h2 := mul_le_mul_of_nonneg_left (ttL_le_D hx (q := n - m) (by omega)) (zp_nn h0 m)
  linarith
theorem lowmB {x : ℝ} (hx : 2 ≤ x) {m n : ℕ} (hn : m + 4 ≤ n) (c : ℝ) :
    c + g2 m * ttL (n - m) x ≤ c + g2 m * ttD (n - m) x := by
  have h2 := mul_le_mul_of_nonneg_left (ttL_le_D hx (q := n - m) (by omega)) (g2_nonneg m)
  linarith
theorem ttD_nn {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 4 ≤ q) : 0 ≤ ttD q x :=
  le_trans (ttL_nn (by linarith) q) (ttL_le_D hx hq)
theorem lin_nil (n : ℕ) (x : ℝ) : lin [] n x = 0 := rfl
theorem lin_cons0 (x : ℝ) (n : ℕ) (c : ℤ) (l : List ℕ) (k : ℕ) (T : List Term) :
    lin ((c, l, k, 0) :: T) n x = (c : ℝ) * (l.map (S x)).prod * S x (n + 2 - k) + lin T n x := by
  simp only [lin, List.map_cons, List.sum_cons, ev_coef0]
theorem lin_cons1 (x : ℝ) (n : ℕ) (c : ℤ) (l : List ℕ) (k : ℕ) (T : List Term) :
    lin ((c, l, k, 1) :: T) n x = (c : ℝ) * ((l.map (S x)).prod * (x ^ 2 - 4)) * S x (n + 2 - k) + lin T n x := by
  simp only [lin, List.map_cons, List.sum_cons, ev_coef1]
theorem wp_nn {x : ℝ} (hx : 0 < x) (Q : ℕ) : ∀ l, 0 ≤ ev (wp Q l) x
  | [] => by simp [wp]
  | t :: l => by
    have ih := wp_nn hx Q l
    rw [wp, ev_mul]
    refine mul_nonneg ?_ ih
    simp only [ev_cons, ev_nil]
    push_cast
    have : (0 : ℝ) ≤ x := hx.le
    positivity
theorem mono_ineq {p q a b A B F : ℝ} (hq : 0 ≤ q) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : a ≤ A) (hb : b ≤ B)
    (h : q * (A ^ 2 + B ^ 2) ≤ p * F) : q * (a ^ 2 + b ^ 2) ≤ p * F :=
  le_trans (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ a0 ha 2) (pow_le_pow_left₀ b0 hb 2)) hq) h
theorem mono_max {p q a b A B F : ℝ} (hq : 0 ≤ q) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : a ≤ A) (hb : b ≤ B)
    (h : q * (A ^ 2 + B ^ 2) ≤ p * F) : q * (a ^ 2 + b ^ 2) ≤ p * F :=
  mono_ineq hq a0 b0 ha hb h
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def H1_A : List Term := [((1 : ℤ), [], 0, 0), ((1 : ℤ), [3], 3, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((4 : ℤ), [3], 9, 0), ((2 : ℤ), [3, 6], 9, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [3], 15, 0), ((4 : ℤ), [3, 6], 15, 0), ((1 : ℤ), [3, 6, 6], 15, 0)]
def H1_B : List Term := [((2 : ℤ), [], 3, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [6], 9, 0), ((8 : ℤ), [], 15, 0), ((8 : ℤ), [6], 15, 0), ((2 : ℤ), [6, 6], 15, 0)]
set_option maxRecDepth 20000 in
theorem H1_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 774, 774]) x * ((lin H1_A) n x ^ 2 + (lin H1_B) n x ^ 2) ≤ ev (wp 1000 [166, 328, 1051]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin H1_A) (p_lin H1_B) (m := 23) (by omega) (r_lin (m := 23) H1_A (by decide)) (r_lin (m := 23) H1_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H1 (k j n : ℕ) (hn : n + 2 = (2 * j + 15)) (hN : 25 ≤ n + 2) : Beat n (hhA 3 n) (triB 6 6 3 n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA 3 n x ≤ lin H1_A n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * j + 15) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 15)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 12)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 12)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 6 * S x (2 * j + 9)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 9)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x 3 * S x (2 * j + 6))) ≤ (S x 3 * (S x 6 * S x (n + 2 - 9))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 9)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 9) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 9)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j + 6)) ≤ (S x 3 * S x (n + 2 - 9)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q7 : (S x 6 * (S x 6 * S x (2 * j + 3))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 6 * (S x 6 * (S x 3 * S x (2 * j)))) ≤ (S x 3 * (S x 6 * (S x 6 * S x (n + 2 - 15)))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 15)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 3))))
      try simp only [S0, S2] at *
      linarith
    have q9 : (S x 6 * S x (2 * j + 3)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q10 : (S x 6 * (S x 3 * S x (2 * j))) ≤ (S x 3 * (S x 6 * S x (n + 2 - 15))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 15)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    have q11 : S x (2 * j + 3) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q12 : (S x 3 * S x (2 * j)) ≤ (S x 3 * S x (n + 2 - 15)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 15)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [hhA_eq x 3 n (2 * j + 15) (2 * j + 9) (2 * j + 3) (n - 12) (2 * j + 12) (2 * j + 6) (2 * j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H1_A = [((1 : ℤ), [], 0, 0), ((1 : ℤ), [3], 3, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((4 : ℤ), [3], 9, 0), ((2 : ℤ), [3, 6], 9, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [3], 15, 0), ((4 : ℤ), [3, 6], 15, 0), ((1 : ℤ), [3, 6, 6], 15, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 3 n x ≤ lin H1_B n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * j + 12) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 12)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 6 * S x (2 * j + 6)) ≤ (S x 6 * S x (n + 2 - 9)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q3 : S x (2 * j + 6) ≤ S x (n + 2 - 9) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x 6 * S x (2 * j))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 15))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 15)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 6 * S x (2 * j)) ≤ (S x 6 * S x (n + 2 - 15)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 15)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q6 : S x (2 * j) ≤ S x (n + 2 - 15) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 15)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have eg : g2 3 = 2 := g2_odd (by omega)
    rw [hhB_eq x 3 n (2 * j + 12) (2 * j + 6) (2 * j) (by omega) (by omega) (by omega) (by omega), eg]
    rw [show H1_B = [((2 : ℤ), [], 3, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [6], 9, 0), ((8 : ℤ), [], 15, 0), ((8 : ℤ), [6], 15, 0), ((2 : ℤ), [6, 6], 15, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [166, 328, 1051] [0, 774, 774] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H1_c0 n (by omega) (by omega) x hx)
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def D1_AM : List Term := [((1 : ℤ), [], 0, 0), ((3 : ℤ), [3], 3, 0), ((2 : ℤ), [3, 3], 6, 0)]
def D1_BM : List Term := [((6 : ℤ), [], 3, 0), ((12 : ℤ), [3], 6, 0), ((4 : ℤ), [3, 3], 9, 0)]
def D1_AL : List Term := [((12 : ℤ), [], 6, 0), ((12 : ℤ), [3], 9, 0)]
def D1_BL : List Term := [((8 : ℤ), [], 9, 0)]
def D1_AD : List Term := [((1 : ℤ), [], 0, 0), ((3 : ℤ), [3], 3, 0), ((2 : ℤ), [3, 3], 6, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [3], 9, 1)]
def D1_BD : List Term := [((6 : ℤ), [], 3, 0), ((12 : ℤ), [3], 6, 0), ((4 : ℤ), [3, 3], 9, 0), ((2 : ℤ), [], 9, 1)]
set_option maxRecDepth 20000 in
theorem D1_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 780, 784, 791, 795, 2274]) x * ((lin D1_AM) n x ^ 2 + (lin D1_BM) n x ^ 2) ≤ ev (wp 1000 [60, 207, 431, 1565, 1576, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D1_AM) (p_lin D1_BM) (m := 23) (by omega) (r_lin (m := 23) D1_AM (by decide)) (r_lin (m := 23) D1_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D1_c1 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 780, 784, 791, 795, 2274]) x * ((lin D1_AM) n x ^ 2 + (lin D1_BL) n x ^ 2) ≤ ev (wp 1000 [60, 207, 431, 1565, 1576, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D1_AM) (p_lin D1_BL) (m := 23) (by omega) (r_lin (m := 23) D1_AM (by decide)) (r_lin (m := 23) D1_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D1_c2 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 780, 784, 791, 795, 2274]) x * ((lin D1_AL) n x ^ 2 + (lin D1_BM) n x ^ 2) ≤ ev (wp 1000 [60, 207, 431, 1565, 1576, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D1_AL) (p_lin D1_BM) (m := 23) (by omega) (r_lin (m := 23) D1_AL (by decide)) (r_lin (m := 23) D1_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D1_c3 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 780, 784, 791, 795, 2274]) x * ((lin D1_AL) n x ^ 2 + (lin D1_BL) n x ^ 2) ≤ ev (wp 1000 [60, 207, 431, 1565, 1576, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D1_AL) (p_lin D1_BL) (m := 23) (by omega) (r_lin (m := 23) D1_AL (by decide)) (r_lin (m := 23) D1_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D1_c4 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 2 ≤ x → ev (wp 1000 [0, 780, 784, 791, 795, 2274]) x * ((lin D1_AD) n x ^ 2 + (lin D1_BD) n x ^ 2) ≤ ev (wp 1000 [60, 207, 431, 1565, 1576, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D1_AD) (p_lin D1_BD) (m := 23) (by omega) (r_lin (m := 23) D1_AD (by decide)) (r_lin (m := 23) D1_BD (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 1 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D1 (k j n : ℕ) (hn : n + 2 = (2 * j + 9)) (hN : 25 ≤ n + 2) : Beat n (t3A 3 n) (t3B 3 n) := by
  have dAM : ∀ x : ℝ, 0 < x → ttM n x + zp x 3 * ttM (n - 3) x ≤ lin D1_AM n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 9) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 9)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 6)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 3 * (S x 3 * S x (2 * j + 3))) ≤ (S x 3 * (S x 3 * S x (n + 2 - 6))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    rw [ttM_eq x n (2 * j + 9) (2 * j + 6) (by omega) (by omega), ttM_eq x (n - 3) (2 * j + 6) (2 * j + 3) (by omega) (by omega)]
    rw [show D1_AM = [((1 : ℤ), [], 0, 0), ((3 : ℤ), [3], 3, 0), ((2 : ℤ), [3, 3], 6, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAL : ∀ x : ℝ, 0 < x → ttL n x + zp x 3 * ttL (n - 3) x + g2 3 * twB 3 3 (n - 3) x ≤ lin D1_AL n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 3) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j)) ≤ (S x 3 * S x (n + 2 - 9)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttL_eq x n (2 * j + 3) (by omega), ttL_eq x (n - 3) (2 * j) (by omega), twB33 x (n - 3) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D1_AL = [((12 : ℤ), [], 6, 0), ((12 : ℤ), [3], 9, 0)] from rfl, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAD : ∀ x : ℝ, 2 ≤ x → ttD n x + zp x 3 * ttD (n - 3) x ≤ lin D1_AD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 9) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 9)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 6)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : ((x ^ 2 - 4) * S x (2 * j + 3)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 6)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x 3 * S x (2 * j + 3))) ≤ (S x 3 * (S x 3 * S x (n + 2 - 6))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 3 * ((x ^ 2 - 4) * S x (2 * j))) ≤ (S x 3 * ((x ^ 2 - 4) * S x (n + 2 - 9))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 9)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) hu))
      try simp only [S0, S2] at *
      linarith
    rw [ttD_eq x n (2 * j + 9) (2 * j + 6) (2 * j + 3) (by omega) (by omega) (by omega), ttD_eq x (n - 3) (2 * j + 6) (2 * j + 3) (2 * j) (by omega) (by omega) (by omega)]
    rw [show D1_AD = [((1 : ℤ), [], 0, 0), ((3 : ℤ), [3], 3, 0), ((2 : ℤ), [3, 3], 6, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [3], 9, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBM : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x 3 * twB 3 3 (n - 3) x + g2 3 * ttM (n - 3) x ≤ lin D1_BM n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 6) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 3)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 3 * (S x 3 * S x (2 * j))) ≤ (S x 3 * (S x 3 * S x (n + 2 - 9))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 9)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * j + 6) (2 * j + 3) (by omega) (by omega), twB33 x (n - 3) (2 * j + 3) (2 * j) (by omega) (by omega), ttM_eq x (n - 3) (2 * j + 6) (2 * j + 3) (by omega) (by omega)]
    rw [show D1_BM = [((6 : ℤ), [], 3, 0), ((12 : ℤ), [3], 6, 0), ((4 : ℤ), [3, 3], 9, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBL : ∀ x : ℝ, 0 < x → g2 3 * ttL (n - 3) x ≤ lin D1_BL n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j) ≤ S x (n + 2 - 9) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    rw [ttL_eq x (n - 3) (2 * j) (by omega)]
    rw [show D1_BL = [((8 : ℤ), [], 9, 0)] from rfl, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBD : ∀ x : ℝ, 2 ≤ x → twB 3 3 n x + zp x 3 * twB 3 3 (n - 3) x + g2 3 * ttD (n - 3) x ≤ lin D1_BD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 6) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 3)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 3 * (S x 3 * S x (2 * j))) ≤ (S x 3 * (S x 3 * S x (n + 2 - 9))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 9)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    have q4 : ((x ^ 2 - 4) * S x (2 * j)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 9)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 9)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * j + 6) (2 * j + 3) (by omega) (by omega), twB33 x (n - 3) (2 * j + 3) (2 * j) (by omega) (by omega), ttD_eq x (n - 3) (2 * j + 6) (2 * j + 3) (2 * j) (by omega) (by omega) (by omega)]
    rw [show D1_BD = [((6 : ℤ), [], 3, 0), ((12 : ℤ), [3], 6, 0), ((4 : ℤ), [3, 3], 9, 0), ((2 : ℤ), [], 9, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [60, 207, 431, 1565, 1576, 1580] [0, 780, 784, 791, 795, 2274] (by norm_num) rfl (by decide) (fun x hx => ?_)
  have hw := wp_nn hx 1000 [0, 780, 784, 791, 795, 2274]
  rw [t3A_3, t3B_3]
  by_cases h2 : x < 2
  · simp only [ttU_lt h2]
    have nM := ttM_nn hx
    have nL := ttL_nn hx
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx 3
    have ng := g2_nonneg 3
    have pA : 0 ≤ max (ttM n x + zp x 3 * ttM (n - 3) x) (ttL n x + zp x 3 * ttL (n - 3) x + g2 3 * twB 3 3 (n - 3) x) :=
      le_max_of_le_right (by
        have h1 := nL n
        have h2 := mul_nonneg nz (nL (n - 3))
        have h3 := mul_nonneg ng (nB (n - 3))
        linarith)
    have pB : 0 ≤ max (twB 3 3 n x + zp x 3 * twB 3 3 (n - 3) x + g2 3 * ttM (n - 3) x) (g2 3 * ttL (n - 3) x) :=
      le_max_of_le_left (by
        have h1 := nB n
        have h2 := mul_nonneg nz (nB (n - 3))
        have h3 := mul_nonneg ng (nM (n - 3))
        linarith)
    refine mono_max hw pA pB (max_le_max (dAM x hx) (dAL x hx)) (max_le_max (dBM x hx) (dBL x hx)) ?_
    exact max_ineq (D1_c0 n (by omega) (by omega) x ⟨hx, h2⟩) (D1_c1 n (by omega) (by omega) x ⟨hx, h2⟩)
      (D1_c2 n (by omega) (by omega) x ⟨hx, h2⟩) (D1_c3 n (by omega) (by omega) x ⟨hx, h2⟩)
  · have h2' : 2 ≤ x := not_lt.1 h2
    simp only [ttU_ge h2']
    have lo := low3 h2' (n := n) (by omega)
    rw [max_eq_left lo.1, max_eq_left lo.2]
    have nD := fun q (h : 4 ≤ q) => ttD_nn h2' h
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx 3
    have ng := g2_nonneg 3
    refine mono_ineq hw ?_ ?_ (dAD x h2') (dBD x h2') (D1_c4 n (by omega) (by omega) x h2')
    · have h1 := nD n (by omega)
      have h2 := mul_nonneg nz (nD (n - 3) (by omega))
      linarith
    · have h1 := nB n
      have h2 := mul_nonneg nz (nB (n - 3))
      have h3 := mul_nonneg ng (nD (n - 3) (by omega))
      linarith
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def D2_AM : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [5], 5, 0), ((8 : ℤ), [], 8, 0), ((2 : ℤ), [3, 5], 8, 0), ((8 : ℤ), [3], 11, 0)]
def D2_BM : List Term := [((4 : ℤ), [], 3, 0), ((2 : ℤ), [], 5, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [3], 8, 0), ((4 : ℤ), [5], 8, 0), ((4 : ℤ), [3, 5], 11, 0)]
def D2_AL : List Term := [((4 : ℤ), [], 6, 0), ((8 : ℤ), [], 8, 0), ((8 : ℤ), [3], 11, 0), ((4 : ℤ), [5], 11, 0)]
def D2_BL : List Term := [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [5], 8, 0), ((8 : ℤ), [], 11, 0), ((4 : ℤ), [3, 5], 11, 0)]
def D2_AD : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [5], 5, 0), ((8 : ℤ), [], 8, 0), ((2 : ℤ), [3, 5], 8, 0), ((8 : ℤ), [3], 11, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [5], 11, 1)]
def D2_BD : List Term := [((4 : ℤ), [], 3, 0), ((2 : ℤ), [], 5, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [3], 8, 0), ((4 : ℤ), [5], 8, 0), ((4 : ℤ), [3, 5], 11, 0), ((2 : ℤ), [], 11, 1)]
set_option maxRecDepth 20000 in
theorem D2_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 592, 592, 592, 2015]) x * ((lin D2_AM) n x ^ 2 + (lin D2_BM) n x ^ 2) ≤ ev (wp 1000 [86, 271, 272, 1579, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D2_AM) (p_lin D2_BM) (m := 23) (by omega) (r_lin (m := 23) D2_AM (by decide)) (r_lin (m := 23) D2_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D2_c1 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 592, 592, 592, 2015]) x * ((lin D2_AM) n x ^ 2 + (lin D2_BL) n x ^ 2) ≤ ev (wp 1000 [86, 271, 272, 1579, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D2_AM) (p_lin D2_BL) (m := 23) (by omega) (r_lin (m := 23) D2_AM (by decide)) (r_lin (m := 23) D2_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D2_c2 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 592, 592, 592, 2015]) x * ((lin D2_AL) n x ^ 2 + (lin D2_BM) n x ^ 2) ≤ ev (wp 1000 [86, 271, 272, 1579, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D2_AL) (p_lin D2_BM) (m := 23) (by omega) (r_lin (m := 23) D2_AL (by decide)) (r_lin (m := 23) D2_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D2_c3 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 592, 592, 592, 2015]) x * ((lin D2_AL) n x ^ 2 + (lin D2_BL) n x ^ 2) ≤ ev (wp 1000 [86, 271, 272, 1579, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D2_AL) (p_lin D2_BL) (m := 23) (by omega) (r_lin (m := 23) D2_AL (by decide)) (r_lin (m := 23) D2_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D2_c4 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 2 ≤ x → ev (wp 1000 [0, 592, 592, 592, 2015]) x * ((lin D2_AD) n x ^ 2 + (lin D2_BD) n x ^ 2) ≤ ev (wp 1000 [86, 271, 272, 1579, 1580]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D2_AD) (p_lin D2_BD) (m := 23) (by omega) (r_lin (m := 23) D2_AD (by decide)) (r_lin (m := 23) D2_BD (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 1 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D2 (k j n : ℕ) (hn : n + 2 = (2 * j + 11)) (hN : 25 ≤ n + 2) : Beat n (t3A 5 n) (t3B 5 n) := by
  have dAM : ∀ x : ℝ, 0 < x → ttM n x + zp x 5 * ttM (n - 5) x + g2 5 * twB 3 3 (n - 5) x ≤ lin D2_AM n x := by
    intro x hx
    have ef0 : f2 5 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 5 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 11) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 11)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 8)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 5 * S x (2 * j + 6)) ≤ (S x 5 * S x (n + 2 - 5)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 5)) (by omega) (by omega)) (S_nn hx 5))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x 5 * S x (2 * j + 3))) ≤ (S x 3 * (S x 5 * S x (n + 2 - 8))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 5)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 3) ≤ S x (n + 2 - 8) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j)) ≤ (S x 3 * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttM_eq x n (2 * j + 11) (2 * j + 8) (by omega) (by omega), ttM_eq x (n - 5) (2 * j + 6) (2 * j + 3) (by omega) (by omega), twB33 x (n - 5) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D2_AM = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [5], 5, 0), ((8 : ℤ), [], 8, 0), ((2 : ℤ), [3, 5], 8, 0), ((8 : ℤ), [3], 11, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAL : ∀ x : ℝ, 0 < x → ttL n x + zp x 5 * ttL (n - 5) x + g2 5 * twB 3 3 (n - 5) x ≤ lin D2_AL n x := by
    intro x hx
    have ef0 : f2 5 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 5 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 5) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 5 * S x (2 * j)) ≤ (S x 5 * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) (S_nn hx 5))
      try simp only [S0, S2] at *
      linarith
    have q3 : S x (2 * j + 3) ≤ S x (n + 2 - 8) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * S x (2 * j)) ≤ (S x 3 * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttL_eq x n (2 * j + 5) (by omega), ttL_eq x (n - 5) (2 * j) (by omega), twB33 x (n - 5) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D2_AL = [((4 : ℤ), [], 6, 0), ((8 : ℤ), [], 8, 0), ((8 : ℤ), [3], 11, 0), ((4 : ℤ), [5], 11, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAD : ∀ x : ℝ, 2 ≤ x → ttD n x + zp x 5 * ttD (n - 5) x + g2 5 * twB 3 3 (n - 5) x ≤ lin D2_AD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 5 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 5 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 11) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 11)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 8)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : ((x ^ 2 - 4) * S x (2 * j + 5)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 5 * S x (2 * j + 6)) ≤ (S x 5 * S x (n + 2 - 5)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 5)) (by omega) (by omega)) (S_nn hx 5))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 3 * (S x 5 * S x (2 * j + 3))) ≤ (S x 3 * (S x 5 * S x (n + 2 - 8))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 5)))
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 5 * ((x ^ 2 - 4) * S x (2 * j))) ≤ (S x 5 * ((x ^ 2 - 4) * S x (n + 2 - 11))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) (mul_nonneg (S_nn hx 5) hu))
      try simp only [S0, S2] at *
      linarith
    have q7 : S x (2 * j + 3) ≤ S x (n + 2 - 8) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 3 * S x (2 * j)) ≤ (S x 3 * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttD_eq x n (2 * j + 11) (2 * j + 8) (2 * j + 5) (by omega) (by omega) (by omega), ttD_eq x (n - 5) (2 * j + 6) (2 * j + 3) (2 * j) (by omega) (by omega) (by omega), twB33 x (n - 5) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D2_AD = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [5], 5, 0), ((8 : ℤ), [], 8, 0), ((2 : ℤ), [3, 5], 8, 0), ((8 : ℤ), [3], 11, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [5], 11, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBM : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x 5 * twB 3 3 (n - 5) x + g2 5 * ttM (n - 5) x ≤ lin D2_BM n x := by
    intro x hx
    have ef0 : f2 5 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 5 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 8) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 5)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 5 * S x (2 * j + 3)) ≤ (S x 5 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 5))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x 5 * S x (2 * j))) ≤ (S x 3 * (S x 5 * S x (n + 2 - 11))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 5)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 6) ≤ S x (n + 2 - 5) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 5)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j + 3)) ≤ (S x 3 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * j + 8) (2 * j + 5) (by omega) (by omega), twB33 x (n - 5) (2 * j + 3) (2 * j) (by omega) (by omega), ttM_eq x (n - 5) (2 * j + 6) (2 * j + 3) (by omega) (by omega)]
    rw [show D2_BM = [((4 : ℤ), [], 3, 0), ((2 : ℤ), [], 5, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [3], 8, 0), ((4 : ℤ), [5], 8, 0), ((4 : ℤ), [3, 5], 11, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBL : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x 5 * twB 3 3 (n - 5) x + g2 5 * ttL (n - 5) x ≤ lin D2_BL n x := by
    intro x hx
    have ef0 : f2 5 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 5 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 8) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 5)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 5 * S x (2 * j + 3)) ≤ (S x 5 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 5))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x 5 * S x (2 * j))) ≤ (S x 3 * (S x 5 * S x (n + 2 - 11))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 5)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j) ≤ S x (n + 2 - 11) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * j + 8) (2 * j + 5) (by omega) (by omega), twB33 x (n - 5) (2 * j + 3) (2 * j) (by omega) (by omega), ttL_eq x (n - 5) (2 * j) (by omega)]
    rw [show D2_BL = [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [5], 8, 0), ((8 : ℤ), [], 11, 0), ((4 : ℤ), [3, 5], 11, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBD : ∀ x : ℝ, 2 ≤ x → twB 3 3 n x + zp x 5 * twB 3 3 (n - 5) x + g2 5 * ttD (n - 5) x ≤ lin D2_BD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 5 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 5 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 8) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 5)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 5 * S x (2 * j + 3)) ≤ (S x 5 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 5))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x 5 * S x (2 * j))) ≤ (S x 3 * (S x 5 * S x (n + 2 - 11))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 5)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 6) ≤ S x (n + 2 - 5) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 5)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j + 3)) ≤ (S x 3 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q7 : ((x ^ 2 - 4) * S x (2 * j)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 11)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * j + 8) (2 * j + 5) (by omega) (by omega), twB33 x (n - 5) (2 * j + 3) (2 * j) (by omega) (by omega), ttD_eq x (n - 5) (2 * j + 6) (2 * j + 3) (2 * j) (by omega) (by omega) (by omega)]
    rw [show D2_BD = [((4 : ℤ), [], 3, 0), ((2 : ℤ), [], 5, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [3], 8, 0), ((4 : ℤ), [5], 8, 0), ((4 : ℤ), [3, 5], 11, 0), ((2 : ℤ), [], 11, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [86, 271, 272, 1579, 1580] [0, 592, 592, 592, 2015] (by norm_num) rfl (by decide) (fun x hx => ?_)
  have hw := wp_nn hx 1000 [0, 592, 592, 592, 2015]
  rw [t3A_ne (m := 5) (by omega), t3B_ne (m := 5) (by omega)]
  by_cases h2 : x < 2
  · simp only [ttU_lt h2]
    have nM := ttM_nn hx
    have nL := ttL_nn hx
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx 5
    have ng := g2_nonneg 5
    have pA : 0 ≤ max (ttM n x + zp x 5 * ttM (n - 5) x + g2 5 * twB 3 3 (n - 5) x) (ttL n x + zp x 5 * ttL (n - 5) x + g2 5 * twB 3 3 (n - 5) x) :=
      le_max_of_le_right (by
        have h1 := nL n
        have h2 := mul_nonneg nz (nL (n - 5))
        have h3 := mul_nonneg ng (nB (n - 5))
        linarith)
    have pB : 0 ≤ max (twB 3 3 n x + zp x 5 * twB 3 3 (n - 5) x + g2 5 * ttM (n - 5) x) (twB 3 3 n x + zp x 5 * twB 3 3 (n - 5) x + g2 5 * ttL (n - 5) x) :=
      le_max_of_le_left (by
        have h1 := nB n
        have h2 := mul_nonneg nz (nB (n - 5))
        have h3 := mul_nonneg ng (nM (n - 5))
        linarith)
    refine mono_max hw pA pB (max_le_max (dAM x hx) (dAL x hx)) (max_le_max (dBM x hx) (dBL x hx)) ?_
    exact max_ineq (D2_c0 n (by omega) (by omega) x ⟨hx, h2⟩) (D2_c1 n (by omega) (by omega) x ⟨hx, h2⟩)
      (D2_c2 n (by omega) (by omega) x ⟨hx, h2⟩) (D2_c3 n (by omega) (by omega) x ⟨hx, h2⟩)
  · have h2' : 2 ≤ x := not_lt.1 h2
    simp only [ttU_ge h2']
    rw [max_eq_left (lowm h2' (m := 5) (n := n) (by omega) _), max_eq_left (lowmB h2' (m := 5) (n := n) (by omega) _)]
    have nD := fun q (h : 4 ≤ q) => ttD_nn h2' h
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx 5
    have ng := g2_nonneg 5
    refine mono_ineq hw ?_ ?_ (dAD x h2') (dBD x h2') (D2_c4 n (by omega) (by omega) x h2')
    · have h1 := nD n (by omega)
      have h2 := mul_nonneg nz (nD (n - 5) (by omega))
      have h3 := mul_nonneg ng (nB (n - 5))
      linarith
    · have h1 := nB n
      have h2 := mul_nonneg nz (nB (n - 5))
      have h3 := mul_nonneg ng (nD (n - 5) (by omega))
      linarith
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def D3_AM : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [6], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((8 : ℤ), [], 10, 0), ((8 : ℤ), [3], 13, 0)]
def D3_BM : List Term := [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((2 : ℤ), [], 7, 0), ((4 : ℤ), [4], 7, 0), ((4 : ℤ), [3], 10, 0)]
def D3_AL : List Term := [((8 : ℤ), [], 6, 0), ((8 : ℤ), [], 10, 0), ((8 : ℤ), [3], 13, 0)]
def D3_BL : List Term := [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 13, 0)]
def D3_AD : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [6], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((8 : ℤ), [], 10, 0), ((8 : ℤ), [3], 13, 0), ((2 : ℤ), [], 6, 1)]
def D3_BD : List Term := [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((2 : ℤ), [], 7, 0), ((4 : ℤ), [4], 7, 0), ((4 : ℤ), [3], 10, 0), ((2 : ℤ), [], 13, 1)]
set_option maxRecDepth 20000 in
theorem D3_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 666, 666, 666, 2004]) x * ((lin D3_AM) n x ^ 2 + (lin D3_BM) n x ^ 2) ≤ ev (wp 1000 [99, 338, 338, 1612, 1612]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D3_AM) (p_lin D3_BM) (m := 23) (by omega) (r_lin (m := 23) D3_AM (by decide)) (r_lin (m := 23) D3_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D3_c1 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 666, 666, 666, 2004]) x * ((lin D3_AM) n x ^ 2 + (lin D3_BL) n x ^ 2) ≤ ev (wp 1000 [99, 338, 338, 1612, 1612]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D3_AM) (p_lin D3_BL) (m := 23) (by omega) (r_lin (m := 23) D3_AM (by decide)) (r_lin (m := 23) D3_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D3_c2 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 666, 666, 666, 2004]) x * ((lin D3_AL) n x ^ 2 + (lin D3_BM) n x ^ 2) ≤ ev (wp 1000 [99, 338, 338, 1612, 1612]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D3_AL) (p_lin D3_BM) (m := 23) (by omega) (r_lin (m := 23) D3_AL (by decide)) (r_lin (m := 23) D3_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D3_c3 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 666, 666, 666, 2004]) x * ((lin D3_AL) n x ^ 2 + (lin D3_BL) n x ^ 2) ≤ ev (wp 1000 [99, 338, 338, 1612, 1612]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D3_AL) (p_lin D3_BL) (m := 23) (by omega) (r_lin (m := 23) D3_AL (by decide)) (r_lin (m := 23) D3_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D3_c4 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 2 ≤ x → ev (wp 1000 [0, 666, 666, 666, 2004]) x * ((lin D3_AD) n x ^ 2 + (lin D3_BD) n x ^ 2) ≤ ev (wp 1000 [99, 338, 338, 1612, 1612]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D3_AD) (p_lin D3_BD) (m := 23) (by omega) (r_lin (m := 23) D3_AD (by decide)) (r_lin (m := 23) D3_BD (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 1 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D3 (k j n : ℕ) (hn : n + 2 = (2 * k + 2 * j + 13)) (hN : 25 ≤ n + 2) : Beat n (t3A (2 * k + 7) n) (t3B (2 * k + 7) n) := by
  have dAM : ∀ x : ℝ, 0 < x → ttM n x + zp x (2 * k + 7) * ttM (n - (2 * k + 7)) x + g2 (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x ≤ lin D3_AM n x := by
    intro x hx
    have ef0 : f2 (2 * k + 7) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 7) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 13) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 13)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 10)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 7) * S x (2 * j + 6)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 6)) (b := (2 * k + 7)) (c := 6) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 7) * S x (2 * j + 3))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 7))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 3)) (b := (2 * k + 7)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 7)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 3) ≤ S x (n + 2 - 10) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 10)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j)) ≤ (S x 3 * S x (n + 2 - 13)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 13)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttM_eq x n (2 * k + 2 * j + 13) (2 * k + 2 * j + 10) (by omega) (by omega), ttM_eq x (n - (2 * k + 7)) (2 * j + 6) (2 * j + 3) (by omega) (by omega), twB33 x (n - (2 * k + 7)) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D3_AM = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [6], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((8 : ℤ), [], 10, 0), ((8 : ℤ), [3], 13, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAL : ∀ x : ℝ, 0 < x → ttL n x + zp x (2 * k + 7) * ttL (n - (2 * k + 7)) x + g2 (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x ≤ lin D3_AL n x := by
    intro x hx
    have ef0 : f2 (2 * k + 7) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 7) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 7) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x (2 * k + 7) * S x (2 * j)) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 7)) (c := 0) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 0))
      try simp only [S0, S2] at *
      linarith
    have q3 : S x (2 * j + 3) ≤ S x (n + 2 - 10) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 10)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * S x (2 * j)) ≤ (S x 3 * S x (n + 2 - 13)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 13)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttL_eq x n (2 * k + 2 * j + 7) (by omega), ttL_eq x (n - (2 * k + 7)) (2 * j) (by omega), twB33 x (n - (2 * k + 7)) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D3_AL = [((8 : ℤ), [], 6, 0), ((8 : ℤ), [], 10, 0), ((8 : ℤ), [3], 13, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAD : ∀ x : ℝ, 2 ≤ x → ttD n x + zp x (2 * k + 7) * ttD (n - (2 * k + 7)) x + g2 (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x ≤ lin D3_AD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 (2 * k + 7) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 7) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 13) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 13)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 10)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : ((x ^ 2 - 4) * S x (2 * k + 2 * j + 7)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x (2 * k + 7) * S x (2 * j + 6)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 6)) (b := (2 * k + 7)) (c := 6) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 3 * (S x (2 * k + 7) * S x (2 * j + 3))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 7))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 3)) (b := (2 * k + 7)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 7)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q6 : ((x ^ 2 - 4) * (S x (2 * k + 7) * S x (2 * j))) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 7)) (c := 0) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) hu)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 0) hu))
      try simp only [S0, S2] at *
      linarith
    have q7 : S x (2 * j + 3) ≤ S x (n + 2 - 10) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 10)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 3 * S x (2 * j)) ≤ (S x 3 * S x (n + 2 - 13)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 13)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttD_eq x n (2 * k + 2 * j + 13) (2 * k + 2 * j + 10) (2 * k + 2 * j + 7) (by omega) (by omega) (by omega), ttD_eq x (n - (2 * k + 7)) (2 * j + 6) (2 * j + 3) (2 * j) (by omega) (by omega) (by omega), twB33 x (n - (2 * k + 7)) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D3_AD = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [6], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((8 : ℤ), [], 10, 0), ((8 : ℤ), [3], 13, 0), ((2 : ℤ), [], 6, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBM : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x + g2 (2 * k + 7) * ttM (n - (2 * k + 7)) x ≤ lin D3_BM n x := by
    intro x hx
    have ef0 : f2 (2 * k + 7) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 7) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 10) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 7)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 7) * S x (2 * j + 3)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 3)) (b := (2 * k + 7)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 7) * S x (2 * j))) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 7)) (c := 0) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 6) ≤ S x (n + 2 - 7) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 7)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j + 3)) ≤ (S x 3 * S x (n + 2 - 10)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 10)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * k + 2 * j + 10) (2 * k + 2 * j + 7) (by omega) (by omega), twB33 x (n - (2 * k + 7)) (2 * j + 3) (2 * j) (by omega) (by omega), ttM_eq x (n - (2 * k + 7)) (2 * j + 6) (2 * j + 3) (by omega) (by omega)]
    rw [show D3_BM = [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((2 : ℤ), [], 7, 0), ((4 : ℤ), [4], 7, 0), ((4 : ℤ), [3], 10, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBL : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x + g2 (2 * k + 7) * ttL (n - (2 * k + 7)) x ≤ lin D3_BL n x := by
    intro x hx
    have ef0 : f2 (2 * k + 7) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 7) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 10) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 7)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 7) * S x (2 * j + 3)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 3)) (b := (2 * k + 7)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 7) * S x (2 * j))) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 7)) (c := 0) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j) ≤ S x (n + 2 - 13) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 13)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * k + 2 * j + 10) (2 * k + 2 * j + 7) (by omega) (by omega), twB33 x (n - (2 * k + 7)) (2 * j + 3) (2 * j) (by omega) (by omega), ttL_eq x (n - (2 * k + 7)) (2 * j) (by omega)]
    rw [show D3_BL = [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 13, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBD : ∀ x : ℝ, 2 ≤ x → twB 3 3 n x + zp x (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x + g2 (2 * k + 7) * ttD (n - (2 * k + 7)) x ≤ lin D3_BD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 (2 * k + 7) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 7) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 10) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 7)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 7) * S x (2 * j + 3)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 3)) (b := (2 * k + 7)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 7) * S x (2 * j))) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 7)) (c := 0) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 6) ≤ S x (n + 2 - 7) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 7)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j + 3)) ≤ (S x 3 * S x (n + 2 - 10)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 10)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q7 : ((x ^ 2 - 4) * S x (2 * j)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 13)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 13)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * k + 2 * j + 10) (2 * k + 2 * j + 7) (by omega) (by omega), twB33 x (n - (2 * k + 7)) (2 * j + 3) (2 * j) (by omega) (by omega), ttD_eq x (n - (2 * k + 7)) (2 * j + 6) (2 * j + 3) (2 * j) (by omega) (by omega) (by omega)]
    rw [show D3_BD = [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((2 : ℤ), [], 7, 0), ((4 : ℤ), [4], 7, 0), ((4 : ℤ), [3], 10, 0), ((2 : ℤ), [], 13, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [99, 338, 338, 1612, 1612] [0, 666, 666, 666, 2004] (by norm_num) rfl (by decide) (fun x hx => ?_)
  have hw := wp_nn hx 1000 [0, 666, 666, 666, 2004]
  rw [t3A_ne (m := (2 * k + 7)) (by omega), t3B_ne (m := (2 * k + 7)) (by omega)]
  by_cases h2 : x < 2
  · simp only [ttU_lt h2]
    have nM := ttM_nn hx
    have nL := ttL_nn hx
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx (2 * k + 7)
    have ng := g2_nonneg (2 * k + 7)
    have pA : 0 ≤ max (ttM n x + zp x (2 * k + 7) * ttM (n - (2 * k + 7)) x + g2 (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x) (ttL n x + zp x (2 * k + 7) * ttL (n - (2 * k + 7)) x + g2 (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x) :=
      le_max_of_le_right (by
        have h1 := nL n
        have h2 := mul_nonneg nz (nL (n - (2 * k + 7)))
        have h3 := mul_nonneg ng (nB (n - (2 * k + 7)))
        linarith)
    have pB : 0 ≤ max (twB 3 3 n x + zp x (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x + g2 (2 * k + 7) * ttM (n - (2 * k + 7)) x) (twB 3 3 n x + zp x (2 * k + 7) * twB 3 3 (n - (2 * k + 7)) x + g2 (2 * k + 7) * ttL (n - (2 * k + 7)) x) :=
      le_max_of_le_left (by
        have h1 := nB n
        have h2 := mul_nonneg nz (nB (n - (2 * k + 7)))
        have h3 := mul_nonneg ng (nM (n - (2 * k + 7)))
        linarith)
    refine mono_max hw pA pB (max_le_max (dAM x hx) (dAL x hx)) (max_le_max (dBM x hx) (dBL x hx)) ?_
    exact max_ineq (D3_c0 n (by omega) (by omega) x ⟨hx, h2⟩) (D3_c1 n (by omega) (by omega) x ⟨hx, h2⟩)
      (D3_c2 n (by omega) (by omega) x ⟨hx, h2⟩) (D3_c3 n (by omega) (by omega) x ⟨hx, h2⟩)
  · have h2' : 2 ≤ x := not_lt.1 h2
    simp only [ttU_ge h2']
    rw [max_eq_left (lowm h2' (m := (2 * k + 7)) (n := n) (by omega) _), max_eq_left (lowmB h2' (m := (2 * k + 7)) (n := n) (by omega) _)]
    have nD := fun q (h : 4 ≤ q) => ttD_nn h2' h
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx (2 * k + 7)
    have ng := g2_nonneg (2 * k + 7)
    refine mono_ineq hw ?_ ?_ (dAD x h2') (dBD x h2') (D3_c4 n (by omega) (by omega) x h2')
    · have h1 := nD n (by omega)
      have h2 := mul_nonneg nz (nD (n - (2 * k + 7)) (by omega))
      have h3 := mul_nonneg ng (nB (n - (2 * k + 7)))
      linarith
    · have h1 := nB n
      have h2 := mul_nonneg nz (nB (n - (2 * k + 7)))
      have h3 := mul_nonneg ng (nD (n - (2 * k + 7)) (by omega))
      linarith
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def D4_AM : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [4], 4, 0), ((2 : ℤ), [], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((4 : ℤ), [3], 9, 0)]
def D4_BM : List Term := [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((8 : ℤ), [3], 12, 0)]
def D4_AL : List Term := [((8 : ℤ), [], 6, 0), ((8 : ℤ), [], 12, 0)]
def D4_AD : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [4], 4, 0), ((2 : ℤ), [], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((4 : ℤ), [3], 9, 0), ((2 : ℤ), [], 6, 1), ((2 : ℤ), [], 12, 1)]
def D4_BD : List Term := [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((8 : ℤ), [3], 12, 0)]
set_option maxRecDepth 20000 in
theorem D4_c0 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [616, 616, 2911]) x * ((lin D4_AM) n x ^ 2 + (lin D4_BM) n x ^ 2) ≤ ev (wp 1000 [170, 1145, 2824]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D4_AM) (p_lin D4_BM) (m := 20) (by omega) (r_lin (m := 20) D4_AM (by decide)) (r_lin (m := 20) D4_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D4_c1 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [616, 616, 2911]) x * ((lin D4_AL) n x ^ 2 + (lin D4_BM) n x ^ 2) ≤ ev (wp 1000 [170, 1145, 2824]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D4_AL) (p_lin D4_BM) (m := 20) (by omega) (r_lin (m := 20) D4_AL (by decide)) (r_lin (m := 20) D4_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D4_c2 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 2 ≤ x → ev (wp 1000 [616, 616, 2911]) x * ((lin D4_AD) n x ^ 2 + (lin D4_BD) n x ^ 2) ≤ ev (wp 1000 [170, 1145, 2824]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D4_AD) (p_lin D4_BD) (m := 20) (by omega) (r_lin (m := 20) D4_AD (by decide)) (r_lin (m := 20) D4_BD (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 1 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D4 (k j n : ℕ) (hn : n + 2 = (2 * k + 2 * j + 10)) (hN : 22 ≤ n + 2) : Beat n (t3A (2 * k + 4) n) (t3B (2 * k + 4) n) := by
  have dAM : ∀ x : ℝ, 0 < x → ttM n x + zp x (2 * k + 4) * ttM (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x ≤ lin D4_AM n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 10) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 7)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 4) * S x (2 * j + 6)) ≤ (S x 4 * S x (n + 2 - 4)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 6)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 4)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 4) * S x (2 * j + 3))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 7))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 3)) (c := 4) (d := (2 * k + 2 * j + 3)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 3)) (j := (n + 2 - 7)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : f2 (2 * k + 4) * S x (2 * j + 6) ≤ 2 * S x (n + 2 - 6) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 6))
    have q6 : f2 (2 * k + 4) * (S x 3 * S x (2 * j + 3)) ≤ 2 * (S x 3 * S x (n + 2 - 9)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 9)))
    rw [eg, zero_mul, add_zero]
    rw [ttM_eq x n (2 * k + 2 * j + 10) (2 * k + 2 * j + 7) (by omega) (by omega), ttM_eq x (n - (2 * k + 4)) (2 * j + 6) (2 * j + 3) (by omega) (by omega)]
    rw [show D4_AM = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [4], 4, 0), ((2 : ℤ), [], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((4 : ℤ), [3], 9, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dAL : ∀ x : ℝ, 0 < x → ttL n x + zp x (2 * k + 4) * ttL (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x ≤ lin D4_AL n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 4) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x (2 * k + 4) * S x (2 * j)) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 4)) (c := 0) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 0))
      try simp only [S0, S2] at *
      linarith
    have q3 : f2 (2 * k + 4) * S x (2 * j) ≤ 2 * S x (n + 2 - 12) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 12))
    rw [eg, zero_mul, add_zero]
    rw [ttL_eq x n (2 * k + 2 * j + 4) (by omega), ttL_eq x (n - (2 * k + 4)) (2 * j) (by omega)]
    rw [show D4_AL = [((8 : ℤ), [], 6, 0), ((8 : ℤ), [], 12, 0)] from rfl, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dAD : ∀ x : ℝ, 2 ≤ x → ttD n x + zp x (2 * k + 4) * ttD (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x ≤ lin D4_AD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 10) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 7)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : ((x ^ 2 - 4) * S x (2 * k + 2 * j + 4)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x (2 * k + 4) * S x (2 * j + 6)) ≤ (S x 4 * S x (n + 2 - 4)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 6)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 4)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 3 * (S x (2 * k + 4) * S x (2 * j + 3))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 7))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 3)) (c := 4) (d := (2 * k + 2 * j + 3)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 3)) (j := (n + 2 - 7)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q6 : ((x ^ 2 - 4) * (S x (2 * k + 4) * S x (2 * j))) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 4)) (c := 0) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) hu)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 0) hu))
      try simp only [S0, S2] at *
      linarith
    have q7 : f2 (2 * k + 4) * S x (2 * j + 6) ≤ 2 * S x (n + 2 - 6) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 6))
    have q8 : f2 (2 * k + 4) * (S x 3 * S x (2 * j + 3)) ≤ 2 * (S x 3 * S x (n + 2 - 9)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 9)))
    have q9 : f2 (2 * k + 4) * ((x ^ 2 - 4) * S x (2 * j)) ≤ 2 * ((x ^ 2 - 4) * S x (n + 2 - 12)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 12)) (by omega) (by omega)) hu)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg hu (S_nn hx (n + 2 - 12)))
    rw [eg, zero_mul, add_zero]
    rw [ttD_eq x n (2 * k + 2 * j + 10) (2 * k + 2 * j + 7) (2 * k + 2 * j + 4) (by omega) (by omega) (by omega), ttD_eq x (n - (2 * k + 4)) (2 * j + 6) (2 * j + 3) (2 * j) (by omega) (by omega) (by omega)]
    rw [show D4_AD = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [4], 4, 0), ((2 : ℤ), [], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((4 : ℤ), [3], 9, 0), ((2 : ℤ), [], 6, 1), ((2 : ℤ), [], 12, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dBM : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttM (n - (2 * k + 4)) x ≤ lin D4_BM n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 7) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 4)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 4) * S x (2 * j + 3)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 3)) (c := 4) (d := (2 * k + 2 * j + 3)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 3)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 4) * S x (2 * j))) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 4)) (c := 0) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q5 : f2 (2 * k + 4) * S x (2 * j + 3) ≤ 2 * S x (n + 2 - 9) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 9))
    have q6 : f2 (2 * k + 4) * (S x 3 * S x (2 * j)) ≤ 2 * (S x 3 * S x (n + 2 - 12)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 12)))
    rw [eg, zero_mul, add_zero]
    rw [twB33 x n (2 * k + 2 * j + 7) (2 * k + 2 * j + 4) (by omega) (by omega), twB33 x (n - (2 * k + 4)) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D4_BM = [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((8 : ℤ), [3], 12, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dBL : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttL (n - (2 * k + 4)) x ≤ lin D4_BM n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 7) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 4)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 4) * S x (2 * j + 3)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 3)) (c := 4) (d := (2 * k + 2 * j + 3)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 3)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 4) * S x (2 * j))) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 4)) (c := 0) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q5 : f2 (2 * k + 4) * S x (2 * j + 3) ≤ 2 * S x (n + 2 - 9) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 9))
    have q6 : f2 (2 * k + 4) * (S x 3 * S x (2 * j)) ≤ 2 * (S x 3 * S x (n + 2 - 12)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 12)))
    rw [eg, zero_mul, add_zero]
    rw [twB33 x n (2 * k + 2 * j + 7) (2 * k + 2 * j + 4) (by omega) (by omega), twB33 x (n - (2 * k + 4)) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D4_BM = [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((8 : ℤ), [3], 12, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dBD : ∀ x : ℝ, 2 ≤ x → twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttD (n - (2 * k + 4)) x ≤ lin D4_BD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 7) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 4)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 4) * S x (2 * j + 3)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 3)) (c := 4) (d := (2 * k + 2 * j + 3)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 3)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 4) * S x (2 * j))) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j)) (b := (2 * k + 4)) (c := 0) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q5 : f2 (2 * k + 4) * S x (2 * j + 3) ≤ 2 * S x (n + 2 - 9) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 3)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 9))
    have q6 : f2 (2 * k + 4) * (S x 3 * S x (2 * j)) ≤ 2 * (S x 3 * S x (n + 2 - 12)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 12)))
    rw [eg, zero_mul, add_zero]
    rw [twB33 x n (2 * k + 2 * j + 7) (2 * k + 2 * j + 4) (by omega) (by omega), twB33 x (n - (2 * k + 4)) (2 * j + 3) (2 * j) (by omega) (by omega)]
    rw [show D4_BD = [((4 : ℤ), [], 3, 0), ((8 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((8 : ℤ), [3], 12, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [170, 1145, 2824] [616, 616, 2911] (by norm_num) rfl (by decide) (fun x hx => ?_)
  have hw := wp_nn hx 1000 [616, 616, 2911]
  rw [t3A_ne (m := (2 * k + 4)) (by omega), t3B_ne (m := (2 * k + 4)) (by omega)]
  by_cases h2 : x < 2
  · simp only [ttU_lt h2]
    have nM := ttM_nn hx
    have nL := ttL_nn hx
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx (2 * k + 4)
    have ng := g2_nonneg (2 * k + 4)
    have pA : 0 ≤ max (ttM n x + zp x (2 * k + 4) * ttM (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x) (ttL n x + zp x (2 * k + 4) * ttL (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x) :=
      le_max_of_le_right (by
        have h1 := nL n
        have h2 := mul_nonneg nz (nL (n - (2 * k + 4)))
        have h3 := mul_nonneg ng (nB (n - (2 * k + 4)))
        linarith)
    have pB : 0 ≤ max (twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttM (n - (2 * k + 4)) x) (twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttL (n - (2 * k + 4)) x) :=
      le_max_of_le_left (by
        have h1 := nB n
        have h2 := mul_nonneg nz (nB (n - (2 * k + 4)))
        have h3 := mul_nonneg ng (nM (n - (2 * k + 4)))
        linarith)
    refine mono_max hw pA pB (max_le_max (dAM x hx) (dAL x hx)) (max_le_max (dBM x hx) (dBL x hx)) ?_
    exact max_ineq (D4_c0 n (by omega) (by omega) x ⟨hx, h2⟩) (D4_c0 n (by omega) (by omega) x ⟨hx, h2⟩)
      (D4_c1 n (by omega) (by omega) x ⟨hx, h2⟩) (D4_c1 n (by omega) (by omega) x ⟨hx, h2⟩)
  · have h2' : 2 ≤ x := not_lt.1 h2
    simp only [ttU_ge h2']
    rw [max_eq_left (lowm h2' (m := (2 * k + 4)) (n := n) (by omega) _), max_eq_left (lowmB h2' (m := (2 * k + 4)) (n := n) (by omega) _)]
    have nD := fun q (h : 4 ≤ q) => ttD_nn h2' h
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx (2 * k + 4)
    have ng := g2_nonneg (2 * k + 4)
    refine mono_ineq hw ?_ ?_ (dAD x h2') (dBD x h2') (D4_c2 n (by omega) (by omega) x h2')
    · have h1 := nD n (by omega)
      have h2 := mul_nonneg nz (nD (n - (2 * k + 4)) (by omega))
      have h3 := mul_nonneg ng (nB (n - (2 * k + 4)))
      linarith
    · have h1 := nB n
      have h2 := mul_nonneg nz (nB (n - (2 * k + 4)))
      have h3 := mul_nonneg ng (nD (n - (2 * k + 4)) (by omega))
      linarith
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def D5_AM : List Term := [((1 : ℤ), [], 0, 0), ((3 : ℤ), [3], 3, 0), ((2 : ℤ), [3, 3], 6, 0)]
def D5_BM : List Term := [((6 : ℤ), [], 3, 0), ((12 : ℤ), [3], 6, 0), ((4 : ℤ), [3, 3], 9, 0)]
def D5_AL : List Term := [((12 : ℤ), [], 6, 0), ((12 : ℤ), [3], 9, 0)]
def D5_BL : List Term := [((8 : ℤ), [], 9, 0)]
def D5_AD : List Term := [((1 : ℤ), [], 0, 0), ((3 : ℤ), [3], 3, 0), ((2 : ℤ), [3, 3], 6, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [3], 9, 1)]
def D5_BD : List Term := [((6 : ℤ), [], 3, 0), ((12 : ℤ), [3], 6, 0), ((4 : ℤ), [3, 3], 9, 0), ((2 : ℤ), [], 9, 1)]
set_option maxRecDepth 20000 in
theorem D5_c0 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [1005, 1009, 1011, 1012, 2401]) x * ((lin D5_AM) n x ^ 2 + (lin D5_BM) n x ^ 2) ≤ ev (wp 1000 [135, 1565, 1570, 1573, 1589]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D5_AM) (p_lin D5_BM) (m := 20) (by omega) (r_lin (m := 20) D5_AM (by decide)) (r_lin (m := 20) D5_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D5_c1 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [1005, 1009, 1011, 1012, 2401]) x * ((lin D5_AM) n x ^ 2 + (lin D5_BL) n x ^ 2) ≤ ev (wp 1000 [135, 1565, 1570, 1573, 1589]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D5_AM) (p_lin D5_BL) (m := 20) (by omega) (r_lin (m := 20) D5_AM (by decide)) (r_lin (m := 20) D5_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D5_c2 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [1005, 1009, 1011, 1012, 2401]) x * ((lin D5_AL) n x ^ 2 + (lin D5_BM) n x ^ 2) ≤ ev (wp 1000 [135, 1565, 1570, 1573, 1589]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D5_AL) (p_lin D5_BM) (m := 20) (by omega) (r_lin (m := 20) D5_AL (by decide)) (r_lin (m := 20) D5_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D5_c3 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [1005, 1009, 1011, 1012, 2401]) x * ((lin D5_AL) n x ^ 2 + (lin D5_BL) n x ^ 2) ≤ ev (wp 1000 [135, 1565, 1570, 1573, 1589]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D5_AL) (p_lin D5_BL) (m := 20) (by omega) (r_lin (m := 20) D5_AL (by decide)) (r_lin (m := 20) D5_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D5_c4 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 2 ≤ x → ev (wp 1000 [1005, 1009, 1011, 1012, 2401]) x * ((lin D5_AD) n x ^ 2 + (lin D5_BD) n x ^ 2) ≤ ev (wp 1000 [135, 1565, 1570, 1573, 1589]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D5_AD) (p_lin D5_BD) (m := 20) (by omega) (r_lin (m := 20) D5_AD (by decide)) (r_lin (m := 20) D5_BD (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 1 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D5 (k j n : ℕ) (hn : n + 2 = (2 * j + 10)) (hN : 22 ≤ n + 2) : Beat n (t3A 3 n) (t3B 3 n) := by
  have dAM : ∀ x : ℝ, 0 < x → ttM n x + zp x 3 * ttM (n - 3) x ≤ lin D5_AM n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 10) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 10)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 7)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 3 * (S x 3 * S x (2 * j + 4))) ≤ (S x 3 * (S x 3 * S x (n + 2 - 6))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    rw [ttM_eq x n (2 * j + 10) (2 * j + 7) (by omega) (by omega), ttM_eq x (n - 3) (2 * j + 7) (2 * j + 4) (by omega) (by omega)]
    rw [show D5_AM = [((1 : ℤ), [], 0, 0), ((3 : ℤ), [3], 3, 0), ((2 : ℤ), [3, 3], 6, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAL : ∀ x : ℝ, 0 < x → ttL n x + zp x 3 * ttL (n - 3) x + g2 3 * twB 3 3 (n - 3) x ≤ lin D5_AL n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 4) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 1)) ≤ (S x 3 * S x (n + 2 - 9)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttL_eq x n (2 * j + 4) (by omega), ttL_eq x (n - 3) (2 * j + 1) (by omega), twB33 x (n - 3) (2 * j + 4) (2 * j + 1) (by omega) (by omega)]
    rw [show D5_AL = [((12 : ℤ), [], 6, 0), ((12 : ℤ), [3], 9, 0)] from rfl, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAD : ∀ x : ℝ, 2 ≤ x → ttD n x + zp x 3 * ttD (n - 3) x ≤ lin D5_AD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 10) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 10)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 7)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : ((x ^ 2 - 4) * S x (2 * j + 4)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x 3 * S x (2 * j + 4))) ≤ (S x 3 * (S x 3 * S x (n + 2 - 6))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 3 * ((x ^ 2 - 4) * S x (2 * j + 1))) ≤ (S x 3 * ((x ^ 2 - 4) * S x (n + 2 - 9))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 9)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) hu))
      try simp only [S0, S2] at *
      linarith
    rw [ttD_eq x n (2 * j + 10) (2 * j + 7) (2 * j + 4) (by omega) (by omega) (by omega), ttD_eq x (n - 3) (2 * j + 7) (2 * j + 4) (2 * j + 1) (by omega) (by omega) (by omega)]
    rw [show D5_AD = [((1 : ℤ), [], 0, 0), ((3 : ℤ), [3], 3, 0), ((2 : ℤ), [3, 3], 6, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [3], 9, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBM : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x 3 * twB 3 3 (n - 3) x + g2 3 * ttM (n - 3) x ≤ lin D5_BM n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 7) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 4)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 3 * (S x 3 * S x (2 * j + 1))) ≤ (S x 3 * (S x 3 * S x (n + 2 - 9))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 9)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * j + 7) (2 * j + 4) (by omega) (by omega), twB33 x (n - 3) (2 * j + 4) (2 * j + 1) (by omega) (by omega), ttM_eq x (n - 3) (2 * j + 7) (2 * j + 4) (by omega) (by omega)]
    rw [show D5_BM = [((6 : ℤ), [], 3, 0), ((12 : ℤ), [3], 6, 0), ((4 : ℤ), [3, 3], 9, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBL : ∀ x : ℝ, 0 < x → g2 3 * ttL (n - 3) x ≤ lin D5_BL n x := by
    intro x hx
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 1) ≤ S x (n + 2 - 9) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    rw [ttL_eq x (n - 3) (2 * j + 1) (by omega)]
    rw [show D5_BL = [((8 : ℤ), [], 9, 0)] from rfl, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBD : ∀ x : ℝ, 2 ≤ x → twB 3 3 n x + zp x 3 * twB 3 3 (n - 3) x + g2 3 * ttD (n - 3) x ≤ lin D5_BD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 3 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 3 = 2 := g2_odd (by omega)
    have q1 : S x (2 * j + 7) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * j + 4)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 3 * (S x 3 * S x (2 * j + 1))) ≤ (S x 3 * (S x 3 * S x (n + 2 - 9))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 9)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 3)))
      try simp only [S0, S2] at *
      linarith
    have q4 : ((x ^ 2 - 4) * S x (2 * j + 1)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 9)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 9)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * j + 7) (2 * j + 4) (by omega) (by omega), twB33 x (n - 3) (2 * j + 4) (2 * j + 1) (by omega) (by omega), ttD_eq x (n - 3) (2 * j + 7) (2 * j + 4) (2 * j + 1) (by omega) (by omega) (by omega)]
    rw [show D5_BD = [((6 : ℤ), [], 3, 0), ((12 : ℤ), [3], 6, 0), ((4 : ℤ), [3, 3], 9, 0), ((2 : ℤ), [], 9, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [135, 1565, 1570, 1573, 1589] [1005, 1009, 1011, 1012, 2401] (by norm_num) rfl (by decide) (fun x hx => ?_)
  have hw := wp_nn hx 1000 [1005, 1009, 1011, 1012, 2401]
  rw [t3A_3, t3B_3]
  by_cases h2 : x < 2
  · simp only [ttU_lt h2]
    have nM := ttM_nn hx
    have nL := ttL_nn hx
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx 3
    have ng := g2_nonneg 3
    have pA : 0 ≤ max (ttM n x + zp x 3 * ttM (n - 3) x) (ttL n x + zp x 3 * ttL (n - 3) x + g2 3 * twB 3 3 (n - 3) x) :=
      le_max_of_le_right (by
        have h1 := nL n
        have h2 := mul_nonneg nz (nL (n - 3))
        have h3 := mul_nonneg ng (nB (n - 3))
        linarith)
    have pB : 0 ≤ max (twB 3 3 n x + zp x 3 * twB 3 3 (n - 3) x + g2 3 * ttM (n - 3) x) (g2 3 * ttL (n - 3) x) :=
      le_max_of_le_left (by
        have h1 := nB n
        have h2 := mul_nonneg nz (nB (n - 3))
        have h3 := mul_nonneg ng (nM (n - 3))
        linarith)
    refine mono_max hw pA pB (max_le_max (dAM x hx) (dAL x hx)) (max_le_max (dBM x hx) (dBL x hx)) ?_
    exact max_ineq (D5_c0 n (by omega) (by omega) x ⟨hx, h2⟩) (D5_c1 n (by omega) (by omega) x ⟨hx, h2⟩)
      (D5_c2 n (by omega) (by omega) x ⟨hx, h2⟩) (D5_c3 n (by omega) (by omega) x ⟨hx, h2⟩)
  · have h2' : 2 ≤ x := not_lt.1 h2
    simp only [ttU_ge h2']
    have lo := low3 h2' (n := n) (by omega)
    rw [max_eq_left lo.1, max_eq_left lo.2]
    have nD := fun q (h : 4 ≤ q) => ttD_nn h2' h
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx 3
    have ng := g2_nonneg 3
    refine mono_ineq hw ?_ ?_ (dAD x h2') (dBD x h2') (D5_c4 n (by omega) (by omega) x h2')
    · have h1 := nD n (by omega)
      have h2 := mul_nonneg nz (nD (n - 3) (by omega))
      linarith
    · have h1 := nB n
      have h2 := mul_nonneg nz (nB (n - 3))
      have h3 := mul_nonneg ng (nD (n - 3) (by omega))
      linarith
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def D6_AM : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [6], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((8 : ℤ), [], 8, 0), ((8 : ℤ), [3], 11, 0)]
def D6_BM : List Term := [((4 : ℤ), [], 3, 0), ((2 : ℤ), [], 5, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [3], 8, 0)]
def D6_AL : List Term := [((4 : ℤ), [], 6, 0), ((12 : ℤ), [], 8, 0), ((8 : ℤ), [3], 11, 0)]
def D6_BL : List Term := [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((4 : ℤ), [3], 8, 0), ((8 : ℤ), [], 11, 0)]
def D6_AD : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [6], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((8 : ℤ), [], 8, 0), ((8 : ℤ), [3], 11, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [], 8, 1)]
def D6_BD : List Term := [((4 : ℤ), [], 3, 0), ((2 : ℤ), [], 5, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [3], 8, 0), ((2 : ℤ), [], 11, 1)]
set_option maxRecDepth 20000 in
theorem D6_c0 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [762, 762, 763, 763, 1964]) x * ((lin D6_AM) n x ^ 2 + (lin D6_BM) n x ^ 2) ≤ ev (wp 1000 [199, 567, 1415, 1415, 1415]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D6_AM) (p_lin D6_BM) (m := 20) (by omega) (r_lin (m := 20) D6_AM (by decide)) (r_lin (m := 20) D6_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D6_c1 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [762, 762, 763, 763, 1964]) x * ((lin D6_AM) n x ^ 2 + (lin D6_BL) n x ^ 2) ≤ ev (wp 1000 [199, 567, 1415, 1415, 1415]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D6_AM) (p_lin D6_BL) (m := 20) (by omega) (r_lin (m := 20) D6_AM (by decide)) (r_lin (m := 20) D6_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D6_c2 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [762, 762, 763, 763, 1964]) x * ((lin D6_AL) n x ^ 2 + (lin D6_BM) n x ^ 2) ≤ ev (wp 1000 [199, 567, 1415, 1415, 1415]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D6_AL) (p_lin D6_BM) (m := 20) (by omega) (r_lin (m := 20) D6_AL (by decide)) (r_lin (m := 20) D6_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D6_c3 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [762, 762, 763, 763, 1964]) x * ((lin D6_AL) n x ^ 2 + (lin D6_BL) n x ^ 2) ≤ ev (wp 1000 [199, 567, 1415, 1415, 1415]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D6_AL) (p_lin D6_BL) (m := 20) (by omega) (r_lin (m := 20) D6_AL (by decide)) (r_lin (m := 20) D6_BL (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D6_c4 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 2 ≤ x → ev (wp 1000 [762, 762, 763, 763, 1964]) x * ((lin D6_AD) n x ^ 2 + (lin D6_BD) n x ^ 2) ≤ ev (wp 1000 [199, 567, 1415, 1415, 1415]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin D6_AD) (p_lin D6_BD) (m := 20) (by omega) (r_lin (m := 20) D6_AD (by decide)) (r_lin (m := 20) D6_BD (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 1 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D6 (k j n : ℕ) (hn : n + 2 = (2 * k + 2 * j + 12)) (hN : 22 ≤ n + 2) : Beat n (t3A (2 * k + 5) n) (t3B (2 * k + 5) n) := by
  have dAM : ∀ x : ℝ, 0 < x → ttM n x + zp x (2 * k + 5) * ttM (n - (2 * k + 5)) x + g2 (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x ≤ lin D6_AM n x := by
    intro x hx
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 5) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 12) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 12)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 9)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 9)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 5) * S x (2 * j + 7)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * k + 5)) (b := (2 * j + 7)) (c := 6) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 5) * S x (2 * j + 4))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 7))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 5)) (c := 4) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 7)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 4) ≤ S x (n + 2 - 8) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j + 1)) ≤ (S x 3 * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 11)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttM_eq x n (2 * k + 2 * j + 12) (2 * k + 2 * j + 9) (by omega) (by omega), ttM_eq x (n - (2 * k + 5)) (2 * j + 7) (2 * j + 4) (by omega) (by omega), twB33 x (n - (2 * k + 5)) (2 * j + 4) (2 * j + 1) (by omega) (by omega)]
    rw [show D6_AM = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [6], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((8 : ℤ), [], 8, 0), ((8 : ℤ), [3], 11, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAL : ∀ x : ℝ, 0 < x → ttL n x + zp x (2 * k + 5) * ttL (n - (2 * k + 5)) x + g2 (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x ≤ lin D6_AL n x := by
    intro x hx
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 5) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 6) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x (2 * k + 5) * S x (2 * j + 1)) ≤ S x (n + 2 - 8) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 1)) (b := (2 * k + 5)) (c := 2) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 2))
      try simp only [S0, S2] at *
      linarith
    have q3 : S x (2 * j + 4) ≤ S x (n + 2 - 8) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * S x (2 * j + 1)) ≤ (S x 3 * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 11)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttL_eq x n (2 * k + 2 * j + 6) (by omega), ttL_eq x (n - (2 * k + 5)) (2 * j + 1) (by omega), twB33 x (n - (2 * k + 5)) (2 * j + 4) (2 * j + 1) (by omega) (by omega)]
    rw [show D6_AL = [((4 : ℤ), [], 6, 0), ((12 : ℤ), [], 8, 0), ((8 : ℤ), [3], 11, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dAD : ∀ x : ℝ, 2 ≤ x → ttD n x + zp x (2 * k + 5) * ttD (n - (2 * k + 5)) x + g2 (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x ≤ lin D6_AD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 5) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 12) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 12)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 9)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 9)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : ((x ^ 2 - 4) * S x (2 * k + 2 * j + 6)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x (2 * k + 5) * S x (2 * j + 7)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * k + 5)) (b := (2 * j + 7)) (c := 6) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 3 * (S x (2 * k + 5) * S x (2 * j + 4))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 7))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 5)) (c := 4) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 7)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q6 : ((x ^ 2 - 4) * (S x (2 * k + 5) * S x (2 * j + 1))) ≤ ((x ^ 2 - 4) * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 1)) (b := (2 * k + 5)) (c := 2) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega) (by omega)) hu)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) (mul_nonneg (S_nn hx 2) hu))
      try simp only [S0, S2] at *
      linarith
    have q7 : S x (2 * j + 4) ≤ S x (n + 2 - 8) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 3 * S x (2 * j + 1)) ≤ (S x 3 * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 11)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [ttD_eq x n (2 * k + 2 * j + 12) (2 * k + 2 * j + 9) (2 * k + 2 * j + 6) (by omega) (by omega) (by omega), ttD_eq x (n - (2 * k + 5)) (2 * j + 7) (2 * j + 4) (2 * j + 1) (by omega) (by omega) (by omega), twB33 x (n - (2 * k + 5)) (2 * j + 4) (2 * j + 1) (by omega) (by omega)]
    rw [show D6_AD = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [6], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((8 : ℤ), [], 8, 0), ((8 : ℤ), [3], 11, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [], 8, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBM : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x + g2 (2 * k + 5) * ttM (n - (2 * k + 5)) x ≤ lin D6_BM n x := by
    intro x hx
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 5) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 9) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 9)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 6)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 5) * S x (2 * j + 4)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 5)) (c := 4) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 5) * S x (2 * j + 1))) ≤ (S x 3 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 1)) (b := (2 * k + 5)) (c := 2) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 2)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 7) ≤ S x (n + 2 - 5) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 5)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j + 4)) ≤ (S x 3 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * k + 2 * j + 9) (2 * k + 2 * j + 6) (by omega) (by omega), twB33 x (n - (2 * k + 5)) (2 * j + 4) (2 * j + 1) (by omega) (by omega), ttM_eq x (n - (2 * k + 5)) (2 * j + 7) (2 * j + 4) (by omega) (by omega)]
    rw [show D6_BM = [((4 : ℤ), [], 3, 0), ((2 : ℤ), [], 5, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [3], 8, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBL : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x + g2 (2 * k + 5) * ttL (n - (2 * k + 5)) x ≤ lin D6_BL n x := by
    intro x hx
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 5) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 9) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 9)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 6)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 5) * S x (2 * j + 4)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 5)) (c := 4) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 5) * S x (2 * j + 1))) ≤ (S x 3 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 1)) (b := (2 * k + 5)) (c := 2) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 2)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 1) ≤ S x (n + 2 - 11) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 11)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * k + 2 * j + 9) (2 * k + 2 * j + 6) (by omega) (by omega), twB33 x (n - (2 * k + 5)) (2 * j + 4) (2 * j + 1) (by omega) (by omega), ttL_eq x (n - (2 * k + 5)) (2 * j + 1) (by omega)]
    rw [show D6_BL = [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((4 : ℤ), [3], 8, 0), ((8 : ℤ), [], 11, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dBD : ∀ x : ℝ, 2 ≤ x → twB 3 3 n x + zp x (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x + g2 (2 * k + 5) * ttD (n - (2 * k + 5)) x ≤ lin D6_BD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 (2 * k + 5) = 2 := g2_odd (by omega)
    have q1 : S x (2 * k + 2 * j + 9) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 9)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 6)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 5) * S x (2 * j + 4)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 5)) (c := 4) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 5) * S x (2 * j + 1))) ≤ (S x 3 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 1)) (b := (2 * k + 5)) (c := 2) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 2)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 7) ≤ S x (n + 2 - 5) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 5)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 3 * S x (2 * j + 4)) ≤ (S x 3 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q7 : ((x ^ 2 - 4) * S x (2 * j + 1)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 11)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    rw [twB33 x n (2 * k + 2 * j + 9) (2 * k + 2 * j + 6) (by omega) (by omega), twB33 x (n - (2 * k + 5)) (2 * j + 4) (2 * j + 1) (by omega) (by omega), ttD_eq x (n - (2 * k + 5)) (2 * j + 7) (2 * j + 4) (2 * j + 1) (by omega) (by omega) (by omega)]
    rw [show D6_BD = [((4 : ℤ), [], 3, 0), ((2 : ℤ), [], 5, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [3], 8, 0), ((2 : ℤ), [], 11, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [199, 567, 1415, 1415, 1415] [762, 762, 763, 763, 1964] (by norm_num) rfl (by decide) (fun x hx => ?_)
  have hw := wp_nn hx 1000 [762, 762, 763, 763, 1964]
  rw [t3A_ne (m := (2 * k + 5)) (by omega), t3B_ne (m := (2 * k + 5)) (by omega)]
  by_cases h2 : x < 2
  · simp only [ttU_lt h2]
    have nM := ttM_nn hx
    have nL := ttL_nn hx
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx (2 * k + 5)
    have ng := g2_nonneg (2 * k + 5)
    have pA : 0 ≤ max (ttM n x + zp x (2 * k + 5) * ttM (n - (2 * k + 5)) x + g2 (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x) (ttL n x + zp x (2 * k + 5) * ttL (n - (2 * k + 5)) x + g2 (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x) :=
      le_max_of_le_right (by
        have h1 := nL n
        have h2 := mul_nonneg nz (nL (n - (2 * k + 5)))
        have h3 := mul_nonneg ng (nB (n - (2 * k + 5)))
        linarith)
    have pB : 0 ≤ max (twB 3 3 n x + zp x (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x + g2 (2 * k + 5) * ttM (n - (2 * k + 5)) x) (twB 3 3 n x + zp x (2 * k + 5) * twB 3 3 (n - (2 * k + 5)) x + g2 (2 * k + 5) * ttL (n - (2 * k + 5)) x) :=
      le_max_of_le_left (by
        have h1 := nB n
        have h2 := mul_nonneg nz (nB (n - (2 * k + 5)))
        have h3 := mul_nonneg ng (nM (n - (2 * k + 5)))
        linarith)
    refine mono_max hw pA pB (max_le_max (dAM x hx) (dAL x hx)) (max_le_max (dBM x hx) (dBL x hx)) ?_
    exact max_ineq (D6_c0 n (by omega) (by omega) x ⟨hx, h2⟩) (D6_c1 n (by omega) (by omega) x ⟨hx, h2⟩)
      (D6_c2 n (by omega) (by omega) x ⟨hx, h2⟩) (D6_c3 n (by omega) (by omega) x ⟨hx, h2⟩)
  · have h2' : 2 ≤ x := not_lt.1 h2
    simp only [ttU_ge h2']
    rw [max_eq_left (lowm h2' (m := (2 * k + 5)) (n := n) (by omega) _), max_eq_left (lowmB h2' (m := (2 * k + 5)) (n := n) (by omega) _)]
    have nD := fun q (h : 4 ≤ q) => ttD_nn h2' h
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx (2 * k + 5)
    have ng := g2_nonneg (2 * k + 5)
    refine mono_ineq hw ?_ ?_ (dAD x h2') (dBD x h2') (D6_c4 n (by omega) (by omega) x h2')
    · have h1 := nD n (by omega)
      have h2 := mul_nonneg nz (nD (n - (2 * k + 5)) (by omega))
      have h3 := mul_nonneg ng (nB (n - (2 * k + 5)))
      linarith
    · have h1 := nB n
      have h2 := mul_nonneg nz (nB (n - (2 * k + 5)))
      have h3 := mul_nonneg ng (nD (n - (2 * k + 5)) (by omega))
      linarith
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def D7_AM : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [4], 4, 0), ((2 : ℤ), [], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((4 : ℤ), [3], 9, 0)]
def D7_BM : List Term := [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [3, 4], 10, 0), ((8 : ℤ), [3], 12, 0)]
def D7_AL : List Term := [((4 : ℤ), [], 6, 0), ((4 : ℤ), [4], 10, 0), ((8 : ℤ), [], 12, 0)]
def D7_AD : List Term := [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [4], 4, 0), ((2 : ℤ), [], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((4 : ℤ), [3], 9, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [4], 10, 1), ((2 : ℤ), [], 12, 1)]
def D7_BD : List Term := [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [3, 4], 10, 0), ((8 : ℤ), [3], 12, 0)]
set_option maxRecDepth 20000 in
theorem D7_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 666, 666, 666, 2004]) x * ((lin D7_AM) n x ^ 2 + (lin D7_BM) n x ^ 2) ≤ ev (wp 1000 [99, 338, 338, 1612, 1612]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D7_AM) (p_lin D7_BM) (m := 23) (by omega) (r_lin (m := 23) D7_AM (by decide)) (r_lin (m := 23) D7_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D7_c1 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x ∧ x < 2 → ev (wp 1000 [0, 666, 666, 666, 2004]) x * ((lin D7_AL) n x ^ 2 + (lin D7_BM) n x ^ 2) ≤ ev (wp 1000 [99, 338, 338, 1612, 1612]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D7_AL) (p_lin D7_BM) (m := 23) (by omega) (r_lin (m := 23) D7_AL (by decide)) (r_lin (m := 23) D7_BM (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 2 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D7_c2 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 2 ≤ x → ev (wp 1000 [0, 666, 666, 666, 2004]) x * ((lin D7_AD) n x ^ 2 + (lin D7_BD) n x ^ 2) ≤ ev (wp 1000 [99, 338, 338, 1612, 1612]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin D7_AD) (p_lin D7_BD) (m := 23) (by omega) (r_lin (m := 23) D7_AD (by decide)) (r_lin (m := 23) D7_BD (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 1 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem D7 (k j n : ℕ) (hn : n + 2 = (2 * k + 2 * j + 11)) (hN : 25 ≤ n + 2) : Beat n (t3A (2 * k + 4) n) (t3B (2 * k + 4) n) := by
  have dAM : ∀ x : ℝ, 0 < x → ttM n x + zp x (2 * k + 4) * ttM (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x ≤ lin D7_AM n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 11) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 11)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 8)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 4) * S x (2 * j + 7)) ≤ (S x 4 * S x (n + 2 - 4)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 7)) (c := 4) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 4)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 4) * S x (2 * j + 4))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 7))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 4)) (c := 4) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 7)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : f2 (2 * k + 4) * S x (2 * j + 7) ≤ 2 * S x (n + 2 - 6) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 6))
    have q6 : f2 (2 * k + 4) * (S x 3 * S x (2 * j + 4)) ≤ 2 * (S x 3 * S x (n + 2 - 9)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 9)))
    rw [eg, zero_mul, add_zero]
    rw [ttM_eq x n (2 * k + 2 * j + 11) (2 * k + 2 * j + 8) (by omega) (by omega), ttM_eq x (n - (2 * k + 4)) (2 * j + 7) (2 * j + 4) (by omega) (by omega)]
    rw [show D7_AM = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [4], 4, 0), ((2 : ℤ), [], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((4 : ℤ), [3], 9, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dAL : ∀ x : ℝ, 0 < x → ttL n x + zp x (2 * k + 4) * ttL (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x ≤ lin D7_AL n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 5) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x (2 * k + 4) * S x (2 * j + 1)) ≤ (S x 4 * S x (n + 2 - 10)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 1)) (c := 4) (d := (2 * k + 2 * j + 1)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 1)) (j := (n + 2 - 10)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q3 : f2 (2 * k + 4) * S x (2 * j + 1) ≤ 2 * S x (n + 2 - 12) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 12))
    rw [eg, zero_mul, add_zero]
    rw [ttL_eq x n (2 * k + 2 * j + 5) (by omega), ttL_eq x (n - (2 * k + 4)) (2 * j + 1) (by omega)]
    rw [show D7_AL = [((4 : ℤ), [], 6, 0), ((4 : ℤ), [4], 10, 0), ((8 : ℤ), [], 12, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dAD : ∀ x : ℝ, 2 ≤ x → ttD n x + zp x (2 * k + 4) * ttD (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x ≤ lin D7_AD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 11) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 11)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 8)) ≤ (S x 3 * S x (n + 2 - 3)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : ((x ^ 2 - 4) * S x (2 * k + 2 * j + 5)) ≤ ((x ^ 2 - 4) * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) hu)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x (2 * k + 4) * S x (2 * j + 7)) ≤ (S x 4 * S x (n + 2 - 4)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 7)) (c := 4) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 4)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 3 * (S x (2 * k + 4) * S x (2 * j + 4))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 7))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 4)) (c := 4) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 7)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q6 : ((x ^ 2 - 4) * (S x (2 * k + 4) * S x (2 * j + 1))) ≤ (S x 4 * ((x ^ 2 - 4) * S x (n + 2 - 10))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 1)) (c := 4) (d := (2 * k + 2 * j + 1)) (by omega) (by omega) (by omega) (by omega)) hu)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 1)) (j := (n + 2 - 10)) (by omega) (by omega)) (mul_nonneg (S_nn hx 4) hu))
      try simp only [S0, S2] at *
      linarith
    have q7 : f2 (2 * k + 4) * S x (2 * j + 7) ≤ 2 * S x (n + 2 - 6) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 6))
    have q8 : f2 (2 * k + 4) * (S x 3 * S x (2 * j + 4)) ≤ 2 * (S x 3 * S x (n + 2 - 9)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 9)))
    have q9 : f2 (2 * k + 4) * ((x ^ 2 - 4) * S x (2 * j + 1)) ≤ 2 * ((x ^ 2 - 4) * S x (n + 2 - 12)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 12)) (by omega) (by omega)) hu)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg hu (S_nn hx (n + 2 - 12)))
    rw [eg, zero_mul, add_zero]
    rw [ttD_eq x n (2 * k + 2 * j + 11) (2 * k + 2 * j + 8) (2 * k + 2 * j + 5) (by omega) (by omega) (by omega), ttD_eq x (n - (2 * k + 4)) (2 * j + 7) (2 * j + 4) (2 * j + 1) (by omega) (by omega) (by omega)]
    rw [show D7_AD = [((1 : ℤ), [], 0, 0), ((2 : ℤ), [3], 3, 0), ((1 : ℤ), [4], 4, 0), ((2 : ℤ), [], 6, 0), ((2 : ℤ), [3, 4], 7, 0), ((4 : ℤ), [3], 9, 0), ((1 : ℤ), [], 6, 1), ((1 : ℤ), [4], 10, 1), ((2 : ℤ), [], 12, 1)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons1, lin_cons1, lin_cons1, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dBM : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttM (n - (2 * k + 4)) x ≤ lin D7_BM n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 8) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 5)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 4) * S x (2 * j + 4)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 4)) (c := 4) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 4) * S x (2 * j + 1))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 10))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 1)) (c := 4) (d := (2 * k + 2 * j + 1)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 1)) (j := (n + 2 - 10)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : f2 (2 * k + 4) * S x (2 * j + 4) ≤ 2 * S x (n + 2 - 9) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 9))
    have q6 : f2 (2 * k + 4) * (S x 3 * S x (2 * j + 1)) ≤ 2 * (S x 3 * S x (n + 2 - 12)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 12)))
    rw [eg, zero_mul, add_zero]
    rw [twB33 x n (2 * k + 2 * j + 8) (2 * k + 2 * j + 5) (by omega) (by omega), twB33 x (n - (2 * k + 4)) (2 * j + 4) (2 * j + 1) (by omega) (by omega)]
    rw [show D7_BM = [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [3, 4], 10, 0), ((8 : ℤ), [3], 12, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dBL : ∀ x : ℝ, 0 < x → twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttL (n - (2 * k + 4)) x ≤ lin D7_BM n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 8) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 5)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 4) * S x (2 * j + 4)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 4)) (c := 4) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 4) * S x (2 * j + 1))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 10))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 1)) (c := 4) (d := (2 * k + 2 * j + 1)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 1)) (j := (n + 2 - 10)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : f2 (2 * k + 4) * S x (2 * j + 4) ≤ 2 * S x (n + 2 - 9) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 9))
    have q6 : f2 (2 * k + 4) * (S x 3 * S x (2 * j + 1)) ≤ 2 * (S x 3 * S x (n + 2 - 12)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 12)))
    rw [eg, zero_mul, add_zero]
    rw [twB33 x n (2 * k + 2 * j + 8) (2 * k + 2 * j + 5) (by omega) (by omega), twB33 x (n - (2 * k + 4)) (2 * j + 4) (2 * j + 1) (by omega) (by omega)]
    rw [show D7_BM = [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [3, 4], 10, 0), ((8 : ℤ), [3], 12, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  have dBD : ∀ x : ℝ, 2 ≤ x → twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttD (n - (2 * k + 4)) x ≤ lin D7_BD n x := by
    intro x hx2
    have hx : 0 < x := by linarith
    have hu : 0 ≤ x ^ 2 - 4 := by nlinarith
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    have q1 : S x (2 * k + 2 * j + 8) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 3 * S x (2 * k + 2 * j + 5)) ≤ (S x 3 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 3))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x (2 * k + 4) * S x (2 * j + 4)) ≤ (S x 4 * S x (n + 2 - 7)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 4)) (b := (2 * k + 4)) (c := 4) (d := (2 * k + 2 * j + 4)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 7)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 3 * (S x (2 * k + 4) * S x (2 * j + 1))) ≤ (S x 3 * (S x 4 * S x (n + 2 - 10))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 4)) (b := (2 * j + 1)) (c := 4) (d := (2 * k + 2 * j + 1)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 3))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 1)) (j := (n + 2 - 10)) (by omega) (by omega)) (mul_nonneg (S_nn hx 3) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : f2 (2 * k + 4) * S x (2 * j + 4) ≤ 2 * S x (n + 2 - 9) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 4)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 9))
    have q6 : f2 (2 * k + 4) * (S x 3 * S x (2 * j + 1)) ≤ 2 * (S x 3 * S x (n + 2 - 12)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 3))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 3) (S_nn hx (n + 2 - 12)))
    rw [eg, zero_mul, add_zero]
    rw [twB33 x n (2 * k + 2 * j + 8) (2 * k + 2 * j + 5) (by omega) (by omega), twB33 x (n - (2 * k + 4)) (2 * j + 4) (2 * j + 1) (by omega) (by omega)]
    rw [show D7_BD = [((4 : ℤ), [], 3, 0), ((4 : ℤ), [3], 6, 0), ((4 : ℤ), [4], 7, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [3, 4], 10, 0), ((8 : ℤ), [3], 12, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, eg, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [99, 338, 338, 1612, 1612] [0, 666, 666, 666, 2004] (by norm_num) rfl (by decide) (fun x hx => ?_)
  have hw := wp_nn hx 1000 [0, 666, 666, 666, 2004]
  rw [t3A_ne (m := (2 * k + 4)) (by omega), t3B_ne (m := (2 * k + 4)) (by omega)]
  by_cases h2 : x < 2
  · simp only [ttU_lt h2]
    have nM := ttM_nn hx
    have nL := ttL_nn hx
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx (2 * k + 4)
    have ng := g2_nonneg (2 * k + 4)
    have pA : 0 ≤ max (ttM n x + zp x (2 * k + 4) * ttM (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x) (ttL n x + zp x (2 * k + 4) * ttL (n - (2 * k + 4)) x + g2 (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x) :=
      le_max_of_le_right (by
        have h1 := nL n
        have h2 := mul_nonneg nz (nL (n - (2 * k + 4)))
        have h3 := mul_nonneg ng (nB (n - (2 * k + 4)))
        linarith)
    have pB : 0 ≤ max (twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttM (n - (2 * k + 4)) x) (twB 3 3 n x + zp x (2 * k + 4) * twB 3 3 (n - (2 * k + 4)) x + g2 (2 * k + 4) * ttL (n - (2 * k + 4)) x) :=
      le_max_of_le_left (by
        have h1 := nB n
        have h2 := mul_nonneg nz (nB (n - (2 * k + 4)))
        have h3 := mul_nonneg ng (nM (n - (2 * k + 4)))
        linarith)
    refine mono_max hw pA pB (max_le_max (dAM x hx) (dAL x hx)) (max_le_max (dBM x hx) (dBL x hx)) ?_
    exact max_ineq (D7_c0 n (by omega) (by omega) x ⟨hx, h2⟩) (D7_c0 n (by omega) (by omega) x ⟨hx, h2⟩)
      (D7_c1 n (by omega) (by omega) x ⟨hx, h2⟩) (D7_c1 n (by omega) (by omega) x ⟨hx, h2⟩)
  · have h2' : 2 ≤ x := not_lt.1 h2
    simp only [ttU_ge h2']
    rw [max_eq_left (lowm h2' (m := (2 * k + 4)) (n := n) (by omega) _), max_eq_left (lowmB h2' (m := (2 * k + 4)) (n := n) (by omega) _)]
    have nD := fun q (h : 4 ≤ q) => ttD_nn h2' h
    have nB := twB_nn hx 3 3
    have nz := zp_nn hx (2 * k + 4)
    have ng := g2_nonneg (2 * k + 4)
    refine mono_ineq hw ?_ ?_ (dAD x h2') (dBD x h2') (D7_c2 n (by omega) (by omega) x h2')
    · have h1 := nD n (by omega)
      have h2 := mul_nonneg nz (nD (n - (2 * k + 4)) (by omega))
      have h3 := mul_nonneg ng (nB (n - (2 * k + 4)))
      linarith
    · have h1 := nB n
      have h2 := mul_nonneg nz (nB (n - (2 * k + 4)))
      have h3 := mul_nonneg ng (nD (n - (2 * k + 4)) (by omega))
      linarith
end Tri.Num1

end

section

namespace Tri.Num1
open Tri
theorem ntt : NTT := by
  intro n m hR h3 hm
  have hn : 20 ≤ n := by unfold Rg at hR; omega
  have hodd : n % 2 = 1 → 23 ≤ n := by unfold Rg at hR; omega
  obtain ⟨e, he⟩ : ∃ e, n + 2 = 6 + m + e := ⟨n + 2 - 6 - m, by omega⟩
  have case00 : n % 2 = 0 → m % 2 = 0 → Beat n (t3A m n) (t3B m n) := by
    intro hnp hmp
    by_cases c1 : 4 ≤ m ∧ 0 ≤ e
    · have h := D4 ((m - 4) / 2) ((e - 0) / 2) n (by omega) (by omega)
      rw [show 2 * ((m - 4) / 2) + 4 = m by omega] at h
      exact h
    exact absurd h3 (by omega)
  have case01 : n % 2 = 0 → m % 2 = 1 → Beat n (t3A m n) (t3B m n) := by
    intro hnp hmp
    by_cases c1 : m = 3 ∧ 1 ≤ e
    · have h := D5 0 ((e - 1) / 2) n (by omega) (by omega)
      obtain rfl : m = 3 := by omega
      exact h
    by_cases c2 : 5 ≤ m ∧ 1 ≤ e
    · have h := D6 ((m - 5) / 2) ((e - 1) / 2) n (by omega) (by omega)
      rw [show 2 * ((m - 5) / 2) + 5 = m by omega] at h
      exact h
    exact absurd h3 (by omega)
  have case10 : n % 2 = 1 → m % 2 = 0 → Beat n (t3A m n) (t3B m n) := by
    intro hnp hmp
    by_cases c1 : 4 ≤ m ∧ 1 ≤ e
    · have h := D7 ((m - 4) / 2) ((e - 1) / 2) n (by omega) (by omega)
      rw [show 2 * ((m - 4) / 2) + 4 = m by omega] at h
      exact h
    exact absurd h3 (by omega)
  have case11 : n % 2 = 1 → m % 2 = 1 → Beat n (t3A m n) (t3B m n) := by
    intro hnp hmp
    by_cases c1 : m = 3 ∧ 0 ≤ e
    · have h := D1 0 ((e - 0) / 2) n (by omega) (by omega)
      obtain rfl : m = 3 := by omega
      exact h
    by_cases c2 : m = 5 ∧ 0 ≤ e
    · have h := D2 0 ((e - 0) / 2) n (by omega) (by omega)
      obtain rfl : m = 5 := by omega
      exact h
    by_cases c3 : 7 ≤ m ∧ 0 ≤ e
    · have h := D3 ((m - 7) / 2) ((e - 0) / 2) n (by omega) (by omega)
      rw [show 2 * ((m - 7) / 2) + 7 = m by omega] at h
      exact h
    exact absurd h3 (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;> rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
  · exact case00 hn2 hm2
  · exact case01 hn2 hm2
  · exact case10 hn2 hm2
  · exact case11 hn2 hm2
end Tri.Num1

end

section

namespace Tri.Glue
open Bic Finset
open scoped Classical
theorem chain_eq (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) :
    (SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
      match p, q with
      | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
      | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
      | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
      | _, _ => False) = Chain k s t := by
  unfold Chain
  congr 1
  funext p q
  rcases p with a | a <;> rcases q with b | b <;> rfl
theorem emb_of {U V : Type} [Fintype U] [DecidableEq V] {G : SimpleGraph V} {H H' : SimpleGraph U} (e : H = H')
    (φ : H ↪g G) : ∃ ψ : H' ↪g G, rng ψ = univ.image φ := by
  subst e
  exact ⟨φ, by ext a; simp [rng]⟩
theorem peel_of {V : Type} [DecidableEq V] {G : SimpleGraph V} {K T : Finset V}
    (h : ∀ Q : Finset V → Prop, Q K →
      (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T) : Peel G K T :=
  h (Peel G K) Peel.base fun _ w q h1 h2 => Peel.add w q h1 h2
end Tri.Glue

end

section

namespace Tri.Glue
open Bic Finset
open scoped Classical
theorem S_pair (x : ℝ) (m : ℕ) :
    (Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m) = (S x m, S x (m + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show ((Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m).2, _) = _
    rw [ih]
    rfl
theorem det_W {n : ℕ} (G : SimpleGraph (Fin n)) (x : ℝ) :
    (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det = Complex.normSq (W G univ x) := by
  have hA : (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix
  have hW : W G univ x =
      Matrix.det ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (G.adjMatrix ℝ).map (algebraMap ℝ ℂ)) := by
    unfold W
    refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun i : Fin n => mem_univ i)) _)
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.subtypeUnivEquiv_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]
    by_cases h : (i : Fin n) = j
    · have h' : ¬ G.Adj (i : Fin n) j := h ▸ G.irrefl
      rw [if_pos h, if_pos h, if_neg h', map_zero, mul_one, mul_zero, add_zero]
    · by_cases h' : G.Adj (i : Fin n) j
      · rw [if_neg h, if_neg h, if_pos h', if_pos h', map_one, mul_one, mul_zero, zero_add]
      · rw [if_neg h, if_neg h, if_neg h', if_neg h', map_zero, mul_zero, mul_zero, add_zero]
  rw [OMA.R_tricyclic_graph_maximal_energy_R1.det_eig _ hA x, hW,
    OMA.R_tricyclic_graph_maximal_energy_R1.det_lin _ hA x _ Complex.I_mul_I, map_prod]
  refine prod_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply]
  ring
theorem toB {n : ℕ} (G : SimpleGraph (Fin n)) {a b : ℝ → ℝ} (F : ℝ → ℝ) (hF : ∀ x, F x = Tri.F n x) (hb : Beat n a b)
    (h : ∀ x : ℝ, 0 < x → |(W G univ x).re| ≤ a x ∧ |(W G univ x).im| ≤ b x) :
    (∀ x, 0 < x → (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det < F x ^ 2) ∨
      ∃ (m : ℕ) (p q : Fin m → ℝ), ∑ i, |p i| < ∑ i, |q i| ∧ ∀ x, 0 < x →
        (∏ i, (x ^ 2 + q i ^ 2)) * (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det ≤
          (∏ i, (x ^ 2 + p i ^ 2)) * F x ^ 2 := by
  have key : ∀ x : ℝ, 0 < x → Complex.normSq (W G univ x) ≤ a x ^ 2 + b x ^ 2 := fun x hx => by
    rw [Tri.nsq]; exact add_le_add (Tri.sq_le_of_abs (h x hx).1) (Tri.sq_le_of_abs (h x hx).2)
  rcases hb with hb | ⟨m, p, q, hpq, hb⟩
  · exact Or.inl fun x hx => by rw [det_W, hF]; exact (key x hx).trans_lt (hb x hx)
  · refine Or.inr ⟨m, p, q, hpq, fun x hx => ?_⟩
    rw [det_W, hF]
    exact (mul_le_mul_of_nonneg_left (key x hx) (prod_nonneg fun i _ => by positivity)).trans (hb x hx)
end Tri.Glue

end

section

namespace Tri.Glue
open Bic Finset
open scoped Classical
theorem core_two {n : ℕ} (G : SimpleGraph (Fin n)) (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (∀ φ : fig8 r s ↪g G, IsTwo G (rng φ) r s) ∧ ∀ d, 1 ≤ d → ∀ φ : dumb r s d ↪g G, IsTwo G (rng φ) r s :=
  Bic.Core.coreTwo Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc Bic.BicVal.valTwo (Fin n) G r s hr hs
theorem attach {n : ℕ} (G : SimpleGraph (Fin n))
    (Ch : (v m : ℕ) → (k : Fin m → ℕ) → (Fin m → Fin v) → (Fin m → Fin v) → SimpleGraph (Fin v ⊕ Σ i, Fin (k i)))
    (hCh : ∀ v m k s t, Ch v m k s t = Chain k s t) (Pl : Finset (Fin n) → Finset (Fin n) → Prop)
    (hPl : ∀ K T, Pl K T → Peel G K T) (K0 : Finset (Fin n)) (t : ℕ) (ht : 3 ≤ t)
    (he : ∃ (ψ : Ch 1 1 (fun _ => t - 1) (fun _ => 0) (fun _ => 0) ↪g G) (u : Fin n) (R : Finset (Fin n)),
      univ.image ψ ∩ R = {u} ∧ (∀ a ∈ univ.image ψ, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧
      Pl K0 R ∧ Pl (univ.image ψ ∪ R) univ) :
    ∃ C R u, CycEmb G C t ∧ EndCyc G C R K0 u t ∧ Peel G (C ∪ R) univ := by
  obtain ⟨ψ0, u, R, h1, h2, h3, h4⟩ := he
  obtain ⟨ψ, hψ⟩ := emb_of (hCh _ _ _ _ _) ψ0
  rw [← hψ] at h1 h2 h4
  have isC : IsCyc G (rng ψ) t :=
    Bic.Core.cyc1_isCyc G Bic.BicW.wEmb Bic.BicW.peelCoreI Bic.BicVal.valCyc t ht ψ
  exact ⟨rng ψ, R, u, ⟨ψ, rfl⟩, ⟨isC, h1, h2, hPl _ _ h3⟩, hPl _ _ h4⟩
end Tri.Glue

end

section

open Bic Finset Tri Tri.Glue
open scoped Classical
theorem OMA.solution : OMA.R_tricyclic_graph_maximal_energy_R1_H4_R1.H1 := by
  intro n hn G Ch Pl E S F D B r s t hr hs ht h3
  have hCh : ∀ v m k s t, Ch v m k s t = Chain k s t := fun v m k s t => chain_eq v m k s t
  have hS : S = fun x m => Bic.S x m := funext fun x => funext fun m => congrArg Prod.fst (S_pair x m)
  have hF : ∀ x, F x = Tri.F n x := fun x => by simp only [F, hS, Tri.F]
  have main : ∀ K0 : Finset (Fin n), IsTwo G K0 r s → TwoEmb G K0 r s → E K0 t → B := by
    intro K0 hK hKe he
    obtain ⟨C, R, u, hCe, hE, hP⟩ := attach G Ch hCh Pl (fun _ _ h => peel_of h) K0 t ht he
    obtain ⟨-, hc⟩ := card_end hE
    obtain ⟨-, -, hrs, -, -⟩ := id hK
    obtain ⟨m, hm⟩ : ∃ m, Pair 3 m r s t := by
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨t, Or.inl ⟨a, b, rfl⟩⟩
      · exact ⟨s, Or.inr (Or.inl ⟨a, rfl, b⟩)⟩
      · exact ⟨r, Or.inr (Or.inr ⟨rfl, a, b⟩)⟩
    have hm' : 3 ≤ m ∧ m + 6 ≤ n + 2 := by
      unfold Tri.Pair at hm
      omega
    have L := Tri.TriMid.lTTE (Fin n) G C R K0 univ u r s t m hm hE hK hP hCe hKe
    simp only [card_univ, Fintype.card_fin] at L
    exact toB G F hF (Tri.Num1.ntt n m hn hm'.1 hm'.2) L
  constructor
  · intro φ he
    obtain ⟨φ', h⟩ := emb_of (hCh _ _ _ _ _) φ
    rw [← h] at he
    exact main _ ((core_two G r s hr hs).1 φ') (Or.inl ⟨φ', rfl⟩) he
  · intro d hd φ he
    obtain ⟨φ', h⟩ := emb_of (hCh _ _ _ _ _) φ
    rw [← h] at he
    exact main _ ((core_two G r s hr hs).2 d hd φ') (Or.inr ⟨d, hd, φ', rfl⟩) he

end
