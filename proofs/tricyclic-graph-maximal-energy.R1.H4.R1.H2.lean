import OMAReductions.R_tricyclic_graph_maximal_energy_R1_H4_R1
import Mathlib

/-!
Step H2 of the reduction R1.H4.R1 of `tricyclic-graph-maximal-energy`.

Two of the three cycle lengths are 6. For (6,6,6) the comparison is exact, with equality only at P_n^{6,6,6};
otherwise part of the loss at the junction is kept in the comparator.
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
abbrev k13 (a b c d p q : ℕ) :=
  Chain (B := Fin 4) (ι := Fin 6) ![a - 1, b - 1, c - 1, d - 1, p - 1, q - 1] ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3]
def F (n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + 3 * (S x 6 + 2) * S x (n - 4) + 3 * (S x 6 + 2) ^ 2 * S x (n - 10) + (S x 6 + 2) ^ 3 * S x (n - 16)
    - S x 7 ^ 2 * (S x (n - 12) + (S x 6 + 2) * S x (n - 18))
def cA (A B : ℕ → ℝ → ℝ) (t n : ℕ) (x : ℝ) : ℝ := A n x + zp x t * A (n - t) x + g2 t * B (n - t) x
def cB (A B : ℕ → ℝ → ℝ) (t n : ℕ) (x : ℝ) : ℝ := B n x + zp x t * B (n - t) x + g2 t * A (n - t) x
def triA (r s t : ℕ) : ℕ → ℝ → ℝ := cA (twA r s) (twB r s) t
def triB (r s t : ℕ) : ℕ → ℝ → ℝ := cB (twA r s) (twB r s) t
def hhA (t n : ℕ) (x : ℝ) : ℝ := triA 6 6 t n x - S x 7 ^ 2 * S x (n - 12)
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
def L666 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (C R K0 : Finset (Fin n)) (u : Fin n), 20 ≤ n → EndCyc G C R K0 u 6 →
  IsTwo G K0 6 6 → Peel G (C ∪ R) univ → CycEmb G C 6 → TwoEmb G K0 6 6 →
  (∀ x : ℝ, 0 < x → Complex.normSq (W G univ x) < F n x ^ 2) ∨ Nonempty (G ≃g P n)
def LHH : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (C R K0 T : Finset V) (u : V) (r s t m : ℕ), Pair 6 m r s t →
  m ≠ 6 → EndCyc G C R K0 u t → IsTwo G K0 r s → Peel G (C ∪ R) T → ∀ x : ℝ, 0 < x →
    |(W G T x).re| ≤ hhA m T.card x ∧ |(W G T x).im| ≤ triB 6 6 m T.card x
def NHH : Prop := ∀ n m, Rg n → 3 ≤ m → m ≠ 6 → m + 12 ≤ n + 2 → Beat n (hhA m n) (triB 6 6 m n)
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
theorem fib_pos {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} {m : ℕ} (h : ∀ j, m ≤ j → x * f (j + 1) + f j ≤ f (j + 2))
    (h0 : 0 < f m) (h1 : 0 < f (m + 1)) : ∀ n, m ≤ n → 0 < f n := by
  have key : ∀ j, 0 < f (m + j) ∧ 0 < f (m + j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, lt_of_lt_of_le ?_ (h (m + j) (by omega))⟩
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
theorem s6 (x : ℝ) : S x 6 = x ^ 4 + 3 * x ^ 2 + 1 := by rw [S_rec x 4, s5, s4]; ring
theorem s7 (x : ℝ) : S x 7 = x ^ 5 + 4 * x ^ 3 + 3 * x := by rw [S_rec x 5, s6, s5]; ring
theorem s8 (x : ℝ) : S x 8 = x ^ 6 + 5 * x ^ 4 + 6 * x ^ 2 + 1 := by rw [S_rec x 6, s7, s6]; ring
theorem s9 (x : ℝ) : S x 9 = x ^ 7 + 6 * x ^ 5 + 10 * x ^ 3 + 4 * x := by rw [S_rec x 7, s8, s7]; ring
theorem s10 (x : ℝ) : S x 10 = x ^ 8 + 7 * x ^ 6 + 15 * x ^ 4 + 10 * x ^ 2 + 1 := by rw [S_rec x 8, s9, s8]; ring
theorem s11 (x : ℝ) : S x 11 = x ^ 9 + 8 * x ^ 7 + 21 * x ^ 5 + 20 * x ^ 3 + 5 * x := by rw [S_rec x 9, s10, s9]; ring
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
end
end Bic.BicLeaf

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
theorem cut (C R : Finset V) (u : V) (t : ℕ) (hC : IsCyc G C t) (hCR : C ∩ R = {u})
    (he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) (x : ℝ) (hx : 0 < x) :
    W G (C ∪ R) x = (zc x t + (S x t : ℂ)) * W G (R.erase u) x + (S x (t + 1) : ℂ) * W G R x := by
  have hu : u ∈ C := by
    have : u ∈ C ∩ R := by rw [hCR]; exact mem_singleton_self u
    exact (mem_inter.1 this).1
  rw [glue G C R u x hCR he, cyc_path G C t hC u hu x hx, hC.2.2.1 x hx, S_rec]
  push_cast
  ring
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
theorem rc4 {x : ℝ} (hx : 0 < x) (F : ℕ → ℕ → ℕ → ℕ → ℝ) (h1 : ∀ b c d, Rc x (fun a => F a b c d))
    (h2 : ∀ a c d, Rc x (fun b => F a b c d)) (h3 : ∀ a b d, Rc x (fun c => F a b c d))
    (h4 : ∀ a b c, Rc x (fun d => F a b c d))
    (base : ∀ a b c d, a < 2 → b < 2 → c < 2 → d < 2 → 0 ≤ F a b c d) : ∀ a b c d, 0 ≤ F a b c d := by
  have s : ∀ a, a < 2 → ∀ b c d, 0 ≤ F a b c d := fun a ha =>
    rc3 hx (fun b c d => F a b c d) (fun c d => h2 a c d) (fun b d => h3 a b d) (fun b c => h4 a b c)
      (fun b c d hb hc hd => base a b c d ha hb hc hd)
  exact fun a b c d => rc_nn hx (h1 b c d) (s 0 (by omega) b c d) (s 1 (by omega) b c d) a
def z6 (x : ℝ) : ℝ := S x 6 + 2
theorem one66m {x : ℝ} (hx : 0 < x) (k a b : ℕ) : S x 7 ^ 2 * S x (1 + k + a + b) ≤
    z6 x * (S x (6 + a) + z6 x * S x a) * (S x (3 + k + b) + S x (3 + k) * S x b) := by
  refine sub_nonneg.1 (rc3 hx (fun k a b => z6 x * (S x (6 + a) + z6 x * S x a) *
      (S x (3 + k + b) + S x (3 + k) * S x b) - S x 7 ^ 2 * S x (1 + k + a + b)) ?_ ?_ ?_ ?_ k a b)
  · intro a b
    exact (((rS (3 + b) (by omega)).add ((rS 3 (by omega)).mc _)).cm _).sub ((rS (1 + a + b) (by omega)).cm _)
  · intro k b
    exact ((((rS 6 (by omega)).add ((rS 0 (by omega)).cm _)).cm _).mc _).sub ((rS (1 + k + b) (by omega)).cm _)
  · intro k a
    exact (((rS (3 + k) (by omega)).add ((rS 0 (by omega)).cm _)).cm _).sub ((rS (1 + k + a) (by omega)).cm _)
  · intro k a b hk ha hb
    rw [sub_nonneg]
    interval_cases k <;> interval_cases a <;> interval_cases b <;>
      norm_num [z6, S, S_two, S_three, s4, s5, s6, s7, s8] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
theorem onem6 {x : ℝ} (hx : 0 < x) (k a b : ℕ) : S x 7 ^ 2 * S x (1 + k + a + b) ≤
    S x (3 + k) * (S x (6 + a) + z6 x * S x a) * (S x (6 + b) + z6 x * S x b) := by
  refine sub_nonneg.1 (rc3 hx (fun k a b => S x (3 + k) * (S x (6 + a) + z6 x * S x a) *
      (S x (6 + b) + z6 x * S x b) - S x 7 ^ 2 * S x (1 + k + a + b)) ?_ ?_ ?_ ?_ k a b)
  · intro a b
    exact (((rS 3 (by omega)).mc _).mc _).sub ((rS (1 + a + b) (by omega)).cm _)
  · intro k b
    exact ((((rS 6 (by omega)).add ((rS 0 (by omega)).cm _)).cm _).mc _).sub ((rS (1 + k + b) (by omega)).cm _)
  · intro k a
    exact (((rS 6 (by omega)).add ((rS 0 (by omega)).cm _)).cm _).sub ((rS (1 + k + a) (by omega)).cm _)
  · intro k a b hk ha hb
    rw [sub_nonneg]
    interval_cases k <;> interval_cases a <;> interval_cases b <;>
      norm_num [z6, S, S_two, S_three, s4, s5, s6, s7, s8] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
theorem one6m {x : ℝ} (hx : 0 < x) (k a b : ℕ) : S x 7 ^ 2 * S x (1 + k + a + b) ≤
    z6 x * (S x (3 + k + a) + S x (3 + k) * S x a) * (S x (6 + b) + z6 x * S x b) := by
  refine sub_nonneg.1 (rc3 hx (fun k a b => z6 x * (S x (3 + k + a) + S x (3 + k) * S x a) *
      (S x (6 + b) + z6 x * S x b) - S x 7 ^ 2 * S x (1 + k + a + b)) ?_ ?_ ?_ ?_ k a b)
  · intro a b
    exact ((((rS (3 + a) (by omega)).add ((rS 3 (by omega)).mc _)).cm _).mc _).sub ((rS (1 + a + b) (by omega)).cm _)
  · intro k b
    exact ((((rS (3 + k) (by omega)).add ((rS 0 (by omega)).cm _)).cm _).mc _).sub ((rS (1 + k + b) (by omega)).cm _)
  · intro k a
    exact (((rS 6 (by omega)).add ((rS 0 (by omega)).cm _)).cm _).sub ((rS (1 + k + a) (by omega)).cm _)
  · intro k a b hk ha hb
    rw [sub_nonneg]
    interval_cases k <;> interval_cases a <;> interval_cases b <;>
      norm_num [z6, S, S_two, S_three, s4, s5, s6, s7, s8] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
theorem two66m {x : ℝ} (hx : 0 < x) (k a b c : ℕ) : S x 7 ^ 2 * S x (3 + k + a + b + c) ≤
    (S x (7 + a) + z6 x * S x (1 + a)) * (S x (7 + c) + z6 x * S x (1 + c)) *
      (S x (3 + k + b) + S x (3 + k) * S x b) := by
  refine sub_nonneg.1 (rc4 hx (fun k a b c => (S x (7 + a) + z6 x * S x (1 + a)) * (S x (7 + c) + z6 x * S x (1 + c)) *
      (S x (3 + k + b) + S x (3 + k) * S x b) - S x 7 ^ 2 * S x (3 + k + a + b + c)) ?_ ?_ ?_ ?_ ?_ k a b c)
  · intro a b c
    exact (((rS (3 + b) (by omega)).add ((rS 3 (by omega)).mc _)).cm _).sub ((rS (3 + a + b + c) (by omega)).cm _)
  · intro k b c
    exact ((((rS 7 (by omega)).add ((rS 1 (by omega)).cm _)).mc _).mc _).sub ((rS (3 + k + b + c) (by omega)).cm _)
  · intro k a c
    exact (((rS (3 + k) (by omega)).add ((rS 0 (by omega)).cm _)).cm _).sub ((rS (3 + k + a + c) (by omega)).cm _)
  · intro k a b
    exact ((((rS 7 (by omega)).add ((rS 1 (by omega)).cm _)).cm _).mc _).sub ((rS (3 + k + a + b) (by omega)).cm _)
  · intro k a b c hk ha hb hc
    rw [sub_nonneg]
    interval_cases k <;> interval_cases a <;> interval_cases b <;> interval_cases c <;>
      norm_num [z6, S, S_two, S_three, s4, s5, s6, s7, s8] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
theorem two6m6 {x : ℝ} (hx : 0 < x) (k a b c : ℕ) : S x 7 ^ 2 * S x (3 + k + a + b + c) ≤
    (S x (7 + a) + z6 x * S x (1 + a)) * (S x (4 + k + c) + S x (3 + k) * S x (1 + c)) *
      (S x (6 + b) + z6 x * S x b) := by
  refine sub_nonneg.1 (rc4 hx (fun k a b c => (S x (7 + a) + z6 x * S x (1 + a)) *
      (S x (4 + k + c) + S x (3 + k) * S x (1 + c)) * (S x (6 + b) + z6 x * S x b)
      - S x 7 ^ 2 * S x (3 + k + a + b + c)) ?_ ?_ ?_ ?_ ?_ k a b c)
  · intro a b c
    exact ((((rS (4 + c) (by omega)).add ((rS 3 (by omega)).mc _)).cm _).mc _).sub ((rS (3 + a + b + c) (by omega)).cm _)
  · intro k b c
    exact ((((rS 7 (by omega)).add ((rS 1 (by omega)).cm _)).mc _).mc _).sub ((rS (3 + k + b + c) (by omega)).cm _)
  · intro k a c
    exact (((rS 6 (by omega)).add ((rS 0 (by omega)).cm _)).cm _).sub ((rS (3 + k + a + c) (by omega)).cm _)
  · intro k a b
    exact ((((rS (4 + k) (by omega)).add ((rS 1 (by omega)).cm _)).cm _).mc _).sub ((rS (3 + k + a + b) (by omega)).cm _)
  · intro k a b c hk ha hb hc
    rw [sub_nonneg]
    interval_cases k <;> interval_cases a <;> interval_cases b <;> interval_cases c <;>
      norm_num [z6, S, S_two, S_three, s4, s5, s6, s7, s8] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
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
theorem glueA (x : ℝ) {r s u p q : ℕ} (hp : r + s ≤ p + 1) (hp0 : 1 ≤ p) (hq : u ≤ q) (h1 : 1 ≤ q) :
    twA r s p x * gc x u q + twA r s (p - 1) x * Dt x u q
      = twA r s (p + q - 1) x + zp x u * twA r s (p + q - 1 - u) x := by
  unfold twA gc Dt
  have := glue4 x 1 (zp x r) (zp x s) (zp x r * zp x s + g2 r * g2 s) (zp x u) hp hp0 hq h1
  simpa only [one_mul] using this
theorem glueB (x : ℝ) {r s u p q : ℕ} (hp : r + s ≤ p + 1) (hp0 : 1 ≤ p) (hq : u ≤ q) (h1 : 1 ≤ q) :
    twB r s p x * gc x u q + twB r s (p - 1) x * Dt x u q
      = twB r s (p + q - 1) x + zp x u * twB r s (p + q - 1 - u) x := by
  unfold twB gc Dt
  have := glue4 x 0 (g2 r) (g2 s) (g2 r * zp x s + g2 s * zp x r) (zp x u) hp hp0 hq h1
  simpa only [zero_mul, zero_add] using this
theorem g6 : g2 6 = 0 := by simp [g2]
theorem f6 : f2 6 = 2 := by simp [f2]
theorem zp6 (x : ℝ) : zp x 6 = z6 x := by rw [zp, f6]; rfl
theorem zp_ge (x : ℝ) (t : ℕ) : S x t ≤ zp x t := le_add_of_nonneg_right (f2_nn t)
theorem gc_nn {x : ℝ} (hx : 0 < x) (t q : ℕ) : 0 ≤ gc x t q := add_nonneg (S_nn hx _) (mul_nonneg (zp_nn hx t) (S_nn hx _))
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
theorem two_symm {K : Finset V} {r s : ℕ} (h : IsTwo G K r s) : IsTwo G K s r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, by omega, fun x hx => ?_, fun z hz => ?_⟩
  · rw [h4 x hx]
    unfold twoW
    rw [Nat.sub_right_comm (K.card + 2) s r]
    ring
  · rcases h5 z hz with h | h | h | ⟨C, D, hC, hD, hd, hn, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr ⟨D, C, hD, hC, hd.symm, fun a ha b hb hab => hn b hb a ha hab.symm,
        by rwa [union_comm]⟩))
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
theorem caseB {x : ℝ} (hx : 0 < x) {K0 X Z C : Finset V} {v : V} {m : ℕ} (hK : IsTwo G K0 6 m) (hX : Peel G K0 X)
    (hv : v ∈ K0) (hC : IsCyc G C 6) (hZ : Peel G C Z) (hvZ : v ∈ Z) (f : ℂ →ₗ[ℝ] ℝ) (w : ℂ)
    (hw : w = W G X x * W G (Z.erase v) x + W G (X.erase v) x * W G Z x - x * W G (X.erase v) x * W G (Z.erase v) x)
    (γ0 γ1 : ℝ) (c0 : |f (W G X x)| ≤ γ0) (c1 : |f (W G (X.erase v) x)| ≤ γ1) (hm : x * γ1 ≤ γ0) :
    |f w| ≤ γ0 * hc x 6 (Z.card - 1) + γ1 * (hc x 6 Z.card - x * hc x 6 (Z.card - 1)) := by
  obtain ⟨hq, hq', z0, z1, z2, z3, z4, z5⟩ := zside G hx hC hZ hvZ
  have P : Pos G Complex.reLm x Z := by
    refine pos_peel G _ hx (K := C) ?_ (fun y hy U hU => pos_forest G _ (by simp) hx U
      (BicW.peelTrans G (hC.2.2.2 y hy) hU)) Z hZ
    have e1 : (W G C x).re = S x (6 + 2) + z6 x := by
      rw [hC.2.2.1 x hx, Complex.add_re, Complex.ofReal_re, zc_re, show h0 6 = 0 by simp [h0], f6, z6]
      ring
    have s8 := S_nn hx 8
    have zz : 0 ≤ z6 x := add_nonneg (S_nn hx _) (by norm_num)
    refine ⟨by rw [Complex.reLm_coe, e1]; linarith, fun y hy => ?_⟩
    rw [Complex.reLm_coe, e1, TriCut.cyc_path G C 6 hC y hy x hx, Complex.ofReal_re]
    have := BicLeaf.xS hx (show 1 ≤ 6 + 1 by omega)
    linarith
  have rZ : (W G Z x).im = 0 := by
    rw [g6, zero_mul] at z2
    exact abs_nonpos_iff.1 z2
  have rZ' : (W G (Z.erase v) x).im = 0 := by
    rw [g6, zero_mul] at z5
    exact abs_nonpos_iff.1 z5
  have e : w = ((W G (Z.erase v) x).re : ℂ) * W G X x
      + (((W G Z x).re : ℂ) - x * ((W G (Z.erase v) x).re : ℂ)) * W G (X.erase v) x := by
    rw [hw, ← real_of rZ, ← real_of rZ']; ring
  rw [lin2 f x _ _ _ _ _ e]
  exact comb c0 c1 hm z3 (P.2 v hvZ) z1 z4
theorem lHH : LHH := by
  intro V _ G C R K0 T u r s t m hpair hm6 hE hK hP x hx
  have hne : K0.Nonempty := by
    have h1 := hK.1
    have h2 := hK.2.1
    have h3 := hK.2.2.1
    exact card_pos.1 (by omega)
  obtain ⟨v, hv, X, Z, eT, eI, sXZ, hX, hZ⟩ := split G hE hne hP
  have hC := hE.1
  have hvXZ : v ∈ X ∩ Z := by rw [eI]; exact mem_singleton_self v
  have hvZ := (mem_inter.1 hvXZ).2
  have eW : W G T x = W G X x * W G (Z.erase v) x + W G (X.erase v) x * W G Z x
      - x * W G (X.erase v) x * W G (Z.erase v) x := by
    rw [eT]; exact TriCut.glue G X Z v x eI sXZ
  have hn : T.card = X.card + Z.card - 1 := by
    have := card_union_add_card_inter X Z
    rw [eI, card_singleton, ← eT] at this
    omega
  have hp : K0.card ≤ X.card := card_le_card (BicLeaf.peel_sub hX)
  obtain ⟨htq, -, -, z1, z2, z3, z4, z5⟩ := zside G hx hC hZ hvZ
  have habs : ∀ y : ℝ, 0 ≤ y → |y| ≤ y := fun y h => le_of_eq (abs_of_nonneg h)
  set p := X.card with hpd
  set q := Z.card with hqd
  have hm3 : 3 ≤ m := by
    have := hK.1
    have := hK.2.1
    have := hC.1
    unfold Pair at hpair; omega
  have cases : (r = 6 ∧ s = 6 ∧ t = m) ∨ (t = 6 ∧ IsTwo G K0 6 m) := by
    rcases hpair with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · refine Or.inr ⟨h3, ?_⟩
      rwa [h1, h2] at hK
    · refine Or.inr ⟨h3, two_symm G ?_⟩
      rwa [h1, h2] at hK
  rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hK6⟩
  ·
    have h11 : 11 ≤ p := by have := hK.2.2.1; omega
    have hn2 : 11 + t ≤ T.card + 1 := by omega
    set τ := S x 7 ^ 2 * S x (p + q - 13) with hτ
    have hC' : ∀ l k, (l = 6 ∧ k = 6) ∨ (l = 6 ∧ k = 6) → 6 + 6 ≤ p + 1 →
        τ ≤ zp x k * (S x (p + 1 - k) + zp x l * S x (p + 1 - (6 + 6))) * Dt x t q := by
      intro l k hlk _
      have h : l = 6 ∧ k = 6 := by omega
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a, ha⟩ : ∃ a, p = 11 + a := ⟨p - 11, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, q = t + b := ⟨q - t, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k, t = 3 + k := ⟨t - 3, by omega⟩
      have key := one66m hx k a b
      rw [hτ, zp6, show p + q - 13 = 1 + k + a + b by omega, show p + 1 - 6 = 6 + a by omega,
        show p + 1 - (6 + 6) = a by omega]
      refine key.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (add_nonneg (S_nn hx _) (by norm_num))
        (add_nonneg (S_nn hx _) (mul_nonneg (add_nonneg (S_nn hx _) (by norm_num)) (S_nn hx _)))))
      unfold Dt
      rw [show q - t = b by omega, show q = 3 + k + b by omega, show 3 + k = t by omega]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (zp_ge x t) (S_nn hx _)) _
    have hD : ∀ p1 p2, 6 ≤ p1 → 6 ≤ p2 → p1 + p2 + 1 = p → τ ≤ gc x 6 p1 * gc x 6 p2 * Dt x t q := by
      intro p1 p2 h1 h2 h3
      obtain ⟨a, ha⟩ : ∃ a, p1 = 6 + a := ⟨p1 - 6, by omega⟩
      obtain ⟨c, hc'⟩ : ∃ c, p2 = 6 + c := ⟨p2 - 6, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, q = t + b := ⟨q - t, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k, t = 3 + k := ⟨t - 3, by omega⟩
      have key := two66m hx k a b c
      have g : ∀ a, gc x 6 (6 + a) = S x (7 + a) + z6 x * S x (1 + a) := fun a => by
        unfold gc
        rw [zp6, show 6 + a + 1 = 7 + a by omega, show 7 + a - 6 = 1 + a by omega]
      rw [hτ, ha, hc', g, g, show p + q - 13 = 3 + k + a + b + c by omega]
      refine key.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by rw [← g]; exact gc_nn hx _ _)
        (by rw [← g]; exact gc_nn hx _ _)))
      unfold Dt
      rw [show q - t = b by omega, show q = 3 + k + b by omega, show 3 + k = t by omega]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (zp_ge x t) (S_nn hx _)) _
    have eN : p + q - 1 = T.card := hn.symm
    have gA := glueA x (r := 6) (s := 6) (u := t) (p := p) (q := q) (by omega) (by omega) htq (by omega)
    rw [eN] at gA
    have nt : triA 6 6 t T.card x = twA 6 6 T.card x + zp x t * twA 6 6 (T.card - t) x := by
      have e : twB 6 6 (T.card - t) x = 0 := by simp [twB, g6]
      unfold triA cA
      rw [e, mul_zero, add_zero]
    constructor
    · obtain ⟨γ, g, l, h⟩ := caseA G hx hK hX hv hC hZ hvZ Complex.reLm (W G T x) eW (hc x t q) (hc x t (q - 1)) τ
        (by rw [Complex.reLm_coe, abs_of_nonneg (zside G hx hC hZ hvZ).2.2.1]; exact z1)
        (by rw [Complex.reLm_coe, abs_of_nonneg z3]; exact z4)
        (by have := hc_step (x := x) htq (by omega); have := Dt_nn hx t q; linarith) hC' hD
      rw [Complex.reLm_coe] at h
      have st := hc_step (x := x) htq (by omega)
      have e : hc x t q * γ + hc x t (q - 1) * (twA 6 6 p x - x * γ)
          = twA 6 6 p x * hc x t (q - 1) + γ * Dt x t q := by rw [← st]; ring
      have eh : hc x t (q - 1) = gc x t q := by
        unfold hc gc
        rw [show q - 1 + 2 = q + 1 by omega]
      rw [e, eh] at h
      have eτ : S x (T.card - 12) = S x (p + q - 13) := by rw [show T.card - 12 = p + q - 13 by omega]
      unfold hhA
      rw [nt, eτ, ← gA, ← hτ]
      linear_combination h + l
    · obtain ⟨γ, g, l, h⟩ := caseA G hx hK hX hv hC hZ hvZ Complex.imLm (W G T x) eW (g2 t * S x (q + 2 - t))
        (g2 t * S x (q + 1 - t)) τ z2 z5
        (by have := gS_step (x := x) htq; have := mul_nonneg (g2_nn t) (S_nn hx (q - t)); linarith) hC' hD
      rw [Complex.imLm_coe] at h
      have st := gS_step (x := x) htq
      have e : g2 t * S x (q + 2 - t) * γ + g2 t * S x (q + 1 - t) * (twA 6 6 p x - x * γ)
          = g2 t * (S x (q + 1 - t) * twA 6 6 p x + γ * S x (q - t)) := by
        linear_combination γ * st
      rw [e] at h
      have key : S x (q + 1 - t) * twA 6 6 p x + twA 6 6 (p - 1) x * S x (q - t) = twA 6 6 (T.card - t) x := by
        have e : ∀ I : ℕ, I ≤ p + 1 → S x (T.card - t + 2 - I)
            = S x (p + 2 - I) * S x (q + 1 - t) + S x (p + 1 - I) * S x (q - t) := by
          intro I hI
          rw [← sgI x hI htq (by omega), show p + q - 1 + 2 - I - t = T.card - t + 2 - I by omega]
        have em : ∀ I : ℕ, p - 1 + 2 - I = p + 1 - I := fun I => by omega
        have a0 := e 0 (by omega)
        have a6 := e 6 (by omega)
        have a12 := e (6 + 6) (by omega)
        simp only [Nat.sub_zero] at a0
        have em0 : p - 1 + 2 = p + 1 := by omega
        unfold twA
        simp only [em, em0, Nat.sub_sub _ 6 6]
        rw [a0, a6, a12]
        ring
      have tB : triB 6 6 t T.card x = g2 t * twA 6 6 (T.card - t) x := by
        have e : ∀ n, twB 6 6 n x = 0 := fun n => by simp [twB, g6]
        unfold triB cB
        rw [e, e]
        ring
      rw [tB, ← key]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (g2_nn t))
      exact add_le_add_right (mul_le_mul_of_nonneg_right g (S_nn hx _)) _
  ·
    have hm5 : m + 5 ≤ p := by have := hK6.2.2.1; omega
    set τ := S x 7 ^ 2 * S x (p + q - 13) with hτ
    obtain ⟨k, hk⟩ : ∃ k, m = 3 + k := ⟨m - 3, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, q = 6 + b := ⟨q - 6, by omega⟩
    have eD : Dt x 6 q = S x (6 + b) + z6 x * S x b := by
      unfold Dt
      rw [zp6, show q - 6 = b by omega, hb]
    have hC' : ∀ l k', (l = 6 ∧ k' = m) ∨ (l = m ∧ k' = 6) → 6 + m ≤ p + 1 →
        τ ≤ zp x k' * (S x (p + 1 - k') + zp x l * S x (p + 1 - (6 + m))) * Dt x 6 q := by
      intro l k' hlk _
      obtain ⟨a, ha⟩ : ∃ a, p = m + 5 + a := ⟨p - (m + 5), by omega⟩
      have eτ : p + q - 13 = 1 + k + a + b := by omega
      rcases hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hτ, h1, h2, zp6, eτ, eD, show p + 1 - m = 6 + a by omega, show p + 1 - (6 + m) = a by omega]
        refine (onem6 hx k a b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (add_nonneg (S_nn hx _) (mul_nonneg (add_nonneg (S_nn hx _) (by norm_num)) (S_nn hx _))))
          (add_nonneg (S_nn hx _) (mul_nonneg (add_nonneg (S_nn hx _) (by norm_num)) (S_nn hx _))))
        rw [← hk]; exact zp_ge x m
      · rw [hτ, h1, h2, zp6, eτ, eD, show p + 1 - 6 = 3 + k + a by omega, show p + 1 - (6 + m) = a by omega]
        refine (one6m hx k a b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (S_nn hx _)) _)
          (add_nonneg (S_nn hx _) (by norm_num)))
          (add_nonneg (S_nn hx _) (mul_nonneg (add_nonneg (S_nn hx _) (by norm_num)) (S_nn hx _))))
        rw [← hk]; exact zp_ge x m
    have hD : ∀ p1 p2, 6 ≤ p1 → m ≤ p2 → p1 + p2 + 1 = p → τ ≤ gc x 6 p1 * gc x m p2 * Dt x 6 q := by
      intro p1 p2 h1 h2 h3
      obtain ⟨a, ha⟩ : ∃ a, p1 = 6 + a := ⟨p1 - 6, by omega⟩
      obtain ⟨c, hc'⟩ : ∃ c, p2 = m + c := ⟨p2 - m, by omega⟩
      have g : gc x 6 p1 = S x (7 + a) + z6 x * S x (1 + a) := by
        unfold gc
        rw [zp6, show p1 + 1 = 7 + a by omega, show 7 + a - 6 = 1 + a by omega]
      have g' : S x (4 + k + c) + S x (3 + k) * S x (1 + c) ≤ gc x m p2 := by
        unfold gc
        rw [show p2 + 1 - m = 1 + c by omega, show p2 + 1 = 4 + k + c by omega, ← hk]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (zp_ge x m) (S_nn hx _)) _
      rw [hτ, show p + q - 13 = 3 + k + a + b + c by omega, g, eD]
      refine (two6m6 hx k a b c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g' ?_)
        (add_nonneg (S_nn hx _) (mul_nonneg (add_nonneg (S_nn hx _) (by norm_num)) (S_nn hx _))))
      rw [← g]; exact gc_nn hx _ _
    obtain ⟨γ, δ, a, b', c, d, g, g', l⟩ := xdel G hx hK6 hX hv (Dt_nn hx 6 q) hC' hD
    have two := BicLeaf.lTwo BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI V G K0 X 6 m hK6 hX x hx
    have eN : p + q - 1 = T.card := hn.symm
    have gA := glueA x (r := 6) (s := m) (u := 6) (p := p) (q := q) (by omega) (by omega) (by omega) (by omega)
    have gB := glueB x (r := 6) (s := m) (u := 6) (p := p) (q := q) (by omega) (by omega) (by omega) (by omega)
    rw [eN] at gA gB
    have st := hc_step (x := x) (t := 6) (q := q) (by omega) (by omega)
    have eh : hc x 6 (q - 1) = gc x 6 q := by
      unfold hc gc
      rw [show q - 1 + 2 = q + 1 by omega]
    have h12 : 12 + m ≤ T.card + 2 := by omega
    have sw : ∀ n, 12 + m ≤ n + 2 → triA 6 6 m n x = twA 6 m n x + zp x 6 * twA 6 m (n - 6) x ∧
        triB 6 6 m n x = twB 6 m n x + zp x 6 * twB 6 m (n - 6) x := by
      intro n h
      have e1 : ∀ k, n - 6 + 2 - k = n + 2 - (k + 6) := fun k => by omega
      have e2 : ∀ k, n - m + 2 - k = n + 2 - (k + m) := fun k => by omega
      have e10 : n - 6 + 2 = n + 2 - 6 := by omega
      have e20 : n - m + 2 = n + 2 - m := by omega
      unfold triA triB cA cB twA twB
      simp only [e10, e20, e1, e2, Nat.sub_sub, g6]
      simp only [show m + 6 = 6 + m by omega, show m + 6 + 6 = 6 + 6 + m by omega,
        show 6 + m + 6 = 6 + 6 + m by omega]
      constructor <;> ring
    have eτ : S x (T.card - 12) = S x (p + q - 13) := by rw [show T.card - 12 = p + q - 13 by omega]
    constructor
    · have h := caseB G hx hK6 hX hv hC hZ hvZ Complex.reLm (W G T x) eW (twA 6 m p x) γ two.1 a c
      rw [Complex.reLm_coe, st, eh] at h
      unfold hhA
      rw [(sw _ h12).1, eτ, ← gA, ← hτ]
      linear_combination h + l
    · have h := caseB G hx hK6 hX hv hC hZ hvZ Complex.imLm (W G T x) eW (twB 6 m p x) δ two.2 b' d
      rw [Complex.imLm_coe, st, eh] at h
      rw [(sw _ h12).2, ← gB]
      exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right g' (Dt_nn hx 6 q)) _)
end
end Tri.TriLoss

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

namespace Tri.TriHex
open Bic Finset
def Z (x : ℝ) : ℝ := S x 6 + 2
def B (x : ℝ) (e : ℕ) : ℝ := S x (e + 6) + Z x * S x e
def T (x : ℝ) (n : ℕ) : ℝ := twA 6 6 n x
def Qk (x : ℝ) (k : ℕ) : ℝ := if k = 11 then Z x * B x 0 else if k = 12 then Z x * B x 1 else B x 1 * B x (k - 12)
def Fu (x : ℝ) (n : ℕ) : ℝ := T x n + Z x * T x (n - 6)
variable {x : ℝ}
theorem s0 (x : ℝ) : S x 0 = 1 := by simp [S]
theorem s1 (x : ℝ) : S x 1 = 0 := by simp [S]
theorem Sg (x : ℝ) (p q : ℕ) : S x (p + q) = S x (p + 1) * S x (q + 1) + S x p * S x q := by
  rcases p with _ | a
  · simp [s0, s1]
  rcases q with _ | b
  · simp [s0, s1]
  rw [show a + 1 + (b + 1) = a + b + 2 by ring, S_add]
theorem SS (hx : 0 < x) (i j : ℕ) : S x i * S x j ≤ S x (i + j) := by
  rw [Sg x i j]
  have := mul_nonneg (S_nn hx (i + 1)) (S_nn hx (j + 1))
  linarith
theorem Sp (hx : 0 < x) {j : ℕ} (h : j ≠ 1) : 0 < S x j := by
  rcases j with _ | _ | j
  · rw [s0]; exact one_pos
  · exact absurd rfl h
  · exact S_pos hx j
theorem Z_pos (hx : 0 < x) : 0 < Z x := by
  have := S_nn hx 6
  unfold Z
  linarith
theorem B_pos (hx : 0 < x) (e : ℕ) : 0 < B x e :=
  add_pos_of_pos_of_nonneg (Sp hx (by omega)) (mul_nonneg (Z_pos hx).le (S_nn hx e))
theorem B_rec (x : ℝ) (e : ℕ) : B x (e + 2) = x * B x (e + 1) + B x e := by
  unfold B
  rw [show e + 2 + 6 = (e + 6) + 2 by ring, show e + 1 + 6 = (e + 6) + 1 by ring, S_rec x (e + 6), S_rec x e]
  ring
theorem B_S (hx : 0 < x) (a j : ℕ) : B x a * S x j ≤ B x (a + j) := by
  unfold B
  have h1 := SS hx (a + 6) j
  have h2 := mul_le_mul_of_nonneg_left (SS hx a j) (Z_pos hx).le
  rw [show a + 6 + j = a + j + 6 by ring] at h1
  linarith
theorem B_S_lt (hx : 0 < x) (a j : ℕ) (hj : 1 ≤ j) : B x a * S x j < B x (a + j) := by
  unfold B
  have h1 : S x (a + 6) * S x j < S x (a + j + 6) := by
    rw [show a + j + 6 = (a + 6) + j by ring, Sg x (a + 6) j]
    have := mul_pos (Sp hx (j := a + 6 + 1) (by omega)) (Sp hx (j := j + 1) (by omega))
    linarith
  have h2 := mul_le_mul_of_nonneg_left (SS hx a j) (Z_pos hx).le
  linarith
theorem B_form (x : ℝ) : ∀ f, B x f = S x (f + 1) * B x 1 + S x f * B x 0
  | 0 => by simp [s0, s1]
  | 1 => by rw [show (1 : ℕ) + 1 = 2 from rfl, S_two, s1]; ring
  | (f + 2) => by
    rw [B_rec, B_form x (f + 1), B_form x f, show f + 2 + 1 = (f + 1) + 2 by ring, S_rec x (f + 1), S_rec x f]
    ring
theorem B_split (x : ℝ) (e j : ℕ) (he : 1 ≤ e) : B x (e + j) = S x (j + 2) * B x e + S x (j + 1) * B x (e - 1) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [S_two, s1]
    | 1 =>
      obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
      rw [show a + 1 + 1 = a + 2 by ring, B_rec, S_three, S_two, Nat.add_sub_cancel]
      ring
    | (j + 2) =>
      rw [show e + (j + 2) = (e + j) + 2 by ring, B_rec, show e + j + 1 = e + (j + 1) by ring, ih (j + 1) (by omega),
        ih j (by omega), S_rec x (j + 2), show j + 2 + 1 = (j + 1) + 2 by ring,
        S_rec x (j + 1)]
      ring
def kap (x : ℝ) : ℝ := B x 0 * B x 2 - B x 1 ^ 2
theorem B0 (x : ℝ) : B x 0 = 2 * x ^ 4 + 6 * x ^ 2 + 4 := by
  unfold B Z
  rw [zero_add, s0, BicLeaf.s6]
  ring
theorem B1 (x : ℝ) : B x 1 = x ^ 5 + 4 * x ^ 3 + 3 * x := by
  unfold B Z
  rw [show 1 + 6 = 7 from rfl, s1, BicLeaf.s7]
  ring
theorem B1S (x : ℝ) : B x 1 = S x 7 := by
  unfold B
  rw [s1, mul_zero, add_zero]
theorem B2 (x : ℝ) : B x 2 = x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4 := by
  unfold B Z
  rw [show 2 + 6 = 8 from rfl, S_two, BicLeaf.s8, BicLeaf.s6]
  ring
theorem kap_pos (hx : 0 < x) : 0 < kap x := by
  have e : kap x = x ^ 10 + 10 * x ^ 8 + 36 * x ^ 6 + 62 * x ^ 4 + 51 * x ^ 2 + 16 := by
    unfold kap
    rw [B0, B1, B2]
    ring
  rw [e]
  positivity
theorem E_id (x : ℝ) (k : ℕ) : B x 0 * B x (k + 1) - B x 1 * B x k = S x (k + 1) * kap x := by
  have h2 : B x 2 = x * B x 1 + B x 0 := B_rec x 0
  rw [B_form x (k + 1), B_form x k, show k + 1 + 1 = k + 2 by ring, S_rec x k, kap, h2]
  ring
theorem D_id (x : ℝ) (e f : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) :
    B x e * B x f - B x 1 * B x (e + f - 1) = S x e * S x f * kap x := by
  obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, f = j + 1 := ⟨f - 1, by omega⟩
  rw [show a + 1 + (j + 1) - 1 = (a + 1) + j by omega, B_split x (a + 1) j (by omega), B_form x (j + 1),
    Nat.add_sub_cancel, show j + 1 + 1 = j + 2 by ring]
  linear_combination (S x (j + 1)) * E_id x a
theorem D_le (hx : 0 < x) (e f : ℕ) (he : 1 ≤ e) (hf : 1 ≤ f) : B x 1 * B x (e + f - 1) ≤ B x e * B x f := by
  have := D_id x e f he hf
  have := mul_nonneg (mul_nonneg (S_nn hx e) (S_nn hx f)) (kap_pos hx).le
  linarith
theorem E_le (hx : 0 < x) (k : ℕ) : B x 1 * B x k ≤ B x 0 * B x (k + 1) := by
  have := E_id x k
  have := mul_nonneg (S_nn hx (k + 1)) (kap_pos hx).le
  linarith
theorem E_lt (hx : 0 < x) (k : ℕ) (hk : 1 ≤ k) : B x 1 * B x k < B x 0 * B x (k + 1) := by
  have := E_id x k
  have := mul_pos (Sp hx (j := k + 1) (by omega)) (kap_pos hx)
  linarith
theorem G_lt (hx : 0 < x) (N : ℕ) (hN : 1 ≤ N) : B x 1 * B x N < Z x * B x (N + 1) := by
  have hZ : Z x = x ^ 4 + 3 * x ^ 2 + 3 := by unfold Z; rw [BicLeaf.s6]; ring
  have B3 : B x 3 = x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, B_rec, show 1 + 1 = 2 from rfl, B2, B1]
    ring
  have key := fib_pos hx (f := fun n => Z x * B x (n + 1) - B x 1 * B x n) (m := 1)
    (fun j _ => by
      show x * (Z x * B x (j + 1 + 1) - B x 1 * B x (j + 1)) + (Z x * B x (j + 1) - B x 1 * B x j)
        ≤ Z x * B x (j + 2 + 1) - B x 1 * B x (j + 2)
      rw [show j + 2 + 1 = (j + 1) + 2 by ring, B_rec x (j + 1), B_rec x j]
      exact le_of_eq (by ring))
    (by
      show 0 < Z x * B x (1 + 1) - B x 1 * B x 1
      rw [show 1 + 1 = 2 from rfl, B2, B1, hZ]
      have e : (x ^ 4 + 3 * x ^ 2 + 3) * (x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4)
          - (x ^ 5 + 4 * x ^ 3 + 3 * x) * (x ^ 5 + 4 * x ^ 3 + 3 * x)
          = x ^ 8 + 8 * x ^ 6 + 25 * x ^ 4 + 30 * x ^ 2 + 12 := by ring
      rw [e]; positivity)
    (by
      show 0 < Z x * B x (1 + 1 + 1) - B x 1 * B x (1 + 1)
      rw [show 1 + 1 + 1 = 3 from rfl, show 1 + 1 = 2 from rfl, B3, B2, B1, hZ]
      have e : (x ^ 4 + 3 * x ^ 2 + 3) * (x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x)
          - (x ^ 5 + 4 * x ^ 3 + 3 * x) * (x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4)
          = x ^ 7 + 9 * x ^ 5 + 17 * x ^ 3 + 9 * x + (x ^ 9 - x ^ 9) := by ring
      rw [e, sub_self, add_zero]
      positivity) N hN
  have : 0 < Z x * B x (N + 1) - B x 1 * B x N := key
  linarith
theorem T_eq (x : ℝ) (n : ℕ) : T x n = S x (n + 2) + 2 * Z x * S x (n - 4) + Z x ^ 2 * S x (n - 10) := by
  have hz : zp x 6 = Z x := by simp [zp, f2, Z]
  have hg : g2 6 = 0 := by simp [g2]
  unfold T twA
  rw [hz, hg, show n + 2 - 6 = n - 4 by omega, show n - 4 - 6 = n - 10 by omega]
  ring
theorem T_rec (hx : 0 < x) (n : ℕ) (hn : 10 ≤ n) : T x (n + 2) = x * T x (n + 1) + T x n :=
  (BicLeaf.good_twA hx (r := 6) (s := 6) (c := 11) (by omega) (by omega) (by omega)).1 n (by omega)
theorem shift (x : ℝ) (f : ℕ → ℝ) (m : ℕ) (h : ∀ n, m ≤ n → f (n + 2) = x * f (n + 1) + f n) (n : ℕ) (hn : m ≤ n) :
    ∀ b, f (n + b + 1) = S x (b + 2) * f (n + 1) + S x (b + 1) * f n := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    match b with
    | 0 => simp [S_two, s1]
    | 1 => rw [show n + 1 + 1 = n + 2 by ring, h n hn, S_three, S_two]; ring
    | (b + 2) =>
      rw [show n + (b + 2) + 1 = (n + b + 1) + 2 by ring, h _ (by omega), show n + b + 1 + 1 = n + (b + 1) + 1 by ring,
        ih (b + 1) (by omega), ih b (by omega), S_rec x (b + 2), show b + 2 + 1 = (b + 1) + 2 by ring, S_rec x (b + 1)]
      ring
theorem T_pair (x : ℝ) (a c : ℕ) : B x (a + 1) * B x (c + 1) + B x a * B x c = T x (a + c + 10) := by
  have key : ∀ p q : ℕ, S x (p + 1) * S x (q + 1) + S x p * S x q = S x (p + q) := fun p q => (Sg x p q).symm
  have k1 := key (a + 6) (c + 6)
  have k2 := key (a + 6) c
  have k3 := key a (c + 6)
  have k4 := key a c
  rw [T_eq, show a + c + 10 + 2 = a + 6 + (c + 6) by omega, show a + c + 10 - 4 = a + c + 6 by omega,
    show a + c + 10 - 10 = a + c by omega]
  rw [show a + 6 + c = a + c + 6 by ring] at k2
  rw [show a + (c + 6) = a + c + 6 by ring] at k3
  unfold B
  rw [show a + 1 + 6 = a + 6 + 1 by ring, show c + 1 + 6 = c + 6 + 1 by ring]
  linear_combination k1 + (Z x) * k2 + (Z x) * k3 + (Z x) ^ 2 * k4
theorem T_low (x : ℝ) (n : ℕ) (hn : 10 ≤ n) : T x n = S x (n + 2) + Z x * S x (n - 4) + Z x * B x (n - 10) := by
  rw [T_eq]
  unfold B
  rw [show n - 10 + 6 = n - 4 by omega]
  ring
theorem T_gt (hx : 0 < x) (n : ℕ) (hn : 10 ≤ n) : Z x * B x (n - 10) < T x n := by
  rw [T_low x n hn]
  have := S_pos hx n
  have := mul_nonneg (Z_pos hx).le (S_nn hx (n - 4))
  linarith
theorem Q_pos (hx : 0 < x) (k : ℕ) : 0 < Qk x k := by
  unfold Qk
  split_ifs
  · exact mul_pos (Z_pos hx) (B_pos hx _)
  · exact mul_pos (Z_pos hx) (B_pos hx _)
  · exact mul_pos (B_pos hx _) (B_pos hx _)
theorem Q_big {k : ℕ} (hk : 13 ≤ k) : Qk x k = B x 1 * B x (k - 12) := by
  unfold Qk
  rw [if_neg (by omega), if_neg (by omega)]
theorem Q_one (hx : 0 < x) (k j : ℕ) (hk : 11 ≤ k) : Qk x k * S x j ≤ Z x * B x (k + j - 11) := by
  have hZ := (Z_pos hx).le
  by_cases h1 : k = 11
  · subst h1
    rw [Qk, if_pos rfl, show 11 + j - 11 = 0 + j by omega, mul_assoc]
    exact mul_le_mul_of_nonneg_left (B_S hx 0 j) hZ
  by_cases h2 : k = 12
  · subst h2
    rw [Qk, if_neg (by omega), if_pos rfl, show 12 + j - 11 = 1 + j by omega, mul_assoc]
    exact mul_le_mul_of_nonneg_left (B_S hx 1 j) hZ
  rw [Q_big (by omega), mul_assoc, show k + j - 11 = (k - 12 + j) + 1 by omega]
  exact (mul_le_mul_of_nonneg_left (B_S hx _ j) (B_pos hx 1).le).trans (G_lt hx _ (by omega)).le
theorem Q_one_lt (hx : 0 < x) (k j : ℕ) (hk : 13 ≤ k) : Qk x k * S x j < Z x * B x (k + j - 11) := by
  rw [Q_big hk, mul_assoc, show k + j - 11 = (k - 12 + j) + 1 by omega]
  exact (mul_le_mul_of_nonneg_left (B_S hx _ j) (B_pos hx 1).le).trans_lt (G_lt hx _ (by omega))
theorem Q_two (hx : 0 < x) (k j : ℕ) (hk : 13 ≤ k) : Qk x k * S x j ≤ B x 1 * B x (k - 12 + j) := by
  rw [Q_big hk, mul_assoc]
  exact mul_le_mul_of_nonneg_left (B_S hx _ j) (B_pos hx 1).le
theorem Q_two_lt (hx : 0 < x) (k j : ℕ) (hk : 13 ≤ k) (hj : 1 ≤ j) : Qk x k * S x j < B x 1 * B x (k - 12 + j) := by
  rw [Q_big hk, mul_assoc]
  exact mul_lt_mul_of_pos_left (B_S_lt hx _ j hj) (B_pos hx 1)
theorem Q_T (hx : 0 < x) (k j n : ℕ) (hk : 11 ≤ k) (hn : n + 1 = k + j) : Qk x k * S x j < T x n := by
  refine (Q_one hx k j hk).trans_lt ?_
  rw [show k + j - 11 = n - 10 by omega]
  exact T_gt hx n (by omega)
theorem step_arith (hx : 0 < x) (k m : ℕ) (hk : 11 ≤ k) (hm : k + 6 ≤ m) :
    x * (Fu x (m - 1) - Qk x k * B x (m - 1 - k - 5)) + (T x (m - 2) - Qk x k * S x (m - 1 - k))
      < Fu x m - Qk x k * B x (m - k - 5) := by
  obtain ⟨s, rfl⟩ : ∃ s, m = k + 6 + s := ⟨m - (k + 6), by omega⟩
  have e1 : k + 6 + s - 1 - k - 5 = s := by omega
  have e2 : k + 6 + s - k - 5 = s + 1 := by omega
  have e3 : k + 6 + s - 1 - k = s + 5 := by omega
  have hZ := Z_pos hx
  have hQ := Q_pos hx k
  have hT : T x (k + 6 + s) = x * T x (k + 6 + s - 1) + T x (k + 6 + s - 2) := by
    have := T_rec hx (k + 4 + s) (by omega)
    rwa [show k + 4 + s + 2 = k + 6 + s by omega, show k + 4 + s + 1 = k + 6 + s - 1 by omega,
      show k + 4 + s = k + 6 + s - 2 by omega] at this
  have main : Qk x k * (B x (s + 1) - x * B x s - S x (s + 5))
      < Z x * (T x (k + 6 + s - 6) - x * T x (k + 6 + s - 1 - 6)) := by
    rcases s with _ | s
    · have hB : B x (0 + 1) - x * B x 0 - S x (0 + 5) = -(x * Z x) := by
        unfold B
        rw [show 0 + 1 + 6 = 5 + 2 from rfl, show 0 + 1 = 1 from rfl, show 0 + 6 = 6 from rfl,
          show 0 + 5 = 5 from rfl, S_rec x 5, s1, s0]
        ring
      rw [hB]
      have neg : Qk x k * -(x * Z x) < 0 := by
        have := mul_pos hQ (mul_pos hx hZ)
        linarith
      by_cases h11 : k = 11
      · subst h11
        have E : T x 11 - x * T x 10 = S x 11 + 2 * Z x * S x 5 - x * Z x ^ 2 := by
          rw [T_eq, T_eq]
          norm_num only
          rw [show S x 13 = x * S x 12 + S x 11 from S_rec x 11, show S x 7 = x * S x 6 + S x 5 from S_rec x 5,
            s1, s0]
          ring
        rw [show 11 + 6 + 0 - 6 = 11 from rfl, show 11 + 6 + 0 - 1 - 6 = 10 from rfl, E, Qk, if_pos rfl]
        have a : Z x ≤ B x 0 := by
          unfold B
          rw [zero_add, s0]
          have := S_nn hx 6
          linarith
        have b := mul_le_mul_of_nonneg_left a (mul_nonneg hx.le (sq_nonneg (Z x)))
        have c := mul_pos hZ (Sp hx (j := 11) (by omega))
        have d := mul_nonneg (mul_nonneg hZ.le hZ.le) (S_nn hx 5)
        nlinarith
      · refine neg.trans (mul_pos hZ ?_)
        have := T_rec hx (k + 6 + 0 - 8) (by omega)
        rw [show k + 6 + 0 - 8 + 2 = k + 6 + 0 - 6 by omega,
          show k + 6 + 0 - 8 + 1 = k + 6 + 0 - 1 - 6 by omega] at this
        rw [this, add_sub_cancel_left]
        exact (mul_pos hZ (B_pos hx _)).trans (T_gt hx _ (by omega))
    · have hB : B x (s + 1 + 1) - x * B x (s + 1) - S x (s + 1 + 5) = Z x * S x s := by
        rw [show s + 1 + 1 = s + 2 by ring, B_rec]
        unfold B
        rw [show s + 1 + 5 = s + 6 by ring]
        ring
      have := T_rec hx (k + 6 + (s + 1) - 8) (by omega)
      rw [show k + 6 + (s + 1) - 8 + 2 = k + 6 + (s + 1) - 6 by omega,
        show k + 6 + (s + 1) - 8 + 1 = k + 6 + (s + 1) - 1 - 6 by omega] at this
      rw [hB, this, add_sub_cancel_left]
      have q := mul_lt_mul_of_pos_left (Q_T hx k s (k + 6 + (s + 1) - 8) hk (by omega)) hZ
      linarith
  rw [e1, e2, e3]
  unfold Fu
  rw [hT]
  linarith
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
def Bd (G : SimpleGraph V) (x : ℝ) (U : Finset V) (c : ℝ) : Prop :=
  (W G U x).im = 0 ∧ 0 ≤ (W G U x).re ∧ (W G U x).re ≤ c
theorem leaf_ri (U : Finset V) (w z : V) (x : ℝ) (hw : w ∉ U) (hz : z ∈ U) (h : G.Adj w z)
    (hu : ∀ a ∈ U, G.Adj w a → a = z) :
    (W G (insert w U) x).re = x * (W G U x).re + (W G (U.erase z) x).re ∧
    (W G (insert w U) x).im = x * (W G U x).im + (W G (U.erase z) x).im := by
  rw [BicW.leaf G U w z x hw hz h hu]
  simp
theorem isol_ri (U : Finset V) (w : V) (x : ℝ) (hw : w ∉ U) (h : ∀ a ∈ U, ¬ G.Adj w a) :
    (W G (insert w U) x).re = x * (W G U x).re ∧ (W G (insert w U) x).im = x * (W G U x).im := by
  rw [BicW.isol G U w x hw h]
  simp
theorem disj_ri (C D : Finset V) (x : ℝ) (hd : Disjoint C D) (h : ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b)
    (hC : (W G C x).im = 0) (hD : (W G D x).im = 0) :
    (W G (C ∪ D) x).re = (W G C x).re * (W G D x).re ∧ (W G (C ∪ D) x).im = 0 := by
  rw [BicW.disj G C D x hd h]
  simp [hC, hD]
theorem two_low [DecidableRel G.Adj] (U : Finset V) (h : Peel G ∅ U) (h2 : 2 ≤ U.card) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ (U.filter (G.Adj a)).card ≤ 1 ∧ (U.filter (G.Adj b)).card ≤ 1 := by
  induction h with
  | base => simp at h2
  | @add U w _ hw huniq ih =>
    have hdw : ((insert w U).filter (G.Adj w)).card ≤ 1 := by
      rw [filter_insert, if_neg G.irrefl]
      exact card_le_one.2 (fun a ha b hb => huniq a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
        (mem_filter.1 ha).2 (mem_filter.1 hb).2)
    rw [card_insert_of_notMem hw] at h2
    by_cases h1 : U.card ≤ 1
    · obtain ⟨y, hy⟩ := card_eq_one.1 (show U.card = 1 by omega)
      have hyU : y ∈ U := by rw [hy]; exact mem_singleton_self y
      refine ⟨w, mem_insert_self _ _, y, mem_insert_of_mem hyU, fun e => hw (e ▸ hyU), hdw, ?_⟩
      refine card_le_one.2 (fun a ha b hb => ?_)
      have key : ∀ c ∈ (insert w U).filter (G.Adj y), c = w := by
        intro c hc
        obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
        rcases mem_insert.1 hc1 with h | h
        · exact h
        · rw [hy, mem_singleton] at h
          exact absurd (h ▸ hc2) G.irrefl
      rw [key a ha, key b hb]
    · obtain ⟨a, ha, b, hb, hab, da, db⟩ := ih (by omega)
      have pick : ∃ c ∈ U, ¬ G.Adj c w ∧ (U.filter (G.Adj c)).card ≤ 1 := by
        by_cases h : G.Adj a w
        · exact ⟨b, hb, fun h' => hab (huniq a ha b hb h.symm h'.symm), db⟩
        · exact ⟨a, ha, h, da⟩
      obtain ⟨c, hc, hcw, dc⟩ := pick
      refine ⟨w, mem_insert_self _ _, c, mem_insert_of_mem hc, fun e => hw (e ▸ hc), hdw, ?_⟩
      rw [filter_insert, if_neg hcw]
      exact dc
theorem peel_single (u : V) (F : Finset V) (h : Peel G ∅ F) (hu : u ∈ F) : Peel G {u} F := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h1 : F.card ≤ 1
    · have : F = {u} := by
        obtain ⟨y, hy⟩ := card_eq_one.1 (show F.card = 1 by have := card_pos.2 ⟨u, hu⟩; omega)
        rw [hy, mem_singleton] at hu
        rw [hy, hu]
      rw [this]; exact Peel.base
    obtain ⟨a, ha, b, hb, hab, da, db⟩ := two_low F h (by omega)
    obtain ⟨v, hv, hvu, dv⟩ : ∃ v ∈ F, v ≠ u ∧ (F.filter (G.Adj v)).card ≤ 1 := by
      by_cases h : a = u
      · exact ⟨b, hb, fun e => hab (h.trans e.symm), db⟩
      · exact ⟨a, ha, h, da⟩
    have h' := BicW.peelSub G h (F.erase v) (erase_subset _ _)
    rw [empty_inter] at h'
    have := Peel.add (G := G) v (ih _ (erase_ssubset hv) h' (mem_erase.2 ⟨Ne.symm hvu, hu⟩)) (notMem_erase v F)
      (fun c hc d hd hvc hvd => card_le_one.1 dv c (mem_filter.2 ⟨mem_of_mem_erase hc, hvc⟩) d
        (mem_filter.2 ⟨mem_of_mem_erase hd, hvd⟩))
    rwa [insert_erase hv] at this
theorem peel_glue (R F : Finset V) (u : V) (h : Peel G {u} F) (huR : u ∈ R)
    (hFR : ∀ a ∈ F, a ∈ R → a = u) (he : ∀ a ∈ F, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) : Peel G R (R ∪ F) := by
  induction h with
  | base =>
    rw [union_eq_left.2 (singleton_subset_iff.2 huR)]
    exact Peel.base
  | @add U w hU hw huniq ih =>
    have huU : u ∈ U := singleton_subset_iff.1 (BicW.peel_le G hU)
    have hwu : w ≠ u := fun e => hw (e ▸ huU)
    have h1 := ih (fun a ha => hFR a (mem_insert_of_mem ha)) (fun a ha => he a (mem_insert_of_mem ha))
    have hwR : w ∉ R := fun k => hwu (hFR w (mem_insert_self _ _) k)
    rw [union_insert]
    refine Peel.add w h1 (by simp [hw, hwR]) ?_
    have mem : ∀ c ∈ R ∪ U, G.Adj w c → c ∈ U := by
      intro c hc hcw
      rcases mem_union.1 hc with hc | hc
      · rcases he w (mem_insert_self _ _) c hc hcw with h | h
        · exact absurd h hwu
        · exact h ▸ huU
      · exact hc
    exact fun a ha b hb h1 h2 => huniq a (mem a ha h1) b (mem b hb h2) h1 h2
theorem peel_split {D E U : Finset V} (h : Peel G (D ∪ E) U) (hd : Disjoint D E) (hn : ∀ a ∈ D, ∀ b ∈ E, ¬ G.Adj a b) :
    ∃ X Y, U = X ∪ Y ∧ Disjoint X Y ∧ (∀ a ∈ X, ∀ b ∈ Y, ¬ G.Adj a b) ∧ Peel G D X ∧ Peel G E Y := by
  induction h with
  | base => exact ⟨D, E, rfl, hd, hn, Peel.base, Peel.base⟩
  | @add U w _ hw huniq ih =>
    obtain ⟨X, Y, rfl, hXY, hne, hX, hY⟩ := ih
    have hwX : w ∉ X := fun k => hw (mem_union_left _ k)
    have hwY : w ∉ Y := fun k => hw (mem_union_right _ k)
    by_cases h : ∃ z ∈ Y, G.Adj w z
    · obtain ⟨z, hz, hwz⟩ := h
      refine ⟨X, insert w Y, (union_insert _ _ _).symm, disjoint_insert_right.2 ⟨hwX, hXY⟩, ?_, hX, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.1 hb with rfl | hb
        · have : a = z := huniq a (mem_union_left _ ha) z (mem_union_right _ hz) hab.symm hwz
          exact disjoint_left.1 hXY ha (this ▸ hz)
        · exact hne a ha b hb hab
      · exact Peel.add w hY hwY (fun a ha b hb => huniq a (mem_union_right _ ha) b (mem_union_right _ hb))
    · refine ⟨insert w X, Y, (insert_union _ _ _).symm, disjoint_insert_left.2 ⟨hwY, hXY⟩, ?_, ?_, hY⟩
      · intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha
        · exact h ⟨b, hb, hab⟩
        · exact hne a ha b hb hab
      · exact Peel.add w hX hwX (fun a ha b hb => huniq a (mem_union_left _ ha) b (mem_union_left _ hb))
inductive Br (G : SimpleGraph V) (C : Finset V) (u : V) : Finset V → Prop
  | base : Br G C u C
  | add {Q : Finset V} (v z : V) : Br G C u Q → v ∉ Q → z ∈ Q → z ≠ u → G.Adj v z → (∀ a ∈ Q, G.Adj v a → a = z) →
      Br G C u (insert v Q)
theorem br_sub {C Q : Finset V} {u : V} (h : Br G C u Q) : C ⊆ Q := by
  induction h with
  | base => exact Subset.rfl
  | add v z _ _ _ _ _ _ ih => exact ih.trans (subset_insert _ _)
theorem decomp {C R U : Finset V} {u : V} (h : Peel G (C ∪ R) U) (hCR : C ∩ R = {u})
    (he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) :
    ∃ R' Q, U = R' ∪ Q ∧ Peel G R R' ∧ Br G C u Q ∧ Q ∩ R' = {u} ∧
      (∀ a ∈ Q, ∀ b ∈ R', G.Adj a b → a = u ∨ b = u) := by
  induction h with
  | base => exact ⟨R, C, union_comm _ _, Peel.base, Br.base, hCR, he⟩
  | @add U w _ hw huniq ih =>
    obtain ⟨R', Q, rfl, hR, hQ, hi, hn⟩ := ih
    have hwR : w ∉ R' := fun k => hw (mem_union_left _ k)
    have hwQ : w ∉ Q := fun k => hw (mem_union_right _ k)
    by_cases h : ∃ z ∈ Q, z ≠ u ∧ G.Adj w z
    · obtain ⟨z, hz, hzu, hwz⟩ := h
      have un : ∀ a ∈ R' ∪ Q, G.Adj w a → a = z := fun a ha haw =>
        huniq a ha z (mem_union_right _ hz) haw hwz
      refine ⟨R', insert w Q, (union_insert _ _ _).symm, hR,
        Br.add w z hQ hwQ hz hzu hwz (fun a ha => un a (mem_union_right _ ha)), ?_, ?_⟩
      · rw [insert_inter_of_notMem hwR, hi]
      · intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha
        · have : b = z := un b (mem_union_left _ hb) hab
          have hz' : z ∈ Q ∩ R' := mem_inter.2 ⟨hz, this ▸ hb⟩
          rw [hi, mem_singleton] at hz'
          exact absurd hz' hzu
        · exact hn a ha b hb hab
    · refine ⟨insert w R', Q, (insert_union _ _ _).symm, ?_, hQ, ?_, ?_⟩
      · exact Peel.add w hR hwR (fun a ha b hb => huniq a (mem_union_left _ ha) b (mem_union_left _ hb))
      · rw [inter_insert_of_notMem hwQ, hi]
      · intro a ha b hb hab
        rcases mem_insert.1 hb with rfl | hb
        · by_cases hau : a = u
          · exact Or.inl hau
          · exact (h ⟨a, ha, hau, hab.symm⟩).elim
        · exact hn a ha b hb hab
theorem br_step {C R Q : Finset V} {u v z : V} (hC : C ∩ R = {u}) (hv : v ∉ Q) (hzu : z ≠ u)
    (hQ : C ⊆ Q) (hz : z ∈ Q) (huniq : ∀ a ∈ Q, G.Adj v a → a = z) (hi : insert v Q ∩ R = {u})
    (hn : ∀ a ∈ insert v Q, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) :
    v ∉ R ∧ (∀ a ∈ R ∪ Q, G.Adj v a → a = z) ∧ Q ∩ R = {u} ∧ (∀ a ∈ Q, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) := by
  have huCR : u ∈ C ∩ R := by rw [hC]; exact mem_singleton_self u
  have huQ : u ∈ Q := hQ (mem_inter.1 huCR).1
  have huR : u ∈ R := (mem_inter.1 huCR).2
  have hvu : v ≠ u := fun e => hv (e ▸ huQ)
  have hvR : v ∉ R := fun k => by
    have : v ∈ insert v Q ∩ R := mem_inter.2 ⟨mem_insert_self _ _, k⟩
    rw [hi, mem_singleton] at this
    exact hvu this
  refine ⟨hvR, fun a ha hva => ?_, ?_, fun a ha => hn a (mem_insert_of_mem ha)⟩
  · rcases mem_union.1 ha with ha | ha
    · rcases hn v (mem_insert_self _ _) a ha hva with h | h
      · exact absurd h hvu
      · exact huniq a (h ▸ huQ) hva
    · exact huniq a ha hva
  · rw [← hi, insert_inter_of_notMem hvR]
theorem br_peel {C R Q : Finset V} {u : V} (hC : C ∩ R = {u}) (h : Br G C u Q) (hi : Q ∩ R = {u})
    (hn : ∀ a ∈ Q, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) : Peel G (C ∪ R) (R ∪ Q) := by
  induction h with
  | base => rw [union_comm]; exact Peel.base
  | @add Q v z hQ hv hz hzu hvz huniq ih =>
    obtain ⟨hvR, un, hi', hn'⟩ := br_step hC hv hzu (br_sub hQ) hz huniq hi hn
    rw [union_insert]
    exact Peel.add v (ih hi' hn') (by simp [hv, hvR]) (fun a ha b hb h1 h2 => (un a ha h1).trans (un b hb h2).symm)
theorem br_path {C R Q : Finset V} {u z : V} (hC : C ∩ R = {u}) (h : Br G C u Q) (hi : Q ∩ R = {u})
    (hn : ∀ a ∈ Q, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) (hz : z ∈ C) (hzu : z ≠ u)
    (hp : Peel G {u} (C.erase z)) : Peel G R (R ∪ Q.erase z) := by
  have huCR : u ∈ C ∩ R := by rw [hC]; exact mem_singleton_self u
  induction h with
  | base =>
    refine peel_glue R (C.erase z) u hp (mem_inter.1 huCR).2 (fun a ha haR => ?_)
      (fun a ha => hn a (mem_of_mem_erase ha))
    have : a ∈ C ∩ R := mem_inter.2 ⟨mem_of_mem_erase ha, haR⟩
    rwa [hC, mem_singleton] at this
  | @add Q v y hQ hv hy hyu hvy huniq ih =>
    obtain ⟨hvR, un, hi', hn'⟩ := br_step hC hv hyu (br_sub hQ) hy huniq hi hn
    have hvz : v ≠ z := fun e => hv (e ▸ br_sub hQ hz)
    rw [erase_insert_of_ne hvz, union_insert]
    have sub : R ∪ Q.erase z ⊆ R ∪ Q := union_subset_union Subset.rfl (erase_subset _ _)
    exact Peel.add v (ih hi' hn') (by simp [hv, hvR])
      (fun a ha b hb h1 h2 => (un a (sub ha) h1).trans (un b (sub hb) h2).symm)
def Ed (G : SimpleGraph V) (U : Finset V) : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ U}
theorem mem_Ed (U : Finset V) (a b : V) : s(a, b) ∈ Ed G U ↔ G.Adj a b ∧ a ∈ U ∧ b ∈ U := by
  simp [Ed, Sym2.mem_iff]
theorem Ed_peel [Finite V] {K U : Finset V} (h : Peel G K U) : (Ed G U).ncard + K.card ≤ (Ed G K).ncard + U.card := by
  induction h with
  | base => exact le_rfl
  | @add U w _ hw huniq ih =>
    have key : (Ed G (insert w U)).ncard ≤ (Ed G U).ncard + 1 := by
      let E1 : Set (Sym2 V) := {e | ∃ z, z ∈ U ∧ G.Adj w z ∧ e = s(w, z)}
      have h1 : E1.ncard ≤ 1 := by
        rw [Set.ncard_le_one (Set.toFinite _)]
        rintro a ⟨z, hz, hwz, rfl⟩ b ⟨y, hy, hwy, rfl⟩
        rw [huniq z hz y hy hwz hwy]
      have h2 : Ed G (insert w U) ⊆ Ed G U ∪ E1 := by
        intro e
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_Ed]
          rintro ⟨hab, ha, hb⟩
          rcases mem_insert.1 ha with h1 | ha'
          · rcases mem_insert.1 hb with h2 | hb'
            · rw [h1, h2] at hab
              exact absurd hab G.irrefl
            · exact Or.inr ⟨b, hb', h1 ▸ hab, by rw [h1]⟩
          · rcases mem_insert.1 hb with h2 | hb'
            · exact Or.inr ⟨a, ha', h2 ▸ hab.symm, by rw [h2]; exact Sym2.eq_swap⟩
            · exact Or.inl ((mem_Ed _ _ _).2 ⟨hab, ha', hb'⟩)
      exact (Set.ncard_le_ncard h2 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left h1 _))
    rw [card_insert_of_notMem hw]
    omega
theorem loop_adj {B ι : Type} (k : ι → ℕ) (s t : ι → B) (c : ι) (hk : k c = 5) (hc : t c = s c) :
    ∃ g : Fin 6 → B ⊕ Σ i, Fin (k i), g 0 = .inl (s c) ∧ Function.Injective g ∧
      (∀ i j, (Chain k s t).Adj (g i) (g j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ i, g i = .inl (s c) ∨ ∃ a : Fin (k c), g i = .inr ⟨c, a⟩) ∧
      (∀ a : Fin (k c), ∃ i, g i = .inr ⟨c, a⟩) := by
  let g : Fin 6 → B ⊕ Σ i, Fin (k i) := Fin.cases (.inl (s c)) (fun j => .inr ⟨c, Fin.cast hk.symm j⟩)
  have g0 : g 0 = .inl (s c) := rfl
  have gs : ∀ j : Fin 5, g j.succ = .inr ⟨c, Fin.cast hk.symm j⟩ := fun j => rfl
  have inr_inj : ∀ a b : Fin 5, (.inr ⟨c, Fin.cast hk.symm a⟩ : B ⊕ Σ i, Fin (k i)) = .inr ⟨c, Fin.cast hk.symm b⟩ → a = b := by
    intro a b h
    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
    exact Fin.ext this
  have mixed : ∀ j : Fin 5, (Chain k s t).Adj (.inl (s c)) (.inr ⟨c, Fin.cast hk.symm j⟩) ↔ j.val = 0 ∨ j.val = 4 := by
    intro j
    have := j.isLt
    simp only [Chain, SimpleGraph.fromRel_adj, chainRel, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      or_false, hc, Fin.val_cast, hk]
    omega
  have both : ∀ a b : Fin 5, (Chain k s t).Adj (.inr ⟨c, Fin.cast hk.symm a⟩) (.inr ⟨c, Fin.cast hk.symm b⟩) ↔
      b.val = a.val + 1 ∨ a.val = b.val + 1 := by
    intro a b
    simp only [Chain, SimpleGraph.fromRel_adj, chainRel, true_and, Fin.val_cast]
    refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
    have := congrArg Fin.val (inr_inj a b (Sum.inr.inj e ▸ rfl))
    omega
  have v1 : ∀ i : Fin 6, (i + 1).val = (i.val + 1) % 6 := fun i => by rw [Fin.val_add]; rfl
  refine ⟨g, g0, ?_, ?_, ?_, ?_⟩
  · intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [g0, gs] at h
        exact absurd h (by simp)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [g0, gs] at h
        exact absurd h (by simp)
      | succ j =>
        rw [gs, gs] at h
        rw [inr_inj i j h]
  · intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        have z : ¬ ((0 : Fin 6) = 0 + 1) := by decide
        exact ⟨fun h => absurd h (SimpleGraph.irrefl _), fun h => absurd (h.elim id id) z⟩
      | succ j =>
        have := j.isLt
        rw [g0, gs, mixed, Fin.ext_iff, Fin.ext_iff, v1, v1, Fin.val_succ, Fin.val_zero]
        omega
    | succ i =>
      have := i.isLt
      induction j using Fin.cases with
      | zero =>
        rw [g0, gs, SimpleGraph.adj_comm, mixed, Fin.ext_iff, Fin.ext_iff, v1, v1, Fin.val_succ, Fin.val_zero]
        omega
      | succ j =>
        have := j.isLt
        rw [gs, gs, both, Fin.ext_iff, Fin.ext_iff, v1, v1, Fin.val_succ, Fin.val_succ]
        omega
  · intro i
    induction i using Fin.cases with
    | zero => exact Or.inl g0
    | succ j => exact Or.inr ⟨_, gs j⟩
  · intro a
    refine ⟨(Fin.cast hk a).succ, ?_⟩
    rw [gs]
    rfl
structure Hx (G : SimpleGraph V) (g : Fin 6 → V) : Prop where
  inj : Function.Injective g
  adj : ∀ i j, G.Adj (g i) (g j) ↔ j = i + 1 ∨ i = j + 1
theorem cyc_equiv : ∃ e : Fin 6 ≃ (Fin 1 ⊕ Σ i : Fin 1, Fin ((fun _ : Fin 1 => 6 - 1) i)),
    ∀ i j, (cyc1 6).Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1 := by
  obtain ⟨g, g0, inj, adj, -, sur⟩ := loop_adj (B := Fin 1) (ι := Fin 1) (fun _ => 6 - 1) (fun _ => 0) (fun _ => 0) 0 rfl rfl
  have surj : Function.Surjective g := by
    rintro (b | ⟨i, a⟩)
    · exact ⟨0, by rw [g0, Subsingleton.elim b 0]⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact sur a
  exact ⟨Equiv.ofBijective g ⟨inj, surj⟩, adj⟩
theorem hx_emb (g : Fin 6 → V) (hg : Hx G g) : ∃ φ : cyc1 6 ↪g G, rng φ = univ.image g := by
  obtain ⟨e, he⟩ := cyc_equiv
  let φ : cyc1 6 ↪g G :=
    { toFun := fun v => g (e.symm v)
      inj' := fun a b h => e.symm.injective (hg.inj h)
      map_rel_iff' := by
        intro a b
        show G.Adj (g (e.symm a)) (g (e.symm b)) ↔ (cyc1 6).Adj a b
        rw [hg.adj, ← he, e.apply_symm_apply, e.apply_symm_apply] }
  refine ⟨φ, ?_⟩
  ext a
  simp only [rng, mem_map, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨e.symm v, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e i, by show g (e.symm (e i)) = g i; rw [e.symm_apply_apply]⟩
theorem hx_isCyc (g : Fin 6 → V) (hg : Hx G g) : IsCyc G (univ.image g) 6 := by
  obtain ⟨φ, hφ⟩ := hx_emb g hg
  rw [← hφ]
  exact Bic.Core.cyc1_isCyc G BicW.wEmb BicW.peelCoreI BicVal.valCyc 6 (by omega) φ
theorem cycEmb_hx (C : Finset V) (h : CycEmb G C 6) : ∃ g : Fin 6 → V, Hx G g ∧ univ.image g = C := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨e, he⟩ := cyc_equiv
  refine ⟨fun i => ψ (e i), ⟨fun i j h => e.injective (ψ.injective h), fun i j => ?_⟩, ?_⟩
  · rw [ψ.map_adj_iff]
    exact he i j
  · rw [← hψ]
    ext a
    simp only [rng, mem_map, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨e.symm v, by rw [e.apply_symm_apply]; rfl⟩
theorem hx_rot (g : Fin 6 → V) (hg : Hx G g) (c : Fin 6) : Hx G (fun i => g (i + c)) := by
  refine ⟨fun i j h => add_right_cancel (hg.inj h), fun i j => ?_⟩
  rw [hg.adj, add_right_comm i c 1, add_right_comm j c 1, add_left_inj, add_left_inj]
theorem hx_image_rot (g : Fin 6 → V) (c : Fin 6) : univ.image (fun i => g (i + c)) = univ.image g := by
  ext a
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i - c, by rw [sub_add_cancel]⟩
theorem hx_card (g : Fin 6 → V) (hg : Hx G g) : (univ.image g).card = 6 := by
  rw [card_image_of_injective _ hg.inj]; rfl
theorem hx_edges [Finite V] (g : Fin 6 → V) (hg : Hx G g) : (Ed G (univ.image g)).ncard ≤ 6 := by
  have h : Ed G (univ.image g) ⊆ (univ.image (fun i : Fin 6 => s(g i, g (i + 1))) : Set (Sym2 V)) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_Ed]
      rintro ⟨hab, ha, hb⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      rw [coe_image]
      rcases (hg.adj i j).1 hab with h | h
      · exact ⟨i, mem_univ _, by rw [h]⟩
      · exact ⟨j, mem_univ _, by rw [h]; exact Sym2.eq_swap⟩
  refine (Set.ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (by simp)
structure Db (G : SimpleGraph V) (d : ℕ) where
  g0 : Fin 6 → V
  g1 : Fin 6 → V
  br : ℕ → V
  hd : 2 ≤ d
  h0 : Hx G g0
  h1 : Hx G g1
  e0 : br 0 = g0 0
  e1 : br d = g1 0
  ab : ∀ m, m < d → G.Adj (br m) (br (m + 1))
  nb : ∀ m, 0 < m → m < d → ∀ a ∈ univ.image g0 ∪ univ.image g1 ∪ (Ioo 0 d).image br,
    G.Adj (br m) a → a = br (m - 1) ∨ a = br (m + 1)
  inj : ∀ i j, i ≤ d → j ≤ d → br i = br j → i = j
  out : ∀ m, 0 < m → m < d → br m ∉ univ.image g0 ∧ br m ∉ univ.image g1
  dis : Disjoint (univ.image g0) (univ.image g1)
  ne : ∀ a ∈ univ.image g0, ∀ b ∈ univ.image g1, ¬ G.Adj a b
variable {d : ℕ}
def Db.K (D : Db G d) : Finset V := univ.image D.g0 ∪ univ.image D.g1 ∪ (Ioo 0 d).image D.br
def Db.H (D : Db G d) (m : ℕ) : Finset V := univ.image D.g0 ∪ (Ioc 0 m).image D.br
def Db.rev (D : Db G d) : Db G d where
  g0 := D.g1
  g1 := D.g0
  br m := D.br (d - m)
  hd := D.hd
  h0 := D.h1
  h1 := D.h0
  e0 := by rw [Nat.sub_zero]; exact D.e1
  e1 := by rw [Nat.sub_self]; exact D.e0
  ab m hm := by
    have := (D.ab (d - (m + 1)) (by omega)).symm
    rwa [show d - (m + 1) + 1 = d - m by omega] at this
  nb m h1 h2 a ha hadj := by
    have ha' : a ∈ univ.image D.g0 ∪ univ.image D.g1 ∪ (Ioo 0 d).image D.br := by
      rcases mem_union.1 ha with ha | ha
      · rw [union_comm] at ha
        exact mem_union_left _ ha
      · obtain ⟨j, hj, q⟩ := mem_image.1 ha
        rw [mem_Ioo] at hj
        exact mem_union_right _ (mem_image.2 ⟨d - j, mem_Ioo.2 (by omega), q⟩)
    rcases D.nb (d - m) (by omega) (by omega) a ha' hadj with h | h
    · exact Or.inr (by rw [h, show d - m - 1 = d - (m + 1) by omega])
    · exact Or.inl (by rw [h, show d - m + 1 = d - (m - 1) by omega])
  inj i j hi hj h := by
    have := D.inj (d - i) (d - j) (by omega) (by omega) h
    omega
  out m h1 h2 := (D.out (d - m) (by omega) (by omega)).symm
  dis := D.dis.symm
  ne a ha b hb h := D.ne b hb a ha h.symm
theorem Db.mem_br (D : Db G d) {a : V} {m : ℕ} : a ∈ (Ioc 0 m).image D.br ↔ ∃ j, (0 < j ∧ j ≤ m) ∧ D.br j = a := by
  simp [mem_image, mem_Ioc]
theorem Db.mem_int (D : Db G d) {a : V} : a ∈ (Ioo 0 d).image D.br ↔ ∃ j, (0 < j ∧ j < d) ∧ D.br j = a := by
  simp [mem_image, mem_Ioo]
theorem Db.g0_mem (D : Db G d) (i : Fin 6) : D.g0 i ∈ univ.image D.g0 := mem_image_of_mem _ (mem_univ _)
theorem Db.br0 (D : Db G d) : D.br 0 ∈ univ.image D.g0 := by rw [D.e0]; exact D.g0_mem 0
theorem Db.brd (D : Db G d) : D.br d ∈ univ.image D.g1 := by rw [D.e1]; exact mem_image_of_mem _ (mem_univ _)
theorem Db.rev_K (D : Db G d) : D.rev.K = D.K := by
  have e : (Ioo 0 d).image (fun m => D.br (d - m)) = (Ioo 0 d).image D.br := by
    ext a
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨d - m, by omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨d - m, by omega, by rw [show d - (d - m) = m by omega]⟩
  show univ.image D.g1 ∪ univ.image D.g0 ∪ (Ioo 0 d).image (fun m => D.br (d - m)) = D.K
  rw [e, union_comm (univ.image D.g1)]
  rfl
theorem Db.next (D : Db G d) (m : ℕ) (hm : m + 1 < d) :
    D.br (m + 1) ∉ D.H m ∧ D.br m ∈ D.H m ∧ G.Adj (D.br (m + 1)) (D.br m) ∧
      (∀ a ∈ D.H m, G.Adj (D.br (m + 1)) a → a = D.br m) ∧ D.H (m + 1) = insert (D.br (m + 1)) (D.H m) := by
  have new : ∀ j, m < j → j ≤ d → D.br j ∉ D.H m := by
    intro j h1 h2 h
    rcases mem_union.1 h with h | h
    · by_cases hj : j = d
      · exact disjoint_left.1 D.dis h (hj ▸ D.brd)
      · exact (D.out j (by omega) (by omega)).1 h
    · obtain ⟨i, hi, e⟩ := D.mem_br.1 h
      have := D.inj i j (by omega) h2 e
      omega
  refine ⟨new _ (by omega) (by omega), ?_, (D.ab m (by omega)).symm, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact mem_union_left _ D.br0
    · exact mem_union_right _ (D.mem_br.2 ⟨m, ⟨h, le_rfl⟩, rfl⟩)
  · intro a ha hadj
    have aK : a ∈ univ.image D.g0 ∪ univ.image D.g1 ∪ (Ioo 0 d).image D.br := by
      rcases mem_union.1 ha with h | h
      · exact mem_union_left _ (mem_union_left _ h)
      · obtain ⟨j, hj, q⟩ := D.mem_br.1 h
        exact mem_union_right _ (D.mem_int.2 ⟨j, by omega, q⟩)
    rcases D.nb (m + 1) (by omega) hm a aK hadj with h | h
    · rwa [Nat.add_sub_cancel] at h
    · exact absurd (h ▸ ha) (new (m + 1 + 1) (by omega) (by omega))
  · have e : (Ioc 0 (m + 1)).image D.br = insert (D.br (m + 1)) ((Ioc 0 m).image D.br) := by
      rw [← image_insert, show insert (m + 1) (Ioc 0 m) = Ioc 0 (m + 1) by ext a; simp; omega]
    unfold Db.H
    rw [e, union_insert]
theorem Db.H0 (D : Db G d) : D.H 0 = univ.image D.g0 := by
  unfold Db.H
  simp
theorem Db.H_erase (D : Db G d) (m : ℕ) (hm : m + 1 < d) : (D.H (m + 1)).erase (D.br (m + 1)) = D.H m := by
  obtain ⟨h1, -, -, -, h5⟩ := D.next m hm
  rw [h5, erase_insert h1]
theorem Db.H_peel (D : Db G d) : ∀ m, m < d → Peel G (univ.image D.g0) (D.H m) := by
  intro m
  induction m with
  | zero => intro _; rw [D.H0]; exact Peel.base
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2, h3, h4, h5⟩ := D.next m hm
    rw [h5]
    exact Peel.add _ (ih (by omega)) h1 (fun a ha b hb u v => (h4 a ha u).trans (h4 b hb v).symm)
theorem zc6 (x : ℝ) : zc x 6 = (Z x : ℂ) := by
  have : om 6 = 1 := by rw [BicLeaf.om_cases]; norm_num
  rw [zc, this, Z]
  push_cast
  ring
theorem hx_W (g : Fin 6 → V) (hg : Hx G g) (hx : 0 < x) : W G (univ.image g) x = (B x 2 : ℂ) := by
  rw [(hx_isCyc g hg).2.2.1 x hx, zc6]
  unfold B
  rw [S_two, mul_one]
  push_cast
  rfl
theorem Db.H_W (D : Db G d) (hx : 0 < x) : ∀ m, m < d →
    W G (D.H m) x = (B x (m + 2) : ℂ) ∧ W G ((D.H m).erase (D.br m)) x = (B x (m + 1) : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [D.H0]
    refine ⟨hx_W _ D.h0 hx, ?_⟩
    rw [TriCut.cyc_path G _ 6 (hx_isCyc _ D.h0) (D.br 0) D.br0 x hx, B1S]
  | succ m ih =>
    intro hm
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := D.next m hm
    refine ⟨?_, ?_⟩
    · rw [h5, BicW.leaf G _ _ (D.br m) x h1 h2 h3 h4, a, b, show m + 1 + 2 = (m + 1) + 2 from rfl, B_rec x (m + 1)]
      push_cast
      rfl
    · rw [D.H_erase m hm, a]
theorem Db.K_split (D : Db G d) : D.K = univ.image D.g0 ∪ insert (D.br 0) (D.rev.H (d - 1)) := by
  rw [union_insert, insert_eq_of_mem (mem_union_left _ D.br0)]
  have e : (Ioc 0 (d - 1)).image (fun m => D.br (d - m)) = (Ioo 0 d).image D.br := by
    ext a
    simp only [mem_image, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨d - m, by omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨d - m, by omega, by rw [show d - (d - m) = m by omega]⟩
  show D.K = univ.image D.g0 ∪ (univ.image D.g1 ∪ (Ioc 0 (d - 1)).image (fun m => D.br (d - m)))
  rw [e, ← union_assoc]
  rfl
theorem Db.R_facts (D : Db G d) :
    D.br 0 ∉ D.rev.H (d - 1) ∧ D.br 1 ∈ D.rev.H (d - 1) ∧
    (∀ a ∈ D.rev.H (d - 1), G.Adj (D.br 0) a → a = D.br 1) ∧
    univ.image D.g0 ∩ insert (D.br 0) (D.rev.H (d - 1)) = {D.br 0} ∧
    (∀ a ∈ univ.image D.g0, ∀ b ∈ insert (D.br 0) (D.rev.H (d - 1)), G.Adj a b → a = D.br 0 ∨ b = D.br 0) := by
  have hd := D.hd
  have mem : ∀ a ∈ D.rev.H (d - 1), a ∈ univ.image D.g1 ∨ ∃ j, (0 < j ∧ j < d) ∧ D.br j = a := by
    intro a ha
    rcases mem_union.1 ha with h | h
    · exact Or.inl h
    · obtain ⟨j, hj, e⟩ := D.rev.mem_br.1 h
      exact Or.inr ⟨d - j, by omega, e⟩
  have n0 : D.br 0 ∉ D.rev.H (d - 1) := by
    intro h
    rcases mem _ h with h | ⟨j, hj, e⟩
    · exact disjoint_left.1 D.dis D.br0 h
    · have := D.inj j 0 (by omega) (by omega) e
      omega
  have m1 : D.br 1 ∈ D.rev.H (d - 1) :=
    mem_union_right _ (D.rev.mem_br.2 ⟨d - 1, by omega, by show D.br (d - (d - 1)) = D.br 1; rw [show d - (d - 1) = 1 by omega]⟩)
  have g0int : ∀ a ∈ univ.image D.g0, ∀ j, 0 < j → j < d → D.br j = a → False := by
    intro a ha j h1 h2 e
    exact (D.out j h1 h2).1 (e ▸ ha)
  refine ⟨n0, m1, ?_, ?_, ?_⟩
  · intro a ha h
    rcases mem a ha with ha | ⟨j, hj, rfl⟩
    · exact absurd h (D.ne _ D.br0 a ha)
    rcases D.nb j hj.1 hj.2 (D.br 0) (mem_union_left _ (mem_union_left _ D.br0)) h.symm with e | e
    · have := D.inj 0 (j - 1) (by omega) (by omega) e
      rw [show j = 1 by omega]
    · have := D.inj 0 (j + 1) (by omega) (by omega) e
      omega
  · ext a
    rw [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha, h | h⟩
      · exact h
      rcases mem a h with h | ⟨j, hj, e⟩
      · exact (disjoint_left.1 D.dis ha h).elim
      · exact (g0int a ha j hj.1 hj.2 e).elim
    · rintro rfl
      exact ⟨D.br0, Or.inl rfl⟩
  · intro a ha b hb h
    rcases mem_insert.1 hb with hb | hb
    · exact Or.inr hb
    rcases mem b hb with hb | ⟨j, hj, rfl⟩
    · exact absurd h (D.ne a ha b hb)
    rcases D.nb j hj.1 hj.2 a (mem_union_left _ (mem_union_left _ ha)) h.symm with e | e
    · by_cases hj1 : j = 1
      · left; rw [e, hj1]
      · exact (g0int a ha (j - 1) (by omega) (by omega) e.symm).elim
    · by_cases hjd : j + 1 = d
      · rw [hjd] at e
        exact (disjoint_left.1 D.dis ha (e ▸ D.brd)).elim
      · exact (g0int a ha (j + 1) (by omega) (by omega) e.symm).elim
theorem Db.erase_int (D : Db G d) (hx : 0 < x) (e : ℕ) (h1 : 0 < e) (h2 : e < d) :
    W G (D.K.erase (D.br e)) x = ((B x (e + 1) * B x (d - e + 1) : ℝ) : ℂ) := by
  have hd := D.hd
  have left : ∀ a ∈ D.H (e - 1), a ∈ univ.image D.g0 ∨ ∃ j, (0 < j ∧ j < e) ∧ D.br j = a := by
    intro a ha
    rcases mem_union.1 ha with h | h
    · exact Or.inl h
    · obtain ⟨j, hj, q⟩ := D.mem_br.1 h
      exact Or.inr ⟨j, by omega, q⟩
  have right : ∀ a ∈ D.rev.H (d - e - 1), a ∈ univ.image D.g1 ∨ ∃ j, (e < j ∧ j < d) ∧ D.br j = a := by
    intro a ha
    rcases mem_union.1 ha with h | h
    · exact Or.inl h
    · obtain ⟨j, hj, q⟩ := D.rev.mem_br.1 h
      exact Or.inr ⟨d - j, by omega, q⟩
  have int_ne : ∀ i j, 0 < i → i < d → j ≤ d → D.br i = D.br j → i = j := fun i j _ hi hj q =>
    D.inj i j (by omega) hj q
  have set : D.K.erase (D.br e) = D.H (e - 1) ∪ D.rev.H (d - e - 1) := by
    ext a
    rw [mem_erase]
    constructor
    · rintro ⟨hne, ha⟩
      rcases mem_union.1 ha with ha | ha
      · rcases mem_union.1 ha with ha | ha
        · exact mem_union_left _ (mem_union_left _ ha)
        · exact mem_union_right _ (mem_union_left _ ha)
      · obtain ⟨j, hj, rfl⟩ := D.mem_int.1 ha
        have hje : j ≠ e := fun q => hne (by rw [q])
        by_cases h : j < e
        · exact mem_union_left _ (mem_union_right _ (D.mem_br.2 ⟨j, by omega, rfl⟩))
        · refine mem_union_right _ (mem_union_right _ (D.rev.mem_br.2 ⟨d - j, by omega, ?_⟩))
          show D.br (d - (d - j)) = D.br j
          rw [show d - (d - j) = j by omega]
    · intro ha
      rcases mem_union.1 ha with ha | ha
      · rcases left a ha with h | ⟨j, hj, rfl⟩
        · exact ⟨fun q => (D.out e h1 h2).1 (q ▸ h), mem_union_left _ (mem_union_left _ h)⟩
        · refine ⟨fun q => ?_, mem_union_right _ (D.mem_int.2 ⟨j, by omega, rfl⟩)⟩
          have := int_ne j e (by omega) (by omega) (by omega) q
          omega
      · rcases right a ha with h | ⟨j, hj, rfl⟩
        · exact ⟨fun q => (D.out e h1 h2).2 (q ▸ h), mem_union_left _ (mem_union_right _ h)⟩
        · refine ⟨fun q => ?_, mem_union_right _ (D.mem_int.2 ⟨j, by omega, rfl⟩)⟩
          have := int_ne j e (by omega) (by omega) (by omega) q
          omega
  have nadj : ∀ a ∈ D.H (e - 1), ∀ b ∈ D.rev.H (d - e - 1), a ≠ b ∧ ¬ G.Adj a b := by
    intro a ha b hb
    rcases left a ha with ha | ⟨i, hi, rfl⟩ <;> rcases right b hb with hb | ⟨j, hj, rfl⟩
    · exact ⟨fun q => disjoint_left.1 D.dis ha (q ▸ hb), D.ne a ha b hb⟩
    · refine ⟨fun q => (D.out j (by omega) hj.2).1 (q ▸ ha), fun h => ?_⟩
      rcases D.nb j (by omega) hj.2 a (mem_union_left _ (mem_union_left _ ha)) h.symm with q | q
      · by_cases hj1 : j - 1 = 0
        · omega
        · exact (D.out (j - 1) (by omega) (by omega)).1 (q ▸ ha)
      · by_cases hjd : j + 1 = d
        · rw [hjd] at q
          exact disjoint_left.1 D.dis ha (q ▸ D.brd)
        · exact (D.out (j + 1) (by omega) (by omega)).1 (q ▸ ha)
    · refine ⟨fun q => (D.out i (by omega) (by omega)).2 (q ▸ hb), fun h => ?_⟩
      rcases D.nb i (by omega) (by omega) b (mem_union_left _ (mem_union_right _ hb)) h with q | q
      · by_cases hi1 : i - 1 = 0
        · rw [hi1] at q
          exact disjoint_left.1 D.dis (q ▸ D.br0) hb
        · exact (D.out (i - 1) (by omega) (by omega)).2 (q ▸ hb)
      · exact (D.out (i + 1) (by omega) (by omega)).2 (q ▸ hb)
    · refine ⟨fun q => ?_, fun h => ?_⟩
      · have := int_ne i j (by omega) (by omega) (by omega) q
        omega
      · rcases D.nb i (by omega) (by omega) _ (mem_union_right _ (D.mem_int.2 ⟨j, by omega, rfl⟩)) h with q | q
        · have := int_ne j (i - 1) (by omega) (by omega) (by omega) q
          omega
        · have := int_ne j (i + 1) (by omega) (by omega) (by omega) q
          omega
  rw [set, BicW.disj G _ _ x (disjoint_left.2 fun a ha hb => (nadj a ha a hb).1 rfl) (fun a ha b hb => (nadj a ha b hb).2),
    (D.H_W hx (e - 1) (by omega)).1, (D.rev.H_W hx (d - e - 1) (by omega)).1,
    show e - 1 + 2 = e + 1 by omega, show d - e - 1 + 2 = d - e + 1 by omega]
  push_cast
  rfl
theorem Db.erase_hex (D : Db G d) (z : V) (hz : z ∈ univ.image D.g0) : Peel G (univ.image D.g1) (D.K.erase z) := by
  have hd := D.hd
  obtain ⟨n0, m1, un, hi, he⟩ := D.R_facts
  have hH : Peel G (univ.image D.g1) (D.rev.H (d - 1)) := D.rev.H_peel (d - 1) (by omega)
  have cyc := hx_isCyc _ D.h0
  have zH : z ∉ D.rev.H (d - 1) := by
    intro h
    have : z ∈ univ.image D.g0 ∩ insert (D.br 0) (D.rev.H (d - 1)) := mem_inter.2 ⟨hz, mem_insert_of_mem h⟩
    rw [hi, mem_singleton] at this
    exact n0 (this ▸ h)
  by_cases hz0 : z = D.br 0
  · have set : D.K.erase z = D.rev.H (d - 1) ∪ (univ.image D.g0).erase z := by
      rw [D.K_split, ← hz0, erase_union_distrib, erase_insert zH, union_comm]
    rw [set]
    refine BicW.peelTrans G hH (BicLeaf.peel_append (cyc.2.2.2 z hz) ?_ ?_)
    · refine disjoint_left.2 fun a ha hb => ?_
      have : a ∈ univ.image D.g0 ∩ insert (D.br 0) (D.rev.H (d - 1)) :=
        mem_inter.2 ⟨mem_of_mem_erase hb, mem_insert_of_mem ha⟩
      rw [hi, mem_singleton] at this
      exact n0 (this ▸ ha)
    · intro a ha b hb hab
      rcases he b (mem_of_mem_erase hb) a (mem_insert_of_mem ha) hab.symm with h | h
      · exact ne_of_mem_erase hb (h.trans hz0.symm)
      · exact n0 (h ▸ ha)
  · have hb0 : D.br 0 ∈ (univ.image D.g0).erase z := mem_erase.2 ⟨Ne.symm hz0, D.br0⟩
    have set : D.K.erase z = insert (D.br 0) (D.rev.H (d - 1)) ∪ (univ.image D.g0).erase z := by
      rw [D.K_split, erase_union_distrib, erase_insert_of_ne (Ne.symm hz0), erase_eq_of_notMem zH, union_comm]
    rw [set]
    have h1 : Peel G (univ.image D.g1) (insert (D.br 0) (D.rev.H (d - 1))) :=
      Peel.add _ hH n0 (fun a ha b hb u v => (un a ha u).trans (un b hb v).symm)
    refine BicW.peelTrans G h1 (peel_glue _ _ (D.br 0) (peel_single _ _ (cyc.2.2.2 z hz) hb0) (mem_insert_self _ _)
      (fun a ha haR => ?_) (fun a ha => he a (mem_of_mem_erase ha)))
    have : a ∈ univ.image D.g0 ∩ insert (D.br 0) (D.rev.H (d - 1)) := mem_inter.2 ⟨mem_of_mem_erase ha, haR⟩
    rwa [hi, mem_singleton] at this
theorem Db.K_card (D : Db G d) : D.K.card = d + 11 := by
  have hd := D.hd
  have h1 : ((Ioo 0 d).image D.br).card = d - 1 := by
    rw [card_image_of_injOn, Nat.card_Ioo]
    · omega
    · intro i hi j hj h
      rw [coe_Ioo, Set.mem_Ioo] at hi hj
      exact D.inj i j (by omega) (by omega) h
  have h2 : Disjoint (univ.image D.g0 ∪ univ.image D.g1) ((Ioo 0 d).image D.br) := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨j, hj, rfl⟩ := D.mem_int.1 hb
    rcases mem_union.1 ha with h | h
    · exact (D.out j hj.1 hj.2).1 h
    · exact (D.out j hj.1 hj.2).2 h
  unfold Db.K
  rw [card_union_of_disjoint h2, card_union_of_disjoint D.dis, hx_card _ D.h0, hx_card _ D.h1, h1]
  omega
theorem Db.edges [Finite V] (D : Db G d) : (Ed G D.K).ncard ≤ d + 12 := by
  have hd := D.hd
  let F1 : Finset (Sym2 V) := (range d).image (fun m => s(D.br m, D.br (m + 1)))
  let E1 : Set (Sym2 V) := (F1 : Set (Sym2 V))
  have h1 : E1.ncard ≤ d := by
    show (F1 : Set (Sym2 V)).ncard ≤ d
    rw [Set.ncard_coe_finset]
    exact card_image_le.trans (by rw [card_range])
  have mk : ∀ m, m < d → s(D.br m, D.br (m + 1)) ∈ E1 := fun m hm =>
    mem_coe.2 (mem_image.2 ⟨m, mem_range.2 hm, rfl⟩)
  have intE : ∀ a b, G.Adj a b → a ∈ (Ioo 0 d).image D.br → b ∈ D.K → s(a, b) ∈ E1 := by
    intro a b hab ha hb
    obtain ⟨j, hj, rfl⟩ := D.mem_int.1 ha
    rcases D.nb j hj.1 hj.2 b hb hab with rfl | rfl
    · rw [Sym2.eq_swap]
      have := mk (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
    · exact mk j hj.2
  have h2 : Ed G D.K ⊆ (Ed G (univ.image D.g0) ∪ Ed G (univ.image D.g1)) ∪ E1 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_Ed]
      rintro ⟨hab, ha, hb⟩
      rcases mem_union.1 ha with ha' | ha'
      swap
      · exact Or.inr (intE a b hab ha' hb)
      rcases mem_union.1 hb with hb' | hb'
      swap
      · rw [Sym2.eq_swap]; exact Or.inr (intE b a hab.symm hb' ha)
      left
      rcases mem_union.1 ha' with ha0 | ha1 <;> rcases mem_union.1 hb' with hb0 | hb1
      · exact Or.inl ((mem_Ed _ _ _).2 ⟨hab, ha0, hb0⟩)
      · exact absurd hab (D.ne a ha0 b hb1)
      · exact absurd hab.symm (D.ne b hb0 a ha1)
      · exact Or.inr ((mem_Ed _ _ _).2 ⟨hab, ha1, hb1⟩)
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  have h4 := Set.ncard_union_le (Ed G (univ.image D.g0) ∪ Ed G (univ.image D.g1)) E1
  have h5 := Set.ncard_union_le (Ed G (univ.image D.g0)) (Ed G (univ.image D.g1))
  have h6 := hx_edges _ D.h0
  have h7 := hx_edges _ D.h1
  omega
structure Tl (G : SimpleGraph V) (K X : Finset V) (w : ℕ → V) (p : ℕ) : Prop where
  z : w 0 ∈ K
  out : ∀ j, 0 < j → j ≤ p → w j ∉ K
  inj : ∀ i j, i ≤ p → j ≤ p → w i = w j → i = j
  eq : X = K ∪ (Ioc 0 p).image w
  ab : ∀ j, j < p → G.Adj (w j) (w (j + 1))
  nb : ∀ i, 0 < i → i ≤ p → ∀ a ∈ X, G.Adj (w i) a → a = w (i - 1) ∨ (i < p ∧ a = w (i + 1))
theorem mem_tail {w : ℕ → V} {p : ℕ} {a : V} : a ∈ (Ioc 0 p).image w ↔ ∃ j, (0 < j ∧ j ≤ p) ∧ w j = a := by
  simp [mem_image, mem_Ioc]
theorem Tl.mem {K X : Finset V} {w : ℕ → V} {p : ℕ} (h : Tl G K X w p) (i : ℕ) (hi : i ≤ p) : w i ∈ X := by
  rw [h.eq]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; exact mem_union_left _ h.z
  · exact mem_union_right _ (mem_tail.2 ⟨i, ⟨h0, hi⟩, rfl⟩)
theorem Tl.card {K X : Finset V} {w : ℕ → V} {p : ℕ} (h : Tl G K X w p) : X.card = K.card + p := by
  have d : Disjoint K ((Ioc 0 p).image w) := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨j, hj, rfl⟩ := mem_tail.1 hb
    exact h.out j hj.1 hj.2 ha
  have i : ((Ioc 0 p).image w).card = p := by
    rw [card_image_of_injOn, Nat.card_Ioc, Nat.sub_zero]
    intro a ha b hb e
    rw [coe_Ioc, Set.mem_Ioc] at ha hb
    exact h.inj a b ha.2 hb.2 e
  rw [h.eq, card_union_of_disjoint d, i]
section
variable {K0 : Finset V}
theorem two_k (hK : IsTwo G K0 6 6) : 11 ≤ K0.card := by
  have := hK.2.2.1
  omega
theorem base_bd (hK : IsTwo G K0 6 6) (hx : 0 < x) : (W G K0 x).re = T x K0.card ∧ (W G K0 x).im = 0 := by
  have k := two_k hK
  have e : W G K0 x = (T x K0.card : ℂ) := by
    rw [hK.2.2.2.1 x hx, T_eq]
    unfold twoW
    rw [zc6, show K0.card + 2 - 6 = K0.card - 4 by omega, show K0.card - 4 - 6 = K0.card - 10 by omega]
    push_cast
    ring
  rw [e]
  exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
theorem one_bd {E U : Finset V} (hE : IsCyc G E 6) (h : Peel G E U) (hx : 0 < x) :
    Bd G x U (S x (U.card + 2) + Z x * S x (U.card - 4)) := by
  have c := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI BicW.peelTransI x hx E 6 hE U h
  have h6 : 6 ≤ U.card := hE.2.1 ▸ card_le_card (BicW.peel_le G h)
  have hz : zp x 6 = Z x := by simp [zp, f2, Z]
  have hg : g2 6 = 0 := by simp [g2]
  rw [hz, hg, show U.card + 2 - 6 = U.card - 4 by omega, zero_mul] at c
  exact ⟨abs_nonpos_iff.1 c.2.2, c.1, c.2.1⟩
theorem del_bd (hK : IsTwo G K0 6 6) (hx : 0 < x) {z : V} (hz : z ∈ K0) {U : Finset V} (h : Peel G (K0.erase z) U) :
    Bd G x U (T x U.card - Qk x K0.card * S x (U.card + 1 - K0.card)) ∧
    (13 ≤ K0.card → K0.card ≤ U.card → (W G U x).re < T x U.card - Qk x K0.card * S x (U.card + 1 - K0.card)) := by
  have k11 := two_k hK
  have hm : K0.card ≤ U.card + 1 := by
    have := card_le_card (BicW.peel_le G h)
    rw [card_erase_of_mem hz] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, U.card + 1 = K0.card + j := ⟨U.card + 1 - K0.card, by omega⟩
  rw [show U.card + 1 - K0.card = j by omega]
  have one : Bd G x U (S x (U.card + 2) + Z x * S x (U.card - 4)) →
      Bd G x U (T x U.card - Qk x K0.card * S x j) ∧
      (13 ≤ K0.card → K0.card ≤ U.card → (W G U x).re < T x U.card - Qk x K0.card * S x j) := by
    intro b
    have low := T_low x U.card (by omega)
    have e : K0.card + j - 11 = U.card - 10 := by omega
    refine ⟨⟨b.1, b.2.1, ?_⟩, fun k13 _ => ?_⟩
    · have := Q_one hx K0.card j k11
      rw [e] at this
      linarith [b.2.2]
    · have := Q_one_lt hx K0.card j k13
      rw [e] at this
      linarith [b.2.2]
  have trans : ∀ E, Peel G E (K0.erase z) → Peel G E U := fun E hE => BicW.peelTrans G hE h
  rcases hK.2.2.2.2 z hz with h0 | ⟨C, hC, h0⟩ | ⟨C, hC, h0⟩ | ⟨C, D, hC, hD, hdj, hn, h0⟩
  · have F := BicLeaf.forest BicW.wLeaf BicW.wIsol BicW.peelSubI x hx U (trans _ h0)
    refine one ⟨F.2.2, F.1, F.2.1.trans ?_⟩
    have := mul_nonneg (Z_pos hx).le (S_nn hx (U.card - 4))
    linarith
  · exact one (one_bd hC (trans _ h0) hx)
  · exact one (one_bd hC (trans _ h0) hx)
  · have k13 : 13 ≤ K0.card := by
      have h1 := card_le_card (BicW.peel_le G h0)
      rw [card_union_of_disjoint hdj, hC.2.1, hD.2.1, card_erase_of_mem hz] at h1
      omega
    obtain ⟨X, Y, hU, hXY, hne, hX, hY⟩ := peel_split (trans _ h0) hdj hn
    have cX : 6 ≤ X.card := hC.2.1 ▸ card_le_card (BicW.peel_le G hX)
    have cY : 6 ≤ Y.card := hD.2.1 ▸ card_le_card (BicW.peel_le G hY)
    have bX := one_bd hC hX hx
    have bY := one_bd hD hY hx
    have p := disj_ri X Y x hXY hne bX.1 bY.1
    rw [← hU] at p
    have cU : U.card = X.card + Y.card := by rw [hU, card_union_of_disjoint hXY]
    obtain ⟨a, ha⟩ : ∃ a, X.card = a + 5 := ⟨X.card - 5, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, Y.card = c + 5 := ⟨Y.card - 5, by omega⟩
    have eX : S x (X.card + 2) + Z x * S x (X.card - 4) = B x (a + 1) := by
      unfold B
      rw [ha, show a + 5 + 2 = a + 1 + 6 by ring, show a + 5 - 4 = a + 1 by omega]
    have eY : S x (Y.card + 2) + Z x * S x (Y.card - 4) = B x (c + 1) := by
      unfold B
      rw [hc, show c + 5 + 2 = c + 1 + 6 by ring, show c + 5 - 4 = c + 1 by omega]
    have prod : (W G U x).re ≤ B x (a + 1) * B x (c + 1) := by
      rw [p.1, ← eX, ← eY]
      exact mul_le_mul bX.2.2 bY.2.2 bY.2.1 (by rw [eX]; exact (B_pos hx _).le)
    have pos : 0 ≤ (W G U x).re := by rw [p.1]; exact mul_nonneg bX.2.1 bY.2.1
    have pair := T_pair x a c
    rw [show a + c + 10 = U.card by omega] at pair
    have low := D_le hx a c (by omega) (by omega)
    rw [show a + c - 1 = K0.card - 12 + j by omega] at low
    refine ⟨⟨p.2, pos, ?_⟩, fun _ hk => ?_⟩
    · have := Q_two hx K0.card j k13
      linarith
    · have := Q_two_lt hx K0.card j k13 (by omega)
      linarith
theorem two_bd (hK : IsTwo G K0 6 6) (hx : 0 < x) :
    ∀ X, Peel G K0 X → Bd G x X (T x X.card - Qk x K0.card * S x (X.card + 1 - K0.card)) := by
  have k11 := two_k hK
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro h
    cases h with
    | base =>
      have b := base_bd hK hx
      refine ⟨b.2, ?_, ?_⟩
      · rw [b.1]
        have := Q_T hx K0.card 0 (K0.card - 1) k11 (by omega)
        have low := T_low x K0.card (by omega)
        have := S_nn hx (K0.card + 2)
        have := mul_nonneg (Z_pos hx).le (S_nn hx (K0.card - 4))
        have := mul_nonneg (Z_pos hx).le (B_pos hx (K0.card - 10)).le
        linarith
      · rw [b.1, show K0.card + 1 - K0.card = 1 by omega, s1, mul_zero, sub_zero]
    | @add U w hU hw huniq =>
      have sU : U ⊂ insert w U := ssubset_insert hw
      have bU := ih _ sU hU
      have hKU := BicW.peel_le G hU
      have cK := card_le_card hKU
      obtain ⟨p, hp⟩ : ∃ p, U.card = K0.card + p := ⟨U.card - K0.card, by omega⟩
      rw [card_insert_of_notMem hw]
      have tr : T x (U.card + 1) = x * T x U.card + T x (U.card - 1) := by
        have := T_rec hx (U.card - 1) (by omega)
        rwa [show U.card - 1 + 2 = U.card + 1 by omega, show U.card - 1 + 1 = U.card by omega] at this
      have e1 : U.card + 1 + 1 - K0.card = p + 2 := by omega
      have e2 : U.card + 1 - K0.card = p + 1 := by omega
      rw [e2] at bU
      rw [e1, tr, S_rec x p]
      by_cases hz : ∃ z ∈ U, G.Adj w z
      · obtain ⟨z, hz, hadj⟩ := hz
        have r := leaf_ri U w z x hw hz hadj (fun a ha haw => huniq a ha z hz haw hadj)
        have sE : U.erase z ⊂ insert w U := (erase_subset _ _).trans_ssubset sU
        have hP := BicW.peelSub G hU (U.erase z) (erase_subset _ _)
        rw [BicLeaf.inter_erase hKU] at hP
        have cE : (U.erase z).card = U.card - 1 := card_erase_of_mem hz
        have bE : Bd G x (U.erase z) (T x (U.card - 1) - Qk x K0.card * S x p) := by
          have e3 : (U.erase z).card + 1 - K0.card = p := by omega
          by_cases hzK : z ∈ K0
          · have := (del_bd hK hx hzK hP).1
            rwa [e3, cE] at this
          · rw [erase_eq_of_notMem hzK] at hP
            have := ih _ sE hP
            rwa [e3, cE] at this
        refine ⟨?_, ?_, ?_⟩
        · rw [r.2, bU.1, bE.1, mul_zero, add_zero]
        · rw [r.1]; exact add_nonneg (mul_nonneg hx.le bU.2.1) bE.2.1
        · rw [r.1]
          have := mul_le_mul_of_nonneg_left bU.2.2 hx.le
          linarith [bE.2.2]
      · have r := isol_ri U w x hw (fun a ha haw => hz ⟨a, ha, haw⟩)
        refine ⟨?_, ?_, ?_⟩
        · rw [r.2, bU.1, mul_zero]
        · rw [r.1]; exact mul_nonneg hx.le bU.2.1
        · rw [r.1]
          have := mul_le_mul_of_nonneg_left bU.2.2 hx.le
          have := Q_T hx K0.card p (U.card - 1) k11 (by omega)
          linarith
theorem iso_lt (hK : IsTwo G K0 6 6) (hx : 0 < x) (X A : Finset V) (h : Peel G K0 X) (hA : A ⊆ X) (hne : A.Nonempty)
    (hd : Disjoint A K0) (hn : ∀ a ∈ A, ∀ b ∈ X \ A, ¬ G.Adj a b) :
    (W G X x).re < T x X.card - Qk x K0.card * S x (X.card + 1 - K0.card) := by
  have k11 := two_k hK
  have h1 := BicW.peelSub G h (X \ A) sdiff_subset
  have e1 : K0 ∩ (X \ A) = K0 := by
    refine inter_eq_left.2 (fun a ha => mem_sdiff.2 ⟨BicW.peel_le G h ha, fun k => disjoint_left.1 hd k ha⟩)
  rw [e1] at h1
  have h2 := BicW.peelSub G h A hA
  rw [disjoint_iff_inter_eq_empty.1 hd.symm] at h2
  have F := BicLeaf.forest BicW.wLeaf BicW.wIsol BicW.peelSubI x hx A h2
  have bY := two_bd hK hx _ h1
  have p := disj_ri (X \ A) A x sdiff_disjoint (fun a ha b hb hab => hn b hb a ha hab.symm) bY.1 F.2.2
  rw [sdiff_union_of_subset hA] at p
  have cr := card_le_card (BicW.peel_le G h1)
  have cX : (X \ A).card + A.card = X.card := card_sdiff_add_card_eq_card hA
  have cA : 1 ≤ A.card := card_pos.2 hne
  obtain ⟨q, hq⟩ : ∃ q, (X \ A).card = K0.card + q := ⟨(X \ A).card - K0.card, by omega⟩
  have sh := shift x (T x) 10 (fun n hn => T_rec hx n hn) ((X \ A).card - 1) (by omega) A.card
  rw [show (X \ A).card - 1 + A.card + 1 = X.card by omega, show (X \ A).card - 1 + 1 = (X \ A).card by omega] at sh
  have sS : S x (X.card + 1 - K0.card) = S x (A.card + 2) * S x (q + 1) + S x (A.card + 1) * S x q := by
    rw [show X.card + 1 - K0.card = (A.card + 1) + q by omega, Sg x (A.card + 1) q]
  have eq : (X \ A).card + 1 - K0.card = q + 1 := by omega
  rw [eq] at bY
  have le := mul_le_mul bY.2.2 F.2.1 F.1 (le_trans bY.2.1 bY.2.2)
  have lt := mul_lt_mul_of_pos_left (Q_T hx K0.card q ((X \ A).card - 1) k11 (by omega))
    (Sp hx (j := A.card + 1) (by omega))
  rw [p.1, sh, sS]
  nlinarith
variable {d : ℕ}
theorem del_tight (hK : IsTwo G K0 6 6) (hx : 0 < x) (D : Db G d) (hD : D.K = K0) (k13 : 13 ≤ K0.card) {z : V}
    (hz : z ∈ K0) (ht : (W G (K0.erase z) x).re = T x (K0.card - 1) - Qk x K0.card) :
    ∃ e, 0 < e ∧ e < d ∧ (e = 1 ∨ e = d - 1) ∧ z = D.br e := by
  have hd := D.hd
  have ck : K0.card = d + 11 := by rw [← hD, D.K_card]
  have hex : ∀ E : Db G d, E.K = K0 → z ∈ univ.image E.g0 → False := by
    intro E hE hzE
    have hp := E.erase_hex z hzE
    rw [hE] at hp
    have b := one_bd (hx_isCyc _ E.h1) hp hx
    have cE : (K0.erase z).card = d + 10 := by rw [card_erase_of_mem hz, ck]; rfl
    have low := T_low x (d + 10) (by omega)
    have lt := Q_one_lt hx K0.card 0 k13
    rw [s0, mul_one, show K0.card + 0 - 11 = d + 10 - 10 by omega] at lt
    have bb := b.2.2
    rw [cE] at bb
    rw [ht, show K0.card - 1 = d + 10 by omega] at bb
    linarith
  have hzK : z ∈ D.K := hD ▸ hz
  rcases mem_union.1 hzK with h | h
  · rcases mem_union.1 h with h | h
    · exact (hex D hD h).elim
    · exact (hex D.rev (D.rev_K.trans hD) h).elim
  · obtain ⟨e, he, rfl⟩ := D.mem_int.1 h
    refine ⟨e, he.1, he.2, ?_, rfl⟩
    have v := D.erase_int hx e he.1 he.2
    rw [hD] at v
    rw [v, Complex.ofReal_re, show K0.card - 1 = d + 10 by omega, Q_big k13,
      show K0.card - 12 = e + (d - e) - 1 by omega] at ht
    have pair := T_pair x e (d - e)
    rw [show e + (d - e) + 10 = d + 10 by omega] at pair
    have id := D_id x e (d - e) (by omega) (by omega)
    have zero : S x e * S x (d - e) * kap x = 0 := by linarith
    by_contra hc
    have := mul_pos (mul_pos (Sp hx (j := e) (by omega)) (Sp hx (j := d - e) (by omega))) (kap_pos hx)
    linarith
theorem tight (hK : IsTwo G K0 6 6) (hx : 0 < x) (D : Db G d) (hD : D.K = K0) (k13 : 13 ≤ K0.card) :
    ∀ X, Peel G K0 X → (W G X x).re = T x X.card - Qk x K0.card * S x (X.card + 1 - K0.card) →
      X = K0 ∨ ∃ w p e, 1 ≤ p ∧ 0 < e ∧ e < d ∧ (e = 1 ∨ e = d - 1) ∧ w 0 = D.br e ∧ Tl G K0 X w p := by
  have k11 := two_k hK
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro h ht
    cases h with
    | base => exact Or.inl rfl
    | @add U v hU hv huniq =>
      right
      have sU : U ⊂ insert v U := ssubset_insert hv
      have hKU := BicW.peel_le G hU
      have cK := card_le_card hKU
      have hvK : v ∉ K0 := fun k => hv (hKU k)
      have hfull : Peel G K0 (insert v U) := Peel.add v hU hv huniq
      by_cases hz : ∃ z ∈ U, G.Adj v z
      swap
      · have := iso_lt hK hx (insert v U) {v} hfull (singleton_subset_iff.2 (mem_insert_self _ _))
          (singleton_nonempty v) (disjoint_singleton_left.2 hvK) (fun a ha b hb hab => by
            rw [mem_singleton] at ha
            rw [mem_sdiff, mem_insert, mem_singleton] at hb
            exact hz ⟨b, hb.1.resolve_left hb.2, ha ▸ hab⟩)
        exact absurd ht (ne_of_lt this)
      obtain ⟨z, hz, hadj⟩ := hz
      have un : ∀ a ∈ U, G.Adj v a → a = z := fun a ha haw => huniq a ha z hz haw hadj
      have r := leaf_ri U v z x hv hz hadj un
      have bU := two_bd hK hx _ hU
      have hP := BicW.peelSub G hU (U.erase z) (erase_subset _ _)
      rw [BicLeaf.inter_erase hKU] at hP
      have cE : (U.erase z).card = U.card - 1 := card_erase_of_mem hz
      obtain ⟨p, hp⟩ : ∃ p, U.card = K0.card + p := ⟨U.card - K0.card, by omega⟩
      have e2 : U.card + 1 - K0.card = p + 1 := by omega
      have e3 : (U.erase z).card + 1 - K0.card = p := by omega
      have bE : Bd G x (U.erase z) (T x (U.card - 1) - Qk x K0.card * S x p) := by
        by_cases hzK : z ∈ K0
        · have := (del_bd hK hx hzK hP).1
          rwa [e3, cE] at this
        · rw [erase_eq_of_notMem hzK] at hP
          have := two_bd hK hx _ hP
          rwa [e3, cE] at this
      have tr : T x (U.card + 1) = x * T x U.card + T x (U.card - 1) := by
        have := T_rec hx (U.card - 1) (by omega)
        rwa [show U.card - 1 + 2 = U.card + 1 by omega, show U.card - 1 + 1 = U.card by omega] at this
      rw [r.1, card_insert_of_notMem hv, show U.card + 1 + 1 - K0.card = p + 2 by omega, tr, S_rec x p] at ht
      rw [e2] at bU
      have tU : (W G U x).re = T x U.card - Qk x K0.card * S x (p + 1) := by
        refine le_antisymm bU.2.2 (le_of_not_gt fun hc => ?_)
        have := mul_lt_mul_of_pos_left hc hx
        linarith [bE.2.2]
      have tE : (W G (U.erase z) x).re = T x (U.card - 1) - Qk x K0.card * S x p := by
        rw [tU] at ht
        linarith
      rcases ih _ sU hU (by rw [e2]; exact tU) with hUK | ⟨w, q, e, q1, e0, ed, e1, w0, tl⟩
      · have p0 : p = 0 := by rw [hUK] at hp; omega
        have zK : z ∈ K0 := hUK ▸ hz
        have : (W G (K0.erase z) x).re = T x (K0.card - 1) - Qk x K0.card := by
          rw [← hUK, tE, p0, s0, mul_one, hUK]
        obtain ⟨e, e0, ed, e1, ze⟩ := del_tight hK hx D hD k13 zK this
        refine ⟨fun j => if j = 0 then z else v, 1, e, le_rfl, e0, ed, e1, by simpa using ze, ?_⟩
        refine ⟨by simpa using zK, fun j j0 j1 => ?_, fun i j hi hj hij => ?_, ?_, fun j j1 => ?_,
          fun i i0 i1 a ha hab => ?_⟩
        · rw [show j = 1 by omega]; simpa using hvK
        · have hzv : z ≠ v := fun k => hv (k ▸ hz)
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · rfl
          · exact absurd (by simpa using hij) hzv
          · exact absurd (by simpa using hij) hzv.symm
          · rfl
        · rw [hUK, show Ioc 0 1 = {1} from rfl, image_singleton, union_comm, ← insert_eq]
          rfl
        · rw [show j = 0 by omega]; simpa using hadj.symm
        · rw [show i = 1 by omega] at hab ⊢
          have hva : G.Adj v a := by simpa using hab
          have aU : a ∈ U := (mem_insert.1 ha).resolve_left (fun k => G.irrefl (k ▸ hva))
          left
          simpa using un a aU hva
      · have qp : q = p := by have := tl.card; omega
        subst qp
        by_cases hzK : z ∈ K0
        · have := (del_bd hK hx hzK hP).2 k13 (by omega)
          rw [e3, cE] at this
          exact absurd tE (ne_of_lt this)
        have zt : z ∈ (Ioc 0 q).image w := by
          rw [tl.eq] at hz
          exact (mem_union.1 hz).resolve_left hzK
        obtain ⟨j, hj, hjz⟩ := mem_tail.1 zt
        have jq : j = q := by
          by_contra hc
          rw [erase_eq_of_notMem hzK] at hP
          have sub : (Ioc j q).image w ⊆ U.erase z := by
            intro a ha
            obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
            rw [mem_Ioc] at hi
            refine mem_erase.2 ⟨fun k => ?_, tl.mem i hi.2⟩
            have := tl.inj i j hi.2 hj.2 (k.trans hjz.symm)
            omega
          have lt := iso_lt hK hx (U.erase z) ((Ioc j q).image w) hP sub
            (Finset.Nonempty.image ⟨q, mem_Ioc.2 ⟨by omega, le_rfl⟩⟩ _)
            (disjoint_left.2 fun a ha => by
              obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
              rw [mem_Ioc] at hi
              exact tl.out i (by omega) hi.2)
            (fun a ha b hb hab => by
              obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
              rw [mem_Ioc] at hi
              rw [mem_sdiff, mem_erase] at hb
              obtain ⟨⟨bz, bU'⟩, bA⟩ := hb
              rcases tl.nb i (by omega) hi.2 b bU' hab with q1' | ⟨q2, q1'⟩
              · by_cases hij : i - 1 = j
                · exact bz (by rw [q1', hij, hjz])
                · exact bA (mem_image.2 ⟨i - 1, mem_Ioc.2 (by omega), q1'.symm⟩)
              · exact bA (mem_image.2 ⟨i + 1, mem_Ioc.2 (by omega), q1'.symm⟩))
          rw [e3, cE] at lt
          exact absurd tE (ne_of_lt lt)
        rw [jq] at hjz
        refine ⟨Function.update w (q + 1) v, q + 1, e, by omega, e0, ed, e1,
          by rw [Function.update_of_ne (by omega)]; exact w0, ?_⟩
        have old : ∀ i, i ≤ q → Function.update w (q + 1) v i = w i := fun i hi =>
          Function.update_of_ne (by omega) _ _
        have new : Function.update w (q + 1) v (q + 1) = v := Function.update_self _ _ _
        have wU : ∀ i, i ≤ q → w i ≠ v := fun i hi k => hv (k ▸ tl.mem i hi)
        refine ⟨by rw [old 0 (by omega)]; exact tl.z, fun i i0 i1 => ?_, fun a b ha hb hab => ?_, ?_,
          fun i i1 => ?_, fun i i0 i1 a ha hab => ?_⟩
        · by_cases hi : i ≤ q
          · rw [old i hi]; exact tl.out i i0 hi
          · rw [show i = q + 1 by omega, new]; exact hvK
        · by_cases h1 : a ≤ q <;> by_cases h2 : b ≤ q
          · rw [old a h1, old b h2] at hab; exact tl.inj a b h1 h2 hab
          · rw [old a h1, show b = q + 1 by omega, new] at hab; exact absurd hab (wU a h1)
          · rw [old b h2, show a = q + 1 by omega, new] at hab; exact absurd hab.symm (wU b h2)
          · omega
        · have e : (Ioc 0 (q + 1)).image (Function.update w (q + 1) v) = insert v ((Ioc 0 q).image w) := by
            rw [show Ioc 0 (q + 1) = insert (q + 1) (Ioc 0 q) by ext a; simp; omega, image_insert, new]
            congr 1
            exact image_congr (fun i hi => by
              rw [coe_Ioc, Set.mem_Ioc] at hi
              exact old i hi.2)
          rw [e, union_insert, ← tl.eq]
        · by_cases hi : i < q
          · rw [old i (by omega), old (i + 1) (by omega)]; exact tl.ab i hi
          · have : i = q := by omega
            rw [this, old q le_rfl, new, hjz]
            exact hadj.symm
        · by_cases hi : i ≤ q
          · rw [old i hi] at hab
            rw [old (i - 1) (by omega)]
            rcases mem_insert.1 ha with hav | haU
            · have h1 : w i = z := un _ (tl.mem i hi) (hav ▸ hab.symm)
              have := tl.inj i q hi le_rfl (h1.trans hjz.symm)
              exact Or.inr ⟨by omega, by rw [this, new]; exact hav⟩
            · rcases tl.nb i i0 hi a haU hab with q1' | ⟨q2, q1'⟩
              · exact Or.inl q1'
              · exact Or.inr ⟨by omega, by rw [old (i + 1) (by omega)]; exact q1'⟩
          · have : i = q + 1 := by omega
            rw [this, new] at hab
            rw [this, Nat.add_sub_cancel, old q le_rfl, hjz]
            have aU : a ∈ U := (mem_insert.1 ha).resolve_left (fun k => G.irrefl (k ▸ hab))
            exact Or.inl (un a aU hab)
theorem cr_bd (hK : IsTwo G K0 6 6) (hx : 0 < x) {C R : Finset V} {u : V} (hC : IsCyc G C 6) (hR : Peel G K0 R)
    (hi : C ∩ R = {u}) (he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) :
    Bd G x (C ∪ R) (Fu x (C ∪ R).card - Qk x K0.card * B x ((C ∪ R).card - K0.card - 5)) ∧
    ((W G (C ∪ R) x).re = Fu x (C ∪ R).card - Qk x K0.card * B x ((C ∪ R).card - K0.card - 5) →
      (W G R x).re = T x R.card - Qk x K0.card * S x (R.card + 1 - K0.card) ∧
      (W G (R.erase u) x).re = T x (R.card - 1) - Qk x K0.card * S x (R.card - K0.card)) := by
  have k11 := two_k hK
  have huCR : u ∈ C ∩ R := by rw [hi]; exact mem_singleton_self u
  have huR := (mem_inter.1 huCR).2
  have cK := card_le_card (BicW.peel_le G hR)
  obtain ⟨p, hp⟩ : ∃ p, R.card = K0.card + p := ⟨R.card - K0.card, by omega⟩
  have cU : (C ∪ R).card = R.card + 5 := by
    have := card_union_add_card_inter C R
    rw [hi, card_singleton, hC.2.1] at this
    omega
  have bR := two_bd hK hx _ hR
  have cE : (R.erase u).card = R.card - 1 := card_erase_of_mem huR
  have e1 : R.card + 1 - K0.card = p + 1 := by omega
  have e2 : (R.erase u).card + 1 - K0.card = p := by omega
  have e3 : R.card - K0.card = p := by omega
  have bE : Bd G x (R.erase u) (T x (R.card - 1) - Qk x K0.card * S x p) := by
    have hP := BicW.peelSub G hR (R.erase u) (erase_subset _ _)
    rw [BicLeaf.inter_erase (BicW.peel_le G hR)] at hP
    by_cases huK : u ∈ K0
    · have := (del_bd hK hx huK hP).1
      rwa [e2, cE] at this
    · rw [erase_eq_of_notMem huK] at hP
      have := two_bd hK hx _ hP
      rwa [e2, cE] at this
  have cut := TriCut.cut G C R u 6 hC hi he x hx
  rw [zc6] at cut
  have re : (W G (C ∪ R) x).re = (Z x + S x 6) * (W G (R.erase u) x).re + S x 7 * (W G R x).re := by
    rw [cut]; simp [Complex.mul_re]
  have im : (W G (C ∪ R) x).im = 0 := by
    rw [cut]; simp [Complex.mul_im, bE.1, bR.1]
  have val : Fu x (C ∪ R).card - Qk x K0.card * B x ((C ∪ R).card - K0.card - 5)
      = (Z x + S x 6) * (T x (R.card - 1) - Qk x K0.card * S x p)
        + S x 7 * (T x R.card - Qk x K0.card * S x (p + 1)) := by
    have sh := shift x (T x) 10 (fun n hn => T_rec hx n hn) (R.card - 1) (by omega) 5
    rw [show R.card - 1 + 5 + 1 = R.card + 5 by omega, show R.card - 1 + 1 = R.card by omega,
      show (5 : ℕ) + 2 = 7 from rfl, show (5 : ℕ) + 1 = 6 from rfl] at sh
    have bs : B x p = S x 7 * S x (p + 1) + S x 6 * S x p + Z x * S x p := by
      unfold B
      rw [show p + 6 = 6 + p by ring, Sg x 6 p]
    rw [cU, show R.card + 5 - K0.card - 5 = p by omega]
    unfold Fu
    rw [show R.card + 5 - 6 = R.card - 1 by omega, sh, bs]
    ring
  have c1 : 0 < Z x + S x 6 := add_pos_of_pos_of_nonneg (Z_pos hx) (S_nn hx 6)
  have c2 : 0 < S x 7 := Sp hx (by omega)
  have m1 := mul_le_mul_of_nonneg_left bE.2.2 c1.le
  have m2 := mul_le_mul_of_nonneg_left bR.2.2 c2.le
  rw [e1] at m2
  refine ⟨⟨im, ?_, ?_⟩, fun ht => ?_⟩
  · rw [re]; exact add_nonneg (mul_nonneg c1.le bE.2.1) (mul_nonneg c2.le (bR.2.1))
  · rw [re, val]; linarith
  · rw [re, val] at ht
    rw [e1, e3]
    constructor
    · refine le_antisymm (e1 ▸ bR.2.2) (le_of_not_gt fun hc => ?_)
      have := mul_lt_mul_of_pos_left hc c2
      linarith
    · refine le_antisymm bE.2.2 (le_of_not_gt fun hc => ?_)
      have := mul_lt_mul_of_pos_left hc c1
      linarith
theorem three_bd (hK : IsTwo G K0 6 6) (hx : 0 < x) {C : Finset V} {u : V} (hC : IsCyc G C 6) :
    ∀ (N : ℕ) (R Q : Finset V), (R ∪ Q).card = N → Peel G K0 R → C ∩ R = {u} →
      (∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) → Br G C u Q → Q ∩ R = {u} →
      (∀ a ∈ Q, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) →
      Bd G x (R ∪ Q) (Fu x N - Qk x K0.card * B x (N - K0.card - 5)) ∧
      (Q ≠ C → (W G (R ∪ Q) x).re < Fu x N - Qk x K0.card * B x (N - K0.card - 5)) := by
  have k11 := two_k hK
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro R Q hN hR hi he hQ hiQ hnQ
    have cK := card_le_card (BicW.peel_le G hR)
    cases hQ with
    | base =>
      have b := (cr_bd hK hx hC hR hi he).1
      rw [union_comm] at hN ⊢
      rw [hN] at b
      exact ⟨b, fun h => absurd rfl h⟩
    | @add Q v z hQ' hv hz hzu hvz huniq =>
      obtain ⟨hvR, un, hiQ', hnQ'⟩ := br_step hi hv hzu (br_sub hQ') hz huniq hiQ hnQ
      have hvRQ : v ∉ R ∪ Q := by simp [hvR, hv]
      have huCR : u ∈ C ∩ R := by rw [hi]; exact mem_singleton_self u
      have huC := (mem_inter.1 huCR).1
      have huR := (mem_inter.1 huCR).2
      have hzR : z ∉ R := fun k => by
        have : z ∈ Q ∩ R := mem_inter.2 ⟨hz, k⟩
        rw [hiQ', mem_singleton] at this
        exact hzu this
      have cN : (R ∪ Q).card + 1 = N := by rw [← hN, union_insert, card_insert_of_notMem hvRQ]
      have hzRQ : z ∈ R ∪ Q := mem_union_right _ hz
      have eE : (R ∪ Q).erase z = R ∪ Q.erase z := by
        rw [erase_union_distrib, erase_eq_of_notMem hzR]
      have cE : (R ∪ Q.erase z).card + 2 = N := by
        have := card_erase_add_one hzRQ
        rw [eE] at this
        omega
      have r := leaf_ri (R ∪ Q) v z x hvRQ hzRQ hvz un
      rw [← union_insert, eE] at r
      have cR : R.card + 4 + C.card ≤ (R ∪ Q).card + 5 := by
        have h1 := card_union_add_card_inter R Q
        have h2 := card_le_card (br_sub hQ')
        rw [inter_comm, hiQ', card_singleton] at h1
        rw [hC.2.1] at h2 ⊢
        omega
      rw [hC.2.1] at cR
      have i1 := ih (N - 1) (by omega) R Q (by omega) hR hi he hQ' hiQ' hnQ'
      have key : Bd G x (R ∪ Q.erase z) (Fu x N - Qk x K0.card * B x (N - K0.card - 5)
            - x * (Fu x (N - 1) - Qk x K0.card * B x (N - 1 - K0.card - 5))) ∧
          (Q = C → (W G (R ∪ Q.erase z) x).re < Fu x N - Qk x K0.card * B x (N - K0.card - 5)
            - x * (Fu x (N - 1) - Qk x K0.card * B x (N - 1 - K0.card - 5))) := by
        by_cases hzC : z ∈ C
        · have p1 := peel_single u (C.erase z) (hC.2.2.2 z hzC) (mem_erase.2 ⟨Ne.symm hzu, huC⟩)
          have p2 := br_path hi hQ' hiQ' hnQ' hzC hzu p1
          have b := two_bd hK hx _ (BicW.peelTrans G hR p2)
          have ar := step_arith hx K0.card N k11 (by omega)
          rw [show (R ∪ Q.erase z).card = N - 2 by omega,
            show N - 2 + 1 - K0.card = N - 1 - K0.card by omega] at b
          exact ⟨⟨b.1, b.2.1, by linarith [b.2.2]⟩, fun _ => by linarith [b.2.2]⟩
        · have p1 := br_peel hi hQ' hiQ' hnQ'
          have p2 := BicW.peelSub G p1 (R ∪ Q.erase z) (by rw [← eE]; exact erase_subset _ _)
          have e : (C ∪ R) ∩ (R ∪ Q.erase z) = C ∪ R := by
            refine inter_eq_left.2 (union_subset (fun a ha => mem_union_right _ ?_) subset_union_left)
            exact mem_erase.2 ⟨fun k => hzC (k ▸ ha), br_sub hQ' ha⟩
          rw [e] at p2
          obtain ⟨R', Q', hX, hR', hQ'', hi'', hn''⟩ := decomp p2 hi he
          have hiC : C ∩ R' = {u} := by
            apply Subset.antisymm
            · rw [← hi'']
              exact inter_subset_inter (br_sub hQ'') Subset.rfl
            · rw [singleton_subset_iff]
              exact mem_inter.2 ⟨huC, BicW.peel_le G hR' huR⟩
          have i2 := (ih (N - 2) (by omega) R' Q' (by rw [← hX]; omega) (BicW.peelTrans G hR hR') hiC
            (fun a ha => hn'' a (br_sub hQ'' ha)) hQ'' hi'' hn'').1
          rw [← hX] at i2
          have c2 : C.card + R.card ≤ (R ∪ Q.erase z).card + 1 := by
            have h1 := card_le_card (BicW.peel_le G p2)
            have h2 := card_union_add_card_inter C R
            rw [hi, card_singleton] at h2
            omega
          rw [hC.2.1] at c2
          have step : Fu x N - Qk x K0.card * B x (N - K0.card - 5)
                - x * (Fu x (N - 1) - Qk x K0.card * B x (N - 1 - K0.card - 5))
              = Fu x (N - 2) - Qk x K0.card * B x (N - 2 - K0.card - 5) := by
            have t1 := T_rec hx (N - 2) (by omega)
            have t2 := T_rec hx (N - 8) (by omega)
            rw [show N - 2 + 2 = N by omega, show N - 2 + 1 = N - 1 by omega] at t1
            rw [show N - 8 + 2 = N - 6 by omega, show N - 8 + 1 = N - 1 - 6 by omega,
              show N - 8 = N - 2 - 6 by omega] at t2
            have bb := B_rec x (N - 2 - K0.card - 5)
            rw [show N - 2 - K0.card - 5 + 2 = N - K0.card - 5 by omega,
              show N - 2 - K0.card - 5 + 1 = N - 1 - K0.card - 5 by omega] at bb
            unfold Fu
            rw [t1, t2, bb]
            ring
          rw [step]
          exact ⟨i2, fun h => absurd (h ▸ hz) hzC⟩
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ?_⟩
      · rw [r.2, i1.1.1, key.1.1, mul_zero, add_zero]
      · rw [r.1]; exact add_nonneg (mul_nonneg hx.le i1.1.2.1) key.1.2.1
      · rw [r.1]
        have := mul_le_mul_of_nonneg_left i1.1.2.2 hx.le
        linarith [key.1.2.2]
      · rw [r.1]
        by_cases h : Q = C
        · have := mul_le_mul_of_nonneg_left i1.1.2.2 hx.le
          linarith [key.2 h]
        · have := mul_lt_mul_of_pos_left (i1.2 h) hx
          linarith [key.1.2.2]
end
end
theorem loss_le (hx : 0 < x) (k t : ℕ) (hk : 11 ≤ k) (hn : 20 ≤ k + 5 + t) :
    B x 1 ^ 2 * B x (k + 5 + t - 18) ≤ Qk x k * B x t ∧
    (¬ (13 ≤ k ∧ (k = 13 ∨ t = 1)) → B x 1 ^ 2 * B x (k + 5 + t - 18) < Qk x k * B x t) := by
  have h1 := B_pos hx 1
  have hZ := Z_pos hx
  by_cases k11 : k = 11
  · subst k11
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    have a := E_lt hx (s + 1) (by omega)
    have b := G_lt hx s (by omega)
    have lt : B x 1 ^ 2 * B x (11 + 5 + (s + 2) - 18) < Qk x 11 * B x (s + 2) := by
      rw [show 11 + 5 + (s + 2) - 18 = s by omega, Qk, if_pos rfl]
      have c := mul_lt_mul_of_pos_left a hZ
      have d := mul_lt_mul_of_pos_left b h1
      nlinarith
    exact ⟨lt.le, fun _ => lt⟩
  by_cases k12 : k = 12
  · subst k12
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have b := G_lt hx s (by omega)
    have lt : B x 1 ^ 2 * B x (12 + 5 + (s + 1) - 18) < Qk x 12 * B x (s + 1) := by
      rw [show 12 + 5 + (s + 1) - 18 = s by omega, Qk, if_neg (by omega), if_pos rfl]
      have d := mul_lt_mul_of_pos_left b h1
      nlinarith
    exact ⟨lt.le, fun _ => lt⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 13 := ⟨k - 13, by omega⟩
  rw [Q_big (by omega), show m + 13 - 12 = m + 1 by omega, show m + 13 + 5 + t - 18 = m + t by omega,
    pow_two, mul_assoc, mul_assoc]
  have key : B x 1 * B x (m + t) ≤ B x (m + 1) * B x t ∧
      (1 ≤ m → t ≠ 1 → B x 1 * B x (m + t) < B x (m + 1) * B x t) := by
    rcases t with _ | t
    · have a := E_le hx m
      rw [Nat.add_zero, mul_comm (B x (m + 1))]
      exact ⟨a, fun h _ => E_lt hx m h⟩
    · have id := D_id x (m + 1) (t + 1) (by omega) (by omega)
      rw [show m + 1 + (t + 1) - 1 = m + (t + 1) by omega] at id
      have le := mul_nonneg (mul_nonneg (S_nn hx (m + 1)) (S_nn hx (t + 1))) (kap_pos hx).le
      refine ⟨by linarith, fun h1' h2 => ?_⟩
      have := mul_pos (mul_pos (Sp hx (j := m + 1) (by omega)) (Sp hx (j := t + 1) (by omega))) (kap_pos hx)
      linarith
  refine ⟨mul_le_mul_of_nonneg_left key.1 h1.le, fun h => mul_lt_mul_of_pos_left (key.2 ?_ ?_) h1⟩
  · omega
  · omega
theorem F_eq (x : ℝ) (n : ℕ) (hn : 18 ≤ n) : Tri.F n x = Fu x n - B x 1 ^ 2 * B x (n - 18) := by
  rw [B1S]
  unfold Tri.F Fu B
  rw [T_eq, T_eq, show n - 6 + 2 = n - 4 by omega, show n - 6 - 4 = n - 10 by omega,
    show n - 6 - 10 = n - 16 by omega, show n - 18 + 6 = n - 12 by omega]
  unfold Z
  ring
set_option maxHeartbeats 1000000 in
theorem rel_iso (n : ℕ) (hn : 20 ≤ n) (G : SimpleGraph (Fin n)) (h1 h2 h3 : Fin 6 → Fin n) (q : ℕ → Fin n)
    (a1 : ∀ i, G.Adj (h1 i) (h1 (i + 1))) (a2 : ∀ i, G.Adj (h2 i) (h2 (i + 1))) (a3 : ∀ i, G.Adj (h3 i) (h3 (i + 1)))
    (b1 : G.Adj (h1 0) (q 0)) (b2 : G.Adj (h2 0) (q 0)) (b3 : G.Adj (h3 0) (q (n - 19)))
    (bq : ∀ j, j + 1 < n - 18 → G.Adj (q j) (q (j + 1)))
    (surj : ∀ v, (∃ i, h1 i = v) ∨ (∃ i, h2 i = v) ∨ (∃ i, h3 i = v) ∨ ∃ j, j < n - 18 ∧ q j = v)
    (edges : G.edgeSet.ncard ≤ n + 2) : Nonempty (G ≃g Tri.P n) := by
  let md : ℕ → Fin 6 := fun i => ⟨i % 6, Nat.mod_lt _ (by omega)⟩
  let f : Fin n → Fin n := fun i => if i.val < 6 then h1 (md i.val) else if i.val < 12 then h2 (md i.val)
    else if i.val < 18 then h3 (md i.val) else q (i.val - 18)
  have md_eq : ∀ (i : Fin 6) (c : ℕ), c % 6 = 0 → md (c + i.val) = i := by
    intro i c hc
    have := i.isLt
    exact Fin.ext (show (c + i.val) % 6 = i.val by omega)
  have md_succ : ∀ a b : ℕ, b % 6 = (a + 1) % 6 → md b = md a + 1 := by
    intro a b h
    refine Fin.ext ?_
    rw [Fin.val_add]
    show b % 6 = (a % 6 + 1) % 6
    omega
  have fsurj : Function.Surjective f := by
    intro v
    rcases surj v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, hj, rfl⟩
    · have := i.isLt
      refine ⟨⟨0 + i.val, by omega⟩, ?_⟩
      show (if 0 + i.val < 6 then h1 (md (0 + i.val)) else _) = h1 i
      rw [if_pos (by omega), md_eq i 0 rfl]
    · have := i.isLt
      refine ⟨⟨6 + i.val, by omega⟩, ?_⟩
      show (if 6 + i.val < 6 then _ else if 6 + i.val < 12 then h2 (md (6 + i.val)) else _) = h2 i
      rw [if_neg (by omega), if_pos (by omega), md_eq i 6 rfl]
    · have := i.isLt
      refine ⟨⟨12 + i.val, by omega⟩, ?_⟩
      show (if 12 + i.val < 6 then _ else if 12 + i.val < 12 then _ else if 12 + i.val < 18 then h3 (md (12 + i.val))
        else _) = h3 i
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), md_eq i 12 rfl]
    · refine ⟨⟨18 + j, by omega⟩, ?_⟩
      show (if 18 + j < 6 then _ else if 18 + j < 12 then _ else if 18 + j < 18 then _ else q (18 + j - 18)) = q j
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have finj : Function.Injective f := Finite.injective_iff_surjective.2 fsurj
  have f1 : ∀ i : Fin n, i.val < 6 → f i = h1 (md i.val) := fun i h => if_pos h
  have f2' : ∀ i : Fin n, 6 ≤ i.val → i.val < 12 → f i = h2 (md i.val) := fun i h h' => by
    show (if i.val < 6 then _ else if i.val < 12 then h2 (md i.val) else _) = _
    rw [if_neg (by omega), if_pos h']
  have f3 : ∀ i : Fin n, 12 ≤ i.val → i.val < 18 → f i = h3 (md i.val) := fun i h h' => by
    show (if i.val < 6 then _ else if i.val < 12 then _ else if i.val < 18 then h3 (md i.val) else _) = _
    rw [if_neg (by omega), if_neg (by omega), if_pos h']
  have f4 : ∀ i : Fin n, 18 ≤ i.val → f i = q (i.val - 18) := fun i h => by
    show (if i.val < 6 then _ else if i.val < 12 then _ else if i.val < 18 then _ else q (i.val - 18)) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hom : ∀ a b : Fin n, Tri.rel n a b → G.Adj (f a) (f b) := by
    intro a b h
    unfold Tri.rel at h
    rcases h with ⟨u, v⟩ | ⟨u, u', v⟩ | ⟨u, u', v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
    · rw [f1 a u, f1 b (by omega), md_succ a.val b.val (by omega)]
      exact a1 _
    · rw [f2' a u u', f2' b (by omega) (by omega), md_succ a.val b.val (by omega)]
      exact a2 _
    · rw [f3 a u u', f3 b (by omega) (by omega), md_succ a.val b.val (by omega)]
      exact a3 _
    · rw [f4 a u, f4 b (by omega), show b.val - 18 = a.val - 18 + 1 by omega]
      exact bq _ (by have := b.isLt; omega)
    · rw [f1 a (by omega), f4 b (by omega), show b.val - 18 = 0 by omega,
        show md a.val = 0 from Fin.ext (show a.val % 6 = 0 by omega)]
      exact b1
    · rw [f2' a (by omega) (by omega), f4 b (by omega), show b.val - 18 = 0 by omega,
        show md a.val = 0 from Fin.ext (show a.val % 6 = 0 by omega)]
      exact b2
    · rw [f3 a (by omega) (by omega), f4 b (by omega), show b.val - 18 = n - 19 by omega,
        show md a.val = 0 from Fin.ext (show a.val % 6 = 0 by omega)]
      exact b3
  have homA : ∀ a b : Fin n, (Tri.P n).Adj a b → G.Adj (f a) (f b) := by
    intro a b h
    rw [Tri.P, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact hom a b h
    · exact (hom b a h).symm
  have many : n + 2 ≤ (Tri.P n).edgeSet.ncard := by
    have pick : ∀ i : Fin (n + 2), ∃ a b : Fin n, Tri.rel n a b ∧ a ≠ b ∧
        ((i.val < 6 ∧ a.val = i.val ∧ b.val = (i.val + 1) % 6) ∨
        (6 ≤ i.val ∧ i.val < 12 ∧ a.val = i.val ∧ b.val = (i.val - 6 + 1) % 6 + 6) ∨
        (12 ≤ i.val ∧ i.val < 18 ∧ a.val = i.val ∧ b.val = (i.val - 12 + 1) % 6 + 12) ∨
        (18 ≤ i.val ∧ i.val + 1 < n ∧ a.val = i.val ∧ b.val = i.val + 1) ∨
        (i.val + 1 = n ∧ a.val = 0 ∧ b.val = 18) ∨
        (i.val = n ∧ a.val = 6 ∧ b.val = 18) ∨
        (i.val = n + 1 ∧ a.val = 12 ∧ b.val = n - 1)) := by
      intro i
      have mk : ∀ (u v : ℕ) (hu : u < n) (hv : v < n), u ≠ v → Tri.rel n ⟨u, hu⟩ ⟨v, hv⟩ →
          ((i.val < 6 ∧ u = i.val ∧ v = (i.val + 1) % 6) ∨
          (6 ≤ i.val ∧ i.val < 12 ∧ u = i.val ∧ v = (i.val - 6 + 1) % 6 + 6) ∨
          (12 ≤ i.val ∧ i.val < 18 ∧ u = i.val ∧ v = (i.val - 12 + 1) % 6 + 12) ∨
          (18 ≤ i.val ∧ i.val + 1 < n ∧ u = i.val ∧ v = i.val + 1) ∨
          (i.val + 1 = n ∧ u = 0 ∧ v = 18) ∨ (i.val = n ∧ u = 6 ∧ v = 18) ∨
          (i.val = n + 1 ∧ u = 12 ∧ v = n - 1)) →
          ∃ a b : Fin n, Tri.rel n a b ∧ a ≠ b ∧
            ((i.val < 6 ∧ a.val = i.val ∧ b.val = (i.val + 1) % 6) ∨
            (6 ≤ i.val ∧ i.val < 12 ∧ a.val = i.val ∧ b.val = (i.val - 6 + 1) % 6 + 6) ∨
            (12 ≤ i.val ∧ i.val < 18 ∧ a.val = i.val ∧ b.val = (i.val - 12 + 1) % 6 + 12) ∨
            (18 ≤ i.val ∧ i.val + 1 < n ∧ a.val = i.val ∧ b.val = i.val + 1) ∨
            (i.val + 1 = n ∧ a.val = 0 ∧ b.val = 18) ∨ (i.val = n ∧ a.val = 6 ∧ b.val = 18) ∨
            (i.val = n + 1 ∧ a.val = 12 ∧ b.val = n - 1)) :=
        fun u v hu hv ne r c => ⟨⟨u, hu⟩, ⟨v, hv⟩, r, fun k => ne (congrArg Fin.val k), c⟩
      have hi := i.isLt
      by_cases c1 : i.val < 6
      · exact mk i.val ((i.val + 1) % 6) (by omega) (by omega) (by omega) (Or.inl ⟨c1, rfl⟩) (by omega)
      by_cases c2 : i.val < 12
      · exact mk i.val ((i.val - 6 + 1) % 6 + 6) (by omega) (by omega) (by omega)
          (Or.inr (Or.inl ⟨by show 6 ≤ i.val; omega, c2, rfl⟩)) (by omega)
      by_cases c3 : i.val < 18
      · exact mk i.val ((i.val - 12 + 1) % 6 + 12) (by omega) (by omega) (by omega)
          (Or.inr (Or.inr (Or.inl ⟨by show 12 ≤ i.val; omega, c3, rfl⟩))) (by omega)
      by_cases c4 : i.val + 1 < n
      · exact mk i.val (i.val + 1) (by omega) c4 (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨by show 18 ≤ i.val; omega, rfl⟩)))) (by omega)
      by_cases c5 : i.val + 1 = n
      · exact mk 0 18 (by omega) (by omega) (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (by omega)
      by_cases c6 : i.val = n
      · exact mk 6 18 (by omega) (by omega) (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) (by omega)
      · exact mk 12 (n - 1) (by omega) (by omega) (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))) (by omega)
    choose a b hr hne hv using pick
    have mem : ∀ i, s(a i, b i) ∈ (Tri.P n).edgeSet := fun i => by
      rw [SimpleGraph.mem_edgeSet, Tri.P, SimpleGraph.fromRel_adj]
      exact ⟨hne i, Or.inl (hr i)⟩
    have inj : Function.Injective (fun i => s(a i, b i)) := by
      intro i j h
      have hi := i.isLt
      have hj := j.isLt
      have vi := hv i
      have vj := hv j
      refine Fin.ext ?_
      rcases Sym2.eq_iff.1 h with ⟨p, r⟩ | ⟨p, r⟩ <;> replace p := congrArg Fin.val p <;>
        replace r := congrArg Fin.val r <;>
        rcases vi with vi | vi | vi | vi | vi | vi | vi <;> rcases vj with vj | vj | vj | vj | vj | vj | vj <;> omega
    have sub : Set.range (fun i => s(a i, b i)) ⊆ (Tri.P n).edgeSet := by
      rintro e ⟨i, rfl⟩
      exact mem i
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_range_of_injective inj, Nat.card_fin] at this
    exact this
  have img : Sym2.map f '' (Tri.P n).edgeSet = G.edgeSet := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro e ⟨e', he, rfl⟩
      induction e' using Sym2.ind with
      | _ a b => exact homA a b he
    · rw [Set.ncard_image_of_injective _ (Sym2.map.injective finj)]
      omega
  have iff : ∀ a b : Fin n, G.Adj (f a) (f b) ↔ (Tri.P n).Adj a b := by
    intro a b
    refine ⟨fun h => ?_, homA a b⟩
    have : s(f a, f b) ∈ Sym2.map f '' (Tri.P n).edgeSet := by rw [img]; exact h
    obtain ⟨e, he, q'⟩ := this
    rw [← Sym2.map_mk] at q'
    rw [Sym2.map.injective finj q'] at he
    exact he
  let iso : Tri.P n ≃g G := ⟨Equiv.ofBijective f ⟨finj, fsurj⟩, fun {a b} => iff a b⟩
  exact ⟨iso.symm⟩
end Tri.TriHex

end

section

namespace Tri.TriHex
open Bic Finset
theorem db_of_emb {V : Type} [DecidableEq V] {G : SimpleGraph V} (d : ℕ) (d2 : 2 ≤ d) (φ : dumb 6 6 d ↪g G) :
    ∃ D : Db G d, D.K = rng φ := by
  let k : Fin 3 → ℕ := ![6 - 1, 6 - 1, d - 1]
  let s : Fin 3 → Fin 2 := ![0, 1, 0]
  let t : Fin 3 → Fin 2 := ![0, 1, 1]
  obtain ⟨n0, n00, inj0, adj0, form0, sur0⟩ := loop_adj k s t 0 rfl rfl
  obtain ⟨n1, n10, inj1, adj1, form1, sur1⟩ := loop_adj k s t 1 rfl rfl
  let nb : ℕ → (Fin 2 ⊕ Σ i, Fin (k i)) := Core.node k s t 2
  have nb0 : nb 0 = .inl 0 := Core.node_zero 2
  have nbd : nb d = .inl 1 := by
    have h : nb (k 2 + 1) = .inl (t 2) := Core.node_last 2
    have e : k 2 + 1 = d := show d - 1 + 1 = d by omega
    rwa [e] at h
  have nbi : ∀ m, 0 < m → m < d → ∃ j : Fin (k 2), j.val + 1 = m ∧ nb m = .inr ⟨2, j⟩ := by
    intro m m0 md
    refine ⟨⟨m - 1, show m - 1 < d - 1 by omega⟩, show m - 1 + 1 = m by omega, ?_⟩
    have h : nb (m - 1 + 1) = .inr ⟨2, ⟨m - 1, show m - 1 < d - 1 by omega⟩⟩ :=
      Core.node_int 2 ⟨m - 1, show m - 1 < d - 1 by omega⟩
    rwa [show m - 1 + 1 = m by omega] at h
  have sh : ∀ m, m ≤ d → (m = 0 ∧ nb m = .inl 0) ∨ (m = d ∧ nb m = .inl 1) ∨
      (0 < m ∧ m < d ∧ ∃ j : Fin (k 2), j.val + 1 = m ∧ nb m = .inr ⟨2, j⟩) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inl ⟨h, h ▸ nb0⟩
    rcases Nat.lt_or_ge m d with h' | h'
    · exact Or.inr (Or.inr ⟨h, h', nbi m h h'⟩)
    · have e : m = d := by omega
      exact Or.inr (Or.inl ⟨e, e ▸ nbd⟩)
  have s00 : s 0 = 0 := rfl
  have s11 : s 1 = 1 := rfl
  have not2 : ∀ (i : Fin 6) (j : Fin (k 2)), n0 i ≠ .inr ⟨2, j⟩ ∧ n1 i ≠ .inr ⟨2, j⟩ := by
    intro i j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases form0 i with e | ⟨a, e⟩ <;> rw [e] at h
      · exact Sum.inl_ne_inr h
      · have q : (0 : Fin 3) = 2 := (Sigma.mk.inj (Sum.inr.inj h)).1
        exact absurd q (by decide)
    · rcases form1 i with e | ⟨a, e⟩ <;> rw [e] at h
      · exact Sum.inl_ne_inr h
      · have q : (1 : Fin 3) = 2 := (Sigma.mk.inj (Sum.inr.inj h)).1
        exact absurd q (by decide)
  have n01 : ∀ i j, n0 i ≠ n1 j ∧ ¬ (dumb 6 6 d).Adj (n0 i) (n1 j) := by
    intro i j
    have z01 : ¬ ((0 : Fin 2) = 1) := by decide
    have z10 : ¬ ((1 : Fin 2) = 0) := by decide
    have noedge : ∀ c, k c = 0 → s c = 0 → t c = 1 → False := by
      intro c hc h2 h3
      have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl | rfl
      · have q : (5 : ℕ) = 0 := hc
        omega
      · have q : (5 : ℕ) = 0 := hc
        omega
      · have q : d - 1 = 0 := hc
        omega
    have mix : ∀ (c c' : Fin 3), s c' = t c' → ∀ b : Fin 2, s c' ≠ b → ∀ a : Fin (k c'),
        ¬ chainRel k s t (.inl b) (.inr ⟨c', a⟩) := by
      intro c c' e b ne a h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · exact ne h
      · exact ne (e.trans h)
    rcases form0 i with e | ⟨a, e⟩ <;> rcases form1 j with e' | ⟨b, e'⟩ <;> rw [e, e'] <;> (try rw [s00]) <;> (try rw [s11])
    · refine ⟨fun h => z01 (Sum.inl.inj h), fun h => ?_⟩
      rcases h.2 with ⟨c, h1, h2, h3⟩ | ⟨c, h1, h2, h3⟩
      · exact noedge c h1 h2 h3
      · have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact z01 h2
        · exact z10 h3
        · exact z01 h2
    · refine ⟨Sum.inl_ne_inr, fun h => ?_⟩
      rcases h.2 with h | h
      · exact mix 0 1 rfl 0 z10 b h
      · exact h
    · refine ⟨Sum.inr_ne_inl, fun h => ?_⟩
      rcases h.2 with h | h
      · exact h
      · exact mix 1 0 rfl 1 z01 a h
    · have z : ¬ ((0 : Fin 3) = 1) := by decide
      refine ⟨fun h => z (Sigma.mk.inj (Sum.inr.inj h)).1, fun h => ?_⟩
      rcases h.2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact z h
      · exact z h.symm
  have cover : ∀ v, (∃ i, n0 i = v) ∨ (∃ i, n1 i = v) ∨ ∃ m, (0 < m ∧ m < d) ∧ nb m = v := by
    rintro (b | ⟨i, j⟩)
    · have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl ⟨0, n00⟩
      · exact Or.inr (Or.inl ⟨0, n10⟩)
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl (sur0 j)
      · exact Or.inr (Or.inl (sur1 j))
      · have hj : j.val < d - 1 := j.isLt
        exact Or.inr (Or.inr ⟨j.val + 1, ⟨by omega, by omega⟩, Core.node_int 2 j⟩)
  have out : ∀ m, 0 < m → m < d → φ (nb m) ∉ univ.image (fun i => φ (n0 i)) ∧
      φ (nb m) ∉ univ.image (fun i => φ (n1 i)) := by
    intro m m0 md
    obtain ⟨j, -, e⟩ := nbi m m0 md
    constructor <;> intro h <;> obtain ⟨i, -, q⟩ := mem_image.1 h
    · exact (not2 i j).1 ((φ.injective q).trans e)
    · exact (not2 i j).2 ((φ.injective q).trans e)
  let D : Db G d :=
    { g0 := fun i => φ (n0 i)
      g1 := fun i => φ (n1 i)
      br := fun m => φ (nb m)
      hd := d2
      h0 := ⟨fun i j h => inj0 (φ.injective h), fun i j => by rw [φ.map_adj_iff]; exact adj0 i j⟩
      h1 := ⟨fun i j h => inj1 (φ.injective h), fun i j => by rw [φ.map_adj_iff]; exact adj1 i j⟩
      e0 := by show φ (nb 0) = φ (n0 0); rw [nb0, n00, s00]
      e1 := by show φ (nb d) = φ (n1 0); rw [nbd, n10, s11]
      ab := fun m hm => by
        rw [φ.map_adj_iff]
        rcases sh m (by omega) with ⟨h, e⟩ | ⟨h, -⟩ | ⟨-, -, j, hj, e⟩
        · obtain ⟨j', hj', e'⟩ := nbi (m + 1) (by omega) (by omega)
          rw [e, e']
          exact ⟨by simp, Or.inl (Or.inl ⟨rfl, show j'.val = 0 by omega⟩)⟩
        · omega
        rcases sh (m + 1) (by omega) with ⟨h, -⟩ | ⟨h, e'⟩ | ⟨-, -, j', hj', e'⟩
        · omega
        · rw [e, e']
          exact ⟨by simp, Or.inr (Or.inr ⟨rfl, show j.val + 1 = d - 1 by omega⟩)⟩
        · rw [e, e']
          have ne : j ≠ j' := fun c => by rw [c] at hj; omega
          refine ⟨fun c => ne (eq_of_heq (Sigma.mk.inj (Sum.inr.inj c)).2), Or.inl ⟨rfl, show j'.val = j.val + 1 by omega⟩⟩
      nb := fun m m0 md a ha h => by
        obtain ⟨j, hj, e⟩ := nbi m m0 md
        obtain ⟨v, rfl⟩ : ∃ v, φ v = a := by
          rcases mem_union.1 ha with ha | ha
          · rcases mem_union.1 ha with ha | ha <;> obtain ⟨i, -, q⟩ := mem_image.1 ha <;> exact ⟨_, q⟩
          · obtain ⟨i, -, q⟩ := mem_image.1 ha
            exact ⟨_, q⟩
        rw [φ.map_adj_iff, e] at h
        rcases Core.adj_int h with q | q
        · exact Or.inl (by rw [q, show j.val = m - 1 by omega])
        · exact Or.inr (by rw [q, show j.val + 2 = m + 1 by omega])
      inj := fun i j hi hj h => by
        have h' := φ.injective h
        rcases sh i hi with ⟨a, e⟩ | ⟨a, e⟩ | ⟨-, -, x, hx, e⟩ <;>
          rcases sh j hj with ⟨b, e'⟩ | ⟨b, e'⟩ | ⟨-, -, y, hy, e'⟩ <;> rw [e, e'] at h'
        · omega
        · exact absurd (Sum.inl.inj h') (by decide)
        · simp at h'
        · exact absurd (Sum.inl.inj h') (by decide)
        · omega
        · simp at h'
        · simp at h'
        · simp at h'
        · have : x = y := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
          rw [this] at hx
          omega
      out := out
      dis := disjoint_left.2 fun a ha hb => by
        obtain ⟨i, -, q⟩ := mem_image.1 ha
        obtain ⟨j, -, q'⟩ := mem_image.1 hb
        exact (n01 i j).1 (φ.injective (q.trans q'.symm))
      ne := fun a ha b hb h => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 ha
        obtain ⟨j, -, rfl⟩ := mem_image.1 hb
        rw [φ.map_adj_iff] at h
        exact (n01 i j).2 h }
  refine ⟨D, ?_⟩
  ext a
  simp only [rng, mem_map, mem_univ, true_and]
  constructor
  · intro ha
    rcases mem_union.1 ha with ha | ha
    · rcases mem_union.1 ha with ha | ha <;> obtain ⟨i, -, q⟩ := mem_image.1 ha <;> exact ⟨_, q⟩
    · obtain ⟨i, -, q⟩ := mem_image.1 ha
      exact ⟨_, q⟩
  · rintro ⟨v, rfl⟩
    rcases cover v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨m, hm, rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem (fun i => φ (n0 i)) (mem_univ i)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun i => φ (n1 i)) (mem_univ i)))
    · exact mem_union_right _ (mem_image_of_mem (fun m => φ (nb m)) (mem_Ioo.2 hm))
theorem l666 : Tri.L666 := by
  intro n G C R K0 u hn hE hK hP hCE hTE
  classical
  have k11 := two_k hK
  have hC : IsCyc G C 6 := hE.1
  have hi : C ∩ R = {u} := hE.2.1
  have he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u := hE.2.2.1
  have hR : Peel G K0 R := hE.2.2.2
  obtain ⟨R', Q, hU, hR', hQ, hiQ, hnQ⟩ := decomp hP hi he
  have huCR : u ∈ C ∩ R := by rw [hi]; exact mem_singleton_self u
  have huC := (mem_inter.1 huCR).1
  have huR := (mem_inter.1 huCR).2
  have hR0 : Peel G K0 R' := BicW.peelTrans G hR hR'
  have hiC : C ∩ R' = {u} := by
    apply Subset.antisymm
    · rw [← hiQ]
      exact inter_subset_inter (br_sub hQ) Subset.rfl
    · rw [singleton_subset_iff]
      exact mem_inter.2 ⟨huC, BicW.peel_le G hR' huR⟩
  have heC : ∀ a ∈ C, ∀ b ∈ R', G.Adj a b → a = u ∨ b = u := fun a ha => hnQ a (br_sub hQ ha)
  have cn : (R' ∪ Q).card = n := by rw [← hU, card_univ, Fintype.card_fin]
  have cK := card_le_card (BicW.peel_le G hR0)
  have cR : R'.card + 5 ≤ n := by
    have h1 := card_union_add_card_inter C R'
    rw [hiC, card_singleton, hC.2.1] at h1
    have h2 := card_le_univ (C ∪ R')
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨t, ht⟩ : ∃ t, n = K0.card + 5 + t := ⟨n - K0.card - 5, by omega⟩
  have et : n - K0.card - 5 = t := by omega
  have main : ∀ x : ℝ, 0 < x → (W G univ x).im = 0 ∧ 0 ≤ (W G univ x).re ∧ (W G univ x).re ≤ Tri.F n x ∧
      ((W G univ x).re = Tri.F n x → Nonempty (G ≃g Tri.P n)) := by
    intro x hx
    have b := three_bd hK hx hC n R' Q cn hR0 hiC heC hQ hiQ hnQ
    rw [← hU, et] at b
    have loss := loss_le hx K0.card t k11 (by omega)
    rw [show K0.card + 5 + t - 18 = n - 18 by omega] at loss
    have hF := F_eq x n (by omega)
    refine ⟨b.1.1, b.1.2.1, by rw [hF]; linarith [b.1.2.2, loss.1], fun eq => ?_⟩
    rw [hF] at eq
    have cond : 13 ≤ K0.card ∧ (K0.card = 13 ∨ t = 1) := by
      by_contra h
      linarith [b.1.2.2, loss.2 h]
    have k13 := cond.1
    have QC : Q = C := by
      by_contra h
      linarith [b.2 h, loss.1]
    have t1 : 1 ≤ t := by omega
    have hUCR : (univ : Finset (Fin n)) = C ∪ R' := by rw [hU, QC, union_comm]
    have cCR : (C ∪ R').card = n := by rw [← hUCR, card_univ, Fintype.card_fin]
    have cR' : R'.card = K0.card + t := by
      have h1 := card_union_add_card_inter C R'
      rw [hiC, card_singleton, hC.2.1, cCR] at h1
      omega
    have cr := cr_bd hK hx hC hR0 hiC heC
    have att : (W G (C ∪ R') x).re = Fu x (C ∪ R').card - Qk x K0.card * B x ((C ∪ R').card - K0.card - 5) := by
      rw [cCR, et, ← hUCR]
      have h1 := b.1.2.2
      linarith [loss.1]
    obtain ⟨tR, tE⟩ := cr.2 att
    have huR' : u ∈ R' := BicW.peel_le G hR' huR
    have cE : (R'.erase u).card = R'.card - 1 := card_erase_of_mem huR'
    have eE : (R'.erase u).card + 1 - K0.card = R'.card - K0.card := by omega
    have pE := BicW.peelSub G hR0 (R'.erase u) (erase_subset _ _)
    rw [BicLeaf.inter_erase (BicW.peel_le G hR0)] at pE
    have huK : u ∉ K0 := by
      intro huK
      have lt := (del_bd hK hx huK pE).2 k13 (by omega)
      rw [eE, cE] at lt
      exact absurd tE (ne_of_lt lt)
    rw [erase_eq_of_notMem huK] at pE
    obtain ⟨d, φ, hφ⟩ : ∃ d, ∃ φ : dumb 6 6 d ↪g G, K0.card = d + 11 ∧ 2 ≤ d ∧ rng φ = K0 := by
      rcases hTE with ⟨φ, hφ⟩ | ⟨d, d1, φ, hφ⟩
      · have : K0.card = 11 := by
          rw [← hφ, Bic.Core.rng_card, Bic.Core.card_chain]
          simp [Fin.sum_univ_two]
        omega
      · have : K0.card = d + 11 := by
          rw [← hφ, Bic.Core.rng_card, Bic.Core.card_chain]
          simp [Fin.sum_univ_three]
          omega
        exact ⟨d, φ, this, by omega, hφ⟩
    obtain ⟨ck, d2, hrng⟩ := hφ
    obtain ⟨D, hD⟩ := db_of_emb d d2 φ
    rw [hrng] at hD
    rcases tight hK hx D hD k13 R' hR0 tR with h | ⟨w, p, e, p1, e0, ed, e1, w0, tl⟩
    · rw [h] at cR'
      omega
    have pt : p = t := by have := tl.card; omega
    have up : u = w p := by
      have hu' : u ∈ (Ioc 0 p).image w := by
        have := huR'
        rw [tl.eq] at this
        exact (mem_union.1 this).resolve_left huK
      obtain ⟨j, hj, hju⟩ := mem_tail.1 hu'
      have : j = p := by
        by_contra hc
        have sub : (Ioc j p).image w ⊆ R'.erase u := by
          intro a ha
          obtain ⟨i, hi', rfl⟩ := mem_image.1 ha
          rw [mem_Ioc] at hi'
          refine mem_erase.2 ⟨fun k => ?_, tl.mem i hi'.2⟩
          have := tl.inj i j hi'.2 hj.2 (k.trans hju.symm)
          omega
        have lt := iso_lt hK hx (R'.erase u) ((Ioc j p).image w) pE sub
          (Finset.Nonempty.image ⟨p, mem_Ioc.2 ⟨by omega, le_rfl⟩⟩ _)
          (disjoint_left.2 fun a ha => by
            obtain ⟨i, hi', rfl⟩ := mem_image.1 ha
            rw [mem_Ioc] at hi'
            exact tl.out i (by omega) hi'.2)
          (fun a ha b' hb hab => by
            obtain ⟨i, hi', rfl⟩ := mem_image.1 ha
            rw [mem_Ioc] at hi'
            rw [mem_sdiff, mem_erase] at hb
            obtain ⟨⟨bz, bU⟩, bA⟩ := hb
            rcases tl.nb i (by omega) hi'.2 b' bU hab with q1 | ⟨q2, q1⟩
            · by_cases hij : i - 1 = j
              · exact bz (by rw [q1, hij, hju])
              · exact bA (mem_image.2 ⟨i - 1, mem_Ioc.2 (by omega), q1.symm⟩)
            · exact bA (mem_image.2 ⟨i + 1, mem_Ioc.2 (by omega), q1.symm⟩))
        rw [eE, cE] at lt
        exact absurd tE (ne_of_lt lt)
      rw [← hju, this]
    obtain ⟨g, hg, hgC⟩ := cycEmb_hx C hCE
    obtain ⟨c, -, hc⟩ := mem_image.1 (show u ∈ univ.image g by rw [hgC]; exact huC)
    have h3 := hx_rot g hg c
    have h3C : univ.image (fun i => g (i + c)) = C := (hx_image_rot g c).trans hgC
    have h30 : g (0 + c) = u := by rw [zero_add]; exact hc
    have edges : G.edgeSet.ncard ≤ n + 2 := by
      have sub : G.edgeSet ⊆ Ed G C ∪ Ed G R' := by
        intro s
        induction s using Sym2.ind with
        | _ a b' =>
          intro hab
          rw [SimpleGraph.mem_edgeSet] at hab
          have ha : a ∈ C ∪ R' := hUCR ▸ mem_univ a
          have hb : b' ∈ C ∪ R' := hUCR ▸ mem_univ b'
          have inR : ∀ y : Fin n, y = u → y ∈ R' := fun y h => h ▸ huR'
          have inC : ∀ y : Fin n, y = u → y ∈ C := fun y h => h ▸ huC
          have cross : ∀ y z : Fin n, G.Adj y z → y ∈ C → z ∈ R' → (y ∈ C ∧ z ∈ C) ∨ (y ∈ R' ∧ z ∈ R') := by
            intro y z h hy hz
            rcases heC y hy z hz h with h | h
            · exact Or.inr ⟨inR y h, hz⟩
            · exact Or.inl ⟨hy, inC z h⟩
          have : (a ∈ C ∧ b' ∈ C) ∨ (a ∈ R' ∧ b' ∈ R') := by
            rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
            · exact Or.inl ⟨ha, hb⟩
            · exact cross a b' hab ha hb
            · rcases cross b' a hab.symm hb ha with h | h
              · exact Or.inl h.symm
              · exact Or.inr h.symm
            · exact Or.inr ⟨ha, hb⟩
          rcases this with h | h
          · exact Or.inl ((mem_Ed _ _ _).2 ⟨hab, h⟩)
          · exact Or.inr ((mem_Ed _ _ _).2 ⟨hab, h⟩)
      have h1 := (Set.ncard_le_ncard sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h2 := hx_edges g hg
      rw [hgC] at h2
      have h4 := Ed_peel hR0
      have h5 := D.edges
      rw [hD] at h5
      omega
    have cov : ∀ v : Fin n, v ∈ C ∨ v ∈ univ.image D.g0 ∨ v ∈ univ.image D.g1 ∨
        (∃ j, (0 < j ∧ j < d) ∧ D.br j = v) ∨ ∃ j, (0 < j ∧ j ≤ p) ∧ w j = v := by
      intro v
      have : v ∈ C ∪ R' := hUCR ▸ mem_univ v
      rcases mem_union.1 this with h | h
      · exact Or.inl h
      rw [tl.eq] at h
      rcases mem_union.1 h with h | h
      · rw [← hD] at h
        rcases mem_union.1 h with h | h
        · rcases mem_union.1 h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (D.mem_int.1 h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_tail.1 h))))
    have ofC : ∀ v ∈ C, ∃ i, g (i + c) = v := by
      intro v hv
      rw [← h3C] at hv
      obtain ⟨i, -, q⟩ := mem_image.1 hv
      exact ⟨i, q⟩
    have ofH : ∀ (f : Fin 6 → Fin n) v, v ∈ univ.image f → ∃ i, f i = v := by
      intro f v hv
      obtain ⟨i, -, q⟩ := mem_image.1 hv
      exact ⟨i, q⟩
    have step : ∀ (f : Fin 6 → Fin n), Hx G f → ∀ i, G.Adj (f i) (f (i + 1)) :=
      fun f hf i => (hf.adj i (i + 1)).2 (Or.inl rfl)
    have dd := D.hd
    by_cases dtwo : d = 2
    · have he1 : e = 1 := by omega
      have pn : p = n - 18 := by omega
      refine rel_iso n hn G D.g0 D.g1 (fun i => g (i + c)) w (step _ D.h0) (step _ D.h1) (step _ h3) ?_ ?_ ?_
        (fun j hj => tl.ab j (by omega)) (fun v => ?_) edges
      · rw [w0, he1, ← D.e0]; exact D.ab 0 (by omega)
      · rw [w0, he1, ← D.e1]
        have := (D.ab 1 (by omega)).symm
        rwa [show 1 + 1 = d by omega] at this
      · show G.Adj (g (0 + c)) (w (n - 19))
        rw [h30, up, show n - 19 = p - 1 by omega]
        have := tl.ab (p - 1) (by omega)
        rw [show p - 1 + 1 = p by omega] at this
        exact this.symm
      · rcases cov v with h | h | h | ⟨j, hj, q⟩ | ⟨j, hj, q⟩
        · exact Or.inr (Or.inr (Or.inl (ofC v h)))
        · exact Or.inl (ofH _ _ h)
        · exact Or.inr (Or.inl (ofH _ _ h))
        · refine Or.inr (Or.inr (Or.inr ⟨0, by omega, ?_⟩))
          rw [w0, he1, ← q, show j = 1 by omega]
        · by_cases hjp : j < p
          · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, q⟩))
          · have : v = u := by rw [up, ← q, show j = p by omega]
            exact Or.inr (Or.inr (Or.inl (ofC v (this ▸ huC))))
    · have p_one : p = 1 := by
        rcases cond.2 with h | h
        · omega
        · omega
      have side : ∀ E : Db G d, E.K = K0 → w 0 = E.br 1 → Nonempty (G ≃g Tri.P n) := by
        intro E hEK wE
        have cov' : ∀ v : Fin n, v ∈ C ∨ v ∈ univ.image E.g0 ∨ v ∈ univ.image E.g1 ∨
            ∃ j, (0 < j ∧ j < d) ∧ E.br j = v := by
          intro v
          have : v ∈ C ∪ R' := hUCR ▸ mem_univ v
          rcases mem_union.1 this with h | h
          · exact Or.inl h
          rw [tl.eq] at h
          rcases mem_union.1 h with h | h
          · rw [← hEK] at h
            rcases mem_union.1 h with h | h
            · rcases mem_union.1 h with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (E.mem_int.1 h)))
          · obtain ⟨j, hj, q⟩ := mem_tail.1 h
            have : v = u := by rw [up, ← q, show j = p by omega]
            exact Or.inl (this ▸ huC)
        refine rel_iso n hn G E.g0 (fun i => g (i + c)) E.g1 (fun j => E.br (j + 1)) (step _ E.h0) (step _ h3)
          (step _ E.h1) ?_ ?_ ?_ (fun j hj => E.ab (j + 1) (by omega)) (fun v => ?_) edges
        · show G.Adj (E.g0 0) (E.br 1)
          rw [← E.e0]; exact E.ab 0 (by omega)
        · show G.Adj (g (0 + c)) (E.br 1)
          rw [h30, up, p_one, ← wE]
          exact (tl.ab 0 (by omega)).symm
        · show G.Adj (E.g1 0) (E.br (n - 19 + 1))
          rw [← E.e1, show n - 19 + 1 = d - 1 by omega]
          have := E.ab (d - 1) (by omega)
          rw [show d - 1 + 1 = d by omega] at this
          exact this.symm
        · rcases cov' v with h | h | h | ⟨j, hj, q⟩
          · exact Or.inr (Or.inl (ofC v h))
          · exact Or.inl (ofH _ _ h)
          · exact Or.inr (Or.inr (Or.inl (ofH _ _ h)))
          · refine Or.inr (Or.inr (Or.inr ⟨j - 1, by omega, ?_⟩))
            show E.br (j - 1 + 1) = v
            rw [show j - 1 + 1 = j by omega]
            exact q
      rcases e1 with h | h
      · exact side D hD (h ▸ w0)
      · refine side D.rev (D.rev_K.trans hD) ?_
        show w 0 = D.br (d - 1)
        rw [w0, h]
  by_cases h : ∀ x : ℝ, 0 < x → (W G univ x).re < Tri.F n x
  · left
    intro x hx
    have m := main x hx
    have lt := h x hx
    have e : Complex.normSq (W G univ x) = (W G univ x).re ^ 2 := by
      rw [Complex.normSq_apply, m.1]; ring
    rw [e]
    exact pow_lt_pow_left₀ lt m.2.1 two_ne_zero
  · right
    push Not at h
    obtain ⟨x, hx, le⟩ := h
    have m := main x hx
    exact m.2.2.2 (le_antisymm m.2.2.1 le)
end Tri.TriHex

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
theorem lin_nil (n : ℕ) (x : ℝ) : lin [] n x = 0 := rfl
theorem lin_cons0 (x : ℝ) (n : ℕ) (c : ℤ) (l : List ℕ) (k : ℕ) (T : List Term) :
    lin ((c, l, k, 0) :: T) n x = (c : ℝ) * (l.map (S x)).prod * S x (n + 2 - k) + lin T n x := by
  simp only [lin, List.map_cons, List.sum_cons, ev_coef0]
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
def H2_A : List Term := [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((8 : ℤ), [], 12, 0), ((12 : ℤ), [6], 12, 0), ((4 : ℤ), [6, 6], 12, 0), ((1 : ℤ), [12], 12, 0), ((-1 : ℤ), [7, 7], 14, 0)]
def H2_B : List Term := [((8 : ℤ), [], 25, 0), ((16 : ℤ), [6], 25, 0), ((6 : ℤ), [6, 6], 25, 0), ((2 : ℤ), [12], 25, 0)]
set_option maxRecDepth 20000 in
theorem H2_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 686, 1402, 2534]) x * ((lin H2_A) n x ^ 2 + (lin H2_B) n x ^ 2) ≤ ev (wp 1000 [203, 273, 1775, 2367]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin H2_A) (p_lin H2_B) (m := 23) (by omega) (r_lin (m := 23) H2_A (by decide)) (r_lin (m := 23) H2_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H2 (k j n : ℕ) (hn : n + 2 = (2 * k + 17)) (hN : 25 ≤ n + 2) : Beat n (hhA (2 * k + 5) n) (triB 6 6 (2 * k + 5) n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA (2 * k + 5) n x ≤ lin H2_A n x := by
    intro x hx
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * k + 17) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 17)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 12 * S x (2 * k + 5)) ≤ (S x 12 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 12))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 6 * S x (2 * k + 11)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 11)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x 6 * S x (2 * k + 5))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * k + 11) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 11)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 6 * S x (2 * k + 5)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q7 : (S x 6 * (S x 6 * (S x 0 * S x (2 * k + 5)))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 0))))
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 6 * (S x 0 * S x (2 * k + 5))) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q9 : S x (2 * k + 5) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q10 : (S x 0 * S x (2 * k + 5)) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 0))
      try simp only [S0, S2] at *
      linarith
    rw [hhA_eq x (2 * k + 5) n (2 * k + 17) (2 * k + 11) (2 * k + 5) (n - 12) 12 6 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H2_A = [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((8 : ℤ), [], 12, 0), ((12 : ℤ), [6], 12, 0), ((4 : ℤ), [6, 6], 12, 0), ((1 : ℤ), [12], 12, 0), ((-1 : ℤ), [7, 7], 14, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 (2 * k + 5) n x ≤ lin H2_B n x := by
    intro x hx
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x 12 ≤ (S x 12 * S x (n + 2 - 25)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 25)) (by omega) (by omega)) (S_nn hx 12))
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 6 * S x 6) ≤ (S x 6 * (S x 6 * S x (n + 2 - 25))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 25)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q3 : S x 6 ≤ (S x 6 * S x (n + 2 - 25)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 25)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x 6 * S x 0)) ≤ (S x 6 * (S x 6 * S x (n + 2 - 25))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 25)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 0))))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 6 * S x 0) ≤ (S x 6 * S x (n + 2 - 25)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 25)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q6 : S x 0 ≤ S x (n + 2 - 25) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 25)) (by omega) (by omega)) (S_nn hx 0))
      try simp only [S0, S2] at *
      linarith
    have eg : g2 (2 * k + 5) = 2 := g2_odd (by omega)
    rw [hhB_eq x (2 * k + 5) n 12 6 0 (by omega) (by omega) (by omega) (by omega), eg]
    rw [show H2_B = [((8 : ℤ), [], 25, 0), ((16 : ℤ), [6], 25, 0), ((6 : ℤ), [6, 6], 25, 0), ((2 : ℤ), [12], 25, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [203, 273, 1775, 2367] [0, 686, 1402, 2534] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H2_c0 n (by omega) (by omega) x hx)
def H3_A : List Term := [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((4 : ℤ), [], 14, 0), ((4 : ℤ), [6], 14, 0), ((1 : ℤ), [6, 6], 14, 0), ((2 : ℤ), [6, 8], 14, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [8], 14, 0), ((1 : ℤ), [14], 14, 0)]
def H3_B : List Term := [((2 : ℤ), [], 5, 0), ((8 : ℤ), [], 11, 0), ((4 : ℤ), [6], 11, 0), ((8 : ℤ), [], 17, 0), ((8 : ℤ), [6], 17, 0), ((2 : ℤ), [6, 6], 17, 0)]
set_option maxRecDepth 20000 in
theorem H3_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 967, 967]) x * ((lin H3_A) n x ^ 2 + (lin H3_B) n x ^ 2) ≤ ev (wp 1000 [140, 499, 1292]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin H3_A) (p_lin H3_B) (m := 23) (by omega) (r_lin (m := 23) H3_A (by decide)) (r_lin (m := 23) H3_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H3 (k j n : ℕ) (hn : n + 2 = (2 * k + 2 * j + 19)) (hN : 25 ≤ n + 2) : Beat n (hhA (2 * k + 5) n) (triB 6 6 (2 * k + 5) n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA (2 * k + 5) n x ≤ lin H3_A n x := by
    intro x hx
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * k + 2 * j + 19) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 19)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x (2 * k + 5) * S x (2 * j + 14)) ≤ (S x 14 * S x (n + 2 - 14)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 14)) (b := (2 * k + 5)) (c := 14) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 14)) (by omega) (by omega)) (S_nn hx 14))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 6 * S x (2 * k + 2 * j + 13)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 13)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x (2 * k + 5) * S x (2 * j + 8))) ≤ (S x 6 * (S x 8 * S x (n + 2 - 14))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 8)) (b := (2 * k + 5)) (c := 8) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 6))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 8)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * k + 2 * j + 13) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 13)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x (2 * k + 5) * S x (2 * j + 8)) ≤ (S x 8 * S x (n + 2 - 14)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 8)) (b := (2 * k + 5)) (c := 8) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 14)) (by omega) (by omega)) (S_nn hx 8))
      try simp only [S0, S2] at *
      linarith
    have q7 : (S x 6 * (S x 6 * S x (2 * k + 2 * j + 7))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 6 * (S x 6 * (S x (2 * k + 5) * S x (2 * j + 2)))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 14))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 2)) (b := (2 * k + 5)) (c := 2) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 2))))
      try simp only [S0, S2] at *
      linarith
    have q9 : (S x 6 * S x (2 * k + 2 * j + 7)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q10 : (S x 6 * (S x (2 * k + 5) * S x (2 * j + 2))) ≤ (S x 6 * S x (n + 2 - 14)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 2)) (b := (2 * k + 5)) (c := 2) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 6))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 2)))
      try simp only [S0, S2] at *
      linarith
    have q11 : S x (2 * k + 2 * j + 7) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q12 : (S x (2 * k + 5) * S x (2 * j + 2)) ≤ S x (n + 2 - 14) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 2)) (b := (2 * k + 5)) (c := 2) (d := (2 * k + 2 * j + 5)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 5)) (j := (n + 2 - 14)) (by omega) (by omega)) (S_nn hx 2))
      try simp only [S0, S2] at *
      linarith
    rw [hhA_eq x (2 * k + 5) n (2 * k + 2 * j + 19) (2 * k + 2 * j + 13) (2 * k + 2 * j + 7) (n - 12) (2 * j + 14) (2 * j + 8) (2 * j + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H3_A = [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((4 : ℤ), [], 14, 0), ((4 : ℤ), [6], 14, 0), ((1 : ℤ), [6, 6], 14, 0), ((2 : ℤ), [6, 8], 14, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [8], 14, 0), ((1 : ℤ), [14], 14, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 (2 * k + 5) n x ≤ lin H3_B n x := by
    intro x hx
    have ef0 : f2 (2 * k + 5) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * j + 14) ≤ S x (n + 2 - 5) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 14)) (j := (n + 2 - 5)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 6 * S x (2 * j + 8)) ≤ (S x 6 * S x (n + 2 - 11)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 11)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q3 : S x (2 * j + 8) ≤ S x (n + 2 - 11) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 11)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x 6 * S x (2 * j + 2))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 17))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 17)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 6 * S x (2 * j + 2)) ≤ (S x 6 * S x (n + 2 - 17)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 17)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q6 : S x (2 * j + 2) ≤ S x (n + 2 - 17) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 17)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have eg : g2 (2 * k + 5) = 2 := g2_odd (by omega)
    rw [hhB_eq x (2 * k + 5) n (2 * j + 14) (2 * j + 8) (2 * j + 2) (by omega) (by omega) (by omega) (by omega), eg]
    rw [show H3_B = [((2 : ℤ), [], 5, 0), ((8 : ℤ), [], 11, 0), ((4 : ℤ), [6], 11, 0), ((8 : ℤ), [], 17, 0), ((8 : ℤ), [6], 17, 0), ((2 : ℤ), [6, 6], 17, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [140, 499, 1292] [0, 967, 967] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H3_c0 n (by omega) (by omega) x hx)
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def H4_A : List Term := [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((8 : ℤ), [], 12, 0), ((12 : ℤ), [6], 12, 0), ((4 : ℤ), [6, 6], 12, 0), ((1 : ℤ), [12], 12, 0), ((-1 : ℤ), [7, 7], 14, 0), ((8 : ℤ), [], 22, 0), ((16 : ℤ), [6], 22, 0), ((6 : ℤ), [6, 6], 22, 0), ((2 : ℤ), [12], 22, 0)]
def H4_B : List Term := []
set_option maxRecDepth 20000 in
theorem H4_c0 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [383, 1196, 1198, 2391]) x * ((lin H4_A) n x ^ 2 + (lin H4_B) n x ^ 2) ≤ ev (wp 1000 [571, 572, 1982, 2039]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin H4_A) (p_lin H4_B) (m := 20) (by omega) (r_lin (m := 20) H4_A (by decide)) (r_lin (m := 20) H4_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H4 (k j n : ℕ) (hn : n + 2 = (2 * k + 16)) (hN : 22 ≤ n + 2) : Beat n (hhA (2 * k + 4) n) (triB 6 6 (2 * k + 4) n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA (2 * k + 4) n x ≤ lin H4_A n x := by
    intro x hx
    have q1 : S x (2 * k + 16) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 16)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 12 * S x (2 * k + 4)) ≤ (S x 12 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 12))
      try simp only [S0, S2] at *
      linarith
    have q3 : f2 (2 * k + 4) * S x 12 ≤ 2 * (S x 12 * S x (n + 2 - 22)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 22)) (by omega) (by omega)) (S_nn hx 12))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 12) (S_nn hx (n + 2 - 22)))
    have q4 : (S x 6 * S x (2 * k + 10)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 10)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 6 * (S x 6 * S x (2 * k + 4))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q6 : f2 (2 * k + 4) * (S x 6 * S x 6) ≤ 2 * (S x 6 * (S x 6 * S x (n + 2 - 22))) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 22)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 22))))
    have q7 : S x (2 * k + 10) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 10)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 6 * S x (2 * k + 4)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q9 : f2 (2 * k + 4) * S x 6 ≤ 2 * (S x 6 * S x (n + 2 - 22)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 22)) (by omega) (by omega)) (S_nn hx 6))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 22)))
    have q10 : (S x 6 * (S x 6 * (S x 0 * S x (2 * k + 4)))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 0))))
      try simp only [S0, S2] at *
      linarith
    have q11 : f2 (2 * k + 4) * (S x 6 * (S x 6 * S x 0)) ≤ 2 * (S x 6 * (S x 6 * S x (n + 2 - 22))) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 22)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 0))))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 22))))
    have q12 : (S x 6 * (S x 0 * S x (2 * k + 4))) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 0)))
      try simp only [S0, S2] at *
      linarith
    have q13 : f2 (2 * k + 4) * (S x 6 * S x 0) ≤ 2 * (S x 6 * S x (n + 2 - 22)) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 22)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 0)))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 22)))
    have q14 : S x (2 * k + 4) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q15 : (S x 0 * S x (2 * k + 4)) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 0))
      try simp only [S0, S2] at *
      linarith
    have q16 : f2 (2 * k + 4) * S x 0 ≤ 2 * S x (n + 2 - 22) := by
      rcases f2_cases (2 * k + 4) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := 0) (j := (n + 2 - 22)) (by omega) (by omega)) (S_nn hx 0))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 22))
    rw [hhA_eq x (2 * k + 4) n (2 * k + 16) (2 * k + 10) (2 * k + 4) (n - 12) 12 6 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H4_A = [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((8 : ℤ), [], 12, 0), ((12 : ℤ), [6], 12, 0), ((4 : ℤ), [6, 6], 12, 0), ((1 : ℤ), [12], 12, 0), ((-1 : ℤ), [7, 7], 14, 0), ((8 : ℤ), [], 22, 0), ((16 : ℤ), [6], 22, 0), ((6 : ℤ), [6, 6], 22, 0), ((2 : ℤ), [12], 22, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 (2 * k + 4) n x ≤ lin H4_B n x := by
    intro x hx
    have eg : g2 (2 * k + 4) = 0 := g2_even (by omega)
    rw [hhB_eq x (2 * k + 4) n 12 6 0 (by omega) (by omega) (by omega) (by omega), eg, zero_mul]
    rw [show H4_B = [] from rfl, lin_nil]
    all_goals exact le_refl _
  refine beat_of_ineq 1000 [571, 572, 1982, 2039] [383, 1196, 1198, 2391] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H4_c0 n (by omega) (by omega) x hx)
def H5_A : List Term := [((1 : ℤ), [], 0, 0), ((1 : ℤ), [4], 4, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((4 : ℤ), [4], 10, 0), ((2 : ℤ), [4, 6], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [4], 16, 0), ((4 : ℤ), [4, 6], 16, 0), ((1 : ℤ), [4, 6, 6], 16, 0)]
def H5_B : List Term := []
set_option maxRecDepth 20000 in
theorem H5_c0 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [635, 636]) x * ((lin H5_A) n x ^ 2 + (lin H5_B) n x ^ 2) ≤ ev (wp 1000 [281, 988]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin H5_A) (p_lin H5_B) (m := 20) (by omega) (r_lin (m := 20) H5_A (by decide)) (r_lin (m := 20) H5_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H5 (k j n : ℕ) (hn : n + 2 = (2 * j + 18)) (hN : 22 ≤ n + 2) : Beat n (hhA 4 n) (triB 6 6 4 n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA 4 n x ≤ lin H5_A n x := by
    intro x hx
    have ef0 : f2 4 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * j + 18) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 18)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 4 * S x (2 * j + 14)) ≤ (S x 4 * S x (n + 2 - 4)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 14)) (j := (n + 2 - 4)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 6 * S x (2 * j + 12)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 12)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x 4 * S x (2 * j + 8))) ≤ (S x 4 * (S x 6 * S x (n + 2 - 10))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 10)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 12) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 12)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 4 * S x (2 * j + 8)) ≤ (S x 4 * S x (n + 2 - 10)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 10)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q7 : (S x 6 * (S x 6 * S x (2 * j + 6))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 6 * (S x 6 * (S x 4 * S x (2 * j + 2)))) ≤ (S x 4 * (S x 6 * (S x 6 * S x (n + 2 - 16)))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 16)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 4))))
      try simp only [S0, S2] at *
      linarith
    have q9 : (S x 6 * S x (2 * j + 6)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q10 : (S x 6 * (S x 4 * S x (2 * j + 2))) ≤ (S x 4 * (S x 6 * S x (n + 2 - 16))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 16)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q11 : S x (2 * j + 6) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 6)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q12 : (S x 4 * S x (2 * j + 2)) ≤ (S x 4 * S x (n + 2 - 16)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 16)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    rw [hhA_eq x 4 n (2 * j + 18) (2 * j + 12) (2 * j + 6) (n - 12) (2 * j + 14) (2 * j + 8) (2 * j + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H5_A = [((1 : ℤ), [], 0, 0), ((1 : ℤ), [4], 4, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((4 : ℤ), [4], 10, 0), ((2 : ℤ), [4, 6], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [4], 16, 0), ((4 : ℤ), [4, 6], 16, 0), ((1 : ℤ), [4, 6, 6], 16, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 4 n x ≤ lin H5_B n x := by
    intro x hx
    have ef0 : f2 4 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 4 = 0 := g2_even (by omega)
    rw [hhB_eq x 4 n (2 * j + 14) (2 * j + 8) (2 * j + 2) (by omega) (by omega) (by omega) (by omega), eg, zero_mul]
    rw [show H5_B = [] from rfl, lin_nil]
    all_goals exact le_refl _
  refine beat_of_ineq 1000 [281, 988] [635, 636] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H5_c0 n (by omega) (by omega) x hx)
def H6_A : List Term := [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((1 : ℤ), [8], 8, 0), ((2 : ℤ), [], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((4 : ℤ), [], 14, 0), ((4 : ℤ), [6], 14, 0), ((1 : ℤ), [6, 6], 14, 0), ((2 : ℤ), [6, 8], 14, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [8], 14, 0), ((8 : ℤ), [], 16, 0), ((4 : ℤ), [6], 16, 0), ((8 : ℤ), [], 22, 0), ((8 : ℤ), [6], 22, 0), ((2 : ℤ), [6, 6], 22, 0)]
def H6_B : List Term := []
set_option maxRecDepth 20000 in
theorem H6_c0 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [300, 1035, 1035]) x * ((lin H6_A) n x ^ 2 + (lin H6_B) n x ^ 2) ≤ ev (wp 1000 [500, 501, 1366]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin H6_A) (p_lin H6_B) (m := 20) (by omega) (r_lin (m := 20) H6_A (by decide)) (r_lin (m := 20) H6_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H6 (k j n : ℕ) (hn : n + 2 = (2 * k + 2 * j + 22)) (hN : 22 ≤ n + 2) : Beat n (hhA (2 * k + 8) n) (triB 6 6 (2 * k + 8) n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA (2 * k + 8) n x ≤ lin H6_A n x := by
    intro x hx
    have q1 : S x (2 * k + 2 * j + 22) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 22)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x (2 * k + 8) * S x (2 * j + 14)) ≤ (S x 8 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 8)) (b := (2 * j + 14)) (c := 8) (d := (2 * k + 2 * j + 14)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 14)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 8))
      try simp only [S0, S2] at *
      linarith
    have q3 : f2 (2 * k + 8) * S x (2 * j + 14) ≤ 2 * S x (n + 2 - 10) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 14)) (j := (n + 2 - 10)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 10))
    have q4 : (S x 6 * S x (2 * k + 2 * j + 16)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 16)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 6 * (S x (2 * k + 8) * S x (2 * j + 8))) ≤ (S x 6 * (S x 8 * S x (n + 2 - 14))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 8)) (b := (2 * k + 8)) (c := 8) (d := (2 * k + 2 * j + 8)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 6))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 8)))
      try simp only [S0, S2] at *
      linarith
    have q6 : f2 (2 * k + 8) * (S x 6 * S x (2 * j + 8)) ≤ 2 * (S x 6 * S x (n + 2 - 16)) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 16)) (by omega) (by omega)) (S_nn hx 6))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 16)))
    have q7 : S x (2 * k + 2 * j + 16) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 16)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x (2 * k + 8) * S x (2 * j + 8)) ≤ (S x 8 * S x (n + 2 - 14)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 8)) (b := (2 * k + 8)) (c := 8) (d := (2 * k + 2 * j + 8)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 14)) (by omega) (by omega)) (S_nn hx 8))
      try simp only [S0, S2] at *
      linarith
    have q9 : f2 (2 * k + 8) * S x (2 * j + 8) ≤ 2 * S x (n + 2 - 16) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 8)) (j := (n + 2 - 16)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 16))
    have q10 : (S x 6 * (S x 6 * S x (2 * k + 2 * j + 10))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q11 : (S x 6 * (S x 6 * (S x (2 * k + 8) * S x (2 * j + 2)))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 14))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 2)) (b := (2 * k + 8)) (c := 2) (d := (2 * k + 2 * j + 8)) (by omega) (by omega) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 2))))
      try simp only [S0, S2] at *
      linarith
    have q12 : f2 (2 * k + 8) * (S x 6 * (S x 6 * S x (2 * j + 2))) ≤ 2 * (S x 6 * (S x 6 * S x (n + 2 - 22))) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 22)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 22))))
    have q13 : (S x 6 * S x (2 * k + 2 * j + 10)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q14 : (S x 6 * (S x (2 * k + 8) * S x (2 * j + 2))) ≤ (S x 6 * S x (n + 2 - 14)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 2)) (b := (2 * k + 8)) (c := 2) (d := (2 * k + 2 * j + 8)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 6))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 2)))
      try simp only [S0, S2] at *
      linarith
    have q15 : f2 (2 * k + 8) * (S x 6 * S x (2 * j + 2)) ≤ 2 * (S x 6 * S x (n + 2 - 22)) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 22)) (by omega) (by omega)) (S_nn hx 6))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 22)))
    have q16 : S x (2 * k + 2 * j + 10) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q17 : (S x (2 * k + 8) * S x (2 * j + 2)) ≤ S x (n + 2 - 14) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * j + 2)) (b := (2 * k + 8)) (c := 2) (d := (2 * k + 2 * j + 8)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 14)) (by omega) (by omega)) (S_nn hx 2))
      try simp only [S0, S2] at *
      linarith
    have q18 : f2 (2 * k + 8) * S x (2 * j + 2) ≤ 2 * S x (n + 2 - 22) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 2)) (j := (n + 2 - 22)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 22))
    rw [hhA_eq x (2 * k + 8) n (2 * k + 2 * j + 22) (2 * k + 2 * j + 16) (2 * k + 2 * j + 10) (n - 12) (2 * j + 14) (2 * j + 8) (2 * j + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H6_A = [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((1 : ℤ), [8], 8, 0), ((2 : ℤ), [], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((4 : ℤ), [], 14, 0), ((4 : ℤ), [6], 14, 0), ((1 : ℤ), [6, 6], 14, 0), ((2 : ℤ), [6, 8], 14, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [8], 14, 0), ((8 : ℤ), [], 16, 0), ((4 : ℤ), [6], 16, 0), ((8 : ℤ), [], 22, 0), ((8 : ℤ), [6], 22, 0), ((2 : ℤ), [6, 6], 22, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 (2 * k + 8) n x ≤ lin H6_B n x := by
    intro x hx
    have eg : g2 (2 * k + 8) = 0 := g2_even (by omega)
    rw [hhB_eq x (2 * k + 8) n (2 * j + 14) (2 * j + 8) (2 * j + 2) (by omega) (by omega) (by omega) (by omega), eg, zero_mul]
    rw [show H6_B = [] from rfl, lin_nil]
    all_goals exact le_refl _
  refine beat_of_ineq 1000 [500, 501, 1366] [300, 1035, 1035] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H6_c0 n (by omega) (by omega) x hx)
end Tri.Num1

end

section

namespace Tri.Num1
open Bic Tri Tri.TriStep
def H7_A : List Term := [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((1 : ℤ), [8], 8, 0), ((4 : ℤ), [4], 10, 0), ((2 : ℤ), [4, 6], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((4 : ℤ), [], 14, 0), ((4 : ℤ), [6], 14, 0), ((1 : ℤ), [6, 6], 14, 0), ((-1 : ℤ), [7, 7], 14, 0)]
def H7_B : List Term := [((2 : ℤ), [], 3, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [6], 9, 0), ((8 : ℤ), [], 15, 0), ((8 : ℤ), [6], 15, 0), ((2 : ℤ), [6, 6], 15, 0)]
set_option maxRecDepth 20000 in
theorem H7_c0 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [402, 2020, 2799]) x * ((lin H7_A) n x ^ 2 + (lin H7_B) n x ^ 2) ≤ ev (wp 1000 [311, 2454, 2454]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_lin H7_A) (p_lin H7_B) (m := 20) (by omega) (r_lin (m := 20) H7_A (by decide)) (r_lin (m := 20) H7_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H7 (k j n : ℕ) (hn : n + 2 = (2 * k + 2 * j + 16)) (hN : 22 ≤ n + 2) : Beat n (hhA (2 * k + 3) n) (triB 6 6 (2 * k + 3) n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA (2 * k + 3) n x ≤ lin H7_A n x := by
    intro x hx
    have ef0 : f2 (2 * k + 3) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * k + 2 * j + 16) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 16)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x (2 * k + 3) * S x (2 * j + 13)) ≤ (S x 8 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * k + 3)) (b := (2 * j + 13)) (c := 8) (d := (2 * k + 2 * j + 8)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 8)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 8))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 6 * S x (2 * k + 2 * j + 10)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x (2 * k + 3) * S x (2 * j + 7))) ≤ (S x 4 * (S x 6 * S x (n + 2 - 10))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * k + 3)) (b := (2 * j + 7)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 6))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 10)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * k + 2 * j + 10) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 10)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x (2 * k + 3) * S x (2 * j + 7)) ≤ (S x 4 * S x (n + 2 - 10)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * k + 3)) (b := (2 * j + 7)) (c := 4) (d := (2 * k + 2 * j + 6)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 6)) (j := (n + 2 - 10)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q7 : (S x 6 * (S x 6 * S x (2 * k + 2 * j + 4))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 6 * (S x 6 * (S x (2 * k + 3) * S x (2 * j + 1)))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 14))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 1)) (b := (2 * k + 3)) (c := 2) (d := (2 * k + 2 * j + 2)) (by omega) (by omega) (by omega) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 2)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 2))))
      try simp only [S0, S2] at *
      linarith
    have q9 : (S x 6 * S x (2 * k + 2 * j + 4)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q10 : (S x 6 * (S x (2 * k + 3) * S x (2 * j + 1))) ≤ (S x 6 * S x (n + 2 - 14)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 1)) (b := (2 * k + 3)) (c := 2) (d := (2 * k + 2 * j + 2)) (by omega) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 6))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 2)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 2)))
      try simp only [S0, S2] at *
      linarith
    have q11 : S x (2 * k + 2 * j + 4) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 4)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q12 : (S x (2 * k + 3) * S x (2 * j + 1)) ≤ S x (n + 2 - 14) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_odd hx (a := (2 * j + 1)) (b := (2 * k + 3)) (c := 2) (d := (2 * k + 2 * j + 2)) (by omega) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 2)) (j := (n + 2 - 14)) (by omega) (by omega)) (S_nn hx 2))
      try simp only [S0, S2] at *
      linarith
    rw [hhA_eq x (2 * k + 3) n (2 * k + 2 * j + 16) (2 * k + 2 * j + 10) (2 * k + 2 * j + 4) (n - 12) (2 * j + 13) (2 * j + 7) (2 * j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H7_A = [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((1 : ℤ), [8], 8, 0), ((4 : ℤ), [4], 10, 0), ((2 : ℤ), [4, 6], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((4 : ℤ), [], 14, 0), ((4 : ℤ), [6], 14, 0), ((1 : ℤ), [6, 6], 14, 0), ((-1 : ℤ), [7, 7], 14, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 (2 * k + 3) n x ≤ lin H7_B n x := by
    intro x hx
    have ef0 : f2 (2 * k + 3) = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * j + 13) ≤ S x (n + 2 - 3) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 13)) (j := (n + 2 - 3)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 6 * S x (2 * j + 7)) ≤ (S x 6 * S x (n + 2 - 9)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 9)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q3 : S x (2 * j + 7) ≤ S x (n + 2 - 9) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 9)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x 6 * S x (2 * j + 1))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 15))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 15)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 6 * S x (2 * j + 1)) ≤ (S x 6 * S x (n + 2 - 15)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 15)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q6 : S x (2 * j + 1) ≤ S x (n + 2 - 15) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 15)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have eg : g2 (2 * k + 3) = 2 := g2_odd (by omega)
    rw [hhB_eq x (2 * k + 3) n (2 * j + 13) (2 * j + 7) (2 * j + 1) (by omega) (by omega) (by omega) (by omega), eg]
    rw [show H7_B = [((2 : ℤ), [], 3, 0), ((8 : ℤ), [], 9, 0), ((4 : ℤ), [6], 9, 0), ((8 : ℤ), [], 15, 0), ((8 : ℤ), [6], 15, 0), ((2 : ℤ), [6, 6], 15, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  refine beat_of_ineq 1000 [311, 2454, 2454] [402, 2020, 2799] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H7_c0 n (by omega) (by omega) x hx)
def H8_A : List Term := [((1 : ℤ), [], 0, 0), ((1 : ℤ), [4], 4, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((4 : ℤ), [4], 10, 0), ((2 : ℤ), [4, 6], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [4], 16, 0), ((4 : ℤ), [4, 6], 16, 0), ((1 : ℤ), [4, 6, 6], 16, 0)]
def H8_B : List Term := []
set_option maxRecDepth 20000 in
theorem H8_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [635, 636]) x * ((lin H8_A) n x ^ 2 + (lin H8_B) n x ^ 2) ≤ ev (wp 1000 [281, 988]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin H8_A) (p_lin H8_B) (m := 23) (by omega) (r_lin (m := 23) H8_A (by decide)) (r_lin (m := 23) H8_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H8 (k j n : ℕ) (hn : n + 2 = (2 * j + 17)) (hN : 25 ≤ n + 2) : Beat n (hhA 4 n) (triB 6 6 4 n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA 4 n x ≤ lin H8_A n x := by
    intro x hx
    have ef0 : f2 4 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have q1 : S x (2 * j + 17) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 17)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x 4 * S x (2 * j + 13)) ≤ (S x 4 * S x (n + 2 - 4)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 13)) (j := (n + 2 - 4)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q3 : (S x 6 * S x (2 * j + 11)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 11)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q4 : (S x 6 * (S x 4 * S x (2 * j + 7))) ≤ (S x 4 * (S x 6 * S x (n + 2 - 10))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 10)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q5 : S x (2 * j + 11) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 11)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q6 : (S x 4 * S x (2 * j + 7)) ≤ (S x 4 * S x (n + 2 - 10)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 10)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    have q7 : (S x 6 * (S x 6 * S x (2 * j + 5))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x 6 * (S x 6 * (S x 4 * S x (2 * j + 1)))) ≤ (S x 4 * (S x 6 * (S x 6 * S x (n + 2 - 16)))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 16)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 4))))
      try simp only [S0, S2] at *
      linarith
    have q9 : (S x 6 * S x (2 * j + 5)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q10 : (S x 6 * (S x 4 * S x (2 * j + 1))) ≤ (S x 4 * (S x 6 * S x (n + 2 - 16))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 16)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 4)))
      try simp only [S0, S2] at *
      linarith
    have q11 : S x (2 * j + 5) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 5)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q12 : (S x 4 * S x (2 * j + 1)) ≤ (S x 4 * S x (n + 2 - 16)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 16)) (by omega) (by omega)) (S_nn hx 4))
      try simp only [S0, S2] at *
      linarith
    rw [hhA_eq x 4 n (2 * j + 17) (2 * j + 11) (2 * j + 5) (n - 12) (2 * j + 13) (2 * j + 7) (2 * j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H8_A = [((1 : ℤ), [], 0, 0), ((1 : ℤ), [4], 4, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((4 : ℤ), [4], 10, 0), ((2 : ℤ), [4, 6], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [4], 16, 0), ((4 : ℤ), [4, 6], 16, 0), ((1 : ℤ), [4, 6, 6], 16, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, ef0, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 4 n x ≤ lin H8_B n x := by
    intro x hx
    have ef0 : f2 4 = 0 := by
      unfold f2
      rw [if_neg (by omega)]
    have eg : g2 4 = 0 := g2_even (by omega)
    rw [hhB_eq x 4 n (2 * j + 13) (2 * j + 7) (2 * j + 1) (by omega) (by omega) (by omega) (by omega), eg, zero_mul]
    rw [show H8_B = [] from rfl, lin_nil]
    all_goals exact le_refl _
  refine beat_of_ineq 1000 [281, 988] [635, 636] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H8_c0 n (by omega) (by omega) x hx)
def H9_A : List Term := [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((1 : ℤ), [8], 8, 0), ((2 : ℤ), [], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((2 : ℤ), [6, 8], 14, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [8], 14, 0), ((8 : ℤ), [], 16, 0), ((4 : ℤ), [6], 16, 0), ((1 : ℤ), [6, 6, 8], 20, 0), ((4 : ℤ), [6, 8], 20, 0), ((4 : ℤ), [8], 20, 0), ((8 : ℤ), [], 22, 0), ((8 : ℤ), [6], 22, 0), ((2 : ℤ), [6, 6], 22, 0)]
def H9_B : List Term := []
set_option maxRecDepth 20000 in
theorem H9_c0 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [200, 1083, 1083]) x * ((lin H9_A) n x ^ 2 + (lin H9_B) n x ^ 2) ≤ ev (wp 1000 [401, 401, 1562]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_lin H9_A) (p_lin H9_B) (m := 23) (by omega) (r_lin (m := 23) H9_A (by decide)) (r_lin (m := 23) H9_B (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
set_option maxRecDepth 20000 in
theorem H9 (k j n : ℕ) (hn : n + 2 = (2 * k + 2 * j + 21)) (hN : 25 ≤ n + 2) : Beat n (hhA (2 * k + 8) n) (triB 6 6 (2 * k + 8) n) := by
  have dA : ∀ x : ℝ, 0 < x → hhA (2 * k + 8) n x ≤ lin H9_A n x := by
    intro x hx
    have q1 : S x (2 * k + 2 * j + 21) ≤ S x (n + 2 - 0) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 21)) (j := (n + 2 - 0)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q2 : (S x (2 * k + 8) * S x (2 * j + 13)) ≤ (S x 8 * S x (n + 2 - 8)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 8)) (b := (2 * j + 13)) (c := 8) (d := (2 * k + 2 * j + 13)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 13)) (j := (n + 2 - 8)) (by omega) (by omega)) (S_nn hx 8))
      try simp only [S0, S2] at *
      linarith
    have q3 : f2 (2 * k + 8) * S x (2 * j + 13) ≤ 2 * S x (n + 2 - 10) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 13)) (j := (n + 2 - 10)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 10))
    have q4 : (S x 6 * S x (2 * k + 2 * j + 15)) ≤ (S x 6 * S x (n + 2 - 6)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 15)) (j := (n + 2 - 6)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q5 : (S x 6 * (S x (2 * k + 8) * S x (2 * j + 7))) ≤ (S x 6 * (S x 8 * S x (n + 2 - 14))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 8)) (b := (2 * j + 7)) (c := 8) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 6))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 14)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 8)))
      try simp only [S0, S2] at *
      linarith
    have q6 : f2 (2 * k + 8) * (S x 6 * S x (2 * j + 7)) ≤ 2 * (S x 6 * S x (n + 2 - 16)) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 16)) (by omega) (by omega)) (S_nn hx 6))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 16)))
    have q7 : S x (2 * k + 2 * j + 15) ≤ S x (n + 2 - 6) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 15)) (j := (n + 2 - 6)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q8 : (S x (2 * k + 8) * S x (2 * j + 7)) ≤ (S x 8 * S x (n + 2 - 14)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 8)) (b := (2 * j + 7)) (c := 8) (d := (2 * k + 2 * j + 7)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 7)) (j := (n + 2 - 14)) (by omega) (by omega)) (S_nn hx 8))
      try simp only [S0, S2] at *
      linarith
    have q9 : f2 (2 * k + 8) * S x (2 * j + 7) ≤ 2 * S x (n + 2 - 16) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 7)) (j := (n + 2 - 16)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 16))
    have q10 : (S x 6 * (S x 6 * S x (2 * k + 2 * j + 9))) ≤ (S x 6 * (S x 6 * S x (n + 2 - 12))) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 9)) (j := (n + 2 - 12)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      try simp only [S0, S2] at *
      linarith
    have q11 : (S x 6 * (S x 6 * (S x (2 * k + 8) * S x (2 * j + 1)))) ≤ (S x 6 * (S x 6 * (S x 8 * S x (n + 2 - 20)))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 8)) (b := (2 * j + 1)) (c := 8) (d := (2 * k + 2 * j + 1)) (by omega) (by omega) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 1)) (j := (n + 2 - 20)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx 8))))
      try simp only [S0, S2] at *
      linarith
    have q12 : f2 (2 * k + 8) * (S x 6 * (S x 6 * S x (2 * j + 1))) ≤ 2 * (S x 6 * (S x 6 * S x (n + 2 - 22))) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 22)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 6)))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 22))))
    have q13 : (S x 6 * S x (2 * k + 2 * j + 9)) ≤ (S x 6 * S x (n + 2 - 12)) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 9)) (j := (n + 2 - 12)) (by omega) (by omega)) (S_nn hx 6))
      try simp only [S0, S2] at *
      linarith
    have q14 : (S x 6 * (S x (2 * k + 8) * S x (2 * j + 1))) ≤ (S x 6 * (S x 8 * S x (n + 2 - 20))) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 8)) (b := (2 * j + 1)) (c := 8) (d := (2 * k + 2 * j + 1)) (by omega) (by omega) (by omega) (by omega)) (S_nn hx 6))
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 1)) (j := (n + 2 - 20)) (by omega) (by omega)) (mul_nonneg (S_nn hx 6) (S_nn hx 8)))
      try simp only [S0, S2] at *
      linarith
    have q15 : f2 (2 * k + 8) * (S x 6 * S x (2 * j + 1)) ≤ 2 * (S x 6 * S x (n + 2 - 22)) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 22)) (by omega) (by omega)) (S_nn hx 6))
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (S_nn hx 6) (S_nn hx (n + 2 - 22)))
    have q16 : S x (2 * k + 2 * j + 9) ≤ S x (n + 2 - 12) := by
      have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 9)) (j := (n + 2 - 12)) (by omega) (by omega)) zero_le_one)
      try simp only [S0, S2] at *
      linarith
    have q17 : (S x (2 * k + 8) * S x (2 * j + 1)) ≤ (S x 8 * S x (n + 2 - 20)) := by
      have s0 := (mul_le_mul_of_nonneg_right (mle_even hx (a := (2 * k + 8)) (b := (2 * j + 1)) (c := 8) (d := (2 * k + 2 * j + 1)) (by omega) (by omega) (by omega) (by omega)) zero_le_one)
      have s1 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * k + 2 * j + 1)) (j := (n + 2 - 20)) (by omega) (by omega)) (S_nn hx 8))
      try simp only [S0, S2] at *
      linarith
    have q18 : f2 (2 * k + 8) * S x (2 * j + 1) ≤ 2 * S x (n + 2 - 22) := by
      rcases f2_cases (2 * k + 8) with ⟨hm4, ef⟩ | ef
      · rw [ef]
        have s0 := (mul_le_mul_of_nonneg_right (S_mono hx (i := (2 * j + 1)) (j := (n + 2 - 22)) (by omega) (by omega)) zero_le_one)
        try simp only [S0, S2] at *
        linarith
      · rw [ef, zero_mul]
        exact mul_nonneg (by norm_num) (S_nn hx (n + 2 - 22))
    rw [hhA_eq x (2 * k + 8) n (2 * k + 2 * j + 21) (2 * k + 2 * j + 15) (2 * k + 2 * j + 9) (n - 12) (2 * j + 13) (2 * j + 7) (2 * j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show H9_A = [((1 : ℤ), [], 0, 0), ((4 : ℤ), [], 6, 0), ((2 : ℤ), [6], 6, 0), ((1 : ℤ), [8], 8, 0), ((2 : ℤ), [], 10, 0), ((4 : ℤ), [], 12, 0), ((4 : ℤ), [6], 12, 0), ((1 : ℤ), [6, 6], 12, 0), ((2 : ℤ), [6, 8], 14, 0), ((-1 : ℤ), [7, 7], 14, 0), ((4 : ℤ), [8], 14, 0), ((8 : ℤ), [], 16, 0), ((4 : ℤ), [6], 16, 0), ((1 : ℤ), [6, 6, 8], 20, 0), ((4 : ℤ), [6, 8], 20, 0), ((4 : ℤ), [8], 20, 0), ((8 : ℤ), [], 22, 0), ((8 : ℤ), [6], 22, 0), ((2 : ℤ), [6, 6], 22, 0)] from rfl, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_cons0, lin_nil]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast at *
    try simp only [zp, S0, S1, S2, S3] at *
    all_goals linarith
  have dB : ∀ x : ℝ, 0 < x → triB 6 6 (2 * k + 8) n x ≤ lin H9_B n x := by
    intro x hx
    have eg : g2 (2 * k + 8) = 0 := g2_even (by omega)
    rw [hhB_eq x (2 * k + 8) n (2 * j + 13) (2 * j + 7) (2 * j + 1) (by omega) (by omega) (by omega) (by omega), eg, zero_mul]
    rw [show H9_B = [] from rfl, lin_nil]
    all_goals exact le_refl _
  refine beat_of_ineq 1000 [401, 401, 1562] [200, 1083, 1083] (by norm_num) rfl (by decide) (fun x hx => ?_)
  exact mono_ineq (wp_nn hx _ _) (hhA_nn hx (by omega) (by omega)) (hhB_nn hx (by omega)) (dA x hx) (dB x hx)
    (H9_c0 n (by omega) (by omega) x hx)
end Tri.Num1

end

section

namespace Tri.Num1
open Tri
theorem nhh : NHH := by
  intro n m hR h3 h6 hm
  have hn : 20 ≤ n := by unfold Rg at hR; omega
  have hodd : n % 2 = 1 → 23 ≤ n := by unfold Rg at hR; omega
  obtain ⟨e, he⟩ : ∃ e, n + 2 = 12 + m + e := ⟨n + 2 - 12 - m, by omega⟩
  have case00 : n % 2 = 0 → m % 2 = 0 → Beat n (hhA m n) (triB 6 6 m n) := by
    intro hnp hmp
    by_cases c1 : 4 ≤ m ∧ e = 0
    · have h := H4 ((m - 4) / 2) 0 n (by omega) (by omega)
      rw [show 2 * ((m - 4) / 2) + 4 = m by omega] at h
      exact h
    by_cases c2 : m = 4 ∧ 2 ≤ e
    · have h := H5 0 ((e - 2) / 2) n (by omega) (by omega)
      obtain rfl : m = 4 := by omega
      exact h
    by_cases c3 : 8 ≤ m ∧ 2 ≤ e
    · have h := H6 ((m - 8) / 2) ((e - 2) / 2) n (by omega) (by omega)
      rw [show 2 * ((m - 8) / 2) + 8 = m by omega] at h
      exact h
    exact absurd h3 (by omega)
  have case01 : n % 2 = 0 → m % 2 = 1 → Beat n (hhA m n) (triB 6 6 m n) := by
    intro hnp hmp
    by_cases c1 : 3 ≤ m ∧ 1 ≤ e
    · have h := H7 ((m - 3) / 2) ((e - 1) / 2) n (by omega) (by omega)
      rw [show 2 * ((m - 3) / 2) + 3 = m by omega] at h
      exact h
    exact absurd h3 (by omega)
  have case10 : n % 2 = 1 → m % 2 = 0 → Beat n (hhA m n) (triB 6 6 m n) := by
    intro hnp hmp
    by_cases c1 : m = 4 ∧ 1 ≤ e
    · have h := H8 0 ((e - 1) / 2) n (by omega) (by omega)
      obtain rfl : m = 4 := by omega
      exact h
    by_cases c2 : 8 ≤ m ∧ 1 ≤ e
    · have h := H9 ((m - 8) / 2) ((e - 1) / 2) n (by omega) (by omega)
      rw [show 2 * ((m - 8) / 2) + 8 = m by omega] at h
      exact h
    exact absurd h3 (by omega)
  have case11 : n % 2 = 1 → m % 2 = 1 → Beat n (hhA m n) (triB 6 6 m n) := by
    intro hnp hmp
    by_cases c1 : m = 3 ∧ 0 ≤ e
    · have h := H1 0 ((e - 0) / 2) n (by omega) (by omega)
      obtain rfl : m = 3 := by omega
      exact h
    by_cases c2 : 5 ≤ m ∧ e = 0
    · have h := H2 ((m - 5) / 2) 0 n (by omega) (by omega)
      rw [show 2 * ((m - 5) / 2) + 5 = m by omega] at h
      exact h
    by_cases c3 : 5 ≤ m ∧ 2 ≤ e
    · have h := H3 ((m - 5) / 2) ((e - 2) / 2) n (by omega) (by omega)
      rw [show 2 * ((m - 5) / 2) + 5 = m by omega] at h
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
theorem OMA.solution : OMA.R_tricyclic_graph_maximal_energy_R1_H4_R1.H2 := by
  intro n hn G Ch Pl E S F D B R' r s t hr hs ht h6
  have hCh : ∀ v m k s t, Ch v m k s t = Chain k s t := fun v m k s t => chain_eq v m k s t
  have hS : S = fun x m => Bic.S x m := funext fun x => funext fun m => congrArg Prod.fst (S_pair x m)
  have hF : ∀ x, F x = Tri.F n x := fun x => by simp only [F, hS, Tri.F]
  have h20 : 20 ≤ n := by omega
  have main : ∀ K0 : Finset (Fin n), IsTwo G K0 r s → TwoEmb G K0 r s → E K0 t → R' := by
    intro K0 hK hKe he
    obtain ⟨C, R, u, hCe, hE, hP⟩ := attach G Ch hCh Pl (fun _ _ h => peel_of h) K0 t ht he
    obtain ⟨-, hc⟩ := card_end hE
    obtain ⟨-, -, hrs, -, -⟩ := id hK
    by_cases all : r = 6 ∧ s = 6 ∧ t = 6
    · obtain ⟨rfl, rfl, rfl⟩ := all
      rcases Tri.TriHex.l666 n G C R K0 u h20 hE hK hP hCe hKe with h | h
      · refine Or.inl (Or.inl fun x hx => ?_)
        show (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det < F x ^ 2
        rw [det_W, hF]
        exact h x hx
      · refine Or.inr ?_
        rw [OMA.R_tricyclic_graph_maximal_energy_R1.p_eq]
        exact h
    obtain ⟨m, hm, hm6⟩ : ∃ m, Pair 6 m r s t ∧ m ≠ 6 := by
      rcases h6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨t, Or.inl ⟨a, b, rfl⟩, by omega⟩
      · exact ⟨s, Or.inr (Or.inl ⟨a, rfl, b⟩), by omega⟩
      · exact ⟨r, Or.inr (Or.inr ⟨rfl, a, b⟩), by omega⟩
    have hm' : 3 ≤ m ∧ m + 12 ≤ n + 2 := by
      unfold Tri.Pair at hm
      omega
    have L := Tri.TriLoss.lHH (Fin n) G C R K0 univ u r s t m hm hm6 hE hK hP
    simp only [card_univ, Fintype.card_fin] at L
    exact Or.inl (toB G F hF (Tri.Num1.nhh n m hn hm'.1 hm6 hm'.2) L)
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
