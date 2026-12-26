import OMAReductions.R_tricyclic_graph_maximal_energy_R1_H4_R1
import Mathlib

/-!
Step H3 of the reduction R1.H4.R1 of `tricyclic-graph-maximal-energy`.

Two cycles of lengths r, s (figure-eight or dumbbell) with a third one of length t hung on them, when no two of
r, s, t are both 3 or both 6. Trees keep |Re W| and |Im W| below explicit comparators (W = det (x + i A)), and
integer certificates show that the comparators are below the value at P_n^{6,6,6}, possibly with a weight.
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
def exB : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, n, x => fibc x 2 (4 * x) (n - 4)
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
def ITwoN : Prop := ∀ n r s, 14 ≤ n → n % 2 = 0 → 3 ≤ r → r ≤ s → r + s ≤ n + 1 → (r % 2 = 1 ∨ s % 2 = 1) → ¬(r = 3 ∧ s = 3) →
  ∀ x : ℝ, 0 < x → twA r s n x ^ 2 + twB r s n x ^ 2 < F n x ^ 2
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
def F (n : ℕ) (x : ℝ) : ℝ :=
  S x (n + 2) + 3 * (S x 6 + 2) * S x (n - 4) + 3 * (S x 6 + 2) ^ 2 * S x (n - 10) + (S x 6 + 2) ^ 3 * S x (n - 16)
    - S x 7 ^ 2 * (S x (n - 12) + (S x 6 + 2) * S x (n - 18))
def cA (A B : ℕ → ℝ → ℝ) (t n : ℕ) (x : ℝ) : ℝ := A n x + zp x t * A (n - t) x + g2 t * B (n - t) x
def cB (A B : ℕ → ℝ → ℝ) (t n : ℕ) (x : ℝ) : ℝ := B n x + zp x t * B (n - t) x + g2 t * A (n - t) x
def triA (r s t : ℕ) : ℕ → ℝ → ℝ := cA (twA r s) (twB r s) t
def triB (r s t : ℕ) : ℕ → ℝ → ℝ := cB (twA r s) (twB r s) t
def exU : ℕ → ℕ → ℕ → ℝ → ℝ
  | 1, 2, 2, x => x ^ 3 + 3 * x
  | 1, 5, 5, x => x ^ 9 + 9 * x ^ 7 + 26 * x ^ 5 + 29 * x ^ 3 + 11 * x
  | 2, 2, 4, x => x ^ 6 + 6 * x ^ 4 + 9 * x ^ 2 + 4
  | 2, 4, 4, x => x ^ 8 + 8 * x ^ 6 + 20 * x ^ 4 + 16 * x ^ 2 + 4
  | 3, 3, 3, x => x ^ 7 + 7 * x ^ 5 + 13 * x ^ 3 + 7 * x
  | _, _, _, _ => 0
def eA (a b c n : ℕ) (x : ℝ) : ℝ := if n + 2 = a + b + c then exU a b c x else exA a b c n x
def eB (a b c n : ℕ) (x : ℝ) : ℝ := if n + 2 = a + b + c then g2 (a + b) else exB a b c n x
def Beat (n : ℕ) (A B : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → A x ^ 2 + B x ^ 2 < F n x ^ 2) ∨
  ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
    ∀ x : ℝ, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * (A x ^ 2 + B x ^ 2) ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F n x ^ 2
def Rg (n : ℕ) : Prop := n = 20 ∨ 22 ≤ n
def Pair (a m r s t : ℕ) : Prop := (r = a ∧ s = a ∧ t = m) ∨ (r = a ∧ s = m ∧ t = a) ∨ (r = m ∧ s = a ∧ t = a)
def LTri : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (C R K0 T : Finset V) (u : V) (r s t : ℕ),
  EndCyc G C R K0 u t → IsTwo G K0 r s → Peel G (C ∪ R) T → ∀ x : ℝ, 0 < x →
    |(W G T x).re| ≤ triA r s t T.card x ∧ |(W G T x).im| ≤ triB r s t T.card x
def NTri : Prop := ∀ n r s t, Rg n → 3 ≤ r → 3 ≤ s → 3 ≤ t → r + s + t ≤ n + 2 → (∀ m, ¬ Pair 3 m r s t) → (∀ m, ¬ Pair 6 m r s t) →
  Beat n (triA r s t n) (triB r s t n)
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
def Rec (x : ℝ) (m : ℕ) (f : ℕ → ℝ) : Prop := ∀ j, m ≤ j → f (j + 2) = x * f (j + 1) + f j
def Dq (p q : ℝ) (f a b c : ℕ → ℝ) (i j : ℕ) : ℝ := p * (f i * f j) - q * (a i * a j + b i * b j + c i * c j)
theorem cone {x p q : ℝ} (hx : 0 < x) {m : ℕ} {f a b c : ℕ → ℝ} (hf : Rec x m f) (ha : Rec x m a) (hb : Rec x m b)
    (hc : Rec x m c) (h0 : 0 ≤ Dq p q f a b c (m + 1) (m + 1)) (h1 : 0 ≤ Dq p q f a b c (m + 1) m)
    (h2 : 0 ≤ Dq p q f a b c (m + 1) (m + 1) + Dq p q f a b c m m) (j : ℕ) :
    0 ≤ Dq p q f a b c (m + 1 + 2 * j) (m + 1 + 2 * j) ∧
      (0 < Dq p q f a b c (m + 1) (m + 1) → 0 < Dq p q f a b c (m + 1 + 2 * j) (m + 1 + 2 * j)) := by
  have step : ∀ k, m ≤ k →
      Dq p q f a b c (k + 3) (k + 3) = (x ^ 2 + 1) ^ 2 * Dq p q f a b c (k + 1) (k + 1)
        + 2 * x * (x ^ 2 + 1) * Dq p q f a b c (k + 1) k + x ^ 2 * Dq p q f a b c k k ∧
      Dq p q f a b c (k + 3) (k + 2) = x * (x ^ 2 + 1) * Dq p q f a b c (k + 1) (k + 1)
        + (2 * x ^ 2 + 1) * Dq p q f a b c (k + 1) k + x * Dq p q f a b c k k ∧
      Dq p q f a b c (k + 2) (k + 2) = x ^ 2 * Dq p q f a b c (k + 1) (k + 1)
        + 2 * x * Dq p q f a b c (k + 1) k + Dq p q f a b c k k := by
    intro k hk
    have e : ∀ g : ℕ → ℝ, Rec x m g → g (k + 2) = x * g (k + 1) + g k ∧ g (k + 3) = x * (x * g (k + 1) + g k) + g (k + 1) :=
      fun g hg => ⟨hg k hk, by rw [hg (k + 1) (by omega), hg k hk]⟩
    simp only [Dq, (e f hf).1, (e f hf).2, (e a ha).1, (e a ha).2, (e b hb).1, (e b hb).2, (e c hc).1, (e c hc).2]
    refine ⟨by ring, by ring, by ring⟩
  have key : ∀ j, 0 ≤ Dq p q f a b c (m + 2 * j + 1) (m + 2 * j + 1) ∧ 0 ≤ Dq p q f a b c (m + 2 * j + 1) (m + 2 * j) ∧
      0 ≤ Dq p q f a b c (m + 2 * j + 1) (m + 2 * j + 1) + Dq p q f a b c (m + 2 * j) (m + 2 * j) ∧
      (0 < Dq p q f a b c (m + 1) (m + 1) → 0 < Dq p q f a b c (m + 2 * j + 1) (m + 2 * j + 1)) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1, h2, id⟩
    | succ j ih =>
      obtain ⟨i0, i1, i2, i3⟩ := ih
      obtain ⟨s0, s1, s2⟩ := step (m + 2 * j) (by omega)
      rw [show m + 2 * (j + 1) + 1 = m + 2 * j + 3 by ring, show m + 2 * (j + 1) = m + 2 * j + 2 by ring, s0, s1, s2]
      generalize Dq p q f a b c (m + 2 * j + 1) (m + 2 * j + 1) = u at *
      generalize Dq p q f a b c (m + 2 * j + 1) (m + 2 * j) = v at *
      generalize Dq p q f a b c (m + 2 * j) (m + 2 * j) = w at *
      have e0 : (x ^ 2 + 1) ^ 2 * u + 2 * x * (x ^ 2 + 1) * v + x ^ 2 * w
          = (x ^ 4 + x ^ 2 + 1) * u + 2 * x * (x ^ 2 + 1) * v + x ^ 2 * (u + w) := by ring
      have e1 : x * (x ^ 2 + 1) * u + (2 * x ^ 2 + 1) * v + x * w = x ^ 3 * u + (2 * x ^ 2 + 1) * v + x * (u + w) := by ring
      have e2 : (x ^ 2 + 1) ^ 2 * u + 2 * x * (x ^ 2 + 1) * v + x ^ 2 * w + (x ^ 2 * u + 2 * x * v + w)
          = (x ^ 4 + 2 * x ^ 2) * u + (2 * x * (x ^ 2 + 1) + 2 * x) * v + (x ^ 2 + 1) * (u + w) := by ring
      refine ⟨by rw [e0]; positivity, by rw [e1]; positivity, by rw [e2]; positivity, fun hp => ?_⟩
      have := i3 hp
      rw [e0]; positivity
  have := key j
  rw [show m + 1 + 2 * j = m + 2 * j + 1 by ring]
  exact ⟨this.1, this.2.2.2⟩
theorem cone_le {x p q : ℝ} (hx : 0 < x) {m : ℕ} {f a b c : ℕ → ℝ} (hf : Rec x m f) (ha : Rec x m a) (hb : Rec x m b)
    (hc : Rec x m c) (h0 : 0 ≤ Dq p q f a b c (m + 1) (m + 1)) (h1 : 0 ≤ Dq p q f a b c (m + 1) m)
    (h2 : 0 ≤ Dq p q f a b c (m + 1) (m + 1) + Dq p q f a b c m m) (n : ℕ) (hn : m + 1 ≤ n) (hp : n % 2 = (m + 1) % 2) :
    q * (a n ^ 2 + b n ^ 2 + c n ^ 2) ≤ p * f n ^ 2 ∧
      (0 < Dq p q f a b c (m + 1) (m + 1) → q * (a n ^ 2 + b n ^ 2 + c n ^ 2) < p * f n ^ 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + 2 * j := ⟨(n - (m + 1)) / 2, by omega⟩
  have h := cone hx hf ha hb hc h0 h1 h2 j
  generalize m + 1 + 2 * j = k at h
  have e : Dq p q f a b c k k = p * f k ^ 2 - q * (a k ^ 2 + b k ^ 2 + c k ^ 2) := by simp only [Dq]; ring
  rw [e] at h
  exact ⟨by linarith [h.1], fun hp => by linarith [h.2 hp]⟩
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
theorem Rec_zero (x : ℝ) (m : ℕ) : Rec x m (fun _ => 0) := fun j _ => by simp
theorem Rec_F (x : ℝ) {m : ℕ} (h : 10 ≤ m) : Rec x m (fun n => F n x) := by
  unfold F
  exact ((Rec_S' x m 2).add ((Rec_S x (by omega : 4 ≤ m)).mul _)).add ((Rec_S x h).mul _)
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
theorem S_mul {x : ℝ} (hx : 0 < x) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : S x i * S x j ≤ S x (i + j - 2) := by
  have h1 : S x 1 = 0 := by simp [S]
  by_cases hi1 : i = 1
  · rw [hi1, h1, zero_mul]; exact S_nn hx _
  by_cases hj1 : j = 1
  · rw [hj1, h1, mul_zero]; exact S_nn hx _
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 2 := ⟨j - 2, by omega⟩
  rw [show p + 2 + (q + 2) - 2 = p + q + 2 by omega, S_add]
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  linarith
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
theorem h0_nn (r : ℕ) : 0 ≤ h0 r := by unfold h0; split_ifs <;> norm_num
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
end
end Tri.TriCut

end

section

namespace Tri.TriLeaf
open Bic Finset
open Bic.BicLeaf
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
inductive RPeel (u : V) (C : Finset V) : Finset V → Prop
  | base : RPeel u C C
  | add {T : Finset V} (w : V) : RPeel u C T → w ∉ T → (∀ a ∈ T, ∀ b ∈ T, G.Adj w a → G.Adj w b → a = b) →
      ¬ G.Adj w u → RPeel u C (insert w T)
theorem rpeel_peel {u : V} {C X : Finset V} (h : RPeel G u C X) : Peel G C X := by
  induction h with
  | base => exact Peel.base
  | add w _ hw hn _ ih => exact Peel.add w ih hw hn
theorem rpeel_sub {u : V} {C T : Finset V} (h : RPeel G u C T) : ∀ U ⊆ T, C ⊆ U → RPeel G u C U := by
  induction h with
  | base =>
    intro U hU hC
    rw [Subset.antisymm hU hC]
    exact RPeel.base
  | @add T w hP hw hn hu ih =>
    intro U hU hC
    have hsub : U.erase w ⊆ T := subset_insert_iff.1 hU
    have hwC : w ∉ C := fun k => hw (BicLeaf.peel_sub (rpeel_peel G hP) k)
    have hC' : C ⊆ U.erase w := subset_erase.2 ⟨hC, hwC⟩
    by_cases hwU : w ∈ U
    · have := RPeel.add (G := G) (u := u) (C := C) w (ih _ hsub hC') (notMem_erase w U)
        (fun a ha b hb => hn a (hsub ha) b (hsub hb)) hu
      rwa [insert_erase hwU] at this
    · rw [erase_eq_of_notMem hwU] at hsub
      exact ih U hsub hC
theorem split {C R T : Finset V} {u : V} (hCR : C ∩ R = {u})
    (he : ∀ a ∈ C, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) (h : Peel G (C ∪ R) T) :
    ∃ X Y, T = X ∪ Y ∧ X ∩ Y = {u} ∧ (∀ a ∈ X, ∀ b ∈ Y, G.Adj a b → a = u ∨ b = u) ∧ RPeel G u C X ∧ Peel G R Y := by
  induction h with
  | base => exact ⟨C, R, rfl, hCR, he, RPeel.base, Peel.base⟩
  | @add T w _ hw hn ih =>
    obtain ⟨X, Y, rfl, hI, hE, hX, hY⟩ := ih
    have huI : u ∈ X ∩ Y := by rw [hI]; exact mem_singleton_self u
    have huX := (mem_inter.1 huI).1
    have huY := (mem_inter.1 huI).2
    have hwX : w ∉ X := fun k => hw (mem_union_left _ k)
    have hwY : w ∉ Y := fun k => hw (mem_union_right _ k)
    have hwu : w ≠ u := fun k => hwX (k ▸ huX)
    by_cases hz : ∃ z ∈ X, z ≠ u ∧ G.Adj w z
    · obtain ⟨z, hzX, hzu, hwz⟩ := hz
      have hnu : ¬ G.Adj w u := fun k =>
        hzu (hn z (mem_union_left _ hzX) u (mem_union_left _ huX) hwz k)
      refine ⟨insert w X, Y, (insert_union w X Y).symm, ?_, ?_, ?_, hY⟩
      · rw [insert_inter_of_notMem hwY, hI]
      · intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha
        · refine Or.inr ?_
          have hbz : b = z := hn b (mem_union_right _ hb) z (mem_union_left _ hzX) hab hwz
          have : z ∈ X ∩ Y := mem_inter.2 ⟨hzX, hbz ▸ hb⟩
          rw [hI] at this
          exact absurd (mem_singleton.1 this) hzu
        · exact hE a ha b hb hab
      · exact RPeel.add w hX hwX (fun a ha b hb => hn a (mem_union_left _ ha) b (mem_union_left _ hb)) hnu
    · refine ⟨X, insert w Y, (union_insert w X Y).symm, ?_, ?_, hX, ?_⟩
      · rw [inter_insert_of_notMem hwX, hI]
      · intro a ha b hb hab
        rcases mem_insert.1 hb with rfl | hb
        · by_cases hau : a = u
          · exact Or.inl hau
          · exact absurd ⟨a, ha, hau, hab.symm⟩ hz
        · exact hE a ha b hb hab
      · exact Peel.add w hY hwY (fun a ha b hb => hn a (mem_union_right _ ha) b (mem_union_right _ hb))
theorem forest_real (x : ℝ) (hx : 0 < x) (U : Finset V) (h : Peel G ∅ U) :
    W G U x = ((W G U x).re : ℂ) ∧ 0 ≤ (W G U x).re ∧ (W G U x).re ≤ S x (U.card + 2) := by
  have F := BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx U h
  refine ⟨?_, F.1, F.2.1⟩
  apply Complex.ext
  · simp
  · simp [F.2.2]
theorem sub_forest {U T : Finset V} (h : Peel G ∅ T) (hU : U ⊆ T) : Peel G ∅ U := by
  have := BicW.peelSub G h U hU
  rwa [empty_inter] at this
theorem froot (x : ℝ) (hx : 0 < x) (u : V) : ∀ (n : ℕ) (U : Finset V), U.card = n → Peel G ∅ U → u ∈ U →
    x * (W G (U.erase u) x).re ≤ (W G U x).re := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hn hP hu
    cases hP with
    | base => simp at hu
    | @add T w hT hw huniq =>
      have hcard : (insert w T).card = T.card + 1 := card_insert_of_notMem hw
      have nn : ∀ A : Finset V, A ⊆ T → 0 ≤ (W G A x).re := fun A hA =>
        (forest_real G x hx A (sub_forest G hT hA)).2.1
      have rec1 : ∀ z ∈ T, G.Adj w z → W G (insert w T) x = x * W G T x + W G (T.erase z) x := fun z hz h =>
        BicW.leaf G T w z x hw hz h (fun a ha haw => huniq a ha z hz haw h)
      have rec0 : (∀ z ∈ T, ¬ G.Adj w z) → W G (insert w T) x = x * W G T x := fun h =>
        BicW.isol G T w x hw h
      by_cases hwu : w = u
      · subst hwu
        rw [erase_insert hw]
        by_cases hz : ∃ z ∈ T, G.Adj w z
        · obtain ⟨z, hz, h⟩ := hz
          rw [rec1 z hz h]
          simp
          exact nn _ (erase_subset _ _)
        · rw [rec0 (fun y hy h => hz ⟨y, hy, h⟩)]
          simp
      have huT : u ∈ T := (mem_insert.1 hu).resolve_left (Ne.symm hwu)
      have iT := ih _ (by omega) T rfl hT huT
      rw [erase_insert_of_ne hwu]
      have hwT : w ∉ T.erase u := fun k => hw (mem_of_mem_erase k)
      by_cases hz : ∃ z ∈ T, G.Adj w z
      swap
      · rw [rec0 (fun z hz' h => hz ⟨z, hz', h⟩),
          BicW.isol G (T.erase u) w x hwT (fun a ha h => hz ⟨a, mem_of_mem_erase ha, h⟩)]
        simp
        exact mul_le_mul_of_nonneg_left iT hx.le
      obtain ⟨z, hz, h⟩ := hz
      rw [rec1 z hz h]
      by_cases hzu : z = u
      · subst hzu
        rw [BicW.isol G (T.erase z) w x hwT (fun a ha haw =>
          ne_of_mem_erase ha (huniq a (mem_of_mem_erase ha) z hz haw h))]
        simp
        have a := mul_le_mul_of_nonneg_left iT hx.le
        have b := nn _ (erase_subset z T)
        linarith
      rw [BicW.leaf G (T.erase u) w z x hwT (mem_erase.2 ⟨hzu, hz⟩) h
        (fun a ha haw => huniq a (mem_of_mem_erase ha) z hz haw h)]
      simp
      have hlt : (T.erase z).card < n := by
        have := card_erase_add_one hz
        omega
      have i2 := ih _ hlt (T.erase z) rfl (sub_forest G hT (erase_subset _ _)) (mem_erase.2 ⟨Ne.symm hzu, huT⟩)
      rw [erase_right_comm] at i2
      have a := mul_le_mul_of_nonneg_left iT hx.le
      linarith
theorem xpart (x : ℝ) (hx : 0 < x) {C : Finset V} {u : V} {t : ℕ} (hC : IsCyc G C t) (hu : u ∈ C) :
    ∀ (n : ℕ) (X : Finset V), X.card = n → RPeel G u C X → ∃ zf : ℝ,
      W G X x = zf + x * W G (X.erase u) x + 2 * om t * W G (X \ C) x ∧
      h0 t * (W G (X \ C) x).re ≤ zf ∧
      zf + x * (W G (X.erase u) x).re ≤ S x (n + 2) + S x t * S x (n + 2 - t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hn hX
    have ht : 3 ≤ t := hC.1
    cases hX with
    | base =>
      have hnt : n = t := by rw [← hn, hC.2.1]
      subst hnt
      refine ⟨2 * S x n, ?_, ?_, ?_⟩
      · rw [sdiff_self, bot_eq_empty, TriCut.W_empty, hC.2.2.1 x hx, TriCut.cyc_path G C n hC u hu x hx, zc, S_rec]
        push_cast
        ring
      · rw [sdiff_self, bot_eq_empty, TriCut.W_empty, Complex.one_re, mul_one]
        unfold h0
        split_ifs with h
        · have := S_even hx (n / 2)
          rw [show 2 * (n / 2) = n by omega] at this
          linarith
        · have := S_nn hx n
          linarith
      · rw [TriCut.cyc_path G C n hC u hu x hx, Complex.ofReal_re, show n + 2 - n = 2 by omega, S_two, S_rec x n]
        linarith
    | @add T w hT hw huniq hnu =>
      have hcard : (insert w T).card = T.card + 1 := card_insert_of_notMem hw
      have hCT : C ⊆ T := BicLeaf.peel_sub (rpeel_peel G hT)
      have htT : t ≤ T.card := hC.2.1 ▸ card_le_card hCT
      have huT : u ∈ T := hCT hu
      have hwu : w ≠ u := fun k => hw (k ▸ huT)
      have hwC : w ∉ C := fun k => hw (hCT k)
      have hn1 : n = T.card + 1 := by omega
      obtain ⟨zf, e, l, up⟩ := ih T.card (by omega) T rfl hT
      have hwTu : w ∉ T.erase u := fun k => hw (mem_of_mem_erase k)
      have hwTC : w ∉ T \ C := fun k => hw (mem_sdiff.1 k).1
      rw [erase_insert_of_ne hwu, insert_sdiff_of_notMem T hwC, hn1]
      have rS : S x (T.card + 1 + 2) = x * S x (T.card + 2) + S x (T.card + 1) := S_rec x (T.card + 1)
      have rS' : S x (T.card + 1 + 2 - t) = x * S x (T.card + 2 - t) + S x (T.card + 1 - t) := by
        rw [show T.card + 1 + 2 - t = (T.card - t + 1) + 2 by omega, S_rec,
          show T.card - t + 1 + 1 = T.card + 2 - t by omega, show T.card - t + 1 = T.card + 1 - t by omega]
      have hSt := S_nn hx t
      have mono := mul_nonneg hSt (S_nn hx (T.card + 1 - t))
      by_cases hz : ∃ z ∈ T, G.Adj w z
      swap
      · refine ⟨x * zf, ?_, ?_, ?_⟩
        · rw [BicW.isol G T w x hw (fun a ha h => hz ⟨a, ha, h⟩),
            BicW.isol G (T.erase u) w x hwTu (fun a ha h => hz ⟨a, mem_of_mem_erase ha, h⟩),
            BicW.isol G (T \ C) w x hwTC (fun a ha h => hz ⟨a, (mem_sdiff.1 ha).1, h⟩), e]
          push_cast
          ring
        · rw [BicW.isol G (T \ C) w x hwTC (fun a ha h => hz ⟨a, (mem_sdiff.1 ha).1, h⟩),
            Complex.re_ofReal_mul]
          have := mul_le_mul_of_nonneg_left l hx.le
          linarith
        · rw [BicW.isol G (T.erase u) w x hwTu (fun a ha h => hz ⟨a, mem_of_mem_erase ha, h⟩),
            Complex.re_ofReal_mul, rS, rS']
          have := mul_le_mul_of_nonneg_left up hx.le
          have := S_nn hx (T.card + 1)
          linarith
      obtain ⟨z, hz, h⟩ := hz
      have huq : ∀ a ∈ T, G.Adj w a → a = z := fun a ha haw => huniq a ha z hz haw h
      have hzu : z ≠ u := fun k => hnu (k ▸ h)
      have e1 := BicW.leaf G T w z x hw hz h huq
      have e2 := BicW.leaf G (T.erase u) w z x hwTu (mem_erase.2 ⟨hzu, hz⟩) h
        (fun a ha => huq a (mem_of_mem_erase ha))
      have hlt : (T.erase z).card < n := by
        have := card_erase_add_one hz
        omega
      have hm : (T.erase z).card + 1 = T.card := card_erase_add_one hz
      by_cases hzC : z ∈ C
      · have e3 : W G (insert w (T \ C)) x = x * W G (T \ C) x :=
          BicW.isol G (T \ C) w x hwTC (fun a ha haw =>
            (mem_sdiff.1 ha).2 (huq a (mem_sdiff.1 ha).1 haw ▸ hzC))
        have hF : Peel G ∅ (T.erase z) := by
          have a := BicW.peelSub G (rpeel_peel G hT) (T.erase z) (erase_subset _ _)
          rw [BicLeaf.inter_erase hCT] at a
          exact BicW.peelTrans G (hC.2.2.2 z hzC) a
        have F := forest_real G x hx _ hF
        have huz : u ∈ T.erase z := mem_erase.2 ⟨Ne.symm hzu, huT⟩
        have Fr := froot G x hx u _ _ rfl hF huz
        have F' := forest_real G x hx _ (sub_forest G hF (erase_subset u _))
        rw [erase_right_comm] at Fr F'
        set a := (W G (T.erase z) x).re with ha
        set b := (W G ((T.erase u).erase z) x).re with hb
        refine ⟨x * zf + (a - x * b), ?_, ?_, ?_⟩
        · rw [e1, e2, e3, e, F.1, F'.1]
          push_cast
          ring
        · rw [e3, Complex.re_ofReal_mul]
          have := mul_le_mul_of_nonneg_left l hx.le
          linarith
        · rw [e2, Complex.add_re, Complex.re_ofReal_mul, ← hb, rS, rS']
          have h1 := mul_le_mul_of_nonneg_left up hx.le
          have h2 : a ≤ S x (T.card + 1) := by
            have := F.2.2
            rwa [show (T.erase z).card + 2 = T.card + 1 by omega] at this
          have h3 := mul_nonneg hSt (mul_nonneg hx.le (S_nn hx (T.card + 1)))
          linarith
      · have hCz : C ⊆ T.erase z := subset_erase.2 ⟨hCT, hzC⟩
        obtain ⟨zf', e', l', up'⟩ := ih (T.erase z).card hlt (T.erase z) rfl
          (rpeel_sub G hT _ (erase_subset _ _) hCz)
        have e3 := BicW.leaf G (T \ C) w z x hwTC (mem_sdiff.2 ⟨hz, hzC⟩) h
          (fun a ha => huq a (mem_sdiff.1 ha).1)
        have s1 : (T \ C).erase z = T.erase z \ C := by rw [erase_sdiff_comm]
        have s2 : (T.erase u).erase z = (T.erase z).erase u := erase_right_comm
        rw [s1] at e3
        rw [s2] at e2
        rw [show (T.erase z).card + 2 = T.card + 1 by omega] at up'
        refine ⟨x * zf + zf', ?_, ?_, ?_⟩
        · rw [e1, e2, e3, e, e']
          push_cast
          ring
        · rw [e3, Complex.add_re, Complex.re_ofReal_mul]
          have := mul_le_mul_of_nonneg_left l hx.le
          linarith
        · rw [e2, Complex.add_re, Complex.re_ofReal_mul, rS, rS']
          have := mul_le_mul_of_nonneg_left up hx.le
          linarith
def Sub (x : ℝ) (A D : ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ m j, k ≤ m → S x (j + 2) * D m ≤ D (m + j)) ∧ (∀ m, k ≤ m → D m ≤ A m)
theorem shift_of_good {x : ℝ} (hx : 0 < x) {c : ℕ} {A : ℕ → ℝ} (g : Good x c A) (nn : ∀ m, c ≤ m + 1 → 0 ≤ A m)
    (m : ℕ) (hm : c ≤ m + 1) : ∀ j, A (m + 1 + j) = S x (j + 2) * A (m + 1) + S x (j + 1) * A m := by
  have key : ∀ j, A (m + 1 + j) = S x (j + 2) * A (m + 1) + S x (j + 1) * A m ∧
      A (m + 1 + (j + 1)) = S x (j + 3) * A (m + 1) + S x (j + 2) * A m := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [S], ?_⟩
      rw [show m + 1 + (0 + 1) = m + 2 by omega, g.1 m hm]
      simp [S]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + 1 + (j + 1 + 1) = (m + 1 + j) + 2 by omega, g.1 (m + 1 + j) (by omega),
        show m + 1 + j + 1 = m + 1 + (j + 1) by omega, ih.1, ih.2,
        show j + 1 + 3 = (j + 2) + 2 by omega, S_rec x (j + 2),
        show S x (j + 1 + 2) = x * S x (j + 2) + S x (j + 1) from S_rec x (j + 1)]
      ring
  exact fun j => (key j).1
theorem sub_self {x : ℝ} (hx : 0 < x) {c k : ℕ} {A : ℕ → ℝ} (g : Good x c A) (nn : ∀ m, c ≤ m + 1 → 0 ≤ A m)
    (hk : c ≤ k) (hk1 : 1 ≤ k) : Sub x A A k := by
  refine ⟨fun m j hm => ?_, fun _ _ => le_rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  rw [shift_of_good hx g nn i (by omega) j]
  have := mul_nonneg (S_nn hx (j + 1)) (nn i (by omega))
  linarith
theorem shift_S {x : ℝ} (hx : 0 < x) (k m j : ℕ) (h : k ≤ m + 1) :
    S x (j + 2) * S x (m + 2 - k) ≤ S x (m + j + 2 - k) := by
  have := S_mul hx (show 1 ≤ j + 2 by omega) (show 1 ≤ m + 2 - k by omega)
  rwa [show j + 2 + (m + 2 - k) - 2 = m + j + 2 - k by omega] at this
theorem sides (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} {t : ℕ} (hE : EndCyc G C R K0 u t)
    (hP : Peel G (C ∪ R) T) : ∃ (Y : Finset V) (p m zf : ℝ) (k : ℕ), Peel G K0 Y ∧ u ∈ Y ∧ t ≤ k ∧
      T.card + 1 = k + Y.card ∧
      W G T x = (zf + 2 * om t * m) * W G (Y.erase u) x + p * W G Y x ∧
      0 ≤ p ∧ p ≤ S x (k + 1) ∧ 0 ≤ m ∧ m ≤ S x (k + 2 - t) ∧ h0 t * m ≤ zf ∧
      zf + x * p ≤ S x (k + 2) + S x t * S x (k + 2 - t) := by
  obtain ⟨hC, hCR, he, hR⟩ := hE
  obtain ⟨X, Y, rfl, hI, hXY, hX, hY⟩ := split G hCR he hP
  have huI : u ∈ X ∩ Y := by rw [hI]; exact mem_singleton_self u
  have huX := (mem_inter.1 huI).1
  have huY := (mem_inter.1 huI).2
  have huC : u ∈ C := by
    have : u ∈ C ∩ R := by rw [hCR]; exact mem_singleton_self u
    exact (mem_inter.1 this).1
  have hCX : C ⊆ X := BicLeaf.peel_sub (rpeel_peel G hX)
  have htX : t ≤ X.card := hC.2.1 ▸ card_le_card hCX
  have ht := hC.1
  have hPu : Peel G ∅ (X.erase u) := by
    have a := BicW.peelSub G (rpeel_peel G hX) (X.erase u) (erase_subset _ _)
    rw [BicLeaf.inter_erase hCX] at a
    exact BicW.peelTrans G (hC.2.2.2 u huC) a
  have hPm : Peel G ∅ (X \ C) := by
    have a := BicW.peelSub G (rpeel_peel G hX) (X \ C) sdiff_subset
    rwa [inter_sdiff_self] at a
  have Fp := forest_real G x hx _ hPu
  have Fm := forest_real G x hx _ hPm
  obtain ⟨zf, e, l, up⟩ := xpart G x hx hC huC X.card X rfl hX
  have c1 : (X.erase u).card + 2 = X.card + 1 := by
    have := card_erase_add_one huX
    omega
  have c2 : (X \ C).card + 2 = X.card + 2 - t := by
    have := card_sdiff_add_card_eq_card hCX
    have := hC.2.1
    omega
  refine ⟨Y, (W G (X.erase u) x).re, (W G (X \ C) x).re, zf, X.card, BicW.peelTrans G hR hY, huY, htX, ?_, ?_,
    Fp.2.1, c1 ▸ Fp.2.2, Fm.2.1, c2 ▸ Fm.2.2, l, up⟩
  · have := card_union_add_card_inter X Y
    rw [hI, card_singleton] at this
    exact this
  · rw [TriCut.glue G X Y u x hI hXY, e, ← Fp.1, ← Fm.1]
    ring
theorem combine {x p m zf α β γ δ D E Aq Bq : ℝ} {t k : ℕ} (hx : 0 < x)
    (h1 : |α| ≤ Aq) (h2 : |β| ≤ Bq) (h3 : |γ| ≤ D) (h4 : |δ| ≤ E)
    (hp : 0 ≤ p) (hp' : p ≤ S x (k + 1)) (hm : 0 ≤ m) (hm' : m ≤ S x (k + 2 - t)) (hl : h0 t * m ≤ zf)
    (up : zf + x * p ≤ S x (k + 2) + S x t * S x (k + 2 - t)) (hD : x * D ≤ Aq) (hE : x * E ≤ Bq) (hk : 1 ≤ k) :
    |((zf : ℂ) + 2 * om t * m).re| ≤ zf + f2 t * m ∧ |((zf : ℂ) + 2 * om t * m).im| = g2 t * m ∧ 0 ≤ zf ∧
    (zf + f2 t * m) * D + p * Aq ≤ S x (k + 1) * Aq + S x k * D + (S x t + f2 t) * (S x (k + 2 - t) * D) ∧
    (zf + f2 t * m) * E + p * Bq ≤ S x (k + 1) * Bq + S x k * E + (S x t + f2 t) * (S x (k + 2 - t) * E) ∧
    g2 t * m * E ≤ g2 t * (S x (k + 2 - t) * E) ∧ g2 t * m * D ≤ g2 t * (S x (k + 2 - t) * D) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h3
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h4
  have h0m := mul_nonneg (h0_nn t) hm
  have f2m := mul_nonneg (f2_nn t) hm
  have zf0 : 0 ≤ zf := h0m.trans hl
  have rec_k : S x (k + 2) = x * S x (k + 1) + S x k := S_rec x k
  have main : ∀ D Aq : ℝ, 0 ≤ D → x * D ≤ Aq →
      (zf + f2 t * m) * D + p * Aq ≤ S x (k + 1) * Aq + S x k * D + (S x t + f2 t) * (S x (k + 2 - t) * D) := by
    intro D Aq hD0 hD
    have a := mul_le_mul_of_nonneg_right hp' (sub_nonneg.2 hD)
    have b := mul_le_mul_of_nonneg_right up hD0
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hD0) (f2_nn t)
    rw [rec_k] at b
    linear_combination a + b + c
  refine ⟨?_, ?_, zf0, main D Aq hD0 hD, main E Bq hE0 hE, ?_, ?_⟩
  · have e : ((zf : ℂ) + 2 * om t * m).re = zf + (f2 t - h0 t) * m := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.mul_re, om_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [e, abs_le]
    constructor <;> nlinarith
  · have e : ((zf : ℂ) + 2 * om t * m).im = 2 * (om t).im * m := by simp [Complex.mul_im]
    rw [e, abs_mul, abs_mul, abs_two, om_im, abs_of_nonneg hm]
    ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hE0) (g2_nn t)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hD0) (g2_nn t)
theorem re_le (Z a b : ℂ) (p : ℝ) (hp : 0 ≤ p) :
    |(Z * a + p * b).re| ≤ |Z.re| * |a.re| + |Z.im| * |a.im| + p * |b.re| ∧
    |(Z * a + p * b).im| ≤ |Z.re| * |a.im| + |Z.im| * |a.re| + p * |b.im| := by
  constructor
  · rw [Complex.add_re, Complex.mul_re, Complex.re_ofReal_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
    · rw [abs_mul, abs_of_nonneg hp]
  · rw [Complex.add_im, Complex.mul_im, Complex.im_ofReal_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
    · rw [abs_mul, abs_of_nonneg hp]
theorem main (x : ℝ) (hx : 0 < x) {C R K0 T : Finset V} {u : V} {t : ℕ} (hE : EndCyc G C R K0 u t)
    (hP : Peel G (C ∪ R) T) {c : ℕ} (hc : c ≤ K0.card) (hc1 : 2 ≤ c) {A B : ℕ → ℝ}
    (gA : Good x c A) (gB : Good x c B) (nA : ∀ m, c ≤ m + 1 → 0 ≤ A m) (nB : ∀ m, c ≤ m + 1 → 0 ≤ B m)
    (hY : ∀ U, Peel G K0 U → |(W G U x).re| ≤ A U.card ∧ |(W G U x).im| ≤ B U.card)
    (hdel : ∀ z ∈ K0, ∀ U, Peel G (K0.erase z) U → ∃ D E : ℕ → ℝ, |(W G U x).re| ≤ D U.card ∧
      |(W G U x).im| ≤ E U.card ∧ Sub x A D U.card ∧ Sub x B E U.card) :
    |(W G T x).re| ≤ A T.card + zp x t * A (T.card - t) + g2 t * B (T.card - t) ∧
    |(W G T x).im| ≤ B T.card + zp x t * B (T.card - t) + g2 t * A (T.card - t) := by
  have ht := hE.1.1
  obtain ⟨Y, p, m, zf, k, hY', huY, htk, hcard, e, hp, hp', hm, hm', hl, up⟩ := sides G x hx hE hP
  have hq : K0.card ≤ Y.card := card_le_card (BicLeaf.peel_sub hY')
  have hV : (Y.erase u).card + 1 = Y.card := card_erase_add_one huY
  set q := (Y.erase u).card with hqd
  have hPV : Peel G (K0.erase u) (Y.erase u) := by
    have a := BicW.peelSub G hY' (Y.erase u) (erase_subset _ _)
    rwa [BicLeaf.inter_erase (BicLeaf.peel_sub hY')] at a
  have V' : ∃ D E : ℕ → ℝ, |(W G (Y.erase u) x).re| ≤ D q ∧ |(W G (Y.erase u) x).im| ≤ E q ∧
      Sub x A D q ∧ Sub x B E q := by
    by_cases huK : u ∈ K0
    · exact hdel u huK _ hPV
    · rw [erase_eq_of_notMem huK] at hPV
      have h1 : K0.card ≤ q := card_le_card (BicLeaf.peel_sub hPV)
      exact ⟨A, B, (hY _ hPV).1, (hY _ hPV).2, sub_self hx gA nA (by omega) (by omega),
        sub_self hx gB nB (by omega) (by omega)⟩
  obtain ⟨D, E, vr, vi, sD, sE⟩ := V'
  have W' := hY Y hY'
  have eq : Y.card = q + 1 := hV.symm
  have hxS : S x (1 + 2) = x := by simp [S]
  have hD : x * D q ≤ A Y.card := by
    have a := sD.1 q 1 le_rfl
    rw [hxS] at a
    exact a.trans (eq ▸ sD.2 _ (by omega))
  have hE' : x * E q ≤ B Y.card := by
    have a := sE.1 q 1 le_rfl
    rw [hxS] at a
    exact a.trans (eq ▸ sE.2 _ (by omega))
  have K := combine hx W'.1 W'.2 vr vi hp hp' hm hm' hl up hD hE' (by omega)
  obtain ⟨zr, zi, zf0, mA, mB, gE, gD⟩ := K
  have hn : T.card = q + 1 + (k - 1) := by omega
  have hnt : T.card - t = q + (k - t) := by omega
  have hrec : ∀ (A : ℕ → ℝ) (g : Good x c A), (∀ m, c ≤ m + 1 → 0 ≤ A m) →
      A T.card = S x (k + 1) * A Y.card + S x k * A q := by
    intro A g nn
    rw [hn, shift_of_good hx g nn q (by omega), eq, show k - 1 + 2 = k + 1 by omega,
      show k - 1 + 1 = k by omega]
  have sh : ∀ (A D : ℕ → ℝ), Sub x A D q → S x (k + 2 - t) * D q ≤ D (T.card - t) ∧ D (T.card - t) ≤ A (T.card - t) := by
    intro A D s
    have a := s.1 q (k - t) le_rfl
    rw [show k - t + 2 = k + 2 - t by omega, ← hnt] at a
    exact ⟨a, s.2 _ (by omega)⟩
  have tail : ∀ (A D : ℕ → ℝ), Sub x A D q → S x k * D q ≤ S x k * A q ∧
      (S x t + f2 t) * (S x (k + 2 - t) * D q) ≤ zp x t * A (T.card - t) ∧
      g2 t * (S x (k + 2 - t) * D q) ≤ g2 t * A (T.card - t) := by
    intro A D s
    have a := sh A D s
    exact ⟨mul_le_mul_of_nonneg_left (s.2 _ le_rfl) (S_nn hx k),
      mul_le_mul_of_nonneg_left (a.1.trans a.2) (zp_nn hx t),
      mul_le_mul_of_nonneg_left (a.1.trans a.2) (g2_nn t)⟩
  have tA := tail A D sD
  have tB := tail B E sE
  have R' := re_le ((zf : ℂ) + 2 * om t * m) (W G (Y.erase u) x) (W G Y x) p hp
  rw [← e] at R'
  have f2m := mul_nonneg (f2_nn t) hm
  have g2m := mul_nonneg (g2_nn t) hm
  have D0 : 0 ≤ D q := (abs_nonneg _).trans vr
  have E0 : 0 ≤ E q := (abs_nonneg _).trans vi
  have zz : 0 ≤ zf + f2 t * m := add_nonneg zf0 f2m
  constructor
  · have a := mul_le_mul zr vr (abs_nonneg _) zz
    have b := mul_le_mul_of_nonneg_left vi g2m
    have d := mul_le_mul_of_nonneg_left W'.1 hp
    rw [← zi] at b gE
    rw [hrec A gA nA]
    linarith [R'.1, tA.1, tA.2.1, tB.2.2]
  · have a := mul_le_mul zr vi (abs_nonneg _) zz
    have b := mul_le_mul_of_nonneg_left vr g2m
    have d := mul_le_mul_of_nonneg_left W'.2 hp
    rw [← zi] at b gD
    rw [hrec B gB nB]
    linarith [R'.2, tB.1, tB.2.1, tA.2.2]
theorem sub_forest_S {x : ℝ} (hx : 0 < x) {A : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (h : ∀ m, k ≤ m → S x (m + 2) ≤ A m) :
    Sub x A (fun m => S x (m + 2)) k := by
  refine ⟨fun m j _ => ?_, h⟩
  have := shift_S hx 0 m j (by omega)
  simpa using this
theorem sub_zero {x : ℝ} {A : ℕ → ℝ} {k : ℕ} (h : ∀ m, k ≤ m → 0 ≤ A m) : Sub x A (fun _ => 0) k :=
  ⟨fun _ _ _ => by simp, h⟩
theorem sub_cyc {x : ℝ} (hx : 0 < x) {A : ℕ → ℝ} {k l : ℕ} (hk : l ≤ k + 1)
    (h : ∀ m, k ≤ m → S x (m + 2) + zp x l * S x (m + 2 - l) ≤ A m) :
    Sub x A (fun m => S x (m + 2) + zp x l * S x (m + 2 - l)) k := by
  refine ⟨fun m j hm => ?_, h⟩
  have a := shift_S hx 0 m j (by omega)
  have b := mul_le_mul_of_nonneg_left (shift_S hx l m j (by omega)) (zp_nn hx l)
  simp only [Nat.sub_zero] at a
  linear_combination a + b
theorem sub_cycB {x : ℝ} (hx : 0 < x) {A : ℕ → ℝ} {k l : ℕ} (hk : l ≤ k + 1)
    (h : ∀ m, k ≤ m → g2 l * S x (m + 2 - l) ≤ A m) : Sub x A (fun m => g2 l * S x (m + 2 - l)) k := by
  refine ⟨fun m j hm => ?_, h⟩
  have b := mul_le_mul_of_nonneg_left (shift_S hx l m j (by omega)) (g2_nn l)
  linear_combination b
theorem twA_nn {x : ℝ} (hx : 0 < x) (r s m : ℕ) : 0 ≤ twA r s m x :=
  add_nonneg (add_nonneg (add_nonneg (S_nn hx _) (mul_nonneg (zp_nn hx r) (S_nn hx _)))
    (mul_nonneg (zp_nn hx s) (S_nn hx _)))
    (mul_nonneg (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s)) (mul_nonneg (g2_nn r) (g2_nn s))) (S_nn hx _))
theorem sub_twA {x : ℝ} (hx : 0 < x) {r s k : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (hk : r + s ≤ k + 1) :
    Sub x (fun m => twA r s m x) (fun m => twA r s m x) k := by
  refine ⟨fun m j hm => ?_, fun _ _ => le_rfl⟩
  unfold twA
  have a := shift_S hx 0 m j (by omega)
  have b := mul_le_mul_of_nonneg_left (shift_S hx r m j (by omega)) (zp_nn hx r)
  have c := mul_le_mul_of_nonneg_left (shift_S hx s m j (by omega)) (zp_nn hx s)
  have d := mul_le_mul_of_nonneg_left (shift_S hx (r + s) m j (by omega))
    (add_nonneg (mul_nonneg (zp_nn hx r) (zp_nn hx s)) (mul_nonneg (g2_nn r) (g2_nn s)))
  simp only [Nat.sub_zero] at a
  simp only [Nat.sub_sub]
  linear_combination a + b + c + d
theorem sub_twB {x : ℝ} (hx : 0 < x) {r s k : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (hk : r + s ≤ k + 1) :
    Sub x (fun m => twB r s m x) (fun m => twB r s m x) k := by
  refine ⟨fun m j hm => ?_, fun _ _ => le_rfl⟩
  unfold twB
  have b := mul_le_mul_of_nonneg_left (shift_S hx r m j (by omega)) (g2_nn r)
  have c := mul_le_mul_of_nonneg_left (shift_S hx s m j (by omega)) (g2_nn s)
  have d := mul_le_mul_of_nonneg_left (shift_S hx (r + s) m j (by omega))
    (add_nonneg (mul_nonneg (g2_nn r) (zp_nn hx s)) (mul_nonneg (g2_nn s) (zp_nn hx r)))
  simp only [Nat.sub_sub]
  linear_combination b + c + d
theorem lTri : LTri := by
  intro V _ G C R K0 T u r s t hE hK hP x hx
  have hr := hK.1
  have hs := hK.2.1
  have hrs := hK.2.2.1
  have hT := BicW.peelTransI
  have two := BicLeaf.lTwo BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI BicW.peelTransI
  refine main G x hx hE hP (c := r + s - 1) (by omega) (by omega)
    (A := fun n => twA r s n x) (B := fun n => twB r s n x)
    (good_twA hx (by omega) (by omega) (by omega)) (good_twB hx (by omega) (by omega) (by omega))
    (fun m _ => twA_nn hx r s m) (fun m _ => twB_nn hx r s m)
    (fun U hU => two V G K0 U r s hK hU x hx) ?_
  refine two_del hT hK _ ?_ ?_ ?_
  · intro U hU hcard
    have F := forest_real G x hx U hU
    have F0 := BicLeaf.forest (G := G) BicW.wLeaf BicW.wIsol BicW.peelSubI x hx U hU
    refine ⟨fun m => S x (m + 2), fun _ => 0, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg F.2.1]; exact F.2.2
    · rw [F0.2.2, abs_zero]
    · exact sub_forest_S hx (by omega) (fun m hm => (twA_forest hx hr hs (by omega)).le)
    · exact sub_zero (fun m _ => twB_nn hx r s m)
  · intro C' l hl hC' U hU hcard
    have hlU : l ≤ U.card := hC'.2.1 ▸ card_le_card (BicLeaf.peel_sub hU)
    have F := BicLeaf.cycle BicW.wLeaf BicW.wIsol BicW.peelSubI hT x hx C' l hC' U hU
    refine ⟨fun m => S x (m + 2) + zp x l * S x (m + 2 - l), fun m => g2 l * S x (m + 2 - l), ?_, F.2.2, ?_, ?_⟩
    · rw [abs_of_nonneg F.1]; exact F.2.1
    · exact sub_cyc hx (by omega) (fun m hm => (twA_cyc hx hr hs (by omega) hl).le)
    · exact sub_cycB hx (by omega) (fun m _ => twB_cyc hx hl)
  · intro C' D' hC' hD' hd hn U hU _
    have hU' : r + s ≤ U.card := by
      have := card_le_card (BicLeaf.peel_sub hU)
      rwa [card_union_of_disjoint hd, hC'.2.1, hD'.2.1] at this
    have F := BicLeaf.dbl_bounds BicW.wLeaf BicW.wIsol BicW.wDisj BicW.peelSubI hT x hx hC' hD' hd hn U hU
    exact ⟨fun m => twA r s m x, fun m => twB r s m x, F.1.le, F.2, sub_twA hx hr hs (by omega),
      sub_twB hx hr hs (by omega)⟩
end
end Tri.TriLeaf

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
theorem smono {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i + 2 ≤ j) (hi : 1 ≤ i) (hp : (j - i) % 2 = 0) : S x i < S x j := by
  refine lt_of_lt_of_le ?_ (mono' hx h (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [S_rec]
  have := mul_pos hx (S_pos hx k)
  linarith
theorem one_le {x : ℝ} (hx : 0 < x) {j : ℕ} (h : 2 ≤ j) (hp : j % 2 = 0) : 1 ≤ S x j := by
  rw [← S_two x]; exact mono' hx h (by omega)
theorem red (x : ℝ) (a b : ℕ) :
    S x (a + 3) * S x (b + 3) + S x (a + b + 2) = S x (a + b + 4) + S x (a + 1) * S x (b + 1) := by
  have h1 := S_add x (a + 1) (b + 1)
  have h2 := S_add x a b
  rw [show a + 1 + (b + 1) + 2 = a + b + 4 by ring, show a + 1 + 2 = a + 3 by ring, show b + 1 + 2 = b + 3 by ring,
    show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at h1
  linarith
theorem xS {x : ℝ} (hx : 0 < x) (j : ℕ) : x * S x (j + 1) ≤ S x (j + 2) := by
  rw [S_rec]; linarith [S_nn hx j]
theorem prod_le {x : ℝ} (hx : 0 < x) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : S x a * S x b ≤ S x (a + b - 2) := by
  obtain ⟨p, rfl⟩ : ∃ p, a = p + 2 := ⟨a - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = q + 2 := ⟨b - 2, by omega⟩
  rw [show p + 2 + (q + 2) - 2 = p + q + 2 by omega, S_add]
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  linarith
theorem S4_eq (x : ℝ) : S x 4 = x ^ 2 + 1 := by
  rw [S_rec, S_three, S_two]; ring
theorem three_le {x : ℝ} (hx : 0 < x) (j : ℕ) (hj : 3 ≤ j) : S x 3 * S x j ≤ S x 4 * S x (j - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 3 := ⟨j - 3, by omega⟩
  rw [show p + 3 - 1 = p + 2 by omega, S_three, S4_eq, show p + 3 = (p + 1) + 2 by ring, S_rec]
  have := mul_le_mul_of_nonneg_left (xS hx p) (le_refl (1 : ℝ) |>.trans' zero_le_one)
  nlinarith [xS hx p]
theorem Q4le {x : ℝ} (hx : 0 < x) (k j M : ℕ) (hk : 3 ≤ k) (hj : 3 ≤ j) (hM : M + 4 = k + j) :
    S x k * S x j ≤ S x 4 * S x M := by
  by_cases h3 : k = 3
  · subst h3
    rw [show M = j - 1 by omega]; exact three_le hx j hj
  by_cases h3' : j = 3
  · subst h3'
    rw [show M = k - 1 by omega, mul_comm]; exact three_le hx k hk
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 4 := ⟨k - 4, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = q + 4 := ⟨j - 4, by omega⟩
  obtain rfl : M = p + q + 4 := by omega
  have h1 := red x (p + 1) (q + 1)
  have h2 := red x 1 (p + q + 1)
  have h3 := S_add x p q
  have := mul_nonneg (S_nn hx (p + 1)) (S_nn hx (q + 1))
  rw [show p + 1 + 3 = p + 4 by ring, show q + 1 + 3 = q + 4 by ring,
    show p + 1 + (q + 1) + 2 = p + q + 4 by ring, show p + 1 + (q + 1) + 4 = p + q + 6 by ring,
    show p + 1 + 1 = p + 2 by ring, show q + 1 + 1 = q + 2 by ring] at h1
  rw [show 1 + 3 = 4 by rfl, show p + q + 1 + 3 = p + q + 4 by ring, show 1 + (p + q + 1) + 2 = p + q + 4 by ring,
    show 1 + (p + q + 1) + 4 = p + q + 6 by ring, show 1 + 1 = 2 by rfl,
    show p + q + 1 + 1 = p + q + 2 by ring, S_two] at h2
  linarith
theorem Q6le {x : ℝ} (hx : 0 < x) (p t : ℕ) : S x (p + 8) * S x (t + 5) ≤ S x 6 * S x (p + t + 7) := by
  have h1 := red x (p + 5) (t + 2)
  have h2 := red x (p + 3) t
  have h3 := red x 3 (p + t + 4)
  have h4 := red x 1 (p + t + 2)
  have key : S x (p + 4) * S x (t + 1) ≤ S x (p + t + 3) := by
    cases t with
    | zero => simpa [S] using S_nn hx (p + 3)
    | succ t =>
      have h := S_add x (p + 2) t
      rw [show p + 2 + t + 2 = p + (t + 1) + 3 by ring, show p + 2 + 2 = p + 4 by ring,
        show p + 2 + 1 = p + 3 by ring] at h
      rw [show t + 1 + 1 = t + 2 by ring]
      have := mul_nonneg (S_nn hx (p + 3)) (S_nn hx (t + 1))
      linarith
  rw [show p + 5 + 3 = p + 8 by ring, show t + 2 + 3 = t + 5 by ring, show p + 5 + (t + 2) + 2 = p + t + 9 by ring,
    show p + 5 + (t + 2) + 4 = p + t + 11 by ring, show p + 5 + 1 = p + 6 by ring, show t + 2 + 1 = t + 3 by ring] at h1
  rw [show p + 3 + 3 = p + 6 by ring, show p + 3 + t + 2 = p + t + 5 by ring, show p + 3 + t + 4 = p + t + 7 by ring,
    show p + 3 + 1 = p + 4 by ring] at h2
  rw [show 3 + 3 = 6 by rfl, show p + t + 4 + 3 = p + t + 7 by ring, show 3 + (p + t + 4) + 2 = p + t + 9 by ring,
    show 3 + (p + t + 4) + 4 = p + t + 11 by ring, show 3 + 1 = 4 by rfl,
    show p + t + 4 + 1 = p + t + 5 by ring] at h3
  rw [show 1 + 3 = 4 by rfl, show p + t + 2 + 3 = p + t + 5 by ring, show 1 + (p + t + 2) + 2 = p + t + 5 by ring,
    show 1 + (p + t + 2) + 4 = p + t + 7 by ring, show 1 + 1 = 2 by rfl,
    show p + t + 2 + 1 = p + t + 3 by ring, S_two] at h4
  linarith
theorem zp_le {x : ℝ} (r : ℕ) : zp x r ≤ S x r + 2 := by
  unfold zp f2; split <;> linarith
theorem zp_nn {x : ℝ} (hx : 0 < x) (r : ℕ) : 0 ≤ zp x r := by
  have := S_nn hx r
  unfold zp f2; split <;> linarith
theorem zp_four (x : ℝ) : zp x 4 = S x 4 := by simp [zp, f2]
theorem zp_six (x : ℝ) : zp x 6 = S x 6 + 2 := by simp [zp, f2]
theorem E_strict {x : ℝ} (hx : 0 < x) (r M : ℕ) (hr : r % 2 = 0) (hr4 : 4 ≤ r) (hr6 : r ≠ 6) (hM : 9 ≤ M)
    (h : r + 1 = M ∨ r + 3 ≤ M) : zp x r * S x (M - r) < (S x 6 + 2) * S x (M - 6) := by
  have hz : 0 < S x 6 + 2 := by have := S_nn hx 6; linarith
  have hpos : ∀ j, 2 ≤ j → 0 < S x j := by
    intro j hj
    have := S_pos hx (j - 2)
    rwa [show j - 2 + 2 = j by omega] at this
  rcases h with h | h
  · rw [show M - r = 1 by omega, show S x 1 = 0 by simp [S], mul_zero]
    exact mul_pos hz (hpos _ (by omega))
  by_cases h4 : r = 4
  · subst h4
    obtain ⟨t, rfl⟩ : ∃ t, M = t + 9 := ⟨M - 9, by omega⟩
    rw [zp_four, show t + 9 - 4 = t + 5 by omega, show t + 9 - 6 = t + 3 by omega]
    have h1 := red x 1 (t + 2)
    have h2 := red x 3 t
    rw [show 1 + 3 = 4 by rfl, show t + 2 + 3 = t + 5 by ring, show 1 + (t + 2) + 2 = t + 5 by ring,
      show 1 + (t + 2) + 4 = t + 7 by ring, show 1 + 1 = 2 by rfl, show t + 2 + 1 = t + 3 by ring, S_two] at h1
    rw [show 3 + 3 = 6 by rfl, show 3 + t + 2 = t + 5 by ring, show 3 + t + 4 = t + 7 by ring,
      show 3 + 1 = 4 by rfl] at h2
    have p1 := hpos (t + 3) (by omega)
    have p2 := mul_nonneg (S_nn hx 4) (S_nn hx (t + 1))
    linarith
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 8 := ⟨r - 8, by omega⟩
  have hlt : S x (M - (p + 8)) < S x (M - 6) := smono hx (by omega) (by omega) (by omega)
  have hQ : S x (p + 8) * S x (M - (p + 8)) + 2 * S x (M - (p + 8)) < (S x 6 + 2) * S x (M - 6)
      ∨ S x (p + 8) * S x (M - (p + 8)) ≤ S x 6 * S x (M - 6) := by
    by_cases c3 : M = p + 11
    · right
      subst c3
      rw [show p + 11 - (p + 8) = 3 by omega, show p + 11 - 6 = p + 5 by omega]
      have h1 := red x (p + 5) 0
      have h2 := red x 3 (p + 2)
      rw [show p + 5 + 3 = p + 8 by ring, show 0 + 3 = 3 by rfl, show p + 5 + 0 + 2 = p + 7 by ring,
        show p + 5 + 0 + 4 = p + 9 by ring, show 0 + 1 = 1 by rfl, show S x 1 = 0 by simp [S], mul_zero] at h1
      rw [show 3 + 3 = 6 by rfl, show p + 2 + 3 = p + 5 by ring, show 3 + (p + 2) + 2 = p + 7 by ring,
        show 3 + (p + 2) + 4 = p + 9 by ring, show 3 + 1 = 4 by rfl, show p + 2 + 1 = p + 3 by ring] at h2
      have := mul_nonneg (S_nn hx 4) (S_nn hx (p + 3))
      linarith
    by_cases c4 : M = p + 12
    · left
      subst c4
      rw [show p + 12 - (p + 8) = 4 by omega, show p + 12 - 6 = p + 6 by omega]
      have h1 := red x 1 (p + 5)
      have h2 := red x 3 (p + 3)
      rw [show 1 + 3 = 4 by rfl, show p + 5 + 3 = p + 8 by ring, show 1 + (p + 5) + 2 = p + 8 by ring,
        show 1 + (p + 5) + 4 = p + 10 by ring, show 1 + 1 = 2 by rfl, show p + 5 + 1 = p + 6 by ring, S_two] at h1
      rw [show 3 + 3 = 6 by rfl, show p + 3 + 3 = p + 6 by ring, show 3 + (p + 3) + 2 = p + 8 by ring,
        show 3 + (p + 3) + 4 = p + 10 by ring, show 3 + 1 = 4 by rfl, show p + 3 + 1 = p + 4 by ring] at h2
      have q1 : S x 4 ≤ S x (p + 4) := mono' hx (by omega) (by omega)
      have q2 : 1 ≤ S x 4 := one_le hx (by omega) (by omega)
      have q3 : S x 4 < S x (p + 6) := smono hx (by omega) (by omega) (by omega)
      have q4 : S x 4 ≤ S x 4 * S x (p + 4) :=
        le_mul_of_one_le_right (S_nn hx 4) (q2.trans q1)
      linarith
    right
    obtain ⟨t, rfl⟩ : ∃ t, M = p + t + 13 := ⟨M - p - 13, by omega⟩
    rw [show p + t + 13 - (p + 8) = t + 5 by omega, show p + t + 13 - 6 = p + t + 7 by omega]
    exact Q6le hx p t
  rcases hQ with hQ | hQ
  · refine lt_of_le_of_lt ?_ hQ
    have := mul_le_mul_of_nonneg_right (zp_le (x := x) (p + 8)) (S_nn hx (M - (p + 8)))
    linarith
  · have := mul_le_mul_of_nonneg_right (zp_le (x := x) (p + 8)) (S_nn hx (M - (p + 8)))
    linarith
theorem E_le {x : ℝ} (hx : 0 < x) (r M : ℕ) (hr : r % 2 = 0) (hr4 : 4 ≤ r) (hM : 9 ≤ M)
    (h : r + 1 = M ∨ r + 3 ≤ M) : zp x r * S x (M - r) ≤ (S x 6 + 2) * S x (M - 6) := by
  by_cases h6 : r = 6
  · subst h6; rw [zp_six]
  exact (E_strict hx r M hr hr4 h6 hM h).le
noncomputable def AOE (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + S x 4 * S x (n - 2) + (S x 6 + 2) * S x (n - 4) + (S x 6 + 2) * S x 4 * S x (n - 8)
noncomputable def BOE (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 1) + 2 * (S x 6 + 2) * S x (n - 7)
set_option maxHeartbeats 1000000 in
theorem certOE (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOE x n ^ 2 + BOE x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOE x n) := by
    unfold AOE
    exact Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 2) (by omega)).mul (S x 4))) ((Rec_S x (m := 13) (k := 4) (by omega)).mul ((S x 6 + 2)))) ((Rec_S x (m := 13) (k := 8) (by omega)).mul ((S x 6 + 2) * S x 4))
  have rB : Rec x 13 (fun n => BOE x n) := by
    unfold BOE
    exact Rec.add ((Rec_S x (m := 13) (k := 1) (by omega)).mul (2)) ((Rec_S x (m := 13) (k := 7) (by omega)).mul (2 * (S x 6 + 2)))
  have a14 : AOE x 14 = 8 + 92 * x ^ 2 + 277 * x ^ 4 + 368 * x ^ 6 + 248 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOE, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOE x 13 = 30 * x ^ 1 + 138 * x ^ 3 + 233 * x ^ 5 + 186 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOE, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOE x 14 = 30 * x ^ 1 + 112 * x ^ 3 + 148 * x ^ 5 + 86 * x ^ 7 + 22 * x ^ 9 + 2 * x ^ 11 := by
    simp only [BOE, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOE x 13 = 8 + 54 * x ^ 2 + 96 * x ^ 4 + 68 * x ^ 6 + 20 * x ^ 8 + 2 * x ^ 10 := by
    simp only [BOE, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOE x n) (fun n => BOE x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 192 + 1500 * x ^ 2 + 4977 * x ^ 4 + 9238 * x ^ 6 + 10686 * x ^ 8 + 8126 * x ^ 10 + 4155 * x ^ 12 + 1418 * x ^ 14 + 308 * x ^ 16 + 38 * x ^ 18 + 2 * x ^ 20 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOE x n) (fun n => BOE x n) (fun _ => 0) (13 + 1) 13
      = 160 * x ^ 1 + 988 * x ^ 3 + 2496 * x ^ 5 + 3449 * x ^ 7 + 2928 * x ^ 9 + 1617 * x ^ 11 + 590 * x ^ 13 + 137 * x ^ 15 + 18 * x ^ 17 + 1 * x ^ 19 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOE x n) (fun n => BOE x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOE x n) (fun n => BOE x n) (fun _ => 0) 13 13
      = 128 + 1336 * x ^ 2 + 4885 * x ^ 4 + 9322 * x ^ 6 + 10798 * x ^ 8 + 8166 * x ^ 10 + 4159 * x ^ 12 + 1418 * x ^ 14 + 308 * x ^ 16 + 38 * x ^ 18 + 2 * x ^ 20 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h
noncomputable def AOOt (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + x * S x (n - 1) + S x 4 * S x (n - 2) + x * S x 4 * S x (n - 5) + 4 * S x (n - 6)
noncomputable def BOOt (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 1) + 2 * S x (n - 3) + 2 * S x 4 * S x (n - 5) + 2 * x * S x (n - 6)
set_option maxHeartbeats 1000000 in
theorem certOOt (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOOt x n ^ 2 + BOOt x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOOt x n) := by
    unfold AOOt
    exact Rec.add (Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 1) (by omega)).mul (x))) ((Rec_S x (m := 13) (k := 2) (by omega)).mul (S x 4))) ((Rec_S x (m := 13) (k := 5) (by omega)).mul (x * S x 4))) ((Rec_S x (m := 13) (k := 6) (by omega)).mul (4))
  have rB : Rec x 13 (fun n => BOOt x n) := by
    unfold BOOt
    exact Rec.add (Rec.add (Rec.add ((Rec_S x (m := 13) (k := 1) (by omega)).mul (2)) ((Rec_S x (m := 13) (k := 3) (by omega)).mul (2))) ((Rec_S x (m := 13) (k := 5) (by omega)).mul (2 * S x 4))) ((Rec_S x (m := 13) (k := 6) (by omega)).mul (2 * x))
  have a14 : AOOt x 14 = 6 + 78 * x ^ 2 + 245 * x ^ 4 + 349 * x ^ 6 + 245 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOOt, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOOt x 13 = 26 * x ^ 1 + 119 * x ^ 3 + 217 * x ^ 5 + 183 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOOt, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOOt x 14 = 32 * x ^ 1 + 150 * x ^ 3 + 196 * x ^ 5 + 104 * x ^ 7 + 24 * x ^ 9 + 2 * x ^ 11 := by
    simp only [BOOt, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOOt x 13 = 6 + 70 * x ^ 2 + 130 * x ^ 4 + 84 * x ^ 6 + 22 * x ^ 8 + 2 * x ^ 10 := by
    simp only [BOOt, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOOt x n) (fun n => BOOt x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 220 + 1912 * x ^ 2 + 5969 * x ^ 4 + 10066 * x ^ 6 + 14542 * x ^ 8 + 20084 * x ^ 10 + 20024 * x ^ 12 + 12460 * x ^ 14 + 4681 * x ^ 16 + 1030 * x ^ 18 + 122 * x ^ 20 + 6 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOOt x n) (fun n => BOOt x n) (fun _ => 0) (13 + 1) 13
      = 292 * x ^ 1 + 1486 * x ^ 3 + 2688 * x ^ 5 + 4326 * x ^ 7 + 8649 * x ^ 9 + 11580 * x ^ 11 + 8713 * x ^ 13 + 3727 * x ^ 15 + 902 * x ^ 17 + 115 * x ^ 19 + 6 * x ^ 21 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOOt x n) (fun n => BOOt x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOOt x n) (fun n => BOOt x n) (fun _ => 0) 13 13
      = 184 + 1996 * x ^ 2 + 5961 * x ^ 4 + 9977 * x ^ 6 + 16916 * x ^ 8 + 26002 * x ^ 10 + 25830 * x ^ 12 + 15363 * x ^ 14 + 5463 * x ^ 16 + 1138 * x ^ 18 + 128 * x ^ 20 + 6 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h
noncomputable def AOOf (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + 2 * S x 4 * S x (n - 2) + S x 4 * S x 4 * S x (n - 6) + 4 * S x (n - 8)
noncomputable def BOOf (x : ℝ) (n : ℕ) : ℝ := 4 * S x (n - 3) + 4 * S x 4 * S x (n - 7)
set_option maxHeartbeats 1000000 in
theorem certOOf (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOOf x n ^ 2 + BOOf x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOOf x n) := by
    unfold AOOf
    exact Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 2) (by omega)).mul (2 * S x 4))) ((Rec_S x (m := 13) (k := 6) (by omega)).mul (S x 4 * S x 4))) ((Rec_S x (m := 13) (k := 8) (by omega)).mul (4))
  have rB : Rec x 13 (fun n => BOOf x n) := by
    unfold BOOf
    exact Rec.add ((Rec_S x (m := 13) (k := 3) (by omega)).mul (4)) ((Rec_S x (m := 13) (k := 7) (by omega)).mul (4 * S x 4))
  have a14 : AOOf x 14 = 8 + 80 * x ^ 2 + 248 * x ^ 4 + 353 * x ^ 6 + 246 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOOf, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOOf x 13 = 28 * x ^ 1 + 120 * x ^ 3 + 220 * x ^ 5 + 184 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOOf, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOOf x 14 = 32 * x ^ 1 + 108 * x ^ 3 + 104 * x ^ 5 + 36 * x ^ 7 + 4 * x ^ 9 := by
    simp only [BOOf, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOOf x 13 = 8 + 56 * x ^ 2 + 76 * x ^ 4 + 32 * x ^ 6 + 4 * x ^ 8 := by
    simp only [BOOf, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOOf x n) (fun n => BOOf x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 192 + 1568 * x ^ 2 + 7313 * x ^ 4 + 23870 * x ^ 6 + 50719 * x ^ 8 + 66822 * x ^ 10 + 54586 * x ^ 12 + 27904 * x ^ 14 + 8888 * x ^ 16 + 1706 * x ^ 18 + 180 * x ^ 20 + 8 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOOf x n) (fun n => BOOf x n) (fun _ => 0) (13 + 1) 13
      = 160 * x ^ 1 + 1512 * x ^ 3 + 7862 * x ^ 5 + 23051 * x ^ 7 + 37985 * x ^ 9 + 36461 * x ^ 11 + 21040 * x ^ 13 + 7364 * x ^ 15 + 1524 * x ^ 17 + 171 * x ^ 19 + 8 * x ^ 21 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOOf x n) (fun n => BOOf x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOOf x n) (fun n => BOOf x n) (fun _ => 0) 13 13
      = 128 + 1488 * x ^ 2 + 8881 * x ^ 4 + 32690 * x ^ 6 + 70651 * x ^ 8 + 90159 * x ^ 10 + 70074 * x ^ 12 + 33924 * x ^ 14 + 10240 * x ^ 16 + 1868 * x ^ 18 + 188 * x ^ 20 + 8 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h
noncomputable def AOOte (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + x * S x (n - 1) + S x 5 * S x (n - 3) + x * S x (n - 3) + 4 * S x (n - 12)
noncomputable def BOOte (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 1) + 2 * S x (n - 3) + 2 * S x 5 * S x (n - 12) + 2 * x * S x (n - 12)
set_option maxHeartbeats 1000000 in
theorem certOOte (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOOte x n ^ 2 + BOOte x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOOte x n) := by
    unfold AOOte
    exact Rec.add (Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 1) (by omega)).mul (x))) ((Rec_S x (m := 13) (k := 3) (by omega)).mul (S x 5))) ((Rec_S x (m := 13) (k := 3) (by omega)).mul (x))) ((Rec_S x (m := 13) (k := 12) (by omega)).mul (4))
  have rB : Rec x 13 (fun n => BOOte x n) := by
    unfold BOOte
    exact Rec.add (Rec.add (Rec.add ((Rec_S x (m := 13) (k := 1) (by omega)).mul (2)) ((Rec_S x (m := 13) (k := 3) (by omega)).mul (2))) ((Rec_S x (m := 13) (k := 12) (by omega)).mul (2 * S x 5))) ((Rec_S x (m := 13) (k := 12) (by omega)).mul (2 * x))
  have a14 : AOOte x 14 = 5 + 49 * x ^ 2 + 226 * x ^ 4 + 349 * x ^ 6 + 246 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOOte, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOOte x 13 = 11 * x ^ 1 + 102 * x ^ 3 + 216 * x ^ 5 + 184 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOOte, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOOte x 14 = 28 * x ^ 1 + 112 * x ^ 3 + 154 * x ^ 5 + 88 * x ^ 7 + 22 * x ^ 9 + 2 * x ^ 11 := by
    simp only [BOOte, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOOte x 13 = 4 + 50 * x ^ 2 + 100 * x ^ 4 + 70 * x ^ 6 + 20 * x ^ 8 + 2 * x ^ 10 := by
    simp only [BOOte, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOOte x n) (fun n => BOOte x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 231 + 2598 * x ^ 2 + 13660 * x ^ 4 + 40712 * x ^ 6 + 70245 * x ^ 8 + 74124 * x ^ 10 + 49910 * x ^ 12 + 21796 * x ^ 14 + 6106 * x ^ 16 + 1050 * x ^ 18 + 100 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOOte x n) (fun n => BOOte x n) (fun _ => 0) (13 + 1) 13
      = 473 * x ^ 1 + 4471 * x ^ 3 + 17898 * x ^ 5 + 37504 * x ^ 7 + 45847 * x ^ 9 + 34764 * x ^ 11 + 16754 * x ^ 13 + 5098 * x ^ 15 + 940 * x ^ 17 + 95 * x ^ 19 + 4 * x ^ 21 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOOte x n) (fun n => BOOte x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOOte x n) (fun n => BOOte x n) (fun _ => 0) 13 13
      = 215 + 3677 * x ^ 2 + 20756 * x ^ 4 + 59560 * x ^ 6 + 97433 * x ^ 8 + 97641 * x ^ 10 + 62542 * x ^ 12 + 26002 * x ^ 14 + 6942 * x ^ 16 + 1140 * x ^ 18 + 104 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h
noncomputable def AOOfe (x : ℝ) (n : ℕ) : ℝ := S x (n + 2) + 2 * S x 4 * S x (n - 2) + S x (n - 2) + 4 * S x (n - 12)
noncomputable def BOOfe (x : ℝ) (n : ℕ) : ℝ := 2 * S x (n - 3) + 4 * S x (n - 5) + 2 * S x (n - 7)
set_option maxHeartbeats 1000000 in
theorem certOOfe (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) :
    AOOfe x n ^ 2 + BOOfe x n ^ 2 < F n x ^ 2 := by
  have s1 : S x 1 = 0 := by simp [S]
  have s2 : S x 2 = 1 := S_two x
  have s3 : S x 3 = x := S_three x
  have s4 : S x 4 = 1 + 1 * x ^ 2 := by rw [S_rec, s3, s2]; ring
  have s5 : S x 5 = 2 * x ^ 1 + 1 * x ^ 3 := by rw [S_rec, s4, s3]; ring
  have s6 : S x 6 = 1 + 3 * x ^ 2 + 1 * x ^ 4 := by rw [S_rec, s5, s4]; ring
  have s7 : S x 7 = 3 * x ^ 1 + 4 * x ^ 3 + 1 * x ^ 5 := by rw [S_rec, s6, s5]; ring
  have s8 : S x 8 = 1 + 6 * x ^ 2 + 5 * x ^ 4 + 1 * x ^ 6 := by rw [S_rec, s7, s6]; ring
  have s9 : S x 9 = 4 * x ^ 1 + 10 * x ^ 3 + 6 * x ^ 5 + 1 * x ^ 7 := by rw [S_rec, s8, s7]; ring
  have s10 : S x 10 = 1 + 10 * x ^ 2 + 15 * x ^ 4 + 7 * x ^ 6 + 1 * x ^ 8 := by rw [S_rec, s9, s8]; ring
  have s11 : S x 11 = 5 * x ^ 1 + 20 * x ^ 3 + 21 * x ^ 5 + 8 * x ^ 7 + 1 * x ^ 9 := by rw [S_rec, s10, s9]; ring
  have s12 : S x 12 = 1 + 15 * x ^ 2 + 35 * x ^ 4 + 28 * x ^ 6 + 9 * x ^ 8 + 1 * x ^ 10 := by rw [S_rec, s11, s10]; ring
  have s13 : S x 13 = 6 * x ^ 1 + 35 * x ^ 3 + 56 * x ^ 5 + 36 * x ^ 7 + 10 * x ^ 9 + 1 * x ^ 11 := by rw [S_rec, s12, s11]; ring
  have s14 : S x 14 = 1 + 21 * x ^ 2 + 70 * x ^ 4 + 84 * x ^ 6 + 45 * x ^ 8 + 11 * x ^ 10 + 1 * x ^ 12 := by rw [S_rec, s13, s12]; ring
  have s15 : S x 15 = 7 * x ^ 1 + 56 * x ^ 3 + 126 * x ^ 5 + 120 * x ^ 7 + 55 * x ^ 9 + 12 * x ^ 11 + 1 * x ^ 13 := by rw [S_rec, s14, s13]; ring
  have s16 : S x 16 = 1 + 28 * x ^ 2 + 126 * x ^ 4 + 210 * x ^ 6 + 165 * x ^ 8 + 66 * x ^ 10 + 13 * x ^ 12 + 1 * x ^ 14 := by rw [S_rec, s15, s14]; ring
  have rA : Rec x 13 (fun n => AOOfe x n) := by
    unfold AOOfe
    exact Rec.add (Rec.add (Rec.add (Rec_S' x 13 2) ((Rec_S x (m := 13) (k := 2) (by omega)).mul (2 * S x 4))) (Rec_S x (m := 13) (k := 2) (by omega))) ((Rec_S x (m := 13) (k := 12) (by omega)).mul (4))
  have rB : Rec x 13 (fun n => BOOfe x n) := by
    unfold BOOfe
    exact Rec.add (Rec.add ((Rec_S x (m := 13) (k := 3) (by omega)).mul (2)) ((Rec_S x (m := 13) (k := 5) (by omega)).mul (4))) ((Rec_S x (m := 13) (k := 7) (by omega)).mul (2))
  have a14 : AOOfe x 14 = 8 + 75 * x ^ 2 + 261 * x ^ 4 + 364 * x ^ 6 + 248 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [AOOfe, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have a13 : AOOfe x 13 = 22 * x ^ 1 + 126 * x ^ 3 + 229 * x ^ 5 + 186 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [AOOfe, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b14 : BOOfe x 14 = 32 * x ^ 1 + 88 * x ^ 3 + 68 * x ^ 5 + 20 * x ^ 7 + 2 * x ^ 9 := by
    simp only [BOOfe, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have b13 : BOOfe x 13 = 8 + 50 * x ^ 2 + 52 * x ^ 4 + 18 * x ^ 6 + 2 * x ^ 8 := by
    simp only [BOOfe, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f14 : F 14 x = 16 + 121 * x ^ 2 + 311 * x ^ 4 + 383 * x ^ 6 + 250 * x ^ 8 + 87 * x ^ 10 + 15 * x ^ 12 + 1 * x ^ 14 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have f13 : F 13 x = 40 * x ^ 1 + 158 * x ^ 3 + 245 * x ^ 5 + 188 * x ^ 7 + 74 * x ^ 9 + 14 * x ^ 11 + 1 * x ^ 13 := by
    simp only [F, Nat.reduceAdd, Nat.reduceSub, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]; ring
  have e0 : Dq 1 1 (fun n => F n x) (fun n => AOOfe x n) (fun n => BOOfe x n) (fun _ => 0) (13 + 1) (13 + 1)
      = 192 + 1648 * x ^ 2 + 9160 * x ^ 4 + 30448 * x ^ 6 + 57470 * x ^ 8 + 64638 * x ^ 10 + 45409 * x ^ 12 + 20380 * x ^ 14 + 5814 * x ^ 16 + 1014 * x ^ 18 + 98 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14]; ring
  have e1 : Dq 1 1 (fun n => F n x) (fun n => AOOfe x n) (fun n => BOOfe x n) (fun _ => 0) (13 + 1) 13
      = 208 * x ^ 1 + 2406 * x ^ 3 + 11846 * x ^ 5 + 28842 * x ^ 7 + 38810 * x ^ 9 + 31195 * x ^ 11 + 15564 * x ^ 13 + 4838 * x ^ 15 + 906 * x ^ 17 + 93 * x ^ 19 + 4 * x ^ 21 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have e2 : Dq 1 1 (fun n => F n x) (fun n => AOOfe x n) (fun n => BOOfe x n) (fun _ => 0) (13 + 1) (13 + 1)
      + Dq 1 1 (fun n => F n x) (fun n => AOOfe x n) (fun n => BOOfe x n) (fun _ => 0) 13 13
      = 128 + 1964 * x ^ 2 + 12924 * x ^ 4 + 43572 * x ^ 6 + 79502 * x ^ 8 + 85350 * x ^ 10 + 57049 * x ^ 12 + 24356 * x ^ 14 + 6618 * x ^ 16 + 1102 * x ^ 18 + 102 * x ^ 20 + 4 * x ^ 22 := by
    simp only [Dq, Nat.reduceAdd, a14, b14, f14, a13, b13, f13]; ring
  have h := (cone_le (p := 1) (q := 1) hx (Rec_F x (by omega : 10 ≤ 13)) rA rB (Rec_zero x 13)
    (by rw [e0]; positivity) (by rw [e1]; positivity) (by rw [e2]; positivity) n (by omega) (by omega)).2
    (by rw [e0]; positivity)
  simpa using h
theorem twA_comm (r s n : ℕ) (x : ℝ) : twA r s n x = twA s r n x := by
  unfold twA
  rw [show n + 2 - r - s = n + 2 - s - r by omega]; ring
theorem twB_comm (r s n : ℕ) (x : ℝ) : twB r s n x = twB s r n x := by
  unfold twB
  rw [show n + 2 - r - s = n + 2 - s - r by omega]; ring
theorem twA_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twA r s n x := by
  have h1 := zp_nn hx r
  have h2 := zp_nn hx s
  have h3 : 0 ≤ g2 r := by unfold g2; split <;> norm_num
  have h4 : 0 ≤ g2 s := by unfold g2; split <;> norm_num
  have := S_nn hx (n + 2)
  have := S_nn hx (n + 2 - r)
  have := S_nn hx (n + 2 - s)
  have := S_nn hx (n + 2 - r - s)
  unfold twA; positivity
theorem twB_nn {x : ℝ} (hx : 0 < x) (r s n : ℕ) : 0 ≤ twB r s n x := by
  have h1 := zp_nn hx r
  have h2 := zp_nn hx s
  have h3 : 0 ≤ g2 r := by unfold g2; split <;> norm_num
  have h4 : 0 ≤ g2 s := by unfold g2; split <;> norm_num
  have := S_nn hx (n + 2 - r)
  have := S_nn hx (n + 2 - s)
  have := S_nn hx (n + 2 - r - s)
  unfold twB; positivity
theorem odd_vals (x : ℝ) {a : ℕ} (ha : a % 2 = 1) : zp x a = S x a ∧ g2 a = 2 := by
  have : a % 4 ≠ 2 := by omega
  simp [zp, f2, g2, this, ha]
theorem even_g {s : ℕ} (hs : s % 2 = 0) : g2 s = 0 := by simp [g2, hs]
theorem domOE {x : ℝ} (hx : 0 < x) (n a s : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (ha : 3 ≤ a) (hs : 3 ≤ s)
    (hsum : a + s ≤ n + 1) (oa : a % 2 = 1) (es : s % 2 = 0) :
    twA a s n x ≤ AOE x n ∧ twB a s n x ≤ BOE x n := by
  obtain ⟨za, ga⟩ := odd_vals x oa
  have gs := even_g es
  have hz : 0 ≤ S x 6 + 2 := by have := S_nn hx 6; linarith
  have E1 : zp x s * S x (n + 2 - s) ≤ (S x 6 + 2) * S x (n - 4) := by
    have h := E_le hx s (n + 2) es (by omega) (by omega) (by omega)
    rwa [show n + 2 - 6 = n - 4 by omega] at h
  have E2 : zp x s * S x (n - 1 - s) ≤ (S x 6 + 2) * S x (n - 7) := by
    have h := E_le hx s (n - 1) es (by omega) (by omega) (by omega)
    rwa [show n - 1 - 6 = n - 7 by omega] at h
  have Q1 : S x a * S x (n + 2 - a) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ ha (by omega) (by omega)
  have T : S x a * zp x s * S x (n + 2 - a - s) ≤ (S x 6 + 2) * S x 4 * S x (n - 8) := by
    have hz8 : 0 ≤ (S x 6 + 2) * S x 4 * S x (n - 8) := mul_nonneg (mul_nonneg hz (S_nn hx _)) (S_nn hx _)
    by_cases a3 : a = 3
    · subst a3
      rw [show n + 2 - 3 - s = n - 1 - s by omega]
      have m1 := mul_le_mul_of_nonneg_left E2 (S_nn hx 3)
      have m2 := mul_le_mul_of_nonneg_left (Q4le hx 3 (n - 7) (n - 8) (by omega) (by omega) (by omega)) hz
      nlinarith [m1, m2]
    by_cases c : n + 2 - a - s = 1
    · rw [c, show S x 1 = 0 by simp [S], mul_zero]; exact hz8
    have q := Q4le hx a (n + 2 - a - s) (n - 2 - s) ha (by omega) (by omega)
    have h := E_le hx s (n - 2) es (by omega) (by omega) (by omega)
    rw [show n - 2 - 6 = n - 8 by omega] at h
    have m1 := mul_le_mul_of_nonneg_left q (zp_nn hx s)
    have m2 := mul_le_mul_of_nonneg_left h (S_nn hx 4)
    nlinarith [m1, m2]
  constructor
  · unfold twA AOE
    rw [za, gs, mul_zero, add_zero]
    linarith
  · unfold twB BOE
    rw [ga, gs]
    have m1 : S x (n + 2 - a) ≤ S x (n - 1) := mono' hx (by omega) (by omega)
    have m2 : S x (n + 2 - a - s) ≤ S x (n - 1 - s) := mono' hx (by omega) (by omega)
    have m3 := mul_le_mul_of_nonneg_left m2 (zp_nn hx s)
    linarith
theorem domOOt {x : ℝ} (hx : 0 < x) (n b : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (hb : 5 ≤ b) (hsum : b + 5 ≤ n)
    (ob : b % 2 = 1) : twA 3 b n x ≤ AOOt x n ∧ twB 3 b n x ≤ BOOt x n := by
  obtain ⟨za, ga⟩ := odd_vals x (a := 3) (by omega)
  obtain ⟨zb, gb⟩ := odd_vals x ob
  have Q1 : S x b * S x (n + 2 - b) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have Q2 : S x b * S x (n - 1 - b) ≤ S x 4 * S x (n - 5) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have m1 : S x (n - 1 - b) ≤ S x (n - 6) := mono' hx (by omega) (by omega)
  have m2 : S x (n + 2 - b) ≤ S x (n - 3) := mono' hx (by omega) (by omega)
  have m3 := mul_le_mul_of_nonneg_left Q2 hx.le
  have m4 := mul_le_mul_of_nonneg_left m1 hx.le
  constructor
  · unfold twA AOOt
    rw [za, zb, ga, gb, show n + 2 - 3 - b = n - 1 - b by omega, show n + 2 - 3 = n - 1 by omega, S_three]
    nlinarith [Q1, m1, m3]
  · unfold twB BOOt
    rw [za, zb, ga, gb, show n + 2 - 3 - b = n - 1 - b by omega, show n + 2 - 3 = n - 1 by omega, S_three]
    nlinarith [Q2, m2, m4]
theorem domOOf {x : ℝ} (hx : 0 < x) (n a b : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (ha : 5 ≤ a) (hab : a ≤ b)
    (hsum : a + b + 2 ≤ n) (oa : a % 2 = 1) (ob : b % 2 = 1) : twA a b n x ≤ AOOf x n ∧ twB a b n x ≤ BOOf x n := by
  obtain ⟨za, ga⟩ := odd_vals x oa
  obtain ⟨zb, gb⟩ := odd_vals x ob
  have Q1 : S x a * S x (n + 2 - a) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have Q2 : S x b * S x (n + 2 - b) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have T : S x a * S x b * S x (n + 2 - a - b) ≤ S x 4 * S x 4 * S x (n - 6) := by
    have q1 := Q4le hx b (n + 2 - a - b) (n - 2 - a) (by omega) (by omega) (by omega)
    have q2 := Q4le hx a (n - 2 - a) (n - 6) (by omega) (by omega) (by omega)
    have m1 := mul_le_mul_of_nonneg_left q1 (S_nn hx a)
    have m2 := mul_le_mul_of_nonneg_left q2 (S_nn hx 4)
    nlinarith [m1, m2]
  have m1 : S x (n + 2 - a - b) ≤ S x (n - 8) := mono' hx (by omega) (by omega)
  have m2 : S x (n + 2 - a) ≤ S x (n - 3) := mono' hx (by omega) (by omega)
  have m3 : S x (n + 2 - b) ≤ S x (n - 3) := mono' hx (by omega) (by omega)
  have m4 : S x b * S x (n + 2 - a - b) ≤ S x 4 * S x (n - 7) := by
    have m : S x (n + 2 - a - b) ≤ S x (n - 3 - b) := mono' hx (by omega) (by omega)
    exact (mul_le_mul_of_nonneg_left m (S_nn hx b)).trans (Q4le hx _ _ _ (by omega) (by omega) (by omega))
  have m5 : S x a * S x (n + 2 - a - b) ≤ S x 4 * S x (n - 7) := by
    have m : S x (n + 2 - a - b) ≤ S x (n - 3 - a) := mono' hx (by omega) (by omega)
    exact (mul_le_mul_of_nonneg_left m (S_nn hx a)).trans (Q4le hx _ _ _ (by omega) (by omega) (by omega))
  constructor
  · unfold twA AOOf
    rw [za, zb, ga, gb]
    nlinarith [Q1, Q2, T, m1]
  · unfold twB BOOf
    rw [za, zb, ga, gb]
    nlinarith [m2, m3, m4, m5]
theorem domOOte {x : ℝ} (hx : 0 < x) (n b : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (hsum : 3 + b = n) :
    twA 3 b n x ≤ AOOte x n ∧ twB 3 b n x ≤ BOOte x n := by
  obtain ⟨za, ga⟩ := odd_vals x (a := 3) (by omega)
  obtain ⟨zb, gb⟩ := odd_vals x (a := b) (by omega)
  have h1 : 1 ≤ S x (n - 12) := one_le hx (by omega) (by omega)
  have m1 := mul_le_mul_of_nonneg_left h1 (S_nn hx 5)
  have m2 := mul_le_mul_of_nonneg_left h1 hx.le
  constructor
  · unfold twA AOOte
    rw [za, zb, ga, gb, show n + 2 - 3 - b = 2 by omega, show n + 2 - 3 = n - 1 by omega,
      show n + 2 - b = 5 by omega, show b = n - 3 by omega, S_three, S_two]
    nlinarith [h1]
  · unfold twB BOOte
    rw [za, zb, ga, gb, show n + 2 - 3 - b = 2 by omega, show n + 2 - 3 = n - 1 by omega,
      show n + 2 - b = 5 by omega, show b = n - 3 by omega, S_three, S_two]
    nlinarith [m1, m2]
theorem domOOfe {x : ℝ} (hx : 0 < x) (n a b : ℕ) (hn : 14 ≤ n) (he : n % 2 = 0) (ha : 5 ≤ a) (hab : a ≤ b)
    (hsum : a + b = n) (oa : a % 2 = 1) : twA a b n x ≤ AOOfe x n ∧ twB a b n x ≤ BOOfe x n := by
  have ob : b % 2 = 1 := by omega
  obtain ⟨za, ga⟩ := odd_vals x oa
  obtain ⟨zb, gb⟩ := odd_vals x ob
  have Q1 : S x a * S x (n + 2 - a) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have Q2 : S x b * S x (n + 2 - b) ≤ S x 4 * S x (n - 2) := Q4le hx _ _ _ (by omega) (by omega) (by omega)
  have P : S x a * S x b ≤ S x (n - 2) := by
    have h := prod_le hx a b (by omega) (by omega)
    rwa [show a + b - 2 = n - 2 by omega] at h
  have h1 : 1 ≤ S x (n - 12) := one_le hx (by omega) (by omega)
  have m2 : S x (n + 2 - a) ≤ S x (n - 3) := mono' hx (by omega) (by omega)
  have m3 : S x (n + 2 - b) ≤ S x (n - 5) := mono' hx (by omega) (by omega)
  have m4 : S x b ≤ S x (n - 5) := mono' hx (by omega) (by omega)
  have m5 : S x a ≤ S x (n - 7) := mono' hx (by omega) (by omega)
  constructor
  · unfold twA AOOfe
    rw [za, zb, ga, gb, show n + 2 - a - b = 2 by omega, S_two]
    nlinarith [Q1, Q2, P, h1]
  · unfold twB BOOfe
    rw [za, zb, ga, gb, show n + 2 - a - b = 2 by omega, S_two]
    nlinarith [m2, m3, m4, m5]
theorem sq_lt {a b A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ A) (h2 : b ≤ B) (h : A ^ 2 + B ^ 2 < C) :
    a ^ 2 + b ^ 2 < C :=
  lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ ha h1 2) (pow_le_pow_left₀ hb h2 2)) h
theorem nn : ITwoN := by
  intro n r s hn he hr hrs hsum hodd h33 x hx
  have fin : ∀ {a b : ℕ} {A B : ℝ}, twA a b n x ≤ A ∧ twB a b n x ≤ B → A ^ 2 + B ^ 2 < F n x ^ 2 →
      twA a b n x ^ 2 + twB a b n x ^ 2 < F n x ^ 2 :=
    fun h c => sq_lt (twA_nn hx _ _ _) (twB_nn hx _ _ _) h.1 h.2 c
  by_cases or : r % 2 = 1
  · by_cases os : s % 2 = 1
    · by_cases r3 : r = 3
      · subst r3
        by_cases e : 3 + s = n
        · exact fin (domOOte hx n s hn he e) (certOOte x hx n hn he)
        exact fin (domOOt hx n s hn he (by omega) (by omega) os) (certOOt x hx n hn he)
      by_cases e : r + s = n
      · exact fin (domOOfe hx n r s hn he (by omega) hrs e or) (certOOfe x hx n hn he)
      exact fin (domOOf hx n r s hn he (by omega) hrs (by omega) or os) (certOOf x hx n hn he)
    exact fin (domOE hx n r s hn he hr (by omega) hsum or (by omega)) (certOE x hx n hn he)
  have os : s % 2 = 1 := by omega
  rw [twA_comm, twB_comm]
  exact fin (domOE hx n s r hn he (by omega) hr (by omega) os (by omega)) (certOE x hx n hn he)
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
def Goal (n r s : ℕ) : Prop :=
  ∃ k : Fin 4, ∀ x : ℝ, 0 < x → wd k x * (twA r s n x ^ 2 + twB r s n x ^ 2) ≤ wn k x * F n x ^ 2
theorem finish (n r s : ℕ) (k : Fin 4) (A B : ℝ → ℕ → ℝ)
    (cert : ∀ x : ℝ, 0 < x → wd k x * (A x (n + 2) ^ 2 + B x (n + 2) ^ 2) ≤ wn k x * F n x ^ 2)
    (dom : ∀ x : ℝ, 0 < x → (0 ≤ twA r s n x ∧ twA r s n x ≤ A x (n + 2)) ∧ (0 ≤ twB r s n x ∧ twB r s n x ≤ B x (n + 2))) :
    Goal n r s := by
  refine ⟨k, fun x hx => le_trans ?_ (cert x hx)⟩
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := dom x hx
  have hw : 0 ≤ wd k x := by
    fin_cases k <;> simp only [wd] <;> positivity
  exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ a0 a1 2) (pow_le_pow_left₀ b0 b1 2)) hw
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
theorem pS (g : ℕ → ℕ) : Poly (fun n x => S x (g n)) (fun n => Sp (g n)) := fun _ x => (ev_Sp x _).symm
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
abbrev Tm := ℤ × List ℕ × ℕ × ℕ
def tm (t : Tm) (n : ℕ) (x : ℝ) : ℝ := (t.1 : ℝ) * (t.2.1.map (S x)).prod * S x (n + 2 - t.2.2.1) * (x ^ 2 - 4) ^ t.2.2.2
def cmp (L : List Tm) (n : ℕ) (x : ℝ) : ℝ := (L.map fun t => tm t n x).sum
def pprod : List ℕ → List ℤ
  | [] => [1]
  | f :: l => pmul (Sp f) (pprod l)
def upow : ℕ → List ℤ
  | 0 => [1]
  | j + 1 => pmul [-4, 0, 1] (upow j)
def tmP (t : Tm) (n : ℕ) : List ℤ := pmul (psm t.1 (pprod t.2.1)) (pmul (Sp (n + 2 - t.2.2.1)) (upow t.2.2.2))
def cmpP : List Tm → ℕ → List ℤ
  | [], _ => []
  | t :: L, n => padd (tmP t n) (cmpP L n)
theorem ev_pprod (x : ℝ) : ∀ l, ev (pprod l) x = (l.map (S x)).prod
  | [] => by simp [pprod]
  | f :: l => by simp only [pprod, ev_mul, ev_Sp, ev_pprod x l, List.map_cons, List.prod_cons]
theorem ev_upow (x : ℝ) : ∀ j, ev (upow j) x = (x ^ 2 - 4) ^ j
  | 0 => by simp [upow]
  | j + 1 => by
    have e : ev [-4, 0, 1] x = x ^ 2 - 4 := by simp; ring
    rw [upow, ev_mul, ev_upow x j, e, pow_succ' (x ^ 2 - 4)]
theorem p_cmp (L : List Tm) : Poly (cmp L) (cmpP L) := by
  intro n x
  induction L with
  | nil => rfl
  | cons t L ih =>
    have e : cmp (t :: L) n x = tm t n x + cmp L n x := by simp [cmp]
    rw [e, ih, cmpP, ev_add, tmP, ev_mul, ev_sm, ev_mul, ev_pprod, ev_Sp, ev_upow, tm]
    ring
theorem r_cmp {m : ℕ} : ∀ L : List Tm, (∀ t ∈ L, t.2.2.1 ≤ m + 2) → RecF m (cmp L) := by
  intro L h
  refine r_sum (fun t n x => tm t n x) L (fun t ht => ?_)
  have e : (fun n x => tm t n x)
      = fun n x => ((t.1 : ℝ) * (t.2.1.map (S x)).prod * (x ^ 2 - 4) ^ t.2.2.2) * S x (n + 2 - t.2.2.1) := by
    funext n x
    unfold tm
    ring
  rw [e]
  exact rMul (fun x => (t.1 : ℝ) * (t.2.1.map (S x)).prod * (x ^ 2 - 4) ^ t.2.2.2) (rS (h t ht))
theorem S_mono {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i ≤ j) (hp : (j - i) % 2 = 0) : S x i ≤ S x j :=
  Bic.BicEven.mono' hx h hp
end Tri.TriStep

end

section

namespace Tri.Num2
open Bic Tri Tri.TriStep
theorem S_split (x : ℝ) (m : ℕ) : ∀ n, S x (m + n) = S x (m + 1) * S x (n + 1) + S x m * S x n := by
  have key : ∀ n, S x (m + n) = S x (m + 1) * S x (n + 1) + S x m * S x n ∧
      S x (m + (n + 1)) = S x (m + 1) * S x (n + 2) + S x m * S x (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp [S]
      · simp [S, mul_comm]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + (n + 1 + 1) = (m + n) + 2 by ring, S_rec, show m + n + 1 = m + (n + 1) by ring, ih.1, ih.2,
        show n + 1 + 2 = (n + 1) + 2 by ring, S_rec x (n + 1), show n + 1 + 1 = n + 2 by ring, S_rec x n]
      ring
  exact fun n => (key n).1
theorem S_casc (x : ℝ) : ∀ c, x * S x c * S x (c + 1) + S x c ^ 2 - S x (c + 1) ^ 2 = (-1) ^ c
  | 0 => by simp [S]
  | c + 1 => by
    have ih := S_casc x c
    have e : ((-1 : ℝ)) ^ (c + 1) = -((-1) ^ c) := by ring
    rw [show c + 1 + 1 = c + 2 by ring, S_rec, e, ← ih]
    ring
theorem S_exch (x : ℝ) (c i j : ℕ) :
    S x c * S x (c + i + j) = S x (c + i) * S x (c + j) + (-1) ^ c * (S x (i + 1) * S x (j + 1)) := by
  have h1 : S x (c + i + j) = S x (c + 1) * S x (i + j + 1) + S x c * S x (i + j) := by
    rw [add_assoc]; exact S_split x c (i + j)
  have h2 : S x (i + j + 1) = S x (i + 2) * S x (j + 1) + S x (i + 1) * S x j := by
    rw [show i + j + 1 = (i + 1) + j by ring]; exact S_split x (i + 1) j
  rw [h1, h2, S_split x i j, S_split x c i, S_split x c j, S_rec x i, ← S_casc x c]
  ring
theorem E1 {x : ℝ} (hx : 0 < x) {a b c : ℕ} (hc : c % 2 = 0) (ha : c ≤ a) (hb : c ≤ b ∨ b % 2 = 1) :
    S x a * S x b ≤ S x c * S x (a + b - c) := by
  by_cases h : c ≤ b
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show c + i + (c + j) - c = c + i + j by omega, S_exch, (Nat.even_iff.2 hc).neg_one_pow, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (S_nn hx _) (S_nn hx _))
  · have hbo : b % 2 = 1 := by omega
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show b ≤ c by omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ha
    have e := S_exch x b i j
    rw [(Nat.odd_iff.2 hbo).neg_one_pow, ← hi, show c + j = a by omega, show b + j = a + b - c by omega] at e
    have p : 0 ≤ S x (i + 1) * S x (j + 1) := mul_nonneg (S_nn hx _) (S_nn hx _)
    linarith [mul_comm (S x a) (S x b)]
theorem E2 {x : ℝ} (hx : 0 < x) {a b c : ℕ} (hc : c % 2 = 0) (ha : a % 2 = 1) (hb : b % 2 = 1) (h : c ≤ a + b) :
    S x a * S x b ≤ S x c * S x (a + b - c) := by
  by_cases h1 : c ≤ a
  · exact E1 hx hc h1 (Or.inr hb)
  by_cases h2 : c ≤ b
  · have := E1 hx hc h2 (Or.inr ha)
    rwa [mul_comm, add_comm b a] at this
  have := E1 hx (a := a) (b := b) (c := a + b - c) (by omega) (by omega) (Or.inl (by omega))
  rw [show a + b - (a + b - c) = c by omega, mul_comm (S x (a + b - c))] at this
  exact this
def pS (x : ℝ) (l : List ℕ) : ℝ := (l.map (S x)).prod
theorem pS_nil (x : ℝ) : pS x [] = 1 := rfl
theorem pS_cons (x : ℝ) (a : ℕ) (l : List ℕ) : pS x (a :: l) = S x a * pS x l := by simp [pS]
theorem pS_nn {x : ℝ} (hx : 0 < x) : ∀ l, 0 ≤ pS x l
  | [] => by simp [pS]
  | a :: l => by rw [pS_cons]; exact mul_nonneg (S_nn hx a) (pS_nn hx l)
theorem pS_perm (x : ℝ) {l l' : List ℕ} (h : l.Perm l') : pS x l = pS x l' := (h.map _).prod_eq
def Mt (b i : ℕ) : Prop := b ≤ i ∧ (i - b) % 2 = 0
def ins (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: ins a l
def isort : List ℕ → List ℕ
  | [] => []
  | a :: l => ins a (isort l)
theorem ins_perm (a : ℕ) : ∀ l, (ins a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((ins_perm a l).cons b).trans (List.Perm.swap a b l)
theorem isort_perm : ∀ l, (isort l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (ins_perm a _).trans ((isort_perm l).cons a)
def merge : ℕ → List ℕ → List ℕ → Option (List ℕ × ℕ)
  | _, [], _ => none
  | _, [l], C => some (C, l)
  | 0, _, _ => none
  | f + 1, a0 :: b0 :: rest, C =>
    match (a0 :: b0 :: rest).find? (fun a => a % 2 == 0) with
    | some a =>
      match (a0 :: b0 :: rest).erase a with
      | b :: r => if a % 2 = 0 ∧ (a ≤ b ∨ b % 2 = 1) then merge f (b :: r) (a :: C) else none
      | [] => none
    | none =>
      if a0 % 2 = 1 ∧ b0 % 2 = 1 then
        merge f (ins (a0 + b0 - 2 * ((a0 + b0) / 4)) rest) (2 * ((a0 + b0) / 4) :: C)
      else none
theorem match_perm {l u v : List ℕ} (h : l.Perm u) (m : List.Forall₂ Mt u v) :
    ∃ w, List.Forall₂ Mt l w ∧ w.Perm v :=
  List.perm_comp_forall₂ h m
theorem merge_one {x : ℝ} {l lb : ℕ} {C C' : List ℕ} (h : some (C, l) = some (C', lb)) (is : List ℕ)
    (m : List.Forall₂ Mt [l] is) : ∃ l, Mt lb l ∧ pS x C * pS x is ≤ pS x C' * S x l ∧ C.sum + is.sum = C'.sum + l := by
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  cases m with
  | cons hm t =>
    cases t
    exact ⟨_, hm, by simp [pS], by simp⟩
theorem merge_sound {x : ℝ} (hx : 0 < x) : ∀ (f : ℕ) (F C C' : List ℕ) (lb : ℕ), merge f F C = some (C', lb) →
    ∀ is, List.Forall₂ Mt F is → ∃ l, Mt lb l ∧ pS x C * pS x is ≤ pS x C' * S x l ∧ C.sum + is.sum = C'.sum + l := by
  intro f
  induction f with
  | zero =>
    intro F C C' lb h is m
    match F, h, m with
    | [], h, _ => simp [merge] at h
    | [l], h, m => exact merge_one (by simpa [merge] using h) is m
    | _ :: _ :: _, h, _ => simp [merge] at h
  | succ f ih =>
    intro F C C' lb h is m
    match F, h, m with
    | [], h, _ => simp [merge] at h
    | [l], h, m => exact merge_one (by simpa [merge] using h) is m
    | a0 :: b0 :: rest, h, m =>
      rw [merge] at h
      split at h
      · rename_i a hfind
        have ha : a ∈ a0 :: b0 :: rest := List.mem_of_find?_eq_some hfind
        split at h
        swap
        · simp at h
        rename_i b r herase
        split at h
        swap
        · simp at h
        rename_i hc
        have p : (a :: b :: r).Perm (a0 :: b0 :: rest) := by
          rw [← herase]; exact (List.perm_cons_erase ha).symm
        obtain ⟨w, mw, pw⟩ := match_perm p m
        cases mw with
        | @cons _ ia _ w1 ma t1 =>
          cases t1 with
          | @cons _ ib _ w2 mb t2 =>
            unfold Mt at ma mb
            have mb' : List.Forall₂ Mt (b :: r) ((ia + ib - a) :: w2) :=
              List.Forall₂.cons (by unfold Mt; omega) t2
            obtain ⟨l, ml, hle, hsum⟩ := ih _ _ C' lb h _ mb'
            refine ⟨l, ml, le_trans ?_ hle, ?_⟩
            · have key : S x ia * S x ib ≤ S x a * S x (ia + ib - a) := by
                refine E1 hx hc.1 ma.1 ?_
                rcases hc.2 with h1 | h1
                · exact Or.inl (le_trans h1 mb.1)
                · exact Or.inr (by omega)
              rw [← pS_perm x pw]
              simp only [pS_cons]
              have q : 0 ≤ pS x C * pS x w2 := mul_nonneg (pS_nn hx _) (pS_nn hx _)
              nlinarith [mul_le_mul_of_nonneg_right key q]
            · have e := pw.sum_eq
              simp only [List.sum_cons] at hsum e ⊢
              omega
      · split at h
        swap
        · simp at h
        rename_i hc
        cases m with
        | @cons _ ia _ w1 ma t1 =>
          cases t1 with
          | @cons _ ib _ w2 mb t2 =>
            unfold Mt at ma mb
            have mc : List.Forall₂ Mt ((a0 + b0 - 2 * ((a0 + b0) / 4)) :: rest) ((ia + ib - 2 * ((a0 + b0) / 4)) :: w2) :=
              List.Forall₂.cons (by unfold Mt; omega) t2
            obtain ⟨w, mw, pw⟩ := match_perm (ins_perm _ _) mc
            obtain ⟨l, ml, hle, hsum⟩ := ih _ _ C' lb h _ mw
            refine ⟨l, ml, le_trans ?_ hle, ?_⟩
            · have key : S x ia * S x ib ≤ S x (2 * ((a0 + b0) / 4)) * S x (ia + ib - 2 * ((a0 + b0) / 4)) :=
                E2 hx (by omega) (by omega) (by omega) (by omega)
              rw [pS_perm x pw]
              simp only [pS_cons]
              have q : 0 ≤ pS x C * pS x w2 := mul_nonneg (pS_nn hx _) (pS_nn hx _)
              nlinarith [mul_le_mul_of_nonneg_right key q]
            · have e := pw.sum_eq
              simp only [List.sum_cons] at hsum e ⊢
              omega
abbrev Tm := ℕ × List ℕ × ℕ
def tv (n : ℕ) (x : ℝ) (t : Tm) : ℝ := (t.1 : ℝ) * pS x t.2.1 * S x (n + 2 - t.2.2)
def val (L : List Tm) (n : ℕ) (x : ℝ) : ℝ := (L.map (tv n x)).sum
theorem val_cons (t : Tm) (L : List Tm) (n : ℕ) (x : ℝ) : val (t :: L) n x = tv n x t + val L n x := by simp [val]
theorem tv_nn {x : ℝ} (hx : 0 < x) (n : ℕ) (t : Tm) : 0 ≤ tv n x t :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pS_nn hx _)) (S_nn hx _)
def lexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | a :: l, b :: m => Nat.blt a b || (a == b && lexLt l m)
def tins (t : Tm) : List Tm → List Tm
  | [] => [t]
  | h :: l =>
    if t.2.2 = h.2.2 ∧ t.2.1 = h.2.1 then (t.1 + h.1, h.2.1, h.2.2) :: l
    else if Nat.blt t.2.2 h.2.2 || (t.2.2 == h.2.2 && lexLt t.2.1 h.2.1) then t :: h :: l
    else h :: tins t l
theorem val_tins (t : Tm) (n : ℕ) (x : ℝ) : ∀ L, val (tins t L) n x = tv n x t + val L n x
  | [] => by simp [tins, val]
  | h :: l => by
    unfold tins
    split
    · rename_i e
      simp only [val_cons]
      unfold tv
      rw [e.1, e.2]
      push_cast
      ring
    · split
      · simp only [val_cons]
      · simp only [val_cons, val_tins t n x l]
        ring
def collect (L : List Tm) : List Tm := L.foldr tins []
theorem val_collect (n : ℕ) (x : ℝ) : ∀ L, val (collect L) n x = val L n x
  | [] => rfl
  | t :: l => by
    have e : collect (t :: l) = tins t (collect l) := rfl
    rw [e, val_tins, val_cons, val_collect n x l]
def norm (t : Tm) : Tm :=
  if t.2.1.contains 1 then (0, [], 0) else (t.1, isort (t.2.1.filter (fun a => a != 0 && a != 2)), t.2.2)
theorem pS_filter (x : ℝ) : ∀ l, pS x (l.filter (fun a => a != 0 && a != 2)) = pS x l
  | [] => rfl
  | a :: l => by
    by_cases h0 : a = 0
    · subst h0
      simp [pS_cons, S, pS_filter x l]
    by_cases h2 : a = 2
    · subst h2
      simp [pS_cons, S, pS_filter x l]
    have e : (a != 0 && a != 2) = true := by simp [h0, h2]
    rw [List.filter_cons_of_pos (p := fun a => a != 0 && a != 2) e, pS_cons, pS_cons, pS_filter x l]
theorem tv_norm (n : ℕ) (x : ℝ) (t : Tm) : tv n x (norm t) = tv n x t := by
  unfold norm
  split
  · rename_i h
    have h1 : (1 : ℕ) ∈ t.2.1 := by simpa using h
    have z : pS x t.2.1 = 0 := by
      unfold pS
      apply List.prod_eq_zero
      exact List.mem_map.2 ⟨1, h1, by simp [S]⟩
    simp [tv, z]
  · simp only [tv]
    rw [pS_perm x (isort_perm _), pS_filter]
inductive Op | o | s | f | g
structure Acc where
  c : ℕ
  C : List ℕ
  Fr : List ℕ
  J : ℕ
  jf : Bool
  Rb : ℕ
  Rf : Bool
def Acc.const (a : Acc) (l : ℕ) (fr : Bool) : Acc :=
  { a with c := a.c * 2, J := a.J + l, jf := a.jf || fr }
def step (a : Acc) : Op → ℕ × Bool → Option Acc
  | .o, F => some { a with Rb := a.Rb + F.1, Rf := a.Rf || F.2 }
  | .s, F => some (if F.2 then { a with Fr := F.1 :: a.Fr } else { a with C := F.1 :: a.C })
  | .f, F =>
    if F.1 % 4 = 2 then some (a.const F.1 F.2)
    else if F.2 = true ∧ F.1 % 2 = 0 ∧ (F.1 + 2) % 4 = 2 then some (a.const (F.1 + 2) F.2)
    else none
  | .g, F => if F.1 % 2 = 1 then some (a.const F.1 F.2) else none
def redk (N0 k : ℕ) : ℕ := k - 2 * min ((k - N0 + 1) / 2) (k / 2)
def finish (N0 : ℕ) (a : Acc) : Option Tm :=
  if a.Fr.isEmpty && !a.Rf && a.jf then some (norm (a.c, a.C ++ [a.Rb], N0))
  else
    let Fr := if a.Rf || a.jf then a.Rb :: a.Fr else a.Fr
    let C := if a.Rf || a.jf then a.C else a.Rb :: a.C
    match merge Fr.length (isort Fr) C with
    | some (C', _) => some (norm (a.c, C', redk N0 (a.J + C'.sum)))
    | none => none
structure Fam where
  c1 : ℕ × Bool
  c2 : ℕ × Bool
  c3 : ℕ × Bool
  e : ℕ × Bool
  N0 : ℕ
def bound (F : Fam) (o1 o2 o3 : Op) : Option Tm :=
  match step ⟨1, [], [], 0, false, F.e.1, F.e.2⟩ o1 F.c1 with
  | none => some (0, [], 0)
  | some a1 =>
    match step a1 o2 F.c2 with
    | none => some (0, [], 0)
    | some a2 =>
      match step a2 o3 F.c3 with
      | none => some (0, [], 0)
      | some a3 => finish F.N0 a3
noncomputable def w (x : ℝ) : Op → ℕ → ℝ
  | .o, _ => 1
  | .s, r => S x r
  | .f, r => f2 r
  | .g, r => g2 r
def used : Op → ℕ → ℕ
  | .o, _ => 0
  | _, r => r
theorem g2nn (t : ℕ) : 0 ≤ g2 t := by
  unfold g2
  split <;> norm_num
theorem w_nn {x : ℝ} (hx : 0 < x) (o : Op) (r : ℕ) : 0 ≤ w x o r := by
  cases o
  · exact zero_le_one
  · exact S_nn hx r
  · simp only [w, f2]; split <;> norm_num
  · exact g2nn r
def Ok (F : ℕ × Bool) (r : ℕ) : Prop := r = F.1 ∨ (F.2 = true ∧ F.1 ≤ r ∧ (r - F.1) % 2 = 0)
def Inv (x : ℝ) (a : Acc) (P : ℝ) (U E : ℕ) : Prop :=
  P = 0 ∨ ∃ (is : List ℕ) (d : ℕ), List.Forall₂ Mt a.Fr is ∧ d % 2 = 0 ∧ (a.jf = false → d = 0) ∧
    Ok (a.Rb, a.Rf) E ∧ P ≤ a.c * pS x a.C * pS x is ∧ U = a.J + d + a.C.sum + is.sum
theorem ok_parity {F : ℕ × Bool} {r : ℕ} (h : Ok F r) : F.1 ≤ r ∧ (r - F.1) % 2 = 0 := by
  rcases h with h | h
  · omega
  · exact h.2
theorem step_sound {x : ℝ} (hx : 0 < x) {a : Acc} {P : ℝ} {U E : ℕ} (hP : 0 ≤ P) (h : Inv x a P U E)
    (o : Op) (F : ℕ × Bool) (r : ℕ) (hr : Ok F r) :
    match step a o F with
    | none => P * w x o r = 0
    | some a' => Inv x a' (P * w x o r) (U + used o r) (E + (r - used o r)) := by
  have zero : ∀ a' : Acc, ∀ U' E', P * w x o r = 0 → Inv x a' (P * w x o r) U' E' := fun _ _ _ z => Or.inl z
  have cst : w x o r ≤ 2 → used o r = r → ∀ l, l % 1 = 0 → l ≤ r → (r - l) % 2 = 0 → (F.2 = false → r = l) →
      Inv x (a.const l F.2) (P * w x o r) (U + used o r) (E + (r - used o r)) := by
    intro h2 hu l _ hl hp hfix
    rcases h with h | ⟨is, d, m, hd, hj, hE, hle, hU⟩
    · exact Or.inl (by rw [h, zero_mul])
    refine Or.inr ⟨is, d + (r - l), m, by omega, ?_, ?_, ?_, ?_⟩
    · intro hf
      simp only [Acc.const, Bool.or_eq_false_iff] at hf
      have := hj hf.1
      have := hfix hf.2
      omega
    · rw [hu, Nat.sub_self, add_zero]; exact hE
    · have := mul_le_mul hle h2 (w_nn hx o r) (le_trans hP hle)
      simp only [Acc.const]
      push_cast
      linarith
    · simp only [Acc.const]
      omega
  cases o with
  | o =>
    simp only [step, w, used, mul_one, add_zero, Nat.sub_zero]
    rcases h with h | ⟨is, d, m, hd, hj, hE, hle, hU⟩
    · exact Or.inl h
    refine Or.inr ⟨is, d, m, hd, hj, ?_, hle, hU⟩
    have p := ok_parity hE
    have q := ok_parity hr
    unfold Ok at hE hr ⊢
    simp only [Bool.or_eq_true] at p q ⊢
    rcases hE with hE | hE <;> rcases hr with hr | hr
    · exact Or.inl (by omega)
    · exact Or.inr ⟨Or.inr hr.1, by omega, by omega⟩
    · exact Or.inr ⟨Or.inl hE.1, by omega, by omega⟩
    · exact Or.inr ⟨Or.inl hE.1, by omega, by omega⟩
  | s =>
    have q := ok_parity hr
    simp only [step, w, used, Nat.sub_self, add_zero]
    rcases h with h | ⟨is, d, m, hd, hj, hE, hle, hU⟩
    · exact Or.inl (by rw [h, zero_mul])
    have key := mul_le_mul_of_nonneg_right hle (S_nn hx r)
    split
    · refine Or.inr ⟨r :: is, d, List.Forall₂.cons q m, hd, hj, hE, ?_, ?_⟩
      · rw [pS_cons]
        linarith
      · simp only [List.sum_cons]
        omega
    · rename_i hf
      have er : r = F.1 := by
        rcases hr with hr | hr
        · exact hr
        · exact absurd hr.1 hf
      refine Or.inr ⟨is, d, m, hd, hj, hE, ?_, ?_⟩
      · simp only [pS_cons, ← er]
        linarith
      · simp only [List.sum_cons]
        omega
  | f =>
    have q := ok_parity hr
    have fz : r % 4 ≠ 2 → w x .f r = 0 := fun h => by simp [w, f2, h]
    have f2le : w x .f r ≤ 2 := by simp only [w, f2]; split <;> norm_num
    have hfix : F.2 = false → r = F.1 := by
      intro hf
      rcases hr with hr | hr
      · exact hr
      · rw [hf] at hr; exact absurd hr.1 (by simp)
    by_cases h4 : F.1 % 4 = 2
    · have e : step a .f F = some (a.const F.1 F.2) := by simp [step, h4]
      rw [e]
      exact cst f2le rfl F.1 (by omega) q.1 q.2 hfix
    by_cases hc : F.2 = true ∧ F.1 % 2 = 0 ∧ (F.1 + 2) % 4 = 2
    · have e : step a .f F = some (a.const (F.1 + 2) F.2) := by simp only [step, if_neg h4, if_pos hc]
      rw [e]
      by_cases h2 : r % 4 = 2
      · refine cst f2le rfl (F.1 + 2) (by omega) (by omega) (by omega) ?_
        intro hf
        rw [hc.1] at hf
        exact absurd hf (by simp)
      · exact zero (a.const (F.1 + 2) F.2) _ _ (by rw [fz h2, mul_zero])
    have e : step a .f F = none := by simp only [step, if_neg h4, if_neg hc]
    rw [e]
    have : r % 4 ≠ 2 := by
      intro h2
      apply hc
      rcases hr with hr | hr
      · omega
      · exact ⟨hr.1, by omega, by omega⟩
    simp only [fz this, mul_zero]
  | g =>
    have q := ok_parity hr
    have gle : w x .g r ≤ 2 := by simp only [w, g2]; split <;> norm_num
    have hfix : F.2 = false → r = F.1 := by
      intro hf
      rcases hr with hr | hr
      · exact hr
      · rw [hf] at hr; exact absurd hr.1 (by simp)
    by_cases h1 : F.1 % 2 = 1
    · have e : step a .g F = some (a.const F.1 F.2) := by simp [step, h1]
      rw [e]
      exact cst gle rfl F.1 (by omega) q.1 q.2 hfix
    · have e : step a .g F = none := by simp [step, h1]
      rw [e]
      have : w x .g r = 0 := by
        have : r % 2 ≠ 1 := by omega
        simp [w, g2, this]
      simp only [this, mul_zero]
theorem one_le_S {x : ℝ} (hx : 0 < x) {j : ℕ} (h : j % 2 = 0) : 1 ≤ S x j := by
  have := S_mono hx (i := 0) (j := j) (Nat.zero_le _) (by omega)
  simpa [S] using this
theorem finish_sound {x : ℝ} (hx : 0 < x) {a : Acc} {P : ℝ} {U E n N0 : ℕ} (h : Inv x a P U E)
    (hN : N0 ≤ n + 2) (hNp : (n + 2 - N0) % 2 = 0) (htot : U + E = n + 2) (t : Tm) (ht : finish N0 a = some t) :
    P * S x E ≤ tv n x t := by
  rcases h with h | ⟨is, d, m, hd, hj, hE, hle, hU⟩
  · rw [h, zero_mul]
    exact tv_nn hx n t
  have hle' := mul_le_mul_of_nonneg_right hle (S_nn hx E)
  unfold finish at ht
  split at ht
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc
    obtain ⟨⟨hFr, hRf⟩, _⟩ := hc
    obtain rfl := Option.some.inj ht
    rw [tv_norm]
    rw [hFr] at m
    cases m
    have eE : E = a.Rb := by
      rcases hE with hE | hE
      · exact hE
      · have h1 := hE.1
        simp only [hRf] at h1
        exact absurd h1 (by simp)
    refine le_trans hle' ?_
    have e : pS x (a.C ++ [a.Rb]) = pS x a.C * S x E := by
      rw [eE]
      simp [pS]
    have s1 := one_le_S hx hNp
    have nn : 0 ≤ (a.c : ℝ) * pS x a.C * S x E :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pS_nn hx _)) (S_nn hx _)
    simp only [tv, e, pS_nil, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left s1 nn]
  · have main : ∀ (Fr C : List ℕ) (js : List ℕ) (Q : ℝ), List.Forall₂ Mt Fr js →
        Q ≤ a.c * pS x C * pS x js → n + 2 = a.J + C.sum + js.sum →
        (match merge Fr.length (isort Fr) C with
          | some (C', _) => some (norm (a.c, C', redk N0 (a.J + C'.sum)))
          | none => none) = some t → Q ≤ tv n x t := by
      intro Fr C js Q mj hQ hs hm
      split at hm
      · rename_i C' lb heq
        obtain rfl := Option.some.inj hm
        rw [tv_norm]
        obtain ⟨js', mj', pj⟩ := match_perm (isort_perm Fr) mj
        obtain ⟨l, _, h1, h2⟩ := merge_sound hx _ _ _ _ _ heq js' mj'
        rw [pS_perm x pj] at h1
        rw [pj.sum_eq] at h2
        have el : l = n + 2 - (a.J + C'.sum) := by omega
        have hk : redk N0 (a.J + C'.sum) ≤ a.J + C'.sum ∧ (a.J + C'.sum - redk N0 (a.J + C'.sum)) % 2 = 0 := by
          unfold redk
          omega
        have mono : S x l ≤ S x (n + 2 - redk N0 (a.J + C'.sum)) := by
          obtain ⟨k1, k2⟩ := hk
          generalize redk N0 (a.J + C'.sum) = k at k1 k2 ⊢
          exact S_mono hx (by omega) (by omega)
        have c0 : (0 : ℝ) ≤ a.c := Nat.cast_nonneg _
        refine le_trans hQ ?_
        simp only [tv]
        have h3 := mul_le_mul_of_nonneg_left h1 c0
        have h4 := mul_le_mul_of_nonneg_left mono (mul_nonneg c0 (pS_nn hx C'))
        nlinarith
      · simp at hm
    by_cases hb : (a.Rf || a.jf) = true
    · simp only [hb, if_true] at ht
      have mE : Mt a.Rb (E + d) := by
        have := ok_parity hE
        unfold Mt
        simp only at this
        omega
      refine main (a.Rb :: a.Fr) a.C ((E + d) :: is) _ (List.Forall₂.cons mE m) ?_ ?_ ht
      · have mono : S x E ≤ S x (E + d) := S_mono hx (by omega) (by omega)
        have nn : 0 ≤ (a.c : ℝ) * pS x a.C * pS x is :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pS_nn hx _)) (pS_nn hx _)
        refine le_trans hle' ?_
        rw [pS_cons]
        nlinarith [mul_le_mul_of_nonneg_left mono nn]
      · simp only [List.sum_cons]
        omega
    · simp only [hb, Bool.false_eq_true, if_false] at ht
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hb
      have d0 := hj hb.2
      have eE : E = a.Rb := by
        rcases hE with hE | hE
        · exact hE
        · have h1 := hE.1
          simp only [hb.1] at h1
          exact absurd h1 (by simp)
      refine main a.Fr (a.Rb :: a.C) is _ m ?_ ?_ ht
      · refine le_trans hle' ?_
        rw [pS_cons, ← eE]
        linarith
      · simp only [List.sum_cons]
        omega
noncomputable def mv (x : ℝ) (r s t e : ℕ) (o1 o2 o3 : Op) : ℝ :=
  w x o1 r * w x o2 s * w x o3 t * S x (e + (r - used o1 r) + (s - used o2 s) + (t - used o3 t))
theorem bound_sound {x : ℝ} (hx : 0 < x) (F : Fam) {n r s t e : ℕ} (hr : Ok F.c1 r) (hs : Ok F.c2 s)
    (ht : Ok F.c3 t) (he : Ok F.e e) (hN : F.N0 ≤ n + 2) (hNp : (n + 2 - F.N0) % 2 = 0) (htot : r + s + t + e = n + 2)
    (o1 o2 o3 : Op) (b : Tm) (hb : bound F o1 o2 o3 = some b) : mv x r s t e o1 o2 o3 ≤ tv n x b := by
  have i0 : Inv x ⟨1, [], [], 0, false, F.e.1, F.e.2⟩ 1 0 e :=
    Or.inr ⟨[], 0, List.Forall₂.nil, rfl, fun _ => rfl, he, by simp [pS], rfl⟩
  have zero : ∀ b : Tm, mv x r s t e o1 o2 o3 = 0 → mv x r s t e o1 o2 o3 ≤ tv n x b :=
    fun b h => h ▸ tv_nn hx n b
  have h1 := step_sound hx zero_le_one i0 o1 F.c1 r hr
  unfold bound at hb
  split at hb
  · rename_i q1
    rw [q1] at h1
    simp only [one_mul] at h1
    exact zero b (by simp [mv, h1])
  rename_i a1 q1
  rw [q1] at h1
  simp only [one_mul, zero_add] at h1
  have h2 := step_sound hx (w_nn hx o1 r) h1 o2 F.c2 s hs
  split at hb
  · rename_i q2
    rw [q2] at h2
    exact zero b (by simp only [mv, h2, zero_mul])
  rename_i a2 q2
  rw [q2] at h2
  have h3 := step_sound hx (mul_nonneg (w_nn hx o1 r) (w_nn hx o2 s)) h2 o3 F.c3 t ht
  split at hb
  · rename_i q3
    rw [q3] at h3
    exact zero b (by simp only [mv, h3, zero_mul])
  rename_i a3 q3
  rw [q3] at h3
  refine finish_sound hx h3 hN hNp ?_ b hb
  have u : ∀ o r, used o r ≤ r := fun o r => by cases o <;> simp [used]
  have := u o1 r
  have := u o2 s
  have := u o3 t
  omega
def ops : List Op := [.o, .s, .f, .g]
def odd1 : Op → Bool
  | .g => true
  | _ => false
def states (p : Bool) : List (Op × Op × Op) :=
  (ops.flatMap fun a => ops.flatMap fun b => ops.map fun c => (a, b, c)).filter
    fun q => (xor (xor (odd1 q.1) (odd1 q.2.1)) (odd1 q.2.2)) == p
def raw (F : Fam) (p : Bool) : List Tm := (states p).map fun q => (bound F q.1 q.2.1 q.2.2).getD (0, [], 0)
def allSome (F : Fam) (p : Bool) : Bool := (states p).all fun q => (bound F q.1 q.2.1 q.2.2).isSome
def comp (F : Fam) (p : Bool) : List Tm := collect ((raw F p).filter fun t => t.1 != 0)
theorem val_filter (n : ℕ) (x : ℝ) : ∀ L : List Tm, val (L.filter fun t => t.1 != 0) n x = val L n x
  | [] => rfl
  | t :: l => by
    by_cases h : t.1 = 0
    · have z : tv n x t = 0 := by simp [tv, h]
      rw [List.filter_cons_of_neg (by simp [h]), val_cons, z, zero_add, val_filter n x l]
    · rw [List.filter_cons_of_pos (by simp [h]), val_cons, val_cons, val_filter n x l]
noncomputable def total (x : ℝ) (r s t e : ℕ) (p : Bool) : ℝ :=
  ((states p).map fun q => mv x r s t e q.1 q.2.1 q.2.2).sum
theorem total_le {x : ℝ} (hx : 0 < x) (F : Fam) (p : Bool) (hsome : allSome F p = true) {n r s t e : ℕ}
    (hr : Ok F.c1 r) (hs : Ok F.c2 s) (ht : Ok F.c3 t) (he : Ok F.e e) (hN : F.N0 ≤ n + 2)
    (hNp : (n + 2 - F.N0) % 2 = 0) (htot : r + s + t + e = n + 2) :
    total x r s t e p ≤ val (comp F p) n x := by
  rw [comp, val_collect, val_filter]
  unfold total val raw
  rw [List.map_map]
  apply List.sum_le_sum
  intro q hq
  have := List.all_eq_true.1 hsome q hq
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 this
  simp only [Function.comp, hb, Option.getD_some]
  exact bound_sound hx F hr hs ht he hN hNp htot _ _ _ b hb
theorem total_nn {x : ℝ} (hx : 0 < x) (r s t e : ℕ) (p : Bool) : 0 ≤ total x r s t e p := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 hy
  exact mul_nonneg (mul_nonneg (mul_nonneg (w_nn hx _ _) (w_nn hx _ _)) (w_nn hx _ _)) (S_nn hx _)
def prodP : List ℕ → List ℤ
  | [] => [1]
  | a :: l => pmul (Sp a) (prodP l)
def cmpP : List Tm → ℕ → List ℤ
  | [], _ => []
  | t :: l, n => padd (psm (t.1 : ℤ) (pmul (prodP t.2.1) (Sp (n + 2 - t.2.2)))) (cmpP l n)
theorem ev_prodP (x : ℝ) : ∀ l, ev (prodP l) x = pS x l
  | [] => by simp [prodP, pS]
  | a :: l => by rw [prodP, ev_mul, ev_Sp, ev_prodP x l, pS_cons]
theorem p_cmp (L : List Tm) : Poly (val L) (cmpP L) := by
  intro n x
  induction L with
  | nil => rfl
  | cons t l ih =>
    rw [val_cons, cmpP, ev_add, ← ih, ev_sm, ev_mul, ev_prodP, ev_Sp]
    simp only [tv, Int.cast_natCast]
    ring
theorem r_cmp {m : ℕ} (L : List Tm) (h : (L.all fun t => Nat.ble t.2.2 (m + 2)) = true) : RecF m (val L) := by
  induction L with
  | nil => exact fun x => Rec_zero x m
  | cons t l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have e : val (t :: l) = fun n x => ((t.1 : ℝ) * pS x t.2.1) * S x (n + 2 - t.2.2) + val l n x := by
      funext n x
      rw [val_cons]
      rfl
    rw [e]
    have hk : t.2.2 ≤ m + 2 := Nat.le_of_ble_eq_true h.1
    exact rAdd (rMul (fun x => (t.1 : ℝ) * pS x t.2.1) (rS (m := m) (a := 2) (b := t.2.2) (by omega))) (ih h.2)
end Tri.Num2

end

section

namespace Tri.Num2
open Bic Tri Tri.TriStep
theorem total_swap12 (x : ℝ) (r s t e : ℕ) (p : Bool) : total x r s t e p = total x s r t e p := by
  cases p <;>
  · simp only [total, states, ops, odd1, mv, w, used, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil, List.sum_cons, List.sum_nil,
      Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor, Bool.not_true, Bool.not_false, beq_self_eq_true,
      Bool.false_beq, Bool.true_beq, Bool.false_eq_true, if_true, if_false, Nat.sub_self, Nat.sub_zero, add_zero]
    ring_nf
theorem total_swap23 (x : ℝ) (r s t e : ℕ) (p : Bool) : total x r s t e p = total x r t s e p := by
  cases p <;>
  · simp only [total, states, ops, odd1, mv, w, used, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil, List.sum_cons, List.sum_nil,
      Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor, Bool.not_true, Bool.not_false, beq_self_eq_true,
      Bool.false_beq, Bool.true_beq, Bool.false_eq_true, if_true, if_false, Nat.sub_self, Nat.sub_zero, add_zero]
    ring_nf
theorem expand {r s t e n : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (ht : 3 ≤ t) (h : r + s + t + e = n + 2) (x : ℝ) :
    triA r s t n x = total x r s t e false ∧ triB r s t n x = total x r s t e true := by
  have h1 : n + 2 - r = e + s + t := by omega
  have h2 : n + 2 - s = e + r + t := by omega
  have h3 : n + 2 - r - s = e + t := by omega
  have k1 : n - t + 2 - r = e + s := by omega
  have k2 : n - t + 2 - s = e + r := by omega
  have k3 : n - t + 2 - r - s = e := by omega
  have h0 : n + 2 = e + r + s + t := by omega
  have k0 : n - t + 2 = e + r + s := by omega
  constructor <;>
  · simp only [triA, triB, cA, cB, twA, twB]
    simp only [k3, h3]
    simp only [k1, k2, h1, h2]
    simp only [h0, k0]
    simp only [total, states, ops, odd1, mv, w, used, zp, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil, List.sum_cons, List.sum_nil,
      Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor, Bool.not_true, Bool.not_false, beq_self_eq_true,
      Bool.false_beq, Bool.true_beq, Bool.false_eq_true, if_true, if_false, Nat.sub_self, Nat.sub_zero, add_zero]
    ring_nf
theorem beat_mono {n : ℕ} {A B A' B' : ℝ → ℝ} (h : Beat n A B)
    (hA : ∀ x : ℝ, 0 < x → 0 ≤ A' x ∧ A' x ≤ A x) (hB : ∀ x : ℝ, 0 < x → 0 ≤ B' x ∧ B' x ≤ B x) : Beat n A' B' := by
  have key : ∀ x : ℝ, 0 < x → A' x ^ 2 + B' x ^ 2 ≤ A x ^ 2 + B x ^ 2 := fun x hx =>
    add_le_add (pow_le_pow_left₀ (hA x hx).1 (hA x hx).2 2) (pow_le_pow_left₀ (hB x hx).1 (hB x hx).2 2)
  rcases h with h | ⟨m, a, b, hab, h⟩
  · exact Or.inl fun x hx => lt_of_le_of_lt (key x hx) (h x hx)
  · refine Or.inr ⟨m, a, b, hab, fun x hx => le_trans ?_ (h x hx)⟩
    exact mul_le_mul_of_nonneg_left (key x hx) (Finset.prod_nonneg fun i _ => by positivity)
def Good (F : Fam) : Prop := ∀ n r s t e, Ok F.c1 r → Ok F.c2 s → Ok F.c3 t → Ok F.e e → Rg n →
  3 ≤ r → 3 ≤ s → 3 ≤ t → r + s + t + e = n + 2 → Beat n (triA r s t n) (triB r s t n)
def minN (F : Fam) : ℕ := F.c1.1 + F.c2.1 + F.c3.1 + F.e.1
theorem good_of (F : Fam) (A B : List Tm) (hN0 : F.N0 = max (minN F) (if minN F % 2 = 0 then 22 else 25))
    (hsA : allSome F false = true) (hsB : allSome F true = true) (eA : comp F false = A) (eB : comp F true = B)
    (cert : ∀ n, F.N0 ≤ n + 2 → (n + 2 - F.N0) % 2 = 0 → Beat n (val A n) (val B n)) : Good F := by
  intro n r s t e hr hs ht he hn h3r h3s h3t htot
  have pr := ok_parity hr
  have ps := ok_parity hs
  have pt := ok_parity ht
  have pe := ok_parity he
  have hN : F.N0 ≤ n + 2 ∧ (n + 2 - F.N0) % 2 = 0 := by
    unfold minN at hN0
    unfold Rg at hn
    split at hN0 <;> omega
  refine beat_mono (cert n hN.1 hN.2) (fun x hx => ?_) (fun x hx => ?_)
  · rw [(expand h3r h3s h3t htot x).1, ← eA]
    exact ⟨total_nn hx _ _ _ _ _, total_le hx F false hsA hr hs ht he hN.1 hN.2 htot⟩
  · rw [(expand h3r h3s h3t htot x).2, ← eB]
    exact ⟨total_nn hx _ _ _ _ _, total_le hx F true hsB hr hs ht he hN.1 hN.2 htot⟩
end Tri.Num2

end

section

namespace Tri.Num2
open Bic Tri Tri.TriStep
def fam1 : Fam := ⟨(4, false), (4, true), (4, true), (0, true), 22⟩
def A1 : List Tm := [(1, [], 0), (3, [4], 4), (4, [], 6), (4, [4, 4], 8), (12, [4], 10), (4, [], 12), (4, [4], 16)]
def B1 : List Tm := []
theorem cert1_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [659, 942]) x * ((val A1) n x ^ 2 + (val B1) n x ^ 2) ≤ ev (wp 1000 [334, 1265]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A1) (p_cmp B1) (m := 20) (by omega) (r_cmp (m := 20) A1 (by decide)) (r_cmp (m := 20) B1 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert1 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A1) n) ((val B1) n) :=
  beat_of_ineq 1000 [334, 1265] [659, 942] (by norm_num) rfl (by decide) (cert1_ineq n hn hp)
theorem good1 : Good fam1 :=
  good_of fam1 A1 B1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert1 n (by have : fam1.N0 = 22 := rfl; omega) (by have : fam1.N0 = 22 := rfl; omega))
def fam2 : Fam := ⟨(6, false), (8, true), (8, true), (0, true), 22⟩
def A2 : List Tm := [(1, [], 0), (2, [], 6), (1, [6], 6), (2, [8], 8), (4, [], 10), (4, [6, 8], 14), (6, [8], 14), (16, [], 16), (12, [6], 16), (4, [], 20), (8, [], 22), (4, [6], 22)]
def B2 : List Tm := []
theorem cert2_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [218, 1293, 1294, 2965]) x * ((val A2) n x ^ 2 + (val B2) n x ^ 2) ≤ ev (wp 1000 [447, 447, 2420, 2452]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A2) (p_cmp B2) (m := 20) (by omega) (r_cmp (m := 20) A2 (by decide)) (r_cmp (m := 20) B2 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert2 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A2) n) ((val B2) n) :=
  beat_of_ineq 1000 [447, 447, 2420, 2452] [218, 1293, 1294, 2965] (by norm_num) rfl (by decide) (cert2_ineq n hn hp)
theorem good2 : Good fam2 :=
  good_of fam2 A2 B2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert2 n (by have : fam2.N0 = 22 := rfl; omega) (by have : fam2.N0 = 22 := rfl; omega))
def fam3 : Fam := ⟨(8, true), (8, true), (8, true), (0, true), 24⟩
def A3 : List Tm := [(1, [], 0), (3, [8], 8), (6, [], 10), (4, [8, 8], 16), (18, [8], 18), (24, [], 20), (8, [], 24)]
def B3 : List Tm := []
theorem cert3_ineq (n : ℕ) (hn : 22 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [200, 1083, 1083]) x * ((val A3) n x ^ 2 + (val B3) n x ^ 2) ≤ ev (wp 1000 [401, 401, 1562]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 22 ≤ n
  · exact cone_ineq (p_cmp A3) (p_cmp B3) (m := 22) (by omega) (r_cmp (m := 22) A3 (by decide)) (r_cmp (m := 22) B3 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert3 (n : ℕ) (hn : 22 ≤ n) (hp : n % 2 = 0) : Beat n ((val A3) n) ((val B3) n) :=
  beat_of_ineq 1000 [401, 401, 1562] [200, 1083, 1083] (by norm_num) rfl (by decide) (cert3_ineq n hn hp)
theorem good3 : Good fam3 :=
  good_of fam3 A3 B3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert3 n (by have : fam3.N0 = 24 := rfl; omega) (by have : fam3.N0 = 24 := rfl; omega))
def fam4 : Fam := ⟨(4, false), (4, true), (4, true), (1, true), 25⟩
def A4 : List Tm := [(1, [], 0), (3, [4], 4), (4, [], 6), (3, [4, 4], 8), (8, [4], 10), (4, [], 12), (1, [4, 4, 4], 12), (4, [4, 4], 14), (4, [4], 16)]
def B4 : List Tm := []
theorem cert4_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [635, 636]) x * ((val A4) n x ^ 2 + (val B4) n x ^ 2) ≤ ev (wp 1000 [281, 988]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A4) (p_cmp B4) (m := 23) (by omega) (r_cmp (m := 23) A4 (by decide)) (r_cmp (m := 23) B4 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert4 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A4) n) ((val B4) n) :=
  beat_of_ineq 1000 [281, 988] [635, 636] (by norm_num) rfl (by decide) (cert4_ineq n hn hp)
theorem good4 : Good fam4 :=
  good_of fam4 A4 B4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert4 n (by have : fam4.N0 = 25 := rfl; omega) (by have : fam4.N0 = 25 := rfl; omega))
def fam5 : Fam := ⟨(6, false), (8, true), (8, true), (1, true), 25⟩
def A5 : List Tm := [(1, [], 0), (2, [], 6), (1, [6], 6), (2, [8], 8), (4, [], 10), (2, [6, 8], 14), (4, [8], 14), (8, [], 16), (4, [6], 16), (1, [8, 8], 16), (4, [8], 18), (4, [], 20), (1, [6, 8, 8], 22), (2, [8, 8], 22), (8, [], 24), (4, [6], 24), (4, [6, 8], 24), (8, [8], 24)]
def B5 : List Tm := []
theorem cert5_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [200, 1083, 1083]) x * ((val A5) n x ^ 2 + (val B5) n x ^ 2) ≤ ev (wp 1000 [401, 401, 1562]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A5) (p_cmp B5) (m := 23) (by omega) (r_cmp (m := 23) A5 (by decide)) (r_cmp (m := 23) B5 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert5 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A5) n) ((val B5) n) :=
  beat_of_ineq 1000 [401, 401, 1562] [200, 1083, 1083] (by norm_num) rfl (by decide) (cert5_ineq n hn hp)
theorem good5 : Good fam5 :=
  good_of fam5 A5 B5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert5 n (by have : fam5.N0 = 25 := rfl; omega) (by have : fam5.N0 = 25 := rfl; omega))
def fam6 : Fam := ⟨(8, true), (8, true), (8, true), (1, true), 25⟩
def A6 : List Tm := [(1, [], 0), (3, [8], 8), (6, [], 10), (3, [8, 8], 16), (12, [8], 18), (12, [], 20), (8, [], 24), (12, [8], 24), (6, [8, 8], 24), (1, [8, 8, 8], 24)]
def B6 : List Tm := []
theorem cert6_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [200, 1083, 1083]) x * ((val A6) n x ^ 2 + (val B6) n x ^ 2) ≤ ev (wp 1000 [401, 401, 1562]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A6) (p_cmp B6) (m := 23) (by omega) (r_cmp (m := 23) A6 (by decide)) (r_cmp (m := 23) B6 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert6 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A6) n) ((val B6) n) :=
  beat_of_ineq 1000 [401, 401, 1562] [200, 1083, 1083] (by norm_num) rfl (by decide) (cert6_ineq n hn hp)
theorem good6 : Good fam6 :=
  good_of fam6 A6 B6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert6 n (by have : fam6.N0 = 25 := rfl; omega) (by have : fam6.N0 = 25 := rfl; omega))
def fam7 : Fam := ⟨(4, false), (4, true), (3, true), (0, true), 25⟩
def A7 : List Tm := [(1, [], 0), (2, [4], 4), (2, [], 6), (4, [4, 4], 8), (1, [8], 8), (6, [4], 10)]
def B7 : List Tm := [(2, [], 3), (6, [4], 7), (4, [], 9), (4, [4], 13)]
theorem cert7_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 882, 882, 2772]) x * ((val A7) n x ^ 2 + (val B7) n x ^ 2) ≤ ev (wp 1000 [102, 261, 1560, 2610]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A7) (p_cmp B7) (m := 23) (by omega) (r_cmp (m := 23) A7 (by decide)) (r_cmp (m := 23) B7 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert7 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A7) n) ((val B7) n) :=
  beat_of_ineq 1000 [102, 261, 1560, 2610] [0, 882, 882, 2772] (by norm_num) rfl (by decide) (cert7_ineq n hn hp)
theorem good7 : Good fam7 :=
  good_of fam7 A7 B7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert7 n (by have : fam7.N0 = 25 := rfl; omega) (by have : fam7.N0 = 25 := rfl; omega))
def fam8 : Fam := ⟨(6, false), (8, true), (3, false), (0, false), 25⟩
def A8 : List Tm := [(1, [], 0), (1, [3], 3), (2, [], 6), (1, [6], 6), (6, [3], 9), (4, [3, 6], 9), (1, [9], 9), (8, [3], 25), (6, [3, 6], 25), (2, [9], 25)]
def B8 : List Tm := [(2, [], 3), (8, [], 9), (6, [6], 9), (8, [], 25), (8, [6], 25)]
theorem cert8_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 1200, 1201, 2894]) x * ((val A8) n x ^ 2 + (val B8) n x ^ 2) ≤ ev (wp 1000 [240, 319, 2361, 2372]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A8) (p_cmp B8) (m := 23) (by omega) (r_cmp (m := 23) A8 (by decide)) (r_cmp (m := 23) B8 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert8 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A8) n) ((val B8) n) :=
  beat_of_ineq 1000 [240, 319, 2361, 2372] [0, 1200, 1201, 2894] (by norm_num) rfl (by decide) (cert8_ineq n hn hp)
theorem good8 : Good fam8 :=
  good_of fam8 A8 B8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert8 n (by have : fam8.N0 = 25 := rfl; omega) (by have : fam8.N0 = 25 := rfl; omega))
def fam9 : Fam := ⟨(6, false), (8, true), (3, false), (2, true), 25⟩
def A9 : List Tm := [(1, [], 0), (1, [3], 3), (2, [], 6), (1, [6], 6), (1, [8], 8), (2, [3], 9), (1, [3, 6], 9), (2, [], 10), (2, [3], 11), (1, [3, 6], 11), (1, [3, 8], 11), (2, [3], 13), (1, [6, 8], 14), (2, [8], 14), (4, [], 16), (2, [6], 16), (4, [3], 19), (2, [3, 6], 19)]
def B9 : List Tm := [(2, [], 3), (4, [], 9), (2, [6], 9), (4, [], 11), (2, [6], 11), (2, [8], 11), (4, [], 13), (8, [], 19), (4, [6], 19)]
theorem cert9_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 1000, 1000]) x * ((val A9) n x ^ 2 + (val B9) n x ^ 2) ≤ ev (wp 1000 [234, 290, 1474]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A9) (p_cmp B9) (m := 23) (by omega) (r_cmp (m := 23) A9 (by decide)) (r_cmp (m := 23) B9 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert9 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A9) n) ((val B9) n) :=
  beat_of_ineq 1000 [234, 290, 1474] [0, 1000, 1000] (by norm_num) rfl (by decide) (cert9_ineq n hn hp)
theorem good9 : Good fam9 :=
  good_of fam9 A9 B9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert9 n (by have : fam9.N0 = 25 := rfl; omega) (by have : fam9.N0 = 25 := rfl; omega))
def fam10 : Fam := ⟨(6, false), (8, true), (5, true), (0, true), 25⟩
def A10 : List Tm := [(1, [], 0), (2, [], 6), (1, [6], 6), (1, [8], 8), (2, [], 10), (4, [6, 8], 14), (6, [8], 14), (1, [14], 14), (8, [], 16), (6, [6], 16)]
def B10 : List Tm := [(2, [], 5), (8, [], 11), (6, [6], 11), (4, [], 15), (8, [], 21), (4, [6], 21)]
theorem cert10_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 1232, 1232, 2873]) x * ((val A10) n x ^ 2 + (val B10) n x ^ 2) ≤ ev (wp 1000 [173, 449, 2356, 2356]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A10) (p_cmp B10) (m := 23) (by omega) (r_cmp (m := 23) A10 (by decide)) (r_cmp (m := 23) B10 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert10 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A10) n) ((val B10) n) :=
  beat_of_ineq 1000 [173, 449, 2356, 2356] [0, 1232, 1232, 2873] (by norm_num) rfl (by decide) (cert10_ineq n hn hp)
theorem good10 : Good fam10 :=
  good_of fam10 A10 B10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert10 n (by have : fam10.N0 = 25 := rfl; omega) (by have : fam10.N0 = 25 := rfl; omega))
def fam11 : Fam := ⟨(8, true), (8, true), (3, true), (0, true), 25⟩
def A11 : List Tm := [(1, [], 0), (2, [8], 8), (4, [], 10), (4, [8, 8], 16), (1, [16], 16), (12, [8], 18), (8, [], 20)]
def B11 : List Tm := [(2, [], 3), (6, [8], 11), (16, [], 13), (8, [], 23)]
theorem cert11_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 1232, 1232, 2873]) x * ((val A11) n x ^ 2 + (val B11) n x ^ 2) ≤ ev (wp 1000 [173, 449, 2356, 2356]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A11) (p_cmp B11) (m := 23) (by omega) (r_cmp (m := 23) A11 (by decide)) (r_cmp (m := 23) B11 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert11 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A11) n) ((val B11) n) :=
  beat_of_ineq 1000 [173, 449, 2356, 2356] [0, 1232, 1232, 2873] (by norm_num) rfl (by decide) (cert11_ineq n hn hp)
theorem good11 : Good fam11 :=
  good_of fam11 A11 B11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert11 n (by have : fam11.N0 = 25 := rfl; omega) (by have : fam11.N0 = 25 := rfl; omega))
end Tri.Num2

end

section

namespace Tri.Num2
open Bic Tri Tri.TriStep
def fam12 : Fam := ⟨(4, true), (4, true), (3, false), (1, true), 22⟩
def A12 : List Tm := [(1, [], 0), (1, [3], 3), (2, [4], 4), (4, [], 6), (2, [3, 4], 7), (1, [4, 4], 8), (4, [3], 9), (4, [4], 10), (1, [3, 4, 4], 11), (4, [], 12), (4, [3, 4], 13), (4, [3], 15)]
def B12 : List Tm := [(2, [], 3), (4, [4], 7), (8, [], 9), (2, [4, 4], 11), (8, [4], 13), (8, [], 15)]
theorem cert12_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [635, 636]) x * ((val A12) n x ^ 2 + (val B12) n x ^ 2) ≤ ev (wp 1000 [281, 988]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A12) (p_cmp B12) (m := 20) (by omega) (r_cmp (m := 20) A12 (by decide)) (r_cmp (m := 20) B12 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert12 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A12) n) ((val B12) n) :=
  beat_of_ineq 1000 [281, 988] [635, 636] (by norm_num) rfl (by decide) (cert12_ineq n hn hp)
theorem good12 : Good fam12 :=
  good_of fam12 A12 B12 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert12 n (by have : fam12.N0 = 22 := rfl; omega) (by have : fam12.N0 = 22 := rfl; omega))
def fam13 : Fam := ⟨(4, true), (4, true), (5, true), (1, true), 22⟩
def A13 : List Tm := [(1, [], 0), (2, [4], 4), (4, [], 6), (1, [6], 6), (3, [4, 4], 8), (8, [4], 10), (1, [4, 4], 10), (4, [], 12), (4, [4], 12), (4, [], 14)]
def B13 : List Tm := [(2, [], 5), (4, [4], 9), (8, [], 11), (2, [4, 4], 13), (8, [4], 15), (8, [], 17)]
theorem cert13_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [488, 1069]) x * ((val A13) n x ^ 2 + (val B13) n x ^ 2) ≤ ev (wp 1000 [358, 1197]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A13) (p_cmp B13) (m := 20) (by omega) (r_cmp (m := 20) A13 (by decide)) (r_cmp (m := 20) B13 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert13 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A13) n) ((val B13) n) :=
  beat_of_ineq 1000 [358, 1197] [488, 1069] (by norm_num) rfl (by decide) (cert13_ineq n hn hp)
theorem good13 : Good fam13 :=
  good_of fam13 A13 B13 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert13 n (by have : fam13.N0 = 22 := rfl; omega) (by have : fam13.N0 = 22 := rfl; omega))
def fam14 : Fam := ⟨(4, true), (3, false), (5, false), (0, true), 22⟩
def A14 : List Tm := [(1, [], 0), (1, [3], 3), (1, [4], 4), (1, [5], 5), (2, [], 6), (1, [3, 4], 7), (8, [], 8), (2, [3, 5], 8), (2, [3], 9), (1, [4, 5], 9), (2, [5], 11), (8, [], 14), (2, [3, 5], 14)]
def B14 : List Tm := [(2, [], 3), (2, [], 5), (2, [4], 7), (4, [3], 8), (4, [5], 8), (4, [], 9), (2, [4], 9), (4, [], 11), (4, [3], 14), (4, [5], 14)]
theorem cert14_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [824, 825, 826, 826, 1949]) x * ((val A14) n x ^ 2 + (val B14) n x ^ 2) ≤ ev (wp 1000 [235, 1088, 1088, 1093, 1741]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A14) (p_cmp B14) (m := 20) (by omega) (r_cmp (m := 20) A14 (by decide)) (r_cmp (m := 20) B14 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert14 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A14) n) ((val B14) n) :=
  beat_of_ineq 1000 [235, 1088, 1088, 1093, 1741] [824, 825, 826, 826, 1949] (by norm_num) rfl (by decide) (cert14_ineq n hn hp)
theorem good14 : Good fam14 :=
  good_of fam14 A14 B14 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert14 n (by have : fam14.N0 = 22 := rfl; omega) (by have : fam14.N0 = 22 := rfl; omega))
def fam15 : Fam := ⟨(4, true), (3, false), (7, true), (0, true), 22⟩
def A15 : List Tm := [(1, [], 0), (1, [3], 3), (1, [4], 4), (2, [], 6), (1, [6], 6), (3, [3, 4], 7), (1, [4, 4], 8), (4, [3], 9), (8, [], 10), (2, [4], 10), (8, [], 16)]
def B15 : List Tm := [(2, [], 3), (2, [], 7), (6, [4], 7), (8, [], 9), (4, [3], 10), (2, [4], 11), (4, [], 13), (4, [3], 16)]
theorem cert15_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [418, 1365, 2302]) x * ((val A15) n x ^ 2 + (val B15) n x ^ 2) ≤ ev (wp 1000 [247, 1775, 2061]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A15) (p_cmp B15) (m := 20) (by omega) (r_cmp (m := 20) A15 (by decide)) (r_cmp (m := 20) B15 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert15 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A15) n) ((val B15) n) :=
  beat_of_ineq 1000 [247, 1775, 2061] [418, 1365, 2302] (by norm_num) rfl (by decide) (cert15_ineq n hn hp)
theorem good15 : Good fam15 :=
  good_of fam15 A15 B15 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert15 n (by have : fam15.N0 = 22 := rfl; omega) (by have : fam15.N0 = 22 := rfl; omega))
def fam16 : Fam := ⟨(4, true), (5, false), (5, true), (0, true), 22⟩
def A16 : List Tm := [(1, [], 0), (1, [4], 4), (1, [5], 5), (2, [], 6), (1, [6], 6), (1, [4, 4], 8), (3, [4, 5], 9), (8, [], 10), (2, [4], 10), (4, [5], 11), (8, [], 16)]
def B16 : List Tm := [(4, [], 5), (8, [4], 9), (4, [5], 10), (12, [], 11), (4, [5], 16)]
theorem cert16_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [418, 1365, 2302]) x * ((val A16) n x ^ 2 + (val B16) n x ^ 2) ≤ ev (wp 1000 [247, 1775, 2061]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A16) (p_cmp B16) (m := 20) (by omega) (r_cmp (m := 20) A16 (by decide)) (r_cmp (m := 20) B16 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert16 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A16) n) ((val B16) n) :=
  beat_of_ineq 1000 [247, 1775, 2061] [418, 1365, 2302] (by norm_num) rfl (by decide) (cert16_ineq n hn hp)
theorem good16 : Good fam16 :=
  good_of fam16 A16 B16 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert16 n (by have : fam16.N0 = 22 := rfl; omega) (by have : fam16.N0 = 22 := rfl; omega))
def fam17 : Fam := ⟨(4, true), (7, true), (7, true), (0, true), 22⟩
def A17 : List Tm := [(1, [], 0), (1, [4], 4), (2, [], 6), (2, [8], 8), (4, [4, 6], 10), (6, [6], 12), (8, [], 14), (8, [], 20)]
def B17 : List Tm := [(4, [], 7), (12, [4], 11), (16, [], 13)]
theorem cert17_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [1059, 1059]) x * ((val A17) n x ^ 2 + (val B17) n x ^ 2) ≤ ev (wp 1000 [581, 1535]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A17) (p_cmp B17) (m := 20) (by omega) (r_cmp (m := 20) A17 (by decide)) (r_cmp (m := 20) B17 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert17 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A17) n) ((val B17) n) :=
  beat_of_ineq 1000 [581, 1535] [1059, 1059] (by norm_num) rfl (by decide) (cert17_ineq n hn hp)
theorem good17 : Good fam17 :=
  good_of fam17 A17 B17 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert17 n (by have : fam17.N0 = 22 := rfl; omega) (by have : fam17.N0 = 22 := rfl; omega))
def fam18 : Fam := ⟨(4, false), (3, false), (5, false), (1, true), 25⟩
def A18 : List Tm := [(1, [], 0), (1, [3], 3), (1, [4], 4), (1, [5], 5), (1, [3, 4], 7), (4, [], 8), (1, [3, 5], 8), (1, [4, 5], 9), (1, [3, 4, 5], 12), (4, [4], 12)]
def B18 : List Tm := [(2, [], 3), (2, [], 5), (2, [4], 7), (2, [3], 8), (2, [5], 8), (2, [4], 9), (2, [3, 4], 12), (2, [4, 5], 12)]
theorem cert18_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 642, 642]) x * ((val A18) n x ^ 2 + (val B18) n x ^ 2) ≤ ev (wp 1000 [91, 233, 958]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A18) (p_cmp B18) (m := 23) (by omega) (r_cmp (m := 23) A18 (by decide)) (r_cmp (m := 23) B18 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert18 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A18) n) ((val B18) n) :=
  beat_of_ineq 1000 [91, 233, 958] [0, 642, 642] (by norm_num) rfl (by decide) (cert18_ineq n hn hp)
theorem good18 : Good fam18 :=
  good_of fam18 A18 B18 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert18 n (by have : fam18.N0 = 25 := rfl; omega) (by have : fam18.N0 = 25 := rfl; omega))
def fam19 : Fam := ⟨(6, true), (3, false), (5, false), (1, true), 25⟩
def A19 : List Tm := [(1, [], 0), (1, [3], 3), (1, [5], 5), (2, [], 6), (1, [6], 6), (4, [], 8), (1, [3, 5], 8), (2, [3], 9), (1, [3, 6], 9), (1, [4, 5], 9), (2, [5], 11), (8, [], 14), (2, [3, 5], 14), (1, [3, 5, 6], 14), (4, [6], 14)]
def B19 : List Tm := [(2, [], 3), (2, [], 5), (2, [3], 8), (2, [5], 8), (4, [], 9), (2, [4], 9), (2, [6], 9), (4, [], 11), (4, [3], 14), (2, [3, 6], 14), (4, [5], 14), (2, [5, 6], 14)]
theorem cert19_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 642, 642]) x * ((val A19) n x ^ 2 + (val B19) n x ^ 2) ≤ ev (wp 1000 [91, 233, 958]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A19) (p_cmp B19) (m := 23) (by omega) (r_cmp (m := 23) A19 (by decide)) (r_cmp (m := 23) B19 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert19 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A19) n) ((val B19) n) :=
  beat_of_ineq 1000 [91, 233, 958] [0, 642, 642] (by norm_num) rfl (by decide) (cert19_ineq n hn hp)
theorem good19 : Good fam19 :=
  good_of fam19 A19 B19 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert19 n (by have : fam19.N0 = 25 := rfl; omega) (by have : fam19.N0 = 25 := rfl; omega))
def fam20 : Fam := ⟨(4, true), (3, false), (7, true), (1, true), 25⟩
def A20 : List Tm := [(1, [], 0), (1, [3], 3), (1, [4], 4), (2, [], 6), (1, [3, 4], 7), (1, [4, 4], 8), (1, [8], 8), (2, [3], 9), (1, [3, 6], 9), (4, [], 10), (2, [4], 10), (1, [3, 4, 4], 11), (2, [3, 4], 13), (4, [4], 14), (8, [], 16)]
def B20 : List Tm := [(2, [], 3), (2, [], 7), (2, [4], 7), (4, [], 9), (2, [6], 9), (2, [3], 10), (2, [4], 11), (2, [4, 4], 11), (4, [], 13), (4, [4], 13), (2, [3, 4], 14), (4, [3], 16)]
theorem cert20_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 623, 2128, 3008]) x * ((val A20) n x ^ 2 + (val B20) n x ^ 2) ≤ ev (wp 1000 [108, 387, 2630, 2630]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A20) (p_cmp B20) (m := 23) (by omega) (r_cmp (m := 23) A20 (by decide)) (r_cmp (m := 23) B20 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert20 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A20) n) ((val B20) n) :=
  beat_of_ineq 1000 [108, 387, 2630, 2630] [0, 623, 2128, 3008] (by norm_num) rfl (by decide) (cert20_ineq n hn hp)
theorem good20 : Good fam20 :=
  good_of fam20 A20 B20 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert20 n (by have : fam20.N0 = 25 := rfl; omega) (by have : fam20.N0 = 25 := rfl; omega))
def fam21 : Fam := ⟨(4, true), (5, false), (5, true), (1, true), 25⟩
def A21 : List Tm := [(1, [], 0), (1, [4], 4), (1, [5], 5), (2, [], 6), (2, [4, 5], 9), (4, [], 10), (1, [4, 6], 10), (1, [10], 10), (1, [4, 5], 11), (2, [5], 11), (2, [6], 12), (2, [5], 13), (4, [4], 14), (8, [], 16)]
def B21 : List Tm := [(4, [], 5), (6, [4], 9), (2, [5], 10), (8, [], 11), (2, [4], 11), (4, [], 13), (2, [4, 5], 14), (4, [5], 16)]
theorem cert21_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 896, 1909, 2891]) x * ((val A21) n x ^ 2 + (val B21) n x ^ 2) ≤ ev (wp 1000 [95, 605, 2496, 2496]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A21) (p_cmp B21) (m := 23) (by omega) (r_cmp (m := 23) A21 (by decide)) (r_cmp (m := 23) B21 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert21 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A21) n) ((val B21) n) :=
  beat_of_ineq 1000 [95, 605, 2496, 2496] [0, 896, 1909, 2891] (by norm_num) rfl (by decide) (cert21_ineq n hn hp)
theorem good21 : Good fam21 :=
  good_of fam21 A21 B21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert21 n (by have : fam21.N0 = 25 := rfl; omega) (by have : fam21.N0 = 25 := rfl; omega))
def fam22 : Fam := ⟨(4, true), (7, true), (7, true), (1, true), 25⟩
def A22 : List Tm := [(1, [], 0), (1, [4], 4), (2, [], 6), (1, [4, 4, 4], 12), (2, [4, 8], 12), (1, [6, 6], 12), (2, [12], 12), (4, [], 14), (2, [4, 4], 14), (4, [8], 14), (4, [4], 18), (8, [], 20)]
def B22 : List Tm := [(4, [], 7), (4, [4], 11), (8, [], 13), (4, [6], 13), (4, [4, 4], 15), (8, [4], 17)]
theorem cert22_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 1083, 1089]) x * ((val A22) n x ^ 2 + (val B22) n x ^ 2) ≤ ev (wp 1000 [236, 341, 1593]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A22) (p_cmp B22) (m := 23) (by omega) (r_cmp (m := 23) A22 (by decide)) (r_cmp (m := 23) B22 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert22 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A22) n) ((val B22) n) :=
  beat_of_ineq 1000 [236, 341, 1593] [0, 1083, 1089] (by norm_num) rfl (by decide) (cert22_ineq n hn hp)
theorem good22 : Good fam22 :=
  good_of fam22 A22 B22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert22 n (by have : fam22.N0 = 25 := rfl; omega) (by have : fam22.N0 = 25 := rfl; omega))
end Tri.Num2

end

section

namespace Tri.Num2
open Bic Tri Tri.TriStep
def fam23 : Fam := ⟨(3, false), (5, false), (5, false), (0, true), 25⟩
def A23 : List Tm := [(1, [], 0), (1, [3], 3), (2, [5], 5), (8, [], 8), (2, [3, 5], 8), (4, [], 10), (1, [5, 5], 10), (4, [3], 13), (1, [3, 5, 5], 13), (8, [5], 13)]
def B23 : List Tm := [(2, [], 3), (4, [], 5), (4, [3], 8), (4, [5], 8), (4, [5], 10), (8, [], 13), (4, [3, 5], 13), (2, [5, 5], 13)]
theorem cert23_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 538, 538, 540, 1542]) x * ((val A23) n x ^ 2 + (val B23) n x ^ 2) ≤ ev (wp 1000 [91, 268, 268, 1261, 1266]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A23) (p_cmp B23) (m := 23) (by omega) (r_cmp (m := 23) A23 (by decide)) (r_cmp (m := 23) B23 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert23 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A23) n) ((val B23) n) :=
  beat_of_ineq 1000 [91, 268, 268, 1261, 1266] [0, 538, 538, 540, 1542] (by norm_num) rfl (by decide) (cert23_ineq n hn hp)
theorem good23 : Good fam23 :=
  good_of fam23 A23 B23 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert23 n (by have : fam23.N0 = 25 := rfl; omega) (by have : fam23.N0 = 25 := rfl; omega))
def fam24 : Fam := ⟨(3, false), (5, false), (7, false), (0, true), 25⟩
def A24 : List Tm := [(1, [], 0), (1, [3], 3), (1, [5], 5), (1, [7], 7), (4, [], 8), (1, [3, 5], 8), (4, [], 10), (1, [3, 7], 10), (4, [], 12), (1, [5, 7], 12), (4, [3], 15), (1, [3, 5, 7], 15), (4, [5], 15), (4, [7], 15)]
def B24 : List Tm := [(2, [], 3), (2, [], 5), (2, [], 7), (2, [3], 8), (2, [5], 8), (2, [3], 10), (2, [7], 10), (2, [5], 12), (2, [7], 12), (8, [], 15), (2, [3, 5], 15), (2, [3, 7], 15), (2, [5, 7], 15)]
theorem cert24_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 642, 642]) x * ((val A24) n x ^ 2 + (val B24) n x ^ 2) ≤ ev (wp 1000 [91, 233, 958]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A24) (p_cmp B24) (m := 23) (by omega) (r_cmp (m := 23) A24 (by decide)) (r_cmp (m := 23) B24 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert24 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A24) n) ((val B24) n) :=
  beat_of_ineq 1000 [91, 233, 958] [0, 642, 642] (by norm_num) rfl (by decide) (cert24_ineq n hn hp)
theorem good24 : Good fam24 :=
  good_of fam24 A24 B24 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert24 n (by have : fam24.N0 = 25 := rfl; omega) (by have : fam24.N0 = 25 := rfl; omega))
def fam25 : Fam := ⟨(3, false), (5, false), (9, true), (0, true), 25⟩
def A25 : List Tm := [(1, [], 0), (1, [3], 3), (1, [5], 5), (8, [], 8), (2, [3, 5], 8), (1, [8], 8), (1, [3, 6], 9), (1, [5, 6], 11), (4, [], 12), (4, [], 14), (4, [3], 17), (4, [5], 17)]
def B25 : List Tm := [(2, [], 3), (2, [], 5), (4, [3], 8), (4, [5], 8), (2, [], 9), (2, [6], 9), (2, [6], 11), (2, [3], 12), (2, [5], 14), (8, [], 17), (2, [3, 5], 17)]
theorem cert25_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 790, 790]) x * ((val A25) n x ^ 2 + (val B25) n x ^ 2) ≤ ev (wp 1000 [105, 274, 1198]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A25) (p_cmp B25) (m := 23) (by omega) (r_cmp (m := 23) A25 (by decide)) (r_cmp (m := 23) B25 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert25 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A25) n) ((val B25) n) :=
  beat_of_ineq 1000 [105, 274, 1198] [0, 790, 790] (by norm_num) rfl (by decide) (cert25_ineq n hn hp)
theorem good25 : Good fam25 :=
  good_of fam25 A25 B25 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert25 n (by have : fam25.N0 = 25 := rfl; omega) (by have : fam25.N0 = 25 := rfl; omega))
def fam26 : Fam := ⟨(3, false), (7, false), (7, true), (0, true), 25⟩
def A26 : List Tm := [(1, [], 0), (1, [3], 3), (1, [7], 7), (1, [3, 6], 9), (12, [], 10), (2, [3, 7], 10), (1, [10], 10), (1, [4, 7], 11), (4, [], 14), (4, [3], 17), (4, [7], 17)]
def B26 : List Tm := [(2, [], 3), (4, [], 7), (2, [6], 9), (6, [3], 10), (4, [7], 10), (2, [4], 11), (2, [7], 14), (8, [], 17), (2, [3, 7], 17)]
theorem cert26_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 703, 1189]) x * ((val A26) n x ^ 2 + (val B26) n x ^ 2) ≤ ev (wp 1000 [96, 332, 1462]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A26) (p_cmp B26) (m := 23) (by omega) (r_cmp (m := 23) A26 (by decide)) (r_cmp (m := 23) B26 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert26 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A26) n) ((val B26) n) :=
  beat_of_ineq 1000 [96, 332, 1462] [0, 703, 1189] (by norm_num) rfl (by decide) (cert26_ineq n hn hp)
theorem good26 : Good fam26 :=
  good_of fam26 A26 B26 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert26 n (by have : fam26.N0 = 25 := rfl; omega) (by have : fam26.N0 = 25 := rfl; omega))
def fam27 : Fam := ⟨(3, false), (9, true), (9, true), (0, true), 25⟩
def A27 : List Tm := [(1, [], 0), (1, [3], 3), (3, [3, 8], 11), (16, [], 12), (1, [6, 6], 12), (2, [12], 12), (4, [], 18), (4, [3], 21)]
def B27 : List Tm := [(2, [], 3), (4, [], 9), (6, [8], 11), (8, [3], 12), (4, [6], 15), (8, [], 21)]
theorem cert27_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 1000, 1000]) x * ((val A27) n x ^ 2 + (val B27) n x ^ 2) ≤ ev (wp 1000 [234, 290, 1474]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A27) (p_cmp B27) (m := 23) (by omega) (r_cmp (m := 23) A27 (by decide)) (r_cmp (m := 23) B27 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert27 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A27) n) ((val B27) n) :=
  beat_of_ineq 1000 [234, 290, 1474] [0, 1000, 1000] (by norm_num) rfl (by decide) (cert27_ineq n hn hp)
theorem good27 : Good fam27 :=
  good_of fam27 A27 B27 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert27 n (by have : fam27.N0 = 25 := rfl; omega) (by have : fam27.N0 = 25 := rfl; omega))
def fam28 : Fam := ⟨(5, false), (5, false), (5, true), (0, true), 25⟩
def A28 : List Tm := [(1, [], 0), (2, [5], 5), (2, [4, 5], 9), (16, [], 10), (2, [5, 5], 10), (1, [10], 10), (8, [5], 15)]
def B28 : List Tm := [(6, [], 5), (4, [4], 9), (12, [5], 10), (8, [], 15), (2, [5, 5], 15)]
theorem cert28_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 316, 1875, 1879, 3312]) x * ((val A28) n x ^ 2 + (val B28) n x ^ 2) ≤ ev (wp 1000 [108, 170, 1444, 2828, 2828]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A28) (p_cmp B28) (m := 23) (by omega) (r_cmp (m := 23) A28 (by decide)) (r_cmp (m := 23) B28 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert28 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A28) n) ((val B28) n) :=
  beat_of_ineq 1000 [108, 170, 1444, 2828, 2828] [0, 316, 1875, 1879, 3312] (by norm_num) rfl (by decide) (cert28_ineq n hn hp)
theorem good28 : Good fam28 :=
  good_of fam28 A28 B28 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert28 n (by have : fam28.N0 = 25 := rfl; omega) (by have : fam28.N0 = 25 := rfl; omega))
def fam29 : Fam := ⟨(5, false), (7, true), (7, true), (0, true), 25⟩
def A29 : List Tm := [(1, [], 0), (1, [5], 5), (3, [5, 6], 11), (16, [], 12), (1, [6, 6], 12), (2, [12], 12), (4, [], 14), (4, [5], 19)]
def B29 : List Tm := [(2, [], 5), (4, [], 7), (6, [6], 11), (8, [5], 12), (4, [6], 13), (8, [], 19)]
theorem cert29_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 1245, 1245]) x * ((val A29) n x ^ 2 + (val B29) n x ^ 2) ≤ ev (wp 1000 [116, 550, 1821]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A29) (p_cmp B29) (m := 23) (by omega) (r_cmp (m := 23) A29 (by decide)) (r_cmp (m := 23) B29 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert29 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A29) n) ((val B29) n) :=
  beat_of_ineq 1000 [116, 550, 1821] [0, 1245, 1245] (by norm_num) rfl (by decide) (cert29_ineq n hn hp)
theorem good29 : Good fam29 :=
  good_of fam29 A29 B29 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert29 n (by have : fam29.N0 = 25 := rfl; omega) (by have : fam29.N0 = 25 := rfl; omega))
def fam30 : Fam := ⟨(7, true), (7, true), (7, true), (0, true), 25⟩
def A30 : List Tm := [(1, [], 0), (24, [], 14), (4, [6, 8], 14), (3, [14], 14)]
def B30 : List Tm := [(6, [], 7), (18, [6], 13), (8, [], 21)]
theorem cert30_ineq (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [0, 1056, 1056, 1057]) x * ((val A30) n x ^ 2 + (val B30) n x ^ 2) ≤ ev (wp 1000 [194, 613, 613, 1747]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 23 ≤ n
  · exact cone_ineq (p_cmp A30) (p_cmp B30) (m := 23) (by omega) (r_cmp (m := 23) A30 (by decide)) (r_cmp (m := 23) B30 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert30 (n : ℕ) (hn : 23 ≤ n) (hp : n % 2 = 1) : Beat n ((val A30) n) ((val B30) n) :=
  beat_of_ineq 1000 [194, 613, 613, 1747] [0, 1056, 1056, 1057] (by norm_num) rfl (by decide) (cert30_ineq n hn hp)
theorem good30 : Good fam30 :=
  good_of fam30 A30 B30 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert30 n (by have : fam30.N0 = 25 := rfl; omega) (by have : fam30.N0 = 25 := rfl; omega))
def fam31 : Fam := ⟨(3, false), (5, false), (5, true), (1, true), 22⟩
def A31 : List Tm := [(1, [], 0), (1, [3], 3), (1, [5], 5), (1, [6], 6), (8, [], 8), (1, [3, 5], 8), (1, [3, 6], 9), (1, [4, 5], 9), (8, [], 10), (1, [3, 5], 10), (4, [3], 13), (4, [5], 13)]
def B31 : List Tm := [(2, [], 3), (4, [], 5), (4, [3], 8), (2, [5], 8), (2, [4], 9), (2, [6], 9), (2, [3], 10), (4, [5], 10), (8, [], 13), (2, [3, 5], 13)]
theorem cert31_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [676, 692, 694, 1429, 1488]) x * ((val A31) n x ^ 2 + (val B31) n x ^ 2) ≤ ev (wp 1000 [188, 1160, 1180, 1185, 1261]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A31) (p_cmp B31) (m := 20) (by omega) (r_cmp (m := 20) A31 (by decide)) (r_cmp (m := 20) B31 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert31 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A31) n) ((val B31) n) :=
  beat_of_ineq 1000 [188, 1160, 1180, 1185, 1261] [676, 692, 694, 1429, 1488] (by norm_num) rfl (by decide) (cert31_ineq n hn hp)
theorem good31 : Good fam31 :=
  good_of fam31 A31 B31 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert31 n (by have : fam31.N0 = 22 := rfl; omega) (by have : fam31.N0 = 22 := rfl; omega))
def fam32 : Fam := ⟨(3, false), (7, true), (7, true), (1, true), 22⟩
def A32 : List Tm := [(1, [], 0), (1, [3], 3), (2, [8], 8), (8, [], 10), (1, [4, 6], 10), (1, [3, 4, 4], 11), (2, [3, 8], 11), (4, [], 14), (8, [4], 14), (4, [3], 17)]
def B32 : List Tm := [(2, [], 3), (4, [], 7), (4, [3], 10), (4, [4], 11), (2, [4, 4], 11), (4, [8], 11), (4, [3, 4], 14), (8, [], 17)]
theorem cert32_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [635, 636]) x * ((val A32) n x ^ 2 + (val B32) n x ^ 2) ≤ ev (wp 1000 [281, 988]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A32) (p_cmp B32) (m := 20) (by omega) (r_cmp (m := 20) A32 (by decide)) (r_cmp (m := 20) B32 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert32 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A32) n) ((val B32) n) :=
  beat_of_ineq 1000 [281, 988] [635, 636] (by norm_num) rfl (by decide) (cert32_ineq n hn hp)
theorem good32 : Good fam32 :=
  good_of fam32 A32 B32 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert32 n (by have : fam32.N0 = 22 := rfl; omega) (by have : fam32.N0 = 22 := rfl; omega))
def fam33 : Fam := ⟨(5, true), (5, true), (5, true), (1, true), 22⟩
def A33 : List Tm := [(1, [], 0), (3, [8], 8), (12, [], 10), (1, [4, 4], 10), (3, [4, 6], 10), (12, [], 12)]
def B33 : List Tm := [(6, [], 5), (6, [4], 11), (12, [6], 11), (8, [], 15)]
theorem cert33_ineq (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) :
    ∀ x : ℝ, 0 < x → ev (wp 1000 [767, 1364, 1376]) x * ((val A33) n x ^ 2 + (val B33) n x ^ 2) ≤ ev (wp 1000 [903, 912, 1690]) x * Tri.F n x ^ 2 := by
  intro x hx
  by_cases h : 20 ≤ n
  · exact cone_ineq (p_cmp A33) (p_cmp B33) (m := 20) (by omega) (r_cmp (m := 20) A33 (by decide)) (r_cmp (m := 20) B33 (by decide)) _ _ (by decide) (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) n h (by omega) x hx
  exact absurd h (by omega)
theorem cert33 (n : ℕ) (hn : 20 ≤ n) (hp : n % 2 = 0) : Beat n ((val A33) n) ((val B33) n) :=
  beat_of_ineq 1000 [903, 912, 1690] [767, 1364, 1376] (by norm_num) rfl (by decide) (cert33_ineq n hn hp)
theorem good33 : Good fam33 :=
  good_of fam33 A33 B33 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n h1 h2 => cert33 n (by have : fam33.N0 = 22 := rfl; omega) (by have : fam33.N0 = 22 := rfl; omega))
end Tri.Num2

end

section

namespace Tri.Num2
open Bic Tri
def fams : List Fam := [fam1, fam2, fam3, fam4, fam5, fam6, fam7, fam8, fam9, fam10, fam11, fam12, fam13, fam14, fam15, fam16, fam17, fam18, fam19, fam20, fam21, fam22, fam23, fam24, fam25, fam26, fam27, fam28, fam29, fam30, fam31, fam32, fam33]
theorem fams_good : ∀ F ∈ fams, Good F := by
  intro F h
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [good1, good2, good3, good4, good5, good6, good7, good8, good9, good10, good11, good12, good13, good14, good15, good16, good17, good18, good19, good20, good21, good22, good23, good24, good25, good26, good27, good28, good29, good30, good31, good32, good33]
def okb (F : ℕ × Bool) (r : ℕ) : Bool := r == F.1 || (F.2 && Nat.ble F.1 r && (r - F.1) % 2 == 0)
theorem okb_ok {F : ℕ × Bool} {r : ℕ} (h : okb F r = true) : Ok F r := by
  unfold okb at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Nat.le_of_ble_eq_true h2, h3⟩
def mem (F : Fam) (r s t e : ℕ) : Bool := okb F.c1 r && okb F.c2 s && okb F.c3 t && okb F.e e
def Cov (r s t e : ℕ) : Prop := ∃ F ∈ fams,
  mem F r s t e = true ∨ mem F r t s e = true ∨ mem F s r t e = true ∨ mem F s t r e = true ∨
    mem F t r s e = true ∨ mem F t s r e = true
theorem cov12 {r s t e : ℕ} (h : Cov r s t e) : Cov s r t e := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F, hF, by tauto⟩
theorem cov23 {r s t e : ℕ} (h : Cov r s t e) : Cov r t s e := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F, hF, by tauto⟩
def covb (r s t e : ℕ) : Bool := fams.any fun F =>
  mem F r s t e || mem F r t s e || mem F s r t e || mem F s t r e || mem F t r s e || mem F t s r e
theorem covb_cov {r s t e : ℕ} (h : covb r s t e = true) : Cov r s t e := by
  obtain ⟨F, hF, h⟩ := List.any_eq_true.1 h
  simp only [Bool.or_eq_true] at h
  exact ⟨F, hF, by tauto⟩
def excl (r s t : ℕ) : Bool :=
  (r == 3 && s == 3) || (r == 3 && t == 3) || (s == 3 && t == 3) || (r == 6 && s == 6) || (r == 6 && t == 6) || (s == 6 && t == 6)
def chk (r : ℕ) : Bool := (List.range 13).all fun s => (List.range 13).all fun t => (List.range 6).all fun e =>
  !(Nat.ble 3 r && Nat.ble r s && Nat.ble s t) || excl r s t || covb r s t e
theorem chk3 : chk 3 = true := by decide
theorem chk4 : chk 4 = true := by decide
theorem chk5 : chk 5 = true := by decide
theorem chk6 : chk 6 = true := by decide
theorem chk7 : chk 7 = true := by decide
theorem chk8 : chk 8 = true := by decide
theorem chk9 : chk 9 = true := by decide
theorem chk10 : chk 10 = true := by decide
theorem chk11 : chk 11 = true := by decide
theorem chk12 : chk 12 = true := by decide
theorem chk_all (r : ℕ) (h1 : 3 ≤ r) (h2 : r ≤ 12) : chk r = true := by
  have e : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12]
theorem sorted_cov {r s t e : ℕ} (h3 : 3 ≤ r) (h1 : r ≤ s) (h2 : s ≤ t) (ht : t ≤ 12) (he : e < 6)
    (hx : excl r s t = false) : Cov r s t e := by
  have c := chk_all r h3 (by omega)
  unfold chk at c
  have c1 := List.all_eq_true.1 c s (List.mem_range.2 (by omega))
  have c2 := List.all_eq_true.1 c1 t (List.mem_range.2 (by omega))
  have c3 := List.all_eq_true.1 c2 e (List.mem_range.2 he)
  have b : (Nat.ble 3 r && Nat.ble r s && Nat.ble s t) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨Nat.ble_eq_true_of_le h3, Nat.ble_eq_true_of_le h1⟩, Nat.ble_eq_true_of_le h2⟩
  rw [b, hx] at c3
  exact covb_cov (by simpa using c3)
def Adm (r s t : ℕ) : Prop := ¬(r = 3 ∧ s = 3) ∧ ¬(r = 3 ∧ t = 3) ∧ ¬(s = 3 ∧ t = 3) ∧
  ¬(r = 6 ∧ s = 6) ∧ ¬(r = 6 ∧ t = 6) ∧ ¬(s = 6 ∧ t = 6)
theorem adm_excl {r s t : ℕ} (h : Adm r s t) : excl r s t = false := by
  unfold Adm at h
  rw [Bool.eq_false_iff]
  intro c
  simp only [excl, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c
  omega
theorem any_cov {r s t e : ℕ} (hr : 3 ≤ r ∧ r ≤ 12) (hs : 3 ≤ s ∧ s ≤ 12) (ht : 3 ≤ t ∧ t ≤ 12) (he : e < 6)
    (h : Adm r s t) : Cov r s t e := by
  have key : ∀ a b c, 3 ≤ a → a ≤ b → b ≤ c → c ≤ 12 → Adm a b c → Cov a b c e :=
    fun a b c h1 h2 h3 h4 ha => sorted_cov h1 h2 h3 h4 he (adm_excl ha)
  have m := h
  unfold Adm at m
  rcases Nat.le_total r s with a | a <;> rcases Nat.le_total s t with b | b <;> rcases Nat.le_total r t with c | c
  all_goals first
    | exact key r s t (by omega) (by omega) (by omega) (by omega) (by unfold Adm; omega)
    | exact cov23 (key r t s (by omega) (by omega) (by omega) (by omega) (by unfold Adm; omega))
    | exact cov12 (key s r t (by omega) (by omega) (by omega) (by omega) (by unfold Adm; omega))
    | exact cov23 (cov12 (key t r s (by omega) (by omega) (by omega) (by omega) (by unfold Adm; omega)))
    | exact cov12 (cov23 (key s t r (by omega) (by omega) (by omega) (by omega) (by unfold Adm; omega)))
    | exact cov12 (cov23 (cov12 (key t s r (by omega) (by omega) (by omega) (by omega) (by unfold Adm; omega))))
def redL (v : ℕ) : ℕ := if v ≤ 10 then v else 11 + (v - 11) % 2
def redE (v : ℕ) : ℕ := if v ≤ 3 then v else 4 + v % 2
theorem small : ∀ F ∈ fams, F.c1.1 ≤ 9 ∧ F.c2.1 ≤ 9 ∧ F.c3.1 ≤ 9 ∧ F.e.1 ≤ 2 := by
  have h : (fams.all fun F => Nat.ble F.c1.1 9 && Nat.ble F.c2.1 9 && Nat.ble F.c3.1 9 && Nat.ble F.e.1 2) = true := by decide
  intro F hF
  have := List.all_eq_true.1 h F hF
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.1.1.1, Nat.le_of_ble_eq_true this.1.1.2, Nat.le_of_ble_eq_true this.1.2,
    Nat.le_of_ble_eq_true this.2⟩
theorem okL {F : ℕ × Bool} {v : ℕ} (hF : F.1 ≤ 9) (h : okb F (redL v) = true) : Ok F v := by
  have h' := okb_ok h
  unfold redL at h'
  split at h'
  · exact h'
  · rcases h' with h' | ⟨a, b, c⟩
    · omega
    · exact Or.inr ⟨a, by omega, by omega⟩
theorem okE {F : ℕ × Bool} {v : ℕ} (hF : F.1 ≤ 2) (h : okb F (redE v) = true) : Ok F v := by
  have h' := okb_ok h
  unfold redE at h'
  split at h'
  · exact h'
  · rcases h' with h' | ⟨a, b, c⟩
    · omega
    · exact Or.inr ⟨a, by omega, by omega⟩
theorem beat_tri_eq {n r s t r' s' t' e : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) (ht : 3 ≤ t) (h : r + s + t + e = n + 2)
    (hr' : 3 ≤ r') (hs' : 3 ≤ s') (ht' : 3 ≤ t') (h' : r' + s' + t' + e = n + 2)
    (eq : ∀ x p, total x r' s' t' e p = total x r s t e p) (b : Beat n (triA r' s' t' n) (triB r' s' t' n)) :
    Beat n (triA r s t n) (triB r s t n) := by
  have eA : triA r s t n = triA r' s' t' n := by
    funext x
    rw [(expand hr hs ht h x).1, (expand hr' hs' ht' h' x).1, eq]
  have eB : triB r s t n = triB r' s' t' n := by
    funext x
    rw [(expand hr hs ht h x).2, (expand hr' hs' ht' h' x).2, eq]
  rw [eA, eB]
  exact b
theorem ntri : Tri.NTri := by
  intro n r s t hn hr hs ht hsum h3 h6
  obtain ⟨e, he⟩ : ∃ e, r + s + t + e = n + 2 := ⟨n + 2 - (r + s + t), by omega⟩
  have adm : Adm (redL r) (redL s) (redL t) := by
    have k3 : ∀ v, redL v = 3 → v = 3 := fun v h => by unfold redL at h; split at h <;> omega
    have k6 : ∀ v, redL v = 6 → v = 6 := fun v h => by unfold redL at h; split at h <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨a, b⟩
    · exact h3 t (Or.inl ⟨k3 _ a, k3 _ b, rfl⟩)
    · exact h3 s (Or.inr (Or.inl ⟨k3 _ a, rfl, k3 _ b⟩))
    · exact h3 r (Or.inr (Or.inr ⟨rfl, k3 _ a, k3 _ b⟩))
    · exact h6 t (Or.inl ⟨k6 _ a, k6 _ b, rfl⟩)
    · exact h6 s (Or.inr (Or.inl ⟨k6 _ a, rfl, k6 _ b⟩))
    · exact h6 r (Or.inr (Or.inr ⟨rfl, k6 _ a, k6 _ b⟩))
  have rng : ∀ v, 3 ≤ v → 3 ≤ redL v ∧ redL v ≤ 12 := fun v h => by unfold redL; split <;> omega
  have rE : redE e < 6 := by unfold redE; split <;> omega
  obtain ⟨F, hF, c⟩ := any_cov (rng r hr) (rng s hs) (rng t ht) rE adm
  obtain ⟨s1, s2, s3, s4⟩ := small F hF
  have G := fams_good F hF
  have use : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → a + b + d + e = n + 2 →
      (∀ x p, total x a b d e p = total x r s t e p) → mem F (redL a) (redL b) (redL d) (redE e) = true →
      Beat n (triA r s t n) (triB r s t n) := by
    intro a b d ha hb hd hs' eq m
    simp only [mem, Bool.and_eq_true] at m
    exact beat_tri_eq hr hs ht he ha hb hd hs' eq
      (G n a b d e (okL s1 m.1.1.1) (okL s2 m.1.1.2) (okL s3 m.1.2) (okE s4 m.2) hn ha hb hd hs')
  rcases c with c | c | c | c | c | c
  · exact use r s t hr hs ht he (fun _ _ => rfl) c
  · exact use r t s hr ht hs (by omega) (fun x p => (total_swap23 x r s t e p).symm) c
  · exact use s r t hs hr ht (by omega) (fun x p => (total_swap12 x r s t e p).symm) c
  · exact use s t r hs ht hr (by omega)
      (fun x p => by rw [total_swap23 x s t r, total_swap12 x s r t]) c
  · exact use t r s ht hr hs (by omega)
      (fun x p => by rw [total_swap12 x t r s, total_swap23 x r t s]) c
  · exact use t s r ht hs hr (by omega)
      (fun x p => by rw [total_swap12 x t s r, total_swap23 x s t r, total_swap12 x s r t]) c
end Tri.Num2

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
theorem OMA.solution : OMA.R_tricyclic_graph_maximal_energy_R1_H4_R1.H3 := by
  intro n hn G Ch Pl E S F D B r s t hr hs ht h3 h6
  have hCh : ∀ v m k s t, Ch v m k s t = Chain k s t := fun v m k s t => chain_eq v m k s t
  have hS : S = fun x m => Bic.S x m := funext fun x => funext fun m => congrArg Prod.fst (S_pair x m)
  have hF : ∀ x, F x = Tri.F n x := fun x => by simp only [F, hS, Tri.F]
  have main : ∀ K0 : Finset (Fin n), IsTwo G K0 r s → E K0 t → B := by
    intro K0 hK he
    obtain ⟨C, R, u, -, hE, hP⟩ := attach G Ch hCh Pl (fun _ _ h => peel_of h) K0 t ht he
    obtain ⟨h3t, hc⟩ := card_end hE
    obtain ⟨h3r, h3s, hrs, -, -⟩ := id hK
    have L := Tri.TriLeaf.lTri (Fin n) G C R K0 univ u r s t hE hK hP
    simp only [card_univ, Fintype.card_fin] at L
    refine toB G F hF (Tri.Num2.ntri n r s t hn h3r h3s h3t (by omega) (fun m hm => ?_) (fun m hm => ?_)) L
    · unfold Tri.Pair at hm
      exact h3 (by omega)
    · unfold Tri.Pair at hm
      exact h6 (by omega)
  constructor
  · intro φ he
    obtain ⟨φ', h⟩ := emb_of (hCh _ _ _ _ _) φ
    rw [← h] at he
    exact main _ ((core_two G r s hr hs).1 φ') he
  · intro d hd φ he
    obtain ⟨φ', h⟩ := emb_of (hCh _ _ _ _ _) φ
    rw [← h] at he
    exact main _ ((core_two G r s hr hs).2 d hd φ') he

end
