import OMAReductions.R_mo_497012_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_497012

namespace OMA.R_mo_497012_R1_H3_R1

private abbrev L := LaurentPolynomial ℤ

open Classical in
private noncomputable def sphericalBar {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) : M.Group →₀ L :=
  w.foldl (fun c s =>
    c.sum fun x p =>
      let xs := x * M.simple s
      let terms := if IsDominant M xs then
        inverseSimpleTerms x xs true (decide (M.toCoxeterSystem.length x <
          M.toCoxeterSystem.length xs))
      else [(x, 1, 1)]
      terms.foldl (fun acc (y, e, a) =>
        acc + Finsupp.single y (p * LaurentPolynomial.C a * LaurentPolynomial.T e)) 0)
    (Finsupp.single 1 1)

open Classical in
private def spherical {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : Prop :=
  c x = 1 ∧
  (∀ y, y ≠ x →
    if IsDominant M y ∧ bruhatLE M y x then
      ∃ p : Polynomial ℤ, c y = LaurentPolynomial.T 1 * p.toLaurent
    else c y = 0) ∧
  c = c.sum (fun y p => LaurentPolynomial.invert p •
    sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)))

private noncomputable def twist {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : M.Group →₀ L :=
  c.sum fun y p => Finsupp.single y ((-1 : L) ^
    (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) * LaurentPolynomial.invert p)

private noncomputable def barMap {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) :
    (M.Group →₀ L) →+ (M.Group →₀ L) where
  toFun c := c.sum fun y p =>
    LaurentPolynomial.invert p •
      barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))
  map_zero' := Finsupp.sum_zero_index
  map_add' c d := by
    apply Finsupp.sum_add_index'
    · intro y
      simp
    · intro y p q
      simp [add_smul]

private theorem bar_smul {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (p : L)
    (c : M.Group →₀ L) :
    barMap M (p • c) = LaurentPolynomial.invert p • barMap M c := by
  change (p • c).sum (fun y a => LaurentPolynomial.invert a •
    barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y))) =
      LaurentPolynomial.invert p • c.sum (fun y a => LaurentPolynomial.invert a •
        barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)))
  rw [Finsupp.sum_smul_index]
  · simp only [Finsupp.sum, map_mul, mul_smul, Finset.smul_sum]
  · intro y
    simp

private theorem lift_inverse {G : Type*} (a b : G → G →₀ L) (f : G →₀ L)
    (h : ∀ i ∈ f.support, Finsupp.linearCombination L a (b i) = Finsupp.single i 1) :
    Finsupp.linearCombination L a (Finsupp.linearCombination L b f) = f := by
  classical
  rw [Finsupp.linearCombination_apply L (v := b), map_finsuppSum]
  simp only [map_smul, Finsupp.sum]
  calc
    _ = ∑ i ∈ f.support, f i • Finsupp.single i 1 :=
      Finset.sum_congr rfl fun i hi => congrArg (f i • ·) (h i hi)
    _ = f := by simp only [Finsupp.smul_single_one]; exact Finsupp.sum_single f

private theorem bar_lift {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (a : M.Group → M.Group →₀ L) (f : M.Group →₀ L)
    (h : ∀ i ∈ f.support, IsBarInvariant M (a i)) :
    barMap M (Finsupp.linearCombination L a f) =
      Finsupp.linearCombination L a
        (f.mapRange (LaurentPolynomial.invert : L → L) (map_zero _)) := by
  classical
  simp only [Finsupp.linearCombination_apply, map_finsuppSum, bar_smul]
  rw [Finsupp.sum_mapRange_index]
  · apply Finset.sum_congr rfl
    intro i hi
    change LaurentPolynomial.invert (f i) • barMap M (a i) =
      LaurentPolynomial.invert (f i) • a i
    rw [show barMap M (a i) = a i from (h i hi).symm]
  · intro i
    simp

def H1 : Prop :=
  ∀ (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1))),
    (∀ i j, M.M i j = d.exponent i j) →
    ∃ (b : ℕ) (S K : M.Group → M.Group →₀ L),
      (∀ y, IsDominant M y → spherical M y (S y)) ∧
      (∀ y z, IsDominant M y → K y z ≠ 0 → IsDominant M z) ∧
      (∀ z, IsDominant M z → K z z = 1) ∧
      (∀ y z n, n ∈ (K y z).coeff.support → -(b : ℤ) ≤ n) ∧
      (∀ y z, y ≠ z → ∀ n ∈ (K y z).coeff.support, n < 0) ∧
      let A := fun x => twist M x (S x)
      (∀ y, IsDominant M y → Finsupp.linearCombination L A (K y) = Finsupp.single y 1) ∧
      (∀ x, IsDominant M x → Finsupp.linearCombination L K (A x) = Finsupp.single x 1)

def H2 : Prop :=
  ∀ (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1))),
    (∀ i j, M.M i j = d.exponent i j) →
    ∀ x, IsDominant M x → ∀ c, spherical M x c → IsBarInvariant M (twist M x c)

theorem main : H1 → H2 → OMA.R_mo_497012_R1.H3 := by
  intro h1 h2 d M hm
  obtain ⟨b, S, K, hS, hKdom, hdiag, hmin, hneg, hAK, hKA⟩ := h1 d M hm
  refine ⟨b, fun z hz => ⟨fun y => K y z, hdiag z hz,
    fun y n hn => hmin y z n hn, fun y hy n hn => hneg y z hy n hn, ?_⟩⟩
  intro c hdom hbar
  let A := fun x => twist M x (S x)
  let f := Finsupp.linearCombination L K c
  have hf (i : M.Group) (hi : i ∈ f.support) : IsDominant M i := by
    by_contra hn
    apply Finsupp.mem_support_iff.mp hi
    simp only [f, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hz : K j i = 0 := by
      by_contra h
      exact hn (hKdom j i (hdom j (Finsupp.mem_support_iff.mp hj)) h)
    simp [hz]
  have hc : Finsupp.linearCombination L A f = c :=
    lift_inverse A K c (fun i hi => hAK i (hdom i (Finsupp.mem_support_iff.mp hi)))
  have hg : barMap M (Finsupp.linearCombination L A f) =
      Finsupp.linearCombination L A
        (f.mapRange (LaurentPolynomial.invert : L → L) (map_zero _)) :=
    bar_lift M A f (fun i hi => h2 d M hm i (hf i hi) (S i) (hS i (hf i hi)))
  rw [hc, show barMap M c = c from hbar.symm, ← hc] at hg
  have hh := congrArg (Finsupp.linearCombination L K) hg
  have hi (i : M.Group)
      (hi : i ∈ (f.mapRange (LaurentPolynomial.invert : L → L) (map_zero _)).support) :
      IsDominant M i :=
    hf i (Finsupp.support_mapRange hi)
  rw [lift_inverse K A f (fun i hi => hKA i (hf i hi)),
    lift_inverse K A _ (fun i hm => hKA i (hi i hm))] at hh
  have hz' := congrArg (fun g : M.Group →₀ L => g z) hh.symm
  simpa [f, Finsupp.mapRange_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, smul_eq_mul] using hz'

end OMA.R_mo_497012_R1_H3_R1
