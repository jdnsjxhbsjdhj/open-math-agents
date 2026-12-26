import OMAStatements.S_oeis_a387350
import Mathlib.Tactic

-- Credit: @xor2k (first proof), @keeperxy (previous shortening)
-- Credit: @pmcao (related floor calculation in A387351), @StarrySky123123 (interval proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/proofs/oeis-a387350.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a387351.lean
-- Source: https://oeis.org/A387350 and https://oeis.org/A387348

open OMA.S_oeis_a387350

private theorem phiSq : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem bounds : (1618 : ℝ) / 1000 < phi ∧ phi < 1619 / 1000 := by
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have := Real.sqrt_nonneg 5
  unfold phi
  constructor <;> nlinarith

/-- Below phi/2 the inner floor loses one. The outer floor then loses
two exactly when the fractional part is below (phi - 1)/2. -/
private theorem threshold (n m : ℤ) (h : 0 ≤ (n : ℝ) * phi - m)
    (u : (n : ℝ) * phi - m < 1) : hit n ↔ (n : ℝ) * phi - m < (phi - 1) / 2 := by
  obtain ⟨lo, hi⟩ := bounds
  have fm : ⌊(n : ℝ) * phi⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have key : ((m : ℝ) + n) * phi = 2 * m + n + ((n : ℝ) * phi - m) * (2 - phi) := by
    linear_combination (n : ℝ) * phiSq
  have pos : 0 < 2 - phi := by linarith
  have nonneg := mul_nonneg h pos.le
  have eq (k : ℤ) : 2 * m + n - 1 - k = 1 ↔ k = 2 * m + n - 2 := by omega
  unfold hit difference
  dsimp only
  rw [fm, eq, Int.floor_eq_iff]
  by_cases t : (n : ℝ) * phi - m < phi / 2
  · have inner : ⌊(n : ℝ) * (phi + 1) - phi / 2⌋ = m + n - 1 :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [inner]
    push_cast
    conv_rhs => rw [← mul_lt_mul_iff_left₀ pos]
    constructor
    · intro p
      linarith [p.2, phiSq]
    · intro p
      constructor <;> linarith [phiSq]
  · have inner : ⌊(n : ℝ) * (phi + 1) - phi / 2⌋ = m + n :=
      Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [inner]
    push_cast
    exact ⟨fun p => by linarith [p.2], fun p => by linarith⟩

private theorem window (n : ℤ) :
    hit n ↔ ∃ m : ℤ, 0 ≤ (n : ℝ) * phi - m ∧ (n : ℝ) * phi - m < (phi - 1) / 2 := by
  constructor
  · intro h
    have l : 0 ≤ (n : ℝ) * phi - ⌊(n : ℝ) * phi⌋ := Int.fract_nonneg _
    exact ⟨_, l, (threshold _ _ l (Int.fract_lt_one _)).mp h⟩
  · rintro ⟨m, l, u⟩
    exact (threshold n m l (by linarith [bounds.2])).mpr u

/-- Take v = 0 for one hit and v = -310 for the difference of two hits. -/
private theorem lattice (i k v : ℤ) (hi : 0 < i)
    (l : (v : ℝ) ≤ 1000 * ((i : ℝ) * phi - k))
    (u : (i : ℝ) * phi - k < (phi - 1) / 2) :
    1618 * i - 310 < 1000 * k ∧ 1000 * k < 1619 * i - v := by
  obtain ⟨p, q⟩ := bounds
  have h : (0 : ℝ) < i := by exact_mod_cast hi
  have r : (1618 : ℝ) * i - 310 < 1000 * (k : ℝ) ∧ 1000 * (k : ℝ) < 1619 * i - v := by
    constructor <;> nlinarith
  exact_mod_cast r

theorem OMA.solution : type_of% @OMA.S_oeis_a387350.main := by
  obtain ⟨lo, hi⟩ := bounds
  have gap : gaps = ({2, 3, 5} : Set ℤ) := by
    ext d
    constructor
    · rintro ⟨n, _, h, hd, next, first⟩
      obtain ⟨m, l, u⟩ := (window n).mp h
      -- A translate by three or five always returns to the interval.
      have top : d ≤ 5 := by
        by_contra! b
        by_cases a : 0 ≤ ((n : ℝ) + 3) * phi - (m + 5)
        · exact first 3 (by decide) (by omega)
            ((window _).mpr ⟨m + 5, by push_cast; constructor <;> linarith⟩)
        · exact first 5 (by decide) (by omega)
            ((window _).mpr ⟨m + 8, by push_cast; constructor <;> linarith⟩)
      obtain ⟨k, x, y⟩ := (window _).mp next
      push_cast at x y
      have := lattice d (k - m) (-310) hd (by push_cast; linarith) (by push_cast; linarith)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      interval_cases d <;> omega
    · have row (n m : ℤ) (p : 0 ≤ (n : ℝ) * phi - m ∧ (n : ℝ) * phi - m < (phi - 1) / 2) :
          hit n := (window n).mpr ⟨m, p⟩
      rintro (rfl | rfl | rfl)
      all_goals first
        | refine ⟨13, by decide, row 13 21 ?_, by decide, row 15 24 ?_, ?_⟩
        | refine ⟨2, by decide, row 2 3 ?_, by decide, row 5 8 ?_, ?_⟩
        | refine ⟨5, by decide, row 5 8 ?_, by decide, row 10 16 ?_, ?_⟩
      all_goals first
        | constructor <;> norm_num <;> linarith
        | intro i hi hd h
          obtain ⟨j, l, u⟩ := (window _).mp h
          have := lattice _ j 0 (by omega) (by rw [Int.cast_zero]; linarith) u
          interval_cases i <;> omega
  rw [gap]
  simp
