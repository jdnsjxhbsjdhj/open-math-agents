import OMAReductions.R_oeis_a254617_R2
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction of `oeis-a254617.R2.H2` to Clean Ternary Quadratic Form Surjectivity (Even/Odd Split)

In `OMA.R_oeis_a254617_R2.H2`, the representation count `r m` is written as a set cardinality
over pairs `(x, t)` involving nested `Nat.sqrt`, branch-selected signs `w = ±h`, division
`d = (w - 1) / 3`, and explicit parity/bounds checks (`k % 2 = 0`, `(t + d) % 2 = 0`, `-t ≤ d ≤ t`).

We prove an exact equivalence (bijection) between that set and the clean ternary quadratic form
representation set:
`R_quad m = {(u, a, b) ∈ ℕ × ℤ × ℤ | 0 < u ∧ 0 < a ∧ a % 6 = 1 ∧ -1 ≤ b ∧ b % 6 = 5 ∧ 3 * u^2 + a^2 + b^2 = 24 * m + 5}.ncard`,
showing that the oddness of `u`, the evenness of `k`, and the parity condition `(t + d) % 2 = 0`
hold automatically by congruence modulo 8. We then split the unbounded surjectivity target
`n > 2056` into its even-multiplicity (`H1`) and odd-multiplicity (`H2`) branches.
-/

namespace OMA.R_oeis_a254617_R2_H2_R1

/-- Even-multiplicity surjectivity for `n > 2056` in the clean ternary quadratic form. -/
def H1 : Prop :=
  ∀ n : ℕ, 2056 < n → Even n → ∃ m : ℕ, 0 < m ∧
    {q : ℕ × ℤ × ℤ |
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
      3 * (q.1 : ℤ) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * (m : ℤ) + 5}.ncard = n

/-- Odd-multiplicity surjectivity for `n > 2056` in the clean ternary quadratic form. -/
def H2 : Prop :=
  ∀ n : ℕ, 2056 < n → Odd n → ∃ m : ℕ, 0 < m ∧
    {q : ℕ × ℤ × ℤ |
      0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
      3 * (q.1 : ℤ) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * (m : ℤ) + 5}.ncard = n

section

private noncomputable def R_quad (m : ℕ) : ℕ :=
  {q : ℕ × ℤ × ℤ |
    0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
    3 * (q.1 : ℤ) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * (m : ℤ) + 5}.ncard

private def S_orig (m : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1 ≤ Nat.sqrt (2 * m) ∧ p.2 ≤ Nat.sqrt (2 * m) ∧
    let b := 3 * (2 * p.1 + 1) ^ 2 + 18 * p.2 ^ 2
    let k := 24 * m + 5 - b
    let h := Nat.sqrt (k / 2)
    let w : ℤ := if h % 3 = 1 then (h : ℤ) else -(h : ℤ)
    let d := (w - 1) / 3
    b ≤ 24 * m + 5 ∧ k % 2 = 0 ∧ h * h = k / 2 ∧ w = 3 * d + 1 ∧
    -(p.2 : ℤ) ≤ d ∧ d ≤ p.2 ∧ ((p.2 : ℤ) + d) % 2 = 0}

private def S_quad (m : ℕ) : Set (ℕ × ℤ × ℤ) :=
  {q : ℕ × ℤ × ℤ |
    0 < q.1 ∧ 0 < q.2.1 ∧ q.2.1 % 6 = 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 % 6 = 5 ∧
    3 * (q.1 : ℤ) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * (m : ℤ) + 5}

private lemma odd_of_quad_eq {u : ℕ} {a b : ℤ} {m : ℕ}
    (ha : a % 6 = 1) (hb : b % 6 = 5)
    (heq : 3 * (u : ℤ) ^ 2 + a ^ 2 + b ^ 2 = 24 * (m : ℤ) + 5) :
    u % 2 = 1 := by
  have ha2 : a ^ 2 % 2 = 1 := by
    have : a = 2 * (a / 2) + 1 := by omega
    rw [this]; have : (2 * (a / 2) + 1) ^ 2 = 2 * (2 * (a / 2) ^ 2 + 2 * (a / 2)) + 1 := by ring
    omega
  have hb2 : b ^ 2 % 2 = 1 := by
    have : b = 2 * (b / 2) + 1 := by omega
    rw [this]; have : (2 * (b / 2) + 1) ^ 2 = 2 * (2 * (b / 2) ^ 2 + 2 * (b / 2)) + 1 := by ring
    omega
  by_contra hne
  have hu0 : (u : ℤ) % 2 = 0 := by omega
  have hu2 : (u : ℤ) ^ 2 % 2 = 0 := by
    have : (u : ℤ) = 2 * ((u : ℤ) / 2) := by omega
    rw [this]; have : (2 * ((u : ℤ) / 2)) ^ 2 = 2 * (2 * ((u : ℤ) / 2) ^ 2) := by ring
    omega
  omega

private lemma sign_recover (d : ℤ) :
    (if (3 * d + 1).natAbs % 3 = 1 then ((3 * d + 1).natAbs : ℤ) else -((3 * d + 1).natAbs : ℤ)) =
      3 * d + 1 := by
  by_cases h : 0 ≤ 3 * d + 1
  · have habs : ((3 * d + 1).natAbs : ℤ) = 3 * d + 1 := Int.natAbs_of_nonneg h
    have hmod : (3 * d + 1).natAbs % 3 = 1 := by omega
    rw [if_pos hmod, habs]
  · have habs : ((3 * d + 1).natAbs : ℤ) = -(3 * d + 1) := by
      have h1 : ((-(3 * d + 1)).natAbs : ℤ) = -(3 * d + 1) := Int.natAbs_of_nonneg (by omega)
      rw [Int.natAbs_neg] at h1; exact h1
    have hmod : (3 * d + 1).natAbs % 3 ≠ 1 := by omega
    rw [if_neg hmod, habs]
    ring

private lemma orig_card_eq_R_quad (m : ℕ) (hm : 0 < m) :
    (S_orig m).ncard = R_quad m := by
  rw [R_quad, Set.ncard_def, Set.ncard_def]
  apply Nat.card_congr
  refine
    { toFun := fun ⟨p, hp⟩ =>
        let b := 3 * (2 * p.1 + 1) ^ 2 + 18 * p.2 ^ 2
        let k := 24 * m + 5 - b
        let h := Nat.sqrt (k / 2)
        let w : ℤ := if h % 3 = 1 then (h : ℤ) else -(h : ℤ)
        let d := (w - 1) / 3
        ⟨(2 * p.1 + 1, 3 * ((p.2 : ℤ) + d) + 1, 3 * ((p.2 : ℤ) - d) - 1), ?_⟩
      invFun := fun ⟨q, hq⟩ =>
        ⟨((q.1 - 1) / 2, ((q.2.1 - 1) / 6 + (q.2.2 + 1) / 6).toNat), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rcases hp with ⟨_, _, hb, hk2, hsq, hw, hdl, hdu, hpar⟩
    change b ≤ 24 * m + 5 at hb
    change k % 2 = 0 at hk2
    change h * h = k / 2 at hsq
    change w = 3 * d + 1 at hw
    change -(p.2 : ℤ) ≤ d at hdl
    change d ≤ p.2 at hdu
    change ((p.2 : ℤ) + d) % 2 = 0 at hpar
    change 0 < 2 * p.1 + 1 ∧ 0 < 3 * ((p.2 : ℤ) + d) + 1 ∧ (3 * ((p.2 : ℤ) + d) + 1) % 6 = 1 ∧
      -1 ≤ 3 * ((p.2 : ℤ) - d) - 1 ∧ (3 * ((p.2 : ℤ) - d) - 1) % 6 = 5 ∧
      3 * ((2 * p.1 + 1 : ℕ) : ℤ) ^ 2 + (3 * ((p.2 : ℤ) + d) + 1) ^ 2 +
        (3 * ((p.2 : ℤ) - d) - 1) ^ 2 = 24 * (m : ℤ) + 5
    have hwsq : w ^ 2 = (h : ℤ) ^ 2 := by
      dsimp [w]
      split_ifs <;> ring
    have h2h : 2 * (h : ℤ) ^ 2 = (k : ℤ) := by
      have : 2 * (h * h) = k := by omega
      have : 2 * ((h : ℤ) * (h : ℤ)) = (k : ℤ) := by exact_mod_cast this
      linarith [sq (h : ℤ)]
    have hbk : (b : ℤ) + (k : ℤ) = 24 * (m : ℤ) + 5 := by
      have : b + k = 24 * m + 5 := by omega
      exact_mod_cast this
    have hq_id : 3 * ((2 * p.1 + 1 : ℕ) : ℤ) ^ 2 + (3 * ((p.2 : ℤ) + d) + 1) ^ 2 +
        (3 * ((p.2 : ℤ) - d) - 1) ^ 2 =
        (b : ℤ) + 2 * (3 * d + 1) ^ 2 := by
      dsimp [b]
      ring
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [hq_id, ← hw, hwsq, h2h, hbk]
  · rcases hq with ⟨hu0, ha0, ha6, hb0, hb6, heq⟩
    have hu_odd : q.1 % 2 = 1 := odd_of_quad_eq ha6 hb6 heq
    set x := (q.1 - 1) / 2
    set y : ℤ := (q.2.1 - 1) / 6
    set z : ℤ := (q.2.2 + 1) / 6
    have hy0 : 0 ≤ y := by omega
    have hz0 : 0 ≤ z := by omega
    have hux : (q.1 : ℤ) = 2 * (x : ℤ) + 1 := by omega
    have hay : q.2.1 = 6 * y + 1 := by omega
    have hbz : q.2.2 = 6 * z - 1 := by omega
    set t : ℕ := (y + z).toNat
    have ht_eq : (t : ℤ) = y + z := Int.toNat_of_nonneg (by omega)
    set d : ℤ := y - z
    have hmain : 3 * (2 * (x : ℤ) + 1) ^ 2 + 18 * (t : ℤ) ^ 2 + 2 * (3 * d + 1) ^ 2 =
        24 * (m : ℤ) + 5 := by
      have hid : 3 * (2 * (x : ℤ) + 1) ^ 2 + (6 * y + 1) ^ 2 + (6 * z - 1) ^ 2 =
          3 * (2 * (x : ℤ) + 1) ^ 2 + 18 * (y + z) ^ 2 + 2 * (3 * (y - z) + 1) ^ 2 := by ring
      rw [ht_eq]
      dsimp [d]
      rw [← hid, ← hux, ← hay, ← hbz]
      exact heq
    have hx_le : x ≤ Nat.sqrt (2 * m) := by
      have : (x : ℤ) ^ 2 ≤ 2 * (m : ℤ) := by
        nlinarith [sq_nonneg (t : ℤ), sq_nonneg (3 * d + 1), (show (0 : ℤ) ≤ x by positivity)]
      exact Nat.le_sqrt'.mpr (by exact_mod_cast this)
    have ht_le : t ≤ Nat.sqrt (2 * m) := by
      have : (t : ℤ) ^ 2 ≤ 2 * (m : ℤ) := by
        nlinarith [sq_nonneg (2 * (x : ℤ) + 1), sq_nonneg (3 * d + 1)]
      exact Nat.le_sqrt'.mpr (by exact_mod_cast this)
    set b := 3 * (2 * x + 1) ^ 2 + 18 * t ^ 2
    set k := 24 * m + 5 - b
    have hb_le : b ≤ 24 * m + 5 := by
      have : (b : ℤ) ≤ 24 * (m : ℤ) + 5 := by
        dsimp [b]; nlinarith [sq_nonneg (3 * d + 1)]
      exact_mod_cast this
    have hk_eq : (k : ℤ) = 2 * (3 * d + 1) ^ 2 := by
      have hbk : (b : ℤ) + (k : ℤ) = 24 * (m : ℤ) + 5 := by
        have : b + k = 24 * m + 5 := by omega
        exact_mod_cast this
      have hb_cast : (b : ℤ) = 3 * (2 * (x : ℤ) + 1) ^ 2 + 18 * (t : ℤ) ^ 2 := by
        simp [b]
      linarith
    have hk2 : k % 2 = 0 := by omega
    have hnat_sq : k / 2 = (3 * d + 1).natAbs * (3 * d + 1).natAbs := by
      have h1 : ((k / 2 : ℕ) : ℤ) = (3 * d + 1) ^ 2 := by omega
      have h2 : ((3 * d + 1).natAbs : ℤ) * ((3 * d + 1).natAbs : ℤ) = (3 * d + 1) ^ 2 := by
        rw [← sq, Int.natAbs_sq]
      exact_mod_cast (h1.trans h2.symm)
    have hh_eq : Nat.sqrt (k / 2) = (3 * d + 1).natAbs := by
      rw [hnat_sq, Nat.sqrt_eq]
    have hw_eq : (if Nat.sqrt (k / 2) % 3 = 1 then (Nat.sqrt (k / 2) : ℤ) else -(Nat.sqrt (k / 2) : ℤ)) =
        3 * d + 1 := by
      rw [hh_eq]
      exact sign_recover d
    have hd_eq : ((if Nat.sqrt (k / 2) % 3 = 1 then (Nat.sqrt (k / 2) : ℤ) else -(Nat.sqrt (k / 2) : ℤ)) - 1) / 3 = d := by
      rw [hw_eq]; omega
    refine ⟨hx_le, ht_le, hb_le, hk2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hh_eq, hnat_sq]
    · rw [hw_eq]; omega
    · rw [hd_eq]; omega
    · rw [hd_eq]; omega
    · rw [hd_eq]; omega
  · intro ⟨p, hp⟩
    ext
    · simp only; omega
    · rcases hp with ⟨_, _, _, _, _, _, hdl, hdu, hpar⟩
      simp only
      set b := 3 * (2 * p.1 + 1) ^ 2 + 18 * p.2 ^ 2
      set k := 24 * m + 5 - b
      set h := Nat.sqrt (k / 2)
      set w : ℤ := if h % 3 = 1 then (h : ℤ) else -(h : ℤ)
      set d := (w - 1) / 3
      have h1 : (3 * ((p.2 : ℤ) + d) + 1 - 1) / 6 + (3 * ((p.2 : ℤ) - d) - 1 + 1) / 6 = (p.2 : ℤ) := by
        omega
      rw [h1]
      exact Int.toNat_natCast p.2
  · intro ⟨q, hq⟩
    rcases hq with ⟨hu0, ha0, ha6, hb0, hb6, heq⟩
    have hu_odd : q.1 % 2 = 1 := odd_of_quad_eq ha6 hb6 heq
    set x := (q.1 - 1) / 2
    set y : ℤ := (q.2.1 - 1) / 6
    set z : ℤ := (q.2.2 + 1) / 6
    have hy0 : 0 ≤ y := by omega
    have hz0 : 0 ≤ z := by omega
    have hux : (q.1 : ℤ) = 2 * (x : ℤ) + 1 := by omega
    have hay : q.2.1 = 6 * y + 1 := by omega
    have hbz : q.2.2 = 6 * z - 1 := by omega
    set t : ℕ := (y + z).toNat
    have ht_eq : (t : ℤ) = y + z := Int.toNat_of_nonneg (by omega)
    set d : ℤ := y - z
    have hmain : 3 * (2 * (x : ℤ) + 1) ^ 2 + 18 * (t : ℤ) ^ 2 + 2 * (3 * d + 1) ^ 2 =
        24 * (m : ℤ) + 5 := by
      have hid : 3 * (2 * (x : ℤ) + 1) ^ 2 + (6 * y + 1) ^ 2 + (6 * z - 1) ^ 2 =
          3 * (2 * (x : ℤ) + 1) ^ 2 + 18 * (y + z) ^ 2 + 2 * (3 * (y - z) + 1) ^ 2 := by ring
      rw [ht_eq]; dsimp [d]; rw [← hid, ← hux, ← hay, ← hbz]; exact heq
    set b := 3 * (2 * x + 1) ^ 2 + 18 * t ^ 2
    set k := 24 * m + 5 - b
    have hb_le : b ≤ 24 * m + 5 := by
      have : (b : ℤ) ≤ 24 * (m : ℤ) + 5 := by
        dsimp [b]; nlinarith [sq_nonneg (3 * d + 1)]
      exact_mod_cast this
    have hk_eq : (k : ℤ) = 2 * (3 * d + 1) ^ 2 := by
      have hbk : (b : ℤ) + (k : ℤ) = 24 * (m : ℤ) + 5 := by
        have : b + k = 24 * m + 5 := by omega
        exact_mod_cast this
      have hb_cast : (b : ℤ) = 3 * (2 * (x : ℤ) + 1) ^ 2 + 18 * (t : ℤ) ^ 2 := by
        simp [b]
      linarith
    have hnat_sq : k / 2 = (3 * d + 1).natAbs * (3 * d + 1).natAbs := by
      have h1 : ((k / 2 : ℕ) : ℤ) = (3 * d + 1) ^ 2 := by omega
      have h2 : ((3 * d + 1).natAbs : ℤ) * ((3 * d + 1).natAbs : ℤ) = (3 * d + 1) ^ 2 := by
        rw [← sq, Int.natAbs_sq]
      exact_mod_cast (h1.trans h2.symm)
    have hh_eq : Nat.sqrt (k / 2) = (3 * d + 1).natAbs := by
      rw [hnat_sq, Nat.sqrt_eq]
    have hw_eq : (if Nat.sqrt (k / 2) % 3 = 1 then (Nat.sqrt (k / 2) : ℤ) else -(Nat.sqrt (k / 2) : ℤ)) =
        3 * d + 1 := by
      rw [hh_eq]; exact sign_recover d
    have hd_eq : ((if Nat.sqrt (k / 2) % 3 = 1 then (Nat.sqrt (k / 2) : ℤ) else -(Nat.sqrt (k / 2) : ℤ)) - 1) / 3 = d := by
      rw [hw_eq]; omega
    ext
    · simp only; omega
    · simp only; rw [hd_eq, ht_eq]; omega
    · simp only; rw [hd_eq, ht_eq]; omega

end

theorem main : H1 → H2 → OMA.R_oeis_a254617_R2.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨m, hm, hr⟩ := h1 n hn hev
    exact ⟨m, hm, (orig_card_eq_R_quad m hm).trans hr⟩
  · obtain ⟨m, hm, hr⟩ := h2 n hn hodd
    exact ⟨m, hm, (orig_card_eq_R_quad m hm).trans hr⟩

end OMA.R_oeis_a254617_R2_H2_R1
