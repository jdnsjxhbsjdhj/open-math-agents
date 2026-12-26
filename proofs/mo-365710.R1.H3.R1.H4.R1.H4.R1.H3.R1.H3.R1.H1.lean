import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

namespace Part1

section WeylSetup

variable (L : Type) [Field L] (r : ℕ)

/-- Position generator x_i in the Weyl algebra. -/
noncomputable def wx (i : Fin r) : WeylAlgebra L r :=
  RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i))

/-- Derivative generator d_i in the Weyl algebra. -/
noncomputable def wd (i : Fin r) : WeylAlgebra L r :=
  RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i))

private lemma wx_comm (i j : Fin r) : wx L r i * wx L r j = wx L r j * wx L r i := by
  change RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inl i) * FreeAlgebra.ι L (.inl j)) =
    RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inl j) * FreeAlgebra.ι L (.inl i))
  exact Quotient.sound (RingCon.le_ringConGen _ _ (WeylRel.positions i j))

private lemma wd_comm (i j : Fin r) : wd L r i * wd L r j = wd L r j * wd L r i := by
  change RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inr i) * FreeAlgebra.ι L (.inr j)) =
    RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inr j) * FreeAlgebra.ι L (.inr i))
  exact Quotient.sound (RingCon.le_ringConGen _ _ (WeylRel.derivatives i j))

private lemma wd_mul_wx (i j : Fin r) :
    wd L r i * wx L r j = wx L r j * wd L r i + if i = j then 1 else 0 := by
  have hrel := Quotient.sound (s := (ringConGen (WeylRel L r)).toSetoid)
    (RingCon.le_ringConGen _ _ (WeylRel.mixed i j))
  change RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inr i) * FreeAlgebra.ι L (.inl j)) =
    RingCon.mk' (ringConGen (WeylRel L r))
      (FreeAlgebra.ι L (.inl j) * FreeAlgebra.ι L (.inr i) + if i = j then 1 else 0) at hrel
  rw [map_mul, map_add, map_mul] at hrel
  split_ifs at hrel ⊢
  · simpa [wx, wd] using hrel
  · simpa [wx, wd] using hrel

private lemma wd_mul_wx_self_pow (i : Fin r) :
    ∀ n : ℕ, wd L r i * wx L r i ^ (n + 1) =
      wx L r i ^ (n + 1) * wd L r i + ((n + 1 : ℕ) : WeylAlgebra L r) * wx L r i ^ n
  | 0 => by
    simpa using wd_mul_wx L r i i
  | n + 1 => by
    have ih := wd_mul_wx_self_pow i n
    have h1 : wd L r i * wx L r i = wx L r i * wd L r i + 1 := by
      simpa using wd_mul_wx L r i i
    calc wd L r i * wx L r i ^ (n + 2)
        = (wd L r i * wx L r i ^ (n + 1)) * wx L r i := by rw [pow_succ, mul_assoc]
      _ = (wx L r i ^ (n + 1) * wd L r i + ((n + 1 : ℕ) : WeylAlgebra L r) * wx L r i ^ n) *
            wx L r i := by rw [ih]
      _ = wx L r i ^ (n + 1) * (wd L r i * wx L r i) +
            ((n + 1 : ℕ) : WeylAlgebra L r) * (wx L r i ^ n * wx L r i) := by
          rw [add_mul, mul_assoc, mul_assoc]
      _ = wx L r i ^ (n + 1) * (wx L r i * wd L r i + 1) +
            ((n + 1 : ℕ) : WeylAlgebra L r) * wx L r i ^ (n + 1) := by
          rw [h1, ← pow_succ]
      _ = wx L r i ^ (n + 2) * wd L r i +
            ((n + 2 : ℕ) : WeylAlgebra L r) * wx L r i ^ (n + 1) := by
          rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, add_assoc]
          congr 1
          have hcast : ((n + 2 : ℕ) : WeylAlgebra L r) =
              ((n + 1 : ℕ) : WeylAlgebra L r) + 1 := Nat.cast_succ (n + 1)
          rw [hcast, add_mul, one_mul, add_comm]

private lemma wd_mul_wx_pow_of_ne {i j : Fin r} (hij : i ≠ j) (n : ℕ) :
    wd L r i * wx L r j ^ n = wx L r j ^ n * wd L r i := by
  have hc : Commute (wd L r i) (wx L r j) := by
    change wd L r i * wx L r j = wx L r j * wd L r i
    simpa [hij] using wd_mul_wx L r i j
  exact hc.pow_right n

/-- Ordered product of position powers up to index k. -/
noncomputable def xProdAux (α : Fin r → ℕ) : ∀ k ≤ r, WeylAlgebra L r
  | 0, _ => 1
  | k + 1, hk => wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * xProdAux α k (Nat.le_of_succ_le hk)

/-- Ordered product of derivative powers up to index k. -/
noncomputable def dProdAux (β : Fin r → ℕ) : ∀ k ≤ r, WeylAlgebra L r
  | 0, _ => 1
  | k + 1, hk => wd L r ⟨k, hk⟩ ^ β ⟨k, hk⟩ * dProdAux β k (Nat.le_of_succ_le hk)

/-- Position monomial x^α. -/
noncomputable def xProd (α : Fin r → ℕ) : WeylAlgebra L r := xProdAux L r α r le_rfl

/-- Derivative monomial d^β. -/
noncomputable def dProd (β : Fin r → ℕ) : WeylAlgebra L r := dProdAux L r β r le_rfl

/-- Normal-ordered Weyl monomial x^α d^β. -/
noncomputable def wmon (α β : Fin r → ℕ) : WeylAlgebra L r := xProd L r α * dProd L r β

private lemma xProdAux_comm_wx (i : Fin r) (α : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r), wx L r i * xProdAux L r α k hk = xProdAux L r α k hk * wx L r i
  | 0, _ => by simp [xProdAux]
  | k + 1, hk => by
    have hc : Commute (wx L r i) (wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩) :=
      Commute.pow_right (wx_comm L r i ⟨k, hk⟩) _
    calc wx L r i * (wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * xProdAux L r α k (Nat.le_of_succ_le hk))
        = (wx L r i * wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩) * xProdAux L r α k (Nat.le_of_succ_le hk) := by
          rw [mul_assoc]
      _ = (wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * wx L r i) * xProdAux L r α k (Nat.le_of_succ_le hk) := by
          rw [hc.eq]
      _ = wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * (wx L r i * xProdAux L r α k (Nat.le_of_succ_le hk)) := by
          rw [mul_assoc]
      _ = wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * (xProdAux L r α k (Nat.le_of_succ_le hk) * wx L r i) := by
          rw [xProdAux_comm_wx i α k (Nat.le_of_succ_le hk)]
      _ = (wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * xProdAux L r α k (Nat.le_of_succ_le hk)) * wx L r i := by
          rw [mul_assoc]

private lemma dProdAux_comm_wd (i : Fin r) (β : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r), wd L r i * dProdAux L r β k hk = dProdAux L r β k hk * wd L r i
  | 0, _ => by simp [dProdAux]
  | k + 1, hk => by
    have hc : Commute (wd L r i) (wd L r ⟨k, hk⟩ ^ β ⟨k, hk⟩) :=
      Commute.pow_right (wd_comm L r i ⟨k, hk⟩) _
    calc wd L r i * (wd L r ⟨k, hk⟩ ^ β ⟨k, hk⟩ * dProdAux L r β k (Nat.le_of_succ_le hk))
        = (wd L r i * wd L r ⟨k, hk⟩ ^ β ⟨k, hk⟩) * dProdAux L r β k (Nat.le_of_succ_le hk) := by
          rw [mul_assoc]
      _ = (wd L r ⟨k, hk⟩ ^ β ⟨k, hk⟩ * wd L r i) * dProdAux L r β k (Nat.le_of_succ_le hk) := by
          rw [hc.eq]
      _ = wd L r ⟨k, hk⟩ ^ β ⟨k, hk⟩ * (wd L r i * dProdAux L r β k (Nat.le_of_succ_le hk)) := by
          rw [mul_assoc]
      _ = wd L r ⟨k, hk⟩ ^ β ⟨k, hk⟩ * (dProdAux L r β k (Nat.le_of_succ_le hk) * wd L r i) := by
          rw [dProdAux_comm_wd i β k (Nat.le_of_succ_le hk)]
      _ = (wd L r ⟨k, hk⟩ ^ β ⟨k, hk⟩ * dProdAux L r β k (Nat.le_of_succ_le hk)) * wd L r i := by
          rw [mul_assoc]

private lemma xProdAux_mul (α₁ α₂ : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r),
      xProdAux L r α₁ k hk * xProdAux L r α₂ k hk = xProdAux L r (α₁ + α₂) k hk
  | 0, _ => by simp [xProdAux]
  | k + 1, hk => by
    have hcomm : xProdAux L r α₁ k (Nat.le_of_succ_le hk) * wx L r ⟨k, hk⟩ ^ α₂ ⟨k, hk⟩ =
        wx L r ⟨k, hk⟩ ^ α₂ ⟨k, hk⟩ * xProdAux L r α₁ k (Nat.le_of_succ_le hk) :=
      ((Commute.symm (xProdAux_comm_wx L r ⟨k, hk⟩ α₁ k (Nat.le_of_succ_le hk))).pow_right _).eq
    calc (wx L r ⟨k, hk⟩ ^ α₁ ⟨k, hk⟩ * xProdAux L r α₁ k (Nat.le_of_succ_le hk)) *
          (wx L r ⟨k, hk⟩ ^ α₂ ⟨k, hk⟩ * xProdAux L r α₂ k (Nat.le_of_succ_le hk))
        = wx L r ⟨k, hk⟩ ^ α₁ ⟨k, hk⟩ *
            ((xProdAux L r α₁ k (Nat.le_of_succ_le hk) * wx L r ⟨k, hk⟩ ^ α₂ ⟨k, hk⟩) *
              xProdAux L r α₂ k (Nat.le_of_succ_le hk)) := by
          simp only [mul_assoc]
      _ = wx L r ⟨k, hk⟩ ^ α₁ ⟨k, hk⟩ *
            ((wx L r ⟨k, hk⟩ ^ α₂ ⟨k, hk⟩ * xProdAux L r α₁ k (Nat.le_of_succ_le hk)) *
              xProdAux L r α₂ k (Nat.le_of_succ_le hk)) := by
          rw [hcomm]
      _ = (wx L r ⟨k, hk⟩ ^ α₁ ⟨k, hk⟩ * wx L r ⟨k, hk⟩ ^ α₂ ⟨k, hk⟩) *
            (xProdAux L r α₁ k (Nat.le_of_succ_le hk) *
              xProdAux L r α₂ k (Nat.le_of_succ_le hk)) := by
          simp only [mul_assoc]
      _ = wx L r ⟨k, hk⟩ ^ ((α₁ + α₂) ⟨k, hk⟩) *
            xProdAux L r (α₁ + α₂) k (Nat.le_of_succ_le hk) := by
          rw [← pow_add, xProdAux_mul α₁ α₂ k (Nat.le_of_succ_le hk)]
          rfl

private lemma dProdAux_mul (β₁ β₂ : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r),
      dProdAux L r β₁ k hk * dProdAux L r β₂ k hk = dProdAux L r (β₁ + β₂) k hk
  | 0, _ => by simp [dProdAux]
  | k + 1, hk => by
    have hcomm : dProdAux L r β₁ k (Nat.le_of_succ_le hk) * wd L r ⟨k, hk⟩ ^ β₂ ⟨k, hk⟩ =
        wd L r ⟨k, hk⟩ ^ β₂ ⟨k, hk⟩ * dProdAux L r β₁ k (Nat.le_of_succ_le hk) :=
      ((Commute.symm (dProdAux_comm_wd L r ⟨k, hk⟩ β₁ k (Nat.le_of_succ_le hk))).pow_right _).eq
    calc (wd L r ⟨k, hk⟩ ^ β₁ ⟨k, hk⟩ * dProdAux L r β₁ k (Nat.le_of_succ_le hk)) *
          (wd L r ⟨k, hk⟩ ^ β₂ ⟨k, hk⟩ * dProdAux L r β₂ k (Nat.le_of_succ_le hk))
        = wd L r ⟨k, hk⟩ ^ β₁ ⟨k, hk⟩ *
            ((dProdAux L r β₁ k (Nat.le_of_succ_le hk) * wd L r ⟨k, hk⟩ ^ β₂ ⟨k, hk⟩) *
              dProdAux L r β₂ k (Nat.le_of_succ_le hk)) := by
          simp only [mul_assoc]
      _ = wd L r ⟨k, hk⟩ ^ β₁ ⟨k, hk⟩ *
            ((wd L r ⟨k, hk⟩ ^ β₂ ⟨k, hk⟩ * dProdAux L r β₁ k (Nat.le_of_succ_le hk)) *
              dProdAux L r β₂ k (Nat.le_of_succ_le hk)) := by
          rw [hcomm]
      _ = (wd L r ⟨k, hk⟩ ^ β₁ ⟨k, hk⟩ * wd L r ⟨k, hk⟩ ^ β₂ ⟨k, hk⟩) *
            (dProdAux L r β₁ k (Nat.le_of_succ_le hk) *
              dProdAux L r β₂ k (Nat.le_of_succ_le hk)) := by
          simp only [mul_assoc]
      _ = wd L r ⟨k, hk⟩ ^ ((β₁ + β₂) ⟨k, hk⟩) *
            dProdAux L r (β₁ + β₂) k (Nat.le_of_succ_le hk) := by
          rw [← pow_add, dProdAux_mul β₁ β₂ k (Nat.le_of_succ_le hk)]
          rfl

private lemma xProd_mul (α₁ α₂ : Fin r → ℕ) :
    xProd L r α₁ * xProd L r α₂ = xProd L r (α₁ + α₂) :=
  xProdAux_mul L r α₁ α₂ r le_rfl

private lemma dProd_mul (β₁ β₂ : Fin r → ℕ) :
    dProd L r β₁ * dProd L r β₂ = dProd L r (β₁ + β₂) :=
  dProdAux_mul L r β₁ β₂ r le_rfl

private lemma xProdAux_zero : ∀ (k : ℕ) (hk : k ≤ r), xProdAux L r 0 k hk = 1
  | 0, _ => rfl
  | k + 1, hk => by simp [xProdAux, xProdAux_zero k (Nat.le_of_succ_le hk)]

private lemma dProdAux_zero : ∀ (k : ℕ) (hk : k ≤ r), dProdAux L r 0 k hk = 1
  | 0, _ => rfl
  | k + 1, hk => by simp [dProdAux, dProdAux_zero k (Nat.le_of_succ_le hk)]

private lemma wmon_zero : wmon L r 0 0 = 1 := by
  simp [wmon, xProd, dProd, xProdAux_zero, dProdAux_zero]

private lemma xProdAux_single (i : Fin r) :
    ∀ (k : ℕ) (hk : k ≤ r),
      xProdAux L r (Pi.single i 1) k hk = if i.1 < k then wx L r i else 1
  | 0, _ => by simp [xProdAux]
  | k + 1, hk => by
    rw [xProdAux, xProdAux_single i k (Nat.le_of_succ_le hk)]
    by_cases h : i = ⟨k, hk⟩
    · subst h
      simp
    · have hne : (⟨k, hk⟩ : Fin r) ≠ i := fun h' => h h'.symm
      have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by
        have h1 : i.1 ≠ k := fun h' => h (Fin.ext h')
        omega
      simp [Pi.single_eq_of_ne hne, hlt]

private lemma dProdAux_single (i : Fin r) :
    ∀ (k : ℕ) (hk : k ≤ r),
      dProdAux L r (Pi.single i 1) k hk = if i.1 < k then wd L r i else 1
  | 0, _ => by simp [dProdAux]
  | k + 1, hk => by
    rw [dProdAux, dProdAux_single i k (Nat.le_of_succ_le hk)]
    by_cases h : i = ⟨k, hk⟩
    · subst h
      simp
    · have hne : (⟨k, hk⟩ : Fin r) ≠ i := fun h' => h h'.symm
      have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by
        have h1 : i.1 ≠ k := fun h' => h (Fin.ext h')
        omega
      simp [Pi.single_eq_of_ne hne, hlt]

private lemma xProd_single (i : Fin r) : xProd L r (Pi.single i 1) = wx L r i := by
  simpa [xProd, i.2] using xProdAux_single L r i r le_rfl

private lemma dProd_single (i : Fin r) : dProd L r (Pi.single i 1) = wd L r i := by
  simpa [dProd, i.2] using dProdAux_single L r i r le_rfl

private lemma xProdAux_congr_lt {α₁ α₂ : Fin r → ℕ} :
    ∀ (k : ℕ) (hk : k ≤ r),
      (∀ j : Fin r, j.1 < k → α₁ j = α₂ j) →
      xProdAux L r α₁ k hk = xProdAux L r α₂ k hk
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    rw [xProdAux, xProdAux, h ⟨k, hk⟩ (Nat.lt_succ_self k),
      xProdAux_congr_lt k (Nat.le_of_succ_le hk) (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private lemma wd_mul_xProdAux (i : Fin r) (α : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r),
      wd L r i * xProdAux L r α k hk =
        xProdAux L r α k hk * wd L r i +
          if i.1 < k ∧ 0 < α i then
            ((α i : ℕ) : WeylAlgebra L r) *
              xProdAux L r (Function.update α i (α i - 1)) k hk
          else 0
  | 0, _ => by simp [xProdAux]
  | k + 1, hk => by
    have hk' := Nat.le_of_succ_le hk
    rw [xProdAux]
    by_cases heq : i = ⟨k, hk⟩
    · subst heq
      have hni : ¬ ((⟨k, hk⟩ : Fin r).1 < k) := Nat.lt_irrefl k
      have hcomm_tail : wd L r ⟨k, hk⟩ * xProdAux L r α k hk' =
          xProdAux L r α k hk' * wd L r ⟨k, hk⟩ := by
        simpa [hni] using wd_mul_xProdAux ⟨k, hk⟩ α k hk'
      have hupd_tail : xProdAux L r (Function.update α ⟨k, hk⟩ (α ⟨k, hk⟩ - 1)) k hk' =
          xProdAux L r α k hk' := by
        apply xProdAux_congr_lt
        intro j hj
        have hne : j ≠ ⟨k, hk⟩ := fun h => Nat.ne_of_lt hj (congrArg Fin.val h)
        exact Function.update_of_ne hne _ _
      cases hα : α ⟨k, hk⟩ with
      | zero =>
        simp [hcomm_tail]
      | succ m =>
        have hstep := wd_mul_wx_self_pow L r ⟨k, hk⟩ m
        rw [hα, Nat.add_sub_cancel] at hupd_tail
        simp only [Nat.lt_succ_self, Nat.succ_pos, and_self, ↓reduceIte,
          xProdAux, Function.update_self, Nat.add_sub_cancel]
        rw [hupd_tail]
        calc wd L r ⟨k, hk⟩ * (wx L r ⟨k, hk⟩ ^ (m + 1) * xProdAux L r α k hk')
            = (wd L r ⟨k, hk⟩ * wx L r ⟨k, hk⟩ ^ (m + 1)) * xProdAux L r α k hk' := by
              rw [mul_assoc]
          _ = (wx L r ⟨k, hk⟩ ^ (m + 1) * wd L r ⟨k, hk⟩ +
                ((m + 1 : ℕ) : WeylAlgebra L r) * wx L r ⟨k, hk⟩ ^ m) *
                xProdAux L r α k hk' := by rw [hstep]
          _ = wx L r ⟨k, hk⟩ ^ (m + 1) * (wd L r ⟨k, hk⟩ * xProdAux L r α k hk') +
                ((m + 1 : ℕ) : WeylAlgebra L r) *
                  (wx L r ⟨k, hk⟩ ^ m * xProdAux L r α k hk') := by
              rw [add_mul, mul_assoc, mul_assoc]
          _ = wx L r ⟨k, hk⟩ ^ (m + 1) * xProdAux L r α k hk' * wd L r ⟨k, hk⟩ +
                ((m + 1 : ℕ) : WeylAlgebra L r) *
                  (wx L r ⟨k, hk⟩ ^ m * xProdAux L r α k hk') := by
              rw [hcomm_tail, ← mul_assoc]
    · have hne : i ≠ ⟨k, hk⟩ := heq
      have hne' : (⟨k, hk⟩ : Fin r) ≠ i := fun h => heq h.symm
      have hcomm_head := wd_mul_wx_pow_of_ne L r hne (α ⟨k, hk⟩)
      have ih := wd_mul_xProdAux i α k hk'
      have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by
        have h1 : i.1 ≠ k := fun h => heq (Fin.ext h)
        omega
      calc wd L r i * (wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * xProdAux L r α k hk')
          = (wd L r i * wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩) * xProdAux L r α k hk' := by rw [mul_assoc]
        _ = (wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * wd L r i) * xProdAux L r α k hk' := by rw [hcomm_head]
        _ = wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * (wd L r i * xProdAux L r α k hk') := by rw [mul_assoc]
        _ = wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * (xProdAux L r α k hk' * wd L r i +
              if i.1 < k ∧ 0 < α i then
                ((α i : ℕ) : WeylAlgebra L r) *
                  xProdAux L r (Function.update α i (α i - 1)) k hk'
              else 0) := by rw [ih]
        _ = (wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩ * xProdAux L r α k hk') * wd L r i +
              if i.1 < k + 1 ∧ 0 < α i then
                ((α i : ℕ) : WeylAlgebra L r) *
                  xProdAux L r (Function.update α i (α i - 1)) (k + 1) hk
              else 0 := by
            rw [mul_add, ← mul_assoc]
            congr 1
            simp only [hlt]
            split_ifs
            · simp only [xProdAux, Function.update_of_ne hne']
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              exact (Nat.cast_commute (α i) (wx L r ⟨k, hk⟩ ^ α ⟨k, hk⟩)).symm.eq
            · simp

private lemma wd_mul_xProd (i : Fin r) (α : Fin r → ℕ) :
    wd L r i * xProd L r α =
      xProd L r α * wd L r i +
        if 0 < α i then
          ((α i : ℕ) : WeylAlgebra L r) *
            xProd L r (Function.update α i (α i - 1))
        else 0 := by
  simpa [xProd, i.2] using wd_mul_xProdAux L r i α r le_rfl

/-- Total degree of a normal-ordered monomial index (α, β). -/
def wdeg (α β : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r, (α i + β i)

/-- Filtration submodule F k spanned by normal-ordered monomials of degree ≤ k. -/
noncomputable def wFilt (k : ℕ) : Submodule L (WeylAlgebra L r) :=
  Submodule.span L { a | ∃ α β, wdeg r α β ≤ k ∧ a = wmon L r α β }

private lemma wmon_mem_wFilt {α β : Fin r → ℕ} {k : ℕ} (h : wdeg r α β ≤ k) :
    wmon L r α β ∈ wFilt L r k :=
  Submodule.subset_span ⟨α, β, h, rfl⟩

private lemma wFilt_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    wFilt L r k₁ ≤ wFilt L r k₂ := by
  apply Submodule.span_mono
  rintro a ⟨α, β, hdeg, rfl⟩
  exact ⟨α, β, le_trans hdeg h, rfl⟩

private lemma one_mem_wFilt (k : ℕ) : (1 : WeylAlgebra L r) ∈ wFilt L r k := by
  rw [← wmon_zero L r]
  exact wmon_mem_wFilt L r (by simp [wdeg])

private lemma wdeg_add (α₁ β₁ α₂ β₂ : Fin r → ℕ) :
    wdeg r (α₁ + α₂) (β₁ + β₂) = wdeg r α₁ β₁ + wdeg r α₂ β₂ := by
  simp only [wdeg, Pi.add_apply, ← Finset.sum_add_distrib]
  congr 1; ext i; omega

private lemma wdeg_update_sub_one {α β : Fin r → ℕ} {i : Fin r} (hi : 0 < α i) :
    wdeg r (Function.update α i (α i - 1)) β + 1 = wdeg r α β := by
  have h1 : ∀ j : Fin r,
      (Function.update α i (α i - 1) j + β j) + (if j = i then 1 else 0) = α j + β j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  calc wdeg r (Function.update α i (α i - 1)) β + 1
      = (∑ j : Fin r, (Function.update α i (α i - 1) j + β j)) +
          ∑ j : Fin r, (if j = i then 1 else 0) := by
        rw [wdeg, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    _ = ∑ j : Fin r, ((Function.update α i (α i - 1) j + β j) + if j = i then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
    _ = wdeg r α β := Finset.sum_congr rfl fun j _ => h1 j

private lemma wx_mul_wmon (i : Fin r) (α β : Fin r → ℕ) :
    wx L r i * wmon L r α β = wmon L r (α + Pi.single i 1) β := by
  rw [wmon, wmon, ← mul_assoc, ← xProd_single, xProd_mul, add_comm (Pi.single i 1)]

private lemma wd_mul_wmon (i : Fin r) (α β : Fin r → ℕ) :
    wd L r i * wmon L r α β =
      wmon L r α (β + Pi.single i 1) +
        if 0 < α i then
          ((α i : ℕ) : L) • wmon L r (Function.update α i (α i - 1)) β
        else 0 := by
  rw [wmon, ← mul_assoc, wd_mul_xProd, add_mul]
  congr 1
  · rw [mul_assoc, ← dProd_single, dProd_mul, add_comm (Pi.single i 1), wmon]
  · split_ifs
    · rw [wmon, mul_assoc, ← map_natCast (algebraMap L (WeylAlgebra L r)), ← Algebra.smul_def]
    · simp

private lemma wx_mul_mem_wFilt (i : Fin r) {k : ℕ} {a : WeylAlgebra L r}
    (ha : a ∈ wFilt L r k) : wx L r i * a ∈ wFilt L r (k + 1) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, β, hdeg, rfl⟩
    rw [wx_mul_wmon]
    apply wmon_mem_wFilt
    have h1 : wdeg r (α + Pi.single i 1) β = wdeg r α β + 1 := by
      have := wdeg_add r α β (Pi.single i 1) 0
      simpa [wdeg, Finset.sum_ite_eq'] using this
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private lemma wd_mul_mem_wFilt (i : Fin r) {k : ℕ} {a : WeylAlgebra L r}
    (ha : a ∈ wFilt L r k) : wd L r i * a ∈ wFilt L r (k + 1) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, β, hdeg, rfl⟩
    rw [wd_mul_wmon]
    apply add_mem
    · apply wmon_mem_wFilt
      have h1 : wdeg r α (β + Pi.single i 1) = wdeg r α β + 1 := by
        have := wdeg_add r α β 0 (Pi.single i 1)
        simpa [wdeg, Finset.sum_ite_eq'] using this
      omega
    · split_ifs with hα
      · apply Submodule.smul_mem
        apply wmon_mem_wFilt
        have := wdeg_update_sub_one r (β := β) hα
        omega
      · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- Key leading-term commutation lemma: d^β * x^α - x^α * d^β lies in strictly lower degree. -/
private lemma dProd_mul_xProd_sub_mem (β α : Fin r → ℕ) :
    dProd L r β * xProd L r α - wmon L r α β ∈
      wFilt L r (wdeg r α β - 1) ∧
    (wdeg r α β = 0 → dProd L r β * xProd L r α - wmon L r α β = 0) := by
  have haux : ∀ (n : ℕ) (β : Fin r → ℕ), (∑ i, β i) = n →
      dProd L r β * xProd L r α - wmon L r α β ∈ wFilt L r (wdeg r α β - 1) ∧
      (wdeg r α β = 0 → dProd L r β * xProd L r α - wmon L r α β = 0) := by
    intro n
    induction n with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := by
        ext i
        have := Finset.single_le_sum (f := β) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]
        omega
      subst hβ0
      simp [wmon, dProd, dProdAux_zero]
    | succ n ih =>
      intro β hβ
      have hex : ∃ i : Fin r, 0 < β i := by
        by_contra h
        push Not at h
        have h0 : ∑ i : Fin r, β i = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
        omega
      rcases hex with ⟨i, hi⟩
      let β' : Fin r → ℕ := Function.update β i (β i - 1)
      have hβ_eq : β = Pi.single i 1 + β' := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [β']; omega
        · simp [β', Pi.single_eq_of_ne hj, Function.update_of_ne hj]
      have hsum' : ∑ j, β' j = n := by
        have hsum_add : ∑ j, β j = (∑ j, (Pi.single i 1 : Fin r → ℕ) j) + ∑ j, β' j := by
          conv_lhs => rw [hβ_eq]
          simp only [Pi.add_apply, Finset.sum_add_distrib]
        have h1 : ∑ j : Fin r, (Pi.single i 1 : Fin r → ℕ) j = 1 := by simp
        omega
      have hdeg_pos : 0 < wdeg r α β := by
        have := Finset.single_le_sum (f := fun j => α j + β j)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [wdeg]
        omega
      have hdeg_rel : wdeg r α β = wdeg r α β' + 1 := by
        conv_lhs => rw [hβ_eq]
        have := wdeg_add r 0 (Pi.single i 1) α β'
        have h1 : wdeg r 0 (Pi.single i 1) = 1 := by simp [wdeg]
        rw [zero_add] at this
        omega
      have hstep : dProd L r β * xProd L r α = wd L r i * (dProd L r β' * xProd L r α) := by
        conv_lhs => rw [hβ_eq]
        rw [← dProd_mul, dProd_single, mul_assoc]
      rcases ih β' hsum' with ⟨hmem', hzero'⟩
      have hrem1 : wd L r i * (dProd L r β' * xProd L r α - wmon L r α β') ∈
          wFilt L r (wdeg r α β - 1) := by
        by_cases hz : wdeg r α β' = 0
        · rw [hzero' hz, mul_zero]; exact zero_mem _
        · have hlt := wd_mul_mem_wFilt L r i hmem'
          exact wFilt_mono L r (by omega) hlt
      have hstep2 : wd L r i * wmon L r α β' - wmon L r α β ∈ wFilt L r (wdeg r α β - 1) := by
        rw [wd_mul_wmon]
        have hβ2 : β' + Pi.single i 1 = β := by rw [add_comm, ← hβ_eq]
        rw [hβ2, add_sub_cancel_left]
        split_ifs with hαi
        · apply Submodule.smul_mem
          apply wmon_mem_wFilt
          have hsub := wdeg_update_sub_one r (β := β') hαi
          omega
        · exact zero_mem _
      have hid : dProd L r β * xProd L r α - wmon L r α β =
          wd L r i * (dProd L r β' * xProd L r α - wmon L r α β') +
            (wd L r i * wmon L r α β' - wmon L r α β) := by
        rw [hstep, mul_sub]; abel
      refine ⟨?_, fun h0 => absurd h0 (Nat.ne_of_gt hdeg_pos)⟩
      rw [hid]
      exact add_mem hrem1 hstep2
  exact haux (∑ i, β i) β rfl

private lemma wmon_mul_sub_mem (α₁ β₁ α₂ β₂ : Fin r → ℕ) :
    wmon L r α₁ β₁ * wmon L r α₂ β₂ - wmon L r (α₁ + α₂) (β₁ + β₂) ∈
      wFilt L r (wdeg r α₁ β₁ + wdeg r α₂ β₂ - 1) ∧
    (wdeg r α₁ β₁ + wdeg r α₂ β₂ = 0 →
      wmon L r α₁ β₁ * wmon L r α₂ β₂ - wmon L r (α₁ + α₂) (β₁ + β₂) = 0) := by
  have h1 : ∀ (a : WeylAlgebra L r) (k : ℕ), a ∈ wFilt L r k →
      xProd L r α₁ * a ∈ wFilt L r (k + ∑ i, α₁ i) := by
    have haux : ∀ (m : ℕ) (α : Fin r → ℕ), (∑ i, α i) = m →
        ∀ (a : WeylAlgebra L r) (k : ℕ), a ∈ wFilt L r k → xProd L r α * a ∈ wFilt L r (k + m) := by
      intro m
      induction m with
      | zero =>
        intro α hα a k ha
        have hα0 : α = 0 := by
          ext i
          have := Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [Pi.zero_apply]
          omega
        subst hα0; simpa [xProd, xProdAux_zero] using ha
      | succ m ih =>
        intro α hα a k ha
        have hex : ∃ i : Fin r, 0 < α i := by
          by_contra h; push Not at h
          have h0 : ∑ i : Fin r, α i = 0 :=
            Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
          omega
        rcases hex with ⟨i, hi⟩
        let α' := Function.update α i (α i - 1)
        have hα_eq : α = Pi.single i 1 + α' := by
          ext j; by_cases hj : j = i
          · subst hj; simp [α']; omega
          · simp [α', Pi.single_eq_of_ne hj, Function.update_of_ne hj]
        have hsum' : ∑ j, α' j = m := by
          have hs : ∑ j, α j = (∑ j, (Pi.single i 1 : Fin r → ℕ) j) + ∑ j, α' j := by
            conv_lhs => rw [hα_eq]; simp only [Pi.add_apply, Finset.sum_add_distrib]
          simp at hs; omega
        rw [hα_eq, ← xProd_mul, xProd_single, mul_assoc]
        exact wFilt_mono L r (by omega) (wx_mul_mem_wFilt L r i (ih α' hsum' a k ha))
    exact haux (∑ i, α₁ i) α₁ rfl
  have h2 : ∀ (a : WeylAlgebra L r) (k : ℕ), a ∈ wFilt L r k →
      a * dProd L r β₂ ∈ wFilt L r (k + ∑ i, β₂ i) := by
    intro a k ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨α, β, hdeg, rfl⟩
      rw [wmon, mul_assoc, dProd_mul]
      apply wmon_mem_wFilt
      have := wdeg_add r α β 0 β₂
      rw [add_zero] at this
      have h0 : wdeg r 0 β₂ = ∑ i, β₂ i := by simp [wdeg]
      omega
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  rcases dProd_mul_xProd_sub_mem L r β₁ α₂ with ⟨hmem, hzero⟩
  have hid : wmon L r α₁ β₁ * wmon L r α₂ β₂ - wmon L r (α₁ + α₂) (β₁ + β₂) =
      xProd L r α₁ * (dProd L r β₁ * xProd L r α₂ - wmon L r α₂ β₁) * dProd L r β₂ := by
    simp only [wmon, mul_sub, sub_mul, mul_assoc, dProd_mul]
    rw [← mul_assoc (xProd L r α₁) (xProd L r α₂), xProd_mul]
  refine ⟨?_, ?_⟩
  · by_cases hz : wdeg r α₂ β₁ = 0
    · rw [hid, hzero hz, mul_zero, zero_mul]; exact zero_mem _
    · rw [hid]
      have ha1 := h1 _ _ hmem
      have ha2 := h2 _ _ ha1
      have hdeg_eq : wdeg r α₂ β₁ + (∑ i, α₁ i) + (∑ i, β₂ i) = wdeg r α₁ β₁ + wdeg r α₂ β₂ := by
        simp only [wdeg, Finset.sum_add_distrib]
        omega
      exact wFilt_mono L r (by omega) ha2
  · intro h0
    have hz : wdeg r α₂ β₁ = 0 := by
      simp only [wdeg, Finset.sum_add_distrib] at h0 ⊢
      omega
    rw [hid, hzero hz, mul_zero, zero_mul]

private lemma wFilt_mul_mem {k₁ k₂ : ℕ} {a b : WeylAlgebra L r}
    (ha : a ∈ wFilt L r k₁) (hb : b ∈ wFilt L r k₂) : a * b ∈ wFilt L r (k₁ + k₂) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α₁, β₁, hdeg₁, rfl⟩
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨α₂, β₂, hdeg₂, rfl⟩
      have hsub := (wmon_mul_sub_mem L r α₁ β₁ α₂ β₂).1
      have hlead : wmon L r (α₁ + α₂) (β₁ + β₂) ∈ wFilt L r (k₁ + k₂) := by
        apply wmon_mem_wFilt
        rw [wdeg_add]
        omega
      have hrem : wmon L r α₁ β₁ * wmon L r α₂ β₂ - wmon L r (α₁ + α₂) (β₁ + β₂) ∈
          wFilt L r (k₁ + k₂) :=
        wFilt_mono L r (by omega) hsub
      have : wmon L r α₁ β₁ * wmon L r α₂ β₂ =
          (wmon L r α₁ β₁ * wmon L r α₂ β₂ - wmon L r (α₁ + α₂) (β₁ + β₂)) +
            wmon L r (α₁ + α₂) (β₁ + β₂) := by abel
      rw [this]
      exact add_mem hrem hlead
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact add_mem hy₁ hy₂
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact add_mem hx₁ hx₂
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma exists_mem_wFilt (a : WeylAlgebra L r) : ∃ k : ℕ, a ∈ wFilt L r k := by
  let S : Subalgebra L (WeylAlgebra L r) :=
    { carrier := { x | ∃ k, x ∈ wFilt L r k }
      mul_mem' := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₁ + k₂, wFilt_mul_mem L r h₁ h₂⟩
      one_mem' := ⟨0, one_mem_wFilt L r 0⟩
      add_mem' := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ =>
        ⟨max k₁ k₂, add_mem (wFilt_mono L r (le_max_left _ _) h₁)
          (wFilt_mono L r (le_max_right _ _) h₂)⟩
      zero_mem' := ⟨0, zero_mem _⟩
      algebraMap_mem' := fun c => ⟨0, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (one_mem_wFilt L r 0)⟩ }
  have hmem : ∀ z : Operators L r, RingCon.mkₐ L (ringConGen (WeylRel L r)) z ∈ S := by
    intro z
    induction z using FreeAlgebra.induction with
    | grade0 c =>
      rw [AlgHom.commutes]
      exact S.algebraMap_mem c
    | grade1 g =>
      cases g with
      | inl i =>
        refine ⟨1, ?_⟩
        change wx L r i ∈ wFilt L r 1
        have h : wx L r i = wmon L r (Pi.single i 1) 0 := by
          simp [wmon, xProd_single, dProd, dProdAux_zero]
        rw [h]
        exact wmon_mem_wFilt L r (by simp [wdeg])
      | inr i =>
        refine ⟨1, ?_⟩
        change wd L r i ∈ wFilt L r 1
        have h : wd L r i = wmon L r 0 (Pi.single i 1) := by
          simp [wmon, dProd_single, xProd, xProdAux_zero]
        rw [h]
        exact wmon_mem_wFilt L r (by simp [wdeg])
    | add x y hx hy =>
      rw [map_add]
      exact S.add_mem hx hy
    | mul x y hx hy =>
      rw [map_mul]
      exact S.mul_mem hx hy
  rcases Quotient.exists_rep a with ⟨z, rfl⟩
  exact hmem z

private lemma span_wmon_eq_top :
    Submodule.span L (Set.range (fun p : (Fin r → ℕ) × (Fin r → ℕ) => wmon L r p.1 p.2)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rcases exists_mem_wFilt L r a with ⟨k, hk⟩
  have hle : wFilt L r k ≤
      Submodule.span L (Set.range (fun p : (Fin r → ℕ) × (Fin r → ℕ) => wmon L r p.1 p.2)) := by
    apply Submodule.span_mono
    rintro x ⟨α, β, _, rfl⟩
    exact ⟨(α, β), rfl⟩
  exact hle hk

/-! ### Differential operator representation and linear independence -/

private lemma pderiv_comm (i j : Fin r) (f : MvPolynomial (Fin r) L) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial s a =>
    simp only [MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · have hsub : s - Finsupp.single j 1 - Finsupp.single i 1 =
          s - Finsupp.single i 1 - Finsupp.single j 1 := by
        ext k
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      have hval1 : (s - Finsupp.single j 1 : Fin r →₀ ℕ) i = s i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Nat.sub_zero]
      have hval2 : (s - Finsupp.single i 1 : Fin r →₀ ℕ) j = s j := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij), Nat.sub_zero]
      rw [hsub, hval1, hval2, mul_assoc, mul_comm (s j : L), ← mul_assoc]

/-- Canonical representation of WeylAlgebra L r as differential operators on MvPolynomial (Fin r) L. -/
noncomputable def diffRep : WeylAlgebra L r →ₐ[L] Module.End L (MvPolynomial (Fin r) L) :=
  RingCon.liftₐ (ringConGen (WeylRel L r))
    (FreeAlgebra.lift L (Sum.elim
      (fun i => LinearMap.mulLeft L (MvPolynomial.X i))
      (fun i => (MvPolynomial.pderiv i).toLinearMap))) <| by
    grw [RingCon.ringConGen_le]
    intro a b h
    cases h with
    | positions i j =>
      ext f
      simp [LinearMap.mulLeft_apply, mul_left_comm]
    | derivatives i j =>
      ext f
      simp [pderiv_comm]
    | mixed i j =>
      ext f
      by_cases hij : i = j
      · subst hij
        simp [Module.End.mul_apply, LinearMap.mulLeft_apply, add_comm]
      · have hne : j ≠ i := fun h => hij h.symm
        simp [hij, Module.End.mul_apply, LinearMap.mulLeft_apply, hne]

private lemma diffRep_wx (i : Fin r) (f : MvPolynomial (Fin r) L) :
    diffRep L r (wx L r i) f = MvPolynomial.X i * f := by
  have h : diffRep L r (RingCon.mkₐ L (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i))) =
      LinearMap.mulLeft L (MvPolynomial.X i) := by
    simp [diffRep]
  exact congrArg (fun φ : Module.End L (MvPolynomial (Fin r) L) => φ f) h

private lemma diffRep_wd (i : Fin r) (f : MvPolynomial (Fin r) L) :
    diffRep L r (wd L r i) f = MvPolynomial.pderiv i f := by
  have h : diffRep L r (RingCon.mkₐ L (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i))) =
      (MvPolynomial.pderiv i).toLinearMap := by
    simp [diffRep]
  exact congrArg (fun φ : Module.End L (MvPolynomial (Fin r) L) => φ f) h

private lemma diffRep_wx_pow (i : Fin r) (n : ℕ) (f : MvPolynomial (Fin r) L) :
    diffRep L r (wx L r i ^ n) f = MvPolynomial.X i ^ n * f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, map_mul, Module.End.mul_apply, diffRep_wx, ih]
    ring

private lemma diffRep_wd_pow_monomial (i : Fin r) (m : ℕ) (γ : Fin r →₀ ℕ) (a : L) :
    diffRep L r (wd L r i ^ m) (MvPolynomial.monomial γ a) =
      if m ≤ γ i then
        MvPolynomial.monomial (γ - Finsupp.single i m) (a * ((γ i).descFactorial m : L))
      else 0 := by
  induction m generalizing γ a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, diffRep_wd, ih]
    by_cases hm : m ≤ γ i
    · rw [if_pos hm, MvPolynomial.pderiv_monomial]
      have hval : (γ - Finsupp.single i m) i = γ i - m := by simp
      rw [hval]
      by_cases hms : m + 1 ≤ γ i
      · rw [if_pos hms]
        have hsub : γ - Finsupp.single i m - Finsupp.single i 1 = γ - Finsupp.single i (m + 1) := by
          ext j; simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs <;> omega
        rw [hsub, mul_assoc, ← Nat.cast_mul, mul_comm ((γ i).descFactorial m),
          ← Nat.descFactorial_succ]
      · rw [if_neg hms]
        have h0 : γ i - m = 0 := by omega
        simp [h0]
    · have hms : ¬ (m + 1 ≤ γ i) := by omega
      simp [hm, hms]

private lemma diffRep_xProdAux (α : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r) (f : MvPolynomial (Fin r) L),
      diffRep L r (xProdAux L r α k hk) f =
        (∏ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k), MvPolynomial.X j ^ α j) * f
  | 0, _, f => by simp [xProdAux]
  | k + 1, hk, f => by
    rw [xProdAux, map_mul, Module.End.mul_apply, diffRep_wx_pow,
      diffRep_xProdAux α k (Nat.le_of_succ_le hk) f, ← mul_assoc]
    congr 1
    have hfilt : Finset.univ.filter (fun j : Fin r => j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin r => j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r => j.1 < k) := by
      intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact Nat.lt_irrefl k h
    rw [hfilt, Finset.prod_insert hnot]

private lemma diffRep_xProd (α : Fin r → ℕ) (f : MvPolynomial (Fin r) L) :
    diffRep L r (xProd L r α) f =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 * f := by
  have h1 := diffRep_xProdAux L r α r le_rfl f
  have hfilt : Finset.univ.filter (fun j : Fin r => j.1 < r) = Finset.univ := by
    ext j; simp
  rw [hfilt] at h1
  rw [xProd, h1]
  congr 1
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

private lemma diffRep_dProdAux_monomial (β : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r) (γ : Fin r →₀ ℕ) (a : L),
      (∀ j : Fin r, j.1 < k → β j ≤ γ j) →
      diffRep L r (dProdAux L r β k hk) (MvPolynomial.monomial γ a) =
        MvPolynomial.monomial
          (γ - ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k), Finsupp.single j (β j))
          (a * ∏ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k),
            ((γ j).descFactorial (β j) : L))
  | 0, _, γ, a, _ => by simp [dProdAux]
  | k + 1, hk, γ, a, hle => by
    rw [dProdAux, map_mul, Module.End.mul_apply]
    have hle' : ∀ j : Fin r, j.1 < k → β j ≤ γ j := fun j hj => hle j (Nat.lt_succ_of_lt hj)
    rw [diffRep_dProdAux_monomial β k (Nat.le_of_succ_le hk) γ a hle']
    rw [diffRep_wd_pow_monomial]
    have hval : (γ - ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k),
        Finsupp.single j (β j)) ⟨k, hk⟩ = γ ⟨k, hk⟩ := by
      rw [Finsupp.tsub_apply, Finsupp.finsetSum_apply]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k),
          (Finsupp.single j (β j)) ⟨k, hk⟩ = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne : (⟨k, hk⟩ : Fin r) ≠ j := fun h => Nat.ne_of_lt hj (congrArg Fin.val h.symm)
        exact Finsupp.single_eq_of_ne hne
      rw [h0, Nat.sub_zero]
    rw [hval, if_pos (hle ⟨k, hk⟩ (Nat.lt_succ_self k))]
    have hfilt : Finset.univ.filter (fun j : Fin r => j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin r => j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r => j.1 < k) := by
      intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact Nat.lt_irrefl k h
    rw [hfilt, Finset.sum_insert hnot, Finset.prod_insert hnot]
    have hexp : γ - ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k), Finsupp.single j (β j) -
        Finsupp.single ⟨k, hk⟩ (β ⟨k, hk⟩) =
        γ - (Finsupp.single ⟨k, hk⟩ (β ⟨k, hk⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k), Finsupp.single j (β j)) := by
      ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    have hscal : a * (∏ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k),
          ((γ j).descFactorial (β j) : L)) *
        ((γ ⟨k, hk⟩).descFactorial (β ⟨k, hk⟩) : L) =
        a * (((γ ⟨k, hk⟩).descFactorial (β ⟨k, hk⟩) : L) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < k),
            ((γ j).descFactorial (β j) : L)) := by ring
    rw [hexp, hscal]

private lemma diffRep_dProdAux_eq_zero_of_lt (β : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r) (γ : Fin r →₀ ℕ) (a : L),
      (∃ j : Fin r, j.1 < k ∧ γ j < β j) →
      diffRep L r (dProdAux L r β k hk) (MvPolynomial.monomial γ a) = 0
  | 0, _, _, _, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, γ, a, ⟨j, hj, hlt⟩ => by
    rw [dProdAux, map_mul, Module.End.mul_apply]
    by_cases hjk : j.1 < k
    · rw [diffRep_dProdAux_eq_zero_of_lt β k (Nat.le_of_succ_le hk) γ a ⟨j, hjk, hlt⟩, map_zero]
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      subst hjeq
      by_cases hprev : ∃ i : Fin r, i.1 < k ∧ γ i < β i
      · rw [diffRep_dProdAux_eq_zero_of_lt β k (Nat.le_of_succ_le hk) γ a hprev, map_zero]
      · push Not at hprev
        rw [diffRep_dProdAux_monomial L r β k (Nat.le_of_succ_le hk) γ a hprev,
          diffRep_wd_pow_monomial]
        have hval : (γ - ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k),
            Finsupp.single i (β i)) ⟨k, hk⟩ = γ ⟨k, hk⟩ := by
          rw [Finsupp.tsub_apply, Finsupp.finsetSum_apply]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k),
              (Finsupp.single i (β i)) ⟨k, hk⟩ = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hne : (⟨k, hk⟩ : Fin r) ≠ i := fun h => Nat.ne_of_lt hi (congrArg Fin.val h.symm)
            exact Finsupp.single_eq_of_ne hne
          rw [h0, Nat.sub_zero]
        rw [hval, if_neg (Nat.not_le_of_gt hlt)]

private lemma diffRep_wmon_self (α β : Fin r → ℕ) :
    diffRep L r (wmon L r α β) (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) 1) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α)
        (∏ j : Fin r, ((β j).factorial : L)) := by
  rw [wmon, map_mul, Module.End.mul_apply, dProd]
  have h1 := diffRep_dProdAux_monomial L r β r le_rfl (Finsupp.equivFunOnFinite.symm β) 1
    (fun j _ => le_rfl)
  have hfilt : Finset.univ.filter (fun j : Fin r => j.1 < r) = Finset.univ := by
    ext j; simp
  rw [hfilt] at h1
  have hsub0 : Finsupp.equivFunOnFinite.symm β - ∑ j : Fin r, Finsupp.single j (β j) = 0 := by
    ext j
    simp [Finsupp.tsub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hsub0] at h1
  simp only [one_mul] at h1
  rw [h1, diffRep_xProd, MvPolynomial.monomial_mul, add_zero, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change ((β j).descFactorial (β j) : L) = ((β j).factorial : L)
  rw [Nat.descFactorial_self]

private lemma diffRep_wmon_eq_zero_of_lt (α β γ : Fin r → ℕ)
    (h : ∃ j : Fin r, γ j < β j) :
    diffRep L r (wmon L r α β) (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1) = 0 := by
  rw [wmon, map_mul, Module.End.mul_apply, dProd]
  rcases h with ⟨j, hj⟩
  rw [diffRep_dProdAux_eq_zero_of_lt L r β r le_rfl (Finsupp.equivFunOnFinite.symm γ) 1
    ⟨j, j.2, hj⟩, map_zero]

private lemma linearIndependent_wmon [CharZero L] :
    LinearIndependent L (fun p : (Fin r → ℕ) × (Fin r → ℕ) => wmon L r p.1 p.2) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  rcases Finset.exists_min_image l.support (fun p => ∑ i : Fin r, p.2 i) hsupp with
    ⟨p₀, hp₀, hmin⟩
  have heval : diffRep L r (Finsupp.linearCombination L
      (fun p : (Fin r → ℕ) × (Fin r → ℕ) => wmon L r p.1 p.2) l)
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p₀.2) 1) = 0 := by
    rw [hl, map_zero, LinearMap.zero_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply] at heval
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm p₀.1)) heval
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  have hterm : ∀ p ∈ l.support,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm p₀.1)
        (diffRep L r (l p • wmon L r p.1 p.2)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p₀.2) 1)) =
      if p = p₀ then l p₀ * ∏ j : Fin r, ((p₀.2 j).factorial : L) else 0 := by
    intro p hp
    rw [map_smul, LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases h2 : p.2 = p₀.2
    · rw [← h2, diffRep_wmon_self, MvPolynomial.coeff_monomial]
      by_cases h1 : p.1 = p₀.1
      · have hpeq : p = p₀ := Prod.ext h1 h2
        rw [if_pos hpeq, if_pos (congrArg _ h1), h2, hpeq]
      · have hpne : p ≠ p₀ := fun h => h1 (congrArg Prod.fst h)
        have hne' : Finsupp.equivFunOnFinite.symm p.1 ≠ Finsupp.equivFunOnFinite.symm p₀.1 :=
          fun h => h1 (Finsupp.equivFunOnFinite.symm.injective h)
        rw [if_neg hpne, if_neg hne', mul_zero]
    · have hpne : p ≠ p₀ := fun h => h2 (congrArg Prod.snd h)
      rw [if_neg hpne]
      have hgt : ∃ j : Fin r, p₀.2 j < p.2 j := by
        by_contra hle
        push Not at hle
        have hle_all : ∀ j : Fin r, p.2 j ≤ p₀.2 j := hle
        have hsum_le : ∑ j : Fin r, p.2 j ≤ ∑ j : Fin r, p₀.2 j :=
          Finset.sum_le_sum fun j _ => hle_all j
        have hsum_eq : ∑ j : Fin r, p.2 j = ∑ j : Fin r, p₀.2 j :=
          le_antisymm hsum_le (hmin p hp)
        have heq_all : ∀ j ∈ (Finset.univ : Finset (Fin r)), p.2 j = p₀.2 j :=
          (Finset.sum_eq_sum_iff_of_le (fun j _ => hle_all j)).mp hsum_eq
        exact h2 (funext fun j => heq_all j (Finset.mem_univ j))
      rw [diffRep_wmon_eq_zero_of_lt L r p.1 p.2 p₀.2 hgt, MvPolynomial.coeff_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hp₀] at hcoeff
  have hfac : (∏ j : Fin r, ((p₀.2 j).factorial : L)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl0 : l p₀ = 0 := (mul_eq_zero.mp hcoeff).resolve_right hfac
  exact Finsupp.mem_support_iff.mp hp₀ hl0

/-- Basis of normal-ordered monomials for WeylAlgebra L r. -/
noncomputable def wBasis [CharZero L] :
    Module.Basis ((Fin r → ℕ) × (Fin r → ℕ)) L (WeylAlgebra L r) :=
  Module.Basis.mk (linearIndependent_wmon L r) (le_of_eq (span_wmon_eq_top L r).symm)

private lemma wBasis_apply [CharZero L] (p : (Fin r → ℕ) × (Fin r → ℕ)) :
    wBasis L r p = wmon L r p.1 p.2 := by
  simp [wBasis]

private lemma wBasis_repr_mem_wFilt [CharZero L] {a : WeylAlgebra L r} {k : ℕ}
    (ha : a ∈ wFilt L r k) {p : (Fin r → ℕ) × (Fin r → ℕ)}
    (hp : k < wdeg r p.1 p.2) : (wBasis L r).repr a p = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, β, hdeg, rfl⟩
    rw [← wBasis_apply L r (α, β), Module.Basis.repr_self, Finsupp.single_apply]
    have hne : (α, β) ≠ p := fun h => by subst h; dsimp at hp; omega
    exact if_neg hne
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

/-! ### Domain property via additive degree-lex order -/

/-- Lexicographic comparison on Fin r → ℕ. -/
private def fnLt (f g : Fin r → ℕ) : Prop :=
  ∃ i : Fin r, (∀ j : Fin r, j < i → f j = g j) ∧ f i < g i

/-- Degree-lex strict order on (Fin r → ℕ) × (Fin r → ℕ). -/
private def wLt (p q : (Fin r → ℕ) × (Fin r → ℕ)) : Prop :=
  wdeg r p.1 p.2 < wdeg r q.1 q.2 ∨
    (wdeg r p.1 p.2 = wdeg r q.1 q.2 ∧
      (fnLt r p.1 q.1 ∨ (p.1 = q.1 ∧ fnLt r p.2 q.2)))

private lemma fnLt_irrefl (f : Fin r → ℕ) : ¬ fnLt r f f := by
  rintro ⟨i, _, hi⟩; exact Nat.lt_irrefl _ hi

private lemma fnLt_trans {f g h : Fin r → ℕ} (h1 : fnLt r f g) (h2 : fnLt r g h) :
    fnLt r f h := by
  rcases h1 with ⟨i₁, hi₁, hlt₁⟩
  rcases h2 with ⟨i₂, hi₂, hlt₂⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · refine ⟨i₁, fun j hj => (hi₁ j hj).trans (hi₂ j (lt_trans hj hlt)), ?_⟩
    rw [← hi₂ i₁ hlt]; exact hlt₁
  · exact ⟨i₁, fun j hj => (hi₁ j hj).trans (hi₂ j hj), lt_trans hlt₁ hlt₂⟩
  · refine ⟨i₂, fun j hj => (hi₁ j (lt_trans hj hgt)).trans (hi₂ j hj), ?_⟩
    rw [hi₁ i₂ hgt]; exact hlt₂

private lemma fnLt_trichotomy (f g : Fin r → ℕ) :
    fnLt r f g ∨ f = g ∨ fnLt r g f := by
  by_cases h : f = g
  · exact Or.inr (Or.inl h)
  · have hex : ∃ i : Fin r, f i ≠ g i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    let s : Finset (Fin r) := Finset.univ.filter (fun i => f i ≠ g i)
    have hs : s.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := s.min' hs
    have hi₀_mem : i₀ ∈ s := Finset.min'_mem s hs
    have hi₀_ne : f i₀ ≠ g i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hbefore : ∀ j : Fin r, j < i₀ → f j = g j := by
      intro j hj
      by_contra hne
      have hjm : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact not_le_of_gt hj (Finset.min'_le s j hjm)
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl ⟨i₀, hbefore, hlt⟩
    · exact Or.inr (Or.inr ⟨i₀, fun j hj => (hbefore j hj).symm, hgt⟩)

private lemma fnLt_add_left (h : Fin r → ℕ) {f g : Fin r → ℕ} (hfg : fnLt r f g) :
    fnLt r (h + f) (h + g) := by
  rcases hfg with ⟨i, hi, hlt⟩
  exact ⟨i, fun j hj => by simp [hi j hj], by simp; omega⟩

private lemma fnLt_add_right (h : Fin r → ℕ) {f g : Fin r → ℕ} (hfg : fnLt r f g) :
    fnLt r (f + h) (g + h) := by
  rcases hfg with ⟨i, hi, hlt⟩
  exact ⟨i, fun j hj => by simp [hi j hj], by simp; omega⟩

private lemma wLt_irrefl (p : (Fin r → ℕ) × (Fin r → ℕ)) : ¬ wLt r p p := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩)
  · exact Nat.lt_irrefl _ h
  · exact fnLt_irrefl r _ h
  · exact fnLt_irrefl r _ h

private lemma wLt_trans {p q t : (Fin r → ℕ) × (Fin r → ℕ)}
    (h1 : wLt r p q) (h2 : wLt r q t) : wLt r p t := by
  rcases h1 with hd1 | ⟨hd1, h1'⟩
  · rcases h2 with hd2 | ⟨hd2, _⟩
    · exact Or.inl (lt_trans hd1 hd2)
    · exact Or.inl (hd2 ▸ hd1)
  · rcases h2 with hd2 | ⟨hd2, h2'⟩
    · exact Or.inl (hd1.symm ▸ hd2)
    · refine Or.inr ⟨hd1.trans hd2, ?_⟩
      rcases h1' with hf1 | ⟨he1, hs1⟩
      · rcases h2' with hf2 | ⟨he2, _⟩
        · exact Or.inl (fnLt_trans r hf1 hf2)
        · exact Or.inl (he2 ▸ hf1)
      · rcases h2' with hf2 | ⟨he2, hs2⟩
        · exact Or.inl (he1.symm ▸ hf2)
        · exact Or.inr ⟨he1.trans he2, fnLt_trans r hs1 hs2⟩

private lemma wLt_trichotomy (p q : (Fin r → ℕ) × (Fin r → ℕ)) :
    wLt r p q ∨ p = q ∨ wLt r q p := by
  rcases lt_trichotomy (wdeg r p.1 p.2) (wdeg r q.1 q.2) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases fnLt_trichotomy r p.1 q.1 with hf1 | he1 | hf2
    · exact Or.inl (Or.inr ⟨heq, Or.inl hf1⟩)
    · rcases fnLt_trichotomy r p.2 q.2 with hs1 | he2 | hs2
      · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨he1, hs1⟩⟩)
      · exact Or.inr (Or.inl (Prod.ext he1 he2))
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨he1.symm, hs2⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, Or.inl hf2⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma wLt_add_left (t : (Fin r → ℕ) × (Fin r → ℕ))
    {p q : (Fin r → ℕ) × (Fin r → ℕ)} (hpq : wLt r p q) :
    wLt r (t.1 + p.1, t.2 + p.2) (t.1 + q.1, t.2 + q.2) := by
  rcases hpq with hd | ⟨hd, hf | ⟨he1, hs⟩⟩
  · left; rw [wdeg_add, wdeg_add]; omega
  · right; refine ⟨by rw [wdeg_add, wdeg_add, hd], Or.inl (fnLt_add_left r t.1 hf)⟩
  · right; refine ⟨by rw [wdeg_add, wdeg_add, hd], Or.inr ⟨by rw [he1], fnLt_add_left r t.2 hs⟩⟩

private lemma wLt_add_right (t : (Fin r → ℕ) × (Fin r → ℕ))
    {p q : (Fin r → ℕ) × (Fin r → ℕ)} (hpq : wLt r p q) :
    wLt r (p.1 + t.1, p.2 + t.2) (q.1 + t.1, q.2 + t.2) := by
  rcases hpq with hd | ⟨hd, hf | ⟨he1, hs⟩⟩
  · left; rw [wdeg_add, wdeg_add]; omega
  · right; refine ⟨by rw [wdeg_add, wdeg_add, hd], Or.inl (fnLt_add_right r t.1 hf)⟩
  · right; refine ⟨by rw [wdeg_add, wdeg_add, hd], Or.inr ⟨by rw [he1], fnLt_add_right r t.2 hs⟩⟩

private lemma exists_max_wLt (s : Finset ((Fin r → ℕ) × (Fin r → ℕ))) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ p ∈ s, p = m ∨ wLt r p m := by
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s' ha ih =>
    by_cases hs' : s'.Nonempty
    · rcases ih hs' with ⟨m, hm, hmax⟩
      rcases wLt_trichotomy r a m with hlt | heq | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Or.inr hlt
        · exact hmax p hp'
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Or.inl heq
        · exact hmax p hp'
      · refine ⟨a, Finset.mem_insert_self _ _, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Or.inl rfl
        · rcases hmax p hp' with rfl | hpm
          · exact Or.inr hgt
          · exact Or.inr (wLt_trans r hpm hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      exact ⟨a, Finset.mem_singleton_self a, fun p hp => Or.inl (Finset.mem_singleton.mp hp)⟩

private lemma nontrivial_weyl [CharZero L] : Nontrivial (WeylAlgebra L r) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congrArg (fun x => (wBasis L r).repr x (0, 0)) h
  rw [← wmon_zero L r, ← wBasis_apply L r (0, 0), Module.Basis.repr_self, Finsupp.single_eq_same,
    map_zero, Finsupp.zero_apply] at h1
  exact one_ne_zero h1

private lemma noZeroDivisors_weyl [CharZero L] : NoZeroDivisors (WeylAlgebra L r) := by
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  push Not at hne
  rcases hne with ⟨ha, hb⟩
  have hsa : ((wBasis L r).repr a).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => ha ((wBasis L r).repr.injective (by simp [h])))
  have hsb : ((wBasis L r).repr b).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hb ((wBasis L r).repr.injective (by simp [h])))
  rcases exists_max_wLt r _ hsa with ⟨p₁, hp₁, hmax₁⟩
  rcases exists_max_wLt r _ hsb with ⟨p₂, hp₂, hmax₂⟩
  let top : (Fin r → ℕ) × (Fin r → ℕ) := (p₁.1 + p₂.1, p₁.2 + p₂.2)
  have ha_exp : a = ∑ p ∈ ((wBasis L r).repr a).support,
      ((wBasis L r).repr a p) • wmon L r p.1 p.2 := by
    have := ((wBasis L r).linearCombination_repr a).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    simpa [wBasis_apply] using this
  have hb_exp : b = ∑ q ∈ ((wBasis L r).repr b).support,
      ((wBasis L r).repr b q) • wmon L r q.1 q.2 := by
    have := ((wBasis L r).linearCombination_repr b).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    simpa [wBasis_apply] using this
  have hcoeff : (wBasis L r).repr (a * b) top = 0 := by rw [hab, map_zero, Finsupp.zero_apply]
  rw [ha_exp, hb_exp, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply] at hcoeff
  have hinner : ∀ p ∈ ((wBasis L r).repr a).support,
      (wBasis L r).repr ((((wBasis L r).repr a p) • wmon L r p.1 p.2) *
        ∑ q ∈ ((wBasis L r).repr b).support, ((wBasis L r).repr b q) • wmon L r q.1 q.2) top =
      if p = p₁ then ((wBasis L r).repr a p₁) * ((wBasis L r).repr b p₂) else 0 := by
    intro p hp
    rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    have hq_term : ∀ q ∈ ((wBasis L r).repr b).support,
        (wBasis L r).repr ((((wBasis L r).repr a p) • wmon L r p.1 p.2) *
          (((wBasis L r).repr b q) • wmon L r q.1 q.2)) top =
        if p = p₁ ∧ q = p₂ then ((wBasis L r).repr a p₁) * ((wBasis L r).repr b p₂) else 0 := by
      intro q hq
      rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hrem_zero : (wBasis L r).repr
          (wmon L r p.1 p.2 * wmon L r q.1 q.2 - wmon L r (p.1 + q.1) (p.2 + q.2)) top = 0 := by
        rcases wmon_mul_sub_mem L r p.1 p.2 q.1 q.2 with ⟨hmem, hzero⟩
        by_cases hd0 : wdeg r p.1 p.2 + wdeg r q.1 q.2 = 0
        · rw [hzero hd0, map_zero, Finsupp.zero_apply]
        · apply wBasis_repr_mem_wFilt L r hmem
          have hd_le1 : wdeg r p.1 p.2 ≤ wdeg r p₁.1 p₁.2 := by
            rcases hmax₁ p hp with rfl | hlt
            · exact le_rfl
            · rcases hlt with hd | ⟨hd, _⟩
              · exact le_of_lt hd
              · exact le_of_eq hd
          have hd_le2 : wdeg r q.1 q.2 ≤ wdeg r p₂.1 p₂.2 := by
            rcases hmax₂ q hq with rfl | hlt
            · exact le_rfl
            · rcases hlt with hd | ⟨hd, _⟩
              · exact le_of_lt hd
              · exact le_of_eq hd
          have htop : wdeg r top.1 top.2 = wdeg r p₁.1 p₁.2 + wdeg r p₂.1 p₂.2 :=
            wdeg_add r p₁.1 p₁.2 p₂.1 p₂.2
          omega
      have hsplit : (wBasis L r).repr (wmon L r p.1 p.2 * wmon L r q.1 q.2) top =
          (wBasis L r).repr (wmon L r (p.1 + q.1) (p.2 + q.2)) top := by
        have := congrArg (fun x => x + (wBasis L r).repr (wmon L r (p.1 + q.1) (p.2 + q.2)) top)
          hrem_zero
        simpa [map_sub] using this
      rw [hsplit, ← wBasis_apply L r (p.1 + q.1, p.2 + q.2), Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hboth : p = p₁ ∧ q = p₂
      · rcases hboth with ⟨rfl, rfl⟩
        simp [top]
      · rw [if_neg hboth]
        have hlt_sum : wLt r (p.1 + q.1, p.2 + q.2) top := by
          rcases hmax₁ p hp with hp_eq | hlt1
          · rcases hmax₂ q hq with hq_eq | hlt2
            · exact absurd ⟨hp_eq, hq_eq⟩ hboth
            · rw [hp_eq]; exact wLt_add_left r p₁ hlt2
          · rcases hmax₂ q hq with hq_eq | hlt2
            · rw [hq_eq]; exact wLt_add_right r p₂ hlt1
            · exact wLt_trans r (wLt_add_right r q hlt1) (wLt_add_left r p₁ hlt2)
        have hne_top : (p.1 + q.1, p.2 + q.2) ≠ top := fun h =>
          wLt_irrefl r top (h ▸ hlt_sum)
        simp [hne_top]
    rw [Finset.sum_congr rfl hq_term]
    by_cases hp1 : p = p₁
    · rw [hp1]
      simp [Finset.sum_ite_eq', hp₂]
    · simp [hp1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos hp₁] at hcoeff
  have hc1 : (wBasis L r).repr a p₁ ≠ 0 := Finsupp.mem_support_iff.mp hp₁
  have hc2 : (wBasis L r).repr b p₂ ≠ 0 := Finsupp.mem_support_iff.mp hp₂
  exact mul_ne_zero hc1 hc2 hcoeff

/-! ### Polynomial growth and right Ore condition -/

private def degBox (N k : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).filter (fun f => ∑ i, f i ≤ k)

private lemma mem_degBox {N k : ℕ} {f : Fin N → ℕ} :
    f ∈ degBox N k ↔ ∑ i, f i ≤ k := by
  simp only [degBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi := Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma sum_range_add_choose (N : ℕ) :
    ∀ k : ℕ, ∑ t ∈ Finset.range (k + 1), (t + N).choose N = (k + 1 + N).choose (N + 1)
  | 0 => by
    simp [Nat.add_comm 1 N]
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_choose N k]
    have h1 : k + 1 + 1 + N = (k + 1 + N) + 1 := by omega
    rw [h1, Nat.choose_succ_succ]
    ring

private lemma card_degBox : ∀ N k : ℕ, (degBox N k).card = (k + N).choose N
  | 0, k => by
    have h : degBox 0 k = {Fin.elim0} := by
      ext f
      simp only [mem_degBox, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ => by simp⟩
    rw [h]; simp
  | N + 1, k => by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
        (fun j => (degBox N (k - j)).image (Fin.cons (α := fun _ => ℕ) j)) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf₁ hf₂
      simp only [Finset.mem_image] at hf₁ hf₂
      rcases hf₁ with ⟨g₁, _, rfl⟩
      rcases hf₂ with ⟨g₂, _, hEq⟩
      have h0 := congrFun hEq 0
      simp at h0
      exact hne h0.symm
    have hunion : degBox (N + 1) k =
        (Finset.range (k + 1)).biUnion
          (fun j => (degBox N (k - j)).image (Fin.cons (α := fun _ => ℕ) j)) := by
      ext f
      simp only [mem_degBox, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hf
        rw [Fin.sum_univ_succ] at hf
        refine ⟨f 0, by omega, fun i => f i.succ, ?_, ?_⟩
        · dsimp only; omega
        · ext i; cases i using Fin.cases <;> rfl
      · rintro ⟨j, hj, g, hg, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    have hbij : (degBox (N + 1) k).card =
        ∑ j ∈ Finset.range (k + 1), (degBox N (k - j)).card := by
      rw [hunion, Finset.card_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.card_image_of_injective
      intro g₁ g₂ h
      funext i
      simpa using congrFun h i.succ
    have hcard : ∀ j ∈ Finset.range (k + 1),
        (degBox N (k - j)).card = ((k - j) + N).choose N :=
      fun j _ => card_degBox N (k - j)
    rw [hbij, Finset.sum_congr rfl hcard]
    have hrev : ∑ j ∈ Finset.range (k + 1), (k - j + N).choose N =
        ∑ t ∈ Finset.range (k + 1), (t + N).choose N := by
      have := Finset.sum_range_reflect (fun t => (t + N).choose N) (k + 1)
      simpa [Nat.add_sub_add_right] using this
    rw [hrev, sum_range_add_choose]
    congr 1; omega

private lemma descFactorial_le_pow : ∀ (a N : ℕ), a.descFactorial N ≤ a ^ N
  | _, 0 => by simp
  | a, N + 1 => by
    rw [Nat.descFactorial_succ, pow_succ]
    calc (a - N) * a.descFactorial N
        ≤ a * a ^ N := Nat.mul_le_mul (Nat.sub_le _ _) (descFactorial_le_pow a N)
      _ = a ^ N * a := mul_comm _ _

private lemma descFactorial_mono_left {a b : ℕ} (h : a ≤ b) :
    ∀ N : ℕ, a.descFactorial N ≤ b.descFactorial N
  | 0 => by simp
  | N + 1 => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h N) (descFactorial_mono_left h N)

private lemma pow_le_descFactorial_add : ∀ (t N : ℕ), t ^ N ≤ (t + N).descFactorial N
  | _, 0 => by simp
  | t, N + 1 => by
    rw [Nat.descFactorial_succ, pow_succ]
    have h1 : t + (N + 1) - N = t + 1 := by omega
    rw [h1]
    have h2 : (t + N).descFactorial N ≤ (t + (N + 1)).descFactorial N :=
      descFactorial_mono_left (by omega) N
    calc t ^ N * t
        ≤ (t + N).descFactorial N * (t + 1) :=
          Nat.mul_le_mul (pow_le_descFactorial_add t N) (by omega)
      _ ≤ (t + (N + 1)).descFactorial N * (t + 1) :=
          Nat.mul_le_mul_right _ h2
      _ = (t + 1) * (t + (N + 1)).descFactorial N := mul_comm _ _

private lemma exists_choose_lt_two_mul (N m : ℕ) :
    ∃ k : ℕ, (k + m + N).choose N < 2 * (k + N).choose N := by
  let c : ℕ := m + N
  let k : ℕ := 2 * N * c + 1
  refine ⟨k, ?_⟩
  have hfac_pos : 0 < N.factorial := Nat.factorial_pos N
  suffices h : (k + m + N).descFactorial N < 2 * (k + N).descFactorial N by
    have h1 : (k + m + N).descFactorial N = N.factorial * (k + m + N).choose N :=
      Nat.descFactorial_eq_factorial_mul_choose _ _
    have h2 : (k + N).descFactorial N = N.factorial * (k + N).choose N :=
      Nat.descFactorial_eq_factorial_mul_choose _ _
    nlinarith
  have hupper : (k + m + N).descFactorial N ≤ (k + c) ^ N := by
    have : k + m + N = k + c := by omega
    rw [this]
    exact descFactorial_le_pow (k + c) N
  have hlower : k ^ N ≤ (k + N).descFactorial N := pow_le_descFactorial_add k N
  suffices hpow : (k + c) ^ N < 2 * k ^ N by omega
  have hpowR : ((k + c : ℝ) ^ N) < 2 * (k : ℝ) ^ N := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hdiv : ((k + c : ℝ) / (k : ℝ)) ^ N < 2 := by
      have h1 : (k + c : ℝ) / (k : ℝ) = 1 + (c : ℝ) / (k : ℝ) := by
        field_simp
      rw [h1]
      have hle_exp : (1 + (c : ℝ) / (k : ℝ)) ^ N ≤ Real.exp ((N : ℝ) * ((c : ℝ) / (k : ℝ))) := by
        calc (1 + (c : ℝ) / (k : ℝ)) ^ N
            ≤ (Real.exp ((c : ℝ) / (k : ℝ))) ^ N := by
              gcongr
              linarith [Real.add_one_le_exp ((c : ℝ) / (k : ℝ))]
          _ = Real.exp ((N : ℝ) * ((c : ℝ) / (k : ℝ))) := by
              rw [← Real.exp_nat_mul]
      have harg : (N : ℝ) * ((c : ℝ) / (k : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
        have : (k : ℝ) = 2 * (N : ℝ) * (c : ℝ) + 1 := by
          push_cast [k]; ring
        nlinarith
      have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          have h21 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h21]
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact lt_of_le_of_lt (le_trans hle_exp (Real.exp_le_exp.mpr harg)) hexp_half
    rw [div_pow, div_lt_iff₀ (pow_pos hk_pos N)] at hdiv
    exact hdiv
  exact_mod_cast hpowR

private def splitIdx (f : Fin (2 * r) → ℕ) : (Fin r → ℕ) × (Fin r → ℕ) :=
  (fun i => f ⟨i.1, by omega⟩, fun i => f ⟨r + i.1, by omega⟩)

private def joinIdx (p : (Fin r → ℕ) × (Fin r → ℕ)) : Fin (2 * r) → ℕ :=
  fun j => if h : j.1 < r then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - r, by omega⟩

private lemma splitIdx_joinIdx (p : (Fin r → ℕ) × (Fin r → ℕ)) :
    splitIdx r (joinIdx r p) = p := by
  apply Prod.ext
  · funext i
    simp [splitIdx, joinIdx]
  · funext i
    simp only [splitIdx, joinIdx]
    have hnot : ¬ (r + i.1 < r) := by omega
    rw [dif_neg hnot]
    exact congrArg p.2 (Fin.ext (by dsimp; omega))

private lemma joinIdx_splitIdx (f : Fin (2 * r) → ℕ) :
    joinIdx r (splitIdx r f) = f := by
  funext j
  simp only [joinIdx, splitIdx]
  split_ifs with h
  · rfl
  · exact congrArg f (Fin.ext (by dsimp; omega))

private lemma wdeg_splitIdx (f : Fin (2 * r) → ℕ) :
    wdeg r (splitIdx r f).1 (splitIdx r f).2 = ∑ j : Fin (2 * r), f j := by
  have hsum : ∑ j : Fin (2 * r), f j =
      (∑ i : Fin r, f ⟨i.1, by omega⟩) + ∑ i : Fin r, f ⟨r + i.1, by omega⟩ := by
    have h := Fin.sum_univ_add (a := r) (b := r) (fun j : Fin (r + r) => f ⟨j.1, by omega⟩)
    have h2 : ∑ j : Fin (2 * r), f j = ∑ j : Fin (r + r), f ⟨j.1, by omega⟩ := by
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [h2, h]
    rfl
  rw [hsum, wdeg, Finset.sum_add_distrib]
  rfl

private lemma right_ore_weyl [CharZero L] (a b : WeylAlgebra L r) (hb : b ≠ 0) :
    ∃ c d : WeylAlgebra L r, d ≠ 0 ∧ a * d = b * c := by
  have _ : Nontrivial (WeylAlgebra L r) := nontrivial_weyl L r
  have _ : NoZeroDivisors (WeylAlgebra L r) := noZeroDivisors_weyl L r
  by_cases ha : a = 0
  · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
  · rcases exists_mem_wFilt L r a with ⟨ma, hma⟩
    rcases exists_mem_wFilt L r b with ⟨mb, hmb⟩
    let m := max ma mb
    have ha_m : a ∈ wFilt L r m := wFilt_mono L r (le_max_left _ _) hma
    have hb_m : b ∈ wFilt L r m := wFilt_mono L r (le_max_right _ _) hmb
    rcases exists_choose_lt_two_mul (2 * r) m with ⟨k, hk⟩
    let evalK : (degBox (2 * r) k → L) →ₗ[L] WeylAlgebra L r :=
      { toFun := fun v => ∑ p : degBox (2 * r) k,
          v p • wmon L r (splitIdx r p.1).1 (splitIdx r p.1).2
        map_add' := fun v w => by
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          exact add_smul (v p) (w p) (wmon L r (splitIdx r p.1).1 (splitIdx r p.1).2)
        map_smul' := fun c v => by
          simp [Finset.smul_sum, mul_smul] }
    have hevalK_mem : ∀ v, evalK v ∈ wFilt L r k := fun v => by
      apply Submodule.sum_mem
      intro p _
      apply Submodule.smul_mem
      apply wmon_mem_wFilt
      rw [wdeg_splitIdx]
      exact (mem_degBox).mp p.2
    have hevalK_inj : Function.Injective evalK := by
      intro v₁ v₂ hv
      funext p
      have hrepr := congrArg (fun x => (wBasis L r).repr x (splitIdx r p.1)) hv
      simp only [evalK, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hrepr
      have hside : ∀ (v : degBox (2 * r) k → L),
          ∑ q : degBox (2 * r) k,
            v q * (wBasis L r).repr (wmon L r (splitIdx r q.1).1 (splitIdx r q.1).2)
              (splitIdx r p.1) =
          v p := by
        intro v
        have hterm : ∀ q : degBox (2 * r) k,
            v q * (wBasis L r).repr (wmon L r (splitIdx r q.1).1 (splitIdx r q.1).2)
              (splitIdx r p.1) =
            if q = p then v p else 0 := by
          intro q
          rw [← wBasis_apply L r (splitIdx r q.1), Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hqp : q = p
          · subst hqp; simp
          · have hne : splitIdx r q.1 ≠ splitIdx r p.1 := fun h => by
              apply hqp
              ext1
              have := congrArg (joinIdx r) h
              simpa [joinIdx_splitIdx] using this
            simp [hqp, hne]
        simp [hterm]
      rw [hside v₁, hside v₂] at hrepr
      exact hrepr
    let Phi : (degBox (2 * r) k → L) × (degBox (2 * r) k → L) →ₗ[L]
        (degBox (2 * r) (k + m) → L) :=
      { toFun := fun vw q => (wBasis L r).repr (a * evalK vw.2 - b * evalK vw.1) (splitIdx r q.1)
        map_add' := fun vw₁ vw₂ => by
          ext q
          simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, Pi.add_apply]
          have : a * evalK vw₁.2 + a * evalK vw₂.2 - (b * evalK vw₁.1 + b * evalK vw₂.1) =
              (a * evalK vw₁.2 - b * evalK vw₁.1) + (a * evalK vw₂.2 - b * evalK vw₂.1) := by abel
          rw [this, map_add, Finsupp.add_apply]
        map_smul' := fun c vw => by
          ext q
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul_comm,
            RingHom.id_apply, Pi.smul_apply]
          have hsub : c • (a * evalK vw.2) - c • (b * evalK vw.1) =
              c • (a * evalK vw.2 - b * evalK vw.1) := (smul_sub c _ _).symm
          rw [hsub, map_smul, Finsupp.smul_apply] }
    have hfin : Module.finrank L (degBox (2 * r) (k + m) → L) <
        Module.finrank L ((degBox (2 * r) k → L) × (degBox (2 * r) k → L)) := by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_coe, Fintype.card_coe, card_degBox, card_degBox]
      omega
    have hnotinj : ¬ Function.Injective Phi := fun hinj =>
      not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨⟨v, w⟩, hPhi0, hvw_ne⟩
    have hmem : a * evalK w - b * evalK v ∈ wFilt L r (k + m) := by
      rw [add_comm]
      exact sub_mem (wFilt_mul_mem L r ha_m (hevalK_mem w)) (wFilt_mul_mem L r hb_m (hevalK_mem v))
    have hdiff0 : a * evalK w - b * evalK v = 0 := by
      apply (wBasis L r).repr.injective
      ext p
      rw [map_zero, Finsupp.zero_apply]
      by_cases hdeg : wdeg r p.1 p.2 ≤ k + m
      · have hqmem : joinIdx r p ∈ degBox (2 * r) (k + m) := by
          rw [mem_degBox, ← wdeg_splitIdx r, splitIdx_joinIdx]
          exact hdeg
        have hq := congrFun hPhi0 ⟨joinIdx r p, hqmem⟩
        simpa [Phi, splitIdx_joinIdx] using hq
      · exact wBasis_repr_mem_wFilt L r hmem (Nat.lt_of_not_le hdeg)
    have heq : a * evalK w = b * evalK v := sub_eq_zero.mp hdiff0
    have hw_ne : evalK w ≠ 0 := by
      intro hw0
      have hv0 : evalK v = 0 := by
        rw [hw0, mul_zero] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left hb
      have hw' : w = 0 := hevalK_inj (by simpa using hw0)
      have hv' : v = 0 := hevalK_inj (by simpa using hv0)
      exact hvw_ne (Prod.ext hv' hw')
    exact ⟨evalK v, evalK w, hw_ne, heq⟩

/-! ### Construction of right Ore fraction division ring via MulOpposite -/

private lemma oreSet_op_weyl [CharZero L] :
    Nonempty (OreLocalization.OreSet (nonZeroDivisors (WeylAlgebra L r)ᵐᵒᵖ)) := by
  have _ : Nontrivial (WeylAlgebra L r) := nontrivial_weyl L r
  have _ : NoZeroDivisors (WeylAlgebra L r) := noZeroDivisors_weyl L r
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro a_op s_op
  have hs_ne : s_op.1.unop ≠ 0 := fun h => by
    have : s_op.1 = 0 := by rw [← MulOpposite.op_unop s_op.1, h]; rfl
    exact nonZeroDivisors.coe_ne_zero s_op this
  rcases right_ore_weyl L r a_op.unop s_op.1.unop hs_ne with ⟨c, d, hd_ne, hEq⟩
  have hd_mem : MulOpposite.op d ∈ nonZeroDivisors (WeylAlgebra L r)ᵐᵒᵖ :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hd_ne (MulOpposite.op_injective h))
  refine ⟨MulOpposite.op c, ⟨MulOpposite.op d, hd_mem⟩, ?_⟩
  apply MulOpposite.unop_injective
  simpa [MulOpposite.unop_mul] using hEq

theorem prove_H1 : OMA.R_mo_365710_R1.H1 := by
  intro L _ _ r
  have _ : Nontrivial (WeylAlgebra L r) := nontrivial_weyl L r
  have _ : NoZeroDivisors (WeylAlgebra L r) := noZeroDivisors_weyl L r
  obtain ⟨instOre⟩ := oreSet_op_weyl L r
  let _ : OreLocalization.OreSet (nonZeroDivisors (WeylAlgebra L r)ᵐᵒᵖ) := instOre
  let D_op := OreLocalization (nonZeroDivisors (WeylAlgebra L r)ᵐᵒᵖ) (WeylAlgebra L r)ᵐᵒᵖ
  let W := D_opᵐᵒᵖ
  let g : WeylAlgebra L r →ₐ[L] W :=
    { toFun := fun a => MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op a))
      map_one' := by
        change MulOpposite.op (OreLocalization.numeratorRingHom (1 : (WeylAlgebra L r)ᵐᵒᵖ)) = 1
        rw [map_one, MulOpposite.op_one]
      map_mul' := fun a b => by
        change MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op (a * b))) = _
        rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add]
      commutes' := fun c => by
        change MulOpposite.op (OreLocalization.numeratorRingHom
          (algebraMap L (WeylAlgebra L r)ᵐᵒᵖ c)) = algebraMap L W c
        rfl }
  refine ⟨W, inferInstance, inferInstance, g, ?_, ?_⟩
  · intro a₁ a₂ h
    have h1 := MulOpposite.op_injective h
    have h2 := OreLocalization.numeratorHom_inj (S := nonZeroDivisors (WeylAlgebra L r)ᵐᵒᵖ)
      (fun x hx => (mem_nonZeroDivisors_iff.mp hx).1) h1
    exact MulOpposite.op_injective h2
  · intro x
    induction x using MulOpposite.rec' with | h y =>
    induction y using OreLocalization.ind with | _ a_op b_op =>
    refine ⟨a_op.unop, b_op.1.unop, ?_, ?_⟩
    · intro hb0
      have : b_op.1 = 0 := by rw [← MulOpposite.op_unop b_op.1, hb0]; rfl
      exact nonZeroDivisors.coe_ne_zero b_op this
    · have hfrac : (a_op /ₒ b_op : D_op) =
          (OreLocalization.numeratorRingHom b_op.1)⁻¹ *
            OreLocalization.numeratorRingHom a_op := by
        have hmul : OreLocalization.numeratorRingHom b_op.1 * (a_op /ₒ b_op : D_op) =
            OreLocalization.numeratorRingHom a_op := by
          simp only [OreLocalization.numeratorRingHom_apply]
          rw [OreLocalization.oreDiv_mul_char b_op.1 a_op 1 b_op 1 1 (by simp)]
          simp
        have hb_ne : (OreLocalization.numeratorRingHom b_op.1 : D_op) ≠ 0 := by
          intro h0
          have h1 := OreLocalization.numeratorHom_inj (S := nonZeroDivisors (WeylAlgebra L r)ᵐᵒᵖ)
            (fun x hx => (mem_nonZeroDivisors_iff.mp hx).1)
            (show OreLocalization.numeratorHom b_op.1 = OreLocalization.numeratorHom 0 by
              simpa [OreLocalization.numeratorRingHom_apply] using h0)
          exact nonZeroDivisors.coe_ne_zero b_op h1
        rw [← hmul, inv_mul_cancel_left₀ hb_ne]
      have hg_a : g a_op.unop = MulOpposite.op (OreLocalization.numeratorRingHom a_op) := by
        simp [g]
      have hg_b : g b_op.1.unop = MulOpposite.op (OreLocalization.numeratorRingHom b_op.1) := by
        simp [g]
      change MulOpposite.op (a_op /ₒ b_op) = g a_op.unop * (g b_op.1.unop)⁻¹
      rw [hg_a, hg_b, ← MulOpposite.op_inv, ← MulOpposite.op_mul, hfrac]

end WeylSetup

end Part1

namespace Part2

noncomputable section WeylSimple

variable {L : Type} [Field L]

private abbrev W (L : Type) [Field L] := WeylAlgebra L 2
private abbrev mkW (L : Type) [Field L] : Operators L 2 →+* W L :=
  RingCon.mk' (ringConGen (WeylRel L 2))

private def x0 (L : Type) [Field L] : W L := mkW L (FreeAlgebra.ι L (.inl 0))
private def x1 (L : Type) [Field L] : W L := mkW L (FreeAlgebra.ι L (.inl 1))
private def d0 (L : Type) [Field L] : W L := mkW L (FreeAlgebra.ι L (.inr 0))
private def d1 (L : Type) [Field L] : W L := mkW L (FreeAlgebra.ι L (.inr 1))

private lemma weyl_rel {a b : Operators L 2} (h : WeylRel L 2 a b) : mkW L a = mkW L b :=
  Quotient.sound' (RingConGen.Rel.of _ _ h)

private lemma comm_x0_x1 : Commute (x0 L) (x1 L) := by
  change x0 L * x1 L = x1 L * x0 L
  simpa only [x0, x1, map_mul] using weyl_rel (WeylRel.positions (K := L) (r := 2) 0 1)

private lemma comm_d0_d1 : Commute (d0 L) (d1 L) := by
  change d0 L * d1 L = d1 L * d0 L
  simpa only [d0, d1, map_mul] using weyl_rel (WeylRel.derivatives (K := L) (r := 2) 0 1)

private lemma comm_d0_x1 : Commute (d0 L) (x1 L) := by
  change d0 L * x1 L = x1 L * d0 L
  have h := weyl_rel (WeylRel.mixed (K := L) (r := 2) 0 1)
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simpa only [d0, x1, hne, ↓reduceIte, add_zero, map_mul] using h

private lemma comm_d1_x0 : Commute (d1 L) (x0 L) := by
  change d1 L * x0 L = x0 L * d1 L
  have h := weyl_rel (WeylRel.mixed (K := L) (r := 2) 1 0)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simpa only [d1, x0, hne, ↓reduceIte, add_zero, map_mul] using h

private lemma rel_d0_x0 : d0 L * x0 L = x0 L * d0 L + 1 := by
  have h := weyl_rel (WeylRel.mixed (K := L) (r := 2) 0 0)
  simpa only [d0, x0, ↓reduceIte, map_mul, map_add, map_one] using h

private lemma rel_d1_x1 : d1 L * x1 L = x1 L * d1 L + 1 := by
  have h := weyl_rel (WeylRel.mixed (K := L) (r := 2) 1 1)
  simpa only [d1, x1, ↓reduceIte, map_mul, map_add, map_one] using h

private lemma alg_comm (c : L) (w : W L) : algebraMap L (W L) c * w = w * algebraMap L (W L) c :=
  Algebra.commutes c w

private lemma comm_pow_gen {R : Type} [Ring R] {a b : R} (h : a * b = b * a + 1) :
    ∀ n : ℕ, a * b ^ n = b ^ n * a + (n : R) * b ^ (n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp [h]
    | succ m =>
      have hk : m + 1 - 1 = m := by omega
      have hk2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [pow_succ', ← mul_assoc, h, add_mul, one_mul, mul_assoc, ih]
      rw [hk, hk2, mul_add, ← mul_assoc b (b ^ (m + 1)), ← pow_succ']
      have hcomm : b * ((m + 1 : ℕ) : R) = ((m + 1 : ℕ) : R) * b := by
        simpa only [Nat.cast_comm] using (Nat.cast_comm (m + 1) b).symm
      rw [← mul_assoc b ((m + 1 : ℕ) : R), hcomm, mul_assoc ((m + 1 : ℕ) : R), ← pow_succ']
      push_cast
      noncomm_ring

private lemma pow_comm_gen {R : Type} [Ring R] {a b : R} (h : a * b = b * a + 1) :
    ∀ n : ℕ, a ^ n * b = b * a ^ n + (n : R) * a ^ (n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp [h]
    | succ m =>
      have hk : m + 1 - 1 = m := by omega
      have hk2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [pow_succ, mul_assoc, h, mul_add, mul_one, ← mul_assoc, ih]
      rw [hk, hk2, add_mul, mul_assoc b, ← pow_succ]
      rw [mul_assoc ((m + 1 : ℕ) : R), ← pow_succ]
      push_cast
      noncomm_ring

private abbrev Mon := Fin 4 →₀ ℕ
private abbrev e (i : Fin 4) : Mon := Finsupp.single i 1
private lemma e_self (i : Fin 4) : e i i = 1 := Finsupp.single_eq_same
private lemma e_ne {i j : Fin 4} (h : i ≠ j) : e i j = 0 := Finsupp.single_eq_of_ne h.symm

private def monVal (L : Type) [Field L] (m : Mon) : W L :=
  x0 L ^ (m 0) * x1 L ^ (m 1) * d0 L ^ (m 2) * d1 L ^ (m 3)

private def nfVal (L : Type) [Field L] (f : Mon →₀ L) : W L :=
  f.sum (fun m c => algebraMap L (W L) c * monVal L m)

private lemma nfVal_zero : nfVal L 0 = 0 := by
  simp [nfVal]

private lemma nfVal_add (f g : Mon →₀ L) : nfVal L (f + g) = nfVal L f + nfVal L g := by
  unfold nfVal
  apply Finsupp.sum_add_index'
  · intro m; simp
  · intro m c1 c2; rw [map_add, add_mul]

private lemma nfVal_single (m : Mon) (c : L) :
    nfVal L (Finsupp.single m c) = algebraMap L (W L) c * monVal L m := by
  unfold nfVal
  rw [Finsupp.sum_single_index]
  simp

private lemma nfVal_smul (a : L) (f : Mon →₀ L) :
    nfVal L (a • f) = algebraMap L (W L) a * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [nfVal_zero]
  | add f g hf hg => rw [smul_add, nfVal_add, nfVal_add, mul_add, hf, hg]
  | single m c =>
    rw [Finsupp.smul_single, nfVal_single, nfVal_single, smul_eq_mul, map_mul, mul_assoc]

private lemma monVal_mul_d1 (m : Mon) :
    monVal L m * d1 L = monVal L (m + e 3) := by
  unfold monVal
  have h0 : (m + e 3) 0 = m 0 := by simp
  have h1 : (m + e 3) 1 = m 1 := by simp
  have h2 : (m + e 3) 2 = m 2 := by simp
  have h3 : (m + e 3) 3 = m 3 + 1 := by simp
  rw [h0, h1, h2, h3, pow_succ, mul_assoc]

private lemma monVal_mul_d0 (m : Mon) :
    monVal L m * d0 L = monVal L (m + e 2) := by
  unfold monVal
  have h0 : (m + e 2) 0 = m 0 := by simp
  have h1 : (m + e 2) 1 = m 1 := by simp
  have h2 : (m + e 2) 2 = m 2 + 1 := by simp
  have h3 : (m + e 2) 3 = m 3 := by simp
  have hc : Commute (d1 L ^ (m 3)) (d0 L) := (Commute.symm comm_d0_d1).pow_left (m 3)
  rw [h0, h1, h2, h3, mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2), hc.eq,
      ← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
      mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), ← pow_succ]

private lemma monVal_mul_x1 (m : Mon) :
    monVal L m * x1 L =
      monVal L (m + e 1) +
      (if m 3 = 0 then 0 else algebraMap L (W L) (m 3 : L) * monVal L (m - e 3)) := by
  have h0 : (m + e 1) 0 = m 0 := by simp
  have h1 : (m + e 1) 1 = m 1 + 1 := by simp
  have h2 : (m + e 1) 2 = m 2 := by simp
  have h3 : (m + e 1) 3 = m 3 := by simp
  have hc_d0x1 : Commute (d0 L ^ m 2) (x1 L) := (comm_d0_x1 (L := L)).pow_left (m 2)
  have hd1x1 : d1 L ^ m 3 * x1 L = x1 L * d1 L ^ m 3 + (m 3 : W L) * d1 L ^ (m 3 - 1) :=
    pow_comm_gen (rel_d1_x1 (L := L)) (m 3)
  have hmain : monVal L m * x1 L =
      monVal L (m + e 1) +
      (m 3 : W L) * (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2 * d1 L ^ (m 3 - 1)) := by
    unfold monVal
    rw [h0, h1, h2, h3, mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2), hd1x1, mul_add]
    congr 1
    · rw [← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
          mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), hc_d0x1.eq,
          ← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), mul_assoc (x0 L ^ m 0), ← pow_succ]
    · rw [← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
          ← Nat.cast_comm (m 3) (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2), mul_assoc]
  rw [hmain]
  split_ifs with hm3
  · simp [hm3]
  · congr 1
    rw [map_natCast]
    congr 1
    unfold monVal
    have hs0 : (m - e 3) 0 = m 0 := by simp
    have hs1 : (m - e 3) 1 = m 1 := by simp
    have hs2 : (m - e 3) 2 = m 2 := by simp
    have hs3 : (m - e 3) 3 = m 3 - 1 := by simp
    rw [hs0, hs1, hs2, hs3]

private lemma monVal_mul_x0 (m : Mon) :
    monVal L m * x0 L =
      monVal L (m + e 0) +
      (if m 2 = 0 then 0 else algebraMap L (W L) (m 2 : L) * monVal L (m - e 2)) := by
  have h0 : (m + e 0) 0 = m 0 + 1 := by simp
  have h1 : (m + e 0) 1 = m 1 := by simp
  have h2 : (m + e 0) 2 = m 2 := by simp
  have h3 : (m + e 0) 3 = m 3 := by simp
  have hc_d1x0 : Commute (d1 L ^ m 3) (x0 L) := (comm_d1_x0 (L := L)).pow_left (m 3)
  have hc_x1x0 : Commute (x1 L ^ m 1) (x0 L) := (Commute.symm (comm_x0_x1 (L := L))).pow_left (m 1)
  have hd0x0 : d0 L ^ m 2 * x0 L = x0 L * d0 L ^ m 2 + (m 2 : W L) * d0 L ^ (m 2 - 1) :=
    pow_comm_gen (rel_d0_x0 (L := L)) (m 2)
  have hmain : monVal L m * x0 L =
      monVal L (m + e 0) +
      (m 2 : W L) * (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ (m 2 - 1) * d1 L ^ m 3) := by
    unfold monVal
    rw [h0, h1, h2, h3, mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2), hc_d1x0.eq,
        ← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
        mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), hd0x0, mul_add, add_mul]
    congr 1
    · rw [← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), mul_assoc (x0 L ^ m 0), hc_x1x0.eq,
          ← mul_assoc (x0 L ^ m 0), ← pow_succ]
    · rw [← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1),
          ← Nat.cast_comm (m 2) (x0 L ^ m 0 * x1 L ^ m 1), mul_assoc ((m 2 : W L)),
          mul_assoc ((m 2 : W L))]
  rw [hmain]
  split_ifs with hm2
  · simp [hm2]
  · congr 1
    rw [map_natCast]
    congr 1
    unfold monVal
    have hs0 : (m - e 2) 0 = m 0 := by simp
    have hs1 : (m - e 2) 1 = m 1 := by simp
    have hs2 : (m - e 2) 2 = m 2 - 1 := by simp
    have hs3 : (m - e 2) 3 = m 3 := by simp
    rw [hs0, hs1, hs2, hs3]

private lemma nfVal_surjective : Function.Surjective (nfVal L) := by
  have hmul_gen : ∀ (f : Mon →₀ L) (g : Fin 2 ⊕ Fin 2),
      ∃ f' : Mon →₀ L, nfVal L f' = nfVal L f * mkW L (FreeAlgebra.ι L g) := by
    intro f g
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp [nfVal_zero]⟩
    | add f1 f2 h1 h2 =>
      rcases h1 with ⟨f1', hf1⟩
      rcases h2 with ⟨f2', hf2⟩
      exact ⟨f1' + f2', by rw [nfVal_add, hf1, hf2, nfVal_add, add_mul]⟩
    | single m c =>
      rw [nfVal_single]
      cases g with
      | inl i =>
        fin_cases i
        · change ∃ f', nfVal L f' = algebraMap L (W L) c * monVal L m * x0 L
          rw [mul_assoc, monVal_mul_x0]
          by_cases hm2 : m 2 = 0
          · refine ⟨Finsupp.single (m + e 0) c, ?_⟩
            simp [hm2, nfVal_single]
          · refine ⟨Finsupp.single (m + e 0) c +
                Finsupp.single (m - e 2) (c * (m 2 : L)), ?_⟩
            rw [nfVal_add, nfVal_single, nfVal_single, if_neg hm2, mul_add, map_mul, mul_assoc]
        · change ∃ f', nfVal L f' = algebraMap L (W L) c * monVal L m * x1 L
          rw [mul_assoc, monVal_mul_x1]
          by_cases hm3 : m 3 = 0
          · refine ⟨Finsupp.single (m + e 1) c, ?_⟩
            simp [hm3, nfVal_single]
          · refine ⟨Finsupp.single (m + e 1) c +
                Finsupp.single (m - e 3) (c * (m 3 : L)), ?_⟩
            rw [nfVal_add, nfVal_single, nfVal_single, if_neg hm3, mul_add, map_mul, mul_assoc]
      | inr i =>
        fin_cases i
        · change ∃ f', nfVal L f' = algebraMap L (W L) c * monVal L m * d0 L
          refine ⟨Finsupp.single (m + e 2) c, ?_⟩
          rw [nfVal_single, mul_assoc, monVal_mul_d0]
        · change ∃ f', nfVal L f' = algebraMap L (W L) c * monVal L m * d1 L
          refine ⟨Finsupp.single (m + e 3) c, ?_⟩
          rw [nfVal_single, mul_assoc, monVal_mul_d1]
  have hmul_free : ∀ (q : Operators L 2) (f : Mon →₀ L),
      ∃ f' : Mon →₀ L, nfVal L f' = nfVal L f * mkW L q := by
    intro q
    induction q using FreeAlgebra.induction with
    | grade0 a =>
      intro f
      refine ⟨a • f, ?_⟩
      have h1 : mkW L (algebraMap L (Operators L 2) a) = algebraMap L (W L) a := rfl
      rw [h1, nfVal_smul, alg_comm]
    | grade1 g => intro f; exact hmul_gen f g
    | add p q hp hq =>
      intro f
      rcases hp f with ⟨f1, hf1⟩
      rcases hq f with ⟨f2, hf2⟩
      exact ⟨f1 + f2, by rw [nfVal_add, hf1, hf2, map_add, mul_add]⟩
    | mul p q hp hq =>
      intro f
      rcases hp f with ⟨f1, hf1⟩
      rcases hq f1 with ⟨f2, hf2⟩
      exact ⟨f2, by rw [hf2, hf1, map_mul, mul_assoc]⟩
  intro w
  rcases Quotient.exists_rep w with ⟨q, rfl⟩
  rcases hmul_free q (Finsupp.single (0 : Mon) (1 : L)) with ⟨f', hf'⟩
  refine ⟨f', ?_⟩
  have h1 : nfVal L (Finsupp.single (0 : Mon) (1 : L)) = 1 := by
    rw [nfVal_single, map_one, one_mul]
    simp [monVal]
  rw [hf', h1, one_mul]
  rfl

private def derivF (L : Type) [Field L] (i : Fin 4) (f : Mon →₀ L) : Mon →₀ L :=
  f.sum (fun m c => if m i = 0 then 0 else Finsupp.single (m - e i) ((m i : L) * c))

private lemma derivF_zero (i : Fin 4) : derivF L i 0 = 0 := by simp [derivF]

private lemma derivF_add (i : Fin 4) (f g : Mon →₀ L) :
    derivF L i (f + g) = derivF L i f + derivF L i g := by
  unfold derivF
  apply Finsupp.sum_add_index'
  · intro m; split_ifs <;> simp
  · intro m c1 c2
    split_ifs
    · simp
    · rw [mul_add, Finsupp.single_add]

private lemma derivF_single (i : Fin 4) (m : Mon) (c : L) :
    derivF L i (Finsupp.single m c) =
      if m i = 0 then 0 else Finsupp.single (m - e i) ((m i : L) * c) := by
  unfold derivF
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma x0_mul_monVal (m : Mon) :
    x0 L * monVal L m = monVal L (m + e 0) := by
  unfold monVal
  have h0 : (m + e 0) 0 = m 0 + 1 := by simp
  have h1 : (m + e 0) 1 = m 1 := by simp
  have h2 : (m + e 0) 2 = m 2 := by simp
  have h3 : (m + e 0) 3 = m 3 := by simp
  rw [h0, h1, h2, h3, pow_succ']
  simp only [mul_assoc]

private lemma x1_mul_monVal (m : Mon) :
    x1 L * monVal L m = monVal L (m + e 1) := by
  unfold monVal
  have h0 : (m + e 1) 0 = m 0 := by simp
  have h1 : (m + e 1) 1 = m 1 + 1 := by simp
  have h2 : (m + e 1) 2 = m 2 := by simp
  have h3 : (m + e 1) 3 = m 3 := by simp
  have hc : Commute (x1 L) (x0 L ^ m 0) := (Commute.symm (comm_x0_x1 (L := L))).pow_right (m 0)
  rw [h0, h1, h2, h3, ← mul_assoc (x1 L), ← mul_assoc (x1 L), ← mul_assoc (x1 L), hc.eq,
      mul_assoc (x0 L ^ m 0), ← pow_succ']

private lemma d0_mul_monVal (m : Mon) :
    d0 L * monVal L m =
      monVal L (m + e 2) +
      (if m 0 = 0 then 0 else algebraMap L (W L) (m 0 : L) * monVal L (m - e 0)) := by
  have h0 : (m + e 2) 0 = m 0 := by simp
  have h1 : (m + e 2) 1 = m 1 := by simp
  have h2 : (m + e 2) 2 = m 2 + 1 := by simp
  have h3 : (m + e 2) 3 = m 3 := by simp
  have hc_d0x1 : Commute (d0 L) (x1 L ^ m 1) := (comm_d0_x1 (L := L)).pow_right (m 1)
  have hd0x0 : d0 L * x0 L ^ m 0 = x0 L ^ m 0 * d0 L + (m 0 : W L) * x0 L ^ (m 0 - 1) :=
    comm_pow_gen (rel_d0_x0 (L := L)) (m 0)
  have hmain : d0 L * monVal L m =
      monVal L (m + e 2) +
      (m 0 : W L) * (x0 L ^ (m 0 - 1) * x1 L ^ m 1 * d0 L ^ m 2 * d1 L ^ m 3) := by
    unfold monVal
    rw [h0, h1, h2, h3, ← mul_assoc (d0 L), ← mul_assoc (d0 L), ← mul_assoc (d0 L), hd0x0,
        add_mul, add_mul, add_mul]
    congr 1
    · rw [mul_assoc (x0 L ^ m 0), hc_d0x1.eq, ← mul_assoc (x0 L ^ m 0),
          mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), ← pow_succ']
    · simp only [mul_assoc]
  rw [hmain]
  split_ifs with hm0
  · simp [hm0]
  · congr 1
    rw [map_natCast]
    congr 1
    unfold monVal
    have hs0 : (m - e 0) 0 = m 0 - 1 := by simp
    have hs1 : (m - e 0) 1 = m 1 := by simp
    have hs2 : (m - e 0) 2 = m 2 := by simp
    have hs3 : (m - e 0) 3 = m 3 := by simp
    rw [hs0, hs1, hs2, hs3]

private lemma d1_mul_monVal (m : Mon) :
    d1 L * monVal L m =
      monVal L (m + e 3) +
      (if m 1 = 0 then 0 else algebraMap L (W L) (m 1 : L) * monVal L (m - e 1)) := by
  have h0 : (m + e 3) 0 = m 0 := by simp
  have h1 : (m + e 3) 1 = m 1 := by simp
  have h2 : (m + e 3) 2 = m 2 := by simp
  have h3 : (m + e 3) 3 = m 3 + 1 := by simp
  have hc_d1x0 : Commute (d1 L) (x0 L ^ m 0) := (comm_d1_x0 (L := L)).pow_right (m 0)
  have hc_d1d0 : Commute (d1 L) (d0 L ^ m 2) := (Commute.symm (comm_d0_d1 (L := L))).pow_right (m 2)
  have hd1x1 : d1 L * x1 L ^ m 1 = x1 L ^ m 1 * d1 L + (m 1 : W L) * x1 L ^ (m 1 - 1) :=
    comm_pow_gen (rel_d1_x1 (L := L)) (m 1)
  have hmain : d1 L * monVal L m =
      monVal L (m + e 3) +
      (m 1 : W L) * (x0 L ^ m 0 * x1 L ^ (m 1 - 1) * d0 L ^ m 2 * d1 L ^ m 3) := by
    unfold monVal
    rw [h0, h1, h2, h3, ← mul_assoc (d1 L), ← mul_assoc (d1 L), ← mul_assoc (d1 L), hc_d1x0.eq,
        mul_assoc (x0 L ^ m 0), hd1x1, mul_add, add_mul, add_mul]
    congr 1
    · rw [← mul_assoc (x0 L ^ m 0), mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), hc_d1d0.eq,
          ← mul_assoc (x0 L ^ m 0 * x1 L ^ m 1), mul_assoc (x0 L ^ m 0 * x1 L ^ m 1 * d0 L ^ m 2),
          ← pow_succ']
    · rw [← mul_assoc (x0 L ^ m 0), ← Nat.cast_comm (m 1) (x0 L ^ m 0)]
      simp only [mul_assoc]
  rw [hmain]
  split_ifs with hm1
  · simp [hm1]
  · congr 1
    rw [map_natCast]
    congr 1
    unfold monVal
    have hs0 : (m - e 1) 0 = m 0 := by simp
    have hs1 : (m - e 1) 1 = m 1 - 1 := by simp
    have hs2 : (m - e 1) 2 = m 2 := by simp
    have hs3 : (m - e 1) 3 = m 3 := by simp
    rw [hs0, hs1, hs2, hs3]

private lemma nfVal_deriv0 (f : Mon →₀ L) :
    nfVal L (derivF L 0 f) = d0 L * nfVal L f - nfVal L f * d0 L := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero, nfVal_zero]
  | add f g hf hg => rw [derivF_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single m c =>
    rw [derivF_single, nfVal_single, ← mul_assoc (d0 L), ← alg_comm c (d0 L), mul_assoc,
        d0_mul_monVal, mul_assoc, monVal_mul_d0, mul_add]
    split_ifs with hm0
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (m 0 : L) c, map_mul, mul_assoc]
      abel

private lemma nfVal_deriv1 (f : Mon →₀ L) :
    nfVal L (derivF L 1 f) = d1 L * nfVal L f - nfVal L f * d1 L := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero, nfVal_zero]
  | add f g hf hg => rw [derivF_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single m c =>
    rw [derivF_single, nfVal_single, ← mul_assoc (d1 L), ← alg_comm c (d1 L), mul_assoc,
        d1_mul_monVal, mul_assoc, monVal_mul_d1, mul_add]
    split_ifs with hm1
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (m 1 : L) c, map_mul, mul_assoc]
      abel

private lemma nfVal_deriv2 (f : Mon →₀ L) :
    nfVal L (derivF L 2 f) = nfVal L f * x0 L - x0 L * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero, nfVal_zero]
  | add f g hf hg => rw [derivF_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single m c =>
    rw [derivF_single, nfVal_single, ← mul_assoc (x0 L), ← alg_comm c (x0 L),
        mul_assoc (algebraMap L (W L) c) (x0 L), x0_mul_monVal,
        mul_assoc (algebraMap L (W L) c), monVal_mul_x0, mul_add]
    split_ifs with hm2
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (m 2 : L) c, map_mul, mul_assoc]
      abel

private lemma nfVal_deriv3 (f : Mon →₀ L) :
    nfVal L (derivF L 3 f) = nfVal L f * x1 L - x1 L * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero, nfVal_zero]
  | add f g hf hg => rw [derivF_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single m c =>
    rw [derivF_single, nfVal_single, ← mul_assoc (x1 L), ← alg_comm c (x1 L),
        mul_assoc (algebraMap L (W L) c) (x1 L), x1_mul_monVal,
        mul_assoc (algebraMap L (W L) c), monVal_mul_x1, mul_add]
    split_ifs with hm3
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (m 3 : L) c, map_mul, mul_assoc]
      abel

private def monDeg (m : Mon) : ℕ := m 0 + m 1 + m 2 + m 3

private def degF (f : Mon →₀ L) : ℕ := f.support.sup monDeg

private lemma derivF_apply (i : Fin 4) (f : Mon →₀ L) (m : Mon) :
    derivF L i f m = ((m i + 1 : ℕ) : L) * f (m + e i) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivF_zero]
  | add f g hf hg => simp only [derivF_add, Finsupp.add_apply, hf, hg, mul_add]
  | single m0 c =>
    rw [derivF_single]
    by_cases h0 : m0 i = 0
    · rw [if_pos h0, Finsupp.zero_apply]
      have hne : m + e i ≠ m0 := by
        intro heq
        have hval : (m + e i) i = m0 i := congrArg (fun x => x i) heq
        simp only [Finsupp.add_apply, e_self, h0] at hval
        omega
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
    · rw [if_neg h0]
      by_cases heq : m0 - e i = m
      · have hm0 : m0 = m + e i := by
          ext j
          have hj := congrArg (fun x => x j) heq
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, e_self] at hj ⊢
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, e_ne (Ne.symm hji),
              Nat.sub_zero, add_zero] at hj ⊢
            exact hj
        subst hm0
        rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_same]
        simp only [Finsupp.add_apply, e_self]
      · have hne : m + e i ≠ m0 := by
          intro h
          apply heq
          ext j
          have hj := congrArg (fun x => x j) h
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, e_self] at hj ⊢
            omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, e_ne (Ne.symm hji),
              Nat.sub_zero, add_zero] at hj ⊢
            exact hj.symm
        rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne hne, mul_zero]

private lemma degF_derivF_lt (i : Fin 4) (f : Mon →₀ L) (hd : 0 < degF f) :
    degF (derivF L i f) < degF f := by
  refine (Finset.sup_lt_iff hd).mpr (fun m hm => ?_)
  rw [Finsupp.mem_support_iff, derivF_apply] at hm
  have hne : f (m + e i) ≠ 0 := by
    intro h0; exact hm (by rw [h0, mul_zero])
  have hmem : m + e i ∈ f.support := Finsupp.mem_support_iff.mpr hne
  have hle : monDeg (m + e i) ≤ degF f := Finset.le_sup hmem
  have hstep : monDeg (m + e i) = monDeg m + 1 := by
    fin_cases i <;> simp [monDeg, e] <;> omega
  omega

private lemma ker_nfVal_eq_zero [CharZero L] {D : Type} [DivisionRing D] (Φ : W L →+* D) :
    ∀ n : ℕ, ∀ f : Mon →₀ L, degF f ≤ n → Φ (nfVal L f) = 0 → f = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hdeg hΦ
    by_contra hne
    have hsup_nonempty : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    have hzero : ∀ m ∈ f.support, m = 0 := by
      intro m hm
      have hle : monDeg m ≤ 0 := le_trans (Finset.le_sup hm) hdeg
      unfold monDeg at hle
      ext j
      fin_cases j <;> simp <;> omega
    have hf0 : f = Finsupp.single 0 (f 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm hm).symm]
        by_contra hfm
        exact hm (hzero m (Finsupp.mem_support_iff.mpr hfm))
    have hc_ne : f 0 ≠ 0 := by
      intro hc0
      apply hne
      rw [hf0, hc0, Finsupp.single_zero]
    have hval : nfVal L f = algebraMap L (W L) (f 0) := by
      nth_rw 1 [hf0]
      rw [nfVal_single]
      have : monVal L 0 = 1 := by simp [monVal]
      rw [this, mul_one]
    have h1 : (1 : D) = 0 := by
      have h1w : algebraMap L (W L) (f 0 * (f 0)⁻¹) = 1 := by
        rw [mul_inv_cancel₀ hc_ne, map_one]
      calc
        (1 : D) = Φ 1 := (map_one Φ).symm
        _ = Φ (algebraMap L (W L) (f 0 * (f 0)⁻¹)) := by rw [h1w]
        _ = Φ (algebraMap L (W L) (f 0)) * Φ (algebraMap L (W L) (f 0)⁻¹) := by
          rw [map_mul, map_mul]
        _ = 0 * Φ (algebraMap L (W L) (f 0)⁻¹) := by rw [← hval, hΦ]
        _ = 0 := zero_mul _
    exact one_ne_zero h1
  | succ k ih =>
    intro f hdeg hΦ
    by_cases hd0 : degF f = 0
    · exact ih f (by omega) hΦ
    · have hpos : 0 < degF f := Nat.pos_of_ne_zero hd0
      have hderiv_zero : ∀ i : Fin 4, derivF L i f = 0 := by
        intro i
        have hlt : degF (derivF L i f) < degF f := degF_derivF_lt i f hpos
        apply ih (derivF L i f) (by omega)
        fin_cases i
        · change Φ (nfVal L (derivF L 0 f)) = 0
          rw [nfVal_deriv0, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
        · change Φ (nfVal L (derivF L 1 f)) = 0
          rw [nfVal_deriv1, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
        · change Φ (nfVal L (derivF L 2 f)) = 0
          rw [nfVal_deriv2, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
        · change Φ (nfVal L (derivF L 3 f)) = 0
          rw [nfVal_deriv3, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
      by_contra hne
      have hnonempty : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
      rcases Finset.exists_mem_eq_sup f.support hnonempty monDeg with ⟨m0, hm0_mem, hm0_deg⟩
      have hm0_pos : 0 < monDeg m0 := by rw [← hm0_deg]; exact hpos
      have hex_i : ∃ i : Fin 4, 0 < m0 i := by
        unfold monDeg at hm0_pos
        by_contra hall
        push Not at hall
        have h0 : m0 0 = 0 := Nat.eq_zero_of_le_zero (hall 0)
        have h1 : m0 1 = 0 := Nat.eq_zero_of_le_zero (hall 1)
        have h2 : m0 2 = 0 := Nat.eq_zero_of_le_zero (hall 2)
        have h3 : m0 3 = 0 := Nat.eq_zero_of_le_zero (hall 3)
        omega
      rcases hex_i with ⟨i, hi⟩
      let m1 : Mon := m0 - e i
      have hm1_add : m1 + e i = m0 := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [m1, Finsupp.add_apply, Finsupp.tsub_apply, e_self]
          omega
        · simp only [m1, Finsupp.add_apply, Finsupp.tsub_apply, e_ne (Ne.symm hji),
            Nat.sub_zero, add_zero]
      have hval := congrArg (fun g : Mon →₀ L => g m1) (hderiv_zero i)
      rw [derivF_apply, Finsupp.zero_apply, hm1_add] at hval
      have hc_ne : ((m1 i + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hfm0_ne : f m0 ≠ 0 := Finsupp.mem_support_iff.mp hm0_mem
      exact mul_ne_zero hc_ne hfm0_ne hval

end WeylSimple

theorem prove_simple : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro L _ _ D _ Φ
  rw [injective_iff_map_eq_zero]
  intro w hw
  rcases nfVal_surjective (L := L) w with ⟨f, rfl⟩
  have hf0 : f = 0 := ker_nfVal_eq_zero Φ (degF f) f le_rfl hw
  rw [hf0, nfVal_zero]

end Part2

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro L _ _
  exact ⟨OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1.Part1.prove_H1 L 2,
    OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1.Part2.prove_simple L⟩
