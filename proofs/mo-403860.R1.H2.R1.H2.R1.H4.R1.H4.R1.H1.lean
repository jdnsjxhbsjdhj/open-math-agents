import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1:
Linear-time TM2 machine handling all 6x6 bipartite matching instances via exact
permanent evaluation and an explicit 11x11 binary-expansion matrix construction
realizing every permanent in {0..1023}, while tagging all non-6x6 instances
with true :: s.
-/

open OMA.S_mo_403860

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

section PermanentRec

def finDrop {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : Fin m :=
  if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

lemma finDrop_zero_val {m : ℕ} (i : Fin m) :
    (finDrop (0 : Fin (m + 1)) i).1 = i.1 + 1 := by
  unfold finDrop
  have h : ¬ (i.1 < (0 : Fin (m + 1)).1) := by simp
  rw [dif_neg h]

lemma finDrop_succ_zero_val {m : ℕ} (i : Fin (m + 1)) :
    (finDrop (Fin.succ (0 : Fin (m + 1))) i).1 = if i.1 = 0 then 0 else i.1 + 1 := by
  unfold finDrop
  have hval : (Fin.succ (0 : Fin (m + 1))).1 = 1 := rfl
  by_cases h : i.1 < (Fin.succ (0 : Fin (m + 1))).1
  · have h0 : i.1 = 0 := by rw [hval] at h; omega
    rw [dif_pos h, if_pos h0]
    exact h0
  · have h0 : i.1 ≠ 0 := by rw [hval] at h; omega
    rw [dif_neg h, if_neg h0]

lemma finDrop_val {m : ℕ} (k : Fin m) (i : Fin (m - 1)) :
    (finDrop k i).1 = if i.1 < k.1 then i.1 else i.1 + 1 := by
  unfold finDrop
  split_ifs <;> rfl

lemma finDrop_ne {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : finDrop k i ≠ k := by
  unfold finDrop
  split_ifs <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

def finDropEquiv {m : ℕ} (k : Fin m) : Fin (m - 1) ≃ {i : Fin m // i ≠ k} where
  toFun i := ⟨finDrop k i, finDrop_ne k i⟩
  invFun x :=
    if _ : x.1.1 < k.1 then ⟨x.1.1, by omega⟩
    else ⟨x.1.1 - 1, by
      have hne : x.1.1 ≠ k.1 := fun heq => x.2 (Fin.ext heq)
      omega⟩
  left_inv i := by
    apply Fin.ext
    unfold finDrop
    by_cases h : i.1 < k.1
    · simp [h]
    · have h2 : ¬ i.1 + 1 < k.1 := by omega
      simp [h, h2]
  right_inv x := by
    apply Subtype.ext; apply Fin.ext
    have hne : x.1.1 ≠ k.1 := fun heq => x.2 (Fin.ext heq)
    unfold finDrop
    by_cases h : x.1.1 < k.1
    · simp [h]
    · have h2 : ¬ x.1.1 - 1 < k.1 := by omega
      simp only [h, dite_false, h2]
      omega

def minor1 {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    Fin (m - 1) → Fin (m - 1) → Bool :=
  fun i j => A (finDrop r i) (finDrop c j)

lemma matchings_minor1_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    matchings (minor1 A r c) =
      Nat.card {e : {i : Fin m // i ≠ r} ≃ {j : Fin m // j ≠ c} // ∀ i, A i.1 (e i).1 = true} := by
  unfold matchings
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).symm.trans (e.trans (finDropEquiv c)), fun x => by
          have h := he ((finDropEquiv r).symm x)
          unfold minor1 at h
          have hx : finDrop r ((finDropEquiv r).symm x) = x.1 :=
            congrArg Subtype.val ((finDropEquiv r).apply_symm_apply x)
          rw [hx] at h
          exact h⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).trans (e.trans (finDropEquiv c).symm), fun i => by
          have h := he (finDropEquiv r i)
          have hy : finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i))) = (e (finDropEquiv r i)).1 :=
            congrArg Subtype.val ((finDropEquiv c).apply_symm_apply _)
          change A (finDrop r i) (finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i)))) = true
          rw [hy]
          exact h⟩
      left_inv := by rintro ⟨e, he⟩; ext i; simp
      right_inv := by rintro ⟨e, he⟩; ext x; simp }

def sumFin : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

lemma sumFin_eq_sum {m : ℕ} (f : Fin m → ℕ) : sumFin f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    rw [Fin.sum_univ_succ, sumFin, ih]

def permRec : ∀ {n : ℕ}, (Fin n → Fin n → Bool) → ℕ
  | 0, _ => 1
  | _ + 1, A =>
    sumFin (fun j => if A 0 j then permRec (minor1 A 0 j) else 0)

lemma permRec_le_factorial : ∀ {n : ℕ} (A : Fin n → Fin n → Bool), permRec A ≤ n.factorial
  | 0, _ => by simp [permRec]
  | n + 1, A => by
    rw [permRec, sumFin_eq_sum, Nat.factorial_succ]
    calc
      (∑ j : Fin (n + 1), if A 0 j then permRec (minor1 A 0 j) else 0)
        ≤ ∑ _j : Fin (n + 1), n.factorial := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact permRec_le_factorial (minor1 A 0 j)
          · exact Nat.zero_le _
      _ = (n + 1) * n.factorial := by simp

lemma matchings_zero (A : Fin 0 → Fin 0 → Bool) : matchings A = 1 := by
  unfold matchings
  have : Unique {e : Fin 0 ≃ Fin 0 // ∀ i, A i (e i) = true} :=
    { default := ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
      uniq := fun ⟨e, _⟩ => by apply Subtype.ext; ext i; exact Fin.elim0 i }
  exact Nat.card_unique

def succDecompTo {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Bool)
    (x : {e : Fin (n + 1) ≃ Fin (n + 1) // ∀ i, A i (e i) = true}) :
    Σ j : Fin (n + 1),
      {e : {i : Fin (n + 1) // i ≠ 0} ≃ {k : Fin (n + 1) // k ≠ j} //
        A 0 j = true ∧ ∀ i, A i.1 (e i).1 = true} :=
  let ⟨e, he⟩ := x
  ⟨e 0, ⟨{
    toFun := fun i => ⟨e i.1, fun h => i.2 (e.injective h)⟩
    invFun := fun k => ⟨e.symm k.1, fun h => k.2 (by
      have h1 : k.1 = e (e.symm k.1) := (e.apply_symm_apply k.1).symm
      rw [h] at h1; exact h1)⟩
    left_inv := fun i => by ext; simp
    right_inv := fun k => by ext; simp
  }, ⟨he 0, fun i => he i.1⟩⟩⟩

def succDecompFrom {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Bool)
    (y : Σ j : Fin (n + 1),
      {e : {i : Fin (n + 1) // i ≠ 0} ≃ {k : Fin (n + 1) // k ≠ j} //
        A 0 j = true ∧ ∀ i, A i.1 (e i).1 = true}) :
    {e : Fin (n + 1) ≃ Fin (n + 1) // ∀ i, A i (e i) = true} :=
  ⟨{
    toFun := fun i => if hi : i = 0 then y.1 else (y.2.1 ⟨i, hi⟩).1
    invFun := fun k => if hk : k = y.1 then 0 else (y.2.1.symm ⟨k, hk⟩).1
    left_inv := fun i => by
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi, (y.2.1 ⟨i, hi⟩).2]
    right_inv := fun k => by
      by_cases hk : k = y.1
      · subst hk; simp
      · simp [hk, (y.2.1.symm ⟨k, hk⟩).2]
  }, fun i => by
    by_cases hi : i = 0
    · subst hi; simpa using y.2.2.1
    · simp only [Equiv.coe_fn_mk, hi, dite_false]
      exact y.2.2.2 ⟨i, hi⟩⟩

lemma matchings_succ {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Bool) :
    matchings A = ∑ j : Fin (n + 1), if A 0 j then matchings (minor1 A 0 j) else 0 := by
  classical
  have hcard : matchings A =
      Nat.card (Σ j : Fin (n + 1),
        {e : {i : Fin (n + 1) // i ≠ 0} ≃ {k : Fin (n + 1) // k ≠ j} //
          A 0 j = true ∧ ∀ i, A i.1 (e i).1 = true}) := by
    unfold matchings
    refine Nat.card_congr
      { toFun := succDecompTo A
        invFun := succDecompFrom A
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨e, he⟩
      apply Subtype.ext; ext i
      dsimp only [succDecompTo, succDecompFrom, Equiv.coe_fn_mk]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    · rintro ⟨j, ⟨e, hj, he⟩⟩
      dsimp only [succDecompTo, succDecompFrom]
      refine Sigma.ext (by simp) ?_
      apply heq_of_eq
      apply Subtype.ext; ext i
      dsimp only [Equiv.coe_fn_mk]
      simp [i.2]
      rfl
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.card_eq_fintype_card, matchings_minor1_eq]
  cases hAj : A 0 j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : IsEmpty {e : {i : Fin (n + 1) // i ≠ 0} ≃ {k : Fin (n + 1) // k ≠ j} //
        False ∧ ∀ i, A i.1 (e i).1 = true} :=
      ⟨fun x => x.2.1⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  · simp only [↓reduceIte]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1, x.2.2⟩
        invFun := fun y => ⟨y.1, trivial, y.2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }

theorem matchings_eq_permRec {n : ℕ} (A : Fin n → Fin n → Bool) :
    matchings A = permRec A := by
  induction n with
  | zero => exact matchings_zero A
  | succ n ih =>
    rw [matchings_succ, permRec, sumFin_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact ih (minor1 A 0 j)
    · rfl

end PermanentRec

section BinMat

def stairMat (d c : ℕ) : Fin d → Fin d → Bool :=
  fun r j => decide ((if j.1 < c then j.1 else j.1 + 1) ≤ r.1 + 1)

lemma minor1_stairMat_zero (d : ℕ) :
    minor1 (stairMat (d + 1) 0) 0 0 = stairMat d 0 := by
  funext r j
  unfold minor1 stairMat
  rw [finDrop_zero_val j, finDrop_zero_val r]
  simp only [Nat.not_lt_zero, ↓reduceIte, decide_eq_decide]
  omega

lemma minor1_stairMat_one (d : ℕ) :
    minor1 (stairMat (d + 1) 1) 0 0 = stairMat d 0 := by
  funext r j
  unfold minor1 stairMat
  rw [finDrop_zero_val j, finDrop_zero_val r]
  have h1 : ¬ (j.1 + 1 < 1) := by omega
  rw [if_neg h1, if_neg (Nat.not_lt_zero j.1)]
  simp only [decide_eq_decide]
  omega

lemma minor1_stairMat_add2_zero (d c : ℕ) :
    minor1 (stairMat (d + 1) (c + 2)) 0 0 = stairMat d (c + 1) := by
  funext r j
  unfold minor1 stairMat
  rw [finDrop_zero_val j, finDrop_zero_val r]
  by_cases h : j.1 < c + 1
  · have h' : j.1 + 1 < c + 2 := by omega
    rw [if_pos h', if_pos h, decide_eq_decide]
    omega
  · have h' : ¬ (j.1 + 1 < c + 2) := by omega
    rw [if_neg h', if_neg h, decide_eq_decide]
    omega

lemma minor1_stairMat_add2_one (d c : ℕ) :
    minor1 (stairMat (d + 2) (c + 2)) 0 (Fin.succ 0) = stairMat (d + 1) (c + 1) := by
  funext r j
  unfold minor1 stairMat
  rw [finDrop_succ_zero_val j, finDrop_zero_val r]
  by_cases hj0 : j.1 = 0
  · rw [if_pos hj0]
    have h1 : 0 < c + 2 := by omega
    have h2 : j.1 < c + 1 := by omega
    rw [if_pos h1, if_pos h2, decide_eq_decide]
    omega
  · rw [if_neg hj0]
    by_cases h : j.1 < c + 1
    · have h' : j.1 + 1 < c + 2 := by omega
      rw [if_pos h', if_pos h, decide_eq_decide]
      omega
    · have h' : ¬ (j.1 + 1 < c + 2) := by omega
      rw [if_neg h', if_neg h, decide_eq_decide]
      omega

lemma permRec_stairMat (d : ℕ) :
    ∀ c : ℕ, c ≤ d → permRec (stairMat d c) = if c = 0 then 1 else 2 ^ (c - 1) := by
  induction d with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp [permRec]
  | succ d ih =>
    intro c hc
    rw [permRec, sumFin_eq_sum]
    cases c with
    | zero =>
      rw [Fin.sum_univ_succ]
      have h0 : stairMat (d + 1) 0 0 0 = true := by simp [stairMat]
      have hrest : ∀ j : Fin d, stairMat (d + 1) 0 0 j.succ = false := by
        intro j; simp [stairMat]
      simp only [h0, ↓reduceIte, hrest, Bool.false_eq_true, Finset.sum_const_zero, add_zero,
        minor1_stairMat_zero]
      simpa using ih 0 (Nat.zero_le d)
    | succ c =>
      cases c with
      | zero =>
        simp only [Nat.zero_add]
        rw [Fin.sum_univ_succ]
        have h0 : stairMat (d + 1) 1 0 0 = true := by simp [stairMat]
        have hrest : ∀ j : Fin d, stairMat (d + 1) 1 0 j.succ = false := by
          intro j
          simp only [stairMat, Fin.val_succ, Fin.val_zero, zero_add, decide_eq_false_iff_not]
          have h1 : ¬ (j.1 + 1 < 1) := by omega
          rw [if_neg h1]
          omega
        simp only [h0, ↓reduceIte, hrest, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
        rw [minor1_stairMat_one]
        simpa using ih 0 (Nat.zero_le d)
      | succ c =>
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0 : stairMat (d' + 2) (c + 2) 0 0 = true := by simp [stairMat]
        have h1 : stairMat (d' + 2) (c + 2) 0 (Fin.succ 0) = true := by
          simp only [stairMat, Fin.val_succ, Fin.val_zero, zero_add, decide_eq_true_eq]
          have hlt : 1 < c + 2 := by omega
          simp [hlt]
        have hrest : ∀ j : Fin d', stairMat (d' + 2) (c + 2) 0 j.succ.succ = false := by
          intro j
          simp only [stairMat, Fin.val_succ, Fin.val_zero, zero_add, decide_eq_false_iff_not]
          split_ifs <;> omega
        simp only [h0, h1, ↓reduceIte, hrest, Bool.false_eq_true, Finset.sum_const_zero, add_zero,
          minor1_stairMat_add2_zero, minor1_stairMat_add2_one]
        have hih := ih (c + 1) (by omega)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hih
        rw [hih]
        have hne : c + 2 ≠ 0 := by omega
        rw [if_neg hne]
        have hsub : c + 2 - 1 = c + 1 := by omega
        rw [hsub, pow_succ]
        ring

def binMat (d k : ℕ) : Fin (d + 1) → Fin (d + 1) → Bool :=
  fun i j =>
    if i.1 = 0 then
      if j.1 = 0 then false else k.testBit (j.1 - 1)
    else
      decide (j.1 ≤ i.1)

lemma minor1_binMat (d k : ℕ) (j : Fin (d + 1)) :
    minor1 (binMat d k) 0 j = stairMat d j.1 := by
  funext r c
  unfold minor1 binMat stairMat
  rw [finDrop_zero_val r, finDrop_val j c]
  have hne : r.1 + 1 ≠ 0 := by omega
  rw [if_neg hne]

lemma sum_testBit_pow (d : ℕ) :
    ∀ k : ℕ, (∑ j : Fin d, if k.testBit j.1 then 2 ^ j.1 else 0) = k % 2 ^ d := by
  induction d with
  | zero =>
    intro k
    simp [Nat.mod_one]
  | succ d ih =>
    intro k
    rw [Fin.sum_univ_succ]
    have h0 : (if k.testBit (0 : Fin (d + 1)).1 then (2 : ℕ) ^ (0 : Fin (d + 1)).1 else 0) = k % 2 := by
      change (if k.testBit 0 then (2 : ℕ) ^ 0 else 0) = k % 2
      rw [Nat.testBit_zero]
      have hlt : k % 2 < 2 := Nat.mod_lt k (by omega)
      by_cases h : k % 2 = 1
      · simp [h]
      · have h0' : k % 2 = 0 := by omega
        simp [h0']
    have hrest :
        (∑ j : Fin d, if k.testBit j.succ.1 then 2 ^ j.succ.1 else 0) =
        2 * ∑ j : Fin d, if (k / 2).testBit j.1 then 2 ^ j.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [h0, hrest, ih (k / 2)]
    have hdm1 : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    have hdm2 : 2 ^ d * (k / 2 / 2 ^ d) + (k / 2) % 2 ^ d = k / 2 := Nat.div_add_mod (k / 2) (2 ^ d)
    have hlt1 : k % 2 < 2 := Nat.mod_lt k (by omega)
    have hlt2 : (k / 2) % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
    have hEq : k = 2 ^ (d + 1) * (k / 2 / 2 ^ d) + (k % 2 + 2 * ((k / 2) % 2 ^ d)) := by
      calc k = 2 * (k / 2) + k % 2 := hdm1.symm
        _ = 2 * (2 ^ d * (k / 2 / 2 ^ d) + (k / 2) % 2 ^ d) + k % 2 := by rw [hdm2]
        _ = 2 ^ (d + 1) * (k / 2 / 2 ^ d) + (k % 2 + 2 * ((k / 2) % 2 ^ d)) := by
          rw [pow_succ']; ring
    have hlt3 : k % 2 + 2 * ((k / 2) % 2 ^ d) < 2 ^ (d + 1) := by
      rw [pow_succ']
      omega
    conv_rhs => rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3]

lemma permRec_binMat (d k : ℕ) (hk : k < 2 ^ d) :
    permRec (binMat d k) = k := by
  rw [permRec, sumFin_eq_sum, Fin.sum_univ_succ]
  have h0 : binMat d k 0 0 = false := by simp [binMat]
  simp only [h0, Bool.false_eq_true, ↓reduceIte, zero_add]
  have hsum :
      (∑ j : Fin d, if binMat d k 0 j.succ then permRec (minor1 (binMat d k) 0 j.succ) else 0) =
      ∑ j : Fin d, if k.testBit j.1 then 2 ^ j.1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb : binMat d k 0 j.succ = k.testBit j.1 := by
      simp [binMat]
    rw [hb, minor1_binMat, permRec_stairMat d j.succ.1 (by omega)]
    simp
  rw [hsum, sum_testBit_pow d k, Nat.mod_eq_of_lt hk]

theorem matchings_binMat (d k : ℕ) (hk : k < 2 ^ d) :
    matchings (binMat d k) = k := by
  rw [matchings_eq_permRec, permRec_binMat d k hk]

end BinMat

section H6Machine

open Turing Turing.TM2 Turing.TM2.Stmt StateTransition

def preBit : Fin 14 → Bool
  | ⟨6, _⟩ => false
  | ⟨13, _⟩ => false
  | _ => true

def preSuffix (k : ℕ) : List Bool :=
  (List.ofFn preBit).drop (14 - k)

lemma preSuffix_zero : preSuffix 0 = [] := by
  simp [preSuffix]

lemma preSuffix_succ (k : ℕ) (hk : k < 14) :
    preSuffix (k + 1) = preBit ⟨14 - (k + 1), by omega⟩ :: preSuffix k := by
  unfold preSuffix
  have h1 : 14 - (k + 1) < (List.ofFn preBit).length := by simp; omega
  have h2 : 14 - (k + 1) + 1 = 14 - k := by omega
  rw [← List.cons_getElem_drop_succ (h := h1), h2, List.getElem_ofFn]

lemma preSuffix_fourteen :
    preSuffix 14 =
      [true, true, true, true, true, true, false,
       true, true, true, true, true, true, false] := by
  decide

def bitsToMat6 (v : Fin 36 → Bool) : Fin 6 → Fin 6 → Bool :=
  fun i j => v ⟨6 * i.1 + j.1, by omega⟩

def outList6 (v : Fin 36 → Bool) : List Bool :=
  false :: encode (binMat 10 (permRec (bitsToMat6 v) + 1))

lemma encode_length {l r : ℕ} (B : Fin l → Fin r → Bool) :
    (encode B).length = l + 1 + r + 1 + l * r := by
  simp [encode, List.length_flatten, List.map_ofFn, Function.comp_def]
  omega

lemma outList6_length (v : Fin 36 → Bool) : (outList6 v).length = 146 := by
  simp [outList6, encode_length]

def listToBits36 (l : List Bool) : Fin 36 → Bool :=
  fun i => l.getD i.1 false

def h6 (s : List Bool) : List Bool :=
  if s.take 14 == preSuffix 14 && s.length == 50 then
    outList6 (listToBits36 (s.drop 14))
  else
    true :: s

inductive H6Label : Type
  | readPre : Fin 14 → H6Label
  | readBit : Fin 36 → H6Label
  | checkEnd : H6Label
  | clearTmp : H6Label
  | emit : H6Label
  | toTmp : H6Label
  | toOut : H6Label

instance : Fintype H6Label :=
  Fintype.ofEquiv (Fin 14 ⊕ Fin 36 ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)
    { toFun := fun
        | Sum.inl i => .readPre i
        | Sum.inr (Sum.inl i) => .readBit i
        | Sum.inr (Sum.inr (Sum.inl ())) => .checkEnd
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .clearTmp
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .emit
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => .toTmp
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) => .toOut
      invFun := fun
        | .readPre i => Sum.inl i
        | .readBit i => Sum.inr (Sum.inl i)
        | .checkEnd => Sum.inr (Sum.inr (Sum.inl ()))
        | .clearTmp => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
        | .emit => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        | .toTmp => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
        | .toOut => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
      left_inv := by rintro (i | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro (i | i | _ | _ | _ | _ | _) <;> rfl }

abbrev H6K : Type := Fin 3
abbrev H6Γ : H6K → Type := fun _ => Bool
abbrev H6σ : Type := Option Bool × (Fin 36 → Bool)

def h6Initσ : H6σ := (none, fun _ => false)

def pushRevAux : ℕ → TM2.Stmt H6Γ H6Label H6σ → TM2.Stmt H6Γ H6Label H6σ
  | 0, q => q
  | n + 1, q =>
    push (2 : Fin 3) (fun v => (outList6 v.2).getD n false) (pushRevAux n q)

def nextPreLabel (i : Fin 14) : H6Label :=
  if h : i.1 + 1 < 14 then .readPre ⟨i.1 + 1, h⟩ else .readBit 0

def nextBitLabel (i : Fin 36) : H6Label :=
  if h : i.1 + 1 < 36 then .readBit ⟨i.1 + 1, h⟩ else .checkEnd

def h6Prog : H6Label → TM2.Stmt H6Γ H6Label H6σ
  | .readPre i =>
    pop (0 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1 == some (preBit i))
        (push (1 : Fin 3) (fun _ => preBit i) (goto (fun _ => nextPreLabel i)))
        (branch (fun v => v.1.isNone)
          (goto (fun _ => .toOut))
          (push (1 : Fin 3) (fun v => v.1.getD false) (goto (fun _ => .toTmp)))))
  | .readBit i =>
    pop (0 : Fin 3) (fun v o => (o, fun j => if j = i then o.getD false else v.2 j))
      (branch (fun v => v.1.isNone)
        (goto (fun _ => .toOut))
        (push (1 : Fin 3) (fun v => v.1.getD false) (goto (fun _ => nextBitLabel i))))
  | .checkEnd =>
    peek (0 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1.isNone)
        (goto (fun _ => .clearTmp))
        (goto (fun _ => .toTmp)))
  | .clearTmp =>
    pop (1 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1.isNone)
        (goto (fun _ => .emit))
        (goto (fun _ => .clearTmp)))
  | .emit =>
    pushRevAux 146 (load (fun _ => h6Initσ) halt)
  | .toTmp =>
    pop (0 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1.isNone)
        (goto (fun _ => .toOut))
        (push (1 : Fin 3) (fun v => v.1.getD false) (goto (fun _ => .toTmp))))
  | .toOut =>
    pop (1 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1.isNone)
        (push (2 : Fin 3) (fun _ => true) (load (fun _ => h6Initσ) halt))
        (push (2 : Fin 3) (fun v => v.1.getD false) (goto (fun _ => .toOut))))

def h6TM : FinTM2 where
  K := H6K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := 0
  k₁ := 2
  Γ := H6Γ
  Λ := H6Label
  main := .readPre 0
  ΛFin := inferInstance
  σ := H6σ
  initialState := h6Initσ
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := h6Prog

def mkStk (s0 s1 s2 : List Bool) : ∀ k : Fin 3, List (H6Γ k)
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

lemma mkStk_update_0 (s0 s0' s1 s2 : List Bool) :
    Function.update (mkStk s0 s1 s2) (0 : Fin 3) s0' = mkStk s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

lemma mkStk_update_1 (s0 s1 s1' s2 : List Bool) :
    Function.update (mkStk s0 s1 s2) (1 : Fin 3) s1' = mkStk s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

lemma mkStk_update_2 (s0 s1 s2 s2' : List Bool) :
    Function.update (mkStk s0 s1 s2) (2 : Fin 3) s2' = mkStk s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

lemma initList_h6TM (s : List Bool) :
    initList h6TM s = ⟨some (.readPre 0), h6Initσ, mkStk s [] []⟩ := by
  simp only [initList, h6TM]
  congr 1; funext k; fin_cases k <;> rfl

lemma haltList_h6TM (s : List Bool) :
    haltList h6TM s = ⟨none, h6Initσ, mkStk [] [] s⟩ := by
  simp only [haltList, h6TM]
  congr 1; funext k; fin_cases k <;> rfl

lemma stepAux_pushRevAux_le (n : ℕ) (hn : n ≤ 146) (v : H6σ) (s2 : List Bool)
    (hdrop : (outList6 v.2).drop n = s2) :
    TM2.stepAux (pushRevAux n (load (fun _ => h6Initσ) halt)) v (mkStk [] [] s2) =
      ⟨none, h6Initσ, mkStk [] [] (outList6 v.2)⟩ := by
  induction n generalizing s2 with
  | zero =>
    simp only [List.drop_zero] at hdrop
    subst hdrop
    rfl
  | succ n ih =>
    have hlt : n < (outList6 v.2).length := by rw [outList6_length]; omega
    simp only [pushRevAux, TM2.stepAux]
    rw [mkStk_update_2]
    apply ih (by omega)
    dsimp only [mkStk]
    rw [List.getD_eq_getElem _ _ hlt, ← hdrop, List.cons_getElem_drop_succ]

def readBitLabel (k : ℕ) : H6Label :=
  if h : 36 - k < 36 then .readBit ⟨36 - k, h⟩ else .checkEnd

def readPreLabel (k : ℕ) : H6Label :=
  if h : 14 - k < 14 then .readPre ⟨14 - k, h⟩ else .readBit 0

def clearTmp_loop (v : H6σ) (ys : List Bool) :
    EvalsToInTime h6TM.step
      ⟨some .clearTmp, v, mkStk [] ys []⟩
      (some ⟨some .emit, (none, v.2), mkStk [] [] []⟩)
      (ys.length + 1) := by
  induction ys generalizing v with
  | nil =>
    have hstep : h6TM.step ⟨some .clearTmp, v, mkStk [] [] []⟩ =
        some ⟨some .emit, (none, v.2), mkStk [] [] []⟩ := by
      simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, Option.isNone_none, cond_true]
      erw [mkStk_update_1]; rfl
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b ys ih =>
    have hstep : h6TM.step ⟨some .clearTmp, v, mkStk [] (b :: ys) []⟩ =
        some ⟨some .clearTmp, (some b, v.2), mkStk [] ys []⟩ := by
      simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isNone_some, cond_false]
      erw [mkStk_update_1]; rfl
    have h1 : EvalsToInTime h6TM.step
        ⟨some .clearTmp, v, mkStk [] (b :: ys) []⟩
        (some ⟨some .clearTmp, (some b, v.2), mkStk [] ys []⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have ht := EvalsToInTime.trans h6TM.step 1 (ys.length + 1) _ _ _ h1 (ih (some b, v.2))
    exact ⟨ht.toEvalsTo, by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

def toOut_loop (v : H6σ) (ys zs : List Bool) :
    EvalsToInTime h6TM.step
      ⟨some .toOut, v, mkStk [] ys zs⟩
      (some ⟨none, h6Initσ, mkStk [] [] (true :: (ys.reverse ++ zs))⟩)
      (ys.length + 1) := by
  induction ys generalizing v zs with
  | nil =>
    have hstep : h6TM.step ⟨some .toOut, v, mkStk [] [] zs⟩ =
        some ⟨none, h6Initσ, mkStk [] [] (true :: (([] : List Bool).reverse ++ zs))⟩ := by
      simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, Option.isNone_none, cond_true, List.reverse_nil, List.nil_append]
      erw [mkStk_update_1, mkStk_update_2]; rfl
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b ys ih =>
    have hstep : h6TM.step ⟨some .toOut, v, mkStk [] (b :: ys) zs⟩ =
        some ⟨some .toOut, (some b, v.2), mkStk [] ys (b :: zs)⟩ := by
      simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isNone_some, cond_false, Option.getD_some]
      erw [mkStk_update_1, mkStk_update_2]; rfl
    have h1 : EvalsToInTime h6TM.step
        ⟨some .toOut, v, mkStk [] (b :: ys) zs⟩
        (some ⟨some .toOut, (some b, v.2), mkStk [] ys (b :: zs)⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have ht := EvalsToInTime.trans h6TM.step 1 (ys.length + 1) _ _ _ h1 (ih (some b, v.2) (b :: zs))
    exact ⟨⟨ht.steps, by simpa [List.reverse_cons, List.append_assoc] using ht.evals_in_steps⟩,
      by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

def toTmp_loop (v : H6σ) (xs ys : List Bool) :
    EvalsToInTime h6TM.step
      ⟨some .toTmp, v, mkStk xs ys []⟩
      (some ⟨some .toOut, (none, v.2), mkStk [] (xs.reverse ++ ys) []⟩)
      (xs.length + 1) := by
  induction xs generalizing v ys with
  | nil =>
    have hstep : h6TM.step ⟨some .toTmp, v, mkStk [] ys []⟩ =
        some ⟨some .toOut, (none, v.2), mkStk [] (([] : List Bool).reverse ++ ys) []⟩ := by
      simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, Option.isNone_none, cond_true, List.reverse_nil, List.nil_append]
      erw [mkStk_update_0]; rfl
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b xs ih =>
    have hstep : h6TM.step ⟨some .toTmp, v, mkStk (b :: xs) ys []⟩ =
        some ⟨some .toTmp, (some b, v.2), mkStk xs (b :: ys) []⟩ := by
      simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isNone_some, cond_false, Option.getD_some]
      erw [mkStk_update_0, mkStk_update_1]; rfl
    have h1 : EvalsToInTime h6TM.step
        ⟨some .toTmp, v, mkStk (b :: xs) ys []⟩
        (some ⟨some .toTmp, (some b, v.2), mkStk xs (b :: ys) []⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have ht := EvalsToInTime.trans h6TM.step 1 (xs.length + 1) _ _ _ h1 (ih (some b, v.2) (b :: ys))
    exact ⟨⟨ht.steps, by simpa [List.reverse_cons, List.append_assoc] using ht.evals_in_steps⟩,
      by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

def toTmp_to_halt (v : H6σ) (xs ys : List Bool) :
    EvalsToInTime h6TM.step
      ⟨some .toTmp, v, mkStk xs ys []⟩
      (some ⟨none, h6Initσ, mkStk [] [] (true :: (ys.reverse ++ xs))⟩)
      (xs.length + (xs.length + ys.length) + 2) := by
  have h1 := toTmp_loop v xs ys
  have h2 := toOut_loop (none, v.2) (xs.reverse ++ ys) []
  have ht := EvalsToInTime.trans h6TM.step _ _ _ _ _ h1 h2
  refine ⟨⟨ht.steps, ?_⟩, ?_⟩
  · simpa [List.reverse_append, List.reverse_reverse, List.append_nil] using ht.evals_in_steps
  · dsimp only
    have := ht.steps_le_m
    simp only [List.length_append, List.length_reverse] at this
    omega

def step1 {c c' : h6TM.Cfg} (h : h6TM.step c = some c') :
    EvalsToInTime h6TM.step c (some c') 1 :=
  ⟨⟨1, by rw [Function.iterate_one]; exact h⟩, le_refl _⟩

lemma step_readPre_match (i : Fin 14) (v : H6σ) (xs ys : List Bool) :
    h6TM.step ⟨some (.readPre i), v, mkStk (preBit i :: xs) ys []⟩ =
      some ⟨some (nextPreLabel i), (some (preBit i), v.2), mkStk xs (preBit i :: ys) []⟩ := by
  simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
    List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
  erw [mkStk_update_0, mkStk_update_1]; rfl

lemma step_readPre_nil (i : Fin 14) (v : H6σ) (ys : List Bool) :
    h6TM.step ⟨some (.readPre i), v, mkStk [] ys []⟩ =
      some ⟨some .toOut, (none, v.2), mkStk [] ys []⟩ := by
  have hne : ((none : Option Bool) == some (preBit i)) = false := rfl
  simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
    List.head?_nil, List.tail_nil, hne, cond_false, Option.isNone_none, cond_true]
  erw [mkStk_update_0]; rfl

lemma step_readPre_mismatch (i : Fin 14) (v : H6σ) (b : Bool) (hb : b ≠ preBit i) (xs ys : List Bool) :
    h6TM.step ⟨some (.readPre i), v, mkStk (b :: xs) ys []⟩ =
      some ⟨some .toTmp, (some b, v.2), mkStk xs (b :: ys) []⟩ := by
  have hbeq : ((some b : Option Bool) == some (preBit i)) = false := by
    simp [hb]
  simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
    List.head?_cons, List.tail_cons, hbeq, cond_false, Option.isNone_some, Option.getD_some]
  erw [mkStk_update_0, mkStk_update_1]; rfl

lemma step_readBit_cons (i : Fin 36) (v : H6σ) (b : Bool) (xs ys : List Bool) :
    h6TM.step ⟨some (.readBit i), v, mkStk (b :: xs) ys []⟩ =
      some ⟨some (nextBitLabel i), (some b, fun j => if j = i then b else v.2 j),
        mkStk xs (b :: ys) []⟩ := by
  simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
    List.head?_cons, List.tail_cons, Option.isNone_some, cond_false, Option.getD_some]
  erw [mkStk_update_0, mkStk_update_1]; rfl

lemma step_readBit_nil (i : Fin 36) (v : H6σ) (ys : List Bool) :
    h6TM.step ⟨some (.readBit i), v, mkStk [] ys []⟩ =
      some ⟨some .toOut, (none, fun j => if j = i then false else v.2 j), mkStk [] ys []⟩ := by
  simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
    List.head?_nil, List.tail_nil, Option.isNone_none, cond_true, Option.getD_none]
  erw [mkStk_update_0]; rfl

lemma step_checkEnd_nil (v : H6σ) (ys : List Bool) :
    h6TM.step ⟨some .checkEnd, v, mkStk [] ys []⟩ =
      some ⟨some .clearTmp, (none, v.2), mkStk [] ys []⟩ := by
  simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
    List.head?_nil, Option.isNone_none, cond_true]
  rfl

lemma step_checkEnd_cons (v : H6σ) (b : Bool) (xs ys : List Bool) :
    h6TM.step ⟨some .checkEnd, v, mkStk (b :: xs) ys []⟩ =
      some ⟨some .toTmp, (some b, v.2), mkStk (b :: xs) ys []⟩ := by
  simp only [FinTM2.step, TM2.step, h6TM, h6Prog, TM2.stepAux, mkStk,
    List.head?_cons, Option.isNone_some, cond_false]
  rfl

lemma step_emit (v : H6σ) :
    h6TM.step ⟨some .emit, v, mkStk [] [] []⟩ =
      some ⟨none, h6Initσ, mkStk [] [] (outList6 v.2)⟩ := by
  simp only [FinTM2.step, TM2.step, h6TM, h6Prog]
  have hdrop : (outList6 v.2).drop 146 = [] := by
    rw [List.drop_eq_nil_of_le (by rw [outList6_length])]
  exact congrArg some (stepAux_pushRevAux_le 146 (le_refl 146) v [] hdrop)

def evalsFromCheckEnd (v : H6σ) (xs ys : List Bool) (hv : ys.length = 50) :
    EvalsToInTime h6TM.step
      ⟨some .checkEnd, v, mkStk xs ys []⟩
      (some ⟨none, h6Initσ, mkStk [] []
        (match xs with | [] => outList6 v.2 | _ :: _ => true :: (ys.reverse ++ xs))⟩)
      (2 * (ys.length + xs.length) + 60) := by
  cases xs with
  | nil =>
    have h1 := step1 (step_checkEnd_nil v ys)
    have h2 := clearTmp_loop (none, v.2) ys
    have h3 := step1 (step_emit (none, v.2))
    have h12 := EvalsToInTime.trans h6TM.step _ _ _ _ _ h1 h2
    have h123 := EvalsToInTime.trans h6TM.step _ _ _ _ _ h12 h3
    exact ⟨h123.toEvalsTo, by have := h123.steps_le_m; simp at *; omega⟩
  | cons b xs =>
    have h1 := step1 (step_checkEnd_cons v b xs ys)
    have h2 := toTmp_to_halt (some b, v.2) (b :: xs) ys
    have h12 := EvalsToInTime.trans h6TM.step _ _ _ _ _ h1 h2
    exact ⟨h12.toEvalsTo, by have := h12.steps_le_m; simp at *; omega⟩

lemma readBitLabel_zero : readBitLabel 0 = .checkEnd := rfl

lemma readBitLabel_succ (k : ℕ) (hk : k < 36) :
    readBitLabel (k + 1) = .readBit ⟨36 - (k + 1), by omega⟩ := by
  unfold readBitLabel
  have hlt : 36 - (k + 1) < 36 := by omega
  rw [dif_pos hlt]

lemma nextBitLabel_eq (k : ℕ) (hk : k < 36) :
    nextBitLabel ⟨36 - (k + 1), by omega⟩ = readBitLabel k := by
  unfold nextBitLabel readBitLabel
  dsimp only
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega)

def evalsFromReadBit (k : ℕ) (hk : k ≤ 36) :
    ∀ (v : H6σ) (xs ys : List Bool),
      ys.length = 14 + (36 - k) →
      EvalsToInTime h6TM.step
        ⟨some (readBitLabel k), v, mkStk xs ys []⟩
        (some ⟨none, h6Initσ, mkStk [] []
          (if xs.length = k then
             outList6 (fun j : Fin 36 => if j.1 < 36 - k then v.2 j else xs.getD (j.1 - (36 - k)) false)
           else true :: (ys.reverse ++ xs))⟩)
        (2 * (ys.length + xs.length) + 60 + k) := by
  induction k with
  | zero =>
    intro v xs ys hys
    rw [readBitLabel_zero]
    have he := evalsFromCheckEnd v xs ys (by omega)
    cases xs with
    | nil =>
      refine ⟨⟨he.steps, ?_⟩, by have := he.steps_le_m; omega⟩
      have hfn : (fun j : Fin 36 => if j.1 < 36 - 0 then v.2 j else ([] : List Bool).getD (j.1 - (36 - 0)) false) = v.2 := by
        funext j; simp [j.2]
      have hout : outList6 v.2 =
          (if ([] : List Bool).length = 0 then
            outList6 (fun j : Fin 36 => if j.1 < 36 - 0 then v.2 j else ([] : List Bool).getD (j.1 - (36 - 0)) false)
          else true :: (ys.reverse ++ [])) := by
        rw [if_pos List.length_nil, hfn]
      exact he.evals_in_steps.trans
        (congrArg (fun out => some (⟨none, h6Initσ, mkStk [] [] out⟩ : h6TM.Cfg)) hout)
    | cons b xs =>
      refine ⟨⟨he.steps, ?_⟩, by have := he.steps_le_m; omega⟩
      have hout : true :: (ys.reverse ++ b :: xs) =
          (if (b :: xs).length = 0 then
            outList6 (fun j : Fin 36 => if j.1 < 36 - 0 then v.2 j else (b :: xs).getD (j.1 - (36 - 0)) false)
          else true :: (ys.reverse ++ b :: xs)) := by
        rw [if_neg (by simp)]
      exact he.evals_in_steps.trans
        (congrArg (fun out => some (⟨none, h6Initσ, mkStk [] [] out⟩ : h6TM.Cfg)) hout)
  | succ k ih =>
    intro v xs ys hys
    have hlt : 36 - (k + 1) < 36 := by omega
    let idx : Fin 36 := ⟨36 - (k + 1), hlt⟩
    rw [readBitLabel_succ k (by omega)]
    cases xs with
    | nil =>
      have h1 := step1 (step_readBit_nil idx v ys)
      have h2 := toOut_loop (none, fun j => if j = idx then false else v.2 j) ys []
      have ht := EvalsToInTime.trans h6TM.step _ _ _ _ _ h1 h2
      refine ⟨⟨ht.steps, ?_⟩, by have := ht.steps_le_m; simp at *; omega⟩
      have hout : true :: (ys.reverse ++ []) =
          (if ([] : List Bool).length = k + 1 then
            outList6 (fun j : Fin 36 => if j.1 < 36 - (k + 1) then v.2 j else ([] : List Bool).getD (j.1 - (36 - (k + 1))) false)
          else true :: (ys.reverse ++ [])) := by
        rw [if_neg (by simp)]
      exact ht.evals_in_steps.trans
        (congrArg (fun out => some (⟨none, h6Initσ, mkStk [] [] out⟩ : h6TM.Cfg)) hout)
    | cons b xs =>
      have h1 := step1 (step_readBit_cons idx v b xs ys)
      rw [nextBitLabel_eq k (by omega)] at h1
      let v' : H6σ := (some b, fun j => if j = idx then b else v.2 j)
      have h2 := ih (by omega) v' xs (b :: ys) (by simp; omega)
      have ht := EvalsToInTime.trans h6TM.step _ _ _ _ _ h1 h2
      refine ⟨⟨ht.steps, ?_⟩, ?_⟩
      · have hfn : (fun j : Fin 36 => if j.1 < 36 - k then v'.2 j else xs.getD (j.1 - (36 - k)) false) =
            (fun j : Fin 36 => if j.1 < 36 - (k + 1) then v.2 j else (b :: xs).getD (j.1 - (36 - (k + 1))) false) := by
          funext j
          by_cases h1j : j.1 < 36 - (k + 1)
          · have h2j : j.1 < 36 - k := by omega
            have hne : j ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
            rw [if_pos h2j, if_pos h1j]
            dsimp only [v']
            rw [if_neg hne]
          · by_cases h2j : j.1 = 36 - (k + 1)
            · have heq : j = idx := Fin.ext h2j
              have h3j : j.1 < 36 - k := by omega
              have hsub : j.1 - (36 - (k + 1)) = 0 := by omega
              rw [if_pos h3j, if_neg h1j, hsub]
              dsimp only [v']
              rw [if_pos heq]
              rfl
            · have h3j : ¬ j.1 < 36 - k := by omega
              have hsub : j.1 - (36 - (k + 1)) = (j.1 - (36 - k)) + 1 := by omega
              rw [if_neg h3j, if_neg h1j, hsub]
              rfl
        have hout :
            (if xs.length = k then
              outList6 (fun j : Fin 36 => if j.1 < 36 - k then v'.2 j else xs.getD (j.1 - (36 - k)) false)
            else true :: ((b :: ys).reverse ++ xs)) =
            (if (b :: xs).length = k + 1 then
              outList6 (fun j : Fin 36 => if j.1 < 36 - (k + 1) then v.2 j else (b :: xs).getD (j.1 - (36 - (k + 1))) false)
            else true :: (ys.reverse ++ b :: xs)) := by
          have hlen : (b :: xs).length = k + 1 ↔ xs.length = k := by simp
          by_cases hx : xs.length = k
          · rw [if_pos hx, if_pos (hlen.mpr hx), hfn]
          · rw [if_neg hx, if_neg (fun h => hx (hlen.mp h)), List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ht.evals_in_steps.trans
          (congrArg (fun out => some (⟨none, h6Initσ, mkStk [] [] out⟩ : h6TM.Cfg)) hout)
      · have := ht.steps_le_m
        simp only [List.length_cons] at this ⊢
        omega

lemma readPreLabel_zero : readPreLabel 0 = .readBit 0 := rfl

lemma readPreLabel_succ (k : ℕ) (hk : k < 14) :
    readPreLabel (k + 1) = .readPre ⟨14 - (k + 1), by omega⟩ := by
  unfold readPreLabel
  have hlt : 14 - (k + 1) < 14 := by omega
  rw [dif_pos hlt]

lemma nextPreLabel_eq (k : ℕ) (hk : k < 14) :
    nextPreLabel ⟨14 - (k + 1), by omega⟩ = readPreLabel k := by
  unfold nextPreLabel readPreLabel
  dsimp only
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega)

def evalsFromReadPre (k : ℕ) (hk : k ≤ 14) :
    ∀ (v : H6σ) (xs ys : List Bool),
      ys.length = 14 - k →
      EvalsToInTime h6TM.step
        ⟨some (readPreLabel k), v, mkStk xs ys []⟩
        (some ⟨none, h6Initσ, mkStk [] []
          (if xs.take k == preSuffix k && xs.length == k + 36 then
             outList6 (listToBits36 (xs.drop k))
           else true :: (ys.reverse ++ xs))⟩)
        (2 * (ys.length + xs.length) + 96 + k) := by
  induction k with
  | zero =>
    intro v xs ys hys
    rw [readPreLabel_zero]
    have he := evalsFromReadBit 36 (le_refl 36) v xs ys (by omega)
    have hlbl : readBitLabel 36 = .readBit 0 := rfl
    rw [hlbl] at he
    refine ⟨⟨he.steps, ?_⟩, by have := he.steps_le_m; omega⟩
    have hcond : (xs.take 0 == preSuffix 0 && xs.length == 0 + 36) = true ↔ xs.length = 36 := by
      simp [preSuffix_zero]
    have hfn : (fun j : Fin 36 => if j.1 < 36 - 36 then v.2 j else xs.getD (j.1 - (36 - 36)) false) =
        listToBits36 (xs.drop 0) := by
      funext j; simp [listToBits36]
    have hout :
        (if xs.length = 36 then
           outList6 (fun j : Fin 36 => if j.1 < 36 - 36 then v.2 j else xs.getD (j.1 - (36 - 36)) false)
         else true :: (ys.reverse ++ xs)) =
        (if xs.take 0 == preSuffix 0 && xs.length == 0 + 36 then
           outList6 (listToBits36 (xs.drop 0))
         else true :: (ys.reverse ++ xs)) := by
      by_cases hx : xs.length = 36
      · rw [if_pos hx, if_pos (hcond.mpr hx), hfn]
      · rw [if_neg hx, if_neg (fun h => hx (hcond.mp h))]
    exact he.evals_in_steps.trans
      (congrArg (fun out => some (⟨none, h6Initσ, mkStk [] [] out⟩ : h6TM.Cfg)) hout)
  | succ k ih =>
    intro v xs ys hys
    have hlt : 14 - (k + 1) < 14 := by omega
    let idx : Fin 14 := ⟨14 - (k + 1), hlt⟩
    rw [readPreLabel_succ k (by omega)]
    have hps := preSuffix_succ k (by omega)
    cases xs with
    | nil =>
      have h1 := step1 (step_readPre_nil idx v ys)
      have h2 := toOut_loop (none, v.2) ys []
      have ht := EvalsToInTime.trans h6TM.step _ _ _ _ _ h1 h2
      have hno : (([] : List Bool).take (k + 1) == preSuffix (k + 1) && ([] : List Bool).length == k + 1 + 36) = false := by
        rw [hps]; simp
      refine ⟨⟨ht.steps, ?_⟩, by have := ht.steps_le_m; simp at *; omega⟩
      have hout : true :: (ys.reverse ++ []) =
          (if ([] : List Bool).take (k + 1) == preSuffix (k + 1) && ([] : List Bool).length == k + 1 + 36 then
             outList6 (listToBits36 (([] : List Bool).drop (k + 1)))
           else true :: (ys.reverse ++ [])) := by
        rw [hno]; rfl
      exact ht.evals_in_steps.trans
        (congrArg (fun out => some (⟨none, h6Initσ, mkStk [] [] out⟩ : h6TM.Cfg)) hout)
    | cons b xs =>
      by_cases hb : b = preBit idx
      · subst hb
        have h1 := step1 (step_readPre_match idx v xs ys)
        rw [nextPreLabel_eq k (by omega)] at h1
        have h2 := ih (by omega) (some (preBit idx), v.2) xs (preBit idx :: ys) (by simp; omega)
        have ht := EvalsToInTime.trans h6TM.step _ _ _ _ _ h1 h2
        refine ⟨⟨ht.steps, ?_⟩, ?_⟩
        · have hcond : ((preBit idx :: xs).take (k + 1) == preSuffix (k + 1) && (preBit idx :: xs).length == k + 1 + 36) =
              (xs.take k == preSuffix k && xs.length == k + 36) := by
            rw [hps]
            simp only [List.take_succ_cons, List.length_cons, idx]
            have hlen : (xs.length + 1 == k + 1 + 36) = (xs.length == k + 36) := by
              by_cases h : xs.length = k + 36
              · rw [h]; simp
              · have h1 : xs.length + 1 ≠ k + 1 + 36 := by omega
                have hb1 : (xs.length + 1 == k + 1 + 36) = false := beq_false_of_ne h1
                have hb2 : (xs.length == k + 36) = false := beq_false_of_ne h
                rw [hb1, hb2]
            simp only [hlen]
            have hhd : ((preBit idx :: List.take k xs) == (preBit idx :: preSuffix k)) =
                (List.take k xs == preSuffix k) := by
              simp
            rw [hhd]
          have hout :
              (if (List.take k xs == preSuffix k && xs.length == k + 36) = true then
                outList6 (listToBits36 (List.drop k xs))
              else true :: ((preBit idx :: ys).reverse ++ xs)) =
              (if (List.take (k + 1) (preBit idx :: xs) == preSuffix (k + 1) && (preBit idx :: xs).length == k + 1 + 36) = true then
                outList6 (listToBits36 (List.drop (k + 1) (preBit idx :: xs)))
              else true :: (ys.reverse ++ preBit idx :: xs)) := by
            rw [hcond, List.drop_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ht.evals_in_steps.trans
            (congrArg (fun out => some (⟨none, h6Initσ, mkStk [] [] out⟩ : h6TM.Cfg)) hout)
        · have := ht.steps_le_m
          simp only [List.length_cons] at this ⊢
          omega
      · have h1 := step1 (step_readPre_mismatch idx v b hb xs ys)
        have h2 := toTmp_to_halt (some b, v.2) xs (b :: ys)
        have ht := EvalsToInTime.trans h6TM.step _ _ _ _ _ h1 h2
        have hno : ((b :: xs).take (k + 1) == preSuffix (k + 1) && (b :: xs).length == k + 1 + 36) = false := by
          rw [hps, List.take_succ_cons]
          have hne : (b :: xs.take k) ≠ (preBit idx :: preSuffix k) := fun h => by
            injection h with hhead _; exact hb hhead
          have hbf : ((b :: xs.take k) == (preBit idx :: preSuffix k)) = false := beq_false_of_ne hne
          rw [hbf]; rfl
        refine ⟨⟨ht.steps, ?_⟩, ?_⟩
        · have hout : true :: ((b :: ys).reverse ++ xs) =
              (if (List.take (k + 1) (b :: xs) == preSuffix (k + 1) && (b :: xs).length == k + 1 + 36) = true then
                outList6 (listToBits36 (List.drop (k + 1) (b :: xs)))
              else true :: (ys.reverse ++ b :: xs)) := by
            rw [hno]
            simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ht.evals_in_steps.trans
            (congrArg (fun out => some (⟨none, h6Initσ, mkStk [] [] out⟩ : h6TM.Cfg)) hout)
        · have := ht.steps_le_m
          simp only [List.length_cons] at this ⊢
          omega

theorem h6_tm2 : Nonempty (TM2ComputableInPolyTime id id h6) := by
  refine ⟨{
    tm := h6TM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 120
    outputsFun := fun s => ?_
  }⟩
  have he := evalsFromReadPre 14 (le_refl 14) h6Initσ s [] rfl
  have hlbl : readPreLabel 14 = .readPre 0 := rfl
  rw [hlbl] at he
  have hmap1 : List.map (Equiv.refl Bool).invFun s = s := List.map_id' s
  have hmap2 : List.map (Equiv.refl Bool).invFun (h6 s) = h6 s := List.map_id' (h6 s)
  have hinit : initList h6TM (List.map (Equiv.refl Bool).invFun s) =
      ⟨some (.readPre 0), h6Initσ, mkStk s [] []⟩ := by
    erw [hmap1]; exact initList_h6TM s
  have hhalt : haltList h6TM (List.map (Equiv.refl Bool).invFun (h6 s)) =
      ⟨none, h6Initσ, mkStk [] [] (h6 s)⟩ := by
    erw [hmap2]; exact haltList_h6TM (h6 s)
  have hout : (if s.take 14 == preSuffix 14 && s.length == 14 + 36 then
      outList6 (listToBits36 (s.drop 14)) else true :: (([] : List Bool).reverse ++ s)) = h6 s := by
    rfl
  rw [hout] at he
  change EvalsToInTime h6TM.step (initList h6TM (List.map (Equiv.refl Bool).invFun s))
    (some (haltList h6TM (List.map (Equiv.refl Bool).invFun (h6 s)))) _
  rw [hinit, hhalt]
  refine ⟨he.toEvalsTo, ?_⟩
  have := he.steps_le_m
  simp only [id_eq, List.length_nil, zero_add, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at this ⊢
  omega

end H6Machine

lemma encode_m6 (A : Fin 6 → Fin 6 → Bool) :
    h6 (encode A) = false :: encode (binMat 10 (permRec A + 1)) := by
  let tail : List Bool :=
    [A 0 0, A 0 1, A 0 2, A 0 3, A 0 4, A 0 5,
     A 1 0, A 1 1, A 1 2, A 1 3, A 1 4, A 1 5,
     A 2 0, A 2 1, A 2 2, A 2 3, A 2 4, A 2 5,
     A 3 0, A 3 1, A 3 2, A 3 3, A 3 4, A 3 5,
     A 4 0, A 4 1, A 4 2, A 4 3, A 4 4, A 4 5,
     A 5 0, A 5 1, A 5 2, A 5 3, A 5 4, A 5 5]
  have henc : encode A = preSuffix 14 ++ tail := by
    rw [preSuffix_fourteen]
    simp [encode, List.ofFn_succ, tail]
  have hplen : (preSuffix 14).length = 14 := by rw [preSuffix_fourteen]; rfl
  have htlen : tail.length = 36 := rfl
  have htake : (encode A).take 14 = preSuffix 14 := by
    rw [henc, List.take_left' hplen]
  have hlen : (encode A).length = 50 := by
    rw [henc, List.length_append, hplen, htlen]
  have hdrop : (encode A).drop 14 = tail := by
    rw [henc, List.drop_left' hplen]
  have hmat : bitsToMat6 (listToBits36 tail) = A := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  unfold h6
  rw [htake, hlen, hdrop]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, outList6, hmat]

lemma encode_m7 {m : ℕ} (hm : 7 ≤ m) (A : Fin m → Fin m → Bool) :
    h6 (encode A) = true :: encode A := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  have hrep : List.replicate (k + 7) true =
      true :: true :: true :: true :: true :: true :: true :: List.replicate k true := by
    simp [List.replicate_succ]
  have hne : (encode A).take 14 ≠ preSuffix 14 := by
    intro h
    rw [preSuffix_fourteen] at h
    simp [encode, hrep] at h
  unfold h6
  have hbeq : ((encode A).take 14 == preSuffix 14) = false := by
    simp [hne]
  simp [hbeq]

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  refine ⟨OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.h6,
    OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.h6_tm2, ?_⟩
  intro m A hm6 _hdiag _hm2
  by_cases h6eq : m = 6
  · subst h6eq
    left
    refine ⟨rfl, 11, 11, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.binMat 10
      (OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.permRec A + 1), ?_, ?_⟩
    · exact OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.encode_m6 A
    · have hle : OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.permRec A ≤ Nat.factorial 6 :=
        OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.permRec_le_factorial A
      have hlt : OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.permRec A + 1 < 2 ^ 10 := by
        have hf : Nat.factorial 6 = 720 := by decide
        omega
      rw [OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.matchings_binMat 10 _ hlt,
        OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.matchings_eq_permRec]
  · right
    have hm7 : 7 ≤ m := by omega
    exact ⟨hm7, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.encode_m7 hm7 A⟩
