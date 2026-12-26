import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

open Finset
open scoped Classical

private abbrev Mat (s b : ℕ) :=
  Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ

private def IsU (s b : ℕ) (A : Mat s b) : Prop :=
  (∀ i j : Fin (s + 1), ∀ p q : Fin b, j < i → A (i, p) (j, q) = 0) ∧
  (∀ i : Fin (s + 1), ∀ p q : Fin b, A (i, p) (i, q) = if p = q then 1 else 0)

private def IsInt {s b : ℕ} (A : Mat s b) : Prop :=
  ∀ u v, ∃ z : ℤ, A u v = (z : ℝ)

private theorem isU_one (s b : ℕ) : IsU s b 1 := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
    simp [Matrix.one_apply, hne]
  · intro i p q
    simp [Matrix.one_apply]

private theorem isInt_one (s b : ℕ) : IsInt (1 : Mat s b) := by
  intro u v
  by_cases h : u = v
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Matrix.one_apply, h]⟩

private theorem isInt_add {s b : ℕ} {A B : Mat s b} (hA : IsInt A) (hB : IsInt B) :
    IsInt (A + B) := by
  intro u v
  obtain ⟨za, hza⟩ := hA u v
  obtain ⟨zb, hzb⟩ := hB u v
  exact ⟨za + zb, by simp [Matrix.add_apply, hza, hzb]⟩

private theorem isInt_sub {s b : ℕ} {A B : Mat s b} (hA : IsInt A) (hB : IsInt B) :
    IsInt (A - B) := by
  intro u v
  obtain ⟨za, hza⟩ := hA u v
  obtain ⟨zb, hzb⟩ := hB u v
  exact ⟨za - zb, by simp [Matrix.sub_apply, hza, hzb]⟩

private theorem isInt_neg {s b : ℕ} {A : Mat s b} (hA : IsInt A) : IsInt (-A) := by
  intro u v
  obtain ⟨z, hz⟩ := hA u v
  exact ⟨-z, by simp [hz]⟩

private theorem isInt_mul {s b : ℕ} {A B : Mat s b} (hA : IsInt A) (hB : IsInt B) :
    IsInt (A * B) := by
  intro u v
  rw [Matrix.mul_apply]
  choose za hza using fun k => hA u k
  choose zb hzb using fun k => hB k v
  refine ⟨∑ k, za k * zb k, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hza k, hzb k]

private theorem isInt_pow {s b : ℕ} {A : Mat s b} (hA : IsInt A) (m : ℕ) : IsInt (A ^ m) := by
  induction m with
  | zero => simpa using isInt_one s b
  | succ m ih => rw [pow_succ]; exact isInt_mul ih hA

private theorem isU_mul {s b : ℕ} {A B : Mat s b} (hA : IsU s b A) (hB : IsU s b B) :
    IsU s b (A * B) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro t _
    by_cases hki : k < i
    · rw [hA.1 i k p t hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [hB.1 k j t q hjk, mul_zero]
  · intro i p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · calc ∑ t : Fin b, A (i, p) (i, t) * B (i, t) (i, q)
          = ∑ t : Fin b, (if p = t then (1 : ℝ) else 0) * (if t = q then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun t _ => by rw [hA.2 i p t, hB.2 i t q]
        _ = ∑ t : Fin b, (if t = p then (if t = q then (1 : ℝ) else 0) else 0) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases htp : t = p
              · subst htp; simp
              · have hpt : p ≠ t := Ne.symm htp
                simp [htp, hpt]
        _ = if p = q then 1 else 0 := by simp
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro t _
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.1 i k p t hlt, zero_mul]
      · rw [hB.1 k i t q hgt, mul_zero]
    · intro hi; exact (hi (mem_univ i)).elim

private theorem strictly_upper_pow_zero {s b : ℕ} {N : Mat s b}
    (hN : ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val ≤ i.val → N (i, p) (j, q) = 0) :
    ∀ m : ℕ, ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val < i.val + m → (N ^ m) (i, p) (j, q) = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j p q hlt
    have hne : (i, p) ≠ (j, q) := by
      intro h
      have h1 : i.val = j.val := congrArg (fun x => x.1.val) h
      omega
    simp [Matrix.one_apply, hne]
  | succ m ih =>
    intro i j p q hlt
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro t _
    by_cases hk : k.val < i.val + m
    · rw [ih i k p t hk, zero_mul]
    · have hjk : j.val ≤ k.val := by omega
      rw [hN k j t q hjk, mul_zero]

private theorem sub_one_strictly_upper {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val ≤ i.val → (A - 1) (i, p) (j, q) = 0 := by
  intro i j p q hle
  rw [Matrix.sub_apply]
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hlt (congrArg (fun x => x.1.val) h).symm
    rw [hA.1 i j p q hlt, Matrix.one_apply_ne hne, sub_zero]
  · have hij : i = j := Fin.ext heq.symm
    subst hij
    rw [hA.2 i p q]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Matrix.one_apply, hpq]

private theorem sub_one_pow_succ_eq_zero {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    (A - 1) ^ (s + 1) = 0 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  exact strictly_upper_pow_zero (sub_one_strictly_upper hA) (s + 1) i j p q (by omega)

private def unitriInv {s b : ℕ} (A : Mat s b) : Mat s b :=
  ∑ m ∈ range (s + 1), (-(A - 1)) ^ m

private theorem unitriInv_mul_cancel {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    A * unitriInv A = 1 := by
  set N : Mat s b := -(A - 1)
  have hAeq : A = 1 - N := by dsimp [N]; abel
  have htele : ∀ n : ℕ, (1 - N) * (∑ m ∈ range n, N ^ m) = 1 - N ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hNpow : N ^ (s + 1) = 0 := by
    dsimp [N]
    rw [neg_pow, sub_one_pow_succ_eq_zero hA, mul_zero]
  dsimp only [unitriInv]
  change A * (∑ m ∈ range (s + 1), N ^ m) = 1
  rw [hAeq, htele (s + 1), hNpow, sub_zero]

private theorem mul_unitriInv_cancel {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    unitriInv A * A = 1 := by
  set N : Mat s b := -(A - 1)
  have hAeq : A = 1 - N := by dsimp [N]; abel
  have htele : ∀ n : ℕ, (∑ m ∈ range n, N ^ m) * (1 - N) = 1 - N ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  have hNpow : N ^ (s + 1) = 0 := by
    dsimp [N]
    rw [neg_pow, sub_one_pow_succ_eq_zero hA, mul_zero]
  dsimp only [unitriInv]
  change (∑ m ∈ range (s + 1), N ^ m) * A = 1
  rw [hAeq, htele (s + 1), hNpow, sub_zero]

private theorem isU_unitriInv {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    IsU s b (unitriInv A) := by
  have hN : ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val ≤ i.val → (-(A - 1)) (i, p) (j, q) = 0 := by
    intro i j p q hle
    simp [sub_one_strictly_upper hA i j p q hle]
  have hpow : ∀ m : ℕ, 1 ≤ m → ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val ≤ i.val →
      ((-(A - 1)) ^ m) (i, p) (j, q) = 0 := by
    intro m hm i j p q hle
    exact strictly_upper_pow_zero hN m i j p q (by omega)
  have hsplit : unitriInv A = 1 + ∑ m ∈ range s, (-(A - 1)) ^ (m + 1) := by
    dsimp [unitriInv]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    rw [Matrix.add_apply, Matrix.sum_apply, (isU_one s b).1 i j p q hji, zero_add]
    exact Finset.sum_eq_zero fun m _ => hpow (m + 1) (by omega) i j p q (le_of_lt hji)
  · intro i p q
    rw [Matrix.add_apply, Matrix.sum_apply, (isU_one s b).2 i p q]
    have hzero : (∑ m ∈ range s, ((-(A - 1)) ^ (m + 1)) (i, p) (i, q)) = 0 :=
      Finset.sum_eq_zero fun m _ => hpow (m + 1) (by omega) i i p q le_rfl
    rw [hzero, add_zero]

private theorem isInt_unitriInv {s b : ℕ} {A : Mat s b} (hA : IsInt A) :
    IsInt (unitriInv A) := by
  dsimp [unitriInv]
  have hN : IsInt (-(A - 1)) := isInt_neg (isInt_sub hA (isInt_one s b))
  intro u v
  rw [Matrix.sum_apply]
  choose z hz using fun m => isInt_pow hN m u v
  refine ⟨∑ m ∈ range (s + 1), z m, ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun m _ => hz m

private theorem unitriInv_one (s b : ℕ) : unitriInv (1 : Mat s b) = 1 := by
  have h := unitriInv_mul_cancel (isU_one s b)
  simpa using h

private theorem unitriInv_unitriInv {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    unitriInv (unitriInv A) = A := by
  calc unitriInv (unitriInv A)
      = unitriInv (unitriInv A) * (unitriInv A * A) := by rw [mul_unitriInv_cancel hA, mul_one]
    _ = (unitriInv (unitriInv A) * unitriInv A) * A := (Matrix.mul_assoc ..).symm
    _ = 1 * A := by rw [mul_unitriInv_cancel (isU_unitriInv hA)]
    _ = A := one_mul A

private theorem unitriInv_mul {s b : ℕ} {A B : Mat s b} (hA : IsU s b A) (hB : IsU s b B) :
    unitriInv (A * B) = unitriInv B * unitriInv A := by
  calc unitriInv (A * B)
      = unitriInv (A * B) * ((A * B) * (unitriInv B * unitriInv A)) := by
          have h1 : (A * B) * (unitriInv B * unitriInv A) = 1 := by
            calc (A * B) * (unitriInv B * unitriInv A)
                = A * (B * unitriInv B) * unitriInv A := by simp [Matrix.mul_assoc]
              _ = A * 1 * unitriInv A := by rw [unitriInv_mul_cancel hB]
              _ = 1 := by rw [mul_one, unitriInv_mul_cancel hA]
          rw [h1, mul_one]
    _ = (unitriInv (A * B) * (A * B)) * (unitriInv B * unitriInv A) := (Matrix.mul_assoc ..).symm
    _ = 1 * (unitriInv B * unitriInv A) := by rw [mul_unitriInv_cancel (isU_mul hA hB)]
    _ = unitriInv B * unitriInv A := one_mul _

private noncomputable def matNorm {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) : ℝ :=
  let u0 : (Fin (s + 1) × Fin b) × (Fin (s + 1) × Fin b) :=
    ((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩))
  Finset.univ.sup' ⟨u0, mem_univ u0⟩ (fun p => |A p.1 p.2|)

private theorem abs_le_matNorm {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b)
    (u v : Fin (s + 1) × Fin b) : |A u v| ≤ matNorm hb A :=
  Finset.le_sup' (f := fun p : (Fin (s + 1) × Fin b) × (Fin (s + 1) × Fin b) => |A p.1 p.2|)
    (mem_univ (u, v))

private theorem matNorm_nonneg {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) : 0 ≤ matNorm hb A :=
  (abs_nonneg _).trans (abs_le_matNorm hb A (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩))

private theorem matNorm_le_iff {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) {c : ℝ} :
    matNorm hb A ≤ c ↔ ∀ u v, |A u v| ≤ c := by
  constructor
  · intro h u v; exact (abs_le_matNorm hb A u v).trans h
  · intro h
    dsimp [matNorm]
    exact Finset.sup'_le _ _ fun p _ => h p.1 p.2

private theorem matNorm_zero {s b : ℕ} (hb : 1 ≤ b) : matNorm hb (0 : Mat s b) = 0 :=
  le_antisymm ((matNorm_le_iff hb 0).mpr fun _ _ => by simp) (matNorm_nonneg hb 0)

private theorem matNorm_neg {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) : matNorm hb (-A) = matNorm hb A := by
  apply le_antisymm
  · exact (matNorm_le_iff hb (-A)).mpr fun u v => by simpa using abs_le_matNorm hb A u v
  · exact (matNorm_le_iff hb A).mpr fun u v => by simpa using abs_le_matNorm hb (-A) u v

private theorem matNorm_add_le {s b : ℕ} (hb : 1 ≤ b) (A B : Mat s b) :
    matNorm hb (A + B) ≤ matNorm hb A + matNorm hb B := by
  rw [matNorm_le_iff]
  intro u v
  rw [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (abs_le_matNorm hb A u v) (abs_le_matNorm hb B u v))

private theorem matNorm_sum_le {s b : ℕ} (hb : 1 ≤ b) {ι : Type*} (S : Finset ι) (f : ι → Mat s b) :
    matNorm hb (∑ i ∈ S, f i) ≤ ∑ i ∈ S, matNorm hb (f i) := by
  rw [matNorm_le_iff]
  intro u v
  rw [Matrix.sum_apply]
  calc |∑ i ∈ S, f i u v|
      ≤ ∑ i ∈ S, |f i u v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, matNorm hb (f i) := Finset.sum_le_sum fun i _ => abs_le_matNorm hb (f i) u v

private theorem matNorm_mul_le {s b : ℕ} (hb : 1 ≤ b) (A B : Mat s b) :
    matNorm hb (A * B) ≤ (((s + 1) * b : ℕ) : ℝ) * matNorm hb A * matNorm hb B := by
  rw [matNorm_le_iff]
  intro u v
  rw [Matrix.mul_apply]
  have hcard : (Fintype.card (Fin (s + 1) × Fin b) : ℝ) = (((s + 1) * b : ℕ) : ℝ) := by
    simp [Fintype.card_prod]
  calc |∑ k : Fin (s + 1) × Fin b, A u k * B k v|
      ≤ ∑ k : Fin (s + 1) × Fin b, |A u k * B k v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (s + 1) × Fin b, matNorm hb A * matNorm hb B := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (abs_le_matNorm hb A u k) (abs_le_matNorm hb B k v)
          (abs_nonneg _) (matNorm_nonneg hb A)
    _ = (Fintype.card (Fin (s + 1) × Fin b) : ℝ) * (matNorm hb A * matNorm hb B) := by simp
    _ = (((s + 1) * b : ℕ) : ℝ) * matNorm hb A * matNorm hb B := by rw [hcard]; ring

private theorem matNorm_pow_le {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) (m : ℕ) (hm : 1 ≤ m) :
    matNorm hb (A ^ m) ≤ ((((s + 1) * b : ℕ) : ℝ) ^ (m - 1)) * (matNorm hb A) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hih := ih (by omega)
      rw [pow_succ]
      have hmul := matNorm_mul_le hb (A ^ k) A
      have hstep : (((s + 1) * b : ℕ) : ℝ) * matNorm hb (A ^ k) * matNorm hb A ≤
          (((s + 1) * b : ℕ) : ℝ) * (((((s + 1) * b : ℕ) : ℝ) ^ (k - 1)) * (matNorm hb A) ^ k) * matNorm hb A := by
        have hn : (0 : ℝ) ≤ (((s + 1) * b : ℕ) : ℝ) := by positivity
        have hA : 0 ≤ matNorm hb A := matNorm_nonneg hb A
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih hn) hA
      have hpow_eq : (((s + 1) * b : ℕ) : ℝ) * (((((s + 1) * b : ℕ) : ℝ) ^ (k - 1)) * (matNorm hb A) ^ k) * matNorm hb A =
          ((((s + 1) * b : ℕ) : ℝ) ^ k) * (matNorm hb A) ^ (k + 1) := by
        have hk1 : k - 1 + 1 = k := by omega
        calc (((s + 1) * b : ℕ) : ℝ) * (((((s + 1) * b : ℕ) : ℝ) ^ (k - 1)) * (matNorm hb A) ^ k) * matNorm hb A
            = ((((s + 1) * b : ℕ) : ℝ) ^ (k - 1) * (((s + 1) * b : ℕ) : ℝ)) * ((matNorm hb A) ^ k * matNorm hb A) := by ring
          _ = ((((s + 1) * b : ℕ) : ℝ) ^ (k - 1 + 1)) * (matNorm hb A) ^ (k + 1) := by rw [pow_succ, pow_succ]
          _ = ((((s + 1) * b : ℕ) : ℝ) ^ k) * (matNorm hb A) ^ (k + 1) := by rw [hk1]
      exact hmul.trans (hstep.trans_eq hpow_eq)

private theorem matNorm_inv_sub_one_le {s b : ℕ} (hb : 1 ≤ b) {E : Mat s b}
    (hE : IsU s b E) (hsmall : (((s + 1) * b : ℕ) : ℝ) * matNorm hb (E - 1) ≤ 1 / 2) :
    matNorm hb (unitriInv E - 1) ≤ 2 * matNorm hb (E - 1) := by
  set N : Mat s b := -(E - 1)
  have hNnorm : matNorm hb N = matNorm hb (E - 1) := matNorm_neg hb (E - 1)
  have hsplit : unitriInv E - 1 = ∑ m ∈ range s, N ^ (m + 1) := by
    dsimp [unitriInv, N]
    rw [Finset.sum_range_succ']
    simp
  rw [hsplit]
  set n : ℝ := (((s + 1) * b : ℕ) : ℝ)
  set δ : ℝ := matNorm hb (E - 1)
  have hδ0 : 0 ≤ δ := matNorm_nonneg hb (E - 1)
  have hnδ : n * δ ≤ 1 / 2 := hsmall
  have hnδ0 : 0 ≤ n * δ := by positivity
  calc matNorm hb (∑ m ∈ range s, N ^ (m + 1))
      ≤ ∑ m ∈ range s, matNorm hb (N ^ (m + 1)) := matNorm_sum_le hb _ _
    _ ≤ ∑ m ∈ range s, (n ^ m * δ ^ (m + 1)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h := matNorm_pow_le hb N (m + 1) (by omega)
        simpa [n, δ, hNnorm] using h
    _ = δ * ∑ m ∈ range s, (n * δ) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow, pow_succ]; ring
    _ ≤ δ * ∑ m ∈ range s, (1 / 2 : ℝ) ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ hδ0
        exact Finset.sum_le_sum fun m _ => pow_le_pow_left₀ hnδ0 hnδ m
    _ ≤ δ * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hδ0
        have hgeom : (∑ m ∈ range s, (1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) - 1) = (1 / 2 : ℝ) ^ s - 1 :=
          geom_sum_mul (1 / 2 : ℝ) s
        have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
        linarith
    _ = 2 * δ := by ring

private theorem exists_reduce_mod_gamma {s b : ℕ} {X : Mat s b} (hX : IsU s b X) :
    ∃ γ : Mat s b, IsU s b γ ∧ IsInt γ ∧
      ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
        0 ≤ (X * γ) (i, p) (j, q) ∧ (X * γ) (i, p) (j, q) < 1 := by
  have hind : ∀ d : ℕ, ∃ γ : Mat s b, IsU s b γ ∧ IsInt γ ∧
      ∀ i j : Fin (s + 1), i < j → j.val - i.val ≤ d → ∀ p q : Fin b,
        0 ≤ (X * γ) (i, p) (j, q) ∧ (X * γ) (i, p) (j, q) < 1 := by
    intro d
    induction d with
    | zero =>
      refine ⟨1, isU_one s b, isInt_one s b, ?_⟩
      intro i j hij hle
      have : i.val < j.val := hij
      omega
    | succ d ih =>
      obtain ⟨γ0, hγ0U, hγ0I, hγ0red⟩ := ih
      let Y : Mat s b := X * γ0
      have hYU : IsU s b Y := isU_mul hX hγ0U
      let D : Mat s b := fun u v =>
        if v.1.val = u.1.val + (d + 1) then -((⌊Y u v⌋ : ℤ) : ℝ) else 0
      let γ1 : Mat s b := 1 + D
      have hγ1U : IsU s b γ1 := by
        refine ⟨?_, ?_⟩
        · intro i j p q hji
          have hne : j.val ≠ i.val + (d + 1) := by have : j.val < i.val := hji; omega
          dsimp only [γ1]
          rw [Matrix.add_apply, (isU_one s b).1 i j p q hji, zero_add]
          dsimp only [D]
          rw [if_neg hne]
        · intro i p q
          have hne : i.val ≠ i.val + (d + 1) := by omega
          dsimp only [γ1]
          rw [Matrix.add_apply, (isU_one s b).2 i p q]
          dsimp only [D]
          rw [if_neg hne, add_zero]
      have hγ1I : IsInt γ1 := by
        apply isInt_add (isInt_one s b)
        intro u v
        dsimp [D]
        split_ifs
        · exact ⟨-⌊Y u v⌋, by simp⟩
        · exact ⟨0, by simp⟩
      refine ⟨γ0 * γ1, isU_mul hγ0U hγ1U, isInt_mul hγ0I hγ1I, ?_⟩
      intro i j hij hle p q
      rw [← Matrix.mul_assoc]
      change 0 ≤ (Y * γ1) (i, p) (j, q) ∧ (Y * γ1) (i, p) (j, q) < 1
      have hmul_eq : (Y * γ1) (i, p) (j, q) =
          Y (i, p) (j, q) + ∑ k : Fin (s + 1), ∑ t : Fin b, Y (i, p) (k, t) * D (k, t) (j, q) := by
        dsimp [γ1]
        rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [hmul_eq]
      by_cases hlt : j.val - i.val ≤ d
      · have hsum0 : (∑ k : Fin (s + 1), ∑ t : Fin b, Y (i, p) (k, t) * D (k, t) (j, q)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          apply Finset.sum_eq_zero
          intro t _
          by_cases hk : j.val = k.val + (d + 1)
          · have hki : k < i := by change k.val < i.val; omega
            rw [hYU.1 i k p t hki, zero_mul]
          · simp [D, hk]
        rw [hsum0, add_zero]
        exact hγ0red i j hij hlt p q
      · have heq : j.val = i.val + (d + 1) := by have : i.val < j.val := hij; omega
        have hsum : (∑ k : Fin (s + 1), ∑ t : Fin b, Y (i, p) (k, t) * D (k, t) (j, q)) =
            -((⌊Y (i, p) (j, q)⌋ : ℤ) : ℝ) := by
          rw [Finset.sum_eq_single i]
          · calc ∑ t : Fin b, Y (i, p) (i, t) * D (i, t) (j, q)
                = ∑ t : Fin b, (if t = p then D (i, t) (j, q) else 0) := by
                    refine Finset.sum_congr rfl fun t _ => ?_
                    rw [hYU.2 i p t]
                    by_cases htp : t = p
                    · subst htp; simp
                    · have hpt : p ≠ t := Ne.symm htp
                      simp [htp, hpt]
              _ = D (i, p) (j, q) := by simp
              _ = -((⌊Y (i, p) (j, q)⌋ : ℤ) : ℝ) := by simp [D, heq]
          · intro k _ hki
            apply Finset.sum_eq_zero
            intro t _
            have hne : j.val ≠ k.val + (d + 1) := by
              intro hk
              exact hki (Fin.ext (by omega))
            simp [D, hne]
          · intro hi; exact (hi (mem_univ i)).elim
        rw [hsum]
        constructor
        · linarith [Int.floor_le (Y (i, p) (j, q))]
        · linarith [Int.lt_floor_add_one (Y (i, p) (j, q))]
  obtain ⟨γ, hγU, hγI, hγred⟩ := hind s
  refine ⟨γ, hγU, hγI, fun i j hij p q => hγred i j hij (by omega) p q⟩

private theorem matNorm_reduced_le_one {s b : ℕ} (hb : 1 ≤ b) {X : Mat s b}
    (hX : IsU s b X) (hred : ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b, 0 ≤ X (i, p) (j, q) ∧ X (i, p) (j, q) < 1) :
    matNorm hb X ≤ 1 := by
  rw [matNorm_le_iff]
  intro ⟨i, p⟩ ⟨j, q⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have ⟨h1, h2⟩ := hred i j hlt p q
    rw [abs_of_nonneg h1]; exact h2.le
  · rw [hX.2 i p q]; split_ifs <;> norm_num
  · rw [hX.1 i j p q hgt]; norm_num

private theorem matNorm_inv_reduced_le {s b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) {X : Mat s b}
    (hX : IsU s b X) (hred : ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b, 0 ≤ X (i, p) (j, q) ∧ X (i, p) (j, q) < 1) :
    matNorm hb (unitriInv X) ≤ (((s + 1) * b : ℕ) : ℝ) ^ s := by
  set N : Mat s b := -(X - 1)
  have hN1 : matNorm hb N ≤ 1 := by
    rw [matNorm_neg, matNorm_le_iff]
    intro ⟨i, p⟩ ⟨j, q⟩
    rcases lt_or_ge i j with hlt | hge
    · have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hlt (congrArg Prod.fst h)
      have ⟨h1, h2⟩ := hred i j hlt p q
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, abs_of_nonneg h1]
      exact h2.le
    · rw [sub_one_strictly_upper hX i j p q hge]; norm_num
  have hsplit : unitriInv X = 1 + ∑ m ∈ range s, N ^ (m + 1) := by
    dsimp [unitriInv, N]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  set n : ℝ := (((s + 1) * b : ℕ) : ℝ)
  have hn_ge : (s + 1 : ℝ) ≤ n := by
    have h1 : s + 1 ≤ (s + 1) * b := Nat.le_mul_of_pos_right (s + 1) hb
    have h2 : ((s + 1 : ℕ) : ℝ) ≤ n := by dsimp [n]; exact_mod_cast h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have h1norm : matNorm hb (1 : Mat s b) ≤ 1 := by
    rw [matNorm_le_iff]
    intro u v
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  rw [hsplit]
  calc matNorm hb (1 + ∑ m ∈ range s, N ^ (m + 1))
      ≤ matNorm hb (1 : Mat s b) + matNorm hb (∑ m ∈ range s, N ^ (m + 1)) := matNorm_add_le hb _ _
    _ ≤ 1 + ∑ m ∈ range s, matNorm hb (N ^ (m + 1)) := add_le_add h1norm (matNorm_sum_le hb _ _)
    _ ≤ 1 + ∑ m ∈ range s, n ^ m := by
        apply add_le_add le_rfl
        refine Finset.sum_le_sum fun m _ => ?_
        have h := matNorm_pow_le hb N (m + 1) (by omega)
        have hNpow : (matNorm hb N) ^ (m + 1) ≤ 1 := pow_le_one₀ (matNorm_nonneg hb N) hN1
        calc matNorm hb (N ^ (m + 1))
            ≤ n ^ m * (matNorm hb N) ^ (m + 1) := by simpa [n] using h
          _ ≤ n ^ m * 1 := mul_le_mul_of_nonneg_left hNpow (by positivity)
          _ = n ^ m := mul_one _
    _ ≤ 1 + ∑ _m ∈ range s, n ^ (s - 1) := by
        apply add_le_add le_rfl
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : m < s := mem_range.mp hm
        exact pow_le_pow_right₀ hn1 (by omega)
    _ = 1 + (s : ℝ) * n ^ (s - 1) := by simp
    _ ≤ n ^ (s - 1) + (s : ℝ) * n ^ (s - 1) := by
        have h1le : (1 : ℝ) ≤ n ^ (s - 1) := one_le_pow₀ hn1
        linarith
    _ = ((s : ℝ) + 1) * n ^ (s - 1) := by ring
    _ ≤ n * n ^ (s - 1) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
    _ = n ^ s := by
        rw [← pow_succ']
        congr 1; omega

private def embed {s b1 b2 : ℕ} (hle : b1 ≤ b2) (A : Mat s b1) : Mat s b2 :=
  fun u v =>
    if hu : u.2.val < b1 then
      if hv : v.2.val < b1 then A (u.1, ⟨u.2.val, hu⟩) (v.1, ⟨v.2.val, hv⟩)
      else 0
    else if u = v then 1 else 0

private theorem embed_isU {s b1 b2 : ℕ} (hle : b1 ≤ b2) {A : Mat s b1} (hA : IsU s b1 A) :
    IsU s b2 (embed hle A) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    dsimp [embed]
    split_ifs with hp hq heq
    · exact hA.1 i j ⟨p.val, hp⟩ ⟨q.val, hq⟩ hji
    · rfl
    · exact (ne_of_gt hji (congrArg Prod.fst heq)).elim
    · rfl
  · intro i p q
    dsimp [embed]
    by_cases hp : p.val < b1
    · by_cases hq : q.val < b1
      · rw [dif_pos hp, dif_pos hq, hA.2 i ⟨p.val, hp⟩ ⟨q.val, hq⟩]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : (⟨p.val, hp⟩ : Fin b1) ≠ ⟨q.val, hq⟩ :=
            fun h => hpq (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hpq, hne]
      · rw [dif_pos hp, dif_neg hq]
        have hpq : p ≠ q := fun h => hq (h ▸ hp)
        simp [hpq]
    · rw [dif_neg hp]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (i, p) ≠ (i, q) := fun h => hpq (congrArg Prod.snd h)
        simp [hpq, hne]

private theorem embed_one {s b1 b2 : ℕ} (hle : b1 ≤ b2) :
    embed hle (1 : Mat s b1) = 1 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  dsimp [embed]
  by_cases hp : p.val < b1
  · by_cases hq : q.val < b1
    · rw [dif_pos hp, dif_pos hq]
      by_cases h : (i, p) = (j, q)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp
      · have h1 : (i, (⟨p.val, hp⟩ : Fin b1)) ≠ (j, ⟨q.val, hq⟩) := by
          intro he
          rcases Prod.mk.inj he with ⟨hi, hpq⟩
          apply h
          exact Prod.ext hi (Fin.ext (by simpa using congrArg Fin.val hpq))
        simp [h, h1]
    · rw [dif_pos hp, dif_neg hq]
      have h : (i, p) ≠ (j, q) := fun he => hq (by have hpq : p = q := (Prod.mk.inj he).2; rwa [← hpq])
      simp [h]
  · rw [dif_neg hp]
    simp [Matrix.one_apply]

private theorem embed_mul {s b1 b2 : ℕ} (hle : b1 ≤ b2) (A B : Mat s b1) :
    embed hle (A * B) = embed hle A * embed hle B := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp [embed]
  by_cases hp : p.val < b1
  · by_cases hq : q.val < b1
    · rw [dif_pos hp, dif_pos hq, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsplit : (∑ t : Fin b2,
          (if ht : t.val < b1 then A (i, ⟨p.val, hp⟩) (k, ⟨t.val, ht⟩) else 0) *
          (if ht : t.val < b1 then B (k, ⟨t.val, ht⟩) (j, ⟨q.val, hq⟩) else 0)) =
          ∑ t ∈ (univ : Finset (Fin b2)).filter (fun t => t.val < b1),
            (if ht : t.val < b1 then A (i, ⟨p.val, hp⟩) (k, ⟨t.val, ht⟩) else 0) *
            (if ht : t.val < b1 then B (k, ⟨t.val, ht⟩) (j, ⟨q.val, hq⟩) else 0) := by
        symm
        apply Finset.sum_subset (filter_subset _ _)
        intro t _ ht
        have hnot : ¬(t.val < b1) := by simpa using ht
        simp [hnot]
      have hcongr : (∑ t : Fin b2,
          (if hp' : p.val < b1 then if ht : t.val < b1 then A (i, ⟨p.val, hp'⟩) (k, ⟨t.val, ht⟩) else 0
           else if (i, p) = (k, t) then 1 else 0) *
          (if ht : t.val < b1 then if hq' : q.val < b1 then B (k, ⟨t.val, ht⟩) (j, ⟨q.val, hq'⟩) else 0
           else if (k, t) = (j, q) then 1 else 0)) =
          ∑ t ∈ (univ : Finset (Fin b2)).filter (fun t => t.val < b1),
            (if ht : t.val < b1 then A (i, ⟨p.val, hp⟩) (k, ⟨t.val, ht⟩) else 0) *
            (if ht : t.val < b1 then B (k, ⟨t.val, ht⟩) (j, ⟨q.val, hq⟩) else 0) := by
        rw [← hsplit]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t.val < b1 <;> simp [hp, hq, ht]
      rw [hcongr]
      symm
      refine Finset.sum_bij (fun t ht => (⟨t.val, (mem_filter.mp ht).2⟩ : Fin b1)) ?_ ?_ ?_ ?_
      · intro t _; exact mem_univ _
      · intro t1 _ t2 _ h12; exact Fin.ext (by simpa using congrArg Fin.val h12)
      · intro t _
        refine ⟨⟨t.val, lt_of_lt_of_le t.isLt hle⟩, mem_filter.mpr ⟨mem_univ _, t.isLt⟩, rfl⟩
      · intro t ht
        have ht' : t.val < b1 := (mem_filter.mp ht).2
        simp [ht']
    · rw [dif_pos hp, dif_neg hq]
      symm
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t.val < b1 <;> simp [hp, hq, ht]
  · rw [dif_neg hp]
    symm
    calc ∑ k : Fin (s + 1), ∑ t : Fin b2,
            (if hp' : p.val < b1 then if ht : t.val < b1 then A (i, ⟨p.val, hp'⟩) (k, ⟨t.val, ht⟩) else 0
             else if (i, p) = (k, t) then 1 else 0) *
            (if ht : t.val < b1 then if hq' : q.val < b1 then B (k, ⟨t.val, ht⟩) (j, ⟨q.val, hq'⟩) else 0
             else if (k, t) = (j, q) then 1 else 0)
        = ∑ k : Fin (s + 1), ∑ t : Fin b2,
            (if (k, t) = (i, p) then (if (i, p) = (j, q) then (1 : ℝ) else 0) else 0) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
            rw [dif_neg hp]
            by_cases hkt : (k, t) = (i, p)
            · have hik : (i, p) = (k, t) := hkt.symm
              have htp : ¬(t.val < b1) := by
                have htpeq : t = p := congrArg Prod.snd hkt
                subst htpeq; exact hp
              rw [if_pos hik, one_mul, dif_neg htp, if_pos hkt, ← hkt]
            · have hik : (i, p) ≠ (k, t) := fun h => hkt h.symm
              rw [if_neg hik, zero_mul, if_neg hkt]
      _ = if (i, p) = (j, q) then 1 else 0 := by
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single p]
              · simp
              · intro t _ htp
                have hne : (i, t) ≠ (i, p) := fun h => htp (congrArg Prod.snd h)
                simp [hne]
              · intro hp'; exact (hp' (mem_univ p)).elim
            · intro k _ hki
              apply Finset.sum_eq_zero
              intro t _
              have hne : (k, t) ≠ (i, p) := fun h => hki (congrArg Prod.fst h)
              simp [hne]
            · intro hi'; exact (hi' (mem_univ i)).elim

private theorem embed_unitriInv {s b1 b2 : ℕ} (hle : b1 ≤ b2) {A : Mat s b1} (hA : IsU s b1 A) :
    embed hle (unitriInv A) = unitriInv (embed hle A) := by
  have h1 : embed hle A * embed hle (unitriInv A) = 1 := by
    rw [← embed_mul, unitriInv_mul_cancel hA, embed_one]
  calc embed hle (unitriInv A)
      = 1 * embed hle (unitriInv A) := (one_mul _).symm
    _ = (unitriInv (embed hle A) * embed hle A) * embed hle (unitriInv A) := by
        rw [mul_unitriInv_cancel (embed_isU hle hA)]
    _ = unitriInv (embed hle A) * (embed hle A * embed hle (unitriInv A)) := Matrix.mul_assoc ..
    _ = unitriInv (embed hle A) := by rw [h1, mul_one]

private theorem embed_isInt {s b1 b2 : ℕ} (hle : b1 ≤ b2) {A : Mat s b1} (hA : IsInt A) :
    IsInt (embed hle A) := by
  intro u v
  dsimp [embed]
  split_ifs with hu hv heq
  · exact hA _ _
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private theorem embed_matNorm_le {s b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hle : b1 ≤ b2) (A : Mat s b1) :
    matNorm (hb1.trans hle) (embed hle A) ≤ max 1 (matNorm hb1 A) := by
  rw [matNorm_le_iff]
  intro u v
  dsimp [embed]
  split_ifs with hu hv heq
  · exact (abs_le_matNorm hb1 A _ _).trans (le_max_right _ _)
  · exact (by norm_num : |(0 : ℝ)| ≤ 1).trans (le_max_left _ _)
  · exact (by norm_num : |(1 : ℝ)| ≤ 1).trans (le_max_left _ _)
  · exact (by norm_num : |(0 : ℝ)| ≤ 1).trans (le_max_left _ _)

private theorem exists_unembed {s b1 b2 : ℕ} (hle : b1 ≤ b2) {B : Mat s b2}
    (hBU : IsU s b2 B)
    (hzero : ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b2,
      (b1 ≤ p.val ∨ b1 ≤ q.val) → B (i, p) (j, q) = 0) :
    ∃ A : Mat s b1, IsU s b1 A ∧ embed hle A = B ∧ (IsInt B → IsInt A) := by
  let A : Mat s b1 := fun u v => B (u.1, ⟨u.2.val, lt_of_lt_of_le u.2.isLt hle⟩)
    (v.1, ⟨v.2.val, lt_of_lt_of_le v.2.isLt hle⟩)
  refine ⟨A, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i j p q hji
      exact hBU.1 i j _ _ hji
    · intro i p q
      dsimp [A]
      rw [hBU.2 i _ _]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (⟨p.val, lt_of_lt_of_le p.isLt hle⟩ : Fin b2) ≠ ⟨q.val, lt_of_lt_of_le q.isLt hle⟩ :=
          fun h => hpq (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hpq, hne]
  · ext ⟨i, p⟩ ⟨j, q⟩
    dsimp [embed, A]
    by_cases hp : p.val < b1
    · by_cases hq : q.val < b1
      · simp [hp, hq]
      · rw [if_pos hp, if_neg hq]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hzero i j hlt p q (Or.inr (not_lt.mp hq))).symm
        · rw [hBU.2 i p q]
          have hne : p ≠ q := fun h => hq (h ▸ hp)
          simp [hne]
        · exact (hBU.1 i j p q hgt).symm
    · rw [if_neg hp]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hlt (congrArg Prod.fst h)
        rw [if_neg hne]
        exact (hzero i j hlt p q (Or.inl (not_lt.mp hp))).symm
      · rw [hBU.2 i p q]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : (i, p) ≠ (i, q) := fun h => hpq (congrArg Prod.snd h)
          simp [hpq, hne]
      · have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hgt (congrArg Prod.fst h)
        rw [if_neg hne]
        exact (hBU.1 i j p q hgt).symm
  · intro hBI u v
    exact hBI _ _

private noncomputable def stepCost {s b : ℕ} (hb : 1 ≤ b) (E : Mat s b) : ℝ :=
  max (matNorm hb (E - 1)) (matNorm hb (unitriInv E - 1))

private theorem stepCost_nonneg {s b : ℕ} (hb : 1 ≤ b) (E : Mat s b) : 0 ≤ stepCost hb E :=
  (matNorm_nonneg hb _).trans (le_max_left _ _)

private theorem stepCost_one {s b : ℕ} (hb : 1 ≤ b) : stepCost hb (1 : Mat s b) = 0 := by
  simp [stepCost, unitriInv_one, matNorm_zero]

private theorem stepCost_inv {s b : ℕ} (hb : 1 ≤ b) {E : Mat s b} (hE : IsU s b E) :
    stepCost hb (unitriInv E) = stepCost hb E := by
  dsimp [stepCost]
  rw [unitriInv_unitriInv hE, max_comm]

private def chainProd {s b : ℕ} (L : List (Mat s b)) : Mat s b :=
  L.foldr (· * ·) 1

private noncomputable def chainLen {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b)) : ℝ :=
  (L.map (stepCost hb)).sum

private theorem chainLen_nonneg {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b)) :
    0 ≤ chainLen hb L := by
  induction L with
  | nil => simp [chainLen]
  | cons E rest ih =>
    simp only [chainLen, List.map_cons, List.sum_cons]
    exact add_nonneg (stepCost_nonneg hb E) ih

private theorem chainProd_append {s b : ℕ} (L1 L2 : List (Mat s b)) :
    chainProd (L1 ++ L2) = chainProd L1 * chainProd L2 := by
  induction L1 with
  | nil => simp [chainProd]
  | cons E rest ih =>
    change E * chainProd (rest ++ L2) = (E * chainProd rest) * chainProd L2
    rw [ih, Matrix.mul_assoc]

private theorem chainLen_append {s b : ℕ} (hb : 1 ≤ b) (L1 L2 : List (Mat s b)) :
    chainLen hb (L1 ++ L2) = chainLen hb L1 + chainLen hb L2 := by
  simp [chainLen, List.map_append, List.sum_append]

private theorem chainProd_isU {s b : ℕ} (L : List (Mat s b)) (hL : ∀ E ∈ L, IsU s b E) :
    IsU s b (chainProd L) := by
  induction L with
  | nil => exact isU_one s b
  | cons E rest ih =>
    simp only [chainProd, List.foldr_cons]
    exact isU_mul (hL E (by simp)) (ih fun F hF => hL F (by simp [hF]))

private def chainInv {s b : ℕ} (L : List (Mat s b)) : List (Mat s b) :=
  (L.map unitriInv).reverse

private theorem chainInv_isU {s b : ℕ} (L : List (Mat s b)) (hL : ∀ E ∈ L, IsU s b E) :
    ∀ E ∈ chainInv L, IsU s b E := by
  intro E hE
  rw [chainInv, List.mem_reverse, List.mem_map] at hE
  obtain ⟨F, hF, rfl⟩ := hE
  exact isU_unitriInv (hL F hF)

private theorem chainInv_prod {s b : ℕ} (L : List (Mat s b)) (hL : ∀ E ∈ L, IsU s b E) :
    chainProd (chainInv L) = unitriInv (chainProd L) := by
  induction L with
  | nil => simp [chainInv, chainProd, unitriInv_one]
  | cons E rest ih =>
    have hE : IsU s b E := hL E (by simp)
    have hrest : ∀ F ∈ rest, IsU s b F := fun F hF => hL F (by simp [hF])
    have hinv_cons : chainInv (E :: rest) = chainInv rest ++ [unitriInv E] := by
      simp [chainInv]
    rw [hinv_cons, chainProd_append, ih hrest]
    simp only [chainProd, List.foldr_cons, List.foldr_nil, mul_one]
    exact (unitriInv_mul hE (chainProd_isU rest hrest)).symm

private theorem chainInv_len {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b))
    (hL : ∀ E ∈ L, IsU s b E) :
    chainLen hb (chainInv L) = chainLen hb L := by
  induction L with
  | nil => simp [chainInv, chainLen]
  | cons E rest ih =>
    have hE : IsU s b E := hL E (by simp)
    have hrest : ∀ F ∈ rest, IsU s b F := fun F hF => hL F (by simp [hF])
    have hinv_cons : chainInv (E :: rest) = chainInv rest ++ [unitriInv E] := by
      simp [chainInv]
    rw [hinv_cons, chainLen_append, ih hrest]
    simp only [chainLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      stepCost_inv hb hE]
    ring

private theorem chainProd_sub_one_bound {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b)) :
    (((s + 1) * b : ℕ) : ℝ) * matNorm hb (chainProd L - 1) ≤
      Real.exp ((((s + 1) * b : ℕ) : ℝ) * chainLen hb L) - 1 := by
  set n : ℝ := (((s + 1) * b : ℕ) : ℝ)
  have hn0 : 0 ≤ n := by positivity
  induction L with
  | nil =>
    simp [chainProd, chainLen, matNorm_zero]
  | cons E rest ih =>
    set A : Mat s b := E - 1
    set B : Mat s b := chainProd rest - 1
    have hident : chainProd (E :: rest) - 1 = B + A + A * B := by
      simp only [chainProd, List.foldr_cons, A, B]
      rw [sub_mul, mul_sub, one_mul, mul_one]
      abel
    have hnorm : matNorm hb (chainProd (E :: rest) - 1) ≤
        matNorm hb B + matNorm hb A + n * matNorm hb A * matNorm hb B := by
      rw [hident]
      calc matNorm hb (B + A + A * B)
          ≤ matNorm hb (B + A) + matNorm hb (A * B) := matNorm_add_le hb _ _
        _ ≤ (matNorm hb B + matNorm hb A) + n * matNorm hb A * matNorm hb B :=
            add_le_add (matNorm_add_le hb B A) (matNorm_mul_le hb A B)
    have hA_le : matNorm hb A ≤ stepCost hb E := le_max_left _ _
    have h1 : 1 + n * matNorm hb (chainProd (E :: rest) - 1) ≤
        (1 + n * stepCost hb E) * (1 + n * matNorm hb B) := by
      have hmul : n * matNorm hb (chainProd (E :: rest) - 1) ≤
          n * matNorm hb B + n * matNorm hb A + (n * matNorm hb A) * (n * matNorm hb B) := by
        have := mul_le_mul_of_nonneg_left hnorm hn0
        linarith
      have hA2 : n * matNorm hb A ≤ n * stepCost hb E := mul_le_mul_of_nonneg_left hA_le hn0
      have hB0 : 0 ≤ n * matNorm hb B := mul_nonneg hn0 (matNorm_nonneg hb B)
      nlinarith
    have h2 : 1 + n * stepCost hb E ≤ Real.exp (n * stepCost hb E) := by
      linarith [Real.add_one_le_exp (n * stepCost hb E)]
    have h3 : 1 + n * matNorm hb B ≤ Real.exp (n * chainLen hb rest) := by linarith
    have h4 : (1 + n * stepCost hb E) * (1 + n * matNorm hb B) ≤
        Real.exp (n * stepCost hb E) * Real.exp (n * chainLen hb rest) :=
      mul_le_mul h2 h3 (add_nonneg zero_le_one (mul_nonneg hn0 (matNorm_nonneg hb B))) (Real.exp_pos _).le
    have h5 : Real.exp (n * stepCost hb E) * Real.exp (n * chainLen hb rest) =
        Real.exp (n * chainLen hb (E :: rest)) := by
      rw [← Real.exp_add]
      congr 1
      simp only [chainLen, List.map_cons, List.sum_cons]
      ring
    linarith

private theorem chainProd_sub_one_le_two_mul {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b))
    (hsmall : (((s + 1) * b : ℕ) : ℝ) * chainLen hb L ≤ 1) :
    matNorm hb (chainProd L - 1) ≤ 2 * chainLen hb L := by
  set n : ℝ := (((s + 1) * b : ℕ) : ℝ)
  have hn_pos : 0 < n := by
    have : 0 < (s + 1) * b := Nat.mul_pos (by omega) hb
    dsimp [n]; exact_mod_cast this
  have hL0 : 0 ≤ chainLen hb L := chainLen_nonneg hb L
  have h1 := chainProd_sub_one_bound hb L
  have hexp : Real.exp (n * chainLen hb L) - 1 ≤ 2 * (n * chainLen hb L) := by
    have hconv : Real.exp (n * chainLen hb L) ≤
        (1 - n * chainLen hb L) * Real.exp 0 + (n * chainLen hb L) * Real.exp 1 := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (show 0 ≤ 1 - n * chainLen hb L by linarith)
        (mul_nonneg hn_pos.le hL0) (by ring)
      simpa using h
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    rw [Real.exp_zero, mul_one] at hconv
    nlinarith [mul_nonneg hn_pos.le hL0]
  have h2 : n * matNorm hb (chainProd L - 1) ≤ n * (2 * chainLen hb L) := by linarith
  exact le_of_mul_le_mul_left h2 hn_pos

private noncomputable def dR {s b : ℕ} (hb : 1 ≤ b) (X Y : Mat s b) : ℝ :=
  sInf { c : ℝ | ∃ L : List (Mat s b), (∀ E ∈ L, IsU s b E) ∧
    chainProd L * Y = X ∧ chainLen hb L = c }

private theorem dR_set_nonempty {s b : ℕ} (hb : 1 ≤ b) {X Y : Mat s b}
    (hX : IsU s b X) (hY : IsU s b Y) :
    { c : ℝ | ∃ L : List (Mat s b), (∀ E ∈ L, IsU s b E) ∧
      chainProd L * Y = X ∧ chainLen hb L = c }.Nonempty := by
  refine ⟨stepCost hb (X * unitriInv Y), [X * unitriInv Y], ?_, ?_, ?_⟩
  · intro E hE
    simp only [List.mem_singleton] at hE
    rw [hE]
    exact isU_mul hX (isU_unitriInv hY)
  · simp only [chainProd, List.foldr_cons, List.foldr_nil, mul_one]
    rw [Matrix.mul_assoc, mul_unitriInv_cancel hY, mul_one]
  · simp [chainLen]

private theorem dR_set_bddBelow {s b : ℕ} (hb : 1 ≤ b) (X Y : Mat s b) :
    BddBelow { c : ℝ | ∃ L : List (Mat s b), (∀ E ∈ L, IsU s b E) ∧
      chainProd L * Y = X ∧ chainLen hb L = c } := by
  refine ⟨0, ?_⟩
  rintro c ⟨L, _, _, rfl⟩
  exact chainLen_nonneg hb L

private theorem dR_nonneg {s b : ℕ} (hb : 1 ≤ b) (X Y : Mat s b) : 0 ≤ dR hb X Y :=
  Real.sInf_nonneg fun c ⟨L, _, _, hEq⟩ => hEq ▸ chainLen_nonneg hb L

private theorem dR_le_of_chain {s b : ℕ} (hb : 1 ≤ b) {X Y : Mat s b}
    (L : List (Mat s b)) (hL : ∀ E ∈ L, IsU s b E) (hprod : chainProd L * Y = X) :
    dR hb X Y ≤ chainLen hb L :=
  csInf_le (dR_set_bddBelow hb X Y) ⟨L, hL, hprod, rfl⟩

private theorem dR_self {s b : ℕ} (hb : 1 ≤ b) (X : Mat s b) : dR hb X X = 0 := by
  apply le_antisymm _ (dR_nonneg hb X X)
  have h := dR_le_of_chain hb (X := X) (Y := X) [] (fun _ h => by simp at h) (by simp [chainProd])
  simpa [chainLen] using h

private theorem dR_right_inv {s b : ℕ} (hb : 1 ≤ b) {X Y Z : Mat s b} (hZ : IsU s b Z) :
    dR hb (X * Z) (Y * Z) = dR hb X Y := by
  dsimp [dR]
  congr 1
  ext c
  constructor
  · rintro ⟨L, hL, hprod, rfl⟩
    refine ⟨L, hL, ?_, rfl⟩
    have h := congrArg (· * unitriInv Z) hprod
    simp only [Matrix.mul_assoc, unitriInv_mul_cancel hZ, mul_one] at h
    exact h
  · rintro ⟨L, hL, hprod, rfl⟩
    refine ⟨L, hL, ?_, rfl⟩
    rw [← Matrix.mul_assoc, hprod]

private theorem dR_symm {s b : ℕ} (hb : 1 ≤ b) {X Y : Mat s b} :
    dR hb X Y = dR hb Y X := by
  dsimp [dR]
  congr 1
  ext c
  constructor
  · rintro ⟨L, hL, hprod, rfl⟩
    refine ⟨chainInv L, chainInv_isU L hL, ?_, chainInv_len hb L hL⟩
    rw [chainInv_prod L hL, ← hprod, ← Matrix.mul_assoc,
      mul_unitriInv_cancel (chainProd_isU L hL), one_mul]
  · rintro ⟨L, hL, hprod, rfl⟩
    refine ⟨chainInv L, chainInv_isU L hL, ?_, chainInv_len hb L hL⟩
    rw [chainInv_prod L hL, ← hprod, ← Matrix.mul_assoc,
      mul_unitriInv_cancel (chainProd_isU L hL), one_mul]

private theorem dR_triangle {s b : ℕ} (hb : 1 ≤ b) {X Y Z : Mat s b}
    (hX : IsU s b X) (hY : IsU s b Y) (hZ : IsU s b Z) :
    dR hb X Z ≤ dR hb X Y + dR hb Y Z := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (dR_set_nonempty hb hX hY) ?_
  rintro c1 ⟨L1, hL1, hprod1, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (dR_set_nonempty hb hY hZ) ?_
  rintro c2 ⟨L2, hL2, hprod2, rfl⟩
  rw [sub_le_iff_le_add']
  have hcat := dR_le_of_chain hb (X := X) (Y := Z) (L1 ++ L2)
    (fun E hE => by rcases List.mem_append.mp hE with h1 | h2; exact hL1 E h1; exact hL2 E h2)
    (by rw [chainProd_append, Matrix.mul_assoc, hprod2, hprod1])
  rwa [chainLen_append] at hcat

private theorem dR_left_mul_le {s b : ℕ} (hb : 1 ≤ b) {E X : Mat s b} (hE : IsU s b E) :
    dR hb (E * X) X ≤ stepCost hb E := by
  have h := dR_le_of_chain hb (X := E * X) (Y := X) [E]
    (fun F hF => by simp only [List.mem_singleton] at hF; rwa [hF])
    (by simp [chainProd])
  simpa [chainLen] using h

private theorem F_lip_on_embed {s b1 b2 : ℕ} {M1 : ℝ}
    (hs : 1 ≤ s) (hb1 : 1 ≤ b1) (hle : b1 ≤ b2)
    {F : Mat s b1 → ℝ}
    (hFbd : ∀ X, IsU s b1 X → |F X| ≤ 1)
    (hFgam : ∀ X γ, IsU s b1 X → IsU s b1 γ → IsInt γ → F (X * γ) = F X)
    (hFlip : ∀ X E, IsU s b1 X → IsU s b1 E →
      ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F (E * X) - F X| ≤ M1 * d)
    {X Y : Mat s b1} (hX : IsU s b1 X) (hY : IsU s b1 Y)
    {γ : Mat s b2} (hγU : IsU s b2 γ) (hγI : IsInt γ)
    (L : List (Mat s b2)) (hL : ∀ E ∈ L, IsU s b2 E)
    (hprod : chainProd L * (embed hle Y * γ) = embed hle X) :
    |F X - F Y| ≤ max (2 * M1) (4 * (((s + 1) * b2 : ℝ) ^ (s + 2))) * chainLen (hb1.trans hle) L := by
  have hb2 : 1 ≤ b2 := hb1.trans hle
  set L0 : ℝ := max (2 * M1) (4 * (((s + 1) * b2 : ℝ) ^ (s + 2)))
  set n1 : ℝ := (((s + 1) * b1 : ℕ) : ℝ)
  set n2 : ℝ := (((s + 1) * b2 : ℕ) : ℝ)
  have hn1_le_n2 : n1 ≤ n2 := by
    have : (s + 1) * b1 ≤ (s + 1) * b2 := Nat.mul_le_mul_left (s + 1) hle
    dsimp [n1, n2]; exact_mod_cast this
  have hn2_ge1 : (1 : ℝ) ≤ n2 := by
    have : 1 ≤ (s + 1) * b2 := Nat.mul_pos (by omega) hb2
    dsimp [n2]; exact_mod_cast this
  have hFdiff2 : |F X - F Y| ≤ 2 := by
    calc |F X - F Y| ≤ |F X| + |F Y| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hFbd X hX) (hFbd Y hY)
      _ = 2 := by norm_num
  have hL0_ge_poly : 4 * n2 ^ (s + 2) ≤ L0 := by
    have hcast : (((s + 1) * b2 : ℝ) ^ (s + 2)) = n2 ^ (s + 2) := by
      dsimp [n2]; push_cast; rfl
    rw [← hcast]
    exact le_max_right _ _
  by_cases hbig : 1 ≤ 2 * n2 ^ (s + 2) * chainLen hb2 L
  · calc |F X - F Y| ≤ 2 := hFdiff2
      _ ≤ 4 * n2 ^ (s + 2) * chainLen hb2 L := by linarith
      _ ≤ L0 * chainLen hb2 L := mul_le_mul_of_nonneg_right hL0_ge_poly (chainLen_nonneg hb2 L)
  · push Not at hbig
    have hn2_small : n2 * chainLen hb2 L ≤ 1 := by
      have hpow : n2 ≤ 2 * n2 ^ (s + 2) := by
        have h1 : n2 ^ 1 ≤ n2 ^ (s + 2) := pow_le_pow_right₀ hn2_ge1 (by omega)
        rw [pow_one] at h1
        linarith
      nlinarith [chainLen_nonneg hb2 L]
    obtain ⟨γX, hγXU, hγXI, hXred⟩ := exists_reduce_mod_gamma hX
    obtain ⟨γY, hγYU, hγYI, hYred⟩ := exists_reduce_mod_gamma hY
    let X' : Mat s b1 := X * γX
    let Y' : Mat s b1 := Y * γY
    have hX'U : IsU s b1 X' := isU_mul hX hγXU
    have hY'U : IsU s b1 Y' := isU_mul hY hγYU
    let P : Mat s b2 := chainProd L
    have hPU : IsU s b2 P := chainProd_isU L hL
    let γ' : Mat s b2 := embed hle (unitriInv γY) * γ * embed hle γX
    have hγ'U : IsU s b2 γ' :=
      isU_mul (isU_mul (embed_isU hle (isU_unitriInv hγYU)) hγU) (embed_isU hle hγXU)
    have hγ'I : IsInt γ' :=
      isInt_mul (isInt_mul (embed_isInt hle (isInt_unitriInv hγYI)) hγI) (embed_isInt hle hγXI)
    have hrel : P * (embed hle Y' * γ') = embed hle X' := by
      have hY'γ' : embed hle Y' * γ' = embed hle Y * γ * embed hle γX := by
        calc embed hle Y' * γ'
            = (embed hle Y * embed hle γY) * (embed hle (unitriInv γY) * γ * embed hle γX) := by
                dsimp [Y', γ']; rw [embed_mul]
          _ = embed hle Y * ((embed hle γY * embed hle (unitriInv γY)) * (γ * embed hle γX)) := by
                simp only [Matrix.mul_assoc]
          _ = embed hle Y * (1 * (γ * embed hle γX)) := by
                rw [← embed_mul, unitriInv_mul_cancel hγYU, embed_one]
          _ = embed hle Y * γ * embed hle γX := by
                simp only [one_mul, Matrix.mul_assoc]
      rw [hY'γ', ← Matrix.mul_assoc, hprod, ← embed_mul]
    have hγ'_eq : γ' = embed hle (unitriInv Y') * unitriInv P * embed hle X' := by
      have h1 := congrArg (fun M => unitriInv P * M) hrel
      simp only [← Matrix.mul_assoc, mul_unitriInv_cancel hPU, one_mul] at h1
      have h2 := congrArg (fun M => embed hle (unitriInv Y') * M) h1
      simp only [← Matrix.mul_assoc, ← embed_mul, mul_unitriInv_cancel hY'U, embed_one, one_mul] at h2
      rw [← h2]
    have hPinv_norm : matNorm hb2 (unitriInv P - 1) ≤ 2 * chainLen hb2 L := by
      rw [← chainInv_prod L hL]
      have hsmall' : (((s + 1) * b2 : ℕ) : ℝ) * chainLen hb2 (chainInv L) ≤ 1 := by
        rw [chainInv_len hb2 L hL]; exact hn2_small
      have h := chainProd_sub_one_le_two_mul hb2 (chainInv L) hsmall'
      rwa [chainInv_len hb2 L hL] at h
    have hPnorm : matNorm hb2 (P - 1) ≤ 2 * chainLen hb2 L :=
      chainProd_sub_one_le_two_mul hb2 L hn2_small
    have hY'inv_norm : matNorm hb2 (embed hle (unitriInv Y')) ≤ n2 ^ s := by
      have h1 := embed_matNorm_le hb1 hle (unitriInv Y')
      have h2 := matNorm_inv_reduced_le hs hb1 hY'U hYred
      have h3 : n1 ^ s ≤ n2 ^ s := pow_le_pow_left₀ (by positivity) hn1_le_n2 s
      have h4 : (1 : ℝ) ≤ n2 ^ s := one_le_pow₀ hn2_ge1
      exact h1.trans (max_le h4 (h2.trans h3))
    have hX'_norm : matNorm hb2 (embed hle X') ≤ 1 := by
      have h1 := embed_matNorm_le hb1 hle X'
      have h2 := matNorm_reduced_le_one hb1 hX'U hXred
      exact h1.trans (max_le le_rfl h2)
    have hγ'_zero : ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b2,
        (b1 ≤ p.val ∨ b1 ≤ q.val) → γ' (i, p) (j, q) = 0 := by
      intro i j hij p q hpq
      have hsplit_γ' : γ' = embed hle (unitriInv Y' * X') +
          embed hle (unitriInv Y') * (unitriInv P - 1) * embed hle X' := by
        rw [hγ'_eq, mul_sub, sub_mul, mul_one, embed_mul hle (unitriInv Y') X']
        abel
      have hfirst0 : embed hle (unitriInv Y' * X') (i, p) (j, q) = 0 := by
        dsimp [embed]
        rcases hpq with hp | hq
        · rw [dif_neg (not_lt.mpr hp)]
          have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hij (congrArg Prod.fst h)
          rw [if_neg hne]
        · by_cases hp' : p.val < b1
          · rw [dif_pos hp', dif_neg (not_lt.mpr hq)]
          · rw [dif_neg hp']
            have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hij (congrArg Prod.fst h)
            rw [if_neg hne]
      have habs_lt1 : |γ' (i, p) (j, q)| < 1 := by
        rw [hsplit_γ', Matrix.add_apply, hfirst0, zero_add]
        have hnm1 := abs_le_matNorm hb2 (embed hle (unitriInv Y') * (unitriInv P - 1) * embed hle X') (i, p) (j, q)
        have hnm2 := matNorm_mul_le hb2 (embed hle (unitriInv Y') * (unitriInv P - 1)) (embed hle X')
        have hnm3 := matNorm_mul_le hb2 (embed hle (unitriInv Y')) (unitriInv P - 1)
        have hbound : matNorm hb2 (embed hle (unitriInv Y') * (unitriInv P - 1) * embed hle X') ≤
            2 * n2 ^ (s + 2) * chainLen hb2 L := by
          have hstep1 : matNorm hb2 (embed hle (unitriInv Y') * (unitriInv P - 1)) ≤
              n2 * n2 ^ s * (2 * chainLen hb2 L) := by
            calc matNorm hb2 (embed hle (unitriInv Y') * (unitriInv P - 1))
                ≤ n2 * matNorm hb2 (embed hle (unitriInv Y')) * matNorm hb2 (unitriInv P - 1) := hnm3
              _ ≤ n2 * n2 ^ s * (2 * chainLen hb2 L) := by
                  have ha := mul_le_mul_of_nonneg_left hY'inv_norm (by positivity : (0 : ℝ) ≤ n2)
                  exact mul_le_mul ha hPinv_norm (matNorm_nonneg hb2 _) (by positivity)
          calc matNorm hb2 (embed hle (unitriInv Y') * (unitriInv P - 1) * embed hle X')
              ≤ n2 * matNorm hb2 (embed hle (unitriInv Y') * (unitriInv P - 1)) * matNorm hb2 (embed hle X') := hnm2
            _ ≤ n2 * (n2 * n2 ^ s * (2 * chainLen hb2 L)) * 1 := by
                have hb := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ n2)
                exact mul_le_mul hb hX'_norm (matNorm_nonneg hb2 _)
                  (mul_nonneg (by positivity) (mul_nonneg (by positivity)
                    (mul_nonneg (by norm_num) (chainLen_nonneg hb2 L))))
            _ = 2 * n2 ^ (s + 2) * chainLen hb2 L := by ring
        exact (hnm1.trans hbound).trans_lt hbig
      obtain ⟨z, hz⟩ := hγ'I (i, p) (j, q)
      rw [hz] at habs_lt1 ⊢
      have hz0 : z = 0 := by
        have h1 : |(z : ℝ)| < 1 := habs_lt1
        have h2 : |z| < 1 := by exact_mod_cast h1
        rw [abs_lt] at h2
        omega
      simp [hz0]
    obtain ⟨γ0, hγ0U, hγ0eq, hγ0I_fn⟩ := exists_unembed hle hγ'U hγ'_zero
    have hγ0I : IsInt γ0 := hγ0I_fn hγ'I
    let E0 : Mat s b1 := X' * unitriInv (Y' * γ0)
    have hE0U : IsU s b1 E0 := isU_mul hX'U (isU_unitriInv (isU_mul hY'U hγ0U))
    have hE0_emb : embed hle E0 = P := by
      have h1 : P * embed hle (Y' * γ0) = embed hle X' := by
        rw [embed_mul, hγ0eq, hrel]
      calc embed hle E0
          = embed hle X' * unitriInv (embed hle (Y' * γ0)) := by
              dsimp [E0]; rw [embed_mul, embed_unitriInv hle (isU_mul hY'U hγ0U)]
        _ = (P * embed hle (Y' * γ0)) * unitriInv (embed hle (Y' * γ0)) := by rw [h1]
        _ = P * (embed hle (Y' * γ0) * unitriInv (embed hle (Y' * γ0))) := Matrix.mul_assoc ..
        _ = P := by rw [unitriInv_mul_cancel (embed_isU hle (isU_mul hY'U hγ0U)), mul_one]
    have hE0_bd : ∀ u v, |(E0 - 1) u v| ≤ 2 * chainLen hb2 L := by
      intro ⟨i, p⟩ ⟨j, q⟩
      have hpe : (E0 - 1) (i, p) (j, q) =
          (P - 1) (i, ⟨p.val, lt_of_lt_of_le p.isLt hle⟩) (j, ⟨q.val, lt_of_lt_of_le q.isLt hle⟩) := by
        rw [← hE0_emb]
        simp [Matrix.sub_apply, embed, p.isLt, q.isLt, Matrix.one_apply]
        by_cases h1 : i = j ∧ p = q
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · have h2 : ¬(i = j ∧ p.val = q.val) := fun ⟨hi, hpq⟩ => h1 ⟨hi, Fin.ext hpq⟩
          simp [h1, h2]
      rw [hpe]
      exact (abs_le_matNorm hb2 (P - 1) _ _).trans hPnorm
    have hX'_eq : E0 * (Y' * γ0) = X' := by
      dsimp [E0]
      rw [Matrix.mul_assoc, mul_unitriInv_cancel (isU_mul hY'U hγ0U), mul_one]
    calc |F X - F Y|
        = |F X' - F (Y' * γ0)| := by
            dsimp [X', Y']
            rw [hFgam X γX hX hγXU hγXI, hFgam (Y * γY) γ0 hY'U hγ0U hγ0I, hFgam Y γY hY hγYU hγYI]
      _ = |F (E0 * (Y' * γ0)) - F (Y' * γ0)| := by rw [hX'_eq]
      _ ≤ M1 * (2 * chainLen hb2 L) :=
          hFlip (Y' * γ0) E0 (isU_mul hY'U hγ0U) hE0U (2 * chainLen hb2 L)
            (mul_nonneg (by norm_num) (chainLen_nonneg hb2 L)) hE0_bd
      _ = (2 * M1) * chainLen hb2 L := by ring
      _ ≤ L0 * chainLen hb2 L :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (chainLen_nonneg hb2 L)

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  open Finset OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 in
  intro s b1 b2 M1 M2 φ hs hb1 hle hM1 hM2 IsU' IsN' hnil
  obtain ⟨g1, F1, hg1U, hg1poly, hF1bd, hF1gam, hF1lip, hφeq⟩ := hnil
  have hb2 : 1 ≤ b2 := hb1.trans hle
  set L0 : ℝ := max (2 * M1) (4 * (((s + 1) * b2 : ℝ) ^ (s + 2)))
  have hL0_pos : 0 < L0 := by
    have : (0 : ℝ) < 2 * M1 := by linarith
    exact lt_of_lt_of_le this (le_max_left _ _)
  have h2L0_le_M2 : 2 * L0 ≤ M2 := by
    have h1 : 4 * M1 ≤ M2 := (le_max_left _ _).trans hM2
    have h2 : 8 * (((s + 1) * b2 : ℝ) ^ (s + 2)) ≤ M2 := (le_max_right _ _).trans hM2
    dsimp [L0]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply max_le <;> linarith
  let Sset (Z : Mat s b2) : Set ℝ :=
    { v : ℝ | ∃ (Y : Mat s b1) (γ : Mat s b2), IsU s b1 Y ∧ IsU s b2 γ ∧ IsInt γ ∧
      v = F1 Y + L0 * dR hb2 Z (embed hle Y * γ) }
  have hSset_ne : ∀ Z : Mat s b2, (Sset Z).Nonempty := by
    intro Z
    exact ⟨F1 1 + L0 * dR hb2 Z (embed hle 1 * 1), 1, 1, isU_one s b1, isU_one s b2, isInt_one s b2, rfl⟩
  have hSset_bdd : ∀ Z : Mat s b2, BddBelow (Sset Z) := by
    intro Z
    refine ⟨-1, ?_⟩
    rintro v ⟨Y, γ, hYU, _, _, rfl⟩
    have h1 : -1 ≤ F1 Y := (abs_le.mp (hF1bd Y hYU)).1
    have h2 : 0 ≤ L0 * dR hb2 Z (embed hle Y * γ) := mul_nonneg hL0_pos.le (dR_nonneg hb2 _ _)
    linarith
  let Fraw (Z : Mat s b2) : ℝ := sInf (Sset Z)
  let F2 (Z : Mat s b2) : ℝ := max (-1) (min 1 (Fraw Z))
  let g2 (n : ℕ) : Mat s b2 := embed hle (g1 n)
  refine ⟨g2, F2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact embed_isU hle (hg1U n)
  · intro i j hij p q
    by_cases hp : p.val < b1
    · by_cases hq : q.val < b1
      · obtain ⟨P, hPdeg, hPeval⟩ := hg1poly i j hij ⟨p.val, hp⟩ ⟨q.val, hq⟩
        refine ⟨P, hPdeg, fun n => ?_⟩
        dsimp [g2, embed]
        rw [dif_pos hp, dif_pos hq]
        exact hPeval n
      · refine ⟨0, by simp, fun n => ?_⟩
        dsimp [g2, embed]
        rw [dif_pos hp, dif_neg hq]
        simp
    · refine ⟨0, by simp, fun n => ?_⟩
      dsimp [g2, embed]
      rw [dif_neg hp]
      have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hij (congrArg Prod.fst h)
      rw [if_neg hne]
      simp
  · intro X _
    dsimp [F2]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro X γ hXU hγU hγI
    dsimp [F2, Fraw]
    congr 3
    ext v
    constructor
    · rintro ⟨Y, γ1, hYU, hγ1U, hγ1I, rfl⟩
      refine ⟨Y, γ1 * unitriInv γ, hYU, isU_mul hγ1U (isU_unitriInv hγU),
        isInt_mul hγ1I (isInt_unitriInv hγI), ?_⟩
      congr 2
      have h := dR_right_inv hb2 (X := X * γ) (Y := embed hle Y * γ1) (Z := unitriInv γ) (isU_unitriInv hγU)
      rw [Matrix.mul_assoc, unitriInv_mul_cancel hγU, mul_one, Matrix.mul_assoc] at h
      exact h.symm
    · rintro ⟨Y, γ1, hYU, hγ1U, hγ1I, rfl⟩
      refine ⟨Y, γ1 * γ, hYU, isU_mul hγ1U hγU, isInt_mul hγ1I hγI, ?_⟩
      congr 2
      have h := dR_right_inv hb2 (X := X) (Y := embed hle Y * γ1) (Z := γ) hγU
      rw [Matrix.mul_assoc] at h
      exact h.symm
  · intro X E hXU hEU δ hδ hEbd
    set n2 : ℝ := (((s + 1) * b2 : ℕ) : ℝ)
    by_cases hsmall : n2 * δ ≤ 1 / 2
    · have hEnorm : matNorm hb2 (E - 1) ≤ δ := (matNorm_le_iff hb2 (E - 1)).mpr hEbd
      have hEinv : matNorm hb2 (unitriInv E - 1) ≤ 2 * δ := by
        have h1 : n2 * matNorm hb2 (E - 1) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hEnorm (by positivity : (0 : ℝ) ≤ n2)).trans hsmall
        exact (matNorm_inv_sub_one_le hb2 hEU h1).trans (by linarith)
      have hstep : stepCost hb2 E ≤ 2 * δ := max_le (by linarith) hEinv
      have hraw_le : ∀ A B : Mat s b2, IsU s b2 A → IsU s b2 B →
          Fraw A - Fraw B ≤ L0 * dR hb2 A B := by
        intro A B hAU hBU
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
        refine le_csInf (hSset_ne B) ?_
        rintro v ⟨Y, γ, hYU, hγU, hγI, rfl⟩
        have hmem : F1 Y + L0 * dR hb2 A (embed hle Y * γ) ∈ Sset A :=
          ⟨Y, γ, hYU, hγU, hγI, rfl⟩
        have h1 : Fraw A ≤ F1 Y + L0 * dR hb2 A (embed hle Y * γ) :=
          csInf_le (hSset_bdd A) hmem
        have htri := dR_triangle hb2 hAU hBU (isU_mul (embed_isU hle hYU) hγU)
        have h2 : L0 * dR hb2 A (embed hle Y * γ) ≤
            L0 * dR hb2 A B + L0 * dR hb2 B (embed hle Y * γ) := by
          have := mul_le_mul_of_nonneg_left htri hL0_pos.le
          linarith
        linarith
      have hEXU : IsU s b2 (E * X) := isU_mul hEU hXU
      have hd1 : dR hb2 (E * X) X ≤ 2 * δ := (dR_left_mul_le hb2 hEU).trans hstep
      have hd2 : dR hb2 X (E * X) ≤ 2 * δ := by rw [dR_symm]; exact hd1
      have hraw_abs : |Fraw (E * X) - Fraw X| ≤ L0 * (2 * δ) := by
        rw [abs_le]
        constructor
        · have h := hraw_le X (E * X) hXU hEXU
          have hmul := mul_le_mul_of_nonneg_left hd2 hL0_pos.le
          linarith
        · have h := hraw_le (E * X) X hEXU hXU
          have hmul := mul_le_mul_of_nonneg_left hd1 hL0_pos.le
          linarith
      have hclamp : |F2 (E * X) - F2 X| ≤ |Fraw (E * X) - Fraw X| := by
        dsimp [F2]
        have h1 : |max (-1) (min 1 (Fraw (E * X))) - max (-1) (min 1 (Fraw X))| ≤
            |min 1 (Fraw (E * X)) - min 1 (Fraw X)| := by
          rw [max_comm (-1), max_comm (-1)]
          exact abs_max_sub_max_le_abs _ _ _
        have h2 : |min 1 (Fraw (E * X)) - min 1 (Fraw X)| ≤ |Fraw (E * X) - Fraw X| := by
          set a := Fraw (E * X)
          set b := Fraw X
          have hle1 : a - b ≤ |a - b| := le_abs_self _
          have hle2 : -(a - b) ≤ |a - b| := neg_le_abs _
          rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
          · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
          · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]; linarith
          · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith)]; linarith
          · rw [min_eq_right ha, min_eq_right hb]
        exact h1.trans h2
      calc |F2 (E * X) - F2 X| ≤ |Fraw (E * X) - Fraw X| := hclamp
        _ ≤ L0 * (2 * δ) := hraw_abs
        _ = (2 * L0) * δ := by ring
        _ ≤ M2 * δ := mul_le_mul_of_nonneg_right h2L0_le_M2 hδ
    · push Not at hsmall
      have hbd1 : |F2 (E * X)| ≤ 1 := by
        dsimp [F2]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hbd2 : |F2 X| ≤ 1 := by
        dsimp [F2]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have h4n2 : 4 * n2 ≤ M2 := by
        have h1 : n2 ^ 1 ≤ n2 ^ (s + 2) := by
          have hn2_ge1 : (1 : ℝ) ≤ n2 := by
            have : 1 ≤ (s + 1) * b2 := Nat.mul_pos (by omega) hb2
            dsimp [n2]; exact_mod_cast this
          exact pow_le_pow_right₀ hn2_ge1 (by omega)
        rw [pow_one] at h1
        have hcast : (((s + 1) * b2 : ℝ) ^ (s + 2)) = n2 ^ (s + 2) := by
          dsimp [n2]; push_cast; rfl
        have h2 : 8 * n2 ^ (s + 2) ≤ M2 := by rw [← hcast]; exact (le_max_right _ _).trans hM2
        have hn2_pos : 0 < n2 := by
          have : 0 < (s + 1) * b2 := Nat.mul_pos (by omega) hb2
          dsimp [n2]; exact_mod_cast this
        nlinarith
      calc |F2 (E * X) - F2 X| ≤ |F2 (E * X)| + |F2 X| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hbd1 hbd2
        _ = 2 := by norm_num
        _ ≤ 4 * n2 * δ := by linarith
        _ ≤ M2 * δ := mul_le_mul_of_nonneg_right h4n2 hδ
  · intro n
    rw [hφeq n]
    symm
    have hX : IsU s b1 (g1 n) := hg1U n
    have hFraw_eq : Fraw (embed hle (g1 n)) = F1 (g1 n) := by
      apply le_antisymm
      · have hmem : F1 (g1 n) + L0 * dR hb2 (embed hle (g1 n)) (embed hle (g1 n) * 1) ∈
            Sset (embed hle (g1 n)) :=
          ⟨g1 n, 1, hX, isU_one s b2, isInt_one s b2, rfl⟩
        have h := csInf_le (hSset_bdd (embed hle (g1 n))) hmem
        simpa [mul_one, dR_self] using h
      · refine le_csInf (hSset_ne (embed hle (g1 n))) ?_
        rintro v ⟨Y, γ, hYU, hγU, hγI, rfl⟩
        have hdiff_le : F1 (g1 n) - F1 Y ≤ L0 * dR hb2 (embed hle (g1 n)) (embed hle Y * γ) := by
          rw [← div_le_iff₀' hL0_pos]
          refine le_csInf (dR_set_nonempty hb2 (embed_isU hle hX) (isU_mul (embed_isU hle hYU) hγU)) ?_
          rintro c ⟨L, hL, hprod, rfl⟩
          rw [div_le_iff₀' hL0_pos]
          have h := F_lip_on_embed hs hb1 hle hF1bd hF1gam hF1lip hX hYU hγU hγI L hL hprod
          exact (le_abs_self _).trans h
        linarith
    dsimp [F2, g2]
    rw [hFraw_eq]
    have hbd := abs_le.mp (hF1bd (g1 n) hX)
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
