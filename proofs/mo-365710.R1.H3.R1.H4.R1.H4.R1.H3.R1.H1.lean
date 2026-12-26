import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Simplicity of the 2nd Weyl algebra over a characteristic zero field

We prove `OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1`: every ring homomorphism
`Φ : WeylAlgebra L 2 →+* D` from the 2nd Weyl algebra over a characteristic zero field `L`
into a division ring `D` is injective.
-/

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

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

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro L _ _ D _ Φ
  rw [injective_iff_map_eq_zero]
  intro w hw
  rcases OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1.nfVal_surjective (L := L) w with ⟨f, rfl⟩
  have hf0 : f = 0 :=
    OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1.ker_nfVal_eq_zero Φ
      (OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1.degF f) f le_rfl hw
  rw [hf0, OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1.nfVal_zero]
