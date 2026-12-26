import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H1

noncomputable section Weyl1

variable (L : Type) [Field L]

private abbrev W (L : Type) [Field L] := WeylAlgebra L 1

private abbrev mkW (L : Type) [Field L] : Operators L 1 →+* W L :=
  RingCon.mk' (ringConGen (WeylRel L 1))

private def wx : W L := mkW L (FreeAlgebra.ι L (.inl 0))

private def wd : W L := mkW L (FreeAlgebra.ι L (.inr 0))

private lemma weyl_rel {a b : Operators L 1} (h : WeylRel L 1 a b) : mkW L a = mkW L b :=
  Quotient.sound' (RingConGen.Rel.of _ _ h)

private lemma rel_d_x : wd L * wx L = wx L * wd L + 1 := by
  have h := weyl_rel L (WeylRel.mixed (K := L) (r := 1) 0 0)
  simpa only [wd, wx, ↓reduceIte, map_mul, map_add, map_one] using h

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
      have hcomm : b * ((m + 1 : ℕ) : R) = ((m + 1 : ℕ) : R) * b := (Nat.cast_comm (m + 1) b).symm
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

private def wmon (a b : ℕ) : W L := wx L ^ a * wd L ^ b

private lemma wmon_zero : wmon L 0 0 = 1 := by
  simp [wmon]

private lemma wmon_mul_d (a b : ℕ) : wmon L a b * wd L = wmon L a (b + 1) := by
  simp only [wmon, pow_succ, mul_assoc]

private lemma x_mul_wmon (a b : ℕ) : wx L * wmon L a b = wmon L (a + 1) b := by
  simp only [wmon, pow_succ', mul_assoc]

private lemma wmon_mul_x (a b : ℕ) :
    wmon L a b * wx L =
      wmon L (a + 1) b +
      (if b = 0 then 0 else algebraMap L (W L) (b : L) * wmon L a (b - 1)) := by
  have hdx : wd L ^ b * wx L = wx L * wd L ^ b + (b : W L) * wd L ^ (b - 1) :=
    pow_comm_gen (rel_d_x L) b
  have hmain : wmon L a b * wx L =
      wmon L (a + 1) b + (b : W L) * wmon L a (b - 1) := by
    unfold wmon
    rw [mul_assoc, hdx, mul_add, ← mul_assoc (wx L ^ a), ← pow_succ]
    congr 1
    rw [← mul_assoc (wx L ^ a), ← Nat.cast_comm b (wx L ^ a), mul_assoc]
  rw [hmain]
  split_ifs with hb
  · simp [hb]
  · rw [map_natCast]

private lemma d_mul_wmon (a b : ℕ) :
    wd L * wmon L a b =
      wmon L a (b + 1) +
      (if a = 0 then 0 else algebraMap L (W L) (a : L) * wmon L (a - 1) b) := by
  have hdx : wd L * wx L ^ a = wx L ^ a * wd L + (a : W L) * wx L ^ (a - 1) :=
    comm_pow_gen (rel_d_x L) a
  have hmain : wd L * wmon L a b =
      wmon L a (b + 1) + (a : W L) * wmon L (a - 1) b := by
    unfold wmon
    rw [← mul_assoc, hdx, add_mul, mul_assoc (wx L ^ a), ← pow_succ', mul_assoc]
  rw [hmain]
  split_ifs with ha
  · simp [ha]
  · rw [map_natCast]

private def nfVal (f : (ℕ × ℕ) →₀ L) : W L :=
  f.sum (fun p c => algebraMap L (W L) c * wmon L p.1 p.2)

private lemma nfVal_zero : nfVal L 0 = 0 := by
  simp [nfVal]

private lemma nfVal_add (f g : (ℕ × ℕ) →₀ L) : nfVal L (f + g) = nfVal L f + nfVal L g := by
  unfold nfVal
  apply Finsupp.sum_add_index'
  · intro p; simp
  · intro p c1 c2; rw [map_add, add_mul]

private lemma nfVal_single (p : ℕ × ℕ) (c : L) :
    nfVal L (Finsupp.single p c) = algebraMap L (W L) c * wmon L p.1 p.2 := by
  unfold nfVal
  rw [Finsupp.sum_single_index]
  simp

private lemma nfVal_smul (a : L) (f : (ℕ × ℕ) →₀ L) :
    nfVal L (a • f) = algebraMap L (W L) a * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [nfVal_zero]
  | add f g hf hg => rw [smul_add, nfVal_add, nfVal_add, mul_add, hf, hg]
  | single p c =>
    rw [Finsupp.smul_single, nfVal_single, nfVal_single, smul_eq_mul, map_mul, mul_assoc]

private lemma nfVal_surjective : Function.Surjective (nfVal L) := by
  have hmul_gen : ∀ (f : (ℕ × ℕ) →₀ L) (g : Fin 1 ⊕ Fin 1),
      ∃ f' : (ℕ × ℕ) →₀ L, nfVal L f' = nfVal L f * mkW L (FreeAlgebra.ι L g) := by
    intro f g
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp [nfVal_zero]⟩
    | add f1 f2 h1 h2 =>
      rcases h1 with ⟨f1', hf1⟩
      rcases h2 with ⟨f2', hf2⟩
      exact ⟨f1' + f2', by rw [nfVal_add, hf1, hf2, nfVal_add, add_mul]⟩
    | single p c =>
      rw [nfVal_single]
      cases g with
      | inl i =>
        fin_cases i
        change ∃ f', nfVal L f' = algebraMap L (W L) c * wmon L p.1 p.2 * wx L
        rw [mul_assoc, wmon_mul_x]
        by_cases hp2 : p.2 = 0
        · refine ⟨Finsupp.single (p.1 + 1, p.2) c, ?_⟩
          simp [hp2, nfVal_single]
        · refine ⟨Finsupp.single (p.1 + 1, p.2) c +
              Finsupp.single (p.1, p.2 - 1) (c * (p.2 : L)), ?_⟩
          rw [nfVal_add, nfVal_single, nfVal_single, if_neg hp2, mul_add, map_mul, mul_assoc]
      | inr i =>
        fin_cases i
        change ∃ f', nfVal L f' = algebraMap L (W L) c * wmon L p.1 p.2 * wd L
        refine ⟨Finsupp.single (p.1, p.2 + 1) c, ?_⟩
        rw [nfVal_single, mul_assoc, wmon_mul_d]
  have hmul_free : ∀ (q : Operators L 1) (f : (ℕ × ℕ) →₀ L),
      ∃ f' : (ℕ × ℕ) →₀ L, nfVal L f' = nfVal L f * mkW L q := by
    intro q
    induction q using FreeAlgebra.induction with
    | grade0 a =>
      intro f
      refine ⟨a • f, ?_⟩
      have h1 : mkW L (algebraMap L (Operators L 1) a) = algebraMap L (W L) a := rfl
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
  rcases hmul_free q (Finsupp.single (0, 0) (1 : L)) with ⟨f', hf'⟩
  refine ⟨f', ?_⟩
  have h1 : nfVal L (Finsupp.single (0, 0) (1 : L)) = 1 := by
    rw [nfVal_single, map_one, one_mul, wmon_zero]
  rw [hf', h1, one_mul]
  rfl

/-! Part 1: Simplicity of WeylAlgebra L 1 in characteristic zero -/

private def derivX (f : (ℕ × ℕ) →₀ L) : (ℕ × ℕ) →₀ L :=
  f.sum (fun p c => if p.1 = 0 then 0 else Finsupp.single (p.1 - 1, p.2) ((p.1 : L) * c))

private def derivD (f : (ℕ × ℕ) →₀ L) : (ℕ × ℕ) →₀ L :=
  f.sum (fun p c => if p.2 = 0 then 0 else Finsupp.single (p.1, p.2 - 1) ((p.2 : L) * c))

private lemma derivX_zero : derivX L 0 = 0 := by simp [derivX]

private lemma derivD_zero : derivD L 0 = 0 := by simp [derivD]

private lemma derivX_add (f g : (ℕ × ℕ) →₀ L) :
    derivX L (f + g) = derivX L f + derivX L g := by
  unfold derivX
  apply Finsupp.sum_add_index'
  · intro p; split_ifs <;> simp
  · intro p c1 c2
    split_ifs
    · simp
    · rw [mul_add, Finsupp.single_add]

private lemma derivD_add (f g : (ℕ × ℕ) →₀ L) :
    derivD L (f + g) = derivD L f + derivD L g := by
  unfold derivD
  apply Finsupp.sum_add_index'
  · intro p; split_ifs <;> simp
  · intro p c1 c2
    split_ifs
    · simp
    · rw [mul_add, Finsupp.single_add]

private lemma derivX_single (p : ℕ × ℕ) (c : L) :
    derivX L (Finsupp.single p c) =
      if p.1 = 0 then 0 else Finsupp.single (p.1 - 1, p.2) ((p.1 : L) * c) := by
  unfold derivX
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma derivD_single (p : ℕ × ℕ) (c : L) :
    derivD L (Finsupp.single p c) =
      if p.2 = 0 then 0 else Finsupp.single (p.1, p.2 - 1) ((p.2 : L) * c) := by
  unfold derivD
  rw [Finsupp.sum_single_index]
  split_ifs <;> simp

private lemma nfVal_derivX (f : (ℕ × ℕ) →₀ L) :
    nfVal L (derivX L f) = wd L * nfVal L f - nfVal L f * wd L := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivX_zero, nfVal_zero]
  | add f g hf hg => rw [derivX_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single p c =>
    rw [derivX_single, nfVal_single, ← mul_assoc (wd L), ← alg_comm L c (wd L), mul_assoc,
      d_mul_wmon, mul_assoc, wmon_mul_d, mul_add]
    split_ifs with hp1
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (p.1 : L) c, map_mul, mul_assoc]
      abel

private lemma nfVal_derivD (f : (ℕ × ℕ) →₀ L) :
    nfVal L (derivD L f) = nfVal L f * wx L - wx L * nfVal L f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivD_zero, nfVal_zero]
  | add f g hf hg => rw [derivD_add, nfVal_add, nfVal_add, hf, hg, mul_add, add_mul]; abel
  | single p c =>
    rw [derivD_single, nfVal_single, ← mul_assoc (wx L), ← alg_comm L c (wx L),
      mul_assoc (algebraMap L (W L) c) (wx L), x_mul_wmon,
      mul_assoc (algebraMap L (W L) c), wmon_mul_x, mul_add]
    split_ifs with hp2
    · simp [nfVal_zero]
    · rw [nfVal_single, mul_comm (p.2 : L) c, map_mul, mul_assoc]
      abel

private lemma derivX_apply (f : (ℕ × ℕ) →₀ L) (p : ℕ × ℕ) :
    derivX L f p = ((p.1 + 1 : ℕ) : L) * f (p.1 + 1, p.2) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivX_zero]
  | add f g hf hg => simp only [derivX_add, Finsupp.add_apply, hf, hg, mul_add]
  | single q c =>
    rw [derivX_single]
    by_cases h0 : q.1 = 0
    · rw [if_pos h0, Finsupp.zero_apply]
      have hne : (p.1 + 1, p.2) ≠ q := by
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
    · rw [if_neg h0]
      by_cases heq : (q.1 - 1, q.2) = p
      · have hq : q = (p.1 + 1, p.2) := by
          rcases p with ⟨a, b⟩; rcases q with ⟨qa, qb⟩
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp at h1 h2; apply Prod.ext <;> omega
        subst hq
        rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne : (p.1 + 1, p.2) ≠ q := by
          intro h; apply heq
          rcases p with ⟨a, b⟩; rcases q with ⟨qa, qb⟩
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp at h1 h2; apply Prod.ext <;> omega
        rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne hne, mul_zero]

private lemma derivD_apply (f : (ℕ × ℕ) →₀ L) (p : ℕ × ℕ) :
    derivD L f p = ((p.2 + 1 : ℕ) : L) * f (p.1, p.2 + 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivD_zero]
  | add f g hf hg => simp only [derivD_add, Finsupp.add_apply, hf, hg, mul_add]
  | single q c =>
    rw [derivD_single]
    by_cases h0 : q.2 = 0
    · rw [if_pos h0, Finsupp.zero_apply]
      have hne : (p.1, p.2 + 1) ≠ q := by
        intro h; have := congrArg Prod.snd h; dsimp at this; omega
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
    · rw [if_neg h0]
      by_cases heq : (q.1, q.2 - 1) = p
      · have hq : q = (p.1, p.2 + 1) := by
          rcases p with ⟨a, b⟩; rcases q with ⟨qa, qb⟩
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp at h1 h2; apply Prod.ext <;> omega
        subst hq
        rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne : (p.1, p.2 + 1) ≠ q := by
          intro h; apply heq
          rcases p with ⟨a, b⟩; rcases q with ⟨qa, qb⟩
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp at h1 h2; apply Prod.ext <;> omega
        rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne hne, mul_zero]

private def pdeg (p : ℕ × ℕ) : ℕ := p.1 + p.2

private def degF {L : Type} [Field L] (f : (ℕ × ℕ) →₀ L) : ℕ :=
  f.support.sup pdeg

private lemma degF_derivX_lt (f : (ℕ × ℕ) →₀ L) (hd : 0 < degF f) :
    degF (derivX L f) < degF f := by
  refine (Finset.sup_lt_iff hd).mpr (fun p hp => ?_)
  rw [Finsupp.mem_support_iff, derivX_apply] at hp
  have hne : f (p.1 + 1, p.2) ≠ 0 := fun h0 => hp (by rw [h0, mul_zero])
  have hle : pdeg (p.1 + 1, p.2) ≤ degF f := Finset.le_sup (Finsupp.mem_support_iff.mpr hne)
  unfold pdeg at hle ⊢
  omega

private lemma degF_derivD_lt (f : (ℕ × ℕ) →₀ L) (hd : 0 < degF f) :
    degF (derivD L f) < degF f := by
  refine (Finset.sup_lt_iff hd).mpr (fun p hp => ?_)
  rw [Finsupp.mem_support_iff, derivD_apply] at hp
  have hne : f (p.1, p.2 + 1) ≠ 0 := fun h0 => hp (by rw [h0, mul_zero])
  have hle : pdeg (p.1, p.2 + 1) ≤ degF f := Finset.le_sup (Finsupp.mem_support_iff.mpr hne)
  unfold pdeg at hle ⊢
  omega

private lemma ker_nfVal_eq_zero [CharZero L] {D : Type} [DivisionRing D] (Φ : W L →+* D) :
    ∀ n : ℕ, ∀ f : (ℕ × ℕ) →₀ L, degF f ≤ n → Φ (nfVal L f) = 0 → f = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hdeg hΦ
    by_contra hne
    have hzero : ∀ p ∈ f.support, p = (0, 0) := by
      intro p hp
      have hle : pdeg p ≤ 0 := le_trans (Finset.le_sup hp) hdeg
      unfold pdeg at hle
      rcases p with ⟨a, b⟩
      apply Prod.ext <;> dsimp at hle ⊢ <;> omega
    have hf0 : f = Finsupp.single (0, 0) (f (0, 0)) := by
      ext p
      by_cases hp : p = (0, 0)
      · subst hp; simp
      · rw [Finsupp.single_eq_of_ne (Ne.symm hp).symm]
        by_contra hfp
        exact hp (hzero p (Finsupp.mem_support_iff.mpr hfp))
    have hc_ne : f (0, 0) ≠ 0 := by
      intro hc0
      apply hne
      rw [hf0, hc0, Finsupp.single_zero]
    have hval : nfVal L f = algebraMap L (W L) (f (0, 0)) := by
      nth_rw 1 [hf0]
      rw [nfVal_single, wmon_zero, mul_one]
    have h1 : (1 : D) = 0 := by
      have h1w : algebraMap L (W L) (f (0, 0) * (f (0, 0))⁻¹) = 1 := by
        rw [mul_inv_cancel₀ hc_ne, map_one]
      calc (1 : D) = Φ 1 := (map_one Φ).symm
        _ = Φ (algebraMap L (W L) (f (0, 0) * (f (0, 0))⁻¹)) := by rw [h1w]
        _ = Φ (algebraMap L (W L) (f (0, 0))) * Φ (algebraMap L (W L) (f (0, 0))⁻¹) := by
            rw [map_mul, map_mul]
        _ = 0 * Φ (algebraMap L (W L) (f (0, 0))⁻¹) := by rw [← hval, hΦ]
        _ = 0 := zero_mul _
    exact one_ne_zero h1
  | succ k ih =>
    intro f hdeg hΦ
    by_cases hd0 : degF f = 0
    · exact ih f (by omega) hΦ
    · have hpos : 0 < degF f := Nat.pos_of_ne_zero hd0
      have hdx0 : derivX L f = 0 := by
        have hlt := degF_derivX_lt L f hpos
        apply ih (derivX L f) (by omega)
        rw [nfVal_derivX, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
      have hdd0 : derivD L f = 0 := by
        have hlt := degF_derivD_lt L f hpos
        apply ih (derivD L f) (by omega)
        rw [nfVal_derivD, map_sub, map_mul, map_mul, hΦ, mul_zero, zero_mul, sub_self]
      by_contra hne
      have hnonempty : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
      rcases Finset.exists_mem_eq_sup f.support hnonempty pdeg with ⟨p0, hp0_mem, hp0_deg⟩
      have hp0_pos : 0 < p0.1 + p0.2 := by change 0 < pdeg p0; rw [← hp0_deg]; exact hpos
      have hfp0_ne : f p0 ≠ 0 := Finsupp.mem_support_iff.mp hp0_mem
      by_cases ha : 0 < p0.1
      · have hval := congrArg (fun g : (ℕ × ℕ) →₀ L => g (p0.1 - 1, p0.2)) hdx0
        rw [derivX_apply, Finsupp.zero_apply] at hval
        have hpair : (p0.1 - 1 + 1, p0.2) = p0 := by
          rcases p0 with ⟨a, b⟩; exact Prod.ext (by dsimp at ha; omega) rfl
        rw [hpair] at hval
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hfp0_ne hval
      · have hb : 0 < p0.2 := by omega
        have hval := congrArg (fun g : (ℕ × ℕ) →₀ L => g (p0.1, p0.2 - 1)) hdd0
        rw [derivD_apply, Finsupp.zero_apply] at hval
        have hpair : (p0.1, p0.2 - 1 + 1) = p0 := by
          rcases p0 with ⟨a, b⟩; exact Prod.ext rfl (by dsimp at hb; omega)
        rw [hpair] at hval
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hfp0_ne hval

theorem weyl1_injective [CharZero L] (D : Type) [DivisionRing D] (Φ : W L →+* D) :
    Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rcases nfVal_surjective L w with ⟨f, rfl⟩
  have hf0 : f = 0 := ker_nfVal_eq_zero L Φ (degF f) f le_rfl hw
  rw [hf0, nfVal_zero]

/-! Part 2: Differential representation, PBW basis, domain property, and right Ore localization -/

private def diffRep : W L →ₐ[L] Module.End L (Polynomial L) :=
  RingCon.liftₐ (ringConGen (WeylRel L 1))
    (FreeAlgebra.lift L (Sum.elim
      (fun _ => LinearMap.mulLeft L Polynomial.X)
      (fun _ => Polynomial.derivative))) <| by
    grw [RingCon.ringConGen_le]
    intro a b h
    cases h with
    | positions i j =>
      fin_cases i; fin_cases j; rfl
    | derivatives i j =>
      fin_cases i; fin_cases j; rfl
    | mixed i j =>
      fin_cases i; fin_cases j
      apply LinearMap.ext
      intro f
      simp [Module.End.mul_apply, LinearMap.mulLeft_apply, add_comm]

private lemma diffRep_wx (f : Polynomial L) : diffRep L (wx L) f = Polynomial.X * f := by
  have h : diffRep L (RingCon.mkₐ L (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inl 0))) =
      LinearMap.mulLeft L Polynomial.X := by
    simp [diffRep]
  exact congrArg (fun φ : Module.End L (Polynomial L) => φ f) h

private lemma diffRep_wd (f : Polynomial L) : diffRep L (wd L) f = Polynomial.derivative f := by
  have h : diffRep L (RingCon.mkₐ L (ringConGen (WeylRel L 1)) (FreeAlgebra.ι L (.inr 0))) =
      Polynomial.derivative := by
    simp [diffRep]
  exact congrArg (fun φ : Module.End L (Polynomial L) => φ f) h

private lemma diffRep_wx_pow (a : ℕ) (f : Polynomial L) :
    diffRep L (wx L ^ a) f = Polynomial.X ^ a * f := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_succ, map_mul, Module.End.mul_apply, diffRep_wx, ih]
    ring

private lemma diffRep_wd_pow_monomial (b k : ℕ) (c : L) :
    diffRep L (wd L ^ b) (Polynomial.monomial k c) =
      if b ≤ k then Polynomial.monomial (k - b) (c * (k.descFactorial b : L)) else 0 := by
  induction b generalizing k c with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, diffRep_wd, ih]
    by_cases hb : b ≤ k
    · rw [if_pos hb, Polynomial.derivative_monomial]
      by_cases hbs : b + 1 ≤ k
      · rw [if_pos hbs]
        have hsub : k - b - 1 = k - (b + 1) := by omega
        rw [hsub, mul_assoc, ← Nat.cast_mul, mul_comm (k.descFactorial b),
          ← Nat.descFactorial_succ]
      · rw [if_neg hbs]
        have h0 : k - b = 0 := by omega
        simp [h0]
    · have hbs : ¬ (b + 1 ≤ k) := by omega
      simp [hb, hbs]

private lemma diffRep_wmon_self (a b : ℕ) :
    diffRep L (wmon L a b) (Polynomial.monomial b 1) =
      Polynomial.monomial a (b.factorial : L) := by
  rw [wmon, map_mul, Module.End.mul_apply, diffRep_wd_pow_monomial, if_pos le_rfl,
    Nat.sub_self, one_mul, Nat.descFactorial_self, diffRep_wx_pow,
    Polynomial.monomial_zero_left, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

private lemma diffRep_wmon_eq_zero_of_lt (a b k : ℕ) (h : k < b) :
    diffRep L (wmon L a b) (Polynomial.monomial k 1) = 0 := by
  rw [wmon, map_mul, Module.End.mul_apply, diffRep_wd_pow_monomial,
    if_neg (Nat.not_le_of_gt h), map_zero]

private lemma linearIndependent_wmon [CharZero L] :
    LinearIndependent L (fun p : ℕ × ℕ => wmon L p.1 p.2) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  rcases Finset.exists_min_image l.support Prod.snd hsupp with ⟨p0, hp0, hmin⟩
  have heval : diffRep L (Finsupp.linearCombination L (fun p : ℕ × ℕ => wmon L p.1 p.2) l)
      (Polynomial.monomial p0.2 1) = 0 := by
    rw [hl, map_zero, LinearMap.zero_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply] at heval
  have hcoeff := congrArg (fun f : Polynomial L => f.coeff p0.1) heval
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ p ∈ l.support,
      (diffRep L (l p • wmon L p.1 p.2) (Polynomial.monomial p0.2 1)).coeff p0.1 =
        if p = p0 then l p0 * (p0.2.factorial : L) else 0 := by
    intro p hp
    rw [map_smul, LinearMap.smul_apply, Polynomial.coeff_smul, smul_eq_mul]
    by_cases h2 : p.2 = p0.2
    · rw [← h2, diffRep_wmon_self, Polynomial.coeff_monomial]
      by_cases h1 : p.1 = p0.1
      · have hpeq : p = p0 := Prod.ext h1 h2
        rw [if_pos h1, if_pos hpeq, h2, hpeq]
      · have hpne : p ≠ p0 := fun h => h1 (congrArg Prod.fst h)
        rw [if_neg h1, if_neg hpne, mul_zero]
    · have hpne : p ≠ p0 := fun h => h2 (congrArg Prod.snd h)
      have hgt : p0.2 < p.2 := lt_of_le_of_ne (hmin p hp) (Ne.symm h2)
      rw [if_neg hpne, diffRep_wmon_eq_zero_of_lt L p.1 p.2 p0.2 hgt,
        Polynomial.coeff_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hp0] at hcoeff
  have hfac : (p0.2.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl0 : l p0 = 0 := (mul_eq_zero.mp hcoeff).resolve_right hfac
  exact Finsupp.mem_support_iff.mp hp0 hl0

private lemma span_wmon_eq_top :
    Submodule.span L (Set.range (fun p : ℕ × ℕ => wmon L p.1 p.2)) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rcases nfVal_surjective L w with ⟨f, rfl⟩
  unfold nfVal
  apply Submodule.sum_mem
  intro p _
  dsimp only
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

private def wBasis [CharZero L] : Module.Basis (ℕ × ℕ) L (W L) :=
  Module.Basis.mk (linearIndependent_wmon L) (le_of_eq (span_wmon_eq_top L).symm)

private lemma wBasis_apply [CharZero L] (p : ℕ × ℕ) :
    wBasis L p = wmon L p.1 p.2 := by
  simp [wBasis]

private def wFilt (k : ℕ) : Submodule L (W L) :=
  Submodule.span L { a | ∃ p : ℕ × ℕ, pdeg p ≤ k ∧ a = wmon L p.1 p.2 }

private lemma wmon_mem_wFilt {a b k : ℕ} (h : a + b ≤ k) :
    wmon L a b ∈ wFilt L k :=
  Submodule.subset_span ⟨(a, b), h, rfl⟩

private lemma wFilt_mono {k1 k2 : ℕ} (h : k1 ≤ k2) : wFilt L k1 ≤ wFilt L k2 := by
  apply Submodule.span_mono
  rintro x ⟨p, hp, rfl⟩
  exact ⟨p, le_trans hp h, rfl⟩

private lemma wBasis_repr_mem_wFilt [CharZero L] {a : W L} {k : ℕ}
    (ha : a ∈ wFilt L k) {p : ℕ × ℕ} (hp : k < pdeg p) :
    (wBasis L).repr a p = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨q, hq, rfl⟩
    rw [← wBasis_apply L q, Module.Basis.repr_self, Finsupp.single_apply]
    have hne : q ≠ p := fun h => by subst h; omega
    exact if_neg hne
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

private lemma wx_mul_mem_wFilt {k : ℕ} {a : W L} (ha : a ∈ wFilt L k) :
    wx L * a ∈ wFilt L (k + 1) := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨⟨a, b⟩, hdeg, rfl⟩
    rw [x_mul_wmon]
    exact wmon_mem_wFilt L (by unfold pdeg at hdeg; omega)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private lemma wd_mul_mem_wFilt {k : ℕ} {a : W L} (ha : a ∈ wFilt L k) :
    wd L * a ∈ wFilt L (k + 1) := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨⟨a, b⟩, hdeg, rfl⟩
    rw [d_mul_wmon]
    apply add_mem
    · exact wmon_mem_wFilt L (by unfold pdeg at hdeg; omega)
    · split_ifs with ha0
      · exact zero_mem _
      · rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (wmon_mem_wFilt L (by unfold pdeg at hdeg; omega))
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private lemma x_pow_mul_mem_wFilt :
    ∀ (a k : ℕ) {z : W L}, z ∈ wFilt L k → wx L ^ a * z ∈ wFilt L (k + a)
  | 0, k, z, hz => by simpa using hz
  | a + 1, k, z, hz => by
    rw [pow_succ', mul_assoc]
    exact wFilt_mono L (by omega) (wx_mul_mem_wFilt L (x_pow_mul_mem_wFilt a k hz))

private lemma mul_d_pow_mem_wFilt (b k : ℕ) {z : W L} (hz : z ∈ wFilt L k) :
    z * wd L ^ b ∈ wFilt L (k + b) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨a1, b1⟩, hdeg, rfl⟩
    have hmul : wmon L a1 b1 * wd L ^ b = wmon L a1 (b1 + b) := by
      simp only [wmon, mul_assoc, pow_add]
    rw [hmul]
    exact wmon_mem_wFilt L (by unfold pdeg at hdeg; omega)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma d_pow_mul_x_pow_sub_mem (b a : ℕ) :
    wd L ^ b * wx L ^ a - wmon L a b ∈ wFilt L (a + b - 1) ∧
    (a + b = 0 → wd L ^ b * wx L ^ a - wmon L a b = 0) := by
  induction b with
  | zero =>
    simp [wmon]
  | succ b ih =>
    rcases ih with ⟨hmem', hzero'⟩
    have hrem1 : wd L * (wd L ^ b * wx L ^ a - wmon L a b) ∈ wFilt L (a + (b + 1) - 1) := by
      by_cases hz : a + b = 0
      · rw [hzero' hz, mul_zero]; exact zero_mem _
      · exact wFilt_mono L (by omega) (wd_mul_mem_wFilt L hmem')
    have hrem2 : wd L * wmon L a b - wmon L a (b + 1) ∈ wFilt L (a + (b + 1) - 1) := by
      rw [d_mul_wmon, add_sub_cancel_left]
      split_ifs with ha0
      · exact zero_mem _
      · rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (wmon_mem_wFilt L (by omega))
    have hid : wd L ^ (b + 1) * wx L ^ a - wmon L a (b + 1) =
        wd L * (wd L ^ b * wx L ^ a - wmon L a b) + (wd L * wmon L a b - wmon L a (b + 1)) := by
      rw [pow_succ', mul_assoc, mul_sub]; abel
    refine ⟨?_, fun h0 => by omega⟩
    rw [hid]
    exact add_mem hrem1 hrem2

private lemma wmon_mul_sub_mem (a1 b1 a2 b2 : ℕ) :
    wmon L a1 b1 * wmon L a2 b2 - wmon L (a1 + a2) (b1 + b2) ∈
      wFilt L (a1 + b1 + (a2 + b2) - 1) ∧
    (a1 + b1 + (a2 + b2) = 0 →
      wmon L a1 b1 * wmon L a2 b2 - wmon L (a1 + a2) (b1 + b2) = 0) := by
  rcases d_pow_mul_x_pow_sub_mem L b1 a2 with ⟨hmem, hzero⟩
  have hid : wmon L a1 b1 * wmon L a2 b2 - wmon L (a1 + a2) (b1 + b2) =
      wx L ^ a1 * (wd L ^ b1 * wx L ^ a2 - wmon L a2 b1) * wd L ^ b2 := by
    simp only [wmon, mul_sub, sub_mul, mul_assoc, pow_add]
  refine ⟨?_, ?_⟩
  · by_cases hz : a2 + b1 = 0
    · rw [hid, hzero hz, mul_zero, zero_mul]; exact zero_mem _
    · rw [hid]
      have ha1 := x_pow_mul_mem_wFilt L a1 (a2 + b1 - 1) hmem
      have ha2 := mul_d_pow_mem_wFilt L b2 _ ha1
      exact wFilt_mono L (by omega) ha2
  · intro h0
    have hz : a2 + b1 = 0 := by omega
    rw [hid, hzero hz, mul_zero, zero_mul]

private lemma wFilt_mul_mem {k1 k2 : ℕ} {a b : W L}
    (ha : a ∈ wFilt L k1) (hb : b ∈ wFilt L k2) : a * b ∈ wFilt L (k1 + k2) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨a1, b1⟩, hd1, rfl⟩
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨a2, b2⟩, hd2, rfl⟩
      have hsub := (wmon_mul_sub_mem L a1 b1 a2 b2).1
      have hlead : wmon L (a1 + a2) (b1 + b2) ∈ wFilt L (k1 + k2) :=
        wmon_mem_wFilt L (by unfold pdeg at hd1 hd2; omega)
      have hrem : wmon L a1 b1 * wmon L a2 b2 - wmon L (a1 + a2) (b1 + b2) ∈ wFilt L (k1 + k2) :=
        wFilt_mono L (by unfold pdeg at hd1 hd2; omega) hsub
      have hsplit : wmon L a1 b1 * wmon L a2 b2 =
          (wmon L a1 b1 * wmon L a2 b2 - wmon L (a1 + a2) (b1 + b2)) +
            wmon L (a1 + a2) (b1 + b2) := by abel
      rw [hsplit]
      exact add_mem hrem hlead
    | zero => simp
    | add y1 y2 _ _ hy1 hy2 => rw [mul_add]; exact add_mem hy1 hy2
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x1 x2 _ _ hx1 hx2 => rw [add_mul]; exact add_mem hx1 hx2
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma exists_mem_wFilt (a : W L) : ∃ k : ℕ, a ∈ wFilt L k := by
  rcases nfVal_surjective L a with ⟨f, rfl⟩
  refine ⟨degF f, ?_⟩
  unfold nfVal
  apply Submodule.sum_mem
  intro p hp
  dsimp only
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (wmon_mem_wFilt L (Finset.le_sup (f := pdeg) hp))

private def wLt (p q : ℕ × ℕ) : Prop :=
  p.1 + p.2 < q.1 + q.2 ∨ (p.1 + p.2 = q.1 + q.2 ∧ p.1 < q.1)

private lemma wLt_irrefl (p : ℕ × ℕ) : ¬ wLt p p := by
  rintro (h | ⟨_, h⟩) <;> omega

private lemma wLt_trans {p q t : ℕ × ℕ} (h1 : wLt p q) (h2 : wLt q t) : wLt p t := by
  rcases h1 with hd1 | ⟨hd1, hx1⟩ <;> rcases h2 with hd2 | ⟨hd2, hx2⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, by omega⟩

private lemma wLt_trichotomy (p q : ℕ × ℕ) : wLt p q ∨ p = q ∨ wLt q p := by
  rcases lt_trichotomy (p.1 + p.2) (q.1 + q.2) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy p.1 q.1 with h1 | h2 | h3
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inl (Prod.ext h2 (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma wLt_add_left (t : ℕ × ℕ) {p q : ℕ × ℕ} (hpq : wLt p q) :
    wLt (t.1 + p.1, t.2 + p.2) (t.1 + q.1, t.2 + q.2) := by
  rcases hpq with hd | ⟨hd, hx⟩
  · left; dsimp; omega
  · right; dsimp; exact ⟨by omega, by omega⟩

private lemma wLt_add_right (t : ℕ × ℕ) {p q : ℕ × ℕ} (hpq : wLt p q) :
    wLt (p.1 + t.1, p.2 + t.2) (q.1 + t.1, q.2 + t.2) := by
  rcases hpq with hd | ⟨hd, hx⟩
  · left; dsimp; omega
  · right; dsimp; exact ⟨by omega, by omega⟩

private lemma exists_max_wLt (s : Finset (ℕ × ℕ)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ p ∈ s, p = m ∨ wLt p m := by
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s' ha ih =>
    by_cases hs' : s'.Nonempty
    · rcases ih hs' with ⟨m, hm, hmax⟩
      rcases wLt_trichotomy a m with hlt | heq | hgt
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
          · exact Or.inr (wLt_trans hpm hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      exact ⟨a, Finset.mem_singleton_self a, fun p hp => Or.inl (Finset.mem_singleton.mp hp)⟩

private lemma nontrivial_weyl [CharZero L] : Nontrivial (W L) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congrArg (fun x => (wBasis L).repr x (0, 0)) h
  rw [← wmon_zero L, ← wBasis_apply L (0, 0), Module.Basis.repr_self, Finsupp.single_eq_same,
    map_zero, Finsupp.zero_apply] at h1
  exact one_ne_zero h1

private lemma noZeroDivisors_weyl [CharZero L] : NoZeroDivisors (W L) := by
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  push Not at hne
  rcases hne with ⟨ha, hb⟩
  have hsa : ((wBasis L).repr a).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => ha ((wBasis L).repr.injective (by simp [h])))
  have hsb : ((wBasis L).repr b).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hb ((wBasis L).repr.injective (by simp [h])))
  rcases exists_max_wLt _ hsa with ⟨p1, hp1, hmax1⟩
  rcases exists_max_wLt _ hsb with ⟨p2, hp2, hmax2⟩
  let top : ℕ × ℕ := (p1.1 + p2.1, p1.2 + p2.2)
  have ha_exp : a = ∑ p ∈ ((wBasis L).repr a).support, ((wBasis L).repr a p) • wmon L p.1 p.2 := by
    have := ((wBasis L).linearCombination_repr a).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    simpa [wBasis_apply] using this
  have hb_exp : b = ∑ q ∈ ((wBasis L).repr b).support, ((wBasis L).repr b q) • wmon L q.1 q.2 := by
    have := ((wBasis L).linearCombination_repr b).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    simpa [wBasis_apply] using this
  have hcoeff : (wBasis L).repr (a * b) top = 0 := by rw [hab, map_zero, Finsupp.zero_apply]
  rw [ha_exp, hb_exp, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply] at hcoeff
  have hinner : ∀ p ∈ ((wBasis L).repr a).support,
      (wBasis L).repr ((((wBasis L).repr a p) • wmon L p.1 p.2) *
        ∑ q ∈ ((wBasis L).repr b).support, ((wBasis L).repr b q) • wmon L q.1 q.2) top =
      if p = p1 then ((wBasis L).repr a p1) * ((wBasis L).repr b p2) else 0 := by
    intro p hp
    rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    have hq_term : ∀ q ∈ ((wBasis L).repr b).support,
        (wBasis L).repr ((((wBasis L).repr a p) • wmon L p.1 p.2) *
          (((wBasis L).repr b q) • wmon L q.1 q.2)) top =
        if p = p1 ∧ q = p2 then ((wBasis L).repr a p1) * ((wBasis L).repr b p2) else 0 := by
      intro q hq
      rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hrem_zero : (wBasis L).repr
          (wmon L p.1 p.2 * wmon L q.1 q.2 - wmon L (p.1 + q.1) (p.2 + q.2)) top = 0 := by
        rcases wmon_mul_sub_mem L p.1 p.2 q.1 q.2 with ⟨hmem, hzero⟩
        by_cases hd0 : p.1 + p.2 + (q.1 + q.2) = 0
        · rw [hzero hd0, map_zero, Finsupp.zero_apply]
        · apply wBasis_repr_mem_wFilt L hmem
          have hd_le1 : p.1 + p.2 ≤ p1.1 + p1.2 := by
            rcases hmax1 p hp with rfl | hlt
            · exact le_rfl
            · rcases hlt with hd | ⟨hd, _⟩ <;> omega
          have hd_le2 : q.1 + q.2 ≤ p2.1 + p2.2 := by
            rcases hmax2 q hq with rfl | hlt
            · exact le_rfl
            · rcases hlt with hd | ⟨hd, _⟩ <;> omega
          unfold pdeg; dsimp only [top]; omega
      have hsplit : (wBasis L).repr (wmon L p.1 p.2 * wmon L q.1 q.2) top =
          (wBasis L).repr (wmon L (p.1 + q.1) (p.2 + q.2)) top := by
        have := congrArg (fun x => x + (wBasis L).repr (wmon L (p.1 + q.1) (p.2 + q.2)) top)
          hrem_zero
        simpa [map_sub] using this
      rw [hsplit, ← wBasis_apply L (p.1 + q.1, p.2 + q.2), Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hboth : p = p1 ∧ q = p2
      · rcases hboth with ⟨rfl, rfl⟩
        simp [top]
      · rw [if_neg hboth]
        have hlt_sum : wLt (p.1 + q.1, p.2 + q.2) top := by
          rcases hmax1 p hp with hp_eq | hlt1
          · rcases hmax2 q hq with hq_eq | hlt2
            · exact absurd ⟨hp_eq, hq_eq⟩ hboth
            · rw [hp_eq]; exact wLt_add_left p1 hlt2
          · rcases hmax2 q hq with hq_eq | hlt2
            · rw [hq_eq]; exact wLt_add_right p2 hlt1
            · exact wLt_trans (wLt_add_right q hlt1) (wLt_add_left p1 hlt2)
        have hne_top : (p.1 + q.1, p.2 + q.2) ≠ top := fun h => wLt_irrefl top (h ▸ hlt_sum)
        simp [hne_top]
    rw [Finset.sum_congr rfl hq_term]
    by_cases hp1' : p = p1
    · rw [hp1']
      simp [Finset.sum_ite_eq', hp2]
    · simp [hp1']
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos hp1] at hcoeff
  have hc1 : (wBasis L).repr a p1 ≠ 0 := Finsupp.mem_support_iff.mp hp1
  have hc2 : (wBasis L).repr b p2 ≠ 0 := Finsupp.mem_support_iff.mp hp2
  exact mul_ne_zero hc1 hc2 hcoeff

private def degBox2 (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)

private lemma mem_degBox2 {k : ℕ} {p : ℕ × ℕ} : p ∈ degBox2 k ↔ p.1 + p.2 ≤ k := by
  simp only [degBox2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma card_degBox2 : ∀ k : ℕ, 2 * (degBox2 k).card = (k + 1) * (k + 2)
  | 0 => by decide
  | k + 1 => by
    let diag : Finset (ℕ × ℕ) := (Finset.range (k + 2)).image (fun i => (i, k + 1 - i))
    have hdisj : Disjoint (degBox2 k) diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_degBox2] at hp1
      rcases Finset.mem_image.mp hp2 with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      dsimp at hp1
      omega
    have hunion : degBox2 (k + 1) = degBox2 k ∪ diag := by
      ext ⟨a, b⟩
      simp only [mem_degBox2, Finset.mem_union, diag, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        by_cases hle : a + b ≤ k
        · exact Or.inl hle
        · refine Or.inr ⟨a, by omega, ?_⟩
          exact Prod.ext rfl (by omega)
      · rintro (hle | ⟨i, hi, heq⟩)
        · omega
        · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp at h1 h2; omega
    have hdiag_card : diag.card = k + 2 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i _ j _ h
        exact congrArg Prod.fst h
    have hcard : (degBox2 (k + 1)).card = (degBox2 k).card + (k + 2) := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag_card]
    have ih := card_degBox2 k
    nlinarith

private lemma right_ore_weyl [CharZero L] (a b : W L) (hb : b ≠ 0) :
    ∃ c d : W L, d ≠ 0 ∧ a * d = b * c := by
  have _ : Nontrivial (W L) := nontrivial_weyl L
  have _ : NoZeroDivisors (W L) := noZeroDivisors_weyl L
  by_cases ha : a = 0
  · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
  · rcases exists_mem_wFilt L a with ⟨ma, hma⟩
    rcases exists_mem_wFilt L b with ⟨mb, hmb⟩
    let m := max ma mb
    have ha_m : a ∈ wFilt L m := wFilt_mono L (le_max_left _ _) hma
    have hb_m : b ∈ wFilt L m := wFilt_mono L (le_max_right _ _) hmb
    let k := 3 * m + 1
    have hk : (degBox2 (k + m)).card < 2 * (degBox2 k).card := by
      have h1 := card_degBox2 (k + m)
      have h2 := card_degBox2 k
      have h3 : (k + m + 1) * (k + m + 2) < 2 * ((k + 1) * (k + 2)) := by
        have heq1 : (k + m + 1) * (k + m + 2) = 16 * (m * m) + 20 * m + 6 := by
          dsimp only [k]; ring
        have heq2 : 2 * ((k + 1) * (k + 2)) = 18 * (m * m) + 30 * m + 12 := by
          dsimp only [k]; ring
        omega
      omega
    let evalK : (degBox2 k → L) →ₗ[L] W L :=
      { toFun := fun v => ∑ p : degBox2 k, v p • wmon L p.1.1 p.1.2
        map_add' := fun v w => by
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          exact add_smul (v p) (w p) (wmon L p.1.1 p.1.2)
        map_smul' := fun c v => by
          simp [Finset.smul_sum, mul_smul] }
    have hevalK_mem : ∀ v, evalK v ∈ wFilt L k := fun v => by
      apply Submodule.sum_mem
      intro p _
      exact Submodule.smul_mem _ _ (wmon_mem_wFilt L (mem_degBox2.mp p.2))
    have hevalK_inj : Function.Injective evalK := by
      intro v1 v2 hv
      funext p
      have hrepr := congrArg (fun x => (wBasis L).repr x p.1) hv
      simp only [evalK, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hrepr
      have hside : ∀ (v : degBox2 k → L),
          ∑ q : degBox2 k, v q * (wBasis L).repr (wmon L q.1.1 q.1.2) p.1 = v p := by
        intro v
        have hterm : ∀ q : degBox2 k,
            v q * (wBasis L).repr (wmon L q.1.1 q.1.2) p.1 = if q = p then v p else 0 := by
          intro q
          rw [← wBasis_apply L q.1, Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hqp : q = p
          · subst hqp; simp
          · have hne : q.1 ≠ p.1 := fun h => hqp (Subtype.ext h)
            simp [hqp, hne]
        simp [hterm]
      rw [hside v1, hside v2] at hrepr
      exact hrepr
    let Phi : (degBox2 k → L) × (degBox2 k → L) →ₗ[L] (degBox2 (k + m) → L) :=
      { toFun := fun vw q => (wBasis L).repr (a * evalK vw.2 - b * evalK vw.1) q.1
        map_add' := fun vw1 vw2 => by
          ext q
          simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, Pi.add_apply]
          have : a * evalK vw1.2 + a * evalK vw2.2 - (b * evalK vw1.1 + b * evalK vw2.1) =
              (a * evalK vw1.2 - b * evalK vw1.1) + (a * evalK vw2.2 - b * evalK vw2.1) := by abel
          rw [this, map_add, Finsupp.add_apply]
        map_smul' := fun c vw => by
          ext q
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul_comm,
            RingHom.id_apply, Pi.smul_apply]
          have hsub : c • (a * evalK vw.2) - c • (b * evalK vw.1) =
              c • (a * evalK vw.2 - b * evalK vw.1) := (smul_sub c _ _).symm
          rw [hsub, map_smul, Finsupp.smul_apply] }
    have hfin : Module.finrank L (degBox2 (k + m) → L) <
        Module.finrank L ((degBox2 k → L) × (degBox2 k → L)) := by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_coe, Fintype.card_coe]
      omega
    have hnotinj : ¬ Function.Injective Phi := fun hinj =>
      not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨⟨v, w⟩, hPhi0, hvw_ne⟩
    have hmem : a * evalK w - b * evalK v ∈ wFilt L (k + m) := by
      rw [add_comm]
      exact sub_mem (wFilt_mul_mem L ha_m (hevalK_mem w)) (wFilt_mul_mem L hb_m (hevalK_mem v))
    have hdiff0 : a * evalK w - b * evalK v = 0 := by
      apply (wBasis L).repr.injective
      ext p
      rw [map_zero, Finsupp.zero_apply]
      by_cases hdeg : p.1 + p.2 ≤ k + m
      · have hq := congrFun hPhi0 ⟨p, mem_degBox2.mpr hdeg⟩
        simpa [Phi] using hq
      · exact wBasis_repr_mem_wFilt L hmem (by unfold pdeg; omega)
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

private lemma oreSet_op_weyl [CharZero L] :
    Nonempty (OreLocalization.OreSet (nonZeroDivisors (W L)ᵐᵒᵖ)) := by
  have _ : Nontrivial (W L) := nontrivial_weyl L
  have _ : NoZeroDivisors (W L) := noZeroDivisors_weyl L
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro a_op s_op
  have hs_ne : s_op.1.unop ≠ 0 := fun h => by
    have : s_op.1 = 0 := by rw [← MulOpposite.op_unop s_op.1, h]; rfl
    exact nonZeroDivisors.coe_ne_zero s_op this
  rcases right_ore_weyl L a_op.unop s_op.1.unop hs_ne with ⟨c, d, hd_ne, hEq⟩
  have hd_mem : MulOpposite.op d ∈ nonZeroDivisors (W L)ᵐᵒᵖ :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hd_ne (MulOpposite.op_injective h))
  refine ⟨MulOpposite.op c, ⟨MulOpposite.op d, hd_mem⟩, ?_⟩
  apply MulOpposite.unop_injective
  simpa [MulOpposite.unop_mul] using hEq

theorem exists_frac_weyl1 [CharZero L] :
    ∃ (W1 : Type) (_ : DivisionRing W1) (_ : Algebra L W1) (g1 : W L →ₐ[L] W1),
      IsFractionEmbedding g1.toRingHom := by
  have _ : Nontrivial (W L) := nontrivial_weyl L
  have _ : NoZeroDivisors (W L) := noZeroDivisors_weyl L
  obtain ⟨instOre⟩ := oreSet_op_weyl L
  let _ : OreLocalization.OreSet (nonZeroDivisors (W L)ᵐᵒᵖ) := instOre
  let D_op := OreLocalization (nonZeroDivisors (W L)ᵐᵒᵖ) (W L)ᵐᵒᵖ
  let W1 := D_opᵐᵒᵖ
  let g1 : W L →ₐ[L] W1 :=
    { toFun := fun a => MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op a))
      map_one' := by
        change MulOpposite.op (OreLocalization.numeratorRingHom (1 : (W L)ᵐᵒᵖ)) = 1
        rw [map_one, MulOpposite.op_one]
      map_mul' := fun a b => by
        change MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op (a * b))) = _
        rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add]
      commutes' := fun c => by
        change MulOpposite.op (OreLocalization.numeratorRingHom (algebraMap L (W L)ᵐᵒᵖ c)) =
          algebraMap L W1 c
        rfl }
  refine ⟨W1, inferInstance, inferInstance, g1, ?_, ?_⟩
  · intro a1 a2 h
    have h1 := MulOpposite.op_injective h
    have h2 := OreLocalization.numeratorHom_inj (S := nonZeroDivisors (W L)ᵐᵒᵖ)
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
          have h1 := OreLocalization.numeratorHom_inj (S := nonZeroDivisors (W L)ᵐᵒᵖ)
            (fun x hx => (mem_nonZeroDivisors_iff.mp hx).1)
            (show OreLocalization.numeratorHom b_op.1 = OreLocalization.numeratorHom 0 by
              simpa [OreLocalization.numeratorRingHom_apply] using h0)
          exact nonZeroDivisors.coe_ne_zero b_op h1
        rw [← hmul, inv_mul_cancel_left₀ hb_ne]
      have hg_a : g1 a_op.unop = MulOpposite.op (OreLocalization.numeratorRingHom a_op) := by
        simp [g1]
      have hg_b : g1 b_op.1.unop = MulOpposite.op (OreLocalization.numeratorRingHom b_op.1) := by
        simp [g1]
      change MulOpposite.op (a_op /ₒ b_op) = g1 a_op.unop * (g1 b_op.1.unop)⁻¹
      rw [hg_a, hg_b, ← MulOpposite.op_inv, ← MulOpposite.op_mul, hfrac]

end Weyl1

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro L _ _
  exact ⟨OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H1.exists_frac_weyl1 L,
    OMA.P_mo_365710_R1_H3_R1_H4_R1_H4_R1_H1.weyl1_injective L⟩
