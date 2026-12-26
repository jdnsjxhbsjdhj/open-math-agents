import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Deterministic Algebraic Lattice Decomposition for Odd `n`

Proves `OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1.H1`:
for every odd `n` and equal-size `(SR, SC, SM, SP)` satisfying the three toroidal modular
equations in `ZMod n`, constructs an explicit integral signed edge weighting
`φ : Fin n × Fin n → ℤ` with boundary `(1_SR, 1_SC, 1_SM, 1_SP)` and L1 norm at most
`256 * SR.card * (Nat.log 2 n + 1)` using paired edges, 4-edge squares, and binary-expanded
8-edge third-order difference cubes.
-/

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H1

open Finset
open scoped BigOperators

private def toZ {n : ℕ} (i : Fin n) : ZMod n := (i.val : ZMod n)

private def ofZ {n : ℕ} [NeZero n] (x : ZMod n) : Fin n := ⟨x.val, ZMod.val_lt x⟩

private lemma toZ_ofZ {n : ℕ} [NeZero n] (x : ZMod n) : toZ (ofZ x) = x :=
  ZMod.natCast_zmod_val x

private lemma ofZ_toZ {n : ℕ} [NeZero n] (i : Fin n) : ofZ (toZ i) = i :=
  Fin.ext (ZMod.val_natCast_of_lt i.isLt)

private lemma toZ_inj {n : ℕ} [NeZero n] {a b : Fin n} (h : toZ a = toZ b) : a = b := by
  have h1 := congrArg ofZ h
  rwa [ofZ_toZ, ofZ_toZ] at h1

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n := toZ p.2 - toZ p.1

private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n := toZ p.2 + toZ p.1

private def bR {n : ℕ} (φ : Fin n × Fin n → ℤ) (r : Fin n) : ℤ := ∑ c : Fin n, φ (r, c)

private def bC {n : ℕ} (φ : Fin n × Fin n → ℤ) (c : Fin n) : ℤ := ∑ r : Fin n, φ (r, c)

private def bM {n : ℕ} (φ : Fin n × Fin n → ℤ) (m : ZMod n) : ℤ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p

private def bP {n : ℕ} (φ : Fin n × Fin n → ℤ) (u : ZMod n) : ℤ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p

private def l1 {n : ℕ} (φ : Fin n × Fin n → ℤ) : ℕ :=
  ∑ p : Fin n × Fin n, (φ p).natAbs

private def indZ {n : ℕ} (a x : ZMod n) : ℤ := if x = a then 1 else 0

private def D2 {n : ℕ} (p a b x : ZMod n) : ℤ :=
  indZ p x - indZ (p + a) x - indZ (p + b) x + indZ (p + a + b) x

private lemma bR_zero {n : ℕ} (r : Fin n) : bR (0 : Fin n × Fin n → ℤ) r = 0 := by
  simp [bR]

private lemma bC_zero {n : ℕ} (c : Fin n) : bC (0 : Fin n × Fin n → ℤ) c = 0 := by
  simp [bC]

private lemma bM_zero {n : ℕ} (m : ZMod n) : bM (0 : Fin n × Fin n → ℤ) m = 0 := by
  simp [bM]

private lemma bP_zero {n : ℕ} (u : ZMod n) : bP (0 : Fin n × Fin n → ℤ) u = 0 := by
  simp [bP]

private lemma l1_zero {n : ℕ} : l1 (0 : Fin n × Fin n → ℤ) = 0 := by
  simp [l1]

private lemma bR_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (r : Fin n) :
    bR (φ + ψ) r = bR φ r + bR ψ r := by
  simp [bR, Finset.sum_add_distrib]

private lemma bC_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (c : Fin n) :
    bC (φ + ψ) c = bC φ c + bC ψ c := by
  simp [bC, Finset.sum_add_distrib]

private lemma bM_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (m : ZMod n) :
    bM (φ + ψ) m = bM φ m + bM ψ m := by
  simp [bM, Finset.sum_add_distrib]

private lemma bP_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (u : ZMod n) :
    bP (φ + ψ) u = bP φ u + bP ψ u := by
  simp [bP, Finset.sum_add_distrib]

private lemma bR_sub {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (r : Fin n) :
    bR (φ - ψ) r = bR φ r - bR ψ r := by
  simp [bR, Finset.sum_sub_distrib]

private lemma bC_sub {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (c : Fin n) :
    bC (φ - ψ) c = bC φ c - bC ψ c := by
  simp [bC, Finset.sum_sub_distrib]

private lemma bM_sub {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (m : ZMod n) :
    bM (φ - ψ) m = bM φ m - bM ψ m := by
  simp [bM, Finset.sum_sub_distrib]

private lemma bP_sub {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (u : ZMod n) :
    bP (φ - ψ) u = bP φ u - bP ψ u := by
  simp [bP, Finset.sum_sub_distrib]

private lemma bR_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (r : Fin n) :
    bR (-φ) r = -bR φ r := by
  simp [bR, Finset.sum_neg_distrib]

private lemma bC_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (c : Fin n) :
    bC (-φ) c = -bC φ c := by
  simp [bC, Finset.sum_neg_distrib]

private lemma bM_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (m : ZMod n) :
    bM (-φ) m = -bM φ m := by
  simp [bM, Finset.sum_neg_distrib]

private lemma bP_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (u : ZMod n) :
    bP (-φ) u = -bP φ u := by
  simp [bP, Finset.sum_neg_distrib]

private lemma l1_add_le {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) :
    l1 (φ + ψ) ≤ l1 φ + l1 ψ := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  exact Int.natAbs_add_le (φ p) (ψ p)

private lemma l1_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) : l1 (-φ) = l1 φ := by
  simp [l1]

private lemma l1_sub_le {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) :
    l1 (φ - ψ) ≤ l1 φ + l1 ψ := by
  rw [sub_eq_add_neg]
  exact le_trans (l1_add_le φ (-ψ)) (by rw [l1_neg])

private lemma bR_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n × Fin n → ℤ) (r : Fin n) :
    bR (∑ i ∈ s, f i) r = ∑ i ∈ s, bR (f i) r := by
  unfold bR
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

private lemma bC_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n × Fin n → ℤ) (c : Fin n) :
    bC (∑ i ∈ s, f i) c = ∑ i ∈ s, bC (f i) c := by
  unfold bC
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

private lemma bM_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n × Fin n → ℤ) (m : ZMod n) :
    bM (∑ i ∈ s, f i) m = ∑ i ∈ s, bM (f i) m := by
  unfold bM
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

private lemma bP_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n × Fin n → ℤ) (u : ZMod n) :
    bP (∑ i ∈ s, f i) u = ∑ i ∈ s, bP (f i) u := by
  unfold bP
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

private lemma l1_sum_le {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Fin n × Fin n → ℤ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (l1_add_le _ _) (Nat.add_le_add_left ih _)

private lemma sum_ite_eq_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    (∑ x ∈ s, if x = a then (1 : ℤ) else 0) = if a ∈ s then 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro ha; exact absurd h ha
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : b ≠ a := fun heq ↦ h (heq ▸ hb)
    simp [hne]

private def edge {n : ℕ} [NeZero n] (r c : ZMod n) : Fin n × Fin n → ℤ :=
  fun p ↦ if p = (ofZ r, ofZ c) then 1 else 0

private lemma bR_edge {n : ℕ} [NeZero n] (r c : ZMod n) (x : Fin n) :
    bR (edge r c) x = indZ r (toZ x) := by
  unfold bR edge indZ
  by_cases hx : toZ x = r
  · have hxe : x = ofZ r := toZ_inj (by rw [hx, toZ_ofZ])
    subst hxe
    rw [if_pos (toZ_ofZ r)]
    rw [Finset.sum_eq_single (ofZ c)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : x ≠ ofZ r := fun h ↦ hx (by rw [h, toZ_ofZ])
    simp [hne]

private lemma bC_edge {n : ℕ} [NeZero n] (r c : ZMod n) (y : Fin n) :
    bC (edge r c) y = indZ c (toZ y) := by
  unfold bC edge indZ
  by_cases hy : toZ y = c
  · have hye : y = ofZ c := toZ_inj (by rw [hy, toZ_ofZ])
    subst hye
    rw [if_pos (toZ_ofZ c)]
    rw [Finset.sum_eq_single (ofZ r)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : y ≠ ofZ c := fun h ↦ hy (by rw [h, toZ_ofZ])
    simp [hne]

private lemma bM_edge {n : ℕ} [NeZero n] (r c m : ZMod n) :
    bM (edge r c) m = indZ (c - r) m := by
  unfold bM edge indZ
  rw [sum_ite_eq_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, dm, toZ_ofZ, eq_comm]

private lemma bP_edge {n : ℕ} [NeZero n] (r c u : ZMod n) :
    bP (edge r c) u = indZ (c + r) u := by
  unfold bP edge indZ
  rw [sum_ite_eq_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, dp, toZ_ofZ, eq_comm]

private lemma l1_edge {n : ℕ} [NeZero n] (r c : ZMod n) :
    l1 (edge r c) = 1 := by
  unfold l1 edge
  rw [Finset.sum_eq_single (ofZ r, ofZ c)]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

private def sq {n : ℕ} [NeZero n] (inv2 m0 p0 dr dc : ZMod n) : Fin n × Fin n → ℤ :=
  let r0 := (p0 - m0) * inv2
  let c0 := (p0 + m0) * inv2
  edge r0 c0 - edge (r0 + dr) c0 - edge r0 (c0 + dc) + edge (r0 + dr) (c0 + dc)

private lemma bR_sq {n : ℕ} [NeZero n] (inv2 m0 p0 dr dc : ZMod n) (x : Fin n) :
    bR (sq inv2 m0 p0 dr dc) x = 0 := by
  unfold sq
  dsimp only
  rw [bR_add, bR_sub, bR_sub, bR_edge, bR_edge, bR_edge, bR_edge]
  ring

private lemma bC_sq {n : ℕ} [NeZero n] (inv2 m0 p0 dr dc : ZMod n) (y : Fin n) :
    bC (sq inv2 m0 p0 dr dc) y = 0 := by
  unfold sq
  dsimp only
  rw [bC_add, bC_sub, bC_sub, bC_edge, bC_edge, bC_edge, bC_edge]
  ring

private lemma bM_sq {n : ℕ} [NeZero n] {inv2 : ZMod n} (h2 : (2 : ZMod n) * inv2 = 1)
    (m0 p0 dr dc m : ZMod n) :
    bM (sq inv2 m0 p0 dr dc) m = D2 m0 (-dr) dc m := by
  unfold sq D2
  dsimp only
  rw [bM_add, bM_sub, bM_sub, bM_edge, bM_edge, bM_edge, bM_edge]
  have hcm : (p0 + m0) * inv2 - (p0 - m0) * inv2 = m0 := by
    calc (p0 + m0) * inv2 - (p0 - m0) * inv2
        = m0 * ((2 : ZMod n) * inv2) := by ring
      _ = m0 * 1 := by rw [h2]
      _ = m0 := mul_one m0
  have h1 : (p0 + m0) * inv2 - ((p0 - m0) * inv2 + dr) = m0 + -dr := by
    linear_combination hcm
  have h2' : (p0 + m0) * inv2 + dc - (p0 - m0) * inv2 = m0 + dc := by
    linear_combination hcm
  have h3 : (p0 + m0) * inv2 + dc - ((p0 - m0) * inv2 + dr) = m0 + -dr + dc := by
    linear_combination hcm
  rw [hcm, h1, h2', h3]

private lemma bP_sq {n : ℕ} [NeZero n] {inv2 : ZMod n} (h2 : (2 : ZMod n) * inv2 = 1)
    (m0 p0 dr dc u : ZMod n) :
    bP (sq inv2 m0 p0 dr dc) u = D2 p0 dr dc u := by
  unfold sq D2
  dsimp only
  rw [bP_add, bP_sub, bP_sub, bP_edge, bP_edge, bP_edge, bP_edge]
  have hcp : (p0 + m0) * inv2 + (p0 - m0) * inv2 = p0 := by
    calc (p0 + m0) * inv2 + (p0 - m0) * inv2
        = p0 * ((2 : ZMod n) * inv2) := by ring
      _ = p0 * 1 := by rw [h2]
      _ = p0 := mul_one p0
  have h1 : (p0 + m0) * inv2 + ((p0 - m0) * inv2 + dr) = p0 + dr := by
    linear_combination hcp
  have h2' : (p0 + m0) * inv2 + dc + (p0 - m0) * inv2 = p0 + dc := by
    linear_combination hcp
  have h3 : (p0 + m0) * inv2 + dc + ((p0 - m0) * inv2 + dr) = p0 + dr + dc := by
    linear_combination hcp
  rw [hcp, h1, h2', h3]

private lemma l1_sq_le {n : ℕ} [NeZero n] (inv2 m0 p0 dr dc : ZMod n) :
    l1 (sq inv2 m0 p0 dr dc) ≤ 4 := by
  unfold sq
  dsimp only
  have h1 := l1_add_le
    (edge ((p0 - m0) * inv2) ((p0 + m0) * inv2) - edge ((p0 - m0) * inv2 + dr) ((p0 + m0) * inv2)
      - edge ((p0 - m0) * inv2) ((p0 + m0) * inv2 + dc))
    (edge ((p0 - m0) * inv2 + dr) ((p0 + m0) * inv2 + dc))
  have h2 := l1_sub_le
    (edge ((p0 - m0) * inv2) ((p0 + m0) * inv2) - edge ((p0 - m0) * inv2 + dr) ((p0 + m0) * inv2))
    (edge ((p0 - m0) * inv2) ((p0 + m0) * inv2 + dc))
  have h3 := l1_sub_le
    (edge ((p0 - m0) * inv2) ((p0 + m0) * inv2))
    (edge ((p0 - m0) * inv2 + dr) ((p0 + m0) * inv2))
  simp only [l1_edge] at h1 h2 h3
  omega

private def cube {n : ℕ} [NeZero n] (inv2 p0 a b h : ZMod n) : Fin n × Fin n → ℤ :=
  sq inv2 0 p0 a b - sq inv2 0 (p0 + h) a b

private lemma bR_cube {n : ℕ} [NeZero n] (inv2 p0 a b h : ZMod n) (x : Fin n) :
    bR (cube inv2 p0 a b h) x = 0 := by
  unfold cube
  rw [bR_sub, bR_sq, bR_sq, sub_self]

private lemma bC_cube {n : ℕ} [NeZero n] (inv2 p0 a b h : ZMod n) (y : Fin n) :
    bC (cube inv2 p0 a b h) y = 0 := by
  unfold cube
  rw [bC_sub, bC_sq, bC_sq, sub_self]

private lemma bM_cube {n : ℕ} [NeZero n] {inv2 : ZMod n} (h2 : (2 : ZMod n) * inv2 = 1)
    (p0 a b h m : ZMod n) :
    bM (cube inv2 p0 a b h) m = 0 := by
  unfold cube
  rw [bM_sub, bM_sq h2, bM_sq h2, sub_self]

private lemma bP_cube {n : ℕ} [NeZero n] {inv2 : ZMod n} (h2 : (2 : ZMod n) * inv2 = 1)
    (p0 a b h u : ZMod n) :
    bP (cube inv2 p0 a b h) u = D2 p0 a b u - D2 (p0 + h) a b u := by
  unfold cube
  rw [bP_sub, bP_sq h2, bP_sq h2]

private lemma l1_cube_le {n : ℕ} [NeZero n] (inv2 p0 a b h : ZMod n) :
    l1 (cube inv2 p0 a b h) ≤ 8 := by
  unfold cube
  have h1 := l1_sub_le (sq inv2 0 p0 a b) (sq inv2 0 (p0 + h) a b)
  have h2 := l1_sq_le inv2 0 p0 a b
  have h3 := l1_sq_le inv2 0 (p0 + h) a b
  omega

private lemma D2_zero_left {n : ℕ} (p b x : ZMod n) : D2 p 0 b x = 0 := by
  simp [D2]

private lemma D2_zero_right {n : ℕ} (p a x : ZMod n) : D2 p a 0 x = 0 := by
  simp [D2]

private lemma D2_add_right {n : ℕ} (p a b1 b2 x : ZMod n) :
    D2 p a (b1 + b2) x = D2 p a b1 x + D2 (p + b1) a b2 x := by
  unfold D2
  have h1 : p + b1 + a = p + a + b1 := by ring
  have h2 : p + b1 + b2 = p + (b1 + b2) := by ring
  have h3 : p + a + b1 + b2 = p + a + (b1 + b2) := by ring
  rw [h1, h2, h3]
  ring

private lemma D2_add_left {n : ℕ} (p a1 a2 b x : ZMod n) :
    D2 p (a1 + a2) b x = D2 p a1 b x + D2 (p + a1) a2 b x := by
  unfold D2
  have h1 : p + a1 + a2 = p + (a1 + a2) := by ring
  rw [h1]
  ring

private lemma log2_add_one_le_two_mul {k : ℕ} (hk : 0 < k) :
    Nat.log 2 k + 1 ≤ Nat.log 2 (2 * k) := by
  refine Nat.le_log_of_pow_le (by norm_num : 1 < 2) ?_
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

private lemma exists_cube_binary {n : ℕ} [NeZero n] {inv2 : ZMod n} (h2 : (2 : ZMod n) * inv2 = 1) :
    ∀ (b : ℕ) (a : ZMod n),
      ∃ φ : Fin n × Fin n → ℤ,
        (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧ (∀ m, bM φ m = 0) ∧
        (∀ u, bP φ u = D2 0 a (b : ZMod n) u - D2 0 (a * (b : ZMod n)) 1 u) ∧
        l1 φ ≤ 40 * (if b = 0 then 0 else Nat.log 2 b + 1) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨0, bR_zero, bC_zero, bM_zero, ?_, by simp [l1_zero]⟩
      intro u
      simp [bP_zero, D2_zero_right, D2_zero_left]
    · by_cases hb1 : b = 1
      · subst hb1
        refine ⟨0, bR_zero, bC_zero, bM_zero, ?_, by simp [l1_zero]⟩
        intro u
        simp [bP_zero]
      · set k := b / 2
        have hk_pos : 0 < k := by omega
        have hk_lt : k < b := by omega
        rcases ih k hk_lt (2 * a) with ⟨ψ, hψR, hψC, hψM, hψP, hψl1⟩
        have hlog_le : Nat.log 2 k + 1 ≤ Nat.log 2 b := by
          have h1 := log2_add_one_le_two_mul hk_pos
          have h2k : 2 * k ≤ b := by omega
          exact le_trans h1 (Nat.log_mono_right h2k)
        have hψl1' : l1 ψ ≤ 40 * (Nat.log 2 k + 1) := by
          simpa [Nat.ne_of_gt hk_pos] using hψl1
        let c1 := cube inv2 0 a (k : ZMod n) a
        let c2 := cube inv2 0 a (k : ZMod n) (k : ZMod n)
        have hdouble : ∀ u, D2 0 a ((2 * k : ℕ) : ZMod n) u - D2 0 (2 * a) (k : ZMod n) u =
            bP (c1 - c2) u := by
          intro u
          have hcast : ((2 * k : ℕ) : ZMod n) = (k : ZMod n) + (k : ZMod n) := by
            push_cast; ring
          have h2a : (2 : ZMod n) * a = a + a := by ring
          rw [hcast, h2a, D2_add_right, D2_add_left, bP_sub, bP_cube h2, bP_cube h2]
          simp only [zero_add]
          ring
        by_cases heven : b % 2 = 0
        · have hb_eq : b = 2 * k := by omega
          let φ := ψ + (c1 - c2)
          refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
          · intro r; simp [φ, bR_add, bR_sub, hψR, c1, c2, bR_cube]
          · intro c; simp [φ, bC_add, bC_sub, hψC, c1, c2, bC_cube]
          · intro m; simp [φ, bM_add, bM_sub, hψM, c1, c2, bM_cube h2]
          · intro u
            rw [bP_add, hψP, ← hdouble]
            have hmul : (2 * a) * (k : ZMod n) = a * (b : ZMod n) := by
              rw [hb_eq]; push_cast; ring
            rw [hmul, ← hb_eq]
            ring
          · have h1 : l1 φ ≤ l1 ψ + l1 (c1 - c2) := l1_add_le ψ (c1 - c2)
            have h2' := l1_sub_le c1 c2
            have hc1 : l1 c1 ≤ 8 := l1_cube_le inv2 0 a (k : ZMod n) a
            have hc2 : l1 c2 ≤ 8 := l1_cube_le inv2 0 a (k : ZMod n) (k : ZMod n)
            rw [if_neg hb0]
            omega
        · have hb_eq : b = 2 * k + 1 := by omega
          let c3 := cube inv2 0 a 1 ((2 * k : ℕ) : ZMod n)
          let c4 := cube inv2 0 a 1 ((2 * a) * (k : ZMod n))
          let φ := ψ + (c1 - c2) - c3 + c4
          refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
          · intro r; simp [φ, bR_add, bR_sub, hψR, c1, c2, c3, c4, bR_cube]
          · intro c; simp [φ, bC_add, bC_sub, hψC, c1, c2, c3, c4, bC_cube]
          · intro m; simp [φ, bM_add, bM_sub, hψM, c1, c2, c3, c4, bM_cube h2]
          · intro u
            rw [bP_add, bP_sub, bP_add, hψP, ← hdouble]
            simp only [c3, c4, bP_cube h2, zero_add]
            have hstep1 : D2 0 a (b : ZMod n) u =
                D2 0 a ((2 * k : ℕ) : ZMod n) u + D2 ((2 * k : ℕ) : ZMod n) a 1 u := by
              have hcast : (b : ZMod n) = ((2 * k : ℕ) : ZMod n) + 1 := by
                rw [hb_eq]; push_cast; ring
              rw [hcast, D2_add_right, zero_add]
            have hstep2 : D2 0 (a * (b : ZMod n)) 1 u =
                D2 0 ((2 * a) * (k : ZMod n)) 1 u + D2 ((2 * a) * (k : ZMod n)) a 1 u := by
              have hcast : a * (b : ZMod n) = (2 * a) * (k : ZMod n) + a := by
                rw [hb_eq]; push_cast; ring
              rw [hcast, D2_add_left, zero_add]
            rw [hstep1, hstep2]
            ring
          · have h1 : l1 φ ≤ l1 (ψ + (c1 - c2) - c3) + l1 c4 := l1_add_le (ψ + (c1 - c2) - c3) c4
            have h2' := l1_sub_le (ψ + (c1 - c2)) c3
            have h3 := l1_add_le ψ (c1 - c2)
            have h4 := l1_sub_le c1 c2
            have hc1 : l1 c1 ≤ 8 := l1_cube_le inv2 0 a (k : ZMod n) a
            have hc2 : l1 c2 ≤ 8 := l1_cube_le inv2 0 a (k : ZMod n) (k : ZMod n)
            have hc3 : l1 c3 ≤ 8 := l1_cube_le inv2 0 a 1 ((2 * k : ℕ) : ZMod n)
            have hc4 : l1 c4 ≤ 8 := l1_cube_le inv2 0 a 1 ((2 * a) * (k : ZMod n))
            rw [if_neg hb0]
            omega

private def sgnVal {n : ℕ} (s : Bool) (x : ZMod n) : ZMod n :=
  if s then x else -x

private def sgnD2 {n : ℕ} (s : Bool) (a b u : ZMod n) : ℤ :=
  if s then D2 0 a b u else -D2 0 a b u

private lemma exists_cube_single {n : ℕ} [NeZero n] {inv2 : ZMod n} (h2 : (2 : ZMod n) * inv2 = 1)
    (s : Bool) (a b : ZMod n) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧ (∀ m, bM φ m = 0) ∧
      (∀ u, bP φ u = sgnD2 s a b u - D2 0 (sgnVal s (a * b)) 1 u) ∧
      l1 φ ≤ 48 * (Nat.log 2 n + 1) := by
  rcases exists_cube_binary h2 b.val a with ⟨ψ, hψR, hψC, hψM, hψP, hψl1⟩
  have hbcast : (b.val : ZMod n) = b := ZMod.natCast_zmod_val b
  have hlog_le : (if b.val = 0 then 0 else Nat.log 2 b.val + 1) ≤ Nat.log 2 n + 1 := by
    split_ifs with hb0
    · omega
    · have hlt : b.val ≤ n := le_of_lt (ZMod.val_lt b)
      have hm := Nat.log_mono_right (b := 2) hlt
      omega
  have hψl1' : l1 ψ ≤ 40 * (Nat.log 2 n + 1) := le_trans hψl1 (Nat.mul_le_mul_left 40 hlog_le)
  cases s with
  | true =>
    refine ⟨ψ, hψR, hψC, hψM, ?_, by omega⟩
    intro u
    simpa [sgnD2, sgnVal, hbcast] using hψP u
  | false =>
    let c0 := cube inv2 0 (-(a * b)) 1 (a * b)
    refine ⟨-ψ - c0, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; simp [bR_sub, bR_neg, hψR, c0, bR_cube]
    · intro c; simp [bC_sub, bC_neg, hψC, c0, bC_cube]
    · intro m; simp [bM_sub, bM_neg, hψM, c0, bM_cube h2]
    · intro u
      rw [bP_sub, bP_neg, hψP]
      simp only [c0, bP_cube h2, zero_add, sgnD2, sgnVal, hbcast, Bool.false_eq_true, ↓reduceIte]
      have hzero : D2 0 (a * b) 1 u + D2 (0 + a * b) (-(a * b)) 1 u = 0 := by
        rw [← D2_add_left, add_neg_cancel, D2_zero_left]
      rw [zero_add] at hzero
      linarith
    · have h1 := l1_sub_le (-ψ) c0
      have h2' : l1 c0 ≤ 8 := l1_cube_le inv2 0 (-(a * b)) 1 (a * b)
      rw [l1_neg] at h1
      omega

private lemma exists_cube_reduce_sum {n : ℕ} [NeZero n] {inv2 : ZMod n}
    (h2 : (2 : ZMod n) * inv2 = 1) :
    ∀ (k : ℕ) (s : Fin k → Bool) (a b : Fin k → ZMod n),
      ∃ φ : Fin n × Fin n → ℤ,
        (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧ (∀ m, bM φ m = 0) ∧
        (∀ u, bP φ u = (∑ i : Fin k, sgnD2 (s i) (a i) (b i) u) -
          D2 0 (∑ i : Fin k, sgnVal (s i) (a i * b i)) 1 u) ∧
        l1 φ ≤ 56 * k * (Nat.log 2 n + 1) := by
  intro k
  induction k with
  | zero =>
    intro s a b
    refine ⟨0, bR_zero, bC_zero, bM_zero, ?_, by simp [l1_zero]⟩
    intro u
    simp [bP_zero, D2_zero_left]
  | succ k ih =>
    intro s a b
    rcases ih (fun i ↦ s i.castSucc) (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) with
      ⟨φ1, h1R, h1C, h1M, h1P, h1l1⟩
    rcases exists_cube_single h2 (s (Fin.last k)) (a (Fin.last k)) (b (Fin.last k)) with
      ⟨φ2, h2R, h2C, h2M, h2P, h2l1⟩
    let S := ∑ i : Fin k, sgnVal (s i.castSucc) (a i.castSucc * b i.castSucc)
    let x := sgnVal (s (Fin.last k)) (a (Fin.last k) * b (Fin.last k))
    let c0 := cube inv2 0 x 1 S
    refine ⟨φ1 + φ2 + c0, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; simp [bR_add, h1R, h2R, c0, bR_cube]
    · intro c; simp [bC_add, h1C, h2C, c0, bC_cube]
    · intro m; simp [bM_add, h1M, h2M, c0, bM_cube h2]
    · intro u
      rw [bP_add, bP_add, h1P, h2P]
      simp only [c0, bP_cube h2, zero_add]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hadd : D2 0 (S + x) 1 u = D2 0 S 1 u + D2 S x 1 u := by
        rw [D2_add_left, zero_add]
      change (∑ i : Fin k, sgnD2 (s i.castSucc) (a i.castSucc) (b i.castSucc) u) - D2 0 S 1 u +
        (sgnD2 (s (Fin.last k)) (a (Fin.last k)) (b (Fin.last k)) u - D2 0 x 1 u) +
        (D2 0 x 1 u - D2 S x 1 u) =
        (∑ i : Fin k, sgnD2 (s i.castSucc) (a i.castSucc) (b i.castSucc) u) +
        sgnD2 (s (Fin.last k)) (a (Fin.last k)) (b (Fin.last k)) u - D2 0 (S + x) 1 u
      rw [hadd]
      ring
    · have hl1 := l1_add_le (φ1 + φ2) c0
      have hl2 := l1_add_le φ1 φ2
      have hc0 : l1 c0 ≤ 8 := l1_cube_le inv2 0 x 1 S
      have h56 : 56 * (k + 1) * (Nat.log 2 n + 1) =
          56 * k * (Nat.log 2 n + 1) + 56 * (Nat.log 2 n + 1) := by ring
      omega

private def pref {n t : ℕ} (d : Fin t → ZMod n) (i : Fin t) : ZMod n :=
  ∑ j : Fin t, if j.val < i.val then d j else 0

private lemma telescope_indZ {n : ℕ} :
    ∀ (t : ℕ) (x y : Fin t → ZMod n) (z : ZMod n),
      ∑ i : Fin t, (indZ (x i) z - indZ (y i) z) =
        (indZ (∑ i : Fin t, (x i - y i)) z - indZ 0 z) +
        ∑ i : Fin t, D2 0 (x i - y i) (y i) z -
        ∑ i : Fin t, D2 0 (pref (fun j ↦ x j - y j) i) (x i - y i) z := by
  intro t
  induction t with
  | zero =>
    intro x y z
    simp only [Fin.sum_univ_zero, sub_self, add_zero]
  | succ t ih =>
    intro x y z
    have hpref_cast : ∀ i : Fin t,
        pref (fun j ↦ x j - y j) i.castSucc = pref (fun j ↦ x j.castSucc - y j.castSucc) i := by
      intro i
      unfold pref
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last t).val < i.castSucc.val := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      rw [if_neg hlast, add_zero]
      rfl
    have hpref_last :
        pref (fun j ↦ x j - y j) (Fin.last t) = ∑ j : Fin t, (x j.castSucc - y j.castSucc) := by
      unfold pref
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last t).val < (Fin.last t).val := lt_irrefl _
      rw [if_neg hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : j.castSucc.val < (Fin.last t).val := by
        simp only [Fin.val_castSucc, Fin.val_last]; exact j.isLt
      rw [if_pos hlt]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [hpref_cast, hpref_last]
    rw [ih (fun j ↦ x j.castSucc) (fun j ↦ y j.castSucc) z]
    unfold D2
    simp only [zero_add]
    rw [show x (Fin.last t) - y (Fin.last t) + y (Fin.last t) = x (Fin.last t) by ring]
    ring

private lemma telescope_quad {n : ℕ} :
    ∀ (t : ℕ) (x y : Fin t → ZMod n),
      ∑ i : Fin t, ((x i) ^ 2 - (y i) ^ 2) =
        (∑ i : Fin t, (x i - y i)) ^ 2 +
        2 * ∑ i : Fin t, ((x i - y i) * y i - pref (fun j ↦ x j - y j) i * (x i - y i)) := by
  intro t
  induction t with
  | zero =>
    intro x y
    simp only [Fin.sum_univ_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
  | succ t ih =>
    intro x y
    have hpref_cast : ∀ i : Fin t,
        pref (fun j ↦ x j - y j) i.castSucc = pref (fun j ↦ x j.castSucc - y j.castSucc) i := by
      intro i
      unfold pref
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last t).val < i.castSucc.val := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      rw [if_neg hlast, add_zero]
      rfl
    have hpref_last :
        pref (fun j ↦ x j - y j) (Fin.last t) = ∑ j : Fin t, (x j.castSucc - y j.castSucc) := by
      unfold pref
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last t).val < (Fin.last t).val := lt_irrefl _
      rw [if_neg hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : j.castSucc.val < (Fin.last t).val := by
        simp only [Fin.val_castSucc, Fin.val_last]; exact j.isLt
      rw [if_pos hlt]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [hpref_cast, hpref_last]
    rw [ih (fun j ↦ x j.castSucc) (fun j ↦ y j.castSucc)]
    ring

private lemma sum_indZ_fin_equiv {n t : ℕ} [NeZero n] (S : Finset (Fin n)) (e : Fin t ≃ S)
    (r : Fin n) :
    (∑ i : Fin t, indZ (toZ (e i).1) (toZ r)) = if r ∈ S then 1 else 0 := by
  have h1 : (∑ i : Fin t, indZ (toZ (e i).1) (toZ r)) =
      ∑ x : S, indZ (toZ x.1) (toZ r) := Equiv.sum_comp e (fun x : S ↦ indZ (toZ x.1) (toZ r))
  rw [h1, Finset.sum_coe_sort S (fun x ↦ indZ (toZ x) (toZ r))]
  have h2 : (∑ x ∈ S, indZ (toZ x) (toZ r)) = ∑ x ∈ S, if x = r then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold indZ
    by_cases h : x = r
    · subst h; simp
    · have hne : toZ r ≠ toZ x := fun heq ↦ h (toZ_inj heq.symm)
      simp [h, hne]
  rw [h2, sum_ite_eq_one]

private lemma sum_indZ_zmod_equiv {n t : ℕ} (S : Finset (ZMod n)) (e : Fin t ≃ S)
    (m : ZMod n) :
    (∑ i : Fin t, indZ (e i).1 m) = if m ∈ S then 1 else 0 := by
  have h1 : (∑ i : Fin t, indZ (e i).1 m) =
      ∑ x : S, indZ x.1 m := Equiv.sum_comp e (fun x : S ↦ indZ x.1 m)
  rw [h1, Finset.sum_coe_sort S (fun x ↦ indZ x m)]
  have h2 : (∑ x ∈ S, indZ x m) = ∑ x ∈ S, if x = m then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold indZ
    simp [eq_comm]
  rw [h2, sum_ite_eq_one]

private lemma sum_val_fin_equiv {n t : ℕ} (S : Finset (Fin n)) (e : Fin t ≃ S)
    (f : Fin n → ZMod n) :
    (∑ i : Fin t, f (e i).1) = ∑ x ∈ S, f x := by
  rw [Equiv.sum_comp e (fun x : S ↦ f x.1), Finset.sum_coe_sort S f]

private lemma sum_val_zmod_equiv {n t : ℕ} (S : Finset (ZMod n)) (e : Fin t ≃ S)
    (f : ZMod n → ZMod n) :
    (∑ i : Fin t, f (e i).1) = ∑ x ∈ S, f x := by
  rw [Equiv.sum_comp e (fun x : S ↦ f x.1), Finset.sum_coe_sort S f]

theorem prove_H1 :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n SR SC SM SP
  dsimp only
  intro hodd hRC hRM hRP hsumM hsumP hquad
  have hn_pos : 0 < n := by rcases hodd with ⟨m, rfl⟩; omega
  have : NeZero n := ⟨by omega⟩
  have h2u : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  rcases h2u with ⟨u2, hu2⟩
  let inv2 : ZMod n := ((u2⁻¹ : (ZMod n)ˣ) : ZMod n)
  have h2inv : (2 : ZMod n) * inv2 = 1 := by
    change (2 : ZMod n) * ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) = 1
    rw [← hu2]
    exact Units.mul_inv u2
  set t := SR.card
  let eR : Fin t ≃ SR := (SR.equivFin).symm
  let eC : Fin t ≃ SC := (SC.equivFinOfCardEq hRC.symm).symm
  let eM : Fin t ≃ SM := (SM.equivFinOfCardEq hRM.symm).symm
  let eP : Fin t ≃ SP := (SP.equivFinOfCardEq hRP.symm).symm
  let rF : Fin t → ZMod n := fun i ↦ toZ (eR i).1
  let cF : Fin t → ZMod n := fun i ↦ toZ (eC i).1
  let mF : Fin t → ZMod n := fun i ↦ (eM i).1
  let pF : Fin t → ZMod n := fun i ↦ (eP i).1
  let mpF : Fin t → ZMod n := fun i ↦ cF i - rF i
  let ppF : Fin t → ZMod n := fun i ↦ cF i + rF i
  let dM : Fin t → ZMod n := fun i ↦ mF i - mpF i
  let dP : Fin t → ZMod n := fun i ↦ pF i - ppF i
  have hsum_dM : ∑ i : Fin t, dM i = 0 := by
    have hr := sum_val_fin_equiv SR eR toZ
    have hc := sum_val_fin_equiv SC eC toZ
    have hm := sum_val_zmod_equiv SM eM id
    simp only [dM, mpF, Finset.sum_sub_distrib]
    change (∑ i : Fin t, (eM i).1) - ((∑ i : Fin t, toZ (eC i).1) - ∑ i : Fin t, toZ (eR i).1) = 0
    rw [hr, hc]
    have hm' : ∑ i : Fin t, (eM i).1 = ∑ m ∈ SM, m := hm
    rw [hm', hsumM]
    simp only [toZ, sub_self]
  have hsum_dP : ∑ i : Fin t, dP i = 0 := by
    have hr := sum_val_fin_equiv SR eR toZ
    have hc := sum_val_fin_equiv SC eC toZ
    have hp := sum_val_zmod_equiv SP eP id
    simp only [dP, ppF, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change (∑ i : Fin t, (eP i).1) - ((∑ i : Fin t, toZ (eC i).1) + ∑ i : Fin t, toZ (eR i).1) = 0
    rw [hr, hc]
    have hp' : ∑ i : Fin t, (eP i).1 = ∑ u ∈ SP, u := hp
    rw [hp', hsumP]
    simp only [toZ, sub_self]
  have hquad_zero :
      (∑ i : Fin t, ((mF i) ^ 2 - (mpF i) ^ 2)) + (∑ i : Fin t, ((pF i) ^ 2 - (ppF i) ^ 2)) = 0 := by
    have hr2 := sum_val_fin_equiv SR eR (fun x ↦ (toZ x) ^ 2)
    have hc2 := sum_val_fin_equiv SC eC (fun x ↦ (toZ x) ^ 2)
    have hm2 := sum_val_zmod_equiv SM eM (fun x ↦ x ^ 2)
    have hp2 := sum_val_zmod_equiv SP eP (fun x ↦ x ^ 2)
    have hmp_pp : ∑ i : Fin t, ((mpF i) ^ 2 + (ppF i) ^ 2) =
        2 * ((∑ i : Fin t, (rF i) ^ 2) + ∑ i : Fin t, (cF i) ^ 2) := by
      have hpt : ∀ i : Fin t, (mpF i) ^ 2 + (ppF i) ^ 2 = 2 * ((rF i) ^ 2 + (cF i) ^ 2) := by
        intro i; simp only [mpF, ppF]; ring
      simp only [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_sub_distrib]
    have hrearr : (∑ i : Fin t, mF i ^ 2) - (∑ i : Fin t, mpF i ^ 2) +
        ((∑ i : Fin t, pF i ^ 2) - ∑ i : Fin t, ppF i ^ 2) =
        ((∑ i : Fin t, mF i ^ 2) + ∑ i : Fin t, pF i ^ 2) -
        ∑ i : Fin t, (mpF i ^ 2 + ppF i ^ 2) := by
      rw [Finset.sum_add_distrib]; ring
    rw [hrearr, hmp_pp]
    change ((∑ i : Fin t, (eM i).1 ^ 2) + ∑ i : Fin t, (eP i).1 ^ 2) -
      2 * ((∑ i : Fin t, toZ (eR i).1 ^ 2) + ∑ i : Fin t, toZ (eC i).1 ^ 2) = 0
    rw [hm2, hp2, hr2, hc2]
    change ((∑ m ∈ SM, m ^ 2) + ∑ u ∈ SP, u ^ 2) -
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + ∑ c ∈ SC, (c.val : ZMod n) ^ 2) = 0
    rw [hquad, sub_self]
  let φ_edge : Fin n × Fin n → ℤ := ∑ i : Fin t, edge (rF i) (cF i)
  let φ_sq1 : Fin n × Fin n → ℤ := ∑ i : Fin t, sq inv2 0 0 (-dM i) (mpF i)
  let φ_sq2 : Fin n × Fin n → ℤ := ∑ i : Fin t, sq inv2 0 0 (-pref dM i) (dM i)
  let φ_base : Fin n × Fin n → ℤ := φ_edge + φ_sq1 - φ_sq2
  -- Build the 4*t signed D2 terms for the remaining P boundary
  let sA : Fin (t + t) → Bool := Fin.addCases (fun _ ↦ false) (fun _ ↦ true)
  let aA : Fin (t + t) → ZMod n := Fin.addCases (fun i ↦ -dM i) (fun i ↦ -pref dM i)
  let bA : Fin (t + t) → ZMod n := Fin.addCases (fun i ↦ mpF i) (fun i ↦ dM i)
  let sB : Fin (t + t) → Bool := Fin.addCases (fun _ ↦ true) (fun _ ↦ false)
  let aB : Fin (t + t) → ZMod n := Fin.addCases (fun i ↦ dP i) (fun i ↦ pref dP i)
  let bB : Fin (t + t) → ZMod n := Fin.addCases (fun i ↦ ppF i) (fun i ↦ dP i)
  let sAll : Fin ((t + t) + (t + t)) → Bool := Fin.addCases sA sB
  let aAll : Fin ((t + t) + (t + t)) → ZMod n := Fin.addCases aA aB
  let bAll : Fin ((t + t) + (t + t)) → ZMod n := Fin.addCases bA bB
  rcases exists_cube_reduce_sum h2inv ((t + t) + (t + t)) sAll aAll bAll with
    ⟨φ_cube, hcR, hcC, hcM, hcP, hcl1⟩
  have hsum_sgnVal : ∑ i : Fin ((t + t) + (t + t)), sgnVal (sAll i) (aAll i * bAll i) = 0 := by
    have hsplit : (∑ i : Fin ((t + t) + (t + t)), sgnVal (sAll i) (aAll i * bAll i)) =
        (∑ i : Fin t, (dM i * mpF i - pref dM i * dM i)) +
        (∑ i : Fin t, (dP i * ppF i - pref dP i * dP i)) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [sAll, aAll, bAll, sA, aA, bA, sB, aB, bB, Fin.addCases_left, Fin.addCases_right,
        sgnVal, ↓reduceIte, Bool.false_eq_true, Finset.sum_sub_distrib]
      have h1 : ∀ i : Fin t, -(-dM i * mpF i) = dM i * mpF i := fun i ↦ by ring
      have h2' : ∀ i : Fin t, -pref dM i * dM i = -(pref dM i * dM i) := fun i ↦ by ring
      simp only [h1, h2', Finset.sum_neg_distrib]
      ring
    have h2mul : (2 : ZMod n) * (∑ i : Fin ((t + t) + (t + t)), sgnVal (sAll i) (aAll i * bAll i)) = 0 := by
      rw [hsplit, mul_add]
      have hqM := telescope_quad t mF mpF
      have hqP := telescope_quad t pF ppF
      change (2 : ZMod n) * ∑ i : Fin t, ((mF i - mpF i) * mpF i - pref (fun j ↦ mF j - mpF j) i * (mF i - mpF i)) +
        2 * ∑ i : Fin t, ((pF i - ppF i) * ppF i - pref (fun j ↦ pF j - ppF j) i * (pF i - ppF i)) = 0
      have hM0 : (∑ i : Fin t, (mF i - mpF i)) ^ 2 = 0 := by
        change (∑ i : Fin t, dM i) ^ 2 = 0; rw [hsum_dM]; ring
      have hP0 : (∑ i : Fin t, (pF i - ppF i)) ^ 2 = 0 := by
        change (∑ i : Fin t, dP i) ^ 2 = 0; rw [hsum_dP]; ring
      rw [hM0, zero_add] at hqM
      rw [hP0, zero_add] at hqP
      rw [← hqM, ← hqP]
      exact hquad_zero
    calc (∑ i : Fin ((t + t) + (t + t)), sgnVal (sAll i) (aAll i * bAll i))
        = (2 : ZMod n) * inv2 * (∑ i : Fin ((t + t) + (t + t)), sgnVal (sAll i) (aAll i * bAll i)) := by
          rw [h2inv, one_mul]
      _ = inv2 * ((2 : ZMod n) * (∑ i : Fin ((t + t) + (t + t)), sgnVal (sAll i) (aAll i * bAll i))) := by
          ring
      _ = inv2 * 0 := by rw [h2mul]
      _ = 0 := mul_zero inv2
  let φ := φ_base + φ_cube
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    change bR φ r = if r ∈ SR then 1 else 0
    simp only [φ, φ_base, φ_edge, φ_sq1, φ_sq2, bR_add, bR_sub, bR_sum, bR_edge, bR_sq, hcR,
      Finset.sum_const_zero, sub_zero, add_zero]
    exact sum_indZ_fin_equiv SR eR r
  · intro c
    change bC φ c = if c ∈ SC then 1 else 0
    simp only [φ, φ_base, φ_edge, φ_sq1, φ_sq2, bC_add, bC_sub, bC_sum, bC_edge, bC_sq, hcC,
      Finset.sum_const_zero, sub_zero, add_zero]
    exact sum_indZ_fin_equiv SC eC c
  · intro m
    change bM φ m = if m ∈ SM then 1 else 0
    simp only [φ, φ_base, φ_edge, φ_sq1, φ_sq2, bM_add, bM_sub, bM_sum, bM_edge, bM_sq h2inv,
      hcM, neg_neg, add_zero]
    have htel := telescope_indZ t mF mpF m
    have h0 : indZ (∑ i : Fin t, (mF i - mpF i)) m - indZ 0 m = 0 := by
      change indZ (∑ i : Fin t, dM i) m - indZ 0 m = 0
      rw [hsum_dM, sub_self]
    rw [h0, zero_add] at htel
    have hMsum := sum_indZ_zmod_equiv SM eM m
    rw [← hMsum]
    change (∑ i : Fin t, indZ (mpF i) m) + (∑ i : Fin t, D2 0 (mF i - mpF i) (mpF i) m) -
      (∑ i : Fin t, D2 0 (pref (fun j ↦ mF j - mpF j) i) (mF i - mpF i) m) =
      ∑ i : Fin t, indZ (mF i) m
    rw [Finset.sum_sub_distrib] at htel
    linarith
  · intro u
    change bP φ u = if u ∈ SP then 1 else 0
    simp only [φ, φ_base, φ_edge, φ_sq1, φ_sq2, bP_add, bP_sub, bP_sum, bP_edge, bP_sq h2inv, hcP]
    rw [hsum_sgnVal, D2_zero_left, sub_zero]
    have hsplitP : (∑ i : Fin ((t + t) + (t + t)), sgnD2 (sAll i) (aAll i) (bAll i) u) =
        -(∑ i : Fin t, D2 0 (-dM i) (mpF i) u) + (∑ i : Fin t, D2 0 (-pref dM i) (dM i) u) +
        (∑ i : Fin t, D2 0 (dP i) (ppF i) u) - (∑ i : Fin t, D2 0 (pref dP i) (dP i) u) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [sAll, aAll, bAll, sA, aA, bA, sB, aB, bB, Fin.addCases_left, Fin.addCases_right,
        sgnD2, ↓reduceIte, Bool.false_eq_true, Finset.sum_neg_distrib]
      ring
    rw [hsplitP]
    have htel := telescope_indZ t pF ppF u
    have h0 : indZ (∑ i : Fin t, (pF i - ppF i)) u - indZ 0 u = 0 := by
      change indZ (∑ i : Fin t, dP i) u - indZ 0 u = 0
      rw [hsum_dP, sub_self]
    rw [h0, zero_add] at htel
    have hPsum := sum_indZ_zmod_equiv SP eP u
    rw [← hPsum]
    rw [Finset.sum_sub_distrib] at htel
    change (∑ i : Fin t, indZ (ppF i) u) + (∑ i : Fin t, D2 0 (-dM i) (mpF i) u) -
      (∑ i : Fin t, D2 0 (-pref dM i) (dM i) u) +
      (-(∑ i : Fin t, D2 0 (-dM i) (mpF i) u) + (∑ i : Fin t, D2 0 (-pref dM i) (dM i) u) +
      (∑ i : Fin t, D2 0 (pF i - ppF i) (ppF i) u) -
      (∑ i : Fin t, D2 0 (pref (fun j ↦ pF j - ppF j) i) (pF i - ppF i) u)) =
      ∑ i : Fin t, indZ (pF i) u
    linarith
  · change l1 φ ≤ 256 * t * (Nat.log 2 n + 1)
    have h_edge : l1 φ_edge ≤ t := by
      calc l1 φ_edge
          ≤ ∑ i : Fin t, l1 (edge (rF i) (cF i)) := l1_sum_le _ _
        _ = ∑ _i : Fin t, 1 := Finset.sum_congr rfl fun i _ ↦ l1_edge _ _
        _ = t := by simp
    have h_sq1 : l1 φ_sq1 ≤ 4 * t := by
      calc l1 φ_sq1
          ≤ ∑ i : Fin t, l1 (sq inv2 0 0 (-dM i) (mpF i)) := l1_sum_le _ _
        _ ≤ ∑ _i : Fin t, 4 := Finset.sum_le_sum fun i _ ↦ l1_sq_le _ _ _ _ _
        _ = 4 * t := by simp [mul_comm]
    have h_sq2 : l1 φ_sq2 ≤ 4 * t := by
      calc l1 φ_sq2
          ≤ ∑ i : Fin t, l1 (sq inv2 0 0 (-pref dM i) (dM i)) := l1_sum_le _ _
        _ ≤ ∑ _i : Fin t, 4 := Finset.sum_le_sum fun i _ ↦ l1_sq_le _ _ _ _ _
        _ = 4 * t := by simp [mul_comm]
    have h_base : l1 φ_base ≤ 9 * t := by
      have h1 : l1 φ_base ≤ l1 (φ_edge + φ_sq1) + l1 φ_sq2 := l1_sub_le (φ_edge + φ_sq1) φ_sq2
      have h2' := l1_add_le φ_edge φ_sq1
      omega
    have h_tot : l1 φ ≤ l1 φ_base + l1 φ_cube := l1_add_le φ_base φ_cube
    have hL1 : 1 ≤ Nat.log 2 n + 1 := by omega
    have h9 : 9 * t ≤ 9 * t * (Nat.log 2 n + 1) := by nlinarith
    have h224 : 56 * (t + t + (t + t)) * (Nat.log 2 n + 1) = 224 * t * (Nat.log 2 n + 1) := by ring
    have h256 : 9 * t * (Nat.log 2 n + 1) + 224 * t * (Nat.log 2 n + 1) ≤
        256 * t * (Nat.log 2 n + 1) := by nlinarith
    omega

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H1.prove_H1
