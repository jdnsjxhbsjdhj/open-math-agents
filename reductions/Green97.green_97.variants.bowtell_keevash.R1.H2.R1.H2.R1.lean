import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Multi-Round Nibble Reduction for Toroidal Queens Matching Lower Bound

Reduces `OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H2` into three single-round
nibble hypotheses for 4-partite 4-uniform toroidal residual hypergraphs:

- `H1`: Single-round Bernoulli lower degree concentration (bad weight at most `1 / 8`).
- `H2`: Single-round Bernoulli upper degree concentration (bad weight at most `1 / 8`).
- `H3`: Single-round averaging, collision bound, and binomial log lower bound extracting a
  uniform-size family of good matchings from any good event of Bernoulli weight at least `3 / 4`.

In `main`, we combine `H1`, `H2`, and `H3` into a single-round nibble step and prove the matching
count lower bound via strong induction on remaining rounds.
-/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1

open Filter Topology Finset Green97
open scoped BigOperators

/-- Single-round Bernoulli lower degree concentration: bad weight is at most `1 / 8`. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D Δ δ : ℝ),
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    let av := fun R C M P (p : Fin n × Fin n) ↦ p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P
    let degB := fun R C M P (lo hi : ℝ) ↦
      (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ x ∉ M, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dm p = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ u ∉ P, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dp p = u).card : ℝ); lo ≤ d ∧ d ≤ hi)
    let iso := fun S : Finset (Fin n × Fin n) ↦
      S.filter fun p ↦ ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
    let E := univ.filter (av AR AC AM AP)
    Odd n → 1 ≤ m →
    AR.card + m = n → AC.card + m = n → AM.card + m = n → AP.card + m = n →
    0 < δ → δ ≤ 1 / 10000 → 0 ≤ Δ → 10 * Δ ≤ D → D ≤ (n : ℝ) →
    (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 → degB AR AC AM AP (D - Δ) (D + Δ) →
    ∀ B : Finset (Finset (Fin n × Fin n)), B ⊆ E.powerset →
      (∀ S ∈ B, ¬ degB (AR ∪ (iso S).image Prod.fst) (AC ∪ (iso S).image Prod.snd)
        (AM ∪ (iso S).image dm) (AP ∪ (iso S).image dp)
        (D * (1 - 3 * δ) - (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D)) (n : ℝ)) →
      ∑ S ∈ B, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤ 1 / 8

/-- Single-round Bernoulli upper degree concentration: bad weight is at most `1 / 8`. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D Δ δ : ℝ),
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    let av := fun R C M P (p : Fin n × Fin n) ↦ p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P
    let degB := fun R C M P (lo hi : ℝ) ↦
      (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ x ∉ M, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dm p = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ u ∉ P, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dp p = u).card : ℝ); lo ≤ d ∧ d ≤ hi)
    let iso := fun S : Finset (Fin n × Fin n) ↦
      S.filter fun p ↦ ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
    let E := univ.filter (av AR AC AM AP)
    Odd n → 1 ≤ m →
    AR.card + m = n → AC.card + m = n → AM.card + m = n → AP.card + m = n →
    0 < δ → δ ≤ 1 / 10000 → 0 ≤ Δ → 10 * Δ ≤ D → D ≤ (n : ℝ) →
    (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 → degB AR AC AM AP (D - Δ) (D + Δ) →
    ∀ B : Finset (Finset (Fin n × Fin n)), B ⊆ E.powerset →
      (∀ S ∈ B, ¬ degB (AR ∪ (iso S).image Prod.fst) (AC ∪ (iso S).image Prod.snd)
        (AM ∪ (iso S).image dm) (AP ∪ (iso S).image dp)
        0 (D * (1 - 3 * δ) + (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D))) →
      ∑ S ∈ B, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤ 1 / 8

/-- Single-round averaging, collision bound, and binomial log lower bound for good matchings. -/
def H3 : Prop :=
  ∀ (n m : ℕ) (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D Δ δ : ℝ),
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    let av := fun R C M P (p : Fin n × Fin n) ↦ p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P
    let degB := fun R C M P (lo hi : ℝ) ↦
      (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ x ∉ M, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dm p = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ u ∉ P, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dp p = u).card : ℝ); lo ≤ d ∧ d ≤ hi)
    let iso := fun S : Finset (Fin n × Fin n) ↦
      S.filter fun p ↦ ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
    let E := univ.filter (av AR AC AM AP)
    Odd n → 1 ≤ m →
    AR.card + m = n → AC.card + m = n → AM.card + m = n → AP.card + m = n →
    0 < δ → δ ≤ 1 / 10000 → 0 ≤ Δ → 10 * Δ ≤ D → D ≤ (n : ℝ) →
    (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 → degB AR AC AM AP (D - Δ) (D + Δ) →
    ∀ G : Finset (Finset (Fin n × Fin n)), G ⊆ E.powerset →
      (3 / 4 : ℝ) ≤ ∑ S ∈ G, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) →
      ∃ (r : ℕ) (ℱ : Finset (Finset (Fin n × Fin n))),
        0 < ℱ.card ∧ (∀ M ∈ ℱ, ∃ S ∈ G, iso S = M) ∧ (∀ M ∈ ℱ, M.card = r) ∧
        δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ) ≤ (r : ℝ) ∧
        (r : ℝ) ≤ δ * (1 + 1000 * δ + 2 * (Δ / D)) * (m : ℝ) ∧
        (r : ℝ) * (Real.log D - Real.log δ + 1 - 2048 * δ * Real.log (n : ℝ) -
          4 * (Δ / D) - 4 * δ) - 3 * Real.log (n : ℝ) - 5 ≤ Real.log (ℱ.card : ℝ)

lemma wt_nonneg {α : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (E S : Finset α) :
    0 ≤ q ^ S.card * (1 - q) ^ (E.card - S.card) :=
  mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

lemma sum_wt_powerset {α : Type*} [DecidableEq α] (q : ℝ) (E : Finset α) :
    ∑ S ∈ E.powerset, q ^ S.card * (1 - q) ^ (E.card - S.card) = 1 := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert a E ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h1 : ∑ S ∈ E.powerset, q ^ S.card * (1 - q) ^ ((insert a E).card - S.card) =
        (1 - q) * ∑ S ∈ E.powerset, q ^ S.card * (1 - q) ^ (E.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcard : S.card ≤ E.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hcard, pow_succ]
      ring
    have h2 : ∑ S ∈ E.powerset, q ^ (insert a S).card * (1 - q) ^ ((insert a E).card - (insert a S).card) =
        q * ∑ S ∈ E.powerset, q ^ S.card * (1 - q) ^ (E.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS,
        Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

private lemma sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith only [h, hnn]

private abbrev dm {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) - (p.1.val : ZMod n)

private abbrev dp {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) + (p.1.val : ZMod n)

private abbrev av {n : ℕ} (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (p : Fin n × Fin n) : Prop :=
  p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP

private def DegLo {n : ℕ} (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (lo : ℝ) : Prop :=
  (∀ r ∉ AR, lo ≤ ((Finset.univ.filter fun c : Fin n ↦ av AR AC AM AP (r, c)).card : ℝ)) ∧
  (∀ c ∉ AC, lo ≤ ((Finset.univ.filter fun r : Fin n ↦ av AR AC AM AP (r, c)).card : ℝ)) ∧
  (∀ m ∉ AM, lo ≤ ((Finset.univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dm p = m).card : ℝ)) ∧
  (∀ u ∉ AP, lo ≤ ((Finset.univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dp p = u).card : ℝ))

private def DegHi {n : ℕ} (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (hi : ℝ) : Prop :=
  (∀ r ∉ AR, ((Finset.univ.filter fun c : Fin n ↦ av AR AC AM AP (r, c)).card : ℝ) ≤ hi) ∧
  (∀ c ∉ AC, ((Finset.univ.filter fun r : Fin n ↦ av AR AC AM AP (r, c)).card : ℝ) ≤ hi) ∧
  (∀ m ∉ AM, ((Finset.univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dm p = m).card : ℝ) ≤ hi) ∧
  (∀ u ∉ AP, ((Finset.univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dp p = u).card : ℝ) ≤ hi)

private abbrev isolated {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  S.filter fun p ↦ ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q

private lemma isolated_isMatch {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∀ p ∈ isolated S, ∀ q ∈ isolated S, p ≠ q →
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
  intro p hp q hq hne
  exact (Finset.mem_filter.mp hp).2 q (Finset.mem_filter.mp hq).1 hne.symm

private lemma card_union_image_match {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Finset α) (f : Fin n × Fin n → α) (M : Finset (Fin n × Fin n))
    (hdisj : ∀ p ∈ M, f p ∉ A)
    (hinj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → f p ≠ f q) :
    (A ∪ M.image f).card = A.card + M.card := by
  have hd : Disjoint A (M.image f) := by
    rw [Finset.disjoint_left]
    intro x hxA hxM
    rcases Finset.mem_image.mp hxM with ⟨p, hp, rfl⟩
    exact hdisj p hp hxA
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn]
  intro p hp q hq hEq
  by_contra hne
  exact hinj p hp q hq hne hEq

private lemma log_factorial_lower (r : ℕ) :
    (r : ℝ) * Real.log (r : ℝ) - (r : ℝ) ≤ Real.log (r.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hf : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h := Real.pow_div_factorial_le_exp (r : ℝ) hrR.le r
  have h2 := Real.log_le_log (div_pos (pow_pos hrR r) hf) h
  rw [Real.log_exp, Real.log_div (pow_pos hrR r).ne' hf.ne', Real.log_pow] at h2
  linarith

private lemma log_choose_upper {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    Real.log ((m.choose r : ℕ) : ℝ) ≤ (r : ℝ) * (Real.log ((m : ℝ) / (r : ℝ)) + 1) := by
  have hm : 0 < m := lt_of_lt_of_le hr hrm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hc : 0 < m.choose r := Nat.choose_pos hrm
  have hcR : (0 : ℝ) < ((m.choose r : ℕ) : ℝ) := Nat.cast_pos.mpr hc
  have hfR : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hmul : m.choose r * r.factorial ≤ m ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  have hmulR : ((m.choose r : ℕ) : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast hmul
  have hlog := Real.log_le_log (mul_pos hcR hfR) hmulR
  rw [Real.log_mul hcR.ne' hfR.ne', Real.log_pow] at hlog
  have hfac := log_factorial_lower r
  rw [Real.log_div hmR.ne' hrR.ne']
  linarith

private lemma neg_log_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
    have hmul : (1 - x) * ((1 - x)⁻¹ - 1) ≤ (1 - x) * (x + 2 * x ^ 2) := by
      rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one]
      nlinarith
    exact le_of_mul_le_mul_left hmul hpos
  linarith

private lemma log_le_natLog_add_one (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt_r : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at h
  calc
    Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hpos hlt_r.le
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (Nat.log 2 n + 1)
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := by gcongr
    _ = (Nat.log 2 n : ℝ) + 1 := by push_cast; ring

/-- Matching family avoiding `(AR, AC, AM, AP)` with at most `k` uncovered vertices per part. -/
private noncomputable def goodMatchings {n : ℕ} (k m : ℕ)
    (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) : Finset (Finset (Fin n × Fin n)) := by
  classical
  exact Finset.univ.filter fun M ↦
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
    (∀ p ∈ M, av AR AC AM AP p) ∧
    m ≤ M.card + k

private lemma matching_step_double_count {n k m r : ℕ}
    (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n))
    (hAR : AR.card + m = n)
    (ℱ : Finset (Finset (Fin n × Fin n)))
    (hℱ_match : ∀ M ∈ ℱ, ∀ p ∈ M, ∀ q ∈ M, p ≠ q →
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q)
    (hℱ_av : ∀ M ∈ ℱ, ∀ p ∈ M, av AR AC AM AP p)
    (hℱ_card : ∀ M ∈ ℱ, M.card = r)
    (C : ℕ)
    (hC : ∀ M ∈ ℱ, C ≤ (goodMatchings k (m - r)
      (AR ∪ M.image Prod.fst) (AC ∪ M.image Prod.snd)
      (AM ∪ M.image dm) (AP ∪ M.image dp)).card) :
    ℱ.card * C ≤ (goodMatchings k m AR AC AM AP).card * m.choose r := by
  classical
  let nxt : Finset (Fin n × Fin n) → Finset (Finset (Fin n × Fin n)) := fun M₀ ↦
    goodMatchings k (m - r)
      (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
      (AM ∪ M₀.image dm) (AP ∪ M₀.image dp)
  let Pairs : Finset (Finset (Fin n × Fin n) × Finset (Fin n × Fin n)) :=
    ℱ.sigma nxt |>.map ⟨fun x ↦ (x.1, x.2), by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl⟩
  have hPairs_card : Pairs.card = ∑ M₀ ∈ ℱ, (nxt M₀).card := by
    simp [Pairs, Finset.card_sigma]
  have hLHS : ℱ.card * C ≤ Pairs.card := by
    rw [hPairs_card]
    calc ℱ.card * C = ∑ _M₀ ∈ ℱ, C := by simp [Finset.sum_const]
      _ ≤ ∑ M₀ ∈ ℱ, (nxt M₀).card := Finset.sum_le_sum fun M₀ hM₀ ↦ hC M₀ hM₀
  let φ : Finset (Fin n × Fin n) × Finset (Fin n × Fin n) → Finset (Fin n × Fin n) :=
    fun x ↦ x.1 ∪ x.2
  have hφ_mem : ∀ x ∈ Pairs, φ x ∈ goodMatchings k m AR AC AM AP := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨⟨M₀, M₁⟩, hsig, rfl⟩
    rcases Finset.mem_sigma.mp hsig with ⟨hM₀, hM₁⟩
    rcases (Finset.mem_filter.mp hM₁).2 with ⟨hM₁m, hM₁av, hM₁card⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro p hp q hq hne
      rcases Finset.mem_union.mp hp with hp0 | hp1 <;> rcases Finset.mem_union.mp hq with hq0 | hq1
      · exact hℱ_match M₀ hM₀ p hp0 q hq0 hne
      · have hav1 := hM₁av q hq1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact hav1.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, h⟩))
        · intro h; exact hav1.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, h⟩))
        · intro h; exact hav1.2.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, h⟩))
        · intro h; exact hav1.2.2.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, h⟩))
      · have hav1 := hM₁av p hp1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact hav1.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq0, h.symm⟩))
        · intro h; exact hav1.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq0, h.symm⟩))
        · intro h; exact hav1.2.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq0, h.symm⟩))
        · intro h; exact hav1.2.2.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq0, h.symm⟩))
      · exact hM₁m p hp1 q hq1 hne
    · intro p hp
      rcases Finset.mem_union.mp hp with hp0 | hp1
      · exact hℱ_av M₀ hM₀ p hp0
      · have hav1 := hM₁av p hp1
        exact ⟨fun h ↦ hav1.1 (Finset.mem_union_left _ h),
          fun h ↦ hav1.2.1 (Finset.mem_union_left _ h),
          fun h ↦ hav1.2.2.1 (Finset.mem_union_left _ h),
          fun h ↦ hav1.2.2.2 (Finset.mem_union_left _ h)⟩
    · have hdisj : Disjoint M₀ M₁ := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        exact (hM₁av p hp1).1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, rfl⟩))
      have hcard : (M₀ ∪ M₁).card = M₀.card + M₁.card := Finset.card_union_of_disjoint hdisj
      have hM₁card' : m - r ≤ M₁.card + k := hM₁card
      change m ≤ (M₀ ∪ M₁).card + k
      rw [hcard, hℱ_card M₀ hM₀]
      omega
  have hfiber : ∀ M ∈ goodMatchings k m AR AC AM AP,
      (Pairs.filter fun x ↦ φ x = M).card ≤ m.choose r := by
    intro M hM
    have hM_props := (Finset.mem_filter.mp hM).2
    have hM_le_m : M.card ≤ m := by
      have hinj : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
        intro p hp q hq hEq
        by_contra hne
        exact (hM_props.1 p hp q hq hne).1 hEq
      have hsub : M.image Prod.fst ⊆ Finset.univ \ AR := by
        intro r0 hr0
        rcases Finset.mem_image.mp hr0 with ⟨p, hp, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hM_props.2.1 p hp).1⟩
      have h1 : M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      have h2 : (M.image Prod.fst).card ≤ (Finset.univ \ AR).card := Finset.card_le_card hsub
      have h3 : (Finset.univ \ AR).card = n - AR.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hmap : (Pairs.filter fun x ↦ φ x = M).image Prod.fst ⊆ M.powersetCard r := by
      intro M₀ hM₀
      rcases Finset.mem_image.mp hM₀ with ⟨⟨M₀', M₁'⟩, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, hEq⟩
      rcases Finset.mem_map.mp hxP with ⟨⟨a, b⟩, hsig, hpair⟩
      have hEq1 : a = M₀' := (Prod.mk.inj hpair).1
      rcases Finset.mem_sigma.mp hsig with ⟨haℱ, _⟩
      rw [hEq1] at haℱ
      refine Finset.mem_powersetCard.mpr ⟨?_, hℱ_card M₀' haℱ⟩
      rw [← hEq]
      exact Finset.subset_union_left
    have hinj : Set.InjOn Prod.fst
        ((Pairs.filter fun x ↦ φ x = M) : Set (Finset (Fin n × Fin n) × Finset (Fin n × Fin n))) := by
      intro x hx y hy hEq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hx) with ⟨hxP, hφx⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hy) with ⟨hyP, hφy⟩
      dsimp only [φ] at hφx hφy
      have hdisj_of : ∀ z ∈ Pairs, Disjoint z.1 z.2 := by
        intro z hz
        rcases Finset.mem_map.mp hz with ⟨⟨a, b⟩, hsig, rfl⟩
        rcases Finset.mem_sigma.mp hsig with ⟨_, hb⟩
        have hbav := (Finset.mem_filter.mp hb).2.2.1
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        dsimp only at hbav hp0 hp1
        exact (hbav p hp1).1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, rfl⟩))
      have hdx := hdisj_of x hxP
      have hdy := hdisj_of y hyP
      have h2 : x.2 = y.2 := by
        calc x.2 = (x.1 ∪ x.2) \ x.1 := (Finset.union_sdiff_cancel_left hdx).symm
          _ = M \ x.1 := by rw [hφx]
          _ = M \ y.1 := by rw [hEq]
          _ = (y.1 ∪ y.2) \ y.1 := by rw [hφy]
          _ = y.2 := Finset.union_sdiff_cancel_left hdy
      exact Prod.ext hEq h2
    calc (Pairs.filter fun x ↦ φ x = M).card
        = ((Pairs.filter fun x ↦ φ x = M).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (M.powersetCard r).card := Finset.card_le_card hmap
      _ = M.card.choose r := Finset.card_powersetCard r M
      _ ≤ m.choose r := Nat.choose_le_choose r hM_le_m
  have hRHS : Pairs.card ≤ (goodMatchings k m AR AC AM AP).card * m.choose r := by
    calc Pairs.card
        = ∑ M ∈ goodMatchings k m AR AC AM AP, (Pairs.filter fun x ↦ φ x = M).card := by
          rw [← Finset.card_eq_sum_card_fiberwise hφ_mem]
      _ ≤ ∑ _M ∈ goodMatchings k m AR AC AM AP, m.choose r := Finset.sum_le_sum hfiber
      _ = (goodMatchings k m AR AC AM AP).card * m.choose r := by simp [Finset.sum_const]
  exact le_trans hLHS hRHS

private lemma nibble_single_step
    (h1 : H1) (h2 : H2) (h3 : H3)
    {n m : ℕ} (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D Δ δ : ℝ)
    (hodd : Odd n) (hm : 1 ≤ m)
    (hAR : AR.card + m = n) (hAC : AC.card + m = n) (hAM : AM.card + m = n) (hAP : AP.card + m = n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10000) (hΔ0 : 0 ≤ Δ) (hΔD : 10 * Δ ≤ D) (hDn : D ≤ (n : ℝ))
    (hconc : (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2)
    (hlo : DegLo AR AC AM AP (D - Δ)) (hhi : DegHi AR AC AM AP (D + Δ)) :
    let D' := D * (1 - 3 * δ)
    let Δ' := Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D
    ∃ (r : ℕ) (ℱ : Finset (Finset (Fin n × Fin n))),
      0 < ℱ.card ∧
      (∀ M ∈ ℱ, ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
      (∀ M ∈ ℱ, ∀ p ∈ M, av AR AC AM AP p) ∧
      (∀ M ∈ ℱ, M.card = r) ∧
      (∀ M ∈ ℱ, DegLo (AR ∪ M.image Prod.fst) (AC ∪ M.image Prod.snd)
        (AM ∪ M.image dm) (AP ∪ M.image dp) (D' - Δ')) ∧
      (∀ M ∈ ℱ, DegHi (AR ∪ M.image Prod.fst) (AC ∪ M.image Prod.snd)
        (AM ∪ M.image dm) (AP ∪ M.image dp) (D' + Δ')) ∧
      δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ) ≤ (r : ℝ) ∧
      (r : ℝ) ≤ δ * (1 + 1000 * δ + 2 * (Δ / D)) * (m : ℝ) ∧
      (r : ℝ) * (Real.log D - Real.log δ + 1 - 2048 * δ * Real.log (n : ℝ) -
        4 * (Δ / D) - 4 * δ) - 3 * Real.log (n : ℝ) - 5 ≤ Real.log (ℱ.card : ℝ) := by
  dsimp only
  set E := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP
  set D' := D * (1 - 3 * δ)
  set Δ' := Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D
  have hDpos : 0 < D := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hD2 : 0 < δ ^ 6 * D ^ 2 := by nlinarith
    have hDne : D ≠ 0 := by
      intro h0; rw [h0] at hD2; norm_num at hD2
    have hDge : 0 ≤ D := by linarith
    exact lt_of_le_of_ne hDge hDne.symm
  have hq0 : 0 ≤ δ / D := div_nonneg hδ0.le hDpos.le
  have hq1 : δ / D ≤ 1 := by
    rw [div_le_one hDpos]
    have h1' : (10 : ℝ) ^ 12 * D ≤ δ ^ 6 * D ^ 2 := by nlinarith
    have h2' : (10 : ℝ) ^ 12 ≤ δ ^ 6 * D := by nlinarith
    have h3' : δ ^ 6 ≤ 1 := by
      have : δ ≤ 1 := by linarith
      exact pow_le_one₀ hδ0.le this
    nlinarith
  have hdegB :
      (∀ r ∉ AR, let d := ((univ.filter fun c : Fin n ↦ r ∉ AR ∧ c ∉ AC ∧ dm (r, c) ∉ AM ∧ dp (r, c) ∉ AP).card : ℝ); D - Δ ≤ d ∧ d ≤ D + Δ) ∧
      (∀ c ∉ AC, let d := ((univ.filter fun r : Fin n ↦ r ∉ AR ∧ c ∉ AC ∧ dm (r, c) ∉ AM ∧ dp (r, c) ∉ AP).card : ℝ); D - Δ ≤ d ∧ d ≤ D + Δ) ∧
      (∀ x ∉ AM, let d := ((univ.filter fun p : Fin n × Fin n ↦ (p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧ dm p = x).card : ℝ); D - Δ ≤ d ∧ d ≤ D + Δ) ∧
      (∀ u ∉ AP, let d := ((univ.filter fun p : Fin n × Fin n ↦ (p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧ dp p = u).card : ℝ); D - Δ ≤ d ∧ d ≤ D + Δ) := by
    refine ⟨fun r hr ↦ ?_, fun c hc ↦ ?_, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
    · have h1 := hlo.1 r hr; have h2 := hhi.1 r hr
      exact ⟨by convert h1 using 1, by convert h2 using 1⟩
    · have h1 := hlo.2.1 c hc; have h2 := hhi.2.1 c hc
      exact ⟨by convert h1 using 1, by convert h2 using 1⟩
    · have h1 := hlo.2.2.1 x hx; have h2 := hhi.2.2.1 x hx
      exact ⟨by convert h1 using 1, by convert h2 using 1⟩
    · have h1 := hlo.2.2.2 u hu; have h2 := hhi.2.2.2 u hu
      exact ⟨by convert h1 using 1, by convert h2 using 1⟩
  classical
  let B1 := E.powerset.filter fun S ↦ ¬ DegLo
    (AR ∪ (isolated S).image Prod.fst) (AC ∪ (isolated S).image Prod.snd)
    (AM ∪ (isolated S).image dm) (AP ∪ (isolated S).image dp) (D' - Δ')
  let B2 := E.powerset.filter fun S ↦ ¬ DegHi
    (AR ∪ (isolated S).image Prod.fst) (AC ∪ (isolated S).image Prod.snd)
    (AM ∪ (isolated S).image dm) (AP ∪ (isolated S).image dp) (D' + Δ')
  have hB1 : ∑ S ∈ B1, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤ 1 / 8 :=
    h1 n m AR AC AM AP D Δ δ hodd hm hAR hAC hAM hAP hδ0 hδ1 hΔ0 hΔD hDn hconc hdegB
      B1 (Finset.filter_subset _ _) (fun S hS hok ↦ (Finset.mem_filter.mp hS).2
        ⟨fun r hr ↦ (hok.1 r hr).1,
         fun c hc ↦ (hok.2.1 c hc).1,
         fun x hx ↦ (hok.2.2.1 x hx).1,
         fun u hu ↦ (hok.2.2.2 u hu).1⟩)
  have hB2 : ∑ S ∈ B2, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤ 1 / 8 :=
    h2 n m AR AC AM AP D Δ δ hodd hm hAR hAC hAM hAP hδ0 hδ1 hΔ0 hΔD hDn hconc hdegB
      B2 (Finset.filter_subset _ _) (fun S hS hok ↦ (Finset.mem_filter.mp hS).2
        ⟨fun r hr ↦ (hok.1 r hr).2,
         fun c hc ↦ (hok.2.1 c hc).2,
         fun x hx ↦ (hok.2.2.1 x hx).2,
         fun u hu ↦ (hok.2.2.2 u hu).2⟩)
  let G := E.powerset \ (B1 ∪ B2)
  have hGsub : G ⊆ E.powerset := Finset.sdiff_subset
  have hBsub : B1 ∪ B2 ⊆ E.powerset :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hGwt : (3 / 4 : ℝ) ≤ ∑ S ∈ G, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) := by
    have htot := sum_wt_powerset (δ / D) E
    have hsplit : ∑ S ∈ G, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) +
        ∑ S ∈ B1 ∪ B2, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) =
        ∑ S ∈ E.powerset, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) :=
      Finset.sum_sdiff hBsub
    have hunion : ∑ S ∈ B1 ∪ B2, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤
        ∑ S ∈ B1, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) +
        ∑ S ∈ B2, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) :=
      sum_union_le (fun S ↦ wt_nonneg hq0 hq1 E S)
    linarith
  rcases h3 n m AR AC AM AP D Δ δ hodd hm hAR hAC hAM hAP hδ0 hδ1 hΔ0 hΔD hDn hconc hdegB
      G hGsub hGwt with ⟨r, ℱ, hℱpos, hℱiso, hℱcard, hrlo, hrhi, hℱlog⟩
  refine ⟨r, ℱ, hℱpos, ?_, ?_, hℱcard, ?_, ?_, hrlo, hrhi, hℱlog⟩
  · intro M hM
    rcases hℱiso M hM with ⟨S, _, rfl⟩
    exact isolated_isMatch S
  · intro M hM p hp
    rcases hℱiso M hM with ⟨S, hSG, rfl⟩
    have hSE : S ⊆ E := Finset.mem_powerset.mp (hGsub hSG)
    have hpE : p ∈ E := hSE (Finset.filter_subset _ _ hp)
    exact (Finset.mem_filter.mp hpE).2
  · intro M hM
    rcases hℱiso M hM with ⟨S, hSG, rfl⟩
    have hnot : S ∉ B1 := fun h ↦ (Finset.mem_sdiff.mp hSG).2 (Finset.mem_union_left _ h)
    have hSE : S ∈ E.powerset := hGsub hSG
    by_contra hneg
    exact hnot (Finset.mem_filter.mpr ⟨hSE, hneg⟩)
  · intro M hM
    rcases hℱiso M hM with ⟨S, hSG, rfl⟩
    have hnot : S ∉ B2 := fun h ↦ (Finset.mem_sdiff.mp hSG).2 (Finset.mem_union_right _ h)
    have hSE : S ∈ E.powerset := hGsub hSG
    by_contra hneg
    exact hnot (Finset.mem_filter.mpr ⟨hSE, hneg⟩)

private lemma nibble_induction
    (h1 : H1) (h2 : H2) (h3 : H3)
    {n k m0 T_max : ℕ} {D0 δ η0 η_max err_rate : ℝ}
    (hodd : Odd n) (hn2 : 2 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100000)
    (hη0 : 0 ≤ η0) (hη_max : η_max ≤ 1 / 100)
    (hη_growth : ∀ j ≤ T_max, (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ j ≤ η_max)
    (hD0_pos : 0 < D0) (hD0_le : D0 ≤ (n : ℝ))
    (hconc_all : ∀ j ≤ T_max, (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * (D0 * (1 - 3 * δ) ^ j) ^ 2)
    (hm_end : (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ T_max ≤ (k : ℝ))
    (hr_pos : 1 ≤ δ * (95 / 100 : ℝ) * (k : ℝ))
    (herr : 2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * η_max ≤ err_rate) :
    ∀ (rem : ℕ), rem ≤ T_max →
      ∀ (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (m : ℕ) (Δ : ℝ),
        AR.card + m = n → AC.card + m = n → AM.card + m = n → AP.card + m = n →
        0 ≤ Δ →
        Δ / (D0 * (1 - 3 * δ) ^ (T_max - rem)) + 700 * δ ≤ (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ (T_max - rem) →
        (m : ℝ) ≤ (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ (T_max - rem) →
        DegLo AR AC AM AP (D0 * (1 - 3 * δ) ^ (T_max - rem) - Δ) →
        DegHi AR AC AM AP (D0 * (1 - 3 * δ) ^ (T_max - rem) + Δ) →
        0 < (goodMatchings k m AR AC AM AP).card ∧
        (m : ℝ) * Real.log (D0 * (1 - 3 * δ) ^ (T_max - rem)) - 3 * (m : ℝ) - (k : ℝ) * Real.log (n : ℝ) -
          (m : ℝ) * err_rate - (rem : ℝ) * (3 * Real.log (n : ℝ) + 5) ≤
          Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem AR AC AM AP m Δ hAR hAC hAM hAP hΔ0 hηj hm_le hlo hhi
    have hj : T_max - 0 = T_max := Nat.sub_zero T_max
    rw [hj] at hm_le ⊢
    have hmk_r : (m : ℝ) ≤ (k : ℝ) := le_trans hm_le hm_end
    have hmk : m ≤ k := by exact_mod_cast hmk_r
    have hempty : (∅ : Finset (Fin n × Fin n)) ∈ goodMatchings k m AR AC AM AP := by
      classical
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro p hp; exact absurd hp (Finset.notMem_empty p)
      · intro p hp; exact absurd hp (Finset.notMem_empty p)
      · simp; exact hmk
    have hpos : 0 < (goodMatchings k m AR AC AM AP).card := Finset.card_pos.mpr ⟨∅, hempty⟩
    refine ⟨hpos, ?_⟩
    have hlog_ge0 : (0 : ℝ) ≤ Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpos)
    have h1m3 : 0 < 1 - 3 * δ := by linarith
    have hD_pos : 0 < D0 * (1 - 3 * δ) ^ T_max := mul_pos hD0_pos (pow_pos h1m3 _)
    have hD_le_n : D0 * (1 - 3 * δ) ^ T_max ≤ (n : ℝ) := by
      have hpow : (1 - 3 * δ) ^ T_max ≤ 1 := pow_le_one₀ h1m3.le (by linarith)
      nlinarith
    have hlogD_le : Real.log (D0 * (1 - 3 * δ) ^ T_max) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hD_pos hD_le_n
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have herr_nonneg : 0 ≤ err_rate := by
      have : 0 ≤ η_max := le_trans (by positivity) (hη_growth 0 (Nat.zero_le _))
      nlinarith
    have hterm : (m : ℝ) * Real.log (D0 * (1 - 3 * δ) ^ T_max) ≤ (k : ℝ) * Real.log (n : ℝ) := by
      calc (m : ℝ) * Real.log (D0 * (1 - 3 * δ) ^ T_max)
          ≤ (m : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlogD_le (Nat.cast_nonneg m)
        _ ≤ (k : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hmk_r hlogn_nonneg
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    nlinarith
  | succ rem ih =>
    intro hrem AR AC AM AP m Δ hAR hAC hAM hAP hΔ0 hηj hm_le hlo hhi
    set j := T_max - (rem + 1)
    set D := D0 * (1 - 3 * δ) ^ j
    have hj_le : j ≤ T_max := Nat.sub_le _ _
    have h1m3 : 0 < 1 - 3 * δ := by linarith
    have hD_pos : 0 < D := mul_pos hD0_pos (pow_pos h1m3 _)
    have hD_le_n : D ≤ (n : ℝ) := by
      have hpow : (1 - 3 * δ) ^ j ≤ 1 := pow_le_one₀ h1m3.le (by linarith)
      nlinarith
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have herr_nonneg : 0 ≤ err_rate := by
      have : 0 ≤ η_max := le_trans (by positivity) (hη_growth 0 (Nat.zero_le _))
      nlinarith
    by_cases hmk : m ≤ k
    · have hempty : (∅ : Finset (Fin n × Fin n)) ∈ goodMatchings k m AR AC AM AP := by
        classical
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro p hp; exact absurd hp (Finset.notMem_empty p)
        · intro p hp; exact absurd hp (Finset.notMem_empty p)
        · simp; exact hmk
      have hpos : 0 < (goodMatchings k m AR AC AM AP).card := Finset.card_pos.mpr ⟨∅, hempty⟩
      refine ⟨hpos, ?_⟩
      have hlog_ge0 : (0 : ℝ) ≤ Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpos)
      have hmk_r : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      have hlogD_le : Real.log D ≤ Real.log (n : ℝ) := Real.log_le_log hD_pos hD_le_n
      have hterm : (m : ℝ) * Real.log D ≤ (k : ℝ) * Real.log (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hlogD_le (Nat.cast_nonneg m))
          (mul_le_mul_of_nonneg_right hmk_r hlogn_nonneg)
      nlinarith
    · push Not at hmk
      have hm1 : 1 ≤ m := by omega
      have hη_le_max : Δ / D ≤ η_max := by
        have h1 : Δ / D ≤ Δ / D + 700 * δ := by linarith only [hδ0]
        exact le_trans h1 (le_trans hηj (hη_growth j hj_le))
      have hΔD : 10 * Δ ≤ D := by
        have h1 : Δ / D ≤ 1 / 10 := le_trans hη_le_max (le_trans hη_max (by norm_num))
        have h2 : Δ ≤ (1 / 10 : ℝ) * D := (div_le_iff₀ hD_pos).mp h1
        linarith only [h2]
      have hconc : (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 := hconc_all j hj_le
      rcases nibble_single_step h1 h2 h3 AR AC AM AP D Δ δ hodd hm1 hAR hAC hAM hAP
        hδ0 (by linarith only [hδ1] : δ ≤ 1 / 10000) hΔ0 hΔD hD_le_n hconc hlo hhi with
        ⟨r, ℱ, hℱpos, hℱmatch, hℱav, hℱcard, hℱlo, hℱhi, hrlo, hrhi, hℱlog⟩
      have hj_succ : T_max - rem = j + 1 := by omega
      set D' := D * (1 - 3 * δ)
      set Δ' := Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D
      have hD'_eq : D0 * (1 - 3 * δ) ^ (T_max - rem) = D' := by
        rw [hj_succ, pow_succ]
        dsimp only [D', D]
        ring
      have hΔ'0 : 0 ≤ Δ' := by
        have : 0 ≤ Δ / D := div_nonneg hΔ0 hD_pos.le
        positivity
      have hD'_pos : 0 < D' := mul_pos hD_pos h1m3
      have hcoef_lo : (95 / 100 : ℝ) ≤ 1 - 1000 * δ - 2 * (Δ / D) := by
        set η : ℝ := Δ / D
        have hηle : η ≤ η_max := hη_le_max
        linarith only [hδ1, hηle, hη_max]
      have hr_ge_95 : δ * (95 / 100 : ℝ) * (m : ℝ) ≤ (r : ℝ) := by
        calc δ * (95 / 100 : ℝ) * (m : ℝ)
            ≤ δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_lo hδ0.le) (Nat.cast_nonneg m)
          _ ≤ (r : ℝ) := hrlo
      have hr1 : 1 ≤ r := by
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show k ≤ m by omega)
        have h1' : δ * (95 / 100 : ℝ) * (k : ℝ) ≤ δ * (95 / 100 : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hkm (mul_nonneg hδ0.le (by norm_num))
        have hr_r : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hr_pos, h1', hr_ge_95]
        exact_mod_cast hr_r
      have hrm : r ≤ m := by
        set η : ℝ := Δ / D
        have hηle : η ≤ η_max := hη_le_max
        have hcoef_hi : 1 + 1000 * δ + 2 * η ≤ 2 := by linarith only [hδ1, hηle, hη_max]
        have h2δ : δ * (1 + 1000 * δ + 2 * η) ≤ 1 := by nlinarith only [hcoef_hi, hδ0, hδ1]
        have hrm_r : (r : ℝ) ≤ (m : ℝ) := by
          calc (r : ℝ) ≤ δ * (1 + 1000 * δ + 2 * η) * (m : ℝ) := hrhi
            _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right h2δ (Nat.cast_nonneg m)
            _ = (m : ℝ) := one_mul _
        exact_mod_cast hrm_r
      have hm'_le : ((m - r : ℕ) : ℝ) ≤ (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ (T_max - rem) := by
        rw [hj_succ, pow_succ, ← mul_assoc, Nat.cast_sub hrm]
        have h1' : (m : ℝ) - (r : ℝ) ≤ (m : ℝ) * (1 - (95 / 100 : ℝ) * δ) := by linarith only [hr_ge_95]
        have h2' : 0 ≤ 1 - (95 / 100 : ℝ) * δ := by linarith only [hδ1]
        calc (m : ℝ) - (r : ℝ) ≤ (m : ℝ) * (1 - (95 / 100 : ℝ) * δ) := h1'
          _ ≤ ((m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ j) * (1 - (95 / 100 : ℝ) * δ) :=
            mul_le_mul_of_nonneg_right hm_le h2'
      have hη'_bound : Δ' / D' + 700 * δ ≤
          (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ (T_max - rem) := by
        rw [hj_succ, pow_succ, ← mul_assoc]
        have hstep : Δ' / D' + 700 * δ ≤ (Δ / D + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) := by
          set η : ℝ := Δ / D
          have hdiv : Δ' / D' = (η * (1 + 3 * δ * η) + 2000 * δ ^ 2) / (1 - 3 * δ) := by
            dsimp only [Δ', D', η]
            field_simp [hD_pos.ne', h1m3.ne']
          rw [hdiv]
          have hgoal : (η * (1 + 3 * δ * η) + 2000 * δ ^ 2) / (1 - 3 * δ) ≤
              (η + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) - 700 * δ := by
            rw [div_le_iff₀ h1m3]
            have hη00 : 0 ≤ η := div_nonneg hΔ0 hD_pos.le
            have hηle : η ≤ 1 / 100 := le_trans hη_le_max hη_max
            have h1' : 0 ≤ δ * η * ((4 / 100 : ℝ) - 3 * η - (912 / 100 : ℝ) * δ) := by
              refine mul_nonneg (mul_nonneg hδ0.le hη00) ?_
              linarith only [hηle, hδ1]
            have h2' : 0 ≤ δ ^ 2 * (128 - 6384 * δ) := by
              refine mul_nonneg (sq_nonneg δ) ?_
              linarith only [hδ1]
            have hid : ((η + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) - 700 * δ) * (1 - 3 * δ) -
                (η * (1 + 3 * δ * η) + 2000 * δ ^ 2) =
                δ * η * ((4 / 100 : ℝ) - 3 * η - (912 / 100 : ℝ) * δ) + δ ^ 2 * (128 - 6384 * δ) := by
              ring
            linarith only [h1', h2', hid]
          exact le_sub_iff_add_le.mp hgoal
        have hpos1 : 0 ≤ 1 + (304 / 100 : ℝ) * δ := by linarith only [hδ0]
        exact le_trans hstep (mul_le_mul_of_nonneg_right hηj hpos1)
      set Φ_next : ℝ := ((m - r : ℕ) : ℝ) * Real.log D' - 3 * ((m - r : ℕ) : ℝ) -
        (k : ℝ) * Real.log (n : ℝ) - ((m - r : ℕ) : ℝ) * err_rate -
        (rem : ℝ) * (3 * Real.log (n : ℝ) + 5)
      have hIH_all : ∀ M₀ ∈ ℱ,
          0 < (goodMatchings k (m - r)
            (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
            (AM ∪ M₀.image dm) (AP ∪ M₀.image dp)).card ∧
          Φ_next ≤ Real.log ((goodMatchings k (m - r)
            (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
            (AM ∪ M₀.image dm) (AP ∪ M₀.image dp)).card : ℝ) := by
        intro M₀ hM₀
        have hAR' : (AR ∪ M₀.image Prod.fst).card + (m - r) = n := by
          rw [card_union_image_match AR Prod.fst M₀
            (fun p hp ↦ (hℱav M₀ hM₀ p hp).1)
            (fun p hp q hq hne ↦ (hℱmatch M₀ hM₀ p hp q hq hne).1), hℱcard M₀ hM₀]
          omega
        have hAC' : (AC ∪ M₀.image Prod.snd).card + (m - r) = n := by
          rw [card_union_image_match AC Prod.snd M₀
            (fun p hp ↦ (hℱav M₀ hM₀ p hp).2.1)
            (fun p hp q hq hne ↦ (hℱmatch M₀ hM₀ p hp q hq hne).2.1), hℱcard M₀ hM₀]
          omega
        have hAM' : (AM ∪ M₀.image dm).card + (m - r) = n := by
          rw [card_union_image_match AM dm M₀
            (fun p hp ↦ (hℱav M₀ hM₀ p hp).2.2.1)
            (fun p hp q hq hne ↦ (hℱmatch M₀ hM₀ p hp q hq hne).2.2.1), hℱcard M₀ hM₀]
          omega
        have hAP' : (AP ∪ M₀.image dp).card + (m - r) = n := by
          rw [card_union_image_match AP dp M₀
            (fun p hp ↦ (hℱav M₀ hM₀ p hp).2.2.2)
            (fun p hp q hq hne ↦ (hℱmatch M₀ hM₀ p hp q hq hne).2.2.2), hℱcard M₀ hM₀]
          omega
        have hres := ih (Nat.le_of_succ_le hrem)
          (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
          (AM ∪ M₀.image dm) (AP ∪ M₀.image dp) (m - r) Δ'
          hAR' hAC' hAM' hAP' hΔ'0 (by rw [hD'_eq]; exact hη'_bound) hm'_le
          (by rw [hD'_eq]; exact hℱlo M₀ hM₀) (by rw [hD'_eq]; exact hℱhi M₀ hM₀)
        rw [hD'_eq] at hres
        exact hres
      obtain ⟨M_min, hM_min_mem, hM_min_le⟩ :=
        Finset.exists_min_image ℱ (fun M₀ ↦ (goodMatchings k (m - r)
          (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
          (AM ∪ M₀.image dm) (AP ∪ M₀.image dp)).card) (Finset.card_pos.mp hℱpos)
      set C := (goodMatchings k (m - r)
        (AR ∪ M_min.image Prod.fst) (AC ∪ M_min.image Prod.snd)
        (AM ∪ M_min.image dm) (AP ∪ M_min.image dp)).card
      have hC_pos : 0 < C := (hIH_all M_min hM_min_mem).1
      have hC_log : Φ_next ≤ Real.log (C : ℝ) := (hIH_all M_min hM_min_mem).2
      have hdc : ℱ.card * C ≤ (goodMatchings k m AR AC AM AP).card * m.choose r :=
        matching_step_double_count AR AC AM AP hAR ℱ hℱmatch hℱav hℱcard C hM_min_le
      have hch_pos : 0 < m.choose r := Nat.choose_pos hrm
      have hcnt_pos : 0 < (goodMatchings k m AR AC AM AP).card := by
        by_contra h0
        have hEq0 : (goodMatchings k m AR AC AM AP).card = 0 := by omega
        rw [hEq0, zero_mul] at hdc
        have hpos_prod : 0 < ℱ.card * C := Nat.mul_pos hℱpos hC_pos
        omega
      refine ⟨hcnt_pos, ?_⟩
      have hdc_r : (ℱ.card : ℝ) * (C : ℝ) ≤
          ((goodMatchings k m AR AC AM AP).card : ℝ) * ((m.choose r : ℕ) : ℝ) := by
        exact_mod_cast hdc
      have hℱpos_r : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.mpr hℱpos
      have hCpos_r : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
      have hcnt_r : (0 : ℝ) < ((goodMatchings k m AR AC AM AP).card : ℝ) := Nat.cast_pos.mpr hcnt_pos
      have hch_r : (0 : ℝ) < ((m.choose r : ℕ) : ℝ) := Nat.cast_pos.mpr hch_pos
      have hlog_dc := Real.log_le_log (mul_pos hℱpos_r hCpos_r) hdc_r
      rw [Real.log_mul hℱpos_r.ne' hCpos_r.ne', Real.log_mul hcnt_r.ne' hch_r.ne'] at hlog_dc
      have hch_log := log_choose_upper hr1 hrm
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hmr_ratio : (m : ℝ) / (r : ℝ) ≤ (1 / δ) * (1 - (1000 * δ + 2 * (Δ / D)))⁻¹ := by
        set η : ℝ := Δ / D
        set c : ℝ := 1 - (1000 * δ + 2 * η)
        have hcoef' : (95 / 100 : ℝ) ≤ 1 - 1000 * δ - 2 * η := hcoef_lo
        have h1pos : 0 < c := by
          dsimp only [c]
          linarith only [hcoef']
        rw [div_le_iff₀ hr_pos_r]
        have hmul : (m : ℝ) ≤ (1 / δ) * c⁻¹ * (r : ℝ) := by
          have hr_ge_c : δ * c * (m : ℝ) ≤ (r : ℝ) := by
            have hid : δ * c * (m : ℝ) = δ * (1 - 1000 * δ - 2 * η) * (m : ℝ) := by
              dsimp only [c]; ring
            exact hid.le.trans hrlo
          calc (m : ℝ) = (1 / δ) * c⁻¹ * (δ * c * (m : ℝ)) := by field_simp [hδ0.ne', h1pos.ne']
            _ ≤ (1 / δ) * c⁻¹ * (r : ℝ) := by gcongr
        exact hmul
      have hlog_mr : Real.log ((m : ℝ) / (r : ℝ)) ≤
          -Real.log δ + 2000 * δ + 4 * (Δ / D) := by
        set η : ℝ := Δ / D
        set x : ℝ := 1000 * δ + 2 * η
        have hη_nn : 0 ≤ η := div_nonneg hΔ0 hD_pos.le
        have hcoef' : (95 / 100 : ℝ) ≤ 1 - 1000 * δ - 2 * η := hcoef_lo
        have hx0 : 0 ≤ x := by dsimp only [x]; linarith only [hδ0, hη_nn]
        have hx12 : x ≤ 1 / 2 := by dsimp only [x]; linarith only [hcoef']
        have h1pos : 0 < 1 - x := by linarith only [hx12]
        have hmr_x : (m : ℝ) / (r : ℝ) ≤ (1 / δ) * (1 - x)⁻¹ := hmr_ratio
        have hle := Real.log_le_log (div_pos hm_pos_r hr_pos_r) hmr_x
        rw [Real.log_mul (one_div_pos.mpr hδ0).ne' (inv_pos.mpr h1pos).ne',
          Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub, Real.log_inv] at hle
        have hneg := neg_log_one_sub_le hx0 hx12
        have hx2 : x + 2 * x ^ 2 ≤ 2 * x := by nlinarith only [hx0, hx12]
        have h2x : -Real.log δ + 2 * x = -Real.log δ + 2000 * δ + 4 * η := by dsimp only [x]; ring
        have hstep : Real.log ((m : ℝ) / (r : ℝ)) ≤ -Real.log δ + 2 * x := by
          linarith only [hle, hneg, hx2]
        exact hstep.trans (le_of_eq h2x)
      have hch_bound : Real.log ((m.choose r : ℕ) : ℝ) ≤
          (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D)) := by
        calc Real.log ((m.choose r : ℕ) : ℝ)
            ≤ (r : ℝ) * (Real.log ((m : ℝ) / (r : ℝ)) + 1) := hch_log
          _ ≤ (r : ℝ) * (-Real.log δ + 2000 * δ + 4 * (Δ / D) + 1) := by gcongr
          _ = (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D)) := by ring
      have hlogD' : Real.log D' = Real.log D + Real.log (1 - 3 * δ) :=
        Real.log_mul hD_pos.ne' h1m3.ne'
      have hneg3 : -Real.log (1 - 3 * δ) ≤ 3 * δ + 18 * δ ^ 2 := by
        have h := neg_log_one_sub_le (by linarith only [hδ0] : 0 ≤ 3 * δ) (by linarith only [hδ1] : 3 * δ ≤ 1 / 2)
        have hsq : 2 * (3 * δ) ^ 2 = 18 * δ ^ 2 := by ring
        linarith only [h, hsq]
      have hmr_cast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
      have hdrift : -((m : ℝ) - (r : ℝ)) * Real.log (1 - 3 * δ) - 3 * (r : ℝ) ≤
          (r : ℝ) * (6040 * δ + 12 * (Δ / D)) := by
        have hm_ge : 0 ≤ (m : ℝ) - (r : ℝ) := by linarith only [hmr_cast, Nat.cast_nonneg (α := ℝ) (m - r)]
        have h1' : -((m : ℝ) - (r : ℝ)) * Real.log (1 - 3 * δ) ≤ (m : ℝ) * (3 * δ + 18 * δ ^ 2) := by
          have hstep1 : ((m : ℝ) - (r : ℝ)) * (-Real.log (1 - 3 * δ)) ≤
              ((m : ℝ) - (r : ℝ)) * (3 * δ + 18 * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hneg3 hm_ge
          have hstep2 : ((m : ℝ) - (r : ℝ)) * (3 * δ + 18 * δ ^ 2) ≤ (m : ℝ) * (3 * δ + 18 * δ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hr_pos_r]) (by positivity)
          linarith only [hstep1, hstep2]
        have h2' : (m : ℝ) * (3 * δ + 18 * δ ^ 2) - 3 * (r : ℝ) ≤
            (3018 * δ + 6 * (Δ / D)) * (δ * (m : ℝ)) := by
          have hid : (m : ℝ) * (3 * δ + 18 * δ ^ 2) -
              3 * (δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ)) =
              (3018 * δ + 6 * (Δ / D)) * (δ * (m : ℝ)) := by ring
          have h3r : 3 * (δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ)) ≤ 3 * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hrlo (by norm_num)
          exact le_trans (sub_le_sub_left h3r _) (le_of_eq hid)
        have h3' : δ * (m : ℝ) ≤ 2 * (r : ℝ) := by linarith only [hr_ge_95]
        have h4' : 0 ≤ 3018 * δ + 6 * (Δ / D) :=
          add_nonneg (mul_nonneg (by norm_num) hδ0.le) (mul_nonneg (by norm_num) (div_nonneg hΔ0 hD_pos.le))
        have h5' : (3018 * δ + 6 * (Δ / D)) * (δ * (m : ℝ)) ≤
            (3018 * δ + 6 * (Δ / D)) * (2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left h3' h4'
        have h6' : (3018 * δ + 6 * (Δ / D)) * (2 * (r : ℝ)) ≤
            (r : ℝ) * (6040 * δ + 12 * (Δ / D)) := by
          have hid : (r : ℝ) * (6040 * δ + 12 * (Δ / D)) -
              (3018 * δ + 6 * (Δ / D)) * (2 * (r : ℝ)) = 4 * (r : ℝ) * δ := by ring
          have hpos : 0 ≤ 4 * (r : ℝ) * δ := by positivity
          exact sub_nonneg.mp (hid ▸ hpos)
        exact le_trans (sub_le_sub_right h1' _) (le_trans h2' (le_trans h5' h6'))
      have hrem_cast : ((rem + 1 : ℕ) : ℝ) = (rem : ℝ) + 1 := by push_cast; ring
      rw [hrem_cast]
      dsimp only [Φ_next] at hC_log
      rw [hmr_cast, hlogD'] at hC_log
      have herr_r : (r : ℝ) * (2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * (Δ / D)) ≤
          (r : ℝ) * err_rate := by
        refine mul_le_mul_of_nonneg_left ?_ hr_pos_r.le
        set η : ℝ := Δ / D
        have hηle : η ≤ η_max := hη_le_max
        linarith only [herr, hηle]
      have h56 : 0 ≤ 56 * (r : ℝ) * δ :=
        mul_nonneg (mul_nonneg (by norm_num) hr_pos_r.le) hδ0.le
      have hcomb :
          (m : ℝ) * Real.log D - 3 * (m : ℝ) - (k : ℝ) * Real.log (n : ℝ) - (m : ℝ) * err_rate -
            ((rem : ℝ) + 1) * (3 * Real.log (n : ℝ) + 5) =
          ((((m : ℝ) - (r : ℝ)) * (Real.log D + Real.log (1 - 3 * δ)) - 3 * ((m : ℝ) - (r : ℝ)) -
            (k : ℝ) * Real.log (n : ℝ) - ((m : ℝ) - (r : ℝ)) * err_rate -
            (rem : ℝ) * (3 * Real.log (n : ℝ) + 5)) +
          ((r : ℝ) * (Real.log D - Real.log δ + 1 - 2048 * δ * Real.log (n : ℝ) - 4 * (Δ / D) - 4 * δ) -
            3 * Real.log (n : ℝ) - 5) -
          (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D))) +
          ((-((m : ℝ) - (r : ℝ)) * Real.log (1 - 3 * δ) - 3 * (r : ℝ)) -
            (r : ℝ) * (6040 * δ + 12 * (Δ / D))) +
          ((r : ℝ) * (2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * (Δ / D)) - (r : ℝ) * err_rate) -
          56 * (r : ℝ) * δ := by ring
      rw [hcomb]
      have hA : (-((m : ℝ) - (r : ℝ)) * Real.log (1 - 3 * δ) - 3 * (r : ℝ)) -
          (r : ℝ) * (6040 * δ + 12 * (Δ / D)) ≤ 0 := sub_nonpos.mpr hdrift
      have hE : (r : ℝ) * (2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * (Δ / D)) -
          (r : ℝ) * err_rate ≤ 0 := sub_nonpos.mpr herr_r
      have hX : (((m : ℝ) - (r : ℝ)) * (Real.log D + Real.log (1 - 3 * δ)) - 3 * ((m : ℝ) - (r : ℝ)) -
            (k : ℝ) * Real.log (n : ℝ) - ((m : ℝ) - (r : ℝ)) * err_rate -
            (rem : ℝ) * (3 * Real.log (n : ℝ) + 5)) +
          ((r : ℝ) * (Real.log D - Real.log δ + 1 - 2048 * δ * Real.log (n : ℝ) - 4 * (Δ / D) - 4 * δ) -
            3 * Real.log (n : ℝ) - 5) -
          (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D)) ≤
          Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) := by
        have h1' : _ + _ ≤ Real.log (C : ℝ) + Real.log (#ℱ : ℝ) := add_le_add hC_log hℱlog
        have h2' : Real.log (C : ℝ) + Real.log (#ℱ : ℝ) - Real.log ((m.choose r : ℕ) : ℝ) ≤
            Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) := by linarith only [hlog_dc]
        have h3' : Real.log (C : ℝ) + Real.log (#ℱ : ℝ) -
            (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D)) ≤
            Real.log (C : ℝ) + Real.log (#ℱ : ℝ) - Real.log ((m.choose r : ℕ) : ℝ) :=
          sub_le_sub_left hch_bound _
        exact le_trans (sub_le_sub_right h1' _) (le_trans h3' h2')
      exact le_trans (sub_le_self _ h56)
        (by simpa only [add_zero] using add_le_add (add_le_add hX hA) hE)

private lemma natLog_poly_eventually_small (K : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * ((Nat.log 2 n : ℝ) ^ K) ≤ (n : ℝ) := by
  have hlim : Tendsto (fun x : ℝ ↦ x ^ K * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := max 1 (|C| / (Real.log 2) ^ K)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev := (Metric.tendsto_nhds.mp hlim) (1 / B) (one_div_pos.mpr hB)
  rcases Filter.eventually_atTop.mp hev with ⟨X, hX⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (X / Real.log 2))
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ M))] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn2M : 2 ^ M ≤ n := le_trans (le_max_right _ _) hn
  have hLM : M ≤ Nat.log 2 n := by
    have h1 := Nat.log_mono_right (b := 2) hn2M
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  set L := Nat.log 2 n
  have hx_ge : X ≤ (L : ℝ) * Real.log 2 := by
    have hM1 : X / Real.log 2 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have hM2 : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLM
    have hlt : X / Real.log 2 < (L : ℝ) := lt_of_lt_of_le hM1 hM2
    exact le_of_lt ((div_lt_iff₀ hlog2).mp hlt)
  have hball := hX ((L : ℝ) * Real.log 2) hx_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
  have hexp_le : Real.exp ((L : ℝ) * Real.log 2) ≤ (n : ℝ) := by
    have h2L : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hEq : Real.exp ((L : ℝ) * Real.log 2) = (2 : ℝ) ^ L := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    linarith
  have h1 : ((L : ℝ) * Real.log 2) ^ K ≤ (1 / B) * Real.exp ((L : ℝ) * Real.log 2) := by
    have := mul_le_mul_of_nonneg_right hball.le (Real.exp_pos ((L : ℝ) * Real.log 2)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [mul_pow] at h1
  have hC_le : C ≤ B * (Real.log 2) ^ K := by
    have hB2 : |C| / (Real.log 2) ^ K ≤ B := le_max_right _ _
    have hmul := (div_le_iff₀ (pow_pos hlog2 K)).mp hB2
    exact le_trans (le_abs_self C) hmul
  calc C * (L : ℝ) ^ K
      ≤ (B * (Real.log 2) ^ K) * (L : ℝ) ^ K := mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = B * ((L : ℝ) ^ K * (Real.log 2) ^ K) := by ring
    _ ≤ B * ((1 / B) * Real.exp ((L : ℝ) * Real.log 2)) := mul_le_mul_of_nonneg_left h1 hB.le
    _ = Real.exp ((L : ℝ) * Real.log 2) := by field_simp [hB.ne']
    _ ≤ (n : ℝ) := hexp_le

private lemma final_log_bound {n s k m0 T_max L D_nat cnt : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hn16 : 16 ≤ n) (hL_eq : L = Nat.log 2 n)
    (hL_gt1000 : (1000 : ℝ) < (L : ℝ)) (hL_gt_eps : 200000 / ε < (L : ℝ))
    (hpolyn : (10 : ℝ) ^ 20 * (L : ℝ) ^ 300 ≤ (n : ℝ))
    (hs_le_real : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2)
    (hk_le_real : (k : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 8)
    (hs_le_n : s ≤ n) (hm0_eq : m0 = n - s)
    (hD0_ge : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) ≤ (D_nat : ℝ))
    (hT_le : (T_max : ℝ) ≤ 9 * Real.log (L : ℝ) / (1 / (L : ℝ) ^ 32) + 1)
    (hcnt_log : (m0 : ℝ) * Real.log (D_nat : ℝ) - 3 * (m0 : ℝ) - (k : ℝ) * Real.log (n : ℝ) -
      (m0 : ℝ) * (2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ) + 8100 * (1 / (L : ℝ) ^ 32) +
        20 * (702 / (L : ℝ) ^ 4)) -
      (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) ≤ Real.log (cnt : ℝ)) :
    -3 - ε ≤ Real.log (cnt : ℝ) / (n : ℝ) - Real.log (n : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_gt1000]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_le : Real.log (n : ℝ) ≤ (L : ℝ) + 1 := by rw [hL_eq]; exact log_le_natLog_add_one n (by omega)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_pow_le : ∀ p ≤ 300, (L : ℝ) ^ p ≤ (L : ℝ) ^ 300 := fun p hp ↦
    pow_le_pow_right₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ)) hp
  have hlogD_ge : Real.log (n : ℝ) - 4 / (L : ℝ) ^ 2 ≤ Real.log (D_nat : ℝ) := by
    have h3L2 : 3 / (L : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (pow_pos hL_pos 2) (by norm_num)]; nlinarith only [hL_gt1000]
    have h1' := Real.log_le_log (mul_pos hn_pos (by linarith only [h3L2] : 0 < 1 - 3 / (L : ℝ) ^ 2)) hD0_ge
    rw [Real.log_mul hn_pos.ne' (by linarith only [h3L2])] at h1'
    have h2' := neg_log_one_sub_le (div_nonneg (by norm_num) (pow_nonneg hL_pos.le 2)) h3L2
    have h3' : 2 * (3 / (L : ℝ) ^ 2) ^ 2 ≤ 1 / (L : ℝ) ^ 2 := by
      have : (18 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_gt1000]
      calc 2 * (3 / (L : ℝ) ^ 2) ^ 2 = 18 / (L : ℝ) ^ 4 := by ring
        _ ≤ (L : ℝ) ^ 2 / (L : ℝ) ^ 4 := div_le_div_of_nonneg_right this (pow_nonneg hL_pos.le 4)
        _ = 1 / (L : ℝ) ^ 2 := by field_simp [hL_pos.ne']
    have h4' : 3 / (L : ℝ) ^ 2 + 1 / (L : ℝ) ^ 2 = 4 / (L : ℝ) ^ 2 := by ring
    linarith only [h1', h2', h3', h4']
  have hm0_cast : (m0 : ℝ) = (n : ℝ) - (s : ℝ) := by rw [hm0_eq]; exact Nat.cast_sub hs_le_n
  have hm0_le : (m0 : ℝ) ≤ (n : ℝ) := by rw [hm0_eq]; exact_mod_cast Nat.sub_le n s
  have hterm1 : (m0 : ℝ) * Real.log (D_nat : ℝ) / (n : ℝ) - Real.log (n : ℝ) ≥ -(ε / 5) := by
    have h1' : (m0 : ℝ) * Real.log (D_nat : ℝ) ≥
        ((n : ℝ) - (s : ℝ)) * (Real.log (n : ℝ) - 4 / (L : ℝ) ^ 2) := by
      rw [hm0_cast]
      have hm0_nn : 0 ≤ (n : ℝ) - (s : ℝ) := by
        have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
        linarith only [this]
      exact mul_le_mul_of_nonneg_left hlogD_ge hm0_nn
    have h2' : (s : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (2 / (L : ℝ)) := by
      have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith only [hL_gt1000]
      calc (s : ℝ) * Real.log (n : ℝ)
          ≤ ((n : ℝ) / (L : ℝ) ^ 2) * (2 * (L : ℝ)) :=
            mul_le_mul hs_le_real (le_trans hlogn_le hL1) hlogn_nn (div_nonneg hn_pos.le (pow_nonneg hL_pos.le 2))
        _ = (n : ℝ) * (2 / (L : ℝ)) := by field_simp [hL_pos.ne']
    have h3' : 4 / (L : ℝ) ^ 2 + 2 / (L : ℝ) ≤ ε / 5 := by
      have h4L : 4 / (L : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
        rw [div_le_div_iff₀ (pow_pos hL_pos 2) hL_pos]; nlinarith only [hL_gt1000]
      have h3L : 3 / (L : ℝ) ≤ ε / 5 := by
        rw [div_le_iff₀ hL_pos]
        have hgt : 200000 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt_eps
        linarith only [hgt]
      have hsumL : 1 / (L : ℝ) + 2 / (L : ℝ) = 3 / (L : ℝ) := by ring
      linarith only [h4L, h3L, hsumL]
    have h4' : (m0 : ℝ) * Real.log (D_nat : ℝ) ≥ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * (ε / 5) := by
      have hs4 : 0 ≤ (s : ℝ) * (4 / (L : ℝ) ^ 2) := mul_nonneg (Nat.cast_nonneg s) (div_nonneg (by norm_num) (pow_nonneg hL_pos.le 2))
      nlinarith only [h1', h2', h3', hs4, hn_pos]
    have h5' := div_le_div_of_nonneg_right h4' hn_pos.le
    have hEq : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * (ε / 5)) / (n : ℝ) =
        Real.log (n : ℝ) - ε / 5 := by field_simp [hn_pos.ne']
    linarith only [h5', hEq]
  have hterm2 : -3 * (m0 : ℝ) / (n : ℝ) ≥ -3 := by
    have h1' : 3 * (m0 : ℝ) / (n : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hn_pos]; linarith only [hm0_le]
    have hEq : -3 * (m0 : ℝ) / (n : ℝ) = -(3 * (m0 : ℝ) / (n : ℝ)) := by ring
    linarith only [h1', hEq]
  have hterm3 : (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ ε / 5 := by
    have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith only [hL_gt1000]
    have hL8 : (L : ℝ) ≤ (L : ℝ) ^ 7 := by
      have := pow_le_pow_right₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ)) (by norm_num : 1 ≤ 7)
      simpa using this
    calc (k : ℝ) * Real.log (n : ℝ) / (n : ℝ)
        ≤ (((n : ℝ) / (L : ℝ) ^ 8) * (2 * (L : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hk_le_real (by linarith only [hlogn_le, hL1]) hlogn_nn (div_nonneg hn_pos.le (pow_nonneg hL_pos.le 8)))
            hn_pos.le
      _ = 2 / (L : ℝ) ^ 7 := by field_simp [hn_pos.ne', hL_pos.ne']
      _ ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hL_pos hL8
      _ ≤ ε / 5 := by
        rw [div_le_iff₀ hL_pos]
        have hgt : 200000 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt_eps
        linarith only [hgt]
  set err_rate : ℝ := 2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ) +
    8100 * (1 / (L : ℝ) ^ 32) + 20 * (702 / (L : ℝ) ^ 4)
  have hterm4 : (m0 : ℝ) * err_rate / (n : ℝ) ≤ ε / 5 := by
    have herr_le : err_rate ≤ 20000 / (L : ℝ) := by
      dsimp only [err_rate]
      have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith only [hL_gt1000]
      have hL31 : (L : ℝ) ≤ (L : ℝ) ^ 31 := by
        have := pow_le_pow_right₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ)) (by norm_num : 1 ≤ 31)
        simpa using this
      have hL4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
        have := pow_le_pow_right₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ)) (by norm_num : 1 ≤ 4)
        simpa using this
      have hpow32 : (L : ℝ) ^ 32 = (L : ℝ) * (L : ℝ) ^ 31 := pow_succ' (L : ℝ) 31
      have h1' : 2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ) ≤ 4096 / (L : ℝ) := by
        have hEq1 : 2048 * (1 / (L : ℝ) ^ 32) * (2 * (L : ℝ)) = 4096 / (L : ℝ) ^ 31 := by
          rw [hpow32, mul_one_div, div_mul_eq_mul_div,
            show (2048 : ℝ) * (2 * (L : ℝ)) = (L : ℝ) * 4096 by ring,
            mul_div_mul_left _ _ hL_pos.ne']
        calc 2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ)
            ≤ 2048 * (1 / (L : ℝ) ^ 32) * (2 * (L : ℝ)) := by
              have hnn : 0 ≤ 2048 * (1 / (L : ℝ) ^ 32) := mul_nonneg (by norm_num) (one_div_nonneg.mpr (pow_nonneg hL_pos.le 32))
              exact mul_le_mul_of_nonneg_left (by linarith only [hlogn_le, hL1]) hnn
          _ = 4096 / (L : ℝ) ^ 31 := hEq1
          _ ≤ 4096 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hL_pos hL31
      have h2' : 8100 * (1 / (L : ℝ) ^ 32) ≤ 10 / (L : ℝ) := by
        have h810 : (8100 : ℝ) ≤ 10 * (L : ℝ) ^ 31 := by
          have : (810 : ℝ) ≤ (L : ℝ) ^ 31 := le_trans (by linarith only [hL_gt1000]) hL31
          linarith only [this]
        calc 8100 * (1 / (L : ℝ) ^ 32)
            = 8100 / ((L : ℝ) * (L : ℝ) ^ 31) := by rw [mul_one_div, hpow32]
          _ ≤ (10 * (L : ℝ) ^ 31) / ((L : ℝ) * (L : ℝ) ^ 31) :=
              div_le_div_of_nonneg_right h810 (mul_nonneg hL_pos.le (pow_nonneg hL_pos.le 31))
          _ = 10 / (L : ℝ) := mul_div_mul_right 10 (L : ℝ) (pow_ne_zero 31 hL_pos.ne')
      have h3' : 20 * (702 / (L : ℝ) ^ 4) ≤ 14040 / (L : ℝ) := by
        have hEq : 20 * (702 / (L : ℝ) ^ 4) = 14040 / (L : ℝ) ^ 4 := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_left (by norm_num) hL_pos hL4
      have hsum : 4096 / (L : ℝ) + 10 / (L : ℝ) + 14040 / (L : ℝ) ≤ 20000 / (L : ℝ) := by
        have hEq : 4096 / (L : ℝ) + 10 / (L : ℝ) + 14040 / (L : ℝ) = 18146 / (L : ℝ) := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
      linarith only [h1', h2', h3', hsum]
    have herr_nn : 0 ≤ err_rate := by
      dsimp only [err_rate]
      have h1 : 0 ≤ 2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) (one_div_nonneg.mpr (pow_nonneg hL_pos.le 32))) hlogn_nn
      have h2 : 0 ≤ 8100 * (1 / (L : ℝ) ^ 32) :=
        mul_nonneg (by norm_num) (one_div_nonneg.mpr (pow_nonneg hL_pos.le 32))
      have h3 : 0 ≤ 20 * (702 / (L : ℝ) ^ 4) :=
        mul_nonneg (by norm_num) (div_nonneg (by norm_num) (pow_nonneg hL_pos.le 4))
      linarith only [h1, h2, h3]
    calc (m0 : ℝ) * err_rate / (n : ℝ)
        ≤ (n : ℝ) * err_rate / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm0_le herr_nn) hn_pos.le
      _ = err_rate := by field_simp [hn_pos.ne']
      _ ≤ 20000 / (L : ℝ) := herr_le
      _ ≤ ε / 5 := by
        rw [div_le_iff₀ hL_pos]
        have hgt : 200000 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt_eps
        linarith only [hgt]
  have hterm5 : (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) / (n : ℝ) ≤ ε / 5 := by
    have hlogL_le : Real.log (L : ℝ) ≤ (L : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [])
    have hT_bound : (T_max : ℝ) ≤ 10 * (L : ℝ) ^ 33 := by
      have h1' : 9 * Real.log (L : ℝ) / (1 / (L : ℝ) ^ 32) ≤ 9 * (L : ℝ) ^ 33 := by
        rw [div_div_eq_mul_div, div_one]
        have h2 : 9 * Real.log (L : ℝ) * (L : ℝ) ^ 32 ≤ 9 * (L : ℝ) * (L : ℝ) ^ 32 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL_le (by norm_num)) (pow_nonneg hL_pos.le 32)
        have h3 : 9 * (L : ℝ) * (L : ℝ) ^ 32 = 9 * (L : ℝ) ^ 33 := by rw [mul_assoc, ← pow_succ']
        linarith only [h2, h3]
      have h2' : (1 : ℝ) ≤ (L : ℝ) ^ 33 := one_le_pow₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ))
      linarith only [hT_le, h1', h2']
    have h3log : 3 * Real.log (n : ℝ) + 5 ≤ 4 * (L : ℝ) := by linarith only [hlogn_le, hL_gt1000]
    have hL35 : (L : ℝ) ^ 35 ≤ (L : ℝ) ^ 300 := hL_pow_le 35 (by norm_num)
    have hnum : (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) ≤ 40 * (L : ℝ) ^ 34 := by
      have hEq : (10 * (L : ℝ) ^ 33) * (4 * (L : ℝ)) = 40 * (L : ℝ) ^ 34 := by
        rw [show (10 * (L : ℝ) ^ 33) * (4 * (L : ℝ)) = 40 * ((L : ℝ) ^ 33 * (L : ℝ)) by ring, ← pow_succ]
      calc (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5)
          ≤ (10 * (L : ℝ) ^ 33) * (4 * (L : ℝ)) :=
            mul_le_mul hT_bound h3log (by linarith only [hlogn_nn]) (mul_nonneg (by norm_num) (pow_nonneg hL_pos.le 33))
        _ = 40 * (L : ℝ) ^ 34 := hEq
    have hdiv : 40 * (L : ℝ) ^ 34 / (n : ℝ) ≤ 40 / (L : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hL_pos]
      have hEq : 40 * (L : ℝ) ^ 34 * (L : ℝ) = 40 * (L : ℝ) ^ 35 := by rw [mul_assoc, ← pow_succ]
      rw [hEq]
      nlinarith only [hpolyn, hL35, pow_nonneg hL_pos.le 300]
    have h40 : 40 / (L : ℝ) ≤ ε / 5 := by
      rw [div_le_iff₀ hL_pos]
      have hgt : 200000 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt_eps
      linarith only [hgt]
    calc (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) / (n : ℝ)
        ≤ 40 * (L : ℝ) ^ 34 / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
      _ ≤ 40 / (L : ℝ) := hdiv
      _ ≤ ε / 5 := h40
  have hdiv_all := div_le_div_of_nonneg_right hcnt_log hn_pos.le
  have hEq : ((m0 : ℝ) * Real.log (D_nat : ℝ) - 3 * (m0 : ℝ) - (k : ℝ) * Real.log (n : ℝ) -
      (m0 : ℝ) * err_rate - (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5)) / (n : ℝ) =
      (m0 : ℝ) * Real.log (D_nat : ℝ) / (n : ℝ) - 3 * (m0 : ℝ) / (n : ℝ) -
      (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) - (m0 : ℝ) * err_rate / (n : ℝ) -
      (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) / (n : ℝ) := by ring
  have hneg : -3 * (m0 : ℝ) / (n : ℝ) = -(3 * (m0 : ℝ) / (n : ℝ)) := by ring
  linarith only [hdiv_all, hEq, hneg, hterm1, hterm2, hterm3, hterm4, hterm5, hε]

theorem main : H1 → H2 → H3 → OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H2 := by
  intro h1 h2 h3 ε hε
  obtain ⟨L0, hL0⟩ := exists_nat_gt (max 1000 (200000 / ε))
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hge : ∀ᶠ n : ℕ in toroidalDegrees, max 16 (2 ^ L0) ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop (max 16 (2 ^ L0)))
  have hpoly : ∀ᶠ n : ℕ in toroidalDegrees,
      (10 : ℝ) ^ 20 * ((Nat.log 2 n : ℝ) ^ 300) ≤ (n : ℝ) :=
    Filter.Eventually.filter_mono inf_le_left (natLog_poly_eventually_small 300 ((10 : ℝ) ^ 20))
  filter_upwards [hmod, hge, hpoly] with n hmodn hgn hpolyn
  dsimp only
  set L := Nat.log 2 n
  set s := n / L ^ 2
  set k := n / L ^ 8
  set Δ_nat := n / L ^ 40
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hgn
  have hn2L0 : 2 ^ L0 ≤ n := le_trans (le_max_right _ _) hgn
  have hL_ge_L0 : L0 ≤ L := by
    have h1' := Nat.log_mono_right (b := 2) hn2L0
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1'
  have hL_gt1000 : (1000 : ℝ) < (L : ℝ) := by
    have : (1000 : ℝ) < (L0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL0
    have : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_L0
    linarith
  have hL_gt_eps : 200000 / ε < (L : ℝ) := by
    have : 200000 / ε < (L0 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hL0
    have : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_L0
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hodd : Odd n := by
    rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  intro AR AC AM AP D_nat hpre
  rcases hpre with ⟨hARs, hACs, hAMs, hAPs, hDlo_nat, hDhi_nat, hdegR, hdegC, hdegM, hdegP⟩
  have hs_le_real : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have hmul : s * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    have hmul_r : (s : ℝ) * (L : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmul_r
  have hk_le_real : (k : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 8 := by
    have hmul : k * L ^ 8 ≤ n := Nat.div_mul_le_self n (L ^ 8)
    have hmul_r : (k : ℝ) * (L : ℝ) ^ 8 ≤ (n : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmul_r
  have hΔ_le_real : (Δ_nat : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 40 := by
    have hmul : Δ_nat * L ^ 40 ≤ n := Nat.div_mul_le_self n (L ^ 40)
    have hmul_r : (Δ_nat : ℝ) * (L : ℝ) ^ 40 ≤ (n : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmul_r
  have hL_pow_le : ∀ p ≤ 300, (L : ℝ) ^ p ≤ (L : ℝ) ^ 300 := fun p hp ↦
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (L : ℝ)) hp
  have hs_le_n : 6 * s ≤ n := by
    have : (6 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
      have h1' : (6 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      have h2' := mul_le_mul_of_nonneg_left hs_le_real (by norm_num : (0 : ℝ) ≤ 6)
      have h3' : 6 * ((n : ℝ) / (L : ℝ) ^ 2) ≤ (n : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    exact_mod_cast this
  have hD0_ge : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) ≤ (D_nat : ℝ) := by
    have h3s_le : 3 * s ≤ n := le_trans (Nat.mul_le_mul_right s (by norm_num : 3 ≤ 6)) hs_le_n
    have h1' : (n : ℝ) - 3 * (s : ℝ) ≤ (D_nat : ℝ) := by
      have : ((n - 3 * s : ℕ) : ℝ) ≤ (D_nat : ℝ) := by exact_mod_cast hDlo_nat
      rw [Nat.cast_sub h3s_le] at this
      push_cast at this
      exact this
    have h2' : 3 * (s : ℝ) ≤ (n : ℝ) * (3 / (L : ℝ) ^ 2) := by
      calc 3 * (s : ℝ) ≤ 3 * ((n : ℝ) / (L : ℝ) ^ 2) := by linarith
        _ = (n : ℝ) * (3 / (L : ℝ) ^ 2) := by ring
    linarith
  have hD0_ge_half : (n : ℝ) / 2 ≤ (D_nat : ℝ) := by
    have h1' : 3 / (L : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hL_gt1000]
    nlinarith only [hD0_ge, h1', hn_pos]
  have hD0_pos : (0 : ℝ) < (D_nat : ℝ) := by linarith only [hD0_ge_half, hn_pos]
  have hD0_le : (D_nat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDhi_nat
  have hk_ge_half : (n : ℝ) / (2 * (L : ℝ) ^ 8) ≤ (k : ℝ) := by
    have hL8_pos : 0 < L ^ 8 := pow_pos (Nat.cast_pos.mp hL_pos) 8
    have hlt : n < (k + 1) * L ^ 8 := by
      have h := Nat.lt_div_mul_add (a := n) (b := L ^ 8) hL8_pos
      rw [add_mul, one_mul]
      exact h
    have hlt_r : (n : ℝ) < ((k : ℝ) + 1) * (L : ℝ) ^ 8 := by exact_mod_cast hlt
    have hL8 : (L : ℝ) ^ 8 ≤ (L : ℝ) ^ 300 := hL_pow_le 8 (by norm_num)
    have hn_big : 2 * (L : ℝ) ^ 8 ≤ (n : ℝ) := by
      nlinarith only [hpolyn, hL8, show (0 : ℝ) ≤ (L : ℝ) ^ 300 by positivity]
    have hdiv : (n : ℝ) / (L : ℝ) ^ 8 - 1 ≤ (k : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 8)).mpr hlt_r
      linarith only [this]
    have hhalf : (n : ℝ) / (2 * (L : ℝ) ^ 8) ≤ (n : ℝ) / (L : ℝ) ^ 8 - 1 := by
      rw [le_sub_iff_add_le, div_eq_mul_inv, div_eq_mul_inv]
      have h1' : (n : ℝ) / (L : ℝ) ^ 8 ≥ 2 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith only [hn_big]
      have hEq : (n : ℝ) * (2 * (L : ℝ) ^ 8)⁻¹ = (1 / 2) * ((n : ℝ) * ((L : ℝ) ^ 8)⁻¹) := by ring
      rw [hEq]
      rw [div_eq_mul_inv] at h1'
      linarith only [h1']
    linarith only [hdiv, hhalf]
  set δ : ℝ := 1 / (L : ℝ) ^ 32
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100000 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hL2 : (100000 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_gt1000]
    have h232 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 32 := pow_le_pow_right₀ (by linarith only [hL_gt1000]) (by norm_num)
    linarith only [hL2, h232]
  set T_max : ℕ := Nat.ceil (9 * Real.log (L : ℝ) / δ)
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hlogL_ge6 : (6 : ℝ) ≤ Real.log (L : ℝ) := by
    have h1' : Real.exp 6 ≤ (1000 : ℝ) := by
      have h2' : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h3' : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3']
      calc (Real.exp 1) ^ 6 ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h2' 6
        _ = 729 := by norm_num
        _ ≤ 1000 := by norm_num
    have h4' := Real.log_le_log (Real.exp_pos 6) (le_trans h1' hL_gt1000.le)
    rwa [Real.log_exp] at h4'
  have hT_ge : 9 * Real.log (L : ℝ) / δ ≤ (T_max : ℝ) := Nat.le_ceil _
  have hT_le : (T_max : ℝ) ≤ 9 * Real.log (L : ℝ) / δ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hδT_ge : 9 * Real.log (L : ℝ) ≤ δ * (T_max : ℝ) := by
    have := mul_le_mul_of_nonneg_left hT_ge hδ0.le
    rwa [mul_div_cancel₀ _ hδ0.ne'] at this
  have hδT_le : δ * (T_max : ℝ) ≤ 9 * Real.log (L : ℝ) + δ := by
    have := mul_le_mul_of_nonneg_left hT_le hδ0.le
    rw [mul_add, mul_div_cancel₀ _ hδ0.ne', mul_one] at this
    exact this
  set η0 : ℝ := 2 / (L : ℝ) ^ 40
  set η_max : ℝ := 702 / (L : ℝ) ^ 4
  have hη0_nn : 0 ≤ η0 := by positivity
  have hη_max_le : η_max ≤ 1 / 100 := by
    dsimp only [η_max]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hL_gt1000.le 4
    linarith
  have hη_growth : ∀ j ≤ T_max, (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ j ≤ η_max := by
    intro j hj
    have hpow1 : (1 + (304 / 100 : ℝ) * δ) ^ j ≤ Real.exp ((304 / 100 : ℝ) * δ * (j : ℝ)) := by
      have h1' : 1 + (304 / 100 : ℝ) * δ ≤ Real.exp ((304 / 100 : ℝ) * δ) := by
        linarith [Real.add_one_le_exp ((304 / 100 : ℝ) * δ)]
      calc (1 + (304 / 100 : ℝ) * δ) ^ j
          ≤ (Real.exp ((304 / 100 : ℝ) * δ)) ^ j := pow_le_pow_left₀ (by positivity) h1' j
        _ = Real.exp ((j : ℝ) * ((304 / 100 : ℝ) * δ)) := (Real.exp_nat_mul _ j).symm
        _ = Real.exp ((304 / 100 : ℝ) * δ * (j : ℝ)) := by ring_nf
    have hj_r : (j : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast hj
    have hexp_le : Real.exp ((304 / 100 : ℝ) * δ * (j : ℝ)) ≤ (L : ℝ) ^ 28 := by
      have harg : (304 / 100 : ℝ) * δ * (j : ℝ) ≤ 28 * Real.log (L : ℝ) := by
        nlinarith only [hδT_le, hδ1, hlogL_ge6, hj_r, hδ0]
      calc Real.exp ((304 / 100 : ℝ) * δ * (j : ℝ))
          ≤ Real.exp (28 * Real.log (L : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (L : ℝ))) ^ 28 := by rw [← Real.exp_nat_mul]; norm_num
        _ = (L : ℝ) ^ 28 := by rw [Real.exp_log hL_pos]
    have hsum_le : η0 + 700 * δ ≤ 702 / (L : ℝ) ^ 32 := by
      dsimp only [η0, δ]
      have hL32_40 : (L : ℝ) ^ 32 ≤ (L : ℝ) ^ 40 :=
        pow_le_pow_right₀ (by linarith only [hL_gt1000]) (by norm_num)
      have h1' : 2 / (L : ℝ) ^ 40 ≤ 2 / (L : ℝ) ^ 32 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hL32_40
      have h2' : 2 / (L : ℝ) ^ 32 + 700 * (1 / (L : ℝ) ^ 32) = 702 / (L : ℝ) ^ 32 := by ring
      linarith only [h1', h2']
    calc (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ j
        ≤ (702 / (L : ℝ) ^ 32) * (L : ℝ) ^ 28 :=
          mul_le_mul hsum_le (le_trans hpow1 hexp_le) (by positivity) (by positivity)
      _ = 702 / (L : ℝ) ^ 4 := by field_simp [hL_pos.ne']
  have hconc_all : ∀ j ≤ T_max,
      (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * ((D_nat : ℝ) * (1 - 3 * δ) ^ j) ^ 2 := by
    intro j hj
    have hj_r : (j : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast hj
    have h1m3 : 0 < 1 - 3 * δ := by linarith only [hδ1]
    have hneg3 : -Real.log (1 - 3 * δ) ≤ 3 * δ + 18 * δ ^ 2 := by
      have h := neg_log_one_sub_le (by linarith only [hδ0] : 0 ≤ 3 * δ) (by linarith only [hδ1] : 3 * δ ≤ 1 / 2)
      have hsq : 2 * (3 * δ) ^ 2 = 18 * δ ^ 2 := by ring
      linarith only [h, hsq]
    have hpow_ge : 1 / (L : ℝ) ^ 28 ≤ (1 - 3 * δ) ^ j := by
      have hlog_pow : Real.log ((1 - 3 * δ) ^ j) ≥ -28 * Real.log (L : ℝ) := by
        rw [Real.log_pow]
        have h1' : (j : ℝ) * Real.log (1 - 3 * δ) ≥ -(j : ℝ) * (3 * δ + 18 * δ ^ 2) := by
          nlinarith only [hneg3, show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
        have hδj : δ * (j : ℝ) ≤ 9 * Real.log (L : ℝ) + δ := by nlinarith only [hδT_le, hj_r, hδ0]
        have h2' : (j : ℝ) * (3 * δ + 18 * δ ^ 2) ≤ 28 * Real.log (L : ℝ) := by
          nlinarith only [hδj, hδ0, hδ1, hlogL_ge6]
        linarith only [h1', h2']
      have hexp := Real.exp_le_exp.mpr hlog_pow
      rw [Real.exp_log (pow_pos h1m3 j)] at hexp
      have hEq : Real.exp (-28 * Real.log (L : ℝ)) = 1 / (L : ℝ) ^ 28 := by
        rw [neg_mul, Real.exp_neg, show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hL_pos, one_div]
      linarith only [hexp, hEq]
    have hDj_ge : (n : ℝ) / (2 * (L : ℝ) ^ 28) ≤ (D_nat : ℝ) * (1 - 3 * δ) ^ j := by
      calc (n : ℝ) / (2 * (L : ℝ) ^ 28)
          = ((n : ℝ) / 2) * (1 / (L : ℝ) ^ 28) := by ring
        _ ≤ (D_nat : ℝ) * (1 - 3 * δ) ^ j :=
          mul_le_mul hD0_ge_half hpow_ge (by positivity) hD0_pos.le
    have hsq : ((n : ℝ) / (2 * (L : ℝ) ^ 28)) ^ 2 ≤ ((D_nat : ℝ) * (1 - 3 * δ) ^ j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hDj_ge 2
    have hδ6 : δ ^ 6 = 1 / (L : ℝ) ^ 192 := by dsimp only [δ]; ring
    have hL248 : (L : ℝ) ^ 248 ≤ (L : ℝ) ^ 300 := hL_pow_le 248 (by norm_num)
    have h1' : (10 : ℝ) ^ 12 * (n : ℝ) ≤ (1 / (L : ℝ) ^ 192) * ((n : ℝ) / (2 * (L : ℝ) ^ 28)) ^ 2 := by
      have hEq : (1 / (L : ℝ) ^ 192) * ((n : ℝ) / (2 * (L : ℝ) ^ 28)) ^ 2 =
          (n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 248) := by ring
      rw [hEq, le_div_iff₀ (by positivity)]
      have hbound : (10 : ℝ) ^ 12 * (4 * (L : ℝ) ^ 248) ≤ (n : ℝ) := by
        nlinarith only [hpolyn, hL248, show (0 : ℝ) ≤ (L : ℝ) ^ 300 by positivity]
      nlinarith only [hbound, hn_pos]
    calc (10 : ℝ) ^ 12 * (n : ℝ)
        ≤ δ ^ 6 * ((n : ℝ) / (2 * (L : ℝ) ^ 28)) ^ 2 := by rw [hδ6]; exact h1'
      _ ≤ δ ^ 6 * ((D_nat : ℝ) * (1 - 3 * δ) ^ j) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
  set m0 := n - s
  have hm_end : (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ T_max ≤ (k : ℝ) := by
    have h1' : 1 - (95 / 100 : ℝ) * δ ≤ Real.exp (-((95 / 100 : ℝ) * δ)) := by
      linarith only [Real.add_one_le_exp (-((95 / 100 : ℝ) * δ))]
    have hpow : (1 - (95 / 100 : ℝ) * δ) ^ T_max ≤ Real.exp (-((95 / 100 : ℝ) * (δ * (T_max : ℝ)))) := by
      calc (1 - (95 / 100 : ℝ) * δ) ^ T_max
          ≤ (Real.exp (-((95 / 100 : ℝ) * δ))) ^ T_max :=
            pow_le_pow_left₀ (by linarith only [hδ1]) h1' T_max
        _ = Real.exp ((T_max : ℝ) * (-((95 / 100 : ℝ) * δ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((95 / 100 : ℝ) * (δ * (T_max : ℝ)))) := by ring_nf
    have hlog2_le : Real.log 2 ≤ (55 / 100 : ℝ) * Real.log (L : ℝ) := by
      have : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h := Real.log_le_log (by norm_num) h2e
        rwa [Real.log_exp] at h
      linarith only [this, hlogL_ge6]
    have harg : -((95 / 100 : ℝ) * (δ * (T_max : ℝ))) ≤ -(8 * Real.log (L : ℝ) + Real.log 2) := by
      linarith only [hδT_ge, hlog2_le]
    have hexp : Real.exp (-((95 / 100 : ℝ) * (δ * (T_max : ℝ)))) ≤ 1 / (2 * (L : ℝ) ^ 8) := by
      have h8 : Real.exp (8 * Real.log (L : ℝ)) = (L : ℝ) ^ 8 := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]
      calc Real.exp (-((95 / 100 : ℝ) * (δ * (T_max : ℝ))))
          ≤ Real.exp (-(8 * Real.log (L : ℝ) + Real.log 2)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (8 * Real.log (L : ℝ)) * Real.exp (Real.log 2))⁻¹ := by
          rw [Real.exp_neg, Real.exp_add]
        _ = 1 / (2 * (L : ℝ) ^ 8) := by
          rw [h8, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, mul_comm]
    have hm0_le : (m0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
    calc (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ T_max
        ≤ (n : ℝ) * (1 / (2 * (L : ℝ) ^ 8)) :=
          mul_le_mul hm0_le (le_trans hpow hexp) (pow_nonneg (by linarith only [hδ1]) T_max) hn_pos.le
      _ = (n : ℝ) / (2 * (L : ℝ) ^ 8) := by ring
      _ ≤ (k : ℝ) := hk_ge_half
  have hr_pos : 1 ≤ δ * (95 / 100 : ℝ) * (k : ℝ) := by
    have hL40 : (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 300 := hL_pow_le 40 (by norm_num)
    have h1' : 1 ≤ δ * (95 / 100 : ℝ) * ((n : ℝ) / (2 * (L : ℝ) ^ 8)) := by
      dsimp only [δ]
      have hEq : 1 / (L : ℝ) ^ 32 * (95 / 100 : ℝ) * ((n : ℝ) / (2 * (L : ℝ) ^ 8)) =
          (95 / 200 : ℝ) * (n : ℝ) / (L : ℝ) ^ 40 := by ring
      rw [hEq, one_le_div (pow_pos hL_pos 40)]
      nlinarith only [hpolyn, hL40, pow_nonneg hL_pos.le 300]
    calc (1 : ℝ) ≤ δ * (95 / 100 : ℝ) * ((n : ℝ) / (2 * (L : ℝ) ^ 8)) := h1'
      _ ≤ δ * (95 / 100 : ℝ) * (k : ℝ) := by gcongr
  set err_rate : ℝ := 2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * η_max
  have hAR0 : AR.card + m0 = n := by omega
  have hAC0 : AC.card + m0 = n := by omega
  have hAM0 : AM.card + m0 = n := by omega
  have hAP0 : AP.card + m0 = n := by omega
  have hη0_init : (Δ_nat : ℝ) / ((D_nat : ℝ) * (1 - 3 * δ) ^ (T_max - T_max)) + 700 * δ ≤
      (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ (T_max - T_max) := by
    rw [Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one]
    have h1' : (Δ_nat : ℝ) / (D_nat : ℝ) ≤ η0 := by
      dsimp only [η0]
      rw [div_le_div_iff₀ hD0_pos (pow_pos hL_pos 40)]
      calc (Δ_nat : ℝ) * (L : ℝ) ^ 40 ≤ (n : ℝ) :=
            (le_div_iff₀ (pow_pos hL_pos 40)).mp hΔ_le_real
        _ ≤ 2 * (D_nat : ℝ) := by linarith only [hD0_ge_half]
    linarith only [h1']
  have hlo0 : DegLo AR AC AM AP ((D_nat : ℝ) * (1 - 3 * δ) ^ (T_max - T_max) - (Δ_nat : ℝ)) := by
    rw [Nat.sub_self, pow_zero, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      have h' : (D_nat : ℝ) ≤ (((univ.filter fun c : Fin n ↦ av AR AC AM AP (r, c)).card + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegR r hr).1 using 2)
      rw [Nat.cast_add] at h'
      linarith only [h']
    · intro c hc
      have h' : (D_nat : ℝ) ≤ (((univ.filter fun r : Fin n ↦ av AR AC AM AP (r, c)).card + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegC c hc).1 using 2)
      rw [Nat.cast_add] at h'
      linarith only [h']
    · intro m hm
      have h' : (D_nat : ℝ) ≤ (((univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dm p = m).card + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegM m hm).1 using 2)
      rw [Nat.cast_add] at h'
      linarith only [h']
    · intro u hu
      have h' : (D_nat : ℝ) ≤ (((univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dp p = u).card + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegP u hu).1 using 2)
      rw [Nat.cast_add] at h'
      linarith only [h']
  have hhi0 : DegHi AR AC AM AP ((D_nat : ℝ) * (1 - 3 * δ) ^ (T_max - T_max) + (Δ_nat : ℝ)) := by
    rw [Nat.sub_self, pow_zero, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      have h' : (((univ.filter fun c : Fin n ↦ av AR AC AM AP (r, c)).card : ℕ) : ℝ) ≤ ((D_nat + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegR r hr).2 using 1)
      rwa [Nat.cast_add] at h'
    · intro c hc
      have h' : (((univ.filter fun r : Fin n ↦ av AR AC AM AP (r, c)).card : ℕ) : ℝ) ≤ ((D_nat + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegC c hc).2 using 1)
      rwa [Nat.cast_add] at h'
    · intro m hm
      have h' : (((univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dm p = m).card : ℕ) : ℝ) ≤ ((D_nat + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegM m hm).2 using 1)
      rwa [Nat.cast_add] at h'
    · intro u hu
      have h' : (((univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dp p = u).card : ℕ) : ℝ) ≤ ((D_nat + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegP u hu).2 using 1)
      rwa [Nat.cast_add] at h'
  have hres := nibble_induction h1 h2 h3 hodd (by omega : 2 ≤ n) hδ0 hδ1 hη0_nn hη_max_le
    hη_growth hD0_pos hD0_le hconc_all hm_end hr_pos (le_refl err_rate)
    T_max (le_refl T_max) AR AC AM AP m0 (Δ_nat : ℝ) hAR0 hAC0 hAM0 hAP0 (Nat.cast_nonneg _)
    hη0_init (by rw [Nat.sub_self, pow_zero, mul_one]) hlo0 hhi0
  rw [Nat.sub_self, pow_zero, mul_one] at hres
  rcases hres with ⟨hcnt_pos, hcnt_log⟩
  have hcard_eq : Nat.card { M : Finset (Fin n × Fin n) //
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
        ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ≠ ((q.2.val : ZMod n) - (q.1.val : ZMod n)) ∧
        ((p.2.val : ZMod n) + (p.1.val : ZMod n)) ≠ ((q.2.val : ZMod n) + (q.1.val : ZMod n))) ∧
      (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧
        ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ∉ AM ∧
        ((p.2.val : ZMod n) + (p.1.val : ZMod n)) ∉ AP) ∧
      n ≤ M.card + s + k } = (goodMatchings k m0 AR AC AM AP).card := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold goodMatchings
    dsimp only [av, dm, dp]
    congr 1
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hm1, hm2, hm3⟩; exact ⟨hm1, hm2, by omega⟩
    · rintro ⟨hm1, hm2, hm3⟩; exact ⟨hm1, hm2, by omega⟩
  rw [hcard_eq]
  refine ⟨hcnt_pos, ?_⟩
  exact final_log_bound hε hn16 rfl hL_gt1000 hL_gt_eps hpolyn hs_le_real hk_le_real
    (by omega) rfl hD0_ge hT_le hcnt_log

end OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H2_R1
