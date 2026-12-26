import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1

-- Active-history propagation for Berry's two-armed bandit problem.
-- Author: GPT 6.3 Astra
-- Credit: @TommyMaHaoKun
-- SPDX-License-Identifier: Apache-2.0
-- Based in part on @EugeneDraitsev's active-history idea from the problem desk.

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R1
open Filter Topology Set

namespace BerryHistory

noncomputable section

abbrev Arm := ℝ × ℝ

def valid (A : Arm) : Prop := 0 < A.1 ∧ 0 < A.2
def mass (A : Arm) : ℝ := A.1 + A.2
def prior (p s : ℝ) : Arm := (p * s, (1 - p) * s)
def mean (A : Arm) : ℝ := A.1 / mass A
def win (A : Arm) : Arm := (A.1 + 1, A.2)
def fail (A : Arm) : Arm := (A.1, A.2 + 1)
def shift (p : ℝ) (A : Arm) (z : ℝ) : Arm :=
  (A.1 + p * |z|, A.2 + (1 - p) * |z|)
def gap (n : ℕ) (A B : Arm) : ℝ :=
  pullFirst n A.1 A.2 B.1 B.2 - pullSecond n A.1 A.2 B.1 B.2
def mix (p a b : ℝ) : ℝ := p * a + (1 - p) * b
def bonus (n : ℕ) (A B : Arm) : ℝ :=
  mix (mean A) (max (gap n (win A) B) 0) (max (gap n (fail A) B) 0)

lemma valid.mass_pos {A : Arm} (h : valid A) : 0 < mass A := add_pos h.1 h.2

lemma valid.mean_pos {A : Arm} (h : valid A) : 0 < mean A :=
  div_pos h.1 h.mass_pos

lemma valid.mean_lt {A : Arm} (h : valid A) : mean A < 1 :=
  (div_lt_one h.mass_pos).mpr (lt_add_of_pos_right _ h.2)

lemma valid.win_ok {A : Arm} (h : valid A) : valid (win A) :=
  ⟨add_pos h.1 one_pos, h.2⟩

lemma valid.fail_ok {A : Arm} (h : valid A) : valid (fail A) :=
  ⟨h.1, add_pos h.2 one_pos⟩

lemma prior_ok {p s : ℝ} (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) : valid (prior p s) :=
  ⟨mul_pos hp hs, mul_pos (sub_pos.mpr hp') hs⟩

lemma shift_ok {p : ℝ} {A : Arm} (hp : 0 < p) (hp' : p < 1) (ha : valid A) (z : ℝ) :
    valid (shift p A z) := by
  exact ⟨add_pos_of_pos_of_nonneg ha.1 (mul_nonneg hp.le (abs_nonneg z)),
    add_pos_of_pos_of_nonneg ha.2 (mul_nonneg (sub_nonneg.mpr hp'.le) (abs_nonneg z))⟩

@[simp] lemma shift_zero (p : ℝ) (A : Arm) : shift p A 0 = A := by
  simp [shift]

@[simp] lemma prior_mass (p s : ℝ) : mass (prior p s) = s := by
  unfold mass prior
  dsimp
  ring

lemma prior_mean (p : ℝ) {s : ℝ} (hs : 0 < s) : mean (prior p s) = p := by
  rw [mean, prior_mass]
  exact mul_div_cancel_right₀ p hs.ne'

lemma prior_self {A : Arm} (ha : valid A) : prior (mean A) (mass A) = A := by
  have hh : mean A * mass A = A.1 := div_mul_cancel₀ _ ha.mass_pos.ne'
  apply Prod.ext
  · exact hh
  · change (1 - mean A) * mass A = A.2
    rw [sub_mul, one_mul, hh]
    unfold mass
    ring

lemma win_mass (A : Arm) : mass (win A) = mass A + 1 := by
  change A.1 + 1 + A.2 = A.1 + A.2 + 1
  ring

lemma fail_mass (A : Arm) : mass (fail A) = mass A + 1 := by
  change A.1 + (A.2 + 1) = A.1 + A.2 + 1
  ring

lemma shift_win (p : ℝ) (A : Arm) (z : ℝ) : win (shift p A z) = shift p (win A) z := by
  apply Prod.ext <;> simp [win, shift]
  ring

lemma shift_fail (p : ℝ) (A : Arm) (z : ℝ) : fail (shift p A z) = shift p (fail A) z := by
  apply Prod.ext <;> simp [fail, shift]
  ring

lemma shift_prior (p s z : ℝ) : shift p (prior p s) z = prior p (s + |z|) := by
  simp [shift, prior, mul_add]

lemma shift_mean_le {p : ℝ} {A : Arm} (hp : 0 < p) (hp' : p < 1)
    (ha : valid A) (hm : p ≤ mean A) (z : ℝ) : mean (shift p A z) ≤ mean A := by
  have h := (le_div_iff₀ ha.mass_pos).mp hm
  apply (div_le_div_iff₀ (shift_ok hp hp' ha z).mass_pos ha.mass_pos).mpr
  have hm' : mass (shift p A z) = mass A + |z| := by
    simp [mass, shift]
    ring
  rw [hm']
  change (A.1 + p * |z|) * mass A ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right h (abs_nonneg z)]

lemma gap_neg (n : ℕ) (A B : Arm) : gap n B A = -gap n A B := by
  unfold gap pullFirst pullSecond
  rw [swap_value n (B.1 + 1) B.2 A.1 A.2, swap_value n B.1 (B.2 + 1) A.1 A.2,
      swap_value n B.1 B.2 (A.1 + 1) A.2, swap_value n B.1 B.2 A.1 (A.2 + 1)]
  ring

@[simp] lemma gap_zero (A B : Arm) : gap 0 A B = mean A - mean B := by
  simp [gap, pullFirst, pullSecond, value, mean, mass]

@[simp] lemma gap_self (n : ℕ) (A : Arm) : gap n A A = 0 := by
  exact sub_eq_zero.mpr (equal_actions n A.1 A.2)

lemma step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap (n + 1) A B = bonus n A B - bonus n B A := by
  have rem (C : Arm) (hc : valid C) : 1 - mean C = C.2 / mass C := by
    unfold mean
    have h := hc.mass_pos
    field_simp
    unfold mass
    ring
  unfold bonus mix
  rw [gap_neg n A (win B), gap_neg n A (fail B), rem A ha, rem B hb]
  exact exchange n A.1 A.2 B.1 B.2 ha.mass_pos hb.mass_pos

lemma mix_mono {p r a b c d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hpr : p ≤ r) (hac : a ≤ c) (hbd : b ≤ d) (hdc : d ≤ c) :
    mix p a b ≤ mix r c d := by
  unfold mix
  nlinarith only [mul_le_mul_of_nonneg_left hac hp.le,
    mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hp'.le),
    mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hdc)]

lemma mix_strict {p r a b c d : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hpr : p ≤ r) (hac : a < c) (hbd : b ≤ d) (hdc : d ≤ c) :
    mix p a b < mix r c d := by
  unfold mix
  nlinarith only [mul_lt_mul_of_pos_left hac hp,
    mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hp'.le),
    mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr hdc)]

def improves (A C : Arm) : Prop :=
  A.1 ≤ C.1 ∧ C.2 ≤ A.2 ∧ (A.1 < C.1 ∨ C.2 < A.2)

lemma improves.up {A C : Arm} (h : improves A C) : improves (win A) (win C) := by
  unfold improves win
  dsimp
  exact ⟨add_le_add_left h.1 _, h.2.1,
    h.2.2.imp (fun g => add_lt_add_left g _) id⟩

lemma improves.down {A C : Arm} (h : improves A C) : improves (fail A) (fail C) := by
  unfold improves fail
  dsimp
  exact ⟨h.1, add_le_add_left h.2.1 _,
    h.2.2.imp id (fun g => add_lt_add_left g _)⟩

lemma improves.mean_lt {A C : Arm} (h : improves A C) (ha : valid A) (hc : valid C) :
    mean A < mean C := by
  apply (div_lt_div_iff₀ ha.mass_pos hc.mass_pos).mpr
  unfold mass
  have hh : A.1 * C.2 < C.1 * A.2 := by
    rcases h.2.2 with h₁ | h₂
    · exact (mul_lt_mul_of_pos_right h₁ hc.2).trans_le
        (mul_le_mul_of_nonneg_left h.2.1 hc.1.le)
    · exact (mul_lt_mul_of_pos_left h₂ ha.1).trans_le
        (mul_le_mul_of_nonneg_right h.1 ha.2.le)
  linarith

lemma won (A : Arm) : improves A (win A) :=
  ⟨(lt_add_one _).le, le_rfl, Or.inl (lt_add_one _)⟩

lemma win_fail (A : Arm) : improves (fail A) (win A) :=
  ⟨(lt_add_one _).le, (lt_add_one _).le, Or.inl (lt_add_one _)⟩

/-- At least one success branch is strictly active. This turns coordinatewise
parameter monotonicity into strict monotonicity without differentiating the maximum. -/
lemma gap_strict (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : gap n A B < gap n C B := by
  induction n generalizing A B C with
  | zero =>
    simp only [gap_zero]
    exact sub_lt_sub_right (h.mean_lt ha hc) _
  | succ n ih =>
    rw [step n ha hb, step n hc hb]
    have hwin := ih ha.win_ok hb hc.win_ok h.up
    have hfail := ih ha.fail_ok hb hc.fail_ok h.down
    have hcgood := ih hc.fail_ok hb hc.win_ok (win_fail C)
    have hbwin := ih ha hb.win_ok hc h
    rw [gap_neg n (win B) A, gap_neg n (win B) C] at hbwin
    have hbfail := ih ha hb.fail_ok hc h
    rw [gap_neg n (fail B) A, gap_neg n (fail B) C] at hbfail
    have hgood := ih hb.fail_ok ha hb.win_ok (win_fail B)
    have left : bonus n A B ≤ bonus n C B :=
      mix_mono ha.mean_pos ha.mean_lt (h.mean_lt ha hc).le
        (max_le_max_right _ hwin.le) (max_le_max_right _ hfail.le)
        (max_le_max_right _ hcgood.le)
    have right : bonus n B C ≤ bonus n B A :=
      mix_mono hb.mean_pos hb.mean_lt le_rfl
        (max_le_max_right _ (neg_lt_neg_iff.mp hbwin).le)
        (max_le_max_right _ (neg_lt_neg_iff.mp hbfail).le)
        (max_le_max_right _ hgood.le)
    by_cases ht : 0 < gap n (win C) B
    · have sl : max (gap n (win A) B) 0 < max (gap n (win C) B) 0 := by
        rw [max_eq_left ht.le]
        exact max_lt hwin ht
      have hl : bonus n A B < bonus n C B :=
        mix_strict ha.mean_pos ha.mean_lt (h.mean_lt ha hc).le sl
          (max_le_max_right _ hfail.le) (max_le_max_right _ hcgood.le)
      linarith only [hl, right]
    · have h₁ := ih ha hb ha.win_ok (won A)
      have h₂ := ih hb ha hb.win_ok (won B)
      rw [gap_neg n A B] at h₂
      have hpos : 0 < gap n (win B) A := by linarith only [hwin, ht, h₁, h₂]
      have sr : max (gap n (win B) C) 0 < max (gap n (win B) A) 0 := by
        rw [max_eq_left hpos.le]
        exact max_lt (neg_lt_neg_iff.mp hbwin) hpos
      have hr : bonus n B C < bonus n B A :=
        mix_strict hb.mean_pos hb.mean_lt le_rfl sr
          (max_le_max_right _ (neg_lt_neg_iff.mp hbfail).le)
          (max_le_max_right _ hgood.le)
      linarith only [left, hr]

lemma strict_at_mass (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (hm : mass A = mass C) (ht : mean A < mean C) : gap n A B < gap n C B := by
  apply gap_strict n ha hb hc
  unfold mean at ht
  rw [hm] at ht
  have h := (div_lt_div_iff_of_pos_right hc.mass_pos).mp ht
  unfold mass at hm
  exact ⟨h.le, by linarith, Or.inl h⟩

lemma weak_at_mass (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (hm : mass A = mass C) (ht : mean A ≤ mean C) : gap n A B ≤ gap n C B := by
  rcases ht.eq_or_lt with h | h
  · have heq : A = C := by
      calc
        A = prior (mean A) (mass A) := (prior_self ha).symm
        _ = prior (mean C) (mass C) := by rw [h, hm]
        _ = C := prior_self hc
    rw [heq]
  · exact (strict_at_mass n ha hb hc hm h).le

lemma own_bonus_order (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    max (gap n (fail A) B) 0 ≤ max (gap n (win A) B) 0 :=
  max_le_max_right _ (gap_strict n ha.fail_ok hb ha.win_ok (win_fail A)).le

def Neutral (n : ℕ) : Prop :=
  ∀ (p s : ℝ) (B : Arm), 0 < p → p < 1 → 0 < s → valid B →
    p ≤ mean B → s + 1 ≤ mass B → gap (n + 1) (prior p s) B ≤ 0 →
    gap n (prior p (s + 1)) B ≤ 0

def Shortfall (n : ℕ) : Prop :=
  ∀ (p s u : ℝ) (B : Arm), 0 < p → p < 1 → 0 < s → valid B →
    s ≤ u → u ≤ mass B →
    max (-gap n (prior p s) B) 0 ≤ max (-gap n (prior p u) B) 0

def Preferred (n : ℕ) : Prop :=
  ∀ (A B : Arm), valid A → valid B → mass A ≤ mass B → mean B ≤ mean A → 0 ≤ gap n A B

lemma prefer_of_shortfall {n : ℕ} (h : Shortfall n) : Preferred n := by
  intro A B ha hb hs hm
  have h₁ := h (mean B) (mass A) (mass B) B hb.mean_pos hb.mean_lt ha.mass_pos hb hs le_rfl
  rw [prior_self hb, gap_self, neg_zero, max_self] at h₁
  have h₂ := weak_at_mass n (prior_ok hb.mean_pos hb.mean_lt ha.mass_pos) hb ha
    (prior_mass _ _) (by rw [prior_mean _ ha.mass_pos]; exact hm)
  exact le_trans (neg_nonpos.mp ((le_max_left _ _).trans h₁)) h₂

/-- For either arm, at the current mass and the reference mean, that arm loses
if it is the less informed arm. This local invariant replaces the whole past
history of which arm was last sampled. -/
def Guard (n : ℕ) (m : ℝ) (A B : Arm) : Prop :=
  m ≤ mean A ∧ m ≤ mean B ∧
  (mass A < mass B → gap n (prior m (mass A)) B ≤ 0) ∧
  (mass B < mass A → gap n (prior m (mass B)) A ≤ 0)

lemma Guard.swap {n : ℕ} {m : ℝ} {A B : Arm} (h : Guard n m A B) : Guard n m B A :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma Guard.move {n : ℕ} {m : ℝ} {A B C : Arm} (h : Guard (n + 1) m A B)
    (hm : 0 < m) (hm' : m < 1) (ha : valid A) (hb : valid B) (hc : valid C)
    (neu : Neutral n) (pref : Preferred n)
    (hstep : mass C = mass A + 1) (active : 0 ≤ gap n C B) : Guard n m C B := by
  have hmc : gap n (prior m (mass C)) B ≤ 0 := by
    rcases le_total (mass C) (mass B) with hl | hr
    · rw [hstep]
      exact neu m (mass A) B hm hm' ha.mass_pos hb h.2.1 (by linarith)
        (h.2.2.1 (by linarith))
    · have hp := pref B (prior m (mass C)) hb (prior_ok hm hm' hc.mass_pos)
        (by rw [prior_mass]; exact hr)
        (by rw [prior_mean _ hc.mass_pos]; exact h.2.1)
      rw [gap_neg] at hp
      exact neg_nonneg.mp hp
  have mc : m ≤ mean C := by
    by_contra! hlt
    have hg := strict_at_mass n hc hb (prior_ok hm hm' hc.mass_pos)
      (prior_mass m (mass C)).symm (by rw [prior_mean _ hc.mass_pos]; exact hlt)
    exact (not_lt_of_ge (hmc.trans active)) hg
  refine ⟨mc, h.2.1, fun _ => hmc, fun _ => ?_⟩
  have hb' := weak_at_mass n (prior_ok hm hm' hb.mass_pos) hc hb
    (prior_mass _ _) (by rw [prior_mean _ hb.mass_pos]; exact h.2.1)
  rw [gap_neg n C B] at hb'
  exact hb'.trans (neg_nonpos.mpr active)

lemma shift_mean_cont {m : ℝ} {A : Arm} (hm : 0 < m) (hm' : m < 1) (ha : valid A) :
    Continuous (fun z => mean (shift m A z)) := by
  exact (continuous_const.add (continuous_const.mul continuous_id.abs)).div₀
    ((continuous_const.add (continuous_const.mul continuous_id.abs)).add
      (continuous_const.add (continuous_const.mul continuous_id.abs)))
    (fun z => (shift_ok hm hm' ha z).mass_pos.ne')

lemma shift_cont (n : ℕ) {m : ℝ} {A B : Arm}
    (hm : 0 < m) (hm' : m < 1) (ha : valid A) (hb : valid B) :
    Continuous (fun z => gap n (shift m A z) B) := by
  induction n generalizing A B with
  | zero =>
    simp only [gap_zero]
    exact (shift_mean_cont hm hm' ha).sub continuous_const
  | succ n ih =>
    have hx : (fun z => gap (n + 1) (shift m A z) B) =
        (fun z => mix (mean (shift m A z))
          (max (gap n (shift m (win A) z) B) 0)
          (max (gap n (shift m (fail A) z) B) 0) -
         mix (mean B) (max (-gap n (shift m A z) (win B)) 0)
          (max (-gap n (shift m A z) (fail B)) 0)) := by
      funext z
      rw [step n (shift_ok hm hm' ha z) hb]
      unfold bonus
      rw [shift_win, shift_fail, gap_neg n (shift m A z) (win B),
        gap_neg n (shift m A z) (fail B)]
    rw [hx]
    unfold mix
    have h := shift_mean_cont hm hm' ha
    exact ((h.mul ((ih ha.win_ok hb).max continuous_const)).add
      ((continuous_const.sub h).mul ((ih ha.fail_ok hb).max continuous_const))).sub
      ((continuous_const.mul ((ih ha hb.win_ok).neg.max continuous_const)).add
        (continuous_const.mul ((ih ha hb.fail_ok).neg.max continuous_const)))

/-- Near a guarded state every activated term in the exchange recursion moves
in the required direction. A strictly negative child stays negative locally. -/
lemma guarded_shift (n : ℕ) (dn : ∀ k < n, Neutral k) (pn : ∀ k < n, Preferred k)
    {m : ℝ} {A B : Arm} (hm : 0 < m) (hm' : m < 1) (ha : valid A) (hb : valid B)
    (hg : Guard n m A B) :
    ∀ᶠ z in 𝓝 (0 : ℝ), gap n (shift m A z) B ≤ gap n A B := by
  induction n generalizing A B with
  | zero =>
    apply Eventually.of_forall
    intro z
    rw [gap_zero, gap_zero]
    exact sub_le_sub (shift_mean_le hm hm' ha hg.1 z) le_rfl
  | succ n ih =>
    have hdn := dn n (Nat.lt_succ_self _)
    have hpn := pn n (Nat.lt_succ_self _)
    have prev {A B : Arm} (h₁ : valid A) (h₂ : valid B) (hg' : Guard n m A B) :=
      ih (fun k hk => dn k (Nat.lt_succ_of_lt hk))
      (fun k hk => pn k (Nat.lt_succ_of_lt hk)) h₁ h₂ hg'
    have own (C : Arm) (hc : valid C) (hs : mass C = mass A + 1) :
        ∀ᶠ z in 𝓝 (0 : ℝ), max (gap n (shift m C z) B) 0 ≤ max (gap n C B) 0 := by
      rcases le_or_gt 0 (gap n C B) with active | inactive
      · have hguard := hg.move hm hm' ha hb hc hdn hpn hs active
        filter_upwards [prev hc hb hguard] with z hz
        exact max_le_max_right _ hz
      · have he : ∀ᶠ z in 𝓝 (0 : ℝ), gap n (shift m C z) B < 0 :=
          (shift_cont n hm hm' hc hb).continuousAt.eventually_lt continuousAt_const
            (by simpa using inactive : gap n (shift m C 0) B < 0)
        filter_upwards [he] with z hz
        rw [max_eq_right hz.le]
        exact le_max_right _ _
    have opp (C : Arm) (hc : valid C) (hs : mass C = mass B + 1) :
        ∀ᶠ z in 𝓝 (0 : ℝ), max (gap n C A) 0 ≤ max (gap n C (shift m A z)) 0 := by
      rcases le_or_gt 0 (gap n C A) with active | inactive
      · have hguard := (hg.swap.move hm hm' hb ha hc hdn hpn hs active).swap
        filter_upwards [prev ha hc hguard] with z hz
        rw [gap_neg n A C, gap_neg n (shift m A z) C]
        exact max_le_max_right _ (neg_le_neg hz)
      · apply Eventually.of_forall
        intro z
        rw [max_eq_right inactive.le]
        exact le_max_right _ _
    filter_upwards [own _ ha.win_ok (win_mass A), own _ ha.fail_ok (fail_mass A),
      opp _ hb.win_ok (win_mass B), opp _ hb.fail_ok (fail_mass B)] with z hup hdown kup kdown
    have hz := shift_ok hm hm' ha z
    rw [step n hz hb, step n ha hb]
    apply sub_le_sub
    · unfold bonus
      rw [shift_win, shift_fail]
      exact mix_mono hz.mean_pos hz.mean_lt (shift_mean_le hm hm' ha hg.1 z)
        hup hdown (own_bonus_order n ha hb)
    · exact mix_mono hb.mean_pos hb.mean_lt le_rfl kup kdown (own_bonus_order n hb hz)

/-- A continuous function that cannot rise locally to the right at a negative
value cannot rise anywhere to the right of a negative starting value. -/
lemma rightward (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (hr : 0 ≤ r)
    (hneg : f 0 < 0)
    (h : ∀ x ∈ Icc 0 r, f x < 0 → ∀ᶠ z in 𝓝 (0 : ℝ), f (x + |z|) ≤ f x) :
    f r ≤ f 0 := by
  let K := Icc 0 r ∩ {x | f x ≤ f 0}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  have hne : K.Nonempty := ⟨0, ⟨le_rfl, hr⟩, show f 0 ≤ f 0 from le_rfl⟩
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne continuousOn_id
  have hxr : x ≤ r := hx.1.2
  have hfx : f x ≤ f 0 := hx.2
  rcases hxr.eq_or_lt with he | hl
  · exact he ▸ hfx
  have he := h x hx.1 (hfx.trans_lt hneg)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp he
  let z := min (δ / 2) (r - x)
  have hz : 0 < z := lt_min (by linarith) (by linarith)
  have hzδ : z < δ := (min_le_left _ _).trans_lt (by linarith)
  have hzr : z ≤ r - x := min_le_right _ _
  have hd := hδ' (show dist z (0 : ℝ) < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz]
    exact hzδ)
  rw [abs_of_pos hz] at hd
  have hmem : x + z ∈ K :=
    ⟨⟨add_nonneg hx.1.1 hz.le, by linarith⟩, hd.trans hfx⟩
  have hback : x + z ≤ x := hmax hmem
  linarith

lemma shortfall_lower (n : ℕ) (dn : ∀ k < n, Neutral k) (pn : ∀ k < n, Preferred k)
    (p s u : ℝ) (B : Arm) (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hb : valid B)
    (hsu : s ≤ u) (hut : u ≤ mass B) (hq : p ≤ mean B) :
    max (-gap n (prior p s) B) 0 ≤ max (-gap n (prior p u) B) 0 := by
  rcases le_or_gt 0 (gap n (prior p s) B) with hv | hv
  · rw [max_eq_right (neg_nonpos.mpr hv)]
    exact le_max_right _ _
  let f := fun x : ℝ => gap n (prior p (s + |x|)) B
  have cont : Continuous f := by
    simpa only [shift_prior] using shift_cont n hp hp' (prior_ok hp hp' hs) hb
  have hz : f 0 = gap n (prior p s) B := by simp [f]
  have hu : f (u - s) = gap n (prior p u) B := by
    unfold f
    rw [abs_of_nonneg (sub_nonneg.mpr hsu), show s + (u - s) = u by ring]
  have hloc : ∀ x ∈ Icc 0 (u - s), f x < 0 →
      ∀ᶠ z in 𝓝 (0 : ℝ), f (x + |z|) ≤ f x := by
    intro x hx hfx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : s + |x| ≤ mass B := by
      rw [abs_of_nonneg hx0]
      linarith only [hx.2, hut]
    have hxs : 0 < s + |x| := add_pos_of_pos_of_nonneg hs (abs_nonneg _)
    have guard : Guard n p (prior p (s + |x|)) B := by
      refine ⟨(prior_mean p hxs).ge, hq, fun _ => ?_, fun ht => ?_⟩
      · rw [prior_mass]
        exact hfx.le
      · rw [prior_mass] at ht
        exact (not_lt_of_ge hx1 ht).elim
    filter_upwards [guarded_shift n dn pn hp hp' (prior_ok hp hp' hxs) hb guard] with z h
    unfold f
    rw [shift_prior, abs_of_nonneg hx0] at h
    rw [abs_of_nonneg (add_nonneg hx0 (abs_nonneg z)), abs_of_nonneg hx0, ← add_assoc]
    exact h
  have drop := rightward f cont (u - s) (sub_nonneg.mpr hsu) (hz.trans_lt hv) hloc
  rw [hu, hz] at drop
  exact max_le_max_right _ (neg_le_neg drop)

lemma propagate (n : ℕ) (dn : ∀ k < n, Neutral k) : Shortfall n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pn : ∀ k < n, Preferred k := fun k hk =>
      prefer_of_shortfall (ih k hk (fun j hj => dn j (hj.trans hk)))
    intro p s u B hp hp' hs hb hsu hut
    rcases le_total p (mean B) with hm | hm
    · exact shortfall_lower n dn pn p s u B hp hp' hs hb hsu hut hm
    have lower := shortfall_lower n dn pn (mean B) s (mass B) B hb.mean_pos hb.mean_lt
      hs hb (hsu.trans hut) le_rfl le_rfl
    rw [prior_self hb, gap_self, neg_zero, max_self] at lower
    have cmp := weak_at_mass n (prior_ok hb.mean_pos hb.mean_lt hs) hb
      (prior_ok hp hp' hs) (by rw [prior_mass, prior_mass])
      (by rw [prior_mean _ hs, prior_mean _ hs]; exact hm)
    exact (max_le_max_right _ (neg_le_neg cmp)).trans (lower.trans (le_max_right _ _))

end
end BerryHistory

open BerryHistory

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R1.H2 := by
  intro N neutral p s u c d hp hp' hs hc hd hsu hut
  have dn : ∀ n < N, Neutral n := by
    intro n hn r v B hr hr' hv hb hm ht h
    exact neutral n hn r v B.1 B.2 hr hr' hv hb.1 hb.2 hm ht h
  exact propagate N dn p s u (c, d) hp hp' hs ⟨hc, hd⟩ hsu hut
