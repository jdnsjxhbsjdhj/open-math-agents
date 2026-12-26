import OMAStatements.S_mo_492903
import Mathlib

namespace OMA_Helpers
open ONote OMA.S_mo_492903

def ev (n : ℕ) : ONote → ℕ
  | ONote.zero => 0
  | ONote.oadd a m b => (n + 1) ^ ev n a * (m : ℕ) + ev n b

def P (n : ℕ) (o : ONote) : Option ONote ⊕ (ℕ → ONote) → Prop
  | Sum.inl none => ev n o = 0
  | Sum.inl (some a) => ev n o = ev n a + 1
  | Sum.inr f => ev n o = ev n (f n)

theorem P_fs (n : ℕ) (o : ONote) : P n o (fundamentalSequence o) := by
  induction o with
  | zero => rfl
  | oadd a m b iha ihb =>
    have hm : (m : ℕ) = m.natPred + 1 := (PNat.natPred_add_one m).symm
    rw [fundamentalSequence]
    generalize fundamentalSequence b = sb at *
    generalize fundamentalSequence a = sa at *
    generalize m.natPred = k at *
    rcases sb with (_ | b') | f
    · rcases sa with (_ | a') | g <;> rcases k with _ | k <;>
        simp only [P] at iha ihb ⊢ <;> simp [ev, iha, ihb, hm, pow_succ] <;> ring
    · simp only [P] at ihb ⊢
      simp only [ev, ihb]; ring
    · simp only [P] at ihb ⊢
      simp only [ev, ihb]

def R (n : ℕ) : Option ONote ⊕ (ℕ → ONote) → ℕ
  | Sum.inl none => 0
  | Sum.inl (some a) => slowGrowing a n + 1
  | Sum.inr f => slowGrowing (f n) n

theorem sg_def (o : ONote) (n : ℕ) : slowGrowing o n = R n (fundamentalSequence o) := by
  rw [slowGrowing]
  generalize fundamentalSequence_has_prop o = h
  revert h
  generalize fundamentalSequence o = x
  intro h
  rcases x with (_ | a) | f <;> rfl

theorem sg_eq (n : ℕ) (o : ONote) : slowGrowing o n = ev n o := by
  induction o using (WellFoundedRelation.wf (α := ONote)).induction with
  | _ o ih =>
    have h1 := P_fs n o
    have h2 := fundamentalSequence_has_prop o
    rw [sg_def]
    generalize fundamentalSequence o = x at *
    rcases x with (_ | a) | f
    · exact h1.symm
    · have : a < o := by rw [lt_def, h2.1]; apply Order.lt_succ
      simp only [P] at h1
      simp only [R, h1, ih a this]
    · simp only [P] at h1
      simp only [R, h1, ih (f n) (h2.2.1 n).2.1]

abbrev T (k n : ℕ) : ℕ := (fun m => 2 ^ m)^[k] n

theorem T_succ (k n : ℕ) : T (k + 1) n = 2 ^ T k n := Function.iterate_succ_apply' _ _ _

theorem T_mono (n : ℕ) : Monotone (fun k => T k n) :=
  monotone_nat_of_le_succ fun k => by
    show T k n ≤ T (k + 1) n
    rw [T_succ]; exact Nat.lt_two_pow_self.le

theorem two_mul_le (t : ℕ) : 2 * t ≤ 2 ^ t := by
  rcases t with _ | t
  · simp
  · have : t < 2 ^ t := Nat.lt_two_pow_self
    rw [pow_succ]; omega

theorem bound (t : ℕ) : (t + 1) ^ t * t + t ≤ 2 ^ 2 ^ 2 ^ t := by
  have h1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h0 : t ≤ (t + 1) ^ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · simp [h]
    · exact (Nat.le_succ t).trans (Nat.le_self_pow (by omega) _)
  calc (t + 1) ^ t * t + t ≤ (t + 1) ^ (t + 1) := by rw [pow_succ, mul_add]; omega
    _ ≤ (2 ^ t) ^ (t + 1) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (t * (t + 1)) := by rw [pow_mul]
    _ ≤ 2 ^ 2 ^ 2 ^ t := by
      apply Nat.pow_le_pow_right (by norm_num)
      calc t * (t + 1) ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul (by omega) h1
        _ = 2 ^ (2 * t) := by rw [two_mul, pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (two_mul_le t)

theorem ev_elem (o : ONote) : ∃ k, ∀ᶠ n in Filter.atTop, ev n o ≤ T k n := by
  induction o with
  | zero => exact ⟨0, Filter.Eventually.of_forall fun n => Nat.zero_le _⟩
  | oadd a m b iha ihb =>
    obtain ⟨k, hk⟩ := iha
    obtain ⟨j, hj⟩ := ihb
    refine ⟨max k j + 3, ?_⟩
    filter_upwards [hk, hj, Filter.eventually_ge_atTop (m : ℕ)] with n h1 h2 h3
    have e1 : T k n ≤ T (max k j) n := T_mono n (le_max_left _ _)
    have e2 : T j n ≤ T (max k j) n := T_mono n (le_max_right _ _)
    have e3 : n ≤ T (max k j) n := T_mono n (Nat.zero_le _)
    rw [T_succ, T_succ, T_succ]
    generalize T (max k j) n = t at *
    refine le_trans ?_ (bound t)
    simp only [ev]
    have : (n + 1) ^ ev n a ≤ (t + 1) ^ t :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.add_le_add (Nat.mul_le_mul this (by omega)) (by omega)

def tw (k : ℕ) (s : ONote) : ONote := (fun a => ONote.oadd a 1 0)^[k] s

theorem ev_tw (n k : ℕ) (s : ONote) : ev n (tw k s) = (fun x => (n + 1) ^ x)^[k] (ev n s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tw, Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    show (n + 1) ^ ev n (tw k s) * 1 + 0 = _
    simp

theorem tw_NF (k : ℕ) (s : ONote) (h : s.NF) : (tw k s).NF := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [tw, Function.iterate_succ_apply']
    exact NF.oadd_zero _ _ (h := ih)

theorem T_le (n k s : ℕ) (hn : 1 ≤ n) (hs : n ≤ s) : T k n ≤ (fun x => (n + 1) ^ x)^[k] s := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [T_succ, Function.iterate_succ_apply']
    exact (Nat.pow_le_pow_right (by norm_num) ih).trans (Nat.pow_le_pow_left (by omega) _)

theorem not_dom {H : ℕ → ℕ} (k : ℕ) (h : ∀ᶠ n in Filter.atTop, H n < T k n) : ¬ Dominates H := by
  intro hd
  obtain ⟨n, h1, h2⟩ := (h.and (hd (T k) ⟨k, Filter.Eventually.of_forall fun _ => le_rfl⟩)).exists
  omega

theorem dom {H : ℕ → ℕ} (h : ∀ k, ∀ᶠ n in Filter.atTop, T k n ≤ H n) : Dominates H := by
  rintro f ⟨k, hk⟩
  filter_upwards [hk, h k] with n h1 h2 using h1.trans h2

theorem fg3 : fastGrowing 3 = fun i => (fun n => 2 ^ n * n)^[i] i := by
  rw [← fastGrowing_two]
  exact fastGrowing_succ 3 rfl

theorem fg3_dom : Dominates (fastGrowing 3) := by
  refine dom fun k => ?_
  filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
  rw [fg3]
  have h : ∀ j, T j n ≤ (fun n => 2 ^ n * n)^[j] n ∧ 1 ≤ (fun n => 2 ^ n * n)^[j] n := by
    intro j
    induction j with
    | zero => exact ⟨le_rfl, by show 1 ≤ n; omega⟩
    | succ j ih =>
      rw [T_succ, Function.iterate_succ_apply']
      have h1 := Nat.pow_le_pow_right (n := 2) (by norm_num) ih.1
      have h2 := Nat.le_mul_of_pos_right (2 ^ ((fun n => 2 ^ n * n)^[j] n)) ih.2
      exact ⟨h1.trans h2, (Nat.one_le_two_pow).trans h2⟩
  exact (T_mono n (by omega : k ≤ n)).trans (h n).1

theorem eps_dom : Dominates slowGrowingEps := by
  refine dom fun k => ?_
  filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
  have e : slowGrowingEps n = (fun x => (n + 1) ^ x)^[n] 0 := by
    rw [slowGrowingEps, sg_eq]; exact ev_tw n n 0
  rw [e]
  have h2 : (fun x => (n + 1) ^ x)^[n] 0 = (fun x => (n + 1) ^ x)^[n - 2] (n + 1) := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : ∀ c : ℕ, (fun x => c ^ x)^[m + 2] 0 = (fun x => c ^ x)^[m] c := by
      intro c
      rw [Function.iterate_add_apply]
      simp
    rw [show n - 2 = m by omega, ← this, ← hm]
  rw [h2]
  exact (T_mono n (by omega : k ≤ n - 2)).trans (T_le n _ _ (by omega) (by omega))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_492903.main := by
  have key : ∀ n : ℕ, 2 ^ n * n < T 2 n := by
    intro n
    show _ < 2 ^ 2 ^ n
    calc 2 ^ n * n < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (2 * n) := by rw [two_mul, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (two_mul_le n)
  have key2 : ∀ n : ℕ, 2 ^ n < T 2 n := fun n => Nat.lt_two_pow_self
  refine ⟨fun f => ⟨?_, ?_⟩, ⟨not_dom 2 ?_, not_dom 2 ?_, not_dom 2 ?_, fg3_dom⟩, ?_, eps_dom⟩
  · rintro ⟨k, hk⟩
    refine ⟨tw k (tw 2 0), tw_NF _ _ (tw_NF _ _ ONote.NF.zero), ?_⟩
    filter_upwards [hk, Filter.eventually_ge_atTop 1] with n h1 h2
    rw [sg_eq, ev_tw]
    refine h1.trans (T_le n k _ h2 ?_)
    rw [ev_tw]
    show n ≤ (n + 1) ^ (n + 1) ^ 0
    simp
  · rintro ⟨o, -, ho⟩
    obtain ⟨k, hk⟩ := ev_elem o
    refine ⟨k, ?_⟩
    filter_upwards [ho, hk] with n h1 h2
    rw [sg_eq] at h1
    exact h1.trans h2
  · refine Filter.Eventually.of_forall fun n => ?_
    rw [ONote.fastGrowing_zero]
    exact lt_of_le_of_lt (Nat.lt_two_pow_self (n := n)) (key2 n)
  · refine Filter.Eventually.of_forall fun n => ?_
    rw [ONote.fastGrowing_one]
    exact lt_of_le_of_lt (two_mul_le n) (key2 n)
  · refine Filter.Eventually.of_forall fun n => ?_
    rw [ONote.fastGrowing_two]
    exact key n
  · intro o _
    obtain ⟨k, hk⟩ := ev_elem o
    refine not_dom (k + 1) ?_
    filter_upwards [hk] with n h
    rw [sg_eq, T_succ]
    exact lt_of_le_of_lt h Nat.lt_two_pow_self
