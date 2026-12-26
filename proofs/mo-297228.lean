import OMAStatements.S_mo_297228
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_297228

def val (k n d : ℕ) : (P k n).M d →ₗ[ZMod 2] ZMod 2 := (H k n d).subtype

lemma val_inj {k n d : ℕ} {x y : (P k n).M d} (h : val k n d x = val k n d y) : x = y :=
  Subtype.ext h

lemma val_zero {k n d : ℕ} (x : (P k n).M d) (h : d < k ∨ n < d) : val k n d x = 0 := by
  exact Subtype.property (p := fun v => v ∈ H k n d) x h

lemma val_sq {k n i d e : ℕ} (h : e = d + i ∧ e ≤ n) (x : (P k n).M d) :
    val k n e ((P k n).sq i d e x) = ((d.choose i : ℕ) : ZMod 2) * val k n d x := by
  have : (P k n).sq i d e = LinearMap.codRestrict (H k n e)
      (((d.choose i : ℕ) : ZMod 2) • (H k n d).subtype)
        (fun v h' => by
          have hv : (v : ZMod 2) = 0 := v.2 (by omega)
          simp [hv]) := dif_pos h
  rw [this]
  rfl

lemma sq_zero {k n i d e : ℕ} (h : ¬ (e = d + i ∧ e ≤ n)) : (P k n).sq i d e = 0 := dif_neg h

lemma ex_one {k n d : ℕ} (h1 : k ≤ d) (h2 : d ≤ n) : ∃ x : (P k n).M d, val k n d x = 1 :=
  ⟨(⟨1, fun h => by omega⟩ : H k n d), rfl⟩

lemma z2 (a : ZMod 2) (h : a ≠ 0) : a = 1 := by revert a; decide

lemma val_one {k n d : ℕ} {x : (P k n).M d} (h : x ≠ 0) : val k n d x = 1 :=
  z2 _ fun h' => h (val_inj (by rw [h', map_zero]))

lemma sub {k n d : ℕ} (h : d < k) : Subsingleton ((P k n).M d) :=
  ⟨fun x y => val_inj (by rw [val_zero x (Or.inl h), val_zero y (Or.inl h)])⟩

lemma susp_iff (k n m : ℕ) : IsSusp m (P k n) (P (k + m) (n + m)) ↔
    ∀ d i, k ≤ d → d + i ≤ n → ((d.choose i : ℕ) : ZMod 2) = (((d + m).choose i : ℕ) : ZMod 2) := by
  constructor
  · rintro ⟨-, f, hf⟩ d i hd hi
    obtain ⟨x, hx⟩ := ex_one (k := k) (n := n) hd (by omega)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have h1 : val _ _ _ (f d x) = 1 := val_one (by simpa using hx0)
    have h := congrArg (val _ _ _) (hf i d (d + i) x)
    rw [val_sq (by omega), h1, mul_one] at h
    rw [← h]
    by_cases h0 : (P k n).sq i d (d + i) x = 0
    · have := congrArg (val _ _ _) h0
      rw [val_sq (by omega), hx, mul_one, map_zero] at this
      rw [h0, this, map_zero, map_zero]
    · have h2 := val_one h0
      rw [val_sq (by omega), hx, mul_one] at h2
      rw [h2, val_one (by simpa using h0)]
  · intro h
    refine ⟨fun d hd => sub (by omega), ?_⟩
    have he : ∀ d, H k n d = H (k + m) (n + m) (d + m) := by
      intro d
      ext v
      change (_ → _) ↔ (_ → _)
      have : (d < k ∨ n < d) ↔ (d + m < k + m ∨ n + m < d + m) := by omega
      rw [this]
    let f : ∀ d, (P k n).M d ≃ₗ[ZMod 2] (P (k + m) (n + m)).M (d + m) :=
      fun d => LinearEquiv.ofEq _ _ (he d)
    have fv : ∀ d x, val _ _ _ (f d x) = val _ _ _ x := fun d x => rfl
    refine ⟨f, fun i d e x => val_inj ?_⟩
    rw [fv]
    by_cases hc : e = d + i ∧ e ≤ n
    · rw [val_sq hc, val_sq (by omega), fv]
      by_cases hd : k ≤ d
      · rw [h d i hd (by omega)]
      · rw [val_zero x (by omega)]; simp
    · rw [sq_zero hc, sq_zero (by omega)]; simp

lemma ch_even {c m j : ℕ} (h : 2 ^ c ∣ m) (h0 : 0 < j) (hj : j < 2 ^ c) :
    ((m.choose j : ℕ) : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  by_contra ho
  obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  rcases m with _ | m
  · simp at ho
  have h1 := Nat.add_one_mul_choose_eq m j
  have h2 : 2 ^ c ∣ (m + 1).choose (j + 1) * (j + 1) := h1 ▸ Dvd.dvd.mul_right h _
  have h3 : Nat.Coprime (2 ^ c) ((m + 1).choose (j + 1)) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ho)
  exact absurd (Nat.le_of_dvd (by omega) (h3.dvd_of_dvd_mul_left h2)) (by omega)

lemma ch_add {c m i : ℕ} (d : ℕ) (h : 2 ^ c ∣ m) (hi : i < 2 ^ c) :
    (((d + m).choose i : ℕ) : ZMod 2) = ((d.choose i : ℕ) : ZMod 2) := by
  rw [Nat.add_choose_eq, Nat.cast_sum, Finset.sum_eq_single (i, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    have : b ≠ 0 := by rintro rfl; apply hne; simp_all
    rw [Nat.cast_mul, ch_even h (by omega) (by omega), mul_zero]
  · simp

lemma ch_add' {c m : ℕ} (d : ℕ) (h : 2 ^ c ∣ m) :
    (((d + m).choose (2 ^ c) : ℕ) : ZMod 2) =
      ((d.choose (2 ^ c) : ℕ) : ZMod 2) + ((m.choose (2 ^ c) : ℕ) : ZMod 2) := by
  have hp : 0 < 2 ^ c := by positivity
  rw [Nat.add_choose_eq, Nat.cast_sum,
    Finset.sum_eq_add (2 ^ c, 0) (0, 2 ^ c) (by simp)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = 2 ^ c := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    simp only [ne_eq, Prod.mk.injEq] at hne
    rw [Nat.cast_mul, ch_even h (by omega) (by omega), mul_zero]
  · simp
  · simp

lemma ch_pow (c q : ℕ) : (((2 ^ c * q).choose (2 ^ c) : ℕ) : ZMod 2) = (q : ZMod 2) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih, ZMod.natCast_eq_natCast_iff]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
      (n := 2 ^ (c + 1) * q) (k := 2 ^ (c + 1))
    have e1 : 2 ^ (c + 1) * q = 2 * (2 ^ c * q) := by ring
    have e2 : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
    rw [e1, e2] at h
    rw [e1, e2]
    simpa using h

lemma part2 (k n m : ℕ) (hk : k ≤ n) :
    IsSusp m (P k n) (P (k + m) (n + m)) ↔ 2 ^ Nat.clog 2 (n - k + 1) ∣ m := by
  rw [susp_iff]
  constructor
  · intro h
    have : ∀ j, j ≤ Nat.clog 2 (n - k + 1) → 2 ^ j ∣ m := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 : 2 ^ j < n - k + 1 := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (by omega)
        have h3 := h k (2 ^ j) le_rfl (by omega)
        rw [ch_add' k h1] at h3
        obtain ⟨q, rfl⟩ := h1
        rw [ch_pow] at h3
        have h4 : (q : ZMod 2) = 0 := by simpa using h3
        rw [ZMod.natCast_eq_zero_iff] at h4
        rw [pow_succ]
        exact Nat.mul_dvd_mul_left _ h4
    exact this _ le_rfl
  · intro h d i hd hi
    have := Nat.le_pow_clog (b := 2) (by norm_num) (n - k + 1)
    exact (ch_add d h (by omega)).symm

def Sh (r k n : ℕ) : SqMod where
  M := fun d => (P k n).M (d + r)
  acg := fun _ => inferInstance
  mod := fun _ => inferInstance
  sq := fun i d e => (P k n).sq i (d + r) (e + r)
  sq_deg := fun i d e h => (P k n).sq_deg _ _ _ (by omega)

lemma part4 (k n r : ℕ) (hk : k ≤ n) : (∃ A, Unstable A ∧ IsSusp r A (P k n)) ↔
      r ≤ k ∧ ∀ d i, k ≤ d → d + i ≤ n → Odd (d.choose i) → r + i ≤ d := by
  constructor
  · rintro ⟨A, hA, hs, f, hf⟩
    have hr : r ≤ k := by
      by_contra hr
      obtain ⟨x, hx⟩ := ex_one (k := k) (n := n) le_rfl hk
      have := hs k (by omega)
      rw [Subsingleton.elim x 0] at hx
      simp at hx
    refine ⟨hr, fun d i hd hi ho => ?_⟩
    by_contra hlt
    obtain ⟨t, rfl⟩ : ∃ t, d = t + r := ⟨d - r, by omega⟩
    obtain ⟨x, hx⟩ := ex_one (k := k) (n := n) hd (by omega)
    have h := congrArg (val _ _ _) (hf i t (t + i) ((f t).symm x))
    rw [hA i t (t + i) (by omega), val_sq (by omega), LinearEquiv.apply_symm_apply, hx] at h
    rw [ZMod.natCast_eq_one_iff_odd.2 ho] at h
    simp at h
  · rintro ⟨hr, h⟩
    refine ⟨Sh r k n, ?_, fun d hd => sub (by omega), fun d => LinearEquiv.refl _ _,
      fun i d e x => rfl⟩
    intro i d e hd
    have key : (P k n).sq i (d + r) (e + r) = 0 := by
      refine LinearMap.ext fun x => ?_
      by_cases hc : e + r = d + r + i ∧ e + r ≤ n
      · apply val_inj
        rw [val_sq hc, LinearMap.zero_apply, map_zero]
        by_cases hd' : k ≤ d + r
        · have : ¬ Odd ((d + r).choose i) := fun ho => by
            have := h _ i hd' (by omega) ho
            omega
          rw [Nat.not_odd_iff_even] at this
          rw [ZMod.natCast_eq_zero_iff_even.2 this, zero_mul]
        · rw [val_zero x (by omega), mul_zero]
      · rw [sq_zero hc]
    exact key

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_297228.main := by
  refine ⟨?_, part2, ?_, part4, ?_, ?_, ?_⟩
  · intro d
    have : (Polynomial.X + Polynomial.X ^ 2 : Polynomial (ZMod 2)) =
      Polynomial.X * (Polynomial.X + 1) := by ring
    rw [this, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.C_eq_natCast]
    ring
  · intro k n m hk h
    rw [part2 k n m (by omega)] at h
    refine dvd_trans ?_ h
    have : 1 < Nat.clog 2 (n - k + 1) := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)
    exact pow_dvd_pow 2 this
  · intro r
    rw [part4 3 5 r (by norm_num)]
    constructor
    · rintro ⟨-, h⟩
      have := h 3 2 (by norm_num) (by norm_num) (by decide)
      omega
    · intro hr
      refine ⟨by omega, fun d i hd hi ho => ?_⟩
      have h1 : d ≤ 5 := by omega
      have h2 : i ≤ 2 := by omega
      interval_cases d <;> interval_cases i <;> first | omega | (exact absurd ho (by decide))
  · intro h
    have h := (susp_iff 2 4 1).1 h 2 1 (by norm_num) (by norm_num)
    revert h
    decide
  · intro r
    rw [part4 3 4 r (by norm_num)]
    constructor
    · rintro ⟨-, h⟩
      have := h 3 1 (by norm_num) (by norm_num) (by decide)
      omega
    · intro hr
      refine ⟨by omega, fun d i hd hi ho => ?_⟩
      have h1 : d ≤ 4 := by omega
      have h2 : i ≤ 1 := by omega
      interval_cases d <;> interval_cases i <;> first | omega | (exact absurd ho (by decide))
