import OMAReductions.R_oeis_a137998_R1

-- Reduction oeis-a137998.R1.H1.R2 of step oeis-a137998.R1.H1
-- Credit: @tylerdegroff

namespace OMA.R_oeis_a137998_R1_H1_R2

/-! Classify the first nonzero base-five digit of (n-4)/625.
The change at e=15 occurs because 16^4 has exactly sixteen factors of two.
At e=20 even the zero lift is eliminated, so the descent always terminates. -/

def H1 : Prop := ∀ e j q : ℕ, 4 ≤ e → e ≤ 14 → j = [4, 3, 1, 2][e % 4]?.getD 0 →
    let n := 4 + 5 ^ e * (j + 5 * q)
    ∃ k : ℕ, (16 ^ n / 10 ^ k) % 10 = 1 ∨ (16 ^ n / 10 ^ k) % 10 = 2 ∨
      (16 ^ n / 10 ^ k) % 10 = 4 ∨ (16 ^ n / 10 ^ k) % 10 = 8

def H2 : Prop := ∀ e j q : ℕ, 15 ≤ e → e ≤ 20 → 1 ≤ j → j ≤ 4 →
    (((e = 15 ∨ e = 18) ∧ j ≠ 2) ∨ (e = 16 ∧ j ≠ 1) ∨ (e = 17 ∧ j ≠ 4) ∨ (e = 19 ∧ j = 2) ∨ e = 20) →
    let n := 4 + 5 ^ e * (j + 5 * q)
    ∃ k : ℕ, (16 ^ n / 10 ^ k) % 10 = 1 ∨ (16 ^ n / 10 ^ k) % 10 = 2 ∨
      (16 ^ n / 10 ^ k) % 10 = 4 ∨ (16 ^ n / 10 ^ k) % 10 = 8

lemma periodic (z D j q : ℕ) (hj : 1 ≤ j)
    (step : 65536 * z ^ 6 ≡ 65536 * z [MOD D]) :
    65536 * z ^ (j + 5 * q) ≡ 65536 * z ^ j [MOD D] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    let a := j + 5 * q - 1
    have h := step.mul_right (z ^ a)
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_succ',
      show 6 + a = j + 5 * (q + 1) by unfold a; omega,
      show a + 1 = j + 5 * q by unfold a; omega] at h
    exact h.trans ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a137998_R1.H1 := by
  intro early late n hn ne
  let z : ℕ → ℕ := fun e => Nat.rec (motive := fun _ => ℕ) 16
    (fun _ x => x ^ 5 % 10 ^ 22) e
  have hz (e : ℕ) : 16 ^ (5 ^ e) ≡ z e [MOD 10 ^ 22] := by
    induction e with
    | zero => simp [z, Nat.ModEq]
    | succ e ih =>
      rw [pow_succ 5 e, pow_mul]
      exact (ih.pow 5).trans (by change _ % _ = (z e ^ 5 % 10 ^ 22) % _; rw [Nat.mod_mod])
  have table : ∀ a : Fin 17,
      let e := a.val + 4
      let D := 10 ^ (e + 2)
      (65536 * z e ^ 6 % D = 65536 * z e % D) ∧
      ∀ b : Fin 5,
        let j := b.val + 1
        let d := 65536 * z e ^ j % D / 10 ^ (e + 1)
        (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∨
        (j = 5 ∧ e < 20) ∨ (e ≤ 14 ∧ j = [4, 3, 1, 2][e % 4]?.getD 0) ∨
        (15 ≤ e ∧ j ≤ 4 ∧ (((e = 15 ∨ e = 18) ∧ j ≠ 2) ∨ (e = 16 ∧ j ≠ 1) ∨ (e = 17 ∧ j ≠ 4) ∨ (e = 19 ∧ j = 2) ∨ e = 20)) := by
    unfold z
    decide +kernel
  have descend (t e u : ℕ) (fuel : t + e = 20) (he : 4 ≤ e) (hu : 0 < u)
      (rep : n = 4 + 5 ^ e * u) :
      ∃ k : ℕ, (16 ^ n / 10 ^ k) % 10 = 1 ∨ (16 ^ n / 10 ^ k) % 10 = 2 ∨
      (16 ^ n / 10 ^ k) % 10 = 4 ∨ (16 ^ n / 10 ^ k) % 10 = 8 := by
    induction t generalizing e u with
    | zero | succ t ih =>
      let j := (u - 1) % 5 + 1
      let q := (u - 1) / 5
      have hj : 1 ≤ j := by unfold j; omega
      have ju : j ≤ 5 := by unfold j; omega
      have uq : u = j + 5 * q := by unfold j q; omega
      rw [uq] at rep
      have tab := table ⟨e-4, by omega⟩
      simp only [Nat.sub_add_cancel he] at tab
      have entry := tab.2 ⟨j-1, by omega⟩
      simp only [Nat.sub_add_cancel hj] at entry
      rcases entry with hit | skip | first | last
      · let D := 10 ^ (e + 2)
        have hmod : 16 ^ n ≡ 65536 * z e ^ j [MOD D] := by
          rw [rep, pow_add, pow_mul]
          have base := (hz e).of_dvd (show D ∣ 10 ^ 22 from Nat.pow_dvd_pow 10 (by omega))
          exact ((base.pow (j + 5*q)).mul_left 65536).trans (periodic _ _ _ _ hj tab.1)
        have digit : 16 ^ n / 10 ^ (e+1) % 10 =
            65536 * z e ^ j % D / 10 ^ (e+1) := by
          rw [← Nat.mod_mul_right_div_self, ← pow_succ]
          exact congrArg (fun x => x / 10 ^ (e+1)) (show 16 ^ n % D = _ from hmod)
        exact ⟨e+1, by rw [digit]; exact hit⟩
      · obtain ⟨rflj, lt⟩ := skip
        first
        | omega
        | apply ih (e+1) (q+1) (by omega) (by omega) (by omega)
          rw [rep, rflj, pow_succ 5 e]
          ring
      · rw [rep]
        exact early e j q he first.1 first.2
      · rw [rep]
        exact late e j q last.1 (by omega) hj last.2.1 last.2.2
  exact descend 16 4 (n / 625) rfl le_rfl (by omega) (by norm_num; omega)

end OMA.R_oeis_a137998_R1_H1_R2
