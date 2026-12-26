import OMAReductions.R_OeisA212844_conjecture_R2

/-!
# Arithmetic progressions of solutions of an exponential congruence

Strong induction on the modulus uses a shorter eventual period of the
powers of two. This proves step OeisA212844.conjecture.R2.H1.
-/
-- Credit: @mk1over137-source

namespace DiagonalProgression

-- Among the first r positive powers there is a repetition. Otherwise
-- both 0 and 1 occur, giving incompatible values at a common exponent.
lemma repeatPower {r : ℕ} (hr : 1 < r) :
    ∃ a d : ℕ, 0 < d ∧ d < r ∧ 2 ^ a ≡ 2 ^ (a + d) [MOD r] := by
  let f : Fin r → Fin r := fun i => ⟨2 ^ (i.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  have h : ¬Function.Injective f := by
    intro hinj
    have surj := Finite.surjective_of_injective hinj
    obtain ⟨i, hi⟩ := surj ⟨0, by omega⟩
    obtain ⟨j, hj⟩ := surj ⟨1, hr⟩
    have h0 : 2 ^ (i.val + 1) ≡ 0 [MOD r] := by
      simpa [Nat.ModEq, f] using congrArg Fin.val hi
    have h1 : 2 ^ (j.val + 1) ≡ 1 [MOD r] := by
      simpa [Nat.ModEq, f, Nat.mod_eq_of_lt hr] using congrArg Fin.val hj
    have x := h0.pow (j.val + 1)
    have y := h1.pow (i.val + 1)
    rw [← pow_mul, zero_pow (Nat.succ_ne_zero _)] at x
    rw [← pow_mul, Nat.mul_comm, one_pow] at y
    have h01 := x.symm.trans y
    simp [Nat.ModEq, Nat.mod_eq_of_lt hr] at h01
  have pair : ∃ i j, i < j ∧ f i = f j := by
    by_contra hn
    apply h
    intro i j hij
    rcases lt_trichotomy i j with l | e | g
    · exact (hn ⟨i, j, l, hij⟩).elim
    · exact e
    · exact (hn ⟨j, i, g, hij.symm⟩).elim
  obtain ⟨i, j, hij, he⟩ := pair
  refine ⟨i.val + 1, j.val - i.val, by omega, by omega, ?_⟩
  rw [show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
  exact congrArg Fin.val he

-- Shift both exponents along the tail, then iterate the period.
lemma powerTail {r a d x y : ℕ} (h : 2 ^ a ≡ 2 ^ (a + d) [MOD r])
    (ha : a ≤ x) (hx : x ≤ y) (he : x ≡ y [MOD d]) :
    2 ^ x ≡ 2 ^ y [MOD r] := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hx).mp he
  have step (n : ℕ) (hn : a ≤ n) : 2 ^ n ≡ 2 ^ (n + d) [MOD r] := by
    have g := h.mul_left (2 ^ (n - a))
    rwa [← pow_add, ← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel hn] at g
  suffices ∀ m : ℕ, 2 ^ x ≡ 2 ^ (x + d * m) [MOD r] by
    simpa [← hk, Nat.add_sub_of_le hx] using this k
  intro m
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (step _ (by omega))

end DiagonalProgression

open DiagonalProgression

theorem OMA.solution : OMA.R_OeisA212844_conjecture_R2.H1 := by
  intro r A c hr hA
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r = 1
    · subst r
      exact ⟨0, 1, by decide, by intro j; simp [Nat.ModEq, Nat.mod_one]⟩
    obtain ⟨a, d, hd, hdr, hp⟩ := repeatPower (show 1 < r by omega)
    obtain ⟨u, Q, hQ, hs⟩ := ih d hdr hd
    -- Take a sufficiently large solution x modulo d. Its image v
    -- agrees with x modulo d and gives the desired residue modulo r.
    let x := u + Q * a
    let v := A * 2 ^ x + c
    have ha : a ≤ x := (Nat.le_mul_of_pos_left a hQ).trans (Nat.le_add_left _ _)
    have hx : x ≤ v :=
      (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hA)).trans (Nat.le_add_right _ _)
    have he : x ≡ v [MOD d] := hs a
    refine ⟨v, r * d, Nat.mul_pos hr hd, ?_⟩
    intro j
    have shift (m : ℕ) (hm : m ∣ r * d) : v ≡ v + r * d * j [MOD m] := by
      apply Nat.modEq_of_dvd' (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel_left]
      exact dvd_mul_of_dvd_left hm _
    have hy := he.trans (shift d (dvd_mul_left _ _))
    have hy' := powerTail hp ha (hx.trans (Nat.le_add_right _ _)) hy
    exact (shift r (dvd_mul_right _ _)).symm.trans ((hy'.mul_left A).add_right c)
