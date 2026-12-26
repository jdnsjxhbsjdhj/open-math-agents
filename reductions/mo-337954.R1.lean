import OMAStatements.S_mo_337954
import Mathlib

-- Credit: @bigdegenenergy

/-!
Booker-Sutherland Mordell-curve fibration for `x ^ 3 + y ^ 3 = z ^ 3 + 3`.

Setting `d = z - y` and `s = z + y` transforms `x ^ 3 + y ^ 3 = z ^ 3 + 3` into
`3 * d * s ^ 2 + d ^ 3 + 12 = 4 * x ^ 3`, which scales via `X = 12 * d * x` and
`Y = 36 * d ^ 2 * s` to the Mordell curve `Y ^ 2 + 432 * d ^ 3 * (d ^ 3 + 12) = X ^ 3`.

* `H1` (divisibility, squarefree, and parity descent): any integral point `(X, Y)` on the
  Mordell curve for an odd squarefree `d > 1` coprime to `3` with `6 * d ∣ X` and
  `12 * d ^ 2 < X` descends to a positive integer pair `(x, s)` with `d < x`, `d < s`,
  `Odd s`, and `3 * d * s ^ 2 + d ^ 3 + 12 = 4 * x ^ 3`.
* `H2` (open core): such an integral point exists on the Mordell curve family for some
  odd squarefree `d > 1` coprime to `3`.
-/

namespace OMA.R_mo_337954_R1

/-- Divisibility, squarefree, and parity descent from the Mordell curve
`Y ^ 2 + 432 * d ^ 3 * (d ^ 3 + 12) = X ^ 3` to Booker's equation
`3 * d * s ^ 2 + d ^ 3 + 12 = 4 * x ^ 3`. -/
def H1 : Prop :=
  ∀ d X Y : ℕ, Squarefree d → 1 < d → Odd d → ¬ 3 ∣ d →
    6 * d ∣ X → 12 * d ^ 2 < X →
    Y ^ 2 + 432 * d ^ 3 * (d ^ 3 + 12) = X ^ 3 →
    ∃ x s : ℕ, d < x ∧ d < s ∧ Odd s ∧ 3 * d * s ^ 2 + d ^ 3 + 12 = 4 * x ^ 3

/-- Existence of an integral point `(X, Y)` on `Y ^ 2 + 432 * d ^ 3 * (d ^ 3 + 12) = X ^ 3`
with `6 * d ∣ X` and `12 * d ^ 2 < X` for some odd squarefree `d > 1` coprime to `3`. -/
def H2 : Prop :=
  ∃ d X Y : ℕ, Squarefree d ∧ 1 < d ∧ Odd d ∧ ¬ 3 ∣ d ∧
    6 * d ∣ X ∧ 12 * d ^ 2 < X ∧
    Y ^ 2 + 432 * d ^ 3 * (d ^ 3 + 12) = X ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_337954.main := by
  intro h1 h2
  rcases h2 with ⟨d, X, Y, hsq, hd1, hodd_d, hnd3, h6d, hXgt, hcurve⟩
  rcases h1 d X Y hsq hd1 hodd_d hnd3 h6d hXgt hcurve with ⟨x, s, hdx, hds, hodd_s, heq⟩
  rcases hodd_d with ⟨kd, rfl⟩
  rcases hodd_s with ⟨ks, rfl⟩
  have hk : kd < ks := by omega
  refine ⟨x, ks - kd, ks + kd + 1, by omega, by omega, by omega, ?_, ?_⟩
  · zify [le_of_lt hk] at heq ⊢
    have hid :
        4 * (((ks + kd + 1 : ℤ)) ^ 3 - ((ks : ℤ) - (kd : ℤ)) ^ 3) =
          3 * (2 * (kd : ℤ) + 1) * (2 * (ks : ℤ) + 1) ^ 2 + (2 * (kd : ℤ) + 1) ^ 3 := by
      ring
    linarith
  · intro h445
    have hy : ks - kd = 4 := congrArg (fun p => p.2.1) h445
    have hz : ks + kd + 1 = 5 := congrArg (fun p => p.2.2) h445
    omega

end OMA.R_mo_337954_R1
