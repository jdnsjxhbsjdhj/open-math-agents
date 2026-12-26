import OMAReductions.R_oeis_a306238_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Wilson

-- Credit: @kimihiro64
-- Uses Wilson's theorem via Mathlib. The concrete congruence families
-- come from the signed short tail of the factorial product.

namespace OMA.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1

private theorem tail {p : ℕ} (k n : ℕ) (he : n + k + 1 = p) :
    ((n + k).factorial : ZMod p) =
      (-1 : ZMod p)^k * (k.factorial : ZMod p) * (n.factorial : ZMod p) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hz : ((n + 1 : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have hz' : ((n + 1 : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show (n + 1) + (k + 1) = p by omega, ZMod.natCast_self]
      linear_combination hz'
    have h := ih (n + 1) (by omega)
    rw [show n + (k + 1) = (n + 1) + k by omega, h, Nat.factorial_succ n,
      Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul, hz, pow_succ]
    ring

private theorem witness {n k r : ℕ} (hn : 2 ≤ n)
    (hp : (n + k + 1).Prime) (hcap : n + k + 1 ≤ 3 * n)
    (hr : r < n + k + 1) (hro : Odd r)
    (hs : (Even k ∧ k.factorial * r + 1 = n + k + 1) ∨
          (Odd k ∧ (k.factorial * r = 1 ∨ k.factorial * r = n + k + 2))) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 * n ∧ Odd (n.factorial / j) := by
  let p := n + k + 1
  have hp' : p.Prime := hp
  let _ : Fact p.Prime := ⟨hp'⟩
  have hp0 : 0 < p := hp'.pos
  have hd : (k.factorial : ZMod p) ≠ 0 := by
    intro hz
    have h := (hp'.dvd_factorial).1 ((ZMod.natCast_eq_zero_iff _ _).1 hz)
    dsimp [p] at h
    omega
  have hw := ZMod.wilsons_lemma p
  have he : p - 1 = n + k := by simp [p]
  rw [he, tail k n rfl] at hw
  have hcast : (n.factorial : ZMod p) = (r : ZMod p) := by
    apply mul_left_cancel₀ (show (-1 : ZMod p)^k * (k.factorial : ZMod p) ≠ 0 from
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd)
    calc
      (-1 : ZMod p)^k * (k.factorial : ZMod p) * (n.factorial : ZMod p) = -1 := hw
      _ = (-1 : ZMod p)^k * (k.factorial : ZMod p) * (r : ZMod p) := by
        rcases hs with ⟨heven, h⟩ | ⟨hodd, h⟩
        · rw [heven.neg_one_pow, one_mul]
          symm
          have hz : (k.factorial : ZMod p) * (r : ZMod p) + 1 = 0 := by
            rw [← Nat.cast_mul, ← Nat.cast_succ]
            change ((k.factorial * r + 1 : ℕ) : ZMod p) = 0
            rw [h, show n + k + 1 = p from rfl, ZMod.natCast_self]
          linear_combination hz
        · have hz : (k.factorial : ZMod p) * (r : ZMod p) = 1 := by
            rw [← Nat.cast_mul]
            rcases h with h | h
            · rw [h, Nat.cast_one]
            · rw [h, show n + k + 2 = p + 1 by rfl, Nat.cast_succ, ZMod.natCast_self, zero_add]
          rw [hodd.neg_one_pow, mul_assoc, hz, mul_one]
  have hrem := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hcast
  rw [Nat.mod_eq_of_lt (show r < p from hr)] at hrem
  have hdec := Nat.mod_add_div n.factorial p
  rw [hrem] at hdec
  have heven : n.factorial % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp
    (Nat.dvd_factorial (by decide : 0 < 2) hn)
  have hop : Odd p := hp'.odd_of_ne_two (by dsimp [p]; omega)
  have h2 := congrArg (fun x : ℕ => x % 2) hdec
  rw [Nat.add_mod, Nat.mul_mod p, Nat.odd_iff.mp hop, Nat.odd_iff.mp hro,
    heven, one_mul] at h2
  refine ⟨p, hp0, hcap, Nat.odd_iff.mpr ?_⟩
  omega

def H1 : Prop :=
  ∀ n : ℕ, 80 < n → Even n →
    (¬ ∃ k r : ℕ, (n+k+1).Prime ∧ n+k+1 ≤ 3*n ∧ r < n+k+1 ∧ Odd r ∧
      ((Even k ∧ k.factorial*r+1=n+k+1) ∨ (Odd k ∧ k.factorial*r=n+k+2))) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3*n ∧ Odd (n.factorial / j)

def H2 : Prop :=
  ∀ n : ℕ, 80 < n → Odd n → ¬ (n+2).Prime →
    (¬ ∃ k r : ℕ, (n+k+1).Prime ∧ n+k+1 ≤ 3*n ∧ r < n+k+1 ∧ Odd r ∧
      ((Even k ∧ k.factorial*r+1=n+k+1) ∨ (Odd k ∧ k.factorial*r=n+k+2))) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3*n ∧ Odd (n.factorial / j)

theorem main : H1 → H2 → OMA.R_oeis_a306238_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases H : ∃ k r : ℕ, (n+k+1).Prime ∧ n+k+1 ≤ 3*n ∧ r < n+k+1 ∧ Odd r ∧
      ((Even k ∧ k.factorial*r+1=n+k+1) ∨ (Odd k ∧ k.factorial*r=n+k+2))
  · obtain ⟨k,r,hp,hcap,hr,ho,hs⟩ := H
    exact witness (by omega) hp hcap hr ho (hs.elim Or.inl (fun ⟨hodd,h⟩ => Or.inr ⟨hodd, Or.inr h⟩))
  · rcases Nat.even_or_odd n with he | ho
    · exact h₁ n hn he H
    · by_cases hp : (n+2).Prime
      · exact witness (n := n) (k := 1) (r := 1) (by omega)
          (by simpa using hp) (by omega) (by omega) (by decide)
          (Or.inr ⟨by decide, Or.inl (by decide)⟩)
      · exact h₂ n hn ho hp H

end OMA.R_oeis_a306238_R1_H2_R1_H1_R1_H2_R1

