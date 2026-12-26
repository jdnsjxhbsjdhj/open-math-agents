import OMAReductions.R_oeis_a279143_R3_H2_R1

-- Reduction oeis-a279143.R3.H2.R1.H1.R1 of step oeis-a279143.R3.H2.R1.H1
-- Credit: @LiamQuatrevaux
--
-- The target is the (8,8) self-similarity on class-7 axis cells.  It is reduced
-- to four statements, all verified numerically up to time 500:
--   H1: row-1 identity at odd non-class-7 cells of depth at least 10;
--   H2: row-1 identity at class-7 cells of depth at least 10;
--   H3: translation for the shallow axis band 0 <= t-x < 11;
--   H4: the column x=9 is dark from time 8 onward.
-- Strong induction on t, using local_rules.2.2.2, proves all deep translations.

namespace OMA.R_oeis_a279143_R3_H2_R1_H1_R1
open OMA.R_oeis_a279143_R3
open OMA.S_oeis_a279143

lemma dup_not (a b : Bool) : Bool.not (a || b || a) = Bool.not (a || b) := by
  cases a <;> cases b <;> decide

lemma trans_neg (t : ℕ) (x : ℤ) (hx : 1 ≤ x) (hxt : (t : ℤ) < x) :
    cell 137 (t + 8) (x + 8) 0 = cell 137 t x 0 := by
  have ht : cell 137 t x 0 = decide (t % 2 = 1) := by
    apply outside
    have hxabs : |x| + |(0 : ℤ)| = x := by
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ x)]
      simp
    rw [hxabs]
    exact hxt
  have ht8 : cell 137 (t + 8) (x + 8) 0 = decide ((t + 8) % 2 = 1) := by
    apply outside
    have hcast : ((t + 8 : ℕ) : ℤ) = (t : ℤ) + 8 := by push_cast; ring
    have hxabs : |x + 8| + |(0 : ℤ)| = x + 8 := by
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ x + 8)]
      simp
    rw [hxabs, hcast]
    omega
  rw [ht, ht8]
  have hpar : (t + 8) % 2 = t % 2 := by omega
  rw [hpar]

def H1 : Prop := ∀ (t : ℕ) (x : ℤ), 1 ≤ x → x + 10 ≤ (t : ℤ) → x % 2 = 1 → x % 8 ≠ 7 →
  cell 137 t x 1 = cell 137 (t - 1) (x - 1) 0

def H2 : Prop := ∀ (t : ℕ) (x : ℤ), 1 ≤ x → x + 10 ≤ (t : ℤ) → x % 8 = 7 →
  cell 137 t x 1 = cell 137 t (x - 1) 0

def H3 : Prop := ∀ (t : ℕ) (x : ℤ), 1 ≤ x → 0 ≤ (t : ℤ) - x → (t : ℤ) - x < 11 →
  cell 137 (t + 8) (x + 8) 0 = cell 137 t x 0

def H4 : Prop := ∀ (t : ℕ), cell 137 (t + 8) 9 0 = false

lemma step_even (t : ℕ) (x : ℤ) (hex : x % 2 = 0) :
    cell 137 (t + 1) x 0 =
      (!cell 137 t x 0 || (cell 137 t (x - 1) 0 ^^ cell 137 t (x + 1) 0)) := by
  rw [local_rules.2.2.2 t x, if_pos hex]

lemma step_odd135 (h1 : H1) (t : ℕ) (x : ℤ) (hx1 : 1 ≤ x) (hx2 : x % 2 = 1)
    (hx8 : x % 8 ≠ 7) (hd : x + 10 ≤ (t : ℤ)) :
    cell 137 (t + 1) x 0 =
      !(cell 137 t (x - 1) 0 || cell 137 t (x + 1) 0 || cell 137 (t - 1) (x - 1) 0) := by
  have hx2ne : ¬ x % 2 = 0 := by omega
  rw [local_rules.2.2.2 t x, if_neg hx2ne, h1 t x hx1 hd hx2 hx8]

lemma step_odd7 (h2 : H2) (t : ℕ) (x : ℤ) (hx1 : 1 ≤ x) (hx8 : x % 8 = 7)
    (hd : x + 10 ≤ (t : ℤ)) :
    cell 137 (t + 1) x 0 =
      !(cell 137 t (x - 1) 0 || cell 137 t (x + 1) 0) := by
  have hx2ne : ¬ x % 2 = 0 := by omega
  rw [local_rules.2.2.2 t x, if_neg hx2ne, h2 t x hx1 hd hx8]
  exact dup_not _ _

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a279143_R3_H2_R1.H1 := by
  intro h1 h2 h3 h4
  have trans_deep : ∀ (t : ℕ) (x : ℤ), 2 ≤ x → 11 ≤ (t : ℤ) - x →
      cell 137 (t + 8) (x + 8) 0 = cell 137 t x 0 := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro x hx2 hd
      have trans_prev : ∀ (s : ℕ), s < t → ∀ (z : ℤ), 1 ≤ z →
          cell 137 (s + 8) (z + 8) 0 = cell 137 s z 0 := by
        intro s hs z hz
        by_cases hz1 : z = 1
        · subst z
          have h9 : (1 : ℤ) + 8 = 9 := by norm_num
          rw [h9, h4 s, local_rules.2.2.1 s]
        · have hz2 : 2 ≤ z := by omega
          by_cases hneg : (s : ℤ) < z
          · exact trans_neg s z hz hneg
          · have hs0 : 0 ≤ (s : ℤ) - z := by omega
            by_cases hsh : (s : ℤ) - z < 11
            · exact h3 s z hz hs0 hsh
            · have hdeep : 11 ≤ (s : ℤ) - z := by omega
              exact ih s hs z hz2 hdeep
      have hsub1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by
        have h : t - 1 + 1 = t := by omega
        have hc : ((t - 1 + 1 : ℕ) : ℤ) = (t : ℤ) := by rw [h]
        push_cast at hc
        omega
      have tr1 : ∀ (z : ℤ), 1 ≤ z →
          cell 137 (t + 7) (z + 8) 0 = cell 137 (t - 1) z 0 := by
        intro z hz
        have hs : t - 1 < t := by omega
        have h := trans_prev (t - 1) hs z hz
        have et : t + 7 = (t - 1) + 8 := by omega
        rwa [← et] at h
      have tr2 : ∀ (z : ℤ), 1 ≤ z →
          cell 137 (t + 6) (z + 8) 0 = cell 137 (t - 2) z 0 := by
        intro z hz
        have hs : t - 2 < t := by omega
        have h := trans_prev (t - 2) hs z hz
        have et : t + 6 = (t - 2) + 8 := by omega
        rwa [← et] at h
      have em : (x + 8) - 1 = (x - 1) + 8 := by omega
      have ep : (x + 8) + 1 = (x + 1) + 8 := by omega
      have hx1 : 1 ≤ x := by omega
      have hxm : 1 ≤ x - 1 := by omega
      have hxp : 1 ≤ x + 1 := by omega
      have ht1eq : (t - 1) + 1 = t := by omega
      have ht8 : t + 8 = (t + 7) + 1 := by omega
      have hd7y : (x + 8) + 10 ≤ ((t + 7 : ℕ) : ℤ) := by push_cast; omega
      have hd7 : x + 10 ≤ ((t - 1 : ℕ) : ℤ) := by rw [hsub1]; omega
      by_cases heven : x % 2 = 0
      · have heven8 : (x + 8) % 2 = 0 := by omega
        rw [ht8, step_even (t + 7) (x + 8) heven8, em, ep]
        rw [tr1 x (by omega), tr1 (x - 1) hxm, tr1 (x + 1) hxp]
        have hR := step_even (t - 1) x heven
        rw [ht1eq] at hR
        exact hR.symm
      · have hxodd : x % 2 = 1 := by omega
        by_cases hx7 : x % 8 = 7
        · have hx7y : (x + 8) % 8 = 7 := by omega
          rw [ht8, step_odd7 h2 (t + 7) (x + 8) (by omega) hx7y hd7y, em, ep]
          rw [tr1 (x - 1) hxm, tr1 (x + 1) hxp]
          have hR := step_odd7 h2 (t - 1) x hx1 hx7 hd7
          rw [ht1eq] at hR
          exact hR.symm
        · have hx2y : (x + 8) % 2 = 1 := by omega
          have hx8ney : (x + 8) % 8 ≠ 7 := by omega
          rw [ht8, step_odd135 h1 (t + 7) (x + 8) (by omega) hx2y hx8ney hd7y, em, ep]
          rw [tr1 (x - 1) hxm, tr1 (x + 1) hxp, show t + 7 - 1 = t + 6 by omega, tr2 (x - 1) hxm]
          have hR := step_odd135 h1 (t - 1) x hx1 hxodd hx7 hd7
          rw [ht1eq] at hR
          exact hR.symm
  intro t x hx0 hx7
  by_cases hlt : (t : ℤ) < x
  · exact trans_neg t x (by omega) hlt
  · have h0 : 0 ≤ (t : ℤ) - x := by omega
    by_cases hsh : (t : ℤ) - x < 11
    · exact h3 t x (by omega) h0 hsh
    · have hdeep : 11 ≤ (t : ℤ) - x := by omega
      exact trans_deep t x (by omega) hdeep

end OMA.R_oeis_a279143_R3_H2_R1_H1_R1
