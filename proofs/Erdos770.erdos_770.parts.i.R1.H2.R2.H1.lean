import OMAReductions.R_Erdos770_erdos_770_parts_i_R1_H2_R2

-- Adapted from @bennybuoy's periodic counting proof in #285190.
open Finset
open scoped Classical

private lemma periodic_count (P : ℕ → Prop) [DecidablePred P] (D : ℕ) (hd : 0 < D)
    (hz : ¬ P 0) (per : ∀ n : ℕ, 1 ≤ n → (P (n+D) ↔ P n)) :
    let c := fun N : ℕ => ((range N).filter P).card
    ∀ k : ℕ, 1 ≤ k → ∃ T : ℕ, ∀ M N : ℕ, T ≤ M → T ≤ N →
      k * c M * N ≤ k * c N * M + M * N := by
  intro c k _
  have step (n : ℕ) : c (n+1) = c n + if P n then 1 else 0 := by
    simpa only [Nat.count_eq_card_filter_range] using Nat.count_succ P n
  let a := c (D+1)
  have shift (n : ℕ) (hn : 1 ≤ n) : c (n+D) = c n + a := by
    induction n, hn using Nat.le_induction with
    | base => simp [a, Nat.add_comm 1 D, c, hz]
    | succ n hn ih =>
      rw [Nat.succ_add, step, ih, step n, if_congr (per n hn) rfl rfl]
      omega
  have small (n : ℕ) : c n ≤ n := (card_filter_le _ _).trans_eq (card_range _)
  let E := D * (D+1)
  have est (n : ℕ) : D * c n ≤ a*n + E ∧ a*n ≤ D*c n + E := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n ≤ D
      · have u : D * c n ≤ E := Nat.mul_le_mul_left _ ((small n).trans (by omega))
        have v : a*n ≤ E := by
          unfold E
          rw [Nat.mul_comm a]
          exact Nat.mul_le_mul h (small _)
        omega
      have t := ih (n-D) (by omega)
      have eq : c n = c (n-D) + a := by
        simpa [Nat.sub_add_cancel (show D ≤ n by omega)] using shift (n-D) (by omega)
      have e : a*n = a*(n-D) + D*a := by
        rw [Nat.mul_comm D, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      simp only [Nat.sub_add_cancel (show D ≤ n by omega), eq, Nat.mul_add, e]
      omega
  refine ⟨2*k*E, fun M N hm hn => ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by omega)
  have h₁ := (est M).1
  have h₂ := (est N).2
  have h₃ : 1 ≤ D := hd
  linear_combination (2*k*N) * h₁ + (2*k*M) * h₂ + N * hm + M * hn + (2*M*N) * h₃

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_i_R1_H2_R2.H1 := by
  intro p A B hp hit c
  let D := Nat.factorial (max A B)
  have periodic (m L n : ℕ) (hl : L ≤ max A B) : hit m L (n+D) ↔ hit m L n := by
    unfold hit
    apply exists_congr
    intro q
    refine and_congr_right fun hq => and_congr_right fun hm => and_congr_right fun hL => ?_
    have div : q.totient ∣ D := Nat.dvd_factorial (Nat.totient_pos.mpr hq.pos)
      ((Nat.totient_le q).trans (hL.trans hl))
    obtain ⟨l, el⟩ := div
    have eq (i : ℕ) (hi : 2 ≤ i) (him : i ≤ m) : i^(n+D) % q = i^n % q := by
      have co : i.Coprime q := (hq.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      rw [el, Nat.mul_comm, Nat.pow_add_mul_totient_mod_eq hq.one_lt co]
    exact ⟨fun h i hi him => (eq i hi him).symm.trans (h i hi him),
      fun h i hi him => (eq i hi him).trans (h i hi him)⟩
  refine periodic_count (fun n => 1 ≤ n ∧ ¬ hit p A n ∧ (p = 3 ∨ hit (p-1) B n))
    D (Nat.factorial_pos _) (by simp) ?_
  intro n hn
  rw [periodic p A n (le_max_left ..), periodic (p-1) B n (le_max_right ..)]
  simp [hn, show 1 ≤ n+D by omega]
