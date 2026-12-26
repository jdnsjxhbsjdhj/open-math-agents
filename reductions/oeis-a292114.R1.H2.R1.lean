import OMAReductions.R_oeis_a292114_R1

/-!
A local leader cannot meet an earlier trajectory at the same or a later
depth on that trajectory before reaching its first prime. Use this and
comparison with even starts only to retain candidates. Within a dyadic
block the genuine leaders inject into the remaining time levels.
-/

-- Credit: @kumagi

namespace OMA.R_oeis_a292114_R1_H2_R1

open OMA.S_oeis_a292114 Filter Finset Function
open scoped Topology

/-- Density zero of blocks containing a surviving odd candidate. -/
def H1 : Prop := by
  classical
  exact
    let levels := fun j : ℕ =>
        ((Ico (2^j) (2^(j+1))).filter fun n : ℕ =>
          ¬ Even n ∧ 0 ≤ hittingTime n ∧
          (∀ k ∈ Ico (max 2 (n/2)) n, Even k → hittingTime k < hittingTime n) ∧
          (∀ k ∈ Ico (max 2 (n/2)) n, ∀ t u : ℕ, (t : ℤ) < hittingTime n → t ≤ u →
            step^[t] n ≠ step^[u] k)).image hittingTime
    Tendsto (fun m : ℕ =>
      (((Icc 1 m).filter fun j => (levels j).Nonempty).card : ℝ) / m) atTop (𝓝 0)

/-- Bounded mean square of the number of distinct surviving times,
without requiring a uniform bound for each individual block. -/
def H2 : Prop := by
  classical
  exact
    let levels := fun j : ℕ =>
        ((Ico (2^j) (2^(j+1))).filter fun n : ℕ =>
          ¬ Even n ∧ 0 ≤ hittingTime n ∧
          (∀ k ∈ Ico (max 2 (n/2)) n, Even k → hittingTime k < hittingTime n) ∧
          (∀ k ∈ Ico (max 2 (n/2)) n, ∀ t u : ℕ, (t : ℤ) < hittingTime n → t ≤ u →
            step^[t] n ≠ step^[u] k)).image hittingTime
    ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, (∑ j ∈ Icc 1 m, (levels j).card^2) ≤ C*m

theorem persists {k a b : ℕ} (ha : (step^[a] k).Prime) (le : a ≤ b) :
    (step^[b] k).Prime := by
  have fix : step (step^[a] k) = step^[a] k := by
    unfold step
    have hd := ha.divisors
    change (∑ d ∈ (step^[a] k).divisors, d) - 1 = step^[a] k
    rw [hd, sum_insert (by simpa using ha.ne_one.symm), sum_singleton]
    omega
  rw [← Nat.sub_add_cancel le, iterate_add_apply, iterate_fixed fix]
  exact ha

/-- A delay on the earlier orbit is allowed. The collision must occur
strictly before the first prime on the current orbit. -/
theorem separate {n k t u : ℕ} (earlier : hittingTime k < hittingTime n)
    (before : (t : ℤ) < hittingTime n) (delay : t ≤ u) :
    step^[t] n ≠ step^[u] k := by
  classical
  intro eq
  unfold hittingTime at earlier before
  split at before
  · rename_i hn
    rw [dif_pos hn] at earlier
    let a := Nat.find hn
    have ta : t < a := by exact_mod_cast before
    have reach : (step^[a-t+u] k).Prime := by
      rw [iterate_add_apply, ← eq, ← iterate_add_apply, Nat.sub_add_cancel ta.le]
      exact Nat.find_spec hn
    have hk : ∃ j : ℕ, (step^[j] k).Prime := ⟨_,reach⟩
    rw [dif_pos hk] at earlier
    have lt : Nat.find hk < a := by exact_mod_cast earlier
    by_cases h : Nat.find hk ≤ u
    · have prime := persists (Nat.find_spec hk) h
      rw [← eq] at prime
      exact Nat.find_min hn ta prime
    · have prime : (step^[Nat.find hk-u+t] n).Prime := by
        rw [iterate_add_apply, eq, ← iterate_add_apply, Nat.sub_add_cancel (by omega)]
        exact Nat.find_spec hk
      exact Nat.find_min hn (show Nat.find hk-u+t < a by omega) prime
  · omega

theorem within {i j : ℕ} (hi : 2 ≤ i) (lo : i < j)
    (same : Nat.log 2 i = Nat.log 2 j) : i ∈ Ico (max 2 (j/2)) j := by
  have a := Nat.pow_log_le_self 2 (show i ≠ 0 by omega)
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  rw [same] at a
  rw [pow_succ] at b
  exact mem_Ico.mpr ⟨by omega,lo⟩

open scoped Classical in
theorem energy (L : ℕ → Finset ℤ) (m : ℕ) :
    (∑ j ∈ Icc 1 m, (L j).card)^2 ≤
      ((Icc 1 m).filter fun j => (L j).Nonempty).card *
        ∑ j ∈ Icc 1 m, (L j).card^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (Icc 1 m)
    (fun j => if (L j).Nonempty then (1 : ℕ) else 0) (fun j => (L j).card)
  have aux (j : ℕ) : (if (L j).Nonempty then 1 else 0) * (L j).card = (L j).card := by
    by_cases hj : (L j).Nonempty
    · simp [hj]
    · simp [not_nonempty_iff_eq_empty.mp hj]
  simp only [aux, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), sum_boole,
    Nat.cast_id] at h
  exact h

theorem main : H1 → H2 → OMA.R_oeis_a292114_R1.H2 := by
  classical
  intro sparse moment
  let levels := fun j : ℕ =>
    ((Ico (2^j) (2^(j+1))).filter fun n : ℕ =>
      ¬ Even n ∧ 0 ≤ hittingTime n ∧
      (∀ k ∈ Ico (max 2 (n/2)) n, Even k → hittingTime k < hittingTime n) ∧
      (∀ k ∈ Ico (max 2 (n/2)) n, ∀ t u : ℕ, (t : ℤ) < hittingTime n → t ≤ u →
        step^[t] n ≠ step^[u] k)).image hittingTime
  let active := fun m : ℕ => ((Icc 1 m).filter fun j => (levels j).Nonempty).card
  let A := fun x : ℕ => (Icc 2 x).filter fun n => ¬ Even n ∧ 0 ≤ hittingTime n ∧
    ∀ k ∈ Ico (max 2 (n/2)) n, hittingTime k < hittingTime n
  have count (x : ℕ) : (A x).card ≤ ∑ j ∈ Icc 1 (Nat.log 2 x), (levels j).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn
      (fun n : ℕ => (⟨Nat.log 2 n, hittingTime n⟩ : Σ _ : ℕ, ℤ))
    · intro n hn
      obtain ⟨bounds,odd,pos,win⟩ := OMA.R_oeis_a292114_R1.filt.mp hn
      obtain ⟨lo,hi⟩ := mem_Icc.mp bounds
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.log_pos (by decide) lo,
        Nat.log_mono_right (b := 2) hi⟩, mem_image.mpr ⟨n, OMA.R_oeis_a292114_R1.filt.mpr ⟨?_,odd,pos,?_,?_⟩,rfl⟩⟩
      · exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (by omega),
          Nat.lt_pow_succ_log_self (by decide) n⟩
      · exact fun k hk _ => win k hk
      · exact fun k hk _ _ => separate (win k hk)
    · intro i hi j hj eq
      obtain ⟨same,he⟩ := Sigma.mk.inj eq
      have et : hittingTime i = hittingTime j := eq_of_heq he
      obtain ⟨bi,_,_,wi⟩ := OMA.R_oeis_a292114_R1.filt.mp hi
      obtain ⟨bj,_,_,wj⟩ := OMA.R_oeis_a292114_R1.filt.mp hj
      rcases lt_trichotomy i j with h|h|h
      · exact ((wj i (within (mem_Icc.mp bi).1 h same)).ne et).elim
      · exact h
      · exact ((wi j (within (mem_Icc.mp bj).1 h same.symm)).ne et.symm).elim
  change Tendsto (fun m : ℕ => (active m : ℝ) / m) atTop (𝓝 0) at sparse
  change ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, (∑ j ∈ Icc 1 m, (levels j).card^2) ≤ C*m at moment
  obtain ⟨C,bound⟩ := moment
  have logs : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (2^b)] with x hx
    exact Nat.le_log_of_pow_le (by decide) hx
  have upper : Tendsto (fun x : ℕ =>
      Real.sqrt ((active (Nat.log 2 x) : ℝ) / Nat.log 2 x * C)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, Real.sqrt_zero] using
      ((sparse.comp logs).mul_const (C : ℝ)).sqrt
  change Tendsto (fun x : ℕ => ((A x).card : ℝ) / Nat.log 2 x) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [logs.eventually bound, eventually_ge_atTop 2] with x bx hx
  let m := Nat.log 2 x
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hx
  have raw : (A x).card^2 ≤ active m * (C*m) :=
    (Nat.pow_le_pow_left (count x) 2).trans
      ((energy levels m).trans (Nat.mul_le_mul_left _ bx))
  have real : ((A x).card : ℝ)^2 ≤ (active m : ℝ) * (C*m : ℝ) := by exact_mod_cast raw
  change ((A x).card : ℝ) / m ≤ Real.sqrt ((active m : ℝ) / m * C)
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact real.trans_eq (by field_simp)

end OMA.R_oeis_a292114_R1_H2_R1
