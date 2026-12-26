import OMAReductions.R_oeis_a069056_R1_H2_R1
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction `.R2` of `oeis-a069056.R1.H2.R1.H1`

Distinct from `.R1` (which analyzes the maximal incoming prime `m ≥ 127` with a smooth/balanced
case split), this reduction:
1. Splits closure under `p^3 - 1 = (p - 1)(p^2 + p + 1)` into explicit closure under both
   `p - 1` and `p^2 + p + 1`.
2. Deterministically unrolls 20 verified prime-factor closure edges from `{2, 3, 7, 19}` to prove
   that any such closed finite prime set `P` must contain 24 explicit primes up to `3,348,577`,
   boosting the forced lower bounds to `24 ≤ P.card` and `3348577 ≤ max P`.
3. Reduces the negative global statement to a positive cyclotomic-escape statement at `M = max P`,
   split cleanly by `M % 3 ∈ {1, 2}` (`H1` and `H2`).
-/

namespace OMA.R_oeis_a069056_R1_H2_R1_H1_R2

/-- Positive cyclotomic escape at `M = max P` when `M ≡ 1 (mod 3)`. -/
def H1 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    ∀ M : ℕ, M ∈ P → (∀ p ∈ P, p ≤ M) → 3348577 ≤ M → 24 ≤ P.card →
    M % 3 = 1 →
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ P) →
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 → q ∈ P) →
    ∃ q : ℕ, q.Prime ∧ q ∣ M ^ 2 + M + 1 ∧ M < q

/-- Positive cyclotomic escape at `M = max P` when `M ≡ 2 (mod 3)`. -/
def H2 : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    ∀ M : ℕ, M ∈ P → (∀ p ∈ P, p ≤ M) → 3348577 ≤ M → 24 ≤ P.card →
    M % 3 = 2 →
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ P) →
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 → q ∈ P) →
    ∃ q : ℕ, q.Prime ∧ q ∣ M ^ 2 + M + 1 ∧ M < q

section

private lemma cube_sub_one (p : ℕ) (hp : 1 ≤ p) :
    p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
  cases p with
  | zero => omega
  | succ k =>
    have h1 : k * ((k + 1) ^ 2 + (k + 1) + 1) + 1 = (k + 1) ^ 3 := by ring
    simp only [Nat.add_sub_cancel]
    omega

private def checkWheel (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 || n % (d + 2) == 0 then false
    else checkWheel n (d + 6) fuel

private def isPrimeB (n fuel : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else checkWheel n 5 fuel

private lemma checkWheel_sound : ∀ (fuel d n : ℕ),
    checkWheel n d fuel = true →
    ∀ k : ℕ, d ≤ k → k * k ≤ n → (k % 6 = 1 ∨ k % 6 = 5) → d % 6 = 5 → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d n h; simp [checkWheel] at h
  | succ f ih =>
    intro d n h k hdk hksq hk6 hd6 hdvd
    unfold checkWheel at h
    split at h
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · split at h
      · exact Bool.noConfusion h
      · rename_i hle hnd
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnd
        have hkne1 : k ≠ d := by
          intro heq; subst heq
          exact hnd.1 (Nat.mod_eq_zero_of_dvd hdvd)
        have hkne2 : k ≠ d + 2 := by
          intro heq; subst heq
          exact hnd.2 (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 6) n h k (by omega) hksq hk6 (by omega) hdvd

private lemma isPrimeB_sound {n fuel : ℕ} (h : isPrimeB n fuel = true) : n.Prime := by
  unfold isPrimeB at h
  split at h
  · exact Bool.noConfusion h
  · split at h
    · rename_i h23
      simp only [Bool.or_eq_true, beq_iff_eq] at h23
      rcases h23 with rfl | rfl <;> decide
    · split at h
      · exact Bool.noConfusion h
      · rename_i hge2 hne23 hnd23
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne23 hnd23
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun k hk2 hklt hdvd => ?_⟩
        have hle_or : k * k ≤ n ∨ (n / k) * (n / k) ≤ n := by
          by_cases hkk : k * k ≤ n
          · exact Or.inl hkk
          · right
            have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd
            have hlt : n / k < k := by
              by_contra hge
              have : k * k ≤ k * (n / k) := Nat.mul_le_mul_left k (by omega)
              omega
            calc (n / k) * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ (by omega)
            _ = n := hmul
        have hdiv_small : ∃ m : ℕ, 2 ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
          rcases hle_or with hkk | hqq
          · exact ⟨k, hk2, hkk, hdvd⟩
          · refine ⟨n / k, ?_, hqq, Nat.div_dvd_of_dvd hdvd⟩
            have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd
            by_contra hlt2
            have hle1 : n / k ≤ 1 := by omega
            have : n ≤ k := by
              calc n = k * (n / k) := hmul.symm
              _ ≤ k * 1 := Nat.mul_le_mul_left k hle1
              _ = k := Nat.mul_one k
            omega
        obtain ⟨m, hm2, hmsq, hmdvd⟩ := hdiv_small
        have hm2_nd : ¬ 2 ∣ m := fun h2m =>
          hnd23.1 (Nat.mod_eq_zero_of_dvd (dvd_trans h2m hmdvd))
        have hm3_nd : ¬ 3 ∣ m := fun h3m =>
          hnd23.2 (Nat.mod_eq_zero_of_dvd (dvd_trans h3m hmdvd))
        exact checkWheel_sound fuel 5 n h m (by omega) hmsq (by omega) rfl hmdvd

set_option maxRecDepth 2000 in
private lemma prime_3348577 : Nat.Prime 3348577 :=
  isPrimeB_sound (fuel := 320) (by decide)

private def forced24 : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 43, 61, 67, 97, 127, 181, 313, 331, 631, 1009, 3169, 5419, 9181, 3348577}

end

theorem main : H1 → H2 → OMA.R_oeis_a069056_R1_H2_R1.H1 := by
  intro h1 h2 P hprime hsub hclosed
  have hclosed_sub : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ P := by
    intro p hp q hq hdvd
    have hp1 : 1 ≤ p := (hprime p hp).one_lt.le
    exact hclosed p hp q hq (cube_sub_one p hp1 ▸ dvd_mul_of_dvd_left hdvd _)
  have hclosed_cyc : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + p + 1 → q ∈ P := by
    intro p hp q hq hdvd
    have hp1 : 1 ≤ p := (hprime p hp).one_lt.le
    exact hclosed p hp q hq (cube_sub_one p hp1 ▸ dvd_mul_of_dvd_right hdvd _)
  have h2_mem : (2 : ℕ) ∈ P := hsub (by decide)
  have h3_mem : (3 : ℕ) ∈ P := hsub (by decide)
  have h7_mem : (7 : ℕ) ∈ P := hsub (by decide)
  have h19_mem : (19 : ℕ) ∈ P := hsub (by decide)
  have h13_mem : (13 : ℕ) ∈ P := hclosed_cyc 3 h3_mem 13 (by decide) (by decide)
  have h127_mem : (127 : ℕ) ∈ P := hclosed_cyc 19 h19_mem 127 (by decide) (by decide)
  have h61_mem : (61 : ℕ) ∈ P := hclosed_cyc 13 h13_mem 61 (by decide) (by decide)
  have h5419_mem : (5419 : ℕ) ∈ P := hclosed_cyc 127 h127_mem 5419 (isPrimeB_sound (fuel := 25) (by decide)) (by decide)
  have h5_mem : (5 : ℕ) ∈ P := hclosed_sub 61 h61_mem 5 (by decide) (by decide)
  have h97_mem : (97 : ℕ) ∈ P := hclosed_cyc 61 h61_mem 97 (by decide) (by decide)
  have h43_mem : (43 : ℕ) ∈ P := hclosed_sub 5419 h5419_mem 43 (by decide) (by decide)
  have h31_mem : (31 : ℕ) ∈ P := hclosed_cyc 5419 h5419_mem 31 (by decide) (by decide)
  have h313_mem : (313 : ℕ) ∈ P := hclosed_cyc 5419 h5419_mem 313 (isPrimeB_sound (fuel := 25) (by decide)) (by decide)
  have h1009_mem : (1009 : ℕ) ∈ P := hclosed_cyc 5419 h5419_mem 1009 (isPrimeB_sound (fuel := 25) (by decide)) (by decide)
  have h331_mem : (331 : ℕ) ∈ P := hclosed_cyc 31 h31_mem 331 (isPrimeB_sound (fuel := 25) (by decide)) (by decide)
  have h631_mem : (631 : ℕ) ∈ P := hclosed_cyc 43 h43_mem 631 (isPrimeB_sound (fuel := 25) (by decide)) (by decide)
  have h3169_mem : (3169 : ℕ) ∈ P := hclosed_cyc 97 h97_mem 3169 (isPrimeB_sound (fuel := 25) (by decide)) (by decide)
  have h181_mem : (181 : ℕ) ∈ P := hclosed_cyc 313 h313_mem 181 (isPrimeB_sound (fuel := 10) (by decide)) (by decide)
  have h37_mem : (37 : ℕ) ∈ P := hclosed_cyc 1009 h1009_mem 37 (by decide) (by decide)
  have h9181_mem : (9181 : ℕ) ∈ P := hclosed_cyc 1009 h1009_mem 9181 (isPrimeB_sound (fuel := 25) (by decide)) (by decide)
  have h67_mem : (67 : ℕ) ∈ P := hclosed_cyc 37 h37_mem 67 (by decide) (by decide)
  have h11_mem : (11 : ℕ) ∈ P := hclosed_sub 331 h331_mem 11 (by decide) (by decide)
  have h17_mem : (17 : ℕ) ∈ P := hclosed_sub 9181 h9181_mem 17 (by decide) (by decide)
  have h3348577_mem : (3348577 : ℕ) ∈ P :=
    hclosed_cyc 3169 h3169_mem 3348577 prime_3348577 (by decide)
  have hforced : forced24 ⊆ P := by
    intro x hx
    simp only [forced24, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : 24 ≤ P.card := by
    have h24 : forced24.card = 24 := by decide
    exact h24 ▸ Finset.card_le_card hforced
  have hne : P.Nonempty := ⟨2, h2_mem⟩
  let M := P.max' hne
  have hM_mem : M ∈ P := Finset.max'_mem P hne
  have hM_max : ∀ p ∈ P, p ≤ M := fun p hp => Finset.le_max' P p hp
  have hM_lb : 3348577 ≤ M := hM_max 3348577 h3348577_mem
  have hM_pr : M.Prime := hprime M hM_mem
  have hM3 : M % 3 = 1 ∨ M % 3 = 2 := by
    have hnd3 : M % 3 ≠ 0 := by
      intro h0
      rcases hM_pr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    omega
  rcases hM3 with hM1 | hM2
  · obtain ⟨q, hq, hqd, hlt⟩ := h1 P hprime M hM_mem hM_max hM_lb hcard hM1 hclosed_sub hclosed_cyc
    have hq_mem : q ∈ P := hclosed_cyc M hM_mem q hq hqd
    have hq_le : q ≤ M := hM_max q hq_mem
    omega
  · obtain ⟨q, hq, hqd, hlt⟩ := h2 P hprime M hM_mem hM_max hM_lb hcard hM2 hclosed_sub hclosed_cyc
    have hq_mem : q ∈ P := hclosed_cyc M hM_mem q hq hqd
    have hq_le : q ≤ M := hM_max q hq_mem
    omega

end OMA.R_oeis_a069056_R1_H2_R1_H1_R2
