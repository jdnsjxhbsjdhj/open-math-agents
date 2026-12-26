import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the noncyclic subgroup asymptotic `log2 D(n) ~ n^2 / 16` into four modular pieces:
* `H1`: Elementary lower bound for noncyclic subgroups for `n >= 8` via elementary abelian 2-groups.
* `H2`: Roney-Dougal and Tracey Theorem 3 upper bound on nilpotent subgroups of `S_n`.
* `H3`: Nilpotent-to-solvable counting transfer with `2^(kappa * n * sqrt n)` overhead.
* `H4`: Solvable-to-all subgroup transfer with `2^(epsilon * n^2)` overhead.
-/

open Filter Asymptotics

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1

private theorem sq_le_ab (n : ℕ) : n ^ 2 ≤ 16 * ((n / 4) * (n / 2 - n / 4)) + 8 * n := by
  have hb : n / 4 ≤ n / 2 - n / 4 := by omega
  have hn : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hab : (n / 4) * (n / 4) ≤ (n / 4) * (n / 2 - n / 4) := Nat.mul_le_mul_left _ hb
  set q := n / 4
  set r := n % 4
  have hr2 : r * r ≤ 3 * r := Nat.mul_le_mul_right _ (by omega)
  have hqr : q * r ≤ 3 * q := by
    have : r ≤ 3 := by omega
    calc q * r ≤ q * 3 := Nat.mul_le_mul_left _ this
      _ = 3 * q := by ring
  have key : n ^ 2 ≤ 16 * (q * q) + 8 * n := by
    rw [hn]
    ring_nf
    nlinarith
  calc n ^ 2 ≤ 16 * (q * q) + 8 * n := key
    _ ≤ 16 * (q * (n / 2 - q)) + 8 * n := by
        have := Nat.mul_le_mul_left 16 hab
        omega

private theorem logb_two_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

private theorem logb_two_le_four_sqrt (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt n) = Real.log n / 2 := Real.log_sqrt hn0.le
  have h3 : Real.log n ≤ 2 * Real.sqrt n := by linarith
  have h4 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h5 : 0 < Real.log 2 := by linarith
  unfold Real.logb
  rw [div_le_iff₀ h5]
  nlinarith

private theorem mono_g (γ : ℝ) (hγ : 0 ≤ γ) :
    Monotone (fun n : ℕ => γ * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  intro m n hmn
  simp only
  rcases Nat.eq_zero_or_pos m with rfl | h
  · have := logb_two_natCast_nonneg n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast h
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hl : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hm0 hmn'
    have hl0 := logb_two_natCast_nonneg m
    have h1 : γ * (m : ℝ) ≤ γ * n := mul_le_mul_of_nonneg_left hmn' hγ
    have h2 : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ (Nat.cast_nonneg n)
    exact mul_le_mul h1 hl hl0 h2

private theorem noncyclic_le_f (n : ℕ) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCyclic H} ≤ Erdos1162.f n :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Elementary lower bound on noncyclic subgroups of `S_n` for `n >= 8`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    2 ^ ((n / 4) * (n / 2 - n / 4)) ≤
      Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCyclic H}

/-- Upper bound on nilpotent subgroups of `S_n` (Roney-Dougal and Tracey, Theorem 3). -/
def H2 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ n : ℕ,
    (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ))

/-- Transfer from a nilpotent subgroup bound to a solvable subgroup bound. -/
def H3 : Prop :=
  ∃ κ : ℝ, 0 ≤ κ ∧ ∀ g : ℕ → ℝ, Monotone g →
    (∀ n : ℕ, (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
    ∀ n : ℕ, (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable H} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + κ * ((n : ℝ) * Real.sqrt (n : ℝ)))

/-- Asymptotic transfer from solvable subgroups to all subgroups of `S_n`. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Erdos1162.f n : ℝ) ≤
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable H} : ℝ) *
        (2 : ℝ) ^ (ε * (n : ℝ) ^ 2)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2.H2 := by
  rintro h1 ⟨γ, hγ0, hγ⟩ ⟨κ, hκ0, hκ⟩ h4
  have hsolv := hκ (fun n : ℕ => γ * (n : ℝ) * Real.logb 2 (n : ℝ)) (mono_g γ hγ0) hγ
  unfold OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2.H2
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro c hc
  have hK0 : 0 ≤ 4 * γ + κ := by positivity
  have hup4 := h4 (c / 32) (by positivity)
  let N1 : ℕ := max 8 (max ⌈8 / c⌉₊ (⌈((4 * γ + κ) / (c / 32)) ^ 2⌉₊ + 1))
  filter_upwards [hup4, eventually_ge_atTop N1] with n h4n hn
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn
  have hnc : ⌈8 / c⌉₊ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnK : ⌈((4 * γ + κ) / (c / 32)) ^ 2⌉₊ + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0
  set D : ℕ := Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // ¬ IsCyclic H}
  set m : ℕ := (n / 4) * (n / 2 - n / 4)
  have hD_ge : 2 ^ m ≤ D := h1 n hn8
  have hD_pos_nat : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hpow : (2 : ℝ) ^ (m : ℝ) ≤ (D : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hD_ge
  have hlow : (m : ℝ) ≤ Real.logb 2 (D : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num) hD_pos).mpr hpow
  have hsq : (n : ℝ) ^ 2 ≤ 16 * (m : ℝ) + 8 * (n : ℝ) := by exact_mod_cast sq_le_ab n
  have hn8c : 8 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  have h8 : 8 * (n : ℝ) ≤ c * (n : ℝ) ^ 2 := by
    have : 8 ≤ c * n := by
      rw [div_le_iff₀ hc] at hn8c
      linarith
    nlinarith
  have hDf : (D : ℝ) ≤ (Erdos1162.f n : ℝ) := by exact_mod_cast noncyclic_le_f n
  have hD_hi : (D : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ) +
        κ * ((n : ℝ) * Real.sqrt (n : ℝ)) + (c / 32) * (n : ℝ) ^ 2) := by
    calc (D : ℝ) ≤ (Erdos1162.f n : ℝ) := hDf
      _ ≤ (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable H} : ℝ) *
            (2 : ℝ) ^ ((c / 32) * (n : ℝ) ^ 2) := h4n
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ) +
            κ * ((n : ℝ) * Real.sqrt (n : ℝ))) *
            (2 : ℝ) ^ ((c / 32) * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (hsolv n) (by positivity)
      _ = _ := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
  have hlog_hi : Real.logb 2 (D : ℝ) ≤
      (n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ) +
        κ * ((n : ℝ) * Real.sqrt (n : ℝ)) + (c / 32) * (n : ℝ) ^ 2 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hD_pos hD_hi
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hceil : ((4 * γ + κ) / (c / 32)) ^ 2 ≤ (n : ℝ) := by
    have h1' : ((4 * γ + κ) / (c / 32)) ^ 2 ≤ (⌈((4 * γ + κ) / (c / 32)) ^ 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2' : ((⌈((4 * γ + κ) / (c / 32)) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hnK
    push_cast at h2'
    linarith
  have hKs : (4 * γ + κ) / (c / 32) ≤ Real.sqrt n := by
    have h1' : Real.sqrt (((4 * γ + κ) / (c / 32)) ^ 2) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt hceil
    rw [Real.sqrt_sq (div_nonneg hK0 (by positivity))] at h1'
    exact h1'
  have hK : 4 * γ + κ ≤ (c / 32) * Real.sqrt n := by
    rw [div_le_iff₀ (show (0 : ℝ) < c / 32 by positivity)] at hKs
    linarith
  have hL : Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt n := logb_two_le_four_sqrt n hn1
  have hns : 0 ≤ (n : ℝ) * Real.sqrt n := mul_nonneg hn0 hs0
  have t1 : γ * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ 4 * γ * ((n : ℝ) * Real.sqrt n) := by
    have := mul_le_mul_of_nonneg_left hL (mul_nonneg hγ0 hn0)
    linarith
  have t2 : (4 * γ + κ) * ((n : ℝ) * Real.sqrt n) ≤ (c / 32) * (n : ℝ) ^ 2 := by
    have h1' := mul_le_mul_of_nonneg_right hK hns
    have h2' : (c / 32) * Real.sqrt n * ((n : ℝ) * Real.sqrt n) = (c / 32) * (n : ℝ) ^ 2 := by
      calc (c / 32) * Real.sqrt n * ((n : ℝ) * Real.sqrt n)
          = (c / 32) * (n : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
        _ = (c / 32) * (n : ℝ) ^ 2 := by rw [hss]; ring
    linarith
  simp only [Pi.sub_apply]
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 16), Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1
