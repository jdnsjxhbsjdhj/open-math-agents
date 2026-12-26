import OMAStatements.S_mo_500007
import Mathlib

-- Credit: @bigdegenenergy

open ArithmeticFunction

namespace OMA.R_mo_500007_R1

private theorem class_summable {k : ℕ} (z : ZMod k) {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ ↦ vonMangoldt.residueClass z n / (n : ℝ) ^ x) :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (vonMangoldt.abscissaOfAbsConv_residueClass_le_one z).trans_lt (by exact_mod_cast hx)

private theorem mangoldt_series_summable {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ ↦ vonMangoldt n / (n : ℝ) ^ x) := by
  simpa only [vonMangoldt.residueClass, Subsingleton.elim _ (0 : ZMod 1),
    Set.ofPred_true, Set.indicator_univ] using class_summable (0 : ZMod 1) hx

private theorem term_le_at_one {k : ℕ} (z : ZMod k) {x : ℝ} (hx : 1 < x) (n : ℕ) :
    vonMangoldt.residueClass z n / (n : ℝ) ^ x ≤ vonMangoldt.residueClass z n / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  refine div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg z _) (mod_cast hn) ?_
  conv_lhs => rw [← Real.rpow_one (n : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.le

/-- A positive pole coefficient for the von Mangoldt series in each reduced class. -/
def H1 : Prop :=
  ∀ (k : ℕ) [NeZero k] (z : ZMod k), IsUnit z →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      c / (x - 1) - C ≤ ∑' n : ℕ, vonMangoldt.residueClass z n / (n : ℝ) ^ x

/-- For each base, the lower limit of the scaled Wieferich series at one is zero. -/
def H2 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ x ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (x - 1) * (∑' n : ℕ, {p : ℕ | p.Prime ∧ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.indicator
        (fun p ↦ vonMangoldt p / (p : ℝ) ^ x) n) ≤ ε

-- The higher prime powers and any finite set of non-Wieferich primes give bounded sums.
-- H2 then contradicts the positive pole coefficient in H1.
theorem main : H1 → H2 → type_of% @OMA.S_mo_500007.main := by
  classical
  intro h1 h2 a k b ha hk hb
  let : NeZero k := ⟨by omega⟩
  let z : ZMod k := b
  have hz : IsUnit z := (ZMod.isUnit_iff_coprime b k).mpr hb
  obtain ⟨c, hc, C, hC⟩ := h1 k z hz
  let good : Set ℕ := {p | p.Prime ∧ p % k = b % k ∧ ¬ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}
  by_contra h
  have hfinite : good.Finite := Set.not_infinite.mp h
  let goodTerms : ℕ → ℝ := good.indicator fun n ↦ vonMangoldt n / n
  have hgood : Summable goodTerms := by
    apply summable_of_hasFiniteSupport
    refine hfinite.subset ?_
    intro n hn
    by_contra hng
    exact hn (Set.indicator_of_notMem hng _)
  let rest (n : ℕ) : ℝ :=
    goodTerms n + (if n.Prime then 0 else vonMangoldt.residueClass z n) / n
  have hrest : Summable rest := hgood.add (vonMangoldt.summable_residueClass_non_primes_div z)
  have hgood_nonneg (n : ℕ) : 0 ≤ goodTerms n :=
    Set.indicator_apply_nonneg fun _ ↦ div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hrest_nonneg (n : ℕ) : 0 ≤ rest n := by
    dsimp only [rest]
    refine add_nonneg (hgood_nonneg n) (div_nonneg ?_ (Nat.cast_nonneg n))
    split_ifs
    · exact le_rfl
    · exact vonMangoldt.residueClass_nonneg z n
  let B := max (C + ∑' n, rest n) 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := min 1 (c / (2 * B))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨x, hx, hex⟩ := h2 a ha (c / 2) δ (by positivity) hδ
  have hx₁ : 0 < x - 1 := sub_pos.mpr hx.1
  have hx₂ : x ≤ 2 := by
    have hd : δ ≤ 1 := min_le_left _ _
    linarith [hx.2]
  let bad : Set ℕ := {p | p.Prime ∧ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}
  let badTerms := bad.indicator (fun n ↦ vonMangoldt n / (n : ℝ) ^ x)
  have hbad : Summable badTerms := (mangoldt_series_summable hx.1).indicator bad
  have hupper : (∑' n : ℕ, vonMangoldt.residueClass z n / (n : ℝ) ^ x) ≤
      (∑' n, rest n) + (∑' n, badTerms n) := by
    rw [← hrest.tsum_add hbad]
    refine (class_summable z hx.1).tsum_le_tsum (fun n ↦ ?_)
      (hrest.add hbad)
    have hbad_nonneg : 0 ≤ badTerms n :=
      Set.indicator_apply_nonneg fun _ ↦
        div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hzmod : ((n : ZMod k) = z) ↔ n % k = b % k :=
      ZMod.natCast_eq_natCast_iff' n b k
    by_cases hclass : (n : ZMod k) = z
    · have hmod := hzmod.mp hclass
      by_cases hp : n.Prime
      · by_cases hw : a ^ (n - 1) ≡ 1 [MOD n ^ 2]
        · have heq : vonMangoldt.residueClass z n / (n : ℝ) ^ x = badTerms n := by
            simp [vonMangoldt.residueClass, badTerms, bad, hclass, hp, hw]
          rw [heq]
          exact le_add_of_nonneg_left (hrest_nonneg n)
        · have hterm := term_le_at_one z hx.1 n
          have heq : vonMangoldt.residueClass z n / (n : ℝ) = rest n := by
            simp [rest, goodTerms, good, vonMangoldt.residueClass, hclass, hp, hmod, hw]
          rw [heq] at hterm
          exact hterm.trans (le_add_of_nonneg_right hbad_nonneg)
      · have heq : vonMangoldt.residueClass z n / (n : ℝ) ≤ rest n := by
          simpa only [rest, if_neg hp] using
            (le_add_of_nonneg_left (hgood_nonneg n) : vonMangoldt.residueClass z n / n ≤ _)
        exact (term_le_at_one z hx.1 n).trans (heq.trans (le_add_of_nonneg_right hbad_nonneg))
    · have hzero : vonMangoldt.residueClass z n = 0 := by
        simp [vonMangoldt.residueClass, hclass]
      rw [hzero, zero_div]
      exact add_nonneg (hrest_nonneg n) hbad_nonneg
  have htotal : c ≤ (x - 1) * ((C + ∑' n, rest n) + (∑' n, badTerms n)) := by
    rw [mul_comm (x - 1)]
    apply (div_le_iff₀ hx₁).mp
    linarith [hC x ⟨hx.1, hx₂⟩]
  have hsmall : (x - 1) * (C + ∑' n, rest n) < c / 2 := by
    have hxd : x - 1 < δ := by linarith [hx.2]
    calc
      _ ≤ (x - 1) * B := mul_le_mul_of_nonneg_left
        ((le_max_left _ 0).trans (le_add_of_nonneg_right zero_le_one)) hx₁.le
      _ < (c / (2 * B)) * B := mul_lt_mul_of_pos_right
        (hxd.trans_le (min_le_right _ _)) hB
      _ = c / 2 := by field_simp
  change (x - 1) * (∑' n, badTerms n) ≤ c / 2 at hex
  rw [mul_add] at htotal
  linarith

end OMA.R_mo_500007_R1
