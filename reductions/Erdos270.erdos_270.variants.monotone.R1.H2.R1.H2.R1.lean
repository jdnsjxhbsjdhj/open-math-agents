import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1_H2_R1

open Filter E270

/-- The analytic estimate obtained by telescoping the constant-length majorant. -/
def H1 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
    let g := fun i : ℕ => ((i+1).factorial : ℝ) / ((i+1+f (i+1)).factorial : ℝ)
    Summable g ∧ ∀ n : ℕ, 2 ≤ f (n+1) → (∑' i, g (n+i)) ≤
      ((n+1).factorial : ℝ) / (((f (n+1)-1 : ℕ) : ℝ)*((n+f (n+1)).factorial : ℝ))

/-- Exclude positive integer orbits of the local carry equation in the
smaller growth regime forced by the common factorial divisor. -/
def H2 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
    (∃ᶠ n in atTop, n < f n) →
    (∀ᶠ n in atTop, (n/2).factorial * ((f (n+1)-1)*(n+f (n+1)).factorial) ≤ (n+f n).factorial * (n+1).factorial ∧
      f (n+1) < f n+n ∧ 2*f n < n*(n-1)) →
    ∀ r : ℕ → ℕ, ¬ (∀ᶠ n in atTop, 0 < r n ∧ (n/2).factorial ∣ r n ∧
      r n * ((f (n+1)-1)*(n+f (n+1)).factorial) ≤ (n+f n).factorial * (n+1).factorial ∧
      r n * (n+1+f (n+1)).factorial = (n+f n).factorial * ((n+1).factorial + r (n+1)))

theorem block (u k v : ℕ) (h : u+k ≤ v) :
    u.factorial * k.factorial ∣ v.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial h)
  rw [← Nat.factorial_mul_ascFactorial u k]
  exact Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_ascFactorial _ _)

theorem common (f : ℕ → ℕ) (hm : Monotone f) (n : ℕ) :
    (n/2).factorial ∣ ∑ i ∈ Finset.range n, (i+1).factorial *
      ((n+f n).factorial / (i+1+f (i+1)).factorial) := by
  apply Finset.dvd_sum
  intro i hi
  by_cases h : n/2 ≤ i+1
  · exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial h) _
  apply dvd_mul_of_dvd_right
  have hf := hm (show i+1 ≤ n by omega)
  obtain ⟨c,hc⟩ := block (i+1+f (i+1)) (n/2) (n+f n) (by omega)
  rw [hc, mul_assoc, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  exact dvd_mul_right _ _

theorem main : H1 → H2 → OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1.H2 := by
  let D (f : ℕ → ℕ) (n : ℕ) : ℕ := (n + f n).factorial
  let B (f : ℕ → ℕ) (n : ℕ) : ℕ := (f (n+1)-1)*(n+f (n+1)).factorial

  intro h1 h2 f hm hf hfast hslow
  obtain ⟨hs,ht⟩ := h1 f hm hf
  apply (arithmetic_iff f hm hs
    (OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1.prefix_upper h1 f hm hf)).mp
  let g := fun i : ℕ => ((i+1).factorial : ℝ) / ((i+1+f (i+1)).factorial : ℝ)
  let s := fun n : ℕ => ∑ i ∈ Finset.range n, g i
  let x := Erdos270.series f
  have hx : x = ∑' i, g i := series_eq f
  have hg (i : ℕ) : 0 < g i := by dsimp [g]; positivity
  by_contra hr
  obtain ⟨a,b,hb,hab⟩ := rational_denom (show 0 ≤ x by
    rw [hx]; exact tsum_nonneg fun i => (hg i).le) hr
  let P := fun n : ℕ => ∑ i ∈ Finset.range n, (i+1).factorial * (D f n / D f (i+1))
  let r := fun n : ℕ => D f n / b * a - P n
  have carry (n : ℕ) (hn : b+b ≤ n) :
      0 < r n ∧ (n/2).factorial ∣ r n ∧ (r n : ℝ) = D f n * (x - s n) := by
    obtain ⟨c,hc⟩ := block b (n/2) (n+f n) (by omega)
    obtain ⟨d,hd⟩ := Nat.dvd_factorial hb (le_refl b)
    have he : D f n = b * (d * ((n/2).factorial * c)) := by
      unfold D
      rw [hc, hd]; ring
    have hq : D f n / b = d * ((n/2).factorial * c) := by
      rw [he, Nat.mul_div_cancel_left _ hb]
    have hscale : (D f n : ℝ) * x = ((D f n / b * a : ℕ) : ℝ) := by
      rw [hq, he, show x = (a : ℝ)/b from hab]
      push_cast
      field_simp
    have hp : (D f n : ℝ) * s n = P n := scaled_prefix f hm n
    have hlt : s n < x := by rw [hx]; exact prefix_lt g hs hg n
    have hdpos : 0 < (D f n : ℝ) := by unfold D; positivity
    have hl := mul_lt_mul_of_pos_left hlt hdpos
    rw [hp, hscale] at hl
    have hl' : P n < D f n / b * a := by exact_mod_cast hl
    refine ⟨Nat.sub_pos_of_lt hl', Nat.dvd_sub ?_ (common f hm n), ?_⟩
    · rw [hq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    · unfold r
      rw [Nat.cast_sub hl'.le, mul_sub, hp, hscale]
  have horbit : ∀ᶠ n in atTop, 0 < r n ∧ (n/2).factorial ∣ r n ∧
      r n * B f n ≤ D f n * (n+1).factorial ∧
      r n * D f (n+1) = D f n * ((n+1).factorial + r (n+1)) := by
    filter_upwards [eventually_ge_atTop (b+b), tendsto_atTop.mp hf 2] with n hn hk
    obtain ⟨hp,hd,he⟩ := carry n hn
    have he' := (carry (n+1) (by omega)).2.2
    refine ⟨hp,hd,?_,?_⟩
    · have hk' : 2 ≤ f (n+1) := hk.trans (hm (Nat.le_succ n))
      have hB : 0 < (B f n : ℝ) := by
        exact_mod_cast Nat.mul_pos (show 0 < f (n+1)-1 by omega) (Nat.factorial_pos (n+f (n+1)))
      have hu : x - s n ≤ ((n+1).factorial : ℝ) / B f n := by
        rw [hx, sum_split g hs n]
        change s n + _ - s n ≤ _
        unfold B
        rw [add_sub_cancel_left, Nat.cast_mul]
        exact ht n hk'
      have hv := mul_le_mul_of_nonneg_left ((le_div_iff₀ hB).mp hu)
        (Nat.cast_nonneg (α := ℝ) (D f n))
      rw [← mul_assoc, ← he] at hv
      exact_mod_cast hv
    · have hstep : s (n+1) = s n + ((n+1).factorial : ℝ) / D f (n+1) :=
        Finset.sum_range_succ g n
      have hpos : 0 < (D f (n+1) : ℝ) := by unfold D; positivity
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, he, he', hstep]
      field_simp
      <;> ring
  apply h2 f hm hf hfast _ r horbit
  filter_upwards [hslow,horbit] with n h o
  exact ⟨le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd o.1 o.2.1)) o.2.2.1, h.2⟩

end OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1_H2_R1
