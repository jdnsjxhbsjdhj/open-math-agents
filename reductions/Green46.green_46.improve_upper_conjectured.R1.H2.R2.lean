import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1

-- Reduction Green46.green_46.improve_upper_conjectured.R1.H2.R2
-- Credit: @Falcury

namespace OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R2

open Finset Green46

/- At stage m sieve [1,(4b)^n] by primes up to b^m. A block is dangerous if it
removes more than half of the survivors. Assign each newly
removed point to one prime witnessing its removal. These fibers are
disjoint and each occupies a single residue class. Cauchy forces their
second moment to be large. This avoids counting a point many times. -/

/-- Initial lower sieve. The cutoff here is at most the fourth root
of the interval length. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 4*m ≤ n →
    ∀ a : ℕ → ℕ,
    2^(n-m)*(b+1)^n ≤ ((Icc 1 ((4*b)^n)).filter (fun u =>
      ∀ p ≤ b^m, Nat.Prime p → ¬ u ≡ a p [MOD p])).card

/-- Absolute bound. An upper sieve on each progression together with
a prime count should give a saving of four powers of n here. We only
ask for three. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n < 4*(m+1) → m < n →
    ∀ a : ℕ → ℕ,
    let S := (Icc 1 ((4*b)^n)).filter (fun u =>
      ∀ p ≤ b^m, Nat.Prime p → ¬ u ≡ a p [MOD p])
    ∀ T : Finset ℕ, T ⊆ S → ∀ f : ℕ → ℕ,
      (∀ u ∈ T, (f u).Prime ∧ b^m < f u ∧ f u ≤ b^(m+1) ∧ u ≡ a (f u) [MOD f u]) →
      n^3 * (4 * (T.image f).card * (∑ p ∈ T.image f, (T.filter (fun u => f u = p)).card^2))
        ≤ ((4*b)^n)^2

/-- Relative bound only in the sparse regime, when fewer than the
expected order of points survive. The assignment on T can be
arbitrary, subject to prime range and a common residue in each fiber.
The factor is the number of primes actually used. -/
def H3 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n < 4*(m+1) → m < n →
    ∀ a : ℕ → ℕ,
    let S := (Icc 1 ((4*b)^n)).filter (fun u =>
      ∀ p ≤ b^m, Nat.Prime p → ¬ u ≡ a p [MOD p])
    2^(n-m)*(b+1)^n ≤ S.card →
    n^3 * S.card^2 ≤ ((4*b)^n)^2 →
    ∀ T : Finset ℕ, T ⊆ S → ∀ f : ℕ → ℕ,
      (∀ u ∈ T, (f u).Prime ∧ b^m < f u ∧ f u ≤ b^(m+1) ∧ u ≡ a (f u) [MOD f u]) →
      4 * (T.image f).card * (∑ p ∈ T.image f, (T.filter (fun u => f u = p)).card^2)
        ≤ S.card^2

lemma half (S T : Finset ℕ) (f : ℕ → ℕ)
    (h : 4 * (T.image f).card * (∑ p ∈ T.image f, (T.filter (fun u => f u = p)).card^2)
        ≤ S.card^2) : 2*T.card ≤ S.card := by
  let c := fun p => (T.filter (fun u => f u = p)).card
  have he : T.card = ∑ p ∈ T.image f, c p :=
    card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem f hi)
  have hc := sum_mul_sq_le_sq_mul_sq (T.image f) (fun _ => (1:ℕ)) c
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hc
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,he]
  apply le_trans (Nat.mul_le_mul_left _ hc)
  rw [← mul_assoc]
  exact h

lemma survive (small : H1) (dense : H2) (large : H3) (b : ℕ) (hb : 2 ≤ b) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ IsCoveredByResidues (b^n) ((4*b)^n) := by
  obtain ⟨N,hN⟩ := small b hb
  obtain ⟨L,hL⟩ := large b hb
  obtain ⟨D,hD⟩ := dense b hb
  refine ⟨max (max N L) D,?_⟩
  intro n hn cov
  obtain ⟨a,ha⟩ := cov
  let S := fun m : ℕ => (Icc 1 ((4*b)^n)).filter (fun u =>
    ∀ p ≤ b^m, Nat.Prime p → ¬ u ≡ a p [MOD p])
  have lower (m : ℕ) (hm : m ≤ n) : 2^(n-m)*(b+1)^n ≤ (S m).card := by
    induction m with
    | zero => exact hN n (by omega) 0 (by omega) a
    | succ m ih =>
      by_cases h : 4*(m+1) ≤ n
      · exact hN n (by omega) (m+1) h a
      have prev := ih (by omega)
      let T := S m \ S (m+1)
      have ex (u : ℕ) (hu : u ∈ T) :
          ∃ p : ℕ, p.Prime ∧ b^m < p ∧ p ≤ b^(m+1) ∧ u ≡ a p [MOD p] := by
        obtain ⟨hu₁,hu₂⟩ := mem_sdiff.mp hu
        obtain ⟨hi,hp⟩ := mem_filter.mp hu₁
        have fail : ¬ ∀ p ≤ b^(m+1), Nat.Prime p → ¬ u ≡ a p [MOD p] :=
          fun hv => hu₂ (mem_filter.mpr ⟨hi,hv⟩)
        push Not at fail
        obtain ⟨p,hle,hpr,he⟩ := fail
        exact ⟨p,hpr,lt_of_not_ge (fun hl => hp p hl hpr he),hle,he⟩
      choose! f hf using ex
      have ht : 2*T.card ≤ (S m).card := by
        apply half (S m) T f
        by_cases thin : n^3 * (S m).card^2 ≤ ((4*b)^n)^2
        · exact hL n (by omega) m (by omega) hm a prev thin T sdiff_subset f hf
        have abs := hD n (by omega) m (by omega) hm a T sdiff_subset f hf
        exact (lt_of_mul_lt_mul_left (abs.trans_lt (lt_of_not_ge thin)) (Nat.zero_le _)).le
      have diff : (S m).card - (S (m+1)).card ≤ T.card := le_card_sdiff _ _
      rw [show n-m = n-(m+1)+1 by omega, pow_succ, mul_right_comm] at prev
      omega
  have pos : 0 < (S n).card := lt_of_lt_of_le (by positivity) (lower n le_rfl)
  obtain ⟨u,hu⟩ := card_pos.mp pos
  obtain ⟨hi,hp⟩ := mem_filter.mp hu
  obtain ⟨p,h1,h2,h3⟩ := ha u hi
  exact hp p h1 h2 h3

lemma bridge (k b x n : ℕ) (hb : b = 2^(3*(k+1))) (hx : b^n ≤ x)
    (hn : 4*b ≤ 2^n) :
    (((4*b)^(n+1) : ℕ) : ℝ) ≤ (x:ℝ) ^ (1 + 1 / ((k:ℝ) + 1)) := by
  have hpos : 0 < b := by rw [hb]; positivity
  have base : (b:ℝ) ^ (1 + 1 / ((k:ℝ) + 1)) = 8*b := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, one_div]
    have he : (b:ℝ) = (8:ℝ)^(k+1) := by
      rw [hb,Nat.cast_pow,pow_mul]
      norm_num
    conv_lhs => rhs; rw [he, ← Nat.cast_add_one, Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
    ring
  have he : (4*b)^(n+1) ≤ (8*b)^n := by
    rw [pow_succ]
    apply le_trans (Nat.mul_le_mul_left _ hn)
    rw [← mul_pow]
    exact le_of_eq (by ring)
  calc
    _ ≤ ((8*b : ℕ) : ℝ)^n := by exact_mod_cast he
    _ = ((b:ℝ)^n) ^ (1 + 1 / ((k:ℝ)+1)) := by
      rw [← Real.rpow_natCast_mul (by positivity),mul_comm (n:ℝ),
        Real.rpow_mul_natCast (by positivity),base]
      push_cast
      rfl
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx) (by positivity)

theorem main : H1 → H2 → H3 → OMA.R_Green46_green_46_improve_upper_conjectured_R1.H2 := by
  intro small dense large k
  let b := 2^(3*(k+1))
  have hb : 2 ≤ b := by
    unfold b
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 3*(k+1))
  obtain ⟨N,hN⟩ := survive small dense large b hb
  refine ⟨b^(N+4*b),?_⟩
  intro x hx
  let n := Nat.log b x
  have hn : N+4*b ≤ n := Nat.le_log_of_pow_le (by omega) hx
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx' : x < b^(n+1) := Nat.lt_pow_succ_log_self (by omega) x
  have top : ¬ IsCoveredByResidues x ((4*b)^(n+1)) := by
    rintro ⟨a,ha⟩
    apply hN (n+1) (by omega)
    refine ⟨a, fun u hu => ?_⟩
    obtain ⟨p,hle,hpr,hc⟩ := ha u hu
    exact ⟨p,hle.trans hx'.le,hpr,hc⟩
  have le : sSup {y | IsCoveredByResidues x y} ≤ (4*b)^(n+1) := by
    apply csSup_le
    · exact ⟨0,fun _ => 0, by simp⟩
    intro y hy
    obtain ⟨a,ha⟩ := hy
    by_contra! h
    exact top ⟨a, fun u hu => ha u (Icc_subset_Icc_right h.le hu)⟩
  exact le_trans (Nat.cast_le.mpr le) (bridge k b x n rfl (Nat.pow_log_le_self b hpos.ne')
    (by have := Nat.lt_two_pow_self (n:=n); omega))

end OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R2

