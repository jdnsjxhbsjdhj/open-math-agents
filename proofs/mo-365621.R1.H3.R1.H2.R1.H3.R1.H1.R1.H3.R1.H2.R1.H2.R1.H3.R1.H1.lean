import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1

open scoped BigOperators

private def fareyFinset (N : ℕ) : Finset ℚ :=
  (Finset.Icc 1 N).biUnion fun q =>
    ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)

private noncomputable def ramanujanOne (q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
    Real.cos (2 * Real.pi * (a : ℝ) / (q : ℝ))

private lemma coprime_div_eq_iff {a₁ q₁ a₂ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hc₁ : Nat.Coprime a₁ q₁) (hc₂ : Nat.Coprime a₂ q₂)
    (heq : (a₁ : ℚ) / (q₁ : ℚ) = (a₂ : ℚ) / (q₂ : ℚ)) :
    q₁ = q₂ ∧ a₁ = a₂ := by
  have hq₁_ne : (q₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : q₁ ≠ 0)
  have hq₂_ne : (q₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : q₂ ≠ 0)
  have hmul_q : (a₁ : ℚ) * (q₂ : ℚ) = (a₂ : ℚ) * (q₁ : ℚ) := by
    rwa [div_eq_div_iff hq₁_ne hq₂_ne] at heq
  have hmul : a₁ * q₂ = a₂ * q₁ := by exact_mod_cast hmul_q
  have hd₁ : q₁ ∣ q₂ := hc₁.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
  have hd₂ : q₂ ∣ q₁ := hc₂.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
  have hq : q₁ = q₂ := Nat.dvd_antisymm hd₁ hd₂
  subst hq
  have ha : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) hmul
  exact ⟨rfl, ha⟩

private lemma sum_farey_eq_double_sum (N : ℕ) :
    ∑ r ∈ fareyFinset N, Real.cos (2 * Real.pi * (r : ℝ)) =
      ∑ q ∈ Finset.Icc 1 N, ramanujanOne q := by
  unfold fareyFinset
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [Finset.sum_image]
    · unfold ramanujanOne
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      push_cast
      ring
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      exact (coprime_div_eq_iff hq1 hq1 ha₁.2 ha₂.2 heq).2
  · intro q₁ hq₁ q₂ hq₂ hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hq₁ hq₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_image, Finset.mem_filter] at hr₁ hr₂
    obtain ⟨a₁, ⟨_, hc₁⟩, rfl⟩ := hr₁
    obtain ⟨a₂, ⟨_, hc₂⟩, heq⟩ := hr₂
    exact hne (coprime_div_eq_iff hq₁.1 hq₂.1 hc₁ hc₂ heq.symm).1

private lemma sum_cos_Icc_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ a ∈ Finset.Icc 1 n, Real.cos (2 * Real.pi * (a : ℝ) / (n : ℝ)) =
      if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    simp [Real.cos_two_pi]
  · rw [if_neg hn1]
    have hn2 : 2 ≤ n := by omega
    have hn_ne_r : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn_ne_c : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨k, hk⟩ := hw1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (1 : ℂ) / (n : ℂ) = (k : ℂ) := by
        have hmul : (1 / (n : ℂ)) * (2 * Real.pi * Complex.I) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          calc (1 / (n : ℂ)) * (2 * Real.pi * Complex.I)
              = 2 * Real.pi * Complex.I / (n : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        exact mul_right_cancel₀ h2piI hmul
      have hkn_c : (k : ℂ) * (n : ℂ) = 1 := by
        rw [← hdiv]
        field_simp [hn_ne_c]
      have hkn_z : k * (n : ℤ) = 1 := by
        exact_mod_cast hkn_c
      have hdiv1 : (n : ℤ) ∣ 1 := ⟨k, by linarith⟩
      have hle1 : (n : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdiv1
      omega
    have hw_pow : w ^ n = 1 := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      have hmul : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp [hn_ne_c]
      rw [hmul, Complex.exp_two_pi_mul_I]
    have hgeom : ∑ a ∈ Finset.range n, w ^ a = 0 := by
      rw [geom_sum_eq hw_ne, hw_pow, sub_self, zero_div]
    have hsum_Icc : ∑ a ∈ Finset.Icc 1 n, w ^ a = 0 := by
      have hbij : ∑ a ∈ Finset.Icc 1 n, w ^ a = ∑ b ∈ Finset.range n, w ^ (b + 1) := by
        refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_Icc] at ha
          simp only [Finset.mem_range]
          omega
        · intro a₁ ha₁ a₂ ha₂ h
          simp only [Finset.mem_Icc] at ha₁ ha₂
          omega
        · intro b hb
          simp only [Finset.mem_range] at hb
          exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro a ha
          simp only [Finset.mem_Icc] at ha
          have hsub : a - 1 + 1 = a := by omega
          rw [hsub]
      rw [hbij]
      have hpull : ∑ b ∈ Finset.range n, w ^ (b + 1) = w * ∑ b ∈ Finset.range n, w ^ b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [pow_succ']
      rw [hpull, hgeom, mul_zero]
    have hre : (∑ a ∈ Finset.Icc 1 n, w ^ a).re = 0 := by
      rw [hsum_Icc, Complex.zero_re]
    rw [Complex.re_sum] at hre
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    have harg : (a : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
        (((2 * Real.pi * (a : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma sum_divisors_ramanujanOne (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ramanujanOne d =
      ∑ a ∈ Finset.Icc 1 n, Real.cos (2 * Real.pi * (a : ℝ) / (n : ℝ)) := by
  unfold ramanujanOne
  have hsig :
      ∑ d ∈ n.divisors,
          ∑ a ∈ (Finset.Icc 1 d).filter (fun a => Nat.Coprime a d),
            Real.cos (2 * Real.pi * (a : ℝ) / (d : ℝ)) =
        ∑ p ∈ n.divisors.sigma (fun d => (Finset.Icc 1 d).filter (fun a => Nat.Coprime a d)),
          Real.cos (2 * Real.pi * (p.2 : ℝ) / (p.1 : ℝ)) :=
    (Finset.sum_sigma n.divisors (fun d => (Finset.Icc 1 d).filter (fun a => Nat.Coprime a d))
      (fun p => Real.cos (2 * Real.pi * (p.2 : ℝ) / (p.1 : ℝ)))).symm
  rw [hsig]
  refine Finset.sum_bij (fun p _ => p.2 * (n / p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hdvd, hne⟩, ⟨⟨ha1, had⟩, _⟩⟩
    have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hdvd hn
    have hq_pos : 0 < n / p.1 := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd_pos
    have hmul_eq : p.1 * (n / p.1) = n := Nat.mul_div_cancel' hdvd
    rw [Finset.mem_Icc]
    refine ⟨Nat.mul_pos (by omega) hq_pos, ?_⟩
    calc p.2 * (n / p.1) ≤ p.1 * (n / p.1) := Nat.mul_le_mul_right _ had
      _ = n := hmul_eq
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hdvd₁, _⟩, ⟨⟨_, _⟩, hc₁⟩⟩
    rcases hp₂ with ⟨⟨hdvd₂, _⟩, ⟨⟨_, _⟩, hc₂⟩⟩
    have hd₁_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hdvd₁ hn
    have hd₂_pos : 0 < p₂.1 := Nat.pos_of_dvd_of_pos hdvd₂ hn
    have hmul₁ : p₁.1 * (n / p₁.1) = n := Nat.mul_div_cancel' hdvd₁
    have hmul₂ : p₂.1 * (n / p₂.1) = n := Nat.mul_div_cancel' hdvd₂
    have hcross_n : p₁.2 * p₂.1 * n = p₂.2 * p₁.1 * n := by
      calc p₁.2 * p₂.1 * n
          = p₁.2 * p₂.1 * (p₁.1 * (n / p₁.1)) := by rw [hmul₁]
        _ = (p₁.2 * (n / p₁.1)) * p₁.1 * p₂.1 := by ring
        _ = (p₂.2 * (n / p₂.1)) * p₁.1 * p₂.1 := by rw [heq]
        _ = p₂.2 * p₁.1 * (p₂.1 * (n / p₂.1)) := by ring
        _ = p₂.2 * p₁.1 * n := by rw [hmul₂]
    have hcross : p₁.2 * p₂.1 = p₂.2 * p₁.1 := Nat.eq_of_mul_eq_mul_right hn hcross_n
    have hd1 : p₁.1 ∣ p₂.1 := hc₁.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
    have hd2 : p₂.1 ∣ p₁.1 := hc₂.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hsnd : p₁.2 = p₂.2 := by
      rw [hfst] at hcross
      exact Nat.eq_of_mul_eq_mul_right hd₂_pos hcross
    cases p₁; cases p₂
    simp only at hfst hsnd
    subst hfst; subst hsnd; rfl
  · intro a ha
    rw [Finset.mem_Icc] at ha
    set g : ℕ := Nat.gcd a n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hn
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a n
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right a n
    set d : ℕ := n / g
    set a' : ℕ := a / g
    have hgd : g * d = n := Nat.mul_div_cancel' hg_dvd_n
    have hga : g * a' = a := Nat.mul_div_cancel' hg_dvd_a
    have hd_dvd_n : d ∣ n := ⟨g, by linarith⟩
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hg_dvd_n) hg_pos
    have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_a) hg_pos
    have ha'_le : a' ≤ d := Nat.div_le_div_right ha.2
    have hcop : Nat.Coprime a' d := Nat.coprime_div_gcd_div_gcd hg_pos
    refine ⟨⟨d, a'⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hd_dvd_n, by omega⟩, ⟨⟨ha'_pos, ha'_le⟩, hcop⟩⟩
    · have hnd : n / d = g := by
        calc n / d = (g * d) / d := by rw [hgd]
          _ = g := Nat.mul_div_cancel g hd_pos
      dsimp only
      rw [hnd, mul_comm, hga]
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hdvd : p.1 ∣ n := hp.1.1
    have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hdvd hn
    have hmul_r : (p.1 : ℝ) * ((n / p.1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hd_ne : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    congr 1
    push_cast
    field_simp [hd_ne, hn_ne]
    nlinarith

private lemma ramanujanOne_eq_moebius (q : ℕ) (hq : 0 < q) :
    ramanujanOne q = (ArithmeticFunction.moebius q : ℝ) := by
  have hsum : ∀ n > 0, ∑ d ∈ n.divisors, ramanujanOne d = if n = 1 then (1 : ℝ) else 0 := by
    intro n hn
    rw [sum_divisors_ramanujanOne n hn, sum_cos_Icc_eq n hn]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) q hq
  rw [← hinv]
  have hmem : (q, 1) ∈ q.divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one q, by omega⟩
  rw [Finset.sum_eq_single (q, 1)]
  · simp
  · intro x hx hne
    rw [Nat.mem_divisorsAntidiagonal] at hx
    by_cases hx2 : x.2 = 1
    · exfalso
      apply hne
      have hx1 : x.1 = q := by rw [hx2, mul_one] at hx; exact hx.1
      cases x
      simp only at hx1 hx2
      subst hx1; subst hx2; rfl
    · simp [hx2]
  · intro hnot
    exact absurd hmem hnot

private theorem solution_aux :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro N _hN
  change (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ)) =
    ∑ r ∈ fareyFinset N, Real.cos (2 * Real.pi * (r : ℝ))
  rw [sum_farey_eq_double_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq_pos : 0 < q := by
    have := (Finset.mem_Icc.mp hq).1
    omega
  exact (ramanujanOne_eq_moebius q hq_pos).symm

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1.solution_aux
