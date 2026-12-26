import OMAReductions.R_Erdos470_erdos_470_parts_i_R3_H2_R1

namespace OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R1_H2_R1

open Finset ArithmeticFunction

/-- A prime extension adds one layer and scales all old sums by p. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 0 < n →
    sigma 1 (p*n) = p * sigma 1 n + ∑ d ∈ (n.divisors.filter (fun d => ¬ p ∣ d)), d ∧
    ((p*n).Pseudoperfect → ∃ a ∈ (n.properDivisors.powerset.image (fun t => ∑ d ∈ t, d)), ∃ b ∈ ((n.divisors.filter (fun d => ¬ p ∣ d)).powerset.image (fun t => ∑ d ∈ t, d)),
      p*a + b = p*n)

/-- Search below index four. The extra layer must cover the scaled shortfall
in total weight while missing every scaled deficit of an attainable proper sum. -/
def H2 : Prop :=
  ∃ p n : ℕ, p.Prime ∧ 0 < n ∧ sigma 1 n < 4*n ∧
    p * (4*n - sigma 1 n) ≤ ∑ d ∈ (n.divisors.filter (fun d => ¬ p ∣ d)), d ∧
    ∀ a ∈ (n.properDivisors.powerset.image (fun t => ∑ d ∈ t, d)), a ≤ n → p * (n-a) ∉ ((n.divisors.filter (fun d => ¬ p ∣ d)).powerset.image (fun t => ∑ d ∈ t, d))

theorem splitSum (p : ℕ) (s : Finset ℕ) :
    ∑ d ∈ s, d =
      p * ∑ d ∈ (s.filter (fun d => p ∣ d)).image (fun d => d / p), d +
      ∑ d ∈ s.filter (fun d => ¬ p ∣ d), d := by
  rw [sum_image, mul_sum]
  · conv => lhs; rw [← sum_filter_add_sum_filter_not s (fun d => p ∣ d) (fun d => d)]
    congr 1
    exact sum_congr rfl fun d hd => (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm
  · intro a ha b hb he
    change a / p = b / p at he
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))

theorem strip {p n d : ℕ} (hp : p.Prime) (hd : d ∣ p*n) (h : ¬ p ∣ d) :
    d ∣ n :=
  ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm.dvd_of_dvd_mul_left hd

theorem prime_extension : H1 := by
  intro p n hp hn
  have hpos := Nat.mul_pos hp.pos hn
  constructor
  · have hlow : (p*n).divisors.filter (fun d => ¬ p ∣ d) = (n.divisors.filter (fun d => ¬ p ∣ d)) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨strip hp h.1.1 h.2, hn.ne'⟩, h.2⟩,
        fun h => ⟨⟨dvd_mul_of_dvd_right h.1.1 p, hpos.ne'⟩, h.2⟩⟩
    have hhigh : ((p*n).divisors.filter (fun d => p ∣ d)).image (fun d => d / p) =
        n.divisors := by
      ext d
      simp only [mem_image, mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨x, ⟨⟨hx, _⟩, hd⟩, rfl⟩
        refine ⟨?_, hn.ne'⟩
        apply Nat.dvd_of_mul_dvd_mul_left hp.pos
        rwa [Nat.mul_div_cancel' hd]
      · rintro ⟨hd, _⟩
        exact ⟨p*d, ⟨⟨Nat.mul_dvd_mul_left p hd, hpos.ne'⟩, dvd_mul_right _ _⟩,
          Nat.mul_div_cancel_left d hp.pos⟩
    rw [sigma_one_apply, sigma_one_apply, splitSum p, hhigh, hlow]
  · rintro ⟨_, s, hs, he⟩
    refine ⟨_, mem_image.mpr ⟨(s.filter (fun d => p ∣ d)).image (fun d => d / p),
      mem_powerset.mpr ?_, rfl⟩, _, mem_image.mpr ⟨s.filter (fun d => ¬ p ∣ d),
      mem_powerset.mpr ?_, rfl⟩, (splitSum p s).symm.trans he⟩
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      obtain ⟨hx, hd⟩ := mem_filter.mp hx
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hs hx)
      apply Nat.mem_properDivisors.mpr
      constructor
      · apply Nat.dvd_of_mul_dvd_mul_left hp.pos
        rwa [Nat.mul_div_cancel' hd]
      · apply Nat.lt_of_mul_lt_mul_left (show p * (x / p) < p * n from ?_)
        rwa [Nat.mul_div_cancel' hd]
    · intro d hd
      obtain ⟨hx, hnd⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨strip hp (Nat.mem_properDivisors.mp (hs hx)).1 hnd, hn.ne'⟩, hnd⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R1.H2 := by
  rintro h ⟨p, n, hp, hn, hs, hw, hmiss⟩
  obtain ⟨he, hsplit⟩ := h p n hp hn
  have hpos := Nat.mul_pos hp.pos hn
  have h4 : 4*(p*n) ≤ sigma 1 (p*n) := by
    rw [Nat.mul_sub] at hw
    rw [he, show 4*(p*n) = p*(4*n) by ring]
    omega
  apply OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R1.odd_part_criterion.mpr
  refine ⟨p*n, ⟨Nat.abundant_iff_sum_divisors.mpr (by rw [← sigma_one_apply]; omega), ?_⟩, ?_⟩
  · intro hpp
    obtain ⟨a, ha, b, hb, hab⟩ := hsplit hpp
    have hle : a ≤ n := Nat.le_of_mul_le_mul_left (by omega : p*a ≤ p*n) hp.pos
    apply hmiss a ha hle
    rwa [Nat.mul_sub, show p*n - p*a = b by omega]
  · unfold Erdos470.AbundancyIndex
    rw [le_div_iff₀ (Nat.cast_pos.mpr hpos), ← sigma_one_apply]
    exact_mod_cast h4

end OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R1_H2_R1
