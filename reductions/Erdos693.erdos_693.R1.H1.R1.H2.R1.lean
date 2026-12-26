import OMAReductions.R_Erdos693_erdos_693_R1_H1_R1

namespace OMA.R_Erdos693_erdos_693_R1_H1_R1_H2_R1

open Filter Finset

/-- A square lies in the reflected block close to the upper endpoint. -/
def H1 : Prop :=
  ∀ B x : ℕ, 3 ≤ B → B < x → 4*x ≤ B^2 →
    ∃ a : ℕ, 0 < a ∧ a^2 < x ∧ x ≤ a^2+B

theorem square_bound : H1 := by
  intro B x hB hx hnear
  let a := Nat.sqrt (x-1)
  have ha : a*a ≤ x-1 := Nat.sqrt_le _
  have hb : x-1 < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have hp : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    rw [this] at hb
    norm_num at hb
    omega
  have hs : 2*a < B := by
    by_contra! h
    nlinarith [Nat.mul_le_mul h h, show x-1+1 = x by omega]
  exact ⟨a, hp, by nlinarith [show x-1+1 = x by omega],
    by nlinarith [show x-1+1 = x by omega]⟩

/-- Away from the square, the mean increase in the remainders over the
divisor window is at most half the block length. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ B : ℕ,
    3 ≤ B ∧ B ≤ (Nat.log 3 n)^C ∧
    ∀ t : ℕ, 2*n*B ≤ B*t+B → B^2 < 4*(n^2-B*t) →
      2 * (∑ d ∈ Ioo n (2*n), (B*t+B) % d) ≤
        2 * (∑ d ∈ Ioo n (2*n), (B*t) % d) + (n-1)*B

theorem main : H1 → H2 → OMA.R_Erdos693_erdos_693_R1_H1_R1.H2 := by
  rintro hs ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 3] with n hn hn3
  obtain ⟨B, hB, hlog, hav⟩ := hn
  refine ⟨B, hB, hlog, ?_⟩
  intro t hlo hhi
  let m := B*t
  change (B+1)*(n+1) ≤ m at hlo
  change m+B ≤ n^2-1 at hhi
  have htop : m+B < n^2 := by omega
  have hbn : B < n := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right n h]
  by_cases hlow : m+B < 2*n*B
  · have bp : 0 < B := by omega
    have hl : n ≤ m/B := (Nat.le_div_iff_mul_le bp).2 (by nlinarith)
    have hu : B*(m/B+1) ≤ m+B := by nlinarith [Nat.mul_div_le m B]
    have hd : m/B+1 < 2*n := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_left B h]
    exact ⟨B, m/B+1, bp, hbn, by omega, by omega, Nat.lt_mul_div_succ m bp, hu⟩
  by_cases hnear : 4*(n^2-m) ≤ B^2
  · obtain ⟨a, ha, ha1, ha2⟩ := hs B (n^2-m) hB (by omega) hnear
    have han : a < n := by
      by_contra! h
      nlinarith [Nat.mul_le_mul h h, Nat.sub_le (n^2) m]
    have he : n-a+a = n := by omega
    have hid : (n-a)*(n+a)+a^2 = n^2 := by
      nlinarith [congrArg (fun z : ℕ => z*(n+a)) he]
    change ∃ q d : ℕ, 0 < q ∧ q < n ∧ n < d ∧ d ≤ 2*n-1 ∧ m < q*d ∧ q*d ≤ m+B
    exact ⟨n-a, n+a, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have havg := hav t (le_of_not_gt hlow) (lt_of_not_ge hnear)
  by_contra hnone
  have heq : ∀ d ∈ Ioo n (2*n), (m+B)%d = m%d+B := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Ioo.mp hd
    have dp : 0 < d := by omega
    have hq : (m+B)/d ≤ m/d := by
      by_contra! h
      let q := (m+B)/d
      have hprod : q*d ≤ m+B := Nat.div_mul_le_self _ _
      have hgt : m < q*d := by
        simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ m dp).trans_le
          (Nat.mul_le_mul_left d h)
      have hqn : q < n := by
        by_contra! h'
        nlinarith [Nat.mul_le_mul h' hd1.le]
      exact hnone ⟨q, d, lt_of_le_of_lt (Nat.zero_le _) h, hqn, hd1, by omega, hgt, hprod⟩
    have he := le_antisymm hq (Nat.div_le_div_right (Nat.le_add_right m B))
    have ht := Nat.mod_add_div (m+B) d
    rw [he] at ht
    have := Nat.mod_add_div m d
    omega
  change 2 * (∑ d ∈ Ioo n (2*n), (m+B)%d) ≤
    2 * (∑ d ∈ Ioo n (2*n), m%d) + (n-1)*B at havg
  rw [sum_congr rfl heq, sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Ioo,
    show 2*n-n-1 = n-1 by omega] at havg
  have : 0 < (n-1)*B := Nat.mul_pos (by omega) (by omega)
  omega

end OMA.R_Erdos693_erdos_693_R1_H1_R1_H2_R1
