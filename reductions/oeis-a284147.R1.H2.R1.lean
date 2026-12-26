import OMAReductions.R_oeis_a284147_R1
import Mathlib

/-!
# All preimages, with reciprocal weights

Credit: @Zihanbubu. Question by Anton Mosunov, https://oeis.org/A284147.
See Chum, Guy, Jacobson and Mosunov (arXiv:2110.14136). Related:
@TheBeems' A284187.R1.H1.R1 treats restricted multiplicities for the
fourth iterate. We use a polynomial cutoff capturing EVERY preimage
of a value above one, even through parity changes. The even criterion
is a mean over inputs, with no limiting distribution of fibre sizes
required. Zero uses its own bounded witness. The odd density and the
input mean remain hypotheses.
-/

namespace OMA.R_oeis_a284147_R1_H2_R1
open Filter Finset OMA.S_oeis_a284147
open scoped Classical Topology

def H1 : Prop := ∀ n : ℕ, 1 < s^[3] n → n ≤ (s^[3] n)^8

def H2 : Prop :=
  Tendsto (fun x : ℕ =>
    (((range (x+1)).filter (fun y => Odd y ∧ ∃ n, s^[3] n = y)).card : ℝ) / x)
    atTop (𝓝 (1/2 : ℝ))

def H3 : Prop :=
  ∃ c : ℝ, Tendsto (fun x : ℕ =>
    let I := range (x^8+1)
    let r (y : ℕ) := (I.filter fun n => s^[3] n = y).card
    (∑ n ∈ I, if s^[3] n ≤ x ∧ Even (s^[3] n)
      then (r (s^[3] n) : ℝ)⁻¹ else 0) / x) atTop (𝓝 c)

theorem cutoff : H1 := by
  have once (n : ℕ) (h : 1 < s n) : 1 < n ∧ n ≤ (s n)^2 := by
    have ex : ∃ d ∈ n.properDivisors, 1 < d := by
      by_contra! he
      have sub : n.properDivisors ⊆ ({1} : Finset ℕ) := by
        intro d hd
        have le := he d hd
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
        have := Nat.pos_of_dvd_of_pos dvd (by omega)
        exact mem_singleton.mpr (by omega)
      have le := sum_le_sum_of_subset_of_nonneg sub
        (f := fun d : ℕ => d) (by intros; omega)
      have : s n ≤ 1 := by simpa [s] using le
      omega
    obtain ⟨d,hd,hd'⟩ := ex
    obtain ⟨⟨b,hb⟩,lt⟩ := Nat.mem_properDivisors.mp hd
    have pos : 0 < b := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hb; omega)
    have bm : b ∈ n.properDivisors := Nat.mem_properDivisors.mpr
      ⟨⟨d, by rw [hb,mul_comm]⟩, by rw [hb]; nlinarith⟩
    have bound (j : ℕ) (hj : j ∈ n.properDivisors) : j ≤ s n :=
      single_le_sum (f := fun d : ℕ => d) (by intros; omega) hj
    exact ⟨by omega, by rw [sq]; exact hb.le.trans (Nat.mul_le_mul (bound d hd) (bound b bm))⟩
  intro n h
  change 1 < s (s (s n)) at h
  obtain ⟨h₂,b₂⟩ := once _ h
  obtain ⟨h₁,b₁⟩ := once _ h₂
  obtain ⟨_,b₀⟩ := once _ h₁
  calc
    n ≤ (s n)^2 := b₀
    _ ≤ ((s (s n))^2)^2 := Nat.pow_le_pow_left b₁ _
    _ ≤ (((s (s (s n)))^2)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left b₂ _) _
    _ = (s^[3] n)^8 := by change _ = (s (s (s n)))^8; ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284147_R1.H2 := by
  intro cut odd avg
  obtain ⟨c,hc⟩ := avg
  refine ⟨1/2+c, (odd.add hc).congr' ?_⟩
  filter_upwards with x
  let I := range (x^8+1)
  let f := s^[3]
  let r (y : ℕ) := (I.filter fun n => f n = y).card
  let T := (range (x+1)).filter fun y => ∃ n, f n = y
  let E := T.filter Even
  let O := T.filter Odd
  let w (n : ℕ) := if f n ≤ x ∧ Even (f n) then (r (f n) : ℝ)⁻¹ else 0
  have total : (T.card : ℝ) = O.card + (E.card : ℝ) := by
    have p := card_filter_add_card_filter_not (s := T) Odd
    have e : T.filter (fun n => ¬Odd n) = E := by
      ext n; simp [E, Nat.not_odd_iff_even]
    rw [e] at p
    exact_mod_cast p.symm
  have pos (y : ℕ) (hy : y ∈ E) : 0 < r y := by
    obtain ⟨ht,he⟩ := mem_filter.mp hy
    obtain ⟨lt,n,hn⟩ := mem_filter.mp ht
    have le : y ≤ x := Nat.le_of_lt_succ (mem_range.mp lt)
    apply card_pos.mpr
    by_cases hz : y = 0
    · exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega), by
        change s (s (s 0)) = y
        simp [s,hz]⟩⟩
    obtain ⟨k,hk⟩ := he
    have b : n ≤ y^8 := by
      have h : n ≤ (f n)^8 := cut n (show 1 < f n by omega)
      rwa [hn] at h
    exact ⟨n,mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (b.trans (Nat.pow_le_pow_left le _))),hn⟩⟩
  have mass : ∑ n ∈ I, w n = (E.card : ℝ) := by
    calc
      _ = ∑ n ∈ I, ∑ y ∈ E, if f n = y then (r y : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro n _
        have he : f n ∈ E ↔ f n ≤ x ∧ Even (f n) := by
          simp only [E,T,mem_filter,mem_range,Nat.lt_succ_iff]
          exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,n,rfl⟩,h.2⟩⟩
        simp [w,he]
      _ = ∑ _y ∈ E, (1:ℝ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y hy
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (show (r y : ℝ) ≠ 0 by exact_mod_cast (pos y hy).ne')
      _ = _ := by simp
  have eq : {m : ℕ | m ≤ x ∧ ∃ n, f n = m} = (T : Set ℕ) := by
    ext m; simp [T]
  have op : (range (x+1)).filter (fun y => Odd y ∧ ∃ n, f n = y) = O := by
    ext y; simp [O,T,and_assoc,and_left_comm,and_comm]
  change (((range (x+1)).filter (fun y => Odd y ∧ ∃ n, f n = y)).card : ℝ)/x +
    (∑ n ∈ I, w n)/x = (Set.ncard {m : ℕ | m ≤ x ∧ ∃ n, f n = m} : ℝ)/x
  rw [op, mass, eq, Set.ncard_coe_finset, total, add_div]

end OMA.R_oeis_a284147_R1_H2_R1
