import OMAReductions.R_oeis_a284156_R1
import Mathlib

/-!
# Even outputs of orphan seeds and mixed fibres

Credit: @Zihanbubu, https://oeis.org/A284156. Related computations:
Chum et al., arXiv:2110.14136. Adapts my inverse estimate for A284147.
Push seeds which have no aliquot predecessor through three steps.
Even when a seed has no predecessor, its output may also come from a
different seed that DOES have one. The overlap must be subtracted.
Both the coverage and the overlap below use finite polynomial boxes,
and neither asymptotic assumption is proved here.
-/

namespace OMA.R_oeis_a284156_R1_H2_R1
open Filter Finset OMA.S_oeis_a284156
open scoped Classical Topology

def H1 : Prop := ∀ n : ℕ, 1 < s n → 1 < n ∧ n ≤ (s n)^2

def H2 : Prop :=
  ∃ d : ℝ, Tendsto (fun x : ℕ =>
    (Set.ncard {m : ℕ | m ≤ x ∧ Even m ∧ 1 < m ∧
      ∃ n ≤ x^8, s^[3] n = m ∧ ∀ t ≤ x^16, s t ≠ n} : ℝ) / x) atTop (𝓝 d)

def H3 : Prop :=
  ∃ d : ℝ, Tendsto (fun x : ℕ =>
    (Set.ncard {m : ℕ | (m ≤ x ∧ Even m ∧ 1 < m ∧
      ∃ n ≤ x^8, s^[3] n = m ∧ ∀ t ≤ x^16, s t ≠ n) ∧
      ∃ t ≤ x^16, s^[3] (s t) = m} : ℝ) / x) atTop (𝓝 d)

theorem inverse : H1 := by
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
  exact once

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284156_R1.H2 := by
  intro inv covers mixed
  obtain ⟨a,ha⟩ := covers
  obtain ⟨b,hb⟩ := mixed
  refine ⟨a-b,(ha.sub hb).congr' ?_⟩
  filter_upwards with x
  let A := {m : ℕ | m ≤ x ∧ Even m ∧ 1 < m ∧
      ∃ n ≤ x^8, s^[3] n = m ∧ ∀ t ≤ x^16, s t ≠ n}
  let B := {m : ℕ | m ∈ A ∧ ∃ t ≤ x^16, s^[3] (s t) = m}
  let C := {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m}
  have box (n m : ℕ) (h : s^[3] n = m) (hm : 1 < m) (hx : m ≤ x) :
      1 < n ∧ n ≤ x^8 := by
    change s (s (s n)) = m at h
    obtain ⟨h₂,b₂⟩ := inv _ (show 1 < s (s (s n)) by omega)
    obtain ⟨h₁,b₁⟩ := inv _ h₂
    obtain ⟨h₀,b₀⟩ := inv _ h₁
    refine ⟨h₀,?_⟩
    calc
      n ≤ (s n)^2 := b₀
      _ ≤ ((s (s n))^2)^2 := Nat.pow_le_pow_left b₁ _
      _ ≤ (((s (s (s n)))^2)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left b₂ _) _
      _ = m^8 := by rw [h]; ring
      _ ≤ x^8 := Nat.pow_le_pow_left hx _
  have ac : A = C ∪ B := by
    ext m
    constructor
    · intro h
      by_cases hh : ∃ t, s^[4] t = m
      · obtain ⟨t,ht⟩ := hh
        obtain ⟨hs,le⟩ := box (s t) m ht h.2.2.1 h.1
        have bound : t ≤ x^16 := calc
          t ≤ (s t)^2 := (inv t hs).2
          _ ≤ (x^8)^2 := Nat.pow_le_pow_left le _
          _ = x^16 := by ring
        exact Or.inr ⟨h,t,bound,ht⟩
      · obtain ⟨n,_,hn,_⟩ := h.2.2.2
        exact Or.inl ⟨h.1,h.2.1,⟨n,hn⟩,hh⟩
    · rintro (⟨hx,he,⟨n,hn⟩,no⟩|h)
      · have nz : m ≠ 0 := by
          intro e
          exact no ⟨0,by change s (s (s (s 0))) = m; simp [s,e]⟩
        obtain ⟨k,hk⟩ := he
        have hm : 1 < m := by omega
        refine ⟨hx,⟨k,hk⟩,hm,n,(box n m hn hm hx).2,hn,?_⟩
        intro t _ ht
        exact no ⟨t,show s^[3] (s t) = m by rw [ht,hn]⟩
      · exact h.1
  have d : Disjoint C B := by
    apply Set.disjoint_left.mpr
    intro m h g
    obtain ⟨t,_,ht⟩ := g.2
    exact h.2.2.2 ⟨t,ht⟩
  have cf : C.Finite := (Set.finite_le_nat x).subset fun _ h => h.1
  have bf : B.Finite := (Set.finite_le_nat x).subset fun _ h => h.1.1
  change (A.ncard : ℝ)/x - (B.ncard : ℝ)/x = (C.ncard : ℝ)/x
  rw [ac, Set.ncard_union_eq d cf bf, Nat.cast_add, add_div,add_sub_cancel_right]

end OMA.R_oeis_a284156_R1_H2_R1
