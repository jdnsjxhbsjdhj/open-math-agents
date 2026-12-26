import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1

open Filter Set

/-- Every sequence of finite sets has a limit along arbitrarily late
indices, in the sense of agreement on each prescribed finite prefix. -/
def H1 : Prop :=
  ∀ S : ℕ → Finset ℕ, ∃ A : Set ℕ, ∀ m : ℕ, ∃ k ≥ m,
    ∀ x ≤ m, x ∈ A ↔ x ∈ S k

lemma prefix_compactness : H1 := by
  intro S
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let A : Set ℕ := {x | {k | x ∈ S k} ∈ U}
  refine ⟨A, fun m => ?_⟩
  have hp : ∀ᶠ k in (U : Filter ℕ), ∀ x ∈ Iic m, x ∈ A ↔ x ∈ S k := by
    refine (eventually_all_finite (finite_Iic m)).2 fun x _ => ?_
    by_cases hx : x ∈ A
    · have he : ∀ᶠ k in (U : Filter ℕ), x ∈ S k := hx
      exact he.mono fun k hk => iff_of_true hx hk
    · have he : ∀ᶠ k in (U : Filter ℕ), x ∉ S k :=
        Ultrafilter.compl_mem_iff_notMem.mpr hx
      exact he.mono fun k hk => iff_of_false hx hk
  have hm : ∀ᶠ k in (U : Filter ℕ), m ≤ k :=
    (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)
  exact (hm.and hp).exists

/-- Open density obstruction. A fixed positive lower bound on normalized
dyadic prefix counts should force two distinct copies of one positive gap. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (C N : ℕ), 0 < C →
    (∀ n ≥ N, 2 ^ n < C * (A ∩ Iic (2 ^ n)).ncard ^ 2 * n) →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a < b ∧ a ≠ c ∧ b - a = d - c

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3.H1 := by
  intro compact gaps L R₀ _ _
  classical
  by_contra h
  push Not at h
  have bad := fun k : ℕ => h (2 * R₀ + L + k) (by omega)
  choose S _ hs hw fail using bad
  obtain ⟨A, ha⟩ := compact S
  have dense : ∀ n ≥ R₀ + L, 2 ^ n < 2 ^ L * (A ∩ Iic (2 ^ n)).ncard ^ 2 * n := by
    intro n hn
    obtain ⟨k, hk, he⟩ := ha (2 ^ n)
    have hnk : n ≤ k := Nat.lt_two_pow_self.le.trans hk
    let r := n - L
    have hr : r + L = n := Nat.sub_add_cancel (by omega)
    have hi : r ∈ Icc R₀ (2 * R₀ + L + k - L) := by
      simp only [mem_Icc, r]
      omega
    have hf := fail k r hi
    let T := A ∩ Iic (2 ^ n)
    have ht : T.Finite := (finite_Iic _).subset inter_subset_right
    have hb : ((S k : Set ℕ) ∩ {a : ℕ | a ≤ 2 ^ r}).ncard ≤ T.ncard := by
      apply ncard_le_ncard _ ht
      rintro x ⟨hx, hx'⟩
      have hxn : x ≤ 2 ^ n := le_trans hx' (Nat.pow_le_pow_right (by decide) (by omega : r ≤ n))
      exact ⟨(he x hxn).2 hx, hxn⟩
    have hu : ((S k : Set ℕ) ∩ {a : ℕ | 2 ^ r < a ∧ a ≤ 2 ^ (r + L)}).ncard ≤ T.ncard := by
      apply ncard_le_ncard _ ht
      rintro x ⟨hx, _, hx'⟩
      rw [hr] at hx'
      exact ⟨(he x hx').2 hx, hx'⟩
    change 2 ^ n < 2 ^ L * T.ncard ^ 2 * n
    by_cases small : T.ncard ^ 2 * r ≤ 512 * 2 ^ r
    · have hh := hf (le_trans (Nat.mul_le_mul_right r (Nat.pow_le_pow_left hb 2)) small)
      rw [hr] at hh
      apply lt_of_lt_of_le hh
      exact Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by rw [hr] at hu; exact hu) 2))
    · have hl : 2 ^ r < T.ncard ^ 2 * n := by
        have := Nat.mul_le_mul_left (T.ncard ^ 2) (show r ≤ n by omega)
        omega
      calc
        2 ^ n = 2 ^ L * 2 ^ r := by rw [← pow_add, Nat.add_comm L, hr]
        _ < 2 ^ L * (T.ncard ^ 2 * n) := Nat.mul_lt_mul_of_pos_left hl (by positivity)
        _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨a, ha', b, hb, c, hc, d, hd, hab, hac, heq⟩ :=
    gaps A (2 ^ L) (R₀ + L) (by positivity) dense
  obtain ⟨k, _, he⟩ := ha (a + b + c + d)
  have hsid := hs k b ((he b (by omega)).1 hb) d ((he d (by omega)).1 hd)
    c ((he c (by omega)).1 hc) a ((he a (by omega)).1 ha') (by omega)
  rcases hsid with hsid | hsid <;> omega

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1
