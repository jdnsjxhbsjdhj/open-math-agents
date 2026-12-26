import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R3

/-!
Count occupied sites in [1,rN]. The elementary step counts ordered tuples,
at most r! per occupied site in the absence of collisions. The open step
is a density threshold for forcing a collision, expressed entirely in
terms of the holes in the sumset. It applies to arbitrary input sets.
-/

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R3_H2_R1

open Filter Asymptotics Finset
open scoped Topology

open scoped Classical

/-- Elementary ordered representation count. -/
def H1 : Prop := ∀ N r : ℕ, 3 ≤ r → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
  ¬ (∃ m n : Multiset ℕ, m.card = r ∧ n.card = r ∧
    (∀ x ∈ m, x ∈ A) ∧ (∀ x ∈ n, x ∈ A) ∧ m.sum = n.sum ∧ m ≠ n) →
  A.card ^ r ≤ r.factorial * (((Icc 1 (r * N)).filter fun s => ∃ m : Multiset ℕ,
      m.card = r ∧ (∀ x ∈ m, x ∈ A) ∧ m.sum = s)).card

/-- If fewer than a proportion 1 - (1+d)/(r r!) of sites are holes,
some sum must have two different multiset representations. -/
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → ∀ d : ℝ, 0 < d → ∀ᶠ N : ℕ in atTop,
  ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    (r.factorial : ℝ) * ((Icc 1 (r * N) \ ((Icc 1 (r * N)).filter fun s => ∃ m : Multiset ℕ,
      m.card = r ∧ (∀ x ∈ m, x ∈ A) ∧ m.sum = s)).card : ℝ) <
      (r.factorial : ℝ) * (r * N : ℕ) - (1 + d) * N → (∃ m n : Multiset ℕ, m.card = r ∧ n.card = r ∧
    (∀ x ∈ m, x ∈ A) ∧ (∀ x ∈ n, x ∈ A) ∧ m.sum = n.sum ∧ m ≠ n)

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_variants_generalization_R3.H2 := by
  intro count force r hr
  have bound : ∀ d : ℝ, 0 < d → ∀ᶠ N : ℕ in atTop,
      (Erdos241.f N r : ℝ) ^ r ≤ (1 + d) * N := by
    intro d hd
    filter_upwards [force r hr d hd] with N h
    classical
    have hn : Erdos241.f N r ^ r ≤ ⌊(1 + d) * (N : ℝ)⌋₊ := by
      unfold Erdos241.f
      obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup
        ((Icc 1 N).powerset.filter (fun A =>
          ∀ m n : Multiset ℕ, m.card = r → n.card = r →
            (∀ x ∈ m, x ∈ A) → (∀ x ∈ n, x ∈ A) → m.sum = n.sum → m = n))
        (by
          refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
          intro m n hm hn sm sn _
          obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < m.card by omega)
          exact False.elim (notMem_empty x (sm x hx))) Finset.card
      rw [hmax]
      rw [mem_filter, mem_powerset] at hA
      have no : ¬ (∃ m n : Multiset ℕ, m.card = r ∧ n.card = r ∧
        (∀ x ∈ m, x ∈ A) ∧ (∀ x ∈ n, x ∈ A) ∧ m.sum = n.sum ∧ m ≠ n) := by
        rintro ⟨m, n, hm, hn, sm, sn, hs, hne⟩
        exact hne (hA.2 m n hm hn sm sn hs)
      apply le_trans (count N r hr A hA.1 no)
      apply Nat.le_floor
      have hs : ((Icc 1 (r * N)).filter fun s => ∃ m : Multiset ℕ,
      m.card = r ∧ (∀ x ∈ m, x ∈ A) ∧ m.sum = s) ⊆ Icc 1 (r * N) := by
        exact filter_subset _ _
      have eq := card_sdiff_add_card_eq_card hs
      rw [Nat.card_Icc, Nat.add_sub_cancel] at eq
      have ec := congrArg (fun k : ℕ => (r.factorial : ℝ) * k) eq
      have hh := le_of_not_gt (mt (h A hA.1) no)
      push_cast at ec hh ⊢
      linarith
    have hc := (Nat.cast_le (α := ℝ)).mpr hn
    rw [Nat.cast_pow] at hc
    exact hc.trans (Nat.floor_le (by positivity))
  let root := fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / r)
  let e := fun N : ℕ => max 0 ((Erdos241.f N r : ℝ) / root N - 1)
  have pos : ∀ N : ℕ, 1 ≤ N → 0 < root N := by
    intro N hN
    unfold root
    positivity
  refine ⟨e, (isLittleO_one_iff ℝ).2 ?_, ?_⟩
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun N => ha.trans_le (le_max_left _ _)
    · intro b hb
      have hp : 1 < (1 + b) ^ r := one_lt_pow₀ (by linarith) (by omega)
      filter_upwards [bound (((1 + b) ^ r - 1) / 2) (by linarith),
        eventually_ge_atTop 1] with N hN hn
      apply max_lt hb
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (pos N hn), add_comm b]
      apply lt_of_pow_lt_pow_left₀ r (by have := pos N hn; positivity)
      rw [mul_pow]
      have he : root N ^ r = (N : ℝ) := by
        unfold root
        rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity),
          Real.rpow_one]
      rw [he]
      exact hN.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  · filter_upwards [eventually_ge_atTop 1] with N hn
    apply (div_le_iff₀ (pos N hn)).mp
    have h : (Erdos241.f N r : ℝ) / root N - 1 ≤ e N := le_max_right _ _
    linarith

end OMA.R_Erdos241_erdos_241_variants_generalization_R3_H2_R1
