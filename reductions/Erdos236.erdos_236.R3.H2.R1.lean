import OMAReductions.R_Erdos236_erdos_236_R3

namespace OMA.R_Erdos236_erdos_236_R3_H2_R1

open Filter Finset

/-- In each block of D consecutive integers, every element except the
last contributes to at least one short-distance correlation. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (L D : ℕ), 0 < D → (∀ k ∈ S, k ≤ L) →
    S.card ≤ L / D + 1 + ∑ d ∈ range D, (S.filter fun k => k + (d + 1) ∈ S).card

theorem H1_proven : H1 := by
  intro S L D hD hL
  let U := (range D).biUnion (fun d => S.filter fun k => k + (d + 1) ∈ S)
  have inj : Set.InjOn (fun k : ℕ => k / D) ↑(S \ U) := by
    have step : ∀ a ∈ S \ U, ∀ b ∈ S \ U, a / D = b / D → b ≤ a := by
      intro a ha b hb he
      by_contra! hab
      have ea := Nat.mod_add_div a D
      have eb := Nat.mod_add_div b D
      rw [he] at ea
      have := Nat.mod_lt b hD
      apply (mem_sdiff.mp ha).2
      refine mem_biUnion.mpr ⟨b - a - 1, mem_range.mpr (by omega), ?_⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1, by
        rw [show a + (b - a - 1 + 1) = b by omega]
        exact (mem_sdiff.mp hb).1⟩
    intro a ha b hb he
    exact le_antisymm (step b hb a ha he.symm) (step a ha b hb he)
  have bound : (S \ U).card ≤ L / D + 1 := by
    rw [← card_image_of_injOn inj, ← card_range (L / D + 1)]
    apply card_le_card
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hL k (mem_sdiff.mp hk).1)))
  have hu : U.card ≤ ∑ d ∈ range D, (S.filter fun k => k + (d + 1) ∈ S).card := card_biUnion_le
  have hs : S ⊆ (S \ U) ∪ U := by
    intro k hk
    by_cases h : k ∈ U
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hk, h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add bound hu))

/-- For each fixed positive gap, bound simultaneous primality at two
exponents. The threshold may depend arbitrarily on the gap. -/
def H2 : Prop :=
  ∀ d A : ℕ, 0 < A → ∀ᶠ n : ℕ in atTop, ¬ (∀ p : ℕ, p.Prime → p ≤ Nat.log 2 (Nat.log 2 n + 1) / 4 →
    ∃ a : ℕ, (n : ZMod (Nat.minFac (2 ^ p - 1))) = (2 : ZMod (Nat.minFac (2 ^ p - 1))) ^ a) →
    A * ((range (Nat.log 2 n + 1)).filter fun k =>
      (n - 2 ^ k).Prime ∧ (n - 2 ^ (k + (d + 1))).Prime).card ≤ Nat.log 2 n

theorem main : H1 → H2 → OMA.R_Erdos236_erdos_236_R3.H2 := by
  intro packing corr C hC
  let D := 4 * C
  have hD : 0 < D := by unfold D; omega
  have ev := (eventually_all_finset (range D)).2
    (fun d _ => corr d (D * D) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨max N (2 ^ D), fun n hn hm => ?_⟩
  let L := Nat.log 2 n
  have hL : D ≤ L := Nat.le_log_of_pow_le (by decide) (le_of_max_le_right hn)
  let S := (range (L + 1)).filter fun k => (n - 2 ^ k).Prime
  have hp := packing S L D hD (fun k hk =>
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))
  have hb : D * D * (∑ d ∈ range D, (S.filter fun k => k + (d + 1) ∈ S).card) ≤ D * L := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _d ∈ range D, L := by
        apply sum_le_sum
        intro d hd
        refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
          (hN n (le_of_max_le_left hn) d hd hm)
        intro k hk
        obtain ⟨hk₁, hk₂⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨(mem_filter.mp hk₁).1, (mem_filter.mp hk₁).2,
          (mem_filter.mp hk₂).2⟩
      _ = D * L := by simp
  rw [mul_assoc] at hb
  have hs := Nat.le_of_mul_le_mul_left hb hD
  have ht := Nat.mul_le_mul_left D hp
  rw [mul_add, mul_add, mul_one] at ht
  have hd : D * (L / D) ≤ L := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  rw [OMA.R_Erdos236_erdos_236_R3.f_eq]
  change C * S.card ≤ L
  rw [show D * S.card = 4 * (C * S.card) by unfold D; ring] at ht
  omega

end OMA.R_Erdos236_erdos_236_R3_H2_R1
