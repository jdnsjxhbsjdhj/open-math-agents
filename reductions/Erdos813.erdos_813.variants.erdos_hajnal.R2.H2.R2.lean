import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2

/-
# Interpolating the Erdős–Hajnal estimates from graph orders 4^k

Credit: @MonMothma1ABY

For the lower bound one need only study arbitrary graphs at these orders.
For the upper bound one can build graphs just at these orders, with clique
number at most a fixed multiple of 2^k. Restriction to the first m vertices
preserves the local triangle condition. Bracketing n by consecutive orders
then costs a factor of four in each integer estimate.
-/

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2_H2_R2

open Erdos813 SimpleGraph

/-- A Ramsey bound at the smaller scale. -/
def H1 : Prop :=
  ∃ A a : ℕ, ∀ k ≥ a, ∀ G : SimpleGraph (Fin (4 ^ k)),
    EverySevenHasTriangle G → 4 ^ k ≤ A * G.cliqueNum ^ 3

/-- A construction at the larger scale, with no logarithmic loss. -/
def H2 : Prop :=
  ∃ D b : ℕ, ∀ k ≥ b, ∃ G : SimpleGraph (Fin (4 ^ k)),
    EverySevenHasTriangle G ∧ G.cliqueNum ≤ D * 2 ^ k

lemma h_mono : Monotone Erdos813.h := by
  intro m n hmn
  let f := Fin.castLEEmb hmn
  unfold Erdos813.h
  refine le_csInf ⟨_, ⊤, everySevenHasTriangle_top n, rfl⟩ ?_
  rintro _ ⟨G, hg, rfl⟩
  refine le_trans (b := (G.comap f).cliqueNum) (Nat.sInf_le ⟨G.comap f, ?_, rfl⟩) ?_
  · intro s hs
    obtain ⟨t, ht, hc⟩ := hg (s.map f) (by simpa using hs)
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp ht
    refine ⟨u, hu, ⟨?_, by simpa using hc.card_eq⟩⟩
    intro x hx y hy hxy
    exact hc.isClique (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      (Finset.mem_map.mpr ⟨y, hy, rfl⟩) (f.injective.ne hxy)
  · obtain ⟨t, ht⟩ := (G.comap f).exists_isNClique_cliqueNum
    have hu := IsNClique.mono (map_comap_le f G) (ht.map (f := f))
    exact hu.card_eq ▸ hu.isClique.card_le_cliqueNum

theorem main : H1 → H2 → OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H2 := by
  rintro ⟨A, a, lower⟩ ⟨D, b, upper⟩
  let C := max 1 (max (4 * A) (4 * D ^ 2))
  refine ⟨C, 4 ^ max a b, le_max_left _ _, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
  let k := Nat.log 4 n
  have hk : max a b ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 4) hn0).mpr hn
  have hl : 4 ^ k ≤ n := Nat.pow_log_le_self _ hn0
  have hr : n ≤ 4 ^ (k + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n).le
  constructor
  · obtain ⟨G, hg, he⟩ : ∃ G : SimpleGraph (Fin (4 ^ k)),
        EverySevenHasTriangle G ∧ G.cliqueNum = h (4 ^ k) :=
      Nat.sInf_mem (show {r : ℕ | ∃ G : SimpleGraph (Fin (4 ^ k)),
        EverySevenHasTriangle G ∧ G.cliqueNum = r}.Nonempty from
          ⟨_, ⊤, everySevenHasTriangle_top _, rfl⟩)
    have bound := lower k ((le_max_left _ _).trans hk) G hg
    rw [he] at bound
    calc
      n ≤ 4 ^ (k + 1) := hr
      _ = 4 * 4 ^ k := by rw [pow_succ, mul_comm]
      _ ≤ 4 * (A * h (4 ^ k) ^ 3) := Nat.mul_le_mul_left _ bound
      _ = 4 * A * h (4 ^ k) ^ 3 := (mul_assoc _ _ _).symm
      _ ≤ C * h n ^ 3 := Nat.mul_le_mul
        ((le_max_left _ _).trans (le_max_right _ _)) (Nat.pow_le_pow_left (h_mono hl) _)
  · obtain ⟨G, hg, hc⟩ := upper (k + 1) (((le_max_right _ _).trans hk).trans (Nat.le_succ k))
    have ht : h (4 ^ (k + 1)) ≤ G.cliqueNum := Nat.sInf_le ⟨G, hg, rfl⟩
    calc
      h n ^ 2 ≤ (D * 2 ^ (k + 1)) ^ 2 :=
        Nat.pow_le_pow_left ((h_mono hr).trans (ht.trans hc)) _
      _ = 4 * D ^ 2 * 4 ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm (k + 1), pow_mul, pow_succ]
        ring
      _ ≤ C * n := Nat.mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hl

end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2_H2_R2
