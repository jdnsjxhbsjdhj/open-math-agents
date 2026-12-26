import OMAReductions.R_Erdos644_erdos_644_parts_ii_R2

namespace OMA.R_Erdos644_erdos_644_parts_ii_R2_H2_R1

open Filter Asymptotics
open scoped Topology

/-- Complete k-sets on k + floor(k/q) vertices suffice, since any q of
them have a common vertex when k is positive. -/
def H1 : Prop :=
  ∀ q : ℕ, 4 ≤ q → ∀ k : ℕ, (k : ℝ) ≤ q * ((Hypergraph.subfamilyTransversalBound k q 2).toNat : ℝ)

/-- Padding each edge with private vertices preserves transversal number. -/
def H2 : Prop :=
  ∀ q : ℕ, 4 ≤ q → ∀ k l : ℕ, 0 < k → k ≤ l → ((Hypergraph.subfamilyTransversalBound k q 2).toNat : ℝ) ≤ ((Hypergraph.subfamilyTransversalBound l q 2).toNat : ℝ)

/-- Replicate a sufficiently large example at integral multiples of its
edge size, allowing a fixed loss in density. The threshold for the
multiplier may depend on the original example's size. -/
def H3 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    (∃ c : ℝ, 0 < c ∧ (fun k : ℕ ↦ ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ)) ~[atTop] (fun k : ℕ ↦ c * k)) →
    ∀ a b : ℝ, 0 < a → a < b →
    ∀ᶠ n : ℕ in atTop, b * n ≤ ((Hypergraph.subfamilyTransversalBound n (r + 1) 2).toNat : ℝ) →
      ∀ᶠ m : ℕ in atTop, a * (↑m * ↑n : ℝ) ≤ ((Hypergraph.subfamilyTransversalBound (m * n) (r + 1) 2).toNat : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos644_erdos_644_parts_ii_R2.H2 := by
  intro lower pad replicate r hr ih
  let q := r + 1
  have hq : 4 ≤ q := by unfold q; omega
  let f := fun j k : ℕ ↦ ((Hypergraph.subfamilyTransversalBound k j 2).toNat : ℝ)
  let u : ℕ → ℝ := fun k ↦ f q k / k
  have upper : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨2, eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩⟩
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k)).2
    have h := ENat.toNat_le_toNat (Erdos644.erdos_644.variants.elementary_upper_bound
      k q (by omega)) (ENat.natCast_lt_top (2 * k)).ne
    simp only [ENat.toNat_coe] at h
    unfold f
    exact_mod_cast h
  have below : ∀ᶠ k in atTop, (1 : ℝ) / q ≤ u k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < q) (by positivity : (0 : ℝ) < k)).2
    simpa [mul_comm] using lower q hq k
  let c := liminf u atTop
  have hc : 0 < c := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / q)
    (le_liminf_of_le upper.isCoboundedUnder_ge below)
  have conv : Tendsto u atTop (𝓝 c) := by
    refine tendsto_order.2 ⟨fun x hx ↦ eventually_lt_of_lt_liminf hx
      (show IsBoundedUnder (· ≥ ·) atTop u from ⟨_, below⟩), ?_⟩
    intro b hb
    obtain ⟨a, ha, hab⟩ := exists_between hb
    obtain ⟨d, hd, hda⟩ := exists_between ha
    filter_upwards [replicate r hr ih a b (hc.trans ha) hab, eventually_ge_atTop 1] with n hn hn0
    by_contra! h
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hn ((le_div_iff₀
      (by positivity : (0 : ℝ) < n)).1 h))
    suffices d ≤ c from hd.not_ge this
    apply le_liminf_of_le upper.isCoboundedUnder_ge
    obtain ⟨K, hK⟩ := exists_nat_gt (a * n / (a - d))
    filter_upwards [eventually_ge_atTop (M * n), eventually_ge_atTop K,
      eventually_ge_atTop n] with k hmk hk hnk
    have hnpos : 0 < n := by omega
    have hm := hM (k / n) ((Nat.le_div_iff_mul_le hnpos).2 hmk)
    have hp := pad q hq (k / n * n) k
      (Nat.mul_pos (Nat.div_pos hnk hnpos) hnpos) (Nat.div_mul_le_self k n)
    have hrem : (k : ℝ) < ↑(k / n) * (n : ℝ) + n := by
      exact_mod_cast (show k < k / n * n + n by
        have := Nat.mod_add_div k n
        rw [Nat.mul_comm n] at this
        have := Nat.mod_lt k hnpos
        omega)
    have hlarge := (div_lt_iff₀ (sub_pos.2 hda)).1
      (hK.trans_le (Nat.cast_le.2 hk))
    have hkpos : 0 < k := by omega
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < k)).2
    exact le_trans (by nlinarith [mul_lt_mul_of_pos_left hrem (hc.trans ha)]) (hm.trans hp)
  refine ⟨c, hc, isEquivalent_of_tendsto_one ?_⟩
  have ht := conv.div_const c
  rw [div_self hc.ne'] at ht
  convert ht using 1
  funext k
  change f q k / (c * k) = f q k / k / c
  rw [div_div, mul_comm c]

end OMA.R_Erdos644_erdos_644_parts_ii_R2_H2_R1
