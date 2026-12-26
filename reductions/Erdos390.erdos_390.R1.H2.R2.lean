import OMAReductions.R_Erdos390_erdos_390_R1

namespace OMA.R_Erdos390_erdos_390_R1_H2_R2

open Filter Topology

-- The order-of-magnitude bound of Erdős, Guy and Selfridge suffices here.
def H1 : Prop :=
  let r := fun n : ℕ =>
    ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)
  ∃ C : ℝ, ∀ᶠ n in atTop, -C ≤ r n ∧ r n ≤ C

-- Control the cumulative cost of doubling. A nonnegative vanishing
-- correction can, for instance, be the tail sum of the positive errors
-- along n, 2n, 4n, ... when these tails tend uniformly to zero.
def H2 : Prop :=
  let r := fun n : ℕ =>
    ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, r (2 * n) + e (2 * n) ≤ r n + e n

-- Within one scale only a vanishing one-sided error is needed.
def H3 : Prop :=
  let r := fun n : ℕ =>
    ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n → r m ≤ r n + ε

-- Stop doubling just before passing m. The correction telescopes,
-- so the local estimate will only have to be applied once.
lemma reach (r e : ℕ → ℝ) (N : ℕ)
    (hd : ∀ n ≥ N, r (2 * n) + e (2 * n) ≤ r n + e n)
    (n m : ℕ) (hn : N ≤ n) (hp : 0 < n) (hm : n ≤ m) :
    ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ m ≤ 2 * k ∧ r k + e k ≤ r n + e n := by
  by_cases h : m ≤ 2 * n
  · exact ⟨n, le_rfl, hm, h, le_rfl⟩
  obtain ⟨k, hk, hkm, hmk, he⟩ :=
    reach r e N hd (2 * n) m (by omega) (by omega) (by omega)
  exact ⟨k, by omega, hkm, hmk, he.trans (hd n hn)⟩
termination_by m - n
decreasing_by omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos390_erdos_390_R1.H2 := by
  let r := fun n : ℕ =>
    ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)
  rintro ⟨C, hC⟩ ⟨e, he, hd⟩ hl
  have hlo : IsBoundedUnder (· ≥ ·) atTop r := ⟨-C, hC.mono fun _ h => h.1⟩
  have hhi : IsBoundedUnder (· ≤ ·) atTop r := ⟨C, hC.mono fun _ h => h.2⟩
  let L := liminf r atTop
  refine ⟨L, show Tendsto r atTop (𝓝 L) from ?_⟩
  refine tendsto_order.2 ⟨fun _ ha => eventually_lt_of_lt_liminf ha hlo, ?_⟩
  intro b hb
  let δ := (b - L) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hd.and ((hl δ hδ).and (he.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ))))
  have hf : ∃ᶠ n in atTop, r n < L + δ :=
    frequently_lt_of_liminf_lt hhi.isCoboundedUnder_ge (lt_add_of_pos_right L hδ)
  obtain ⟨n, hr, hn, hp⟩ := (hf.and_eventually
    ((eventually_ge_atTop N).and (eventually_gt_atTop 0))).exists
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k, hk, hkm, hmk, hcost⟩ :=
    reach r e N (fun i hi => (hN i hi).1) n m hn hp hm
  obtain ⟨_, hlocal, hek, _⟩ := hN k (hn.trans hk)
  have hen : e n < δ := (hN n hn).2.2.2
  have hlast := hlocal m hkm hmk
  change -δ < e k at hek
  change r m ≤ r k + δ at hlast
  change r m < b
  have hsum : L + 4 * δ = b := by unfold δ; ring
  linarith only [hr, hcost, hek, hen, hlast, hsum]

end OMA.R_Erdos390_erdos_390_R1_H2_R2
