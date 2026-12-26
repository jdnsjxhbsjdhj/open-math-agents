import OMAReductions.R_Erdos454_erdos_454_R2

theorem OMA.solution : OMA.R_Erdos454_erdos_454_R2.H1 := by
  intro h
  by_contra hne
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hne
  have hlt :
      Filter.limsup (fun n => (Erdos454.f n - 2 * n.nth Prime : ℕ∞)) Filter.atTop <
        ((M + 1 : ℕ) : ℕ∞) := by
    rw [← hM]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self M)
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨n, hnN, hle⟩ := h (M + 1) N
  have hlt_n := hN n hnN
  have h1 : M + 1 ≤ Erdos454.f n - 2 * Nat.nth Prime n := by omega
  have h2 : ((M + 1 : ℕ) : ℕ∞) ≤ ((Erdos454.f n - 2 * Nat.nth Prime n : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr h1
  rw [ENat.natCast_sub, Nat.cast_mul, Nat.cast_ofNat] at h2
  exact not_lt_of_ge h2 hlt_n
