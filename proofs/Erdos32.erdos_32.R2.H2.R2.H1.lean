import OMAReductions.R_Erdos32_erdos_32_R2_H2_R2

-- Step Erdos32.erdos_32.R2.H2.R2.H1: hypothesis H1 of reduction Erdos32.erdos_32.R2.H2.R2
-- Credit: @derek1403
-- Take a nonprincipal ultrafilter U on the indices and let A be the set of a with
-- a in S t for U-almost every t. Each condition a in A iff a in S t holds U-almost
-- everywhere, finitely many of them together still do, and so does t >= M.

open Filter in
theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos32_erdos_32_R2_H2_R2.H1
  intro S
  let U : Ultrafilter ℕ := hyperfilter ℕ
  refine ⟨{a | ∀ᶠ t in (U : Filter ℕ), a ∈ S t}, ?_⟩
  intro L M
  have hone : ∀ a : ℕ, ∀ᶠ t in (U : Filter ℕ),
      (a ∈ {a | ∀ᶠ t in (U : Filter ℕ), a ∈ S t} ↔ a ∈ S t) := by
    intro a
    by_cases ha : ∀ᶠ t in (U : Filter ℕ), a ∈ S t
    · exact ha.mono fun t ht => ⟨fun _ => ht, fun _ => ha⟩
    · exact (Ultrafilter.eventually_not.mpr ha).mono fun t ht => ⟨fun h => absurd h ha, fun h => absurd h ht⟩
  have hall : ∀ᶠ t in (U : Filter ℕ), ∀ a ∈ Finset.range L,
      (a ∈ {a | ∀ᶠ t in (U : Filter ℕ), a ∈ S t} ↔ a ∈ S t) :=
    (Filter.eventually_all_finset _).mpr fun a _ => hone a
  have hM : ∀ᶠ t in (U : Filter ℕ), M ≤ t :=
    (eventually_ge_atTop M).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨t, ht1, ht2⟩ := (hM.and hall).exists
  exact ⟨t, ht1, fun a ha => ht2 a (Finset.mem_range.mpr ha)⟩
