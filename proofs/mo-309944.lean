import OMAStatements.S_mo_309944
import Mathlib

open unitInterval Filter Topology

namespace OMA_Helpers

noncomputable def st {X : Type*} [DecidableEq X] (F : ℕ → Finset X → X) : ℕ → Finset X
  | 0 => ∅
  | n + 1 => insert (F n (st F n)) (st F n)

lemma exists_inj {X : Type*} (U : ℕ → Set X) (hU : ∀ n, (U n).Infinite) :
    ∃ m : ℕ → X, Function.Injective m ∧ ∀ n, m n ∈ U n := by
  classical
  have h : ∀ n (s : Finset X), ∃ x, x ∈ U n ∧ x ∉ s := fun n s => by
    obtain ⟨x, hx, hs⟩ := (hU n).exists_notMem_finset s
    exact ⟨x, hx, hs⟩
  choose F hF hF' using h
  have hmono : Monotone (st F) := monotone_nat_of_le_succ fun n => by
    simp only [st]
    exact Finset.subset_insert _ _
  have key : ∀ i j, i < j → F i (st F i) ≠ F j (st F j) := fun i j hij he => by
    have h1 : F i (st F i) ∈ st F (i + 1) := by
      simp only [st]
      exact Finset.mem_insert_self _ _
    exact hF' j (st F j) (he ▸ hmono (Nat.succ_le_of_lt hij) h1)
  refine ⟨fun n => F n (st F n), fun i j he => ?_, fun n => hF _ _⟩
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (key i j h)
  · exact h
  · exact absurd he.symm (key j i h)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_309944.main := by
  refine ⟨fun g => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, φ, hφ, h⟩ := CompactSpace.tendsto_subseq g
    exact ⟨φ, hφ, a, fun k => (tendsto_pi_nhds.1 h) k⟩
  · have hm : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨by positivity, by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    refine ⟨fun n k => (⟨1 / (((n + k : ℕ) : ℝ) + 1), hm _⟩, 0), fun n i j h => ?_, (0, 0),
      fun k => ?_⟩
    · have h1 := congrArg (fun p : I × I => (p.1 : ℝ)) h
      simp only [one_div, inv_inj, add_left_inj, Nat.cast_inj] at h1
      omega
    · refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      rw [tendsto_subtype_rng]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat k)
  · rintro m C hC hp ⟨a, ha, b, hb, h0, h1⟩
    have hc : ((fun p : I × I => (p.1 : ℝ)) '' C).Countable :=
      ((Set.countable_range m).mono hC).image _
    have hq := hp.image (fun p : I × I => (p.1 : ℝ)) (by fun_prop)
    have hs := hq.Icc_subset (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
    have h2 := Cardinal.le_aleph0_iff_set_countable.2 (hc.mono hs)
    simp only [h0, h1] at h2
    rw [Cardinal.mk_Icc_real (by norm_num)] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  · obtain ⟨b, hbc, hbe, hb⟩ := TopologicalSpace.exists_countable_basis (I × I)
    have hbn : b.Nonempty := by
      obtain ⟨o, ho, _⟩ := hb.exists_subset_of_mem_open (Set.mem_univ ((0, 0) : I × I)) isOpen_univ
      exact ⟨o, ho⟩
    obtain ⟨U, hU⟩ := hbc.exists_eq_range hbn
    have hinf : ∀ n, (U n).Infinite := fun n => by
      have hn : U n ∈ b := hU ▸ Set.mem_range_self n
      have hne : (U n).Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hbe (h ▸ hn)
      obtain ⟨x, hx⟩ := hne
      exact infinite_of_mem_nhds x ((hb.isOpen hn).mem_nhds hx)
    obtain ⟨m, hm, hmU⟩ := OMA_Helpers.exists_inj (fun n => U (n / 2)) fun n => hinf _
    refine ⟨m, hm, ?_, ?_⟩
    · refine Dense.closure_eq (hb.dense_iff.2 fun o ho _ => ?_)
      rw [hU] at ho
      obtain ⟨n, rfl⟩ := ho
      refine ⟨m (2 * n), ?_, n, rfl⟩
      have := hmU (2 * n)
      rwa [show 2 * n / 2 = n by omega] at this
    · refine Dense.closure_eq (hb.dense_iff.2 fun o ho _ => ?_)
      rw [hU] at ho
      obtain ⟨n, rfl⟩ := ho
      refine ⟨m (2 * n + 1), ?_, n, rfl⟩
      have := hmU (2 * n + 1)
      rwa [show (2 * n + 1) / 2 = n by omega] at this
