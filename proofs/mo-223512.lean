import OMAStatements.S_mo_223512
import Mathlib

open Topology Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_223512.main := by
  intro E _ _ _ f hf ι _ F hF ε hε
  have key : ∀ k, ∃ d : ℝ, 0 < d ∧ (¬ (OMA.S_mo_223512.graph f ∩ F k).Nonempty →
      ∀ p ∈ F k, d ≤ |p.2 - f p.1|) := by
    intro k
    by_cases h : (OMA.S_mo_223512.graph f ∩ F k).Nonempty
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · rcases (F k).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun _ p hp => by simp [he] at hp⟩
      · obtain ⟨q, hq, hmin⟩ := (hF k).exists_isMinOn hne
          (f := fun p : E × ℝ => |p.2 - f p.1|) (by fun_prop)
        refine ⟨|q.2 - f q.1|, ?_, fun _ p hp => hmin hp⟩
        refine abs_pos.mpr fun h0 => h ⟨q, ?_, hq⟩
        exact sub_eq_zero.mp h0
  choose d hd hdF using key
  have key2 : ∀ k, ∃ x : E, (OMA.S_mo_223512.graph f ∩ F k).Nonempty → (x, f x) ∈ F k := by
    intro k
    by_cases h : (OMA.S_mo_223512.graph f ∩ F k).Nonempty
    · obtain ⟨⟨a, b⟩, h1, h2⟩ := h
      have h1 : b = f a := h1
      subst h1
      exact ⟨a, fun _ => h2⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x hx using key2
  let t : E → Set ℝ := fun y => {v | (|v - f y| < ε ∧ ∀ k, |v - f y| < d k) ∧ (y ∈ Set.range x → v = f y)}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y
    have hb : ∀ r : ℝ, Convex ℝ {v : ℝ | |v - f y| < r} := by
      intro r
      have := convex_ball (f y) r
      simpa [Metric.ball, Real.dist_eq] using this
    have h3 : Convex ℝ {v : ℝ | y ∈ Set.range x → v = f y} := by
      by_cases hy : y ∈ Set.range x
      · have he : {v : ℝ | y ∈ Set.range x → v = f y} = {f y} := by
          ext v
          exact ⟨fun h => h hy, fun h _ => h⟩
        rw [he]
        exact convex_singleton _
      · have he : {v : ℝ | y ∈ Set.range x → v = f y} = Set.univ := by
          ext v
          exact ⟨fun _ => trivial, fun _ h => absurd h hy⟩
        rw [he]
        exact convex_univ
    have h2 : Convex ℝ {v : ℝ | ∀ k, |v - f y| < d k} := by
      rw [Set.setOf_forall]
      exact convex_iInter fun k => hb _
    exact ((hb ε).inter h2).inter h3
  have hloc : ∀ y : E, ∃ c : ℝ, ∀ᶠ z in 𝓝 y, c ∈ t z := by
    intro y
    refine ⟨f y, ?_⟩
    have hr : ∀ r : ℝ, 0 < r → ∀ᶠ z in 𝓝 y, |f y - f z| < r := by
      intro r hr
      have hc : Continuous fun z => |f y - f z| := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
    have hs : ∀ᶠ z in 𝓝 y, z ∈ Set.range x → f y = f z := by
      have hfin : (Set.range x \ {y}).Finite := (Set.finite_range x).diff
      have := hfin.isClosed.isOpen_compl.mem_nhds (x := y) (by simp)
      filter_upwards [this] with z hz hzx
      by_cases hzy : z = y
      · rw [hzy]
      · exact absurd ⟨hzx, hzy⟩ hz
    exact ((hr ε hε).and (Filter.eventually_all.mpr fun k => hr _ (hd k))).and hs
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ((⊤ : ℕ∞))) 𝓘(ℝ, E) ht hloc
  refine ⟨g, g.contMDiff.contDiff, fun y => (hg y).1.1, fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp1, hp2⟩
    by_contra h
    have h1 := hdF k h p hp2
    have h2 := (hg p.1).1.2 k
    have hp1 : p.2 = g p.1 := hp1
    rw [hp1] at h1
    linarith
  · intro h
    refine ⟨(x k, f (x k)), ?_, hx k h⟩
    exact ((hg (x k)).2 ⟨k, rfl⟩).symm
