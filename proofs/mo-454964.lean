import OMAStatements.S_mo_454964

/-!
Source: https://mathoverflow.net/questions/454964
Credit: @Kay0k1

Finite wedge model with additive ranks and additive local classes. Each generator has K-rank at most mod-p rank. Characterize exactly which classes have an equal-rank wedge and construct one by deleting acyclic factors when all positive-rank factors are sharp. No realization theorem for arbitrary spectra.
-/

open OMA.S_mo_454964

theorem OMA.solution : type_of% @OMA.S_mo_454964.main := by
  intro G L _ k b loc le ac x
  have bound (y : List G) : (y.map k).sum ≤ (y.map b).sum := by
    induction y with
    | nil => exact le_rfl
    | cons a y ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (le a) ih
  have eq (y : List G) : (y.map k).sum = (y.map b).sum ↔ ∀ g ∈ y, k g = b g := by
    induction y with
    | nil => simp
    | cons a y ih =>
      simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,← ih]
      have := bound y
      have := le a
      omega
  constructor
  · simp only [eq]
  · intro h
    induction x with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons a x ih =>
      obtain ⟨y,hy,hs⟩ := ih (fun g hg => h g (by simp [hg]))
      rcases h a (by simp) with ha|ha
      · exact ⟨y,by simp [ac a ha,hy],hs⟩
      · exact ⟨a::y,by simp [hy],List.forall_mem_cons.mpr ⟨ha,hs⟩⟩
