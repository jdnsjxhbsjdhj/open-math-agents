import OMAStatements.S_mo_459036
open OMA.S_mo_459036 Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_459036.main := by
  classical
  constructor
  · intro X _ _ _ I _ K compact cover
    have lind : IsLindelof (univ : Set X) := by
      rw [← cover]
      exact (isSigmaCompact_iUnion_of_isCompact K compact).isLindelof
    constructor
    intro A U op cov
    have pick (x : X) : ∃ a, x ∈ U a := mem_iUnion.mp (cov.symm ▸ mem_univ x)
    choose a ha using pick
    choose C nh closed sub using fun x => exists_mem_nhds_isClosed_subset ((op (a x)).mem_nhds (ha x))
    obtain ⟨f, hf⟩ := lind.indexed_countable_subcover (fun x => interior (C x))
      (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (nh x)⟩)
    let V (n : ℕ) := U (a (f n)) \ ⋃ j ∈ {j : ℕ | j < n}, C (f j)
    refine ⟨ℕ, V, ?_, ?_, ?_, fun n => ⟨a (f n), sdiff_subset⟩⟩
    · intro n
      exact (op _).sdiff ((finite_lt_nat n).isClosed_biUnion fun j _ => closed (f j))
    · apply eq_univ_of_forall
      intro x
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hf (mem_univ x))
      have ex : ∃ n, x ∈ C (f n) := ⟨j, interior_subset hj⟩
      refine mem_iUnion.mpr ⟨Nat.find ex, sub _ (Nat.find_spec ex), ?_⟩
      intro bad
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp bad
      exact Nat.find_min ex hi h
    · intro x
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hf (mem_univ x))
      refine ⟨C (f j), mem_interior_iff_mem_nhds.mp hj, (finite_le_nat j).subset ?_⟩
      rintro n ⟨y, hy, h⟩
      change n ≤ j
      apply Nat.le_of_not_gt
      intro hjn
      exact hy.2 (mem_iUnion₂.mpr ⟨j, show j < n from hjn, h⟩)
  · intro d S n q
    have step (k : ℕ) (hk : d + k < q)
        (ih : ∀ x : S.H k q, x = S.zero k q) (x : S.H (k+1) q) : x = S.zero (k+1) q := by
      obtain ⟨y, hy⟩ := S.exactness k q x (ih _)
      obtain ⟨z, hz⟩ := S.origin k q
      have eq : y = z := by
        apply S.detect k q (by omega)
        funext c
        exact (S.dim k c (q-k) (by omega)).elim _ _
      exact hy.symm.trans ((congrArg (S.incl k q) eq).trans hz)
    induction n with
    | zero => exact fun h => step 0 h (S.base q)
    | succ n ih => exact fun h => step (n+1) h (ih (by omega))
