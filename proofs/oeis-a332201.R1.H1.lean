import OMAReductions.R_oeis_a332201_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a332201.R1.H1.lean#L4-L27 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a332201_R1.H1 := by
  intro n hn h₄ h₅
  obtain ⟨lo, hi⟩ := abs_le.mp hn
  -- Index by magnitude. The residues 4 and 5 rule out the two unused entries.
  let t : List (ℤ × ℤ × ℤ) := [(0,0,0), (1,0,0), (1,1,0), (1,1,1), (0,0,0), (0,0,0),
    (2,-1,-1), (2,-1,0), (2,0,0), (2,1,0), (2,1,1), (3,-2,-2)]
  let p := t[n.natAbs]!
  let s : ℤ := if n < 0 then -1 else 1
  refine ⟨s * p.1, s * p.2.1, s * p.2.2, ?_⟩
  unfold p s t
  interval_cases n <;> first | decide | omega
