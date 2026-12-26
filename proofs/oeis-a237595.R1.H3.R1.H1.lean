import OMAReductions.R_oeis_a237595_R1_H3_R1

-- Step oeis-a237595.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a237595.R1.H3.R1
-- Credit: @MonMothma1ABY
-- Zhi-Wei Sun, OEIS A237595 part (iii), formalized by @azmiozgen.
-- @survexman (#157402) separated the three parts and reported numerical
-- tests through 4·10^8. @walterreade (receipt 134236) split this interval.
-- @chrisneeley (#365873) used checked prime counts for part (i).
-- Here we certify the entire short prefix by the recurrence for π,
-- then search all shifts k = 1,...,15 for each n in the kernel.

namespace PrimeSun

-- Each block stores 32 successive values of π, lowest byte first.
-- The last block stops at π(372). The recurrence below checks every byte.
private def countAt (x : ℕ) : ℕ :=
  let blocks : List ℕ :=
    [0x0b0a0a0909090909090808080807070606060605050404040403030202010000,
     0x12121211111010101010100f0f0f0f0f0f0e0e0e0e0d0d0c0c0c0c0b0b0b0b0b,
     0x1818181818181817171717171716161616151515151515141413131313121212,
     0x1f1e1e1e1e1e1e1e1e1e1e1e1e1e1e1d1d1d1d1c1c1b1b1b1b1a1a1919191918,
     0x25252524242424242423232222222222222222222221212020202020201f1f1f,
     0x2b2a2a2a2a2a2a2a2a2a2a292928282828282827272727272726262626252525,
     0x302f2f2f2f2f2f2f2f2f2f2f2f2e2e2e2e2e2e2e2e2e2e2e2e2d2d2c2c2c2c2b,
     0x3636363636353535353535353535353434333333333333323232323131303030,
     0x3d3d3d3d3d3c3c3b3b3b3b3a3a3a3a3a3a393938383838383837373737373736,
     0x4242424141414140403f3f3f3f3e3e3e3e3e3e3e3e3e3e3e3e3e3e3d3d3d3d3d,
     0x4646464545444444444444444444444343434343434242424242424242424242,
     0x494949494949484848484848484847474747474746]
  blocks[x / 32]?.getD 0 / 256 ^ (x % 32) % 256

private lemma countAt_eq (x : ℕ) (hx : x ≤ 372) : countAt x = Nat.primeCounting x := by
  have step : ∀ i : Fin 372, countAt (i.val + 1) = countAt i.val +
      if (i.val + 1).Prime then 1 else 0 := by decide +kernel
  induction x with
  | zero => decide +kernel
  | succ x ih =>
    have hs := step ⟨x, hx⟩
    change countAt (x + 1) = countAt x + (if (x + 1).Prime then 1 else 0) at hs
    rw [hs, ih (by omega)]
    exact (Nat.count_succ Nat.Prime (x + 1)).symm

lemma witness (n : ℕ) (lo : 1 < n) (hi : n ≤ 301) :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n + 1 ∧ (Nat.primeCounting (n + k * (k + 1) / 2)).Prime := by
  have table : ∀ i : Fin 300, ∃ j : Fin 15,
      let m := i.val + 2
      let k := j.val + 1
      2 * k ≤ m + 1 ∧ m + k * (k + 1) / 2 ≤ 372 ∧
        (countAt (m + k * (k + 1) / 2)).Prime := by decide +kernel
  obtain ⟨j, hj⟩ := table ⟨n - 2, by omega⟩
  dsimp only at hj
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hj
  exact ⟨j.val + 1, Nat.succ_pos _, hj.1, (countAt_eq _ hj.2.1) ▸ hj.2.2⟩

end PrimeSun

theorem OMA.solution : OMA.R_oeis_a237595_R1_H3_R1.H1 := PrimeSun.witness
