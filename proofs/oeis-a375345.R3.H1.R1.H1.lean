import OMAReductions.R_oeis_a375345_R3_H1_R1

namespace Countdown375345

-- Use odd indices directly. Small blocks keep each kernel computation local.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem block (b : ℕ) (hb : b < 15) :
    (List.range 10).all (fun j =>
      let k := 2 * (10*b+j) + 1
      decide ((List.range k).foldl (fun z i => z + Nat.gcd z (k-i)) (2*k)).Prime) = true := by
  interval_cases b <;> decide +kernel

theorem oddIndex (i : ℕ) (hi : i < 150) :
    let k := 2*i+1
    ((List.range k).foldl (fun z j => z + Nat.gcd z (k-j)) (2*k)).Prime := by
  have h := List.all_eq_true.mp (block (i/10) (by omega)) (i%10)
    (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at h
  exact of_decide_eq_true h

end Countdown375345

theorem OMA.solution : OMA.R_oeis_a375345_R3_H1_R1.H1 := by
  intro k hk ho
  obtain ⟨i, rfl⟩ := ho
  exact Countdown375345.oddIndex i (by omega)
