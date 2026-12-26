import OMAReductions.R_oeis_a338139_R1_H2_R1_H2_R1_H2_R1

-- Seven choices of (x,y,k) suffice, even without excluding simpler representations.
private def triples : List (ℕ × ℕ × ℕ) :=
  [(1,0,0), (2,1,3), (10,3,2), (8,4,7), (17,5,2), (6,2,3), (17,1,7)]

private def check (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let x := t.1
  let y := t.2.1
  let k := t.2.2
  decide ((x^2 + 26*y^2 - 11*x*y : ℤ) = 2^k) && (List.range 20).any fun z =>
    let w := Nat.sqrt (n - (x^2 + y^2 + z^2))
    decide (z ≤ w ∧ n = x^2 + y^2 + z^2 + w^2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem cover : (List.range 150).all (fun i => triples.any (check (451 + 2*i))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd _
  let i := (n - 451) / 2
  have hn : 451 + 2*i = n := by unfold i; omega
  have h := List.all_eq_true.mp cover i (List.mem_range.mpr (by unfold i; omega))
  rw [hn] at h
  obtain ⟨⟨x,y,k⟩, _, ht⟩ := List.any_eq_true.mp h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
  obtain ⟨he, z, _, hz, hw⟩ := ht
  exact ⟨x, y, z, _, k, hz, hw, he⟩
