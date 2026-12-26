import OMAReductions.R_oeis_a055190_R1_H2_R1
import Mathlib

open OMA.S_oeis_a055190

private lemma count_flatMap_A_ge_one (v : ℕ) (f : ℕ → ℕ) :
    ∀ (l : List ℕ), v ∈ l → 1 ≤ (l.flatMap (fun x => [f x, x])).count v
  | [], h => nomatch h
  | x :: xs, h => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons]
      rcases List.mem_cons.mp h with rfl | hxs
      · simp; omega
      · have ih := count_flatMap_A_ge_one v f xs hxs
        omega

private lemma written_count_step_ge {k v : ℕ} (hv : v ∈ written k) :
    (written k).count v + 1 ≤ (written (k + 1)).count v := by
  have hmem : v ∈ (written k).reverse.dedup.reverse := by
    simpa using hv
  have hnext : 1 ≤ (nextSeg (written k)).count v :=
    count_flatMap_A_ge_one v (fun x => (written k).count x) (written k).reverse.dedup.reverse hmem
  rw [written, List.count_append]
  omega

private lemma written_mem_add (K v : ℕ) (hv : v ∈ written K) :
    ∀ d : ℕ, v ∈ written (K + d) ∧ (written K).count v + d ≤ (written (K + d)).count v
  | 0 => ⟨hv, le_rfl⟩
  | d + 1 => by
      obtain ⟨hmd, hcd⟩ := written_mem_add K v hv d
      have hstep := written_count_step_ge hmd
      rw [← Nat.add_assoc]
      refine ⟨?_, by omega⟩
      rw [written]
      exact List.mem_append_left _ hmd

private lemma exists_crossing_below (m v : ℕ) (h0 : (written 0).count v < m) :
    ∀ N : ℕ, m ≤ (written N).count v →
      ∃ k : ℕ, (written k).count v < m ∧ m ≤ (written (k + 1)).count v
  | 0, hge => absurd hge (not_le.mpr h0)
  | N + 1, hge => by
      by_cases hN : m ≤ (written N).count v
      · exact exists_crossing_below m v h0 N hN
      · exact ⟨N, by omega, hge⟩

theorem OMA.solution : OMA.R_oeis_a055190_R1_H2_R1.H1 := by
  intro m K v hm2 hv
  have h0 : (written 0).count v < m := by
    have hle1 : (written 0).count v ≤ 1 := by
      simpa [written] using (List.count_le_length (a := v) (l := [4]))
    omega
  have hbig : m ≤ (written (K + m)).count v := by
    have h := (written_mem_add K v hv m).2
    omega
  exact exists_crossing_below m v h0 (K + m) hbig
