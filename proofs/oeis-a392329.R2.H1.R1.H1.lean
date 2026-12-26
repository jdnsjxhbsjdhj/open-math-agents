import OMAReductions.R_oeis_a392329_R2_H1_R1

-- Credit: @ledester
open OMA.S_oeis_a392329

namespace Orbit392329

-- The reachable states above the initial interval.
private def extra : List ℕ :=
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 397, 409, 419, 421, 431, 433,
   439, 449, 457, 461, 463, 467, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 571, 577, 587, 593,
   599, 601, 607, 613, 619, 631, 643, 659, 661, 673,
   691, 701, 709, 719, 727, 733, 739, 743, 751, 757,
   769, 787, 809, 811, 823, 829, 853, 859, 863, 877,
   883, 887, 907, 919, 937, 941, 953, 967, 971, 991,
   997, 1009, 1021, 1031, 1033, 1039, 1051, 1063, 1069, 1087,
   1093, 1103, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1217,
   1231, 1237, 1249, 1279, 1283, 1291, 1297, 1303, 1321, 1327,
   1373, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483,
   1489, 1499, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621,
   1627, 1657, 1663, 1667, 1669, 1693, 1699, 1723, 1741, 1747,
   1753, 1759, 1777, 1783, 1787, 1789, 1801, 1831, 1867, 1879,
   1889, 1931, 1987, 2003, 2039, 2083, 2111, 2203, 2239, 2267,
   2383, 2447, 2617, 2687, 2767, 2803, 2969, 2971, 3019, 3343,
   3463, 3559, 3607, 3623, 3643, 3833, 3967, 4271, 4363, 4507,
   4723, 5119, 5179, 5323, 5443, 5503, 5623, 5647, 5827, 5849,
   6143, 6199, 6379, 6619, 6703, 7019, 7027, 7207, 7211, 7699,
   7927, 7963, 8009, 8287, 8423, 8539, 8719, 9187, 9239, 9403,
   9829, 10159, 10247, 10463, 10663, 10723, 10987, 11087, 11467, 11587,
   11923, 13219, 14389, 14683, 16603, 16787, 17827, 21739, 21859, 26317,
   27043, 30703, 33739, 34963, 40487, 47563, 47779, 50539, 60647, 61483,
   66523, 106963, 242923, 368899]

private def states : List ℕ := List.range 301 ++ extra

private def check (x : ℕ) : Bool :=
  decide (x ≤ 368899) && (decide (g x ≤ 300) || extra.contains (g x))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem certificate : states.all check = true := by decide +kernel

private theorem closed {x : ℕ} (h : x ∈ states) : x ≤ 368899 ∧ g x ∈ states := by
  have c := List.all_eq_true.mp certificate x h
  simp [check] at c
  simp only [states,List.mem_append,List.mem_range]
  exact ⟨c.1, c.2.imp_left (fun d => by omega)⟩

theorem bounded (n : ℕ) (hn : n ≤ 300) (k : ℕ) : g^[k] n ≤ 368899 := by
  suffices h : g^[k] n ∈ states from (closed h).1
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply,states,List.mem_append,List.mem_range]
    exact .inl (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (closed ih).2


-- A witness that the uniform bound cannot be decreased.
set_option maxRecDepth 4096 in
theorem sharp : g^[5] 237 = 368899 := by decide +kernel

private def hits : ℕ → ℕ → Bool
  | 0, x => x == 13 || x == 47
  | k+1, x => x == 13 || x == 47 || hits k (g x)

private theorem hits_spec (k x : ℕ) (h : hits k x = true) :
    ∃ t ≤ k, g^[t] x = 13 ∨ g^[t] x = 47 := by
  induction k generalizing x with
  | zero =>
    simp [hits] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    simp only [hits, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with e|e
    · exact ⟨0, Nat.zero_le _, e⟩
    · obtain ⟨t,ht,r⟩ := ih (g x) e
      exact ⟨t+1,Nat.succ_le_succ ht,by rw [Function.iterate_succ_apply]; exact r⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem reachCheck : (List.range 300).all (fun i => hits 30 (i+1)) = true := by
  decide +kernel

theorem reach (n : ℕ) (hn : 0 < n) (hu : n ≤ 300) :
    ∃ k ≤ 30, g^[k] n = 13 ∨ g^[k] n = 47 := by
  have h : hits 30 (n-1+1) = true :=
    List.all_eq_true.mp reachCheck (n-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn] at h
  exact hits_spec 30 n h

end Orbit392329

theorem OMA.solution : OMA.R_oeis_a392329_R2_H1_R1.H1 := by
  intro n _ hn
  exact ⟨368899, Orbit392329.bounded n hn⟩
