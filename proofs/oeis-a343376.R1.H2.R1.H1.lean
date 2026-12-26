import OMAReductions.R_oeis_a343376_R1_H2_R1

/-!
# Entry and exit indices for 29 primes congruent to 3 modulo 4

Timothy L. Tiffin, https://oeis.org/A343376 and https://oeis.org/A343456.
Formal statement by max-otc (PR 72604), entry and exit reduction by tarnhold
(PR 179872), finite split by walterreade (receipt 141028).
Prior computations include pRizz's note 1557280 and alternate reduction
(receipt 48717), reporting formal checks through 113 and numerical
verification for every prime below 6733.

The list of queries is ordered by index. Each pair (j,d) asks whether d
divides a(j). The checker advances the recurrence only from the previous
query, carrying the two consecutive terms needed by the next addition.
It starts at (0,1) and runs through index 37284. A separate finite check
matches each prime to two entries in this verified list.
-/

namespace DivisionRuns3Mod4

open OMA.S_oeis_a343376

private def advance : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, x, y => (x, y)
  | t+1, i, x, y =>
    if Nat.beq (y%(i+1)) 0 then advance t (i+1) y (y/(i+1))
    else advance t (i+1) y (y+x)

private theorem advance_eq (t i : ℕ) :
    advance t i (a i) (a (i+1)) = (a (i+t), a (i+t+1)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have next : a (i+2) =
        if i+1 ∣ a (i+1) then a (i+1)/(i+1) else a (i+1)+a i := by rfl
    simp only [advance, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
    have step := ih (i+1)
    rw [show i+1+t = i+(t+1) by omega] at step
    change advance t (i+1) (a (i+1)) (a (i+2)) = _ at step
    rw [next] at step
    split <;> rename_i h
    · rwa [if_pos h] at step
    · rwa [if_neg h] at step

private def scan : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | (j,d) :: rest, i, x, y =>
    let v := advance (j-i) i x y
    Nat.ble i j && Nat.beq (v.1 % d) 0 && scan rest j v.1 v.2

private theorem sound (l : List (ℕ × ℕ)) (i : ℕ) (h : scan l i (a i) (a (i+1)) = true) :
    ∀ q ∈ l, q.2 ∣ a q.1 := by
  induction l generalizing i with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨j,d⟩ := q
    simp only [scan, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, advance_eq] at h
    obtain ⟨⟨hij,hd⟩,hr⟩ := h
    rw [Nat.add_sub_of_le hij] at hd hr
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · exact Nat.dvd_of_mod_eq_zero hd
    · exact ih j hr q hm

private def queries : List (ℕ × ℕ) :=
  [(22, 1034), (43, 1849), (47, 47), (86, 86),
   (116, 7772), (134, 134), (144, 40752), (283, 283),
   (283, 20093), (297, 17523), (355, 355), (506, 100694),
   (597, 597), (767, 767), (1485, 28215), (1597, 285863),
   (1631, 442001), (1786, 1786), (1786, 55366), (1897, 1897),
   (1969, 1969), (2391, 399297), (2391, 628833), (2604, 2604),
   (3140, 700220), (3156, 3156), (3156, 261948), (3173, 3173),
   (3194, 341758), (3320, 3320), (3363, 265677), (4056, 1018056),
   (4198, 952946), (4424, 4424), (4453, 102419), (5106, 5106),
   (5350, 5350), (5411, 557333), (5575, 5575), (5675, 5675),
   (5726, 1093666), (6024, 6024), (6113, 849707), (7645, 7645),
   (7725, 7725), (8404, 8404), (10372, 1358732), (10391, 1693733),
   (10480, 10480), (11247, 11247), (18000, 2286000), (20701, 20701),
   (22774, 3438874), (22952, 22952), (25300, 5338300), (28063, 28063),
   (34721, 8298319), (37284, 37284)]

private def runs : List (ℕ × ℕ × ℕ) :=
  [(19, 1485, 1786), (23, 4453, 5106), (31, 1786, 2604),
   (43, 43, 86), (47, 22, 47), (59, 297, 767),
   (67, 116, 134), (71, 283, 355), (79, 3363, 4424),
   (83, 3156, 3320), (103, 5411, 7725), (107, 3194, 5350),
   (127, 18000, 20701), (131, 10372, 10480), (139, 6113, 7645),
   (151, 22774, 22952), (163, 10391, 11247), (167, 2391, 3173),
   (179, 1597, 1969), (191, 5726, 8404), (199, 506, 597),
   (211, 25300, 28063), (223, 3140, 5575), (227, 4198, 5675),
   (239, 34721, 37284), (251, 4056, 6024), (263, 2391, 3156),
   (271, 1631, 1897), (283, 144, 283)]

set_option maxRecDepth 4096 in
private theorem covers : ∀ i : Fin 301, let p := i.val
    p.Prime → 13 ≤ p → p % 4 = 3 →
    ∃ e ∈ runs, e.1 = p ∧ 1 ≤ e.2.1 ∧ e.2.1 < e.2.2 ∧ p ∣ e.2.2 ∧
      (e.2.1,e.2.1*p) ∈ queries ∧ (e.2.2,e.2.2) ∈ queries := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checked : scan queries 0 0 1 = true := by
  decide +kernel

end DivisionRuns3Mod4

open DivisionRuns3Mod4 in
theorem OMA.solution : OMA.R_oeis_a343376_R1_H2_R1.H1 := by
  intro p hp prime lo residue
  obtain ⟨⟨_,r,s⟩, _, _, hr, hrs, hs, qr, qs⟩ :=
    covers ⟨p, Nat.lt_succ_of_le hp⟩ prime lo residue
  have valid := sound queries 0 checked
  exact ⟨r, s, hr, hrs, valid _ qr, hs, valid _ qs⟩
