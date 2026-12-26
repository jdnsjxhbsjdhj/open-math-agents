import OMAReductions.R_oeis_a343376_R1_H1_R1

/-!
# Entry and exit indices for 28 primes congruent to 1 modulo 4

Timothy L. Tiffin, https://oeis.org/A343376 and https://oeis.org/A343456.
Formal statement by max-otc (PR 72604), entry and exit reduction by tarnhold
(PR 179872), finite split by walterreade (receipt 141027).
Prior computations include pRizz's note 1557280 and alternate reduction
(receipt 48717), reporting formal checks through 113 and numerical
verification for every prime below 6733.

The list of queries is ordered by index. Each pair (j,d) asks whether d
divides a(j). The checker advances the recurrence only from the previous
query, carrying the two consecutive terms needed by the next addition.
It starts at (0,1) and runs through index 42465. A separate finite check
matches each prime to two entries in this verified list.
-/

namespace DivisionRuns1Mod4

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
  [(47, 4183), (57, 1653), (89, 89), (116, 116),
   (140, 15820), (297, 83457), (506, 97658), (506, 117898),
   (562, 562), (597, 10149), (731, 731), (731, 9503),
   (731, 44591), (737, 27269), (740, 740), (767, 767),
   (772, 772), (915, 915), (1130, 1130), (1298, 94754),
   (1398, 1398), (1398, 57318), (1398, 74094), (1398, 219486),
   (1460, 1460), (1517, 1517), (1631, 451787), (1786, 244682),
   (1846, 201214), (1853, 1853), (1908, 1908), (1908, 436932),
   (2332, 599324), (2493, 2493), (2653, 267953), (2748, 2748),
   (2748, 497388), (2827, 2827), (2896, 2896), (3131, 3131),
   (3140, 3140), (3320, 893080), (3973, 3973), (4304, 4304),
   (7951, 1916191), (8194, 8194), (8194, 2400842), (8790, 8790),
   (9752, 1687096), (10207, 10207), (13839, 1342383), (15035, 15035),
   (15843, 3121071), (15957, 15957), (41561, 6192589), (42465, 42465)]

private def runs : List (ℕ × ℕ × ℕ) :=
  [(13, 731, 767), (17, 597, 731), (29, 57, 116),
   (37, 737, 740), (41, 1398, 1517), (53, 1398, 1908),
   (61, 731, 915), (73, 1298, 1460), (89, 47, 89),
   (97, 13839, 15035), (101, 2653, 3131), (109, 1846, 1853),
   (113, 140, 1130), (137, 1786, 3973), (149, 41561, 42465),
   (157, 1398, 3140), (173, 9752, 10207), (181, 2748, 2896),
   (193, 506, 772), (197, 15843, 15957), (229, 1908, 2748),
   (233, 506, 1398), (241, 7951, 8194), (257, 2332, 2827),
   (269, 3320, 4304), (277, 1631, 2493), (281, 297, 562),
   (293, 8194, 8790)]

set_option maxRecDepth 4096 in
private theorem covers : ∀ i : Fin 301, let p := i.val
    p.Prime → 13 ≤ p → p % 4 = 1 →
    ∃ e ∈ runs, e.1 = p ∧ 1 ≤ e.2.1 ∧ e.2.1 < e.2.2 ∧ p ∣ e.2.2 ∧
      (e.2.1,e.2.1*p) ∈ queries ∧ (e.2.2,e.2.2) ∈ queries := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem checked : scan queries 0 0 1 = true := by
  decide +kernel

end DivisionRuns1Mod4

open DivisionRuns1Mod4 in
theorem OMA.solution : OMA.R_oeis_a343376_R1_H1_R1.H1 := by
  intro p hp prime lo residue
  obtain ⟨⟨_,r,s⟩, _, _, hr, hrs, hs, qr, qs⟩ :=
    covers ⟨p, Nat.lt_succ_of_le hp⟩ prime lo residue
  have valid := sound queries 0 checked
  exact ⟨r, s, hr, hrs, valid _ qr, hs, valid _ qs⟩
