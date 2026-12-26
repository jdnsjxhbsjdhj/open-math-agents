import OMAReductions.R_oeis_a303401_R1_H2_R1_H2_R1

-- Step oeis-a303401.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a303401.R1.H2.R1.H2.R1
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A303401
-- Source: https://lefttosolve.com/r/133813#reductions/oeis-a303401.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/361872 (bit_union)

namespace OMA.Pentagonal303401

private def pent (i : ℕ) : ℕ := i * (3*i-1) / 2

private theorem bit_union {α : Type} (xs : List α) (f : α → ℕ) (i : ℕ) :
    (xs.foldr (fun t u => f t ||| u) 0).testBit i = true ↔
      ∃ t ∈ xs, (f t).testBit i = true := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨t,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr hs,hh⟩
    · rintro ⟨s,rfl|hs,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,hs,h⟩

/- Bit n in a union of shifts has a witness in the original set. -/
private def extend (s : ℕ) (xs : List ℕ) (f : ℕ → ℕ) : ℕ :=
  xs.foldr (fun i acc => (s <<< f i) ||| acc) 0

private theorem extract {s n : ℕ} {xs : List ℕ} {f : ℕ → ℕ}
    (h : (extend s xs f).testBit n = true) :
    ∃ i ∈ xs, ∃ t : ℕ, s.testBit t = true ∧ t + f i = n := by
  obtain ⟨i,mem,e⟩ := (bit_union xs (fun i => s <<< f i) n).mp h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨i,mem,n-f i,e.2,by omega⟩

/- Construct the first pentagonal set in blocks. Only one shift per block
needs to reach the absolute position of a large pentagonal number. -/
private def relative (b : ℕ) : ℕ :=
  (List.range 50).foldr (fun i acc => 2^(pent (b+i) - pent b) ||| acc) 0

private def first : ℕ :=
  (List.range 52).foldr (fun j acc => (relative (50*j) <<< pent (50*j)) ||| acc) 0

private theorem relative_sound {b t : ℕ} (h : (relative b).testBit t = true) :
    ∃ i : ℕ, pent i = pent b + t := by
  obtain ⟨i,_,e⟩ := (bit_union (List.range 50) (fun i => 2^(pent (b+i) - pent b)) t).mp h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at e
  have le : pent b ≤ pent (b+i) := by
    unfold pent
    gcongr <;> omega
  exact ⟨b+i,by omega⟩

private theorem first_sound {n : ℕ} (h : first.testBit n = true) :
    ∃ i : ℕ, pent i = n := by
  obtain ⟨j,_,e⟩ := (bit_union (List.range 52)
    (fun j => relative (50*j) <<< pent (50*j)) n).mp h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨i,r⟩ := relative_sound e.2
  exact ⟨i,by omega⟩

/- The second index needs only a short initial interval and 109 extra
choices. The extra choices were selected by covering remaining gaps. -/
private def second : List ℕ := List.range 420 ++
  [442, 452, 457, 460, 464, 465, 474, 480, 481, 495, 503, 504, 517, 522, 528, 539, 551,
  554, 568, 581, 588, 593, 613, 641, 643, 652, 653, 657, 676, 680, 686, 692, 705, 715,
  725, 754, 755, 760, 768, 774, 781, 792, 797, 801, 808, 811, 845, 885, 887, 888, 901,
  902, 905, 906, 916, 926, 930, 937, 944, 948, 980, 994, 997, 1031, 1070, 1110, 1116,
  1128, 1140, 1148, 1155, 1170, 1184, 1186, 1192, 1195, 1214, 1229, 1241, 1257, 1277,
  1286, 1297, 1332, 1336, 1377, 1391, 1411, 1428, 1442, 1488, 1495, 1520, 1560, 1562,
  1572, 1574, 1576, 1614, 1705, 1780, 1785, 1798, 1858, 1865, 1895, 2110, 2149, 2160]

private def sums : ℕ :=
  let pairs := extend first second pent
  let triples := extend pairs (List.range 15) (fun i => 3^i)
  extend triples (List.range 15) (fun i => 3^i)

private def wanted : ℕ := ((2^9999999 - 1 : ℕ) <<< 2)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem certificate : wanted &&& sums = wanted := by
  decide +kernel

theorem through_ten_million (n : ℕ) (lo : 1 < n) (hi : n ≤ 10000000) :
    ∃ a b c d : ℕ, a * (3*a-1) / 2 + b * (3*b-1) / 2 + 3^c + 3^d = n := by
  have hit : wanted.testBit n = true := by
    rw [wanted,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  have h := congrArg (fun s : ℕ => s.testBit n) certificate
  change (wanted &&& sums).testBit n = wanted.testBit n at h
  rw [Nat.testBit_and,hit,Bool.true_and] at h
  unfold sums at h
  obtain ⟨d,_,t,ht,ed⟩ := extract h
  obtain ⟨c,_,r,hr,ec⟩ := extract ht
  obtain ⟨b,_,q,hq,eb⟩ := extract hr
  obtain ⟨a,ea⟩ := first_sound hq
  refine ⟨a,b,c,d,?_⟩
  change pent a + pent b + 3^c + 3^d = n
  rw [ea,eb,ec,ed]

end OMA.Pentagonal303401

theorem OMA.solution : OMA.R_oeis_a303401_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi lo
  exact OMA.Pentagonal303401.through_ten_million n lo (by omega)
