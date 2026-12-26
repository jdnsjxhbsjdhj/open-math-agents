import OMAReductions.R_oeis_a303401_R1_H2_R1_H2_R1

-- Reduction oeis-a303401.R1.H2.R1.H2.R1.H2.R1 of step oeis-a303401.R1.H2.R1.H2.R1.H2
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a303401_R1_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A303401
-- Source: https://lefttosolve.com/r/133813#reductions/oeis-a303401.R1.H2.R1.H2.R1.lean

/- The finite part is proved below. On the tail we remove every n
admitting a shift by two powers of three with residual 625*t+52
where 24*t+2 is an unrestricted sum of two squares. -/
def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 10000000 →
  ∃ a b c d : ℕ, a * (3*a-1) / 2 + b * (3*b-1) / 2 + 3^c + 3^d = n

def H2 : Prop := ∀ n : ℕ, 10000000 < n →
  (∀ t c d : ℕ, 625*t + 52 + 3^c + 3^d = n →
    ¬ ∃ x y : ℤ, x^2 + y^2 = 24 * (t : ℤ) + 2) →
  ∃ a b c d : ℕ, a * (3*a-1) / 2 + b * (3*b-1) / 2 + 3^c + 3^d = n

theorem square_class (x : ℤ) :
    (x^2 % 12 = 1 ∧ (x % 6 = 1 ∨ x % 6 = 5)) ∨
      x^2 % 12 = 0 ∨ x^2 % 12 = 4 ∨ x^2 % 12 = 9 := by
  simp only [sq, Int.mul_emod x x 12]
  have h : 0 ≤ x % 12 := by omega
  have h' : x % 12 < 12 := by omega
  generalize he : x % 12 = r at *
  interval_cases r <;> norm_num <;> omega

private theorem sign_choice (x : ℤ) (h : x^2 % 12 = 1) :
    ∃ u : ℤ, u % 6 = 1 ∧ u^2 = x^2 := by
  have hc := square_class x
  by_cases hs : x % 6 = 1
  · exact ⟨x,hs,rfl⟩
  exact ⟨-x,by omega,by ring⟩

/- Five Gaussian multipliers, all with norm 625. Their inverse images
of the positive quadrant cover every direction. Each multiplication
takes a pair of residues (1,1) modulo 6 to (5,5). -/
set_option maxHeartbeats 800000 in
private theorem rotate (x y : ℤ) (hx : x % 6 = 1) (hy : y % 6 = 1) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u % 6 = 5 ∧ v % 6 = 5 ∧
      u^2 + v^2 = 625*(x^2 + y^2) := by
  have cover :
      (0 < -25*x ∧ 0 < -25*y) ∨
      (0 < 20*x-15*y ∧ 0 < 15*x+20*y) ∨
      (0 < 20*x+15*y ∧ 0 < -15*x+20*y) ∨
      (0 < -7*x-24*y ∧ 0 < 24*x-7*y) ∨
      (0 < -7*x+24*y ∧ 0 < -24*x-7*y) := by omega
  rcases cover with h|h|h|h|h
  · exact ⟨_,_,h.1,h.2,by omega,by omega,by ring⟩
  · exact ⟨_,_,h.1,h.2,by omega,by omega,by ring⟩
  · exact ⟨_,_,h.1,h.2,by omega,by omega,by ring⟩
  · exact ⟨_,_,h.1,h.2,by omega,by omega,by ring⟩
  · exact ⟨_,_,h.1,h.2,by omega,by omega,by ring⟩

private theorem decode (u : ℤ) (hu : 0 < u) (hr : u % 6 = 5) :
    ∃ a : ℕ, u^2 = 24 * ((a * (3*a-1) / 2 : ℕ) : ℤ) + 1 := by
  let k := u.toNat / 6
  have hk : u = ((6*k + 5 : ℕ) : ℤ) := by dsimp [k]; omega
  have hd : 2 ∣ (k+1)*(3*k+2) := by
    by_cases h : 2 ∣ k+1
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (by omega) _
  refine ⟨k+1,?_⟩
  rw [hk,show 3*(k+1)-1 = 3*k+2 by omega]
  have he : (6*k+5)^2 = 24*((k+1)*(3*k+2)/2)+1 := by
    calc
      _ = 12*((k+1)*(3*k+2))+1 := by ring
      _ = _ := by omega
  exact_mod_cast he

set_option maxHeartbeats 800000 in
theorem lift625 (t : ℕ) (x y : ℤ) (h : x^2+y^2 = 24*(t : ℤ)+2) :
    ∃ a b : ℕ, a * (3*a-1) / 2 + b * (3*b-1) / 2 = 625*t+52 := by
  have hm : (x^2 + y^2) % 12 = 2 := by omega
  rw [Int.add_emod] at hm
  have hx := square_class x
  have hy := square_class y
  obtain ⟨i,hi,ei⟩ := sign_choice x (by omega)
  obtain ⟨j,hj,ej⟩ := sign_choice y (by omega)
  obtain ⟨u,v,hu,hv,ru,rv,e⟩ := rotate i j hi hj
  obtain ⟨a,ea⟩ := decode u hu ru
  obtain ⟨b,eb⟩ := decode v hv rv
  rw [ea,eb,ei,ej,h] at e
  exact ⟨a,b,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a303401_R1_H2_R1_H2_R1.H2 := by
  intro small exceptional n lo _
  by_cases hn : n ≤ 10000000
  · exact small n lo hn
  by_cases h : ∃ t c d : ℕ, 625*t + 52 + 3^c + 3^d = n ∧
      ∃ x y : ℤ, x^2 + y^2 = 24 * (t : ℤ) + 2
  · obtain ⟨t,c,d,he,x,y,hxy⟩ := h
    obtain ⟨a,b,e⟩ := lift625 t x y hxy
    exact ⟨a,b,c,d,by rw [e,he]⟩
  exact exceptional n (by omega) (fun t c d he hs => h ⟨t,c,d,he,hs⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/364319 (finite certificate)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/361872 (bit_union)
-- Credit: @k-karthik-pai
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

theorem H1_holds : H1 := by
  intro n lo hi
  exact through_ten_million n (by omega) hi

theorem tail_iff : OMA.R_oeis_a303401_R1_H2_R1_H2_R1.H2 ↔ H2 := by
  refine ⟨?_,main H1_holds⟩
  intro h n hn _
  exact h n (by omega) (by omega)

end OMA.R_oeis_a303401_R1_H2_R1_H2_R1_H2_R1
