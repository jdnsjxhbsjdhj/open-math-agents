import OMAReductions.R_oeis_a357377_R1

/-!
# Earlier labels and sums of absent decimal words

Credit: @GTXFerrari
Source: https://oeis.org/A357377
Source: https://github.com/lefttosolve2/open-math-agents/pull/124911
Credit: @elavif (decimal formulas, greedy search and initial run method)

At index k+1 write b = a k. An upward fixed point requires the
difference k+1-b to be absent from the digit history. In particular
it cannot be one of the earlier terms. H1 asks for coverage of the
short initial interval that would rule this out.

For a downward fixed point, b-(k+1) is absent. H2 asks whether this
forces a decomposition b = x+y into two absent words with x < k+1.
The label x is then unused, its difference y is allowed, and it
beats k+1 in the greedy search. Both tests use only the past.

At k+1 = 253 the previous value 106 and the first unused value 146
sum to only 252. The direct kernel check includes this boundary.
-/

namespace OMA.R_oeis_a357377_R1_H2_R1

open OMA.S_oeis_a357377

/-- Every label through the potential upward difference has occurred. -/
def H1 : Prop := ∀ k : ℕ, 253 ≤ k → ∀ d : ℕ, d + a k ≤ k+1 → d ∈ terms k

/-- A missing downward difference admits a smaller summand. -/
def H2 : Prop := ∀ k : ℕ, 253 ≤ k → k+1 < a k →
  let history := (terms k).reverse.flatMap dstr
  ¬ (dstr (a k - (k+1)) <:+: history) →
  ∃ x y : ℕ, 0 < x ∧ x ≤ k ∧ x+y = a k ∧
    ¬ (dstr x <:+: history) ∧ ¬ (dstr y <:+: history)

theorem term_word {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    dstr x <:+: l.reverse.flatMap dstr := by
  obtain ⟨s,t,h⟩ := List.append_of_mem (List.mem_reverse.mpr hx)
  rw [h,List.flatMap_append,List.flatMap_cons]
  exact ⟨s.flatMap dstr,t.flatMap dstr,by simp only [List.append_assoc]⟩

/-- A fixed point forces a missing word, and no smaller summand
    of the previous term can pair two missing words. -/
theorem obstruction (k : ℕ) (fixed : a (k+1) = k+1) :
    let history := (terms k).reverse.flatMap dstr
    ¬ (dstr (Int.natAbs (((k+1:ℕ):ℤ) - (a k:ℤ))) <:+: history) ∧
    ∀ x y : ℕ, 0 < x → x+y = a k →
      ¬ (dstr x <:+: history) → ¬ (dstr y <:+: history) → k+1 ≤ x := by
  let history := (terms k).reverse.flatMap dstr
  let S := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
    ¬ (dstr (Int.natAbs ((m:ℤ) - (a k:ℤ))) <:+: history)}
  have e : sInf S = k+1 := fixed
  have nonempty : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at e
    omega
  have hit : k+1 ∈ S := e ▸ Nat.sInf_mem nonempty
  refine ⟨hit.2.2,?_⟩
  intro x y hx sum missx missy
  have fresh : x ∉ terms k := fun h => missx (term_word h)
  have dist : Int.natAbs ((x:ℤ) - (a k:ℤ)) = y := by omega
  have small : x ∈ S := ⟨hx,fresh,by rw [dist]; exact missy⟩
  exact e ▸ Nat.sInf_le small

theorem later (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 253 ≤ k) :
    a (k+1) ≠ k+1 := by
  intro fixed
  obtain ⟨missing,lower⟩ := obstruction k fixed
  rcases le_or_gt (a k) (k+1) with h|h
  · exact missing (term_word (h₁ k hk _ (by omega)))
  · rw [show Int.natAbs (((k+1:ℕ):ℤ) - (a k:ℤ)) = a k - (k+1) by omega] at missing
    obtain ⟨x,y,hx,small,sum,mx,my⟩ := h₂ k hk h missing
    exact (Nat.not_succ_le_self k) ((lower x y hx sum mx my).trans small)

/-- Decimal digits of a number below 1000, in closed form. -/
lemma dstr_lt_1000 (x : ℕ) (hx : x < 1000) :
    dstr x = if x < 10 then [x] else if x < 100 then [x / 10, x % 10]
      else [x / 100, x / 10 % 10, x % 10] := by
  unfold dstr
  rcases Nat.eq_zero_or_pos x with rfl | h0
  · simp
  rw [if_neg (by omega)]
  have h10 : 1 < 10 := by norm_num
  by_cases h1 : x < 10
  · simp [h1, Nat.digits_of_lt 10 x (by omega) h1]
  by_cases h2 : x < 100
  · rw [if_neg h1, if_pos h2, Nat.digits_def' h10 h0,
      Nat.digits_of_lt 10 (x / 10) (by omega) (by omega)]
    simp
  · rw [if_neg h1, if_neg h2, Nat.digits_def' h10 h0, Nat.digits_def' h10 (by omega),
      Nat.digits_of_lt 10 (x / 10 / 10) (by omega) (by omega)]
    simp [Nat.div_div_eq_div_mul]

/-- Iterating a search that computes `next` gives every `terms n`. -/
lemma terms_of_run (step : List ℕ → Option ℕ)
    (hstep : ∀ l m, (∀ y ∈ l, y < 1000) → step l = some m → next l = m ∧ m < 1000) :
    ∀ k L, Nat.rec (motive := fun _ => Option (List ℕ)) (some [0])
        (fun _ o => o.bind fun l => (step l).map (· :: l)) k = some L →
      (∀ y ∈ L, y < 1000) ∧ ∀ n, n ≤ k → terms n = L.drop (k - n) := by
  intro k
  induction k with
  | zero =>
    intro L hL
    obtain rfl : [0] = L := Option.some.inj hL
    refine ⟨by simp, fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    rfl
  | succ k ih =>
    intro L hL
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
    obtain ⟨L', hL', m, hm, rfl⟩ := hL
    obtain ⟨hb, ht⟩ := ih L' hL'
    obtain ⟨hn, hm1000⟩ := hstep L' m hb hm
    refine ⟨by simp_all, fun n hn' => ?_⟩
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · rw [ht n (by omega), show k + 1 - n = (k - n) + 1 by omega]
      rfl
    · obtain rfl : n = k + 1 := by omega
      simp [terms, ht k le_rfl, hn]

/- For the finite check, store seen values and seen decimal words as two
   bitsets. Every possible distance is below 1000 in this prefix. At each
   position mark the canonical words of length up to three, counting a
   leading zero only as the one-digit word 0. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem initial (n : ℕ) (hn : n ≤ 253) :
    a n = n ↔ n = 0 ∨ n = 1 ∨ n = 20 ∨ n = 24 ∨ n = 43 ∨ n = 115 := by
  let front := fun (a : ℕ) (t : List ℕ) =>
    if a = 0 then 1 else
    match t with
    | [] => 2^a
    | [b] => 2^a ||| 2^(10*a+b)
    | b::c::_ => 2^a ||| 2^(10*a+b) ||| 2^(100*a+10*b+c)
  let mask := List.rec (motive := fun _ : List ℕ => ℕ) 0
    (fun a t r => front a t ||| r)
  let used := List.rec (motive := fun _ : List ℕ => ℕ) 0
    (fun x _ r => 2^x ||| r)
  have mem (l : List ℕ) (x : ℕ) : (used l).testBit x = true ↔ x ∈ l := by
    induction l with
    | nil => simp [used]
    | cons a l ih =>
      change (2^a ||| used l).testBit x = true ↔ _
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true, decide_eq_true_eq,ih]
      simp [eq_comm]
  have word (l : List ℕ) (hl : ∀ d ∈ l, d < 10) (x : ℕ) (hx : x < 1000) :
      (mask l).testBit x = true ↔ dstr x <:+: l := by
    induction l with
    | nil =>
      rw [dstr_lt_1000 x hx]
      split_ifs <;> simp [mask]
    | cons a t ih =>
      have ha := hl a (by simp)
      have ht : ∀ d ∈ t, d < 10 := fun d hd => hl d (List.mem_cons_of_mem a hd)
      change (front a t ||| mask t).testBit x = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, List.infix_cons_iff, ih ht]
      suffices (front a t).testBit x = true ↔ dstr x <+: a::t by rw [this]
      rw [dstr_lt_1000 x hx]
      by_cases z : a = 0
      · simp only [front,if_pos z]
        change ((2:ℕ)^0).testBit x = true ↔ _
        rw [Nat.testBit_two_pow,decide_eq_true_eq]
        split_ifs <;> simp only [List.cons_prefix_cons,List.nil_prefix,and_true] <;> omega
      match t with
      | [] =>
        split_ifs <;> simp [front,z,Nat.testBit_two_pow] <;> omega
      | [b] =>
        have hb := ht b (by simp)
        split_ifs <;> simp [front,z,Nat.testBit_or,Nat.testBit_two_pow] <;> omega
      | b::c::r =>
        have hb := ht b (by simp)
        have hc := ht c (by simp)
        split_ifs <;> simp [front,z,Nat.testBit_or,Nat.testBit_two_pow] <;> omega
  let digits := fun x : ℕ => if x < 10 then [x] else if x < 100 then [x / 10, x % 10]
    else [x / 100, x / 10 % 10, x % 10]
  let step := fun l : List ℕ =>
    let present := used l
    let seen := mask (l.reverse.flatMap digits)
    (List.range' 1 999).find? fun k => !present.testBit k &&
      !seen.testBit (Int.natAbs ((k:ℤ) - (l.headD 0:ℤ)))
  have correct (l : List ℕ) (m : ℕ) (hl : ∀ y ∈ l, y < 1000)
      (hm : step l = some m) : next l = m ∧ m < 1000 := by
    have hh : l.headD 0 < 1000 := by
      cases l with
      | nil => simp
      | cons y t => exact hl y (by simp)
    have hist : l.reverse.flatMap digits = l.reverse.flatMap dstr :=
      List.flatMap_congr fun y hy => (dstr_lt_1000 _ (hl y (List.mem_reverse.mp hy))).symm
    have hd : ∀ d ∈ l.reverse.flatMap digits, d < 10 := by
      intro d he
      obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp he
      have hv := hl y (List.mem_reverse.mp hy)
      unfold digits at hy'
      split_ifs at hy' <;> simp at hy' <;> omega
    dsimp only [step] at hm
    rw [List.find?_range'_eq_some] at hm
    obtain ⟨yes,hm',least⟩ := hm
    rw [List.mem_range'_1] at hm'
    let S := {k : ℕ | 0 < k ∧ k ∉ l ∧
      ¬ (dstr (Int.natAbs ((k:ℤ)-(l.headD 0:ℤ))) <:+: l.reverse.flatMap dstr)}
    have key (k : ℕ) (hk : 1 ≤ k) (hu : k < 1000) :
        k ∈ S ↔ (! (used l).testBit k &&
          ! (mask (l.reverse.flatMap digits)).testBit
            (Int.natAbs ((k:ℤ)-(l.headD 0:ℤ)))) = true := by
      have test := word _ hd (Int.natAbs ((k:ℤ)-(l.headD 0:ℤ))) (by omega)
      rw [hist] at test ⊢
      simp only [S,Set.mem_ofPred_eq,show 0 < k by omega,true_and,Bool.and_eq_true,
        Bool.not_eq_true',← Bool.not_eq_true,mem,test]
    have hmS := (key m hm'.1 (by omega)).mpr yes
    refine ⟨le_antisymm (Nat.sInf_le hmS) ?_,by omega⟩
    change m ≤ sInf S
    by_contra! lt
    have infS : sInf S ∈ S := Nat.sInf_mem ⟨m,hmS⟩
    have yes' := (key _ infS.1 (by omega)).mp infS
    have no := least _ infS.1 lt
    rw [yes'] at no
    contradiction
  have hrun := terms_of_run step correct 253
    [252, 106, 372, 203, 309, 163, 371, 265, 159, 366, 260, 154, 360, 254, 148, 361, 255, 149, 303,
      157, 364, 258, 152, 351, 245, 139, 356, 250, 144, 363, 257, 151, 349, 243, 137, 350, 244, 138,
      357, 251, 145, 353, 247, 141, 339, 233, 127, 346, 240, 134, 347, 241, 135, 343, 237, 131, 337,
      231, 125, 344, 238, 132, 345, 239, 133, 328, 222, 116, 335, 229, 123, 331, 225, 119, 326, 220,
      114, 342, 236, 130, 316, 210, 96, 315, 209, 103, 310, 204, 90, 296, 190, 100, 287, 197, 107,
      221, 121, 211, 111, 201, 101, 279, 189, 99, 269, 179, 89, 273, 183, 93, 263, 173, 83, 256,
      166, 76, 284, 194, 95, 218, 128, 38, 177, 87, 193, 155, 117, 79, 196, 158, 120, 82, 205,
      167, 129, 91, 191, 153, 115, 77, 200, 162, 72, 202, 164, 126, 88, 160, 122, 84, 156, 118,
      80, 180, 142, 104, 66, 185, 147, 109, 71, 188, 150, 112, 74, 174, 136, 98, 60, 140, 102,
      64, 124, 86, 48, 108, 70, 32, 92, 54, 16, 143, 105, 67, 51, 35, 73, 57, 41, 113,
      97, 81, 65, 49, 33, 110, 94, 78, 62, 46, 30, 68, 52, 36, 85, 69, 53, 37, 75,
      59, 43, 27, 63, 47, 31, 61, 45, 29, 58, 42, 26, 55, 39, 23, 50, 34, 18, 56,
      40, 24, 8, 44, 28, 20, 12, 4, 22, 14, 10, 6, 2, 25, 21, 19, 17, 15, 13,
      11, 9, 7, 5, 3, 1, 0] (by decide +kernel)
  rw [a,hrun.2 n hn]
  revert n
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a357377_R1.H2 := by
  intro h₁ h₂
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h : n ≤ 253
  · exact initial n h
  obtain _|k := n
  · omega
  simp only [later h₁ h₂ k (by omega), false_iff]
  omega

end OMA.R_oeis_a357377_R1_H2_R1
