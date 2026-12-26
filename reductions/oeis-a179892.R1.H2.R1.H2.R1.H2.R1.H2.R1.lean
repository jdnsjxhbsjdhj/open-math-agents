import OMAReductions.R_oeis_a179892_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a179892.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a179892.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @k-karthik-pai

namespace OMA.R_oeis_a179892_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Source: https://oeis.org/A179892
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354672 (counting by images)

open Finset

/- One representation of m by three distinct indices of twin-prime
centres gives 6m-1, 6m+1 and 6m+3 just by selecting endpoints.
The finite part concerns the compressed indices, with no endpoint
choices. The tail is a single ternary convolution without ordering
or distinctness conditions. -/
def H1 : Prop := ∀ m : ℕ, 128 ≤ m → m ≤ 166666 →
  ∃ a b c : ℕ, a+b+c = m ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    ((6*a-1).Prime ∧ (6*a+1).Prime) ∧
    ((6*b-1).Prime ∧ (6*b+1).Prime) ∧
    ((6*c-1).Prime ∧ (6*c+1).Prime)

def H2 : Prop := ∀ m : ℕ, 166666 < m →
  let S := (range (m+1)).filter fun a => (6*a-1).Prime ∧ (6*a+1).Prime
  3 * (S.filter fun a => 2*a ≤ m).card <
    ((S ×ˢ S ×ˢ S).filter fun t => t.1 + t.2.1 + t.2.2 = m).card

open OMA.S_oeis_a179892

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/351658 (bit lemmas)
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

private theorem seed_prime {p : ℕ} (hp : p < 1002001)
    (h : (if p ≤ 1000 then decide p.Prime else decide (p.Coprime (Nat.factorial 1000))) = true) :
    p.Prime := by
  split at h
  · exact of_decide_eq_true h
  · have hc : p.Coprime (Nat.factorial 1000) := of_decide_eq_true h
    have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 1001 ≤ p.minFac by omega) 2
    omega

private def ok (p : ℕ) : Bool :=
  decide (p < 1002001) &&
    (if p ≤ 1000 then decide p.Prime else decide (p.Coprime (Nat.factorial 1000)))

private def addChoices (m : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun p acc => (m <<< p) ||| acc) 0

private theorem choose {m n : ℕ} {xs : List ℕ} (h : (addChoices m xs).testBit n = true) :
    ∃ p ∈ xs, ∃ t, n = p+t ∧ m.testBit t = true := by
  obtain ⟨p,hp,hit⟩ := (bit_union xs (fun p => m <<< p) n).mp h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨p,hp,n-p,by omega,hit.2⟩

private def bits (xs : List ℕ) : ℕ :=
  xs.foldr (fun a m => 2^a ||| m) 0

private theorem owns (xs : List ℕ) (i : ℕ) :
    (bits xs).testBit i = true ↔ i ∈ xs := by
  unfold bits
  rw [bit_union xs (fun a => 2^a)]
  simp [Nat.testBit_two_pow]

private theorem separate {A B : List ℕ} (h : bits A &&& bits B = 0)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y := by
  intro eq
  subst y
  have e := congrArg (fun n : ℕ => n.testBit x) h
  simp [Nat.testBit_and, (owns A x).mpr hx, (owns B x).mpr hy] at e

private def okPair (a : ℕ) := ok (6*a-1) && ok (6*a+1)

private theorem ok_sound {p : ℕ} (h : ok p = true) : p.Prime := by
  rw [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact seed_prime h.1 h.2

private theorem both {xs : List ℕ} (h : xs.all okPair = true) {x : ℕ} (hx : x ∈ xs) :
    (6*x-1).Prime ∧ (6*x+1).Prime := by
  have he := List.all_eq_true.mp h x hx
  rw [okPair,Bool.and_eq_true] at he
  exact ⟨ok_sound he.1,ok_sound he.2⟩

private def windowMask : ℕ := ((2^166539-1 : ℕ) <<< 128)

private theorem window (m width : ℕ) (lo : 128 ≤ m) (hi : m ≤ 127 + width) :
    ((2^width-1 : ℕ) <<< 128).testBit m = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

private def validates (mask : ℕ) (A B C : List ℕ) : Prop :=
  A.all okPair = true ∧ B.all okPair = true ∧ C.all okPair = true ∧
  bits A &&& bits B = 0 ∧ bits B &&& bits C = 0 ∧ bits C &&& bits A = 0 ∧
  mask &&& addChoices (addChoices (bits A) B) C = mask

private theorem sound (A B C : List ℕ) (mask m : ℕ) (hit : mask.testBit m = true)
    (h : validates mask A B C) : ∃ a b c : ℕ, a+b+c = m ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    ((6*a-1).Prime ∧ (6*a+1).Prime) ∧
    ((6*b-1).Prime ∧ (6*b+1).Prime) ∧
    ((6*c-1).Prime ∧ (6*c+1).Prime) := by
  obtain ⟨ha,hb,hc,hab,hbc,hca,cover⟩ := h
  have he := congrArg (fun n : ℕ => n.testBit m) cover
  change (mask &&& addChoices (addChoices (bits A) B) C).testBit m =
    mask.testBit m at he
  rw [Nat.testBit_and,hit,Bool.true_and] at he
  obtain ⟨c,hc',t,e₁,h₁⟩ := choose he
  obtain ⟨b,hb',a,e₂,h₂⟩ := choose h₁
  have ha' := (owns A a).mp h₂
  exact ⟨a,b,c,by omega,separate hab ha' hb',separate hbc hb' hc',separate hca hc' ha',
    both ha ha',both hb hb',both hc hc'⟩

private def firstIndices : List ℕ :=
  [3, 30, 33, 40, 45, 77, 95, 103, 138, 177, 217, 238, 242, 283, 313, 338, 347, 352, 357, 385,
  390, 443, 467, 528, 562, 590, 597, 612, 628, 637, 670, 675, 688, 693, 703, 773, 775, 907, 920,
  978, 980, 1033, 1050, 1075, 1115, 1117, 1130, 1132, 1202, 1218, 1222, 1243, 1293, 1335, 1370,
  1372, 1382, 1405, 1433, 1470, 1477, 1507, 1547, 1557, 1570, 1613, 1620, 1673, 1690, 1750,
  1810, 1815, 1843, 1845, 1892, 1953, 1963, 2102, 2167, 2223, 2282, 2293, 2305, 2408, 2545,
  2548, 2560, 2608, 2622, 2623, 2727, 2830, 2838, 2868, 2903, 2958, 2965, 2998, 3008, 3022,
  3048, 3052, 3180, 3190, 3197, 3230, 3257, 3283, 3292, 3327]

private def secondIndices : List ℕ :=
  [1, 2, 5, 10, 12, 17, 18, 23, 38, 52, 87, 110, 135, 143, 147, 170, 192, 205, 215, 248, 298,
  312, 325, 378, 397, 432, 448, 455, 500, 555, 577, 578, 593, 655, 667, 723, 753, 800, 828, 837,
  903, 913, 940, 957, 1022, 1060, 1092, 1095, 1265, 1423, 1500, 1540, 1573, 1577, 1605, 1643,
  1682, 1712, 1717, 1738, 1853, 1862, 1925, 1972, 2018, 2040, 2042, 2090, 2168, 2233, 2287,
  2313, 2317, 2333, 2347, 2427, 2432, 2478, 2607, 2662, 2677, 2705, 2742, 2782, 2865, 2882,
  2915, 2933, 2973, 2985, 2987, 2993, 3007, 3087, 3152, 3153]

private def thirdIndices : List ℕ :=
  [7, 25, 32, 58, 70, 100, 107, 1127, 1990, 2153, 2203, 2322, 2438, 2597, 2817, 6867, 8200,
  8573, 9537, 10015, 13090, 13507, 13940, 14422, 17332, 17827, 18413, 21443, 21952, 22487,
  22985, 24252, 26150, 27195, 27837, 28542, 30090, 31027, 32148, 33478, 35672, 36330, 36923,
  37485, 40362, 40985, 41522, 42268, 43502, 45785, 46368, 46987, 48155, 48745, 51233, 51928,
  52393, 52995, 53490, 54490, 56268, 57040, 58322, 59558, 60875, 61632, 62382, 63665, 65018,
  66253, 67422, 68072, 70032, 70625, 71650, 73750, 74377, 75135, 76428, 77912, 79230, 79802,
  80692, 81377, 83227, 83988, 85432, 86103, 87160, 88302, 89248, 89775, 91740, 92403, 94502,
  95140, 95697, 98242, 98908, 100160, 100922, 101435, 104277, 104948, 105577, 106220, 106925,
  108833, 110198, 110778, 111430, 112212, 113508, 115192, 115833, 118037, 118695, 119408,
  120220, 122413, 123097, 123783, 124458, 125953, 127538, 128333, 128875, 130910, 131700,
  132352, 132928, 135440, 136220, 136818, 138618, 139365, 140030, 140700, 141558, 143213,
  143818, 144543, 145903, 147117, 148477, 149193, 149982, 152108, 153457, 154047, 155510,
  156342, 157143, 159240, 160020, 160557, 161352, 162027, 163483]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem checked : validates windowMask firstIndices secondIndices thirdIndices := by
  unfold validates
  decide +kernel

theorem H1_holds : H1 := by
  intro m lo hi
  exact sound firstIndices secondIndices thirdIndices windowMask m (window m 166539 lo hi) checked

/- For a repeated index a the third index has to be m - 2a.
There are only three possible positions for that third index. -/
private theorem extract (S : Finset ℕ) (m : ℕ)
    (many : 3 * (S.filter fun a => 2*a ≤ m).card <
      ((S ×ˢ S ×ˢ S).filter fun t => t.1 + t.2.1 + t.2.2 = m).card) :
    ∃ a b c : ℕ, a+b+c = m ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S := by
  let D := S.filter fun a => 2*a ≤ m
  let A := D.image fun a => (a,a,m-2*a)
  let B := D.image fun a => (m-2*a,a,a)
  let C := D.image fun a => (a,m-2*a,a)
  have small : (A ∪ B ∪ C).card ≤ 3 * D.card := by
    have hA : A.card ≤ D.card := card_image_le
    have hB : B.card ≤ D.card := card_image_le
    have hC : C.card ≤ D.card := card_image_le
    have h₁ := card_union_le (A ∪ B) C
    have h₂ := card_union_le A B
    omega
  obtain ⟨⟨a,b,c⟩,mem,out⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt many)
  obtain ⟨h,e⟩ := mem_filter.mp mem
  obtain ⟨ha,hbc⟩ := mem_product.mp h
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  change a+b+c = m at e
  refine ⟨a,b,c,e,?_,?_,?_,ha,hb,hc⟩
  · intro eq
    subst b
    apply out
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨a,mem_filter.mpr ⟨ha,by omega⟩,by simp [show m-2*a = c by omega]⟩))
  · intro eq
    subst c
    apply out
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨b,mem_filter.mpr ⟨hb,by omega⟩,by simp [show m-2*b = a by omega]⟩))
  · intro eq
    subst c
    apply out
    exact mem_union_right _ (mem_image.mpr
      ⟨a,mem_filter.mpr ⟨ha,by omega⟩,by simp [show m-2*a = b by omega]⟩)

private theorem endpoints {a : ℕ} (h : (6*a-1).Prime ∧ (6*a+1).Prime) :
    0 < a ∧ IsTwinPrimeMember (6*a-1) ∧ IsTwinPrimeMember (6*a+1) := by
  have h₀ := h.1.two_le
  refine ⟨by omega,⟨h.1,Or.inl ?_⟩,h.2,Or.inr ⟨by omega,?_⟩⟩
  · rw [show 6*a-1+2 = 6*a+1 by omega]
    exact h.2
  · rw [show 6*a+1-2 = 6*a-1 by omega]
    exact h.1

private theorem sortThree {a b c n : ℕ} (ha : IsTwinPrimeMember a)
    (hb : IsTwinPrimeMember b) (hc : IsTwinPrimeMember c)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (e : a+b+c = n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p+q+r = n := by
  rcases lt_or_gt_of_ne ab with h|h
  · by_cases t : b < c
    · exact ⟨a,b,c,ha,hb,hc,h,t,e⟩
    by_cases u : a < c
    · exact ⟨a,c,b,ha,hc,hb,u,by omega,by omega⟩
    exact ⟨c,a,b,hc,ha,hb,by omega,h,by omega⟩
  · by_cases t : a < c
    · exact ⟨b,a,c,hb,ha,hc,h,t,by omega⟩
    by_cases u : b < c
    · exact ⟨b,c,a,hb,hc,ha,u,by omega,by omega⟩
    exact ⟨c,b,a,hc,hb,ha,by omega,h,by omega⟩

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a179892_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro small large n hn _ odd
  let m := (n+1)/6
  have lower : 128 ≤ m := by unfold m; omega
  have rep : ∃ a b c : ℕ, a+b+c = m ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      ((6*a-1).Prime ∧ (6*a+1).Prime) ∧
      ((6*b-1).Prime ∧ (6*b+1).Prime) ∧
      ((6*c-1).Prime ∧ (6*c+1).Prime) := by
    by_cases hi : m ≤ 166666
    · exact small m lower hi
    obtain ⟨a,b,c,e,ab,bc,ca,ha,hb,hc⟩ := extract
      ((range (m+1)).filter fun i => (6*i-1).Prime ∧ (6*i+1).Prime) m
      (large m (by omega))
    exact ⟨a,b,c,e,ab,bc,ca,(mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩
  obtain ⟨a,b,c,e,ab,bc,ca,ha,hb,hc⟩ := rep
  obtain ⟨pa,al,au⟩ := endpoints ha
  obtain ⟨pb,bl,bu⟩ := endpoints hb
  obtain ⟨pc,_,cu⟩ := endpoints hc
  obtain ⟨k,hk⟩ := odd
  have cases : n+1 = 6*m ∨ n = 6*m+1 ∨ n = 6*m+3 := by unfold m; omega
  rcases cases with h|h|h
  · exact sortThree al bl cu (by omega) (by omega) (by omega) (by omega)
  · exact sortThree al bu cu (by omega) (by omega) (by omega) (by omega)
  · exact sortThree au bu cu (by omega) (by omega) (by omega) (by omega)

end OMA.R_oeis_a179892_R1_H2_R1_H2_R1_H2_R1_H2_R1
