import OMAReductions.R_oeis_a131394_R2_H2_R1

/-!
H1: for every k ≤ 300 the value a(1648) = 2290 exceeds all earlier values (at most 1940) by more than k.
The moves were computed outside Lean. Lean only checks each move with a few bit operations on the histories.
-/


namespace OMA.Sol_oeis_a131394_jump

open OMA.S_oeis_a131394
open scoped Classical

structure M where
  cur : Nat
  neg : Bool
  dm : Nat
  S : Nat
  R : Nat
  P : Nat
  N : Nat

def ones (x lo n : Nat) : Bool := ((x >>> lo) &&& (2^n - 1)) == (2^n - 1)

lemma ones_spec {x lo n : Nat} (h : ones x lo n = true) (j : Nat) (h1 : lo ≤ j) (h2 : j < lo + n) :
    x.testBit j = true := by
  have e : (x >>> lo) &&& (2^n - 1) = 2^n - 1 := eq_of_beq h
  have t := congrArg (fun z => Nat.testBit z (j - lo)) e
  have h3 : j - lo < n := by omega
  have h4 : lo + (j - lo) = j := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, h3, h4,
    decide_true, Bool.and_true] at t
  exact t

lemma bit_set (x k i : Nat) : (x ||| 2^k).testBit i = true ↔ x.testBit i = true ∨ k = i := by
  simp [Nat.testBit_or, Nat.testBit_two_pow]

def low (m : M) : Nat := if m.neg then m.dm + 1 else 1
def usedDown (m : M) : Nat := m.N ||| (m.R >>> (4096 - m.cur))
def usedUp (m : M) : Nat := m.P ||| (m.S >>> m.cur)

/-- A move is coded as 2 * size + 1 (down) or 2 * size (up). -/
def ok (m : M) (c : Nat) : Bool :=
  decide (m.cur ≤ 4096) &&
  (if c % 2 = 1 then
    decide (low m ≤ c / 2) && decide (c / 2 + 2 ≤ m.cur) && !((usedDown m).testBit (c / 2)) &&
      ones (usedDown m) (low m) (c / 2 - low m)
  else
    ones (usedDown m) (low m) (m.cur - 1 - low m) && decide (0 < c / 2) &&
      !((usedUp m).testBit (c / 2)) && ones (usedUp m) 1 (c / 2 - 1) && decide (m.cur + c / 2 ≤ 4096))

def mv (m : M) (c : Nat) : M :=
  if c % 2 = 1 then
    ⟨m.cur - c / 2, true, c / 2, m.S ||| 2^(m.cur - c / 2), m.R ||| 2^(4096 - (m.cur - c / 2)),
      m.P, m.N ||| 2^(c / 2)⟩
  else
    ⟨m.cur + c / 2, false, c / 2, m.S ||| 2^(m.cur + c / 2), m.R ||| 2^(4096 - (m.cur + c / 2)),
      m.P ||| 2^(c / 2), m.N⟩

structure Rel (m : M) (s : State) : Prop where
  cur : m.cur = s.current
  delta : s.delta = if m.neg then -(m.dm : Int) else (m.dm : Int)
  S : ∀ y : Nat, m.S.testBit y = true ↔ y ∈ s.positions
  R : ∀ y : Nat, y ≤ 4096 → (m.R.testBit (4096 - y) = true ↔ y ∈ s.positions)
  P : ∀ j : Nat, m.P.testBit j = true ↔ (j : Int) ∈ s.deltas
  N : ∀ j : Nat, m.N.testBit j = true ↔ 0 < j ∧ -(j : Int) ∈ s.deltas

lemma step_ok (m : M) (s : State) (c : Nat) (h : Rel m s) (hc : ok m c = true) :
    Rel (mv m c) (OMA.S_oeis_a131394.next s) := by
  have hcur := h.cur
  unfold ok at hc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hb, hc⟩ := hc
  have hs : ∀ z : Nat, z < s.current → ((usedDown m).testBit (s.current - z) = true ↔
      ((z : Int) - (s.current : Int) ∈ s.deltas ∨ z ∈ s.positions)) := by
    intro z hz
    have e1 : 4096 - m.cur + (s.current - z) = 4096 - z := by omega
    have e2 : -((s.current - z : Nat) : Int) = (z : Int) - (s.current : Int) := by omega
    have e3 : 0 < s.current - z := by omega
    unfold usedDown
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, e1, h.N, h.R z (by omega), e2]
    simp only [e3, true_and]
  have hlow : ∀ z ∈ down s, low m ≤ s.current - z := by
    intro z hz
    obtain ⟨hr, _, _, _, hd⟩ := Finset.mem_filter.mp hz
    have hzc := Finset.mem_range.mp hr
    have hdel := h.delta
    unfold low
    cases hneg : m.neg
    · simp; omega
    · simp [hneg] at hdel ⊢
      by_cases h0 : m.dm = 0
      · omega
      · have := hd (by omega)
        omega
  have hlow1 : 1 ≤ low m := by
    unfold low
    split <;> omega
  by_cases hodd : c % 2 = 1
  · rw [if_pos hodd] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hlo, hv2⟩, hfree⟩, hall⟩ := hc
    have hyc : m.cur - c / 2 < s.current := by omega
    have hcy : s.current - (m.cur - c / 2) = c / 2 := by omega
    have hmem : m.cur - c / 2 ∈ down s := by
      have hnot : ¬(((m.cur - c / 2 : Nat) : Int) - (s.current : Int) ∈ s.deltas ∨
          m.cur - c / 2 ∈ s.positions) := by
        intro hh
        have := (hs _ hyc).2 hh
        rw [hcy, hfree] at this
        exact Bool.false_ne_true this
      rw [not_or] at hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hyc, by omega, hnot.2, hnot.1, ?_⟩
      intro hneg
      have hdel := h.delta
      cases hn : m.neg
      · simp [hn] at hdel
        omega
      · simp [hn] at hdel
        unfold low at hlo
        simp [hn] at hlo
        omega
    have hmax : ∀ z ∈ down s, z ≤ m.cur - c / 2 := by
      intro z hz
      by_contra hgt
      obtain ⟨hr, _, hp, hd, _⟩ := Finset.mem_filter.mp hz
      have hzc := Finset.mem_range.mp hr
      have hl := hlow z hz
      have hbit := ones_spec hall (s.current - z) hl (by omega)
      rcases (hs z hzc).1 hbit with hh | hh
      · exact hd hh
      · exact hp hh
    have ht : target s = m.cur - c / 2 := by
      have hne : (down s).Nonempty := ⟨_, hmem⟩
      unfold target
      rw [dif_pos hne]
      exact le_antisymm (Finset.max'_le _ _ _ hmax) (Finset.le_max' _ _ hmem)
    have hd : ((m.cur - c / 2 : Nat) : Int) - (s.current : Int) = -((c / 2 : Nat) : Int) := by omega
    have hn : OMA.S_oeis_a131394.next s = ⟨m.cur - c / 2, -((c / 2 : Nat) : Int),
        insert (m.cur - c / 2) s.positions, insert (-((c / 2 : Nat) : Int)) s.deltas⟩ := by
      simp only [OMA.S_oeis_a131394.next, ht, hd]
    have hm : mv m c = ⟨m.cur - c / 2, true, c / 2, m.S ||| 2^(m.cur - c / 2),
        m.R ||| 2^(4096 - (m.cur - c / 2)), m.P, m.N ||| 2^(c / 2)⟩ := by
      unfold mv
      rw [if_pos hodd]
    have hv0 : 0 < c / 2 := by omega
    have hy4 : m.cur - c / 2 ≤ 4096 := by omega
    rw [hn, hm]
    generalize m.cur - c / 2 = y at hy4 ⊢
    generalize c / 2 = v at hv0 ⊢
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro z
      show (m.S ||| 2^y).testBit z = true ↔ z ∈ insert y s.positions
      rw [bit_set, h.S, Finset.mem_insert]
      constructor
      · rintro (q | q)
        · exact Or.inr q
        · exact Or.inl q.symm
      · rintro (q | q)
        · exact Or.inr q.symm
        · exact Or.inl q
    · intro z hz
      show (m.R ||| 2^(4096 - y)).testBit (4096 - z) = true ↔ z ∈ insert y s.positions
      have e : (4096 - y = 4096 - z) ↔ z = y := by omega
      rw [bit_set, h.R z hz, Finset.mem_insert, e]
      exact or_comm
    · intro j
      show m.P.testBit j = true ↔ (j : Int) ∈ insert (-(v : Int)) s.deltas
      have e : (j : Int) ≠ -(v : Int) := by omega
      rw [h.P, Finset.mem_insert]
      simp only [e, false_or]
    · intro j
      show (m.N ||| 2^v).testBit j = true ↔ 0 < j ∧ -(j : Int) ∈ insert (-(v : Int)) s.deltas
      have e : (-(j : Int) = -(v : Int)) ↔ v = j := by omega
      rw [bit_set, h.N, Finset.mem_insert, e]
      constructor
      · rintro (⟨q, r⟩ | q)
        · exact ⟨q, Or.inr r⟩
        · exact ⟨by omega, Or.inl q⟩
      · rintro ⟨q, r | r⟩
        · exact Or.inr r
        · exact Or.inl ⟨q, r⟩
  · rw [if_neg hodd] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hall, hv0⟩, hfree⟩, hup⟩, hy4⟩ := hc
    have hne : ¬(down s).Nonempty := by
      rintro ⟨z, hz⟩
      obtain ⟨hr, h1, hp, hd, _⟩ := Finset.mem_filter.mp hz
      have hzc := Finset.mem_range.mp hr
      have hl := hlow z hz
      have hbit := ones_spec hall (s.current - z) hl (by omega)
      rcases (hs z hzc).1 hbit with hh | hh
      · exact hd hh
      · exact hp hh
    have hu : ∀ k : Nat, (usedUp m).testBit k = true ↔
        ((k : Int) ∈ s.deltas ∨ s.current + k ∈ s.positions) := by
      intro k
      unfold usedUp
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight, h.P, h.S, hcur]
    have hv : upOK s (c / 2) := by
      have hnot : ¬(((c / 2 : Nat) : Int) ∈ s.deltas ∨ s.current + c / 2 ∈ s.positions) := by
        intro hh
        have := (hu _).2 hh
        rw [hfree] at this
        exact Bool.false_ne_true this
      rw [not_or] at hnot
      exact ⟨hv0, hnot.1, hnot.2⟩
    have hinf : sInf {r | upOK s r} = c / 2 := by
      have hv' : c / 2 ∈ {r | upOK s r} := hv
      refine le_antisymm (Nat.sInf_le hv') (le_csInf ⟨_, hv'⟩ ?_)
      intro k hk
      obtain ⟨hk0, hkd, hkp⟩ := (show upOK s k from hk)
      by_contra hlt
      have hbit := ones_spec hup k (by omega) (by omega)
      rcases (hu k).1 hbit with hh | hh
      · exact hkd hh
      · exact hkp hh
    have ht : target s = m.cur + c / 2 := by
      unfold target
      rw [dif_neg hne, hinf, hcur]
    have hd : ((m.cur + c / 2 : Nat) : Int) - (s.current : Int) = ((c / 2 : Nat) : Int) := by omega
    have hn : OMA.S_oeis_a131394.next s = ⟨m.cur + c / 2, ((c / 2 : Nat) : Int),
        insert (m.cur + c / 2) s.positions, insert ((c / 2 : Nat) : Int) s.deltas⟩ := by
      simp only [OMA.S_oeis_a131394.next, ht, hd]
    have hm : mv m c = ⟨m.cur + c / 2, false, c / 2, m.S ||| 2^(m.cur + c / 2),
        m.R ||| 2^(4096 - (m.cur + c / 2)), m.P ||| 2^(c / 2), m.N⟩ := by
      unfold mv
      rw [if_neg hodd]
    rw [hn, hm]
    generalize m.cur + c / 2 = y at hy4 ⊢
    generalize c / 2 = v at hv0 ⊢
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro z
      show (m.S ||| 2^y).testBit z = true ↔ z ∈ insert y s.positions
      rw [bit_set, h.S, Finset.mem_insert]
      constructor
      · rintro (q | q)
        · exact Or.inr q
        · exact Or.inl q.symm
      · rintro (q | q)
        · exact Or.inr q.symm
        · exact Or.inl q
    · intro z hz
      show (m.R ||| 2^(4096 - y)).testBit (4096 - z) = true ↔ z ∈ insert y s.positions
      have e : (4096 - y = 4096 - z) ↔ z = y := by omega
      rw [bit_set, h.R z hz, Finset.mem_insert, e]
      exact or_comm
    · intro j
      show (m.P ||| 2^v).testBit j = true ↔ (j : Int) ∈ insert (v : Int) s.deltas
      have e : ((j : Int) = (v : Int)) ↔ v = j := by omega
      rw [bit_set, h.P, Finset.mem_insert, e]
      exact or_comm
    · intro j
      show m.N.testBit j = true ↔ 0 < j ∧ -(j : Int) ∈ insert (v : Int) s.deltas
      rw [h.N, Finset.mem_insert]
      constructor
      · rintro ⟨q, r⟩
        exact ⟨q, Or.inr r⟩
      · rintro ⟨q, r | r⟩
        · omega
        · exact ⟨q, r⟩

/-- Evaluate a number before going on, so the kernel does not pile up unevaluated histories. -/
def force (x : Nat) (k : Nat → Option M) : Option M :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

lemma force_eq (x : Nat) (k : Nat → Option M) : force x k = k x := by
  cases x <;> rfl

def run : List Nat → M → Option M
  | [], m => some m
  | c :: l, m =>
    if ok m c then
      force (mv m c).cur fun q => force (mv m c).dm fun b => force (mv m c).S fun S =>
      force (mv m c).R fun R => force (mv m c).P fun P => force (mv m c).N fun N =>
      run l ⟨q, (mv m c).neg, b, S, R, P, N⟩
    else none

lemma traj_succ (n : Nat) : trajectory (n + 1) = OMA.S_oeis_a131394.next (trajectory n) := rfl

lemma run_ok (l : List Nat) : ∀ (m m' : M) (n : Nat), Rel m (trajectory n) → run l m = some m' →
    Rel m' (trajectory (n + l.length)) := by
  induction l with
  | nil =>
    intro m m' n h hr
    simp only [run, Option.some.injEq] at hr
    subst hr
    simpa using h
  | cons c l ih =>
    intro m m' n h hr
    rw [run] at hr
    split at hr
    case isTrue hc =>
      simp only [force_eq] at hr
      have hstep := step_ok m _ c h hc
      rw [← traj_succ] at hstep
      have := ih (mv m c) m' (n + 1) hstep hr
      have e : n + (c :: l).length = n + 1 + l.length := by
        rw [List.length_cons]
        omega
      rw [e]
      exact this
    case isFalse => simp at hr

def m0 : M := ⟨1, false, 0, 2^1, 2^4095, 2^0, 0⟩

lemma rel0 : Rel m0 (trajectory 0) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro y
    show (2^1 : Nat).testBit y = true ↔ y ∈ ({1} : Finset Nat)
    rw [Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
    exact eq_comm
  · intro y hy
    show (2^4095 : Nat).testBit (4096 - y) = true ↔ y ∈ ({1} : Finset Nat)
    rw [Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
    omega
  · intro j
    show (2^0 : Nat).testBit j = true ↔ (j : Int) ∈ ({0} : Finset Int)
    rw [Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
    omega
  · intro j
    show (0 : Nat).testBit j = true ↔ 0 < j ∧ -(j : Int) ∈ ({0} : Finset Int)
    rw [Nat.zero_testBit, Finset.mem_singleton]
    constructor
    · intro q
      exact absurd q Bool.false_ne_true
    · rintro ⟨q, r⟩
      omega

def l0 : List Nat := [2,4,3,6,8,5,7,12,9,10,14,11,16,13,15,18,20,17,22,21,24,19,23,26,28,27,30,25,31,34,32,29,35,36,38,33,40,39,42,47,44,37,46,41,43,48,45,50,52,49,54,53,56,51,55,64,58,57,60,59,62,75,68,73,66,79,70,67,72,83,74,77,80,85,78,93,76,82,71,84,89,86,65,88,61,63,90,81,92,97,98,103,94,69,96,127,108,111,112,115]
def l1 : List Nat := [100,105,102,101,118,123,124,104,87,145,128,106,95,110,91,99,114,107,116,109,120,113,122,117,126,121,130,133,136,131,134,143,132,137,148,151,152,157,138,141,142,153,140,139,146,155,144,147,150,135,162,175,176,185,156,161,190,154,119,125,158,129,160,149,164,159,166,169,170,173,168,177,172,171,180,187,178,189,174,163,186,195,196,199,200,205,182,191,188,193,184,179,212,211,214,221,194,201,224,223]
def l2 : List Nat := [192,203,198,197,234,239,240,243,244,247,248,251,252,257,202,213,204,207,208,206,215,210,209,216,225,218,217,220,219,222,229,230,233,236,245,226,231,228,227,250,255,256,249,254,165,271,268,232,167,181,238,235,242,237,260,241,246,261,262,265,270,273,274,279,258,269,284,277,282,287,288,295,296,301,302,305,306,309,310,253,264,183,266,259,272,263,276,267,278,275,280,283,286,281,290,285,292,289,294,291]
def l3 : List Nat := [298,293,300,297,304,299,308,303,312,307,314,311,316,313,318,315,320,317,322,319,324,321,326,323,328,327,330,325,332,331,334,339,336,345,338,343,340,349,344,341,348,357,342,347,368,373,346,351,356,359,350,355,384,387,352,363,354,365,358,353,360,371,364,369,362,377,370,333,392,395,396,421,380,385,366,379,372,375,440,437,438,447,374,381,376,383,378,389,382,451,388,391,386,453,390,393,394,397,398,401]
def l4 : List Nat := [402,405,406,409,410,329,400,335,468,459,460,455,456,467,470,475,472,457,462,485,482,629,414,417,418,423,404,403,422,427,408,411,432,412,337,513,442,416,367,420,399,424,413,426,407,428,419,430,439,434,443,436,441,444,461,446,429,450,471,452,449,474,463,458,465,466,489,448,425,454,481,464,469,478,483,476,487,504,501,508,511,512,491,492,527,480,493,484,477,486,499,490,495,488,479,494,503,506,497,536]
def l5 : List Nat := [535,538,361,496,415,573,498,500,431,502,433,435,510,473,514,505,516,519,520,523,518,521,526,529,530,537,522,525,528,531,524,533,550,545,546,539,542,553,532,541,562,561,564,507,566,555,558,557,560,565,568,575,572,571,574,583,584,645,634,637,534,543,540,549,544,547,548,551,606,589,650,653,654,657,658,663,664,667,668,679,680,683,684,689,552,559,554,556,563,570,567,576,569,578,593,580,577,582,591,588]
def l6 : List Nat := [587,590,579,586,445,695,692,699,702,592,509,783,700,594,515,596,517,598,581,600,585,602,595,597,604,601,608,599,610,603,612,605,614,607,616,609,618,611,620,613,622,615,624,617,626,619,628,621,630,623,632,625,636,627,638,631,640,633,642,635,644,639,646,641,648,643,652,647,660,649,656,651,662,655,666,659,670,661,672,665,674,669,676,671,678,681,682,685,686,691,694,701,688,693,690,705,696,687,698,703]
def l7 : List Nat := [710,713,716,725,704,709,706,711,734,707,708,735,736,743,744,747,748,753,712,715,756,759,714,717,720,723,764,769,770,773,718,729,722,719,728,727,778,787,726,731,732,739,724,733,730,741,738,737,742,751,740,721,802,801,804,813,810,821,752,745,816,831,754,757,834,837,838,843,746,749,750,761,856,849,850,855,858,861,862,869,758,763,868,867,762,771,760,775,772,767,888,879,880,893,766,779,784,781,768,777]
def l8 : List Nat := [790,789,908,901,902,917,918,921,922,925,926,931,932,935,774,785,776,791,780,765,944,939,940,945,946,955,958,961,786,793,970,967,782,795,788,799,792,794,797,798,805,796,803,800,807,812,811,808,815,806,817,814,809,826,829,830,823,824,835,836,845,818,825,820,819,828,827,848,857,822,839,832,841,842,833,840,853,846,859,844,851,852,863,854,755,860,895,864,881,866,865,870,875,872,885,876,871,882,899,892]
def l9 : List Nat := [873,886,911,904,907,894,883,896,923,928,927,930,847,874,949,924,941,934,947,878,877,948,929,936,951,952,963,956,959,960,965,884,887,972,957,962,981,976,979,980,985,990,993,994,997,890,897,1006,1003,898,905,1010,1013,1014,1017,900,909,1026,673,977,978,987,988,1001,1002,989,992,906,675,677,910,889,912,891,914,903,916,913,920,919,1046,1025,1028,1031,1032,1037,1038,1043,1036,1039,1048,1051,1052,1055,1050,1061,1066,1073,1074,1063]
def l10 : List Nat := [1064,1079,1080,1083,1084,1091,942,953,938,937,1100,1095,1096,1101,1102,697,950,915,954,933,964,943,966,969,974,971,968,975,982,973,984,983,986,991,996,1007,998,1005,1000,1009,1004,999,1012,1015,1018,1011,1016,995,1008,1041,1022,1029,1020,1023,1040,1045,1042,1047,1044,1049,1024,1019,1056,1053,1034,1057,1030,1021,1058,1065,1062,1059,1068,1075,1076,1081,1072,1077,1086,1067,1070,1089,1090,1027,1054,1033,1060,1035,1078,1069,1082,1071,1088,1085,1092,1087,1094,1097,1098,1093]
def l11 : List Nat := [1104,1099,1106,1103,1108,1105,1110,1107,1112,1109,1114,1111,1116,1113,1118,1115,1120,1117,1122,1119,1124,1121,1126,1123,1128,1125,1130,1127,1132,1129,1134,1131,1136,1133,1138,1135,1140,1137,1142,1139,1144,1141,1146,1143,1148,1145,1150,1147,1152,1149,1154,1151,1156,1153,1158,1155,1160,1157,1162,1159,1164,1161,1166,1163,1168,1165,1170,1167,1172,1169,1174,1171,1176,1173,1178,1175,1180,1177,1182,1179,1184,1181,1186,1183,1188,1185,1190,1187,1192,1189,1194,1191,1196,1193,1198,1195,1200,1197,1202,1199]
def l12 : List Nat := [1204,1201,1206,1203,1208,1205,1210,1207,1212,1209,1214,1211,1216,1213,1218,1215,1220,1217,1222,1219,1224,1221,1226,1223,1228,1225,1230,1227,1232,1229,1234,1231,1236,1233,1238,1235,1240,1237,1242,1239,1244,1241,1246,1243,1248,1247,1250,1245,1252,1249,1254,1251,1256,1253,1258,1255,1260,1259,1262,1257,1264,1261,1266,1263,1268,1265,1270,1267,1272,1271,1274,1269,1276,1273,1278,1277,1280,1275,1282,1279,1284,1281,1286,1293,1288,1301,1290,1295,1292,1305,1294,1291,1298,1307,1296,1313,1300,1289,1306,1311]
def l13 : List Nat := [1322,1335,1308,1317,1302,1299,1304,1321,1312,1325,1314,1319,1310,1287,1324,1337,1334,1339,1316,1329,1320,1333,1328,1341,1326,1323,1318,1303,1330,1343,1354,1347,1384,1405,1332,1345,1336,1349,1338,1331,1352,1357,1340,1353,1344,1361,1342,1351,1346,1327,1376,1369,1438,1415,1418,1423,1424,1457,1348,1373,1360,1365,1350,1355,1356,1377,1358,1363,1366,1315,1362,1371,1470,1479,1364,1381,1382,1387,1368,1389,1372,1385,1370,1367,1386,1383,1380,1393,1416,1421,1374,1379,1388,1397,1378,1375,1548,1505,1506,1511]
def l14 : List Nat := [1512,1561,1396,1401,1392,1409,1390,1395,1400,1413,1394,1391,1398,1407,1404,1417,1406,1403,1408,1425,1410,1359,1574,1571,1572,1581,1582,1595,1412,1441,1428,1433,1402,1411,1420,1429,1454,1451,1640,1649,1414,1419,1432,1445,1426,1431,1422,1435,1430,1439,1436,1449,1442,1427,1440,1447,1434,1437,1452,1463,1474,1443,1672,1663,1664,1701,1464,1473,1710,1713,1444,1453,1446,1455,1448,1459,1450,1461,1456,1465,1458,1533,1460,1467,1472,1469,1466,1475,1462,1471,1476,1697,1468,1667,1526,1529,1478,1481,1536,1543]
def l15 : List Nat := [1480,1483,1546,1551,1484,1487,1554,1557,1482,1485,1560,1563,1564,1567,1568,1573,1486,1491,1488,1493,1490,1489,1494,1499,1584,1587,1492,1495,1590,1593,1594,1597,1496,1501,1498,1497,1600,1605,1606,1609,1500,1503,1612,1615,1502,1507,1504,1509,1624,1619,1622,1627,1628,1633,1508,1513,1638,1637,1642,1647,1510,1517,1514,1519,1516,1515,1650,1645,1646,1657,1660,1669,1518,1521,1522,1525,1520,1523,1528,1531,1532,1535,1524,1527,1682,1665,1666,1671,1674,1695,1530,1537,1534,1539,1702,1705,1538,1541,1712,1703]
def l16 : List Nat := [1700,1699,1704,1711,1714,1723,1540,1545,1542,1547,1544,1549,1732,1727,1730,1735,1736,1729,1734,1747,1742,1745,1746,1749,1550,1553,1754,1757,1552,1555,1760,1763,1764,1767,1556,1559,1770,1773,1558,1565,1562,1569,1566,1575,1570,1577,1578]
def moves : List Nat := l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14 ++ l15 ++ l16
def lastMove : Nat := 1576

def good : Bool :=
  match run moves m0 with
  | some m => decide (m.S < 2^1941) && ok m lastMove && ((mv m lastMove).cur == 2290)
  | none => false

set_option maxRecDepth 100000 in
lemma good_true : good = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma len : moves.length = 1647 := by decide +kernel

end OMA.Sol_oeis_a131394_jump

-- Credit: @TurtlesMaster1
set_option maxRecDepth 100000 in
open OMA.S_oeis_a131394 OMA.Sol_oeis_a131394_jump in
theorem OMA.solution : OMA.R_oeis_a131394_R2_H2_R1.H1 := by
  intro k hk
  have h := good_true
  unfold good at h
  split at h
  case h_2 => exact absurd h Bool.false_ne_true
  case h_1 m hm =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hS, hc⟩, hlast⟩ := h
    have r := run_ok moves m0 m 0 rel0 hm
    rw [len, Nat.zero_add] at r
    have r' := step_ok m _ lastMove r hc
    rw [← traj_succ] at r'
    refine ⟨1647, fun i hi => ?_⟩
    have h1 : OMA.S_oeis_a131394.a (1647 + 1) = 2290 := by
      unfold OMA.S_oeis_a131394.a
      rw [← r'.cur]
      exact hlast
    have h2 : OMA.S_oeis_a131394.a i ≤ 1940 := by
      have hbit : m.S.testBit (OMA.S_oeis_a131394.a i) = true :=
        (r.S _).2 (OMA.R_oeis_a131394_R2.mem_positions.2 ⟨i, hi, rfl⟩)
      by_contra hlt
      have hsmall : m.S < 2^(OMA.S_oeis_a131394.a i) :=
        lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hsmall] at hbit
      exact Bool.false_ne_true hbit
    rw [h1]
    omega
