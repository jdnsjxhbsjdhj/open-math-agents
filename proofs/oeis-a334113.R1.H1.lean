import OMAReductions.R_oeis_a334113_R1
import Mathlib

-- Step oeis-a334113.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A334113
-- Source: https://oeis.org/A334113/b334113.txt (Zhi-Wei Sun)

/-!
# The exact 602 exceptions in the finite interval

Pack polynomial coefficients in 14-bit digits. Squaring the triangular
series counts ordered pairs. At most 8192 pairs contribute to each
coefficient, since the first index determines the second one. Add 8191
to each digit and keep its top bit. This is a carry-free support test.
A second convolution adds the 54 possible quartic shifts. The same bit
test now compares the support with the complement of the supplied list.
The list is checked in both directions, including its size and maximum.
-/
namespace Four602
open OMA.S_oeis_a334113
private def pow (i : ℕ) : ℕ := 1 <<< (14*i)
private def tri (i : ℕ) := i*(i+1)/2
private def qt (i : ℕ) := 4*i^4
private def geom : ℕ → ℕ
  | 0 => 1
  | k+1 => let g := geom k; g + (g <<< (14*2^k))
private def poly (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,a =>
    let b := a + 2^k
    poly f k a + (poly f k b <<< (14*(f b-f a)))
private def gaps (l : List ℕ) :=
  l.foldr (fun i m => pow i ||| m) 0


private def setBits (v m : ℕ) := (v + 8191*m) &&& (m <<< 13)
private def digits2 (v m : ℕ) := setBits v m >>> 13
private def shifts : ℕ → ℕ
  | 0 => 0
  | i+1 => shifts i + pow (qt i)

open Finset

private theorem pw (i : ℕ) : pow i = 16384^i := by
  rw [pow,Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

private theorem shift_pow (x i : ℕ) : x <<< (14*i) = x*16384^i := by
  rw [Nat.shiftLeft_eq,pow_mul]
  rfl

private theorem poly_spec (f : ℕ → ℕ) (mono : Monotone f) (h a : ℕ) :
    poly f h a * 16384^(f a) = ∑ i ∈ range (2^h), (16384:ℕ)^f (a+i) := by
  induction h generalizing a with
  | zero => simp [poly]
  | succ h ih =>
    let b := a+2^h
    have ge : f a ≤ f b := mono (Nat.le_add_right _ _)
    change (poly f h a + (poly f h b <<< (14*(f b-f a)))) * _ = _
    rw [Nat.add_mul, ih,shift_pow,mul_assoc, ← pow_add,Nat.sub_add_cancel ge,
      ih b, pow_succ, mul_two, sum_range_add]
    simp [b,add_assoc]

private theorem geom_spec (h : ℕ) :
    geom h = ∑ i ∈ range (2^h), (16384:ℕ)^i := by
  induction h with
  | zero => simp [geom]
  | succ h ih =>
    rw [geom,shift_pow,ih,pow_succ,mul_two,sum_range_add]
    simp only [pow_add, sum_mul, mul_comm]

private theorem shift_spec (h : ℕ) :
    shifts h = ∑ i ∈ range h, (16384:ℕ)^qt i := by
  induction h with
  | zero => simp [shifts]
  | succ h ih => rw [shifts,ih,pw,sum_range_succ]

/-- One bit every 14 positions, indexed by a subset of an interval. -/
private theorem spaced (p : ℕ → Prop) [DecidablePred p] (L : ℕ) :
    let v := ∑ i ∈ range L with p i, (16384:ℕ)^i
    v < 16384^L ∧ ∀ j : ℕ, v.testBit j=true ↔ ∃ i < L, p i ∧ 14*i=j := by
  induction L with
  | zero => simp
  | succ L ih =>
    let v := ∑ i ∈ range L with p i, (16384:ℕ)^i
    have small : v < 16384^L := ih.1
    have cut : ∑ i ∈ range (L+1) with p i, (16384:ℕ)^i =
        v + if p L then (16384:ℕ)^L else 0 := by
      simp only [v,sum_filter,sum_range_succ]
    rw [cut]
    dsimp only
    refine ⟨?_,fun j => ?_⟩
    · rw [pow_succ]; split <;> omega
    by_cases last : p L
    · rw [if_pos last, Nat.add_comm]
      have bp : (16384:ℕ)^L=2^(14*L) := by rw [pow_mul];rfl
      have eq := Nat.two_pow_add_eq_or_of_lt (show v < 2^(14*L) by rw [← bp];exact small) 1
      simp only [mul_one] at eq
      rw [bp,eq,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      have inv : v.testBit j=true ↔ ∃ i < L, p i ∧ 14*i=j := ih.2 j
      rw [inv]
      constructor
      · rintro (h|⟨i,lt,t,e⟩)
        · exact ⟨L,by omega,last,h⟩
        · exact ⟨i,by omega,t,e⟩
      · rintro ⟨i,lt,q,e⟩
        by_cases iL : i=L
        · exact .inl (by omega)
        exact .inr ⟨i,by omega,q,e⟩
    · rw [if_neg last,add_zero]
      have inv : v.testBit j=true ↔ ∃ i < L, p i ∧ 14*i=j := ih.2 j
      rw [inv]
      exact ⟨fun ⟨i,a,b,e⟩ => ⟨i,by omega,b,e⟩,
        fun ⟨i,a,b,e⟩ => ⟨i,by have : i ≠ L := fun h => last (h ▸ b);omega,b,e⟩⟩

private theorem carry {α : Type} (s : Finset α) (f : α → ℕ) (L : ℕ) :
    (∑ i ∈ s, (16384:ℕ)^f i)+8191*(∑ i ∈ range (L+1), (16384:ℕ)^i) =
    (s.filter (fun i => f i=0)).card + 8191 +
    16384*((∑ i ∈ s with f i≠0, (16384:ℕ)^(f i-1)) + 8191*(∑ i ∈ range L, (16384:ℕ)^i)) := by
  classical
  have z : ∑ i ∈ s with f i=0, (16384:ℕ)^f i = (s.filter (fun i => f i=0)).card := by
    calc
      _ = ∑ i ∈ s with f i=0, (1:ℕ) := by
        refine sum_congr rfl ?_
        intro i hi
        rw [(mem_filter.mp hi).2,pow_zero]
      _ = _ := by simp
  have a : ∑ i ∈ s with ¬ f i=0, (16384:ℕ)^f i =
      16384*(∑ i ∈ s with f i≠0, (16384:ℕ)^(f i-1)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (mem_filter.mp hi).2)]
  rw [← sum_filter_add_sum_filter_not s (fun i => f i=0),z,a,sum_range_succ']
  simp only [pow_zero,pow_succ',← mul_sum]
  ring

/-- Coefficients up to 8192 fit after adding 8191. Hence the top bit of
each 14-bit digit is a Boolean existence test without carries. -/
private theorem digit {α : Type} (s : Finset α) (f : α → ℕ) (L n : ℕ)
    (hn : n < L) (bound : ∀ t, (s.filter (fun i => f i=t)).card ≤ 8192) :
    ((∑ i ∈ s, (16384:ℕ)^f i)+8191*(∑ i ∈ range L,(16384:ℕ)^i))/16384^n%16384 =
      (s.filter (fun i => f i=n)).card+8191 := by
  induction n generalizing s f L with
  | zero =>
    cases L with
    | zero => omega
    | succ L =>
      rw [carry,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
      have := bound 0
      omega
  | succ n ih =>
    cases L with
    | zero => omega
    | succ L =>
      have shifted (t : ℕ) :
          (s.filter (fun i => f i≠0)).filter (fun i => f i-1=t) = s.filter (fun i => f i=t+1) := by
        ext i
        by_cases hi : i ∈ s
        · simp only [mem_filter,hi,true_and]
          omega
        · simp [hi]
      have smaller (t : ℕ) :
          ((s.filter (fun i => f i≠0)).filter (fun i => f i-1=t)).card ≤ 8192 := by
        rw [shifted];exact bound _
      have top := bound 0
      rw [carry,pow_succ',← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (show (s.filter (fun i => f i=0)).card+8191 < 16384 by omega),zero_add]
      simpa only [shifted] using ih (s.filter (fun i => f i≠0)) (fun i => f i-1) L (by omega) smaller

private theorem extract {α : Type} (s : Finset α) (f : α → ℕ) (L n : ℕ)
    (hn : n < L) (bound : ∀ t, (s.filter (fun i => f i=t)).card ≤ 8192) :
    ((∑ i ∈ s,(16384:ℕ)^f i)+8191*(∑ i ∈ range L,(16384:ℕ)^i)).testBit (14*n+13)=true ↔
    ∃ i∈s, f i=n := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,pow_add, pow_mul,
    show (2:ℕ)^14=16384 by decide,show (2:ℕ)^13=8192 by decide,
    ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self,show (8192:ℕ)*2=16384 by decide,
    digit s f L n hn bound]
  have := bound n
  rw [← Finset.filter_nonempty_iff, ← Finset.card_pos]
  omega

private theorem geom_bit {m L : ℕ}
    (hm : m = ∑ i ∈ range L, (16384:ℕ)^i) (j : ℕ) :
    m.testBit j=true ↔ ∃ n < L,14*n=j := by
  rw [hm]
  simpa using (spaced (fun _ => True) L).2 j

private theorem readBits {α : Type} (s : Finset α) (f : α → ℕ) {L v m : ℕ}
    (hv : v = ∑ i ∈ s, (16384:ℕ)^f i)
    (hm : m = ∑ i ∈ range L, (16384:ℕ)^i)
    (bound : ∀ t, (s.filter (fun i => f i=t)).card ≤ 8192)
    (n : ℕ) (hn : n < L) :
    (setBits v m).testBit (14*n+13)=true ↔ ∃ i∈s, f i=n := by
  have a : m.testBit (14*n)=true := (geom_bit hm _).2 ⟨n,hn,rfl⟩
  rw [setBits,Nat.testBit_and,Nat.testBit_shiftLeft, Nat.add_sub_cancel,
    decide_eq_true (show 14*n+13 ≥ 13 by omega),a,Bool.true_and,Bool.and_true,hv,hm]
  exact extract s f L n hn bound

private theorem support {α : Type} (s : Finset α) (f : α → ℕ) {L v m : ℕ}
    (hv : v = ∑ i ∈ s, (16384:ℕ)^f i)
    (hm : m = ∑ i ∈ range L, (16384:ℕ)^i)
    (bound : ∀ t, (s.filter (fun i => f i=t)).card ≤ 8192) :
    digits2 v m =
      ∑ j ∈ range L with (∃ i∈s, f i=j), (16384:ℕ)^j := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff,(spaced (fun x => ∃ i∈s,f i=x) L).2 j,
    digits2,Nat.testBit_shiftRight]
  constructor
  · intro h
    have hh := h
    rw [setBits,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,Nat.add_sub_cancel_left] at hh
    obtain ⟨n,lt,rfl⟩ := (geom_bit hm _).mp hh.2.2
    rw [add_comm] at h
    exact ⟨n,lt,(readBits s f hv hm bound n lt).mp h,rfl⟩
  · rintro ⟨n,lt,r,rfl⟩
    rw [add_comm]
    exact (readBits s f hv hm bound n lt).mpr r

private theorem tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro x
  unfold tri
  have eq : (x+1)*(x+1+1)=x*(x+1)+2*(x+1) := by ring
  omega

private theorem tri_cap {K : ℕ} (hK : K ≤ 8192) (t : ℕ) :
    ((range K ×ˢ range K).filter
      (fun p : ℕ × ℕ => tri p.1+tri p.2=t)).card ≤ 8192 := by
  apply le_trans (b:=(range K).card) _ (by simpa using hK)
  apply card_le_card_of_injOn Prod.fst
  · intro i hi
    exact (mem_product.mp (mem_filter.mp hi).1).1
  · intro i hi j hj same
    apply Prod.ext same
    apply tri_strict.injective
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    rw [same] at a
    exact Nat.add_left_cancel (a.trans b.symm)

private theorem sum_cap (U : Finset ℕ) (t : ℕ) :
    ((U ×ˢ range 54).filter (fun p : ℕ × ℕ => p.1+qt p.2=t)).card ≤ 8192 := by
  apply le_trans (b:=(range 54).card) _ (by simp)
  apply card_le_card_of_injOn Prod.snd
  · intro i hi
    exact (mem_product.mp (mem_filter.mp hi).1).2
  · intro i hi j hj same
    refine Prod.ext ?_ same
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    rw [same] at a
    exact Nat.add_right_cancel (a.trans b.symm)

private theorem tri_sum (K : ℕ) :
    (∑ i ∈ range K, (16384:ℕ)^tri i)*(∑ i ∈ range K, (16384:ℕ)^tri i) =
      ∑ i ∈ range K ×ˢ range K, (16384:ℕ)^(tri i.1+tri i.2) := by
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  simp only [pow_add]

private theorem quartic_sum (U : Finset ℕ) :
    (∑ i ∈ U, (16384:ℕ)^i)*shifts 54 =
      ∑ i ∈ U ×ˢ range 54, (16384:ℕ)^(i.1+qt i.2) := by
  rw [shift_spec,sum_product,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  simp only [pow_add]

private theorem packed_test (h : ℕ) (K : ℕ) (hK : K≤8192)
    (n : ℕ) (hn : n < 2^h)
    (t : ℕ) (ht : t=∑ i ∈ range K, (16384:ℕ)^tri i) :
    (setBits (digits2 (t*t) (geom h)*shifts 54) (geom h)).testBit (14*n+13)=true ↔
      ∃ x y z : ℕ, x<54 ∧ y < K ∧ z < K ∧ n=qt x+tri y+tri z := by
  let F (i : ℕ × ℕ) := tri i.1 + tri i.2
  let s := range K ×ˢ range K
  let U := (range (2^h)).filter (fun a => ∃ i∈s, F i=a)
  have he : t*t = ∑ i ∈ s, (16384:ℕ)^(F i) := by rw [ht];exact tri_sum K
  have hd : digits2 (t*t) (geom h) = ∑ i ∈ U, (16384:ℕ)^i :=
    support s F he (geom_spec h) (tri_cap hK)
  rw [hd]
  rw [readBits (U ×ˢ range 54) (fun p => p.1+qt p.2) (quartic_sum U) (geom_spec h)
    (sum_cap U) n hn]
  constructor
  · rintro ⟨⟨v,x⟩,mem,eq⟩
    obtain ⟨hv,hx⟩ := mem_product.mp mem
    obtain ⟨⟨y,z⟩,h,hs⟩ := (mem_filter.mp hv).2
    obtain ⟨hy,hz⟩ := mem_product.mp h
    refine ⟨x,y,z,mem_range.mp hx,mem_range.mp hy,mem_range.mp hz,?_⟩
    change v+qt x=n at eq
    change tri y + tri z=v at hs
    omega
  · rintro ⟨x,y,z,hx,hy,hz,eq⟩
    have mem : tri y+tri z ∈ U :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), (y,z),
        mem_product.mpr ⟨mem_range.mpr hy,mem_range.mpr hz⟩, rfl⟩
    exact ⟨(tri y+tri z,x),mem_product.mpr ⟨mem,mem_range.mpr hx⟩,by dsimp;omega⟩

private theorem listed_bit (l : List ℕ) (n : ℕ) :
    (gaps l).testBit (14*n)=true ↔ n∈l := by
  induction l with
  | nil => simp [gaps]
  | cons a l ih =>
    change (pow a ||| gaps l).testBit (14*n)=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,pow,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons]
    have e : 14*a=14*n ↔ n=a := by omega
    rw [e]

private theorem read_table {h K n : ℕ} (hk : K ≤ 8192) (hn : n < 2^h)
    (t : ℕ) (ht : t=∑ i ∈ range K, (16384:ℕ)^tri i) (gs : List ℕ)
    (check : setBits (digits2 (t*t) (geom h)*shifts 54) (geom h) =
        ((geom h <<< 13) ^^^ (gaps gs <<< 13))) :
    (∃ x y z : ℕ, x < 54 ∧ y < K ∧ z < K ∧ n=qt x+tri y+tri z) ↔ n∉gs := by
  rw [←packed_test h K hk n hn t ht, check]
  have gm : (geom h).testBit (14*n)=true :=
    (geom_bit (geom_spec h) _).mpr ⟨n,hn,rfl⟩
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.add_sub_cancel,
    decide_eq_true (show 14*n+13≥13 by omega),gm,Bool.true_and]
  change (true ^^ (gaps gs).testBit (14*n))=true ↔ ¬ n∈gs
  rw [←listed_bit]
  cases (gaps gs).testBit (14*n) <;> decide

private theorem bound_rep {n : ℕ} (hn : n < 33554432) :
    IsRepresentable n ↔ ∃ x y z : ℕ, x < 54 ∧ y < 8192 ∧ z < 8192 ∧ n=qt x+tri y+tri z := by
  constructor
  · rintro ⟨x,y,z,h⟩
    change n=qt x+tri y+tri z at h
    have tx (u : ℕ) (hu : tri u ≤ n) : u < 8192 := by
      by_contra! le
      have ge := tri_strict.monotone le
      have lim : tri 8192=33558528 := by decide
      omega
    have lim : x < 54 := by
      by_contra! lt
      have ge := Nat.pow_le_pow_left lt 4
      unfold qt at h
      omega
    exact ⟨x,y,z,lim, tx y (by omega),tx z (by omega),h⟩
  · exact fun ⟨x,y,z,_,_,_,h⟩ => ⟨x,y,z,h⟩

private def exceptions : List ℕ :=
  [31737789,20458251,18474567,15373227,12938442,10963995,10416258,9091689,8516220,6309051,5649741,5640270,4679607,4668972,4546278,4227159,4170705,3849363,3249171,3224529,2934603,2867489,2843421,2723784,2701362,2586276,2576847,2559774,2346960,2331429,2312847,2268861,2239488,2181423,2119467,2089166,2060613,2040171,1928262,1917698,1902054,1885296,1877658,1872948,1844646,1811547,1757394,1722342,1699374,1689624,1676346,1612338,1547364,1544391,1496628,1443582,1393163,1377663,1375899,1353870,1337667,1293180,1248162,1215255,1206651,1181907,1159794,1112057,1083831,1042578,1037973,1034817,933009,923481,891198,874494,852341,851937,844440,821337,817353,808038,796131,783369,776298,769536,763587,755508,745281,733119,697983,695925,689891,683388,680202,678537,655872,646779,632394,631974,626733,621546,621201,619017,616476,602391,590778,580239,577359,575364,569442,548289,537252,517382,497649,481047,476874,472668,465378,435894,419064,415809,395562,392217,390879,385107,380898,377169,373953,372924,370916,368346,366141,365829,360003,357951,350238,343638,343341,337668,335589,331683,330804,330129,324501,320937,320718,314712,308562,308184,305877,305097,299649,294789,294135,287394,285624,280149,280146,278829,278243,277566,267324,267045,265593,253932,246192,244211,238317,236292,234851,233967,232773,232185,225021,223593,220824,219945,214542,211206,204129,201551,199086,199029,196986,195116,194802,194712,194028,191193,189576,187563,186594,184659,184284,183783,182622,181704,175005,174894,173880,172287,170708,170358,169329,168924,168873,168363,167880,166431,165111,162636,161805,160635,159777,155595,154023,153132,150486,150294,148728,147672,147489,147288,146867,146487,146313,146100,144480,143589,142557,140370,140064,139755,137517,135462,131721,130928,130620,129695,128634,126012,124166,119373,118977,116751,116490,116094,114522,111978,110187,109648,109584,108072,107820,106916,106647,106371,105237,104946,100911,99792,99009,95535,94821,93807,93149,93036,90432,89418,89109,89007,88794,87471,87122,82341,81711,81074,80289,80276,78927,78083,77616,76593,76407,76349,76272,76209,73764,73755,73635,73068,72936,71211,70695,70290,70272,69993,69405,67776,67212,66864,65820,65736,65619,65019,63621,63360,62697,62469,62096,61623,60984,60759,60324,58365,58092,57816,57671,57657,57279,56307,56247,56237,56109,55869,55424,55260,54948,54159,54089,53262,52689,52278,51975,51771,49860,49532,48461,48111,47388,46647,45099,44589,43533,43337,42623,42411,41207,40488,39993,39353,38663,38649,38619,38187,37347,37224,36657,36570,36416,36392,36036,35979,35679,35132,34974,34575,34142,33224,32976,32822,32717,31677,31185,30795,30648,30378,29708,29372,29217,29192,28545,28512,27303,26448,26123,26007,25518,25464,24912,24558,24054,23859,23784,23454,23361,22833,22668,22662,22629,22416,22299,21747,21393,21117,21048,21011,20715,20589,20550,20148,20012,19879,19770,19185,18933,18810,18762,18741,18513,18318,17796,17676,17628,17439,17235,17124,17073,16557,16392,16190,16170,16161,15939,15890,15864,15561,15468,15312,15279,15258,15164,14919,14793,14750,14553,14342,13964,13913,13911,13352,13167,13011,12956,12768,12738,12612,12516,12131,11507,11376,11364,11319,11094,10887,10877,10509,10491,10419,10392,10184,10074,9690,9564,9113,9042,8871,8861,8612,8378,8309,8241,8115,8076,8042,7979,7404,7287,7181,6930,6782,6699,6314,6300,6218,6047,5687,5469,5300,5198,5106,5079,4992,4977,4737,4611,4461,4410,4409,4404,4367,4242,4137,4074,3992,3918,3891,3858,3738,3654,3611,3594,3588,3561,3465,3444,3390,3264,3237,3216,3054,2994,2939,2897,2751,2730,2703,2526,2427,2396,2389,2286,2268,2238,2168,2142,2103,2102,2076,1995,1902,1839,1823,1799,1792,1769,1637,1608,1574,1494,1484,1472,1449,1401,1323,1098,1047,1029,987,945,936,932,914,863,842,797,734,693,684,657,611,512,458,401,398,294,287,270,261,251,243,188,180,162,149,138,117,63,54,44,23]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem summary_mask :
    let t := poly tri 13 0
    let m := geom 25
    let d := digits2 (t*t) m
    setBits (d*shifts 54) m = ((m <<< 13) ^^^ (gaps exceptions <<< 13)) := by
  decide +kernel

theorem exact_list {n : ℕ} (hn : n < 33554432) :
    IsRepresentable n ↔ n ∉ exceptions := by
  have eq : poly tri 13 0 = ∑ i ∈ range 8192, (16384:ℕ)^tri i := by
    have z := poly_spec tri tri_strict.monotone 13 0
    rw [show tri 0 = 0 by rfl,pow_zero,mul_one,show (2:ℕ)^13=8192 by decide] at z
    simpa only [zero_add] using z
  rw [bound_rep hn]
  exact read_table (h:=25) le_rfl hn _ eq exceptions summary_mask

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem data_ok :
    exceptions.Nodup ∧ exceptions.length=602 ∧ 31737789 ∈ exceptions ∧
    (∀ i ∈ exceptions, 0 < i ∧ i ≤ 31737789) := by decide +kernel

theorem classification :
    {n : ℕ | 0 < n ∧ n < 33554432 ∧ ¬ IsRepresentable n} = ↑exceptions.toFinset := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe,List.mem_toFinset]
  constructor
  · rintro ⟨_,small,ne⟩
    exact not_not.mp (mt (exact_list small).mpr ne)
  · intro x
    obtain ⟨a,b⟩ := data_ok.2.2.2 n x
    have sm : n < 33554432 := by omega
    exact ⟨a,sm,fun q => (exact_list sm).mp q x⟩

theorem finite_result :
    let D := {n : ℕ | 0 < n ∧ n < 33554432 ∧ ¬ IsRepresentable n}
    D.ncard=602 ∧ IsGreatest D 31737789 := by
  dsimp only
  rw [classification, Set.ncard_coe_finset,List.toFinset_card_of_nodup data_ok.1]
  exact ⟨data_ok.2.1,List.mem_toFinset.mpr data_ok.2.2.1,
    fun _ hu => (data_ok.2.2.2 _ (List.mem_toFinset.mp hu)).2⟩


end Four602

theorem OMA.solution : OMA.R_oeis_a334113_R1.H1 := Four602.finite_result
