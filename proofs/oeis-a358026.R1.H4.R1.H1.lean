import OMAReductions.R_oeis_a358026_R1_H4_R1

-- Credit: @qwe75983

/-!
# Prime order from a checked prefix

Each row supplies a divisor d and the next value x. A bit set tracks the terms
already used. The kernel checks the three-case rule and rules out every smaller
legal choice. If x is prime, all smaller primes must already be marked.
The second index is unrestricted because no positive term can recur.
-/

open OMA.S_oeis_a358026

namespace PrimePrefix

-- d contains exactly the primes of j missing from i. The exponent is
-- only a certificate bound and is checked separately at each step.
def valid (i j d : ℕ) : Prop :=
  0 < d ∧ d ∣ j ∧ Nat.gcd d i = 1 ∧ j ∣ (i*d)^12

instance (i j d : ℕ) : Decidable (valid i j d) := by unfold valid; infer_instance

def test (i j d x : ℕ) : Bool :=
  if i.gcd j == 1 then decide (1 < x.gcd i) && decide (1 < x.gcd j)
  else if d == 1 then x.gcd i == 1 && x.gcd j == 1
  else decide (1 < x.gcd d)

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && below f n

def checkP (n : ℕ) : Bool :=
  decide (2 ≤ n) && below (fun k => n % (n-k-1) != 0) (n-2)

def stride (i j d : ℕ) : ℕ :=
  if i.gcd j = 1 then (if checkP j then j else 1) else (if checkP d then d else 1)

def audit (s i j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (d,x) :: l =>
    decide (valid i j d) && decide (0 < i) && decide (0 < x) && !(s.testBit x) &&
    test i j d x &&
    (let u := stride i j d
     below (fun z => let y := u*z; y == 0 || !(test i j d y) || s.testBit y) (x/u)) &&
    (!(checkP x) || below (fun y => s.testBit y || !(checkP y)) x) &&
    audit (s ||| 2^x) j x l

lemma below_iff {f : ℕ → Bool} {n : ℕ} :
    below f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h,g⟩ i hi => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
      (fun e => e.symm ▸ h) (g i), fun h => ⟨h _ (by omega), fun i hi => h i (by omega)⟩⟩

lemma checkP_iff {n : ℕ} : checkP n = true ↔ n.Prime := by
  rw [checkP, Bool.and_eq_true, decide_eq_true_eq, below_iff, Nat.prime_def_lt']
  simp only [bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨h, fun m hm hmn => ?_⟩
    have hn := hh (n-m-1) (by omega)
    rwa [show n-(n-m-1)-1=m by omega] at hn
  · rintro ⟨h,hh⟩
    exact ⟨h, fun k hk => hh (n-k-1) (by omega) (by omega)⟩

lemma support {i j d p : ℕ} (v : valid i j d) (hp : p.Prime) :
    p ∣ d ↔ p ∣ j ∧ ¬ p ∣ i := by
  obtain ⟨_,hd,hc,hj⟩ := v
  constructor
  · intro h
    exact ⟨h.trans hd, fun hi => hp.not_dvd_one (hc ▸ Nat.dvd_gcd h hi : p ∣ 1)⟩
  · rintro ⟨h,hi⟩
    exact (hp.dvd_mul.mp (hp.dvd_of_dvd_pow (h.trans hj))).resolve_left hi

lemma test_iff {i j d x : ℕ} (v : valid i j d) (hi : 0 < i) :
    test i j d x = true ↔ Rule i j x := by
  have allp : (∀ p : ℕ, p.Prime → p ∣ j → p ∣ i) ↔ d = 1 := by
    constructor
    · intro h
      by_contra he
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
      obtain ⟨h1,h2⟩ := (support v hp).mp hpd
      exact h2 (h p hp h1)
    · intro he p hp hj
      by_contra hc
      have := (support v hp).mpr ⟨hj,hc⟩
      exact hp.not_dvd_one (he ▸ this)
  have ex : (∃ p : ℕ, p.Prime ∧ p ∣ j ∧ ¬ p ∣ i) ↔ d ≠ 1 := by
    rw [ne_eq, ← allp]
    push Not
    rfl
  have mul : (∃ p : ℕ, p.Prime ∧ p ∣ j ∧ ¬ p ∣ i ∧ p ∣ x) ↔ 1 < x.gcd d := by
    constructor
    · rintro ⟨p,hp,hj,hne,hx⟩
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ v.1)
        (Nat.dvd_gcd hx ((support v hp).mpr ⟨hj,hne⟩)))
    · intro h
      obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd h.ne'
      obtain ⟨hj,hi'⟩ := (support v hp).mp (hpg.trans (Nat.gcd_dvd_right _ _))
      exact ⟨p,hp,hj,hi',hpg.trans (Nat.gcd_dvd_left _ _)⟩
  rw [Rule, allp, ex, mul]
  have hg : 0 < i.gcd j := Nat.gcd_pos_of_pos_left _ hi
  by_cases h : i.gcd j = 1
  · simp [test,h]
  · have hh : 1 < i.gcd j := by omega
    by_cases hd : d = 1 <;> simp [test,h,hh,hd]

lemma stride_dvd {i j d x : ℕ} (ok : test i j d x = true) : stride i j d ∣ x := by
  have aux (p : ℕ) (hp : checkP p = true) (h : 1 < x.gcd p) : p ∣ x := by
    have eq := ((checkP_iff.mp hp).eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right x p)).resolve_left h.ne'
    exact eq ▸ Nat.gcd_dvd_left x p
  unfold stride
  split
  · rename_i hg
    simp [test,hg] at ok
    split
    · exact aux _ ‹_› ok.2
    · exact one_dvd _
  · rename_i hg
    split
    · rename_i hp
      have hd := (checkP_iff.mp hp).ne_one
      exact aux _ hp (by simpa [test,hg,hd] using ok)
    · exact one_dvd _

def Marks (s : ℕ) (l : List ℕ) : Prop := ∀ y, s.testBit y = true ↔ y ∈ l

lemma mark_cons {s : ℕ} {l : List ℕ} (h : Marks s l) (x : ℕ) :
    Marks (s ||| 2^x) (x :: l) := by
  intro y
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, h y, decide_eq_true_eq,
    List.mem_cons]
  rw [or_comm, eq_comm (a := x)]

def Covered (l : List ℕ) : Prop :=
  ∀ p ∈ l, p.Prime → ∀ q : ℕ, q.Prime → q ≤ p → q ∈ l

lemma sound {s i j : ℕ} {z : List (ℕ × ℕ)} (h : audit s i j z = true)
    {l : List ℕ} (hi : l.getD 1 0 = i) (hj : l.getD 0 0 = j)
    (hs : Marks s l) (hc : Covered l) (k : ℕ) (hk : k ≤ z.length) :
    Covered ((fun a => OMA.S_oeis_a358026.next a :: a)^[k] l) := by
  induction z generalizing s i j l k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact hc
  | cons a z ih =>
    obtain ⟨d,x⟩ := a
    cases k with
    | zero => exact hc
    | succ k =>
      rw [audit] at h
      simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨hv,ip,xp,unused,hx,lo,cp,tail⟩ := h
      let S := {y : ℕ | 0 < y ∧ y ∉ l ∧ Rule i j y}
      have chosen : x ∈ S :=
        ⟨xp, fun h' => Bool.false_ne_true (unused.symm.trans ((hs x).mpr h')), (test_iff hv ip).mp hx⟩
      have minimal : ∀ y ∈ S, x ≤ y := by
        rintro y ⟨yp,hy,hr⟩
        by_contra! lt
        have ok := (test_iff hv ip).mpr hr
        obtain ⟨r,eq⟩ := stride_dvd ok
        obtain ⟨b,eb⟩ := stride_dvd hx
        have pos : 0 < stride i j d := Nat.pos_of_dvd_of_pos (stride_dvd hx) xp
        have rl : r < x / stride i j d := by
          rw [eb, Nat.mul_div_cancel_left _ pos]
          rw [eq,eb] at lt
          exact Nat.lt_of_mul_lt_mul_left lt
        have small := below_iff.mp lo r rl
        simp only [← eq, ok, Bool.not_true, beq_eq_false_iff_ne.mpr yp.ne',
          Bool.false_or] at small
        exact hy ((hs y).mp small)
      have he : OMA.S_oeis_a358026.next l = x := by
        unfold OMA.S_oeis_a358026.next
        rw [hi,hj]
        exact le_antisymm (Nat.sInf_le (s := S) chosen)
          (minimal _ (Nat.sInf_mem (s := S) ⟨x,chosen⟩))
      have hc' : Covered (x :: l) := by
        intro p hm hp q hq hqp
        rcases List.mem_cons.mp hm with rfl | hm
        · rcases hqp.eq_or_lt with rfl | hl
          · exact List.mem_cons_self
          · have hv' : below (fun y => s.testBit y || !checkP y) p = true := by
              simpa [checkP_iff.mpr hp] using cp
            have got := below_iff.mp hv' q hl
            have mark : s.testBit q = true := by simpa [checkP_iff.mpr hq] using got
            exact List.mem_cons_of_mem _ ((hs q).mp mark)
        · exact List.mem_cons_of_mem _ (hc p hm hp q hq hqp)
      rw [Function.iterate_succ_apply]
      simp only [he]
      exact ih tail hj rfl (mark_cons hs x) hc' k (Nat.le_of_succ_le_succ hk)

def pairs : List (ℕ × ℕ) :=
  [(3,6), (2,4), (1,5), (5,10), (2,8), (1,7), (7,14), (2,12), (3,9), (1,11),
   (11,33), (3,15), (5,20), (4,16), (1,13), (13,26), (2,18), (9,21), (7,28), (4,22),
   (11,44), (1,17), (17,34), (2,24), (3,27), (1,19), (19,57), (3,30), (10,25), (1,23),
   (23,115), (5,35), (7,42), (6,32), (1,29), (29,58), (2,36), (9,39), (13,52), (4,38),
   (19,76), (1,31), (31,62), (2,40), (5,45), (9,48), (16,46), (23,69), (3,51), (17,68),
   (4,50), (25,55), (11,66), (6,54), (1,37), (37,74), (2,56), (7,49), (1,41), (41,287),
   (7,63), (9,60), (20,64), (1,43), (43,86), (2,70), (35,65), (13,78), (6,72), (1,47),
   (47,94), (2,80), (5,75), (3,81), (1,53), (53,159), (3,84), (28,77), (11,88), (8,82),
   (41,123), (3,87), (29,116), (4,90), (45,85), (17,102), (6,92), (23,138), (3,93), (31,124),
   (4,96), (3,99), (11,110), (10,95), (19,114), (6,98), (49,91), (13,104), (8,100), (25,105),
   (21,108), (4,106), (53,212), (1,59), (59,118), (2,112), (7,119), (17,136), (8,120), (15,111),
   (37,148), (4,122), (61,61), (1,67), (67,4087), (61,183), (3,117), (13,130), (10,125), (1,71),
   (71,355), (5,135), (27,126), (14,128), (1,73), (73,146), (2,132), (33,121), (1,79), (79,869),
   (11,143), (13,156), (12,129), (43,172), (4,134), (67,201), (3,141), (47,188), (4,140), (35,133),
   (19,152), (8,142), (71,213), (3,144), (16,150), (25,145), (29,174), (6,147), (49,154), (22,158),
   (79,237), (3,153), (17,170), (10,155), (31,186), (6,160), (5,165), (33,162), (2,164), (41,205),
   (5,175), (7,161), (23,184), (8,166), (83,83), (1,89), (89,7387), (83,249), (3,168), (56,176),
   (11,187), (17,204), (12,171), (19,190), (10,178), (89,267), (3,177), (59,236), (4,180), (45,185),
   (37,222), (6,182), (91,169), (1,97), (97,1261), (13,195), (15,189), (7,196), (4,192), (3,198),
   (11,209), (19,228), (12,194), (97,291), (3,207), (23,230), (10,200), (1,101), (101,202), (2,206),
   (103,103), (1,107), (107,11021), (103,309), (3,210), (70,203), (29,232), (8,208), (13,221), (17,238),
   (14,214), (107,321), (3,216), (8,218), (109,109), (1,113), (113,12317), (109,327), (3,219), (73,292),
   (4,220), (55,215), (43,258), (6,224), (7,217), (31,248), (8,226), (113,339), (3,225), (25,235),
   (47,282), (6,231), (77,242), (2,234), (117,240), (5,245), (49,252), (36,243), (1,127), (127,381),
   (3,246), (82,244), (61,305), (5,250), (2,254), (127,508), (1,131), (131,262), (2,256), (1,137),
   (137,274), (2,260), (65,247), (19,266), (14,259), (37,296), (8,264), (33,253), (23,276), (12,255),
   (85,265), (53,318), (6,261), (29,290), (10,268), (67,335), (5,270), (54,272), (17,289), (1,139),
   (139,2363), (17,306), (18,273), (91,280), (40,275), (11,286), (26,278), (139,417), (3,279), (31,310),
   (10,284), (71,426), (3,285), (95,295), (59,354), (6,288), (1,149), (149,298), (2,294), (147,297),
   (11,308), (28,300), (75,303), (101,404), (4,302), (151,151), (1,157)]

set_option maxRecDepth 4096 in
lemma checked : audit 14 2 3 pairs = true := by decide +kernel

lemma initMarks : Marks 14 [3,2,1] := by
  have h0 : Marks 0 [] := by intro y; simp
  have e : ((0 ||| 2^1 ||| 2^2 ||| 2^3) : ℕ) = 14 := by decide
  rw [← e]
  exact mark_cons (mark_cons (mark_cons h0 1) 2) 3

lemma initCovered : Covered [3,2,1] := by
  intro p hp _ q hq hle
  have := hq.two_le
  simp at hp ⊢
  omega

lemma covered (k : ℕ) (hk : k ≤ 297) : Covered (terms k) := by
  have e : ∀ n : ℕ, terms n = (fun a => OMA.S_oeis_a358026.next a :: a)^[n] [3,2,1] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [terms,ih,Function.iterate_succ_apply']
  rw [e]
  exact sound checked rfl rfl initMarks initCovered k (by
    rw [show pairs.length = 297 by decide +kernel]
    exact hk)

lemma term_len (k : ℕ) : (terms k).reverse.length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.reverse_cons, List.length_append, ih]; simp

lemma stable {i j k : ℕ} (h : i ≤ j) (hk : k < i + 3) :
    (terms j).reverse.getD k 0 = (terms i).reverse.getD k 0 := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    rw [term_len]
    omega

lemma occurs {m : ℕ} (hm : 0 < m) : a m ∈ terms (m-3) := by
  unfold a
  rw [stable (i := m-3) (by omega) (by omega)]
  have hk : m - 1 < (terms (m-3)).reverse.length := by rw [term_len]; omega
  rw [List.getD_eq_getElem _ _ hk]
  exact List.mem_reverse.mp (List.getElem_mem hk)

lemma incl {i j x : ℕ} (hij : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j,hij using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

lemma fresh (j : ℕ) (hp : (a (j+4)).Prime) : a (j+4) ∉ terms j := by
  have ha : a (j+4) = OMA.S_oeis_a358026.next (terms j) := by
    unfold a
    rw [stable (i := j+1) (by omega) (by omega), terms, List.reverse_cons]
    rw [List.getD_append_right _ _ _ _ (by rw [term_len]; omega), term_len]
    simp
  rw [ha] at hp ⊢
  unfold OMA.S_oeis_a358026.next at hp ⊢
  generalize hs : {x : ℕ | 0 < x ∧ x ∉ terms j ∧
    Rule ((terms j).getD 1 0) ((terms j).getD 0 0) x} = s at hp ⊢
  by_cases h : s.Nonempty
  · have hm := Nat.sInf_mem h
    rw [← hs] at hm ⊢
    exact hm.2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hp
    exact (hp.ne_zero rfl).elim

end PrimePrefix

open PrimePrefix

theorem OMA.solution : OMA.R_oeis_a358026_R1_H4_R1.H1 := by
  intro m n hm pos lt hp hq
  by_cases small : n ≤ 3
  · have read (k : ℕ) (hk : k ≤ 3) : a k = [1,2,3].getD (k-1) 0 := by
      unfold a
      rw [stable (i := 0) (by omega) (by omega)]
      rfl
    rw [read m (by omega),read n small]
    interval_cases m <;> interval_cases n <;> decide
  by_contra! h
  have mem := covered (m-3) (by omega) _ (occurs pos) hp _ hq h
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = j+4 := ⟨n-4, by omega⟩
  exact fresh j hq (incl (by omega) mem)
