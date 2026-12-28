import OMAStatements.S_mo_386588_two_colour

/-!
# Ramsey numbers for integers, simultaneous three-colour obstruction
Companion to open-math-agents PR #331194, using the partial-sum idea and
witnesses from #169374. Formalized with OpenAI ChatGPT.

Bit s in a colour mask indicates that some subset of distinct integers of
that colour has sum s. Before painting i, discard targets already hit (v).
The low bits of v XOR (v+1) run through the first remaining target.
A positive sum s in all three colours rules out every n ≥ s+i, since n-s
has yet to be painted. These cutoffs, together with 101, form the mask u.
-/
namespace MO386588

def step (a i : Nat) := a.lor (a.shiftLeft i)

def live (bad i a b c : Nat) : Bool :=
  let v := ((a.lor b).lor c).lor bad
  let u := (((a.land b).land c).shiftRight 1).shiftLeft i.succ
  Nat.beq ((v.xor v.succ).land (u.lor (2^101))) 0

/-- Move the selected colour to the front, preserving the relative order
of the others. Selecting either of two adjacent empty colours produces
identical arguments, so a single certificate covers both choices. -/
def check (bad : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ _ => true)
    (fun _ next i a b c =>
      live bad i a b c &&
      (next i.succ (step a i) b c ||
       next i.succ (step b i) a c ||
       next i.succ (step c i) a b))

variable {bad d i a b c : Nat}

theorem fork (bad d i a b c : Nat)
    (ha : check bad d i.succ (step a i) b c = false)
    (hb : check bad d i.succ (step b i) a c = false)
    (hc : check bad d i.succ (step c i) a b = false) :
    check bad d.succ i a b c = false := by
  change (live bad i a b c && (check bad d i.succ (step a i) b c || check bad d i.succ (step b i) a c || check bad d i.succ (step c i) a b)) = false
  simp only [ha,hb,hc,Bool.or_false,Bool.and_false]

def excluded : Nat := 2^42 - 1 + 2^43 + 2^47
def only42 : Nat := 2^101 - 1 - 2^42
end MO386588

namespace MO386588

def Avoids (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ (b : Nat) (xs : List Nat), xs.Nodup →
    (∀ x ∈ xs, 0 < x ∧ x < n ∧ f x = b) → xs.sum ≠ n

def Possible (n k : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ x, 0 < x → x < n → f x < k) ∧ Avoids n f

def Reach (f : Nat → Nat) (b i t : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ (∀ x ∈ xs, 0 < x ∧ x < i ∧ f x = b) ∧ xs.sum = t

variable {f : Nat → Nat} {n k i a b c t : Nat}

theorem initial (f : Nat → Nat) (b t : Nat) :
    Nat.testBit 1 t = true ↔ Reach f b 1 t := by
  have h : (1 : Nat) = 2 ^ 0 := rfl
  rw [h, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · intro e
    exact ⟨[], by simp, by simp, e⟩
  · rintro ⟨xs, _, hall, rfl⟩
    cases xs with
    | nil => rfl
    | cons x xs => have := hall x (by simp); omega

theorem nextBit (h : 0 < i) (he : f i = b)
    (ha : ∀ t, a.testBit t = true → Reach f b i t)
    (ht : (step a i).testBit t = true) : Reach f b (i+1) t := by
  simp only [step, Nat.lor_eq, Nat.shiftLeft_eq', Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with old | ⟨le, bit⟩
  · obtain ⟨xs,nd,all,e⟩ := ha _ old
    exact ⟨xs,nd,fun x hx => ⟨(all x hx).1, Nat.lt_succ_of_lt (all x hx).2.1,
      (all x hx).2.2⟩,e⟩
  · obtain ⟨xs,nd,all,e⟩ := ha _ bit
    refine ⟨i :: xs, List.nodup_cons.mpr ⟨fun hi => Nat.lt_irrefl _ (all i hi).2.1,nd⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h, Nat.lt_succ_self _, he⟩
      exact ⟨(all x hx).1,Nat.lt_succ_of_lt (all x hx).2.1,(all x hx).2.2⟩
    · rw [List.sum_cons]; omega


/-- Adding one cannot change a bit above a zero bit. -/
theorem carry {v j : Nat} (h : v.testBit n = false) (gt : n < j) :
    v.testBit j = v.succ.testBit j := by
  induction n generalizing v j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have := Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
      rw [show v.succ / 2 = v / 2 by omega]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ] at h
      rw [Nat.testBit_succ, Nat.testBit_succ]
      by_cases e : v.succ / 2 = v / 2
      · rw [e]
      rw [show v.succ / 2 = (v/2).succ by omega]
      exact ih h (by omega)

variable {bad d p q r : Nat}

def Good (f : Nat → Nat) (i p a : Nat) : Prop :=
  ∀ t, a.testBit t = true → Reach f p i t

theorem Good.keep (g : Good f i p a) : Good f (i+1) p a := by
  intro t ht
  obtain ⟨xs,nd,all,e⟩ := g _ ht
  exact ⟨xs,nd,fun x hx => ⟨(all x hx).1, Nat.lt_succ_of_lt (all x hx).2.1,
    (all x hx).2.2⟩,e⟩

theorem Good.safe (g : Good f i p a) (hi : i ≤ n) (av : Avoids n f) :
    a.testBit n = false := by
  cases h : a.testBit n with
  | false => rfl
  | true =>
    obtain ⟨xs,nd,all,e⟩ := g _ h
    exact False.elim (av p xs nd (fun x hx => ⟨(all x hx).1,
      Nat.lt_of_lt_of_le (all x hx).2.1 hi,(all x hx).2.2⟩) e)

def Palette (f : Nat → Nat) (n p q r : Nat) : Prop :=
  ∀ x, 0 < x → x < n → f x = p ∨ f x = q ∨ f x = r

theorem survives (hi : 0 < i) (hin : i ≤ n) (hn : n ≤ 100)
    (hb : bad.testBit n = false) (av : Avoids n f) (pal : Palette f n p q r)
    (ga : Good f i p a) (gb : Good f i q b) (gc : Good f i r c) :
    live bad i a b c = true := by
  have hz : (a ||| b ||| c ||| bad).testBit n = false := by
    simp only [Nat.testBit_or,ga.safe hin av,gb.safe hin av,gc.safe hin av,hb]
    rfl
  unfold live
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.land_eq,Nat.lor_eq,Nat.xor_eq,Nat.shiftLeft_eq',Nat.shiftRight_eq',
    Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
  by_cases gt : n < j
  · rw [carry hz gt]
    simp
  have hcut : ((((a &&& b &&& c) >>> 1) <<< i.succ) ||| 2^101).testBit j = false := by
    simp only [Nat.testBit_or,Nat.testBit_two_pow,show (101 = j) = False by simp; omega,
      decide_false,Bool.or_false,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Nat.testBit_and]
    cases h : decide (j ≥ i.succ) with
    | false => rfl
    | true =>
      have hij := of_decide_eq_true h
      simp only [Bool.true_and]
      cases ha : a.testBit (1+(j-i.succ)) <;> simp
      cases he : b.testBit (1+(j-i.succ)) <;> simp
      cases hc : c.testBit (1+(j-i.succ)) with
      | false => rfl
      | true =>
        let x := n - (1+(j-i.succ))
        have hx : i ≤ x := by unfold x; omega
        have hxn : x < n := by unfold x; omega
        have hr : Reach f (f x) i (1+(j-i.succ)) := by
          rcases pal x (by omega) hxn with e|e|e
          · rw [e]; exact ga _ ha
          · rw [e]; exact gb _ he
          · rw [e]; exact gc _ hc
        obtain ⟨xs,nd,all,eq⟩ := hr
        exfalso
        apply av (f x) (x::xs)
        · exact List.nodup_cons.mpr ⟨fun h => by have := (all x h).2.1; omega,nd⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · exact ⟨by omega,by omega,rfl⟩
          have := all y hy
          exact ⟨by omega,by omega,this.2.2⟩
        · rw [List.sum_cons]; unfold x; omega
  rw [hcut, Bool.and_false]

theorem complete (hi : 0 < i) (hin : i+d ≤ n) (hn : n ≤ 100)
    (hb : bad.testBit n = false) (av : Avoids n f) (pal : Palette f n p q r)
    (ga : Good f i p a) (gb : Good f i q b) (gc : Good f i r c) :
    check bad d i a b c = true := by
  induction d generalizing i a b c p q r with
  | zero => rfl
  | succ d ih =>
    change (live bad i a b c && (check bad d i.succ (step a i) b c ||
      check bad d i.succ (step b i) a c || check bad d i.succ (step c i) a b)) = true
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    refine ⟨survives hi (by omega) hn hb av pal ga gb gc, ?_⟩
    rcases pal i hi (by omega) with e|e|e
    · exact .inl (.inl (ih (by omega) (by omega) pal
        (fun _ => nextBit hi e ga) gb.keep gc.keep))
    · have pal' : Palette f n q p r := by
        intro x hx hy
        rcases pal x hx hy with h|h|h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      exact .inl (.inr (ih (by omega) (by omega) pal'
        (fun _ => nextBit hi e gb) ga.keep gc.keep))
    · have pal' : Palette f n r p q := by
        intro x hx hy
        rcases pal x hx hy with h|h|h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inl h
      exact .inr (ih (by omega) (by omega) pal'
        (fun _ => nextBit hi e gc) ga.keep gb.keep)

theorem impossible (lo : 27 ≤ n) (hi : n ≤ 100) (hb : bad.testBit n = false)
    (cert : check bad 26 1 1 1 1 = false) : ¬ Possible n 3 := by
  rintro ⟨f,bound,av⟩
  have pal : Palette f n 0 1 2 := by
    intro x hx hy
    have := bound x hx hy
    omega
  have g (p : Nat) : Good f 1 p 1 := fun t => (initial f p t).mp
  have ok := complete (i := 1) (d := 26) (by decide) lo hi hb av pal (g 0) (g 1) (g 2)
  rw [cert] at ok
  contradiction
end MO386588

namespace MO386588
def value (n : Nat) : Nat :=
  if n = 2 then 1 else if n ≤ 11 then 2 else
  if n ≤ 41 ∨ n = 43 ∨ n = 47 then 3 else 4

variable {f : Nat → Nat} {n k i a b c t : Nat}
/-- Recompute sums on the full interval to certify explicit witnesses,
independently of any extension heuristic used to find them. -/
def sums (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 1
  | i+1 =>
    let a := sums f b i
    if f (i+1) = b then step a (i+1) else a

theorem covered (h : Reach f b (i+1) t) : (sums f b i).testBit t = true := by
  induction i generalizing t with
  | zero => exact (initial f b t).mpr h
  | succ i ih =>
    obtain ⟨xs,nd,all,rfl⟩ := h
    rw [sums]
    by_cases mem : i+1 ∈ xs
    · rw [if_pos (all _ mem).2.2,step,Nat.lor_eq,Nat.shiftLeft_eq',Nat.testBit_or]
      rw [Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        (List.perm_cons_erase mem).sum_nat,List.sum_cons]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel_left]
      apply ih
      refine ⟨xs.erase (i+1),nd.erase _,?_,rfl⟩
      intro x hx
      have hx' := all x (List.mem_of_mem_erase hx)
      have ne : x ≠ i+1 := by
        intro e
        subst x
        exact nd.not_mem_erase hx
      exact ⟨hx'.1,by omega,hx'.2.2⟩
    · have old : (sums f b i).testBit xs.sum = true := by
        apply ih
        refine ⟨xs,nd,?_,rfl⟩
        intro x hx
        have ne : x ≠ i+1 := fun e => mem (e ▸ hx)
        have := all x hx
        exact ⟨this.1,by omega,this.2.2⟩
      split
      · simp [step,Nat.testBit_or,old]
      · exact old

def verify (n k : Nat) (f : Nat → Nat) : Bool :=
  ((List.range n).all fun x => decide (f x < k)) &&
  ((List.range k).all fun j => !(sums f j (n-1)).testBit n)

theorem verified (hn : 2 ≤ n) (hv : verify n k f = true) : Possible n k := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,Bool.not_eq_true'] at hv
  refine ⟨f,fun x _ hx => hv.1 x hx,?_⟩
  intro j xs nd all eq
  have hj : j < k := by
    cases xs with
    | nil => simp at eq; omega
    | cons x xs =>
      have h := all x (by simp)
      rw [← h.2.2]
      exact hv.1 x h.2.1
  have h : Reach f j (n-1+1) n := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact ⟨xs,nd,all,eq⟩
  have bit := covered h
  rw [hv.2 j hj] at bit
  contradiction

def Exact (n r : Nat) : Prop := Possible n r ∧ ∀ k, k < r → ¬ Possible n k

theorem minimal {r : Nat} (h : Possible n (r+1)) (no : ¬ Possible n r) :
    Exact n (r+1) := by
  refine ⟨h, ?_⟩
  rintro k hk ⟨f,bound,av⟩
  exact no ⟨f,fun x hx hy => by have := bound x hx hy; omega,av⟩
end MO386588

namespace MO386588

/-- Bits 2x and 2x+1 encode the colour of x in the supplied partition. -/
def decode (w x : Nat) := (w.shiftRight (x*2)).land 3

theorem witnessOK (n w : Nat) (lo : 2 ≤ n)
    (test : verify n (value n) (decode w) = true) : Possible n (value n) :=
  verified lo test

theorem ok2 : Possible 2 (value 2) :=
  witnessOK 2 0 (by decide) (by decide +kernel)
theorem ok3 : Possible 3 (value 3) :=
  witnessOK 3 16 (by decide) (by decide +kernel)
theorem ok4 : Possible 4 (value 4) :=
  witnessOK 4 64 (by decide) (by decide +kernel)
theorem ok5 : Possible 5 (value 5) :=
  witnessOK 5 320 (by decide) (by decide +kernel)
theorem ok6 : Possible 6 (value 6) :=
  witnessOK 6 1344 (by decide) (by decide +kernel)
theorem ok7 : Possible 7 (value 7) :=
  witnessOK 7 5376 (by decide) (by decide +kernel)
theorem ok8 : Possible 8 (value 8) :=
  witnessOK 8 21760 (by decide) (by decide +kernel)
theorem ok9 : Possible 9 (value 9) :=
  witnessOK 9 70672 (by decide) (by decide +kernel)
theorem ok10 : Possible 10 (value 10) :=
  witnessOK 10 283664 (by decide) (by decide +kernel)
theorem ok11 : Possible 11 (value 11) :=
  witnessOK 11 1134608 (by decide) (by decide +kernel)
theorem ok12 : Possible 12 (value 12) :=
  witnessOK 12 5608448 (by decide) (by decide +kernel)
theorem ok13 : Possible 13 (value 13) :=
  witnessOK 13 22451200 (by decide) (by decide +kernel)
theorem ok14 : Possible 14 (value 14) :=
  witnessOK 14 89805824 (by decide) (by decide +kernel)
theorem ok15 : Possible 15 (value 15) :=
  witnessOK 15 359289856 (by decide) (by decide +kernel)
theorem ok16 : Possible 16 (value 16) :=
  witnessOK 16 1432965120 (by decide) (by decide +kernel)
theorem ok17 : Possible 17 (value 17) :=
  witnessOK 17 5732126720 (by decide) (by decide +kernel)
theorem ok18 : Possible 18 (value 18) :=
  witnessOK 18 22928510976 (by decide) (by decide +kernel)
theorem ok19 : Possible 19 (value 19) :=
  witnessOK 19 91715096576 (by decide) (by decide +kernel)
theorem ok20 : Possible 20 (value 20) :=
  witnessOK 20 366860390400 (by decide) (by decide +kernel)
theorem ok21 : Possible 21 (value 21) :=
  witnessOK 21 1467378716672 (by decide) (by decide +kernel)
theorem ok22 : Possible 22 (value 22) :=
  witnessOK 22 5865488072704 (by decide) (by decide +kernel)
theorem ok23 : Possible 23 (value 23) :=
  witnessOK 23 23461969084416 (by decide) (by decide +kernel)
theorem ok24 : Possible 24 (value 24) :=
  witnessOK 24 93846802874368 (by decide) (by decide +kernel)
theorem ok25 : Possible 25 (value 25) :=
  witnessOK 25 375390499848192 (by decide) (by decide +kernel)
theorem ok26 : Possible 26 (value 26) :=
  witnessOK 26 1501560926715904 (by decide) (by decide +kernel)
theorem ok27 : Possible 27 (value 27) :=
  witnessOK 27 6006242902622208 (by decide) (by decide +kernel)
theorem ok28 : Possible 28 (value 28) :=
  witnessOK 28 24025039256240128 (by decide) (by decide +kernel)
theorem ok29 : Possible 29 (value 29) :=
  witnessOK 29 96082569876275200 (by decide) (by decide +kernel)
theorem ok30 : Possible 30 (value 30) :=
  witnessOK 30 384330262329491456 (by decide) (by decide +kernel)
theorem ok31 : Possible 31 (value 31) :=
  witnessOK 31 1537322135944757248 (by decide) (by decide +kernel)
theorem ok32 : Possible 32 (value 32) :=
  witnessOK 32 6149288526616002560 (by decide) (by decide +kernel)
theorem ok33 : Possible 33 (value 33) :=
  witnessOK 33 24597154106480852992 (by decide) (by decide +kernel)
theorem ok34 : Possible 34 (value 34) :=
  witnessOK 34 98388634018109521920 (by decide) (by decide +kernel)
theorem ok35 : Possible 35 (value 35) :=
  witnessOK 35 393553427747538534400 (by decide) (by decide +kernel)
theorem ok36 : Possible 36 (value 36) :=
  witnessOK 36 1574483860790198747136 (by decide) (by decide +kernel)
theorem ok37 : Possible 37 (value 37) :=
  witnessOK 37 6296584626884788355072 (by decide) (by decide +kernel)
theorem ok38 : Possible 38 (value 38) :=
  witnessOK 38 25186338507539422117888 (by decide) (by decide +kernel)
theorem ok39 : Possible 39 (value 39) :=
  witnessOK 39 100745282253762948497408 (by decide) (by decide +kernel)
theorem ok40 : Possible 40 (value 40) :=
  witnessOK 40 402980267698328803999744 (by decide) (by decide +kernel)
theorem ok41 : Possible 41 (value 41) :=
  witnessOK 41 1611980644773864544993280 (by decide) (by decide +kernel)
theorem ok42 : Possible 42 (value 42) :=
  witnessOK 42 6447701581657760343523328 (by decide) (by decide +kernel)
theorem ok43 : Possible 43 (value 43) :=
  witnessOK 43 25810566248772332871028736 (by decide) (by decide +kernel)
theorem ok44 : Possible 44 (value 44) :=
  witnessOK 44 103163238276961547035344896 (by decide) (by decide +kernel)
theorem ok45 : Possible 45 (value 45) :=
  witnessOK 45 412652951954709213682597888 (by decide) (by decide +kernel)
theorem ok46 : Possible 46 (value 46) :=
  witnessOK 46 1650592941367442632118108160 (by decide) (by decide +kernel)
theorem ok47 : Possible 47 (value 47) :=
  witnessOK 47 5446936172855673209412981008 (by decide) (by decide +kernel)
theorem ok48 : Possible 48 (value 48) :=
  witnessOK 48 26409487878148633619315294208 (by decide) (by decide +kernel)
theorem ok49 : Possible 49 (value 49) :=
  witnessOK 49 105637951443415796407533043712 (by decide) (by decide +kernel)
theorem ok50 : Possible 50 (value 50) :=
  witnessOK 50 422551805699583405540796006400 (by decide) (by decide +kernel)
theorem ok51 : Possible 51 (value 51) :=
  witnessOK 51 1690207241633636076008007270400 (by decide) (by decide +kernel)
theorem ok52 : Possible 52 (value 52) :=
  witnessOK 52 6760828966474520257830765723648 (by decide) (by decide +kernel)
theorem ok53 : Possible 53 (value 53) :=
  witnessOK 53 27043315865819628255721477373952 (by decide) (by decide +kernel)
theorem ok54 : Possible 54 (value 54) :=
  witnessOK 54 108173263463278440824830335909888 (by decide) (by decide +kernel)
theorem ok55 : Possible 55 (value 55) :=
  witnessOK 55 432693055062039965719918845886464 (by decide) (by decide +kernel)
theorem ok56 : Possible 56 (value 56) :=
  witnessOK 56 1730767268487724867549748227211264 (by decide) (by decide +kernel)
theorem ok57 : Possible 57 (value 57) :=
  witnessOK 57 6923069073947283042544621285539840 (by decide) (by decide +kernel)
theorem ok58 : Possible 58 (value 58) :=
  witnessOK 58 27692276295784408648522315375575040 (by decide) (by decide +kernel)
theorem ok59 : Possible 59 (value 59) :=
  witnessOK 59 110769105260508893172073620144390144 (by decide) (by decide +kernel)
theorem ok60 : Possible 60 (value 60) :=
  witnessOK 60 443076421042035554241554822098583552 (by decide) (by decide +kernel)
theorem ok61 : Possible 61 (value 61) :=
  witnessOK 61 1772305684168142203131161250296233984 (by decide) (by decide +kernel)
theorem ok62 : Possible 62 (value 62) :=
  witnessOK 62 7089222736672568794077918536845492224 (by decide) (by decide +kernel)
theorem ok63 : Possible 63 (value 63) :=
  witnessOK 63 28356890951642040153800009201886429184 (by decide) (by decide +kernel)
theorem ok64 : Possible 64 (value 64) :=
  witnessOK 64 113427563806568146152952683087980920832 (by decide) (by decide +kernel)
theorem ok65 : Possible 65 (value 65) :=
  witnessOK 65 453710253958621965143915562790851444736 (by decide) (by decide +kernel)
theorem ok66 : Possible 66 (value 66) :=
  witnessOK 66 1814841019716667824005199164537177112576 (by decide) (by decide +kernel)
theorem ok67 : Possible 67 (value 67) :=
  witnessOK 67 7259358891640028307362783134880505004032 (by decide) (by decide +kernel)
theorem ok68 : Possible 68 (value 68) :=
  witnessOK 68 29037435566560113224728766338402246197248 (by decide) (by decide +kernel)
theorem ok69 : Possible 69 (value 69) :=
  witnessOK 69 116149742266240452895373290773206622273536 (by decide) (by decide +kernel)
theorem ok70 : Possible 70 (value 70) :=
  witnessOK 70 464598968745513860319994857195740329934848 (by decide) (by decide +kernel)
theorem ok71 : Possible 71 (value 71) :=
  witnessOK 71 1858395875955611102252898427017993994108928 (by decide) (by decide +kernel)
theorem ok72 : Possible 72 (value 72) :=
  witnessOK 72 7433583503518208264978069302011597714096128 (by decide) (by decide +kernel)
theorem ok73 : Possible 73 (value 73) :=
  witnessOK 73 29734334013748393734435254211536722203770880 (by decide) (by decide +kernel)
theorem ok74 : Possible 74 (value 74) :=
  witnessOK 74 118937336054668739445336735691907729293574144 (by decide) (by decide +kernel)
theorem ok75 : Possible 75 (value 75) :=
  witnessOK 75 475749344218676225431796055269580602427310080 (by decide) (by decide +kernel)
theorem ok76 : Possible 76 (value 76) :=
  witnessOK 76 1902997377207011901060269454602853268481638400 (by decide) (by decide +kernel)
theorem ok77 : Possible 77 (value 77) :=
  witnessOK 77 7611989508828052674842874268419211814888275968 (by decide) (by decide +kernel)
theorem ok78 : Possible 78 (value 78) :=
  witnessOK 78 30447958035312210699371497073658837327826386944 (by decide) (by decide +kernel)
theorem ok79 : Possible 79 (value 79) :=
  witnessOK 79 121791810363176548561037762720186272199949156352 (by decide) (by decide +kernel)
theorem ok80 : Possible 80 (value 80) :=
  witnessOK 80 487167241452706194343186153285894038500839260160 (by decide) (by decide +kernel)
theorem ok81 : Possible 81 (value 81) :=
  witnessOK 81 1948668965895895693250141607243051843077420351488 (by decide) (by decide +kernel)
theorem ok82 : Possible 82 (value 82) :=
  witnessOK 82 7794675863583582773000566428972135332582774538240 (by decide) (by decide +kernel)
theorem ok83 : Possible 83 (value 83) :=
  witnessOK 83 31178703454334332390076441663969220795096534876160 (by decide) (by decide +kernel)
theorem ok84 : Possible 84 (value 84) :=
  witnessOK 84 124714813817337303605476638021060255266781184131072 (by decide) (by decide +kernel)
theorem ok85 : Possible 85 (value 85) :=
  witnessOK 85 498859255269349214401624123137775660436594261753856 (by decide) (by decide +kernel)
theorem ok86 : Possible 86 (value 86) :=
  witnessOK 86 1995437021099175349641713440456559058553302629220352 (by decide) (by decide +kernel)
theorem ok87 : Possible 87 (value 87) :=
  witnessOK 87 7981748084309587430344856641275991992484239574564864 (by decide) (by decide +kernel)
theorem ok88 : Possible 88 (value 88) :=
  witnessOK 88 31926992337586798865481692129359495210386378670997504 (by decide) (by decide +kernel)
theorem ok89 : Possible 89 (value 89) :=
  witnessOK 89 127707969254175231793222882734771705270835829196980224 (by decide) (by decide +kernel)
theorem ok90 : Possible 90 (value 90) :=
  witnessOK 90 510838058361036687257494130028331671016105581970980864 (by decide) (by decide +kernel)
theorem ok91 : Possible 91 (value 91) :=
  witnessOK 91 2043327777554955099739701689392345197022340867434741760 (by decide) (by decide +kernel)
theorem ok92 : Possible 92 (value 92) :=
  witnessOK 92 8173309673046809475316707566925669583823024439102013440 (by decide) (by decide +kernel)
theorem ok93 : Possible 93 (value 93) :=
  witnessOK 93 32693238692276440882084967153046608878989472380135407616 (by decide) (by decide +kernel)
theorem ok94 : Possible 94 (value 94) :=
  witnessOK 94 130772954769105763528256791882256918902467490375975043072 (by decide) (by decide +kernel)
theorem ok95 : Possible 95 (value 95) :=
  witnessOK 95 523091818983651954087129390032696642120844468808925052928 (by decide) (by decide +kernel)
theorem ok96 : Possible 96 (value 96) :=
  witnessOK 96 2092469014420500325587451813589214526757158269570596274176 (by decide) (by decide +kernel)
theorem ok97 : Possible 97 (value 97) :=
  witnessOK 97 6800193546766337603288168732529438203944018501235394163504 (by decide) (by decide +kernel)
theorem ok98 : Possible 98 (value 98) :=
  witnessOK 98 33477973223367838653221184339462482493953227753471409402048 (by decide) (by decide +kernel)
theorem ok99 : Possible 99 (value 99) :=
  witnessOK 99 108803096748261401652610699717935710063828428837765189415728 (by decide) (by decide +kernel)
theorem ok100 : Possible 100 (value 100) :=
  witnessOK 100 535646020834420701166055904062155396151520033190551558566080 (by decide) (by decide +kernel)

theorem ok2to3 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 3) : Possible n (value n) := by
  by_cases h : n ≤ 2
  · have : n = 2 := by omega
    subst n
    exact ok2
  · have : n = 3 := by omega
    subst n
    exact ok3

theorem ok4to5 (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 5) : Possible n (value n) := by
  by_cases h : n ≤ 4
  · have : n = 4 := by omega
    subst n
    exact ok4
  · have : n = 5 := by omega
    subst n
    exact ok5

theorem ok2to5 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 5) : Possible n (value n) := by
  by_cases h : n ≤ 3
  · exact ok2to3 n (by omega) (by omega)
  · exact ok4to5 n (by omega) (by omega)

theorem ok6to7 (n : Nat) (lo : 6 ≤ n) (hi : n ≤ 7) : Possible n (value n) := by
  by_cases h : n ≤ 6
  · have : n = 6 := by omega
    subst n
    exact ok6
  · have : n = 7 := by omega
    subst n
    exact ok7

theorem ok6to8 (n : Nat) (lo : 6 ≤ n) (hi : n ≤ 8) : Possible n (value n) := by
  by_cases h : n ≤ 7
  · exact ok6to7 n (by omega) (by omega)
  · have : n = 8 := by omega
    subst n
    exact ok8

theorem ok2to8 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 8) : Possible n (value n) := by
  by_cases h : n ≤ 5
  · exact ok2to5 n (by omega) (by omega)
  · exact ok6to8 n (by omega) (by omega)

theorem ok9to10 (n : Nat) (lo : 9 ≤ n) (hi : n ≤ 10) : Possible n (value n) := by
  by_cases h : n ≤ 9
  · have : n = 9 := by omega
    subst n
    exact ok9
  · have : n = 10 := by omega
    subst n
    exact ok10

theorem ok9to11 (n : Nat) (lo : 9 ≤ n) (hi : n ≤ 11) : Possible n (value n) := by
  by_cases h : n ≤ 10
  · exact ok9to10 n (by omega) (by omega)
  · have : n = 11 := by omega
    subst n
    exact ok11

theorem ok12to13 (n : Nat) (lo : 12 ≤ n) (hi : n ≤ 13) : Possible n (value n) := by
  by_cases h : n ≤ 12
  · have : n = 12 := by omega
    subst n
    exact ok12
  · have : n = 13 := by omega
    subst n
    exact ok13

theorem ok12to14 (n : Nat) (lo : 12 ≤ n) (hi : n ≤ 14) : Possible n (value n) := by
  by_cases h : n ≤ 13
  · exact ok12to13 n (by omega) (by omega)
  · have : n = 14 := by omega
    subst n
    exact ok14

theorem ok9to14 (n : Nat) (lo : 9 ≤ n) (hi : n ≤ 14) : Possible n (value n) := by
  by_cases h : n ≤ 11
  · exact ok9to11 n (by omega) (by omega)
  · exact ok12to14 n (by omega) (by omega)

theorem ok2to14 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 14) : Possible n (value n) := by
  by_cases h : n ≤ 8
  · exact ok2to8 n (by omega) (by omega)
  · exact ok9to14 n (by omega) (by omega)

theorem ok15to16 (n : Nat) (lo : 15 ≤ n) (hi : n ≤ 16) : Possible n (value n) := by
  by_cases h : n ≤ 15
  · have : n = 15 := by omega
    subst n
    exact ok15
  · have : n = 16 := by omega
    subst n
    exact ok16

theorem ok15to17 (n : Nat) (lo : 15 ≤ n) (hi : n ≤ 17) : Possible n (value n) := by
  by_cases h : n ≤ 16
  · exact ok15to16 n (by omega) (by omega)
  · have : n = 17 := by omega
    subst n
    exact ok17

theorem ok18to19 (n : Nat) (lo : 18 ≤ n) (hi : n ≤ 19) : Possible n (value n) := by
  by_cases h : n ≤ 18
  · have : n = 18 := by omega
    subst n
    exact ok18
  · have : n = 19 := by omega
    subst n
    exact ok19

theorem ok18to20 (n : Nat) (lo : 18 ≤ n) (hi : n ≤ 20) : Possible n (value n) := by
  by_cases h : n ≤ 19
  · exact ok18to19 n (by omega) (by omega)
  · have : n = 20 := by omega
    subst n
    exact ok20

theorem ok15to20 (n : Nat) (lo : 15 ≤ n) (hi : n ≤ 20) : Possible n (value n) := by
  by_cases h : n ≤ 17
  · exact ok15to17 n (by omega) (by omega)
  · exact ok18to20 n (by omega) (by omega)

theorem ok21to22 (n : Nat) (lo : 21 ≤ n) (hi : n ≤ 22) : Possible n (value n) := by
  by_cases h : n ≤ 21
  · have : n = 21 := by omega
    subst n
    exact ok21
  · have : n = 22 := by omega
    subst n
    exact ok22

theorem ok21to23 (n : Nat) (lo : 21 ≤ n) (hi : n ≤ 23) : Possible n (value n) := by
  by_cases h : n ≤ 22
  · exact ok21to22 n (by omega) (by omega)
  · have : n = 23 := by omega
    subst n
    exact ok23

theorem ok24to25 (n : Nat) (lo : 24 ≤ n) (hi : n ≤ 25) : Possible n (value n) := by
  by_cases h : n ≤ 24
  · have : n = 24 := by omega
    subst n
    exact ok24
  · have : n = 25 := by omega
    subst n
    exact ok25

theorem ok24to26 (n : Nat) (lo : 24 ≤ n) (hi : n ≤ 26) : Possible n (value n) := by
  by_cases h : n ≤ 25
  · exact ok24to25 n (by omega) (by omega)
  · have : n = 26 := by omega
    subst n
    exact ok26

theorem ok21to26 (n : Nat) (lo : 21 ≤ n) (hi : n ≤ 26) : Possible n (value n) := by
  by_cases h : n ≤ 23
  · exact ok21to23 n (by omega) (by omega)
  · exact ok24to26 n (by omega) (by omega)

theorem ok15to26 (n : Nat) (lo : 15 ≤ n) (hi : n ≤ 26) : Possible n (value n) := by
  by_cases h : n ≤ 20
  · exact ok15to20 n (by omega) (by omega)
  · exact ok21to26 n (by omega) (by omega)

theorem ok2to26 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 26) : Possible n (value n) := by
  by_cases h : n ≤ 14
  · exact ok2to14 n (by omega) (by omega)
  · exact ok15to26 n (by omega) (by omega)

theorem ok27to28 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 28) : Possible n (value n) := by
  by_cases h : n ≤ 27
  · have : n = 27 := by omega
    subst n
    exact ok27
  · have : n = 28 := by omega
    subst n
    exact ok28

theorem ok29to30 (n : Nat) (lo : 29 ≤ n) (hi : n ≤ 30) : Possible n (value n) := by
  by_cases h : n ≤ 29
  · have : n = 29 := by omega
    subst n
    exact ok29
  · have : n = 30 := by omega
    subst n
    exact ok30

theorem ok27to30 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 30) : Possible n (value n) := by
  by_cases h : n ≤ 28
  · exact ok27to28 n (by omega) (by omega)
  · exact ok29to30 n (by omega) (by omega)

theorem ok31to32 (n : Nat) (lo : 31 ≤ n) (hi : n ≤ 32) : Possible n (value n) := by
  by_cases h : n ≤ 31
  · have : n = 31 := by omega
    subst n
    exact ok31
  · have : n = 32 := by omega
    subst n
    exact ok32

theorem ok31to33 (n : Nat) (lo : 31 ≤ n) (hi : n ≤ 33) : Possible n (value n) := by
  by_cases h : n ≤ 32
  · exact ok31to32 n (by omega) (by omega)
  · have : n = 33 := by omega
    subst n
    exact ok33

theorem ok27to33 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 33) : Possible n (value n) := by
  by_cases h : n ≤ 30
  · exact ok27to30 n (by omega) (by omega)
  · exact ok31to33 n (by omega) (by omega)

theorem ok34to35 (n : Nat) (lo : 34 ≤ n) (hi : n ≤ 35) : Possible n (value n) := by
  by_cases h : n ≤ 34
  · have : n = 34 := by omega
    subst n
    exact ok34
  · have : n = 35 := by omega
    subst n
    exact ok35

theorem ok34to36 (n : Nat) (lo : 34 ≤ n) (hi : n ≤ 36) : Possible n (value n) := by
  by_cases h : n ≤ 35
  · exact ok34to35 n (by omega) (by omega)
  · have : n = 36 := by omega
    subst n
    exact ok36

theorem ok37to38 (n : Nat) (lo : 37 ≤ n) (hi : n ≤ 38) : Possible n (value n) := by
  by_cases h : n ≤ 37
  · have : n = 37 := by omega
    subst n
    exact ok37
  · have : n = 38 := by omega
    subst n
    exact ok38

theorem ok37to39 (n : Nat) (lo : 37 ≤ n) (hi : n ≤ 39) : Possible n (value n) := by
  by_cases h : n ≤ 38
  · exact ok37to38 n (by omega) (by omega)
  · have : n = 39 := by omega
    subst n
    exact ok39

theorem ok34to39 (n : Nat) (lo : 34 ≤ n) (hi : n ≤ 39) : Possible n (value n) := by
  by_cases h : n ≤ 36
  · exact ok34to36 n (by omega) (by omega)
  · exact ok37to39 n (by omega) (by omega)

theorem ok27to39 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 39) : Possible n (value n) := by
  by_cases h : n ≤ 33
  · exact ok27to33 n (by omega) (by omega)
  · exact ok34to39 n (by omega) (by omega)

theorem ok40to41 (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 41) : Possible n (value n) := by
  by_cases h : n ≤ 40
  · have : n = 40 := by omega
    subst n
    exact ok40
  · have : n = 41 := by omega
    subst n
    exact ok41

theorem ok40to42 (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 42) : Possible n (value n) := by
  by_cases h : n ≤ 41
  · exact ok40to41 n (by omega) (by omega)
  · have : n = 42 := by omega
    subst n
    exact ok42

theorem ok43to44 (n : Nat) (lo : 43 ≤ n) (hi : n ≤ 44) : Possible n (value n) := by
  by_cases h : n ≤ 43
  · have : n = 43 := by omega
    subst n
    exact ok43
  · have : n = 44 := by omega
    subst n
    exact ok44

theorem ok43to45 (n : Nat) (lo : 43 ≤ n) (hi : n ≤ 45) : Possible n (value n) := by
  by_cases h : n ≤ 44
  · exact ok43to44 n (by omega) (by omega)
  · have : n = 45 := by omega
    subst n
    exact ok45

theorem ok40to45 (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 45) : Possible n (value n) := by
  by_cases h : n ≤ 42
  · exact ok40to42 n (by omega) (by omega)
  · exact ok43to45 n (by omega) (by omega)

theorem ok46to47 (n : Nat) (lo : 46 ≤ n) (hi : n ≤ 47) : Possible n (value n) := by
  by_cases h : n ≤ 46
  · have : n = 46 := by omega
    subst n
    exact ok46
  · have : n = 47 := by omega
    subst n
    exact ok47

theorem ok46to48 (n : Nat) (lo : 46 ≤ n) (hi : n ≤ 48) : Possible n (value n) := by
  by_cases h : n ≤ 47
  · exact ok46to47 n (by omega) (by omega)
  · have : n = 48 := by omega
    subst n
    exact ok48

theorem ok49to50 (n : Nat) (lo : 49 ≤ n) (hi : n ≤ 50) : Possible n (value n) := by
  by_cases h : n ≤ 49
  · have : n = 49 := by omega
    subst n
    exact ok49
  · have : n = 50 := by omega
    subst n
    exact ok50

theorem ok49to51 (n : Nat) (lo : 49 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 50
  · exact ok49to50 n (by omega) (by omega)
  · have : n = 51 := by omega
    subst n
    exact ok51

theorem ok46to51 (n : Nat) (lo : 46 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 48
  · exact ok46to48 n (by omega) (by omega)
  · exact ok49to51 n (by omega) (by omega)

theorem ok40to51 (n : Nat) (lo : 40 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 45
  · exact ok40to45 n (by omega) (by omega)
  · exact ok46to51 n (by omega) (by omega)

theorem ok27to51 (n : Nat) (lo : 27 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 39
  · exact ok27to39 n (by omega) (by omega)
  · exact ok40to51 n (by omega) (by omega)

theorem ok2to51 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 51) : Possible n (value n) := by
  by_cases h : n ≤ 26
  · exact ok2to26 n (by omega) (by omega)
  · exact ok27to51 n (by omega) (by omega)

theorem ok52to53 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 53) : Possible n (value n) := by
  by_cases h : n ≤ 52
  · have : n = 52 := by omega
    subst n
    exact ok52
  · have : n = 53 := by omega
    subst n
    exact ok53

theorem ok54to55 (n : Nat) (lo : 54 ≤ n) (hi : n ≤ 55) : Possible n (value n) := by
  by_cases h : n ≤ 54
  · have : n = 54 := by omega
    subst n
    exact ok54
  · have : n = 55 := by omega
    subst n
    exact ok55

theorem ok52to55 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 55) : Possible n (value n) := by
  by_cases h : n ≤ 53
  · exact ok52to53 n (by omega) (by omega)
  · exact ok54to55 n (by omega) (by omega)

theorem ok56to57 (n : Nat) (lo : 56 ≤ n) (hi : n ≤ 57) : Possible n (value n) := by
  by_cases h : n ≤ 56
  · have : n = 56 := by omega
    subst n
    exact ok56
  · have : n = 57 := by omega
    subst n
    exact ok57

theorem ok56to58 (n : Nat) (lo : 56 ≤ n) (hi : n ≤ 58) : Possible n (value n) := by
  by_cases h : n ≤ 57
  · exact ok56to57 n (by omega) (by omega)
  · have : n = 58 := by omega
    subst n
    exact ok58

theorem ok52to58 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 58) : Possible n (value n) := by
  by_cases h : n ≤ 55
  · exact ok52to55 n (by omega) (by omega)
  · exact ok56to58 n (by omega) (by omega)

theorem ok59to60 (n : Nat) (lo : 59 ≤ n) (hi : n ≤ 60) : Possible n (value n) := by
  by_cases h : n ≤ 59
  · have : n = 59 := by omega
    subst n
    exact ok59
  · have : n = 60 := by omega
    subst n
    exact ok60

theorem ok59to61 (n : Nat) (lo : 59 ≤ n) (hi : n ≤ 61) : Possible n (value n) := by
  by_cases h : n ≤ 60
  · exact ok59to60 n (by omega) (by omega)
  · have : n = 61 := by omega
    subst n
    exact ok61

theorem ok62to63 (n : Nat) (lo : 62 ≤ n) (hi : n ≤ 63) : Possible n (value n) := by
  by_cases h : n ≤ 62
  · have : n = 62 := by omega
    subst n
    exact ok62
  · have : n = 63 := by omega
    subst n
    exact ok63

theorem ok62to64 (n : Nat) (lo : 62 ≤ n) (hi : n ≤ 64) : Possible n (value n) := by
  by_cases h : n ≤ 63
  · exact ok62to63 n (by omega) (by omega)
  · have : n = 64 := by omega
    subst n
    exact ok64

theorem ok59to64 (n : Nat) (lo : 59 ≤ n) (hi : n ≤ 64) : Possible n (value n) := by
  by_cases h : n ≤ 61
  · exact ok59to61 n (by omega) (by omega)
  · exact ok62to64 n (by omega) (by omega)

theorem ok52to64 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 64) : Possible n (value n) := by
  by_cases h : n ≤ 58
  · exact ok52to58 n (by omega) (by omega)
  · exact ok59to64 n (by omega) (by omega)

theorem ok65to66 (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 66) : Possible n (value n) := by
  by_cases h : n ≤ 65
  · have : n = 65 := by omega
    subst n
    exact ok65
  · have : n = 66 := by omega
    subst n
    exact ok66

theorem ok65to67 (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 67) : Possible n (value n) := by
  by_cases h : n ≤ 66
  · exact ok65to66 n (by omega) (by omega)
  · have : n = 67 := by omega
    subst n
    exact ok67

theorem ok68to69 (n : Nat) (lo : 68 ≤ n) (hi : n ≤ 69) : Possible n (value n) := by
  by_cases h : n ≤ 68
  · have : n = 68 := by omega
    subst n
    exact ok68
  · have : n = 69 := by omega
    subst n
    exact ok69

theorem ok68to70 (n : Nat) (lo : 68 ≤ n) (hi : n ≤ 70) : Possible n (value n) := by
  by_cases h : n ≤ 69
  · exact ok68to69 n (by omega) (by omega)
  · have : n = 70 := by omega
    subst n
    exact ok70

theorem ok65to70 (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 70) : Possible n (value n) := by
  by_cases h : n ≤ 67
  · exact ok65to67 n (by omega) (by omega)
  · exact ok68to70 n (by omega) (by omega)

theorem ok71to72 (n : Nat) (lo : 71 ≤ n) (hi : n ≤ 72) : Possible n (value n) := by
  by_cases h : n ≤ 71
  · have : n = 71 := by omega
    subst n
    exact ok71
  · have : n = 72 := by omega
    subst n
    exact ok72

theorem ok71to73 (n : Nat) (lo : 71 ≤ n) (hi : n ≤ 73) : Possible n (value n) := by
  by_cases h : n ≤ 72
  · exact ok71to72 n (by omega) (by omega)
  · have : n = 73 := by omega
    subst n
    exact ok73

theorem ok74to75 (n : Nat) (lo : 74 ≤ n) (hi : n ≤ 75) : Possible n (value n) := by
  by_cases h : n ≤ 74
  · have : n = 74 := by omega
    subst n
    exact ok74
  · have : n = 75 := by omega
    subst n
    exact ok75

theorem ok74to76 (n : Nat) (lo : 74 ≤ n) (hi : n ≤ 76) : Possible n (value n) := by
  by_cases h : n ≤ 75
  · exact ok74to75 n (by omega) (by omega)
  · have : n = 76 := by omega
    subst n
    exact ok76

theorem ok71to76 (n : Nat) (lo : 71 ≤ n) (hi : n ≤ 76) : Possible n (value n) := by
  by_cases h : n ≤ 73
  · exact ok71to73 n (by omega) (by omega)
  · exact ok74to76 n (by omega) (by omega)

theorem ok65to76 (n : Nat) (lo : 65 ≤ n) (hi : n ≤ 76) : Possible n (value n) := by
  by_cases h : n ≤ 70
  · exact ok65to70 n (by omega) (by omega)
  · exact ok71to76 n (by omega) (by omega)

theorem ok52to76 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 76) : Possible n (value n) := by
  by_cases h : n ≤ 64
  · exact ok52to64 n (by omega) (by omega)
  · exact ok65to76 n (by omega) (by omega)

theorem ok77to78 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 78) : Possible n (value n) := by
  by_cases h : n ≤ 77
  · have : n = 77 := by omega
    subst n
    exact ok77
  · have : n = 78 := by omega
    subst n
    exact ok78

theorem ok77to79 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 79) : Possible n (value n) := by
  by_cases h : n ≤ 78
  · exact ok77to78 n (by omega) (by omega)
  · have : n = 79 := by omega
    subst n
    exact ok79

theorem ok80to81 (n : Nat) (lo : 80 ≤ n) (hi : n ≤ 81) : Possible n (value n) := by
  by_cases h : n ≤ 80
  · have : n = 80 := by omega
    subst n
    exact ok80
  · have : n = 81 := by omega
    subst n
    exact ok81

theorem ok80to82 (n : Nat) (lo : 80 ≤ n) (hi : n ≤ 82) : Possible n (value n) := by
  by_cases h : n ≤ 81
  · exact ok80to81 n (by omega) (by omega)
  · have : n = 82 := by omega
    subst n
    exact ok82

theorem ok77to82 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 82) : Possible n (value n) := by
  by_cases h : n ≤ 79
  · exact ok77to79 n (by omega) (by omega)
  · exact ok80to82 n (by omega) (by omega)

theorem ok83to84 (n : Nat) (lo : 83 ≤ n) (hi : n ≤ 84) : Possible n (value n) := by
  by_cases h : n ≤ 83
  · have : n = 83 := by omega
    subst n
    exact ok83
  · have : n = 84 := by omega
    subst n
    exact ok84

theorem ok83to85 (n : Nat) (lo : 83 ≤ n) (hi : n ≤ 85) : Possible n (value n) := by
  by_cases h : n ≤ 84
  · exact ok83to84 n (by omega) (by omega)
  · have : n = 85 := by omega
    subst n
    exact ok85

theorem ok86to87 (n : Nat) (lo : 86 ≤ n) (hi : n ≤ 87) : Possible n (value n) := by
  by_cases h : n ≤ 86
  · have : n = 86 := by omega
    subst n
    exact ok86
  · have : n = 87 := by omega
    subst n
    exact ok87

theorem ok86to88 (n : Nat) (lo : 86 ≤ n) (hi : n ≤ 88) : Possible n (value n) := by
  by_cases h : n ≤ 87
  · exact ok86to87 n (by omega) (by omega)
  · have : n = 88 := by omega
    subst n
    exact ok88

theorem ok83to88 (n : Nat) (lo : 83 ≤ n) (hi : n ≤ 88) : Possible n (value n) := by
  by_cases h : n ≤ 85
  · exact ok83to85 n (by omega) (by omega)
  · exact ok86to88 n (by omega) (by omega)

theorem ok77to88 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 88) : Possible n (value n) := by
  by_cases h : n ≤ 82
  · exact ok77to82 n (by omega) (by omega)
  · exact ok83to88 n (by omega) (by omega)

theorem ok89to90 (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 90) : Possible n (value n) := by
  by_cases h : n ≤ 89
  · have : n = 89 := by omega
    subst n
    exact ok89
  · have : n = 90 := by omega
    subst n
    exact ok90

theorem ok89to91 (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 91) : Possible n (value n) := by
  by_cases h : n ≤ 90
  · exact ok89to90 n (by omega) (by omega)
  · have : n = 91 := by omega
    subst n
    exact ok91

theorem ok92to93 (n : Nat) (lo : 92 ≤ n) (hi : n ≤ 93) : Possible n (value n) := by
  by_cases h : n ≤ 92
  · have : n = 92 := by omega
    subst n
    exact ok92
  · have : n = 93 := by omega
    subst n
    exact ok93

theorem ok92to94 (n : Nat) (lo : 92 ≤ n) (hi : n ≤ 94) : Possible n (value n) := by
  by_cases h : n ≤ 93
  · exact ok92to93 n (by omega) (by omega)
  · have : n = 94 := by omega
    subst n
    exact ok94

theorem ok89to94 (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 94) : Possible n (value n) := by
  by_cases h : n ≤ 91
  · exact ok89to91 n (by omega) (by omega)
  · exact ok92to94 n (by omega) (by omega)

theorem ok95to96 (n : Nat) (lo : 95 ≤ n) (hi : n ≤ 96) : Possible n (value n) := by
  by_cases h : n ≤ 95
  · have : n = 95 := by omega
    subst n
    exact ok95
  · have : n = 96 := by omega
    subst n
    exact ok96

theorem ok95to97 (n : Nat) (lo : 95 ≤ n) (hi : n ≤ 97) : Possible n (value n) := by
  by_cases h : n ≤ 96
  · exact ok95to96 n (by omega) (by omega)
  · have : n = 97 := by omega
    subst n
    exact ok97

theorem ok98to99 (n : Nat) (lo : 98 ≤ n) (hi : n ≤ 99) : Possible n (value n) := by
  by_cases h : n ≤ 98
  · have : n = 98 := by omega
    subst n
    exact ok98
  · have : n = 99 := by omega
    subst n
    exact ok99

theorem ok98to100 (n : Nat) (lo : 98 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 99
  · exact ok98to99 n (by omega) (by omega)
  · have : n = 100 := by omega
    subst n
    exact ok100

theorem ok95to100 (n : Nat) (lo : 95 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 97
  · exact ok95to97 n (by omega) (by omega)
  · exact ok98to100 n (by omega) (by omega)

theorem ok89to100 (n : Nat) (lo : 89 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 94
  · exact ok89to94 n (by omega) (by omega)
  · exact ok95to100 n (by omega) (by omega)

theorem ok77to100 (n : Nat) (lo : 77 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 88
  · exact ok77to88 n (by omega) (by omega)
  · exact ok89to100 n (by omega) (by omega)

theorem ok52to100 (n : Nat) (lo : 52 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 76
  · exact ok52to76 n (by omega) (by omega)
  · exact ok77to100 n (by omega) (by omega)

theorem ok2to100 (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 100) : Possible n (value n) := by
  by_cases h : n ≤ 51
  · exact ok2to51 n (by omega) (by omega)
  · exact ok52to100 n (by omega) (by omega)

theorem upperBound {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 100) : Possible n (value n) :=
  ok2to100 n lo hi

end MO386588

/-!
# Ramsey numbers for integers — the two-colour threshold and exact values to 100

Source: https://mathoverflow.net/questions/386588/ramsey-numbers-for-integers
The second paragraph asks whether 11 is the largest n with f(n) = 2.
This companion to mo-386588 preserves the example formalized by @Genbox
in #82998. See the argument by @jdnsjxhbsjdhj in #169374 and review #122048.
Formalized with OpenAI ChatGPT.

A colouring on all naturals is restricted to 1 ≤ x < n. Every colouring of
that interval extends arbitrarily outside it. A list with no repetitions
represents a finite subset in any order. The one-colour case at 11 fails
already on 1 and 10. The finite table is the one in #169374.
The first target requiring four colours is 42, followed by a return to
three colours at 43 and again at 47. No value above 100 is asserted.
-/

namespace MO386588.Binary

def Avoids (n : Nat) (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (xs : List Nat), xs.Nodup →
    (∀ x ∈ xs, 0 < x ∧ x < n ∧ c x = b) → xs.sum ≠ n

def Hit (n : Nat) (c : Nat → Bool) : Prop :=
  (∃ a b, 0 < a ∧ a < b ∧ b < n ∧ a + b = n ∧ c a = c b) ∨
  (∃ a b d, 0 < a ∧ a < b ∧ b < d ∧ d < n ∧ a + b + d = n ∧
    c a = c b ∧ c b = c d)

variable {n m : Nat} {c : Nat → Bool}

theorem opposite (h : ¬ Hit n c) {s : Nat} (hs : 0 < s) (hlt : 2*s < n) :
    c s ≠ c (n-s) := by
  intro e
  exact h (.inl ⟨s,n-s,hs,by omega,by omega,by omega,e⟩)

private theorem twoColors {a b d : Bool} (h : a ≠ b) (g : d ≠ b) : a = d := by
  cases a <;> cases b <;> cases d <;> simp_all

theorem addColor (h : ¬ Hit n c) (hm : 2*m < n) {u v : Nat}
    (hu : 0 < u) (hv : u < v) (hs : u+v ≤ m) (e : c u = c v) :
    c (u+v) = c u := by
  apply twoColors (opposite h (s := u+v) (by omega) (by omega))
  intro g
  exact h (.inr ⟨u,v,n-(u+v),hu,hv,by omega,by omega,by omega,e,e.symm.trans g⟩)

theorem red (h : ¬ Hit n c) (hm : 2*m < n) (e : c 3 = c 1) :
    ∀ k, 3 ≤ k → k ≤ m → c k = c 1 := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro lo hi
    by_cases eq : k = 2
    · subst k
      exact e
    rw [Nat.add_comm]
    exact addColor h hm (by decide) (by omega) (by omega) (ih (by omega) (by omega)).symm

theorem blue (h : ¬ Hit n c) (hm : 2*m < n) (h5 : 5 ≤ m) (e : c 3 ≠ c 1) :
    ∀ k, 2 ≤ k → k ≤ m → c k = c 3 := by
  have b2 : c 2 = c 3 := by
    apply twoColors _ e
    intro r
    exact e (addColor h hm (u := 1) (v := 2) (by decide) (by decide) (by omega) r.symm)
  have b5 : c 5 = c 3 :=
    (addColor h hm (u := 2) (v := 3) (by decide) (by decide) h5 b2).trans b2
  have b4 : c 4 = c 3 := by
    apply twoColors _ e
    intro r
    exact e (b5.symm.trans (addColor h hm (u := 1) (v := 4)
      (by decide) (by decide) h5 r.symm))
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro lo hi
    by_cases small : k ≤ 4
    · have casesK : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases casesK with rfl | rfl | rfl
      · exact b2
      · rfl
      · exact b4
    have t := ih (k-2) (by omega) (by omega) (by omega)
    have s := addColor h hm (u := 2) (v := k-2) (by decide) (by omega)
      (by omega) (b2.trans t.symm)
    rw [show 2 + (k-2) = k by omega] at s
    exact s.trans b2

theorem upper (hn : 12 ≤ n) (c : Nat → Bool) : Hit n c := by
  apply Classical.byContradiction
  intro h
  let m := (n-1)/2
  have hm : 2*m < n := by omega
  have h5 : 5 ≤ m := by omega
  have parity : n = 2*m+1 ∨ n = 2*m+2 := by omega
  apply h
  right
  by_cases e : c 3 = c 1
  · have r := red h hm e
    rcases parity with odd | even
    · have t := r (m-2) (by omega) (by omega)
      exact ⟨3,m-2,m,by omega,by omega,by omega,by omega,by omega,
        e.trans t.symm,t.trans (r m (by omega) (by omega)).symm⟩
    · have t := r (m-1) (by omega) (by omega)
      exact ⟨3,m-1,m,by omega,by omega,by omega,by omega,by omega,
        e.trans t.symm,t.trans (r m (by omega) (by omega)).symm⟩
  · have b := blue h hm h5 e
    have t := b (m-1) (by omega) (by omega)
    have g := t.trans (b m (by omega) (by omega)).symm
    rcases parity with odd | even
    · exact ⟨2,m-1,m,by omega,by omega,by omega,by omega,by omega,
        (b 2 (by decide) (by omega)).trans t.symm,g⟩
    · exact ⟨3,m-1,m,by omega,by omega,by omega,by omega,by omega,t.symm,g⟩

theorem hit_excludes (hit : Hit n c) : ¬ Avoids n c := by
  intro av
  rcases hit with ⟨a,b,ha,hab,hb,s,e⟩ | ⟨a,b,d,ha,hab,hbd,hd,s,e,f⟩
  · apply av (c b) [a,b]
    · simp [Nat.ne_of_lt hab]
    · simp [e] <;> omega
    · simpa using s
  · apply av (c d) [a,b,d]
    · simp [Nat.ne_of_lt hab, Nat.ne_of_lt hbd, Nat.ne_of_lt (Nat.lt_trans hab hbd)]
    · simp [e,f] <;> omega
    · simpa [Nat.add_assoc] using s

theorem one_color_fails (c : Nat → Bool) (same : c 1 = c 10) : ¬ Avoids 11 c :=
  hit_excludes (.inl ⟨1,10,by decide,by decide,by decide,rfl,same⟩)

/-- Recode the two available natural numbers as Booleans on the interval. -/
theorem toBool (h : Possible n 2) : ∃ c, Avoids n c := by
  obtain ⟨f,bound,av⟩ := h
  refine ⟨fun x => decide (f x = 1), ?_⟩
  intro b xs nd hall
  apply av (if b then 1 else 0) xs nd
  intro x hx
  obtain ⟨h1,h2,e⟩ := hall x hx
  have := bound x h1 h2
  refine ⟨h1,h2,?_⟩
  cases b <;> simp at e ⊢ <;> omega

theorem noTwo (lo : 12 ≤ n) : ¬ Possible n 2 := by
  intro h
  obtain ⟨c,good⟩ := toBool h
  exact hit_excludes (upper lo c) good
end MO386588.Binary

namespace MO386588
variable {n : Nat}

theorem noOne (lo : 3 ≤ n) : ¬ Possible n 1 := by
  rintro ⟨f,bound,av⟩
  apply av 0 [1,n-1]
  · simp; omega
  · intro x hx
    simp at hx
    have hx1 : 0 < x := by omega
    have hx2 : x < n := by omega
    have := bound x hx1 hx2
    exact ⟨hx1,hx2,by omega⟩
  · simp; omega

theorem active (lo : 42 ≤ n) (hi : n ≤ 100) (h43 : n ≠ 43) (h47 : n ≠ 47) :
    excluded.testBit n = false := by
  have test : ((List.range 101).all fun j =>
      decide (j < 42 ∨ j = 43 ∨ j = 47) || !excluded.testBit j) = true := by decide +kernel
  have h := List.all_eq_true.mp test n (List.mem_range.mpr (by omega))
  simpa [show ¬ n < 42 by omega,h43,h47] using h

theorem tableOf (cert : check excluded 26 1 1 1 1 = false)
    (lo : 2 ≤ n) (hi : n ≤ 100) : Exact n (value n) := by
  have ok := upperBound lo hi
  unfold value at ok ⊢
  split at ok <;> rename_i h2
  · rw [if_pos h2]
    refine ⟨ok, ?_⟩
    rintro k hk ⟨f,bound,_⟩
    have := bound 1 (by decide) (by omega)
    omega
  rw [if_neg h2]
  split at ok <;> rename_i h11
  · rw [if_pos h11]
    exact minimal ok (noOne (by omega))
  rw [if_neg h11]
  split at ok <;> rename_i h3
  · rw [if_pos h3]
    exact minimal ok (Binary.noTwo (by omega))
  rw [if_neg h3]
  exact minimal ok (impossible (by omega) hi
    (active (by omega) hi (by omega) (by omega)) cert)

theorem firstFourOf (cert : check excluded 26 1 1 1 1 = false) :
    Exact 42 4 ∧ ∀ m, 2 ≤ m → m < 42 → Possible m 3 := by
  refine ⟨tableOf cert (n := 42) (by decide) (by decide), ?_⟩
  intro m lo hi
  obtain ⟨f,bound,av⟩ := upperBound lo (by omega)
  have hv : value m ≤ 3 := by
    unfold value
    repeat' first | split | omega
  exact ⟨f,fun x hx hy => Nat.lt_of_lt_of_le (bound x hx hy) hv,av⟩

end MO386588

namespace MO386588
set_option maxHeartbeats 8000000 in
theorem t91 : check excluded 16 11 1125899906842623 65 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t462 : check excluded 18 9 39321 4063215 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t133 : check excluded 18 9 524287 276705 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1134 : check excluded 18 9 24113133 387 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t238 : check excluded 18 9 257 4701937 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1756 : check excluded 18 9 4942697 387 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1307 : check excluded 18 9 257 3670011 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t196 : check excluded 18 9 257 4257 131071 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1054 : check excluded 18 9 24113133 6579 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t555 : check excluded 17 10 34359738367 257 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t117 : check excluded 18 9 33153 65 65535 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1666 : check excluded 18 9 327155673 165 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1860 : check excluded 19 8 38313 3315 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t504 : check excluded 19 8 19609 2145 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1384 : check excluded 18 9 257 23068661 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t859 : check excluded 18 9 99203 1572861 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t326 : check excluded 18 9 1048575 142545 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1252 : check excluded 17 10 240518168571 325 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1329 : check excluded 18 9 71104993 443 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1564 : check excluded 18 9 29360123 325 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1706 : check excluded 18 9 5037465 325 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t751 : check excluded 19 8 2193 19305 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t203 : check excluded 18 9 8481 129 131071 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1058 : check excluded 18 9 24113133 129 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1263 : check excluded 18 9 3670011 129 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t558 : check excluded 18 9 298377 524287 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1248 : check excluded 18 9 3670011 41925 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t901 : check excluded 18 9 16705 3145725 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t527 : check excluded 18 9 31977423 33 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1424 : check excluded 18 9 257 7340027 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t495 : check excluded 18 9 5037465 65 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t193 : check excluded 17 10 17179869183 4257 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1405 : check excluded 18 9 2154945 2805 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t578 : check excluded 17 10 137438953471 585 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1079 : check excluded 18 9 47710125 65 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t995 : check excluded 17 10 1786706395123 45 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t532 : check excluded 18 9 5037465 975 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t491 : check excluded 18 9 16252911 65 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1331 : check excluded 18 9 1285 276705 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t673 : check excluded 18 9 551265 1161 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1646 : check excluded 18 9 165674937 195 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1547 : check excluded 18 9 36634065 891 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1316 : check excluded 18 9 5437349 65 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1770 : check excluded 18 9 6415299 297 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1681 : check excluded 19 8 19609 6371 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1600 : check excluded 18 9 57671643 165 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1303 : check excluded 17 10 481036337147 165 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t384 : check excluded 18 9 1094049 1105 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t889 : check excluded 18 9 257 3145725 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1847 : check excluded 19 8 6579 19305 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t565 : check excluded 18 9 33153 524287 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1361 : check excluded 18 9 10741701 33 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t245 : check excluded 18 9 9371505 129 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1145 : check excluded 19 8 387 1105 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t162 : check excluded 16 11 2251799813685247 33 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1834 : check excluded 18 9 54525939 325 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t987 : check excluded 18 9 25165821 195 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t290 : check excluded 17 10 8721 8589934591 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t654 : check excluded 18 9 9813417 65 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t778 : check excluded 18 9 9813417 975 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1188 : check excluded 18 9 96468973 99 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t629 : check excluded 17 10 274877906943 297 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t501 : check excluded 18 9 71104993 153 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t934 : check excluded 18 9 257 6291453 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t856 : check excluded 17 10 103079215101 257 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t852 : check excluded 17 10 103079215101 771 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t275 : check excluded 18 9 18594737 65 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1891 : check excluded 18 9 109051891 165 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t123 : check excluded 17 10 8589934591 129 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1702 : check excluded 18 9 3273699 325 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t140 : check excluded 17 10 34359738367 2145 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1871 : check excluded 18 9 9813417 325 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1009 : check excluded 18 9 27262963 129 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1310 : check excluded 18 9 7340027 21157 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t469 : check excluded 18 9 8126447 19609 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t417 : check excluded 18 9 257 41943033 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1420 : check excluded 17 10 962072674299 85 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1774 : check excluded 18 9 9813417 195 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1725 : check excluded 18 9 46137333 387 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t639 : check excluded 18 9 4194303 38313 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1822 : check excluded 19 8 75465 1651 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1867 : check excluded 18 9 10741701 297 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t445 : check excluded 18 9 165674937 65 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1698 : check excluded 18 9 10741701 99 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1069 : check excluded 18 9 47710125 3315 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1431 : check excluded 18 9 14680059 129 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t256 : check excluded 18 9 144177 1048575 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1101 : check excluded 18 9 96468973 561 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t211 : check excluded 18 9 524287 8385 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1750 : check excluded 18 9 637534185 85 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t200 : check excluded 17 10 17179869183 129 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1112 : check excluded 18 9 18594737 195 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t803 : check excluded 18 9 8126447 1161 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1278 : check excluded 18 9 1285 1835003 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t664 : check excluded 18 9 71104993 255 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t42 : check excluded 17 10 17007489 4194303 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t18 : check excluded 16 11 525825 137438953471 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t894 : check excluded 18 9 6291453 8385 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1521 : check excluded 18 9 18594737 325 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1097 : check excluded 18 9 9371505 387 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1395 : check excluded 18 9 57671643 2805 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1241 : check excluded 17 10 120259084283 129 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t297 : check excluded 17 10 17179869183 4369 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1226 : check excluded 18 9 165765 917499 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1267 : check excluded 18 9 3670011 8385 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t758 : check excluded 18 9 36634065 297 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t317 : check excluded 18 9 33153 262143 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1391 : check excluded 18 9 46137333 129 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t861 : check excluded 17 10 206158430205 387 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1794 : check excluded 18 9 180355029 99 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t923 : check excluded 18 9 25165821 6371 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1075 : check excluded 18 9 2154945 1453 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t978 : check excluded 18 9 12582909 387 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t319 : check excluded 17 10 34359738367 129 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1479 : check excluded 18 9 57671643 33 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1784 : check excluded 18 9 209583075 85 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t198 : check excluded 18 9 33153 131071 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1778 : check excluded 18 9 2818005 195 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t367 : check excluded 18 9 71104993 17 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t287 : check excluded 16 11 4503599627370495 17 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t807 : check excluded 18 9 36634065 495 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1669 : check excluded 19 8 21157 9945 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t567 : check excluded 17 10 68719476735 129 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1306 : check excluded 18 9 42405 3670011 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t614 : check excluded 18 9 257 2490345 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1091 : check excluded 18 9 1207959537 45 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1353 : check excluded 18 9 7340027 4257 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1680 : check excluded 18 9 1285 817635 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1209 : check excluded 17 10 2565 30064771067 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1435 : check excluded 18 9 180355029 891 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1094 : check excluded 19 8 5805 36465 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1453 : check excluded 18 9 71104993 85 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1044 : check excluded 17 10 1580547964909 51 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t581 : check excluded 18 9 150345 1048575 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1787 : check excluded 19 8 10965 6371 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1797 : check excluded 19 8 12771 5461 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t643 : check excluded 18 9 4194303 129 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1439 : check excluded 18 9 29360123 5461 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1685 : check excluded 18 9 327155673 99 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1587 : check excluded 18 9 36634065 165 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1743 : check excluded 18 9 92274677 195 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t380 : check excluded 18 9 36634065 33 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t820 : check excluded 18 9 19394505 495 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t937 : check excluded 18 9 12582909 12771 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t693 : check excluded 18 9 19394505 33 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t941 : check excluded 18 9 12582909 129 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t793 : check excluded 18 9 2313 4063215 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1569 : check excluded 18 9 83269 2193 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t228 : check excluded 18 9 8481 262143 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t874 : check excluded 18 9 771 129 1572861 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1104 : check excluded 19 8 72369 2925 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t312 : check excluded 17 10 34359738367 2193 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1625 : check excluded 18 9 83886073 387 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1901 : check excluded 18 9 19394505 165 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t811 : check excluded 18 9 16252911 1105 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t418 : check excluded 19 8 1935 327673 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1162 : check excluded 18 9 209583075 17 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1033 : check excluded 18 9 54525939 65 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1083 : check excluded 18 9 1686451 65 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1175 : check excluded 18 9 36634065 99 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1500 : check excluded 19 8 3483 36465 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1148 : check excluded 18 9 6415299 1453 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1466 : check excluded 18 9 180355029 33 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t871 : check excluded 17 10 206158430205 129 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t401 : check excluded 18 9 2097151 4257 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t421 : check excluded 18 9 83886073 129 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1878 : check excluded 18 9 352321509 51 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t484 : check excluded 18 9 16252911 9945 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t600 : check excluded 18 9 16705 1048575 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t544 : check excluded 17 10 4617 17179869183 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1266 : check excluded 18 9 2154945 14331 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t682 : check excluded 18 9 2313 2097151 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1337 : check excluded 18 9 165765 2145 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1357 : check excluded 18 9 7340027 645 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t885 : check excluded 17 10 412316860413 195 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1507 : check excluded 18 9 57671643 561 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t468 : check excluded 18 9 5037465 31727 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t970 : check excluded 18 9 8481 6291453 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t620 : check excluded 18 9 33153 19305 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1409 : check excluded 18 9 92274677 65 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1551 : check excluded 18 9 29360123 1105 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t574 : check excluded 18 9 2097151 75465 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t514 : check excluded 18 9 327155673 33 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t330 : check excluded 17 10 68719476735 1105 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t658 : check excluded 18 9 8388607 65 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1349 : check excluded 18 9 8481 3670011 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1244 : check excluded 18 9 1285 129 917499 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t398 : check excluded 18 9 4369 1048575 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1815 : check excluded 18 9 27262963 1161 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1216 : check excluded 17 10 60129542139 1285 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1574 : check excluded 18 9 352321509 17 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1728 : check excluded 19 8 75465 2805 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1380 : check excluded 17 10 3023656976373 27 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1126 : check excluded 18 9 4369 12058605 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1179 : check excluded 18 9 3273699 1105 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t359 : check excluded 18 9 4369 524287 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t322 : check excluded 18 9 4369 129 262143 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1629 : check excluded 18 9 10741701 5049 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t888 : check excluded 18 9 50115 3145725 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t893 : check excluded 18 9 2154945 24573 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1790 : check excluded 18 9 1637347 1161 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1401 : check excluded 18 9 257 359157 1755 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t103 : check excluded 17 10 8569665 8388607 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t551 : check excluded 17 10 34359738367 2313 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t432 : check excluded 18 9 165674937 975 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1206 : check excluded 16 11 15762598695796731 5 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t668 : check excluded 18 9 8388607 2145 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t930 : check excluded 17 10 824633720829 99 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1766 : check excluded 19 8 38313 5461 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t355 : check excluded 17 10 68719476735 65 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t224 : check excluded 17 10 34359738367 65 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1844 : check excluded 18 9 637534185 51 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t315 : check excluded 18 9 257 2193 262143 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1366 : check excluded 18 9 83269 4257 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t34 : check excluded 16 11 263425 274877906943 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1838 : check excluded 18 9 298377 325 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t593 : check excluded 18 9 2097151 8385 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t147 : check excluded 18 9 257 262143 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1271 : check excluded 17 10 240518168571 65 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1440 : check excluded 18 9 1398101 114683 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1297 : check excluded 18 9 2747877 56763 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t541 : check excluded 16 11 9007199254740991 9 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t375 : check excluded 18 9 4194303 2145 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t358 : check excluded 18 9 16705 524287 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t221 : check excluded 18 9 524287 4257 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1333 : check excluded 18 9 14548923 2145 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t616 : check excluded 18 9 8388607 19305 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1840 : check excluded 18 9 423795 1161 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t681 : check excluded 18 9 8481 2097151 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t503 : check excluded 18 9 3855 276705 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1423 : check excluded 18 9 21845 7340027 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1017 : check excluded 18 9 54525939 2925 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t734 : check excluded 18 9 31977423 561 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1753 : check excluded 19 8 10965 19305 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t601 : check excluded 18 9 2313 1048575 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t400 : check excluded 18 9 1094049 8191 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1234 : check excluded 18 9 257 645 917499 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t898 : check excluded 17 10 412316860413 65 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t570 : check excluded 18 9 2313 129 524287 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1427 : check excluded 18 9 14680059 10965 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t340 : check excluded 18 9 283985 129 4095 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1127 : check excluded 18 9 771 12058605 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1497 : check excluded 18 9 1207959537 27 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1812 : check excluded 18 9 1285 13631475 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1350 : check excluded 18 9 1285 3670011 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1668 : check excluded 18 9 771 1273561 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t260 : check excluded 18 9 2097151 72369 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t748 : check excluded 18 9 637534185 17 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1142 : check excluded 18 9 47710125 1105 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t560 : check excluded 17 10 68719476735 1161 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t82 : check excluded 17 10 4301505 16777215 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1105 : check excluded 19 8 387 2925 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t766 : check excluded 18 9 495503 1105 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t337 : check excluded 18 9 257 524287 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t506 : check excluded 18 9 495503 2145 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1013 : check excluded 18 9 96468973 1651 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t701 : check excluded 18 9 150345 4257 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t822 : check excluded 18 9 4369 75465 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t363 : check excluded 18 9 1048575 2193 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t845 : check excluded 17 10 1539 51539607549 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t783 : check excluded 18 9 249807 2193 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1730 : check excluded 18 9 92274677 585 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t824 : check excluded 18 9 16252911 585 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t954 : check excluded 18 9 25165821 2145 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t157 : check excluded 18 9 524287 129 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t210 : check excluded 18 9 8481 8385 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t405 : check excluded 18 9 2097151 2193 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t361 : check excluded 18 9 563601 65 4095 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t240 : check excluded 18 9 4194303 36465 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1595 : check excluded 18 9 892827 1105 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t413 : check excluded 17 10 5497558138873 15 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1525 : check excluded 18 9 892827 325 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t406 : check excluded 18 9 8481 2193 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t974 : check excluded 18 9 12582909 4257 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1536 : check excluded 18 9 1285 7340027 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t348 : check excluded 18 9 1048575 8385 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t711 : check excluded 18 9 1207959537 9 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t534 : check excluded 18 9 8481 19609 975 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1658 : check excluded 18 9 771 1375205 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1526 : check excluded 18 9 83269 3483 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1850 : check excluded 18 9 4942697 645 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1862 : check excluded 18 9 165765 3315 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1123 : check excluded 17 10 1580547964909 17 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t451 : check excluded 18 9 1293241 1935 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1116 : check excluded 18 9 1490861 195 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t227 : check excluded 18 9 16705 262143 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t563 : check excluded 18 9 257 1161 524287 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1387 : check excluded 18 9 46137333 3483 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t914 : check excluded 17 10 107374182371 765 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t174 : check excluded 17 10 4350753 16777215 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t27 : check excluded 16 11 549755813887 131841 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1819 : check excluded 18 9 27262963 645 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t792 : check excluded 18 9 4369 4063215 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1549 : check excluded 18 9 1285 142545 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1071 : check excluded 18 9 257 186285 3315 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1093 : check excluded 18 9 771 4701937 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t605 : check excluded 18 9 2097151 1161 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1108 : check excluded 18 9 6415299 561 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1282 : check excluded 18 9 3670011 645 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1909 : check excluded 18 9 1686451 585 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t341 : check excluded 18 9 1048575 129 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1346 : check excluded 17 10 481036337147 33 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1130 : check excluded 18 9 24113133 2193 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t257 : check excluded 18 9 257 1048575 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1718 : check excluded 18 9 771 23068661 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1824 : check excluded 18 9 54525939 585 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t597 : check excluded 17 10 137438953471 65 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t429 : check excluded 18 9 1293241 124879 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t362 : check excluded 18 9 16705 2193 4095 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t998 : check excluded 18 9 11565 13631475 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1543 : check excluded 18 9 14680059 645 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t754 : check excluded 18 9 4942697 1935 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t276 : check excluded 18 9 16705 72369 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t967 : check excluded 17 10 824633720829 33 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t933 : check excluded 18 9 25443 6291453 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t982 : check excluded 18 9 6415299 33 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1596 : check excluded 18 9 283985 3483 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t582 : check excluded 18 9 257 1048575 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t877 : check excluded 18 9 6415299 24573 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1535 : check excluded 18 9 4369 7340027 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1066 : check excluded 18 9 372141 425459 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1448 : check excluded 18 9 228219 129 5461 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1517 : check excluded 18 9 10741701 561 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t902 : check excluded 18 9 771 3145725 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t655 : check excluded 18 9 16705 38313 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t728 : check excluded 18 9 18594737 585 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1905 : check excluded 18 9 5437349 585 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t397 : check excluded 18 9 8481 1048575 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t470 : check excluded 18 9 257 19609 31727 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1511 : check excluded 18 9 18594737 1755 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t816 : check excluded 18 9 283985 1161 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t855 : check excluded 17 10 131841 201326589 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t815 : check excluded 18 9 298377 1105 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t989 : check excluded 18 9 8481 98045 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t586 : check excluded 18 9 2097151 129 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t789 : check excluded 17 10 532575944687 17 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1475 : check excluded 18 9 1398101 3483 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1023 : check excluded 18 9 423795 129 2925 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1911 : check excluded 18 9 42405 6579 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t264 : check excluded 18 9 2097151 129 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1503 : check excluded 18 9 9371505 645 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1539 : check excluded 18 9 14680059 2193 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t971 : check excluded 18 9 771 6291453 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t54 : check excluded 16 11 132225 549755813887 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t388 : check excluded 18 9 4194303 1105 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1863 : check excluded 18 9 851955 645 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1864 : check excluded 18 9 76073 645 3315 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1208 : check excluded 16 11 1025 15393162788859 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t263 : check excluded 18 9 33153 8191 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1745 : check excluded 18 9 2313 359157 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1602 : check excluded 18 9 4369 225243 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1414 : check excluded 18 9 16705 3483 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t689 : check excluded 18 9 4194303 1161 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t194 : check excluded 17 10 2183841 33554431 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1717 : check excluded 18 9 2313 23068661 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1047 : check excluded 18 9 13107 12058605 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1618 : check excluded 18 9 771 41943033 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1694 : check excluded 18 9 2555865 645 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1219 : check excluded 17 10 131841 117440507 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t325 : check excluded 18 9 36634065 4095 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t744 : check excluded 18 9 144177 1161 975 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t738 : check excluded 18 9 18594737 975 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1560 : check excluded 18 9 10741701 891 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1140 : check excluded 18 9 771 142545 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1895 : check excluded 18 9 5437349 3315 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1557 : check excluded 18 9 228219 645 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1736 : check excluded 18 9 720885 387 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t760 : check excluded 18 9 3855 142545 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t279 : check excluded 18 9 4194303 65 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1367 : check excluded 18 9 113595 4257 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t75 : check excluded 17 10 33554431 2154945 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t685 : check excluded 18 9 4194303 4257 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t339 : check excluded 18 9 33153 1105 4095 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t809 : check excluded 18 9 2313 142545 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t93 : check excluded 16 11 1025 1099511627775 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1247 : check excluded 18 9 10741701 14331 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t784 : check excluded 18 9 76073 2193 975 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1570 : check excluded 18 9 228219 2193 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t842 : check excluded 16 11 27021597764222973 3 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t617 : check excluded 18 9 4942697 32767 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1642 : check excluded 18 9 6415299 5049 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t511 : check excluded 18 9 39321 1935 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t724 : check excluded 18 9 19394505 561 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t190 : check excluded 17 10 67108863 1094049 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1287 : check excluded 17 10 180388626405 443 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t55 : check excluded 16 11 1025 549755813887 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t925 : check excluded 18 9 257 98045 6371 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t917 : check excluded 18 9 196605 817635 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1621 : check excluded 18 9 83886073 645 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1657 : check excluded 18 9 39321 1375205 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t426 : check excluded 17 10 16374562767 5049 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t164 : check excluded 16 11 1025 2199023255551 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1085 : check excluded 18 9 372141 6579 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t594 : check excluded 18 9 2313 8385 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t35 : check excluded 16 11 1025 274877906943 257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1739 : check excluded 18 9 6415299 2805 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t296 : check excluded 17 10 2241297 33554431 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t289 : check excluded 16 11 1025 4398046511103 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1811 : check excluded 18 9 2313 13631475 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1157 : check excluded 18 9 4369 186285 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1532 : check excluded 17 10 962072674299 17 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1883 : check excluded 18 9 2747877 6579 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t58 : check excluded 16 11 1099511627775 66177 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1752 : check excluded 18 9 771 2490345 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1317 : check excluded 18 9 16705 21157 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1579 : check excluded 18 9 2747877 2193 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t604 : check excluded 18 9 16705 1161 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t394 : check excluded 17 10 137438953471 33 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1232 : check excluded 17 10 330373 234881019 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1400 : check excluded 18 9 450523 359157 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t832 : check excluded 18 9 150345 2193 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1170 : check excluded 18 9 1490861 6371 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t678 : check excluded 17 10 274877906943 33 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t259 : check excluded 18 9 18594737 8191 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1197 : check excluded 18 9 749421 2193 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1714 : check excluded 17 10 3023656976373 9 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1281 : check excluded 18 9 16705 645 14331 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1487 : check excluded 18 9 450523 4257 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1687 : check excluded 18 9 1285 1273561 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1800 : check excluded 18 9 1398101 1161 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t254 : check excluded 17 10 287281 268435455 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t141 : check excluded 17 10 1100385 67108863 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1290 : check excluded 18 9 113595 1375205 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t666 : check excluded 18 9 2313 276705 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1008 : check excluded 18 9 33153 106227 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1030 : check excluded 18 9 423795 8385 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1324 : check excluded 18 9 16705 56763 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t372 : check excluded 18 9 551265 2193 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1589 : check excluded 18 9 6939 142545 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t130 : check excluded 17 10 36473666529 2047 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1893 : check excluded 18 9 2313 425459 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1242 : check excluded 17 10 66177 234881019 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1462 : check excluded 18 9 551265 3483 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t496 : check excluded 18 9 16705 19609 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t543 : check excluded 16 11 1025 8796093022207 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1410 : check excluded 18 9 16705 359157 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t23 : check excluded 16 11 1025 513 137438953471 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t672 : check excluded 18 9 298377 2145 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1399 : check excluded 18 9 92274677 1755 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t983 : check excluded 18 9 8481 25027 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t11 : check excluded 15 12 147573952589676412927 1 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t377 : check excluded 18 9 4369 16383 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1192 : check excluded 18 9 3273699 2925 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1461 : check excluded 18 9 892827 2145 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1196 : check excluded 18 9 563601 2925 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1648 : check excluded 18 9 1285 647097 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t475 : check excluded 17 10 167503724505 495 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t952 : check excluded 18 9 771 276705 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1708 : check excluded 18 9 25443 19609 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1474 : check excluded 18 9 892827 5461 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t704 : check excluded 18 9 8388607 585 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1212 : check excluded 16 11 30786325577723 513 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1262 : check excluded 18 9 83269 129 14331 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t461 : check excluded 17 10 513 1040187375 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t768 : check excluded 18 9 76073 1935 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t371 : check excluded 18 9 563601 2145 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t44 : check excluded 16 11 2199023255551 33153 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1880 : check excluded 18 9 2313 1375205 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1779 : check excluded 18 9 50115 10965 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t313 : check excluded 17 10 1125009 67108863 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t386 : check excluded 18 9 32639 4257 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1786 : check excluded 18 9 2313 817635 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t92 : check excluded 16 11 66625 1099511627775 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t515 : check excluded 18 9 8481 1273561 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1808 : check excluded 17 10 1786706395123 9 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t802 : check excluded 18 9 298377 31727 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t694 : check excluded 18 9 8481 75465 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t651 : check excluded 18 9 76073 8385 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t808 : check excluded 18 9 126959 142545 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1887 : check excluded 18 9 2747877 1161 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1796 : check excluded 18 9 2313 704469 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t579 : check excluded 17 10 299593 268435455 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1556 : check excluded 18 9 283985 645 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t327 : check excluded 18 9 257 142545 4095 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1397 : check excluded 18 9 257 225243 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1022 : check excluded 18 9 749421 129 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t62 : check excluded 16 11 1099511627775 513 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t851 : check excluded 17 10 395011 201326589 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1548 : check excluded 18 9 228219 142545 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1552 : check excluded 18 9 283985 114683 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t449 : check excluded 18 9 495503 65 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t381 : check excluded 18 9 8481 142545 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t39 : check excluded 16 11 549755813887 513 257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1183 : check excluded 18 9 1490861 1105 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t385 : check excluded 18 9 283985 4257 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1703 : check excluded 18 9 83269 12771 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t244 : check excluded 18 9 33153 36465 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1190 : check excluded 18 9 4369 376813 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1005 : check excluded 18 9 27262963 5805 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t100 : check excluded 16 11 2199023255551 513 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t404 : check excluded 18 9 563601 8191 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1582 : check excluded 18 9 892827 10725 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1076 : check excluded 18 9 372141 8385 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1010 : check excluded 18 9 11565 129 106227 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1021 : check excluded 18 9 33153 2925 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t492 : check excluded 18 9 16705 63471 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t736 : check excluded 18 9 2313 124879 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1721 : check excluded 18 9 46137333 1161 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t272 : check excluded 18 9 144177 8385 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t457 : check excluded 16 11 545357767376879 153 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t742 : check excluded 18 9 298377 975 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t171 : check excluded 16 11 4398046511103 513 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t446 : check excluded 18 9 16705 647097 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1334 : check excluded 18 9 551265 56763 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t973 : check excluded 18 9 1094049 49149 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t368 : check excluded 18 9 4369 276705 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1457 : check excluded 18 9 2818005 2145 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t442 : check excluded 18 9 1293241 8385 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1499 : check excluded 18 9 1285 4701937 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t610 : check excluded 17 10 326417514473 255 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1755 : check excluded 18 9 99203 19305 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t443 : check excluded 18 9 3855 8385 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1735 : check excluded 18 9 150345 387 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1057 : check excluded 18 9 33153 94189 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t638 : check excluded 18 9 9813417 16383 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1583 : check excluded 18 9 2747877 3483 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1046 : check excluded 17 10 513 3087007725 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1352 : check excluded 18 9 1094049 28667 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1077 : check excluded 18 9 13107 8385 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1413 : check excluded 18 9 892827 65 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1167 : check excluded 18 9 1637347 2193 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t958 : check excluded 18 9 99203 2145 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1591 : check excluded 18 9 5437349 1105 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t518 : check excluded 18 9 1094049 9945 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t997 : check excluded 17 10 513 3489660915 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t762 : check excluded 18 9 9813417 1105 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t554 : check excluded 17 10 131841 67108863 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1037 : check excluded 18 9 1490861 65 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t844 : check excluded 16 11 1025 26388279066621 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t550 : check excluded 17 10 1186569 67108863 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1832 : check excluded 18 9 2313 41925 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t234 : check excluded 17 10 618475290609 127 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t872 : check excluded 17 10 66177 402653181 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t813 : check excluded 18 9 2313 63471 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1118 : check excluded 18 9 144177 5805 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t528 : check excluded 18 9 8481 124879 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t955 : check excluded 18 9 551265 98045 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1471 : check excluded 18 9 1398101 4257 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t309 : check excluded 17 10 134217727 563601 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1693 : check excluded 18 9 165765 9945 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t265 : check excluded 18 9 144177 129 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t132 : check excluded 17 10 513 71104993 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1015 : check excluded 18 9 257 376813 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t652 : check excluded 18 9 65535 8385 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1006 : check excluded 18 9 257 5805 106227 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1578 : check excluded 18 9 563601 10725 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t963 : check excluded 18 9 196605 387 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1662 : check excluded 18 9 771 19609 10725 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1110 : check excluded 18 9 11565 25027 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t293 : check excluded 16 11 8796093022207 513 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t150 : check excluded 17 10 17007489 2145 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t96 : check excluded 16 11 2199023255551 33345 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t300 : check excluded 17 10 131841 33554431 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t644 : check excluded 18 9 76073 129 16383 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t716 : check excluded 18 9 9371505 1161 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1254 : check excluded 17 10 513 469762043 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1422 : check excluded 17 10 513 1879048187 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1436 : check excluded 18 9 228219 704469 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1053 : check excluded 18 9 1686451 94189 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1383 : check excluded 18 9 6939 23068661 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1305 : check excluded 17 10 513 939524091 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t74 : check excluded 17 10 1105454017 65535 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1034 : check excluded 18 9 16705 212979 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1382 : check excluded 17 10 513 5905580021 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t950 : check excluded 17 10 1539 71104993 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t907 : check excluded 17 10 3221225469 387 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1480 : check excluded 18 9 8481 225243 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t465 : check excluded 17 10 2080374767 257 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1098 : check excluded 18 9 11565 387 36465 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1660 : check excluded 18 9 5037465 10725 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1617 : check excluded 18 9 1285 41943033 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1643 : check excluded 18 9 1293241 25027 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1523 : check excluded 18 9 6939 72369 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1215 : check excluded 17 10 659205 117440507 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1318 : check excluded 18 9 113595 21157 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t331 : check excluded 17 10 566865 134217727 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t154 : check excluded 17 10 282782561 129 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1243 : check excluded 17 10 2565 234881019 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1761 : check excluded 17 10 92341796821 297 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t382 : check excluded 18 9 32639 142545 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1390 : check excluded 18 9 33153 180213 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1080 : check excluded 18 9 16705 186285 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t66 : check excluded 17 10 66177 257 4194303 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1411 : check excluded 18 9 6939 359157 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t547 : check excluded 16 11 17592186044415 513 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t218 : check excluded 17 10 8569665 4257 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1561 : check excluded 18 9 228219 41925 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t136 : check excluded 17 10 141949665 257 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1830 : check excluded 18 9 10741701 1651 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1614 : check excluded 17 10 5497558138873 5 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1081 : check excluded 18 9 13107 186285 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1311 : check excluded 18 9 257 21157 28667 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t804 : check excluded 18 9 4369 1161 31727 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1238 : check excluded 17 10 469762043 33153 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1780 : check excluded 18 9 76073 10965 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t105 : check excluded 16 11 4398046511103 16705 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t26 : check excluded 16 11 135137025 536870911 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1129 : check excluded 18 9 563601 94189 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t145 : check excluded 17 10 134217727 551265 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1339 : check excluded 17 10 282782561 645 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1575 : check excluded 18 9 4369 1375205 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1370 : check excluded 17 10 7449083835 325 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1163 : check excluded 18 9 4369 817635 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1593 : check excluded 18 9 6939 21157 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1846 : check excluded 18 9 1285 2490345 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1257 : check excluded 17 10 939524091 83269 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t68 : check excluded 16 11 2199023255551 257 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t181 : check excluded 17 10 131841 16777215 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t481 : check excluded 17 10 652213977 257 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t960 : check excluded 17 10 282782561 387 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1470 : check excluded 18 9 1094049 5461 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t863 : check excluded 17 10 513 402653181 387 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1294 : check excluded 17 10 7449083835 10725 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1309 : check excluded 18 9 5437349 28667 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t112 : check excluded 16 11 4398046511103 257 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1699 : check excluded 18 9 25443 41925 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t795 : check excluded 18 9 563601 31727 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1789 : check excluded 18 9 298377 6371 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1604 : check excluded 18 9 5437349 1755 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t590 : check excluded 17 10 1105454017 8191 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1882 : check excluded 18 9 1686451 10725 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1253 : check excluded 17 10 166725 469762043 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t478 : check excluded 18 9 126959 1273561 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t936 : check excluded 18 9 3273699 49149 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1903 : check excluded 18 9 13107 75465 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t669 : check excluded 18 9 551265 32767 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t420 : check excluded 18 9 33153 327673 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t460 : check excluded 17 10 78489 1040187375 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t351 : check excluded 17 10 4301505 4369 4095 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1634 : check excluded 17 10 84825604025 325 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t508 : check excluded 17 10 282782561 1935 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t868 : check excluded 17 10 805306365 33153 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t739 : check excluded 18 9 249807 72369 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t712 : check excluded 18 9 2313 4701937 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t887 : check excluded 17 10 513 805306365 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t335 : check excluded 17 10 268435455 283985 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t47 : check excluded 17 10 513 33153 4194303 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t932 : check excluded 17 10 513 1610612733 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t779 : check excluded 18 9 249807 38313 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1654 : check excluded 17 10 180388626405 153 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1114 : check excluded 18 9 11565 72369 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t948 : check excluded 17 10 36473666529 765 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1184 : check excluded 18 9 283985 5805 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t415 : check excluded 17 10 513 10737418233 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1490 : check excluded 18 9 2818005 1755 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1039 : check excluded 18 9 423795 5805 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t561 : check excluded 17 10 595593 134217727 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1910 : check excluded 18 9 150345 6579 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1707 : check excluded 18 9 83269 19609 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1027 : check excluded 17 10 1105454017 1651 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1455 : check excluded 18 9 6939 276705 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t269 : check excluded 17 10 1105454017 561 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t389 : check excluded 18 9 283985 16383 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1430 : check excluded 18 9 33153 57339 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t497 : check excluded 18 9 126959 19609 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t797 : check excluded 17 10 4160749551 2193 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1764 : check excluded 18 9 76073 704469 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1050 : check excluded 17 10 6174015469 257 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1799 : check excluded 18 9 298377 5461 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t163 : check excluded 16 11 33825 2199023255551 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t207 : check excluded 17 10 1105454017 33 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t115 : check excluded 17 10 33345 257 8388607 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1892 : check excluded 18 9 42405 425459 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t79 : check excluded 16 11 8796093022207 8385 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1354 : check excluded 18 9 1285 4257 28667 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t879 : check excluded 17 10 3221225469 25027 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t214 : check excluded 17 10 561247137 65 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1565 : check excluded 18 9 83269 114683 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1849 : check excluded 18 9 165765 19305 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1166 : check excluded 18 9 563601 6371 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t568 : check excluded 17 10 66177 134217727 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t522 : check excluded 18 9 495503 9945 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1102 : check excluded 18 9 144177 376813 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t345 : check excluded 17 10 1105454017 4095 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t486 : check excluded 18 9 257 63471 9945 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1177 : check excluded 18 9 11565 142545 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t833 : check excluded 18 9 126959 2193 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1001 : check excluded 17 10 6979321843 257 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t125 : check excluded 17 10 33345 16777215 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t183 : check excluded 16 11 8796093022207 257 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1276 : check excluded 17 10 939524091 16705 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1432 : check excluded 18 9 21845 129 57339 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1744 : check excluded 18 9 50115 359157 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1776 : check excluded 18 9 21845 38313 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1445 : check excluded 17 10 717225813 129 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t246 : check excluded 18 9 32639 129 36465 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1070 : check excluded 18 9 851955 186285 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1138 : check excluded 18 9 36634065 1453 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1428 : check excluded 18 9 257 10965 57339 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t634 : check excluded 17 10 1073741823 76073 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t622 : check excluded 17 10 2531261289 129 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t516 : check excluded 18 9 3855 1273561 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t369 : check excluded 18 9 32639 276705 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1193 : check excluded 18 9 749421 12771 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t829 : check excluded 17 10 289127313 585 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t110 : check excluded 17 10 131841 8388607 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1063 : check excluded 17 10 55834574835 1453 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t575 : check excluded 18 9 257 75465 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t648 : check excluded 17 10 1105454017 297 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1321 : check excluded 17 10 7449083835 65 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1096 : check excluded 18 9 99203 36465 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t698 : check excluded 17 10 561247137 585 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1855 : check excluded 17 10 55834574835 297 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t857 : check excluded 17 10 1539 257 201326589 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t631 : check excluded 17 10 513 536870911 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1153 : check excluded 17 10 24427626413 195 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1509 : check excluded 18 9 1285 225243 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1484 : check excluded 17 10 561247137 1755 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1014 : check excluded 18 9 423795 376813 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t772 : check excluded 17 10 16374562767 297 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t630 : check excluded 17 10 152361 536870911 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t743 : check excluded 18 9 249807 1161 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1415 : check excluded 18 9 720885 3483 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1059 : check excluded 18 9 13107 129 94189 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t720 : check excluded 18 9 9371505 1935 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t951 : check excluded 18 9 196605 276705 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1630 : check excluded 18 9 1293241 41925 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t261 : check excluded 18 9 257 72369 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t899 : check excluded 17 10 33345 805306365 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t940 : check excluded 18 9 33153 49149 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t523 : check excluded 18 9 2555865 1935 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t603 : check excluded 18 9 298377 65 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1592 : check excluded 18 9 283985 21157 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1280 : check excluded 18 9 165765 65 14331 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1458 : check excluded 18 9 551265 10965 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1004 : check excluded 18 9 1490861 106227 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t688 : check excluded 18 9 298377 16383 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1176 : check excluded 18 9 25443 142545 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t904 : check excluded 18 9 99203 65 24573 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1906 : check excluded 18 9 150345 21157 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t477 : check excluded 17 10 513 327155673 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1576 : check excluded 18 9 6939 1375205 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1325 : check excluded 18 9 42405 56763 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1467 : check excluded 18 9 8481 704469 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t14 : check excluded 15 12 2100225 70368744177663 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t427 : check excluded 17 10 2585529 31977423 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t251 : check excluded 16 11 140737488355327 561 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1700 : check excluded 18 9 39321 41925 99 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t396 : check excluded 17 10 8721 268435455 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t302 : check excluded 16 11 17592186044415 257 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1373 : check excluded 18 9 83269 56763 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1771 : check excluded 18 9 76073 25027 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t108 : check excluded 17 10 513 16705 8388607 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1872 : check excluded 18 9 83269 38313 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t924 : check excluded 18 9 1637347 98045 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t862 : check excluded 17 10 198531 402653181 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t599 : check excluded 17 10 4617 268435455 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1272 : check excluded 17 10 33345 469762043 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1886 : check excluded 18 9 298377 10725 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1289 : check excluded 17 10 513 352321509 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1522 : check excluded 18 9 83269 72369 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1818 : check excluded 18 9 165765 106227 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1902 : check excluded 18 9 42405 75465 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1775 : check excluded 18 9 50115 38313 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t320 : check excluded 17 10 66177 67108863 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1221 : check excluded 16 11 61572651155451 257 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1229 : check excluded 16 11 123145302310907 645 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1858 : check excluded 18 9 76073 425459 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t167 : check excluded 16 11 4398046511103 16929 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1363 : check excluded 18 9 113595 41925 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t584 : check excluded 18 9 33153 585 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t447 : check excluded 18 9 3855 647097 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1502 : check excluded 18 9 165765 36465 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t12 : check excluded 15 12 2049 72057594037927935 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1035 : check excluded 18 9 11565 212979 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t660 : check excluded 18 9 76073 32767 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t848 : check excluded 16 11 52776558133245 513 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t759 : check excluded 18 9 76073 142545 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t186 : check excluded 17 10 16929 257 16777215 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t202 : check excluded 17 10 16929 33554431 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1868 : check excluded 18 9 76073 41925 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t281 : check excluded 18 9 144177 16383 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t439 : check excluded 17 10 1105454017 5049 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1109 : check excluded 18 9 144177 25027 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t867 : check excluded 17 10 17007489 1572861 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t715 : check excluded 18 9 298377 36465 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t920 : check excluded 17 10 419430371 257 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1826 : check excluded 18 9 1285 212979 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1814 : check excluded 18 9 298377 106227 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t725 : check excluded 18 9 144177 75465 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1888 : check excluded 18 9 13107 1161 10725 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1491 : check excluded 18 9 450523 10965 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t57 : check excluded 16 11 67831425 1073741823 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t988 : check excluded 18 9 50115 98045 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1676 : check excluded 17 10 107374182371 153 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t280 : check excluded 18 9 16705 16383 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t277 : check excluded 18 9 32639 72369 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1113 : check excluded 18 9 50115 72369 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1518 : check excluded 18 9 144177 41925 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t226 : check excluded 17 10 16929 67108863 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1180 : check excluded 18 9 283985 12771 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1588 : check excluded 18 9 42405 142545 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1831 : check excluded 18 9 423795 41925 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t598 : check excluded 17 10 33345 268435455 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t585 : check excluded 18 9 150345 129 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t83 : check excluded 17 10 513 16777215 8385 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1468 : check excluded 18 9 6939 704469 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t729 : check excluded 18 9 150345 72369 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1896 : check excluded 18 9 851955 21157 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1356 : check excluded 18 9 165765 28667 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t121 : check excluded 17 10 33554431 16705 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t201 : check excluded 17 10 66177 33554431 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1392 : check excluded 18 9 6939 129 180213 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t763 : check excluded 18 9 283985 38313 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1149 : check excluded 18 9 372141 25027 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1304 : check excluded 17 10 84645 939524091 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t493 : check excluded 18 9 39321 63471 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t612 : check excluded 17 10 513 637534185 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t775 : check excluded 18 9 76073 124879 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t529 : check excluded 18 9 39321 124879 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1454 : check excluded 18 9 21845 276705 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t376 : check excluded 18 9 551265 16383 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t791 : check excluded 17 10 4617 1040187375 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1835 : check excluded 18 9 83269 212979 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t753 : check excluded 18 9 495503 19305 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t120 : check excluded 17 10 66177 16705 65535 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t519 : check excluded 18 9 2555865 4257 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1406 : check excluded 18 9 720885 8385 27 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t65 : check excluded 17 10 131841 129 4194303 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t176 : check excluded 16 11 8796093022207 8481 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1605 : check excluded 18 9 450523 21157 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t502 : check excluded 18 9 39321 276705 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t15 : check excluded 15 12 144115188075855871 1025 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1513 : check excluded 18 9 1285 72369 1755 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t713 : check excluded 18 9 3855 4701937 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1224 : check excluded 17 10 2565 257 117440507 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t942 : check excluded 18 9 25443 129 49149 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t684 : check excluded 18 9 1094049 16383 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t305 : check excluded 17 10 8721 257 33554431 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t242 : check excluded 18 9 257 16383 36465 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t179 : check excluded 17 10 513 8481 16777215 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t357 : check excluded 17 10 8721 134217727 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t433 : check excluded 18 9 249807 647097 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t87 : check excluded 17 10 33554431 257 8385 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1637 : check excluded 18 9 83269 647097 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1171 : check excluded 18 9 1637347 5805 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t321 : check excluded 17 10 8721 67108863 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t288 : check excluded 16 11 17425 4398046511103 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t45 : check excluded 16 11 33981825 2147483647 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1133 : check excluded 18 9 99203 94189 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1731 : check excluded 18 9 150345 359157 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t674 : check excluded 18 9 65535 1161 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1724 : check excluded 18 9 99203 180213 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t533 : check excluded 18 9 249807 19609 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t984 : check excluded 18 9 196605 25027 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t895 : check excluded 18 9 771 8385 24573 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1686 : check excluded 18 9 25443 1273561 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t821 : check excluded 18 9 126959 75465 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t735 : check excluded 18 9 144177 124879 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t390 : check excluded 18 9 8481 16383 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t236 : check excluded 17 10 513 1207959537 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t195 : check excluded 17 10 513 33554431 4257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t422 : check excluded 18 9 3855 129 327673 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t21 : check excluded 15 12 1051137 140737488355327 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t416 : check excluded 18 9 3855 41943033 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1825 : check excluded 18 9 150345 212979 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1139 : check excluded 18 9 372141 142545 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1661 : check excluded 18 9 2747877 19609 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1268 : check excluded 18 9 1285 8385 14331 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1330 : check excluded 18 9 113595 276705 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1647 : check excluded 18 9 50115 647097 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t569 : check excluded 17 10 4617 134217727 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t20 : check excluded 15 12 288230376151711743 513 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t719 : check excluded 18 9 495503 36465 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1018 : check excluded 18 9 749421 212979 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1164 : check excluded 18 9 11565 817635 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t124 : check excluded 17 10 66177 16777215 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1217 : check excluded 17 10 513 1285 117440507 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t298 : check excluded 17 10 513 4369 33554431 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t749 : check excluded 18 9 4369 2490345 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t85 : check excluded 17 10 131841 8385 65535 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1156 : check excluded 18 9 50115 186285 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1347 : check excluded 17 10 16929 939524091 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t625 : check excluded 18 9 65535 129 19305 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t144 : check excluded 17 10 282782561 262143 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1667 : check excluded 18 9 42405 1273561 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t356 : check excluded 17 10 33345 134217727 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1740 : check excluded 18 9 720885 25027 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1508 : check excluded 18 9 144177 225243 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t573 : check excluded 18 9 19394505 8191 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t556 : check excluded 17 10 4617 257 67108863 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1189 : check excluded 18 9 25443 376813 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1481 : check excluded 18 9 21845 225243 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t95 : check excluded 16 11 34178625 2147483647 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1624 : check excluded 18 9 99203 327673 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t686 : check excluded 18 9 2313 4257 16383 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t968 : check excluded 17 10 16929 1610612733 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1879 : check excluded 18 9 13107 1375205 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1125 : check excluded 17 10 1539 3087007725 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t705 : check excluded 18 9 150345 32767 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t142 : check excluded 17 10 513 67108863 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t886 : check excluded 17 10 100035 805306365 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t237 : check excluded 18 9 32639 4701937 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1348 : check excluded 17 10 2565 939524091 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1273 : check excluded 17 10 2565 469762043 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t273 : check excluded 18 9 32639 8385 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1124 : check excluded 17 10 8721 3087007725 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1335 : check excluded 18 9 1285 56763 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1237 : check excluded 17 10 17007489 917499 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1690 : check excluded 18 9 2555865 12771 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1689 : check excluded 18 9 3273699 9945 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t847 : check excluded 16 11 525825 51539607549 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1498 : check excluded 18 9 6939 4701937 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1820 : check excluded 18 9 2313 645 106227 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1207 : check excluded 16 11 5125 15393162788859 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t31 : check excluded 15 12 576460752303423487 257 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t750 : check excluded 18 9 3855 2490345 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1211 : check excluded 16 11 525825 30064771067 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1143 : check excluded 18 9 283985 186285 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t812 : check excluded 18 9 283985 63471 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t956 : check excluded 18 9 771 98045 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t520 : check excluded 18 9 3855 4257 9945 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1810 : check excluded 17 10 2565 3489660915 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t825 : check excluded 18 9 150345 63471 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t314 : check excluded 17 10 513 67108863 2193 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t155 : check excluded 17 10 66177 551265 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t395 : check excluded 17 10 16929 268435455 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1720 : check excluded 18 9 298377 180213 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t332 : check excluded 17 10 513 134217727 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1601 : check excluded 18 9 42405 225243 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1785 : check excluded 18 9 21845 817635 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1620 : check excluded 18 9 165765 327673 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t106 : check excluded 16 11 17122625 4294967295 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1534 : check excluded 17 10 2565 1879048187 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t552 : check excluded 17 10 513 2313 67108863 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t135 : check excluded 17 10 131841 276705 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1555 : check excluded 18 9 165765 1105 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t977 : check excluded 18 9 99203 49149 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1421 : check excluded 17 10 43605 1879048187 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1512 : check excluded 18 9 450523 72369 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t562 : check excluded 17 10 513 134217727 1161 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1386 : check excluded 18 9 892827 180213 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t225 : check excluded 17 10 33345 67108863 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t189 : check excluded 17 10 561247137 131071 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1795 : check excluded 18 9 25443 704469 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t51 : check excluded 15 12 1152921504606846975 129 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t706 : check excluded 18 9 8481 32767 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t32 : check excluded 15 12 526593 281474976710655 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1092 : check excluded 18 9 11565 4701937 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1716 : check excluded 17 10 1539 5905580021 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t873 : check excluded 17 10 1539 402653181 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1031 : check excluded 18 9 11565 8385 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1679 : check excluded 18 9 39321 817635 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1342 : check excluded 18 9 113595 645 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t900 : check excluded 17 10 1539 805306365 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1542 : check excluded 18 9 165765 57339 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t166 : check excluded 16 11 17352225 4294967295 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1606 : check excluded 18 9 4369 21157 1755 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t542 : check excluded 16 11 9225 8796093022207 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t680 : check excluded 17 10 4617 536870911 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t86 : check excluded 17 10 4301505 257 65535 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t350 : check excluded 17 10 2241297 8385 4095 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1144 : check excluded 18 9 771 186285 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t347 : check excluded 17 10 8721 2154945 4095 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t656 : check excluded 18 9 65535 38313 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1678 : check excluded 17 10 2565 209583075 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t151 : check excluded 17 10 1100385 33153 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t215 : check excluded 17 10 33345 1094049 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t80 : check excluded 16 11 8594625 8589934591 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t969 : check excluded 17 10 1539 1610612733 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t219 : check excluded 17 10 2183841 16705 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t695 : check excluded 18 9 65535 75465 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1407 : check excluded 18 9 6939 8385 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t790 : check excluded 17 10 8721 1040187375 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t485 : check excluded 18 9 2555865 63471 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1358 : check excluded 18 9 8481 645 28667 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1544 : check excluded 18 9 4369 645 57339 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1131 : check excluded 18 9 771 2193 94189 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t119 : check excluded 17 10 8569665 129 65535 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t208 : check excluded 17 10 16929 2154945 2047 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1538 : check excluded 18 9 563601 57339 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1396 : check excluded 18 9 720885 225243 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t826 : check excluded 18 9 4369 63471 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t546 : check excluded 16 11 525825 17179869183 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1533 : check excluded 17 10 8721 1879048187 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1295 : check excluded 17 10 5499877 14548923 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1636 : check excluded 17 10 1539 165674937 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1488 : check excluded 18 9 21845 4257 1755 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t177 : check excluded 16 11 8693025 8589934591 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t679 : check excluded 17 10 16929 536870911 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1540 : check excluded 18 9 1285 2193 57339 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1763 : check excluded 17 10 1539 180355029 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t292 : check excluded 16 11 525825 8589934591 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1222 : check excluded 16 11 263425 60129542139 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t996 : check excluded 17 10 23085 3489660915 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t931 : check excluded 17 10 50787 1610612733 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1275 : check excluded 17 10 8569665 1835003 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t740 : check excluded 18 9 2313 72369 975 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1616 : check excluded 17 10 1539 10737418233 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1065 : check excluded 17 10 513 109051891 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t843 : check excluded 16 11 3075 26388279066621 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1845 : check excluded 18 9 13107 2490345 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1038 : check excluded 18 9 16705 5805 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1897 : check excluded 18 9 2313 21157 3315 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t53 : check excluded 15 12 2049 562949953421311 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1857 : check excluded 17 10 2565 109051891 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t975 : check excluded 18 9 771 4257 49149 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1045 : check excluded 17 10 26163 3087007725 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t919 : check excluded 17 10 131841 817635 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1715 : check excluded 17 10 4617 5905580021 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1722 : check excluded 18 9 771 1161 180213 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1492 : check excluded 18 9 8481 10965 1755 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1741 : check excluded 18 9 2313 25027 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1751 : check excluded 18 9 21845 2490345 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t52 : check excluded 15 12 264321 562949953421311 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t690 : check excluded 18 9 8481 1161 16383 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t170 : check excluded 16 11 525825 4294967295 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1029 : check excluded 17 10 23085 2154945 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t459 : check excluded 16 11 1025 532575944687 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t665 : check excluded 18 9 65535 276705 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1446 : check excluded 17 10 66177 1398101 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t308 : check excluded 17 10 289127313 262143 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1656 : check excluded 17 10 1539 352321509 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t441 : check excluded 17 10 7695 2154945 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1809 : check excluded 17 10 4617 3489660915 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t592 : check excluded 17 10 4617 2154945 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1372 : check excluded 17 10 16929 14548923 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t774 : check excluded 17 10 8721 31977423 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1426 : check excluded 18 9 2818005 57339 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t915 : check excluded 17 10 391933 209583075 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1486 : check excluded 17 10 43605 1094049 1755 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t480 : check excluded 17 10 131841 1273561 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t33 : check excluded 15 12 2049 281474976710655 257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t961 : check excluded 17 10 198531 551265 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1296 : check excluded 17 10 513 14548923 10725 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t99 : check excluded 16 11 525825 2147483647 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1155 : check excluded 17 10 8721 47710125 195 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t510 : check excluded 17 10 78489 551265 1935 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1340 : check excluded 17 10 330373 551265 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t702 : check excluded 18 9 65535 4257 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t830 : check excluded 17 10 299593 563601 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t241 : check excluded 18 9 9371505 16383 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t699 : check excluded 17 10 299593 1094049 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t76 : check excluded 17 10 513 2154945 65535 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t303 : check excluded 16 11 263425 17179869183 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t909 : check excluded 17 10 33345 6291453 387 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t38 : check excluded 16 11 263425 513 536870911 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t623 : check excluded 17 10 66177 4942697 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t270 : check excluded 17 10 287281 2154945 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t131 : check excluded 17 10 1048575 71104993 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t649 : check excluded 17 10 152361 2154945 255 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t252 : check excluded 16 11 575025 137438953471 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t700 : check excluded 17 10 130815 1094049 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t61 : check excluded 16 11 525825 1073741823 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t184 : check excluded 16 11 263425 8589934591 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1322 : check excluded 17 10 33345 14548923 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t70 : check excluded 16 11 132225 2147483647 257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t633 : check excluded 17 10 39025449 2097151 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1256 : check excluded 17 10 42716997 1835003 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1049 : check excluded 17 10 131841 12058605 51 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t271 : check excluded 17 10 65151 2154945 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1230 : check excluded 16 11 661125 120259084283 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t334 : check excluded 17 10 145684305 524287 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1231 : check excluded 16 11 1025 120259084283 645 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t22 : check excluded 15 12 2049 140737488355327 513 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t253 : check excluded 16 11 1025 137438953471 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1223 : check excluded 16 11 5125 60129542139 257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t464 : check excluded 17 10 131841 4063215 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t63 : check excluded 16 11 132225 513 1073741823 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t881 : check excluded 17 10 513 6291453 25027 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t191 : check excluded 17 10 513 1094049 131071 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1000 : check excluded 17 10 131841 13631475 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t28 : check excluded 16 11 1025 131841 536870911 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t962 : check excluded 17 10 391933 551265 387 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t798 : check excluded 17 10 1125009 8126447 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1341 : check excluded 17 10 227259 551265 645 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1258 : check excluded 17 10 513 83269 1835003 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t114 : check excluded 16 11 66625 4294967295 257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t113 : check excluded 16 11 263425 4294967295 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1615 : check excluded 17 10 2565 10737418233 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t101 : check excluded 16 11 66625 513 2147483647 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1691 : check excluded 18 9 1285 12771 9945 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1485 : check excluded 17 10 898779 1094049 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1028 : check excluded 17 10 845427 2154945 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t466 : check excluded 17 10 78489 257 4063215 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t650 : check excluded 17 10 130815 2154945 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1381 : check excluded 17 10 13851 5905580021 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t37 : check excluded 16 11 525825 257 536870911 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t185 : check excluded 16 11 33825 8589934591 257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t880 : check excluded 17 10 12838851 6291453 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t921 : check excluded 17 10 391933 257 817635 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t59 : check excluded 16 11 1025 66177 1073741823 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t831 : check excluded 17 10 253935 563601 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t46 : check excluded 16 11 1025 2147483647 33153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1198 : check excluded 18 9 25443 2193 2925 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t799 : check excluded 17 10 4617 8126447 2193 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t216 : check excluded 17 10 1048575 1094049 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1762 : check excluded 17 10 152361 180355029 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1463 : check excluded 18 9 21845 3483 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t509 : check excluded 17 10 991119 551265 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t172 : check excluded 16 11 33825 513 4294967295 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t635 : check excluded 17 10 513 76073 2097151 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1051 : check excluded 17 10 26163 257 12058605 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t613 : check excluded 18 9 65535 2490345 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t440 : check excluded 17 10 2585529 2154945 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t849 : check excluded 16 11 3075 513 51539607549 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t16 : check excluded 15 12 2049 1025 70368744177663 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t458 : check excluded 16 11 156825 532575944687 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1655 : check excluded 17 10 78489 352321509 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t624 : check excluded 17 10 130815 4942697 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1002 : check excluded 17 10 23085 257 13631475 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t69 : check excluded 16 11 263425 2147483647 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t304 : check excluded 16 11 17425 17179869183 257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t97 : check excluded 16 11 1025 33345 2147483647 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t294 : check excluded 16 11 17425 513 8589934591 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1447 : check excluded 17 10 456571 1398101 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1323 : check excluded 17 10 84645 14548923 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t336 : check excluded 17 10 513 283985 524287 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t310 : check excluded 17 10 513 563601 262143 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t209 : check excluded 17 10 1048575 2154945 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t146 : check excluded 17 10 513 551265 262143 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t220 : check excluded 17 10 1048575 16705 4257 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1213 : check excluded 16 11 5125 513 30064771067 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t107 : check excluded 16 11 1025 4294967295 16705 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1371 : check excluded 17 10 166725 14548923 33 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t81 : check excluded 16 11 1025 8589934591 8385 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t773 : check excluded 17 10 152361 31977423 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t168 : check excluded 16 11 1025 16929 4294967295 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t352 : check excluded 17 10 2097151 4369 8385 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t482 : check excluded 17 10 253935 257 1273561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t548 : check excluded 16 11 9225 513 17179869183 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t908 : check excluded 17 10 198531 6291453 65 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t346 : check excluded 17 10 2097151 2154945 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t156 : check excluded 17 10 1048575 551265 129 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1856 : check excluded 17 10 152361 109051891 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1288 : check excluded 17 10 227259 352321509 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t178 : check excluded 16 11 1025 8589934591 8481 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t721 : check excluded 18 9 2313 1935 36465 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1154 : check excluded 17 10 100035 47710125 17 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1635 : check excluded 17 10 166725 165674937 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t137 : check excluded 17 10 1048575 257 276705 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t869 : check excluded 17 10 1539 33153 1572861 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t414 : check excluded 17 10 7695 10737418233 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t949 : check excluded 17 10 391933 71104993 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1239 : check excluded 17 10 2565 33153 917499 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1677 : check excluded 17 10 78489 209583075 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1181 : check excluded 18 9 11565 12771 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1801 : check excluded 18 9 25443 1161 5461 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1791 : check excluded 18 9 21845 1161 6371 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1277 : check excluded 17 10 2565 16705 1835003 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1064 : check excluded 17 10 745389 109051891 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t524 : check excluded 18 9 8481 1935 9945 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t591 : check excluded 17 10 4194303 2154945 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t152 : check excluded 17 10 1048575 33153 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1185 : check excluded 18 9 25443 5805 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t611 : check excluded 17 10 130815 637534185 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t476 : check excluded 17 10 253935 327155673 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t235 : check excluded 17 10 65151 1207959537 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t985 : check excluded 19 8 4257 195 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t979 : check excluded 18 9 8481 387 49149 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t943 : check excluded 20 7 65 99 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t938 : check excluded 18 9 257 12771 49149 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t926 : check excluded 19 8 129 6371 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t916 : check excluded 17 10 513 209583075 765 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t905 : check excluded 18 9 16705 387 24573 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t890 : check excluded 19 8 129 195 24573 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t882 : check excluded 18 9 257 25027 24573 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t864 : check excluded 18 9 257 387 1572861 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t853 : check excluded 17 10 513 771 201326589 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t817 : check excluded 18 9 126959 1161 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t800 : check excluded 18 9 2313 2193 31727 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t782 : check excluded 18 9 563601 975 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t780 : check excluded 18 9 4369 38313 975 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t776 : check excluded 18 9 4369 124879 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t767 : check excluded 18 9 283985 1935 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t764 : check excluded 18 9 3855 38313 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t755 : check excluded 18 9 4369 1935 19305 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t731 : check excluded 19 8 1935 585 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t730 : check excluded 18 9 3855 72369 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t726 : check excluded 18 9 3855 75465 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t717 : check excluded 18 9 3855 1161 36465 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t670 : check excluded 18 9 2313 32767 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t659 : check excluded 18 9 16705 32767 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t642 : check excluded 18 9 33153 16383 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t640 : check excluded 18 9 257 38313 16383 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t636 : check excluded 18 9 257 2097151 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t618 : check excluded 18 9 257 32767 19305 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t580 : check excluded 17 10 513 268435455 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t530 : check excluded 19 8 4257 975 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t489 : check excluded 19 8 8385 495 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t487 : check excluded 19 8 129 9945 495 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t471 : check excluded 19 8 129 31727 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t450 : check excluded 18 9 16705 1935 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t435 : check excluded 19 8 129 975 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t434 : check excluded 18 9 257 647097 975 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t430 : check excluded 18 9 257 124879 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t428 : check excluded 17 10 513 31977423 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t402 : check excluded 18 9 4369 4257 8191 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t373 : check excluded 18 9 32639 2193 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t255 : check excluded 17 10 513 268435455 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1907 : check excluded 18 9 13107 21157 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1898 : check excluded 19 8 1161 3315 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1884 : check excluded 18 9 2313 6579 10725 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1874 : check excluded 19 8 6579 325 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1873 : check excluded 18 9 13107 38313 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1869 : check excluded 18 9 13107 41925 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1859 : check excluded 18 9 1285 425459 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1851 : check excluded 18 9 13107 645 19305 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1839 : check excluded 18 9 83269 1161 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1836 : check excluded 18 9 2313 212979 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1827 : check excluded 19 8 645 585 1651 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1816 : check excluded 18 9 1285 1161 106227 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1802 : check excluded 20 7 585 99 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1772 : check excluded 18 9 21845 25027 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1767 : check excluded 19 8 387 5461 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1765 : check excluded 18 9 771 704469 297 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1757 : check excluded 18 9 21845 387 19305 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1746 : check excluded 19 8 1161 195 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1734 : check excluded 18 9 99203 585 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1732 : check excluded 18 9 771 359157 585 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1726 : check excluded 18 9 2313 387 180213 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1704 : check excluded 18 9 39321 12771 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1695 : check excluded 18 9 25443 645 9945 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1682 : check excluded 19 8 645 6371 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1671 : check excluded 20 7 195 165 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1670 : check excluded 19 8 387 9945 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1663 : check excluded 19 8 387 10725 153 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1649 : check excluded 19 8 645 195 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1644 : check excluded 18 9 1285 25027 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1639 : check excluded 19 8 387 325 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1638 : check excluded 18 9 771 647097 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1631 : check excluded 18 9 771 41925 5049 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1626 : check excluded 18 9 1285 387 327673 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1622 : check excluded 18 9 771 645 327673 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1607 : check excluded 19 8 2193 1755 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1597 : check excluded 18 9 42405 3483 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1584 : check excluded 18 9 4369 3483 10725 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1580 : check excluded 18 9 6939 2193 10725 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1568 : check excluded 18 9 563601 325 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1566 : check excluded 18 9 4369 114683 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1562 : check excluded 18 9 4369 41925 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1553 : check excluded 18 9 1285 114683 1105 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1527 : check excluded 18 9 144177 3483 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1519 : check excluded 18 9 6939 41925 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1514 : check excluded 19 8 645 1755 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1504 : check excluded 18 9 6939 645 36465 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1476 : check excluded 18 9 8481 3483 5461 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1472 : check excluded 18 9 6939 4257 5461 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1459 : check excluded 18 9 6939 10965 2145 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1449 : check excluded 20 7 65 891 85 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1443 : check excluded 18 9 33153 5461 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1441 : check excluded 18 9 257 114683 5461 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1437 : check excluded 18 9 257 704469 891 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1402 : check excluded 19 8 129 1755 2805 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1388 : check excluded 18 9 257 3483 180213 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1374 : check excluded 18 9 8481 56763 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1365 : check excluded 18 9 1094049 325 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1362 : check excluded 18 9 8481 41925 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1314 : check excluded 19 8 8385 165 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1312 : check excluded 19 8 129 28667 165 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1299 : check excluded 19 8 129 10725 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1298 : check excluded 18 9 257 56763 10725 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1291 : check excluded 18 9 257 1375205 443 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1261 : check excluded 18 9 33153 325 14331 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1259 : check excluded 18 9 257 1835003 325 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1249 : check excluded 18 9 257 41925 14331 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1233 : check excluded 17 10 513 234881019 645 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1194 : check excluded 18 9 4369 12771 2925 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1172 : check excluded 18 9 4369 5805 6371 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1168 : check excluded 18 9 11565 2193 6371 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1158 : check excluded 19 8 2193 195 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1150 : check excluded 18 9 4369 25027 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1135 : check excluded 18 9 4369 387 94189 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1117 : check excluded 18 9 50115 5805 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1103 : check excluded 18 9 771 376813 561 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1086 : check excluded 21 6 33 51 45 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1084 : check excluded 18 9 16705 6579 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1072 : check excluded 19 8 129 3315 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1067 : check excluded 18 9 257 425459 1453 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1055 : check excluded 18 9 257 6579 94189 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem t1019 : check excluded 18 9 257 212979 2925 = false := by decide +kernel
theorem t10 : check excluded 16 11 72057594037927935 1 1 = false :=
  fork excluded 15 11 72057594037927935 1 1 t11 t12 t12
theorem t13 : check excluded 16 11 1025 70368744177663 1 = false :=
  fork excluded 15 11 1025 70368744177663 1 t14 t15 t16
theorem t9 : check excluded 17 10 70368744177663 1 1 = false :=
  fork excluded 16 10 70368744177663 1 1 t10 t13 t13
theorem t19 : check excluded 16 11 140737488355327 513 1 = false :=
  fork excluded 15 11 140737488355327 513 1 t20 t21 t22
theorem t17 : check excluded 17 10 513 137438953471 1 = false :=
  fork excluded 16 10 513 137438953471 1 t18 t19 t23
theorem t8 : check excluded 18 9 137438953471 1 1 = false :=
  fork excluded 17 9 137438953471 1 1 t9 t17 t17
theorem t25 : check excluded 17 10 131841 536870911 1 = false :=
  fork excluded 16 10 131841 536870911 1 t26 t27 t28
theorem t30 : check excluded 16 11 281474976710655 257 1 = false :=
  fork excluded 15 11 281474976710655 257 1 t31 t32 t33
theorem t29 : check excluded 17 10 274877906943 257 1 = false :=
  fork excluded 16 10 274877906943 257 1 t30 t34 t35
theorem t36 : check excluded 17 10 513 257 536870911 = false :=
  fork excluded 16 10 513 257 536870911 t37 t38 t39
theorem t24 : check excluded 18 9 257 536870911 1 = false :=
  fork excluded 17 9 257 536870911 1 t25 t29 t36
theorem t7 : check excluded 19 8 536870911 1 1 = false :=
  fork excluded 18 8 536870911 1 1 t8 t24 t24
theorem t43 : check excluded 17 10 2147483647 33153 1 = false :=
  fork excluded 16 10 2147483647 33153 1 t44 t45 t46
theorem t41 : check excluded 18 9 33153 4194303 1 = false :=
  fork excluded 17 9 33153 4194303 1 t42 t43 t47
theorem t50 : check excluded 16 11 562949953421311 129 1 = false :=
  fork excluded 15 11 562949953421311 129 1 t51 t52 t53
theorem t49 : check excluded 17 10 549755813887 129 1 = false :=
  fork excluded 16 10 549755813887 129 1 t50 t54 t55
theorem t56 : check excluded 17 10 66177 1073741823 1 = false :=
  fork excluded 16 10 66177 1073741823 1 t57 t58 t59
theorem t60 : check excluded 17 10 513 1073741823 129 = false :=
  fork excluded 16 10 513 1073741823 129 t61 t62 t63
theorem t48 : check excluded 18 9 1073741823 129 1 = false :=
  fork excluded 17 9 1073741823 129 1 t49 t56 t60
theorem t67 : check excluded 17 10 2147483647 257 129 = false :=
  fork excluded 16 10 2147483647 257 129 t68 t69 t70
theorem t64 : check excluded 18 9 257 129 4194303 = false :=
  fork excluded 17 9 257 129 4194303 t65 t66 t67
theorem t40 : check excluded 19 8 129 4194303 1 = false :=
  fork excluded 18 8 129 4194303 1 t41 t48 t64
theorem t6 : check excluded 20 7 4194303 1 1 = false :=
  fork excluded 19 7 4194303 1 1 t7 t40 t40
theorem t73 : check excluded 18 9 2154945 65535 1 = false :=
  fork excluded 17 9 2154945 65535 1 t74 t75 t76
theorem t78 : check excluded 17 10 8589934591 8385 1 = false :=
  fork excluded 16 10 8589934591 8385 1 t79 t80 t81
theorem t77 : check excluded 18 9 16777215 8385 1 = false :=
  fork excluded 17 9 16777215 8385 1 t78 t82 t83
theorem t84 : check excluded 18 9 257 8385 65535 = false :=
  fork excluded 17 9 257 8385 65535 t85 t86 t87
theorem t72 : check excluded 19 8 8385 65535 1 = false :=
  fork excluded 18 8 8385 65535 1 t73 t77 t84
theorem t90 : check excluded 17 10 1099511627775 65 1 = false :=
  fork excluded 16 10 1099511627775 65 1 t91 t92 t93
theorem t94 : check excluded 17 10 33345 2147483647 1 = false :=
  fork excluded 16 10 33345 2147483647 1 t95 t96 t97
theorem t98 : check excluded 17 10 513 2147483647 65 = false :=
  fork excluded 16 10 513 2147483647 65 t99 t100 t101
theorem t89 : check excluded 18 9 2147483647 65 1 = false :=
  fork excluded 17 9 2147483647 65 1 t90 t94 t98
theorem t104 : check excluded 17 10 4294967295 16705 1 = false :=
  fork excluded 16 10 4294967295 16705 1 t105 t106 t107
theorem t102 : check excluded 18 9 16705 8388607 1 = false :=
  fork excluded 17 9 16705 8388607 1 t103 t104 t108
theorem t111 : check excluded 17 10 4294967295 257 65 = false :=
  fork excluded 16 10 4294967295 257 65 t112 t113 t114
theorem t109 : check excluded 18 9 257 8388607 65 = false :=
  fork excluded 17 9 257 8388607 65 t110 t111 t115
theorem t88 : check excluded 19 8 8388607 65 1 = false :=
  fork excluded 18 8 8388607 65 1 t89 t102 t109
theorem t118 : check excluded 18 9 16705 129 65535 = false :=
  fork excluded 17 9 16705 129 65535 t119 t120 t121
theorem t122 : check excluded 18 9 16777215 129 65 = false :=
  fork excluded 17 9 16777215 129 65 t123 t124 t125
theorem t116 : check excluded 19 8 129 65 65535 = false :=
  fork excluded 18 8 129 65 65535 t117 t118 t122
theorem t71 : check excluded 20 7 65 65535 1 = false :=
  fork excluded 19 7 65 65535 1 t72 t88 t116
theorem t5 : check excluded 21 6 65535 1 1 = false :=
  fork excluded 20 6 65535 1 1 t6 t71 t71
theorem t129 : check excluded 18 9 71104993 2047 1 = false :=
  fork excluded 17 9 71104993 2047 1 t130 t131 t132
theorem t134 : check excluded 18 9 257 276705 2047 = false :=
  fork excluded 17 9 257 276705 2047 t135 t136 t137
theorem t128 : check excluded 19 8 276705 2047 1 = false :=
  fork excluded 18 8 276705 2047 1 t129 t133 t134
theorem t139 : check excluded 18 9 67108863 2145 1 = false :=
  fork excluded 17 9 67108863 2145 1 t140 t141 t142
theorem t143 : check excluded 18 9 551265 262143 1 = false :=
  fork excluded 17 9 551265 262143 1 t144 t145 t146
theorem t138 : check excluded 19 8 262143 2145 1 = false :=
  fork excluded 18 8 262143 2145 1 t139 t143 t147
theorem t149 : check excluded 18 9 33153 2145 2047 = false :=
  fork excluded 17 9 33153 2145 2047 t150 t151 t152
theorem t153 : check excluded 18 9 551265 129 2047 = false :=
  fork excluded 17 9 551265 129 2047 t154 t155 t156
theorem t148 : check excluded 19 8 129 2145 2047 = false :=
  fork excluded 18 8 129 2145 2047 t149 t153 t157
theorem t127 : check excluded 20 7 2145 2047 1 = false :=
  fork excluded 19 7 2145 2047 1 t128 t138 t148
theorem t161 : check excluded 17 10 2199023255551 33 1 = false :=
  fork excluded 16 10 2199023255551 33 1 t162 t163 t164
theorem t165 : check excluded 17 10 16929 4294967295 1 = false :=
  fork excluded 16 10 16929 4294967295 1 t166 t167 t168
theorem t169 : check excluded 17 10 513 4294967295 33 = false :=
  fork excluded 16 10 513 4294967295 33 t170 t171 t172
theorem t160 : check excluded 18 9 4294967295 33 1 = false :=
  fork excluded 17 9 4294967295 33 1 t161 t165 t169
theorem t175 : check excluded 17 10 8589934591 8481 1 = false :=
  fork excluded 16 10 8589934591 8481 1 t176 t177 t178
theorem t173 : check excluded 18 9 8481 16777215 1 = false :=
  fork excluded 17 9 8481 16777215 1 t174 t175 t179
theorem t182 : check excluded 17 10 8589934591 257 33 = false :=
  fork excluded 16 10 8589934591 257 33 t183 t184 t185
theorem t180 : check excluded 18 9 257 16777215 33 = false :=
  fork excluded 17 9 257 16777215 33 t181 t182 t186
theorem t159 : check excluded 19 8 16777215 33 1 = false :=
  fork excluded 18 8 16777215 33 1 t160 t173 t180
theorem t188 : check excluded 18 9 1094049 131071 1 = false :=
  fork excluded 17 9 1094049 131071 1 t189 t190 t191
theorem t192 : check excluded 18 9 33554431 4257 1 = false :=
  fork excluded 17 9 33554431 4257 1 t193 t194 t195
theorem t187 : check excluded 19 8 4257 131071 1 = false :=
  fork excluded 18 8 4257 131071 1 t188 t192 t196
theorem t199 : check excluded 18 9 33554431 129 33 = false :=
  fork excluded 17 9 33554431 129 33 t200 t201 t202
theorem t197 : check excluded 19 8 129 131071 33 = false :=
  fork excluded 18 8 129 131071 33 t198 t199 t203
theorem t158 : check excluded 20 7 131071 33 1 = false :=
  fork excluded 19 7 131071 33 1 t159 t187 t197
theorem t206 : check excluded 18 9 2154945 33 2047 = false :=
  fork excluded 17 9 2154945 33 2047 t207 t208 t209
theorem t205 : check excluded 19 8 8385 33 2047 = false :=
  fork excluded 18 8 8385 33 2047 t206 t210 t211
theorem t213 : check excluded 18 9 1094049 65 2047 = false :=
  fork excluded 17 9 1094049 65 2047 t214 t215 t216
theorem t217 : check excluded 18 9 16705 4257 2047 = false :=
  fork excluded 17 9 16705 4257 2047 t218 t219 t220
theorem t212 : check excluded 19 8 4257 65 2047 = false :=
  fork excluded 18 8 4257 65 2047 t213 t217 t221
theorem t223 : check excluded 18 9 67108863 65 33 = false :=
  fork excluded 17 9 67108863 65 33 t224 t225 t226
theorem t222 : check excluded 19 8 262143 65 33 = false :=
  fork excluded 18 8 262143 65 33 t223 t227 t228
theorem t204 : check excluded 20 7 65 33 2047 = false :=
  fork excluded 19 7 65 33 2047 t205 t212 t222
theorem t126 : check excluded 21 6 33 2047 1 = false :=
  fork excluded 20 6 33 2047 1 t127 t158 t204
theorem t4 : check excluded 22 5 2047 1 1 = false :=
  fork excluded 21 5 2047 1 1 t5 t126 t126
theorem t233 : check excluded 18 9 1207959537 127 1 = false :=
  fork excluded 17 9 1207959537 127 1 t234 t235 t236
theorem t232 : check excluded 19 8 4701937 127 1 = false :=
  fork excluded 18 8 4701937 127 1 t233 t237 t238
theorem t239 : check excluded 19 8 16383 36465 1 = false :=
  fork excluded 18 8 16383 36465 1 t240 t241 t242
theorem t243 : check excluded 19 8 129 36465 127 = false :=
  fork excluded 18 8 129 36465 127 t244 t245 t246
theorem t231 : check excluded 20 7 36465 127 1 = false :=
  fork excluded 19 7 36465 127 1 t232 t239 t243
theorem t250 : check excluded 17 10 137438953471 561 1 = false :=
  fork excluded 16 10 137438953471 561 1 t251 t252 t253
theorem t249 : check excluded 18 9 268435455 561 1 = false :=
  fork excluded 17 9 268435455 561 1 t250 t254 t255
theorem t248 : check excluded 19 8 1048575 561 1 = false :=
  fork excluded 18 8 1048575 561 1 t249 t256 t257
theorem t258 : check excluded 19 8 72369 8191 1 = false :=
  fork excluded 18 8 72369 8191 1 t259 t260 t261
theorem t262 : check excluded 19 8 129 8191 561 = false :=
  fork excluded 18 8 129 8191 561 t263 t264 t265
theorem t247 : check excluded 20 7 8191 561 1 = false :=
  fork excluded 19 7 8191 561 1 t248 t258 t262
theorem t268 : check excluded 18 9 2154945 561 127 = false :=
  fork excluded 17 9 2154945 561 127 t269 t270 t271
theorem t267 : check excluded 19 8 8385 561 127 = false :=
  fork excluded 18 8 8385 561 127 t268 t272 t273
theorem t274 : check excluded 19 8 72369 65 127 = false :=
  fork excluded 18 8 72369 65 127 t275 t276 t277
theorem t278 : check excluded 19 8 16383 65 561 = false :=
  fork excluded 18 8 16383 65 561 t279 t280 t281
theorem t266 : check excluded 20 7 65 561 127 = false :=
  fork excluded 19 7 65 561 127 t267 t274 t278
theorem t230 : check excluded 21 6 561 127 1 = false :=
  fork excluded 20 6 561 127 1 t231 t247 t266
theorem t286 : check excluded 17 10 4398046511103 17 1 = false :=
  fork excluded 16 10 4398046511103 17 1 t287 t288 t289
theorem t291 : check excluded 17 10 513 8589934591 17 = false :=
  fork excluded 16 10 513 8589934591 17 t292 t293 t294
theorem t285 : check excluded 18 9 8589934591 17 1 = false :=
  fork excluded 17 9 8589934591 17 1 t286 t290 t291
theorem t295 : check excluded 18 9 4369 33554431 1 = false :=
  fork excluded 17 9 4369 33554431 1 t296 t297 t298
theorem t301 : check excluded 17 10 17179869183 257 17 = false :=
  fork excluded 16 10 17179869183 257 17 t302 t303 t304
theorem t299 : check excluded 18 9 257 33554431 17 = false :=
  fork excluded 17 9 257 33554431 17 t300 t301 t305
theorem t284 : check excluded 19 8 33554431 17 1 = false :=
  fork excluded 18 8 33554431 17 1 t285 t295 t299
theorem t307 : check excluded 18 9 563601 262143 1 = false :=
  fork excluded 17 9 563601 262143 1 t308 t309 t310
theorem t311 : check excluded 18 9 67108863 2193 1 = false :=
  fork excluded 17 9 67108863 2193 1 t312 t313 t314
theorem t306 : check excluded 19 8 2193 262143 1 = false :=
  fork excluded 18 8 2193 262143 1 t307 t311 t315
theorem t318 : check excluded 18 9 67108863 129 17 = false :=
  fork excluded 17 9 67108863 129 17 t319 t320 t321
theorem t316 : check excluded 19 8 129 262143 17 = false :=
  fork excluded 18 8 129 262143 17 t317 t318 t322
theorem t283 : check excluded 20 7 262143 17 1 = false :=
  fork excluded 19 7 262143 17 1 t284 t306 t316
theorem t324 : check excluded 19 8 142545 4095 1 = false :=
  fork excluded 18 8 142545 4095 1 t325 t326 t327
theorem t329 : check excluded 18 9 134217727 1105 1 = false :=
  fork excluded 17 9 134217727 1105 1 t330 t331 t332
theorem t333 : check excluded 18 9 283985 524287 1 = false :=
  fork excluded 17 9 283985 524287 1 t334 t335 t336
theorem t328 : check excluded 19 8 524287 1105 1 = false :=
  fork excluded 18 8 524287 1105 1 t329 t333 t337
theorem t338 : check excluded 19 8 129 1105 4095 = false :=
  fork excluded 18 8 129 1105 4095 t339 t340 t341
theorem t323 : check excluded 20 7 1105 4095 1 = false :=
  fork excluded 19 7 1105 4095 1 t324 t328 t338
theorem t344 : check excluded 18 9 2154945 4095 17 = false :=
  fork excluded 17 9 2154945 4095 17 t345 t346 t347
theorem t349 : check excluded 18 9 4369 8385 4095 = false :=
  fork excluded 17 9 4369 8385 4095 t350 t351 t352
theorem t343 : check excluded 19 8 8385 4095 17 = false :=
  fork excluded 18 8 8385 4095 17 t344 t348 t349
theorem t354 : check excluded 18 9 134217727 65 17 = false :=
  fork excluded 17 9 134217727 65 17 t355 t356 t357
theorem t353 : check excluded 19 8 524287 65 17 = false :=
  fork excluded 18 8 524287 65 17 t354 t358 t359
theorem t360 : check excluded 19 8 2193 65 4095 = false :=
  fork excluded 18 8 2193 65 4095 t361 t362 t363
theorem t342 : check excluded 20 7 65 4095 17 = false :=
  fork excluded 19 7 65 4095 17 t343 t353 t360
theorem t282 : check excluded 21 6 4095 17 1 = false :=
  fork excluded 20 6 4095 17 1 t283 t323 t342
theorem t366 : check excluded 19 8 276705 17 127 = false :=
  fork excluded 18 8 276705 17 127 t367 t368 t369
theorem t370 : check excluded 19 8 2193 2145 127 = false :=
  fork excluded 18 8 2193 2145 127 t371 t372 t373
theorem t374 : check excluded 19 8 16383 2145 17 = false :=
  fork excluded 18 8 16383 2145 17 t375 t376 t377
theorem t365 : check excluded 20 7 2145 17 127 = false :=
  fork excluded 19 7 2145 17 127 t366 t370 t374
theorem t379 : check excluded 19 8 142545 33 127 = false :=
  fork excluded 18 8 142545 33 127 t380 t381 t382
theorem t383 : check excluded 19 8 4257 1105 127 = false :=
  fork excluded 18 8 4257 1105 127 t384 t385 t386
theorem t387 : check excluded 19 8 16383 1105 33 = false :=
  fork excluded 18 8 16383 1105 33 t388 t389 t390
theorem t378 : check excluded 20 7 1105 33 127 = false :=
  fork excluded 19 7 1105 33 127 t379 t383 t387
theorem t393 : check excluded 18 9 268435455 33 17 = false :=
  fork excluded 17 9 268435455 33 17 t394 t395 t396
theorem t392 : check excluded 19 8 1048575 33 17 = false :=
  fork excluded 18 8 1048575 33 17 t393 t397 t398
theorem t399 : check excluded 19 8 4257 8191 17 = false :=
  fork excluded 18 8 4257 8191 17 t400 t401 t402
theorem t403 : check excluded 19 8 2193 8191 33 = false :=
  fork excluded 18 8 2193 8191 33 t404 t405 t406
theorem t391 : check excluded 20 7 8191 33 17 = false :=
  fork excluded 19 7 8191 33 17 t392 t399 t403
theorem t364 : check excluded 21 6 33 17 127 = false :=
  fork excluded 20 6 33 17 127 t365 t378 t391
theorem t229 : check excluded 22 5 17 127 1 = false :=
  fork excluded 21 5 17 127 1 t230 t282 t364
theorem t3 : check excluded 23 4 127 1 1 = false :=
  fork excluded 22 4 127 1 1 t4 t229 t229
theorem t412 : check excluded 18 9 10737418233 15 1 = false :=
  fork excluded 17 9 10737418233 15 1 t413 t414 t415
theorem t411 : check excluded 19 8 41943033 15 1 = false :=
  fork excluded 18 8 41943033 15 1 t412 t416 t417
theorem t419 : check excluded 19 8 129 327673 15 = false :=
  fork excluded 18 8 129 327673 15 t420 t421 t422
theorem t410 : check excluded 20 7 327673 15 1 = false :=
  fork excluded 19 7 327673 15 1 t411 t418 t419
theorem t425 : check excluded 18 9 31977423 5049 1 = false :=
  fork excluded 17 9 31977423 5049 1 t426 t427 t428
theorem t424 : check excluded 19 8 124879 5049 1 = false :=
  fork excluded 18 8 124879 5049 1 t425 t429 t430
theorem t431 : check excluded 19 8 647097 975 1 = false :=
  fork excluded 18 8 647097 975 1 t432 t433 t434
theorem t423 : check excluded 20 7 975 5049 1 = false :=
  fork excluded 19 7 975 5049 1 t424 t431 t435
theorem t438 : check excluded 18 9 2154945 5049 15 = false :=
  fork excluded 17 9 2154945 5049 15 t439 t440 t441
theorem t437 : check excluded 19 8 8385 5049 15 = false :=
  fork excluded 18 8 8385 5049 15 t438 t442 t443
theorem t444 : check excluded 19 8 647097 65 15 = false :=
  fork excluded 18 8 647097 65 15 t445 t446 t447
theorem t448 : check excluded 19 8 1935 65 5049 = false :=
  fork excluded 18 8 1935 65 5049 t449 t450 t451
theorem t436 : check excluded 20 7 65 5049 15 = false :=
  fork excluded 19 7 65 5049 15 t437 t444 t448
theorem t409 : check excluded 21 6 5049 15 1 = false :=
  fork excluded 20 6 5049 15 1 t410 t423 t436
theorem t456 : check excluded 17 10 532575944687 153 1 = false :=
  fork excluded 16 10 532575944687 153 1 t457 t458 t459
theorem t455 : check excluded 18 9 1040187375 153 1 = false :=
  fork excluded 17 9 1040187375 153 1 t456 t460 t461
theorem t463 : check excluded 18 9 257 4063215 153 = false :=
  fork excluded 17 9 257 4063215 153 t464 t465 t466
theorem t454 : check excluded 19 8 4063215 153 1 = false :=
  fork excluded 18 8 4063215 153 1 t455 t462 t463
theorem t467 : check excluded 19 8 19609 31727 1 = false :=
  fork excluded 18 8 19609 31727 1 t468 t469 t470
theorem t453 : check excluded 20 7 31727 153 1 = false :=
  fork excluded 19 7 31727 153 1 t454 t467 t471
theorem t474 : check excluded 18 9 327155673 495 1 = false :=
  fork excluded 17 9 327155673 495 1 t475 t476 t477
theorem t479 : check excluded 18 9 257 1273561 495 = false :=
  fork excluded 17 9 257 1273561 495 t480 t481 t482
theorem t473 : check excluded 19 8 1273561 495 1 = false :=
  fork excluded 18 8 1273561 495 1 t474 t478 t479
theorem t483 : check excluded 19 8 63471 9945 1 = false :=
  fork excluded 18 8 63471 9945 1 t484 t485 t486
theorem t472 : check excluded 20 7 9945 495 1 = false :=
  fork excluded 19 7 9945 495 1 t473 t483 t487
theorem t490 : check excluded 19 8 63471 65 153 = false :=
  fork excluded 18 8 63471 65 153 t491 t492 t493
theorem t494 : check excluded 19 8 19609 65 495 = false :=
  fork excluded 18 8 19609 65 495 t495 t496 t497
theorem t488 : check excluded 20 7 65 495 153 = false :=
  fork excluded 19 7 65 495 153 t489 t490 t494
theorem t452 : check excluded 21 6 495 153 1 = false :=
  fork excluded 20 6 495 153 1 t453 t472 t488
theorem t500 : check excluded 19 8 276705 153 15 = false :=
  fork excluded 18 8 276705 153 15 t501 t502 t503
theorem t507 : check excluded 18 9 551265 1935 153 = false :=
  fork excluded 17 9 551265 1935 153 t508 t509 t510
theorem t505 : check excluded 19 8 1935 2145 153 = false :=
  fork excluded 18 8 1935 2145 153 t506 t507 t511
theorem t499 : check excluded 20 7 2145 153 15 = false :=
  fork excluded 19 7 2145 153 15 t500 t504 t505
theorem t513 : check excluded 19 8 1273561 33 15 = false :=
  fork excluded 18 8 1273561 33 15 t514 t515 t516
theorem t517 : check excluded 19 8 4257 9945 15 = false :=
  fork excluded 18 8 4257 9945 15 t518 t519 t520
theorem t521 : check excluded 19 8 1935 9945 33 = false :=
  fork excluded 18 8 1935 9945 33 t522 t523 t524
theorem t512 : check excluded 20 7 9945 33 15 = false :=
  fork excluded 19 7 9945 33 15 t513 t517 t521
theorem t526 : check excluded 19 8 124879 33 153 = false :=
  fork excluded 18 8 124879 33 153 t527 t528 t529
theorem t531 : check excluded 19 8 19609 975 33 = false :=
  fork excluded 18 8 19609 975 33 t532 t533 t534
theorem t525 : check excluded 20 7 975 33 153 = false :=
  fork excluded 19 7 975 33 153 t526 t530 t531
theorem t498 : check excluded 21 6 33 153 15 = false :=
  fork excluded 20 6 33 153 15 t499 t512 t525
theorem t408 : check excluded 22 5 153 15 1 = false :=
  fork excluded 21 5 153 15 1 t409 t452 t498
theorem t540 : check excluded 17 10 8796093022207 9 1 = false :=
  fork excluded 16 10 8796093022207 9 1 t541 t542 t543
theorem t545 : check excluded 17 10 513 17179869183 9 = false :=
  fork excluded 16 10 513 17179869183 9 t546 t547 t548
theorem t539 : check excluded 18 9 17179869183 9 1 = false :=
  fork excluded 17 9 17179869183 9 1 t540 t544 t545
theorem t549 : check excluded 18 9 2313 67108863 1 = false :=
  fork excluded 17 9 2313 67108863 1 t550 t551 t552
theorem t553 : check excluded 18 9 257 67108863 9 = false :=
  fork excluded 17 9 257 67108863 9 t554 t555 t556
theorem t538 : check excluded 19 8 67108863 9 1 = false :=
  fork excluded 18 8 67108863 9 1 t539 t549 t553
theorem t559 : check excluded 18 9 134217727 1161 1 = false :=
  fork excluded 17 9 134217727 1161 1 t560 t561 t562
theorem t557 : check excluded 19 8 1161 524287 1 = false :=
  fork excluded 18 8 1161 524287 1 t558 t559 t563
theorem t566 : check excluded 18 9 134217727 129 9 = false :=
  fork excluded 17 9 134217727 129 9 t567 t568 t569
theorem t564 : check excluded 19 8 129 524287 9 = false :=
  fork excluded 18 8 129 524287 9 t565 t566 t570
theorem t537 : check excluded 20 7 524287 9 1 = false :=
  fork excluded 19 7 524287 9 1 t538 t557 t564
theorem t572 : check excluded 19 8 75465 8191 1 = false :=
  fork excluded 18 8 75465 8191 1 t573 t574 t575
theorem t577 : check excluded 18 9 268435455 585 1 = false :=
  fork excluded 17 9 268435455 585 1 t578 t579 t580
theorem t576 : check excluded 19 8 1048575 585 1 = false :=
  fork excluded 18 8 1048575 585 1 t577 t581 t582
theorem t583 : check excluded 19 8 129 585 8191 = false :=
  fork excluded 18 8 129 585 8191 t584 t585 t586
theorem t571 : check excluded 20 7 585 8191 1 = false :=
  fork excluded 19 7 585 8191 1 t572 t576 t583
theorem t589 : check excluded 18 9 2154945 8191 9 = false :=
  fork excluded 17 9 2154945 8191 9 t590 t591 t592
theorem t588 : check excluded 19 8 8385 8191 9 = false :=
  fork excluded 18 8 8385 8191 9 t589 t593 t594
theorem t596 : check excluded 18 9 268435455 65 9 = false :=
  fork excluded 17 9 268435455 65 9 t597 t598 t599
theorem t595 : check excluded 19 8 1048575 65 9 = false :=
  fork excluded 18 8 1048575 65 9 t596 t600 t601
theorem t602 : check excluded 19 8 1161 65 8191 = false :=
  fork excluded 18 8 1161 65 8191 t603 t604 t605
theorem t587 : check excluded 20 7 65 8191 9 = false :=
  fork excluded 19 7 65 8191 9 t588 t595 t602
theorem t536 : check excluded 21 6 8191 9 1 = false :=
  fork excluded 20 6 8191 9 1 t537 t571 t587
theorem t609 : check excluded 18 9 637534185 255 1 = false :=
  fork excluded 17 9 637534185 255 1 t610 t611 t612
theorem t608 : check excluded 19 8 2490345 255 1 = false :=
  fork excluded 18 8 2490345 255 1 t609 t613 t614
theorem t615 : check excluded 19 8 32767 19305 1 = false :=
  fork excluded 18 8 32767 19305 1 t616 t617 t618
theorem t621 : check excluded 18 9 4942697 129 255 = false :=
  fork excluded 17 9 4942697 129 255 t622 t623 t624
theorem t619 : check excluded 19 8 129 19305 255 = false :=
  fork excluded 18 8 129 19305 255 t620 t621 t625
theorem t607 : check excluded 20 7 19305 255 1 = false :=
  fork excluded 19 7 19305 255 1 t608 t615 t619
theorem t628 : check excluded 18 9 536870911 297 1 = false :=
  fork excluded 17 9 536870911 297 1 t629 t630 t631
theorem t632 : check excluded 18 9 76073 2097151 1 = false :=
  fork excluded 17 9 76073 2097151 1 t633 t634 t635
theorem t627 : check excluded 19 8 2097151 297 1 = false :=
  fork excluded 18 8 2097151 297 1 t628 t632 t636
theorem t637 : check excluded 19 8 38313 16383 1 = false :=
  fork excluded 18 8 38313 16383 1 t638 t639 t640
theorem t641 : check excluded 19 8 129 16383 297 = false :=
  fork excluded 18 8 129 16383 297 t642 t643 t644
theorem t626 : check excluded 20 7 16383 297 1 = false :=
  fork excluded 19 7 16383 297 1 t627 t637 t641
theorem t647 : check excluded 18 9 2154945 297 255 = false :=
  fork excluded 17 9 2154945 297 255 t648 t649 t650
theorem t646 : check excluded 19 8 8385 297 255 = false :=
  fork excluded 18 8 8385 297 255 t647 t651 t652
theorem t653 : check excluded 19 8 38313 65 255 = false :=
  fork excluded 18 8 38313 65 255 t654 t655 t656
theorem t657 : check excluded 19 8 32767 65 297 = false :=
  fork excluded 18 8 32767 65 297 t658 t659 t660
theorem t645 : check excluded 20 7 65 297 255 = false :=
  fork excluded 19 7 65 297 255 t646 t653 t657
theorem t606 : check excluded 21 6 297 255 1 = false :=
  fork excluded 20 6 297 255 1 t607 t626 t645
theorem t663 : check excluded 19 8 276705 255 9 = false :=
  fork excluded 18 8 276705 255 9 t664 t665 t666
theorem t667 : check excluded 19 8 32767 2145 9 = false :=
  fork excluded 18 8 32767 2145 9 t668 t669 t670
theorem t671 : check excluded 19 8 1161 2145 255 = false :=
  fork excluded 18 8 1161 2145 255 t672 t673 t674
theorem t662 : check excluded 20 7 2145 255 9 = false :=
  fork excluded 19 7 2145 255 9 t663 t667 t671
theorem t677 : check excluded 18 9 536870911 33 9 = false :=
  fork excluded 17 9 536870911 33 9 t678 t679 t680
theorem t676 : check excluded 19 8 2097151 33 9 = false :=
  fork excluded 18 8 2097151 33 9 t677 t681 t682
theorem t683 : check excluded 19 8 4257 16383 9 = false :=
  fork excluded 18 8 4257 16383 9 t684 t685 t686
theorem t687 : check excluded 19 8 1161 16383 33 = false :=
  fork excluded 18 8 1161 16383 33 t688 t689 t690
theorem t675 : check excluded 20 7 16383 33 9 = false :=
  fork excluded 19 7 16383 33 9 t676 t683 t687
theorem t692 : check excluded 19 8 75465 33 255 = false :=
  fork excluded 18 8 75465 33 255 t693 t694 t695
theorem t697 : check excluded 18 9 1094049 585 255 = false :=
  fork excluded 17 9 1094049 585 255 t698 t699 t700
theorem t696 : check excluded 19 8 4257 585 255 = false :=
  fork excluded 18 8 4257 585 255 t697 t701 t702
theorem t703 : check excluded 19 8 32767 585 33 = false :=
  fork excluded 18 8 32767 585 33 t704 t705 t706
theorem t691 : check excluded 20 7 585 33 255 = false :=
  fork excluded 19 7 585 33 255 t692 t696 t703
theorem t661 : check excluded 21 6 33 255 9 = false :=
  fork excluded 20 6 33 255 9 t662 t675 t691
theorem t535 : check excluded 22 5 255 9 1 = false :=
  fork excluded 21 5 255 9 1 t536 t606 t661
theorem t710 : check excluded 19 8 4701937 9 15 = false :=
  fork excluded 18 8 4701937 9 15 t711 t712 t713
theorem t714 : check excluded 19 8 1161 36465 15 = false :=
  fork excluded 18 8 1161 36465 15 t715 t716 t717
theorem t718 : check excluded 19 8 1935 36465 9 = false :=
  fork excluded 18 8 1935 36465 9 t719 t720 t721
theorem t709 : check excluded 20 7 36465 9 15 = false :=
  fork excluded 19 7 36465 9 15 t710 t714 t718
theorem t723 : check excluded 19 8 75465 561 15 = false :=
  fork excluded 18 8 75465 561 15 t724 t725 t726
theorem t727 : check excluded 19 8 72369 585 15 = false :=
  fork excluded 18 8 72369 585 15 t728 t729 t730
theorem t722 : check excluded 20 7 585 561 15 = false :=
  fork excluded 19 7 585 561 15 t723 t727 t731
theorem t733 : check excluded 19 8 124879 561 9 = false :=
  fork excluded 18 8 124879 561 9 t734 t735 t736
theorem t737 : check excluded 19 8 72369 975 9 = false :=
  fork excluded 18 8 72369 975 9 t738 t739 t740
theorem t741 : check excluded 19 8 1161 975 561 = false :=
  fork excluded 18 8 1161 975 561 t742 t743 t744
theorem t732 : check excluded 20 7 975 561 9 = false :=
  fork excluded 19 7 975 561 9 t733 t737 t741
theorem t708 : check excluded 21 6 561 9 15 = false :=
  fork excluded 20 6 561 9 15 t709 t722 t732
theorem t747 : check excluded 19 8 2490345 17 15 = false :=
  fork excluded 18 8 2490345 17 15 t748 t749 t750
theorem t752 : check excluded 19 8 1935 19305 17 = false :=
  fork excluded 18 8 1935 19305 17 t753 t754 t755
theorem t746 : check excluded 20 7 19305 17 15 = false :=
  fork excluded 19 7 19305 17 15 t747 t751 t752
theorem t757 : check excluded 19 8 142545 297 15 = false :=
  fork excluded 18 8 142545 297 15 t758 t759 t760
theorem t761 : check excluded 19 8 38313 1105 15 = false :=
  fork excluded 18 8 38313 1105 15 t762 t763 t764
theorem t765 : check excluded 19 8 1935 1105 297 = false :=
  fork excluded 18 8 1935 1105 297 t766 t767 t768
theorem t756 : check excluded 20 7 1105 297 15 = false :=
  fork excluded 19 7 1105 297 15 t757 t761 t765
theorem t771 : check excluded 18 9 31977423 297 17 = false :=
  fork excluded 17 9 31977423 297 17 t772 t773 t774
theorem t770 : check excluded 19 8 124879 297 17 = false :=
  fork excluded 18 8 124879 297 17 t771 t775 t776
theorem t777 : check excluded 19 8 38313 975 17 = false :=
  fork excluded 18 8 38313 975 17 t778 t779 t780
theorem t781 : check excluded 19 8 2193 975 297 = false :=
  fork excluded 18 8 2193 975 297 t782 t783 t784
theorem t769 : check excluded 20 7 975 297 17 = false :=
  fork excluded 19 7 975 297 17 t770 t777 t781
theorem t745 : check excluded 21 6 297 17 15 = false :=
  fork excluded 20 6 297 17 15 t746 t756 t769
theorem t788 : check excluded 18 9 1040187375 17 9 = false :=
  fork excluded 17 9 1040187375 17 9 t789 t790 t791
theorem t787 : check excluded 19 8 4063215 17 9 = false :=
  fork excluded 18 8 4063215 17 9 t788 t792 t793
theorem t796 : check excluded 18 9 8126447 2193 9 = false :=
  fork excluded 17 9 8126447 2193 9 t797 t798 t799
theorem t794 : check excluded 19 8 2193 31727 9 = false :=
  fork excluded 18 8 2193 31727 9 t795 t796 t800
theorem t801 : check excluded 19 8 1161 31727 17 = false :=
  fork excluded 18 8 1161 31727 17 t802 t803 t804
theorem t786 : check excluded 20 7 31727 17 9 = false :=
  fork excluded 19 7 31727 17 9 t787 t794 t801
theorem t806 : check excluded 19 8 142545 495 9 = false :=
  fork excluded 18 8 142545 495 9 t807 t808 t809
theorem t810 : check excluded 19 8 63471 1105 9 = false :=
  fork excluded 18 8 63471 1105 9 t811 t812 t813
theorem t814 : check excluded 19 8 1161 1105 495 = false :=
  fork excluded 18 8 1161 1105 495 t815 t816 t817
theorem t805 : check excluded 20 7 1105 495 9 = false :=
  fork excluded 19 7 1105 495 9 t806 t810 t814
theorem t819 : check excluded 19 8 75465 495 17 = false :=
  fork excluded 18 8 75465 495 17 t820 t821 t822
theorem t823 : check excluded 19 8 63471 585 17 = false :=
  fork excluded 18 8 63471 585 17 t824 t825 t826
theorem t828 : check excluded 18 9 563601 585 495 = false :=
  fork excluded 17 9 563601 585 495 t829 t830 t831
theorem t827 : check excluded 19 8 2193 585 495 = false :=
  fork excluded 18 8 2193 585 495 t828 t832 t833
theorem t818 : check excluded 20 7 585 495 17 = false :=
  fork excluded 19 7 585 495 17 t819 t823 t827
theorem t785 : check excluded 21 6 495 17 9 = false :=
  fork excluded 20 6 495 17 9 t786 t805 t818
theorem t707 : check excluded 22 5 17 9 15 = false :=
  fork excluded 21 5 17 9 15 t708 t745 t785
theorem t407 : check excluded 23 4 9 15 1 = false :=
  fork excluded 22 4 9 15 1 t408 t535 t707
theorem t2 : check excluded 24 3 15 1 1 = false :=
  fork excluded 23 3 15 1 1 t3 t407 t407
theorem t841 : check excluded 17 10 26388279066621 3 1 = false :=
  fork excluded 16 10 26388279066621 3 1 t842 t843 t844
theorem t846 : check excluded 17 10 513 51539607549 3 = false :=
  fork excluded 16 10 513 51539607549 3 t847 t848 t849
theorem t840 : check excluded 18 9 51539607549 3 1 = false :=
  fork excluded 17 9 51539607549 3 1 t841 t845 t846
theorem t850 : check excluded 18 9 771 201326589 1 = false :=
  fork excluded 17 9 771 201326589 1 t851 t852 t853
theorem t854 : check excluded 18 9 257 201326589 3 = false :=
  fork excluded 17 9 257 201326589 3 t855 t856 t857
theorem t839 : check excluded 19 8 201326589 3 1 = false :=
  fork excluded 18 8 201326589 3 1 t840 t850 t854
theorem t860 : check excluded 18 9 402653181 387 1 = false :=
  fork excluded 17 9 402653181 387 1 t861 t862 t863
theorem t858 : check excluded 19 8 387 1572861 1 = false :=
  fork excluded 18 8 387 1572861 1 t859 t860 t864
theorem t866 : check excluded 18 9 33153 1572861 3 = false :=
  fork excluded 17 9 33153 1572861 3 t867 t868 t869
theorem t870 : check excluded 18 9 402653181 129 3 = false :=
  fork excluded 17 9 402653181 129 3 t871 t872 t873
theorem t865 : check excluded 19 8 129 1572861 3 = false :=
  fork excluded 18 8 129 1572861 3 t866 t870 t874
theorem t838 : check excluded 20 7 1572861 3 1 = false :=
  fork excluded 19 7 1572861 3 1 t839 t858 t865
theorem t878 : check excluded 18 9 6291453 25027 1 = false :=
  fork excluded 17 9 6291453 25027 1 t879 t880 t881
theorem t876 : check excluded 19 8 25027 24573 1 = false :=
  fork excluded 18 8 25027 24573 1 t877 t878 t882
theorem t884 : check excluded 18 9 805306365 195 1 = false :=
  fork excluded 17 9 805306365 195 1 t885 t886 t887
theorem t883 : check excluded 19 8 3145725 195 1 = false :=
  fork excluded 18 8 3145725 195 1 t884 t888 t889
theorem t875 : check excluded 20 7 195 24573 1 = false :=
  fork excluded 19 7 195 24573 1 t876 t883 t890
theorem t892 : check excluded 19 8 8385 24573 3 = false :=
  fork excluded 18 8 8385 24573 3 t893 t894 t895
theorem t897 : check excluded 18 9 805306365 65 3 = false :=
  fork excluded 17 9 805306365 65 3 t898 t899 t900
theorem t896 : check excluded 19 8 3145725 65 3 = false :=
  fork excluded 18 8 3145725 65 3 t897 t901 t902
theorem t906 : check excluded 18 9 6291453 387 65 = false :=
  fork excluded 17 9 6291453 387 65 t907 t908 t909
theorem t903 : check excluded 19 8 387 65 24573 = false :=
  fork excluded 18 8 387 65 24573 t904 t905 t906
theorem t891 : check excluded 20 7 65 24573 3 = false :=
  fork excluded 19 7 65 24573 3 t892 t896 t903
theorem t837 : check excluded 21 6 24573 3 1 = false :=
  fork excluded 20 6 24573 3 1 t838 t875 t891
theorem t913 : check excluded 18 9 209583075 765 1 = false :=
  fork excluded 17 9 209583075 765 1 t914 t915 t916
theorem t918 : check excluded 18 9 257 817635 765 = false :=
  fork excluded 17 9 257 817635 765 t919 t920 t921
theorem t912 : check excluded 19 8 817635 765 1 = false :=
  fork excluded 18 8 817635 765 1 t913 t917 t918
theorem t922 : check excluded 19 8 98045 6371 1 = false :=
  fork excluded 18 8 98045 6371 1 t923 t924 t925
theorem t911 : check excluded 20 7 6371 765 1 = false :=
  fork excluded 19 7 6371 765 1 t912 t922 t926
theorem t929 : check excluded 18 9 1610612733 99 1 = false :=
  fork excluded 17 9 1610612733 99 1 t930 t931 t932
theorem t928 : check excluded 19 8 6291453 99 1 = false :=
  fork excluded 18 8 6291453 99 1 t929 t933 t934
theorem t935 : check excluded 19 8 12771 49149 1 = false :=
  fork excluded 18 8 12771 49149 1 t936 t937 t938
theorem t939 : check excluded 19 8 129 49149 99 = false :=
  fork excluded 18 8 129 49149 99 t940 t941 t942
theorem t927 : check excluded 20 7 49149 99 1 = false :=
  fork excluded 19 7 49149 99 1 t928 t935 t939
theorem t910 : check excluded 21 6 99 765 1 = false :=
  fork excluded 20 6 99 765 1 t911 t927 t943
theorem t947 : check excluded 18 9 71104993 765 3 = false :=
  fork excluded 17 9 71104993 765 3 t948 t949 t950
theorem t946 : check excluded 19 8 276705 765 3 = false :=
  fork excluded 18 8 276705 765 3 t947 t951 t952
theorem t953 : check excluded 19 8 98045 2145 3 = false :=
  fork excluded 18 8 98045 2145 3 t954 t955 t956
theorem t959 : check excluded 18 9 551265 387 765 = false :=
  fork excluded 17 9 551265 387 765 t960 t961 t962
theorem t957 : check excluded 19 8 387 2145 765 = false :=
  fork excluded 18 8 387 2145 765 t958 t959 t963
theorem t945 : check excluded 20 7 2145 765 3 = false :=
  fork excluded 19 7 2145 765 3 t946 t953 t957
theorem t966 : check excluded 18 9 1610612733 33 3 = false :=
  fork excluded 17 9 1610612733 33 3 t967 t968 t969
theorem t965 : check excluded 19 8 6291453 33 3 = false :=
  fork excluded 18 8 6291453 33 3 t966 t970 t971
theorem t972 : check excluded 19 8 4257 49149 3 = false :=
  fork excluded 18 8 4257 49149 3 t973 t974 t975
theorem t976 : check excluded 19 8 387 49149 33 = false :=
  fork excluded 18 8 387 49149 33 t977 t978 t979
theorem t964 : check excluded 20 7 49149 33 3 = false :=
  fork excluded 19 7 49149 33 3 t965 t972 t976
theorem t981 : check excluded 19 8 25027 33 765 = false :=
  fork excluded 18 8 25027 33 765 t982 t983 t984
theorem t986 : check excluded 19 8 98045 195 33 = false :=
  fork excluded 18 8 98045 195 33 t987 t988 t989
theorem t980 : check excluded 20 7 195 33 765 = false :=
  fork excluded 19 7 195 33 765 t981 t985 t986
theorem t944 : check excluded 21 6 33 765 3 = false :=
  fork excluded 20 6 33 765 3 t945 t964 t980
theorem t836 : check excluded 22 5 765 3 1 = false :=
  fork excluded 21 5 765 3 1 t837 t910 t944
theorem t994 : check excluded 18 9 3489660915 45 1 = false :=
  fork excluded 17 9 3489660915 45 1 t995 t996 t997
theorem t999 : check excluded 18 9 257 13631475 45 = false :=
  fork excluded 17 9 257 13631475 45 t1000 t1001 t1002
theorem t993 : check excluded 19 8 13631475 45 1 = false :=
  fork excluded 18 8 13631475 45 1 t994 t998 t999
theorem t1003 : check excluded 19 8 5805 106227 1 = false :=
  fork excluded 18 8 5805 106227 1 t1004 t1005 t1006
theorem t1007 : check excluded 19 8 129 106227 45 = false :=
  fork excluded 18 8 129 106227 45 t1008 t1009 t1010
theorem t992 : check excluded 20 7 106227 45 1 = false :=
  fork excluded 19 7 106227 45 1 t993 t1003 t1007
theorem t1012 : check excluded 19 8 376813 1651 1 = false :=
  fork excluded 18 8 376813 1651 1 t1013 t1014 t1015
theorem t1016 : check excluded 19 8 212979 2925 1 = false :=
  fork excluded 18 8 212979 2925 1 t1017 t1018 t1019
theorem t1020 : check excluded 19 8 129 2925 1651 = false :=
  fork excluded 18 8 129 2925 1651 t1021 t1022 t1023
theorem t1011 : check excluded 20 7 2925 1651 1 = false :=
  fork excluded 19 7 2925 1651 1 t1012 t1016 t1020
theorem t1026 : check excluded 18 9 2154945 1651 45 = false :=
  fork excluded 17 9 2154945 1651 45 t1027 t1028 t1029
theorem t1025 : check excluded 19 8 8385 1651 45 = false :=
  fork excluded 18 8 8385 1651 45 t1026 t1030 t1031
theorem t1032 : check excluded 19 8 212979 65 45 = false :=
  fork excluded 18 8 212979 65 45 t1033 t1034 t1035
theorem t1036 : check excluded 19 8 5805 65 1651 = false :=
  fork excluded 18 8 5805 65 1651 t1037 t1038 t1039
theorem t1024 : check excluded 20 7 65 1651 45 = false :=
  fork excluded 19 7 65 1651 45 t1025 t1032 t1036
theorem t991 : check excluded 21 6 1651 45 1 = false :=
  fork excluded 20 6 1651 45 1 t992 t1011 t1024
theorem t1043 : check excluded 18 9 3087007725 51 1 = false :=
  fork excluded 17 9 3087007725 51 1 t1044 t1045 t1046
theorem t1048 : check excluded 18 9 257 12058605 51 = false :=
  fork excluded 17 9 257 12058605 51 t1049 t1050 t1051
theorem t1042 : check excluded 19 8 12058605 51 1 = false :=
  fork excluded 18 8 12058605 51 1 t1043 t1047 t1048
theorem t1052 : check excluded 19 8 6579 94189 1 = false :=
  fork excluded 18 8 6579 94189 1 t1053 t1054 t1055
theorem t1056 : check excluded 19 8 129 94189 51 = false :=
  fork excluded 18 8 129 94189 51 t1057 t1058 t1059
theorem t1041 : check excluded 20 7 94189 51 1 = false :=
  fork excluded 19 7 94189 51 1 t1042 t1052 t1056
theorem t1062 : check excluded 18 9 109051891 1453 1 = false :=
  fork excluded 17 9 109051891 1453 1 t1063 t1064 t1065
theorem t1061 : check excluded 19 8 425459 1453 1 = false :=
  fork excluded 18 8 425459 1453 1 t1062 t1066 t1067
theorem t1068 : check excluded 19 8 186285 3315 1 = false :=
  fork excluded 18 8 186285 3315 1 t1069 t1070 t1071
theorem t1060 : check excluded 20 7 3315 1453 1 = false :=
  fork excluded 19 7 3315 1453 1 t1061 t1068 t1072
theorem t1074 : check excluded 19 8 8385 1453 51 = false :=
  fork excluded 18 8 8385 1453 51 t1075 t1076 t1077
theorem t1078 : check excluded 19 8 186285 65 51 = false :=
  fork excluded 18 8 186285 65 51 t1079 t1080 t1081
theorem t1082 : check excluded 19 8 6579 65 1453 = false :=
  fork excluded 18 8 6579 65 1453 t1083 t1084 t1085
theorem t1073 : check excluded 20 7 65 1453 51 = false :=
  fork excluded 19 7 65 1453 51 t1074 t1078 t1082
theorem t1040 : check excluded 21 6 1453 51 1 = false :=
  fork excluded 20 6 1453 51 1 t1041 t1060 t1073
theorem t990 : check excluded 22 5 51 45 1 = false :=
  fork excluded 21 5 51 45 1 t991 t1040 t1086
theorem t1090 : check excluded 19 8 4701937 45 3 = false :=
  fork excluded 18 8 4701937 45 3 t1091 t1092 t1093
theorem t1095 : check excluded 19 8 387 36465 45 = false :=
  fork excluded 18 8 387 36465 45 t1096 t1097 t1098
theorem t1089 : check excluded 20 7 36465 45 3 = false :=
  fork excluded 19 7 36465 45 3 t1090 t1094 t1095
theorem t1100 : check excluded 19 8 376813 561 3 = false :=
  fork excluded 18 8 376813 561 3 t1101 t1102 t1103
theorem t1099 : check excluded 20 7 2925 561 3 = false :=
  fork excluded 19 7 2925 561 3 t1100 t1104 t1105
theorem t1107 : check excluded 19 8 25027 561 45 = false :=
  fork excluded 18 8 25027 561 45 t1108 t1109 t1110
theorem t1111 : check excluded 19 8 72369 195 45 = false :=
  fork excluded 18 8 72369 195 45 t1112 t1113 t1114
theorem t1115 : check excluded 19 8 5805 195 561 = false :=
  fork excluded 18 8 5805 195 561 t1116 t1117 t1118
theorem t1106 : check excluded 20 7 195 561 45 = false :=
  fork excluded 19 7 195 561 45 t1107 t1111 t1115
theorem t1088 : check excluded 21 6 561 45 3 = false :=
  fork excluded 20 6 561 45 3 t1089 t1099 t1106
theorem t1122 : check excluded 18 9 3087007725 17 3 = false :=
  fork excluded 17 9 3087007725 17 3 t1123 t1124 t1125
theorem t1121 : check excluded 19 8 12058605 17 3 = false :=
  fork excluded 18 8 12058605 17 3 t1122 t1126 t1127
theorem t1128 : check excluded 19 8 2193 94189 3 = false :=
  fork excluded 18 8 2193 94189 3 t1129 t1130 t1131
theorem t1132 : check excluded 19 8 387 94189 17 = false :=
  fork excluded 18 8 387 94189 17 t1133 t1134 t1135
theorem t1120 : check excluded 20 7 94189 17 3 = false :=
  fork excluded 19 7 94189 17 3 t1121 t1128 t1132
theorem t1137 : check excluded 19 8 142545 1453 3 = false :=
  fork excluded 18 8 142545 1453 3 t1138 t1139 t1140
theorem t1141 : check excluded 19 8 186285 1105 3 = false :=
  fork excluded 18 8 186285 1105 3 t1142 t1143 t1144
theorem t1136 : check excluded 20 7 1105 1453 3 = false :=
  fork excluded 19 7 1105 1453 3 t1137 t1141 t1145
theorem t1147 : check excluded 19 8 25027 1453 17 = false :=
  fork excluded 18 8 25027 1453 17 t1148 t1149 t1150
theorem t1152 : check excluded 18 9 47710125 195 17 = false :=
  fork excluded 17 9 47710125 195 17 t1153 t1154 t1155
theorem t1151 : check excluded 19 8 186285 195 17 = false :=
  fork excluded 18 8 186285 195 17 t1152 t1156 t1157
theorem t1146 : check excluded 20 7 195 1453 17 = false :=
  fork excluded 19 7 195 1453 17 t1147 t1151 t1158
theorem t1119 : check excluded 21 6 1453 17 3 = false :=
  fork excluded 20 6 1453 17 3 t1120 t1136 t1146
theorem t1161 : check excluded 19 8 817635 17 45 = false :=
  fork excluded 18 8 817635 17 45 t1162 t1163 t1164
theorem t1165 : check excluded 19 8 2193 6371 45 = false :=
  fork excluded 18 8 2193 6371 45 t1166 t1167 t1168
theorem t1169 : check excluded 19 8 5805 6371 17 = false :=
  fork excluded 18 8 5805 6371 17 t1170 t1171 t1172
theorem t1160 : check excluded 20 7 6371 17 45 = false :=
  fork excluded 19 7 6371 17 45 t1161 t1165 t1169
theorem t1174 : check excluded 19 8 142545 99 45 = false :=
  fork excluded 18 8 142545 99 45 t1175 t1176 t1177
theorem t1178 : check excluded 19 8 12771 1105 45 = false :=
  fork excluded 18 8 12771 1105 45 t1179 t1180 t1181
theorem t1182 : check excluded 19 8 5805 1105 99 = false :=
  fork excluded 18 8 5805 1105 99 t1183 t1184 t1185
theorem t1173 : check excluded 20 7 1105 99 45 = false :=
  fork excluded 19 7 1105 99 45 t1174 t1178 t1182
theorem t1187 : check excluded 19 8 376813 99 17 = false :=
  fork excluded 18 8 376813 99 17 t1188 t1189 t1190
theorem t1191 : check excluded 19 8 12771 2925 17 = false :=
  fork excluded 18 8 12771 2925 17 t1192 t1193 t1194
theorem t1195 : check excluded 19 8 2193 2925 99 = false :=
  fork excluded 18 8 2193 2925 99 t1196 t1197 t1198
theorem t1186 : check excluded 20 7 2925 99 17 = false :=
  fork excluded 19 7 2925 99 17 t1187 t1191 t1195
theorem t1159 : check excluded 21 6 99 17 45 = false :=
  fork excluded 20 6 99 17 45 t1160 t1173 t1186
theorem t1087 : check excluded 22 5 17 45 3 = false :=
  fork excluded 21 5 17 45 3 t1088 t1119 t1159
theorem t835 : check excluded 23 4 45 3 1 = false :=
  fork excluded 22 4 45 3 1 t836 t990 t1087
theorem t1205 : check excluded 17 10 15393162788859 5 1 = false :=
  fork excluded 16 10 15393162788859 5 1 t1206 t1207 t1208
theorem t1210 : check excluded 17 10 513 30064771067 5 = false :=
  fork excluded 16 10 513 30064771067 5 t1211 t1212 t1213
theorem t1204 : check excluded 18 9 30064771067 5 1 = false :=
  fork excluded 17 9 30064771067 5 1 t1205 t1209 t1210
theorem t1214 : check excluded 18 9 1285 117440507 1 = false :=
  fork excluded 17 9 1285 117440507 1 t1215 t1216 t1217
theorem t1220 : check excluded 17 10 60129542139 257 5 = false :=
  fork excluded 16 10 60129542139 257 5 t1221 t1222 t1223
theorem t1218 : check excluded 18 9 257 117440507 5 = false :=
  fork excluded 17 9 257 117440507 5 t1219 t1220 t1224
theorem t1203 : check excluded 19 8 117440507 5 1 = false :=
  fork excluded 18 8 117440507 5 1 t1204 t1214 t1218
theorem t1228 : check excluded 17 10 120259084283 645 1 = false :=
  fork excluded 16 10 120259084283 645 1 t1229 t1230 t1231
theorem t1227 : check excluded 18 9 234881019 645 1 = false :=
  fork excluded 17 9 234881019 645 1 t1228 t1232 t1233
theorem t1225 : check excluded 19 8 645 917499 1 = false :=
  fork excluded 18 8 645 917499 1 t1226 t1227 t1234
theorem t1236 : check excluded 18 9 33153 917499 5 = false :=
  fork excluded 17 9 33153 917499 5 t1237 t1238 t1239
theorem t1240 : check excluded 18 9 234881019 129 5 = false :=
  fork excluded 17 9 234881019 129 5 t1241 t1242 t1243
theorem t1235 : check excluded 19 8 129 917499 5 = false :=
  fork excluded 18 8 129 917499 5 t1236 t1240 t1244
theorem t1202 : check excluded 20 7 917499 5 1 = false :=
  fork excluded 19 7 917499 5 1 t1203 t1225 t1235
theorem t1246 : check excluded 19 8 41925 14331 1 = false :=
  fork excluded 18 8 41925 14331 1 t1247 t1248 t1249
theorem t1251 : check excluded 18 9 469762043 325 1 = false :=
  fork excluded 17 9 469762043 325 1 t1252 t1253 t1254
theorem t1255 : check excluded 18 9 83269 1835003 1 = false :=
  fork excluded 17 9 83269 1835003 1 t1256 t1257 t1258
theorem t1250 : check excluded 19 8 1835003 325 1 = false :=
  fork excluded 18 8 1835003 325 1 t1251 t1255 t1259
theorem t1260 : check excluded 19 8 129 325 14331 = false :=
  fork excluded 18 8 129 325 14331 t1261 t1262 t1263
theorem t1245 : check excluded 20 7 325 14331 1 = false :=
  fork excluded 19 7 325 14331 1 t1246 t1250 t1260
theorem t1265 : check excluded 19 8 8385 14331 5 = false :=
  fork excluded 18 8 8385 14331 5 t1266 t1267 t1268
theorem t1270 : check excluded 18 9 469762043 65 5 = false :=
  fork excluded 17 9 469762043 65 5 t1271 t1272 t1273
theorem t1274 : check excluded 18 9 16705 1835003 5 = false :=
  fork excluded 17 9 16705 1835003 5 t1275 t1276 t1277
theorem t1269 : check excluded 19 8 1835003 65 5 = false :=
  fork excluded 18 8 1835003 65 5 t1270 t1274 t1278
theorem t1279 : check excluded 19 8 645 65 14331 = false :=
  fork excluded 18 8 645 65 14331 t1280 t1281 t1282
theorem t1264 : check excluded 20 7 65 14331 5 = false :=
  fork excluded 19 7 65 14331 5 t1265 t1269 t1279
theorem t1201 : check excluded 21 6 14331 5 1 = false :=
  fork excluded 20 6 14331 5 1 t1202 t1245 t1264
theorem t1286 : check excluded 18 9 352321509 443 1 = false :=
  fork excluded 17 9 352321509 443 1 t1287 t1288 t1289
theorem t1285 : check excluded 19 8 1375205 443 1 = false :=
  fork excluded 18 8 1375205 443 1 t1286 t1290 t1291
theorem t1293 : check excluded 18 9 14548923 10725 1 = false :=
  fork excluded 17 9 14548923 10725 1 t1294 t1295 t1296
theorem t1292 : check excluded 19 8 56763 10725 1 = false :=
  fork excluded 18 8 56763 10725 1 t1293 t1297 t1298
theorem t1284 : check excluded 20 7 10725 443 1 = false :=
  fork excluded 19 7 10725 443 1 t1285 t1292 t1299
theorem t1302 : check excluded 18 9 939524091 165 1 = false :=
  fork excluded 17 9 939524091 165 1 t1303 t1304 t1305
theorem t1301 : check excluded 19 8 3670011 165 1 = false :=
  fork excluded 18 8 3670011 165 1 t1302 t1306 t1307
theorem t1308 : check excluded 19 8 21157 28667 1 = false :=
  fork excluded 18 8 21157 28667 1 t1309 t1310 t1311
theorem t1300 : check excluded 20 7 28667 165 1 = false :=
  fork excluded 19 7 28667 165 1 t1301 t1308 t1312
theorem t1315 : check excluded 19 8 21157 65 443 = false :=
  fork excluded 18 8 21157 65 443 t1316 t1317 t1318
theorem t1320 : check excluded 18 9 14548923 65 165 = false :=
  fork excluded 17 9 14548923 65 165 t1321 t1322 t1323
theorem t1319 : check excluded 19 8 56763 65 165 = false :=
  fork excluded 18 8 56763 65 165 t1320 t1324 t1325
theorem t1313 : check excluded 20 7 65 165 443 = false :=
  fork excluded 19 7 65 165 443 t1314 t1315 t1319
theorem t1283 : check excluded 21 6 165 443 1 = false :=
  fork excluded 20 6 165 443 1 t1284 t1300 t1313
theorem t1328 : check excluded 19 8 276705 443 5 = false :=
  fork excluded 18 8 276705 443 5 t1329 t1330 t1331
theorem t1332 : check excluded 19 8 56763 2145 5 = false :=
  fork excluded 18 8 56763 2145 5 t1333 t1334 t1335
theorem t1338 : check excluded 18 9 551265 645 443 = false :=
  fork excluded 17 9 551265 645 443 t1339 t1340 t1341
theorem t1336 : check excluded 19 8 645 2145 443 = false :=
  fork excluded 18 8 645 2145 443 t1337 t1338 t1342
theorem t1327 : check excluded 20 7 2145 443 5 = false :=
  fork excluded 19 7 2145 443 5 t1328 t1332 t1336
theorem t1345 : check excluded 18 9 939524091 33 5 = false :=
  fork excluded 17 9 939524091 33 5 t1346 t1347 t1348
theorem t1344 : check excluded 19 8 3670011 33 5 = false :=
  fork excluded 18 8 3670011 33 5 t1345 t1349 t1350
theorem t1351 : check excluded 19 8 4257 28667 5 = false :=
  fork excluded 18 8 4257 28667 5 t1352 t1353 t1354
theorem t1355 : check excluded 19 8 645 28667 33 = false :=
  fork excluded 18 8 645 28667 33 t1356 t1357 t1358
theorem t1343 : check excluded 20 7 28667 33 5 = false :=
  fork excluded 19 7 28667 33 5 t1344 t1351 t1355
theorem t1360 : check excluded 19 8 41925 33 443 = false :=
  fork excluded 18 8 41925 33 443 t1361 t1362 t1363
theorem t1364 : check excluded 19 8 4257 325 443 = false :=
  fork excluded 18 8 4257 325 443 t1365 t1366 t1367
theorem t1369 : check excluded 18 9 14548923 325 33 = false :=
  fork excluded 17 9 14548923 325 33 t1370 t1371 t1372
theorem t1368 : check excluded 19 8 56763 325 33 = false :=
  fork excluded 18 8 56763 325 33 t1369 t1373 t1374
theorem t1359 : check excluded 20 7 325 33 443 = false :=
  fork excluded 19 7 325 33 443 t1360 t1364 t1368
theorem t1326 : check excluded 21 6 33 443 5 = false :=
  fork excluded 20 6 33 443 5 t1327 t1343 t1359
theorem t1200 : check excluded 22 5 443 5 1 = false :=
  fork excluded 21 5 443 5 1 t1201 t1283 t1326
theorem t1379 : check excluded 18 9 5905580021 27 1 = false :=
  fork excluded 17 9 5905580021 27 1 t1380 t1381 t1382
theorem t1378 : check excluded 19 8 23068661 27 1 = false :=
  fork excluded 18 8 23068661 27 1 t1379 t1383 t1384
theorem t1385 : check excluded 19 8 3483 180213 1 = false :=
  fork excluded 18 8 3483 180213 1 t1386 t1387 t1388
theorem t1389 : check excluded 19 8 129 180213 27 = false :=
  fork excluded 18 8 129 180213 27 t1390 t1391 t1392
theorem t1377 : check excluded 20 7 180213 27 1 = false :=
  fork excluded 19 7 180213 27 1 t1378 t1385 t1389
theorem t1394 : check excluded 19 8 225243 2805 1 = false :=
  fork excluded 18 8 225243 2805 1 t1395 t1396 t1397
theorem t1398 : check excluded 19 8 359157 1755 1 = false :=
  fork excluded 18 8 359157 1755 1 t1399 t1400 t1401
theorem t1393 : check excluded 20 7 1755 2805 1 = false :=
  fork excluded 19 7 1755 2805 1 t1394 t1398 t1402
theorem t1404 : check excluded 19 8 8385 2805 27 = false :=
  fork excluded 18 8 8385 2805 27 t1405 t1406 t1407
theorem t1408 : check excluded 19 8 359157 65 27 = false :=
  fork excluded 18 8 359157 65 27 t1409 t1410 t1411
theorem t1412 : check excluded 19 8 3483 65 2805 = false :=
  fork excluded 18 8 3483 65 2805 t1413 t1414 t1415
theorem t1403 : check excluded 20 7 65 2805 27 = false :=
  fork excluded 19 7 65 2805 27 t1404 t1408 t1412
theorem t1376 : check excluded 21 6 2805 27 1 = false :=
  fork excluded 20 6 2805 27 1 t1377 t1393 t1403
theorem t1419 : check excluded 18 9 1879048187 85 1 = false :=
  fork excluded 17 9 1879048187 85 1 t1420 t1421 t1422
theorem t1418 : check excluded 19 8 7340027 85 1 = false :=
  fork excluded 18 8 7340027 85 1 t1419 t1423 t1424
theorem t1425 : check excluded 19 8 10965 57339 1 = false :=
  fork excluded 18 8 10965 57339 1 t1426 t1427 t1428
theorem t1429 : check excluded 19 8 129 57339 85 = false :=
  fork excluded 18 8 129 57339 85 t1430 t1431 t1432
theorem t1417 : check excluded 20 7 57339 85 1 = false :=
  fork excluded 19 7 57339 85 1 t1418 t1425 t1429
theorem t1434 : check excluded 19 8 704469 891 1 = false :=
  fork excluded 18 8 704469 891 1 t1435 t1436 t1437
theorem t1438 : check excluded 19 8 114683 5461 1 = false :=
  fork excluded 18 8 114683 5461 1 t1439 t1440 t1441
theorem t1444 : check excluded 18 9 1398101 129 891 = false :=
  fork excluded 17 9 1398101 129 891 t1445 t1446 t1447
theorem t1442 : check excluded 19 8 129 5461 891 = false :=
  fork excluded 18 8 129 5461 891 t1443 t1444 t1448
theorem t1433 : check excluded 20 7 5461 891 1 = false :=
  fork excluded 19 7 5461 891 1 t1434 t1438 t1442
theorem t1416 : check excluded 21 6 891 85 1 = false :=
  fork excluded 20 6 891 85 1 t1417 t1433 t1449
theorem t1452 : check excluded 19 8 276705 85 27 = false :=
  fork excluded 18 8 276705 85 27 t1453 t1454 t1455
theorem t1456 : check excluded 19 8 10965 2145 27 = false :=
  fork excluded 18 8 10965 2145 27 t1457 t1458 t1459
theorem t1460 : check excluded 19 8 3483 2145 85 = false :=
  fork excluded 18 8 3483 2145 85 t1461 t1462 t1463
theorem t1451 : check excluded 20 7 2145 85 27 = false :=
  fork excluded 19 7 2145 85 27 t1452 t1456 t1460
theorem t1465 : check excluded 19 8 704469 33 27 = false :=
  fork excluded 18 8 704469 33 27 t1466 t1467 t1468
theorem t1469 : check excluded 19 8 4257 5461 27 = false :=
  fork excluded 18 8 4257 5461 27 t1470 t1471 t1472
theorem t1473 : check excluded 19 8 3483 5461 33 = false :=
  fork excluded 18 8 3483 5461 33 t1474 t1475 t1476
theorem t1464 : check excluded 20 7 5461 33 27 = false :=
  fork excluded 19 7 5461 33 27 t1465 t1469 t1473
theorem t1478 : check excluded 19 8 225243 33 85 = false :=
  fork excluded 18 8 225243 33 85 t1479 t1480 t1481
theorem t1483 : check excluded 18 9 1094049 1755 85 = false :=
  fork excluded 17 9 1094049 1755 85 t1484 t1485 t1486
theorem t1482 : check excluded 19 8 4257 1755 85 = false :=
  fork excluded 18 8 4257 1755 85 t1483 t1487 t1488
theorem t1489 : check excluded 19 8 10965 1755 33 = false :=
  fork excluded 18 8 10965 1755 33 t1490 t1491 t1492
theorem t1477 : check excluded 20 7 1755 33 85 = false :=
  fork excluded 19 7 1755 33 85 t1478 t1482 t1489
theorem t1450 : check excluded 21 6 33 85 27 = false :=
  fork excluded 20 6 33 85 27 t1451 t1464 t1477
theorem t1375 : check excluded 22 5 85 27 1 = false :=
  fork excluded 21 5 85 27 1 t1376 t1416 t1450
theorem t1496 : check excluded 19 8 4701937 27 5 = false :=
  fork excluded 18 8 4701937 27 5 t1497 t1498 t1499
theorem t1501 : check excluded 19 8 645 36465 27 = false :=
  fork excluded 18 8 645 36465 27 t1502 t1503 t1504
theorem t1495 : check excluded 20 7 36465 27 5 = false :=
  fork excluded 19 7 36465 27 5 t1496 t1500 t1501
theorem t1506 : check excluded 19 8 225243 561 5 = false :=
  fork excluded 18 8 225243 561 5 t1507 t1508 t1509
theorem t1510 : check excluded 19 8 72369 1755 5 = false :=
  fork excluded 18 8 72369 1755 5 t1511 t1512 t1513
theorem t1505 : check excluded 20 7 1755 561 5 = false :=
  fork excluded 19 7 1755 561 5 t1506 t1510 t1514
theorem t1516 : check excluded 19 8 41925 561 27 = false :=
  fork excluded 18 8 41925 561 27 t1517 t1518 t1519
theorem t1520 : check excluded 19 8 72369 325 27 = false :=
  fork excluded 18 8 72369 325 27 t1521 t1522 t1523
theorem t1524 : check excluded 19 8 3483 325 561 = false :=
  fork excluded 18 8 3483 325 561 t1525 t1526 t1527
theorem t1515 : check excluded 20 7 325 561 27 = false :=
  fork excluded 19 7 325 561 27 t1516 t1520 t1524
theorem t1494 : check excluded 21 6 561 27 5 = false :=
  fork excluded 20 6 561 27 5 t1495 t1505 t1515
theorem t1531 : check excluded 18 9 1879048187 17 5 = false :=
  fork excluded 17 9 1879048187 17 5 t1532 t1533 t1534
theorem t1530 : check excluded 19 8 7340027 17 5 = false :=
  fork excluded 18 8 7340027 17 5 t1531 t1535 t1536
theorem t1537 : check excluded 19 8 2193 57339 5 = false :=
  fork excluded 18 8 2193 57339 5 t1538 t1539 t1540
theorem t1541 : check excluded 19 8 645 57339 17 = false :=
  fork excluded 18 8 645 57339 17 t1542 t1543 t1544
theorem t1529 : check excluded 20 7 57339 17 5 = false :=
  fork excluded 19 7 57339 17 5 t1530 t1537 t1541
theorem t1546 : check excluded 19 8 142545 891 5 = false :=
  fork excluded 18 8 142545 891 5 t1547 t1548 t1549
theorem t1550 : check excluded 19 8 114683 1105 5 = false :=
  fork excluded 18 8 114683 1105 5 t1551 t1552 t1553
theorem t1554 : check excluded 19 8 645 1105 891 = false :=
  fork excluded 18 8 645 1105 891 t1555 t1556 t1557
theorem t1545 : check excluded 20 7 1105 891 5 = false :=
  fork excluded 19 7 1105 891 5 t1546 t1550 t1554
theorem t1559 : check excluded 19 8 41925 891 17 = false :=
  fork excluded 18 8 41925 891 17 t1560 t1561 t1562
theorem t1563 : check excluded 19 8 114683 325 17 = false :=
  fork excluded 18 8 114683 325 17 t1564 t1565 t1566
theorem t1567 : check excluded 19 8 2193 325 891 = false :=
  fork excluded 18 8 2193 325 891 t1568 t1569 t1570
theorem t1558 : check excluded 20 7 325 891 17 = false :=
  fork excluded 19 7 325 891 17 t1559 t1563 t1567
theorem t1528 : check excluded 21 6 891 17 5 = false :=
  fork excluded 20 6 891 17 5 t1529 t1545 t1558
theorem t1573 : check excluded 19 8 1375205 17 27 = false :=
  fork excluded 18 8 1375205 17 27 t1574 t1575 t1576
theorem t1577 : check excluded 19 8 2193 10725 27 = false :=
  fork excluded 18 8 2193 10725 27 t1578 t1579 t1580
theorem t1581 : check excluded 19 8 3483 10725 17 = false :=
  fork excluded 18 8 3483 10725 17 t1582 t1583 t1584
theorem t1572 : check excluded 20 7 10725 17 27 = false :=
  fork excluded 19 7 10725 17 27 t1573 t1577 t1581
theorem t1586 : check excluded 19 8 142545 165 27 = false :=
  fork excluded 18 8 142545 165 27 t1587 t1588 t1589
theorem t1590 : check excluded 19 8 21157 1105 27 = false :=
  fork excluded 18 8 21157 1105 27 t1591 t1592 t1593
theorem t1594 : check excluded 19 8 3483 1105 165 = false :=
  fork excluded 18 8 3483 1105 165 t1595 t1596 t1597
theorem t1585 : check excluded 20 7 1105 165 27 = false :=
  fork excluded 19 7 1105 165 27 t1586 t1590 t1594
theorem t1599 : check excluded 19 8 225243 165 17 = false :=
  fork excluded 18 8 225243 165 17 t1600 t1601 t1602
theorem t1603 : check excluded 19 8 21157 1755 17 = false :=
  fork excluded 18 8 21157 1755 17 t1604 t1605 t1606
theorem t1598 : check excluded 20 7 1755 165 17 = false :=
  fork excluded 19 7 1755 165 17 t1599 t1603 t1607
theorem t1571 : check excluded 21 6 165 17 27 = false :=
  fork excluded 20 6 165 17 27 t1572 t1585 t1598
theorem t1493 : check excluded 22 5 17 27 5 = false :=
  fork excluded 21 5 17 27 5 t1494 t1528 t1571
theorem t1199 : check excluded 23 4 27 5 1 = false :=
  fork excluded 22 4 27 5 1 t1200 t1375 t1493
theorem t1613 : check excluded 18 9 10737418233 5 3 = false :=
  fork excluded 17 9 10737418233 5 3 t1614 t1615 t1616
theorem t1612 : check excluded 19 8 41943033 5 3 = false :=
  fork excluded 18 8 41943033 5 3 t1613 t1617 t1618
theorem t1619 : check excluded 19 8 645 327673 3 = false :=
  fork excluded 18 8 645 327673 3 t1620 t1621 t1622
theorem t1623 : check excluded 19 8 387 327673 5 = false :=
  fork excluded 18 8 387 327673 5 t1624 t1625 t1626
theorem t1611 : check excluded 20 7 327673 5 3 = false :=
  fork excluded 19 7 327673 5 3 t1612 t1619 t1623
theorem t1628 : check excluded 19 8 41925 5049 3 = false :=
  fork excluded 18 8 41925 5049 3 t1629 t1630 t1631
theorem t1633 : check excluded 18 9 165674937 325 3 = false :=
  fork excluded 17 9 165674937 325 3 t1634 t1635 t1636
theorem t1632 : check excluded 19 8 647097 325 3 = false :=
  fork excluded 18 8 647097 325 3 t1633 t1637 t1638
theorem t1627 : check excluded 20 7 325 5049 3 = false :=
  fork excluded 19 7 325 5049 3 t1628 t1632 t1639
theorem t1641 : check excluded 19 8 25027 5049 5 = false :=
  fork excluded 18 8 25027 5049 5 t1642 t1643 t1644
theorem t1645 : check excluded 19 8 647097 195 5 = false :=
  fork excluded 18 8 647097 195 5 t1646 t1647 t1648
theorem t1640 : check excluded 20 7 195 5049 5 = false :=
  fork excluded 19 7 195 5049 5 t1641 t1645 t1649
theorem t1610 : check excluded 21 6 5049 5 3 = false :=
  fork excluded 20 6 5049 5 3 t1611 t1627 t1640
theorem t1653 : check excluded 18 9 352321509 153 3 = false :=
  fork excluded 17 9 352321509 153 3 t1654 t1655 t1656
theorem t1652 : check excluded 19 8 1375205 153 3 = false :=
  fork excluded 18 8 1375205 153 3 t1653 t1657 t1658
theorem t1659 : check excluded 19 8 19609 10725 3 = false :=
  fork excluded 18 8 19609 10725 3 t1660 t1661 t1662
theorem t1651 : check excluded 20 7 10725 153 3 = false :=
  fork excluded 19 7 10725 153 3 t1652 t1659 t1663
theorem t1665 : check excluded 19 8 1273561 165 3 = false :=
  fork excluded 18 8 1273561 165 3 t1666 t1667 t1668
theorem t1664 : check excluded 20 7 9945 165 3 = false :=
  fork excluded 19 7 9945 165 3 t1665 t1669 t1670
theorem t1650 : check excluded 21 6 165 153 3 = false :=
  fork excluded 20 6 165 153 3 t1651 t1664 t1671
theorem t1675 : check excluded 18 9 209583075 153 5 = false :=
  fork excluded 17 9 209583075 153 5 t1676 t1677 t1678
theorem t1674 : check excluded 19 8 817635 153 5 = false :=
  fork excluded 18 8 817635 153 5 t1675 t1679 t1680
theorem t1673 : check excluded 20 7 6371 153 5 = false :=
  fork excluded 19 7 6371 153 5 t1674 t1681 t1682
theorem t1684 : check excluded 19 8 1273561 99 5 = false :=
  fork excluded 18 8 1273561 99 5 t1685 t1686 t1687
theorem t1688 : check excluded 19 8 12771 9945 5 = false :=
  fork excluded 18 8 12771 9945 5 t1689 t1690 t1691
theorem t1692 : check excluded 19 8 645 9945 99 = false :=
  fork excluded 18 8 645 9945 99 t1693 t1694 t1695
theorem t1683 : check excluded 20 7 9945 99 5 = false :=
  fork excluded 19 7 9945 99 5 t1684 t1688 t1692
theorem t1697 : check excluded 19 8 41925 99 153 = false :=
  fork excluded 18 8 41925 99 153 t1698 t1699 t1700
theorem t1701 : check excluded 19 8 12771 325 153 = false :=
  fork excluded 18 8 12771 325 153 t1702 t1703 t1704
theorem t1705 : check excluded 19 8 19609 325 99 = false :=
  fork excluded 18 8 19609 325 99 t1706 t1707 t1708
theorem t1696 : check excluded 20 7 325 99 153 = false :=
  fork excluded 19 7 325 99 153 t1697 t1701 t1705
theorem t1672 : check excluded 21 6 99 153 5 = false :=
  fork excluded 20 6 99 153 5 t1673 t1683 t1696
theorem t1609 : check excluded 22 5 153 5 3 = false :=
  fork excluded 21 5 153 5 3 t1610 t1650 t1672
theorem t1713 : check excluded 18 9 5905580021 9 3 = false :=
  fork excluded 17 9 5905580021 9 3 t1714 t1715 t1716
theorem t1712 : check excluded 19 8 23068661 9 3 = false :=
  fork excluded 18 8 23068661 9 3 t1713 t1717 t1718
theorem t1719 : check excluded 19 8 1161 180213 3 = false :=
  fork excluded 18 8 1161 180213 3 t1720 t1721 t1722
theorem t1723 : check excluded 19 8 387 180213 9 = false :=
  fork excluded 18 8 387 180213 9 t1724 t1725 t1726
theorem t1711 : check excluded 20 7 180213 9 3 = false :=
  fork excluded 19 7 180213 9 3 t1712 t1719 t1723
theorem t1729 : check excluded 19 8 359157 585 3 = false :=
  fork excluded 18 8 359157 585 3 t1730 t1731 t1732
theorem t1733 : check excluded 19 8 387 585 2805 = false :=
  fork excluded 18 8 387 585 2805 t1734 t1735 t1736
theorem t1727 : check excluded 20 7 585 2805 3 = false :=
  fork excluded 19 7 585 2805 3 t1728 t1729 t1733
theorem t1738 : check excluded 19 8 25027 2805 9 = false :=
  fork excluded 18 8 25027 2805 9 t1739 t1740 t1741
theorem t1742 : check excluded 19 8 359157 195 9 = false :=
  fork excluded 18 8 359157 195 9 t1743 t1744 t1745
theorem t1737 : check excluded 20 7 195 2805 9 = false :=
  fork excluded 19 7 195 2805 9 t1738 t1742 t1746
theorem t1710 : check excluded 21 6 2805 9 3 = false :=
  fork excluded 20 6 2805 9 3 t1711 t1727 t1737
theorem t1749 : check excluded 19 8 2490345 85 3 = false :=
  fork excluded 18 8 2490345 85 3 t1750 t1751 t1752
theorem t1754 : check excluded 19 8 387 19305 85 = false :=
  fork excluded 18 8 387 19305 85 t1755 t1756 t1757
theorem t1748 : check excluded 20 7 19305 85 3 = false :=
  fork excluded 19 7 19305 85 3 t1749 t1753 t1754
theorem t1760 : check excluded 18 9 180355029 297 3 = false :=
  fork excluded 17 9 180355029 297 3 t1761 t1762 t1763
theorem t1759 : check excluded 19 8 704469 297 3 = false :=
  fork excluded 18 8 704469 297 3 t1760 t1764 t1765
theorem t1758 : check excluded 20 7 5461 297 3 = false :=
  fork excluded 19 7 5461 297 3 t1759 t1766 t1767
theorem t1769 : check excluded 19 8 25027 297 85 = false :=
  fork excluded 18 8 25027 297 85 t1770 t1771 t1772
theorem t1773 : check excluded 19 8 38313 195 85 = false :=
  fork excluded 18 8 38313 195 85 t1774 t1775 t1776
theorem t1777 : check excluded 19 8 10965 195 297 = false :=
  fork excluded 18 8 10965 195 297 t1778 t1779 t1780
theorem t1768 : check excluded 20 7 195 297 85 = false :=
  fork excluded 19 7 195 297 85 t1769 t1773 t1777
theorem t1747 : check excluded 21 6 297 85 3 = false :=
  fork excluded 20 6 297 85 3 t1748 t1758 t1768
theorem t1783 : check excluded 19 8 817635 85 9 = false :=
  fork excluded 18 8 817635 85 9 t1784 t1785 t1786
theorem t1788 : check excluded 19 8 1161 6371 85 = false :=
  fork excluded 18 8 1161 6371 85 t1789 t1790 t1791
theorem t1782 : check excluded 20 7 6371 85 9 = false :=
  fork excluded 19 7 6371 85 9 t1783 t1787 t1788
theorem t1793 : check excluded 19 8 704469 99 9 = false :=
  fork excluded 18 8 704469 99 9 t1794 t1795 t1796
theorem t1798 : check excluded 19 8 1161 5461 99 = false :=
  fork excluded 18 8 1161 5461 99 t1799 t1800 t1801
theorem t1792 : check excluded 20 7 5461 99 9 = false :=
  fork excluded 19 7 5461 99 9 t1793 t1797 t1798
theorem t1781 : check excluded 21 6 99 85 9 = false :=
  fork excluded 20 6 99 85 9 t1782 t1792 t1802
theorem t1709 : check excluded 22 5 85 9 3 = false :=
  fork excluded 21 5 85 9 3 t1710 t1747 t1781
theorem t1807 : check excluded 18 9 3489660915 9 5 = false :=
  fork excluded 17 9 3489660915 9 5 t1808 t1809 t1810
theorem t1806 : check excluded 19 8 13631475 9 5 = false :=
  fork excluded 18 8 13631475 9 5 t1807 t1811 t1812
theorem t1813 : check excluded 19 8 1161 106227 5 = false :=
  fork excluded 18 8 1161 106227 5 t1814 t1815 t1816
theorem t1817 : check excluded 19 8 645 106227 9 = false :=
  fork excluded 18 8 645 106227 9 t1818 t1819 t1820
theorem t1805 : check excluded 20 7 106227 9 5 = false :=
  fork excluded 19 7 106227 9 5 t1806 t1813 t1817
theorem t1823 : check excluded 19 8 212979 585 5 = false :=
  fork excluded 18 8 212979 585 5 t1824 t1825 t1826
theorem t1821 : check excluded 20 7 585 1651 5 = false :=
  fork excluded 19 7 585 1651 5 t1822 t1823 t1827
theorem t1829 : check excluded 19 8 41925 1651 9 = false :=
  fork excluded 18 8 41925 1651 9 t1830 t1831 t1832
theorem t1833 : check excluded 19 8 212979 325 9 = false :=
  fork excluded 18 8 212979 325 9 t1834 t1835 t1836
theorem t1837 : check excluded 19 8 1161 325 1651 = false :=
  fork excluded 18 8 1161 325 1651 t1838 t1839 t1840
theorem t1828 : check excluded 20 7 325 1651 9 = false :=
  fork excluded 19 7 325 1651 9 t1829 t1833 t1837
theorem t1804 : check excluded 21 6 1651 9 5 = false :=
  fork excluded 20 6 1651 9 5 t1805 t1821 t1828
theorem t1843 : check excluded 19 8 2490345 51 5 = false :=
  fork excluded 18 8 2490345 51 5 t1844 t1845 t1846
theorem t1848 : check excluded 19 8 645 19305 51 = false :=
  fork excluded 18 8 645 19305 51 t1849 t1850 t1851
theorem t1842 : check excluded 20 7 19305 51 5 = false :=
  fork excluded 19 7 19305 51 5 t1843 t1847 t1848
theorem t1854 : check excluded 18 9 109051891 297 5 = false :=
  fork excluded 17 9 109051891 297 5 t1855 t1856 t1857
theorem t1853 : check excluded 19 8 425459 297 5 = false :=
  fork excluded 18 8 425459 297 5 t1854 t1858 t1859
theorem t1861 : check excluded 19 8 645 3315 297 = false :=
  fork excluded 18 8 645 3315 297 t1862 t1863 t1864
theorem t1852 : check excluded 20 7 3315 297 5 = false :=
  fork excluded 19 7 3315 297 5 t1853 t1860 t1861
theorem t1866 : check excluded 19 8 41925 297 51 = false :=
  fork excluded 18 8 41925 297 51 t1867 t1868 t1869
theorem t1870 : check excluded 19 8 38313 325 51 = false :=
  fork excluded 18 8 38313 325 51 t1871 t1872 t1873
theorem t1865 : check excluded 20 7 325 297 51 = false :=
  fork excluded 19 7 325 297 51 t1866 t1870 t1874
theorem t1841 : check excluded 21 6 297 51 5 = false :=
  fork excluded 20 6 297 51 5 t1842 t1852 t1865
theorem t1877 : check excluded 19 8 1375205 51 9 = false :=
  fork excluded 18 8 1375205 51 9 t1878 t1879 t1880
theorem t1881 : check excluded 19 8 6579 10725 9 = false :=
  fork excluded 18 8 6579 10725 9 t1882 t1883 t1884
theorem t1885 : check excluded 19 8 1161 10725 51 = false :=
  fork excluded 18 8 1161 10725 51 t1886 t1887 t1888
theorem t1876 : check excluded 20 7 10725 51 9 = false :=
  fork excluded 19 7 10725 51 9 t1877 t1881 t1885
theorem t1890 : check excluded 19 8 425459 165 9 = false :=
  fork excluded 18 8 425459 165 9 t1891 t1892 t1893
theorem t1894 : check excluded 19 8 21157 3315 9 = false :=
  fork excluded 18 8 21157 3315 9 t1895 t1896 t1897
theorem t1889 : check excluded 20 7 3315 165 9 = false :=
  fork excluded 19 7 3315 165 9 t1890 t1894 t1898
theorem t1900 : check excluded 19 8 75465 165 51 = false :=
  fork excluded 18 8 75465 165 51 t1901 t1902 t1903
theorem t1904 : check excluded 19 8 21157 585 51 = false :=
  fork excluded 18 8 21157 585 51 t1905 t1906 t1907
theorem t1908 : check excluded 19 8 6579 585 165 = false :=
  fork excluded 18 8 6579 585 165 t1909 t1910 t1911
theorem t1899 : check excluded 20 7 585 165 51 = false :=
  fork excluded 19 7 585 165 51 t1900 t1904 t1908
theorem t1875 : check excluded 21 6 165 51 9 = false :=
  fork excluded 20 6 165 51 9 t1876 t1889 t1899
theorem t1803 : check excluded 22 5 51 9 5 = false :=
  fork excluded 21 5 51 9 5 t1804 t1841 t1875
theorem t1608 : check excluded 23 4 9 5 3 = false :=
  fork excluded 22 4 9 5 3 t1609 t1709 t1803
theorem t834 : check excluded 24 3 5 3 1 = false :=
  fork excluded 23 3 5 3 1 t835 t1199 t1608
theorem t1 : check excluded 25 2 3 1 1 = false :=
  fork excluded 24 2 3 1 1 t2 t834 t834
theorem t0 : check excluded 26 1 1 1 1 = false :=
  fork excluded 25 1 1 1 1 t1 t1 t1
end MO386588

namespace MO386588

theorem table {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 100) : Exact n (value n) :=
  tableOf t0 lo hi

theorem firstFour : Exact 42 4 ∧ ∀ m, 2 ≤ m → m < 42 → Possible m 3 :=
  firstFourOf t0

theorem exact43 : Exact 43 3 := table (n := 43) (by decide) (by decide)
theorem exact47 : Exact 47 3 := table (n := 47) (by decide) (by decide)
theorem exact100 : Exact 100 4 := table (n := 100) (by decide) (by decide)
end MO386588

theorem OMA.solution : type_of% @OMA.S_mo_386588_two_colour.main := by
  refine ⟨MO386588.Binary.toBool (MO386588.upperBound (n := 11) (by decide) (by decide)),
    MO386588.Binary.one_color_fails _ rfl,
    fun _ hn c => MO386588.Binary.hit_excludes (MO386588.Binary.upper hn c), ?_⟩
  intro n lo hi
  exact MO386588.table lo hi
