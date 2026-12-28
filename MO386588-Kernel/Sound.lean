import Core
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
