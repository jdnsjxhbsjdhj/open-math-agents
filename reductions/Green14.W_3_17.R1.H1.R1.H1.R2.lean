import OMAReductions.R_Green14_W_3_17_R1_H1_R1
import Mathlib

-- Reduction Green14.W_3_17.R1.H1.R1.H1.R2 of step Green14.W_3_17.R1.H1.R1.H1
-- Credit: @winsid96

namespace OMA.R_Green14_W_3_17_R1_H1_R1_H1_R2

open Finset

/-!
# Minimal sets of red points and sharp short progressions

Tanbir Ahmed proved the mixed van der Waerden number is 279 in
Integers 10 (2010), A32, by a distributed computation. Here we narrow
one part of the upper bound. In a counterexample, thin the reds while
retaining 275 and 277 and hitting every 17-term progression. Every
other remaining red has a progression in which it is the only red.

A verified search proves a sharp independent obstruction: every
93-term progression has at least seven reds, and every 84-term
progression has at least six. We split according to whether the first
bound is attained. The two 93-cell blocks and one 84-cell block in
[0,270), followed by the two mandatory reds, give lower bounds 22
and 24 in the respective branches.
-/

/-- A sparse progression realizes the local minimum of seven reds. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S ⊆ range 278 →
    275 ∈ S → 277 ∈ S → 276 ∉ S → 272 ∉ S →
    (∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ S, i < z → i+z ≠ 2*j) →
    (∀ i ∈ S, ∀ j ∈ S, i+278 ≠ 2*j) →
    (∀ a d : ℕ, 0 < d → a+16*d < 278 → ∃ t : ℕ, t < 17 ∧ a+t*d ∈ S) →
    (∀ x ∈ S, x ≠ 275 → x ≠ 277 →
      ∃ a d : ℕ, 0 < d ∧ a+16*d < 278 ∧
        ∀ t : ℕ, t < 17 → a+t*d ∈ S → a+t*d = x) →
    (∀ a d : ℕ, 0 < d → a+83*d < 278 →
      6 ≤ ((range 84).filter (fun t => a+t*d ∈ S)).card) →
    (∀ a d : ℕ, 0 < d → a+92*d < 278 →
      7 ≤ ((range 93).filter (fun t => a+t*d ∈ S)).card) →
    (∃ a d : ℕ, 0 < d ∧ a+92*d < 278 ∧
      ((range 93).filter (fun t => a+t*d ∈ S)).card = 7) →
    22 ≤ S.card → S.card ≤ 140 → False

/-- Every 93-term progression has at least eight reds. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, S ⊆ range 278 →
    275 ∈ S → 277 ∈ S → 276 ∉ S → 272 ∉ S →
    (∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ S, i < z → i+z ≠ 2*j) →
    (∀ i ∈ S, ∀ j ∈ S, i+278 ≠ 2*j) →
    (∀ a d : ℕ, 0 < d → a+16*d < 278 → ∃ t : ℕ, t < 17 ∧ a+t*d ∈ S) →
    (∀ x ∈ S, x ≠ 275 → x ≠ 277 →
      ∃ a d : ℕ, 0 < d ∧ a+16*d < 278 ∧
        ∀ t : ℕ, t < 17 → a+t*d ∈ S → a+t*d = x) →
    (∀ a d : ℕ, 0 < d → a+83*d < 278 →
      6 ≤ ((range 84).filter (fun t => a+t*d ∈ S)).card) →
    (∀ a d : ℕ, 0 < d → a+92*d < 278 →
      8 ≤ ((range 93).filter (fun t => a+t*d ∈ S)).card) →
    24 ≤ S.card → S.card ≤ 140 → False

lemma interval_pack (s : Finset ℕ) (L a : ℕ)
    (hit : ∀ b, a ≤ b → b+17 ≤ L → ∃ y ∈ s, b ≤ y ∧ y < b+17) :
    L ≤ a + 17*s.card + 16 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases h : a+17 ≤ L
    · obtain ⟨y, ys, _, small⟩ := hit a le_rfl h
      have t := ih (s.erase y) (erase_ssubset ys) (a+17) (by
        intro b hb endp
        obtain ⟨z, zs, low, high⟩ := hit b (by omega) endp
        exact ⟨z, mem_erase.mpr ⟨by omega, zs⟩, low, high⟩)
      rw [card_erase_of_mem ys] at t
      have := card_pos.mpr (show s.Nonempty from ⟨y, ys⟩)
      omega
    · omega

lemma clean_shift {a x R D : ℕ} {S : Finset ℕ}
    (red : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < k → i+k ≠ 2*j)
    (prev : ∀ i, R.testBit i = true → i ∈ S ∧ i < a)
    (doubled : ∀ k, D.testBit k = true → ∃ j ∈ S, k = 2*j)
    (ax : a ≤ x) (xs : x ∈ S) : R <<< x &&& D = 0 := by
  by_contra bad
  obtain ⟨k,hk⟩ := Nat.exists_testBit_of_ne_zero bad
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at hk
  obtain ⟨j, js, eq⟩ := doubled k hk.2
  obtain ⟨is, ia⟩ := prev (k-x) hk.1.2
  exact red _ is j js x xs (by omega) (by omega)

lemma not_early {U x : ℕ} (cover : ∀ i, U.testBit i = true → x ≤ i/5) :
    U &&& (2^(5*x)-1) = 0 := by
  by_contra bad
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero bad
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at hi
  have := cover i hi.1
  omega

lemma scan_result (U : ℕ) (f : ℕ → Bool) (a x k : ℕ)
    (yes : Nat.repeat (fun tail t => ((U &&& (2^(5*t)-1)) != 0) || (f t && tail (t+1)))
      k (fun t => (U &&& (2^(5*t)-1)) != 0) a = true)
    (le : a ≤ x) (cover : ∀ i, U.testBit i = true → x ≤ i/5) : f x = true := by
  induction k generalizing a with
  | zero =>
    have bad := not_early (x := a) (fun i hi => le.trans (cover i hi))
    simp only [Nat.repeat.eq_1, bad, bne_self_eq_false, Bool.false_eq_true] at yes
  | succ k ih =>
    have bad := not_early (x := a) (fun i hi => le.trans (cover i hi))
    simp only [Nat.repeat.eq_2, bad, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at yes
    rcases le.eq_or_lt with rfl | lt
    · exact yes.1
    · exact ih (a+1) yes.2 lt

lemma cover_after {s : Finset ℕ} {x U H : ℕ}
    (cover : ∀ i, U.testBit i = true →
      ∃ t ∈ s, t ≤ i/5 ∧ (H <<< (5*t)).testBit i = true) :
    ∀ i, (U ^^^ (U &&& (H <<< (5*x)))).testBit i = true →
      ∃ t ∈ s.erase x, t ≤ i/5 ∧ (H <<< (5*t)).testBit i = true := by
  intro i hi
  rw [Nat.testBit_xor, Nat.testBit_and] at hi
  have hu : U.testBit i = true := by
    cases h : U.testBit i <;> simp_all only [Bool.false_and, Bool.false_xor, Bool.false_eq_true]
  obtain ⟨t, ts, le, ht⟩ := cover i hu
  have ne : t ≠ x := by
    rintro rfl
    simp [hu,ht] at hi
  exact ⟨t, mem_erase.mpr ⟨ne,ts⟩, le, ht⟩

lemma scan_true (g f : ℕ → Bool) (a k : ℕ)
    (base : g (a+k) = true) (step : ∀ x, a ≤ x → x < a+k → f x = true) :
    Nat.repeat (fun tail t => g t || (f t && tail (t+1))) k g a = true := by
  induction k generalizing a with
  | zero => exact base
  | succ k ih =>
    simp only [Nat.repeat.eq_2, Bool.or_eq_true, Bool.and_eq_true]
    right
    exact ⟨step a le_rfl (by omega),
      ih (a+1) (by rw [show a+1+k = a+(k+1) by omega]; exact base)
        (fun x hx h => step x (by omega) (by omega))⟩

lemma bit_below {U i j : ℕ} (lt : U < 2^j) (hi : U.testBit i = true) : i < j := by
  by_contra! big
  have pow : (2:ℕ)^j ≤ 2^i := Nat.pow_le_pow_right (by decide) big
  rw [Nat.testBit_lt_two_pow (lt.trans_le pow)] at hi
  contradiction

lemma initial_cover (L : ℕ) (s : Finset ℕ)
    (blue : ∀ a d : ℕ, 0 < d → a+16*d < L →
      ∃ t : ℕ, t < 17 ∧ a+t*d ∈ s)
    (U H : ℕ) (lt : U < 2^465)
    (ends : ∀ i : Fin 465, U.testBit i.val = true →
      i.val / 5 < L ∧ 16*(i.val%5+1) ≤ i.val / 5)
    (hit : ∀ d : Fin 5, ∀ t : Fin 17, H.testBit (5*(t.val*(d.val+1))+d.val) = true) :
    ∀ i, U.testBit i = true → ∃ t ∈ s, t ≤ i/5 ∧ (H <<< (5*t)).testBit i = true := by
  intro i hi
  have small : i < 465 := bit_below lt hi
  obtain ⟨b, c⟩ := ends ⟨i,small⟩ hi
  change i/5 < L at b
  change 16*(i%5+1) ≤ i/5 at c
  let d := i%5 + 1
  let a := i/5 - 16*d
  have eq : a+16*d = i/5 := Nat.sub_add_cancel c
  obtain ⟨t, tl, ts⟩ := blue a d (by dsimp [d]; omega) (eq ▸ b)
  have lo := Nat.mul_le_mul_right d (show t ≤ 16 by omega)
  have ht := hit ⟨i%5, by omega⟩ ⟨16-t, by omega⟩
  change H.testBit (5*((16-t)*d)+i%5) = true at ht
  refine ⟨a+t*d,ts,by omega,?_⟩
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  rw [Nat.sub_mul] at ht
  exact ⟨by omega, by rw [show i-5*(a+t*d) = 5*(16*d-t*d)+i%5 by omega]; exact ht⟩

/- A bit at 5e+d-1 tracks an unmet 17-term progression of difference d ending at e.
The hit mask stores offsets 5td+d-1. Shifting by 5x marks all rows met by x.
R records previous reds, and D their doubles. The earlier of two reds pairs
with a new red x exactly when shifting R by x meets D. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9000 in
lemma window_bound (L k : ℕ) (mode : (L = 93 ∧ k = 5) ∨ (L = 84 ∧ k = 4))
    (S : Finset ℕ)
    (red : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ S, i < z → i+z ≠ 2*j)
    (blue : ∀ a d : ℕ, 0 < d → a+16*d < L →
      ∃ t : ℕ, t < 17 ∧ a+t*d ∈ S)
    (cert :
      let hit : Nat := 0x10000008000004000002080001800008800080400c00288010182000c8008a0580a20a0e0089a0180ba8c2f0ccab09e2b28c3f
      let early := fun U x : Nat => (U &&& (2^(5*x)-1)) != 0
      let step := fun (n : Nat) (recur : Nat → Nat → Nat → Nat → Bool) (U R D a : Nat) =>
        let test := fun x : Nat => (R <<< x &&& D) != 0 ||
          recur (U ^^^ (U &&& (hit <<< (5*x)))) (R ||| 2^x) (D ||| 2^(2*x)) (x+1)
        (U != 0) && Nat.repeat (fun tail x => early U x || (test x && tail (x+1))) 17 (early U)
          (max a (L-17*(n+1)))
      let check := Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
        (fun U _ _ _ => U != 0) step
      let initial : Nat := if L = 93 then
        0x1ffffffffffffffff7bdef7bdef7bdef7bdef39ce739ce739ce739ce718c6318c6318c6318c630842108421084210842100000000000000000000 else
        0xfffff7bdef7bdef7bdef7bdef39ce739ce739ce739ce718c6318c6318c6318c630842108421084210842100000000000000000000
      ∀ x : ℕ, x < 17 →
        check k (initial ^^^ (initial &&& (hit <<< (5*x)))) (2^x) (2^(2*x)) (x+1) = true) :
    k+2 ≤ S.card := by
  let hit : Nat := 0x10000008000004000002080001800008800080400c00288010182000c8008a0580a20a0e0089a0180ba8c2f0ccab09e2b28c3f
  let early := fun U x : Nat => (U &&& (2^(5*x)-1)) != 0
  let step := fun (n : Nat) (recur : Nat → Nat → Nat → Nat → Bool) (U R D a : Nat) =>
    let test := fun x : Nat => (R <<< x &&& D) != 0 ||
      recur (U ^^^ (U &&& (hit <<< (5*x)))) (R ||| 2^x) (D ||| 2^(2*x)) (x+1)
    (U != 0) && Nat.repeat (fun tail x => early U x || (test x && tail (x+1))) 17 (early U)
      (max a (L-17*(n+1)))
  let check := Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun U _ _ _ => U != 0) step
  let initial : Nat := if L = 93 then
    0x1ffffffffffffffff7bdef7bdef7bdef7bdef39ce739ce739ce739ce718c6318c6318c6318c630842108421084210842100000000000000000000 else
    0xfffff7bdef7bdef7bdef7bdef39ce739ce739ce739ce718c6318c6318c6318c630842108421084210842100000000000000000000
  have verify : ∀ x : ℕ, x < 17 →
      check k (initial ^^^ (initial &&& (hit <<< (5*x)))) (2^x) (2^(2*x)) (x+1) = true := cert
  have root : check (k+1) initial 0 0 0 = true := by
    let f := fun x : ℕ => (0 <<< x &&& 0) != 0 ||
      check k (initial ^^^ (initial &&& (hit <<< (5*x)))) (0 ||| 2^x)
        (0 ||| 2^(2*x)) (x+1)
    change ((initial != 0) && Nat.repeat (fun tail t => early initial t || (f t && tail (t+1)))
      17 (early initial) (max 0 (L-17*(k+1)))) = true
    rw [show max 0 (L-17*(k+1)) = 0 by omega, Bool.and_eq_true]
    refine ⟨?_, scan_true (early initial) f 0 17 ?_ ?_⟩
    · rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    · rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    · intro x _ hx
      simp only [f, Nat.zero_or, verify x hx, Bool.or_true]
  have go : ∀ (n U R D a : ℕ) (s : Finset ℕ),
      check n U R D a = true → s ⊆ S → s.card ≤ n → (∀ x ∈ s, a ≤ x) →
      (∀ b, a ≤ b → b+17 ≤ L → ∃ y ∈ s, b ≤ y ∧ y < b+17) →
      (∀ i, U.testBit i = true → ∃ t ∈ s, t ≤ i/5 ∧ (hit <<< (5*t)).testBit i = true) →
      (∀ i, R.testBit i = true → i ∈ S ∧ i < a) →
      (∀ i, D.testBit i = true → ∃ j ∈ S, i = 2*j) → False := by
    intro n
    induction n with
    | zero =>
      intro U R D a s h _ card _ _ cover _ _
      obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (show U ≠ 0 from bne_iff_ne.mp h)
      obtain ⟨t,ts,_⟩ := cover i hi
      have := card_pos.mpr (show s.Nonempty from ⟨t,ts⟩)
      omega
    | succ n ih =>
      intro U R D a s h sub card lower gaps cover prev doubled
      let test := fun x : ℕ => (R <<< x &&& D) != 0 ||
        check n (U ^^^ (U &&& (hit <<< (5*x)))) (R ||| 2^x) (D ||| 2^(2*x)) (x+1)
      change ((U != 0) && Nat.repeat (fun tail t => early U t || (test t && tail (t+1)))
        17 (early U) (max a (L-17*(n+1)))) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hu,yes⟩ := h
      obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.mp hu)
      obtain ⟨t,ts,_⟩ := cover i hi
      have ne : s.Nonempty := ⟨t,ts⟩
      let x := s.min' ne
      have xs : x ∈ s := min'_mem s ne
      have ax := lower x xs
      have min : ∀ y ∈ s, x ≤ y := fun y hy => min'_le _ _ hy
      have small : (s.erase x).card ≤ n := by rw [card_erase_of_mem xs]; omega
      have later : ∀ b, x+1 ≤ b → b+17 ≤ L → ∃ y ∈ s.erase x, b ≤ y ∧ y < b+17 := by
        intro b xb endp
        obtain ⟨y, ys, lo, hi⟩ := gaps b (by omega) endp
        exact ⟨y,mem_erase.mpr ⟨by omega,ys⟩,lo,hi⟩
      have span := interval_pack _ _ _ later
      have testX := scan_result U test _ x 17 yes (by omega) (by
        intro j hj
        obtain ⟨y,ys,le,_⟩ := cover j hj
        exact (min y ys).trans le)
      simp only [test, clean_shift red prev doubled ax (sub xs), bne_self_eq_false,
        Bool.false_or] at testX
      refine ih _ _ _ (x+1) (s.erase x) testX ((erase_subset x s).trans sub)
        small ?_ later (cover_after cover) ?_ ?_
      · intro y hy
        obtain ⟨yx,ys⟩ := mem_erase.mp hy
        have := min y ys
        omega
      · intro j hj
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
        rcases hj with old | rfl
        · exact ⟨(prev j old).1, by have := (prev j old).2; omega⟩
        · exact ⟨sub xs, by omega⟩
      · intro j hj
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
        rcases hj with old | rfl
        · exact doubled j old
        · exact ⟨x, sub xs, rfl⟩
  by_contra! low
  apply go (k+1) initial 0 0 0 S root Subset.rfl (by omega) (fun _ _ => Nat.zero_le _)
  · intro b _ h
    obtain ⟨t,ht,hs⟩ := blue b 1 (by decide) (by omega)
    exact ⟨_,hs,by omega,by omega⟩
  · apply initial_cover L S blue initial hit
    · rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    · rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
    · decide +kernel
  · simp
  · simp

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 9000 in
lemma all_windows (L k : ℕ) (mode : (L = 93 ∧ k = 5) ∨ (L = 84 ∧ k = 4))
    (S : Finset ℕ)
    (red : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ S, i < z → i+z ≠ 2*j)
    (blue : ∀ a d : ℕ, 0 < d → a+16*d < L →
      ∃ t : ℕ, t < 17 ∧ a+t*d ∈ S)
    : k+2 ≤ S.card := by
  apply window_bound L k mode S red blue
  intro hit early step check initial x hx
  rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> interval_cases x <;> decide +kernel

/-- Remove dispensable reds, keeping the endpoint restrictions.
Every remaining nonmandatory red is necessary for some 17-term progression. -/
lemma thin (X : Finset ℕ) (left : 275 ∈ X) (right : 277 ∈ X)
    (blue : ∀ a d : ℕ, 0 < d → a+16*d < 278 → ∃ t : ℕ, t < 17 ∧ a+t*d ∈ X) :
    ∃ S ⊆ X, 275 ∈ S ∧ 277 ∈ S ∧
      (∀ a d : ℕ, 0 < d → a+16*d < 278 → ∃ t : ℕ, t < 17 ∧ a+t*d ∈ S) ∧
      (∀ x ∈ S, x ≠ 275 → x ≠ 277 →
        ∃ a d : ℕ, 0 < d ∧ a+16*d < 278 ∧
          ∀ t : ℕ, t < 17 → a+t*d ∈ S → a+t*d = x) := by
  classical
  let good := fun S : Finset ℕ => 275 ∈ S ∧ 277 ∈ S ∧
    (∀ a d : ℕ, 0 < d → a+16*d < 278 → ∃ t : ℕ, t < 17 ∧ a+t*d ∈ S)
  let family := X.powerset.filter good
  have mem : X ∈ family := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, left,right,blue⟩
  obtain ⟨S,sm,least⟩ := exists_min_image family card ⟨X,mem⟩
  obtain ⟨sub,l,r,hit⟩ := mem_filter.mp sm
  have sx := mem_powerset.mp sub
  refine ⟨S,sx,l,r,hit,?_⟩
  intro x xs xl xr
  by_contra! bad
  have less : S.erase x ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sx),
      mem_erase.mpr ⟨Ne.symm xl,l⟩,mem_erase.mpr ⟨Ne.symm xr,r⟩,?_⟩
    intro a d hd bound
    obtain ⟨t,ht,ts,ne⟩ := bad a d hd bound
    exact ⟨t,ht, mem_erase.mpr ⟨ne,ts⟩⟩
  exact (card_erase_lt_of_mem xs).not_ge (least _ less)

lemma through_window (S : Finset ℕ)
    (red : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ S, i < z → i+z ≠ 2*j)
    (blue : ∀ a d : ℕ, 0 < d → a+16*d < 278 → ∃ t : ℕ, t < 17 ∧ a+t*d ∈ S)
    (L k : ℕ) (mode : (L = 93 ∧ k = 5) ∨ (L = 84 ∧ k = 4))
    (a d : ℕ) (hd : 0 < d) (bound : a+(L-1)*d < 278) :
    k+2 ≤ ((range L).filter (fun t => a+t*d ∈ S)).card := by
  apply all_windows L k mode
  · intro i hi j hj z hz iz eq
    have lt := Nat.mul_lt_mul_of_pos_right iz hd
    apply red _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 _ (mem_filter.mp hz).2
      (Nat.add_lt_add_left lt a)
    have aux := congrArg (· * d) eq
    rw [add_mul, mul_assoc] at aux
    omega
  · intro b e he endp
    have le := Nat.mul_le_mul_right d (show b+16*e ≤ L-1 by omega)
    have last : a+b*d+16*(e*d) < 278 := by
      rw [add_mul, mul_assoc] at le
      omega
    obtain ⟨t, ht, mem⟩ := blue (a+b*d) (e*d) (Nat.mul_pos he hd) last
    have lo := Nat.mul_le_mul_right e (show t ≤ 16 by omega)
    exact ⟨t,ht,mem_filter.mpr ⟨mem_range.mpr (by omega), by
      rw [add_mul, mul_assoc, ← add_assoc]; exact mem⟩⟩

lemma pack_card {S : Finset ℕ} {n : ℕ} (left : 275 ∈ S) (right : 277 ∈ S)
    (short : ∀ a d : ℕ, 0 < d → a+83*d < 278 →
      6 ≤ ((range 84).filter (fun t => a+t*d ∈ S)).card)
    (long : ∀ a d : ℕ, 0 < d → a+92*d < 278 →
      n ≤ ((range 93).filter (fun t => a+t*d ∈ S)).card) :
    n+n+8 ≤ S.card := by
  let A := S.filter (fun x => ¬ x < 93)
  let B := A.filter (fun x => ¬ x < 186)
  let C := B.filter (fun x => ¬ x < 270)
  have cardA : (S.filter (· < 93)).card + A.card = S.card :=
    card_filter_add_card_filter_not _
  have cardB : (A.filter (· < 186)).card + B.card = A.card :=
    card_filter_add_card_filter_not _
  have cardC : (B.filter (· < 270)).card + C.card = B.card :=
    card_filter_add_card_filter_not _
  have c1 := long 0 1 (by decide) (by decide)
  have c2 := long 93 1 (by decide) (by decide)
  have c3 := short 186 1 (by decide) (by decide)
  have h1 : n ≤ (S.filter (· < 93)).card := by
    apply c1.trans
    apply card_le_card
    intro t ht
    simp only [mem_filter, mem_range, mul_one, zero_add] at ht ⊢
    exact ht.symm
  have h2 : n ≤ (A.filter (· < 186)).card := by
    apply c2.trans
    apply card_le_card_of_injOn (fun t => 93+t)
    · intro t ht
      change t ∈ (range 93).filter (fun x => 93+x*1 ∈ S) at ht
      change 93+t ∈ A.filter (· < 186)
      simp only [A, mem_filter, mem_range, mul_one] at ht ⊢
      exact ⟨⟨ht.2,by omega⟩,by omega⟩
    · exact fun _ _ _ _ eq => Nat.add_left_cancel eq
  have h3 : 6 ≤ (B.filter (· < 270)).card := by
    apply c3.trans
    apply card_le_card_of_injOn (fun t => 186+t)
    · intro t ht
      change t ∈ (range 84).filter (fun x => 186+x*1 ∈ S) at ht
      change 186+t ∈ B.filter (· < 270)
      simp only [B, A, mem_filter, mem_range, mul_one] at ht ⊢
      exact ⟨⟨⟨ht.2,by omega⟩,by omega⟩,by omega⟩
    · exact fun _ _ _ _ eq => Nat.add_left_cancel eq
  have h4 : 2 ≤ C.card := by
    have sub : ({275,277} : Finset ℕ) ⊆ C := by
      intro t ht
      rw [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨left,by decide⟩,by decide⟩,by decide⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨right,by decide⟩,by decide⟩,by decide⟩
    exact le_trans (by decide : 2 ≤ ({275,277} : Finset ℕ).card) (card_le_card sub)
  omega

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H1_R1.H1 := by
  intro sparse dense r hr hb _lower upper right blue276 left blue272
  by_contra unblocked
  let X := (range 278).filter fun i => r (Fin.ofNat 278 i) = true
  have lx : 275 ∈ X := mem_filter.mpr ⟨mem_range.mpr (by decide), left⟩
  have rx : 277 ∈ X := mem_filter.mpr ⟨mem_range.mpr (by decide), right⟩
  have all : ∀ a d : ℕ, 0 < d → a+16*d < 278 →
      ∃ t : ℕ, t < 17 ∧ a+t*d ∈ X := by
    intro a d hd bound
    by_contra! none
    apply hb ⟨a,by omega⟩ ⟨d,by omega⟩ hd bound
    intro t
    change r (Fin.ofNat 278 (a+t.val*d)) = false
    have below := Nat.mul_le_mul_right d (show t.val ≤ 16 by omega)
    cases h : r (Fin.ofNat 278 (a+t.val*d)) with
    | false => rfl
    | true => exact (none t.val t.isLt (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)).elim
  obtain ⟨S,sx,l,r',hit,essential⟩ := thin X lx rx all
  have scope : S ⊆ range 278 := sx.trans (filter_subset _ _)
  have val : ∀ x ∈ S, r (Fin.ofNat 278 x) = true := fun _ h => (mem_filter.mp (sx h)).2
  have not276 : 276 ∉ S := fun h => Bool.false_ne_true (blue276.symm.trans (val 276 h))
  have not272 : 272 ∉ S := fun h => Bool.false_ne_true (blue272.symm.trans (val 272 h))
  have red : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ S, i < z → i+z ≠ 2*j := by
    intro i hi j hj z hz iz eq
    have bi := mem_range.mp (scope hi)
    have bz := mem_range.mp (scope hz)
    apply hr ⟨i,bi⟩ ⟨j-i,by omega⟩ (by change 0 < j-i; omega)
      (by change i+2*(j-i) < 278; omega)
    intro t
    change r (Fin.ofNat 278 (i+t.val*(j-i))) = true
    have bt := t.isLt
    interval_cases t.val
    · simpa only [zero_mul, add_zero] using val i hi
    · rw [one_mul, show i+(j-i) = j by omega]
      exact val j hj
    · rw [show i+2*(j-i) = z by omega]
      exact val z hz
  have ext : ∀ i ∈ S, ∀ j ∈ S, i+278 ≠ 2*j := by
    intro i hi j hj eq
    have bj := mem_range.mp (scope hj)
    apply unblocked
    refine ⟨⟨278-j,by omega⟩, by change 0 < 278-j; omega, ?_⟩
    intro t
    change r (Fin.ofNat 278 (278-(2-t.val)*(278-j))) = true
    have bt := t.isLt
    interval_cases t.val
    · rw [show 278-(2-0)*(278-j) = i by omega]
      exact val i hi
    · rw [show 278-(2-1)*(278-j) = j by omega]
      exact val j hj
  have cap : S.card ≤ 140 := by
    apply le_trans _ upper
    apply card_le_card_of_injOn (fun i => Fin.ofNat 278 i)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _, val i hi⟩
    · intro i hi j hj eq
      have one := mem_range.mp (scope hi)
      have two := mem_range.mp (scope hj)
      have eq' : i % 278 = j % 278 := congrArg Fin.val eq
      rwa [Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt two] at eq'
  have six := through_window S red hit 84 4 (.inr ⟨rfl,rfl⟩)
  have seven := through_window S red hit 93 5 (.inl ⟨rfl,rfl⟩)
  by_cases tight : ∃ a d : ℕ, 0 < d ∧ a+92*d < 278 ∧
      ((range 93).filter (fun t => a+t*d ∈ S)).card = 7
  · exact sparse S scope l r' not276 not272 red ext hit essential six seven tight
      (pack_card l r' six seven) cap
  · have eight : ∀ a d : ℕ, 0 < d → a+92*d < 278 →
        8 ≤ ((range 93).filter (fun t => a+t*d ∈ S)).card := by
      intro a d hd bound
      exact lt_of_le_of_ne (seven a d hd bound)
        (fun eq => tight ⟨a,d,hd,bound,eq.symm⟩)
    exact dense S scope l r' not276 not272 red ext hit essential six eight
      (pack_card l r' six eight) cap

end OMA.R_Green14_W_3_17_R1_H1_R1_H1_R2
