import OMAReductions.R_oeis_a257879_R1_H2_R1
import Mathlib

/-!
For the bounded starts, the decision procedure checks whole intervals of starting
values. Translate a walk up by an unknown floor F. The set of past positions and
the candidate jumps then stay fixed until a descent crosses F. At that point the
interval splits. An unknown nonnegative seed likewise needs a separate branch
only when it would prevent the currently proposed rise.

For larger starts use the initial descent and gap argument of the sibling H2.
Here the sum of all labels from 1 to 12 is just 78.
-/

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1 OMA.R_oeis_a257879_R1_H2_R1

namespace A257879Coverage

/-- All smaller downward moves have already used their label or destination. -/
def blocked (A : List ℕ) (D : List ℤ) (x h : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < h → x - i ∈ A ∨ -(i : ℤ) ∈ D

lemma step_down {A : List ℕ} {D : List ℤ} {x h : ℕ}
    (hx : A.getD 0 0 = x) (hp : 0 < h) (hlt : h < x)
    (ha : x - h ∉ A) (hd : -(h : ℤ) ∉ D) (hs : blocked A D x h) :
    step (A,D) = ((x - h) :: A, -(h : ℤ) :: D) := by
  have hg : Nat.findGreatest (fun v => 1 ≤ v ∧ (v : ℤ) - x ∉ D ∧ v ∉ A) (x-1) = x-h := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨by omega, fun _ => ⟨by omega, ?_, ha⟩, ?_⟩
    · rwa [show ((x-h : ℕ) : ℤ) - x = -(h : ℤ) by omega]
    · intro v hv hv' hP
      rcases hs (x-v) (by omega) (by omega) with hm | hm
      · exact hP.2.2 (by rwa [show v = x - (x-v) by omega])
      · exact hP.2.1 (by rwa [show (v : ℤ) - x = -((x-v : ℕ) : ℤ) by omega])
  unfold step
  simp only [hx, hg]
  rw [if_pos (by omega), show ((x-h : ℕ) : ℤ) - x = -(h : ℤ) by omega]

lemma step_up {A : List ℕ} {D : List ℤ} {x h : ℕ}
    (hx : A.getD 0 0 = x) (hn : blocked A D x x)
    (hp : 0 < h) (ha : x + h ∉ A) (hd : (h : ℤ) ∉ D)
    (hs : ∀ i : ℕ, 0 < i → i < h → x + i ∈ A ∨ (i : ℤ) ∈ D) :
    step (A,D) = ((x + h) :: A, (h : ℤ) :: D) := by
  have hg : Nat.findGreatest (fun v => 1 ≤ v ∧ (v : ℤ) - x ∉ D ∧ v ∉ A) (x-1) = 0 := by
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro v hv hv' hP
    rcases hn (x-v) (by omega) (by omega) with hm | hm
    · exact hP.2.2 (by rwa [show v = x - (x-v) by omega])
    · exact hP.2.1 (by rwa [show (v : ℤ) - x = -((x-v : ℕ) : ℤ) by omega])
  let S := {i : ℕ | 0 < i ∧ (i : ℤ) ∉ D ∧ x + i ∉ A}
  have he : sInf S = h := by
    apply le_antisymm (Nat.sInf_le (show h ∈ S from ⟨hp, hd, ha⟩))
    obtain ⟨hi,hiD,hiA⟩ : sInf S ∈ S := Nat.sInf_mem (firstRising A D x)
    exact le_of_not_gt fun hlt => (hs _ hi hlt).elim hiA hiD
  unfold step
  simp only [hx, hg, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [he]

/-- The lowest empty bit as a power of two. -/
def hole (f : ℕ) : ℕ := f.succ - (f.succ &&& f)

lemma hole_spec (f : ℕ) :
    ∃ h : ℕ, hole f = 2^h ∧ f.testBit h = false ∧ ∀ i < h, f.testBit i = true := by
  induction f using Nat.binaryRec with
  | zero => exact ⟨0,rfl,rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | bit b n ih =>
    cases b with
    | false =>
      refine ⟨0,?_,?_,fun i hi => (Nat.not_lt_zero i hi).elim⟩
      · unfold hole
        change Nat.bit true n - (Nat.bit true n &&& Nat.bit false n) = 2^0
        rw [Nat.land_bit, Nat.and_self]
        simp [Nat.bit]
      · simp [Nat.testBit_zero]
    | true =>
      obtain ⟨h,he,hf,hp⟩ := ih
      refine ⟨h+1,?_,by rwa [Nat.testBit_bit_succ],?_⟩
      · unfold hole at he ⊢
        rw [show (Nat.bit true n).succ = Nat.bit false n.succ by simp; omega,
          Nat.land_bit, pow_succ]
        simp only [Bool.false_and, Nat.bit_false_apply]
        omega
      · rintro (_ | i) hi
        · simp [Nat.testBit_zero]
        · rw [Nat.testBit_bit_succ]
          exact hp i (by omega)

/-- Parameters, in order, are the current and reflected position weights,
the two floor bounds, forward and reflected position masks, negative and
positive difference masks, and whether the seed is still unspecified. -/
abbrev Visit := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool

def rise (go : Visit) (x z lo hi A R n p : ℕ) (fresh : Bool) : Bool :=
  let f := (A / x) ||| p
  let h := hole f
  let y := x * h
  let p' := p ||| h
  go y z lo hi (A ||| y) ((R * h) ||| z) n p' fresh &&
  (!fresh || (
    let h' := hole (f ||| h)
    let y' := x * h'
    go y' z lo hi (A ||| y') ((R * h') ||| z) n (p' ||| h') false))

def tick (go : Visit) (x z lo hi A R n p : ℕ) (fresh : Bool) : Bool :=
  Nat.beq (p &&& 8190) 8190 || (
    let u := hole ((R / z) ||| n)
    let y := x / u
    let w := z * u
    (Nat.ble y lo || go y w lo (bif Nat.ble y hi then y / 2 else hi) (A ||| y)
      (R ||| w) (n ||| u) p fresh) &&
    (!Nat.ble y hi || rise go x z (bif Nat.ble y lo then lo else y) hi A R n p fresh))

noncomputable def walk : ℕ → Visit :=
  Nat.rec (motive := fun _ => Visit) (fun _ _ _ _ _ _ _ _ _ => false) (fun _ go => tick go)

noncomputable def interval (a b : ℕ) : Bool :=
  let y := 1 <<< b
  walk 107 y 1 1 (1 <<< (b-a)) y 1 0 0 true

/-- At position x the two weights are 2^(x+F) and 2^z. The reflected
position mask uses the current upper bound x+z on all visited levels.
The seed contributes an additional positive label while fresh is true. -/
structure Frame (A : List ℕ) (D : List ℤ) (d : ℤ)
    (x z F L U B C n p : ℕ) (fresh : Bool) : Prop where
  head : A.getD 0 0 = x
  mem : x ∈ A
  top : ∀ i ∈ A, i ≤ x + z
  lower : L ≤ 2^F
  upper : 2^F ≤ U
  posn : ∀ i, B.testBit (i + F) = true ↔ i ∈ A
  refl : ∀ i ≤ x + z, C.testBit (x + z - i) = true ↔ i ∈ A
  neg : ∀ i : ℕ, 0 < i → (n.testBit i = true ↔ -(i : ℤ) ∈ D)
  pos : ∀ i : ℕ, (i : ℤ) ∈ D ↔ p.testBit i = true ∨ fresh = true ∧ d = i

variable {A : List ℕ} {D : List ℤ} {d : ℤ} {x z F L U B C n p : ℕ} {fresh : Bool}

lemma Frame.down (H : Frame A D d x z F L U B C n p fresh) {h V : ℕ}
    (hh : 0 < h) (hx : h < x) (hv : 2^F ≤ V) :
    Frame ((x-h)::A) (-(h : ℤ)::D) d (x-h) (z+h) F L V
      (B ||| 2^(x-h+F)) (C ||| 2^(z+h)) (n ||| 2^h) p fresh := by
  have he : x - h + (z+h) = x+z := by omega
  refine ⟨rfl, List.mem_cons_self, ?_, H.lower, hv, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [he]
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact H.top _ hi
  · intro i
    rw [Nat.testBit_or, Bool.or_eq_true, H.posn, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, add_left_inj, or_comm, eq_comm]
  · intro i hi
    rw [he] at hi ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, H.refl _ hi, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, or_comm]
    exact or_congr (by omega) Iff.rfl
  · intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true, H.neg _ hi, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, or_comm]
    exact or_congr (by omega) Iff.rfl
  · intro i
    rw [List.mem_cons, H.pos]
    simp only [show (i : ℤ) ≠ -(h : ℤ) by omega, false_or]

lemma Frame.up (H : Frame A D d x z F L U B C n p fresh) {h : ℕ} (hh : 0 < h) :
    Frame ((x+h)::A) ((h : ℤ)::D) d (x+h) z F L U
      (B ||| 2^(x+h+F)) (C * 2^h ||| 2^z) n (p ||| 2^h) fresh := by
  refine ⟨rfl, List.mem_cons_self, ?_, H.lower, H.upper, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := H.top _ hi
      omega
  · intro i
    rw [Nat.testBit_or, Bool.or_eq_true, H.posn, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, add_left_inj, or_comm, eq_comm]
  · intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, or_comm, Nat.testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    refine or_congr (by omega) ?_
    rw [show x+h+z-i-h = x+z-i by omega]
    exact ⟨fun ⟨hl,hm⟩ => (H.refl _ (by omega)).mp hm,
      fun hm => ⟨by have := H.top _ hm; omega, (H.refl _ (H.top _ hm)).mpr hm⟩⟩
  · intro i hi
    rw [List.mem_cons, H.neg _ hi]
    simp only [show -(i : ℤ) ≠ (h : ℤ) by omega, false_or]
  · intro i
    rw [List.mem_cons, H.pos, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, Int.ofNat_inj, eq_comm (a := i) (b := h)]
    tauto

lemma Frame.seed (H : Frame A D d x z F L U B C n p fresh) {h : ℕ}
    (hs : fresh = true ∧ d = h) :
    Frame A D d x z F L U B C n (p ||| 2^h) false := by
  refine { H with pos := ?_ }
  intro i
  simp only [H.pos, hs.1, hs.2, true_and, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_two_pow, decide_eq_true_eq, Int.ofNat_inj, Bool.false_eq_true, false_and, or_false]

lemma Frame.lowerBound (H : Frame A D d x z F L U B C n p fresh)
    {V : ℕ} (hv : V ≤ 2^F) : Frame A D d x z F V U B C n p fresh :=
  { H with lower := hv }

lemma Frame.ascend (H : Frame A D d x z F L U B C n p fresh)
    (hn : blocked A D x x) :
    ∃ h : ℕ, hole ((B / 2^(x+F)) ||| p) = 2^h ∧ 0 < h ∧
      ((fresh = true ∧ d = h) ∨ step (A,D) = ((x+h)::A,(h : ℤ)::D)) := by
  obtain ⟨h,he,hf,hp⟩ := hole_spec ((B / 2^(x+F)) ||| p)
  have ht (i : ℕ) : ((B / 2^(x+F)) ||| p).testBit i = true ↔
        x + i ∈ A ∨ p.testBit i = true := by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_div_two_pow,
      show i+(x+F) = x+i+F by omega, H.posn]
  have hf' : x + h ∉ A ∧ p.testBit h ≠ true :=
    not_or.mp fun hm => by have := (ht h).mpr hm; simp [hf] at this
  have hh : 0 < h := by
    by_contra! hn'
    exact hf'.1 (by rw [show x + h = x by omega]; exact H.mem)
  refine ⟨h,he,hh,?_⟩
  by_cases hs : fresh = true ∧ d = h
  · exact .inl hs
  right
  refine step_up H.head hn hh hf'.1 (fun hm => (not_or.mpr ⟨hf'.2,hs⟩) ((H.pos h).mp hm)) ?_
  intro i _ hi
  exact ((ht _).mp (hp i hi)).imp_right fun hb => (H.pos i).mpr (.inl hb)

lemma Frame.descend (H : Frame A D d x z F L U B C n p fresh) :
    ∃ h : ℕ, hole ((C / 2^z) ||| n) = 2^h ∧ 0 < h ∧
      (h < x → step (A,D) = ((x-h)::A,-(h : ℤ)::D)) ∧
      (x ≤ h → blocked A D x x) := by
  obtain ⟨h,he,hf,hp⟩ := hole_spec ((C / 2^z) ||| n)
  have ht (i : ℕ) (hi : i ≤ x) : ((C / 2^z) ||| n).testBit i = true ↔
        x - i ∈ A ∨ n.testBit i = true := by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_div_two_pow,
      show i+z = x+z-(x-i) by omega, H.refl _ (by omega)]
  have hf' (hx : h ≤ x) : x - h ∉ A ∧ n.testBit h ≠ true :=
    not_or.mp fun hm => by have := (ht h hx).mpr hm; simp [hf] at this
  have hh : 0 < h := by
    by_contra! hn
    exact (hf' (by omega)).1 (by rw [show x - h = x by omega]; exact H.mem)
  have hprev (i : ℕ) (hi : 0 < i) (hix : i < x) (hih : i < h) :
      x - i ∈ A ∨ -(i : ℤ) ∈ D :=
    ((ht i hix.le).mp (hp i hih)).imp_right (H.neg _ hi).mp
  refine ⟨h,he,hh,?_,fun hx i hi hi' => hprev i hi hi' (by omega)⟩
  intro hx
  exact step_down H.head hh hx (hf' hx.le).1 (fun hm => (hf' hx.le).2 ((H.neg _ hh).mpr hm))
    (fun i hi hi' => hprev i hi (by omega) hi')

lemma Frame.full (H : Frame A D d x z F L U B C n p fresh)
    {b : ℕ} (hb : 1 ≤ b) (hb' : b ≤ 12) (he : (p &&& 8190) = 8190) :
    (b : ℤ) ∈ D := by
  have h : (8190 : ℕ).testBit b = true := by interval_cases b <;> rfl
  apply (H.pos b).mpr
  left
  have hh := congrArg (fun m : ℕ => m.testBit b) he
  simpa only [Nat.testBit_and, h, Bool.and_true] using hh

/-- The test accepts at some representation of the concrete state. -/
def Accepts (go : Visit) (s : List ℕ × List ℤ) (d : ℤ) : Prop :=
  ∃ x z F L U B C n p fresh, Frame s.1 s.2 d x z F L U B C n p fresh ∧
    go (2^(x+F)) (2^z) L U B C n p fresh = true

variable {go : Visit}

lemma Frame.advance (H : Frame A D d x z F L U B C n p fresh) {h : ℕ}
    (hh : 0 < h) (he : step (A,D) = ((x+h)::A,(h : ℤ)::D))
    (hq : go (2^(x+F) * 2^h) (2^z) L U (B ||| (2^(x+F) * 2^h))
        ((C * 2^h) ||| 2^z) n (p ||| 2^h) fresh = true) :
    Accepts go (step (A,D)) d := by
  rw [he]
  refine ⟨x+h,z,F,L,U,_,_,_,_,_,H.up hh,?_⟩
  rwa [← pow_add,show x+F+h = x+h+F by omega] at hq

lemma Frame.advanceRise (H : Frame A D d x z F L U B C n p fresh)
    (hn : blocked A D x x)
    (ht : rise go (2^(x+F)) (2^z) L U B C n p fresh = true) :
    Accepts go (step (A,D)) d := by
  obtain ⟨h,he,hh,hs⟩ := H.ascend hn
  unfold rise at ht
  simp only [he, Bool.and_eq_true] at ht
  obtain ⟨h₁,h₂⟩ := ht
  rcases hs with hd | hs
  · have H' := H.seed hd
    obtain ⟨k,hk,hk',hs'⟩ := H'.ascend hn
    rcases hs' with hs' | hs'
    · exact (Bool.false_ne_true hs'.1).elim
    apply H'.advance hk' hs'
    rw [hd.1, Nat.or_assoc (B / 2^(x+F)) p (2^h), hk] at h₂
    exact h₂
  · exact H.advance hh hs h₁

lemma Frame.next (H : Frame A D d x z F L U B C n p fresh)
    (ht : tick go (2^(x+F)) (2^z) L U B C n p fresh = true) :
    (p &&& 8190) = 8190 ∨ Accepts go (step (A,D)) d := by
  obtain ⟨h,he,hh,hdown,hup⟩ := H.descend
  unfold tick at ht
  simp only [he, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    Bool.cond_eq_ite] at ht
  rcases ht with hcov | ⟨hd,hu⟩
  · exact .inl hcov
  right
  rcases lt_or_ge h x with hlt | hge
  · have hy : (2 : ℕ)^(x+F) / 2^h = 2^(x-h+F) := by
      rw [Nat.pow_div (by omega) (by decide), show x+F-h = x-h+F by omega]
    have hL : L < 2^(x-h+F) :=
      lt_of_le_of_lt H.lower ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega))
    rw [hy, ← pow_add] at hd
    have hq := hd.resolve_left (not_le_of_gt hL)
    have hv : 2^F ≤ (if 2^(x-h+F) ≤ U then 2^(x-h+F) / 2 else U) := by
      split
      · rw [← Nat.pow_sub_one (by decide) (by omega)]
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
      · exact H.upper
    rw [hdown hlt]
    exact ⟨_,_,_,_,_,_,_,_,_,_,H.down hh hlt hv,hq⟩
  · have hy : (2 : ℕ)^(x+F) / 2^h ≤ 2^F := by
      rcases le_or_gt h (x+F) with hl|hl
      · rw [Nat.pow_div hl (by decide)]
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
      · rw [Nat.div_eq_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hl)]
        exact Nat.zero_le _
    have hy' : Nat.ble (2^(x+F) / 2^h) U = true := Nat.ble_eq.mpr (hy.trans H.upper)
    have hv : (if 2^(x+F) / 2^h ≤ L then L else 2^(x+F) / 2^h) ≤ 2^F := by
      split
      · exact H.lower
      · exact hy
    exact (H.lowerBound hv).advanceRise (hup hge) (hu.resolve_left (by rw [hy']; decide))

lemma run_sound (a b : ℕ) (d : ℤ) (hb : 1 ≤ b) (hb' : b ≤ 12) (fuel : ℕ) :
    ∀ t : ℕ, Accepts (walk fuel) (state a d t) d →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ t + fuel ∧ dSeq a d j = (b : ℤ) := by
  induction fuel with
  | zero =>
    rintro t ⟨_,_,_,_,_,_,_,_,_,_,_,ht⟩
    exact (Bool.false_ne_true ht).elim
  | succ k ih =>
    rintro t ⟨x,z,F,L,U,B,C,n,p,fresh,H,ht⟩
    change tick (walk k) (2^(x+F)) (2^z) L U B C n p fresh = true at ht
    rcases H.next ht with hcov | hnext
    · obtain ⟨j,hj,hj',he⟩ := pointIndex a d _ t (H.full hb hb' hcov)
      exact ⟨j,hj,by omega,he⟩
    · obtain ⟨j,hj,hj',he⟩ := ih (t+1) hnext
      exact ⟨j,hj,by omega,he⟩

lemma interval_sound {lo hi a b : ℕ} {d : ℤ} (hd : 0 ≤ d) (hb : 1 ≤ b) (hb' : b ≤ 12)
    (hl : lo ≤ a) (hu : a ≤ hi) (ht : interval lo hi = true) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 107 ∧ dSeq a d j = (b : ℤ) := by
  apply run_sound a b d hb hb' 107 0
  refine ⟨a,0,hi-a,1,2^(hi-lo),2^hi,1,0,0,true,?_,?_⟩
  · change Frame [a] [d] d a 0 (hi-a) 1 (2^(hi-lo)) (2^hi) 1 0 0 true
    refine ⟨rfl, List.mem_cons_self, by simp, Nat.two_pow_pos _, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
    · intro i
      rw [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]
      omega
    · intro i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, List.mem_singleton]
      omega
    · intro i hi
      simp only [Nat.zero_testBit, List.mem_singleton, Bool.false_eq_true, false_iff]
      omega
    · intro i
      simp only [Nat.zero_testBit, List.mem_singleton, Bool.false_eq_true, false_or, true_and,
        eq_comm]
  · rw [show a + (hi-a) = hi by omega, pow_zero]
    simpa only [interval, Nat.shiftLeft_eq, one_mul] using ht

/- Four independent checks keep the kernel's reduction cache small. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
lemma small₁ : interval 0 190 = true := rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
lemma small₂ : interval 191 780 = true := rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
lemma small₃ : interval 781 1770 = true := rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
lemma small₄ : interval 1771 3160 = true := rfl

lemma small (a b : ℕ) (d : ℤ) (hd : 0 ≤ d) (hb : 1 ≤ b) (hb' : b ≤ 12)
    (ha : a ≤ 3160) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 107 ∧ dSeq a d j = (b : ℤ) := by
  by_cases h₁ : a ≤ 190
  · exact interval_sound hd hb hb' (Nat.zero_le a) h₁ small₁
  by_cases h₂ : a ≤ 780
  · exact interval_sound hd hb hb' (by omega) h₂ small₂
  by_cases h₃ : a ≤ 1770
  · exact interval_sound hd hb hb' (by omega) h₃ small₃
  exact interval_sound hd hb hb' (by omega) ha small₄

def tri (k : ℕ) := k * (k+1) / 2

lemma tri_succ (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  unfold tri
  rw [show (k+1)*(k+1+1) = k*(k+1) + 2*(k+1) by ring]
  omega

/-- From a large start the first k moves are precisely the descents of
sizes 1 through k. Above the last point there is then a gap of size k. -/
lemma initial (a : ℕ) (d : ℤ) (hd : 0 ≤ d) (k : ℕ) (ha : tri k < a) :
    let x := a - tri k
    (state a d k).1.getD 0 0 = x ∧
    (∀ v ∈ (state a d k).1, v = x ∨ x+k ≤ v) ∧
    (∀ i : ℕ, 0 < i → (-(i : ℤ) ∈ (state a d k).2 ↔ i ≤ k)) := by
  induction k with
  | zero =>
    simp only [state, tri, zero_mul, Nat.zero_div, Nat.sub_zero, List.mem_singleton]
    refine ⟨rfl,fun v hv => .inl hv,fun i hi => ?_⟩
    omega
  | succ k ih =>
    have ht := tri_succ k
    obtain ⟨hx,hgap,hn⟩ := ih (by omega)
    set x := a - tri k
    have hgt : k+1 < x := by omega
    have hstep : state a d (k+1) =
        ((x-(k+1)) :: (state a d k).1, -((k+1 : ℕ) : ℤ) :: (state a d k).2) := by
      apply step_down hx (by omega) hgt
      · intro hm
        rcases hgap _ hm with h|h <;> omega
      · rw [hn _ (by omega)]
        omega
      · intro i hi hi'
        exact .inr ((hn i hi).mpr (by omega))
    dsimp only
    rw [hstep, show a - tri (k+1) = x - (k+1) by omega]
    refine ⟨rfl,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · exact .inl rfl
      · rcases hgap _ hm with h|h <;> omega
    · intro i hi
      rw [List.mem_cons,hn _ hi]
      omega

/-- If b is available, a step either descends by a fresh difference or
uses a fresh positive difference at most b. -/
lemma step_bound {A : List ℕ} {D : List ℤ} {x b : ℕ}
    (hx : A.getD 0 0 = x) (hb : 1 ≤ b) (hbA : x+b ∉ A) (hbD : (b : ℤ) ∉ D) :
    ∃ y e, step (A,D) = (y :: A,e :: D) ∧ e ∉ D ∧
      ((1 ≤ y ∧ y < x ∧ e = (y : ℤ) - x) ∨
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ b ∧ y = x+i ∧ e = i) := by
  unfold step
  simp only [hx]
  set g := Nat.findGreatest (fun v => 1 ≤ v ∧ (v : ℤ)-x ∉ D ∧ v ∉ A) (x-1) with hg
  by_cases hg' : g ≠ 0
  · have hp := Nat.findGreatest_of_ne_zero hg.symm hg'
    have hle : g ≤ x-1 := Nat.findGreatest_le _
    rw [if_pos hg']
    exact ⟨_,_,rfl,hp.2.1,.inl ⟨hp.1,by omega,rfl⟩⟩
  · rw [if_neg hg']
    let S := {i : ℕ | 0 < i ∧ (i : ℤ) ∉ D ∧ x+i ∉ A}
    have hs : sInf S ∈ S := Nat.sInf_mem (firstRising A D x)
    have hle : sInf S ≤ b := Nat.sInf_le (show b ∈ S from ⟨hb,hbD,hbA⟩)
    exact ⟨_,_,rfl,hs.2.1,.inr ⟨_,hs.1,hle,rfl,rfl⟩⟩

/-- R is a reserve of labels that contains every missing positive label up
to b. Its sum bounds how far the walk can rise. In the interval up to
that bound there are no old positions above x. A descent has size at
least K+1 and clears every old position by more than the reserve sum.
It consumes the sole extra step, leaving no room for another descent. -/
lemma reserve (a : ℕ) (d : ℤ) (b K : ℕ) (hb : 1 ≤ b) (fuel : ℕ) :
    ∀ (t x : ℕ) (R : Finset ℕ) (credit : ℕ), R.card + credit ≤ fuel →
      (state a d t).1.getD 0 0 = x →
      (∀ i : ℕ, 1 ≤ i → i ≤ K → -(i : ℤ) ∈ (state a d t).2) →
      (∀ i : ℕ, 1 ≤ i → i ≤ b → (i : ℤ) ∉ (state a d t).2 → i ∈ R) →
      (∑ u ∈ R, u) ≤ K →
      x + (∑ u ∈ R, u) ≤ 2*K+1 →
      (credit = 0 → x + (∑ u ∈ R, u) ≤ K+1) →
      (∀ v ∈ (state a d t).1, v ≤ x ∨ x + (∑ u ∈ R, u) < v) →
      (∀ v ∈ (state a d t).1, x + (∑ u ∈ R, u) < v + K + 1) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ t + fuel + 1 ∧ dSeq a d j = (b : ℤ) := by
  induction fuel with
  | zero =>
    intro t x R credit hcard _ _ hmiss _ _ _ _ _
    apply pointIndex a d _ t
    by_contra h
    have hR := Finset.card_pos.mpr (show R.Nonempty from ⟨b,hmiss b hb le_rfl h⟩)
    omega
  | succ fuel ih =>
    intro t x R credit hcard hx hneg hmiss hsum hmax hcredit hgap hnear
    by_cases hfound : (b : ℤ) ∈ (state a d t).2
    · obtain ⟨j,hj,hj',he⟩ := pointIndex a d _ t hfound
      exact ⟨j,hj,by omega,he⟩
    have hbR := hmiss b hb le_rfl hfound
    have hbs : b ≤ ∑ u ∈ R, u := Finset.single_le_sum (f := fun i => i)
      (fun i _ => Nat.zero_le i) hbR
    have hfree : x+b ∉ (state a d t).1 := by
      intro hm
      rcases hgap _ hm with h|h <;> omega
    obtain ⟨y,e,he,heD,hstep⟩ := step_bound hx hb hfree hfound
    have hs : state a d (t+1) = (y :: (state a d t).1, e :: (state a d t).2) := he
    have hy : (state a d (t+1)).1.getD 0 0 = y := by rw [hs]; rfl
    have hneg' : ∀ i : ℕ, 1 ≤ i → i ≤ K → -(i : ℤ) ∈ (state a d (t+1)).2 := by
      intro i hi hi'
      rw [hs]
      exact List.mem_cons.mpr (.inr (hneg i hi hi'))
    have hmiss' (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ b) (h : (i : ℤ) ∉ (state a d (t+1)).2) :
        i ∈ R := by
      rw [hs] at h
      exact hmiss i hi hi' (fun hm => h (List.mem_cons.mpr (.inr hm)))
    rw [show t + (fuel+1) + 1 = (t+1) + fuel + 1 by omega]
    rcases hstep with ⟨hy1,hyx,hee⟩ | ⟨i,hi,hi',hyi,hei⟩
    · have hdrop : y + K + 1 ≤ x := by
        by_contra! hh
        apply heD
        rw [hee, show (y : ℤ) - x = -((x-y : ℕ) : ℤ) by omega]
        exact hneg (x-y) (by omega) (by omega)
      have hcost : 0 < credit := by
        by_contra! hh
        have := hcredit (by omega)
        omega
      apply ih (t+1) y R 0 (by omega) hy hneg' hmiss' hsum (by omega) (by omega)
      · intro v hv
        rw [hs] at hv
        rcases List.mem_cons.mp hv with rfl | hm
        · exact .inl le_rfl
        · have := hnear _ hm
          omega
      · intro v _
        omega
    · have hiR : i ∈ R := hmiss i hi hi' (by rwa [← hei])
      have hiC := Finset.card_erase_add_one hiR
      have hiS : (∑ u ∈ R.erase i, u) + i = ∑ u ∈ R, u :=
        Finset.sum_erase_add R (fun u => u) hiR
      apply ih (t+1) y (R.erase i) credit (by omega) hy hneg'
      · intro u hu hu' hm
        refine Finset.mem_erase.mpr ⟨?_,hmiss' u hu hu' hm⟩
        intro heq
        rw [hs] at hm
        exact hm (List.mem_cons.mpr (.inl (by omega)))
      · omega
      · omega
      · intro hc
        have := hcredit hc
        omega
      · intro v hv
        rw [hs] at hv
        rcases List.mem_cons.mp hv with rfl | hm
        · exact .inl le_rfl
        · rcases hgap _ hm with h|h <;> omega
      · intro v hv
        rw [hs] at hv
        rcases List.mem_cons.mp hv with rfl | hm
        · omega
        · have := hnear _ hm
          omega

lemma large (a b : ℕ) (d : ℤ) (hd : 0 ≤ d) (hb : 1 ≤ b) (hb' : b ≤ 12)
    (ha : 3160 < a) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.sqrt (2*a) + b + 2 ∧ dSeq a d j = (b : ℤ) := by
  let k := Nat.findGreatest (fun t => tri t < a) a
  have hk : 79 ≤ k := Nat.le_findGreatest (by omega) (show tri 79 < a from ha)
  have ht : tri k < a := Nat.findGreatest_spec (P := fun t => tri t < a)
    (Nat.zero_le a) (by change 0 < a; omega)
  have htri := tri_succ k
  have hu : a ≤ tri (k+1) := by
    by_contra! hh
    have : k+1 ≤ k := Nat.le_findGreatest (by omega) hh
    omega
  have hsqrt : k ≤ Nat.sqrt (2*a) := by
    apply Nat.le_sqrt.mpr
    have : k*k ≤ k*(k+1) := Nat.mul_le_mul_left k (by omega)
    unfold tri at ht
    omega
  have hsum : (∑ u ∈ Finset.Icc 1 b, u) ≤ 78 := by
    have hsub : Finset.Icc 1 b ⊆ Finset.Icc 1 12 := by
      intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    have h78 : (∑ u ∈ Finset.Icc 1 12, u : ℕ) = 78 := by decide
    rw [← h78]
    exact Finset.sum_le_sum_of_subset hsub
  obtain ⟨hx,hgap,hn⟩ := initial a d hd k ht
  have hres : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k+(b+1)+1 ∧ dSeq a d j = (b : ℤ) := by
    apply reserve a d b k hb (b+1) k (a-tri k) (Finset.Icc 1 b) 1
      (by rw [Nat.card_Icc]; omega) hx
    · exact fun i hi hi' => (hn i hi).mpr hi'
    · exact fun i hi hi' _ => Finset.mem_Icc.mpr ⟨hi,hi'⟩
    · omega
    · omega
    · omega
    · intro v hv
      rcases hgap _ hv with h|h <;> omega
    · intro v hv
      rcases hgap _ hv with h|h <;> omega
  obtain ⟨j,hj,hj',he⟩ := hres
  exact ⟨j,hj,by omega,he⟩

end A257879Coverage

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1.H3 := by
  intro a d b hd hb hb'
  rcases le_or_gt a 3160 with ha|ha
  · obtain ⟨j,hj,hj',he⟩ := A257879Coverage.small a b d hd hb hb' ha
    exact ⟨j,hj,hj'.trans (le_max_left _ _),he⟩
  · obtain ⟨j,hj,hj',he⟩ := A257879Coverage.large a b d hd hb hb' ha
    exact ⟨j,hj,hj'.trans (le_max_right _ _),he⟩
