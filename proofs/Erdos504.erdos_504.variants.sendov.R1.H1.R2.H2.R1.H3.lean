import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1
import Mathlib

/-!
# At most 50 points of grade 3 in the case `n = 7`

A branch and bound proof with linear programming duality, checked by the kernel. It shows the bound `N < 51` from the
triangle condition and the sign words. The opposite pairs and the lower bound for each slot are not used.

* A point has a sign word with period 26, sign change after 13 steps, and three sign changes in a half-turn.
  There are 312 such words (`W`), and different points have different words.
* A valid inequality (`Row`) says that at most `k` points have their word in a list `S`, provided that the
  words of `req` occur. There are three types: lists of words that exclude each other in pairs (possibly because
  of the triangle condition with a word of `req`), words that a word of `req` excludes, and cores. A core is a list
  of at most six words that cannot all occur; `run` proves this by propagation of the possible directions.
* A leaf of the tree is a nonnegative integer combination of valid inequalities. It is added in one natural
  number with one digit per word (`covS`, `covC`, `chk`), and it gives at most 50 points.
* The tree starts with word 0. If no rotation of word 0 occurs, one leaf (`root2`) is sufficient.

The checker is the one of our proof for the case `n = 8` (step R1.H1.R1.H2.R5.H3.R1.H1.R1.H1).
-/

-- Credit: @bigdegenenergy
-- The idea of a dual certificate tree with packed digits is due to @JuliBD (case n = 7 of the sibling step).

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H3

def RT : ℕ := 0xe000003800000f000003c00000f800003e00000fc00003f00000fe00003f80000ff00003fc0000ff80003fe0000ffc0003ff0000ffe0003ff8000fff0003ffc0007ff0001ffc7fe3ff1ff8ffc7ff0001ffc0007ff8001ffe0003ff8000ffe0001ff80007fe0000ff80003fe00007f80001fe00003f80000fe00001f800007e00000f800003e000007800001e000003800000e00000000000000000000000000000

def WT : ℕ := 0xff10023f8c010fe20047f84018fc70083f18021fc4008ff0c030fc200c7f04038f8f0103e38041f8c010fe20047f870183e18061f84018fe0c070f8201c7e04078f1f0203c78081f1c020fc60087f10023fc3c0c0f0e0307c300c3f08031fc1c0e0f060387c100e3f0303c3c080f1f0103e38fc100e3e04078f0103e38041f8c010fe20047f87c180e1e0607870183e18061f84018fe0f07038381c1e0c070f8201c7e0707838181e1e04078f80c1f0e0207c78041f8c7f08031f8201c7c080f1e0207c70083f18021fc4008ff0fc300c3e0c070f0303c380c1f0c030fc200c7f07c380c1e0e07070383c180e1f04038fc0f0f030383c1c0c0f0f0203c7c070f830183e1c040f8f00c3f0c020fc70043f88ff10023f84018fc100e3e04078f0103e38041f8c010fe20047f87f18021f860187c180e1e0607870183e18061f84018fe0fc70083e1c060f07038381c1e0c070f8201c7e07c78081e1e060707838181e1e04078f80f1f020387c180c1f0e0207c78071f820187e18041f8e00c7f08021fc60047f87f88011fc60087f08031f8e0107e18061f8201c7c78081f0e0307c180e1f0203c78f8101e1e06078381c1e0607878081f1c7e08070f8301c1e0e070383c1c060f870083f18fe10061f860183e1c0607878180e1f060187e18021fc47f88010fe30041f8e0103e3c04078f8100e3f04018fe10023fc3fc4008fe30043f84018fc70083f0c030fc100e3e3c040f870183e0c070f8101e3c7c080f0f0303c1c0e0f0303c3c040f8e3f040387c180e0f070381c1e0e0307c38041f8c7f08030fc300c1f0e0303c3c0c070f8300c3f0c010fe23fc40087f18020fc70081f1e0203c7c08071f8200c7f08011fe1fe20047f18021fc200c7e38041f860187e08071f1e0207c380c1f060387c080f1e3e0407878181e0e07078181e1e0207c71f8201c3e0c07078381c0e0f070183e1c020fc63f840187e18060f870181e1e060387c18061f860087f11fe20043f8c0107e38040f8f0101e3e04038fc10063f84008ff0fe30043f1c020fc300c3e3c040f870183e0c070f1f0203c3c0c0f070383c0c0f0e3f040387c180e0f070381c1e0e0307c31fc200c3f0c0307c380c0f0f0301c3e0c030fc23fc40087f18020fc70081f1e0203c7c08071f8200c7f07e38041f1e0207c380c1e3e0407878181e0e07071f8201c3e0c07078381c0e0f063f840187e18060f870181e1e060387c11fe20043f8c0107e38040f8f0101e3e04038fc0f8f0103c7c080f0f03038fc100e1f060383c1c0c7f08030fc300c1f0e0303c3c08ff10021fc60083f1c0207c78080f1f01e3e04071f8201c3e0c063f840187e18060f87011fe20043f8c0107e38040f8f00e3f04031fc200c3f0c023fc40087f18020fc70063f84011fe20043f8c008ff1

def NW : ℕ := 312

def LIM : ℕ := 51

def GR : ℕ := 3

def B : ℕ := 16777216

seal B RT WT NW LIM GR

/-- The triangle condition on the directions of `x → y`, `y → z`, `z → x`. -/
def T (a b c : ℕ) : Prop :=
  let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 13 - p
  let u := turn a b
  let v := turn b c
  let w := turn c a
  (2 ≤ u ∧ u ≤ 13 ∧ 2 ≤ v ∧ v ≤ 13 ∧ 2 ≤ w ∧ w ≤ 13) ∨
  (13 ≤ u ∧ u + 2 ≤ 2 * 13 ∧ 13 ≤ v ∧ v + 2 ≤ 2 * 13 ∧ 13 ≤ w ∧ w + 2 ≤ 2 * 13)

instance (a b c : ℕ) : Decidable (T a b c) := by unfold T; infer_instance

/-- Third directions of the triangles with first directions `a`, `b`, as a bit set. -/
def R (a b : ℕ) : ℕ := (RT >>> (52 * ((b + 26 - a) % 26) + 26 - a)) % 67108864

seal R

lemma R_spec : ∀ a < 26, ∀ b < 26, ∀ c < 26, T a b c → (R a b).testBit c = true := by
  decide +kernel

lemma T_rot : ∀ a < 26, ∀ b < 26, ∀ c < 26, T a b c →
    T ((a + 25) % 26) ((b + 25) % 26) ((c + 25) % 26) := by
  decide +kernel

def inner (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, b, S => bif Nat.beq S 0 then 0 else
      (bif Nat.beq (S % 2) 1 then R a b else 0) ||| inner a n (b + 1) (S / 2)

def outer (S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, A => bif Nat.beq A 0 then 0 else
      (bif Nat.beq (A % 2) 1 then inner a 26 0 S else 0) ||| outer S n (a + 1) (A / 2)

def third (A S : ℕ) : ℕ := outer S 26 0 A

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

lemma ne_zero_of_bit {S j : ℕ} (h : S.testBit j = true) : S ≠ 0 := by
  rintro rfl; simp at h

lemma inner_spec (a c : ℕ) : ∀ n b S j, j < n → S.testBit j = true →
    (R a (b + j)).testBit c = true → (inner a n b S).testBit c = true := by
  intro n
  induction n with
  | zero => intro b S j hj; omega
  | succ n ih =>
    intro b S j hj hS hR
    rw [inner, beq_false (ne_zero_of_bit hS), cond_false, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero =>
      left
      rw [Nat.testBit_zero, decide_eq_true_eq] at hS
      rw [hS]
      simpa using hR
    | succ j =>
      right
      rw [Nat.testBit_succ] at hS
      exact ih (b + 1) (S / 2) j (by omega) hS (by rwa [show b + 1 + j = b + (j + 1) by ring])

lemma outer_spec (S c : ℕ) : ∀ n a A j, j < n → A.testBit j = true →
    (inner (a + j) 26 0 S).testBit c = true → (outer S n a A).testBit c = true := by
  intro n
  induction n with
  | zero => intro b A j hj; omega
  | succ n ih =>
    intro a A j hj hS hR
    rw [outer, beq_false (ne_zero_of_bit hS), cond_false, Nat.testBit_or, Bool.or_eq_true]
    cases j with
    | zero =>
      left
      rw [Nat.testBit_zero, decide_eq_true_eq] at hS
      rw [hS]
      simpa using hR
    | succ j =>
      right
      rw [Nat.testBit_succ] at hS
      exact ih (a + 1) (A / 2) j (by omega) hS (by rwa [show a + 1 + j = a + (j + 1) by ring])

lemma third_spec {A S a b c : ℕ} (ha : a < 26) (hb : b < 26) (hc : c < 26)
    (hA : A.testBit a = true) (hS : S.testBit b = true) (h : T a b c) :
    (third A S).testBit c = true := by
  apply outer_spec S c 26 0 A a ha hA
  apply inner_spec _ c 26 0 S b hb hS
  rw [Nat.zero_add, Nat.zero_add]
  exact R_spec a ha b hb c hc h

/-- Reverse all directions of a bit set (bits from 26 on are not used). -/
def opp (m : ℕ) : ℕ := (m <<< 13) ||| (m >>> 13)

lemma opp_spec {m d : ℕ} (hd : d < 26) (h : m.testBit ((d + 13) % 26) = true) :
    (opp m).testBit d = true := by
  rw [opp, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true]
  by_cases h15 : d < 13
  · right
    rwa [Nat.mod_eq_of_lt (by omega), add_comm] at h
  · left
    rw [show (d + 13) % 26 = d - 13 by omega] at h
    simp [h]; omega

/-- The word number `v`: bit `t` is set when `t` and `t + 1` are true. -/
def W (v : ℕ) : ℕ := (WT >>> (26 * v)) % 67108864

seal W

def cmp (u v : ℕ) : ℕ := W u &&& opp (W v)

structure Conf (N : ℕ) where
  ix : Fin N → ℕ
  d : Fin N → Fin N → ℕ
  ixlt : ∀ x, ix x < NW
  inj : Function.Injective ix
  dlt : ∀ x y, x ≠ y → d x y < 26
  rev : ∀ x y, x ≠ y → d y x = (d x y + 13) % 26
  mem : ∀ x y, x ≠ y → (W (ix x)).testBit (d x y) = true
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x)

lemma cmp_spec {N : ℕ} (c : Conf N) {x y : Fin N} (h : x ≠ y) :
    (cmp (c.ix x) (c.ix y)).testBit (c.d x y) = true := by
  rw [cmp, Nat.testBit_and, c.mem x y h, Bool.true_and]
  apply opp_spec (c.dlt x y h)
  rw [← c.rev x y h]
  exact c.mem y x h.symm

def get : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], u, v => cmp u v
  | e :: t, u, v => bif Nat.beq e.1 u && Nat.beq e.2.1 v then e.2.2 else get t u v

def Val {N : ℕ} (c : Conf N) (st : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ e ∈ st, ∀ x y, x ≠ y → c.ix x = e.1 → c.ix y = e.2.1 → e.2.2.testBit (c.d x y) = true

lemma get_spec {N : ℕ} (c : Conf N) : ∀ st, Val c st → ∀ x y, x ≠ y →
    (get st (c.ix x) (c.ix y)).testBit (c.d x y) = true := by
  intro st
  induction st with
  | nil => intro _ x y h; exact cmp_spec c h
  | cons e t ih =>
    intro hv x y h
    rw [get]
    cases hb : (Nat.beq e.1 (c.ix x) && Nat.beq e.2.1 (c.ix y)) with
    | false => exact ih (fun e' he' => hv e' (List.mem_cons_of_mem _ he')) x y h
    | true =>
      rw [Bool.and_eq_true] at hb
      exact hv e (List.mem_cons_self) x y h (Nat.eq_of_beq_eq_true hb.1).symm
        (Nat.eq_of_beq_eq_true hb.2).symm

/-- Constraint propagation on the directions between the points of `C`. -/
def run (C : List ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => false
  | n + 1, s, st =>
    Nat.blt (s % 16) C.length && Nat.blt (s / 16 % 16) C.length && Nat.blt (s / 256 % 16) C.length &&
    !Nat.beq (C.getD (s % 16) 0) (C.getD (s / 16 % 16) 0) &&
    !Nat.beq (C.getD (s / 16 % 16) 0) (C.getD (s / 256 % 16) 0) &&
    !Nat.beq (C.getD (s % 16) 0) (C.getD (s / 256 % 16) 0) &&
    (let u := C.getD (s % 16) 0
     let v := C.getD (s / 16 % 16) 0
     let w := C.getD (s / 256 % 16) 0
     let m := third (get st u v) (get st v w) &&& get st w u
     Nat.beq m 0 || run C n (s / 4096) ((w, u, m) :: (u, w, opp m) :: st))

lemma nbeq {a b : ℕ} (h : (!Nat.beq a b) = true) : a ≠ b := by
  rintro rfl; simp at h

lemma getD_mem {C : List ℕ} {i : ℕ} (h : i < C.length) : C.getD i 0 ∈ C := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

lemma run_sound {N : ℕ} (c : Conf N) (C : List ℕ) (pres : ∀ v ∈ C, ∃ x, c.ix x = v) :
    ∀ n s st, Val c st → run C n s st = true → False := by
  intro n
  induction n with
  | zero => intro s st _ h; simp [run] at h
  | succ n ih =>
    intro s st hv h
    rw [run] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, n1⟩, n2⟩, n3⟩, h⟩ := h
    have m1 := getD_mem (Nat.le_of_ble_eq_true l1)
    have m2 := getD_mem (Nat.le_of_ble_eq_true l2)
    have m3 := getD_mem (Nat.le_of_ble_eq_true l3)
    have n1 := nbeq n1
    have n2 := nbeq n2
    have n3 := nbeq n3
    generalize C.getD (s % 16) 0 = u at *
    generalize C.getD (s / 16 % 16) 0 = v at *
    generalize C.getD (s / 256 % 16) 0 = w at *
    obtain ⟨y, hy⟩ := pres v m2
    have key : ∀ z x : Fin N, z ≠ x → c.ix z = w → c.ix x = u →
        (third (get st u v) (get st v w) &&& get st w u).testBit (c.d z x) = true := by
      intro z x hzx hz hx
      have hxy : x ≠ y := by rintro rfl; exact n1 (hx.symm.trans hy)
      have hyz : y ≠ z := by rintro rfl; exact n2 (hy.symm.trans hz)
      subst hz hx hy
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨third_spec (c.dlt _ _ hxy) (c.dlt _ _ hyz) (c.dlt _ _ hzx) (get_spec c st hv _ _ hxy)
        (get_spec c st hv _ _ hyz) (c.tri x y z hxy hyz hzx.symm), get_spec c st hv _ _ hzx⟩
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx⟩ := pres u m1
      obtain ⟨z, hz⟩ := pres w m3
      have := key z x (by rintro rfl; exact n3 (hx.symm.trans hz)) hz hx
      rw [Nat.eq_of_beq_eq_true h] at this
      simp at this
    · refine ih _ _ ?_ h
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · intro z x hzx hz hx; exact key z x hzx hz hx
      rcases List.mem_cons.mp he with rfl | he
      · intro x z hxz hx hz
        apply opp_spec (c.dlt x z hxz)
        rw [← c.rev x z hxz]
        exact key z x hxz.symm hz hx
      · exact hv e he

def bad3 (f u v : ℕ) : Bool := Nat.beq (third (cmp f u) (cmp u v) &&& cmp v f) 0

lemma bad3_sound {N : ℕ} (c : Conf N) {x y z : Fin N} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z)
    (h : bad3 (c.ix x) (c.ix y) (c.ix z) = true) : False := by
  have h := Nat.eq_of_beq_eq_true h
  have : (third (cmp (c.ix x) (c.ix y)) (cmp (c.ix y) (c.ix z)) &&&
      cmp (c.ix z) (c.ix x)).testBit (c.d z x) = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨third_spec (c.dlt _ _ h1) (c.dlt _ _ h2) (c.dlt _ _ h3.symm) (cmp_spec c h1)
      (cmp_spec c h2) (c.tri x y z h1 h2 h3), cmp_spec c h3.symm⟩
  rw [h] at this
  simp at this

/-- A valid inequality: at most `k` points have their word in `S` when all words of `req` occur. -/
structure Row where
  k : ℕ
  S : List ℕ
  req : List ℕ
  C : List ℕ
  s : ℕ

def pw (req : List ℕ) : List ℕ → Bool
  | [] => true
  | u :: t => t.all (fun v => !Nat.beq u v && (Nat.beq (cmp u v) 0 ||
      req.any (fun f => !Nat.beq f u && !Nat.beq f v && bad3 f u v))) && pw req t

def rowOk (r : Row) : Bool :=
  r.S.all (fun v => Nat.blt v NW) &&
  match r.C with
  | [] => (Nat.beq r.k 1 && pw r.req r.S) ||
      r.S.all (fun v => r.req.any (fun f => !Nat.beq f v && Nat.beq (cmp f v) 0))
  | a :: C => (a :: C).all (fun v => r.S.contains v || r.req.contains v) &&
      decide r.S.Nodup && Nat.beq (r.k + 1) r.S.length && run (a :: C) 12 r.s []

def RowV {N : ℕ} (c : Conf N) (k : ℕ) (S : List ℕ) : Prop :=
  (∀ v ∈ S, v < NW) ∧ ∑ x, S.count (c.ix x) ≤ k

lemma sum_count {N : ℕ} (c : Conf N) {S : List ℕ} (hS : S.Nodup) :
    ∑ x, S.count (c.ix x) = (Finset.univ.filter (fun x => c.ix x ∈ S)).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun x _ => hS.count)

lemma sum_count_zero {N : ℕ} (c : Conf N) {S : List ℕ} (h : ∀ x, c.ix x ∉ S) :
    ∑ x, S.count (c.ix x) = 0 :=
  Finset.sum_eq_zero (fun x _ => List.count_eq_zero_of_not_mem (h x))

lemma pw_spec (req : List ℕ) : ∀ S, pw req S = true → S.Pairwise (fun u v => u ≠ v ∧
    (cmp u v = 0 ∨ ∃ f ∈ req, f ≠ u ∧ f ≠ v ∧ bad3 f u v = true)) := by
  intro S
  induction S with
  | nil => intro _; exact List.Pairwise.nil
  | cons u t ih =>
    intro h
    rw [pw, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    intro v hv
    have := h.1 v hv
    rw [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at this
    refine ⟨nbeq this.1, ?_⟩
    rcases this.2 with h | ⟨f, hf, h⟩
    · exact Or.inl (Nat.eq_of_beq_eq_true h)
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact Or.inr ⟨f, hf, nbeq h.1.1, nbeq h.1.2, h.2⟩

lemma pw_sound {N : ℕ} (c : Conf N) {req S : List ℕ} (h : pw req S = true)
    (hreq : ∀ f ∈ req, ∃ x, c.ix x = f) : ∑ x, S.count (c.ix x) ≤ 1 := by
  have hp := pw_spec req S h
  rw [sum_count c (hp.imp (fun h => h.1)), Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  rw [Finset.mem_filter] at hx hy
  have kill : ∀ x y : Fin N, x ≠ y → (cmp (c.ix x) (c.ix y) = 0 ∨
      ∃ f ∈ req, f ≠ c.ix x ∧ f ≠ c.ix y ∧ bad3 f (c.ix x) (c.ix y) = true) → False := by
    rintro x y hxy (h | ⟨f, hf, h1, h2, h⟩)
    · have := cmp_spec c hxy
      rw [h] at this; simp at this
    · obtain ⟨z, rfl⟩ := hreq f hf
      exact bad3_sound c (by rintro rfl; exact h1 rfl) hxy (by rintro rfl; exact h2 rfl) h
  have hne : c.ix x ≠ c.ix y := fun h => hxy (c.inj h)
  have tot : ∀ (l : List ℕ), l.Pairwise (fun u v => u ≠ v ∧
      (cmp u v = 0 ∨ ∃ f ∈ req, f ≠ u ∧ f ≠ v ∧ bad3 f u v = true)) →
      ∀ u ∈ l, ∀ v ∈ l, u ≠ v → (cmp u v = 0 ∨ ∃ f ∈ req, f ≠ u ∧ f ≠ v ∧ bad3 f u v = true) ∨
        (cmp v u = 0 ∨ ∃ f ∈ req, f ≠ v ∧ f ≠ u ∧ bad3 f v u = true) := by
    intro l hl
    induction hl with
    | nil => intro u hu; simp at hu
    | cons h1 _ ih =>
      intro u hu v hv huv
      rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd rfl huv
      · exact Or.inl (h1 v hv').2
      · exact Or.inr (h1 u hu').2
      · exact ih u hu' v hv' huv
  rcases tot S hp _ hx.2 _ hy.2 hne with h | h
  · exact kill x y hxy h
  · exact kill y x (Ne.symm hxy) h

lemma row_sound {N : ℕ} (c : Conf N) (r : Row) (h : rowOk r = true)
    (hreq : ∀ f ∈ r.req, ∃ x, c.ix x = f) : RowV c r.k r.S := by
  obtain ⟨k, S, req, C, s⟩ := r
  rw [rowOk, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun v hv => Nat.le_of_ble_eq_true (h.1 v hv), ?_⟩
  have h := h.2
  cases C with
  | nil =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · rw [show k = 1 from Nat.eq_of_beq_eq_true h1]
      exact pw_sound c h2 hreq
    · rw [sum_count_zero c]
      · exact Nat.zero_le _
      · intro x hx
        rw [List.all_eq_true] at h
        have := h _ hx
        rw [List.any_eq_true] at this
        obtain ⟨f, hf, h'⟩ := this
        obtain ⟨z, rfl⟩ := hreq f hf
        rw [Bool.and_eq_true] at h'
        have := cmp_spec c (x := z) (y := x) (by rintro rfl; exact nbeq h'.1 rfl)
        rw [Nat.eq_of_beq_eq_true h'.2] at this
        simp at this
  | cons a C =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h3 : k + 1 = S.length := Nat.eq_of_beq_eq_true h3
    change ∑ x, S.count (c.ix x) ≤ k
    rw [sum_count c h2]
    by_cases hall : ∀ v ∈ S, ∃ x, c.ix x = v
    · exact (run_sound c (a :: C) (fun v hv => (h1 v hv).elim (hall v) (hreq v)) 12 s []
        (fun e he => by simp at he) h4).elim
    · push Not at hall
      obtain ⟨v, hv, hno⟩ := hall
      have hle : (Finset.univ.filter (fun x => c.ix x ∈ S)).card ≤ (S.toFinset.erase v).card := by
        apply Finset.card_le_card_of_injOn c.ix
        · intro x hx
          have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          rw [Finset.mem_coe, Finset.mem_erase, List.mem_toFinset]
          exact ⟨hno x, hx⟩
        · exact fun x _ y _ h => c.inj h
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv), List.toFinset_card_of_nodup h2] at hle
      omega

/-- Packed left side of an inequality (one digit per word), its right side, and an overflow digit. -/
def pk : List ℕ → ℕ
  | [] => 0
  | v :: t => (B ^ v + B ^ (NW + 1)) + pk t

def rv (S : List ℕ) (k : ℕ) : ℕ := pk S + k * (B ^ NW + B ^ (NW + 1))

def Good {N : ℕ} (c : Conf N) (acc : ℕ) : Prop :=
  ∃ (g : ℕ → ℕ) (r t : ℕ), acc = ∑ v ∈ Finset.range NW, g v * B ^ v + r * B ^ NW + t * B ^ (NW + 1) ∧
    (∀ v, g v ≤ t) ∧ r ≤ t ∧ ∑ x, g (c.ix x) ≤ r

lemma good_zero {N : ℕ} (c : Conf N) : Good c 0 := ⟨fun _ => 0, 0, 0, by simp, by simp, le_rfl, by simp⟩

lemma good_add {N : ℕ} (c : Conf N) {a b : ℕ} (ha : Good c a) (hb : Good c b) : Good c (a + b) := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := ha
  obtain ⟨g', r', t', h1', h2', h3', h4'⟩ := hb
  refine ⟨fun v => g v + g' v, r + r', t + t', ?_, fun v => Nat.add_le_add (h2 v) (h2' v),
    Nat.add_le_add h3 h3', ?_⟩
  · rw [h1, h1']; simp only [add_mul, Finset.sum_add_distrib]; ring
  · rw [Finset.sum_add_distrib]; exact Nat.add_le_add h4 h4'

lemma good_mul {N : ℕ} (c : Conf N) (w : ℕ) {a : ℕ} (ha : Good c a) : Good c (w * a) := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := ha
  refine ⟨fun v => w * g v, w * r, w * t, ?_, fun v => Nat.mul_le_mul_left _ (h2 v),
    Nat.mul_le_mul_left _ h3, ?_⟩
  · rw [h1]; simp only [mul_assoc, ← Finset.mul_sum]; ring
  · rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ h4

lemma pk_eq : ∀ S : List ℕ, (∀ v ∈ S, v < NW) →
    pk S = ∑ v ∈ Finset.range NW, S.count v * B ^ v + S.length * B ^ (NW + 1) := by
  intro S
  induction S with
  | nil => intro _; simp [pk]
  | cons a t ih =>
    intro h
    rw [pk, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    have e : ∀ v, (a :: t).count v * B ^ v = t.count v * B ^ v + if a = v then B ^ v else 0 := by
      intro v
      rw [List.count_cons]
      by_cases hv : a = v
      · simp [hv, add_mul]
      · simp [hv]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range,
      h a List.mem_cons_self, if_true, List.length_cons]
    ring

lemma good_row {N : ℕ} (c : Conf N) {k : ℕ} {S : List ℕ} (h : RowV c k S) : Good c (rv S k) := by
  refine ⟨fun v => S.count v, k, S.length + k, ?_, fun v => ?_, by omega, h.2⟩
  · rw [rv, pk_eq S h.1]; ring
  · have := List.count_le_length (a := v) (l := S)
    change S.count v ≤ S.length + k
    omega

/-- All digits are at least `D`, and the right side is less than `D * LIM`. -/
def chk (D : ℕ) : ℕ → ℕ → Bool
  | 0, a => Nat.blt (a % B) (D * LIM) && Nat.blt (a / B) B
  | n + 1, a => Nat.ble D (a % B) && chk D n (a / B)

lemma chk_sound (D : ℕ) : ∀ (n : ℕ) (g : ℕ → ℕ) (r t : ℕ), (∀ v, g v < B) → r < B →
    chk D n (∑ v ∈ Finset.range n, g v * B ^ v + r * B ^ n + t * B ^ (n + 1)) = true →
    (∀ v < n, D ≤ g v) ∧ r < D * LIM := by
  intro n
  induction n with
  | zero =>
    intro g r t _ hr h
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, pow_one, chk,
      Bool.and_eq_true] at h
    refine ⟨fun v hv => by omega, ?_⟩
    have := Nat.le_of_ble_eq_true h.1
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at this
    omega
  | succ n ih =>
    intro g r t hg hr h
    have e : ∑ v ∈ Finset.range (n + 1), g v * B ^ v + r * B ^ (n + 1) + t * B ^ (n + 1 + 1)
        = g 0 + B * (∑ v ∈ Finset.range n, g (v + 1) * B ^ v + r * B ^ n + t * B ^ (n + 1)) := by
      rw [Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum]
      have : ∀ v, B * (g (v + 1) * B ^ v) = g (v + 1) * B ^ (v + 1) := fun v => by ring
      simp only [this]
      ring
    rw [e, chk, Bool.and_eq_true] at h
    have hB : 0 < B := by decide +kernel
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0), Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt (hg 0), zero_add] at h
    obtain ⟨h1, h2⟩ := ih (fun v => g (v + 1)) r t (fun v => hg _) hr h.2
    refine ⟨fun v hv => ?_, h2⟩
    cases v with
    | zero => exact Nat.le_of_ble_eq_true h.1
    | succ v => exact h1 v (by omega)

lemma top_lt (D : ℕ) : ∀ n a, chk D n a = true → a / B ^ (n + 1) < B := by
  intro n
  induction n with
  | zero =>
    intro a h
    rw [chk, Bool.and_eq_true] at h
    simpa using Nat.le_of_ble_eq_true h.2
  | succ n ih =>
    intro a h
    rw [chk, Bool.and_eq_true] at h
    have := ih _ h.2
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

lemma good_chk {N : ℕ} (c : Conf N) {D acc : ℕ} (h : Good c acc)
    (hc : chk D NW acc = true) : N < LIM := by
  obtain ⟨g, r, t, h1, h2, h3, h4⟩ := h
  have ht : t < B := by
    refine lt_of_le_of_lt ?_ (top_lt D NW acc hc)
    rw [Nat.le_div_iff_mul_le (pow_pos (by decide +kernel) _), h1]
    exact Nat.le_add_left _ _
  rw [h1] at hc
  obtain ⟨h5, h6⟩ := chk_sound D NW g r t (fun v => lt_of_le_of_lt (h2 v) ht) (lt_of_le_of_lt h3 ht) hc
  have : ∑ _x : Fin N, D ≤ ∑ x, g (c.ix x) := Finset.sum_le_sum (fun x _ => h5 _ (c.ixlt x))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h7 : N * D < D * LIM := lt_of_le_of_lt (this.trans h4) h6
  rw [mul_comm] at h7
  exact lt_of_mul_lt_mul_left h7 (Nat.zero_le _)

def covS (q : ℕ) : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | S :: t, ws => (ws % q) * rv S 1 + covS q t (ws / q)

def covC (F : List ℕ) : List Row → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: t, cs, 0 => (bif r.req.all (fun f => F.contains f) then (cs % 4096) * rv r.S r.k else 0)
      + covC F t (cs / 1048576) (cs / 4096 % 256)
  | _ :: t, cs, j + 1 => covC F t cs j

def covF (D k : ℕ) : List ℕ → ℕ
  | [] => 0
  | f :: t => D * rv [f] k + covF D k t

def Claim (F X : List ℕ) : Prop :=
  ∀ (N : ℕ) (c : Conf N), (∀ f ∈ F, ∃ x, c.ix x = f) → (∀ v ∈ X, ∀ x, c.ix x ≠ v) → N < LIM

lemma branch {F X : List ℕ} (v : ℕ) (h1 : Claim (v :: F) X) (h2 : Claim F (v :: X)) : Claim F X := by
  intro N c hF hX
  by_cases h : ∃ x, c.ix x = v
  · exact h1 N c (fun f hf => (List.mem_cons.mp hf).elim (fun e => e ▸ h) (hF f)) hX
  · push Not at h
    exact h2 N c hF (fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ h) (hX u))

def leafOk (st : List (List ℕ)) (F X : List ℕ) (co : List Row) (D q ws cs j : ℕ) : Bool :=
  Nat.blt 0 D && F.all (fun v => Nat.blt v NW) && X.all (fun v => Nat.blt v NW) &&
  chk D NW (covS q st ws + (covC F co cs j + (covF D 1 F + covF D 0 X)))

lemma good_covS {N : ℕ} (c : Conf N) (q : ℕ) : ∀ (st : List (List ℕ)),
    (∀ S ∈ st, rowOk ⟨1, S, [], [], 0⟩ = true) → ∀ ws, Good c (covS q st ws) := by
  intro st
  induction st with
  | nil => intro _ ws; exact good_zero c
  | cons S t ih =>
    intro hst ws
    have h1 : RowV c 1 S := row_sound c ⟨1, S, [], [], 0⟩ (hst S List.mem_cons_self)
      (fun f hf => absurd hf List.not_mem_nil)
    have h2 := ih (fun S hS => hst S (List.mem_cons_of_mem _ hS)) (ws / q)
    rw [covS]
    exact good_add c (good_mul c (ws % q) (good_row c h1)) h2

lemma good_covC {N : ℕ} (c : Conf N) {F : List ℕ} (hF : ∀ f ∈ F, ∃ x, c.ix x = f) :
    ∀ co : List Row, (∀ r ∈ co, rowOk r = true) → ∀ cs j, Good c (covC F co cs j) := by
  intro co
  induction co with
  | nil => intro _ cs j; rw [covC]; exact good_zero c
  | cons r t ih =>
    intro hco cs j
    have ih := ih (fun r hr => hco r (List.mem_cons_of_mem _ hr))
    cases j with
    | succ j => rw [covC]; exact ih cs j
    | zero =>
      rw [covC]
      refine good_add c ?_ (ih _ _)
      cases hr : r.req.all (fun f => F.contains f) with
      | false => exact good_zero c
      | true =>
        rw [cond_true]
        have h1 : RowV c r.k r.S := row_sound c r (hco r List.mem_cons_self) (by
          intro f hf
          rw [List.all_eq_true] at hr
          exact hF f (List.contains_iff_mem.mp (hr f hf)))
        exact good_mul c (cs % 4096) (good_row c h1)

lemma good_covF {N : ℕ} (c : Conf N) (D k : ℕ) : ∀ F : List ℕ, (∀ f ∈ F, RowV c k [f]) →
    Good c (covF D k F) := by
  intro F
  induction F with
  | nil => intro _; rw [covF]; exact good_zero c
  | cons f t ih =>
    intro h
    rw [covF]
    exact good_add c (good_mul c D (good_row c (h f List.mem_cons_self)))
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

lemma leaf {st : List (List ℕ)} (hst : ∀ S ∈ st, rowOk ⟨1, S, [], [], 0⟩ = true) {co : List Row}
    (hco : ∀ r ∈ co, rowOk r = true) {F X : List ℕ} (D q ws cs j : ℕ)
    (h : leafOk st F X co D q ws cs j = true) : Claim F X := by
  intro N c hF hX
  rw [leafOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have g1 := good_covS c q st hst ws
  have g2 := good_covC c hF co hco cs j
  have g3 := good_covF c D 1 F (by
    intro f hf
    refine ⟨fun v hv => ?_, pw_sound c (req := []) rfl (fun f hf => absurd hf List.not_mem_nil)⟩
    rw [List.mem_singleton] at hv
    rw [hv]; exact Nat.le_of_ble_eq_true (h2 f hf))
  have g4 := good_covF c D 0 X (by
    intro f hf
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [List.mem_singleton] at hv
      rw [hv]; exact Nat.le_of_ble_eq_true (h3 f hf)
    · rw [sum_count_zero c]
      intro x hx
      rw [List.mem_singleton] at hx
      exact hX f hf x hx)
  exact good_chk c (good_add c g1 (good_add c g2 (good_add c g3 g4))) h4

def st0 : List (List ℕ) := [[0,1,2,3], [0,1,3,193,195,196], [0,3,193,194,196,197], [0,192,193,194], [1,2,3,7,8,9], [1,3,7,9,195,196,199,200], [1,2,4,5,7,8], [1,4,7,195,198,199], [2,5,6,8], [3,9,196,197,200,201], [4,5,7,8,14,15,17,18], [4,7,14,17,198,199,203,204], [4,5,10,11,14,15], [4,10,14,198,202,203], [5,6,8,15,16,18], [5,6,11,12,15,16], [6,12,13,16], [7,8,9,17,18,19], [7,9,17,19,199,200,204,205], [9,19,200,201,205,206], [11,12,15,16,26,27,30,31], [11,12,21,22,26,27], [12,13,16,27,28,31], [12,13,22,23,27,28], [13,23,24,28], [15,16,18,30,31,33], [17,18,19,32,33,34], [17,19,32,34,204,205,210,211], [19,34,205,206,211,212], [10,11,20,21,25,26], [10,20,25,202,207,208], [20,21,25,26,41,42,46,47], [20,25,41,46,207,208,214,215], [20,21,35,36,41,42], [20,35,41,207,213,214], [21,22,26,27,42,43,47,48], [21,22,36,37,42,43], [22,23,27,28,43,44,48,49], [22,23,37,38,43,44], [23,24,28,44,45,49], [23,24,38,39,44,45], [24,39,40,45], [26,27,30,31,47,48,51,52], [27,28,31,48,49,52], [10,11,14,15,25,26,29,30], [10,14,25,29,202,203,208,209], [14,15,17,18,29,30,32,33], [14,17,29,32,203,204,209,210], [25,26,29,30,46,47,50,51], [25,29,46,50,208,209,215,216], [29,30,32,33,50,51,53,54], [29,32,50,53,209,210,216,217], [30,31,33,51,52,54], [32,33,34,53,54,55], [32,34,53,55,210,211,217,218], [34,55,211,212,218,219], [35,36,41,42,63,64,69,70], [35,41,63,69,213,214,221,222], [35,36,56,57,63,64], [35,56,63,213,220,221], [36,37,42,43,64,65,70,71], [36,37,57,58,64,65], [37,38,43,44,65,66,71,72], [37,38,58,59,65,66], [38,39,44,45,66,67,72,73], [38,39,59,60,66,67], [39,40,45,67,68,73], [39,40,60,61,67,68], [40,61,62,68], [41,42,46,47,69,70,74,75], [41,46,69,74,214,215,222,223], [42,43,47,48,70,71,75,76], [43,44,48,49,71,72,76,77], [44,45,49,72,73,77], [47,48,51,52,75,76,79,80], [48,49,52,76,77,80], [51,52,54,79,80,82], [53,54,55,81,82,83], [53,55,81,83,217,218,225,226], [55,83,218,219,226,227], [56,57,63,64,92,93,99,100], [56,57,84,85,92,93], [56,63,92,99,220,221], [56,84,92,220], [57,58,64,65,93,94,100,101], [57,58,85,86,93,94], [58,59,65,66,94,95,101,102], [58,59,86,87,94,95], [59,60,66,67,95,96,102,103], [59,60,87,88,95,96], [60,61,67,68,96,97,103,104], [60,61,88,89,96,97], [61,62,68,97,98,104], [61,62,89,90,97,98], [62,90,91,98], [63,64,69,70,99,100,105,106], [63,69,99,105,221,222], [64,65,70,71,100,101,106,107], [65,66,71,72,101,102,107,108], [66,67,72,73,102,103,108,109], [67,68,73,103,104,109], [69,70,74,75,105,106,110,111], [69,74,105,110,222,223], [70,71,75,76,106,107,111,112], [71,72,76,77,107,108,112,113], [72,73,77,108,109,113], [46,47,50,51,74,75,78,79], [46,50,74,78,215,216,223,224], [74,75,78,79,110,111,114,115], [74,78,110,114,223,224], [75,76,79,80,111,112,115,116], [76,77,80,112,113,116], [50,51,53,54,78,79,81,82], [50,53,78,81,216,217,224,225], [78,79,81,82,114,115,117,118], [78,81,114,117,224,225], [79,80,82,115,116,118], [81,82,83,117,118,119], [81,83,117,119,225,226], [83,119,226,227], [84,85,92,93,128,135], [84,85,120,128], [85,86,93,94,128,129,135,136], [85,86,120,121,128,129], [86,87,94,95,129,130,136,137], [86,87,121,122,129,130], [87,88,95,96,130,131,137,138], [87,88,122,123,130,131], [88,89,96,97,131,132,138,139], [88,89,123,124,131,132], [89,90,97,98,132,133,139,140], [89,90,124,125,132,133], [90,91,98,133,134,140], [90,91,125,126,133,134], [91,126,127,134], [92,93,99,100,135,141], [93,94,100,101,135,136,141,142], [94,95,101,102,136,137,142,143], [95,96,102,103,137,138,143,144], [96,97,103,104,138,139,144,145]]

def st1 : List (List ℕ) := [[97,98,104,139,140,145], [99,100,105,106,141,146], [100,101,106,107,141,142,146,147], [101,102,107,108,142,143,147,148], [102,103,108,109,143,144,148,149], [103,104,109,144,145,149], [105,106,110,111,146,150], [106,107,111,112,146,147,150,151], [107,108,112,113,147,148,151,152], [108,109,113,148,149,152], [110,111,114,115,150,153], [111,112,115,116,150,151,153,154], [112,113,116,151,152,154], [114,115,117,118,153,155], [115,116,118,153,154,155], [117,118,119,155], [120,121,128,129,164,171], [120,121,156,164], [121,122,129,130,164,165,171,172], [121,122,156,157,164,165], [122,123,130,131,165,166,172,173], [122,123,157,158,165,166], [123,124,131,132,166,167,173,174], [123,124,158,159,166,167], [124,125,132,133,167,168,174,175], [124,125,159,160,167,168], [125,126,133,134,168,169,175,176], [125,126,160,161,168,169], [126,127,134,169,170,176], [126,127,161,162,169,170], [127,162,163,170], [128,129,135,136,171,177], [129,130,136,137,171,172,177,178], [130,131,137,138,172,173,178,179], [131,132,138,139,173,174,179,180], [132,133,139,140,174,175,180,181], [133,134,140,175,176,181], [135,136,141,142,177,182], [136,137,142,143,177,178,182,183], [137,138,143,144,178,179,183,184], [138,139,144,145,179,180,184,185], [139,140,145,180,181,185], [141,142,146,147,182,186], [142,143,147,148,182,183,186,187], [143,144,148,149,183,184,187,188], [144,145,149,184,185,188], [146,147,150,151,186,189], [147,148,151,152,186,187,189,190], [148,149,152,187,188,190], [150,151,153,154,189,191], [151,152,154,189,190,191], [153,154,155,191], [156,157,164,165,228,256], [156,157,192,228], [157,158,165,166,228,230,256,258], [157,158,192,194,228,230], [158,159,166,167,230,233,258,261], [158,159,194,197,230,233], [159,160,167,168,233,237,261,265], [159,160,197,201,233,237], [160,161,168,169,237,242,265,270], [160,161,201,206,237,242], [161,162,169,170,242,248,270,276], [161,162,206,212,242,248], [162,163,170,248,255,276], [162,163,212,219,248,255], [163,219,227,255], [164,165,171,172,256,277], [165,166,172,173,256,258,277,279], [166,167,173,174,258,261,279,282], [167,168,174,175,261,265,282,286], [168,169,175,176,265,270,286,291], [169,170,176,270,276,291], [171,172,177,178,277,292], [172,173,178,179,277,279,292,294], [173,174,179,180,279,282,294,297], [174,175,180,181,282,286,297,301], [175,176,181,286,291,301], [177,178,182,183,292,302], [178,179,183,184,292,294,302,304], [179,180,184,185,294,297,304,307], [180,181,185,297,301,307], [182,183,186,187,302,308], [183,184,187,188,302,304,308,310], [184,185,188,304,307,310], [186,187,189,190,308,311], [187,188,190,308,310,311], [189,190,191,311], [192,193,194,228,229,230], [193,194,196,197,229,230,232,233], [193,195,196,229,231,232], [195,196,199,200,231,232,235,236], [195,198,199,231,234,235], [196,197,200,201,232,233,236,237], [198,199,203,204,234,235,239,240], [198,202,203,234,238,239], [199,200,204,205,235,236,240,241], [200,201,205,206,236,237,241,242], [204,205,210,211,240,241,246,247], [205,206,211,212,241,242,247,248], [202,207,208,238,243,244], [207,208,214,215,243,244,250,251], [207,213,214,243,249,250], [210,211,217,218,246,247,253,254], [211,212,218,219,247,248,254,255], [213,214,221,222,249,250], [213,220,221,249], [214,215,222,223,250,251], [217,218,225,226,253,254], [218,219,226,227,254,255], [215,216,223,224,251,252], [216,217,224,225,252,253], [228,229,230,256,257,258], [229,230,232,233,257,258,260,261], [229,231,232,257,259,260], [231,232,235,236,259,260,263,264], [231,234,235,259,262,263], [232,233,236,237,260,261,264,265], [234,235,239,240,262,263,267,268], [234,238,239,262,266,267], [235,236,240,241,263,264,268,269], [236,237,241,242,264,265,269,270], [202,203,208,209,238,239,244,245], [238,239,244,245,266,267,272,273], [238,243,244,266,271,272], [203,204,209,210,239,240,245,246], [239,240,245,246,267,268,273,274], [240,241,246,247,268,269,274,275], [241,242,247,248,269,270,275,276], [243,244,250,251,271,272], [243,249,250,271], [208,209,215,216,244,245,251,252], [244,245,251,252,272,273], [209,210,216,217,245,246,252,253], [245,246,252,253,273,274], [246,247,253,254,274,275], [247,248,254,255,275,276], [256,257,258,277,278,279], [257,258,260,261,278,279,281,282], [257,259,260,278,280,281]]

def st2 : List (List ℕ) := [[259,260,263,264,280,281,284,285], [259,262,263,280,283,284], [260,261,264,265,281,282,285,286], [262,263,267,268,283,284,288,289], [262,266,267,283,287,288], [263,264,268,269,284,285,289,290], [264,265,269,270,285,286,290,291], [266,267,272,273,287,288], [266,271,272,287], [267,268,273,274,288,289], [268,269,274,275,289,290], [269,270,275,276,290,291], [277,278,279,292,293,294], [278,279,281,282,293,294,296,297], [278,280,281,293,295,296], [280,281,284,285,295,296,299,300], [280,283,284,295,298,299], [281,282,285,286,296,297,300,301], [283,284,288,289,298,299], [283,287,288,298], [284,285,289,290,299,300], [285,286,290,291,300,301], [292,293,294,302,303,304], [293,294,296,297,303,304,306,307], [293,295,296,303,305,306], [295,296,299,300,305,306], [295,298,299,305], [296,297,300,301,306,307], [302,303,304,308,309,310], [303,304,306,307,309,310], [303,305,306,309], [308,309,310,311]]

def st : List (List ℕ) := st0 ++ (st1 ++ (st2))

set_option maxRecDepth 20000 in
lemma st0_ok : st0.all (fun S => rowOk ⟨1, S, [], [], 0⟩) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st1_ok : st1.all (fun S => rowOk ⟨1, S, [], [], 0⟩) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st2_ok : st2.all (fun S => rowOk ⟨1, S, [], [], 0⟩) = true := by decide +kernel

def co0 : List Row := [⟨0,[1,2,3,192,193,194,195,196,197],[0],[],0⟩, ⟨1,[161,242,248,275,276],[286],[],0⟩, ⟨4,[9,225,246,276,289],[286],[276,246,289,9,225,286],379236150982743056⟩, ⟨4,[60,65,86,158,302],[131],[86,131,60,302,158,65],379236150982743056⟩, ⟨4,[20,63,223,244,249],[],[249,244,223,20,63],18006283265⟩, ⟨0,[167,168,169,174,175,176,180,181,260,261,264,265,269,270,281,282,285,290,291,296,297,300,301],[286],[],0⟩, ⟨0,[87,88,89,95,96,97,122,123,124,130,132,137,138,139,165,166,167,172,173,174,178,179,180],[131],[],0⟩, ⟨1,[170,241,242,248,276],[286],[],0⟩, ⟨5,[9,31,32,212,237,238],[],[9,32,212,238,31,237],379236150982743056⟩, ⟨5,[22,74,99,142,150,251],[],[99,74,150,22,251,142],379236150982743056⟩, ⟨0,[95,96,97,102,103,104,108,109,137,138,139,143,145,148,149,178,179,180,183,184,185,187,188],[144],[],0⟩, ⟨0,[157,158,159,165,166,167,192,193,194,196,197,228,229,232,233,256,257,258,260,261],[230],[],0⟩, ⟨1,[44,65,71,72,101],[60],[],0⟩, ⟨5,[73,76,82,99,144,152],[],[152,76,73,99,82,144],379236150982743056⟩, ⟨0,[3,9,19,159,160,161,196,197,200,205,206,232,233,236,237,241,242],[201],[],0⟩, ⟨0,[161,162,163,169,170,176,241,242,247,248,254,255,269,270,275,290,291],[276],[],0⟩, ⟨0,[38,39,40,59,61,66,67,68,87,88,89,95,96,97,102,103,104],[60],[],0⟩, ⟨1,[83,219,226,227,255],[210],[],0⟩, ⟨1,[232,236,263,268],[286],[],0⟩, ⟨1,[259,278,280,293],[286],[],0⟩, ⟨4,[234,244,274,284,287],[],[287,284,274,234,244],18006283265⟩, ⟨0,[89,90,91,97,98,124,125,126,132,134,139,140,167,168,169,174,175,176,180,181],[133],[],0⟩, ⟨0,[14,17,19,29,32,34,50,53,55,203,204,205,209,211,216,217,218,239,240,241,245,246,247,252,253,254],[210],[],0⟩, ⟨1,[124,125,160,161],[286],[],0⟩, ⟨4,[140,144,152,171,307],[286],[307,144,140,171,152,286],379236150982743056⟩, ⟨4,[24,27,37,67,77],[],[24,27,37,77,67],18006283265⟩, ⟨1,[5,6,8,12,16],[29],[],0⟩, ⟨0,[50,51,52,53,54,55,78,79,80,81,83,114,115,116,117,118,119],[82],[],0⟩, ⟨0,[10,11,14,15,17,18,25,26,30,32,33,46,47,50,51,53,54,202,203,204,208,209,210,215,216,217],[29],[],0⟩, ⟨0,[48],[29,82],[29,48,82],528⟩, ⟨0,[218],[29,82],[29,82,218],528⟩, ⟨3,[62,67,88,145],[133],[62,67,88,145,133],18006283265⟩, ⟨5,[4,22,25,35,65,82],[],[22,25,35,82,4,65],379236150982743056⟩, ⟨0,[11,12,13,21,23,26,27,28,36,37,38,42,43,44,47,48,49],[22],[],0⟩, ⟨1,[27,31,51,52,54],[14],[],0⟩, ⟨1,[34,53,54,55,211],[14],[],0⟩, ⟨4,[80,81,110,151,155],[],[155,81,80,110,151],18006283265⟩, ⟨0,[38,39,40,44,45,49,66,67,68,72,77,102,103,104,108,109,113],[73],[],0⟩, ⟨0,[4,5,7,8,10,11,15,17,18,25,26,29,30,32,33,198,199,202,203,204,208,209,210],[14],[],0⟩, ⟨1,[210,211,218,240,246],[276],[],0⟩, ⟨1,[167,229,230,258,261],[201],[],0⟩, ⟨3,[149,182,304,311],[151],[311,151,149,182,304],18006283265⟩, ⟨3,[6,7,10,33],[27],[6,7,10,33,27],18006283265⟩, ⟨4,[229,235,265,279,280],[],[229,279,280,265,235],18006283265⟩, ⟨0,[106,107,108,111,112,113,115,116,146,147,148,150,152,153,154,186,187,189,190,191],[151],[],0⟩, ⟨0,[11,12,13,15,16,21,22,23,26,28,30,31,42,43,44,47,48,49,51,52],[27],[],0⟩, ⟨4,[278,284,301,304,305],[],[305,304,301,278,284],18006283265⟩, ⟨4,[4,25,35,225,238],[235],[238,25,4,225,35,235],379236150982743056⟩, ⟨0,[195,196,198,199,200,203,204,205,231,232,234,236,239,240,241,259,260,262,263,264,267,268,269],[235],[],0⟩, ⟨1,[113,147,151,152,186],[144],[],0⟩, ⟨1,[182,186,292,302],[144],[],0⟩, ⟨4,[73,76,82,99,152],[144],[152,76,73,99,82,144],379236150982743056⟩, ⟨3,[140,152,171,307],[144,286],[307,144,140,171,152,286],379236150982743056⟩, ⟨5,[73,74,99,142,150,302],[],[150,142,99,73,302,74],379236150982743056⟩, ⟨4,[9,125,158,237,280],[131],[158,237,125,280,9,131],379236150982743056⟩, ⟨3,[140,158,276,307],[286,144],[140,286,307,158,276,144],379236150982743056⟩, ⟨3,[31,32,46,82],[76],[82,32,31,46,76],18006283265⟩, ⟨2,[7,230,231],[0,201],[0,230,231,201,7],18006283265⟩, ⟨0,[42,43,44,47,48,49,51,52,70,71,72,75,77,79,80,106,107,108,111,112,113,115,116],[76],[],0⟩, ⟨1,[206,212,247,248,254],[32],[],0⟩]

def co1 : List Row := [⟨4,[140,144,158,276,307],[286],[140,286,307,158,276,144],379236150982743056⟩, ⟨4,[31,76,82,212,251],[32],[82,32,31,251,212,76],379236150982743056⟩, ⟨4,[229,246,276,289,307],[286],[289,286,276,229,307,246],379236150982743056⟩, ⟨0,[14,15,17,18,19,29,30,33,34,50,51,53,54,55,203,204,205,209,210,211,216,217,218],[32],[],0⟩, ⟨3,[80,81,110,155],[151],[155,81,80,110,151],18006283265⟩, ⟨1,[25,26,29,42,47],[223],[],0⟩, ⟨5,[22,25,35,65,86,150],[],[35,65,22,150,86,25],379236150982743056⟩, ⟨0,[41,46,50,69,74,78,105,110,114,214,215,216,222,224,250,251,252],[223],[],0⟩, ⟨4,[74,225,246,251,289],[4],[251,246,225,4,289,74],379236150982743056⟩, ⟨0,[1,2,5,7,8,10,11,14,15,17,18,195,198,199,202,203,204],[4],[],0⟩, ⟨0,[36,37,38,42,43,44,57,58,59,64,66,70,71,72,93,94,95,100,101,102,106,107,108],[65],[],0⟩, ⟨1,[264,269,280,284,285],[234],[],0⟩, ⟨4,[127,133,160,248,291],[],[127,133,160,291,248],18006283265⟩, ⟨0,[195,198,199,202,203,204,231,235,238,239,240,259,262,263,266,267,268],[234],[],0⟩, ⟨4,[9,32,212,237,240],[],[212,237,9,240,32],18006283265⟩, ⟨0,[87,88,89,122,124,130,131,132,157,158,159,165,166,167,172,173,174],[123],[],0⟩, ⟨3,[76,101,144,152],[73],[152,76,73,101,144],18006283265⟩, ⟨4,[123,129,156,230,277],[],[156,129,277,123,230],18006283265⟩, ⟨4,[74,99,142,150,251],[22],[99,74,150,22,251,142],379236150982743056⟩, ⟨4,[34,81,227,248,253],[],[227,248,34,253,81],18006283265⟩, ⟨3,[58,84,129,141],[63],[84,63,141,58,129],18006283265⟩, ⟨0,[35,36,41,42,56,57,64,69,70,92,93,99,100,105,106,213,214,220,221,222],[63],[],0⟩, ⟨1,[200,205,231,235,236],[4],[],0⟩, ⟨1,[179,294,304,306,307],[286],[],0⟩, ⟨0,[1,2,3,4,5,8,9,14,15,17,18,19,195,196,198,199,200,203,204,205],[7],[],0⟩, ⟨0,[202,203,207,208,209,214,215,216,238,239,243,245,250,251,252,266,267,271,272,273],[244],[],0⟩, ⟨1,[34,204,210,211,240],[201],[],0⟩, ⟨1,[49,73,77,109],[65],[],0⟩, ⟨1,[85,86,129,136,137],[65],[],0⟩, ⟨1,[99,105,135,141],[65],[],0⟩, ⟨5,[60,99,142,171,279,302],[],[171,142,302,60,99,279],379236150982743056⟩, ⟨5,[140,142,171,279,280,302],[],[302,279,171,140,280,142],379236150982743056⟩]

def co : List Row := co0 ++ (co1)

set_option maxRecDepth 20000 in
lemma co0_ok : co0.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma co1_ok : co1.all (rowOk) = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma st_ok : ∀ S ∈ st, rowOk ⟨1, S, [], [], 0⟩ = true := by
  intro S h
  simp only [st, List.mem_append] at h
  rcases h with h | h | h
  · exact List.all_eq_true.mp st0_ok S h
  · exact List.all_eq_true.mp st1_ok S h
  · exact List.all_eq_true.mp st2_ok S h

set_option maxRecDepth 20000 in
lemma co_ok : ∀ r ∈ co, rowOk r = true := by
  intro r h
  simp only [co, List.mem_append] at h
  rcases h with h | h
  · exact List.all_eq_true.mp co0_ok r h
  · exact List.all_eq_true.mp co1_ok r h

def orb0 : List ℕ := [0,2,6,13,24,40,62,84,91,119,120,127,155,156,163,191,192,220,227,249,271,287,298,305,309,311]

set_option maxRecDepth 20000 in
lemma g0 : leafOk st [223,144,131,286,0] [] co 4 5 0x90a7b32b3627caf9037a613e488d776af1cc1a961f2a2c1e4fd4624135d4cf97be1598c753ef1359edadbe1b28665327e3da4f0b70f1e0b788bb0d210cbe41a1572c7a945f46403dc01de5d6fb7b024d4555bd5328e0c68f20d98 0x400001000013600403004000040200101004 0 = true ∧
    leafOk st [230,144,131,286,0] [223] co 4 5 0x26fbb927ec7b5fdc16bc92b3fb5a35e0b7d2ba95b3c7678340625ce3c5e7223a1acd7ea53a2f546b4679bae245350ce6a25fece1d4848fd6176cec510c8ec530ebdf73f9a853ef2bf7666a34a0e17d7553837d358c67b1eb1a91b 0x400004000010000100001000040000404004 0 = true ∧
    leafOk st [144,131,286,0] [230,223] co 24 23 0x36a7c49a6c9dc39f22b526988c139de76d304f496e40b60d9f2d33c7748757523d66312a09cc91203f0060563f4f5641f25e4b96c2f41945faa31b5933deea7684a0e39e1ced320ac9d08d70a65f2a76f48a03faddd0a62311d3fbcaef461f800c659853035a2bbc2e053943087ed2a962ae540bbb8a571890ff31e0af8bca33ad03fd33ac89fe599dd51837891ced7d9cea5aa49ef22444b8d99afcc1052f90298e538f368ac3cb2a0a09843e0ac5d4 0xe0000100001000080000600001000032601803018000180300300018 0 = true ∧
    leafOk st [131,286,0] [144] co 38 39 0xc863d58ce8025c0320f75583b64d217c70c34183e3fad1f3388267c5c2d179d662ef18b6fcebe70513dd58afcdefff64dfbf101ea41656c56e2613c82b06276af29b1caf0caa217d90c44571c032c2fc36a287f37cb9289159b4a31463170f7f48de3f98409b6ff36b7378f9f2074ea36611c44ba8f9415944deffa15d5cd0a314111c026f5a2a3a0c7ceb9d73a2cb873c912b1a32ed0995d537090b2c0d254c67bc204b411448b5a7234cda3e86f272d8db6a23f91cfe96c928b30f57af8d2daeb67ca86d9d4c165498690b674 0x26000260000200008000040000400026 0 = true ∧
    leafOk st [65,123,286,0] [131] co 9 9 0x5049706511dee51c70ad62c1adece9cab0f225a8f773b2f0a8452171ad942b2958956b45c0fb90b408c4cd6fbaf6a3cedd4ba8180dde9f26f47688516d57ca5a5df66d74f43cc1f2bc24a51a93f0ef00bc32c5d2cb74e361d51ecc8f0228b397b205fab75b93078849eaf61b0110b5ad55a177295cfe8a21cb98af6 0x3000010000500002000010b00904009320020d00904009 0 = true ∧
    leafOk st [7,123,286,0] [65,131] co 24 25 0x77aa06a03209924695d653cded67f19c0bb77f9ce0eecc6e5bab6d69fefe0e82ba89bf0feadd5f7f706caf0a22d69971becbace18d6ce045c6fe9c964e69f3af4ea95a5a0818ce768ef8ad4e543906d816fa0f127e3d2ca4942cec6e80e8f45121c165b985951f09f454802c67fa57b363096fb8b549abe4ce957f426b8cc72e4fe677ba5732eb810a2acf9e37a4fbc9a29f709ef316cf7f59199b72b0ecdf1410aa1b26e768f65c0fbdf9c5c33140ff2e85b52132 0x180000507018260061e0180300500018 0 = true ∧
    leafOk st [123,286,0] [7,65,131] co 13 14 0x7e4835b556e659dd14498b91280851774b2ee35cb3d91f49d9ca11d3ecf85e6ab6a125adaf4340893b37adc3e93cde01dc3a807c5e42853ae85df3d96820b0c3bbb5c6f35f5977a0f75a2d0b2b762730616172b8d2ce2c92753c307e1307f48a7b11767b329d32cd2cfa4f05f47a8029d87ecf2e8e135d1c098a4ea7c913db59932daeedb486b86bdbdb22429eac1e167bfbf000 0xd00003360030d00d0400d 0 = true ∧
    leafOk st [244,235,286,0] [123,131] co 15 16 0xf0000000000ff000f000000000000000000f0000000000000000000000f00000a500000000000000000a326640305000c000003033903c0300c000000500600036003000002500700000000f0055a0000c0400380236010a800f000090500a0055546600a5000301a0000503705610551505000c00000904003330045000a02030f60036000006333c00030c00c0000000000ff000f000000000000 0xf180030b00f16003000031200f0400f 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g1 : leafOk st [32,235,286,0] [244,123,131] co 11 12 0x3e959d3839806719f918212ee84874e2b7cb5c66b038d8f6b869aeddd2395191a5d6dcb2929e06c3618ba66a9dd075f795f67cda1511e4697f190c37687975c6bf9e10af9e47abcc529954a993008728633558ae9cdf8a0e26bae0fdbb5bb8bbfe2c7fbea2a7bb2d99396de96a41e02eea4f7e491e63bbcadca241e95df29e25a898ee37fb1d39ff6c037b00 0xb000010000100005000010a00b2a00b030020000b 0 = true ∧
    leafOk st [235,286,0] [32,244,123,131] co 8 9 0x132eb36dd432d0486e1170241022a5d18091841414808dd3da84cc4ab4aca36b6671b0fe38bb4a2a98a2bcfb662dbdfc99e4264af4deaa083eef65549a9b7082bd7d48160470764cfa09748290d1757b15557679715d359cb8946b6d1ee85f953e47cee7f5499ec7817913667582b31dc60b7f50ae62da64240ae356 0x8000022900804008 0 = true ∧
    leafOk st [210,133,286,0] [235,123,131] co 4 5 0x2c86130948a376c19e1899421e4aed3189f5198bb5d00a83f4e231d9d2a872a5bcd73b3a5cb540120d362301534b46ce4974834007c66c21aa4167d5656c6d2ece5bee75f44c91091403ca636ff7793adf6eff20cbec72afff12d 0x400004000010000100001000040b00404004 0 = true ∧
    leafOk st [133,286,0] [210,235,123,131] co 64 65 0xb58b13efc4df03c9d24ccdf2c38fb9144f3ec37bc00f0a71a3818b99a3e3a99c9d08f8ea00c356d641c3d4b9b2d1e4ab1c95eca23ebe020c92e610975fbc2e250843fb0729ababd6c40cc38624162fc2766b410ebb804526a172d88cf61cf194a458f066b0b92b6770475dccbff3ddd72c9296df73a0ba26fe9c1e20c11f51f079d82e95aa65ac984bff5cf6913bafe52044b118e77104d0908db87dca09ff89b8d08b8d862c0bc3027c6af255e00634f0dd108e53d2c0bcbfe13d2c1d3b83c56a6a7a8cb8bad5ccdb44e785761ca030e07f8274a32370f296b4bb51b01b43ea09833505cf413ae09664c 0x90001209040010090d04004040 0 = true ∧
    leafOk st [286,0] [133,235,123,131] co 36 37 0x8c8a236e80e7643d615fae0cb3b943bb866d7b60708890e9142eeca6d3bc0f7322e3a05f2d772bb4c1dd8239527f00e3c9033ded16ed48c325beb6aeaa048cf53dcf60ea98e85709bb32014314a537dc5a228c9493dfeed99069f21f63f9558a76f1f29578ed0131abdb1ef8005fea7e29f7805f6416947e206b16d04781bd227a15236dfeac6ca0ac3f7c38696f19fbe75a87475b2bd3742995baef4f9e711bb76d4f289f1b3781464c236a3c3657bcc6ece77be0d0e616e705d7e49ecd5d48010aa038a57a1b826add5 0x10000200018030120d02404024 0 = true ∧
    leafOk st [27,151,60,276,201,0] [286] co 7 8 0x682d400c0240244028a091a00800020280920c0202044a020001c100000400008000808000000060000000008100001a02045062840000741a22ae000000000300201c00000080810000460224380080881c0000020c40e001c004000001c031e00140400000e000040c0000000000142680000000 0x70000700001000020000200001000031600700007000070d007 0 = true ∧
    leafOk st [76,151,60,276,201,0] [27,286] co 5 6 0xf856fbee7e9eab2140bf8f01c4efbf73875e0d3909766f6f9b883045475ca98b19c84f8d239e008f4745a16471110d0fa053df433cec2d1ee84612d0a48b496d98c8b3b8fb382fe001874bd23a4d9fb4ab229ceec71b4701bb649adf296119843324be000 0x500001000020b0051b00500005000050d005 0 = true ∧
    leafOk st [151,60,276,201,0] [76,27,286] co 2 3 0x33f2662d462471e203830bf451e3e000586c29a85206c85145308c6afeefe7205868ed55d428efb206c1ed062a95858365cc7b873123e2abe2a47406126 0x1130021b00200002000020d002 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g2 : leafOk st [60,276,201,0] [151,286] co 6 7 0x57291ed45c0d47aa5061526002b3f22cc6db80bea9176c7b41f91dbeefb62ea698f026eae8228e1ba53a5e6636e634eabf483a484d55fb1e988270945284e13cc277bb4cd2f176bb5a2a6e1fc4662c4f3cbdf8b955746bf873795ab10883024d4fab8d308153b8002a6c33d4c7 0x6000060000600001000010b006 0 = true ∧
    leafOk st [276,201,0] [60,286] co 5 6 0x124fcd7f0449e6f16c4eff5ed86ab9defdb9dc9896fc6b1e11a13149360d07642044131bd87185e5cb3c5403c512d98a851eddc81d4606e208281e1669734af49638f8c2a2276d784bc4e2cfdb48fb4349bdc17228d20388bad623045cba4e6018f6340400 0x11e005000050d005 0 = true ∧
    leafOk st [201,0] [276,286] co 48 39 0x8dbee85eb0bb23d4e297c3623baa97cd9d6f0f7b705669b5b1f98bed98595319fe6cb2b7c788e9db6dd9ee1dd912e043308e3fb49695227c67f6929ecca3164685e4d96f430ff2605f3168a548271ac39d807ac7fd57f76b999154b5dd61c972520c8e4fc944c1cee8192fd584cfaab2059d37722832ddf92d9cd9a4d128ba31e0cdacd833e7c224857bcf191a9838fc55c575c2531ffffb8b6fdc8d7a1d8ded5e22270fdb8cb4b723ef89dd9720053110f964c991f29739e822864d2a3bc2ab63b8e60c9babb3bb90978944c2a7 0x81c00510001190300d030 0 = true ∧
    leafOk st [14,73,0] [201,286] co 6 7 0x98b118033fa8bd3daa741fb6acd52a0cc5310c9a0bf45595788976aeab801dd416dd90a6b711563b83a84de654d7dd44ffcbdf8699cfeae598931d4f0fa95b0150362ced590af39ce119aa45dbc1253ac3129cc1eb03631789bc095d17ae8b1eba7ca3a0cb9b355baf47dd2b1 0x60000600001000060000221006 0 = true ∧
    leafOk st [234,73,0] [14,201,286] co 14 15 0x14007005ea672fd0ef1565d6fb90284470cf93e51d28c9cec797c7c1e4eac1cb194cf0d58c56b0c80e24f212e3ac70b9002885b3116d7419b778507a5faab6419fbe45b4f29ba5ca0da99cb81b4a4a4ac5837a9fc3e5a96cad322255d2994d44982ef14d29d47d3639b6419cec508f928ab4341f97631a1622de88675959622f2a9bde28910c185e700548908501dcacdc986f976e1c1ff50 0xe00002000082100e2400e 0 = true ∧
    leafOk st [65,4,73,0] [234,14,201,286] co 3 4 0xc2a10040c8600200100130408240645101400000000004400a0054421112c261084c101012424000001001102000018484203400100218480090000000000000260c001000b0000304c300000000 0x300003000011e00324003 0 = true ∧
    leafOk st [63,131,22,4,73,0] [65,234,14,201,286] co 15 16 0xd0020a50d0505030c0032500a300a0001c049040aa501000a00a50002d02102000000500010300000000002001200c5000000000c801180607090409ea050e5a00800200000016000a30000050121000010000000102003909050000000070550e0f000000e01000f000000001e000008200000040000000000010e000000000b00fa500000000000000000f0003000f0000d0000f00000000000000 0xf00005000010900f0e0021000f0300f1a00f0500f 0 = true ∧
    leafOk st [131,22,4,73,0] [63,65,234,14,201,286] co 26 27 0x42070be968effd783117684ecfbd3843fbe36e6cd34af50f8d02c3de60a0d6318a7f933f7d0762c011586416f78e10251d2912565b7bec5b152e9b7af399c1add96abfc521bb57949113c9e327ccc4278f1ad3a826a53c39cc84b455b165b4546207e3d6b9db255515a2bf7608f0ede2dd189284cb2d244b25aedd98fee0540832016900dbe6c3cb7b25780eb636368b4fc22b56594437a0b10adc79287cebeb6d0027b2872f05b0e1bae3cc32df500b3cb54b7e4e889f91fe 0x40801a000020d0011001a0301a1a01a0501a 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma g3 : leafOk st [22,4,73,0] [131,65,234,14,201,286] co 8 9 0x600fec8b9a135efc8bc215cbac622a60e0e1844efe1ad78720ec4f8b050717e163c70946b119c2b73c61d045fdf1b430e64ba67b4142827bd9d94da6fb0e60b79051d294d8b9039ea1c20662776d656cf5c9a358306162405cbc97c7d1cf348cf517b881bc3b0c5ebba931993c8dc54204cf4c186cd81f3d73a37ea 0x104001070081f0080300820008 0 = true ∧
    leafOk st [4,73,0] [22,65,234,14,201,286] co 22 23 0x16cd2aec03110bd4f35f2deeab3bc1e552255f5410d25273c22c6b25d94029d75515cf6acf6aefba439a296a7a4eb98c3e03b32ae193efb77169372108a5b239909155e5c8d03d28329b7f2e9749382534d792cd86377794fddf295ba7d3f86a154df7dce96ce932bfd0eabfee8ead81b214dbf4e9c68abf99c06845a3b8a3bbd216bd4c5e390a2b13703c25fa225428f86c49048d1feb9d2a95195b60fcb1a283087f8257dedfea4d7d1adf73777b94 0x4060161f01624016 0 = true ∧
    leafOk st [73,0] [4,234,14,201,286] co 5 6 0x2db98778f40198db0a4bbe036013aabd2ff533a64ce1c503ae83893cf2127e00a251cb6df5aa06e9c93a5a93a9f2f8aaa660f3799239de60be315e3feddd7793c50d49e5ceb16395ac738b0b6b00d5824c312148d14e64f3b2c2a412841266c686ad570000 0x12700524005 0 = true ∧
    leafOk st [29,82,0] [73,201,286] co 6 7 0xa046e1f2d40b961ed92ef60b84ca0374bd9f32492b809e62eb9b9bf10095034caf309b003c08897c1889149c4d3c903f4fcceb1715de7a8f49000849e9e2a2bd665e17f2004e5d65ab54fe6e007a442c5f7280100413ffa9d38214c4c4aa58e689653681137d8785a9b79a73305 0x6000060000600006000061500103006 0 = true ∧
    leafOk st [22,82,0] [29,73,201,286] co 3 4 0xc003069000004000c0001262100f03cce000400000024424c50080000000c0c040020030c0c0c000003c0008c103030c000000030c00210121000000008000600000800c0003024c00303c000000 0x3050031a003 0 = true ∧
    leafOk st [82,0] [22,29,73,201,286] co 15 16 0x1b30020100d136051860208c0000001000000000000d078300f0000e00f0f0f0ff02000c00000001000000eb00100f0090000000f00000000000000ff00010400000000f06000f00f000f00000000000002c2db0000000f0f000000900f000f00000000000000001002200000f006200000000000000000e00d07400f0000f0000000000760000461000100310bd027446222d010ed0110000000000 0x11200f1a00f 0 = true ∧
    leafOk st [0] [82,73,201,286] co 150 141 0x100c88afb3864549caa7bce841999ca3ab07a9aa9b2746da0b5875b77d0a683851f11a4a3da3e852fae08420c6280104a35620001b433f99cccb591085900af138b97409755f64aad06c0ce2a2496b8e90f60e959f95040eb184a3b76a5316d86b6a04c3ff6aa1dec6af38f8c43026a0ce3075189d86b9e4d1ca50114f2054a2bf07eded1d6fb4393555435f08bf69624e2e62adcd7aaae49499086c8b032e3c5541b44df1919c71ddad716c67c9f12304efecde5a921849bead13dec80a396c1a7386b0d48a2d6e9ec7e7c4ce7533845b211f7f54967a096e673f078f22a81117b74329e0a7c834d6087eba4fabac2803df653952dfc29fba58a5d7757d842c3684f3f0e6aaedf0b08f3190056dc2e87a5456c56da8 0x96 0 = true ∧
    leafOk st [] orb0 co 3 3 0x363fd6bdcdb1634e09676c24ccd293140ab9715be6ad4921776382471fdccf7b602c65f56222daf7bcf8e30020e7aad150fa0f34ffca3ca96ee2fa44ce2 0x0 100000 = true := by decide +kernel

lemma n4 : Claim [223,144,131,286,0] [] := leaf st_ok co_ok _ _ _ _ _ g0.1

lemma n6 : Claim [230,144,131,286,0] [223] := leaf st_ok co_ok _ _ _ _ _ g0.2.1

lemma n7 : Claim [144,131,286,0] [230,223] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.1

lemma n5 : Claim [144,131,286,0] [223] := branch 230 n6 n7

lemma n3 : Claim [144,131,286,0] [] := branch 223 n4 n5

lemma n8 : Claim [131,286,0] [144] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.1

lemma n2 : Claim [131,286,0] [] := branch 144 n3 n8

lemma n11 : Claim [65,123,286,0] [131] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.1

lemma n13 : Claim [7,123,286,0] [65,131] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.1

lemma n14 : Claim [123,286,0] [7,65,131] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.2.1

lemma n12 : Claim [123,286,0] [65,131] := branch 7 n13 n14

lemma n10 : Claim [123,286,0] [131] := branch 65 n11 n12

lemma n17 : Claim [244,235,286,0] [123,131] := leaf st_ok co_ok _ _ _ _ _ g0.2.2.2.2.2.2.2

lemma n19 : Claim [32,235,286,0] [244,123,131] := leaf st_ok co_ok _ _ _ _ _ g1.1

lemma n20 : Claim [235,286,0] [32,244,123,131] := leaf st_ok co_ok _ _ _ _ _ g1.2.1

lemma n18 : Claim [235,286,0] [244,123,131] := branch 32 n19 n20

lemma n16 : Claim [235,286,0] [123,131] := branch 244 n17 n18

lemma n23 : Claim [210,133,286,0] [235,123,131] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.1

lemma n24 : Claim [133,286,0] [210,235,123,131] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.1

lemma n22 : Claim [133,286,0] [235,123,131] := branch 210 n23 n24

lemma n25 : Claim [286,0] [133,235,123,131] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.1

lemma n21 : Claim [286,0] [235,123,131] := branch 133 n22 n25

lemma n15 : Claim [286,0] [123,131] := branch 235 n16 n21

lemma n9 : Claim [286,0] [131] := branch 123 n10 n15

lemma n1 : Claim [286,0] [] := branch 131 n2 n9

lemma n31 : Claim [27,151,60,276,201,0] [286] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.1

lemma n33 : Claim [76,151,60,276,201,0] [27,286] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.2.1

lemma n34 : Claim [151,60,276,201,0] [76,27,286] := leaf st_ok co_ok _ _ _ _ _ g1.2.2.2.2.2.2.2

lemma n32 : Claim [151,60,276,201,0] [27,286] := branch 76 n33 n34

lemma n30 : Claim [151,60,276,201,0] [286] := branch 27 n31 n32

lemma n35 : Claim [60,276,201,0] [151,286] := leaf st_ok co_ok _ _ _ _ _ g2.1

lemma n29 : Claim [60,276,201,0] [286] := branch 151 n30 n35

lemma n36 : Claim [276,201,0] [60,286] := leaf st_ok co_ok _ _ _ _ _ g2.2.1

lemma n28 : Claim [276,201,0] [286] := branch 60 n29 n36

lemma n37 : Claim [201,0] [276,286] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.1

lemma n27 : Claim [201,0] [286] := branch 276 n28 n37

lemma n40 : Claim [14,73,0] [201,286] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.1

lemma n42 : Claim [234,73,0] [14,201,286] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.1

lemma n45 : Claim [65,4,73,0] [234,14,201,286] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.1

lemma n49 : Claim [63,131,22,4,73,0] [65,234,14,201,286] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.2.1

lemma n50 : Claim [131,22,4,73,0] [63,65,234,14,201,286] := leaf st_ok co_ok _ _ _ _ _ g2.2.2.2.2.2.2.2

lemma n48 : Claim [131,22,4,73,0] [65,234,14,201,286] := branch 63 n49 n50

lemma n51 : Claim [22,4,73,0] [131,65,234,14,201,286] := leaf st_ok co_ok _ _ _ _ _ g3.1

lemma n47 : Claim [22,4,73,0] [65,234,14,201,286] := branch 131 n48 n51

lemma n52 : Claim [4,73,0] [22,65,234,14,201,286] := leaf st_ok co_ok _ _ _ _ _ g3.2.1

lemma n46 : Claim [4,73,0] [65,234,14,201,286] := branch 22 n47 n52

lemma n44 : Claim [4,73,0] [234,14,201,286] := branch 65 n45 n46

lemma n53 : Claim [73,0] [4,234,14,201,286] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.1

lemma n43 : Claim [73,0] [234,14,201,286] := branch 4 n44 n53

lemma n41 : Claim [73,0] [14,201,286] := branch 234 n42 n43

lemma n39 : Claim [73,0] [201,286] := branch 14 n40 n41

lemma n56 : Claim [29,82,0] [73,201,286] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.1

lemma n58 : Claim [22,82,0] [29,73,201,286] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.1

lemma n59 : Claim [82,0] [22,29,73,201,286] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.1

lemma n57 : Claim [82,0] [29,73,201,286] := branch 22 n58 n59

lemma n55 : Claim [82,0] [73,201,286] := branch 29 n56 n57

lemma n60 : Claim [0] [82,73,201,286] := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.2.1

lemma n54 : Claim [0] [73,201,286] := branch 82 n55 n60

lemma n38 : Claim [0] [201,286] := branch 73 n39 n54

lemma n26 : Claim [0] [286] := branch 201 n27 n38

lemma n0 : Claim [0] [] := branch 286 n1 n26


set_option maxRecDepth 20000 in
lemma root1 : Claim [0] [] := n0

lemma root2 : Claim [] orb0 := leaf st_ok co_ok _ _ _ _ _ g3.2.2.2.2.2.2.2

/-! ### From sign words to configurations -/

def encodeBits : (k : ℕ) → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => (if f k then 2 ^ k else 0) + encodeBits k f

lemma encodeBits_lt (k : ℕ) (f : ℕ → Bool) : encodeBits k f < 2 ^ k := by
  induction k with
  | zero => simp [encodeBits]
  | succ k ih =>
    rw [encodeBits, pow_succ]
    split_ifs <;> omega

lemma testBit_encodeBits (f : ℕ → Bool) : ∀ k i, i < k → (encodeBits k f).testBit i = f i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [encodeBits]
    have hlt := encodeBits_lt k f
    by_cases hik : i = k
    · subst hik
      cases h : f i with
      | true => rw [if_pos rfl, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; rfl
      | false => rw [if_neg (by simp), zero_add, Nat.testBit_lt_two_pow hlt]
    · have hik' : i < k := by omega
      split_ifs
      · rw [Nat.testBit_two_pow_add_gt hik', ih i hik']
      · rw [zero_add, ih i hik']

/-- The set of directions that a sign word allows. -/
def msk (f : ℕ → Bool) : ℕ := encodeBits 26 (fun t => f t && f (t + 1))

lemma msk_bit (f : ℕ → Bool) {t : ℕ} (h : t < 26) : (msk f).testBit t = (f t && f (t + 1)) :=
  testBit_encodeBits _ 26 t h

lemma msk_congr {f g : ℕ → Bool} (h : ∀ t ≤ 26, f t = g t) : msk f = msk g := by
  have : ∀ k ≤ 26, encodeBits k (fun t => f t && f (t + 1)) = encodeBits k (fun t => g t && g (t + 1)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [encodeBits, h k (by omega), h (k + 1) (by omega)]
      rw [ih (by omega)]
  exact this 26 le_rfl

/-- The word with the first thirteen signs `c`. -/
def bc (c t : ℕ) : Bool :=
  bif Nat.blt t 13 then c.testBit t else bif Nat.blt t 26 then !(c.testBit (t - 13)) else c.testBit (t - 26)

def chg (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => chg f n + bif f n == f (n + 1) then 0 else 1

lemma chg_eq (f : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun t => f t ≠ f (t + 1))).card = chg f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [Finset.sum_range_succ, ih, chg]
    cases f n <;> cases f (n + 1) <;> rfl

lemma chg_congr {f g : ℕ → Bool} (h : ∀ t ≤ 13, f t = g t) : chg f 13 = chg g 13 := by
  have : ∀ k ≤ 13, chg f k = chg g k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [chg, chg, ih (by omega), h k (by omega), h (k + 1) (by omega)]
  exact this 13 le_rfl

def look (m : ℕ) : ℕ → Bool
  | 0 => false
  | v + 1 => Nat.beq (W v) m || look m v

lemma look_spec (m : ℕ) : ∀ n, look m n = true → ∃ v < n, W v = m := by
  intro n
  induction n with
  | zero => intro h; simp [look] at h
  | succ n ih =>
    intro h
    rw [look, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, by omega, Nat.eq_of_beq_eq_true h⟩
    · obtain ⟨v, hv, e⟩ := ih h
      exact ⟨v, by omega, e⟩

/-- All words without isolated signs, sign by sign. -/
def go : ℕ → ℕ → ℕ → Bool
  | 0, _, c => ((bc c 10 != bc c 11) && (bc c 11 != bc c 12)) || ((bc c 11 != bc c 12) && (bc c 12 != bc c 13)) || ((bc c 12 != bc c 13) && (bc c 13 != bc c 14)) ||
      (!Nat.beq (chg (bc c) 13) GR || look (msk (bc c)) NW)
  | n + 1, i, c =>
    (Nat.ble 3 i && (c.testBit (i - 3) != c.testBit (i - 2)) && (c.testBit (i - 2) != c.testBit (i - 1))) ||
      (go n (i + 1) c && go n (i + 1) (2 ^ i + c))

lemma go_ok : go 13 0 0 = true := by decide +kernel

lemma go_spec {f : ℕ → Bool} (anti : ∀ t, f (t + 13) = !(f t))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (gr : chg f 13 = GR) :
    ∀ n i c, i + n = 13 → c < 2 ^ i → (∀ t < i, f t = c.testBit t) → go n i c = true →
      ∃ v < NW, W v = msk f := by
  intro n
  induction n with
  | zero =>
    intro i c hi hc hf h
    obtain rfl : i = 13 := by omega
    have e : ∀ t ≤ 26, f t = bc c t := by
      intro t ht
      rw [bc]
      by_cases h1 : t < 13
      · rw [show Nat.blt t 13 = true from Nat.ble_eq_true_of_le h1, cond_true, hf t h1]
      · rw [show Nat.blt t 13 = false by
          rw [Bool.eq_false_iff]; exact fun h => h1 (Nat.le_of_ble_eq_true h), cond_false]
        by_cases h2 : t < 26
        · rw [show Nat.blt t 26 = true from Nat.ble_eq_true_of_le h2, cond_true, ← hf _ (by omega),
            ← anti, show t - 13 + 13 = t by omega]
        · obtain rfl : t = 26 := by omega
          rw [show Nat.blt 26 26 = false from rfl, cond_false, show 26 = 0 + 13 + 13 from rfl, anti,
            anti, Bool.not_not]
          exact hf 0 (by omega)
    rw [go, ← msk_congr e, ← chg_congr (fun t ht => e t (by omega)), gr, Bool.or_eq_true,
      Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, ← e 10 (by omega), ← e 11 (by omega), ← e 12 (by omega), ← e 13 (by omega),
      ← e 14 (by omega), Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne, bne_iff_ne,
      bne_iff_ne, bne_iff_ne] at h
    rcases h with ((h | h) | h) | h | h
    · exact (h.2 (isl 10 h.1)).elim
    · exact (h.2 (isl 11 h.1)).elim
    · exact (h.2 (isl 12 h.1)).elim
    · simp at h
    · exact look_spec _ _ h
  | succ n ih =>
    intro i c hi hc hf h
    rw [go, Bool.or_eq_true] at h
    rcases h with h | h
    · exfalso
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h1 : 3 ≤ i := Nat.le_of_ble_eq_true h1
      rw [bne_iff_ne] at h2 h3
      rw [← hf _ (by omega), ← hf _ (by omega)] at h2 h3
      have := isl (i - 3)
      rw [show i - 3 + 1 = i - 2 by omega, show i - 3 + 2 = i - 1 by omega] at this
      exact h3 (this h2)
    · rw [Bool.and_eq_true] at h
      cases hb : f i with
      | false =>
        refine ih (i + 1) c (by omega) (by rw [pow_succ]; omega) ?_ h.1
        intro t ht
        by_cases hti : t = i
        · subst hti; rw [hb, Nat.testBit_lt_two_pow hc]
        · exact hf t (by omega)
      | true =>
        refine ih (i + 1) (2 ^ i + c) (by omega) (by rw [pow_succ]; omega) ?_ h.2
        intro t ht
        by_cases hti : t = i
        · subst hti; rw [hb, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hc]; rfl
        · rw [Nat.testBit_two_pow_add_gt (by omega)]
          exact hf t (by omega)

structure Hyp {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) : Prop where
  bd : ∀ x y, x ≠ y → d x y < 26
  rev : ∀ x y, x ≠ y → d y x = (d x y + 13) % 26
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T (d x y) (d y z) (d z x)
  anti : ∀ x t, b x (t + 13) = !(b x t)
  isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)
  fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true
  gr : ∀ x, ((Finset.range 13).filter (fun t => b x t ≠ b x (t + 1))).card = GR

lemma conf {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) :
    ∃ c : Conf N, ∀ x, W (c.ix x) = msk (b x) := by
  have ex : ∀ x, ∃ v < NW, W v = msk (b x) := fun x =>
    go_spec (h.anti x) (h.isl x) ((chg_eq _ _).symm.trans (h.gr x)) 13 0 0 rfl (by norm_num)
      (fun t ht => by omega) go_ok
  choose ix hlt hW using ex
  have mem : ∀ x y, x ≠ y → (W (ix x)).testBit (d x y) = true := by
    intro x y hxy
    rw [hW, msk_bit _ (h.bd x y hxy), (h.fit x y hxy).1, (h.fit x y hxy).2]; rfl
  refine ⟨⟨ix, d, hlt, ?_, h.bd, h.rev, mem, h.tri⟩, hW⟩
  intro x y hxy
  by_contra hne
  have h1 := mem x y hne
  rw [hxy, hW, msk_bit _ (h.bd x y hne), Bool.and_eq_true] at h1
  have h2 := (h.fit y x (Ne.symm hne)).1
  rw [h.rev x y hne] at h2
  have h3 := h.anti y (d x y)
  have b1 := h.bd x y hne
  by_cases h15 : d x y < 13
  · rw [Nat.mod_eq_of_lt (by omega), h3, h1.1] at h2
    simp at h2
  · have h4 := h.anti y (d x y - 13)
    rw [show d x y - 13 + 13 = d x y by omega, h1.1] at h4
    rw [show (d x y + 13) % 26 = d x y - 13 by omega] at h2
    rw [h2] at h4
    simp at h4

/-- Rotation by one step. -/
def rot (m : ℕ) : ℕ := (m >>> 1) ||| ((m % 2) <<< 25)

lemma per {f : ℕ → Bool} (anti : ∀ t, f (t + 13) = !(f t)) (t : ℕ) : f (t + 26) = f t := by
  rw [show t + 26 = t + 13 + 13 by ring, anti, anti, Bool.not_not]

lemma msk_rot {f : ℕ → Bool} (anti : ∀ t, f (t + 13) = !(f t)) :
    msk (fun t => f (t + 1)) = rot (msk f) := by
  have hlt : msk f < 2 ^ 26 := encodeBits_lt 26 _
  have hlt' : msk (fun t => f (t + 1)) < 2 ^ 26 := encodeBits_lt 26 _
  apply Nat.eq_of_testBit_eq
  intro t
  rw [rot, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  rcases lt_trichotomy t 25 with h | rfl | h
  · rw [msk_bit _ (by omega), msk_bit _ (by omega), add_comm 1 t]
    simp [show ¬ 25 ≤ t by omega]
  · rw [msk_bit _ (by omega), Nat.testBit_lt_two_pow (show msk f < 2 ^ (1 + 25) by simpa using hlt)]
    have h0 := msk_bit f (show 0 < 26 by omega)
    rw [Nat.testBit_zero] at h0
    have p0 := per anti 0
    have p1 := per anti 1
    simp only [zero_add] at h0 p0
    simp only [show 25 + 1 = 26 by rfl, show 26 + 1 = 1 + 26 by rfl, p0, p1, ← h0]
    simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    have : ((msk f % 2)).testBit (t - 25) = false := by
      apply Nat.testBit_lt_two_pow
      calc msk f % 2 < 2 ^ 1 := by omega
        _ ≤ 2 ^ (t - 25) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [this]

lemma hyp_rot {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) :
    Hyp (fun x y => (d x y + 25) % 26) (fun x t => b x (t + 1)) := by
  refine ⟨fun x y _ => Nat.mod_lt _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have := h.rev x y hxy
    have := h.bd x y hxy
    omega
  · intro x y z hxy hyz hxz
    exact T_rot _ (h.bd _ _ hxy) _ (h.bd _ _ hyz) _ (h.bd _ _ hxz.symm) (h.tri x y z hxy hyz hxz)
  · intro x t
    rw [show t + 13 + 1 = t + 1 + 13 by ring, h.anti]
  · intro x t
    exact h.isl x (t + 1)
  · intro x y hxy
    have h1 := h.fit x y hxy
    have h2 := h.bd x y hxy
    by_cases h0 : d x y = 0
    · rw [h0] at h1 ⊢
      have p0 := per (h.anti x) 0
      have p1 := per (h.anti x) 1
      simp only [zero_add] at p0 h1
      rw [show (0 + 25) % 26 + 1 = 26 from rfl, show 26 + 1 = 1 + 26 from rfl, p0, p1]
      exact h1
    · rw [show (d x y + 25) % 26 + 1 = d x y by omega]
      exact h1
  · intro x
    rw [← h.gr x, Finset.card_filter, Finset.card_filter]
    have e1 := Finset.sum_range_succ (fun t => if b x t ≠ b x (t + 1) then 1 else 0) 13
    have e2 := Finset.sum_range_succ' (fun t => if b x t ≠ b x (t + 1) then 1 else 0) 13
    have e3 : (if b x 13 ≠ b x (13 + 1) then 1 else 0) = if b x 0 ≠ b x (0 + 1) then 1 else 0 := by
      have a0 := h.anti x 0
      have a1 := h.anti x 1
      rw [zero_add] at a0
      rw [show 13 + 1 = 1 + 13 from rfl, a0, a1]
      cases b x 0 <;> cases b x 1 <;> rfl
    omega

def iter : ℕ → ℕ → ℕ
  | 0, m => m
  | s + 1, m => iter s (rot m)

lemma W0 : ∀ v < NW, W v = W 0 → v = 0 := by decide +kernel

lemma orb0_ok : ∀ v ∈ orb0, ∃ s < 26, iter s (W v) = W 0 := by decide +kernel

lemma rotated : ∀ s, ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool), Hyp d b →
    (∃ x, iter s (msk (b x)) = W 0) → N < LIM := by
  intro s
  induction s with
  | zero =>
    rintro N d b h ⟨x, hx⟩
    obtain ⟨c, hc⟩ := conf h
    refine root1 N c ?_ (fun v hv => absurd hv List.not_mem_nil)
    intro f hf
    rw [List.mem_singleton] at hf
    exact ⟨x, by rw [hf]; exact W0 _ (c.ixlt x) ((hc x).trans hx)⟩
  | succ s ih =>
    rintro N d b h ⟨x, hx⟩
    refine ih _ _ (hyp_rot h) ⟨x, ?_⟩
    rw [msk_rot (h.anti x)]
    exact hx

theorem bound {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : Hyp d b) : N < LIM := by
  obtain ⟨c, hc⟩ := conf h
  by_cases hx : ∃ x, c.ix x ∈ orb0
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨s, _, hs⟩ := orb0_ok _ hx
    exact rotated s d b h ⟨x, by rw [← hc x]; exact hs⟩
  · push Not at hx
    exact root2 N c (fun f hf => absurd hf List.not_mem_nil) (fun v hv x e => hx x (e ▸ hv))

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1.H3 := by
  intro d b bd rev tri anti isl fit gr _ _
  have gre : 3 = OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H3.GR := by decide +kernel
  have h : OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H3.Hyp d b := by
    refine ⟨bd, ?_, tri, anti, isl, fit, fun x => (gr x).trans gre⟩
    intro x y hxy
    have h1 := rev x y hxy
    have h2 := bd x y hxy
    have h3 := bd y x hxy.symm
    omega
  have h := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H3.bound h
  rw [show OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H3.LIM = 51 by decide +kernel] at h
  omega
