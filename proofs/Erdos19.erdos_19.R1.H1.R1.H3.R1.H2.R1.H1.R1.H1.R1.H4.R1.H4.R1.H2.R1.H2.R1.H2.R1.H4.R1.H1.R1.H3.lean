import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3` (`n = 13`, 1x5+1x4+3hit4+tri+noR+{0,9,10}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222d1c

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i; simp [decode, testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq; simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode_nat, testBit_encode_nat, testBit_encode_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i, mem_inter.mpr ⟨hi, eq ▸ hk⟩, e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero, encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq, encode_eq_zero, nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter, encode_nonzero_iff]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode, fold_map, permute, decode_encode]
  apply fold_congr; intro i hi; simp [hp]

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨i, hi, h1, h2⟩ | hk)
        · exact ⟨i, by omega, h1, h2⟩
        · exact ⟨k, by omega, h, hk⟩
      · rintro ⟨i, hi, h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact Or.inl ⟨i, hi, h1, h2⟩
        · exact Or.inr h2
    · rw [if_neg h, ih]
      constructor
      · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact ⟨i, hi, h1, h2⟩
        · exact (h h1).elim

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  have bits (S : Finset (Fin n)) (j : ℕ) :
      (S.fold (· ||| ·) (0 : ℕ) (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ S, pos i.val = j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, ih]; simp
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testFast, permute, bits]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩
  · rintro ⟨i, hi, h2⟩; exact ⟨i.val, i.isLt, (mem_filter.mp hi).2, h2⟩

def clear (m : ℕ) : ℕ := m &&& (m - 1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count, clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count, clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m - 1) := by change 2 * m - 1 = 2 * (m - 1) + 1; omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by simp only [clear, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by change 2 * m + 1 - 1 = 2 * m; omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by simp only [clear, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false, List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, decide_eq_true_eq, ← count_zero_iff, count_clear]; omega

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode, fold_insert, hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h
    obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode_pair i j hn⟩
    · exact ⟨j, i, hi, (encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq, card_pair lo.ne]

theorem encode_bound {n : ℕ} (A : Finset (Fin n)) : encode A < 2 ^ n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

end E19MaskW13_H222d1c

namespace SupportCertW13_H222d1c
open E19MaskW13_H222d1c

def compatible (a b : Nat) : Bool := clear (a &&& b) == 0
def conflict (a b : Nat) : Bool := (a &&& b) != 0 && compatible a b

def digit (p i : Nat) := (p >>> (4 * i)) % 16
def position (p i : Nat) := digit p i
def permOK (p q : Nat) : Bool :=
  (List.range 13).all fun i => digit p i < 13 && digit q (digit p i) == i
def act (p : Nat) := permuteFast 13 (position p)

private theorem permExists {p q : Nat} (hp : permOK p q = true) :
    ∃ e : Equiv.Perm (Fin 13), ∀ i : Fin 13, position p i.val = (e i).val := by
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hp
  let f (i : Fin 13) : Fin 13 := ⟨position p i.val, (hp i.val i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : digit p i.val = digit p j.val := congrArg Fin.val h
    apply Fin.ext
    simpa only [(hp i.val i.isLt).2, (hp j.val j.isLt).2] using congrArg (digit q) eq
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun _ => rfl⟩

def rank (m : Nat) : Nat :=
  let t := 4841987667533046032
  let c := digit t (m % 16) + digit t ((m >>> 4) % 16) + digit t ((m >>> 8) % 16) + digit t ((m >>> 12) % 16)
  let o := m &&& 6144
  let outU := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 1537 then 38 else if m == 800 then 37 else if m == 1344 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
  tier * 8192 + (8191 - m)

def strip : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => strip k (clear m)

private theorem count_strip (k m : Nat) : count (strip k m) = count m - k := by
  induction k generalizing m with
  | zero => simp [strip]
  | succ k ih => rw [strip, ih, count_clear]; omega

private theorem strip_zero (k m : Nat) : strip k m = 0 ↔ count m ≤ k := by
  rw [← count_zero_iff, count_strip]; omega

def isGe5 (m : Nat) : Bool := strip 4 m != 0

private theorem isGe5_iff (m : Nat) : isGe5 m = true ↔ 5 ≤ count m := by
  simp only [isGe5, bne_iff_ne, ne_eq, strip_zero]; omega

def countGe5 (l : List Nat) : Nat := (l.filter isGe5).length

structure Model (minL3 minL5 : Nat) where
  big : Finset Nat
  small : Finset Nat
  bb : ∀ a ∈ big, ∀ b ∈ big, a ≠ b → compatible a b = true
  bs : ∀ a ∈ big, ∀ b ∈ small, compatible a b = true
  maximal : ∀ p q, permOK p q = true →
    toColex ((big.image (act p)).image rank) ≤ toColex (big.image rank)
  bigCard : minL3 ≤ big.card
  ge5Card : minL5 ≤ (big.filter fun a => isGe5 a = true).card

def Colored {minL3 minL5 : Nat} (M : Model minL3 minL5) : Prop :=
  ∃ c : Nat → Fin 13, ∀ a ∈ M.big ∪ M.small, ∀ b ∈ M.big ∪ M.small,
    conflict a b = true → c a ≠ c b

def unpack13 : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, m => if m = 0 then [] else (m % 8192) :: unpack13 k (m >>> 13)

def bits : List Nat → Nat
  | [] => 0
  | a :: t => (1 <<< a) ||| bits t

private theorem bits_mem (l : List Nat) (a : Nat) : (bits l).testBit a = true ↔ a ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons b l ih =>
    simp only [bits, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    tauto

def groupsOK (gs : List (List Nat)) (blocks : List Nat) : Bool :=
  let covered := bits gs.flatten
  gs.length ≤ 13 && gs.all (fun g => g.all (fun a => g.all fun b => !(conflict a b))) &&
    blocks.all (fun a => covered.testBit a)

private theorem colors {minL3 minL5 : Nat} (M : Model minL3 minL5)
    (gs : List (List Nat)) (blocks : List Nat)
    (sub : ∀ a ∈ M.big ∪ M.small, a ∈ blocks) (ok : groupsOK gs blocks = true) :
    Colored M := by
  simp only [groupsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', bits_mem, List.mem_flatten] at ok
  obtain ⟨⟨hlen, hdisj⟩, hcov⟩ := ok
  classical
  have has (a : Nat) (ha : a ∈ M.big ∪ M.small) : ∃ i : Fin 13, ∃ hi : i.val < gs.length, a ∈ gs[i.val]'hi := by
    obtain ⟨g, hg, hag⟩ := hcov a (sub a ha)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨⟨i, lt_of_lt_of_le hi hlen⟩, hi, hag⟩
  refine ⟨fun a => if h : a ∈ M.big ∪ M.small then (has a h).choose else 0, ?_⟩
  intro a ha b hb hconf heq
  simp only [dif_pos ha, dif_pos hb] at heq
  obtain ⟨hi, hag⟩ := (has a ha).choose_spec
  obtain ⟨hj, hbg⟩ := (has b hb).choose_spec
  have hmem : gs[(has a ha).choose.val]'hi ∈ gs := List.getElem_mem hi
  have hbg' : b ∈ gs[(has a ha).choose.val]'hi := by simpa [heq] using hbg
  have hno := hdisj _ hmem a hag b hbg'
  rw [hconf] at hno; exact Bool.noConfusion hno

def improve (p q pivot lim : Nat) (fixed : List Nat) : Bool :=
  let dst := fixed.map (fun a => rank (act p a))
  permOK p q && lim < pivot && dst.contains pivot &&
    fixed.all (fun a => rank a != pivot && (rank a < pivot || dst.contains (rank a)))

private theorem impossible {minL3 minL5 : Nat} (M : Model minL3 minL5)
    {fixed : List Nat} {p q pivot lim : Nat}
    (lower : ∀ a ∈ fixed, a ∈ M.big)
    (upper : ∀ a ∈ M.big, a ∈ fixed ∨ rank a ≤ lim)
    (ok : improve p q pivot lim fixed = true) : False := by
  simp only [improve, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem,
    List.all_eq_true, bne_iff_ne, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨hp, hlim⟩, hit⟩, above⟩ := ok
  have inc (i : Nat) (hi : i ∈ fixed.map (fun a => rank (act p a))) :
      i ∈ (M.big.image (act p)).image rank := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact mem_image_of_mem _ (mem_image_of_mem _ (lower _ ha))
  have absent : pivot ∉ M.big.image rank := by
    rintro hpiv
    obtain ⟨a, ha, eq⟩ := mem_image.mp hpiv
    rcases upper a ha with h | h
    · exact (above _ h).1 eq
    · omega
  obtain ⟨b, hb, hb', hle⟩ :=
    Finset.Colex.toColex_le_toColex.mp (M.maximal p q hp) (inc _ hit) absent
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  rcases upper a ha with h | h
  · exact hb' (inc _ ((above a h).2.resolve_left (by omega)))
  · omega

structure State where
  fixed : List Nat
  options : List Nat
  pairs : List Nat
deriving DecidableEq

def bound : List Nat → Nat
  | [] => 1000000
  | a :: _ => rank a

def Sorted (l : List Nat) := l.Pairwise (fun a b => rank b ≤ rank a)

def Valid (minL3 minL5 : Nat) (s : State) : Prop :=
  ∀ M : Model minL3 minL5, (∀ a ∈ s.fixed, a ∈ M.big) →
    (∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options) →
    (∀ a ∈ M.small, a ∈ s.pairs) → Sorted s.options →
    (∀ a ∈ s.options, rank a ≤ bound s.fixed) → Colored M

def nextState (fixed tail pairs : List Nat) (b : Nat) : State :=
  ⟨b :: fixed, tail.filter (compatible b), pairs.filter (compatible b)⟩

private theorem visitBranch {minL3 minL5 : Nat} {fixed tail pairs : List Nat} {b : Nat}
    (yes : Valid minL3 minL5 (nextState fixed tail pairs b))
    (no : Valid minL3 minL5 ⟨fixed, tail, pairs⟩) :
    Valid minL3 minL5 ⟨fixed, b :: tail, pairs⟩ := by
  intro M hf hb hs hsort hbound
  obtain ⟨hbt, ht⟩ := List.pairwise_cons.mp hsort
  by_cases h : b ∈ M.big
  · apply yes M
    · simpa [nextState] using And.intro h hf
    · intro a ha
      rcases hb a ha with h | h'
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · by_cases eq : a = b
        · exact Or.inl (List.mem_cons.mpr (Or.inl eq))
        · exact Or.inr (List.mem_filter.mpr ⟨(List.mem_cons.mp h').resolve_left eq,
            M.bb b h a ha (Ne.symm eq)⟩)
    · intro a ha
      exact List.mem_filter.mpr ⟨hs _ ha, M.bs _ h _ ha⟩
    · exact ht.filter _
    · intro a ha
      exact hbt a (List.mem_filter.mp ha).1
  · apply no M hf _ hs ht (fun a ha => hbound a (List.mem_cons_of_mem _ ha))
    intro a ha
    rcases hb a ha with h' | h'
    · exact Or.inl h'
    · exact Or.inr ((List.mem_cons.mp h').resolve_left (fun eq => h (eq ▸ ha)))

def readVec13 (words : List Nat) : List Nat := words.flatMap (unpack13 32)

def selectMasks : Nat → List Nat → List Nat
  | _, [] => []
  | m, a :: t => if m % 2 = 1 then a :: selectMasks (m >>> 1) t else selectMasks (m >>> 1) t

def packGroups : List Nat → Nat → Array (List Nat) → Array (List Nat)
  | [], _, acc => acc
  | a :: t, digits, acc =>
    packGroups t (digits >>> 4) (acc.modify ((digits % 16) % 13) (a :: ·))

private theorem conflict_comm (a b : Nat) : conflict a b = conflict b a := by
  simp only [conflict, compatible, Nat.and_comm a b]

def tidy : List Nat → Bool
  | [] => true
  | a :: t => !conflict a a && t.all (fun b => !conflict a b) && tidy t

private theorem tidy_sound (g : List Nat) (hg : tidy g = true) :
    ∀ a ∈ g, ∀ b ∈ g, conflict a b = false := by
  induction g with
  | nil => simp
  | cons x t ih =>
    simp only [tidy, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
    · exact hg.1.1
    · exact hg.1.2 _ hbt
    · rw [conflict_comm]; exact hg.1.2 _ hat
    · exact ih hg.2 a hat b hbt

def Located (a : Nat) (gs : Array (List Nat)) : Prop :=
  ∃ i : Nat, ∃ hi : i < gs.size, a ∈ gs[i]'hi

private theorem modified {a b j : Nat} {gs : Array (List Nat)} (hj : j < gs.size)
    (h : Located a gs ∨ a = b) : Located a (gs.modify j (b :: ·)) := by
  rcases h with ⟨i, hi, hm⟩ | rfl
  · refine ⟨i, by simpa using hi, ?_⟩; rw [Array.getElem_modify]; split <;> simp [hm]
  · refine ⟨j, by simpa using hj, ?_⟩; simp [Array.getElem_modify]

private theorem placed (blocks : List Nat) (d : Nat) (gs : Array (List Nat)) (sz : gs.size = 13) :
    (packGroups blocks d gs).size = 13 ∧
    ∀ a, Located a gs ∨ a ∈ blocks → Located a (packGroups blocks d gs) := by
  induction blocks generalizing d gs with
  | nil => simp [packGroups, sz]
  | cons b t ih =>
    let j := (d % 16) % 13
    have hj : j < gs.size := sz ▸ Nat.mod_lt _ (by decide)
    obtain ⟨hsize, hAll⟩ := ih (d >>> 4) (gs.modify j (b :: ·)) (by simpa using sz)
    refine ⟨hsize, ?_⟩
    intro a ha; apply hAll
    rcases ha with h | h
    · exact Or.inl (modified hj (Or.inl h))
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl (modified hj (Or.inr h))
      · exact Or.inr h

def paint (digits : Nat) (blocks : List Nat) : Bool :=
  (packGroups blocks digits (Array.replicate 13 [])).toList.all tidy

private theorem paint_sound {minL3 minL5 : Nat} (d : Nat) (s : State)
    (h : paint d (s.pairs ++ s.fixed ++ s.options) = true) : Valid minL3 minL5 s := by
  intro M _ hb hs _ _
  let blocks := s.pairs ++ s.fixed ++ s.options
  let bins := packGroups blocks d (Array.replicate 13 [])
  have sub (a) (ha : a ∈ M.big ∪ M.small) : a ∈ blocks := by
    rcases mem_union.mp ha with h | h
    · rcases hb _ h with h | h <;> simp [blocks, h]
    · simp [blocks, hs a h]
  obtain ⟨hsz, hcov⟩ := placed blocks d (Array.replicate 13 []) (by simp)
  apply colors M bins.toList blocks sub
  simp only [groupsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', bits_mem, List.mem_flatten]
  refine ⟨⟨by simp [bins, hsz], ?_⟩, ?_⟩
  · intro g hg; exact tidy_sound g (List.all_eq_true.mp h g hg)
  · intro a ha; obtain ⟨i, hi, hmem⟩ := hcov a (Or.inr ha); exact ⟨bins[i]'hi, Array.getElem_mem_toList hi, hmem⟩

private theorem vac_sound {minL3 minL5 : Nat} (s : State)
    (h : (decide (s.fixed.length + s.options.length < minL3) ||
          decide (0 < minL5 ∧ countGe5 s.fixed + countGe5 s.options < minL5)) = true) :
    Valid minL3 minL5 s := by
  intro M _ hb _ _ _
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h3 | ⟨_, h5⟩
  · have hsub : M.big ⊆ (s.fixed ++ s.options).toFinset := fun a ha => by
      rw [List.mem_toFinset, List.mem_append]; exact hb a ha
    have hle : M.big.card ≤ s.fixed.length + s.options.length := by
      calc M.big.card ≤ (s.fixed ++ s.options).toFinset.card := Finset.card_le_card hsub
        _ ≤ (s.fixed ++ s.options).length := List.toFinset_card_le _
        _ = s.fixed.length + s.options.length := List.length_append
    have := M.bigCard; omega
  · have hsub : M.big.filter (fun a => isGe5 a = true) ⊆
        ((s.fixed.filter isGe5) ++ (s.options.filter isGe5)).toFinset := fun a ha => by
      rw [List.mem_toFinset, List.mem_append, List.mem_filter, List.mem_filter]
      have ha1 := (Finset.mem_filter.mp ha).1
      have ha5 := (Finset.mem_filter.mp ha).2
      rcases hb a ha1 with h1 | h2
      · exact Or.inl ⟨h1, ha5⟩
      · exact Or.inr ⟨h2, ha5⟩
    have hle : (M.big.filter fun a => isGe5 a = true).card ≤ countGe5 s.fixed + countGe5 s.options := by
      calc (M.big.filter fun a => isGe5 a = true).card
          ≤ ((s.fixed.filter isGe5) ++ (s.options.filter isGe5)).toFinset.card := Finset.card_le_card hsub
        _ ≤ ((s.fixed.filter isGe5) ++ (s.options.filter isGe5)).length := List.toFinset_card_le _
        _ = countGe5 s.fixed + countGe5 s.options := List.length_append
    have := M.ge5Card; omega

def readWord (page i : Nat) := (page >>> (104 * i)) % (2 ^ 104)

def wordAt (dict : Array Nat) (code : Nat) :=
  readWord (dict[(code % 2048) / 16]?.getD 0) (code % 16)

def DictSpec (dict : Array Nat) : Prop :=
  ∀ code, wordAt dict code ≠ 0 → permOK (wordAt dict code % (2 ^ 52))
    (wordAt dict code >>> 52) = true

def tableOK (dict : Array Nat) : Bool :=
  dict.toList.all fun page => (List.range 16).all fun i =>
    let word := readWord page i
    word == 0 || permOK (word % (2 ^ 52)) (word >>> 52)

private theorem validDict (dict : Array Nat) (ok : tableOK dict = true) :
    DictSpec dict := by
  intro code hn
  simp only [tableOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at ok
  cases hg : dict[(code % 2048) / 16]? with
  | none => simp [wordAt, hg, readWord] at hn
  | some pg =>
    have hmem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)
    have h := ok pg hmem _ (Nat.mod_lt code (by decide : 0 < 16))
    simp only [wordAt, hg, Option.getD_some] at hn ⊢
    exact h.resolve_left hn

def better (p pivot lim : Nat) (fixed : List Nat) : Bool :=
  let dst := fixed.map (fun a => rank (act p a))
  lim < pivot && dst.contains pivot &&
    fixed.all (fun a => rank a != pivot && (rank a < pivot || dst.contains (rank a)))

def rejects (dict : Array Nat) (code : Nat) (fixed : List Nat) : Bool :=
  let word := wordAt dict code
  word != 0 && better (word % (2 ^ 52)) (rank (code >>> 11)) (bound fixed) fixed

private theorem reject_sound {minL3 minL5 : Nat} {dict : Array Nat} {code : Nat}
    (hd : DictSpec dict) (s : State) (ok : rejects dict code s.fixed = true) :
    Valid minL3 minL5 s := by
  intro M hf hb _ _ hbound
  have ⟨hn, hb'⟩ := Bool.and_eq_true_iff.mp ok
  have hp := hd code (bne_iff_ne.mp hn)
  apply False.elim
  refine impossible M hf (fun a ha => (hb _ ha).imp_right (hbound _))
    (p := wordAt dict code % (2 ^ 52)) (q := wordAt dict code >>> 52)
    (pivot := rank (code >>> 11)) (lim := bound s.fixed) ?_
  simpa only [improve, better, hp, Bool.true_and] using hb'

def skips (dict : Array Nat) (fixed : List Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | n + 1, v, b :: t =>
    rejects dict (v % (2 ^ 24)) (b :: fixed) && skips dict fixed n (v >>> 24) t

private theorem skips_sound {minL3 minL5 : Nat} {dict : Array Nat} {fixed pairs : List Nat}
    (hd : DictSpec dict) (n v : Nat) (opts : List Nat) (ok : skips dict fixed n v opts = true)
    (rest : Valid minL3 minL5 ⟨fixed, opts.drop n, pairs⟩) :
    Valid minL3 minL5 ⟨fixed, opts, pairs⟩ := by
  induction n generalizing v opts with
  | zero => exact rest
  | succ n ih =>
    cases opts with
    | nil => contradiction
    | cons b t =>
      obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp ok
      exact visitBranch (reject_sound hd _ hb) (ih _ t ht rest)

inductive Tree where
  | C : Nat → Tree
  | P : Nat → Nat → Tree → Tree
  | B : Tree → Tree → Tree
  | R : Nat → Tree
  | V : Tree

def readTree : Nat → Nat → List Tree → Tree
  | 0, _, t :: _ => t
  | 0, _, [] => .C 0
  | fuel + 1, word, stack =>
    let x := word >>> 3
    match word % 8 with
    | 0 =>
      let n := x % 128
      let rest := x >>> 7
      readTree fuel (rest >>> (4 * n)) (.C (rest % (1 <<< (4 * n))) :: stack)
    | 1 =>
      let n := x % 16
      let rest := x >>> 4
      match stack with
      | t :: ts => readTree fuel (rest >>> (24 * n)) (.P n (rest % (1 <<< (24 * n))) t :: ts)
      | [] => .C 0
    | 2 =>
      match stack with
      | n :: y :: ts => readTree fuel x (.B y n :: ts)
      | _ => .C 0
    | 3 => readTree fuel (x >>> 8) (.R (x % 256) :: stack)
    | _ => readTree fuel x (.V :: stack)

def checkTree (minL3 minL5 : Nat) (dict : Array Nat) (targets : List State) : Tree → State → Bool
  | .C d, s => paint d (s.pairs ++ s.fixed ++ s.options)
  | .R i, s => decide (targets[i]? = some s)
  | .V, s => decide (s.fixed.length + s.options.length < minL3) ||
             decide (0 < minL5 ∧ countGe5 s.fixed + countGe5 s.options < minL5)
  | .P n v t, s =>
    skips dict s.fixed n v s.options &&
      checkTree minL3 minL5 dict targets t ⟨s.fixed, s.options.drop n, s.pairs⟩
  | .B y n, s =>
    match s.options with
    | [] => false
    | b :: rest =>
      checkTree minL3 minL5 dict targets y (nextState s.fixed rest s.pairs b) &&
        checkTree minL3 minL5 dict targets n ⟨s.fixed, rest, s.pairs⟩

private theorem checked {minL3 minL5 : Nat} {dict : Array Nat} {targets : List State}
    (hd : DictSpec dict) (t : Tree) (s : State) (h : checkTree minL3 minL5 dict targets t s = true)
    (known : ∀ t ∈ targets, Valid minL3 minL5 t) : Valid minL3 minL5 s := by
  induction t generalizing s with
  | C d => exact paint_sound _ _ h
  | R i => exact known _ (List.mem_of_getElem? (of_decide_eq_true h))
  | V => exact vac_sound _ h
  | P n v t ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    exact skips_sound hd _ _ _ hs (ih _ ht)
  | B y n iy inz =>
    obtain ⟨f, o, p⟩ := s
    cases o with
    | nil => contradiction
    | cons b rest =>
      obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp h
      exact visitBranch (iy _ hy) (inz _ hn)

private theorem knownNil (minL3 minL5 : Nat) : ∀ t ∈ ([] : List State), Valid minL3 minL5 t := by simp

private theorem knownCons {minL3 minL5 : Nat} {s : State} {ss : List State}
    (h : Valid minL3 minL5 s) (hs : ∀ t ∈ ss, Valid minL3 minL5 t) :
    ∀ t ∈ s :: ss, Valid minL3 minL5 t := by
  simpa using And.intro h hs

def ordered : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => rank b ≤ rank a && ordered (b :: t)

private theorem sorted_of_ordered (l : List Nat) (h : ordered l = true) : Sorted l := by
  match l with
  | [] => exact List.Pairwise.nil
  | [a] => exact List.pairwise_singleton ..
  | a :: b :: t =>
    obtain ⟨hle, ht⟩ := Bool.and_eq_true_iff.mp h
    have hba := of_decide_eq_true hle
    have rest := sorted_of_ordered (b :: t) ht
    apply List.pairwise_cons.mpr ⟨?_, rest⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hba
    · exact (List.pairwise_cons.mp rest).1 _ hc |>.trans hba

abbrev Block := Finset (Fin 13)
def label (e : Equiv.Perm (Fin 13)) (A : Block) := encode (A.map e.toEmbedding)

private theorem fit_label (e : Equiv.Perm (Fin 13)) {A B : Block}
    (h : (A ∩ B).card ≤ 1) : compatible (label e A) (label e B) = true := by
  simp only [compatible, label, clear_zero_test, decide_eq_true_eq, ← encode_inter,
    ← Finset.map_inter, count_encode, card_map, h]

private theorem firstB_encode :
    encode (univ.filter fun i : Fin 13 => i.val < 6) = 63 := by decide

private lemma perm_of_parts {k : ℕ} (S T : Fin k → Finset (Fin 13))
    (hS_pw : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S)
    (hT_pw : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint T)
    (hS_cov : univ.biUnion S = univ)
    (hcard : ∀ i : Fin k, (S i).card = (T i).card) :
    ∃ g : Equiv.Perm (Fin 13), ∀ i : Fin k, (S i).map g.toEmbedding = T i := by
  classical
  have hex : ∀ x : Fin 13, ∃ i : Fin k, x ∈ S i := fun x => by
    have hx : x ∈ univ.biUnion S := by rw [hS_cov]; exact mem_univ x
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
    exact ⟨i, hxi⟩
  choose idx hidx using hex
  have hidx_eq : ∀ (x : Fin 13) (i : Fin k), x ∈ S i → idx x = i := by
    intro x i hxi; by_contra hne
    exact disjoint_left.mp (hS_pw (mem_univ _) (mem_univ _) hne) (hidx x) hxi
  let e : ∀ i : Fin k, {x // x ∈ S i} ≃ {y // y ∈ T i} := fun i =>
    Fintype.equivOfCardEq (by simp [hcard i])
  have he_eq : ∀ (i j : Fin k) (x : Fin 13) (hi : x ∈ S i) (hj : x ∈ S j),
      i = j → (e i ⟨x, hi⟩).1 = (e j ⟨x, hj⟩).1 := fun _ _ _ _ _ h => by subst h; rfl
  let gfun : Fin 13 → Fin 13 := fun x => (e (idx x) ⟨x, hidx x⟩).1
  have hg_inj : Function.Injective gfun := by
    intro x y heq
    have hmem_x : gfun x ∈ T (idx x) := (e (idx x) ⟨x, hidx x⟩).2
    have hmem_y : gfun x ∈ T (idx y) := heq ▸ (e (idx y) ⟨y, hidx y⟩).2
    have hi : idx x = idx y := by
      by_contra hne
      exact disjoint_left.mp (hT_pw (mem_univ _) (mem_univ _) hne) hmem_x hmem_y
    have hyS : y ∈ S (idx x) := hi ▸ hidx y
    have heq' : (e (idx x) ⟨x, hidx x⟩).1 = (e (idx x) ⟨y, hyS⟩).1 :=
      heq.trans (he_eq (idx y) (idx x) y (hidx y) hyS hi.symm)
    exact congrArg Subtype.val ((e (idx x)).injective (Subtype.ext heq'))
  let g : Equiv.Perm (Fin 13) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨g, fun i => ?_⟩
  ext y; simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hxi, rfl⟩
    change gfun x ∈ T i
    have h1 : idx x = i := hidx_eq x i hxi
    have h2 : gfun x = (e i ⟨x, hxi⟩).1 := he_eq (idx x) i x (hidx x) hxi h1
    rw [h2]; exact (e i ⟨x, hxi⟩).2
  · intro hyi
    let x := (e i).symm ⟨y, hyi⟩
    refine ⟨x.1, x.2, ?_⟩
    change gfun x.1 = y
    have h1 : idx x.1 = i := hidx_eq x.1 i x.2
    have h2 : gfun x.1 = (e i ⟨x.1, x.2⟩).1 := he_eq (idx x.1) i x.1 (hidx x.1) x.2 h1
    rw [h2]
    exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hyi⟩)

private lemma hne_if {α : Type*} {p : Prop} [Decidable p] {a b c : α}
    (ha : a ≠ c) (hb : b ≠ c) : (if p then a else b) ≠ c := by
  by_cases hp : p <;> simp [hp, ha, hb]

private lemma card_inter_eq_one_of_le {A B : Block} (hne : (A ∩ B).Nonempty) (hle : (A ∩ B).card ≤ 1) :
    (A ∩ B).card = 1 := by
  have := card_pos.mpr hne; omega

private lemma inter_eq_singleton {A B : Block} {u : Fin 13} (hu : u ∈ A ∩ B) (hle : (A ∩ B).card ≤ 1) :
    A ∩ B = {u} := by
  have h1 := card_inter_eq_one_of_le ⟨u, hu⟩ hle
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have : u = y := mem_singleton.mp (hy ▸ hu)
  rw [hy, this]

private lemma disjoint_of_and_zero {e : Equiv.Perm (Fin 13)} {A B : Block}
    (hz : (label e A &&& label e B) = 0) : Disjoint A B := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  intro hne
  have hnz : (encode (A.map e.toEmbedding) &&& encode (B.map e.toEmbedding)) ≠ 0 :=
    (inter_nonzero_iff _ _).mpr (by rw [← map_inter]; exact hne.map)
  exact hnz hz

private lemma bit_hit_of_nonempty {e : Equiv.Perm (Fin 13)} {A C : Block} {m : Nat}
    (hCm : label e C = m) (hne : (C ∩ A).Nonempty) : (label e A &&& m) ≠ 0 := by
  have hnz : (encode (A.map e.toEmbedding) &&& encode (C.map e.toEmbedding)) ≠ 0 :=
    (inter_nonzero_iff _ _).mpr (by rw [← map_inter, inter_comm]; exact hne.map)
  change (label e A &&& label e C) ≠ 0 at hnz
  rw [hCm] at hnz; exact hnz

private lemma and_sub_zero {a m k : Nat} (hz : (a &&& m) = 0) (hmk : (m &&& k) = k) :
    (a &&& k) = 0 := by
  calc a &&& k = a &&& (m &&& k) := by rw [hmk]
    _ = (a &&& m) &&& k := (Nat.and_assoc a m k).symm
    _ = 0 := by rw [hz, Nat.zero_and]

private def id13 : Equiv.Perm (Fin 13) := Equiv.refl (Fin 13)

private def swap13 (a b : Fin 13) : Equiv.Perm (Fin 13) :=
  { toFun := fun x => if x = a then b else if x = b then a else x
    invFun := fun x => if x = a then b else if x = b then a else x
    left_inv := fun x => by
      by_cases hab : a = b
      · subst hab; by_cases h1 : x = a <;> simp [h1]
      · by_cases h1 : x = a
        · subst h1; simp [Ne.symm hab]
        · by_cases h2 : x = b
          · subst h2; simp [h1]
          · simp [h1, h2]
    right_inv := fun x => by
      by_cases hab : a = b
      · subst hab; by_cases h1 : x = a <;> simp [h1]
      · by_cases h1 : x = a
        · subst h1; simp [Ne.symm hab]
        · by_cases h2 : x = b
          · subst h2; simp [h1]
          · simp [h1, h2] }

private lemma label_comp_eq (g σ : Equiv.Perm (Fin 13)) (X : Block) (k m : Nat)
    (hk : label g X = k) (hm : m < 8192)
    (hbit : ∀ i : Fin 13, k.testBit i.val = m.testBit (σ i).val) :
    label (g.trans σ) X = m := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 13
  · let j : Fin 13 := ⟨t, ht⟩
    let i : Fin 13 := σ.symm j
    have hsi : σ i = j := σ.apply_symm_apply j
    have h1 : (label (g.trans σ) X).testBit t = true ↔ j ∈ X.map (g.trans σ).toEmbedding :=
      testBit_encode _ j
    have h2 : k.testBit i.val = true ↔ i ∈ X.map g.toEmbedding := by
      rw [← hk]; exact testBit_encode _ i
    have h3 : j ∈ X.map (g.trans σ).toEmbedding ↔ i ∈ X.map g.toEmbedding := by
      constructor
      · intro hj; obtain ⟨x, hx, hgx⟩ := mem_map.mp hj
        have : g x = i := σ.injective (by simpa [Equiv.trans_apply, hsi] using hgx)
        exact this ▸ mem_map_of_mem _ hx
      · intro hi; obtain ⟨x, hx, hgx⟩ := mem_map.mp hi
        simp only [Equiv.toEmbedding_apply] at hgx
        have : (g.trans σ) x = j := by rw [Equiv.trans_apply, hgx, hsi]
        exact this ▸ mem_map_of_mem _ hx
    have h4 : (label (g.trans σ) X).testBit t = k.testBit i.val := by
      cases hL : (label (g.trans σ) X).testBit t <;> cases hR : k.testBit i.val
      · rfl
      · exfalso; have := h1.mpr (h3.mpr (h2.mp hR)); rw [hL] at this; exact Bool.noConfusion this
      · exfalso; have := h2.mpr (h3.mp (h1.mp hL)); rw [hR] at this; exact Bool.noConfusion this
      · rfl
    rw [h4, hbit i, hsi]
  · have hlt1 : label (g.trans σ) X < 2 ^ t := by
      calc label (g.trans σ) X < 8192 := encode_bound _
        _ = 2 ^ 13 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt2 : m < 2 ^ t := by
      calc m < 8192 := hm
        _ = 2 ^ 13 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private lemma and_255_eq_one_of_inter {g : Equiv.Perm (Fin 13)} {b₁ b₂ s : Block} {u : Fin 13}
    (hb1 : label g b₁ = 31) (hb2 : label g b₂ = 225)
    (hu1 : u ∈ b₁) (hu2 : u ∈ b₂) (hus : u ∈ s)
    (hsb1 : s ∩ b₁ = {u}) (hsb2 : s ∩ b₂ = {u}) :
    (label g s &&& 255) = 1 := by
  have hg0 : g u = ⟨0, by decide⟩ := by
    have h1 : (31 : Nat).testBit (g u).val = true := by rw [← hb1]; exact (testBit_encode _ _).mpr (mem_map_of_mem _ hu1)
    have h2 : (225 : Nat).testBit (g u).val = true := by rw [← hb2]; exact (testBit_encode _ _).mpr (mem_map_of_mem _ hu2)
    have hchk : ∀ n < 13, (31 : Nat).testBit n = true → (225 : Nat).testBit n = true → n = 0 := by decide
    exact Fin.ext (hchk (g u).val (g u).isLt h1 h2)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk0 : k = 0
  · subst hk0
    have hm : (⟨0, by decide⟩ : Fin 13) ∈ s.map g.toEmbedding := hg0 ▸ mem_map_of_mem _ hus
    have hts : (label g s).testBit 0 = true := (testBit_encode _ _).mpr hm
    simp [hts]
  · by_cases hk8 : k < 8
    · have hfalse : (label g s).testBit k = false := by
        refine Bool.eq_false_iff.mpr fun ht => ?_
        have hlt13 : k < 13 := by omega
        have hmem : (⟨k, hlt13⟩ : Fin 13) ∈ s.map g.toEmbedding := (testBit_encode _ _).mp ht
        obtain ⟨x, hxs, hgx⟩ := mem_map.mp hmem
        simp only [Equiv.toEmbedding_apply] at hgx
        have hxu : x ≠ u := fun h => hk0 (by rw [h, hg0] at hgx; exact (Fin.ext_iff.mp hgx).symm)
        have h31_or_225 : (31 : Nat).testBit k = true ∨ (225 : Nat).testBit k = true := by
          have hchk : ∀ n < 8, (31 : Nat).testBit n = true ∨ (225 : Nat).testBit n = true := by decide
          exact hchk k hk8
        rcases h31_or_225 with h1 | h2
        · rw [← hb1] at h1
          have hm1 : (⟨k, hlt13⟩ : Fin 13) ∈ b₁.map g.toEmbedding := (testBit_encode _ _).mp h1
          obtain ⟨y, hy1, hgy⟩ := mem_map.mp hm1
          have hxy : x = y := g.injective (hgx.trans hgy.symm)
          exact hxu (mem_singleton.mp (hsb1 ▸ mem_inter.mpr ⟨hxs, hxy ▸ hy1⟩))
        · rw [← hb2] at h2
          have hm2 : (⟨k, hlt13⟩ : Fin 13) ∈ b₂.map g.toEmbedding := (testBit_encode _ _).mp h2
          obtain ⟨y, hy2, hgy⟩ := mem_map.mp hm2
          have hxy : x = y := g.injective (hgx.trans hgy.symm)
          exact hxu (mem_singleton.mp (hsb2 ▸ mem_inter.mpr ⟨hxs, hxy ▸ hy2⟩))
      have h1f : (1 : Nat).testBit k = false := by
        have hchk : ∀ n < 8, n ≠ 0 → (1 : Nat).testBit n = false := by decide
        exact hchk k hk8 hk0
      simp [hfalse, h1f]
    · have h255f : (255 : Nat).testBit k = false := by
        have : 255 < 2 ^ k := by
          calc 255 < 2 ^ 8 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.testBit_lt_two_pow this
      have h1f : (1 : Nat).testBit k = false := by
        have : 1 < 2 ^ k := by
          calc 1 < 2 ^ 8 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.testBit_lt_two_pow this
      simp [h255f, h1f]

private lemma hchk_11_12 : ∀ n < 13, (31 : Nat).testBit n = false → (225 : Nat).testBit n = false → (800 : Nat).testBit n = false → (1344 : Nat).testBit n = false → n = 11 ∨ n = 12 := by
  intro n hn h0 h1 h2 h3
  have hb : ∀ i : Fin 13, (Nat.testBit 31 i.val || Nat.testBit 225 i.val || Nat.testBit 800 i.val || Nat.testBit 1344 i.val || (i.val == 11) || (i.val == 12)) = true := by decide
  have h := hb ⟨n, hn⟩; simp [h0, h1, h2, h3] at h; exact h

private lemma hq_chk_6 : ∀ q < 32, count (256 * q + 1) = 3 → (((256 * q + 1) &&& 256) = 0 ∧ ((256 * q + 1) &&& 800) ≠ 0 ∧ ((256 * q + 1) &&& 1344) ≠ 0) → q = 6 := by
  intro q hq hc he
  have hb : ∀ i : Fin 32, (!(count (256 * i.val + 1) == 3) || !(((256 * i.val + 1) &&& 256) == 0) || (((256 * i.val + 1) &&& 800) == 0) || (((256 * i.val + 1) &&& 1344) == 0) || (i.val == 6)) = true := by decide
  have h := hb ⟨q, hq⟩; simp [hc, he.1, he.2.1, he.2.2] at h; exact h

private lemma eq_256_mul_add_one {m : Nat} (h : (m &&& 255) = 1) : m = 256 * (m / 256) + 1 := by
  have hm : m % 256 = 1 := by
    have := Nat.and_two_pow_sub_one_eq_mod m 8
    simpa using this.symm.trans h
  omega
private def maxRank0OK : Bool :=
  (List.range 8192).all fun a => a == 31 || decide (rank a < rank 31)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank0_bool : maxRank0OK = true := by decide +kernel

private theorem maxRank_0 (a : Nat) (ha : a < 8192)  (hne : a ≠ 31) :
    rank a < rank 31 := by
  have h := maxRank0_bool
  simp only [maxRank0OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with h0 | hlt

  · exact (hne h0).elim

  · exact hlt

private def maxRank1OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || decide (rank a < rank 225)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank1_bool : maxRank1OK = true := by decide +kernel

private theorem maxRank_1 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne : a ≠ 225) :
    rank a < rank 225 := by
  have h := maxRank1_bool
  simp only [maxRank1OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with (h0 | h1) | hlt

  · exact (hne0 h0).elim

  · exact (hne h1).elim

  · exact hlt

private def maxRank2OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 1537 || decide (rank a < rank 1537)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 1537) :
    rank a < rank 1537 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 1537 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 1537) (hne : a ≠ 800) :
    rank a < rank 800 := by
  have h := maxRank3_bool
  simp only [maxRank3OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with (((h0 | h1) | h2) | h3) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne2 h2).elim

  · exact (hne h3).elim

  · exact hlt

private def maxRank4OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 1537 || a == 800 || a == 1344 || decide (rank a < rank 1344)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 1537) (hne3 : a ≠ 800) (hne : a ≠ 1344) :
    rank a < rank 1344 := by
  have h := maxRank4_bool
  simp only [maxRank4OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((((h0 | h1) | h2) | h3) | h4) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne2 h2).elim

  · exact (hne3 h3).elim

  · exact (hne h4).elim

  · exact hlt
def startOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [1344, 800, 1537, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1344) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 1537 || a == 800 || a == 1344 ||
        (a &&& 255) == 0 || (a &&& 6144) == 6144 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 1537 a) || !(compatible 800 a) || !(compatible 1344 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 1537 p) || !(compatible 800 p) || !(compatible 1344 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ s ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ s.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧ ((b₁ ∩ b₂) ∩ s).Nonempty ∧ (s ∩ t₁).Nonempty ∧ (s ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) s ∧ (∀ q ∈ L, q.card = 3 → Disjoint q b₁ → (q ∩ b₂).Nonempty) ∧ (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ → Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty → (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ → ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b)) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, s₀, hsL, hb₁5, hb₂4, ht₁3, ht₂3, hs3, ht12ne, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hs12, hst1, hst2, hdsz, hall_hit2, hno, hother3⟩ := hhas
  let J := L.filter (fun A => 3 ≤ A.card)
  let E := L.filter (fun A => A.card = 2)
  let score (e : Equiv.Perm (Fin 13)) := toColex ((J.image (label e)).image rank)
  obtain ⟨e, _, best⟩ := (univ : Finset (Equiv.Perm (Fin 13))).exists_max_image score ⟨1, mem_univ _⟩
  let big := J.image (label e)
  let small := E.image (label e)
  have hlabel_inj : Function.Injective (label e) := fun A B h =>
    Finset.map_injective e.toEmbedding (encode_injective h)
  have maximal (p q : Nat) (ok : permOK p q = true) :
      toColex ((big.image (act p)).image rank) ≤ toColex (big.image rank) := by
    obtain ⟨g, hg⟩ := permExists ok
    have comm (A : Block) : label (e.trans g) A = act p (label e A) := by
      calc _ = encode ((A.map e.toEmbedding).map g.toEmbedding) := by rw [map_map]; rfl
        _ = _ := by rw [encode_map _ g (position p) hg, act, permuteFast_eq]; rfl
    have eq : J.image (label (e.trans g)) = big.image (act p) := by
      rw [Finset.image_image]; exact image_congr (fun A _ => comm A)
    simpa only [score, eq, big] using best (e.trans g) (mem_univ _)
  have hbig_bnd : ∀ a ∈ big, a < 8192 ∧ 3 ≤ count a ∧ count a ≤ 5 := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    refine ⟨encode_bound _, by simpa [label, count_encode] using (mem_filter.mp hA).2, ?_⟩
    by_cases h1 : A = b₁
    · simpa [label, count_encode, h1, hb₁5]
    · by_cases h2 : A = b₂
      · simpa [label, count_encode, h2, hb₂4]
      · have := hother3 A (mem_filter.mp hA).1 h1 h2
        have : count (label e A) = A.card := by simp [label, count_encode]
        omega

  obtain ⟨u, hu⟩ := hb12
  have hu1 : u ∈ b₁ := (mem_inter.mp hu).1; have hu2 : u ∈ b₂ := (mem_inter.mp hu).2
  have hb12_eq : b₁ ∩ b₂ = {u} := inter_eq_singleton hu (lin b₁ hb₁L b₂ hb₂L (fun h => by rw [h] at hb₁5; omega))
  obtain ⟨v1, hv1⟩ := ht1_2
  have hv1_t1 : v1 ∈ t₁ := (mem_inter.mp hv1).1; have hv1_2 : v1 ∈ b₂ := (mem_inter.mp hv1).2
  have ht1b2_eq : t₁ ∩ b₂ = {v1} := inter_eq_singleton hv1 (lin t₁ ht₁L b₂ hb₂L (fun h => by rw [h] at ht₁3; omega))
  obtain ⟨v2, hv2⟩ := ht2_2
  have hv2_t2 : v2 ∈ t₂ := (mem_inter.mp hv2).1; have hv2_2 : v2 ∈ b₂ := (mem_inter.mp hv2).2
  have ht2b2_eq : t₂ ∩ b₂ = {v2} := inter_eq_singleton hv2 (lin t₂ ht₂L b₂ hb₂L (fun h => by rw [h] at ht₂3; omega))
  obtain ⟨w, hw⟩ := ht12
  have hw_t1 : w ∈ t₁ := (mem_inter.mp hw).1; have hw_t2 : w ∈ t₂ := (mem_inter.mp hw).2
  have ht12_eq : t₁ ∩ t₂ = {w} := inter_eq_singleton hw (lin t₁ ht₁L t₂ ht₂L ht12ne)
  have hw_not2 : w ∉ b₂ := disjoint_left.mp hd12_2 hw
  have huv1 : u ≠ v1 := fun h => disjoint_left.mp hdt1 (h ▸ hv1_t1) hu1
  have huv2 : u ≠ v2 := fun h => disjoint_left.mp hdt2 (h ▸ hv2_t2) hu1
  have hv12 : v1 ≠ v2 := fun h => disjoint_left.mp hd12_2 (mem_inter.mpr ⟨hv1_t1, h ▸ hv2_t2⟩) hv1_2
  have huw : u ≠ w := fun h => hw_not2 (h ▸ hu2)
  have hv1w : v1 ≠ w := fun h => hw_not2 (h ▸ hv1_2)
  have hv2w : v2 ≠ w := fun h => hw_not2 (h ▸ hv2_2)
  let partOf : Fin 13 → Fin 9 := fun x =>
    if x = u then 0 else if x ∈ b₁ then 1 else if x = v1 then 2 else if x = v2 then 3 else
    if x ∈ b₂ then 4 else if x = w then 5 else if x ∈ t₁ then 6 else if x ∈ t₂ then 7 else 8
  let S : Fin 9 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 9 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => univ.filter (fun j : Fin 13 => 1 ≤ j.val ∧ j.val < 5)
    | 2 => {⟨5, by decide⟩}
    | 3 => {⟨6, by decide⟩}
    | 4 => {⟨7, by decide⟩}
    | 5 => {⟨8, by decide⟩}
    | 6 => {⟨9, by decide⟩}
    | 7 => {⟨10, by decide⟩}
    | _ => univ.filter (fun j : Fin 13 => 11 ≤ j.val)
  have hS_pw : ((univ : Finset (Fin 9)) : Set (Fin 9)).PairwiseDisjoint S := fun i _ j _ hne =>
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 9)) : Set (Fin 9)).PairwiseDisjoint T := by
    intro i _ j _ hne; fin_cases i <;> fin_cases j <;> first | (exfalso; exact hne rfl) | decide
  have hS_cov : univ.biUnion S = univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact ⟨partOf x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hS0 : S 0 = {u} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; simp only [h0, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS1 : S 1 = b₁.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp [h0, h1]
      · rw [if_neg h1]; simp only [h1, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS2 : S 2 = {v1} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huv1]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 (hx ▸ hv1_t1) h1
      · rw [if_neg h1]; by_cases h2 : x = v1; · simp [h2]
        · rw [if_neg h2]; simp only [h2, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = {v2} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huv2]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt2 (hx ▸ hv2_t2) h1
      · rw [if_neg h1]; by_cases h2 : x = v1; · simp [h2, hv12]
        · rw [if_neg h2]; by_cases h3 : x = v2; · simp [h3]
          · rw [if_neg h3]; simp only [h3, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS4 : S 4 = ((b₂.erase u).erase v1).erase v2 := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁
      · simp only [if_pos h1, Fin.reduceEq, false_iff]; rintro ⟨_, _, hxu, hx2⟩; exact hxu (mem_singleton.mp (hb12_eq ▸ mem_inter.mpr ⟨h1, hx2⟩))
      · rw [if_neg h1]; by_cases h2 : x = v1; · simp [h2]
        · rw [if_neg h2]; by_cases h3 : x = v2; · simp [h3]
          · rw [if_neg h3]; by_cases h4 : x ∈ b₂; · simp [h0, h2, h3, h4]
            · rw [if_neg h4]; simp only [h4, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS5 : S 5 = {w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huw]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 (hx ▸ hw_t1) h1
      · rw [if_neg h1]; by_cases h2 : x = v1; · simp [h2, hv1w]
        · rw [if_neg h2]; by_cases h3 : x = v2; · simp [h3, hv2w]
          · rw [if_neg h3]; by_cases h4 : x ∈ b₂; · simp only [if_pos h4, Fin.reduceEq, false_iff]; exact fun hx => hw_not2 (hx ▸ h4)
            · rw [if_neg h4]; by_cases h5 : x = w; · simp [h5]
              · rw [if_neg h5]; simp only [h5, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS6 : S 6 = (t₁.erase v1).erase w := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt1 hx h1
      · rw [if_neg h1]; by_cases h2 : x = v1; · simp [h2]
        · rw [if_neg h2]; by_cases h3 : x = v2; · simp only [if_pos h3, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => hv12 (mem_singleton.mp (ht1b2_eq ▸ mem_inter.mpr ⟨h3 ▸ hx, hv2_2⟩)).symm
          · rw [if_neg h3]; by_cases h4 : x ∈ b₂
            · simp only [if_pos h4, Fin.reduceEq, false_iff]; rintro ⟨_, hxv1, hxt1⟩; exact hxv1 (mem_singleton.mp (ht1b2_eq ▸ mem_inter.mpr ⟨hxt1, h4⟩))
            · rw [if_neg h4]; by_cases h5 : x = w; · simp [h5]
              · rw [if_neg h5]; by_cases h6 : x ∈ t₁; · simp [h2, h5, h6]
                · rw [if_neg h6]; simp only [h6, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS7 : S 7 = (t₂.erase v2).erase w := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt2 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt2 hx h1
      · rw [if_neg h1]; by_cases h2 : x = v1; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => hv12 (mem_singleton.mp (ht2b2_eq ▸ mem_inter.mpr ⟨h2 ▸ hx, hv1_2⟩))
        · rw [if_neg h2]; by_cases h3 : x = v2; · simp [h3]
          · rw [if_neg h3]; by_cases h4 : x ∈ b₂
            · simp only [if_pos h4, Fin.reduceEq, false_iff]; rintro ⟨_, hxv2, hxt2⟩; exact hxv2 (mem_singleton.mp (ht2b2_eq ▸ mem_inter.mpr ⟨hxt2, h4⟩))
            · rw [if_neg h4]; by_cases h5 : x = w; · simp [h5]
              · rw [if_neg h5]; by_cases h6 : x ∈ t₁
                · simp only [if_pos h6, Fin.reduceEq, false_iff]; rintro ⟨hxw, _, hxt2⟩; exact hxw (mem_singleton.mp (ht12_eq ▸ mem_inter.mpr ⟨h6, hxt2⟩))
                · rw [if_neg h6]; by_cases h7 : x ∈ t₂ <;> simp [h3, h5, h7]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 4 := by rw [hS1, card_erase_of_mem hu1, hb₁5]
  have hc2 : (S 2).card = 1 := by rw [hS2, card_singleton]
  have hc3 : (S 3).card = 1 := by rw [hS3, card_singleton]
  have hc4 : (S 4).card = 1 := by
    rw [hS4, card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, mem_erase.mpr ⟨huv2.symm, hv2_2⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨huv1.symm, hv1_2⟩), card_erase_of_mem hu2, hb₂4]
  have hc5 : (S 5).card = 1 := by rw [hS5, card_singleton]
  have hc6 : (S 6).card = 1 := by rw [hS6, card_erase_of_mem (mem_erase.mpr ⟨hv1w.symm, hw_t1⟩), card_erase_of_mem hv1_t1, ht₁3]
  have hc7 : (S 7).card = 1 := by rw [hS7, card_erase_of_mem (mem_erase.mpr ⟨hv2w.symm, hw_t2⟩), card_erase_of_mem hv2_t2, ht₂3]
  have hc8 : (S 8).card = 2 := by
    have hsum : ∑ i : Fin 9, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    have h9 : ∑ i : Fin 9, (S i).card = (S 0).card + ((S 1).card + ((S 2).card + ((S 3).card + ((S 4).card + ((S 5).card + ((S 6).card + ((S 7).card + (S 8).card))))))) := by
      simp only [Fin.sum_univ_succ, Finset.sum_empty, add_zero]; rfl
    omega
  have hcard : ∀ i : Fin 9, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
    · exact hc5.trans (by decide)
    · exact hc6.trans (by decide)
    · exact hc7.trans (by decide)
    · exact hc8.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hb1_S : b₁ = S 0 ∪ S 1 := by
    rw [hS0, hS1]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hu1; exact h⟩
  have hb2_S : b₂ = S 0 ∪ S 2 ∪ S 3 ∪ S 4 := by
    rw [hS0, hS2, hS3, hS4]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h0 : x = u; exact Or.inl (Or.inl (Or.inl h0)); by_cases h2 : x = v1; exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : x = v2; exact Or.inl (Or.inr h3); exact Or.inr ⟨h3, h2, h0, h⟩
    · rintro (((rfl | rfl) | rfl) | ⟨_, _, _, h⟩); exact hu2; exact hv1_2; exact hv2_2; exact h
  have ht1_S : t₁ = S 2 ∪ S 5 ∪ S 6 := by
    rw [hS2, hS5, hS6]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h2 : x = v1; exact Or.inl (Or.inl h2); by_cases h5 : x = w; exact Or.inl (Or.inr h5); exact Or.inr ⟨h5, h2, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hv1_t1; exact hw_t1; exact h
  have ht2_S : t₂ = S 3 ∪ S 5 ∪ S 7 := by
    rw [hS3, hS5, hS7]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h3 : x = v2; exact Or.inl (Or.inl h3); by_cases h5 : x = w; exact Or.inl (Or.inr h5); exact Or.inr ⟨h5, h3, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hv2_t2; exact hw_t2; exact h
  have hf_b1 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, hg 0, hg 1]; decide
  have hf_b2 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, map_union, hg 0, hg 2, hg 3, hg 4]; decide
  have hf_t1 : label g t₁ = 800 := by change encode (t₁.map g.toEmbedding) = 800; rw [ht1_S, map_union, map_union, hg 2, hg 5, hg 6]; decide
  have hf_t2 : label g t₂ = 1344 := by change encode (t₂.map g.toEmbedding) = 1344; rw [ht2_S, map_union, map_union, hg 3, hg 5, hg 7]; decide
  have hf_b₁ : label g b₁ = 31 := hf_b1
  have hf_b₂ : label g b₂ = 225 := hf_b2
  have hf_t₁ : label g t₁ = 800 := hf_t1
  have hf_t₂ : label g t₂ = 1344 := hf_t2
  have hus : u ∈ s₀ := by
    obtain ⟨u', hu'⟩ := hs12
    have hu'eq : u' = u := mem_singleton.mp (hb12_eq ▸ (mem_inter.mp hu').1)
    exact hu'eq ▸ (mem_inter.mp hu').2
  have hs1_eq : s₀ ∩ b₁ = {u} := inter_eq_singleton (mem_inter.mpr ⟨hus, hu1⟩) (lin s₀ hsL b₁ hb₁L (fun h => by rw [h] at hs3; omega))
  have hs2_eq : s₀ ∩ b₂ = {u} := inter_eq_singleton (mem_inter.mpr ⟨hus, hu2⟩) (lin s₀ hsL b₂ hb₂L (fun h => by rw [h] at hs3; omega))
  have hs_255 : (label g s₀ &&& 255) = 1 := and_255_eq_one_of_inter hf_b₁ hf_b₂ hu1 hu2 hus hs1_eq hs2_eq
  have hs_eq256 : label g s₀ = 256 * (label g s₀ / 256) + 1 := eq_256_mul_add_one hs_255
  have hq_lt : label g s₀ / 256 < 32 := by have := encode_bound (s₀.map g.toEmbedding); change label g s₀ < 8192 at this; omega
  have hs_cnt : count (256 * (label g s₀ / 256) + 1) = 3 := by rw [← hs_eq256]; simp [label, count_encode, hs3]
  have hq_extra : ((256 * (label g s₀ / 256) + 1) &&& 256) = 0 ∧ ((256 * (label g s₀ / 256) + 1) &&& 800) ≠ 0 ∧ ((256 * (label g s₀ / 256) + 1) &&& 1344) ≠ 0 := by
    rw [← hs_eq256]
    have hgw : g w = ⟨8, by decide⟩ := by
      have hmem : g w ∈ (S 5).map g.toEmbedding := mem_map_of_mem _ (by rw [hS5]; exact mem_singleton_self w)
      rw [hg 5] at hmem; exact mem_singleton.mp hmem
    have hwns : w ∉ s₀ := fun h => disjoint_left.mp hdsz hw h
    refine ⟨?_, bit_hit_of_nonempty hf_t₁ (by rw [inter_comm]; exact hst1), bit_hit_of_nonempty hf_t₂ (by rw [inter_comm]; exact hst2)⟩
    have ht8 : (label g s₀).testBit 8 = false := Bool.eq_false_iff.mpr fun ht => by
      obtain ⟨x, hxs, hgx⟩ := mem_map.mp ((testBit_encode (s₀.map g.toEmbedding) ⟨8, by decide⟩).mp ht)
      simp only [Equiv.toEmbedding_apply] at hgx
      exact hwns ((g.injective (hgx.trans hgw.symm)) ▸ hxs)
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
    by_cases hk : k = 8
    · subst hk; simp [ht8]
    · have h256f : (256 : Nat).testBit k = false := by
        have : (256 : Nat) = 2 ^ 8 := by decide
        rw [this, Nat.testBit_two_pow]; simp [Ne.symm hk]
      simp [h256f]
  have hq_chk := hq_chk_6

  have hq_cases : (label g s₀ / 256) = 6 := by
    exact hq_chk (label g s₀ / 256) hq_lt hs_cnt hq_extra
  have hg'_ex : ∃ g' : Equiv.Perm (Fin 13), label g' b₁ = 31 ∧ label g' b₂ = 225 ∧ label g' s₀ = 1537 ∧ label g' t₁ = 800 ∧ label g' t₂ = 1344 := by
    have hsm : label g s₀ = 1537 := by rw [hs_eq256, hq_cases]
    refine ⟨g.trans (id13), ?_⟩
    exact ⟨label_comp_eq g (id13) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (id13) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (id13) s₀ 1537 1537 hsm (by decide) (by decide), label_comp_eq g (id13) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (id13) t₂ 1344 1344 hf_t₂ (by decide) (by decide)⟩
  obtain ⟨g', hf0, hf1, hf2, hf3, hf4⟩ := hg'_ex
  have h0_in : rank 31 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 1537 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨1537, mem_image.mpr ⟨s₀, mem_filter.mpr ⟨hsL, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 800 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t₁, mem_filter.mpr ⟨ht₁L, by omega⟩, hf3⟩, rfl⟩
  have h4_in : rank 1344 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨1344, mem_image.mpr ⟨t₂, mem_filter.mpr ⟨ht₂L, by omega⟩, hf4⟩, rfl⟩
  have hm0 : 31 ∈ big := by
    have hr : rank 31 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g' (mem_univ _)) h0_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      have := maxRank_0 a (hbig_bnd a ha).1  (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · exact h0 ▸ ha
    · have := maxRank_0 a (hbig_bnd a ha).1 h0; omega
  have hm1 : 225 ∈ big := by
    have hr : rank 225 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g' (mem_univ _)) h1_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        have := maxRank_1 a (hbig_bnd a ha).1 h0 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 225
      · exact h1 ▸ ha
      · have := maxRank_1 a (hbig_bnd a ha).1 h0 h1; omega
  have hm2 : 1537 ∈ big := by
    have hr : rank 1537 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g' (mem_univ _)) h2_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 225
      · subst h1; exfalso; revert har; decide
      ·
        by_cases h2 : a = 1537
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
  have hm3 : 800 ∈ big := by
    have hr : rank 800 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g' (mem_univ _)) h3_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 1537
          · exact hr'not (h2 ▸ h2_in)
          ·
            have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 225
      · subst h1; exfalso; revert har; decide
      ·
        by_cases h2 : a = 1537
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 800
          · exact h3 ▸ ha
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 h3; omega
  have hm4 : 1344 ∈ big := by
    have hr : rank 1344 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g' (mem_univ _)) h4_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 1537
          · exact hr'not (h2 ▸ h2_in)
          ·
            by_cases h3 : a = 800
            · exact hr'not (h3 ▸ h3_in)
            ·
              have := maxRank_4 a (hbig_bnd a ha).1 h0 h1 h2 h3 (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · subst h0; exfalso; revert har; decide
    ·
      by_cases h1 : a = 225
      · subst h1; exfalso; revert har; decide
      ·
        by_cases h2 : a = 1537
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 800
          · subst h3; exfalso; revert har; decide
          ·
            by_cases h4 : a = 1344
            · exact h4 ▸ ha
            · have := maxRank_4 a (hbig_bnd a ha).1 h0 h1 h2 h3 h4; omega
  obtain ⟨B0, hB0J, hB0_eq⟩ := mem_image.mp hm0
  obtain ⟨B1, hB1J, hB1_eq⟩ := mem_image.mp hm1
  have hB0_is_b1 : B0 = b₁ := by
    have h5 : B0.card = 5 := by
      have hc : count 31 = 5 := by decide
      have := congrArg count hB0_eq; simpa [label, count_encode, hc] using this
    by_contra hne
    by_cases h2 : B0 = b₂
    · rw [h2] at h5; omega
    · have := hother3 B0 (mem_filter.mp hB0J).1 hne h2; omega
  have hB1_is_b2 : B1 = b₂ := by
    have h4 : B1.card = 4 := by
      have hc : count 225 = 4 := by decide
      have := congrArg count hB1_eq; simpa [label, count_encode, hc] using this
    by_contra hne
    have hne1 : B1 ≠ b₁ := fun h => by rw [h] at h4; omega
    have := hother3 B1 (mem_filter.mp hB1J).1 hne1 hne; omega
  have hother_3 : ∀ a ∈ big, a ≠ 31 → a ≠ 225 → count a = 3 := by
    intro a ha hne0 hne1
    obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
    have hAne0 : A ≠ b₁ := fun h => hne0 (h ▸ hB0_is_b1 ▸ hB0_eq)
    have hAne1 : A ≠ b₂ := fun h => hne1 (h ▸ hB1_is_b2 ▸ hB1_eq)
    have hle := hother3 A (mem_filter.mp hAJ).1 hAne0 hAne1
    have hge := (mem_filter.mp hAJ).2
    have : count (label e A) = A.card := by simp [label, count_encode]
    omega

  have hno_255 : ∀ A ∈ L, A.card = 3 → (label e A &&& 255) ≠ 0 := by
    intro A hAL hA3 hz
    have hz31 : (label e A &&& 31) = 0 := and_sub_zero hz (by decide)
    have hz225 : (label e A &&& 225) = 0 := and_sub_zero hz (by decide)
    have hd1 : Disjoint A b₁ := disjoint_of_and_zero (e := e) (by rw [← hB0_is_b1, hB0_eq]; exact hz31)
    have hd2 : Disjoint A b₂ := disjoint_of_and_zero (e := e) (by rw [← hB1_is_b2, hB1_eq]; exact hz225)
    exact (not_disjoint_iff_nonempty_inter.mpr (hall_hit2 A hAL hA3 hd1)) hd2

  obtain ⟨B3, hB3J, hB3_eq⟩ := mem_image.mp hm3
  obtain ⟨B4, hB4J, hB4_eq⟩ := mem_image.mp hm4
  have hB3_3 : B3.card = 3 := by have hc : count 800 = 3 := (by decide); have := congrArg count hB3_eq; simpa [label, count_encode, hc] using this
  have hB4_3 : B4.card = 3 := by have hc : count 1344 = 3 := (by decide); have := congrArg count hB4_eq; simpa [label, count_encode, hc] using this
  have hB34_ne : B3 ≠ B4 := fun h => by rw [h, hB4_eq] at hB3_eq; omega
  have hB3_d1 : Disjoint B3 b₁ := disjoint_of_and_zero (e := e) (by rw [hB3_eq, ← hB0_is_b1, hB0_eq]; decide)
  have hB4_d1 : Disjoint B4 b₁ := disjoint_of_and_zero (e := e) (by rw [hB4_eq, ← hB0_is_b1, hB0_eq]; decide)
  have hB3_2 : (B3 ∩ b₂).Nonempty := hall_hit2 B3 (mem_filter.mp hB3J).1 hB3_3 hB3_d1
  have hB4_2 : (B4 ∩ b₂).Nonempty := hall_hit2 B4 (mem_filter.mp hB4J).1 hB4_3 hB4_d1
  have hB34_hit : (B3 ∩ B4).Nonempty := by
    have hne : (label e B3 &&& label e B4) ≠ 0 := by rw [hB3_eq, hB4_eq]; decide
    have hm := (inter_nonzero_iff _ _).mp hne
    rw [← map_inter] at hm; obtain ⟨x, hx⟩ := hm; obtain ⟨y, hy, _⟩ := mem_map.mp hx; exact ⟨y, hy⟩
  have hB34_d2 : Disjoint (B3 ∩ B4) b₂ := by
    refine disjoint_left.mpr fun x hx34 hx2 => ?_
    have ht3 : (800 : Nat).testBit (e x).val = true := by rw [← hB3_eq]; exact (testBit_encode _ _).mpr (mem_map_of_mem _ (mem_inter.mp hx34).1)
    have ht4 : (1344 : Nat).testBit (e x).val = true := by rw [← hB4_eq]; exact (testBit_encode _ _).mpr (mem_map_of_mem _ (mem_inter.mp hx34).2)
    have ht2 : (225 : Nat).testBit (e x).val = true := by rw [← hB1_eq, hB1_is_b2]; exact (testBit_encode _ _).mpr (mem_map_of_mem _ hx2)
    have hchk : ∀ n < 13, (800 : Nat).testBit n = true → (1344 : Nat).testBit n = true → (225 : Nat).testBit n = true → False := by decide
    exact hchk (e x).val (e x).isLt ht3 ht4 ht2
  have hno_6144 : ∀ A ∈ L, A.card = 3 → (label e A &&& 6144) ≠ 6144 := by
    intro A hAL hA3 heq
    apply hno B3 (mem_filter.mp hB3J).1 B4 (mem_filter.mp hB4J).1 hB3_3 hB4_3 hB34_ne hB3_d1 hB3_2 hB4_d1 hB4_2 hB34_hit hB34_d2 A hAL hA3
    intro x hx
    have hxU : x ∉ b₁ ∪ b₂ ∪ B3 ∪ B4 := (mem_sdiff.mp hx).2
    have hx0 : e x ∉ b₁.map e.toEmbedding := fun h => hxU (mem_union_left _ (mem_union_left _ (mem_union_left _ (by simpa using h))))
    have hx1 : e x ∉ b₂.map e.toEmbedding := fun h => hxU (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simpa using h))))
    have hx3 : e x ∉ B3.map e.toEmbedding := fun h => hxU (mem_union_left _ (mem_union_right _ (by simpa using h)))
    have hx4 : e x ∉ B4.map e.toEmbedding := fun h => hxU (mem_union_right _ (by simpa using h))
    have ht0 : (31 : Nat).testBit (e x).val = false := by rw [← hB0_eq, hB0_is_b1]; exact Bool.eq_false_iff.mpr fun ht => hx0 ((testBit_encode _ _).mp ht)
    have ht1 : (225 : Nat).testBit (e x).val = false := by rw [← hB1_eq, hB1_is_b2]; exact Bool.eq_false_iff.mpr fun ht => hx1 ((testBit_encode _ _).mp ht)
    have ht3 : (800 : Nat).testBit (e x).val = false := by rw [← hB3_eq]; exact Bool.eq_false_iff.mpr fun ht => hx3 ((testBit_encode _ _).mp ht)
    have ht4 : (1344 : Nat).testBit (e x).val = false := by rw [← hB4_eq]; exact Bool.eq_false_iff.mpr fun ht => hx4 ((testBit_encode _ _).mp ht)
    have h11_or_12 : (e x).val = 11 ∨ (e x).val = 12 := by
      have hchk := hchk_11_12
      exact hchk (e x).val (e x).isLt ht0 ht1 ht3 ht4
    have hbit : (label e A).testBit (e x).val = true := by
      have htb := congrArg (fun m => m.testBit (e x).val) heq
      rw [Nat.testBit_and] at htb
      rcases h11_or_12 with h11 | h12
      · rw [h11] at htb ⊢; have ht6 : (6144 : Nat).testBit 11 = true := (by decide); rw [ht6, Bool.and_true] at htb; exact htb
      · rw [h12] at htb ⊢; have ht6 : (6144 : Nat).testBit 12 = true := (by decide); rw [ht6, Bool.and_true] at htb; exact htb
    have hex_mem : e x ∈ A.map e.toEmbedding := (testBit_encode _ _).mp hbit
    simpa using hex_mem
  let M : Model 7 0 := {
    big := big, small := small
    bb := by
      rintro _ ha _ hb hn; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha; obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
      exact fit_label e (lin _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1 (fun eq => hn (congrArg _ eq)))
    bs := by
      rintro _ ha _ hb; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha; obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
      exact fit_label e (lin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 (fun eq => by subst B; have := (mem_filter.mp hA).2; have := (mem_filter.mp hB).2; omega))
    maximal := maximal
    bigCard := by rw [card_image_of_injective _ hlabel_inj]; exact hL3
    ge5Card := Nat.zero_le _ }
  simp only [startOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
    bits_mem, Nat.shiftLeft_eq, one_mul] at start
  obtain ⟨⟨⟨⟨hfix, hordered⟩, hbound⟩, hcover⟩, hpairs⟩ := start
  have coversBig : ∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options := by
    intro a ha
    by_cases h0 : a = 31
    · exact Or.inl (by rw [hfix]; simp [h0])
    ·
      by_cases h1 : a = 225
      · exact Or.inl (by rw [hfix]; simp [h1])
      ·
        by_cases h2 : a = 1537
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          by_cases h3 : a = 800
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            by_cases h4 : a = 1344
            · exact Or.inl (by rw [hfix]; simp [h4])
            ·
              refine Or.inr ?_
              obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
              have ha3 := hother_3 a ha h0 h1
              obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
              have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
              have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
              have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
              have hc2 : compatible 1537 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
              have hc3 : compatible 800 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
              have hc4 : compatible 1344 (label e A) = true := M.bb _ hm4 _ ha (Ne.symm h4)
              have h := hcover (label e A) ha_lt
              simp only [ne_eq, strip_zero] at h
              rcases h with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
              · omega
              · exact (h (by omega)).elim
              · exact (h0 h).elim
              · exact (h1 h).elim
              · exact (h2 h).elim
              · exact (h3 h).elim
              · exact (h4 h).elim
              · exact (hno_255 A (mem_filter.mp hAJ).1 hA3 h).elim
              · exact (hno_6144 A (mem_filter.mp hAJ).1 hA3 h).elim
              · rw [hc0] at h; exact Bool.noConfusion h
              · rw [hc1] at h; exact Bool.noConfusion h
              · rw [hc2] at h; exact Bool.noConfusion h
              · rw [hc3] at h; exact Bool.noConfusion h
              · rw [hc4] at h; exact Bool.noConfusion h
              · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc0 : compatible 31 (label e A) = true := M.bs _ hm0 _ ha
    have hc1 : compatible 225 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 1537 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 1344 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 1537 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc3
    change compatible 1344 (encode (A.map e.toEmbedding)) = true at hc4
    rw [hij'] at hc0 hc1 hc2 hc3 hc4
    rcases hp with ((((h | h) | h) | h) | h) | h
    · rw [hc0] at h; exact Bool.noConfusion h
    · rw [hc1] at h; exact Bool.noConfusion h
    · rw [hc2] at h; exact Bool.noConfusion h
    · rw [hc3] at h; exact Bool.noConfusion h
    · rw [hc4] at h; exact Bool.noConfusion h
    · change encode _ ∈ s.pairs; rw [hij']; exact h
  have hfixed_in : ∀ a ∈ s.fixed, a ∈ M.big := by
    rw [hfix]; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hm4
    · exact hm3
    · exact hm2
    · exact hm1
    · exact hm0
  obtain ⟨c, hc⟩ := valid M hfixed_in coversBig coversSmall
    (sorted_of_ordered _ hordered) (by rw [hfix]; simpa [bound] using hbound)
  have member (A : L) : label e A.val ∈ M.big ∪ M.small := by
    by_cases h : 3 ≤ A.val.card
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨A.property, h⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨A.property, by have := size _ A.property; omega⟩))
  refine ⟨fun A => c (label e A.val), ?_⟩
  intro A B hn hm
  apply hc _ (member A) _ (member B)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨bne_iff_ne.mpr ?_, fit_label e (lin _ A.property _ B.property (fun eq => hn (Subtype.ext eq)))⟩
  apply (inter_nonzero_iff _ _).mpr; rw [← map_inter]; exact hm.map

end SupportCertW13_H222d1c

namespace SupportCertW13_H222d1c
open SupportCertW13_H222d1c.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xbc9a875642130bc9a875641320bc9a875643120bc9a875643120cba9876542310cba9876542310bc9a875621340bc9a875612430bca9876524130bca9876531420bca9876542130bca9876541320bc9a875642310bc9a875642310bc9a875632410bc9a875624310b8a9c576432108ca9b657432108b9ac765432108b9ac76543210bca9876521430bca9876521430bca9876541320bca9876542130bc9a875643210bc9a875643210cb9a875634120cb9a875634120cba9876534210cba9876534210cb9a875643120cb9a875643120,0x8ca9b57643120b8a9c657431208ca9b57643210b8a9c65743210bc9a875624130bc9a875631420cab8976543120cab8976543120c98ba56742130c98ba56741320c98ba56743210c98ba56743210c89ab56742130c89ab56741320c89ab56743210c89ab56743210c98ba56743120c98ba56743120c89ab56743120c89ab56743120cab8976543210cab8976543210c9b8a57643210ca8b965743210c8a9b57643210c8a9b65743210bca9876532140bca9876514320bc9a875641320bc9a875642130bca9876543120bca9876543120,0x8ba9c657432108ba9c57643210cb9a875643210cb9a875643210c98ba76543210c98ba76543210c89ab76543210c89ab76543210cb9a875642310cb9a875642310cba9876543120cba9876543120]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s5 : State := ⟨[2082,1344,800,1537,225,31],(readVec13 [0x902480a30111088444122051018484222109082828412208904281840a2048c806083021808a805202841410a044c02441210904,0x490244121090443021410905202881420a084a024812209083201880c2060a901420a0850228094029404902421208]),(selectMasks 0x3ecfe943fffdfe5f0c80 initialPairs)⟩
private def t5 := readTree 780 0x1242000a4100691494100054080348a498100058080348a502800302401445282400182200d229422000c210069149442000c410069149482000c8100691492a04001a0200d226666a908a88cacd12526c0246058d41028e069286d374e33704a4c8af579632ea550ae35710ad34198915ad0bac93438823183c120465c81d3dd4a90acbd34620bacc351a290b3292099c9470aaace86866e8d7034c04206246104a8f2a760ad2e36d530f8d50843276e939430ad908cf2032a0d4e295a4c39444c081b88382c1531e5d64c2658d1cb293a4e4293131cba0a98b2925424a066668cac888a452682222024604b02e348e06846085536ad0f6ad4f13938b0d4f6d0f7358d12c4cc8d144390ba9d2906290821833a46255c864c5504cc2dd0b99332938dc193ab1898b212b8c4c022226a8a87500a86e18794d2f640575022c042cec950c8e720b84e6b12975388106af3506b59302b43aa41999a2caa12115b3dc0108188c905e15b983a9cb42a5e53bd614b45aa44bd0b45d24b51acf06a670b2c8cca6aae802e8eeca4442402c912f4504386d602a7281134f796ca7299564f4819741314a74822221d4aaaab9b3111030dc840c50092293a33c49842291032e0b1bc4d5d8d1cb639e4d0bdc459ce2b5209482000c810069133935854a446585277b6616660501230a436407685347cb575b816a2799281ca4bacb8193227c8b99a20cccd9591196188894d5d50048c09862e41028d088e699c696e3265b205ead62a51d05a15de5011113ba543888543708654097025c2a89c1021683011b643ba572735a94c647a9635ccb746941d22e65d226d99964888800010de04d469294802a0ac480719a50ee59e14e1ad51e9f0ec81cf26165b2903338544475899296666401112b8c0123725a6b16c183400399079852bcab7589a2c8c4756ab1ba4354a411100391080388aa0007290007502000a82007281007320007482000b02007301007260007442000a42007241007240407422000f9aac13b847b1893666102650715790aa280ab66848cb3495712157834b34279a62341594390111000d10800c8aa0001a90001d02000a82001a81001b20001c82000b02001b01001a60001c42000a42001a41001a40401c22000f944446353633757562b012402641780380943a37732b8915a691a57628a651928b9ab7b5c90110801111001209000508801108800d4b20002502000b010023020022a0002290002482000a81002282002260002442000a41002242002240402422000f97568453333545671440210317320826a09a34975c164987baab54918689ab615b7286b4590140a000c09006914a0900060880348a508800308401a452510800310401a4542b9999ba54d12ba20a21b30b300901904232e249c065d310cbdd2c0bac3124dcbd0a962d4bdc39cd0066aa888b270cccaceee2e024084078ced0817487282b70544356b9310ea2c47357033966f2442ba999aa34d14332b3bb8b80901922533c481d9031d49c28d5a43a8b1248bd4c5d8cac562bcb08a96666a91324accaceee2e024065092ced407961269462b12590ea2c49259302b56f4d988f2c5d3a3d623c4b34b4aa1c0091110ab1e20d3c92c051094b12cda041e21d3ad841dbc24b0405b9d04e12eca8f136ec928848ca4c66660420aa0328c6775009906f52a4d024cf229564d6e7550f3636f5344d1aaaa3ccc4a43a0b330998980902a014c351bab01ca9be4a1455a0d3cdc10b5c2513b1d5d2dcd1208002c0801cc0401c98001d10800290801c90401c90101d08800288801c88401d655dcce4d19496215610c0480c98af05dd00e0225da25049ea069a56d16e590d0569e68ee389040016040036020034c0003884001484003482003480803844001444003442003b2eae666ec8a8550b0a86024066c57830f2070172f034ca924cf282550842b530d6ecb4971c222002412000a11002211001a1a040016020046040045400045200049040015020045040044c0004884001482004484004480804844001442004f2ae86e68aaa54ec0240640774310aa7612a8e6a824d0c833504e32c8f0914d2f8d30825028002252504800225250880022524a2100044a49482000891114722226c4854860b8bb0139532c69b1a710312835ba48ba69570687904a554b701497a6820c9c111154cd5a14a1d921cc04900846e014c290e2a7315e2584ae9dae48ca25d1a4d699d932384584b33364627680646101203275a61940b536b06397548129a29a47c8bb9281c7a85835900445d10d61c50d9c1cf024b14e1ab24400855cac218dae25296569e0d910698ca4a1146e38549543333464477764155501203218c7574603054389a51628b2846cba9a927b66a8197b3594215518cccd525c9116a68d99a00480c9c729855c14d022af26a2dc952d9249ca62b1605e5ad0da684a4100044888c6111135dc2a305552809ca19234dd0d0818941bd95a644bab044e3822b2ba0abc530305cb0888ae66cf0a44c90c60248042a2f2060a8644d116d2ae31754f126d4e92752ecb4931023242999aa413405428090190a09cbd82a1cb045d3b42d15c942c8b23d3933ac4e23c40ee94a6666acab16c12d06828802406c25608e8a4e7340b36d343904914ac3724f2d570918f86b342222ac1111bb4b43670b799087a4896210351989c0521832bb876a59403645a037c24b6a5c43a7579e1191d4ccd51899e029d40480c8504ea6c150e6421a219d68ae4a15c592edb1c92561de2884893746666355557611144840120a232b51541607504636a789b32c81b754982bca87a943c969a2ee2a49cd22ea5150c900000c9a05971c9a950062c2c844edc0de9a7114aa611d4e40a1a294e652a78b8a8b7389cc444432000032681261537a540a8b917414c7032a57b862689a53b6293a5940690c9a208803d30003d22003d21003d20803d20203d12003d11003d10803e4d58ce3c48aa93130ac41cbd81b20390e40554285cb4ab620cbdd6133c192d9ba409a128b124cb098001d10800290801c90401c90101d08800288801c88401d048895844459110dd81a5ac31ec24eb2116a308401485c5084de5a1295e6a14ef24a0edd658d1ae684c0003884001484003482003480803844001444003442003826490e2222e6e64ce150e0d3612a987249578200a82e2ea2d50526972ce70559914ca4d4b065730214002a120019181200a5400055200055020055080055040054c0005482005488005484005480805442005448005444005422005f2908a6666ceaa4af48a02480c24f420c61286a76a730ac254e8d530f70ec930f37458b118211001895400045200049040015020045040044c0004884001482004484004480804844001442004444004824001422004f3782d34ac310c4eee30a8606e80e437120540994ef314b8c73624832a6556d12ac64a294ad24260400160200d22a0500060480348a504800304401a45284400184200d229439b42222dbc954aaabaab3334208880918105ad30aa349ce0251c23e15ce3ad945139cc55e40be5d6235414666b0888af2a4eeee2ccca024605092ecd4076769536743124a59122b570e2ac5296ed188f2c2aaac39bb25c9932222324988d009281042a48a3a949e0518c3cd13143b59d4dbb25641d0c3b5b4e0aaaf368c70c92d02c882e6266024a04054c6e70a8af61702f2d65437344ec6b46f29691539297342aaa3d4b41c523348c3a09999809284815b1d1badaa40438a49455a44b0d138b55a4b959b662ccd098001d10800290801c90401c90101d08800288801c88401d06aee69d1555d1e4088890de0c6d84a98960602ddd56102a4c6d8e5da9040d00965ce8192516504c0003884001484003482003480803844001444003442003830e74a8a8af248ac8c8d4a202460e052c38f574ace0b4709738470ea252c2473095730d909928290002482000a81002282002260002442000a41002242002240402422000a21002222002412000a11002211001f9b928778865657a054601ab324a8613100ca27075ab24693439125a652687b78593496c8c1281400112a2da26516dd670d54569861d105110cccc888048c081e56918ec88d41186269f2c625169da32e5a9eaf1a2d62c04c00038840014840034820034808038440014440034420038326688ad04ad46ec2a3202460c8a54f6900773588cf2a2470254cb0f330ce850f3506f14290002a81002a84002a82002a60002a41002a44002a42002a40402a21002a24002a22002a11002a14002a12001f963743776294a865012503012ba47687b927418692537431c953a84b65961a4c5382148001241000540801141001130001221000520801121001120201211000510801111001209000508801108800fcccc91234ad2b102a300c01a38d4398c84b10512b6251bc21d8ac339424b52b9449243098100058080348a502800302401a45282400182200d229422000c210069149442000c410069149482000c810069149502000d0100691333376544446927340123025941ba48034770c28b1569717a895266a971285589ba6c388e0ccdd55156099c048108c60196824d5ece099c66291c56492191cd8a51a06a656e083337565455672201204361203b5893520a8487a1629615974829b618a747ab9543840cccd1121c911e05c048c0914dd9a40ec812e970625a06e5da94565a8a1e68551a9f2204441658982b7624b291037107450ca8ca540b7b52163598a9638a7122836a93164256898e04444a2150d50d8210d02582d04a51c6808619721a0aa55ced4e5d09aae5c8d9561cdcf23833337645a56792224484021b8930c2042135a376892cb1a576a1c988a4967c115678bb4390044455150d9d0d418d1822202486cd5e5aa00085e071498ea51ed5d258ca92318caa6c952c6a58520800320401a44ccce155112249cd98580048c2950991c418d162555e2ae4b2e05a8a5eae461f09e61b0da40333345664792a397801230254167a75038cb09284619ab81546297465a2817b6a3886292119a4de249f315555540444404900d4c97044192729da5e8ec9222af25cc92cdaa1e59ea2c927076145876476399c1882b42b0230a71509b8bca098735624c173ac32b469148a9b6215346a6596084e1a26191100000c84c8597115c6a9425db006d2120daa6c85c8da29ee45eda4cab020e482584c000e88400148400e48200e48080e84400144400e44200e8294820008922224445555637725716001320343a69845082575471b9c68ab71683a96a19b8c8a14992a921810039420039408038c911133ba2ba1ab0849882924bd4958814303a8c53a1b32d1c21db4ac1a5c38b26410c0401d408002a0801c64d4cd951119cae0c048c09606e9d1824d21e645a15ca98d5c4a62866d92e69152a084c000388400148400348200348080384400144400344200382a41000640803489999a32b2225a961a088c0091812b80c64a43986522d3b5c9415b3d2c4b4ad415bcd8d59b490c04007408002a080066488890d151d50d8425b2d4521d6008409d880edea561a98e6115e69cd864c62cea089040015020045040044c0004884001482004484004480804844001442004444004824001422004422003e222224a870a86ca0592012d70986f863400430caad053886f128e46d4b452e9734ea49431c281400181200d229412000c11006914b08004e21000620803700804f00404f00204e1100061080360a341bab94aca8abab0e33009019205ab23c3c84d0b21c12be0b45d1191bcd2dc1dd0a452b49110800380802780202780102685d110dd0d5998c644054089809185f1d821161ca90e69e244ed5462dcce6a152ce61088400188200dc02013c008134286ee92a8728d46aa030050c04f8a36ec12f02874b2cd46528f748330764a38764f08482000a8200fa8100fa60007442000a42007241007240407422000a2200722100759ba076ba88b85436053147152a782160a55c43b791063ba9061240839769324b90a84241000640803540807930000e21000521000d20800d20200e11000511000d10800ecdd4cbd2c45c32a183209b8d953c10b0343629da148824d380929a4c2d0102a1c85421208002a04008a08008980009108002904008908008901009088002884008888009048002844008844007c5508da61ee4445805c08d00a460c51ac19da8920d54a4e9d91cc7162a15a5ee16004a0500044a4a0900044a4a1100044d43c9d4ab111302a8aa20a21989998090211b52a1b85c4914630dbc5648a1dae3b4e5ac3dbc534bacd108a8cccc6ea0262a6288802e54e0452108d72c0f562a9274502c906ab6f1267152b6c77182a54a2bba9b4411b14a122010838a30d44a5c03c83db1498add14a4518ad429a9db5459e480b2f108f06cca262e8288024a08c650c096136759462b5304e2b6854f12f4ca592e76f918260007a44007a42007a41007a40407a24007a22007a21007c1133651665188530294777028378a41627ab403680b8369415a25b9745c29319a2654b1c8e130003a21000521003920803920203a11000511003910803a0a912ba22239dc84558a128809821bb1cd9310412544d5ac8bc328bc1b4d56590e32cd3a448098000710800290800690400690100708800288800688400704444a0c958c95c15542a6c25c72a24b16d001059cd9acaa0d1dcd2689a07194d0d26206e385020055080055040054c0005482005488005484005480805442005448005444005422005428005424003e2666a908852ec7228024604acf72114a069388ceb4251634c904436e7030ead347908482000a81002282002260002442000a41002242002240402422000a21002222002412000a11002211001f13337544876297316940123065427c08a50349ba127a56896859127b6b83981472a3c881302000894940a00089494120008949422000894928840011292904001134aaa69286906c5316ccccc20e024a0432d6e6c0ea848b518b87235165087937552904e2ed57366f3c2d5095db942ac4104cc88218338a34c5584d3c384c5da141a8d13cb18aa399318b212928c8022226b4871486ae1469252e2480a32d18042cf67054ca7348e08eb52610f16a8d610d90d201999b2caa42a5222a0bbbb0091810cda3ba5181c604d4b2895c432a15cd142e33b0c5bd61b4a02222d764456a86ca0aca60f2f134240694aef60825030d172ad6e748d2af86494c0f6792a9821344ac5a2c199b2415583bbb9a2a280901b0b5bd2a8231bc83d6644d0932092cc565c61190c25d41cce02222cae44589686c1773618f31342486a370d60a2506f10ee0cb29472ca8e614494ca076ec8413424444bcb1be1bb4a92320b302aaa80920189db2ac0545e44d14b91e535c0e39dcb555ba964d389225011270f2873308c68a88ccce2ee024a04e568ccf4174c69214a70249562f718d122a4743126b2b734399bdb2cb44b2a4222a3dbbb30b00918289024bb559841e25459bd4ac12c0c9255b3accd30e1425cf0871332c76f294e02230d0aa7202a4ca854170a1301687592e54d09676c5946e878ea4cf2392f934260007a44007a42007a41007a40407a24007a22007a21007c14544b5a3335722220868106901243614c89a7b074320b2b68751ac9a58697ba5693519a8734898130003a21000521003920803920203a11000511003910803a091112a522cd2b5e3183330bbab8098440cdb3ba1051260116462d0d9c9ca2d43dd3b1e0b29a524ce098000710800290800690400690100708800288800688400705919965cccdd4888980444d200498d2648632c5c18c98029295e26f21ed712a69d610f05d54d26081200a4c0005482005488005484005480805442005448005444005422005428005424003c2a88b066668ceeef0c2cc108024a0824ed41674486e730e2d08597316d52aa7375992e3052a92c260002442000a41002242002240402422000a21002222002412000a11002211001d932445511173c32760ac70b84b096a88926c1b900541714758ba2c3644793b2a6b18537c5625249a12814001139694b9538cb36b314c4622c888e884444666c02f0136614294416648a52b94d16f0d738af4e8330cc386eb70564260002a41002a44002a42002a40402a21002a24002a22002a11002a14002a12001d977699677a22226503243415bb83a7841c092327720964a5854b0186a950150a6819678a130001221000520801121001120201211000510801111001209000508801108800ecac399a2a922228d3223300901b8815bb4b41a04aa1c2b89348944bd5e342bd645c961ac60924924929445538ab75ccca771670444521222801260813a74240543c3c9c5168b792ab756a96a9b839b53a687ba6165958e4a9112a85d5d4d8c0502084ca69cde80d0129195e68e160589e0a5dac66da16d8a406662979b89385717301314440156aa24297a47b64006b80182793548bc3598a3b38925763c94125e99a61ece15dcc06a85110054998c4a2e929d1801524064a0f2955e2e4ea710e2d64989e5085498979333531351514440120656729354ab0430837412ba98768926baa97528ab8463b9013000312080312200312100312020311080311200311100320d412aa222ab199033b210809821b09cb65a83d2182c294c35b93c4b5538c120dcb942a4c7098001e91001e90801e90401e90101e89001e88801e88401f064cd611a9149889ddd84114048c1850ade61c14e8aa3228e506195e9a5a96e506d531ce26404c000e48800e48400e48200e48080e44800e44400e44200e828aa92666ea852ec0ed062a2024064c257834810a6c0ef6d290556a8b134d22e715396926b24260001a44001a42001a41001a40401a24001a22001a21001c13336a4445882257894056012309152ac01476342388b9765b8a236ab974a79651765b898e13000492200492100492080492020491200491100491080490a003d0a00390a000ec9b9ba222c3b595c43000b8091a4329240482d1a5d5c00d2c3498be34e3891a30bac959d47098000a90400a91000a90800a90100a88400a89000a88800a84400a85000a84800765dd524ccd65092c8062cd5580480dc58931a9421cc9c2686521ab2dc52226d88ed6a2524de484c0004488004482004484004480804448004442004444004428004422004422003b2888a44534a6aec1720ceca0269062f096c201084e5964ec31472a758a92c52734b6cf45320250400150200d229302000b0100691502800302401a45282400182200d229422000c210069149442000c41006914a4100064080348a4aaab2668888712cb02d10024ae41708198ea88b740352e506cc391254e4f522d9736346c6c92c22224b9b1ab2aa8a8092012822b53a4c33518cc153d94b8d31c438cb129d4389dd9c4406666888ecb06aaa2a02460488eac12072769032ec57455036d2ed2344af14f630d8af141999a332bb4231aa2a80918140b2885c9d91c833ca2b145654213dca3cd2c44b0a3d2a460a8100068080348a22a3b2999b2ba400920130bd485821c9b9c2d0b4c1394328bdd30ac51249acc621c30b2ca86668ce0240648a32e2e12761070d4a9304e508c2eb4af054cd75286af42a8c9a8b72229b8b03333011104657cba8321301220b7b54a98762478ac65964853165419a9129811111d554d94d9199804900c8c55a61d02d1c14a8d4661e468de0adc5aa4a16ea1a618520800320401a44cccd91d55551aaaee90420048d49e72c2240d4ee972a19c4925c518a2685a6e109e059d8d25044447555365364666012403251b618740947053a75b928279318ba637a8286ba8538612a2ab249999a2b43b313b9d515010818b4db85642983cad8cc395a61422e50ba14b58e4655a4c1ce06666a8ecb08a872b42024604e8f950006cc692f02b365944c8a32f16a31344cca913102223abb1c29a431ab20889c3c009481d163088423cba039cc2db155129b4de2d58b43cc12d5a2cd0cb2992666a8cc88ef05304cac04206ae36e114cc612c70514b362f22a95178a53629944e9547134442000a42007241007240407422000a2200722100739545ab87769875c022220111013463ca62112805b0c584ab79386374ab6594c91277985a495296221000521000d20800d20200e11000511000d10800dcb1c5d3c3acbe2b01111008880a1cce539089405b85b2ac365a1d259ab5439ac53cb264094994b110800290400890800890100908800288400888800904800284400884400745ead1d9a156de680ccc044440c9148698e04e02d482e569da492116a0a5d9064f21f2ad1a5da584a0500044a4a0900044a5bb8a788a794c44444606566a578b22201236709146bb2b802490a31795b856791c3a71c3a583a295354a816a10ccd1a61e5d515585980480d5048dd5d80c2a2ae6d50b1e0669ae092269ec985f2e164048800f48400f48200f48080f44800f44400f44200f72b6d2e70ee7240646022203490a4950636e16e0ad254a6c8f062cb0eb274c48c55372d718442000a42007241007240407422000a2200722100739333544a74b59375778222021301624b72098343608675b81a9184ab95671bac69a58a458e221000521000d20800d20200e11000511000d10800dcad34a1999a4ac1c2008a809302a095c0c48399d1e354a12bdb924ad3452bcc1338de31c6090400a91000a90800a90100a88400a89000a88800a84400a85000a848007465d50cccdd1115159999804941d04ae98241cce10e151c64aa586a2de0a964626cab0da30884001482004484004480804844001442004444004824001422004422003a2b2ca886668f4aee8d00222024c6e0256e33518611606ca96530a48f12d54b792ca94586f20260400160200d22a0500060480348a504800304401a45284400184200d2267274eb6c8e68890802222cad4c02460c4ae822c07172a53578af0b0f52d970738e9455730e58973c3b9b55c0b0000192193c294aa4655280a4a830d1934548a14c0b2599db844b9309cc05c606672eee8c90c84450d3604a62c142e84186e6a109234ad6c392a9714b712d83564966918442000a42007241007240407422000a22007221007392222546bc5411111a39703809b614510a802c2738564b796349a75876519a734586b428c221000521000d20800d20200e11000511000d10800dc9999a33ad359b91104220109c4a3b2902081cdbc32652c8c8b52bdc55cb640aa938e1b46110800290400890800890100908800288400888800904800284400884400744d8cdd611dcc44515180481114ca443200ded549e2ea59eda68a0e245ae9a28a5698e204a0500044a4a0900044c51c53aaa8aaa10b23119991888881483349b82b1882c3dc943e5d225d43b4e55c26491d263da0ce091001e90801e90401e90101e89001e88801e88401ee59a25ccae8084805541518d25eaa09501ace4494e9d20ec945de09185a25e865860888400148400e48200e48080e84400144400e44200e733297551740642c042a62ed00e6b50ca813478436818ca29516a0564c8e9225724b08442000a42001a41001a40401c22000a22001a21001b9666ab98a503210216024781b35a836506a4b27a91458127843957b214995379a68212080152200152100152020151080151200151100150880150a001509000e8a2229d4a82b00a300941993895423825cd0c29cb53acd0e31cabc333ad415b23f110800290400890800890100908800288400888800904800284400884400745dd226a2ec084c0854158e85a56a0d501edec922944d86a608d911e4591e4a2486084c080022528140011292824001129284400112666f14d3794ea8a4888cc4cc50f6604280630096d7460326b84b14d28f054f3782ed8b732f950a68b4419993322344b2c8828ad0d80b9a581144d061a1adb8289543b49dc4d22652bc0c4bb15a1480666eaf690a90c8ac622290f00252094c40c2306076f4e93158ca538a8ce574326f304b56a728199aa2a33ad23232c288bc809183289633d8981c502c54a163dd15cc363bc54a10e24c9b48091001e90801e90401e90101e89001e88801e88401ee53246a299ca5029dc620c0d409ec5b1da10328266ac8d95070e1e5456ce608c518949063088400148400e48200e48080e84400144400e44200e72d524949110eee02222064816ad1263502e8e1300ea86b758d245752a8c664f0c574a724320442000a42001a41001a40401c22000a22001a21001b93333545b554a351110870123784692100a6353ab58a9b62477b4928c6c8ba2961c74758c12080152200152100152020151080151200151100150880150a001509000e8d4c93dc3c4bd008881921ab0c49ad40a2384c1b59903cad2312ba58b582142955b0489461108002904008908008901009088002884008888009048002844008844007454ce95e65ee9c044410c9505a082c6a0515c0e51b1cdd6da008b228196e5721a9e48e48e384943cc59ae1dc22aaa83088de411a2213331009203b51ca8624e32bd65941bd64bdcad1458bc993455a1a2d4091002490802490402490102489002488802488402485001e85001c8500074519acccd6a58c411d0049820854a8d1418e0d5d9225ede861926129d7065d4ad0e08482005488005484005480805442005448005444005422005428005424003a3544ef0f30f4028804260ac92d8a75086e152416e24b06c92e28cd64270b156432310c244002241002242002240402224002221002222002214002211002211001d1a3a68968a601402133075499b72a84370a920b81568243b6a154c36155768219138412820008949302000894940a00089494120008949422000894944200089492904001128cccd5d511119624a559859980048c0855901d228d2cf2e56e45a89e0ae17269ea61cade861670da78333355544487283661660123041526704053463c58ca17b29a816b297b879a29ba587769900ccce696119518894e1a10048c098561c2c28eca4d5edae5c6292691e1a9524b105a15f11e48333365b746546225386a401230241587070a3b2235c99b6817a4a1546897b98a416857b6992044450d150e02951c12b21a5ec940a618580859d4e850dea2570328c211c9d64ef24e12d0648b5a685433336468727794245502103191b7c5a7030563824b75ca96259c8ba84ba1c968247a349a08889eb04444f29d181191031a5e254841ce10e5014862ca061aa4d501daadd15728daeade594842782222b7c111173ac54044540c759896215738439406218b2818a0b795635a9364076ca350ab742109e12454475c3333549626a099961878801203254b988a0943a7093ca6bc1257215476ba6a1b285169783a00cccd9591196189d4ddd50048c091869e0024d2a4eada06570ae8996c5e26a0b105a15d6381111cb55438885470a43509702361b8391021686087a476935a295b2a47625a3b4897448e21d5b2e5ed49a11888880000de04d2a65698840e0824472170e99522de0c81d12d9ea1ead95240a708b3969843b96c6592222000043781751a8ba6200781b2012c59457b683c3c69548ac64074a935932a0115d15cccd5d9e2626051511d9c0480cd4ae0121f28e025eb269145ac9894726ac5daca5a520d2a7082200f48080f44800f44400f44200f528888ac66766eb250a90b10cccce20248054570ec02f2870701390af2574ac39572796af4336b868d40240407422000a22007221007213533957444453829c0a8b641117877012042529a117708346093c8a95b276bc53a96876ab568cbac43a4120200e11000511000d10800d09a19c252aaaa1b943033332cd43bb80902b891b6433859ab01dccd0a596409254c5e255cb958a5621d1102401490100a88400a89000a88800a84400a85000a8480070510e18d5554cd0ddc905dd64625840481524a9ee5b18115c1cf049aeb22466a2f20d28aeeb0a18d52804808048440014420044440048240014220044220037291110d68ccd62deb15044419a1a64804900a1d45d864190f0d326f0d5e8a0a562de99aca6a256df28e88640010a04001604010540010520010904001504010728a88ca6666a8ea4c024070a4260f1340872d6b534c2e516e2b50c922f132ce4a95082502800225250480022525088002252e2199ba54395d30bb31a8aaaa0a2009019b8132b241a85d4a8c4a3163b8e4c5b1524495dc3e54e24d11516f918f295693286ec0244442ca788a351256184208a4934d67186d1208aef71460c14eb652c3ac9b9aa2ad4a44b2888c358090192013d0b61a84aa645bcd2131aa0b41cbb4535c4e3dabc915208872f95632864c000064cea430a2994b00ce802749665536f0c512e2d6616cece52692152c2a4199a4bc13c4b428aacb50090192021e2b59a8653acbd095a330a4bc1590bcb53c0dd2c49090101e89001e88801e88401e855a51110da58d8c4cd455585c04812080acd5e61194d1c696e25c8628edaa61dadea6cb30d65048080e84400144400e44200e430aa8888c724f0e62eaa2ac6340240852050eb76c98b48a630e54d23566f30d51674d307726b2c240401c22000a22001a21001a1597333347925741476185618012036402b45a96375c391754b28a81675ba2a7986b8bc4c3a9412020151080151200151100150880150a001509000dca3999b4a5244134a9a088bb2809019a01560c5b9c02a5b123e54abd28cb4bd2932c3493c354a0901009088002884008888009048002844008844006e568cccd21a8961e58d5e5504440480e5c0aad4450e82da1e1518a6e4aa159d06e7192a1ca0e658492492cb4573333b565c9908111a9a4a726b7b2220120324631a1b05b399058a695b8c744817ac5768c974ca68c75ae2121cdd19998d555584451100482508ca9455029d81d8d9ee268cb262d68a1e90e46dd6da24848080c44200c44800c44400c42aaac86666ec88cd670e122954e024a10424d137412a6c7074ed5096af7184298ed2f2825588730240407a24007a22007a21007a14266ea44450f42ec1533219820a12c779087723240a64e094486f0a2d6b30ccb68e2f148cb0353041100ec110079135375444453a27081800126421625389709347084b1875926a18a37536b99a876438612020391200391100391080390a55694a3334b484208360157035012675912ba1cc07538048b329abc675b49a248ba96712843a98159158ccce955e41d4d980480e48506a19ca00f015ea516a1ecb22a49186e12e9acd22048080344800344400344200342e88b066a6d6b11086a602f2c2e02480e42566118d2870795234ad2e84f7452d30b4f6d4b708730240409224009222009221009214007a14007214001b97a4533358a85b9245407717666012403712c97660873b3b8c5691c48a592b15ba69b85a29a439812020151080151200151100150880150a001509000dca322b1999c322bc402b4dbd5891080901928a1cdc90521c3864532c5bce34adc324938bab6563a4e0901008890008884008888008850008844008844006e69d14ccd62a148891519c5dd862c04901944825ef1a5c08ca205171e9a62a6d31a72ecd6a269ce684c080022528140011291ddc4be52c3bb52aa8aab30b3140d9911122009201c852b3595e21483c0cd39e58e51b4ac3e421d4a65439a2d8090101d08800288801c88401c860e19eee62ea5004444c940c9c09194f1e986960204412cc9e6ad3093224d948565e691ae56e584808038440014440034420034266668d4b2a4f07030e28ea2a02460e80530b6ac746a163094c4f282d2f744f512d92d094d328240402a21002a24002a22002a11002a14002a12001b999834a5a7427a51558178616012307402a5b8649736b41376825b16a5bcca7896934ba2b5994120201211000510801111001209000508801108800dcaa20bb000054b01110a1a821bd9c1620bd3152c0258905a1bcd2b41ab54c38cb12b9e30c482cb0ef099111397012222e4a6f848884a744a6c4a602c15728502e80f8c11384a94736ca2d78e6b6c95478b1366f6026040011292814001129282400112928440011292884001129211118c732583260353320770941a58693b7b041871ac528ac3468a69425b67c5b242b963c15960cccd55591e4acd1290048c0914651d940e31c14a859e6e2a250499e289a19d6e6ce22033336857648593994901230415189760a3bcb2b521748a64986257aa54267a79273a8804445518d91400000e4a5ca2e60c5d40a644185d194ca2a6b1196e0e18916acd5a93006301111365ca3cb6122220695748199c2372490517ba876834a95006a28b45380a50b463b10900cccdd6299dd208888815a4050c2e884c86424dee2a561c52a591d5a62b322d591a311d4a401111574a5a874b222222545b706308a519320b091aba198b546793687ca43bc463787693842960c5e2e9a60ec00004d05a0915c8d2a94192004adcac5e1a8e561024c4ea5619a615c64423884459a3553676673c781115012402892b61c10457a0b478a9325739b26c8a143836a9b9459210e99994d50d84465121e004815098ac6121c15829a71ead08d66e1ce88e9e2e6468f0e63848080f44800f44400f44200f42844470a098d49d41995811dc24268529acc59de4105a2f20ed289d54a31d1670ca08e6d6308e58333378544492736660180123021524a6405634898c89152a7916b7a758a9ba796b3688120203a11000511003910803908888e45194399281139032d04cc84d8a33e1894d4820bb5d242b59d3b9c2d13234c2c1a62de144d090100708800288800688400685442000894aaaa6668f4f316b2f32cc2c02408c4a5720c606af88702e9255628d9516583750f06374eb244999ab42223bbbbc0b0091810aa15ba001a4b1b4c55e2acd8e4155432cd8bab61a4206666caa888f126eee02c0246042a852e80b46970b5722b04ce30d3570c5534ed386910240402a21002a24002a22002a11002a14002a12001b952225644446a38568011177701320c589281170b24a44ba5986233761c53679a8a95b36c6494120201211000510801111001209000508801108800dca21338c21752150444099807a0963b29a6b479a04376ca568c723123cb81655481198c5731494241000541004089a99b2a2233918a80091810ac25cbe041a53a0cb42b9531a8c14bd3cb44b5523400940a000898636b8a95a5545521111333b32222749901742765085132c59097b8694ac4c697b8aab87c3bc38a662ca6308004f02004f00404d2020151080151200151100150880150a001509000e8a2c5251da888a2a3809839930150bb496032bcc1b122448d99d63c2c15a2cdac4018400271080038080278020269010090880028840088880090480028440088440076590cccd189a94c4440480dd500ad45e0d82649a291d6a1165cac5e99218a6b0e200492511096a676aee0074a422228688844447002f04720ce0285506f2d87692cb4f1578b3568ceab2d5796594c240407224007222007221007211864a147915b055502220333023891257165230387b7b984b71a6a46589a6c38694a749a90120200d12000d11000d10800d08912c0a1b8a303ba04cc84284b1523c18dbcc0293b64132d58a1d62a133259a8ca9c18e47090102489002488802488402485001e85001c850006e4ccd15d55108d842585244048c19e14aa2d424d51e86729ae5ee8e192a0a45d20a70da2848080544200544800544400542200542800542400372244702e682c80aaa0ccc130138aef74962ad20a4ec4ce4714368470b5126827370828651c240402224002221002222002214002211002211001b9333454b4222346078107b10126554312a68b08342907b45896a59a6737ba818a97bc638c124924924924924923363885444576a557777170012309215740898345437a86c951a2bcb62a43186952a6bc8b64960cccd1d95d8aacec6454048c09451c69810e30ede2515c9aa61289499e6a17186de9a22811115a3256a74607777894122b036785031581788a46a7052b945693624049a063a138a044455e895dc91831648e584ee412a61c0c56049cf191628ac21ed14a9c189241a2c5628111172b32a53570aca3098045a74ba990416720117825963a46285b373526862835318a0cccd6591625651510599d8048c0a064d1d80ee32426ad505ca0a2da9dd94aeb061692d1a401111cc6222a46650aaa708498951207336a88041281c7bc9ba7542496055943b6739456c109412baab62199a3213040c49b0b0090190aa64538229c5022e0c35594bbc91924de54dc353d9aca066a710b28a6506eee0240842ca30e0d669014e91482a52d74e524a750ccf9326d042aaa9bb22239b13048cb05098092a10c3e4d503aa4286258b1dc93c139b5d431c96431cd9d4a02222f764451948ec04d9080eceeb262b0094654e0a250256b6d2f06815384ec113868d6952c63342325c534a5d91800009132c0a9bcb22d38114420089da0caa0313413d19d433cabd1cc485490af1877332d4a68000042662d0428f34b14e0470cb24460b8294c76f0608c8d4f16c2a9172152c251b3321bc5aaab088bbc9a5400a8140912884c3d328365b1e455a4925bc1ccc29d3db1a61ccb06e8ccd090ec6ac222aaae8802520e46402aa92e0d7946ce931465750b72516e8754c292d1242404062210062240062220062133738554448559606691435871012047212b6a380c34907a5986c5b7cb2a4978a6c1b5a69c4398120203d12003d11003d10803d0d5242ca199b2d15a83bbb98aa30b00901943c63b2304d1b85d60a5c4932ca59922e4b58cac549d4e090101c89001c88801c88401c868ccd56d116548899c5dd0d5862c0481114481e4f19c108de545aa5e2f2326e9adb22e16a5aa0e6848080344800344400344200342666630ea2eb09347524412c0ee0486c9742a40ce106f477592c2a495770328c8f032aa50d02b30240409224009222009221009214007a14007214001b94464b533394558a41110888996012709262a1389074353ba88a91b65b827375b64a675ba2b439812020151080151200151100150880150a001509000dc921a33088a9193a84cc8221301c04c509258acba40320bd863545b992e2cc33e11c2b51dabe0b4d0901008890008884008888008850008844008844006e4e962d1aee26665c04440c90099409c730d69c6520056e4c26c90e2995d92e9cdb1054a9e1a592684924d5a4da2b2d28c33818b390a22111119998094033d1cc0214b1962d0aa5cbd65ce2b3b6244dbdad64541d5090102489002488802488402485001e85001c850006e5512129555e8446d4da52005c0cd8809c6e2514115ae285a529cd94e60ad18a6e9e94a28480805442005448005444005422005428005424003728c666d094cb22e6aaa852e0240648210d8b64781709390c34f6ac942cf254f48b1347118240402224002221002222002214002211002211001b945588566247111943466650170331202a14698b08663785a2948ac4759a3b52b97ab488c12492a9869578b4a53825515666164a44422223013203694b56420a7c32407ab95c886b37c19cb5a7ba189957a8120203d12003d11003d10803d0991b3888bb42ba042d03c903304a18e42ca0c130318b835b9bd29235c0ae491d55c4a2e1949090101c89001c88801c88401c8555610cce91d082a8424421a00494e45d8aea60214e42dd12b1d48e1926e61b05d28994ee4048080344800344400344200342447310e70eaaac022888b2e02a4886ce5028ed840a121530356673175950f2cb62c76551c240409224009222009221009214007a14007214001b9644a533366555a075806110990127368412b71909435406984b93a16b8a5927b8b5a72c369212020151080151200151100150880150a001509000dca91b088d22a398440332304d04bc0a29d894350328bd853614a1aa3411d213dbcd91aa8dc80901008890008884008888008850008844008844006e4555dddd62a4a00cc04881950118f30652a0c9c2d5c84161ae68c55e85ac90e126a1ae4ae40 []
private def s4 : State := ⟨[2082,1344,800,1537,225,31],(readVec13 [0x8884422209102880c242111084841414209104482140c20510246403041810c045402901420a0850226012209084822405120888,0x248122090848221810a08482901440a1050425012409104841900c40610305480a105042811404a014a024812109044812405180]),(selectMasks 0x3ecfe943fffdfe5f0c80 initialPairs)⟩
private def t4 := readTree 327 0x44400144200d22801a50400150200d229260400160200d22940a000c09006914a0900060880348a508800308401a45288400188200d229290400190200d2291112594cccdd5dd62281c5a8400490c98c6e2a41d0e101df2f25896a08595e6eaa57049ad6269b32803333465644952293411110123024581717a03423042a9b5687b56a87c99c586b7a687a94c922e6468a21c85d0f3081108414c19c57116ac1263282661e684ec99ac9d2a0c9e98c4c5949225011113aa54388854370bb64097026ca8b51102168c085a2439a567736294bc479b63528b7339415a2e91ccccd15110888ad9ee00840d5c6882c92cc250d1a172e5e9ed966a0545e6a1b22699c6668444454b62222c94a86e194f210d71264260a3296e0a43105590774d298ef4b2c681378c688cb4e053c1999c2baa32a34bd9d22809183210e58c4118649b8523c2b4d934aa0bd5abb5424ad93c60a4100064080348aa2ab25b999a2b4bd1030889c0090192a60c4084a9db852b154a43d9cb22d413d23b496455b4dcd066668b0a8ca8d2f4768c02460e842b7510461926e10e28ad374d2a82f44ceb4522d7151851a5b5a9bcd532cbabaac443149010a041882945932041ad55be548aa1a0b149dba4633cdcb538e4f08d12756aa6871444eeee968d02c0240aa674e12f128a40c656a337584c30752d78d7439128308f93c422000a22007221007193b3395744445382ca50a8a641119879012042325a11790634a093c8a95b2767953cb68c7618bb6857aca6211000511000d10800cca88400188200d228888af466676b050ac130d402a20024871847023360e8700d3994b6e52cc4ea3356ed592b056f4c9401999a2b3a222b43149bcba4b009184210abd00c01a51dda4943db2d558b414acb42b95d2ce4a1088002884008888009048002844008844006c4cccd951111f2554958055c206200664048d29c92e61a420d14c2704a9e26d9856e8b1ee2b1db1d6d8aa98502800302401a45282400182200d229422000c210069148b4d46ec8892578f912caab0aa8222024072a058b62958148f7468d30e50cb2e5672f46d7186c30e574861000a60800a482000c81006e0100a29a563333545562494860120325013b795380659541a8672b8a1692472761a4987a98a881ed4ccd61e519e665915184440480d240a25044dc32ceac9d6129a9ee158b0c5e995a28965e5087733395b4746a69a7658111012033902ba7113708445648a259b9ab58426824b56c91ca63942110005110039108038cbcd911122252d4c3541088bb39809815422cc0ab8150225b1bcde42d5cb2c61b8c21b1abcb5dcc108800288800688400665a1511121ce4a2edcc555459cc404811d40a2d6a992e4d31cda27288c61ca9a449661eea5b0e66084400144200444400482400142200442200362d470e46ce5495646f12222c46c0280a70168e2acb14193856c7928e654ce96ad2e391905375530250280022525048002252508800225251080022524a4100044888bb111135d9a1c305dd200acc29059cd8d3828942a5c31c3b4a0553e481c2320bd6249d3394c0888aa66ad0a50ec90e6024804622d00a148715938af12c2574ed7246512e8d26b4cf7142223a999abc133a833ab00901920a5b308421cc851d44bad1359528c33ce39454c5ae64608a8ca666a8e4d3012ca02406682392ce0e8744117112cb854f50b22c848f72d4eb127142a4aa1999a3223bbb20aaa80901920c63abb0182a1c4d28b145942365d4d493db3540cbdc80a8b0866668ab052ceeee72c34024064ad00f39700724eab0d42985722974d82e99569342d192c2aaa19a19ba2c95639c1883333009403a34e3b084a9b51aad4523895c944a3d65d5c120cdc15cc0ee94a6666acab16c12d06828802406c825608ea4e7340b36d343904914ac3724f2d570918f92c42439ba33329ab2ad3088a2400904cb99628d2583b0231b3944d9d628dd424c2d59452921dca0a696ca6f312cb493132888d0220240eb2257294300ec072f90d624b46aed1476566a874d6855302192a1ab153432ccab0889a180c0399315c8c9b85c823455293c25e242931cbbd5ac20e52e4a089001e88801e88401e6521f0d1554ccc8a9c19995de24660048149852d9f240e1480eac6b26d215cdb2e4ae9b122451e8e7084400144400e44200e3290e86aaaa6894576122ceb0d062c60240a5145790e6130b609362c87952ec276e559298d4e32d893c422000a22001a210019947463555534992b9031351678164012057382c97a8064590bb61bc37a8261a427c849cb6ab8a3a9c11080151200151100150880150a001509000d8add2911122c34999bc414888b32d809814c221c0bb38591864e65aa3c9d34a8c52c565b5d3623d4e1088002884008888009048002844008844006c522a3ac999ad6349460440baaa3b3200901c3b15c38b0521c48449e3d8c9524ad593b655a50b2e5e4f0c88ca6674acaa50e8ca0eee02480ec24774f00a86f26a708c3655224ad13753569174591c260400160200d22a0500060480348a504800304401a45284400184200d2267076930a96f568aa28aae2eeecd0cc024610a16aeed2744d41825712f95188a252d4329706595249674c199cd45ab42a3b33aa23c0888091824815b0a09b9e484514dc2be3c52b2159a0d32cac13564a06672b10eeee8cecb08d2822202460d2056e2826e6ae08c9504b7324b508d75916ad256359928422000a22007221007192423757974abb70111132603250ca86a41a7196502b50473b8ca596284796356c5183834792998211000511000d10800cc9d1994bd3b354400088cc22aaa80a9a2491185dab9c28344b953245c633dd1ca53b15ce60bcd4c1088002884008888009048002844008844006c56926f2a55ddf04088850d810d40e0992ae9c859411c70310eea5618d6a619059d6e0a0dc66e6604a0500044a4a0900044a223d2dbe1999928aad0dd310bc31111009a05a8362d41219c1048d5c4b2bb8d5e44b4bdaa6344d3e252089001e88801e88401e65a5ea5e4ceea00848554051012194708ea09501a82ce8651cd4ada51ed5e485a19ea60e63884400144400e44200e32c856a86ab16e86686222aacc0304086025662d356ce0f0f952c96e4b35078c8714578eb920422000a22001a21001993332876aa96b00118495555015344827230b573b50698627a49b4a8629b79a163c6178a8e11080151200151100150880150a001509000d8999a2b439491332a0a238ba80918320094b23c19195d0ba4c52dabd4a35c32d4ac3d5cd471088002884008888009048002844008844006c660a50aa21999804458e6561d005c0ce514a86614198218f24a9d15ee288d5072e5096e9ee484c08002c0401a45281400181200d229412000c11006914a1100061080348a510800310401a452520800320401a4562000ae0800ad02000d01006e0100ae0080ab13333765444497280123024534b716034ab0c86a19527219857a6a78b6295519b86986304005681000680803700805700405549999a222b1480918122a1b3c01d3820cc52b93140cbb52d32c094bad0cc24bd188002b82002b40800380802b80202aa4cccd15591e8a6c048c09144dd9940e32414a459ea122a504addea249921d6daa00c40015c10015a04001a0200dc02015526666c8aec952560246048a2f12ca071861482ceb450502cf3492ca8250ef1695001a19b332ad2e3e4921a301082a1bc5e0231a82b38d164dc192438cd4ac515e08934bc54602222f6664ce64a184b211101283456ae3310082f16d64cf5268a86b2c4f5278c494d68a67241999dc3b31323c9b14302aa80a181340bb4a829b4cd2960cd23da5c093d4e0bd415a53c25c90444d14a92ad2a8aa2228d00264078c76a230054e416912f4a6d3508796e5502a94f9728f202aab99a221c3b333538d4100928231cdb56202a1a81d0bc4e15b90cc5d614c0e3dd5b0b9c8108800288801c88401c652884001122222aca8890cf39504c4b2aa0046296ace240a1462990b38f70c7474c56f1317452692e71572c1999aaaa2324441d3480b8091834aa145202d1a462b3d8d4e10e43b593b0dcc8ba955c506666eb488925506ccc030024604ca494c80ae691319122a54ef831752a34cf796ed1714422000a22001a2100199510800310401a45290400190200d224444888aaaac6cc4ae320026410a8758d08124aca8e70375396e2d0753374e318772e8d1c62000ae0800ad02000e0200aa13333457647a29b012302454139865038c0a29167a8476541298a78926675b87c0d8cd561111ddddda04048c19d50add000d256865ae308e5a06ca94a85a6e05e17210333375844a982936660180123046524a6b05734b9ac97158a27158a29b296a7817c6b8a211000510801111001209000508801108800d88888a39a2c1a2d0529c91103330130cae040d113030cbe5bda641acac3d5a1e1e592a21bd45dcc0a0500060480348a504800304401a45284400184200d2382002b40800340401b80402b80202b84002920800320401b80402980202984002710800310401b804027802027e599154d510900480c950295a1d502d88c62a6de6e85e08c591c8d60de45a11e8c04013c010132308203828800302803702403418800302803302403182002b40800380802b80202b208003808029802029108003e5100540d5080a5d0618192058de548da0495e5c5950ec9e0da990c020131228800228401b02402e18800218401b02402d82002b40800340401b80402b20800320401b80402910800310401be49940500cd880a5e055012968a60d9cd185e561854ca1e45952998c10015a04001c04015c01015c20014904001c04014c01014c20013884001c04013c0101384400144400e44200ef2a90c6f08488024066a8051234b28f472b42ce562ca4709516cf2c38f0a8ec60800ad02000d01006e0100ae1000a482000c81006e0100a610009c42000c41006e01009c22000a22001a21001f9554763844240120365402ab1759495821b6793398a1672614523877c98476108801108800c8d02000e0200ae0080ae1000a482000e0200a60080a610009c42000e02009e00809c22000a21002222002412000f954424463750130239502718494a0632a1867551973264a86b73679158a741281400112a90e1e66656e1c8044490d5490d9888890dc05aa5302e455899242c150e1d69ace9e2f159f0628eb2dce22a88440014440034420033362ae86ccc8eee0cc60444126a130258d742ec54056cf0f2394870a712b8348b37086a914924221002a24002a22002a11002a14002a12001b175362222444306901a801550147248513c9b5067244a1a6398b5789a56a6b9387b863a28e211000510801111001209000508801108800d88bd2b8a230aaa831a0111049a01cd14b2c0bb1481622c5d1abd8a418bc64d31bdb255c30ac9098100044a4a0500044a4a0900044a4a1100044a4a2100044a4a4100044baaa9a1a1a41b3cccb333308380928130e3481942a4a2bc9ade40bcd43a195d65426138db4565cd022236b84a0e4e8c0eee472c268b096f52062b038e76b281450c0b8ec4d368405120d51180888bd19954192b85e6404a82363c9c48820b430095a93a49d43ad4311a23529195bad46064a264cccc4b4000018898e90336c6f40880acce0af1264b634624b75122c53704329073200888a6591151a1b28529d042dc4b09183a4d44020940da3e2b24b9d0549bb29dd32933dca814b10444a8a8a94ad7260ccc2112ae0264f0d684d38144990154b27036e58638b13694c6ee2ca73730111122aaa5aa43d412888cb33009904ab9a0b34815e51602e422b9cd39c24d5e5ca41b38b444b0946ccc86f14aaac222ef269002a048e458213514ca0b8ac7517892473028e972e710f4c77728421c34aa3cd32a1ac2a999b0888090394094a818d5bb02d24d34492a3bdb44a166559dd361c64c086ae52872f2ccb2222aaa69402c106e44034b5210d692d316f46858905726f4f96a69638d928224007a22007a21007994a87458933559227056660780111012632544a617106a320535234bc98a7b18c9c8a597b9847a99c2110005110039108038ca2222be11152b9c43054350434838a809a1450da55ca83a140514c62db9cb31be0cade4a998bdb66501088002888006884006664ccd61511e1728a01dc5d0d58c58048111c4b1da5814d202a94ea632d884a1669da2acb26d95ee7044200544800544400542200542800542400362942442d11132bddca84b3122238809814a0c633a383415d045cd2e09b39a2b54ad1ce118bd2ddcc04667582238d44ea14c173712e62e0a483172086307158a748c4e12ad4e92c42c852a191822222b9ab1ab3dca3303c0092011898ab4c942063a55450993cabc2b5953acc59b55dc51088002884008888009048002844008844006c5192232888ae1193b032b81c1984c84da465315b89c82a0b883d4132e1a3a3ad593460c55492b5e4e08888eaa6ca6d0f68720eb202480462c306d852818e94f742ad05336a64f154b730d5751825028002252a6c94954b6b2c049b732111c45553333220187349658b1530c20a0c4ca5678b9764abc8a1287972b8a66a82110005110039108038cdd014d2cbc665a19300888192a1c30951ad438a82625a61cdac1339054bb4284b8b4bdd04c9108800288800688400665d551120e60a8cc4d545ac5c048120d80a8d719295e56c5e271884a4e1e9921ca69a54e238442005448005444005422005428005424003637446e50f4b0b0f00022b2f202c8664a85501372ad7406f64d4b8d30268e3912c84f6d991c422000a21002222002412000a11002211001b154b2842565441119443697570170338102a1679a407c68c9b26a536825794ab36c25a8bb90124924924a88b06f516b7934ce2cc0888a42444024c128274c8410878650f82cb2f785370ed590b34716a74f74029b4243bc32b3bbb52988809022398943b0d02302bcd4b0c1dd59c92a44ad92cc11d5c50748cc69134aaac222eee90602a052c4e4a2f900ca0934c9539670434a714f26971468d31c42449ba33352caaab088a4180903932994a8a033d82354be44d195c512ca589b1d44a5dc70b6b2c6c762226062040a8e95042ca95064e0f2234ed206a92514a77120915604d66b314221006224006222006193664839868345a68220557777027103841192570b6c45aa87526343629cbbac539498a1bc92112003d11003d10803ccad2cd199a342212b330820bd3880928234391b4b85a9a4dc1d0ca5c395635dd1cae0c3c9364a089001c88801c88401c65cdd59155322aaa9d4458d9a0e50049c31850a85b201d696414ee10b1a6706dc994d1262c8ee584480034440034420033244712f06f0aaa6c022888b52e02a4890ce46298d840a1217570ed38730356d12f6754367724224009222009221009214007a14007214001b1b4b1c11c4a2a2903302220654065385c67a832703b1210b249817364a59851b47946798a99211080151200151100150880150a001509000d8bbbe1d5cc3c9c4401220091813282b25dd2cd421b823d4083c132c18a4d8b1b1ce10a8ce134cb0890008884008888008850008844008844006c494ec4470d091cc2e01d898266426958a25cd05a41945dc2f14ee28b108f1219060aa12cd7250 []
private def s3 : State := ⟨[2082,1344,800,1537,225,31],(readVec13 [0x8814406121088842420a0a1048822410a0610288123201820c086022a01480a105042811300910484241120289044422110a0848,0x24110c08504241480a2050828212809204882420c80620308182a405082821408a02500a50124090848224092028c04442211104,0x1240910484]),(selectMasks 0x3ecfe943fffdfe5f0c80 initialPairs)⟩
private def t3 := readTree 394 0x84800284401a45003492100044a504001129302000894a0500044a4a0900044a50880022524a2100044d3b2c4c3b455ccbb1211110a888882181082b918a5c0562294a41b2c4de3cde51b8344dd36559e33b0ad30888b10667332a4c12ace154ce024864a292350008716f27118a2e4d7758e4c59748ef6b2d186b342225ab19b2cd35444c4a98008880923ca9548038da1c26543315ae543bdacb6150c1e1d3295e21ce08890b0666b332c412eac14f4c02486ca252350008708f270f56b2d8518a2e4d6d9744f58f166b344d1bac43c199b48da3212202a92a810a00b1c25acd01c2d39b2893d34de1653c0a4cc5b8d3e315ca500d1772e8f2d32a646602224ece02b14e54a6026f6d6009296548f270b0e426d12c8b4d14a852c7342242b39a9c54b443daa889b99809203a93598c98a054a505560bdcb13c29b615a3413ccb45e52cd104401e26ddda26cb1da20640888804440dd9c114eb00e94a851ec1c906104e5962df322458e25942d97268e58a904a1100044ab52a5999a2d914840bc18bb20ba2009019415c4b5228319024e0e2c55bb38a2c64d5cb1ad5cbe51dd10a40022a10022a08022c10022c0802291002290802290102305115e0dcd94a404900989698e01d51e1242a614c49d85d8ea6068cc55a611edf052000ea0400150400e90400160400e88400148400e48080e828ecb066ace4e024804c4a27520c68708e174e2b250c90ac2f3502a73146eb6f8544da3bbbcad15a9aa8a830c220a219809184313ae05a51c3aa65330dc95460922e5b4c3d4994a3649bd3102401484400a85000a848006855be5ac4ce59d2aa81a20091101bb3813244552a113be064a882c98d44a339bd90a4298cb30d59bca5510c1000ac0800aa4000aa1000aa0800a91000a90800a90100b051e4ccd95559c049020895856428e0e4d16aa5a09c521a9e0dc6991849e5e55f082400142200442200332942200089494420008949d5d18ccd51e8a99c444f1a00480c9168432ec41ce099e9b124ad621d92966e066d2695a24d2584443583537297435012408521c910830467a697673a28597253198687a465a2b468415dd90ccd15e444611580480d50a4c42059cc2e69e550a29aa116c9a65c7321928add6285a56433348562406199490120326357199a80537205b8164a279b47a8c819bb7648aa368e155590ccd1d9dc81a01d240494c90c6ade60014e165e485925e2a2d058ab05a8b29af0d238b574533364992a7989a3554501203642b79c51560380b9489b6127a12546a8767caa1847239418200118100114800114200114100112200112100112020120a22b9b9b2a94009201b12b8c401aa3ca4ad30a9953c13b0d49cbc4b0d415233e1408002c08020a40021208002a080211080029080209010210554d10d0dd9dc04941da081c6610d41d65a688c5a62c698e60929cae2c68d21f04924a2132f25ea25568d469d985999051110ccc8048c09e4299120e014ae158691daf2632ca9e7148edee7296cdeb88849a465269bb032750111026560037c81256a471963083b8b342cb79a564c1089240a5a67c490a9e19aa1e115a8ccc96540444e6a1c88804c8255d1946dc4980cb3125316de2a99226c658e2eb11ee16789648888a95755351a016741444330123092728a0b4639854c58154ab762692abc7b593664ab9389c10a003d0a00390a000cca265ddba4d14c099881110b3ab888329dcabd21943e0a5801480c391ab24d1ac5320dab543e49d4e084400a85000a84800665dd6eea591e61482618d444511110cc0480e1849c07128de954212496f21a91b2e2de48daa6cb28de80428004422004422003326c734b186a88902e096ca56666444024e116b3820272512885896e70b8d4d50f3746cef2a2d54993c260400112940a00089885a6919a7bb0122220547705466600054a832b83c46327762083bb1a5bc176944169ac75a9c10b84a95190cb010880150a001509000cca666c285a9990111027402646037b13b46a31776a06395825a87b4c045b128295a045a82091c9614200294100292200292100292020294aa412a2a0880b39a19193080454c02da3c492d3438ca3395322d18bcadba104800284400884400665284400113844aa8f306b4ccc16e2a4824026c10c478ce053452b2b6335086e942f67130b88298f750952828400228200224400224200224040229453847466101250236428670715963a5931248758397698a2917384a487424100054100422100052100412020414aa33aa2a338098129b2105c8c503b4d1a348ab928b91a44c54a8c59d13ba0adef17215a402194c4444d11110cce259488066898829c0504d21ac8e32d9d6a66e31d5b1ece15ca6b28f2a84280044220044220033353097044c02402aa028880006ed8a384f4c4a861464663368ead115362c8f60f314d721120249249249249199aaaa4a3ad3c9a3a0a03333280918390e2332d81c311d5abc5a0d4954bdc30c3a64c5294dca44e0666b2e8f32a5268882cccc024604a2f28cc90612550130b8974b144ed8f427142b0e966b203e2b4cd4dacc301899810b210c3a5a1d39d3101519462c8ab5c39865b245a88522c833c82c90666aaa948eb0ec68e8810d202460e42368c0aa7530774ad4e85136534ed10f4d22b6c590924199aaaa4c3aa39a3a23333009183908ca332a98412502bd4de2415c13cb40bc9d52cdd1b4808ce8ca70c89552108d96aaa2a0240664ef592a80f1440915229706c46c37122b2d4f634538b2c5c4b2adcdcb0888819aba381a453a153081bd908043948bb1aa29cba342c9352453294a8c810912cb34f2a8a62a8c2ce2ee0246047052b6cf4e0c8ce1863144b6938ae2d70551536874932822b33253b22b088ac29bcc80981399120dac884d845d342bd1a493d429a643d25c8e35d34812f30c96cb0a4c6aa2a02e8828866024605124cb408e736a995830958f0f654c28b276f758d127138445235b32d492d9a8aa80c3a0a22198091813a132c8241c329dd38da2d13ce3cb45d4b63d4de44ab50076e888a8a9332cc2cd0a84354e44402460b4336d314846124e082f4ad9706b178f8ca59096e6e793c4344b3bbb52d29a8aa80c20a221980918214932d8239c3aaa560d2315e4bb5d4143d31dd5ce49c4e085001e85001c85000665e9e19ae268e60088804cc19d5c00514ae55e9084df01d844a0c250c95a268d61a502d52a2da4ea70422005428005424003335334b113396aa0ce26acf4888286602406c485017492730aa12acb42f65914cef96d062984f72713c2140022110022110019952cb95366f044488880ccc42226f002480e6ab682c2c0d4524f0f18752b714f96763094772b068b38244008242008240408196544337679174301250341620a948650a9a84126378597b3928372c861b5747c125730f8eb110b46a4aa74222684888646e52c02d604d350a282680b59010f930ac42d6872e5874d8f53766f54214007a1400721400199a799669745b90681358a4441433012035214270a463a6550b9978a652b878b7a6317489293c9610880150a001509000ccad4de52cc94099881110ab230883a1daa435399360ab001502bcd9a611a44ab8da3cc5348d4a085000884400884400664d61dece111485022a24c4cc8a405881a1657100dca9d1925eae1970618de6cf2af06949cae50492492492492492466ceb6888ae664a1022232aa024084ed6332260694c071750ed85724af13495124ced4b7186f30088b4d912531a0151384182ab943120880934859dac54b9a34aba242cd0dbb421e4d440666cac88cb124c16330024084a2f92e6606904136d502ae572cb6f155268902acea9514199babc22a3439a22a009181288da43b4983bcd03930dd42cd2a31444b11d32d461a4408668ceb4e752f2444490888042110d22640846a0b9531486f2c2ed516aaf7926caf563687240d0dc61b41ddc5819998091102ba14a0d39b1500ce085b5aa1bc92c3523c4ab38a2c3db491ca0a96e946668a88ad993906822202406a50e1822f4072d296d2cf14b6448af534d071724cea692c22242d199ac4410333b040b880921928aa348b021c5041dcd42e15bbadb14954ba60d3b59b4a066754ef0ed06d74cc2cc80a2aaa0248112264cab406eb4ed343913648af709250e6596937944934224ac1ba9aac3bbb28889b1809201b115b88c1a02cd284b9b0a5529cc3244d59353cc1423c90cd2e0f3505260646602224eb082ad64a34c68370ce806894413470b6e70ae052d0b1216f2f52c52a4b1b9a42343c1a088c9c809281a113408ccd05aba04baa1b415d5bab61b43d1630cdc249146b110928b50ea6868c022312d06c02460e48568239014972eb076c2f34eb2c4f9536cd304a78b53c332dc54a52b5bd2a1a20088bc4341a8091839295208c40323a64d1e5aa4d143de63b5cab4d941d9cd0158e6d71772e64eaaaaa8222ccc68880240847100a22cc81738b56f75185264cf95334293194e668b4027335cb454356683484408b166996012706212549ba903484cab8b53a79276598c1a6378195ac349c12020244b5413d8a3abd0888012184b1a10cc28801a20ac39c14b23dd2dd3133c4ad29053b443085001e85001c8500066555d22ccd1dd265a598026948550880498f128dd8005094e61529b2de8a5321af228649462deace27842200542800542400333698d10712c8ab226662044428ed0220f5648d94a604f02860069294f2b78cac50f1942ad8b35722740214002211002211001999a45a33376759c7811344457a6a87601203752291b48a703c0a7c8c51b926ca6b98691864582bb34a012494544bccda142891ab200000014c25111089b0e3aa363b01d15498ca984d2bda2c25e3c495d0a5b0e4590540cd8e4ef33152264800002cb022268b604a914e80702ce62c72c944ea5750b8e240b5137920f2c43d3333138d1099200000abc089a2d802a5d320540bb1c99e2954c3953c5abb44894a15c8b4a085001e85001c850006665158ce15d15a0285cd985885d4880480cd521241a94a4da016ee5ca95ef20592a49d26e2adb26042200542800542400332b2d112c4b94c466202224ae90440e876a98f4c63504b000240ad56682e68ecb304916d352432c21400221100221100199445333a6756605738411247a22201203a5816901ba243680794ab9c7b5976c8c127c598bc359612494ba1dc445b32a8aaa80cd390db99112220092049d642b0592432350d9ae4d3cd9bb65434b93e5c519a2d306668aac8d326c2cc828ea350a80246104ea56d2f4a6120a349056f9357185912876f97506d28214007a14007214001994845677956011104550777360123982a629175704758bca81b348b325b6a849c3926aa349010880150a001509000ccc25a99d51c8088aa2aba3b39b00b01210b948d2b8454c625a951b3cda2d1cc2333c659d9ac90850008844008844006656ce31e6330044408d409e000105926496e98696012b1308e1e95acee59c9c4c1ca18ea42e4874799c4985a11156366577745352222a380120bba673016750c22a6b1c984378b9589b34c9ca84345aa41249ed0eda26a8de556555599ed88444c88911004901cd96945849029328224ede29ec6272db20a628f26cd16a884485999b85570131735744473012a63216281b547405040c982a3b35b6a2a98376a18b6599410a003d0a00390a000ccb33443e5361c8911081a20bac08822959aa45310240b38014c21939cd5ae39b50cabdcd448b4b084400a85000a84800666d115da191c88d84411169a95ccc048c19604b06428d30a4ea1951e271a561e6cb169e62ed1e58428004422004422003328892a756ea54862210d2a72aece0248070e2542c0ae865098e7316d4cb73514e2730b74572d2c2504001129302000894a0500044a4a0900044a508800225251080022524a4100044a333a574465985278066661001234456369ab50348b052878a192cb82b917a5478a39917b62c960ccd9155691e8d44444048c0995205c5a4c22c14a99ed226e519caa2a608dde2e697220111a44224573540488b689b23703c86a10126615745ba47390879502230ab195784aa8a0cce1651116549d81dd840481094cede9940d2201526b20649aca1a45e96e89a462d9f230111953225714350c68a0840227a35ab6101254097c6398745a948a6375231964786ab8a261662c92e29610c9100444419cc48d29d2864082e16cd65add289a29525e1949f1971ece648c5629b948a4687b041440213301753a2ca7483b059720c6b142a6c531943b88a61975682b7996256d158ccdd1da5ea22204d55140480c9149e0161acdc2deea9b06e49245518ab1a60c5d92a72605554693338468270816807147012537489c8b7a05375083c167cb294296418abb96ac2ab62a961d2d69529ef0d8c8cc04449d405a25caa98c44ddd4011d00a2e8f1a65484f22ad15962590a650587c66645a2b94324011132703b81124a64a1975600b2503874ab922385947a8635a9976899426569999114e8e21511140444ced8d4049c0c90a5046302521a619ee949a328ec5d6e0d5e59ea6f2a804a1100044a2231c4ad9ab911a2a8a81c4338b0092013a95ae45302592353b8d9c4d30b1acd65c65ce48d1bcce0a72d0a7094a7722cc88024e048c65174d68e112808e3304b666d22b5034aa3526f50c19ad2a2a2b43a3a3c0b009183b2192a440d184cb02b9320c54cd8ab3955c944d2c5c30928ceeacb0d8e70103100288026ce60264b248591694c08b0134e26d12f78a24d935735966b8f57740211002a14002a12001994eaacd0936e7274c08880c22206ee6034b0648528238e0a94c04cb5304f78c6e3795672b10536d573c3b4299aca23c20b352080901b12ba9c833959c04262540cba90b4d258ad339d4594431048002844008844006652844001129442000894cc42ab4244c2f04d4e7990e207280f22575180a0d4f345706372a98f8a709738c6e682c4a9282bbb2199a2bc888c22b00901aa31498840b985cd3caa14535422d934cb8e6432515c30b4ac866690ac480c33292024064d06ae33340a6e40b702c944f368350f0e376ec9155142aab2199a333b900c030d00929ca3121bd5c029c283209324bd443cd095e5cd463b14c506b286b11086ecd0229202e0448c64ed432a0ce17168b25674e6942ca374b5092a770c2d1a41a33d34b8a20b8809283a1b12c304d51c9c5e389c3294892343adcb965d24cc309249249248e69511b0cccdd819ddea862a944048110b065e9d4212c80db056b20e4a269d6d16e5a2e549a0e68b415661acc175acc620757102830791348c7b0a6794cb9521983a4285a6542b824165338e2d164ccda2149e61ddcd11140480e1505a5d1e00e42e2b06ada0a54a55e9a45cb11458ae38545833365559a77773444101203264165747803b0a59aa856192b297a86b812939847c8c11e5519999529618444dcc04c814d888146cd83261a9d06614d2ad5e1e6292e2de50ae28989744b7b27c425301112630365a62b1a7518604104b4b239a7568987287349a3829b598e222512c8e26d09404448d81a9444a1a9d4659d0012100aa1e56cccaad5e24d1e8d9e662845334c658a798566531113444330172092582b61043a67390369b148a569b79b8a7572ab8c8960d65ed1d55d998d8d9004441ed0d4048e28944a585ac2b181601f26ea10a71171e24d12dc966a608b773573b7866255509a8211122201640a9b34750112a5652679c43a86bab74891c528c73b93982225d0891a1e582f188445dd10cc0540d16296405d0e0a426cb2e51689a1b2dd59e0a8c4e9aa5842800f42800e42800332f6c8c273329106880eeee644c66050a18ae2328f446e1109324a728cb94d698d6347564c2b72c211002a14002a1200199aba435348a78549685902224171940216381973a82b19c3006c065a487bc8251c4a7595b7a69b9a10a001108801108800cca4453336a75966057381492147220120325816c09bb243680a91a5697b84c5b9787c27b5a8ca960d4d59990d55a21100481e1184caa62501e009905d688e6dee54ca0695906adf04c080022528140011292824001128e4dd6d99a9ec04888810e5410e1400520b01645c9a600d8585521eeb164f129e6e2add80d6b2e1ee808212a95b6000021621537483610aa7056583643b24697b511b25a48989742a709198615e60eaee1458044440d540d1000931eece869851500ac4a8de1257180da1d61a71c1e61a8e658652b9c65965207777833341114440140363872971314087acc5b296a86b9ac582a1b4589a2bb982251d6d5c6dac0444410d810d4008ea08286e9c599424acad0dd6a258d15db22a0e5c13065265842200542800542400332888aa72e6ca10220ccc0eea6a02492650a562cce092d4b136346594f63068757133504f7924412000a110022110019911147aaa76703924382439234208b053519160a8a41a77c3c4689b2927c6b3587c2265bc459412698bbb95874711142555029ab2442666201a63a3c02815046b867029875ca49c1a73ab849cbc37983a210880150a001509000ccbab41c43a2822201bb00889b009599932514a3884c2462db4c3950cdadc2d34b5d12bd4608500088440088440066495c9a8a1419a56450ccd11c04c290d9c4ada4d02a23169e04a6e99ec9652d5e0656f22849249244a15d2d3dbbb9808889a1225ddd319e100e42992348ba59c83c038314254b62a9644d55c9b6352965bd40b8ad332d6ad55640444e71086886e1024e63282c5108ea1414086ed712826b9756ac6f34c378b34288862cc6b99a3011110240265007538402c5a81a4707c1173c235a94b662ab3991b45b93629960d4a68e14d5dde46005180d084c95e25181e5c2c58a28d15a614928ae0565a9f07974952684588b666622ab91124013022367306851b068b47a9a41358b49ac53a5b798194a89610a003d0a00390a000cca1a2c2b425bbc008883bb82529b00c994935140dbe022bc85b9b40cd22d9b65424ab2d1431dcb084400a85000a848006661116cd5a15de58444dcddd916cd80480cca2ca85ded829c1271255b20aa47296d2a1a294a7266042800442200442200332c6610d71373302444206826ca222e9459840b50568e26f2072e68114cb6c96150b882b3714d3302494a5b3259aa9580aa98111103b418002220c3e553a464a9404b0a00893d29dcb59539d31ce01c2da35d10ab13506b2e604660220a8c004c962094cf5062c0b056452a7350894e330f6b014ce77318214007a140072140019975884847aa7834440011666633016399245128406359a5cb04cb6ac172bba753c72cb8a99010880150a001509000ccac5d542cc93899881110ab2088321d2a5bb541930ad001582c49a3c961bdac0ca433dccc7085000884400884400665ca58aa4d9490c415de24e5110061020dc54985e51c2152eae85a0ce6d499a71f2ce89aa38 []
private def s2 : State := ⟨[2116,2082,1344,800,1537,225,31],(readVec13 [0x90848224092028c044422111048814406121088842420a0a104882140c20510246403041810a8050828213009104842405120888,0x92048824212088604282120a4051028414109404902420c80620308182a405082821408a02500a501240]),(selectMasks 0x3ecfc943fffd7a5f0c80 initialPairs)⟩
private def t2 := readTree 508 0x122200089492100044a4a08002252a0000284000282000194a0600020500020480020500050a84100012a1100044a5102000254420008949152256ecccd51b08a01dd9dce04440480d26de871041d0ca1cb28a6db14da151e6eb2e95a145a60a4ea9811115444356a43670bbbb092c8639c7a1100215740348956a427576893a2a97268358b64b9210ccd19d66a153212215ddc9c084c059b209c21ce8f0268d16462c5590a6e89ec71655922ad16602222a5c11114ba3650bbb30865a897216049b883b042182c1c65a97340a6b735795a6334a957c109e11111d94ccce571608221a01c55c0490c9a7225e001d0e130e86ae5949c8595e6ae96c4a469a2cea7844448793337a972a5546666605551701240323b655c806435c6ab978a12bc817bca921a87b9217b984a41dd2a998da6296124e6151548898085c0c46e5548aa5c21e02930ec56618b0d1698ef122ea5319327857c54b333458b2a6668771791590120376406a7b949038ac39215acb481845279a589ac21862b379e20480004a4ada5168cccde9615500444d9999c9ddc80480ec9147185d8298d629492e6a1f25e072ee93262a165324eea085566a4658634314516189012702432a43099605b37561b7a28941a8b42b358b9687ac5a901d4dd990d9eaa4d10045554064a108c9d04555815242c2309aace6adc6325a1ceb2ad58d2409400029010029020025400055080055040054c0005881002484005480805841002444005c26666ac8888b304ac024085105520c6760e6914ecae33522ae4cf432ac3134cea9908250480022528440011292884001128cccd511912d6c9a1ce6c421e20048c19c96e2052c24d22af2695c49a309169a5daa546a55c98f27047946553365493539111012702642731103b4389aa965b82c685497abb819c865a7b468c111116ccccd99495826015d40490dc984e5ae40210d51aa855f0ae16e9e0861e4a065ab12248325566111124a327077055309c817324179560045176769cb2a38485a3924b49688a6ba259212d1214cccd5158a9c25c4da5e00480d9c9302ac55610e99564a285adde6d20ab1b2e68625c8e6035679347957399440115550126826327411a540549050687923abb9874aab18867ab393b9029ed651662089e0cdd165b00d8418686ce02b142a61e265d52c9b0b0559d2c8d1908d60aa406400046080046040045400045080045040044c0004488004484004480804448004444004c24888e24666224cea12b9654a4f0750082086e00d2e864b0a2f2d52c316d30ae635084a0000484000482000320001c82000b02001a60001c42000a42001a40401c22000a22001e14444356333576255012407862479019380435aaa23576981a57826919a7681935b8414200014100008a5028002252824001129284400112919b9da3c2b55522a8a2ae0bcdb33b0091811852b63441d13048adc14a63da2894b4ba65c5c54a39a2d10666708a8aea54eee2eccac02460c5094f2d6074759043892b750e2ac52936308b4f3166f2024a6351b9ac1312aaaac30888809203901ca88aba1348191b3cc55a349bdc553c5b4c5ad1a24b0eed07872e8b0028d0294266602ac44c04e17472f71774350698b2272f48924b58acf129295282aabc9a1c325340b220b98998092813814b559c2a2d05c0bcb5950dc993b41b4a3a45d4d23ca0b5314f2ccc92ca2c88286666024a06ae40c8876690738f4b22c503356f1854f0537750f6d52844bb523cd42931aaaa888a22221998091843014a88a61caa063154bc659a38d353c594bde4b542d4f0d4f314f52d04a6aaaa22288888666024608c052b628272a818e5152d96d952f1654f16522d970753c25174d13270ab446222acf4688886660240eac8403948260aa68cf137855162d28eb71532d04f70733c284006282006284002a82002a60002a44002a42002a40402a24002a22002d133334464275730123052025b98a468377497812615694a619857164b9873a7a14200254100254200294100293000252200252100252020251200251100268a199a2ab14341809183901253444aa9c3ab9a2894348a53b0bca3448dd5a3bd12f0acf111450c62232ace68888666ad4024172684035282619508a4d752f8caf5259782b0eb8d650cf4824924924924919b9daaa222b54e4033330a3b9ba900902140db53a9831a4d5c294dc0d2e643d921bce150e35c4ca3510aaaa74c888e646c1063014e34024a8e4d39134010a86b697626f04d34f042f152c5862d2c6f2c0888abe119d393285d93044bc4a09902a0dd458209c2e1c49ad393213d3204b3d533cade304a0666710aa55308c46444c0f2c02860c822a52f41075790916e328ad5572caed56e4af92504b2824ccc43a9bd3ab4122a28a83333009201909dab34854e44c143e5d0a9cd1bb658bde1d453d9224d1086cca8cf4b4cc222b0ae686025204c64034a78f015394c96e270f2b6490b648e8f56716b1283b9e4232cb4241aacd199a1113010b85890e2b19483dc3d0445630a5cdd21ca2dd3254a9c59b4c110752e87348c68a88ccce2ee024a046e588ccf5300d141462b24997522a46e30d63126b297281ba332c2431ab3088baba24200948211900d3a0cb859b532dcc11d3cc52d942d321d8badae4a09764914af519304602226886aaaa666032cf2c4502a8a861758018e962a7512c8f3590e4ed1658c754424919b1bc2a222c1542858dda61b4c9b8090214892dd34b061a55d3e40a95d3463a1abc363cc0ae41dcf066a714a88cac4eee6e2220b0c02460462496338c1068eef72ecb655151890b356d48cb30b2421baab1c34a1d008a22aa8093c1909938d22db4a8002a630bc5e2143549db3c154cc3450c86cf2e6ed3260228a90c0304a90264e34b00a81321686cf704af951342724ce74c55141a3cab9b3a9cc808a22aa809432109938d2282a04c82b44b91dd5bc143dd31c28d49a450accd370889066664eef057257928444026c056ab4e809040c86e776d302b943591293034ea34f2ceb44665cbc55523ab3918889b331a222199ac00948294100d3209a602d223b0dc1abd34dcc2bde44de13b9c53095554de3bbcdc2aa83409ab452220a19980901c321382d249dd3aae230dce412bb64460d948cd93249bd2098000a91000a90800a90100a89000a88800ac444451d50dd9d0c19421c24b221588ee4e8400855c51ee49ab16119e290d69e4c906e2081200b81200a4c0009488009484009480809448009444009826706ca888a4ccaec2e0240906284a13474e068d190eca2553712e2b2f054d2b297083ab3565a6453ccc9888802b9a222199ab380cb12e114080209d324c9a2b55e3c4b642dbd8d43c659551ad4158d14f0eca8ce910a4c22246666644448ca8ee0336112861026240cc6e48b50f97322b7596d894ab6f5394516024a05000a06000a048008ca84100212d2cf6eef3796a941502492826666664402ac4ad097487440cf8e006d230b4af3789174b2439709584f482c4dbcd1a2a3a0aa8c18980903213195029e043a4a3e45cb512492bc0dcb9ad1dc32d45102400425e6716d20e15a94e0580058d0510ccd4069ca9890a60100f25154c262eab19e6c572ea1ae309dce678812002137294eef544aac0c270ac268828666a0240ea490541096796eb358b784d27358d59136292d16e753849b3c63dca88d0110088819998003b2a1532402e52109b859a0c18bc12dcb3c4d5a94e2b3dd4c8e4f09420001410001410004ca50300010280010240010280028542080009508800225288100012a2100044d44b544aaaaa5c0210a201909980bb2de25219cc85ab42e10d246398945d1cbc4d5b93b60955a94e0666357199256260d382eeee608a04ecb1788f407950d7234c91644e2d2ab09522826c4a46328254975b9333365686111344501203426291a41803066c7c5892baa7b58492b974c879a8c359211110d554d95d90cd804901cc9472261d025c1499d46a2e858ee0a69ac85a6ad0e08a75347566968a789222204544402130834672642086bc1959487a1c317a5c9bc59816a371b5598111229cccde6419d65861856c0490ca00a82616d0d00ed861c96a4eb1d585ea59546e9db122506485483337573111645648780120964a2b106187307934958b6a2a24569b778925aba13c539420480004aa222d9999a2ad4bb1a88893b215310090193446480ba52182e152a65bb58b54e3dc2e4b44dbd59cd00f0ed516aa68904a6800222a6ee444a7403256a48d2800ce4eb498b15792c67718d4f235196d12790754824923778b965558a454414067197bb9322226601240796384a0b2756b5c7138a9cba91c5816c8a398acb3345a80edaa218e16515555d9d844d11004901ccaa2545c5283021af05ce489e6d8e9a2e726f14d165078a485b16a832223577a8943335502906a95410217a30b5cb6ca27368791c851ba494816b4739826a965c88aa81850dd8518514ccd900600995e4a031e8e8a68d865612f2f20c5f2d9116e72148e688926b3ac39b000012223658111365745019078a40a2919a7b735b6489c632ba524b5543a6881c9a14cc5ba59c1802310bbb1523518888ca4aa012c8e2bd1c03d0cdc82d5c126325e2b433e451941ab598dd20b70b5714a62268cd0f2a66688802e0d4e852402d461892914258eeb6d13427338a4f6a792024a80000a100004525030001028001024000654208000949288100012aeeeb32525492a0df01051100c4ccc005d95c8690cec81ae72723056128dc9caa195a561e958a6a2e12902222cb31111aa365085470a5cc89621057398ac8042182a1b6cb74559430643796a679453b1098108889ab91113d2a306363843544d892039de441828940e15351caa384ad1a32ba4b5cabb2084b06666eaaa8caed506eec02460842a217304e6194f0b2d0a5496d493048f0c2d7286d0c24666b5a33335994750777170b8a40126342b9c79b708637693b86c514a2a5c24851489a281a5c39c04445528c9428d9c2166625c481d51ae5a41056061e289424d18d289aca9018ce9d46205746a6534a9834339366165aa0127092127386baa7064c064ba9358a9572591834b18245c3b9610dd2cd554e2599a44458dea1d200481608cb059ae029582272dd0ea70ac515cd26291e8ae552e68865abb8657ab371111000026842394635a71201890415c4b2ba738653ca6876927587b0190a9620500020480008b3325a9999d52cbcb3cd183ce108c11100931bc222d60089031cdd010dac3bdc2e4caa53e642da341e521024000252466670a8888d2ab0402c216f7612d32a02468c4358337120e690756578f4ad0f2d0ca2f3914b84e877443aab32232cb1d0a40b0a2809381231954c05a82a54530cba9d9454c5d9caa1b44bb9dc506ad4468c5746c89222b0a0300ea62640922eb0095396d745270eb6ece4b0d2356948514240402a24002a22002996444953333752227113687a801240691245130b970432a98615a78756b56a8c8a5b9cc439014cca2b9999a52b550430bbbb3940a9114300901b1221853ca95c9d4e64628db2533d65c5c3a8a5cc2d3e5409010068900068880066551115ccd8d149a9059c55e00480d9c4ca422ae1c10eb28695249ad9d660a62dae562cd23850800012924ae0dee0cccd664991995d1dd48444c888900642916d8185c48260a7122e9965ea05316ce13295ee298c9ea083c87455c4950000034413768111261ab93c7a5024818202436754a9b68317569c86ac5b794098210922caa65d4d5554444d110ccc05d80d880a14450d14c29b20a6e9dda6a2e8a2de66c5a5625888589c25b3342111366609a57223301a765729481060283303ab216c795a4b9548baa7b4c953b9a1ddde72222a280c51cc514c514d90d00582cd588a02a559e9e20c6572c917268728a2d0ae71a91e709a87ba74b43721110a682555222333013966a8547100528032cac97468b6a4b5751c384ba7992b9c12492492491aad9b224a4544d8888d0a1b99b1103928109b40b99302a55e04c9a42d3b414dd25e4c2c53db620cf07466aac8886a4a0eeee8a2202408512d16e220e6852b4b923148d476504d56b36f2c68d1c22522957449258b9a84888772101306a9765b807a324b08cb4c18399526a3371ac66153942920444555c950d5c2ea1c24c088d9c656a4105a186d51a4ee0e109e89e115929d62005b3c86543a84344a499285550217017261b499587063a06ca4568b513ab2149728936c3890210d99519e96998445615cd0c04a40984c80694de02a7299e56c92dce216c91d1eace2d22406436a743795701116664740158248322a1964b8a03050b695a39a74b271698b9735c6a8c1cd19961159598445565220049c11c8c806e625c1a98d92168a5e60d2ad68d0a864f16a3044783b7999575bb006a53222344433302169168b1702243a49b08c32596bc15aa781c5587a6c9379e1dd9ee451960596a2a882e4d1110cd408dc0dec85a9010e1d262331605ae6b1ac7099648696dc7270466272ca82f8a3010f100440ccca80546892f027164c0c6f0d52e56b432d88b78b742f8a53633301b21354bcc4008a2b00a9bac131938da4d2380042959a4c34ad3d0a5c90db1d3f0a6522d1ddea956c1498e1498c910ccd40841d58505c2a10f25d668f1a8d6f192092e469a272c68e2784808084480084440083288e8cb270b4f40226a6cc024066842e56308c0a914f56a4d0cb3572b50e52c374c90c3428e2dd8a433899111ab31a222199aa813c838ad0815b21a4052a23e434dd161c2e3cd54c58e49e501132d6a4a4eef4c622200d068aa6668d00292487144e200a772554f896f0accb6994ea391596d3259402454b727951200c86c244442a6aa22232900ed0f760c98ec4a3612a03655078940b866ac93112789542548253bbd144418a800aa18a21b29a80c4b1a2d91438233c4d01a54bb5a640d195aacb5d1533c910b110884b7462ca62c968c6ca6a0240e742e850128d14a8b5065367792ced72a3356e4eb1242504001129500001420001410000ca503000102800102400102800285420800095088002254408000951080022524a4100044a11116783255b8732760b6a99049c14320c954a5041581bb72769a350ab389265386c7a827b6079a300201f00201a42000241000240400240800189999b2ba222112b0091813229a4c3c81a1050ab5d43cd8ab4bd410cc2bd438b4b411202001204000464ccd5e1110d5d5c99d4048118a86e81cda0d1c211c854e25a92d964a6186ae05649f228333385974658622253a6540123024618a709093a229b96a8517b47158b4a6ba87416857c9004446b08c9600c99c2d62d25c500d59edaa4105606d294a62cd9ce602895a8a41a0f1c8a388c578aa2957a9c111110000043b64920a81604b015c4a378a92652539867b79835c62357899413ca9a52c234294d5981111019980dbb5a48b141d014c5be4548a2d3db2e1241d28c34a0ca9d2cc066674eaac8ad316754a0246084a836d304e6190e16ec2a52902ed5252a830d0d7590c2a5aba59999a2b494333431a8888090193aa6348c5029c02ce5d3a64944323d94d15cd628b3c3cd0ac912c666d50ae8eecf292a222024064ac58e32e3006e1476930c4b7472308b0d758974b2915302a3cc3421b332a1999b2c2a888809382141598a80cbdb53053d4c12a5ce455a39234d1e58c9e4c10240002524922222b111132b9c2b02dd84b4883b809a11c5d15ccd383a1465c40ab61d4b3a8c998e52b0d44b3a4f088890a6666b104ac10e12ae02486c56426d5221087290b530ae4d6e2d4b6f750d336f591c2aab321c5d439d2238b4300928392195a404c82a3be32cd89a60d14b538c1cb1c5d4ac510aacd68cb0c68628a2c30024e048a656861320b46eac34f65128350c85674b52d0f79141ab511a315d1cb22488ac00c03a99190208bd4025ce535c929c3d2dcbb392c34dd0a5c5108200488800a4510859ccc871e18841d41982642610e12868d71ae4150e32c5a55c8a69d961d708d29ec48a484a0900044a50880022519222a8888c39993b05550293a84c84da0b9518d42b482a0be52b23961c5a1e3d93434ac5ce431c4f08e88ca6666a904d00d06ee802406ec842b14e21287170b50cb853724e96d5832b52ca591c52ab342329b1a18a28b0c00938142995a184c82d9bab0a3c154d8c1d22dd3254b43de4510ab126693574e888022b002e4c84664e802b32a60194b7134cf9184cf7523168762ad1422400222200211544456336345772701861571a0120327532c899840b437c716549ab81bac86ab82ac5b96b92211000511000c8a3333a9999ac212a80d02d04c809319254398ca3c8431ae635bac21550ac395a5c8bc0dcdc90a10000a080004528140011294120008949422000899333448a59825ca551a5666684717701230246095c6743cb704319a8b2c187b925a281b598b4a69ca00cccae22091d91d921da8444054c152408d2a84dd602dd8ad52a5c528d9a2496ae4a19f2383339a8b58547667544781110123046902b6141373908ac9b857278a5642b41a595826ac8e0ccdde169d19d29195618444048c152409d06c4dcdc1e6eb2109a32695ac9a2496ac69b238bb1b88759a49855354384622236602610c3b71052a26b4c9831c57a466925c387b9144a93877982159095a5aa8a8c0445514d924ccc06a1cd16ca06564d000319ca722d1314ae59e9b09eedc71e60793a74a0744bc01114355022200034682653971a618520644bc3b7a85c959c120738ab48b9ca799c1ddd62572323158445d0dc10e90d90e40698919e4a041c19f242d0a166e8cd6720ae92c6a8cad616784924924924999994d25d290e16c0444440c8cc0900a1a5e055868d03184df22c916de6b28f22e6f1d692492ad5680555538a44473236096990b630125426b11c97808549bc4c691a827378a326a97bab37685900ccce2154aa69188c88981e58050c192c454a5c20eda3322dc6515a92e9d65aa1c95ea4aa4054377747875867111555434016022673201c5490abb8974a91356b95a839284aa8763988e30652ead22a0d980000c4cc55095a4866d6a00cdc1c9980ac591ceea2004d69205d162a5e6484a3666437a55561118789340150295722b108c8a6509569387a4b23b894791b347a63ca8e0dd19961218d598445d5d12004a4125cc806dd29c18da994a628ede62d68a16890eac56e3844768b2a7a8b872301113443555333015699642281a45354a00087c91b3ab89c792ba7c768c2b69c1233a3895446589886361110a7a527520123023a14814a50c348b6c26859bc79b7a759cabb7846999c150ea1a0e1998c0451520065c8a544c9c6d6292c0031328a55ce2dd5a8525da8d1a104475876375855517949401206423132b098a0435a659a1628738b9247b1a93578c84092d09a19ea1a2e0c0444d10d554ccc0565cd908a06914d5280031e4b29a2e9b26de61caea6c71a7044845b55576666975110646784a37736012308a512916087b456b7a39a1c835ba274b928ca3b92cca02d11968e1b15dc980444dcddd5150d66a404822ce84a05dd03121ed2699726ca30e99aa6cb24eb1972884a9ddea6e659955541184dd04d184ccd0060090dc8a415e0f1e5694d06ae631da712e2f29872aca167844800444400422c888ae70b4ad33202266ae8e024066ea24d6312e049129292af0c56f5714c3916a559518224001a22001913888754445265581405a17012302a4163b4607a98458b1875236925b69a97cba697988140d4e2d14d1592b23008888199980002cc113b5a3e58c1bb0983949902a4534e5d8e522a532c4c4ada155419319493268e688022204440006ecb6eca615634a8240a90406f512c98ec27510764d750f332824a05000a06000a048008ca84100212a11000848bc5bcacb3232583231808888111101954a58c2bb09010ca424ddb9d6425633ad39c2e1c62dd2cd068d3468ccacaeeec22288602a414b0e440e29360b6cad152f874269530c7671368531024bca9b4ab3552bb3919010a02a3918dd3942034503234ad8cb9d8c2cc09d94c1e42102400425de6a91169999a81450dc5cd450ccd40600b21c8ca81e0edd1a71ae72972e1246e709525a96da608120021290b222350c9120cc736a86ee4667204e0368ac434d6e6e033387158ca97486b257149504af92c348aa220aad509911b331ba3999ca4013c059e4c081339bc8555a4e128d235c3ad93646548aacc092508000129281800081400081200032a1040004dbcd41de51cd444b323332aaaaa908889900920391db0ab0e13843c02a4d3b59e544bd949e525c655ca1a2d61163564e52d2c404420220eae6a9073014c4a36e5062946214c572e914a92cb2ec80ed812352840a00040900011666a98a8b675b2087135551444143301203427260b59483685a4c14b79c8ac96379abc8157a29936a020480004a4a6115cccea55a280444d111d495d480480e09da4692d4410ee2b0b161a5eec726dda629d96b2e8d278945a38a757617515133012402356298b063893b4ba145a276837a269577486a9a7986154d20d1e599c5105c4c04941c918a62818e16996edc4e26e8a5ca050e9e1a50e96e188889577795333014614514564012076423270a83586873bc19c6b469b815a29b4b59ac9ba922eda292a922e6700dd4184440d110d4d94065c8dc8a1c455282ea5af0f2119e9668d62d306158a3269ae984924e92d0712e6f56aaaaaaccccc422226444802480f6752a2c2c58148a176d0f9350f924e7129915972668b503294e52e63a904444188ba33319980a01bca115408b41843d2e248b2dbb49dd3e294de51261dcc0f10ed6cd74aa6aaa210288828660246094524eb808c70ca952cf75050d4e7828e53759372712c3332b93dbc4400888331a821a21ac280c491a48938d32303244da1ad646539a9b955e2cbde55164e18b0cb508223064446acc68888666aa04f6150d22042c846802a93194f6d44a72b4f78f6331946d3811b5ac45c92d80888111019998033aa0e3a604ad20c11881a541db3c9543ab45848e2ab55bcc934e09281800081400081200032a1040004dade54549a433bb33332538888919a190092815248308d99583be59aba41e4d4613e44daa24b41ac2b52170a90e954a422220000eb06c5276ea94c34030062946e52cf0ae90d24b08534ca032151840a0004090001114864777849960222011110754800325cbbc52a62713801733a398b6764a095469a84a96859019a20480004c39c3dadbc52210889233314b9911200c8349b2a80a30c905a245d464b9d18943add63e541a9954e0d10d4aab5155606e80c2220a8a686c8032e46e5250e236a10b4d4a6d8f693487176632984d734913c2508000129281800081400081200032a1040004a5102000252492466730a888b2a50c0cccc20e02468e4b38d4eca06906a910336e5956e35252b42f64316d552448200048080048100019434555356563745012403425176a09049ab8a587b63239a867287136815279c7e24040024080008999ab2a223a93b03c0090213298a3cc281a4499ab543895cb51210cdbc5d2cb45411162456e4e29124955420a60ce462b74b2e81521124c92f70630e292d66c862ca4850c088da111b092282aa9044819ab8a5ab43809ace0d1a434953d20c5b413b24bd3134210e8ace666eeb312328888a0240704a8d73492060e764d03752b4d03642ecb34e8b44d9181d9ac2a2234ab38508b03bbd8091a11acc20bb881a31652dcb1539c4d5a4dd1465b28bc2c80ac6aeceeed597731108412724042802a862d133614f6f95664ad4292f4788d058646ad30b2422255a999ab49303cb88443080921b12baa3e45021c55954db2893e1db5248abcb444be5c808b34e94ef52a044511068cc04c2682702e5704d0132ea0b364909536ad6eb486634eb751c5da3c9214be3901108088329ab418b0553960db09ca51a04a90b45452a4baca3c043904c7102800102400044de16a52acdd9940445199195ccd140481114a4a85984c2e5a6f1cd4721d4e2aeea31e7268a1e26881200012911168cdea561aa444419a1a494ca6404902095de85987010d924ca56a2df22c4d5e2f28ed69f2e70999a7828a73aa014614614640130564723280b957698ac81ab3546a981728b5427bc358c1aeda666ad695540dd0184440e10d0d90061c8e098a5c47202e55ad4d18a9f22a4ed52907132a61d680492152a626cee248cccc49110499984886205c1b01e29d140d918828e0dee92f2466ad70ae5f21455aa496a0751b656c6acb3228311836983334402470a7459502c19390c4ab67a851a213a6b4588162b9796251721dee62e8044408880ccc015d18e85ac7152984c8c258a2dd6de289e150248e511632a6658 []
private def s1 : State := ⟨[2082,1344,800,1537,225,31],(readVec13 [0x880c242111084841414209104482140c20510246403041810c045402901420a08502260122090848224051208884422141090844,0x21810a08482901440a1050425012409104841900c40610305480a105042811404a014a0248121090448124051808884422209102,0x2481220908482]),(selectMasks 0x3ecfe943fffdfe5f0c80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1344,800,1537,225,31],(readVec13 [0x8124089900c206083021808c025402901420a08502280930091048424112049014482221108882428212108884241820a1048822,0xc80620308182a405082821408a02500a50124090848224092028c044422111048814406121088842420a0a1048822410a061028,0x248122090848221810a08484221480a205082821280920488242]),(selectMasks 0x3ecfe9c3fffdfe7f8c80 initialPairs)⟩
private def t0 := readTree 546 0x120c00020a00020880020900020a000a09006a0881039488800288401a88200065248400148200d481000329282000a81006a8081019495000014800014200014100014040014080018c40800240801a40401c22000a22001c20800220801c0c00040a00040880040900040a000a12001a11001a10801f99400009200009080009040009010009020006400036100039040016040036020036010034c0003884001484003f2e8eea6aa6a668b2d14c2042e0f35006a12e758728ca42c93174d86a48e228596d51570482d2b193828200028080028100019480803844001444003442003441003824001414003412003411003814001424003422003421003520000508000f2a40007408002a08006a04006a02006a40009208002a04008a02008a08008980007108002908006904006902007e619994954961d11098050c011cc6955925b0214c609e69a26945ec8ac6a4e1eea5e08d309a4850800050400050100050200042920a001a09001a08801c0a000a12001a11001a10801b99040015020045010045040044c0003884001484003482003481003480803844001444003442003441003824001f24444aceaf0a688860a262200297048338420c509720b076d2f586f42b38cd6f34a70f194c7294af3c20a001a09001a08801c0a000a12001a11001a10801b99040015020045010045040044c0003884001484003482003481003480803844001444003442003441003824001f34c66888906b50a110c204286350c57298368664a0d12e10cf26a580f4a4d2ed36144a8af2040a00040880040900040a000a12001a11001a10801b99040015020045010045040044c0003884001484003881000481003480803844001444003841000441003818000f28888444430ac12ac6006284b152f600e851851966e2caa2f4736cc7572a2e32714cf685920260400160200d229212001a11001a10801994c0003884001484003482003481003480803844001444003442003441003824001414003412003411003814001f2a4100064080288a4a66196aad15519c5e04a8ccc0c480d0dc164aa546d61829d952aca20b1adc506d1da2732d1a9e6327844473536385756290124016499a3084393bcb082a781596821a7653165782a9c74275b8c248009681000680803590003990000d49a19aa2aa2b3143809180830c2ca9e39ac82c14dd3239ba489435a3b44d11323cc255c5140800340401ac2001cc200068625c5998ae9488865810c15c7282d80e5889e191626acc4c521ead625d0d6ad49058caa238640004610004a04001602004602003524444a88cea8ac7080260e2c930a4144ec60452906a833574e2b26d0b5712eed89076d518212001a11001a10801994c0003884001484003482003481003480803844001444003442003441003824001414003412003411003814001f30ecaed4ed13090866664aaaa4620480c6a2654b75284a034ed391378d428ef2d0983752f6030b738212001a11001a10801994c0003884001484003482003481003480803844001444003442003441003824001414003412003411003814001f2a4100064080348a5555333444627a4b8a8110251035813b4853a674902b896a7c69702baa906872b26c9347a494088891114d5429c5804c10566da08209140a8ed865e165eace18dc625aaf229cd129a20a04001602004602003326666a8aeecee602460ce372b30460ec6e042ca953151682c4ab15284825712e9104212001a11001a10801994c0003884001484003881000481003480803844001444003841000441003818000814000811000812000814001f29482000894666af08cd0b4852a0ab3200246c2872f000e6d2538994c431497350ea249634f065916aed6b930484000482000481000193337486574244380123015469b90b3c435081276895ac71562842718a6765a92a478624080004a222999a9b13cb2328092038c1b0a8422cd4dd81bb28d144d4e3a9131d23cc5b15624450666acc94ea8f107102e0246028d70b40472c87180c4cb628f231344ea9964f2f6b454b31c250400150200d50102032908800d08400d480001420001410001404001408001cc42000a42001c40800240801a40401c22000a22001c20800220801c0c00040a00040880040900040a000a12001f9520800320401b20204066e685e7071dcea850111105540980d25216d829dc2a2b0c5e0ae5b0d485a2ed8a5604c9c520d9695e80540800340401a44d4cdd5a91119d4dc048c1856602c0d109e11eac596249856288e4a6d45e19d0a6eb0d23045685633356701203841a7150a3b082397685942a825619479762a456279b3478014200014100014040014080010a42200342100323108002908006904006902006901007088002888006884006882007048002828006824006822007028002848007e5482000c81006c80810194a810006808036804080c9999d4232aaa9c809181254abd81ab2852338cc59148b23d40c24d33dc5b50a13e1ac40666ca88908024604a28f2ac60617102cf4a5250b432ceec8331446d0f35528f81bac1a22208888093012048b44dd022b9d4a341c3cd31291adbd44b2c39dc93d24106666e888cb070f0a0246048351280758c084aec2913234b6ec4ac2f30550d52eb66b10211001a1080191884001484003881000481003480803844001444003841000441003818000814000811000812000814001424003f2a410006408036404080c9999a4a23888ab8092b01a3081b9a55cad415bb25c4b92d43cb52d91528cb43e4242066668886aaa024ac46030a8068ed370e2c5442ed53716c312f44a8f513486f4260400160200d22908800d08400c8c42000a42001a41001a40801a40401c22000a22001a21001a20801c12000a0a001a09001a08801c0a000a12001f9520800320401a4524a81000680803489a99bad322233a9a0091838ca40131a523c05ad3b0c490b2c511cb90ab4c55ca51361ac608ad0ae666a8c02406422a0f13461706904d2b48f6cea830530c8f448ead3546d00222c32999caa00901930c83a021b3c1a42d38db4910b2bc54d42a0c93abdd41b40088890e72c6aaaa2a02480a214ace8916414730d4e5724f4306d0e32c4a6d246f9671101999a2223b29b888b8091820a50c581dac8214b3c562c5ab3cd133cad15c2d4c1361ac508688c6f10a748aa6a024804c30a36c812ae1904ed75072e872ca566eb2d5522f6592714211001a1080191884001484003482003481003480803844001444003442003441003824001414003412003411003814001424003f2a41000640803489b99a222aaa8b8c000091a3086084a9a1c2a13cc5d3651bb094c34d39465c33c92da2c508888c6ce86ac024804b220d2e8108e4634d0b2eb426d056d0f4a76e32714e6f8211001a1080191884001484003881000481003480803844001444003841000441003818000814000811000812000814001424003f33153166675360642c0842a02ecb7094cb21468786184334e90a2b1284cf174ce4f62a496c528250400150200d229302000b01006a8201099480803844001444003442003441003824001414003412003411003814001424003422003421003540021520021f2a2100062080288a4a4100064080348a2222849a6566a844453045455001326125779b08269354608931a74cbc6b1a5871a9b837c8ac793a4ca4300401f00401a81000680803641008640408589999b2aaa222431009180a9ca42029a493828bb52c4ddcb8d341350cb95c1433d4c35c5120204224cccdd51151951a5ecd9d8048c0471aa1208c324dc2d091d5a6a2e4509e15a56ca961aaca9625833337659694654528344450123041941760a3bca382098276159b7b69a258b654987a872cc57981125a2958ccce55a0c88891d5100841d468810ad0c0ecd2f1a1e96459e96e066056b259e5a1eb2e0e80640004610004a04001602004604004540004520004904001502004504004a28888ca7066c6aeaee402414c2ae1681287070a85302d36e5534a384d7870d6e434b30c6920301006a8201091480803844001444003442003441003824001414003412003411003814001424003422003421003520021604001f34c54ed0ed2f0af2666666a8aaa291408240c0e72b43596740ae836cb19304d96f34c90f243729164250750302000b01006a82010994920200e11000511000d10800d10400e09000505000d04800d04400e05000509000d08800d08400f4a88400188200d22908a8e4465d644a2811111032a031bdd141249838e1508432d5c4a1a9b5623ca4b8b29d3cc1aa5e0cf06666c888ecb5246aab002460a834b2c8071960e922ce9504502cf356ed0a2534f6518711c1a19ba33aaadace3121a2010842b8de0231a829bc8d9356444a193b5b9345c8d153448d21c91208002a04008a08008655554dccd11108d666580049420c4a5029950d200dc6a18b2ee9c7209ae19e6985e688d52404220034210032384002710800310401b804026901007088002888006884006882007048002828006824006822007028002848007e4cccd2e2a709dddc4d5954048119c2dd60e94248c8612e699a146ac9311a04a69065ee294e484220034210032388004510800310401b804044901007088002888006884006882007048002828006824006822007028002848007e51a9b225a43b80888cab2809022bc50a9811a3c3dcbd643131ae154da34c5596131e54e234806666f084446aaa02460eac24ac12744f1230f4c9696ec3153503728ce8b05669002604001129240401c22000a22001a21001a20801c12000a0a001a09001a08801c0a000a12001a11001a10801e94a2100044a4a4100044a444459b633365822208188a001247914839c084323c820b175689bab69517ac5c36977ab5266a59c0cccd515995eca8ee45c4048c1452861810e30ec164a986e1e2515c9a9f12a4899e6a15a240111178cc438a4750ca6409502672893102168301b1ca978345658a7646b954354937274b900444590cd0ea10d43312c254099e69e04085a0c0604d4d8a529ca521cd6ae6950a9ed592e403333565545945a41444775601230218b477a303980c5a61492b898651b2a29a76b68b9a7c349622080284abbbe1a1a221caa9bb3332008093c0c1634dc03a18235100bd1da94d0cb5aaa54e5cda9541aa4c0aaaad188666e988ca02f47636c024a6304953700a692a00f836cf1254e5098d536ec6c9251786f38240401c22000a22001a21001a20801c12000a0a001a09001a08801c0a000a12001a11001a10801e98bc495ba882676691647777859501203160a6754b809827cb48a29c392b1654a1a73b9c43a253549e120200e11000511000d10800d10400e09000505000d04800d04400e05000509000d08800d08400f49d44b3cc2d111288b8a22222d438091830a00a52dd0114db4b9c5b62c1dacbb63b641cde54b91aa4f0901006890006888006884006882006830006828006824006822006850006848006844006842007a54410108964455933347529b07177361665101203a98b76507439a0cc451c64728a47cab28a6b232cb8599349e14c32bb3b8c422182a93b3301180bd24c5b02d3dd0464b9e4952588c91ad641a1328a1a0ac80888b0e6a6c5286a02480b22c366108b24f520d0ca62536ec74850eb52d0f46efc250400150200d50102032928200028080028100019844001444003841000441003818000814000811000812000814001424003422003421003540000520000508000f2a210006208036204000ca520800320401b202040652940000920000908000904000901000902000628888cc6a66c6aeaeeac4024806b4e2181087268b24d12356e5843314b96f7930d46d8b625149304900004840004820004808004810002933335545675644240123070376455344a6605c2a1879b289b167a918a6254ac19b82788c300201f00201a42000241000240400240800189999ab2aa222439300918229a455829a4b482b10be44d50b4abc10cbb515c15cc0b53bc604444ad6d2ac8a82f084ee8e06240a62f0ec1453764920d0cb66358986b2e30a76d51237388f55343ab23db21999b224491112abaa81081a0d1429481d821aca5bb564c3b2d4c0dc0b4bde536245d38e500a41000640803489999ad2aa22232cc93c4a0cb82809182354b43829a5992a02dc8b514394558be338de4351640d3de50066670b2ea8ca8d2f6688a0246084388d10461926e174f42ad370d2a82f44f2b64c2ed51952428080028100011844001444003442003441003824001414003412003411003814001424003422003421003520000508000504000f266670e94f2b7284a6aaa3289028ccc2c02461016ac8ce7546c128431538f714f29658396ae50d2f56b185958284000282000280800281000214a11000511000d10800d10400e09000505000d04800d04400e05000509000d08800d08400f0a88400188200d88102032b100057040056810006808037008057004056300056410006408036208056204056c9999ab2aa222439300918229a4d0a81a4c05abd0b644949342bdd30c4d953dc38d314e46182002b40800340401b80402b80202b20800320401b10402b10202b24cccd11115554048c1510d45c0d60192de6b218aae185ca649c69ae065a2ca9da001111675474365430b93508880921ab571988021786b0cac6b2543367a94b22459637a34c628498110400e09000505000d04800d04400e05000509000d08800d08400e4e0100ae0080ae1000a482000c81006e0100a60080a610009c42000c41006e01009e00809c22000a22001a21001f921400121200d41201541101514400114200d4220144210140c40010c200d422013421013c10015a04001a0200df20260a48164a350e12c902ec654af0d28a46c625092e6b032ce48d0220801c0c00040a00040880040900040a000a12001a11001a10801c99010009020008c001590400190200d882015881015c4002288400188200d881000c01022844001444003841000f229000028800028200028400028800228401a18402a18202a18800218401a182000882045280001210001208001e404d94900d8409640deea4561cca45e11896189c52a55d0a618d1a04c08002c0401a452844001444003442003441003824001414003412003411003814001424003422003421003c29442000c41006914a4100064080348a48cccd6aad1552189e18d1900408c501521f064d6a4ea069a9524b1cb2601ed809f2e1a6ad59cae68444735363857562901240316480a8043932ab699a7815622b15769319a782b5b7485880ccce11e59690a1d54554048c144295a64ece1c829ca1a926e1c6589512de86099a5e932e403333444a765ba293915150123051461b70438c290429678ba58c761ab2a785629bba4976c9204446de990ea10dd4321e02540b1e4e244085a180506958ca51eed1e18d4952dce09a950ea4833335565945a454414476750123041804776303b89a5628b19a728146a9ba9657b28b9a762c96111119730ccd5e08881c6dc20640490ed971e68210c90208f05d9626eac56699e0aadda4e0566da70520800320401a44cccdd159951952a5cee0601c048c1452a25ca0c330eec2951d86a485d15a4a1ad509ea5ae326600000654443274370b75198015a269b312058307814786294baa4596382b2a75396c748a211000511000d10800d10400e09000505000d04800d04400e05000509000d08800d08400f0d5ae24a449b511b1b34abbbda8888809026305338aa3059a3d9ad44de11244d629dc2e3954cbd994451108800288800688400688200704800282800682400682200702800284800684400684200785288400188200d22a30008e81000680803620808e20408f10008f08008e41000640803700808e8b22a999bab339400920289bc05c829d1dc621538b4a8b4aba14540b4923939c53342028800228401a88404624800224401a84404740800340401b10404710204784004720800320401b804047c4cccc048d14400c55cd21818aa1eda5121da4969d1a054a655a1ca9b0881023c40023c20023904001c0402352b488666ecab44c300248062ef300c08727716842f0b2c4b6c2e92d2b054a6c551508620011e10011c82000c81006e01011a95436111425543099909c01697219702618b03563b4a57235a274688425b3a687c1486211000511000e10400110400e06000205000204400204800205000509000d08800d08400f0a88100012a2100044aaaa521115239c23038bb844240009a960b5bc503a942831420ce5b9d331d20ce5e3ca599c5b4e4cf04454682229766ca10b60eb312c4206e950e08430516368ad28e615274eca734ca0d72b4f9241112d1888bada1b045a01ba1c4b1084bad418290c1240dab1dbca50234ab9854dd3621bb664a09242000a41006914a08002a0401a45412000a0a001a09001a08801c0a000a12001a11001a10801a90010b02000b01006a82010e15088003084014452510800310401a452520800320401a452940021920021a04001a0200d904021901021628892ea6666caeeec402480ae2d7074087126f4170542aed242eb2d50d314256a873704a9924490010d02000d01006c82010c80810a933354557546222012304036795832a2b70541a7b6981695ab849b8a1746816732b548828100068080364100864040850999d32b2c32a30300a0113dcc19d01c384232350cac152b90a5c90acc323e0d5a9abe45120204224889d111191955e49de40c4804d2541ac0a2b1d4612e590d46a8ed85e15aa26f20df0994924833375a64448656720b95a01204516b893c034870343c921a5687215697a887a512b96a92c4b9628a126196d48da64e6cd091105c05419cc5212947268f019cae613288dec16ca1a4e8159e2ca14a70444599933385a8620a7a60975601243513a89b004384c8279715c962b861572bc2ca7686b1a73b45a01d15d968cce561e90a6c6ecd11500480da2ae106e40f03248e855daaca1c99652b31d6049a71ed1916883953887a976b6686b464414055515012402384b5c50576a96608713a8c2923ab197c1ac39b42978c3a4a618400128100058080118100114800124100054080114100122100052080112100112020130a21ac429a9bb3b809201358bc492a03a533835318dcc148a9b4152539dc9dd0ce29c440c08002c0401aa0804265412000a0a001a09001a08801c0a000a12001a11001a10801c1508800308401a452510800310401a45199aaa2ca2b241111110c33b8b818811933ae09e55c8ac23db48503cb5a5454a28435e4549b2294e0c8c515573002222864e06a2e414a32e8d6c0d486550f2a7512a84e4e716a9316c6a92251c088e49ccc12a81111021b822b39dd2943880d2b084a3549bc59a5c6353b995cac30a2d4d14902e29951572d10044440a8606cea994c47020364e210b7358d088b826f2c6f528ad7642b257283c9bb1b54534122a22200888809202b19208d04d5ca8341bae314bdd1ac61349db92c543c9da4c1408002a0801ca0401d208002a04008a08009108002904008908008901009455199895151804dc0d8aa04261e6ad01852a095ccde4852156c4d25ca99614adf882400141400341200341100381400142400342200342100382b10008a21000620803700808b00408b00208a1100061080360d38aaab220219482194013641cdacc08062a3b21559b0b9c3d14d8930bcc51da8bb250ac71408002a0801ca0401d208002a04008a0800910800290400890800890100945515150049ccc18a825a1d8214520e55c8d46891a26a050de468911edc04c0800225412000a0a001a09001a08801c0a000a12001a11001a10801c14a1100044a49442000897675ab8889cba692422225535504302116723508b7846244983051ba969ba736018b59aca9bc70157a225ea5ed22cae950084cc1058054e0a69cd9ac2a151688305249cda85ed8e16c91da11c6564da58533566c4465827bb19743353012046182b039c34a076a361a57b2989b8517a2a9b77c85246439814820008933356664575767234544a601230918b4764a306c370862a58149b1285a7b979528a1b4295b940ccd155555899cd598048c1045019d60c19c9a9966116ca9ec62a48a29d265ce2cd2183aa3687775559854541440661601240233849660a7ba75508213ac98b1b698c427b562997813a49c2108029208015220015210015202015499aa22222b33c8b0aa0091828950b8459c4992c823caa53411db8d3352bdc64314bdb246110800290400890800890100884cd5d511515e5a46259158048c085f269a94c20a1c1945d926ea211d49a6f12cad204e8e5e4882400141400341200341100381400142400342200342100382a2224e56a91018552e18508c4ccc880481d5ce82cd8a0d2032586e6b1146696ddb1725ac926a099d168888400148200448400448080442a8a90f2a8222cccc0264062e402d2cc0e7750e5506a934b2f084717888534b6a990820c001a0a001a09001a08801a14001a12001a11001a10801c15084042252dd4629a65ccb223a09b31893aa8a80901c3b5232e105482cdce38d25ac1c623d14db6140cdd3ae1c5109040189100189080189010188551251d6115dde56004c80d84adf0e181e49c291606d8d9690e04a56ad2606d691a104880044820044840044808044288f10a668d4686eee20240aec2566f06136126cb0a4902d532a94c4f9162c925548f10250400112a09000505000d04800d04400e05000509000d08800d08400d480091810005410092ca508800225251080022524a4100044a5280049240049408003208049204049202048c51115a18cce15a588049014584dc1410e0d2a5dae6a1d8962dc6496aa19ec8b24ded22a30920024a0400190402490202490102452888a6aaea6c44024806204cf2a85570e0a712356ec2d0b6f27346c5102ce848a704601003e01003502000c820124810124808123133375555465401206213540990387a835147a25862691847aa8764261b39478a8024080924040908999acc22322bcb9ba80918290db88311c549d064c3aa0c93232bc1244b2d523c35e3245120204824d8d5155151daa9e210048c09842262dcc254dca965ed07098c5149a2722ae85925d916300004357544571a902222869c826352184104794080767451a39ab3659717513ba60abb3290116a160cccd5d9dc58451511004824962c4106cc0ddd225d171a89a96064aca99ee68e6e18d9260333bccc97a97b2602155031440568419a75a4503ab30c23c12b956a469748168b2178723699419a1290400112746eaac888a6d2cd0a2228e02408a46c20e3068c19386b70eb93444f47791352cf70d04928b2c4810120933354444565748345012306721b7100398a3b984825a146756972a685a92978bc45860ccd16599151da0e114048c15085a0664c1ecdc325e11658aa8950619dea09a26f1d6208a389979736668b5464244055255021401238455b0a7ca966091c89ab7323bc85417ca31b97863a4a021080292020148aaa4c39b9a2241b19a088b009283114988c3a8242a054b3a1cc511d30be543cb5adcd13da1ca09010082520d659cd4d62d9d1dd444624c049015ca9c464e02db1422e191ea48e6d4da90a5ab31a0a6acd66860400150402422a09000505000d04800d04400e05000509000d08800d08400e0a50880022652eb0dc6a9dc04888810d6010e6821894f258a2282e9dc4311686e4d8c52e15a54dd8525f1916c86804808051264aeb0d0e022246e4c17228b35482cec40ea04a514d67282eb0c67708ed30865506b1024040209852a2366b9011132732604917280a4167656050923784ab952ba893c74b169354a88158c209000505000d04800d04400e05000509000d08800d08400e0a224c53b810b4010b3810cc8001b5a98c63ac3c821ba19354dac08dcc512e3655895aa3105024c0920c001a0a001a09001a08801a14001a12001a11001a10801c133b4559545a8aa77717766566821bb88801230297a786b830a4b806521456c9b16492c3ba4c2c9153a937aa106000d05000d04800d04400d0a000d09000d08800d08400e0ccc9e5e2a210aa5100a31099991100bc33ad04531949801cb8b65d43aadbb4621e5d35c2c92495ce0830006828006824006822006850006848006844006842007069d6e20eea665d9991555548444c88804901a1cf19449c260982a6b1a2deeb10d6468d2d225f08d16804a08002a0401a45412000a0a001a09001a08801c0a000a12001a11001a10801a90010b02000b01006a82010e1508800308401a45288400188200d229290400190200d2291652f28ccd515596e221a04c0480c92601e32a4dc2955acad245b1d85d096251f06ad8869a1cee70c00807c00806a04001a0200d9040219010216266694aca8ca8c0246050e72216070eb1362c952a4eaf1248d448e34d0a99626cd0448081089333747755463276079401205481596730357809a27cb8a12462146b8a99a4628618935b8e0ccdd6251119d565d985580481098dd82e00d32ea50ea605a949e8562e5c8a605e96e4633248a45a853333657771763445440120926897041b303724818a657bcbc4526a96a58192ba39b86c9812904001126668ae8a88accece742220c02460484a2c11269486d408f52b0c5712b56f856e315370eb2d92c48081209333544448457a7345012305421c7100396936b2486549a279652a879a8566871b9a860ccd162611951e1cdd14048c158865c428ee6ce83259d1460aa09529e592259ed920b228520800320401a45554d0d1211ce6e6194c4441804940d0a86184151d16e40ef19e4a29da4ee28a1ee698b1eb1b260333476656a495893645012304621c9a0b369738056814a75625214a8b778425ab798a8a166269151dddd51ccd00445a20058c8dca4c42e0232e1dc31922ad649724a91adaa44d693255b26860400160200d50402132a09000505000d04800d04400e05000509000d08800d08400e0a84400184200d229327579502eee0244440a8720a8700ae4c738c5130136ee214b675883082b1786c6b634d0958c28f7442a9521a24c00889939930340b950520b3b2a0282a1c154be595d341cb9dca8c41aa54cc6104800282800682400682200702800284800684400684200705422000c2100691c40015a04001a0200dc02015c01015c4002390400190200dc02023c01023c4002288400188200dc02022c01022f2a90a86a86025004ec7136410ed8e82f56a726a33484ca8c326e4d582a94ec502000e0200ae0080ac82000e02011e00811c42000e02011600811495454540187332602461070a98312985467593148271a6535a2974a6c1302000895048002828006824006822007028002848006844006842007052844001129288400112922232cdc1a9b9493b8b9d0643009202e0cbc65825123290589b43e5d35298c941cab46563b49acd06668c88b0c8534e8ece0240ac6264e1007093156e835364ad14ac832e4b0d4522f6b914199a3222a42328aaa9d2580938118ce2c01a9ae402548c5b3913b20c54b4c3955bb549bc712f52f6916574a804266082c02a705734e6cc150a8b44182924e6d42f6c70b648ed08e32b324599a2b42a2a4dc9c888bbbbb00918150aa0bbc1835c6064d1a2c5b1132a64d5b513b44a1d64a0aab86f2887364ec170ce150c024a8702297540a8cad6407138764ecc4334f906f30492f1532822b333253ba2b088ac29bd009811b1120dab834843cbb42bd1a4954d89add42a1d44e5a6480a8eeeeb5148a80222eccc6700264c6e25218c7120ea148e85596b12b0552997346d96904b728412000a0a001a09001a08801c0a000a12001a11001a10801c178c7595b386244432666311111222041a0928604612c0b71b8bca9378593b578aca9563b354c2759e106000d05000d04800d04400d0a000d09000d08800d08400e0a8420211294ad2da5e5d455010a3818ab00aa00c3b6149d3b484a51c51060ad64391ade32422d93b4591aa5cd0cd3474f4f77260428062a4308a8d3950ec0c526584b621350a8eae30c094e610770d3142a4ba44122bd3aaa98880983193095d2883c84c455aa0bd1b49a3921429ccc152364308aae8af128b10ecccc222026406c244b0c2c0e79408b536f8847306a97536c8f30b5714003 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := []) dictProof t5 s5 (by decide +kernel) (knownNil 7 0)
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 7 0))
  clear h5
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 7 0))
  clear h4
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := []) dictProof t2 s2 (by decide +kernel) (knownNil 7 0)
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s3]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h3 (knownNil 7 0)))
  clear h2 h3
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 7 0))
  clear h1
  exact h0
end SupportCertW13_H222d1c

open SupportCertW13_H222d1c in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222d1c : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222d1c.solveLeaf _ initialCheck_H222d1c SupportCertW13_H222d1c.v0 L hsize hlin hL3 hhas
