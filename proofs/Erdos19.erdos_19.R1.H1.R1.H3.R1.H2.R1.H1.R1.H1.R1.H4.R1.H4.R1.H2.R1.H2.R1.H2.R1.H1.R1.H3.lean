import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3` (`n = 13`, 1x5+1x4+3hit4+uniq+{0,10,11}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222a3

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

end E19MaskW13_H222a3

namespace SupportCertW13_H222a3
open E19MaskW13_H222a3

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
  let o := m &&& 7168
  let outU := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 3073 then 38 else if m == 800 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 3073 || decide (rank a < rank 3073)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 3073) :
    rank a < rank 3073 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 3073 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 3073) (hne : a ≠ 800) :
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
def startOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [800, 3073, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 800) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 3073 || a == 800 ||
        (a &&& 31) == 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 3073 a) || !(compatible 800 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 3073 p) || !(compatible 800 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ s ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ s.card = 3 ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧ ((b₁ ∩ b₂) ∩ s).Nonempty ∧ Disjoint s t ∧ (∀ q ∈ L, q.card = 3 → q ≠ t → (q ∩ b₁).Nonempty) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, s₀, hsL, hb₁5, hb₂4, ht3, hs3, hb12, hdt1, ht2, hs12, hdst, honly1, hother3⟩ := hhas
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
  obtain ⟨v, hv⟩ := ht2
  have hvt : v ∈ t := (mem_inter.mp hv).1; have hv2 : v ∈ b₂ := (mem_inter.mp hv).2
  have htb2_eq : t ∩ b₂ = {v} := inter_eq_singleton hv (lin t htL b₂ hb₂L (fun h => by rw [h] at ht3; omega))
  have huv : u ≠ v := fun h => disjoint_left.mp hdt1 (h ▸ hvt) hu1
  let partOf : Fin 13 → Fin 6 := fun x =>
    if x = u then 0 else if x ∈ b₁ then 1 else if x = v then 2 else if x ∈ b₂ then 3 else if x ∈ t then 4 else 5
  let S : Fin 6 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 6 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => univ.filter (fun j : Fin 13 => 1 ≤ j.val ∧ j.val < 5)
    | 2 => {⟨5, by decide⟩}
    | 3 => univ.filter (fun j : Fin 13 => 6 ≤ j.val ∧ j.val < 8)
    | 4 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 10)
    | _ => univ.filter (fun j : Fin 13 => 10 ≤ j.val)
  have hS_pw : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint S := fun i _ j _ hne =>
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint T := by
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
  have hS2 : S 2 = {v} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huv]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 (hx ▸ hvt) h1
      · rw [if_neg h1]; by_cases h2 : x = v; · simp [h2]
        · rw [if_neg h2]; simp only [h2, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = (b₂.erase u).erase v := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁
      · simp only [if_pos h1, Fin.reduceEq, false_iff]; rintro ⟨_, hxu, hx2⟩; exact hxu (mem_singleton.mp (hb12_eq ▸ mem_inter.mpr ⟨h1, hx2⟩))
      · rw [if_neg h1]; by_cases h2 : x = v; · simp [h2]
        · rw [if_neg h2]; by_cases h3 : x ∈ b₂; · simp [h0, h2, h3]
          · rw [if_neg h3]; simp only [h3, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS4 : S 4 = t.erase v := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt1 hx h1
      · rw [if_neg h1]; by_cases h2 : x = v; · simp [h2]
        · rw [if_neg h2]; by_cases h3 : x ∈ b₂
          · simp only [if_pos h3, Fin.reduceEq, false_iff]; rintro ⟨hxv, hxt⟩; exact hxv (mem_singleton.mp (htb2_eq ▸ mem_inter.mpr ⟨hxt, h3⟩))
          · rw [if_neg h3]; by_cases h4 : x ∈ t <;> simp [h2, h4]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 4 := by rw [hS1, card_erase_of_mem hu1, hb₁5]
  have hc2 : (S 2).card = 1 := by rw [hS2, card_singleton]
  have hc3 : (S 3).card = 2 := by rw [hS3, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv2⟩), card_erase_of_mem hu2, hb₂4]
  have hc4 : (S 4).card = 2 := by rw [hS4, card_erase_of_mem hvt, ht3]
  have hc5 : (S 5).card = 3 := by
    have hsum : ∑ i : Fin 6, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_six] at hsum; omega
  have hcard : ∀ i : Fin 6, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
    · exact hc5.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hb1_S : b₁ = S 0 ∪ S 1 := by
    rw [hS0, hS1]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hu1; exact h⟩
  have hb2_S : b₂ = S 0 ∪ S 2 ∪ S 3 := by
    rw [hS0, hS2, hS3]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h0 : x = u; exact Or.inl (Or.inl h0); by_cases h2 : x = v; exact Or.inl (Or.inr h2); exact Or.inr ⟨h2, h0, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hu2; exact hv2; exact h
  have ht_S : t = S 2 ∪ S 4 := by
    rw [hS2, hS4]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = v; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hvt; exact h⟩
  have hf_b₁ : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, hg 0, hg 1]; decide
  have hf_b₂ : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, hg 0, hg 2, hg 3]; decide
  have hf_t : label g t = 800 := by change encode (t.map g.toEmbedding) = 800; rw [ht_S, map_union, hg 2, hg 4]; decide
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
  have hq_extra : ((256 * (label g s₀ / 256) + 1) &&& 800) = 0 := by
    rw [← hs_eq256, ← hf_t]
    by_contra hne
    have hne_i := (inter_nonzero_iff _ _).mp hne
    rw [← map_inter] at hne_i
    obtain ⟨x, hx⟩ := hne_i
    obtain ⟨y, hy, _⟩ := mem_map.mp hx
    exact disjoint_left.mp hdst (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have hq_chk : ∀ q < 32, count (256 * q + 1) = 3 → ((256 * q + 1) &&& 800) = 0 →
      q = 12 ∨ q = 20 ∨ q = 24 := by decide

  have hq_cases : (label g s₀ / 256) = 12 ∨ (label g s₀ / 256) = 20 ∨ (label g s₀ / 256) = 24 := by
    exact hq_chk (label g s₀ / 256) hq_lt hs_cnt hq_extra
  have hg'_ex : ∃ g' : Equiv.Perm (Fin 13), label g' b₁ = 31 ∧ label g' b₂ = 225 ∧ label g' s₀ = 3073 ∧ label g' t = 800 := by
    rcases hq_cases with hq | hq | hq
    · have hsm : label g s₀ = 3073 := by rw [hs_eq256, hq]
      refine ⟨g.trans (id13), ?_⟩
      exact ⟨label_comp_eq g (id13) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (id13) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (id13) s₀ 3073 3073 hsm (by decide) (by decide), label_comp_eq g (id13) t 800 800 hf_t (by decide) (by decide)⟩
    · have hsm : label g s₀ = 5121 := by rw [hs_eq256, hq]
      refine ⟨g.trans (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩), ?_⟩
      exact ⟨label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) s₀ 5121 3073 hsm (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) t 800 800 hf_t (by decide) (by decide)⟩
    · have hsm : label g s₀ = 6145 := by rw [hs_eq256, hq]
      refine ⟨g.trans (swap13 ⟨10, by decide⟩ ⟨12, by decide⟩), ?_⟩
      exact ⟨label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨12, by decide⟩) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨12, by decide⟩) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨12, by decide⟩) s₀ 6145 3073 hsm (by decide) (by decide), label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨12, by decide⟩) t 800 800 hf_t (by decide) (by decide)⟩
  obtain ⟨g', hf0, hf1, hf2, hf3⟩ := hg'_ex
  have h0_in : rank 31 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 3073 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨3073, mem_image.mpr ⟨s₀, mem_filter.mpr ⟨hsL, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 800 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t, mem_filter.mpr ⟨htL, by omega⟩, hf3⟩, rfl⟩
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
  have hm2 : 3073 ∈ big := by
    have hr : rank 3073 ∈ big.image rank := by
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
        by_cases h2 : a = 3073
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
          by_cases h2 : a = 3073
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
        by_cases h2 : a = 3073
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 800
          · exact h3 ▸ ha
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 h3; omega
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

  obtain ⟨B3, hB3J, hB3_eq⟩ := mem_image.mp hm3
  have hB3_3 : B3.card = 3 := by have hc : count 800 = 3 := (by decide); have := congrArg count hB3_eq; simpa [label, count_encode, hc] using this
  have hB3_is_t : B3 = t := by
    by_contra hne
    have hhit := honly1 B3 (mem_filter.mp hB3J).1 hB3_3 hne
    have hdisj := disjoint_of_and_zero (e := e) (A := B3) (B := b₁) (by rw [hB3_eq, ← hB0_is_b1, hB0_eq]; decide)
    exact (not_disjoint_iff_nonempty_inter.mpr hhit) hdisj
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
        by_cases h2 : a = 3073
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          by_cases h3 : a = 800
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            refine Or.inr ?_
            obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
            have ha3 := hother_3 a ha h0 h1
            obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
            have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
            have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 3073 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 800 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
            have h := hcover (label e A) ha_lt
            simp only [ne_eq, strip_zero] at h
            rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
            · omega
            · exact (h (by omega)).elim
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
            · exact (bit_hit_of_nonempty (hB0_is_b1 ▸ hB0_eq) (by rw [inter_comm]; exact honly1 A (mem_filter.mp hAJ).1 hA3 (fun heq => h3 (heq ▸ hB3_is_t ▸ hB3_eq))) h).elim
            · rw [hc0] at h; exact Bool.noConfusion h
            · rw [hc1] at h; exact Bool.noConfusion h
            · rw [hc2] at h; exact Bool.noConfusion h
            · rw [hc3] at h; exact Bool.noConfusion h
            · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc0 : compatible 31 (label e A) = true := M.bs _ hm0 _ ha
    have hc1 : compatible 225 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 3073 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 3073 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc3
    rw [hij'] at hc0 hc1 hc2 hc3
    rcases hp with (((h | h) | h) | h) | h
    · rw [hc0] at h; exact Bool.noConfusion h
    · rw [hc1] at h; exact Bool.noConfusion h
    · rw [hc2] at h; exact Bool.noConfusion h
    · rw [hc3] at h; exact Bool.noConfusion h
    · change encode _ ∈ s.pairs; rw [hij']; exact h
  have hfixed_in : ∀ a ∈ s.fixed, a ∈ M.big := by
    rw [hfix]; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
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

end SupportCertW13_H222a3

namespace SupportCertW13_H222a3
open SupportCertW13_H222a3.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcab9876542130cab9876541320cab9876532140cab9876514320cab9876514320cab9876532140cba9876543120cba9876543120cba8976542310cba8976542310cba9867542310cba9867542310cba8976534210cba8976534210cba9867534210cba9867534210cba9876542310cba9876542310cab8976543120cab8976543120cab9867534120cab9867534120cba9867543210cba9867543210cba9876534210cba9876534210cab9876534120cab9876534120cab9867543120cab9867543120cba8976543210cba8976543210,0xcab9876521340cab9876512430cab9867531240cab9867514230cab9867532140cab9867514320cab8976523140cab8976513420cab8976532140cab8976514320cab8967524130cab8967531420cab8967542130cab8967541320cab9867524130cab9867531420cab8976524130cab8976531420cab8976542130cab8976541320cab9876524130cab9876531420cab9867531420cab9867524130cab9867541320cab9867542130cab9876541320cab9876542130cab9867541230cab9867541230cab9867542130cab9867541320,0xcba8976543120cba8976543120cab9867542310cab9867542310cab8967543210cab8967543210cba8967543120cba8967543120cba9867543120cba9867543120cab8976541230cab8976541230cab9867521430cab9867521430cab9876521430cab9876521430cab8967521340cab8967512430cab9867521340cab9867512430cab8967531240cab8967514230cab8967523140cab8967513420cab8967532140cab8967514320]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s10 : State := ⟨[1058,800,3073,225,31],(readVec13 [0x8144091420a085022809220908482240912088844222090a084842221090608284121840c106042881420a0849024412108a0448,0x141094049024412106403101840c105402901440a148424112049014806221108882440a20309084442121050508244112085030,0xa40510284]),(selectMasks 0x37effd83fffdfe6f0980 initialPairs)⟩
private def t10 := readTree 550 0x244003224004222004224003222007528a20000a10000a08000a1000ca0801d4a414003412007229222001a12002211002210802212001a11003b14922000121000120800120400121000d20801d8a814003812007229422001c12002411002410802412001c11003b149444000442000441000440800440400442001c41003b95587ab6744442222035088914ca36c02540c4b22b371a9b8669738a1c5139786ab675194219422040022020008c19b92112121aab30090189a348d32b01a044929252de3c1ccbd5c1265c2cbb40bcd33d5c81101000266e90ccc8959111ddc0500c659c55e80df22e80d12d58670a2ab0ae55a20a6ad9715908a0e48159a7677333344a52622025061432346707cb398074a1ca8196b579a625185b19a8c4bca84589820840104a844003126a6690c444486e2236c7100260aa9434503611264412e4ecb192e94ec906b5322f8c938d49796b383333acaa992225408b00a01192bc188bc04b2b04a64249b945d0b5d29d594a3de51bc4e3480a11000e10801c8b0d531a98c9a2211bbaab2816028823a42dd42dd1c82a49950b63dc544990bb311dce40b63a5cc4e0b0b2ec6cc84929422a0280464cf4462f012aca1891374d26f1896ae514662d56b032996b20250880070480090420090480068522224bb2e2911999892c3b380903598451ba455ca160259b8c2ce31534d10abc28b53c48adc5264cf0cace44448a88666702e0280b44d88772c640c811246f16f432b97502ea8ca3370f22f14d92441080209646673397725557158883012074260a898363b56708355cab71942134ba6912a8bbc142995c960955518ca1991ddc5d614cc0500d0829ead6c4dc159719d98662892ee48612b0a0e6ae272e70e6048100012941000c4a50280062525088007048009044009042009048006a4cccc8889a5da2111112c68c060197151c4c8828d010ca20aeb21965ddad466b1a6a1ee865ed65b278822004821004226666444e48f00008ccca2042ab3060ced4396642c4646b714f29948a10cf30d494f369169328410802095333747229365506640885710c1272396988b1ba328173a4460bc8a90a5467984c65c0a945b2a9a09555999e51e10511458ccc0540c8a610e5a8f0150118e996c49e2a4531e26c9ee2a706f1b2ae604510c494d666eaaaa2ac2c8886602e104520b86c880b067168a7032596f4c2f358ed735836d4f35314011131a1ab9c48aab32200902099402cc3520491ba9cb55b8c2e4d0a5bb4b3c55ab653d24709422001c12002410802412001a1373322226594349b14c87801c051653ba6822b0360982429718ca5ba697543c4c87781a9645b98208401049291219b222da0b5439809830a904b4c511c512301d95b8a2b4c53a9dca3cc428cbd3d64704cccaa648ace828cf0660260e2a56095116712ca08b4d4e36c5312542e91646f692758f3205cbc63d344aaab32088a199991112bd00a823d4031099864911b62d92a3c55cb3c325cd58aa44dbe4521dd50941000d40801c8a814003812007229422001c12002411002410802412001c11003b13333222276986844444ab1c01208585471c404a323b02823a1697c5bbc78659a76b519ac6ab79639e20840104922233312b5aa8aaa0b9980a01195b2c53c1c82301b4e2a50cd93c094dabc50a9e53cbc54654b10746888ace72ececc6228444026084a16d243048078d8974f38e26b570b4ed739972af50792975382827862665b357915551664443301b03229053a6440683348696172b59ac8192cb7a514a7c79abac8a009998cd1ea5d55455a1910048104c82961d8d0c1a5acd567049e2ae1e46eb0ab10ae295e5248acba887987b6656411143333222295701a04598061133062823986b29bca7458547ca9b67bc54aa7bc432aa10840104a444003129244000242000240800242001a14a05000c4a50480062525088006254088b4acaaa35599999911101304a439959188398a882e52a8a44d33a5c4d33e4d3c5b3655a45a3cf02222889268d70c44440a552e3264600e17025429082f14cb366d56a6f396b094d0aed8732024421b199aaa888aca2200b04911b8c9250a841841ac25c524b390a3b4d32d3cdd3d96362c4a0aa96446668f0d0cd22aa0320ea4e6c62b9700a60c548d35168f8509522cf698c76350934e52824b3bba1ba929ac2b30b00901993a2e5b4c4033833aca98c95245d20c91dc6540a930da5d64a0acc4a88884cd12902aaa66602672e4d514ea16720c900c08364b2f58a3794f383504e2905778f3421112c08b8949998b33322c01b828b901b5b51c0490b2a5c64c3925d55a44ae3ce52ba1e430cdcd0a626720d5111999185adc4c88900502956a5895e4881a501f19904ded6a0f22aca06b0ec70e1ef2ce8033334265447a57599322012055460b5869182a03439a3ab1c76486725981a7b8691278a39012824003129422001895ac732293334446616258201405573b6b926c402c308242ac751938591ab87c64ab9a1876c87980ccd1125558d9c5606004c2490b2a61a10810d415199c70aa6d546ce1e31d86eb21d96e3097b573362b69222111043aba986521014851900239047a8b35639476a856bc224717658c088896044456a5ee1c80126115d8d06c58a4c15084230a9ae60d5c2699e282e1f0e9ad70240b93344566a57115838220120594679186814048360423a67c5b3935a97c8b1ac7b29a57b9012040004abbb568878a7a111135663222244457a01703598014261206b44982b253a679c875ac36ac98349c7a5b3cbaa3331a2d9ee0888844440000cce61e9315965d908c680c688c8428256e30a2d95c5e11a4d6e51e2c0e804a0800625a6a9a161f29c4444d598c88891116a405c98e6006d18491681082ac170da2e5e96e1e70e61ef11d4ecf12a88ca9a87b9c22221111000033359864861754642310032173502a05cab48979bc582895ab37a9bb73a01248800048100022a0480284a49111e215dd658954d44445198c805808caa570460d811c1226dca6dd628de9af12324ae8d69a6d2ea8082100a12888f244470a76a222d0e02e06a6548b8428a0c840d525934e716d02e87316f56d38b0d53202423bb3b2d18b318a21a80a8199140354a492da323e3a18d5acc60b654ac8c3d13ac6515c80d12aa8ee46662226ccccaae802a0e48550374c36a0ce0ca672389719250f52914777125486f330424c393a32ad332b108992a2200a0431bcdb508dc854b20629109c3dcd513c5ca9e22b9561c59cd090200027321adda71c00000cccc88844661e9255a1d19028ce083046882825dad4e16f249ee59456d261ec4a8052eb157390e000006666444222b30c8ec6b08c8058624078256140b949730f374ae512f562eb5362540333c3baaba92188a1a91b11b280a822448dc548b0533c842e399525c31b964ad9c4915e5265cb0911000d10801c8a48800048400048200048400348200752a05000e04801c8a824003822007229422001c21003914444488906a926a6a66622e20280ad9070224c12e484094874b6d30f8cf2a7714e352ad7135796f93c0888a22349a35c111102954b8a4118038658918a430ca9bb455bc532cd9dd329bce2c254c80910f6c86ea4a6a66cc2c02a048556634d300d0e076b8d043348f6f88a47346ed709382a85928321c3dba191142aa8b33009822965a8d34ac033836139524c0a9d9dc3d24e4b8dc1a54da164a04acc8a4888cc9130a2aa66602664e54d18ea16720c900c08e3290574254b2f96a3794f235174f34282400312942200189866244433332255955a1440120962bc5374860a46330424a1b8c97617a9b58c98157a827b6a9981d8e555110cc846955404c098c8185216069591014d632899e6dd2ea185f0a69ce6269e30575a73362a62222111043b259865280147b9500139047b983a639476a85a6421b1c7658c08889a8444582e45e080125914cd5285c0a4c1508472c6ea55cda01cea1ae2819da61f216404a080062596919621e2dc4444d598c888911169c0580ea6005c984826a1320ac971da8ee68ed5f261d72cda6f10e52a850240162605e6a2965c888844440000ccd519d0e2d5909840108e8c40a416b2da25e25ef09e285729d66f0e706996a28428175187533344017365622b904ab3c09443a001856279a6a8b751c5b78ca5b9901244000242000242001994a05000c4a5048006252844003128918914d559988cccc60440581226b0dc45242a15c2598a55cacea20491ef25214adeda9d6b258222434344568136c01403752b9ca89a7024024542a6b17398517368a96178ba8516988115e61148c8e0cd8598054090ca50e999e82e02e4b196c5e52a05f0d52e60595c6d68b2308527233545613b617701507342a4b9a7b805306255261b8a794182746a9913c86c98428c11229d55d98c554c510d805808c8a016e52a1ad15319d0dc68a62c5da70c4ded6261ea8b240333486946a76751115222012065739071a13b2839c274aa8546b9c6c48a5b71c25894a5b8921a559dcccc895a88844522e0c068190941c84c662d24cc1c8e1659ead2051b2ab2d6632296712605048006253cd34abc2b4199999111088258c8953b1a1160098283a982c25cbb6232cc5d38e25c55b4c54a0eb0b066c4c228b0802a106864ec3271420c60f0d6a5752e992c8a574f44f3789970819ba932ab58bc34991009231a2a5d448043949ac2d80ba5b44d30d15b9963cb8d1b5440a7322de562800000cccc888445661915866dd900c8f083044dc2817292e61e62e94e256b09e916c4a8079bbbb863333222211100098754150789a5432231a0b05b1a69746838c67a27946c168a9bc0961220001210001204000a20004a10004a080048a00048900048880049200049100049080070a81400212a0840084a8280018240018210018220018240025294408008957a62222c3364444979891101a037bc934125240a3089244a675c83b5cb7a96861c8b58519673b79e2202000499999111232db4aa300952a0dd3083e14b9801a141cc32da53bd4a342dc0bad4b4dbe41c70ead0444492886666223202c0ea48a268e2604a8130476d72f14b8f974d2911974cf432b0d928410800c110009166634245547a8c15552466201402337b5896130a8650548c29c1ab7827a9c4a1249b8b3c7997b9a1284400312ef0e870444a86eab0acc2c0280c640ead4d52796e5216e930637499963308755902ca38b3659303c92a89aa9a220a111031d23bc02a5c1082092d1024b45b9d48b49bd91d0b4c4b45d64c6044c668910cb322a8ee02c06446192f0e2520514e73570348acec922b596a970ad4f0a718282100612a0a0006084006088004c9d1b22aac23a11114c0cab8a80b84a1b24e5a9b1281a04c2958d3e4234654dbd0c3cb0db561e15ce10420030440024509c95d4e0cd1118619d4058208c92624ec482ac8cc152152b19c721a5a9e5606e9e5aad64045556883336224719545720120476380cb359120a53a5827194ab684ca79ba614c9c268b98941182001894905000c4a4911000d09001108801108401109000d4a49080062524a080062528140031292844003824004822004821004824003529dad70455da2aa488888ccc10c071a4a10ec640c80ac6a9d45b11e25322559ee16e8d9d1661ae867036b42222555486a6a101403127ca5730a29550a2b82b963487c4196873a36cb94981746890208801208401089291239c4caa888b1bd980902512e0c4da238148352d61b3a455c9c28e345bb49bd1b5c4b64a1042008254ccdd1c8a4d95419902215c4104a88e5a2e2c6b0c861ce9d182722ac25519ee1719302a516c9e6825556667447841445163330150622804936330954c46ba451b278a91ac79b827b8a9c7bac9ac9818998d11108e15554550dd20c8880482058296e5e616db098115245ce2b2cf1ecaaf29e4c5f2a6f21a884a11000e09001208401209000d09b99911132c21a458a64bc80e028b29db5491021b044921c0bce52dd233ae1c564bbc8d4322dcc10420082494890cd9119505aa5cc04c1854821a2688e80925cd6ec5519e25a94edd1e6e5c6e29ea23826665532456741467833015031520b48a8339065b45a6a17b62989a21748b237c49b8c799012a8b78b6679aa566411143333222250172459086113320c62630aba58ba947c7cb548a189c79cb87543ca610e5da4898ccc62215552adc880642855b02315e814c8a2e8c869ae11e5263251b15ec659d0c92684f2f770704732c2ad02a888440308ce67374014818e44e9724c3386b50e316ca92d837194aa573034a34bbba20a8b29980a41912144bd819da8383d238ad34945b0dc2cb4e18a6529d430940a0018952b46f4cc50ea30cc8888e66644402a0e3814c8866816c52c6b6435730f8b032b78f4b08d315857853443a4323c9349110888002985ca0d2b118c030a91382ba255c9bb41bd24dc345591c064d6470eb0f256486cc828aaad315440240e2c61698af340a958b2cac32e77051565898768275304e7130394a44b3319b8c198a223ad92900c0292b561b25821931306190cd5aba42b8c4d5e6558cd43cd64e0940a0018979278a59c583333322221111000046a09b54731261032402c418169875abc5c6ba9879768a5acb3bc7a41e65d2d99a2205945d5110ccc05cd488a6a001130e58c1ae1856de68b0c52d6987215deae56b2607ac79398b58c222333311100046a1205a4728361034202134368b7a95c5c6b8a97165b8cba9079a332f1d556a2a0888494651110cccd5d9ea407009d82091a514f08c8152cd46de9a61c626e9a2af246e61da8eec04941000c4a5028006259998e111d5e044455d1a120c888805c14e42c709a081949a52a93290de56d0ea6f21e55eaf0eaf16ca90856985aca1900000332221114714385a46032320c61124c085b78ca9679563b79ab3587969b298119dd155708dc848a0614e5b1805c0d9102ca261681c9ac9655c692f0e46519cf20ae2a6ae28d66893a87b978a0000333222211116985472364654013280a513250a16ca4b987987ba08a739b7bc6bc1a015e16a9a5a4444a1491110ccce15c054c85daa45010f028e0292c22e9589e54a2e5f19eca9b22ca6e804220044210042292494aaaddc3c53d08889ab3191112222d380d81cc840a1309302a22d95929d63cb4563c1a3c561b4bc55e1b65519312ef76b844442222000066730f486cb0d6a84234025467405412caf050e92a6e92d62d2e9196a1402aca3454db1199888b922212c13280c039b8849e0a2302d4525d19533c1ce31465cabe45ad14b3dad010cf2f19936444422220000666d30a8ea4d08a8463404a26620540d956912f36cf4712f742f72d741401ab44b44d9911110b322222aad998880983d3c0490a32502929521958b9cb0b5ce445b3e4d4c659be2d20c888aaaf2e222248a466668cc8b0d20280f450f2347660a9210a786964cf152ad195712f785565258d485cc22c1bcb8888932b1222199c2d2c380a014350389b30a0619e24dcc2bd962cdd13d12cdb4dc3ad15653084200825222001894921000c4a4a0800625281400312941200189495555110d9cdaa4cccc585488064090900de06082966d52b0e6f18e1e9eac5b226b2da1af1e54ae7087487b9643aa11112222054c3b1a671a9203201062a8245a89b363b87564954576849937900ccc95599ddd05d144c0541890a411a6a01cdacd5e1d470aea244ae252b19e14ed2728e30333355458687616a13222014067a4086ba322603535b53b917a468129c7a98b41748a9c2992095559891951051161cccc0540c5c98122dccc255a9a6ca45e94a3224851eeaa6191eeb0ea4844666ccceab684aa2ae2c88860240f0e500a93868146a6ad2b3430e57836e93174d2336514d9530088882a42391111acbb1bd102240b11a2b0150a4b0dd2d81cbc01ac593ce2cbdadc4c409412001894aaaae926d0684c6662232440300cec80a63634592b1410a4d34e69711794ce9396e937456532c21bb3321c12aaabbb80b0489b1452893d043b03b5a091d424dde2491d442bdaa1e4c30ac44b2890cc3282aa660240868c55090eae6124806ca334a4f166356cf74e335177931413332a922bbc8a3431980a8249a903a39b51c032b2b94a54095e6590c24d638d5cd59c50f10f4d4ad16acc622264444888af402a0727300c22840914985164b74ed930f786ad5969394eb66854427485499988811123642355536b3601402723891b415b0a90a98753a67bc546734a2cbac89bc67265a011951a0a2aa46685110ccd554065e9b089e00d0cc2f214229059d2e4b26c5b09e169a5eead65057cc5768a86111127523333444a685801a02429091b37340ca4c93b3ac6582b9687ba58a67578b9624ca61282001894cf96d354f92000006662222444ec8ae2716ca8084624168426140f16cb592d58b6f313865152f70540245dcc63cbd000019988891132d1488253b031989958120b0adc53a4e22e45cd3ae4651cbc4a117735152e22226660000444b12c90c6a68ac824602c64580340b949712f12f56338e4f52b6e13024f2caab55130222248e648a68c69106c0340ece412316e2b134c0b10a92476f8d589367758468d96458b4c4bda562dc8000021a111088c3cc3193242e3b2840a10588b1050451ca2b9d5c14ba09d64abdad4d091576ccaa222265464aa4884cc8024f69270f02120a156956aca5868d2f54e539171872ce66b9342488800625242001894941000c4a5028006271671958e10e04cccc5998888911007016a824c919c983112d8a8c5628de6ee4562b1d46e5e1e26e1d690256973627789414466633355013054220a48b6534857503969a1782cbb6c1a4176ba889ac7ab982a0ed601e49684444cccc000891a9161e91c588c0050c88c04da325e96d71a2a6dcb1662db25ee688669a8bc9b22221111000033369854953787542013015323210a06cab489798ba6284a9c174acbc6a0133d34c3dc4911108888000199bb22c81b3c2a108a009519821493dab44e53565abcc5658c2e5d9d4f1718f4914f26666444400022cb602a934ec684c046c220466b51692f88b95316ef10b59239242a55967877b1111258233334445676017026590914b838457403ab35286bac96a7b287b829aa9462c3a222d66e2a44444ccc00008896251af09a15d9068c3049080c6416b1ae25e26de8ecd45d6a680a58568976778411112366234435538856801bb592a071c4614c075a908934658bc292347ca362b7b8a92a5a61242001894a0800625281400312941200189222348464755455511198370140a369a251712c02409a5b38c63ba793784a6bc6824798b96c961c99c2ae5844448880116d1cce29506a48004ac80588e55daae18214c5ee6a165a4de20272844956a551578183330140937a20a59b82362903c437b18649a6127ab4cc51a5896b8e21ae0ea44a404444ccc00895eb21d0e994480e0114484d451f226ada49d1822981e58a52e4075765b498a23414321736632013026425a948a75607808ba631564bc88b159a73c919bcb2c94216722f26ccccc444400088962592589629d90c0480d5c868e8572ad225e32e54e45c1d2b2c826076659589a111123723453463484013024825901cb75a68675a863bc46729489cbabac7a3b928c9a104803d0a00110880110840108a003c89003c88803dca412016129249a59e22151612a4511105998cccc88805409ec250ad8cf018898e26867292dd5c67169472ae6e961f20eea0258563647458144416637301503222804976a30a544c6ba1b8259a7b1387951a8797c969b394199a51e10d0c95855546a8888cd80501e661c148ea0ad58cc2d0946dea461d529329e2ec6721a72e784ab38cecc8c492a28882cee6664402a1074a14964f86e0b0478ca32f0957902ed7255312396556753c31332aaa12a58a20b31980a821bc95d21c35184b2b02b8c95a3c540d59493c50cc53e4c6130b75552f10eccc8222866664444ae03250a8f00d82664d004c6116a9752d4f792af6299338af6886d482494108138968234457956675771114a333201a052219679133406707836c284b5ac95c8ab9bca48ca92b4c89a210409e0840108c4d339911254888a9b3a980b02c1a1548db8863c9283e21bd425b4b2652c33c5d4a1a95c70f06d0f44d2444222000a8ea18634ca48200b2644206e77528ed08d134f0d64970335714653e44dcb8c519991108880022d041b152a1892098258393082e311bdd2cc435bb5ad3ccde4a092490eaaac6c335828886c644e02e10586b618a906144a4b7063528f196c336f57343738f0d530184012a0900b11366655549524212221574448b3a39901407386c02bc74026a396589b137ca1a7b92a18c7b8a95b46aca408a00048900048880049200049100049080058a490800625250400312a05000c4a4a11000e09001208801208401209000d4a2222444458657c33333116012079574391130a3242084cab8a75c9696b5a87c8a7651869ac6b98088890cccd51999614404c1464ad95ae82249dc80d8e45eacd22129e56f131a29c6126630822004821004224a44866d28d08c2caaa60240c28520d12a660e53787556348d0f2c6b74f0f6af4309394f2041080209763344476b3925555311a22018074260c5921c245387045b9ba1378673b896caca86ab924ba961d99909161660555451c90804810dcc25662ac8c1956925862eb1d8d284a2de62eb070a5cda5045110e8cc554eaaab2b02c8e8660300e92414b66c68b314780cb156324ec3896d2f96585227775938111321a2d5438aab319809828b21042c4b11a0154da3bdd0cac60b1dcacbc53b1ddd245110f56ed54d0aacc8222866664444ae02a10e9300c42665314407936af94d692e98b0d439738f68a86548281400312888af331355422246c846aaa6d1003006e4c123482b409316934e6e5178acd36704f956d978e458b4049643e481c319999110888002a02c21253298908db900295323e5d4c349bdc0c655b9b4cb3ca060801a60800c4563e322cc4cde1111128baa221999a80a03c5b4811dba11e49834152b8a5c53450bacb4d38ab55e5d1d10a4aac66672ce82891106cc44e02604936a129910c80b45166b759226ce24e82f1543792f9452c18400098200091502800424d9995550c9888488b06511170ecc050260dc1caea532da8e415a32066cde86b1ca62eb1ed5229a168024276696b935133316555444014098b22a035a650329482651978ab3c314c87796a87ab9b79412090058949211005894850008848008844008842008852491001690801690201665409005894941100589899a268ba93633332222111104791b054a30271324b01824926c7a98b58ac63076bc58587a06bc59e20840104d2bc19112aa88a33c21980a820b10509419c5a9384aacb63d4a45b8e4a425b1cb1d3da65c804cca8eaaccb10888666024062e40d1290696cae06ced234ae5703451374b728563357471c014d946631d319991108880022d0bc2d231b9009d8200e21c10b2c3c34bd1ba954b2dd34c4e3cc0f4c670866cf2aab5030444c8802854a2f781300501468a46e7430e96d32d8b5649362f72d079734242005a40805916b987342434444768555522263330160791a90428503922ca5b341b67897b4a98a1b87668a1c3bc5a0120402c4d32cb2d64c0000222199991112cc3d8b98d2a30b8421809612598492e43dd4b5c6045b4d234abdc561520ed4b11134444248ee8a6a8c6c906b203004a661252ea5750d611518838b6f2d4832566e8d94378f78d4821200221100221080219445a97b65986821112333346754515a40133287209811a38a407c055cb6c79a49b28667acb9ab54692bca810840104a4915bc6164c5c888880001999a222c4ce3532212b3938d00980ad2501d1ade4b143c2de10cda03464bad9bd4126d51395000008882222666d30ec4e234c88a4e16820a64724126d90f734b70c10b56b2cf715873841dcdc3ce000019988889112c4d32431d2baa30118b118100e50ad625c4bc4a3d04e293dcc5b8cd0aa728ed770c842224666ea92ad48e026112f0415182a76b0e137376a6d48b28d84c34e8d4f845753c2a32b54d3c4c390889199a2232c2b5480b81299405488a1825a4e1d9b642d15bab3cc5bd3db4e4156510910802c4ade44ab463333322221111199bac55d3280c818bb8832219021c1d49593d58e2c4ac34dd465baa4e5d513d508876ed2ac4c2c46264aa48851156c0240753060ed876b092806b0852350f8d42d8f72b6e2f957093c212002211002210802211005912007111007314921002d20402c8ad42ddbcc3cd3332088a199991112b80b922e40434899e103131d85d4abda2d4a433a0d64cabe4521dd2090201626992ae2d1a4c4cdddd5554888911805018de682cc9d4f2489c2d52069ad260ec619f2aae05259627041200e132d94d686926266cccaaaa4444880280cf0f01464cb4184478ea9632914e3673432d70728f70b534114000912000911000924000922000921000b149254f70f6d10d94acc8222866664444ae02c48b3010c226724104a7016af78d492f5698d4f93396eb4873485c539d49a5999800011110888cc3290a4482a318310e038e03154d1a43c3ad21bd5cad45cbda64d12f152750ea666000044442222b28ce876a0c8c602502142414b4b956d30f34e7710eb8f973625341e545ccba3800019991110888cc532c8a429aa301193098081b154d25c3c3d4a03da52dd3c4dbe4e0a6996e1d9e4d110460d5548888d940641cc611c10856d248832eacdad5e129b0e6729a8e2da61d670989876a5564114333322225701538914b780613cb02236b09564987ab7a46b857a64542c901561199dea05c49a099110cccd950058c86616ac4010c15cdd5af1ae130aa5462ca9ef2662b0a9270 []
private def s9 : State := ⟨[1092,1058,800,3073,225,31],(readVec13 [0x8444212105050824410a0610288122841410a0450124412109044812241110884441214109084241820a10486103041440a10490,0x2901440a1050425012409083201880c206082a01480a148424112049014806221108882440a203090]),(selectMasks 0x37efed83fffdba6f0980 initialPairs)⟩
private def t9 := readTree 692 0x244003128a20000a10000a1000cca48280062524240031292444003129248800048400048200048100048400352940a001894a09000c4a4a11000c4a222245433337598887361110140565b8a112c08923204a4361a975cb9c76b45aa9b47ccb79683c89e044449510d961ea624c26008f1526986c09c58416af1cd721098a6a1cd9292ca159ce551e402223445475a7755511620140863ab58a193b028024c457c93568a126ab7879b436317a99b294191d91c4455608884cccc098105624a94ca8c2442cd5c526d9e2b29e11b26f2d0d95e6a062e50496777437525358566160170432a05b268a0867b67575321c948a41b923a8c4815231b99ac9414e0ed24888e00009dddd11840c5594641f1c112c4c8ae212a094e71982ade4ea562ef129a49b2684222581171293331666645803705172036b6838092145ab1c98724baab4895c795ab743c461959a1335ac4ab999a121bbbaa8a9111809843234be12c59023183ca11d60cbc58ad145c25d648dab4d526500666684ca88f4aeb1064402410a8c14ad70325006873577438ec92ec4b3032f74ca24f3072025048006255921e5ccccd96c444e11108880489a15a44311c42dd0e8dc123295a52de2d96a706eb316a62ecf27822227611118658a572003973406413a0924b036212c8556c794ab85ba7094c89a8756b109011510a4ccc990598621d40481964e818de2e5c210de19056caa72086a516de31da6b092d640482000481000229249330ed08752a2222acccc44446660364e9014260c258d2664c12d74af2990f96b490b58f693174ab8f483331b922ccc4088ab954411b00903aa2058c4d343834b6241c9b8ad9d164abdd1a1129e5d4adcc0a0ccd09191e9ddd94c614888c04c15ad329e720882cd021248c66196ac4a96568721a85e6d6f26092246656a8955167330120543420a578793802a5686147925ba1cb78a167913b4ba4881221cc52d111a88894a23334b80c81a429c0be20b60210131a4adc53e13952dc89e5d5cbc295b4c08888cc50ca2aa28660246a6ec410b20946ae8d4c08312ea57542531635707134f790c3d5c42433b220a2aaa9111199b4b80b0248cc021a9106299a45d930d23c4d33e2bde4518bdb4d514d0090200025282001894a05000c4a555236664798b414446155a333220160972b04cb5330857246973a7136bc819a7c48bca96812bca98aa4095559891a910511614ccc04811c49c12a14cc2558da696e05e8b2626851ec9a62ecdea6f248a3c8a597b871911113330002246a0532a461743c012342051356ba798c8026bc8c577b6a899b59a1282400312aaaa6668d0ed942c8e3324440260f047189252a414a60a7954c36e9302930cf579362d508af730111153088dc2b8ac30024a818bd9920cdb5023108210ab4d59bc4064ba9c4d3c2b541c504cccaa48aef228d0c6602a1086a40e8e6d6700d4cae529502579964309358e34b35731428bcbab44e59999888880001113c4d2002b3a2a1d098559311c550be45a2cb43e4a9ce0934bc65db15109282001899576b5ba8b7811113566322224445a901703a9081c4612407b46b2b258c97a36a3b58c97958c347a6c324aa14554bc3b4e111108888000199b4a2b80c5b2a118900ca1980a523565ac4bcae3d13cab59c3e35e54f04ae4f332cc2c82e8666aaa02c68650530d216614b2b40ca28e55718e38974350d4f1296b202502800626a3124e62de84444cccc000088994028509d854c80d184b0da056e29e5311726a2de96d26de2df27097927a65863164174333550160742529083ab302955b233178b6ac4817c4978b66ac84c99020e10d1d95e85d9c5108895540541d8c8c21e508ac2317121058e9e6f2470edaa151aea6b26504924400024100024080019492494b3cddc33c08999999111108824052ab39e095e08118158c8aa34c5d3c4d23b53a4b424c2bb5ad4e10f2ad0b3464444222208c030748a4362e40f804d5166af4912ce8ad72d48b27186f27718222432aabb2b9a888a3180b8119104a8d8cc3022a5641b0e1c3d243cb5c394d1dcd3b215c806ad4d088aaee2ecc2644402a106e814e96d44412850aad36350788d96502b37426cf52659242423bb3b2d18b318a21a80b829910435d249282323e3b1d092cc58a6531c8c3d11cc5d2dc80d70aa8ee46662226ccccaae802a0e48514392d42a0ce0ca762957319052f52769917305486f130252aae86888b0ccd0c22246f602a124ca94d4226f60a8129566572b0f46516f193478f0c473652c5430b14383911088801ab24264c1a9398cd00d1109883ada315b0354ac3a2b3cd38644050e86688cc22a6ea6c02406aa850032ce34d30816cf36e9054a278f478572cf74b531028857aa322364111935456622016035470b12c51860822ba98ac943b758736c936acc754989b7981ddea199910c58c54c0488d5509e1ad160025d98100c6ea4b145a28dce6e9172271e1848200048100023990b6eb38e00000666644422330f492cb0f0a81467441822641412eb6c70d6924e92ac2d6930f62540240800096c65874a9333441476173592223655013046780a4927b906a2483b23a1594b865bca95c271b758c8a2a4129768ab9c87000003333222111698547536845402c31203c13b0a06ca4b9879ba672897ab176a9b12a0199e1dd55d490c450d48d88d940481d1246ea4c5a019c321720f2ea51a1cae54ee248b2e92b2589b8ac9a8511113333222000589648637745641230260a0231a15ca4b98789a5b29c107b59b72981248800048400048100048400342940a001894a09000c4a508800626cd0889561d2c4e160599980481cdd2a2998e4831414b258652dda0de04d26aee491452e271ea60383775544266461333012065425069a367b859074b88b9317a2381a65c287a1429b7598c20dcdd109555998c4cc0480d14901a68d9da1241d72a8714ada62e4c5e8aca1e06add263044766998c8122216463301405755702a962a364906b8618b5c2a731b7c2a8344178a9935902105d2189d888884444014f2e02695880c5241d68b15c52ae4e1d8de91ae261b10c4b26824044522276655836561112353401503727a861b1940a4690254389a7c6b319b8abc354b7a9828c981282400312a5a9da95551205910cccc8805418914210b0e5c80d64d51f2285a5edead86326eac689e2a2e504378543666719555013274532b89a051a6b009860a817942b42b173a96c45b36c88415dd665099a118454cc05014d9c8258484e0c1d1e9a20a95e52d44ee1b292e4aa2ad6208aa648746722211100534510198562c310205a491a24ab93867368479cbbc37b27098812040004cdb4634e42800001999911088ac4d23c1512b230099a105e09a0482e3d5cc342e549dbd0bcb2c5d28d10941000c4a502800626a31e2ea5e400000cccc888445924a8851d8184c094d842d60d7212e9e517226e9ea61671ced466883c8bb97900000333221154a18214a650243620571570047c89ba68192368ab77c639688e263122de9e40000ccc888445968a48129d818cc490584ec056e29e5311722ea5d7230ea5e2489a8a978733332222111000589468c21cb564302a13200243915acb6987867b93b6507a85a71961248800048400048200048400342940a001894a09000c4a50880062669e716d6dc60ccccc8888819405119ce2cab040ac0b0e4d45a5e2912629945e31a5d6962ec526022344463985595411701306753b2578125026064ac869a148371b695284ab939b82ac78c1520e550889cddd9858050214cb01ed99ea6a2c24a8a6860d53145ce52ad86cd305a0b230448775576a351534143601604322085ab492604547c753b12698a3768b99187a21ca5a9b90098a92192255554445cccc06421948295c448cc0a8f1519932a26de2c9259ea6a11ee6dcf2485683775932221112666457b901305443081ab61c7083b6722c89375a4b14965a59b2c9ca8428981282400312aaa6648c8ecb42e923104402e090678af2d04640a8166ab439730ec2930cf56d9736552c99283bbc43332218b18a980911aaa13c3022c004bb342518dd4962a0ae449cdd0e53cdbc31154c90e8ce44422200a68a20530ac5862040b492350957270ce6d08f3962f6d78e1310241000096553738b9922212571743456653aa01302874092bc7640526239b95c1a86b73b79a8a193b618a484ca21282001894a05000c4aa85782a979c1111133332220064a05304761b93221360165825c84ba7945c89ba7a57b92cbbc89a0da5591165dddd84c8a006018d49029d099c8251f25666f060d684d5b2a2e2f1228eae28477933b2567666511a38220120845347b6ba190672203863ac9b457851c9682a59c4758a9015a54ccea5210850c85cc989804829d196a5231ec226980e0e2c565e8885592f1ef05f2ee96509a859b8ba3333111122200058964962785764301c23a00213a15cab498785bc939c1074a5b2798124924880004820004810003292491b334922222d4c2aa8c08991100e049bb22a389315032062e2d45ce1b3c50ca9bcd5e459953c1dbcf0ea702d06b24444222208764ed48a40c24036b01150e748ead72f49926d1286aa32734f182aacba43933323088a99980902c213830989d9832a3e44b0c559d3dcc14d93d2244b155d2c908cca8666ac3514e88844403008ea60d4648544e0c7392c3528f0cb83712eb303562f6b7932427276384444c211145655333013a7562cb10c510058747394815b9a8a27b9a296c89a826b4b8960888a04446a5d61c800e5ef151184d4049800d0860cae5a9429a61d5e925a26962f122046b4a6e91336ccc28ee2e444a0341684612d90ea44c0b2b2c952276990d70f03476a26f59085930111138888c2c52b90024be4181b0a54811b022908a12b4bc1dd5b544d43b2adcbd9844092519a3b3bab42a8ab48991100b8529a5e2c11921049b83dabc8a3451c35cd60e558a342cd4e4b04444a2222a9148e4007286d4eac2756e4d206a42304b016e89734d00d91350e8b78110111138888bc9dc1900248259c328a5b092d02290d6155b4c1ba9bacb5385c1c03be34409040009020004556562929dc4444d958c888911e940540ece600509848196d18ac9eace1aa5d3215a72926e9e30f22804810001292adc3653cc488889a331911122a480a01d1ac00b9309032d2e14924bb41de5625bc3cdb5d44a39d650048884b10f54ee6c822caa6860280cec6410f022ab8091394a82652d795925677464af30d57285a3bc455d2b3188899111223ad00a01c9acc030891035c213593d59ab2e53ca56244dbd2c1c4cc0941ccd5c3b5088889111000019b4c2a1a93b22a0bb10012c8994d0364a5c53cc1bd5c56359bde45865014910ce8cccc62226444488aaa0244f46af00c232578a0818a170c7352956f0f3708751367352c2d43cca4c0889b331911122a3c00a8351ba480930903c4ab159255bc2e1bc52a4c5e2d61c9dd4c09241000240800115569999862323331111724455826014078370931b153405959489b2a6c4264abc627cababc86278ba012040004d52caa43d08889b2b19112252b80b81c31cc0095b093542495a52c3d92e3a4c3a5b4dad3e1b5cc10ec6caf022224ccc4666aa888a02d504e4920372c26816a80816e7153570b2514b2f6ed525873024910000902000454d43babb4322aa98888991124a400a8191a3b2908ce105a83d5e25d4c1e345d23cd35bcd43659e14f13692d0690c4444222200066af5900854ca4a6204036662a28f73158d0cf5930ef7528d21724240800096679998a1111356234524245a016035837981ba610b6879aa2425c3854c9a7b249254c7638b9612a5220dc0000091104448ca2515a152a5e9940ed04426cc4240ad9261ce098e9ec985f0a29f260492200012080008a4a1de422ce5c8888844444000cd5a561211948d870005e8c49c11f2da26a692f0e2e8e7281eef12688884359568617741443350130627228079b4ca3485546517c3a961529a14a769938aa2b8e124d0960d644455999888cc04ad619d024619a84aa40c1cea5d172e0f0a1d690e60a695f240572684c88b28ccc6266448024e8c6ab12c0a7405168058cf382ad142f3750264f512f7511c13410b4891d8aaa381938ba2b4d0182a9e3d4054443990a32e409348e5ca55ca40090400025125a16284444d918c88955e9005009cde6004a9848d2158ad5e2eb0ea5d6e1296e5a6290f1e5858766487c1111925552332426830140359a60713a5130cba6cb52cb57489624a878794429b9b39a12444003129244000242000241000242001a14a05000c4a8240031292844003126ccc4aa444882aeee266660320b5058e906ed408c4188c62ce6b251382b0f7483731973591573022a3b999aa8ab18a3200b82b11481c5a5104a1d3ada0b415d6498ce2338ac59353c464c606891476f16444422220a806534ac4c2258108e148f48f52a70c70eb6d92392917592ed181ab4d9cb439111088882180a952b13c0d5882900bc4a33cc1d29e25cc353c2631e24d2c608886e44454f1103288aa60320e6ac410d698aa0c845168270f536c39470b362cf593674af24433350419dc8111108888001a3821c2d2311c8b280a3198912dbd4c6340e3903e5d4ac3dd4ae4c0a09000c4a50e2443bb55911108888001ac0203d3391a8c9815e39b10adb2544ba2e55cc325e0c4ab4ba4b086748accd0d4ce264402a50468b00c127485366ce0ce3490b264e3792f7316a2f319102410000965886979471111356632222445a76019035a808142612c084492b25ba673c8a7b53673ab9497cb3caa215a515a1ee244444d958c88891295d580640e9d02063184a826d0a6caadd60f2572da9ce1ef1a6b10dca985088acd2d5644444222306aa6868ca6802c12f0f34436284a08c0d6c4778b512e872b95787350f4770f94c2223b544c88889923992b12122b80a01d29b4c0c4b8b025034dd1633ad9c212dc3adbcd1449d64d0922000121000121000cca502800625412001894512ef508a48aaaa22222660d20486f60a362d863294f30a90c556b3294c51964774d4f8f872829ab3a1228a2189980902b9b154a4d1ab01c8345e340a93ca0bc125d4c5d13e3c5c208914aaec62aa62886c02c04864500b6e950d68b8ce86e34531626d390336730f5459104db484234011110888801ab81c321d329438ac80aa189123dcc56309db9046503d5b4a6470936f2906f04444222200066cb4120834ec4c624a056662c6b91528f68b73158f970b4f319242b44b5ba0888993319221512ac80e05ba9c3c0d230a04585a2a131cd2c3d1349e5e4c493d1bacc082401e2520900809492491000090400090200065249249cddd4e1155508a59050d8c4c80540d92dd0a8de026dd681494986532e1a4ea1f06e6886a31a632e7866743c847a26222211110540386a562b119b0264013a837548c9b98277a5c394895769a390310d6e624d29c8888444419014ce99caa04ac086006ea0de712d695925e15b052258de5d64049277745733656551112013054437b5a119a08270573c9b68c42a62985a863ba91b684c2902e1969508a99911115454ccc04e4a5c8290b1600e5ec900ec54d31a46ae322c5da9f146a19f25846624555526698591444333013387426a9ab4b03096580601c2487ba17c88219ab715a29bc796109991549559a16605110ccc055cde4a9a2e90c0c259601804ad25eb1c560ae706a0872eacf258495c9a1d91128c89c5115954ccc0481d58aad30d624e40901209c6cd6a69c62c6e5b2205aae729e68226234544878555182330140625460758913a3a024b3991a65731b9a76cb891487ab728c088881844462962958800e5ae9211c4e9e49000d4848e26c1d955da92e6a19d41262c723049626561d1d11998d050d454888c0700cad9e12994a4982501318c6962e5e461ce8ef2855eb2e8ae7056625744426684419533016053372b04ab57a30964496892517ab1cb8218ac17928a3c8c149995109119a124554cc05014e1c9824e96a0c2592dda24945eaec51ca486606ceab2e30482000481000228aaad6d4d452666e710305244a88b402806ece0c6510a460b494c78b429132364f9432d6838f71375948240800094934232ad1cb9cd899998b2b111122200d94b3c48183b2162b0212dd0d449dbe58c4d63da2a8d63c465510b0ab2f246688cc82950acee4402408792618876aee80a65528c34570d2e30b658d16394d3972c2490ccd1dd955ae16295c44c88805a6d6892e5408409e8d40df1e451a28d922f246eb19260eea5022226a11187741846005970603ab3521b9630652115204c9789a78463848a73ba8b8619989551491851059ccc05425d0d4a2d28e68e41941604a2d1e685f2a628618adf2e18626655425461441673301504773520b4a37a39065b58128b479a91862a98179a8cb86232692e29a70cccc4444000088a25d69da1095d0c44005c8c8c32a26d18dae96266d85612a6ed9270491aaadb3544ac088892a333a3ba99c80a82139050e3b0bb02c9d33dcc35d1a125cc1641a5e5645c951d1099dde11114cad4556a29088cc04c29645ac14ae9c825ccdd31f058922e186d69326a4e1b25a5062665542788174966330190734552804386b3056a658ca21947b7a912b1ac7c8ab3862d26e2a12a4888844440000cce6196005d2f1909870048d8c04aa569d096ade2626950dd662dce6848c9ab462961111333300002226975a73845674123c037c12130a6cb5a4985986ba9b218b94b089c1208001204000a20098a100990a8120261294cc91d2224ab8888c1919993b200e0133acd0a39b081ca205aadc14e3159e5439655c35abc5435ce08892caaaecae6a2228c602d046e4530a02374c08a9401492f07387170e5347572ec859182c2864c4ab911108888021859333d2a10b8a500acc214359a849c63d5bd49c29b05cd3460891209a1dcce5dcd444558e9005021654a25c686d9811c1f0eca129b2ca290ef24e98ae566a50911757aa952221110430072689854243128061a1a465790a3a87957c353b6276b821220001204000a20044a100450b332c554da199a2220888b9ac1111b00994bd14d20e08302351301b1e42a3cdadbce45cc2c3d2de3de52090400090200051004a50804a490022824020c540901289a5587c3433414344422225111636023058658942127b1b0530caab769a83a74c97ab69c69817b598a012433449999da0889aaaa911300d1414ba448862b092bb002d55a44b3243d58be5bdd2649dcca04444e222310b4ea40092f90b466c834c05260a84297350ecaad306e16d1674f6210824848006252444003129244000242000240800242001a1502800625282400312928440031288889150cccdd66221cd844405015a56e2844b02248c8129186a5d72e71dad16b2d1eade5a0f22682222757333345468810170564254893ba089233074761ba859ca61b74599c17ba196848c11269e4ccd55a154c5d100541ca0aad5850a2c10c0e9661e485af24de919adf3065aa0f264043877843722255856616014035720c5b665a60c74372938b194acba1983c4aba9815672c901221ed90dd494d4cd98580540d0892cea5a281a1c0ed722c8651e9e4548e9270545ae28b2406775833334944934111522201306546804ac12a2097372bbab78c6955218a9c96879345a5b796091995095559962610510ccc04cd1c89ae2e91c0c25960181e4560aac68925ef246a072ea9f25844eef0aa4928e6ccc2caa2a666803014484f2c68b560cae880a75230e5962d91571536256d13739381111350888b05c8bc10024b201a9ad208391c822908e5dcd2b9b445d033b4c3b9d4642c60902000253442d5addbc388889ab3191112222b80d8449cc00a13090245a3595ab9d6344bae51b53a64d2b9e1cd520a0500244c5b2d5131b8889aaaaa22211100e01cb4bd00928a02c515a45b5e49c3b29e54593cc55b39ca4b110e4e6a712228ed28444aa02b6c6e2c74032c453900a050e356928ad574a908f35687918250400312a05000c4a5048006252199a3344d44a8aaa98b191100b05ba14d2b91a1281e01b2c38ca435d0e2c4dd3b4dd253e5e3cc0e6caab30b2e2222648804f690634ca24094826016af070492f4c54d31698f4ad8730d141224332aba0aaa8b41b980a04c191482b9c5185a2ab5d0c3924d5d0e4b3dcb3a543e59c604aaacc48ca88288b0f066602a0904656c8f512720ac0d794370a4f234588f36f235712752012cab33523c4220a2b3199ab80b8212915021c359832a3a342d89654b8d3cd9c48b8dc54d1ca1155390f934444422220000666b28d002e76ac846240329860294b596d12f2d4f650cb6f8b16e734244000240800144009942009a15558884894663442411117362352350160472a8941c15a605c0986a37264bac537bc9b93823a97b7b2a41220001210000a20004a100050cbcc3d5b52b1b2aaa0888a1999113400b02614482890e49acd1051d353c2da64253b65cbdc25e3ca1952091000090200050801a51001a48801a488002c524923688b244445a76757111132201503623cb74118220a8409a49acb538689675aac9b59267c3ab9822151cd96484d8dd11005c0d914ae0e89206420c12714b05ee9aa6d9ca6d85c96272a20454773335515631464017032562093b842a9043a75b1862ba9c7158b26a7819c48c988143e43339d5911108888022c203b1d2a109881020c5043cadb10b52cbc44a99bb5ce4d6460ccca866c88822a02708ea4654c1222e014c6b2e2568f330f4b7145306d564af821b9a3332ba92a9a22088810821c2b042b4a4d0d81b40b9d5a143cd3964de55b90ad4dc471110464aaad2c2cee2888666a02410f48500eb48f66090aa70c293742d34f6d653224d575872823777843598766616441422250180a3523976ac4b206475546a19873cb19ca8b9c1358b9b2a9415999d10d186129548805c2d289cec124d46482991ee8e0597246a2660dd49e1aca1048800048400028400228800224400224800262a0500084a82400212a1040084a844002126672b8c888d0444442222e0280d50f4642e24a1646929769374d0b8cb37158ead2f126af1528222bb999aa8b298da200b8492b1481dc21305a1c3ab8c514b5e18ce23353c62d3d6444044487088ec8aec222402804a70758e302a60e48159736c90af4af46d731172d344d7102b312a22130c8a32aa99980d833921040d1a9c9c832643e412b3d4a8dbd1d48c5bd12464706aaa6c912e842228cccc444a026170946122e4cb44c0b2ac552e6997169430ef795126e91728249249249249249249614c99a6926d110521c618888c058160ec11ee3081d50d19689a84a6f1d46a1e5ce5aac60ef2a70a8055526646245144498593330150c732b04389730956c6a681abc47824b878291ab71a529a7b940a155991914511065cccc0540e0882d0e5e8e41511ad9c61c96a6d46a1e6ade589ae1e30e4077a8396b29161111333000224500785a4612c380137427419523cb08a96b37652ab5b8a969b79821998c8d0de6d551684608899004c2a14c2545c489418da8edab06251ed0ab1eeb251225f162da683b99366854944414616222555015072330942a6a2c0955867671c3b89a89b7ac47c61384abac29a1d2b32f26dc888844440000cce61d971922951880481884cc702825ee28a26dd05ea550d6ea25ecd2809c6a69c8a82222111100003336984794a565472313024153102906c8b79a5bac1867bc35768b9a80a0125af2122e5c4444cccc0000889a269489195d1c68c4284e08e0281b21652de1a5d0e708565af1ec1a8888a9c479466444555522223336a90162481780435a25b033250b061a94cb7a9c6759b17a31b967b8a012614d55145800002220888999cc3e4328894ba93059a09d301a53504e23c5c4e5923c2d11abce45db9d214cf4c9102226ac64444888f2a028072f2a1024c560e8876564f758ad34cb90ad1675432e7352c3c4cbddb5351110928c9999a222b3e2b00d812bc04161c9a0492159d9a8d3b5cc352c64bd620bb52c526540ac914d737222224f046666888eb552802c04b4a1232706e116916766f7152a4cb8c4f1448d92cf585894c2222aacd3c11111088a1ab49b51ad349980d83d343c150898124c829515e1ba318c3dcab3e5c364dd4262d50924945b3d523ca2aa20a330b111199abc00b824c2c8211b516419852d32e0ba55cbcb140de398c35ce5e151156f712f14cac62226444888f4a02e06ca7210c428408c84f970f50a6d4324b753893914ea785303cbd5d132c328aa20a1999113438090233a404a9a498491621dd30dbd42cc549be5a8bdb2c565cd0aaeed4c704d0822284664aa4ce02408d31215182a60acb4f6e659147692c39529655978f086f302be2c34431110928c999a2233adc80e0151b38415a498612145d9b0ad4c3d64a8be4a0acd5b51a4e0d93028eaf6aaa6a86c2224448eece0620d509212b64c21244a96f4986cf51742d3196470f4b97593c322b3d154091110b3199a222aab200a8449c38391db184da152ac8dd34943d3e340a53dce2ddc24e0aecaf3191422224eea48886672d4af17402c8e53210314e28618698147378b14c4d8e56b66d0a4d572567542bbab5c5a2088891aa91a21c41d351c3d80a8154b038d228a03c44e25a1bdab614d61932b145ce4dd394e55092678a5a545711113aa83222244965c9c4601503698071cba12b08542cb29c6b346a57385394c786a79b342aa1124d69eed999884448ccd1e116a1d004c0a24966987050c12015ada16f29d0f296e9ca5e26f289d68046a65482111126666333449596590130b87728a1bc6109a543c94c58a425a6b98b73a7c598229b9c12116a6b08888844614d4d18d864c0541e11d82485849411d16d92ace720e9e1a5f24eaee9662da7049248cccaaf175422226ca864444c8cf4972e02c06f3810344a24a0d12b564d188e772f14b47792892f790785542d52333bd5888892291999a2a3b2a009813b14050bc49b053c31dd24dad1643de4b64aae25c494e4f10e90ca536244442cc666688aaac80260d094e14592c6a1188a6a4338d456f0ed2e29375375974b3842494b54608888a122292b34c91cb501d842ba38509b22a820b3dc8d994529dc3145363b949de42cd00d4acaf37310f04222466688acecaf2030058a481302826615087574b94ce572d368f6c756b38e5894042aa634b591111088b9a21a9cb21b480d8239c38410c8aa0292e5591e52344acdd3b51cdc5345bd250092b5ad3656399999a333111122a2bca24ac00b8548d8c1a131901ae0415924d8bc532d33e4be5ad44bc2565d60888acf2d44444422306aa6868ca74602c10eb713443228a0840d8c4796b4f12952f671394f8d50f740258866998111124662333454575b0180237740a13961308996a8642b587ca5cba297abcb45c2739a155d99c444495490d90d0de8054209260c2470d581661a9d92e29c8de8ae6e5aa92dcae238492495559e9a6a320444499948cccd1121e6ee8051289c8246cd84df141140eea1f26e1a6eb1e3292571a0a4a2eb07264998b84333331175555a624416014067a2989315150c4303954a876b467c2b8ba62892ba87ac9e105008c4a4140241292a52c33e43c99899b0ab111222380a859943041e3b51021a135bc8abdd5cc50bde4aa8d4c65124d08884ef17532222a6ca6c68c02c18a4ea410366e3209750f274d1849587538ec71456b891c4c56199bc2088baaaab231114200a14b53adc988033141902ce5e244d4639a0e5561dba3b64a082804825516632a69d9dc9cc8c4451115409418c5cd821ee8c416d071558a6b2ea1a65228a8e25ec525041402241401e22ed0ecab73622224ccc4888666b0c02a74504612368c299406819756f2b0b8d34f12e8f3164a58938209010a0901020900e9950ccaab5532222248b0486a86c602a084f65342930216d4c0b2e870d8e757304b076f36e7455930419abba329323308b911a180a4d45baac83010993981d3e54c25aa40cb60dd34614bd446082803e49003c49003a6555e26d0e5148889a21d84444dd1510c0940da9a024906086c166ac54de52b10f1ee70de9ea3195aae8841201c41201b41200e24800e24400e533176f546d6222224444000067308a0072ed08c258420e3686994b1374f2b50c514ca6eeb2d6713424924924b1732e29d21e84444d598c88891116805c0d6582049184a4311320ad4eadda61d68ea26cde55e2e8db290bcc7aa48c922221111000033397657048515462312031b6301ca9ba74284977a9b435ba789b839a13226e909a584444cccc0000889a5d69d214d91c48e01e4c486c29af16926232926c85661aeac32708c79a85a9b2222111100003335846802c7154624130231430a2a5cab68979cb58965737a98b3c9a199a61560ed1d1129a94704cd964c80981c6604212ae86c190dd7254a1e689e9314ca2db0aceac567857a6976b8bc111127523333444a89601b325a540918c7324a0430cbac89b52667988bc757698a246a00cd6599a2a4848894d9111169d4e9404d2a1e4624b001018ca91aed6c6a1e7062c8d96b1dee4d9f278cc5b65374722122616644433377953701c892ab8082406246c03abc791a54c57961693a5a157b8b39a21a1961eb2644444920c914d18d1ed294058209ce4246ea0541b1b1e5d230e9d4aa0aef194c916e8a6e8841201a41201941201841201042ac6b31534822224caa4888666ce03404ceae12296a2819065296d70b44f314d6f8737151784e73412400892400811bb5b98a9c8000003333111154965abc72115a2362707c34103b7530a9425a886496b598449ac68b46a2104805d04805904805504803c92003c91003d8a111334c9b88889923342c39292009029c3a4d0c3b0c0594836592e5ba51ae54a62db53cd19d2cd09249246666ed50b314444442226c8eea8ac8e2802a116f81243836e406aa6c54d48f193690b79312d56c99347095433b5d2225b2baaad450888999a33901203c11c84a89d0a8319da0a15d43e343cad64ba45135cdc64f0ad8f0d529222224f046666888eb0c02e04b52a1228707419687596f9712a4cb6c4f156c8cf165273c2a5987877661711258324635435474018029132ca1b6890ca7b0869543bc746782b65ab354c9a2c49e0c200504b34ac19b20a224c3aaac9119809943a490d5a3802d31902e1c8e5358e45d3c55e34b9bdac80aef76d5551066246824a8c48e490ace60280a6d9212718a6c0f4f5710842af92d48a4337042d379759482556359cd511999888c12b12a12a0a80b063943cd18c0ab05181dd395ca3c632e35ca5aa4a4b443dd00490026490002451d116e962088888445ccccd19507200501e999c24a8c4cc811594ad61aea5245f22272e97226de268024400d24400122911196dea1ec4444d95148889919d59c050164ce2684a1448312028adb2d5e4e1e56a1ead29b0ecf2688308012128aab5531222226ae64444a8ac02a10688ed0024ce40eb49456a79728ced167530d38766f72412200112400111748854996c1111234423555363664a01307a829891bc4150b89057a3a26c784674a2973bcba62295a0124140091292120048949222004894982ae9c23304444cccc88891121db31da56241e942470d0a50c504b28a2d9c05d6da0daa14115eae1ad0aa04810091356d0c5054000088822226670d38eb0e492aa4e0682e6806123430c5360d655093786b2d7156273444355bd388893291999a2253ad380d8134ac040a31c84222c9d9d0bd943952e32e3d124e3591e4d1153572f0e2224cac466688950b7432e02804c6ac0e36d861088a716743658f1258a4f389314eb64d54432b3bcd49111330b199a224ac342c809a32c0a05143119582581cd5ad3c128b563c1de0e54abbce4f15356f128cac4222488866752a2f3003404cb0a0ece26806c656969572ead23450eb93167194e4973c24894e5337664450ed0aaea8c86f626a8602e1074c402570aac093517728659347378f5830cc2e9592b94834453b39199888c2122ac93c1380ca352ba2b01889a1b02865049355994dc3e4ddd43c942dca0af51306c8c42224666aaf48f5202a04c924810c23660acb4766f5048d579090f34b318e46f28258b936b33333111944445622218357701b757a6208311447902a4026593a8b6c95b8ba85697a8b92ca232e96b0cccc8888445119659c1f0116e6501cc88442e104e61a9d60d5a268add86169a926404924a096d4c8d1910515455a6ec8899d9ee404a90de54e11c2ed300c82f1da91e324e2b05a4a0615aa6b228869a8a74711126523333444a5701a062952808136350944683ba91bc87c6b5b7a8c9a2524b921c56544d0c911155d5998444ce96cc08429e192025316581e85a50eca9c8ef22eb065c94e62a1a68779aa56888231113462452474c5018063452909811b607a57a674c78b3ac39b6252345b83b99620e2d6da595884449110cce94e2c05810a9ca82184510254d51eea609b261f15ceda1ef24a8e5824801124801022ee72724ce88882230aaaa4467064e03810c65480e822ab60e85967530cd391316559726ed50b53412400792200791c5b88569333311110000556498b2700564a1427361b03126512a67849397a84a97588ba9b4c9612424009129222004898a95574b867723111356624425a14c6015073262087119630944758b5ac7b9abc8939a5c2846ba3baa21dea9a25d584a0c48d1491891ada405c20d148c2a2cf141e2629dd29af25a6d472e884e716d2a60727aa2556664111435522238180120c83974076518508b29a583bca64b1794aa3929b734c69409100349100048de5c2554e199980000888aa34b46394badb525139885881dd281d341249ca2844ab23164c5a8cc0488004490004469dd95669444d998d08891d165c0500e04a9428619c981d5daad0720e54e6ae252ce2d24f0a50 []
private def s8 : State := ⟨[1092,1058,800,3073,225,31],(readVec13 [0x842420a0a104882140c20510245082821408a024882421208902448222110888242821210848304142090c206082881420920488,0x5202881420a084a024812106403101840c105402901429084822409202900c4422111048814406121088]),(selectMasks 0x37efed83fffdba6f0980 initialPairs)⟩
private def t8 := readTree 251 0x20068a200004a41200a1292485001484801484201465248200a1292200012100012080012040010a81200a12943bc54b1139a0888a52ac29999100b8532058d928e1cb912d3b1564c32da3c31e4ca65d4432a5ca1cd10908eececb262cc62886a02a1264410d56854b28c8f8ec7024b7582792c9230f44eb19537205dc8bc184adc19999111088023023d2d231e11388d59810d9c48296433d48bab044add34c4ae4c0999a5110cc995ddd5266508cc06029d6299ece46c1d8cc130c5720aa6eca9a310aa4b062d571e60774586664431631530122735427860b58009766c4a3b1592a8138a7659ba14c89a7861210001208001204000ca81200a12d12f888a4aaaa2ace2e444666803810cf012a46f4473873968b62d4f2c945174312862c8b75167384933d4050c80001998891122d63dc352300a190b90101a142cdb9bad0b4c2b9adc534cdc4809020002524921e65aa55588cccc445c954920804811d9028d704d4e2a2e56609e132cd932e29d872ae9ca59eae78299266773881154354865350150473227b1a89a6097096868b926a4517bcab4353c1ba43c921110cce1e269dd5844589491404c21d88e25c6850310d00e90a56e29b2962e4b2d589e6da5650b94a47bb83333111122200087965a64785746301223b00213a1854a93795a4298105b987ab2998231d1e252e4cccc8888444001a629445099951cc08c40a80eae89af25611e5c4e2d0161e6dad826858c5b6a9ac11112655244433367a9a80130276708194514b3934bcb56cb5a72872a894a68b2396c8274a610900290840288a49210001208001204000ca4676eaf1298444442222c88866a0280d4b21243827684706e4b5714ed94d2970f6cb930f734ad153839d0331cbd911108888001a29e3c0cd2310d8820621183942bb59b2c13d4a9b2c34d5cc54810e46488aeacccc2224668803810d52b00c9627260e894ece4b5172a770443974e4b365312024100024080011885ab74a811113656322244a7501503763908124612b84462b8ab97c47a525acb3697ba5837c9812040004a569895a423133361664445522201207a378093c46b4b2758323a1b95816a4b976c5b19a8287c9824ddda2ac88884444000cde615015a6e1d194a04c1448d8289ea518e68822cc525e2aeea6404908cceea22224c8c4aa687493402e0b445210346c2ac8eecb7159712687370f2907646f564b530552abcb0891ba29b292132280a843998a5d0dc10454cab63b243e4a13e452d5914a59b5c7084201425249244000241000240800194cd75086f2a6aa8a4444c222686e0480cf0d34a2450220d810b6a6eb52970f343178748876f38cf73c246708b24ecc24442666a802a134d0c1054e696b8652ac4364952f0f6a8f396830f574d1183baaa11308b29a9809039b2213c09a28c85b94d428d2434939b45c9cab545343f0b632a4d24442220873842e1308a4602f6116894276d50b2ed06ace54a2d2ec0fc241000240800116ab83476111143353285252760150479ba9a172318064039b32b83497528629ba558b67a4c89612040004cb2d2cc54000001999888912cc3a38954932a381a1e08321084dae43dcd35c38c5d1b4ac5e5634d0d5532f0e2222472a46a8686ca860320ec4acf4297221951136d4718aed456e90a4792891645953431d1b539111092220a38c0999c1cc84e2dac3283124a483dd4011948d3db565bdd46308b9c262b9cf09699a60cc4444c955149090a652e404815da0da06e5471d6c18e689ed272a289cee19131e2a4f2a7056578a111123552343438850130569279671a85106b97a8b342568b7b476a3424b2829c8e1249244000242000241000194a921deddd649998c4444c954908054120cc1d8705295a9d1da1ca1a56f0ec966b2690b2ea324ee270965908b5802222111100034703b526a4627419a016431225b798ac63b607a8b398c759ac9025ae4208e188888444400cd1e1645569189f04280508c1096de62b19e6ada0e25a2dce4f240484000482000230eb1356e22226c8c6444aaf4802e06c89210258c24cb4b6570f4986d472f8496f06b35966cb2c241000097589479b8222221116444a533390140a763a8921b13403b06232ac5987b654c7b659a87c586ac9a212d6666e8888884460d54d0d195c05021d98e68b044942e426988eb1522dd21d72ee925cf2a19e70734a9a675666211112443359ac78501a028592076c113448a347b65c96b79ba824a579b383bc2bc9e13434ad2922a92a33335908999b4a8210ac39884abdb5859d0861e24532cb942495d3d4d943e561ce07536f5200000488822465126ad2a6e9058ac0e296300683204d06f729174f6c62e4d3591202484801484201445248400048200048100048200a42a0480284a4888f10aeeb2c4aa6a22228cc6402c0a64734a38350c08e0913652eb14f8c76905375877452c97938410805096aa632225911147674330170645420919271b3ba287a5a8659b38c76c587985b9434c38c0d99dd115896220444c8805008e652f20845e021901e696ad8e1a9094dd66af0695e70e304d86510a8874ce26ea244a68802614a56d16f484f012c881194247122b3566596f22ad6f973283c31922ab32ad089900a8139cb23828a0c4c83ad5b146251c2154b9c15dcbb5d1c1090200025252759c8a87b111136563444222501443a679081a061432026c7ba958b3589c4a76c8958a7b3b29a131153ac4c33209a289ba99100a839a1a344a5c3d0394905328b4648cbe5ae598add2549470acca668ee8286cc60300684c2a4f484ed614d206f22a5150835370eb30974af82dbc3a34130a220aaa911199b380b052cc9d04212e161a1a4d58db3ac35923dd448bb45d64ca0a72acd0d4842444e2ee888666ab06038150eca0c4e8f6952472c8b22b516371259426d73178f7473c2108050944458ab5a8777721111233366456ab520143296830871c1973740604a9b5ac249cb526b8cbca5982b6a410480384c33d1c26332aaa908889199a23b9b5200cca41158328e0b99ad82033cbd5c65c1d4e56324dc3e5122d10924924910000908000902000652492886947444582a5555111112203a0869bc45211372084014a9b63a579c6738b27c9a3962b78b6980e89111219461544dcc0501cd609a96e4cac0d01d150558a1e6ac6298b29d8da6a5f22048497575661535143463016093222085ab48a69454c677169c3139b54987a3172b8a2c8c08a99251a6d55544460ccc05821d6482946c4c8dc914ed1f11a62ad270da2ae49da9231e38484a96765531663144350150932220867b49a5b464c57317a298b189b63987a358ca2c8c14e1a5c890ccc44695555a488064191e10c04b146180c8964dc5a9622d1ab1ee6a6a12dee9e504d2e464888aac2aeb0544667002c10e54978b085266168084b1922ed56e796d23142ecb3357281b1c4a2ab143a8899300a031b9525e2890c4849a863152c25bc9c92ba5365bc4d1c2090800090200046ae292722e400000cccc88844661969921c5518084c880c44d02a6e91ce256f09ed256dea26f1e6848100012c6974946a58aaa2a9232e446668cc02614d16f00a4f3641346b78c832c4f1995255906328b6f70d3c3332de24249a20a1b3b9aa9111b2b80b021d15402393dadb11064d9c8aa3d430dac6548c0c4bcd64f0924200024080011473c7cb3982222211111330009865364ba08462b01573400612a95a43787594378c95978bab9a9a12040004ab427436891111577752233340140a6889209163712a3357b4b528a669c5ab4c8b465958a9010958926a04468cccd55100481a69db082066cc54dd0f2a5d4ae19da2d1e8a6e29d6188977675911112646255333a45016024a348081a361593327aba9c5b84b598698727bc624b920d8de211594444548ccccad110a4ca18068309565e0710c6419102164adce2a5a89dae2eb1dade966e8852cce50ef6a6266642484aa828e3446a14217052d1274a46ca0ce0f6f59316829138b6958984a32d794424200014400291502800a266520ea5d555484444910cc05009a0c9a0144c72d24cd1669da2f1ade729ee8ae11ca9a30071a097322221111330457c86b086a542431a23840176a9507368285977a399b68212492200012040008bd4bca2ab319b1c11111088aa2b81e05c320cd1a895b88528133ac4bd25e5a4c361da3cc65458cd09020002719ee66b044444cccc0008a2552d5a889d19468cdc1604ac26270d9ed181da2521eea680a4087656a79111132663255242850120384a780714b61538c4a982c65ab34b95c9247a69b3cb921204000a200348a3384457555515222187131402407981a69a52623b03434c4b1978a67937bac18c5968a68e0a5a5a0e044440000cc895cd19024529946e0288d44815e9a4e0de1d891e62ea6ae1048800028800122aa55910d844460955548c9080480ddaa1e684d146029117189b1cee61f290e6e2ca5a2de38929686831111000033225734840914a651570a232120547c98ba63b8a76769398c841269755848b71111326663255242842b0160483730718a61c5a7845982c94b6a3b927caa94b9bac3c5a021e9591d244444c998c95490a20048260d0d4286d185725117209ee25a8ed9ea4a9dea2cf2e5048400028800223802b363466666444442201308c28b0e130a86d64e020605552d4a2f172ca2f92ad1756f120241200a1292485001484801484201465248200a13688aa73176222248ac466d4ed4eb32e60360514f1232c82609018b769459690ed0658b4f24cca74f2559502c4691761a00000444333222769a585681c757180a3438422390a07bc1646c59139ba2597b6ab239c265ddd99044d48d189149158048260c515ec5a2825c2ddb0d1ad6a16a2e498adcaa0cea6381146546100000444333222765b57a8691975c1803a432102ac3a07b89646958135876b29457b279c10900290840288a446b89a58111114244525678623325b03a09c769031354b514cab1b48ab768952a2679857263a89c7a22160e9e084888664ccd551119404c1da5650209924ea096a131eda86ce9ca856de1a6f2dda4842100a1292a22d544088d89112199b34ba93cb281180cb3a040961318a4b18d64c2de23c1dadbe545acc3d235d011292b6e2222a6666c510e8c52880300b4eca6122e66254b098f578528c50c51397592f6cb752c3bc543208893a9921a1a32aac809813a893450adbe03c4c333a56159d9a4acd41a54de135c90922c214c288888a1221939c1c92151983402dd3c830d1a1b8dcc38de1aa6544b12e393e32a535c2cd50088ceeb4222248cc466a9492b50e028050c7240e272c2692ad56d516e8af047394f6b16b45972c24a41c8888923312a99ca424480a815b439038b530acd1ae59cd239325c3d2c1abd59c13dc90921200521080511a9577738b81111256624443335a885b3a0140256960718361479c3974b8ca2524ba9acb3279a58bc267a610840284a553e5b8888a8991b442cca11922481d04312b2838949a40d5cdd5d3a12343939e4aade3b0b44cd124f4b578222224666888e44d048b410e0b26c6c16308688336e63518b456ceb2d84b4f2f18b73342492558c9897b7111125662444333a5ca84701502a683071a3614253364bba9cb26547c988b9c9b87a526aa42519a21e9c4444d198d5488a11525c0580d2d48c1c54985648adaae2a5d21e4f2af22691f20f2e6844658a54111126662553339467901405287320a173615433cb4b986bac4ba95289a778b92c89615562225244444d588d1094a95dd24c05410d9c98205ed852d61e2aea70d6892e66b1c8da6b0d2e7068744459555356466111227967a950341b628218050c6b1ca024797369bacb34b9483a7958a2c9a1111b1eac444491988d54d0d1dee404e1e494a0205e9855829f02cf1a4a9166e9a8de26cf096660 []
private def s7 : State := ⟨[1058,800,3073,225,31],(readVec13 [0x8122841410a0450124412109044812241110884441214109084442120c10508243081820c0851028414109204882421140890444,0x12809204882420c806203081820a805202881429084822409202900c4422111048814406121088842420a0a1048822410a061028,0x1480a20508282]),(selectMasks 0x37effd83fffdfe6f0980 initialPairs)⟩
private def t7 := readTree 3 0x805803 []
private def s6 : State := ⟨[800,3073,225,31],(readVec13 [0x42120c10508244111840c106043011440a105042811240910484241114089044422110c08504242116043011804c015042811404,0x8884422209102880c242111084841414209104482140c20510248112841410a04501244121090448122411108844412141090844,0x2901440a1050425012409104841900c406103041500a405102852109044812405201]),(selectMasks 0x37effdc3fffdfe7f8980 initialPairs)⟩
private def t6 := readTree 512 0x504000d02000d00800d01000d02001d01003d0080639442800642400e4220186512200191200211100211080211200191100391080639448400243000242800242200242400251000050800050400050200050800650400e50201985220001210001208001204000a20004a10004a04004a080048a0004890004884004888004920004910004904007ca81400281200781100132a0a000609000608400608800609000a08801e084009ca511000110800110400110200110100110800510400f10200305111165a4888a0d9c05403228aa526dd089024ec99d8560ee55ec71aa0e25c55a986ad61cd0ee608808001268664444eac868a90028026d2cf445606a13048e47632b0ed55029726d0f62d4b2b570e99532c21a22aab11111a3b3b8b80a059abc92d03c21104aa213b0dd449e4db609c54518e33cd40dcab1c4e0a11000e10801c8a33b2aacd0a9a19111b23301200ba950b1405e353029c29d0bdca465e4c21b8cc560bda194ac3e1bd00b14f0e2284aa888c6c062024ae8d2cf1216214eb24917864b3594506ed66c34910748cb45328284400382400482200482400382200752e708222caaab0946444ac8cc04e0372534c241436aea026c7468f391719668d346991536e50ce998b74812aa9b214331bbb8bac2a2009819503dd28da03ab2c33a2b48c511dd948c1d63a4e5c4124d5ce24e088a0004890004884004888004920004910004904004908004860004850004844004848004c1000cc0801f8a484003482007229282001a81003914a05000e04801c8a508800704800904400904200904800704400ec528840038820072266664444aaaec8c2e8802602b696a540586b120466e4c31928f529430ed6f1348d795930ad91734199991113b3b2222009028aca0b98241918215141c5e4bd2b3c8c32dd532dca33d4c5d3448146d04450aaac86329202604e0b2af05814b752494486f0328d6c38756f113482c6f890ea77284108020981aa836b13442377666550230510875467560abb9644a621c897a3b9a3217842c39592b4c1a989a1422001c21003915655333482487111465750120120317853ac0595c3a965689247bac4768b928ab972649a37b4c9a0d99091d155445592005004ca405e2096d9c2515cd5ac8ea632e0c929e45e8da2a60a96638504f0c4ccb66af22aaa2cc8886603604412b58c88c106708d2ea24f6b359122596f4b094f8e3356747148133319a3d4baaa8ab43220090099502bc31a01b4db1aaa48e13c55c4b8dd6165215c252bbca4b0a11000e09001208801209000e08801d4a33332222568567444456101a0473c417920423a8092383b68957aca71869b51965b87a5abc26c9a1cd9c88a155590c4d0050095db26960825d415c908e8e0651aedc4ea25a269058dc62eae382444663256475154783301301620b5898b39846506a4aa17b42989a21758b75a3b9237bc7994140880309502800625669631a6da0ccccc8888444400011e515950c0b040eac12886085ead5a2719f2ea616a1f0e661cadac42a073b7998886661651754443330144222a98003406b83bc96631c5792ab573ba471a95c61c5875ac9c15cbad65412c39111999888802350c852a119d8a039010a3993cc5b52e33e544dac362cd8b1e4c04e04448ef0930cc2ae2a66028066850134e4616538af4c4c329156a33168ad436f0b8d2b191c2502800702400e452844003824004822004821004824003822007628446e60ee8889950995011420f2e9e5de40702870a04992ace1656126d9cd1a6294dc4994c86583652224446531610130142a51b702784490289b285a9b36731c6a95876859b3aba7378a20840104c2ac39223323da8a9980a01c90358ab9d82a2c9b53120dc13d4c1538ce59bb4d46322c944818b50ec44552a2228ed0866602e02654025186d0a40906a46ead94972d14f37892974aed92c937343cc22ab9921c88b4432a291100e0099848d42ad041145ac92d49de3a3233c9e558a65b3bdb23154e0a11000e09001208801209000e08801d4a2ab538bc099c5140a22491810abe44a31d5accaa31a405a98a63d9353840900bc35d6035aca10cb0e488aa8f2c2c66028062a56124ce734a80c6b9094304f37056e2d52cf538769571181840009820009810009950220022540a001093b337555969a11112532444463660134780a16cb458306405a9755ab792c8392b678c79acb28c9a2b28ca825455e2224848888a151119a80dc18c6c0991d22d69832124a28dee45524c9ae685d6cc6f25d6b27062667287373b133316655544401704229035b65486940675631b293ca88192c7ba71ab893ca9a489e08a00048900048840048880049200049100049040049080048600048500048440048480070a4a0800690805290405290800685408814895028006254108160998b7a2a8c79c3333222211110045910548362b102430812472365bca9785c7a98b6a7c6309ab76cb06a40ccd11951d655d684cc88805009982d68e0a40d08d2d0df2e0699e45a5d6e2a065e95662e4b2589628129538c33332221110004700b5a46372118c4505914315c7ba98623670b863ba9792a659a69c0eae298dd08884566614d99d1c0500648284a6da4ad1d41898ee9618f110f29e2d60714e9d3255ea7848200f1368b28b6d2c000088844442222b30f147386ea6c1484e03421451424b186f72d3098f716d380ecb1696c35027a8766cb8b21226194444333355557a0163792082c94320535a405406b17ac8918cab92776c8a1b89cb54aa1a19e62dcccc88844440001da211611a4c950c85cc2810b06041f15ae629ab2d61e6f28aae4e44270448800648400e4510c00090a000908800909000944000142000141000142001941003c9484800684400e452444003442007229244000242000241000240800242001a41003b14a05000e04801c8a824003822007229422001c21003914444488906a926a6a66622e20280d786302c40f448409484758ad30f6d2ea7714f432ad710b572f2f9440888a12aa1bd431cc484c01e3a4d38d8130b882d5a8b591caa3d1ae4213124c31bd2b594234a0eeec4666684822350aca0300a472296a2e08e60e68e47145936ca96d35058c2b913730d49957302222aab8b10b0988bdcd81a84102093dc55822e4aa2a0b1dd3c14d3118cbc4b9c35590b1bc4e4c04acc8a4888cc9130a2aa6660280e4c1074b66612c916d4acf2290596256b2f582af94738350578f3c282400312306b2e750eeaa4444466668880c8022ce574738804ae1084470ec35739236ed194b0699558d730b834444cb112119aabaab8cbb0090221d42de4e35a849812babc8c25318ba513350c639450b4e1dca0a09000e08801c8a844003842007229444000442000441000440400442001c41003b1ca6975844442221351027904ba3682194b172846b8c95a0397a80565038769a63574208c22020004a122399991aabb00d01289a5c2a303c21c81ad9c48bd35950bb492414d2b3b0bc94c4402222666e973080ca84b14c1877004425462c2e7029480caf372cea8170f2a8114cae7331c4bdabe1b15b4911088821d54c2b1008c20ac8011cb8253c59ab1a4bb542d92389b5e13b2c81066688caee6aa2a63044026448d4ea158801286f896d123706d4e312cb6f443734ab3596f128240800094a080062525028006253a9cb2b3b52488a0a2c44111119809838d80c5411025d1935cb42d4e23c5e25acb53ba9c6532c9e2516530a8eeac444e622268aaad0c02c08240e252b6d40e50d3484930b96e72f487196712b9750736753012b3cc316439a0a2333199aa80c012150259b29ca2d28419b40d4b965b0d4e20bb5d44ab8c53e5ce0f350f2c664902228ccccaab4402e062712276d4a0d4616caa5458f36905492f916a498e916528b93c26636244454795155786b22330130b19045b86228064354a45bc12798a87a1c59ba973682a37c9b9c0911d9896915615c58cc0524e108294c06cda12a58095ea450ae2f0a165e86f0c5f2da8e3897b85985b72222111100003336987a49c664542113012383a02ab067c849b59576c28b579178b5c3b60a61282001a81003914a05000e04801c8a82400382200722a9a0dda2ee5d2888888cccc44416b3061c96cc05082c0c4a405a62971d1725a1d291962a6dea4dad1a885452223334976616491b014065275683bc0853032a3628a1c47b9a1b7945819ab867497ca294091119895915455521cccc0501c48196e1cce4118da6d4a5c690a320a455eea15ee8ea61b0ea585048006250911c9d5a560c55545d0ccc0582c8a616cd28dc12411ccf060996ea5e84a1a5056b219a29ea6e6823226655584155174401203632065987a4802556945139a87cb143b67c1b4a7879a9438c1412001c1100391a683748bb974a22223333111054012a8721c361023b039cb3698a547c5ca687494658a9b75c9b19c18ccd11d71e1454c4c8805c165d901608d082cf0928dab059e26c5a5ed628624a92922da38672988759b53333111100002227689a48c76b54311a01b2323a0a2074c5869b6c9847b58659c394c1b02a81220001210001204000a20004a10004a080058a81100112a05000c4a505000304800304400304800686a62a6f1da060ccccc88888145311d8c9482c480c0de22415a6b2d1d22a55c5a9ee586545a2adaa708220011310568accb06aaa2228602406e530a2c26e150c1715966c94b2e482f56ad28546f4529093724199a434a33bb3a888a911009053984bd089c101d493a41d5aa3464b25c4e2d2612c2ca5b2de4b10ab0d24f24660008ccc866aa20c294430166cb862aeaec66b28f05759374098e5316950572e8f5384443139262d2a2a24b0b1299980a8233c5254b1c01c21862a34e58b93528e153cdd938c495e4e1dcf091000090800090400090800690400e604054c5281400381200722a11000e10801e0880aa09000e08801d4a4a22000221000220800220400220200221000e20801dcb9c1113caa2200a0195ca32940d04328124190ac49bb530bd49c29d30adbce5d23e5c4110200110100046616e14d2888c0518c85602861d826d02e69c885928dd4d9611ca4e569a1f1525f210880800122224f084caaad260640cae2b699420e3140ea916c705692f1752648c4e878d13438b3141111b3a1a42acb0c00b01295bca53e0412201ae12ad0e43db50a359cb8c1dcb3d1c0a2c609290b62a48666e510ecc0680c42126d5078c09737482ab4304f934e4a3297078b45632ee4d28284400382402a824003326e716cc4a848a828c6660240a857495270e1074e108c6ae24d35702d64f2b36c2b9832f3972812a9a3b51a30b2aaa00a0319943b4c28c85ae05412cd093a1c39db4a313d4250dbde1450a11000e10801e0880aa09000e08801d4d53a5ce33a0c199991110288315439ac14988560190d933d8aca42a4db43e232cc3d0e5cb54a1094e90d2ec44422200a7200330ca46228416b258aa8975270ec7508cf3607564378ed5182440002420002408001420011440011410011220011240011210014950220042540a001095048004254208010950880042528810021284446e86664b323331002e08c4730d142a1046073664f74b884c836ead942b8f28cb56f156d2c4404000946443352394288013052649851787904203936228a7156b517a46b916ca35ab87a9b88099dcd54d5510584404c18896c521ea6c1d4151195e249a8ee24984dea92e60cea610aa3044425555833333111401807625937112630450a3643acb276891c5a47b2897a896ba27949015e044888cd90cd96a011809465ccaaac40f0804c8d5aa1525eee2515dab1225852f1a25e4054665242261a8a7555333018074206a2353a370629c9521a957864157b43c1b8974981abbc9960d554d921e508445199988894048228c2462d96898161709d6a5cd32e2d1869e0e6dd1d28e6d1f27050480062618d22965d4cc5555111088804c1d8e594a5208ac11430d505ee1aa71f06a5ae228c5e46eb29ee68222271111858a57200497c033641a09263054211412596783ba85b9709a8765b6a8b308c110c00090a000908800909000982001a94909000c4a4911000c4a49080062524a0800626a556a721e2dc4444d598c888911169e40580e4206118490161158acb165eb0edab165ee0dcedb226deb10c92c0958b57bb782222111100003336987a49cc47452a130213a3610a0b6c8479b5965c828b5691756983b06a6133d34c3dc4911108888000199bb4a2ca3b422900900a519d084813ae344dd3655abcc5960c32de1d1e521302b4f18b24442220006668ca704d48e403404628628128d172f4b8b8d5316f0ae20ed73972853dce343c5d0889ab3191112222cbd00d01ca8409309302423b15962e3d59cb4dae53c1b9de2c564a1c2540af134eccd222224f046666888ecb559202c0b4a1238906810c9167678f7158b24c4f590aed6534537884695824a08006253642b3dd214091110b31999a3a2ad0099d2b8594a31d94022862900c4b5d13cd0e423dd0dbcb42ca654d30b177318f2f400006662224448d440a348e0686247604a2802d174eb38b8d1734f0d9472d92f1305d53b44558889ab191112222d3c80d02cbac00a3103522195de12c9e55bb560bc9bdb1e44c621c94f0aaace454e222468a68cc69068ee02e043061234ad60a51374e4a696d2f908c7370f552b7695250d3c22100809587aa6b3b41111265524443336799567801c02720814351409a39ac9346895bc7276c48bab685cba73682b9ae12484003129282001894940a0018944a4d71350ee2222864a86cc6402408c9142f2a2c0540b0f2c674ad379047178b28f9457270f49573c223ac119499899c3adb3300a820c105194dd30213c321b40dacd63bc909ad5b2adbe4c4d24908e6ccd04468222b0ca8d440260aea772357821464e0d2494e53086b22e9705172c9952ea57282c0bc1acdbc8000199991108a3592c05238321891e209181834e5d2bc2e344d5bce438b5ccd64c0c4d253070eea228a68a6b0c02c064841427734e0d0d72f0ea59436870a84d593794a2f929172c44554e33c2349088922ba2b199980b0125bc54e0ab84181d41cba62dc93b2de54930e2da2d3611dcf0b2b16d36d066664444222000ed314922eb0ca8645434e00347586e90ad936cf78930b2965166160f40184009982009917597ccc68000003331112226897a42bb537540633182a21a0ac06497cb858645939861789462b199e0c20004c100048c35ab53d3d88889329222199d2c380d064ac4809a321dd18525e3515c3e2cabc364d943923c91961d00921000c4e45cc2d3db888892b31222199ad4c4c500b0542838d1b0a031992a59e2b94d65b55ac3ce14e5933c3ca12656061005660805445d5e16a64444495c9110ccd6a6005c098e180651d2de8c292f0d4aa272daa5499e56e30a1ad0b0e7042200f24800f24400124200f42f708d07386266662ccc444488aaab508603814ee1274ac44a17484aac4370c6f93038935430d36f297917315c122001124001121001194921000c4ab552b3dc648888932b11999a252bcabd80b03a1040c4b09a055a1d59e5492e3dc2bd34e413e4b4e5c12121d7060801a60800c455ae9da6684444d18c88891529d80488d61e60524081ee542eb012d968de2d1a24df12596a32ce327830400230800222d198d2b0b222222666000044ed3148006f0ca82746145824f5582e90cb396cf69912b256716e56a54010c00090a000908800909000a1484401625248840162524922002d21002d20402ccd4a54b2bb43c4100011999aa2ba3308399230cc0059c620a98c328ba45315ca4d2e1514dbe5e2cbd15e530908016902016461921a524444d98c88891115554050ae1e8246d8972810815581da2ce6c64ea2a59f0e0e5d28d6e7048100b13892f58d2222490466668aa8ed4a803804ec2122707016aace7726950b3964f518d685514f36ca515403c2bccb5b00002221111199ac3cbb509e628c0b052125181821515ae438cdb44b5a83db44a4da9d93d110c7152d4eea422246668892d4a2d1202e04b2410e2286096986f679356cb0d14b6f571924b4d2e8547485354bddbc08893329199a224d42d438c80a011aa838c349825a34c59e4dc53e29510ce3c65b2e3d3211e54099a21e9ec95cc444c914914916ac500481b24da1f05641a0262e9ec916df28d20ab19686ce6d260e9a88675745111237235534436668701492a391081875c0446a06a03296ba57a298937b82b4852b696110802c920004908038cba452d4d999991110888aacc3a5c3cb056384a031a9089631a93530cc02bdc3a559bdd2412644dad8c52048800449000448400465ea9e56295994c444c8889122a55e6d580680d2201d8458902a12cacb22d5ea70e8d725a70dd725ed0cb2a04430002428002422002424002510000508000508006e524440034240284220284240034292040a04a48800048400048200048100048400352a0440a04a814003129422001c12014411014412001a163455573544411118226220150324b127281a04c06545943b8a769c7a69b3c86cba7397c586c899c20880a04931222b42c9aaa888a180c81b94528c0990514025ca61bb5acd458d3b2b164c1bb4d25a3e49099da088c910551055e25405c150c9932a1ac2188092d086ce2a5d5465ce9a16e5b2a5ece8f25077653622114564012045320a1a378197c752956549638ab83b964ca62a41b9348b84119bb112a22bbc8bc49b191200b81b2d5c251d9101a041394ce0b2c238c5e548ce45232b8cc62d4d0d3084eaa94c2e6664402c0e88a12ea6650478b0594552ac2e90e335663566290d53173183c8acdbc62c01111088880199a31992d239020b4850918da1034e55bac2e34c5d3c3b064ac61ce54f0904000902000459e1556ea5044448dd48d10d98e65500581ca020525c51629a966710de9af20af0dcaa8ed3214b1a6cab2a04941000c4a4a05000c4a504800625110cc959591c555646208880501ccdad69a08812c24e90966c5d6a1856619eeb049d26a62cef26866755448a314431635015032220848a67596445b7a431928a7b7195b313ba689786ac98c21e59e119000008884454e2880e95c2d08470945418152ace619cda5d2a2cb1c6259246e389443785652296167732244017063850862a742a464c8232ab1958361c79bab5c19a15793ba9424a5899de0e144514d16194c05810c8adc6a269825c1da1654cb052ae2549aad05f26af0d0ee5878c5827959b00003333221114611352a47069342a30104b3069cba7585c689ba78726c9c19a898155260d0d88ccc4464910a94a9580501ea99e0ec5501602e5ace4a4ead91e88de314a1f1186625ca7850220522660a5da19f0cccc8888444001d915d28ed950c0845080084e0c9f165ae29ab2d61e6b2c655c2ea670a9579a878511133330022264ac0110a76123403522b36235c849a7b45c98ba78b59b798090108803c4a49244000241000240800194924924b2d102228c48888466660f16a44ae8606120922314d464d4a87734cf16b374ec30ed94562b282aa222338b1b0ac280a011993db5bad482a025a2c40d3298b413ce14bc5489c33d11c408af08a447066c2cc030086a552734c6e1901656c4a36f29502d678902cae434b28591022bc229119c1b30b00c029a1521cd31b8640595b628dbca543c8d2962c0b23b59c9644112a048b244442222006d148eb46a4822c002656684612f7030d294ed6130af4d0b338f1839abc4ac11110888800233d18ad2310a098011a012811b2bc55cc533cdcc59bd4b2c4de471330ac4e488222eaaaa8c40240e66610296a34cb244a8cae38d508c50f530d74f567308f472428836554a971117336322401508635b9194312208405763c7b6954a12b782acb4643a97a7892151159e1a189048cc04e4aa15e821ed014c81ced92c5d5a68868ed070e55861cb2a109569085b802222111100034703526a4627419a0164312215b798ac683c75b3b607a8b399ac9424da6a0ca008888444400cd1e3055691882c5d00588d00816de62b1a29d8e5daa6e0e16e56a5048200048100022cf6d12ae22226ccc6444aa888802a1267120284c240e8b048cef8d57374b319452f970f4b6679538240800098628733391111427645552329a6a01b0a945801937150b335ca352a6894b79268abb764672bc84caa0273259db20000011110444cd61e65a886dd54c98211245280c6a8316e249f1a09dacdf0a2c65612cd688482000481000288023284023434e3810366666644444220130eca82b52eca876058635004d465308e390d2816f0d782c8f3617153824888006252488000484000481000484003429281400312a09000c4a5088006253192a14714c9554c911024edca1a16410282f206b1e94d4525c9886614d929d8649868ec5e50368844a574541113012035726a4191970c408b8347563a92b41b596b2699852673a88814d59d0914510c4cc0480d9ca6d228d940e41a28e586149e5055c92ea22e891ed5e72208358925922221111004650370a462741380134b752136a89b57801b2986a37a96589ac8c0a208d9559dd85d1050cd404811e4821ead0e4d2154ded66049af28592a6db20c5a4a9e96e48504800625219a3b2cb2a8aab0a19100a0139cc5a949bd101c83c5abc8a34518d432dca5620c5d3559480864486ecc2caaa02e08a68520cb0b5613104c467036e952e9432770f8d42b585001cc3b2d32aa8899100901bab20428d0bd924a945acd23b1dc18b15bdcbb42549a6420e52f104c722226aaaa894c02c0864512394a98812c0b2b1524f166cc6f14578ed68f62a68f282408000959956aa91111325532462424764015078389a14251079a86b7ab2b657398437ba5bc696284c33ac9e16d5da9f30444490d490d90d0ddde80540a260246b145b16a1b1da90d9e4ae0c921ed66d18a8e6ca6e8848800048100028400d28800d42b50ece88222324aaaa48464cc80286c730f02c0a020ac768d4a46f179535852f7694e854f31391382440002420001420011440012165687ab4111135255342a2a266015038798912451c4ba08b647ac267398236745c9bc937a8b3969c110c00090a000908800909000a149214014212014211014194902050252b5ab4ccbc0888922a9244199a4b52a2380c8215038a1a8c1e49d4bdc62342e5594e3392b5d463d13b59941d717471526444244332888666aaab48e0260d8ec1048b284ca6b04b64e37394d951723134ed42f671789444b4ab545b8888923122a999a4443b200a82151838e1b2dcc1c54c54a3e2dd134933e5dca2be55e1146520848050844050455e9f324c444499908ccd562691221ec068192081c60d84d96564ecf226eb1e51ee9aa71ec932ac9499698422028129276a5c8b871111266523334498a579a8013062920719861346b43ab649ba78c52845ca5c7b35ca4972bca61dd58ca4848888598ccd5511119404c21965c28ad18d1e14d109c6318aae62ada62adc56e6ae6a687a58c66722212ab9444553333860144a9592782b0040585c3352ac1867b96ac7ba614819b693c9a2668e1644444508d14e0a548cd5981a41d29081860919e62286c724d96dd5ee09cf268f16e92ade70495b22c8d43888891129c1a23434d924301503a9985896131cb3a4e30a3e4dc0ad43d65ad44bcaa5d629a53088804488803c46a1a9a04c4495d08d14d4d91404c1c851e28551ee6d8321a6d65aac8dab09ee4e10a25689f250c84a6a411111222234353896587a074b95369071562c420501910378c964a87a2b384638ab5a959c25956a044448d548d0d0d2664dc05419e4a1a04e9441a9d6272cd0a5f2d92dcaa2e12a92c8ada60218001214001211001212001429222004a12014211014212004a1bb7a939b66521112444333a98519977a0140625807691746b83274b3cab9c569c1a8285abc458ca37236a810880a04ab3cbb299998888911223cb2cb5ad5c03e4d206041909920c243545bdce51cd28b4bad92d303a5a150152ed0ccc862226444b0b1282b2e74e02c06a9080ec23247316e5458b8c94f17952725968eb56c76b40003 []
private def s5 : State := ⟨[1092,5122,800,3073,225,31],(readVec13 [0x84442120a104881840a2048a1050428114049104842411204890444221110485042421090608284122088c206082881420920488,0xa4051028414109404902420c806203081820a8052028521090448124031108844412203090]),(selectMasks 0x27efedc3fffdba2f8980 initialPairs)⟩
private def t5 := readTree 516 0x891000c4a288000284000284003329241400312921200189492220018949244000242000241000240800242001a94a05000c4a824003129422001894366959111137375776989026024b72195b078611093413685a24bcc4a5736883ba95ac458738c9c11dca20ccc911199654048054818e961941cdea10d92a610589c5e70d6506e2ad6a58a2de40b5185336296a2221110430928527a148079201396214a6873c539456a786cb384a1b776590088898044462d61158800e59dd28524490c0d4848ecc096e5a11e942e61a6a19d6029952e8250973b916823280022211100345a48794280159014723260025b698ac7c3ab61695a383b7ca17c69a14120018959bb7925833780333222001456869430121b07cb31320206a98457b56498ab78ca2c4965a7ac980d155d890894de198c0540650ae28986019d483149b251e8e2dce6d14c5e118e69eae628482000481000234ab0d6c532af32264264ec89911402e8a4d724010c08b292cf0ad8374a70f436f8626f59691966479748240800094a0800625324395cb553aa9999c14292d32100900a481d641ad84531caa2bd0d9633c93c20cde38e523d9c34aa510f044b06f36b4022266600448ca90ed282126206856426040d3750eb8b8d1536f8aed832af652c350bcb49be6199888800112b3a43050ac21e0d85921904a38a2e45d33cb2cbd1c155b8c2b14a94d04aaa874c8eb64ccd09324870f0f6e602082044ad3134638ac2d4b78b166f9294f5261165900f49972756754249220001208001204000cbc83d8b49b599999911108802bb423552aa1941008904040e41dae23b5d4bcb258b523c83a9e494e2d1090400090200044e8595986880000ccc8845d9610669dd500a0ec94c041a22cdd32e69a55289651a84dc86c26de6048100012aaa8886752e46664ac484a4a8e02a02cc32752c900a61092e76570f538ca4397090f44d74f3571382aad24ccbc11111b231a1a9ca5180c80b3941343505aca84bba91e250c5b498c25209dd43b65d5acf09244000242000240800242001a14a05000c4d3db3b221aaac9a20b3311498098412d242b13905a0632bb24be50c5998d3ce45d8c4a11cd62e54e0888ccc4eeaaa6aa68866027024c50b6080c0a8ee8caa862f255795837132e35255706d532028240031271449290846e6eeaaac402402ae80eacb5641490d2f6752e62c516328714c3278cb65379201b12aba9241a33180900b2293a43b49843282e54c5d0a3c91a50cbdd34c11a4e5c109020002699960ca5ad0910e20d5c8c9a8054065d252de2811a5c16da2cc628ada48e169ec5688de116a72685456469782111236663a353587301904721b138650657906ac6a3a27b98458b42ac989cba8b27249e1248800048400048200048400342940a00189504800625a5ea4da2de0888884444ccc1232971882c4e4c84004c9c816f2919e115e62ada252dea158656a68839518275b2221110046849358426b10a043227b5123b6a985770c6196a97b81c037038c24cd28898a155999d1154c04805d0819d526d40c8d894d1f286252c6299ee6a06f32a5a2ce485048006268d5d1d0e48a99991dd0c05004c8a5a09ed81ee541c9a20ee8725696460d2c571a698ef1640b6788555443536301301624275496980a6508452367219ca8b1a4317b8a7368c28212080004a56856773a422126164443397701305295024a68408238b47249c15b7a88b6c9a1693a53c76ac99a1a195de29d09909550cda50058c48c661c015661cc16e729922f0aad89212c6696ea5cab2404a0800625599665dd910484d88d0918a49c05814e1406d2ad019e1e51d3270960eac8e286f16e269f2ccf26702299665a546342345542428012013718a65795026069585643c1b87a24a3b797aba8c33bc921249248800048200048100032f0ef336888a48cac6666444892a02802d50d666f4072e8f256588d02b7953702aea39350b50d6745944241000240800119a7562361911112220003765846bab75410827082513c08a17469a26543a9597a63324b9093c9812040004bce5b934ab088889110001ab3ba43554a9a08190010a299238a2dc3b564b5c3c9c3614dc1884adce0a908a52f126666cacc44490b23402802f0606ecc44c08e855447034b378eb3638d2b570994d6f393c5aaa14333bb31b291121aab9bc0a00d80c190344965202b493bb129a5d4528c5c9cb8d2261cdd454d009a2185ed5c40000888845159da5ce46aa150c250a18420d081c8d6e59eb21b1e6d257072d4842312786a784cca0000344411236795935a672650124b10782407813b79a68468a932931acb108b292111166e58a0e8884550e20e6d6048c065d9d95c82c4c2292c173120e3189ea6d6a48d6c5b2a610932a884911000c4a491000090800090400090800685281400312a09000c4a4333476875685555111322016049285911a220a350cb7b597846ba364ba897cac847269c832c980cd52199a61dc84480580d4925ec44d01cd81b19e217124aad50a6ae3071c96e10a9620222271111659a57200497b6308ba10438045214a321589763ba5a607c9a876539871c28c0cccd0959122a615ddc89804805650d5edc4c820d00ae19aea6153164699e29b26e89d6b264898115a78bb59222111003346538279426c1240c31b3401068b97a5c5b6a98c707c506257ba9412080004ca342bbb3a08891c91aa9b1b428098214c38d648ae04b83a45d1b42d5e134a156521db3c65295ace0c8ccb12f34e22246c46aa6c6cea602c08589236f18b40d2116f126f0b5684c546e9375319424a58b403a22dbd5b49111088c1a9a1d341a500c83c13010d0a9a8212633611c5aa3d4d2dcbc4d9d63cdc2c36510922000121000121000ccbb43d2b5ad111108888019b2ba4a9d5b1a14e08100a598a39235cbae452e3dcb544ac04610c03cd14ccb332c22264e6484848c802c0a6eb12296e20ed3134d504794d0ae84e76b4493178678b24249249244000241000240800194924a6675684444728cccd0f10a820820aa6cf115831264436d6521746b8ef412915720e9396c9184b381b22b39ba1112c430b00b81c195c5132cc05b8239533c8ac1da4a30ad30db8e524aa4e4614b04a68d04d4888caa6602602e44096caf272149074e8b0276d14acf34d23168f856b397201111300888c5ac1ab10024b3b9e509c891a02290925a12dcb41bd05cc4d433ac05329dd0480a4ea7068489514cccaaa668030024e40d48ace760a88a7473638cf35625102f3565370d8f872c24d177308cf552e6666444002a010c92a642436069743686694eb0d36cb0f34f884ceb804f592829aab3211129c22b180980a2394c15b0b83c290351348a51dd4a9bdd43539cc5a64c306888ea4a4487508c602802cea57524c300ce840b5330ae876c6d2a62f1567318f170c2410002408001167926b3891ac111133300022764584a79b41c53003421210c81796a83567a8b6a8592536b909a29c12040004a3332a93ccba50889b219513233a00b0299a80d4c096034cdad6134c239e55e39543c5c8de4121e5d00eb4ecb09153222246ee46cc6870c60340a4420296ecd20e88f130e6b0d659546b197366b49974c539442a44222a684933333476752a8b2c960185154703c772b5340ab09b0c9146886b1ac21869759387696ca229de1954c88cc8d919949de88404805252a0c6d9c19e1c14a8ee6071522ad58970e626cd2532584acead9332666222648cc48484e88e0240b0a72294d5700f21726e650caf95698d14f44a8d03794779444263a1453e000019999108a3d2c90d340b28499a95a808163e264d5c3b33a4d5cd9563984324b09244000241000114926967533334621848165522201307875b82c58920630952321a5b4879a1964bc14a7b3ba49a79616165199154d99d1cd005404d088185deea415991558d2e1e4ca462a1ca6ae8e1eb0a2024488566536174143301605737207a348930464838461a259b71c7a125a899b629b2881e40646e00e0c888444cc1162a5dca10950648c590184cc15dac95a62adaa1426de81cf2389a29768a687c1110003322549b8081951030423725235114c698ba76b49a7786c6cb07c39012080004c2ab5b3ba208891b121b39a300a02c41280cd40c82bbd3253a11c649b5cd131a5593e49965ca1150aaa728964c8822a4ce4c4ee02407508d286230171300a94858cf4736cf4586f8a736ecb6f302552b1276c88a488a866664456d0ac3403802cf0084e75246148e6584ca3793712ad552a2f16cf18b371481c8dc4393b11110888801b3bda2985044b21620dc858a1d338b39ac52b4bd5cad1839944c364b06c6a8b0f324444222c888f2b2e02a0706c5042e2848070093493516aef6b4d8b52f6d7950d4730249244000241000114eccc728a6910282aceee444c8c02806a6f2350e54560c805104cb2f74789722b5518729730b6b9382544468396635617414226013057623a79b4782b04608a2819537ca1a359b52caab879c28e09155890cd5dd58804c048910e5ee98601d94db1ea10d4a6d66d186a21e5a325f8482000133292f0ac6a66668ee444c8ca028032f5126c4f64112616546ca36e88d0358a294d0b8e51532832223551cbb9a99a2b11122a3b00900c498c1dbb593824813b9a2cb545e2b09dd54ab4162ce44c1526b0f0b36444422220066ead08c094f25684f6386082461304f0ad40cb0f56b4d12660a33953024dc4a394391110888801a1bbb2b2650409a9028dc8409252b89d5bb244b1cbd5cb5259e04184c09212001894911000c4a49100009080009020009080068540a001895048006252111231bdc5baaa8aa90b11980b025a4ad411c98295811ab9458a3b548bd3264c36450bd4c354e4e0444666888ecb02f18402a0c8c74a938630048046a8503572ceb2f02cb5795356f90ec5181999a1322cbb88b5441100c82322d8ac4119039a993cd562a344d893a5b3ce5350cc29b5c80ab4aeee48e84cc8c86aa74602c02864e904a30178a920eca73564d91463730d2f44731571952c240800097b538997928100003331112257a46b4a725406230104322391815c6ab78978bac3659c7c685091a9e12820018957a75669884a11134273626428201705341a1987c604780c6bb68b25937a23b4ac95925acb833b69e1e4a0deee24444cccc000891d5a169c851440c80c4ac80e60d31ae9e25f1a285a52992c268250484999a865563666242235343775a301b017429652239504b0c95753167ac8b43b1a8a1c88c672a8a7a4124400024200024200199502800625412001899224638748aa515521623330160497595ab23530270bca8271a9864b14869b5c684a3b26a7c9622e54609d6c8884440119524e0e10b1c58012c9c6d48edaa615c04e965a5e9b081c0e20287366233555375444663013012542b5a446b058390656a97182bc19b7a48719c973c9a8e15ed99a22648848c5cd18d0d1004c149c964a29d981e029a630f05295ed232ae46d24ee2aa7258a7538364445946663333272445135768014017a2061237828054b89934b9a56c75b9a788b19c32ba6acba812220018949100009080009080066540a0018950480062515565cccce125a20505488804c1d90ae0685888254c0e0d6b2e5d159a45d22eb2e9f25a14ae58222271111858157200497c3530641962600542134a15a9783b68a03759876a987cba881549659119c8c510614cdc048195d0810dd668e0151d8d05a24af2ac6326a298ade8e72e3874876455591113273266252a60120434b8015971690755a98523a64b8cab437998ba26c33ba96125ea88895cc998d110d4c8c854048061d1a585522943082ae10edd161a48e1e56a46ddaadee6604848006252444003129244000242000241000242001a14a05000c4a824003129a599ccd11115a062205a4c88058149ee290cac8219010e12466ad4de285e5972e5729ccb2a715e70b51a5c362868222111043792a8520814a709201c86b467b93a538456a7993c14b137658c088898044462d60d58801259dce284e448d01148492d096e5a0de942e60e6a19d42996e82409b37911823280022211100345a48739426015901472321015c698ab783a7b6695a38cb6a786961412001894555732323394463952562013016647ba851709a53807456b2194c8a89367bc2ca828bac9b940d1562090894ddd58c054059d0a5e8986019d4822a692c54e5a0d9d14e6e30e522e61848200012d6a6d38f2560000066622244aecd09754e2a80e46221870470100b88d6f52ec9526d4a9258c4b239402bccb334444d5110921ba1b21a1c2a00e02bb949543b305cc043541218ace5d1dca0bae0e529d9655ad208e59555dde60d0889995a951d0d4e04054058924b2984822ddc14f1d2f0e68a0e46e296a326d932a1ea905869493384723332662425277501801649103ba6940c3539773264587ab821b4a98a565bca7c981244000242000242001994a05000c4c4cc222b3299b90ba10a193100902cd2039b24d184b33a1c1ce0c2dd110c2bd5e0d62dc3e565cc0888ccc4eeaaa6aa6886602f0246c50b4080c0a8ee8ca86372514f2637512e345572d73185493cdd42bc0888800199132534000cb0a98121b0291d88ace25d3c262cc5d3e194be3c6480cccaee456864886ee6a6464ca0240315220912f4a0c538ecc868eb157247895142b773091592c3bbcc1d2222ba32b1999911224288ac5600a00b14bb091b581c3a51bd9a5cc2d634658ad2e545cce35ce1550924924924924932aab4d5514111112b3a1a29a9b300a80ba415c4e2382d0254515a9e30cdb9d0e4c309dc4cb95e23a1d212974eaaa450c68c6e448a8ac028026e2105585016b36e56588d722f46ad14ce97515906d26b3302d2c34cbbd5199a3311122a2c80a809c0c1a319032b813d4d123dc0ce32a5d33d2a4349459b95cd0ecb8cf3946666622200044aed08174eb287024064304a07146ad694f92f8d522d6a925962124d3422aa9b1c91110935419acc3b30c009825438143d1d02caa1de2940a5e4bdb64d310e3a4d0b3ddca4f08aaa6c74d444424b1272aea6c8d00260902e050f1240acf872d72a2c9516e72d6914385536e59749402222bb1cd4110933b999aab443b480982109015439c0252a1e42cb0e3c4dd4e33d58dcab662cbd5a50068932ab464c444cb06a88d4f10a3202602ce405171320949525684ca27194d876af743878b6cf18e94426947c26ac7900002223344576a55b81861ab52105324314c43207025c8ab6798cab689a747890639b3a41925556a9c8888d58d4d0d158404c05a1d24a1d82e6a0149ca8ed1861e52a6d44ed230a9aae65845543729b8111235538663b94362101b04277a168518056609b95a38942a57b93ca4ca46c79b8272aa211f1199ae54a449c5d554ce2591e26805811c8c0a29f1432cc99594e07125aea6dea1068d24ae29e94e9038335c967a47448885253bb9a11b54640130671204198524037354b841a6c977a8c969c2b6a9cab82ab2a8124a888b4d06d666668a8444f4ca2cc352036032f006d8844e086e57069430ad792d356b9750eaf39453194c0ca5e4bae000008899a33ac1db942d53a35101b081821212b89365c49c0acadc34a4abb084b9cc0aaa89314646664aa4e448c2cf003402ed2806d2b6e0b3098cb64f034d669571503257146f2e9304d44d9292088b999a222ac1341500a833d9bc8a118a01b05a55a2b4495d3c56495462b2cc1be44d0a1111669ae8cccd150889d9e9605f2714058061c80dc9248c12dace531f2e2a55aac56616b05ada1ce28aa0a665777611132832424246a2601405398571c8810c6797a6ba29ba63584328b5a9474b933b59612b3b4c9d91442421536199bdab089caa66200c00ab9020d629e0313b4c29d328de5a4516353cc5d9a4d3c91d7090aa8cf54e22270c6444aaed0e91202d88726403450a520b4a174b368ed4f6c788d8e97123967653c249235553642b25a1112539844578338476101506282b1879740c52096ac48a9346cb79ab36ab79c41987a2ca82eee4524e10000044510cdd61d8c990a9d65481cc6d02dce94205da6a11b2855a270c58e1026b268691443559a7555b8833117683270210476a405cb873015154c6572a8b69c2978a21393a86b9a39a1a56331b2240000445110cd5a96dc9d92ad46080c441008cd30a0971eada25e6d9a55e8de4426ea704575a6993333335662224581213ba019015768032c642a059492a25a4b6798ca817ab47638b97b89e151196dddd0444a148cce1a16691a60054d0a48dc70018c311e6ea9e26950b19a29d6eb22586f09ee804924919950cf24aa8884addce0d96d51d60806c2493009e1cce81a5a4e90ee15071e54662ea856d949f2329a98a1387779a200003332211756614674a5c954062312037137081769a825ba893618b8529b09b5981e326ede8260000044489115e96d8d9cab1504c1445890c102cdc171aade6218a5a294b125c653270333466bb8811125775465a5b45601b03298201a871403ba3689656c4297ab758c2694a7a948239a1091155d9c8dccd591499d6a2248c054060ddace31060291c14a914aae61d2ca5a46af1a4eaf2627046888aaf849024448cd4ab5182c92603007354f64cecaa0c8e0b7054562878d9306f19734250f3673c3944a3cd40000088999923cd2b19d3d90828328a18c2920382634d3dc4124b54d8b1dcd9480f12ecc6668222a50a4884647448b80320caef00247228c0e6ed74857148b3879174b16d29952b953c249233334662559a1112777a4a5854c45968013092b2b1a871a06350c633756c4289b47598ac894b67acb62ca80d9955512210c89d5cd51919620405404c9caca2dd81d92816261186a4d9325e965c6ae4eca2a668a78444355372333246242527457110140168369359610ca55047752c763b89a19b427b98ca8b8b99e1a451115e4c8896210cc585b19e408c26855009e208c2aded0f1069da572db2616acd9c69e2952684544567728822265633378755996801701a432a2c3610bc47468b285bc9a765ab9591b867a299a39e1511158aa2668889150ccde1971c4498054061ceaca0d04d81201a64ab2d589e1866d65eeb2f1cb24e884920a00489490900244a4ccd5938926eae44466688d2a33370f4402802eb00f2566a0c88c47476d934af234570b16388f9570506d503e36292b911088a219b2bc62c849d525cb0108ca0981903ba033ac512c3d30ca9c5a3109c5a4b14d5992c444422288866ecb2ecf019756a020502684706a29152f6cb24d356e2aec126a589295303331da22942bb199113342ccc0c1ba80b00c3a203c9c1183249d215352dbcc0c9ae50bdad9563d14d013326aaa8a8e666444caca82334e8c02a02ed100e2724612b457256d82e94a9706e9794d0cf471453c254c5851196666644422288cb68f4b36a0f1352ca406842268108d8100cf7346f14ab6f4c8a47903229444222bcb19199a2a11133ad48c3a80900c3b2181ca092821ce151bcd430c2add33cb3c5d645d4b112554ac6666444000aca93168a2f99508c4026e500624cd4300a95672eb12952eac9387361282222b4aadc11133341c22b9bbd89311ac00e04bd0d013b241022a4d13951dce29b462c8ce58b1d45d9bd3044516ead534390a4732c8d56cc887744e02a0e633018d093604e997364c3464b4eb90634eb186c8a4874c22880001292090050949242800a42400a42100a32924100509491000090800090400090200085ddd696889110d918d554d088e1005004e5da6d61c15c88152894ef06a1a60e86dd0726daa1b26e4ae88484000482000481000327426aef74400006664422ecb08334d2a805060503620f1166e86d34ce94a4b348e26c4b8136d30240800095a564778942222236634353776301401895028b6c42585a7279231a67b988b314a91a6c9a6b4acb9e1d116a59a208888d15cd4d0d146c404c05e4a4871ea81181a61a08e9171ee516c6b170ee2a2f1e1a68042400a42100a22664f6cccaa8cac84448a752af1162602a029040d18472f46c76b4c48e319738f748a34f7885538f139482108050950d7172aa88aa8a666648cd2914434d2028e254e0a466c046cb4092b8d6f033951856943791970f26f394c53ca52cd8888800021ab35840942153da99086009a329a33482e35c54bcc3a42a533dce1b9e4b09249220001210001208000cc444d63b911b131a22191a9c100928b4a3b622580343a8150598acb53a41d0db928d5cdcab4bc4d09080009040004555511de21cc558498949580d412444c22af0a6d5e922d209a6add49eda5a0e905a6284924048200012888ca70e646664ac4a4852ae02a02ed2306f2d6168e8d5294558273714b0ea5730d1946f49283aba24d4391111ab1a1a9abd300980b4108154b625b94a5ba11ad8ce432cb3d5d1ac4534c5a4b06cee6b0d37768c886ab25510c202a024864f71494e0caaf789727914c582d2752a26e84f1053301d9b2ac40a2a8a3308a0999b11010813cd202c5311bdace41ab0ca1d35ba3b5ad514c4bc243e4c0921200521080511492100012080012040012080290dc5aba999a5c132312aa9211c200d80b4bcb1d2b382d9982e41940a54d238d920c53c94c3563e4ce090200025a225e688ccc88c9d91cd598dc04c0492064932241609424e95edab11a85624ee5d972e912ae58538b4697982222656644335a4301b01568202c7634a8b3768a27a195b514ac789317b9ca39a49810840284ca2c83a138111108888023abbd4a1b06545c299398db00a9209b932cbd5cb402e5d24b44e00c52ce0a5114e1de2488899158ce9215a84404c05950a49ed848c11c0ee329c62552da5e962b2e70e99e2a709a88785a345522223344813018017562475bc29602868b8234957c431a97a613a46597c8e1249249220001210001204000cb42b561911a221a22aaacd113980980cbe32392cc024110623a48db1e451c50dcd0b5dcd2bb45bce0908000902000455cd91209dc888959910cdd40500558c40aa5ad24c8c91dca696da16c6a26b21d626ada2ce4848100012666888accb44aaa4ee48464ce028030f420aece6926c7694d84d34b197573123785136eb1392c222344c4aa91111a331a9a1a0b80a00bb41493ab52825854ab91dc8c3b521d644d18ce55ac5bcc16cb0704b2444446666ae909182402a02cee80594628ad0f473055236ac970d9529572e556ad2f341b9b325d2a922a9199b4139218a600b80a13482dc9e433dbc32d292d9a64ba50cdc460d53e1cc34e131140a852e44442222008eacacf66c874af3064b8340030483704ed2b48ad5120ce9988f6033793824f3356f492a22220000448af4d226ca54f68462c60304134806e2b6d52f912ad4d16af690a109934394151c199999111422a9183420aa4b8b1a815b84aa08294dd343d30dc5d3a11dcc3e4c60f128f538222200006846f4cad2b4e4462a216086914482e27694cf312d08c77259011851c25554927766322288483675354b1101601348292ba8156057086b23ab4c2795793ca41a96b84a799c22155cda09998444549ccd1011c10c886818c456d632568d4a1e5add262eab1e68d9e2ca38490a00290900288a48200a1272768852e4cca4448688aca6a70ee2402a02f1524ec914c06e188d04ad365518778353462b371792f594c2d2da3b94a111111b31a1a9bbb180a40c4ca81303624282e3d3918d5be4a4598a548d3615b54dcd084801425111899992558dc90c94d264da84404c05495c1ee085e251acaa516862f32194dccaade326a2a727086783a554b55453333246684cc49a601801292705ca3962375a3c9361b84a97821b4b176a98cb7b2a01241200a12924850014848014842014656219128e2c888959910ce16725f05cc060055e40b0d851a08c92e92e296d9d6e629a5c6b0d68e5c9ed29842400a42100a22c8d0b50644444ccc668aab03663202a032e8e0574d264ca8a4ac5539135079702956f86f148f9738210805094445569362224543566a57176836015017829027b48724b85ab496a93b8a317518ca3ba39c29c79c195d22c9c8889918cd5625185462a806c05926408f1a0e9c968e4961db12e861ecd316e5ed619e6a78490900290840288999accb92111111ab22519ac5a08900980b2c34923b0a01b83ca4150ca9c355bad5cc62e13453d5cf0842014265115599d9c89150d59d4628dc05404e09080a2d30dd1a96659a6a1cc6d646ae2f0c9ea2ae48865a76982422455336447918b40160192753029c5a3789672739abc4c3156841b6a5ca2ab39412222ab5449191120b1a9a1a0889a93d500a04c33b410d0aa824052cb91cc15e21de3c5bd4e35b9554b520b077753000006662288cb4f8a4e894acf2240c276205296104d14b26af3142f0d46a8138324264457977a322226563344795bb181c9501701859202b36439474692a47a6c58987ac351acb683ab8cba41d96b2d004444ccc0119d65adeca5229e1454840ce80c85301c9a69e0e518161a6915d0e2f250 []
private def s4 : State := ⟨[5122,800,3073,225,31],(readVec13 [0x5022809220908482240912088844222090a084842221090608284122088c206083021440a1050424812209084502241110860428,0x141094049024412106403101840c105402901440a14842411204900c442211104880c24211108482841220890308144091420a08,0xa40510284]),(selectMasks 0x27effdc3fffdfe2f8980 initialPairs)⟩
private def t4 := readTree 455 0x21400321200722891000c89001088801089000c88801d4a28800028400028200028400328200752920a001a09003914911000d09001108801108401109000d08801d8a491000090800090400090200090800690400ec540a001c0900391508800704800904400904800704400ea5288800088400088200088080088400388200762acaa88686690444402807642ead5240a70128486435712ed8f3182cb4d036e8739570ed539284404000953372422424355590150162c167b8a034089253c2a975c63876a9124b48b97538976a4a8901d95888891150cccea2805804a690edcc09902248d095462e5db32ae0655edf05952166a1ef258436675a111135883866657023024081b6b758a616098145b29734caa94327585829b77a49b39ca9c2a401e6eea0cde044ccc888440116d2250c488144900c18ec4c1a716e9e171a62e9dea31895a5f09f1a9048100012941000c4a5028006259599d61d20928c5110598ccc88806c154108d9cdc188a59ce0c8626d2b167056e29dea6e306b26d2b26982444555527733363365694710610028379a41354741853436a70b298ba89c692b87a9c8a26ba59a159994ccce22511090c9cc9880480456129dda501a032cd18edf1669a0ae455eb12f2166adcaa2e70c92791a63ac533322211100057684bba754362010823032158a1564cab797946c36c95b2c49760901a21282001a8100391502800702400e45422001c12002411002412001c11003a9466664444ad0ace8888ac20300e968e32615864608558651952af6d42b0d72e2d2b70f5530a4d93439b391142aab2189a00a0293e4ad41583a84d923195418ca35d8b1d43cc54a0b1bc4d25c704888cc64ac8ea2a8f0660240c240b31167128ca0d56874e3685313742eb046b536e6f6b8e728232211113bc54b0aad2119c2009830bcabc129902382b91a16358d4c2a40b4d5e549dc34ae1dd64e134d2e2b596ec4446666222000caf080152a8506424e701062d162ce936b94ad9694f2f3974480473834821080209488800625248800048400048100048400342940a00189504800625221a3529111199b04438522a8818ca1439262a8c210ba99b23c035ce504dd33c65b4d1a86435be5cd00a8a2224448ced2f6aa06c06a24f64a6210a4182942ad1276f598f52c9709945512ce8951203bab941a1992a2c88b4500a812184d58c4d6039d33b9a45b26492940a5d63ad930c532cd9b4a08888b104444a6ed4514866a02602d2e57293670084050e49634d12aeae26d54b82f1478b2d8ed34282400312a11000c49999a2a911123c34133c80a00b22954c9a84c19182c11b43d8aa558b43a54d0e3be534dd3dca0cb24e4666888c70a02802c853430a4c14860648e5152c2eb70af346eb50b2f70ce771011113e0888b848c10248599b2a0c314a82a108e2095b54c1badc51b838543a835439b450902000269691a22665dc644ca0c99890a5d8064154406de19b02a50e1ea2c8d1962f2495e8df0acd092af18f12904a08006251c4c1b5bbbcc88892a412a32a2a00c0190c8bd463604383dcbd4aa11dd4321ab55e15229cda1561635106aaaed46951084924ec4a4026028c60830ead12a8a190a9384e2774534d6e78d7595725139283ce503b26308899998001123b4295d3ca2899c018c11200c50235d2be4be3548b2ca591659cb04d076eaab312d4444448eae8a8692b083802a02ec0492e37457260a4c5894f0c797283570a6d195758f0718754244400344200722922000121000120800121000d20801d4a81400381200722a09000e08801c898b9d23b3430c891132199a2a81500ab964992ad81b01c0c0b24c53e5ad43a48e5ca5bc5365d4a32dd10c66688d13270aaa62e44026098c0b30ea448a7209544f35626cf02d4f19363968ea574d15928134361c3a223115ab9a992a280900bb65a51cc055b220611a5428b934adb98cd40e459ccd6143e4e0941000c49aaa9b453d4c80012a13232a3aa50828991884d40358ad3db4cb62c21d963a615bc51d4a6413e4c163520f2d935854c4442220006668ed0b7742e8a42261086465011408cb94f72f2b8c4d8b68212c7349342488000484000484003329dde22aad8e4d0d9915550c8890c04c0565dad560831d8820eb21067295ace9066f1a2e851e720a49e88a90793a82781111000332264ac8b596126034310620350359c4ba784c598ba7281c52717b994159969dde20c448e88d1918e6ac06514c95c6f02e019d8822418d29472490eaf1e91e6d672a0a1a704911000d09001108401109000d0a49100009080009020009080068540a001894a11000e09001208801209000d0a39972222856543446b85111014033c61a1a242095098242797c38b5ab8647a3ca58c67b79c6875b9e195d888891510ccce05c058154904d1e4c81902608d8b29e0656ea2e5951e45e2986ae1e6e48822004124444710222279728f0840b31460c2ea252c0ca42490aa54f73086c940f0693786f4d6e097812c111142508889a0348b41002cc2983a89814b8329090d059354c1a5bd3dcc1a325d4265bb423e4c0af8b4d8c450488a87906cd286402a026af096d93214a4520c8477942cf10634f68f916b52e717457402408000955ba46667b37c921226886443336790160552029384480533a265986b187c4a7a198ba971bc1a92b4bcaa8128200189502800625284400382400482200482400342a8aa44466668b022ed38e402a0882637457120a60ec4aa53518ce974cf18972e330d4652d6d53041100209252243339976616755301204412b6875a0a6290538a9951473a8635b478b1c7698b5ca48e0999954c9159d0519e0cc04814c4812622ce2595016ada9c6d8a626e85d2092a6cded31ce40239b65662483b844437655370120135294186a560b40a46b58b7a129c863c757b98c27ac4ac9982331d6626df2c888cccc4440015da9c6a55188cd8493000c58a01726ea1d1ee560922add64d2e4127842100412924880004810002292494ccd5212488d9c810a22219840c554ac9da281a04c86a4cca41d532e9d026f2a531d9a2e9d32967033324647529958546601401352a5796c360350ab9b579814a2692817a64b826a8743a88c19959cd2089a9051d94cc04821148122964ce9d882f254c652e1e486286dd9604ea51eb2e403a55774442638a4555360130168274265976085407bb48b21639ac9a172c9ab4b32a89c890123222ca911131b3463ba5280b80b2186513cad59a1102b20dbd4c5cb0c2c509ac9dc3d4c9a4a04aaa8e4866cccc8a802402c6654c26b3010ca616caae96531522e490f48f5316f590c24955951889110ccd19ca148050049ceace96582cd52408d70611ead886e62585d5a6a31de324877611194b962545103503786298ac738107b071aa56239a481b45496b46285942184088895c44456205c80e60d582d0da40ae814c84718a9ac1d5d262a61d151f1a006921834445722524388663014013652a812687076420c9979a5134b3ba88ab5563978b9c8612040004ad524344ccbbc889c11b31214b80c029a880dbc336054a4c3d149abd5be159a1232c592559b1e24e0aaaed2c9517022264ee64cc485100280b6620394ecd20a88ecb125471396f3855694530788f4677940248100013130b28a4466654d422296cec4602e0aa49356230c0704e0867450b57372eb88c92f50392f4d0693828140081230650f5652000066664422ac494e92301926a403426a0a2e8d054d178f28d137468e134f2052d11139a99a1ab322a00900bb42151cbb4c85105942ba30d49c3da409ace339c5d430911000c4a48800048400048400332a05000c4a50480062528440031266668aa44448f170f6cc2c034088cb78cc761306440b26530e34a991632e99552e2d158eb84b301111a22ba4933aa8c4009031a9a2e4459b01283a494bd258c1b0ac9454d0b3dd623db54606af4b46c50d244422208792430a41036f20240552d48ed3076a708ad4f2368694e6ecb1811115c0888d32c0ab90024a83181a0d614c032108ba512c3dd1e3604dbacd43ab1e43db1c80c66688d0aa70aaa62e440260854c0b90f2448e6a0994b37426cf02d6f15383356572d149201999a12bb423dab33089914280d83bb24b0c0951061b01961462a3d4dc0bdad525c4aca5a9d4cc12cccab4f68f46266d10444888cf002c4aa47461712580ca86a008d630f394f4313738e375887169940248800012925155128ae4acce26e8268c640260a4e80ea4936c144592d0d5830b2762f7146708f96d9693952c450b5399b4911088802a184b814314b8ad02898992b1da43cb505a0a454b5a4593e5c40eeeb0ccc8862c62a60244886a50d60a1012ecd88f4636b25502714ec3591374b28f0c2223d4292b314b321a1ac00c80a9b95b12a540522a853209bdc4c918dc1b894c5cb3d63c7134b36f1430ae2220006644c93910612c2460846eac40ca298b3174e9662b6934e0254f172035b42aa23b888931939a31a300982c14a80d240be32482bd3a5cd41311d5e1b5c953e41965ca0911000d09001108801109000d08801d4a48800048400048200048400348200752a05000e04801c8a844003824004822004824003822007529ce648889695510d219185dc05c0d95a95cac81254260924ace605dab2c4e69612285b0eef21eb2278775622224454333398a0170152ca436a3207409823425bc9186ab1689a5c6891b5476897b920888a1284444d01a45a08016614d1d44c0a5c194848682c9aa60d2de9ee60d1812ea0f2dd91f260a90079bba8337811333222110045b48a9431220512403063b1069c5ba785c698ba7578c62697c7c6a01282001894a05000c4a508800704800904400904800684eccc888a5590d1d111d6004c054691a608900d826090d1e186a56d9ead60e6d69da2329e56e58822004124a4486732cf422cea602408a85430ea2610532075138ca8f51626b68f374ead30d76c71811111a0088c25340b49002cc29a1ba8cb90032909085593549c25bd3dc49a326405e3b253c904ccc4932866eeeaea8c8e66026028452a36d810ac66112ed174432d8b29194e956b10b575932c2b3329999c44a221219399310098090ac253bb482340659a55be2cd3415c8abd615e44d5bd45cc0e85936d60c866664442220008ed0a9542eca62503064004f030096b8cf52f2b686d69524b3872193c244400312922000121000121000cca5028006254120018954447b7333325558cc467452201701263ca34b8209430475b6acb1268981ab679c7591a8698a92a9e15999cd1091a0612554cc04c1c9081289468de1901e2d262c5972ad64ea2860adcee55ade4075553a946683227441992250120647304c895a2b056849255897143617ac9bac1b38b8acb67961412001893333442555487aa659732201401594b57936228035034a8acb1968781a679cb6b172c46c8b940d155dc90894e2158c04c06190aa049a5c1d9481e1652984ef162e90e6ae30e51e7218a5a46889997719132832662429760180535101b7846c0a94987a6243658bc92573b7c2b344abc3c6a00e64e1d56e53099188ccc9094a906005004d9e5868e18225541f1d4a9ce72da8a052532dea16daa32a88460800625248280062524888006848008844008842008848006a52484003129250400312940a00189c56c95b94824a3144416633322201b059043265397c22c093823168a4b7591c5b8a77ab68c487a6ba7ca61d9989291ccca216959910cc068054814e1a522d8cd81210e3246dca9f2c655c68a60a695ee712686664222297857c155b46338401b09a72578b13a0620962c32c471598a481a7cb9c9535438a6a369c25e18cd55589c888ccd11225619405406040ace508f16900dd8d21f246daa5ee8b169dae5a92309d2a882b2a7788866653453453652253a017019108c726a028284769625c3ab49735ab19c4a7b849ac3b46ca23272ae98e19dd62118d14dc8896ac048854e6002dc2b20b229f1e551c5ace29b2c6552c5924e89191e690c66655847b94212268444633677383016a512023084936b3725075461ac789b1c9ab89b85aca7c249ab3a81250400312963315aee62580000ccc888445951c8a94500d0ca831040ef22c59f166e2971eae1a5e25a8dcc8246a8836663555596224254754640140183302a77a206989b5252b89317644b31a87c1bca9bc798b941aa9dee5ccd0cd19909509509405004945ce5a302a41a9ce4ed0b145a28969e61662f1b0ede8a268873b625756000333222111657496ca80540432ab3118024732697b58ca5c9ab76896309c718129a10880110840108a4f2d2ac7484ae4244c2c666890eeec940320b040494c6701289672ea5182f56b22d179522cb5778e50d579542d3bc1c1cb088a13a13312942a980901c20c8b4bb403c83c355e13d29e4a4295d1ae1dd4da63262cf0eeeaaa88d664c46aeac886ac33002a024640428f116e880ad29473430ead1536d58730d375855733c2108020948880062524840031295ddf1996226a488490dd0d90d0e21004c14964a29d9881e021a61ed2872d5d8c712a6d46ea70c6caaa72a09b8775658624566333222454570150149386a3720785037b9b24abc1986519b64a871c39a2ca2c9c19ccdad725c40000cc4448959d8921ea9a950084c408d08d01c516e1b29e5a61ece254b16244270a784a08006251bc3b33554988892a12a32a2a00a81b90c8d24305bd0534b9b2a41de3925929cc655c4e15c14b4d0f17730692940006662244cb230e0b2c04c627560426c84b1748f3898b1734eb984e0e851c2aa94ccb4231ba9a1122a2b00a80a190c55b9302c83e5cb925190c35ab53c1b3dd49d41c6490888eeed0c904cc6486aa485162ad002922e64eca158b68018eb00a5302d567276359713559072c757442488800625242001894941000c49b331ac3bbcd08893242a2b23b2500b019100ba45ad4b3b82ccabb251e459245c995654de41e0dc152d20a4accecf448468c68c48ae94e02802a6372f12118aea0d54ac84763319924770f597271744759343bbccb44312a1aa19212a42a500a80c988363d1483c43c94b92e25b1d4231d0ade55e195d31c64d06aead4e64c4444ee888a6b46c2e026033300496e8c0a4a54904b570386d26d378ed4f917174938b3c3b42cccca9109118b9a1b21c223500982c3ac9263e0144b0494149c0bd5ab0dd263a0b55a9de555b500921000c4b3bd2d4ccc4110921ba1a1b21c3200e02912c944bd043cb05443da1bb0de29d8a362d0e3c9dd355ad00b6f2450d066664a48c8c491402402eb22e78ca06ecc04747656950b2e8b74ed034a9593309282490a0011088011084010ca492c59ab335493ca109130b222199c3a80b82c1012631a30411d13251c60add3c8d3ce5b8cde2c9e3c5cd2d410e70f2d36c444c4666888aab52039831140486e8b416a8125254330d96ed6e334e46ccb47891693845cbb4c663b1999991108880033a53252caa1e1089a0604091c1b64d5c3aac5d3b3d4b6149584884f134aa66e94ca44444f0886ccca6e80260290205972840acd3464a551396ef2374a74f193686f150d94045aa3de6463a8000222111088abd29d39d3491830a109a00a164c02e4d5c3b345d3abdacc24b00c90d1084400884200845d111955d4ac88889251e4da14ee08054059cc0b292ad8116116f096461ea70c618c6e9e660b29aa4e88421004127066c884b847544442294acf356b64c803410ef065822c13678e095674b2c49712d16a792c8372ea48f150259b45667c378313361622244487587a01405a32038269260434368ab8c157ab91795ca71cb957b869a2a6212dd3224de4000088844ccd1ead59d686049418c9056cce081c131aae1e5ad25ea32ea580a46a684911000d09001108401109000d0a490800625250400312a05000c4ab342bc994932220a238b999c1100d03438215be1a6311581a51448add360c2bd4e5ad5c8c2bd4ce1d1046664aaad35088888eeb06c02c024e4082ee6a8074752a8773442d191952f7530c4d96f130b2c5354cc9113b3aba2b229c2992980b809a083955c64d11404bcd29b40da61a33dc5e3529c26325cce1332af4ccc70686cc8aa8704448602602eb0ed8b204b2c4c1474c99562eb0628f1597036959252573c23222b5ddc9c1199b352a93b922b80a00930c1cc301ba5b855a62964abd1c25b14d48c613d4c1dd2d00941000c4a81400312acd0af2872c44244e2e8890660280d0ea0566e858c67408545036b94d230af5396b5730f6739734123a32bc1434999dbab2200900ac19498db859a420544a2bc55934d328e1b3c94d5ac62471126f7714f20006664442228eaceb48608a02642a74301650498d570f2f0d720d2f4c98324328210802094333666962c8212236a555343945c84013071720258ab5ab3740659231a7c9b88416caba899b82a4c94a6122200189490800625282001895028006253a3bb231ca9909998bb9412a8090342c81c2bd1303aabb5d20a4d1e45c58a14d324d61259cdb4c04cccaa48f10e28d2c660240a6a640950d6700ca8b10ce95225978f6329459374e9479142aaa919241330a24a99bc009030ba1524c299b02902931cc50e23d8a1c3cc34d3d5c5d3c70e9314f77084442220006668eac8b522eca4026043366b450698d74f12f09524c9162c612612822aaa44cb391112c199ab32a200a98a418815341902b360153adc254bb2543dcb8d4be414e5cb0cc48672a8eab0a6cc7044468f00260e32d42af2c408ca40776479631294916f3918ea5571359302488800684800884400884800685242001894941000c4a50280062715b256e520928c5110598ccc88806c165010c994e5f08b024e0c5a292dd64716e29deada321e9a9f288766624a47332885a56644330120155205386948a633604838c91b72a7c91b571a298ba979c496159994ccce2191109189cc98804c06496129dc66c1a302cd12f0968e5ca7055eaded226e9ea3260790c9b6cc653333222111000576845aab16432291a30802183805b4c67a9794b536c4572572b9109e2a11d4da5d960465110ccc8895e005c184980490cd4108a52e28d62e9b1e5eea3255a2e90edf272a784a19995565e9d0444989110ccd9e0058d64a24500114da8c215291a8a1f2e5eea4b231caae46f0ad678567584929a2226644433387501501738102364c0723264aa48a9b72795ab65ab689958c9a3940e2199aa911509495194cd52404c05ca441ea19c228ee59259708c662d170a9eaca24f1cada5042200412d8b8d76f72e0000044422288aecd2f50695582a60505020588836100b66cf592f26d68d2eb44872522b4c244400312921000c4abbbb332c44d4910921ba1b21a1c4200d82952c9463b3103c0434c3209d5abe1e0a54da8dd498d954e520d696cf2e178000066222448ced0af54c268a04663056049030098ad6f52d2b4e6e9252a79225302aabc419ba4919992b121292bc880900c233c1ce35202981c4bc95d20c3b2b5a5650cdb655cd5cd09209005894921100589485000884800884400884200885249100169080169020166599a6a4889d9d5d15914e14c94e405c04e01caae27188a025e589710c6ae0c59f12d452b0f22d292e68848400b48100b22ec8ad4aa44444f26676890ea02a0d02825146058a07345049752eacf4d316b6d4f2e8318736730240805898695a4836722219445333785560130641202ba47093392a7b4c1a95b8678ac6516b898452ba97c9c1155a1d1a6488861cce5511625a805418c480a44f09590c1e6ad1629ad31e1d6e8a469e1b22cdcea7842400442200442100432e4f32726d89108448aca68b42ad002e02a6411850d40e67138e6c956312b6d3514824f6ad5685357402108020922277655683966922373445788a613890170143506a2b340254278b2998b16ac571a9bc8bcac43b96a5ca833326acd670ccc8884451551d9edf2992014681040eca04a3154a1a0ed1d82ea55db0ee9a691c891e65aaa066caaa7a2555358366345322754719abb84601501892087694b06728ca5a634bc897c1ab354197c3c426892bb0124850008848008842008655552a8e1e48a088d54d1a1da25ee458060050ce8ad710296016e8aca1db2492a46add98671259cf31ae98424004421004226474ecb2a82cc24488866eeeb40260af1240c858900727368e83530cb22b6d50a54cf5905597302108020995a84c3332211364872279748761401a057635012892b05393c2a274b869a54a89b4c67a16b83b59e114e225a95c5e4ccca09911a115a580601448c8068f09c0e90e1e91ae91671e06f255f16992e66ca7848440162521400221200221100219633a8b588a64179333444252857685901a06122014394703223cb4a38c765ba9517c6b7b8a965c979cba610900110880108a4a3baaacb32b39991122ba28c80a80a411c309d101a285b94d3cd0dc25cbd32b5cc19b465144c0926f4accb30caa666504c8d6e2ae8e02c0284472b0764192c175366d502a8f38e308af950717956540003 []
private def s3 : State := ⟨[1060,5122,800,3073,225,31],(readVec13 [0x82841220890308142841410a0450124412109044812241110884441214109084442120c10508223081820a2050824812208a0448,0xa40510284141094049024412106403101840c105402901440a14842411204900c442211104880c242111084]),(selectMasks 0x27effd83fffdbc2f8980 initialPairs)⟩
private def t3 := readTree 857 0x448800644800844800665144000142000142001994905000c4a4911000d09001108801108401109000d4a4922000121000120800120400121000d4a814003129422001c12002411002412001a14aaae4844848872d22226e500240ae82d1837218a80b45352f7346d90d06854f7152c766f570d66b3c32bb111122a21999d4380b80a9261a4b1813204491d955c0bcae355c0aa3c8bc532cdc3d5c9104400824cd4d1909119cde5ae0e0840c40952df22d4624d0851eb255830aada281e5c18d62629ad70a6586733442689978a555713220170486059c3422b539504aa38ab1763916378a9b2bc4185c269ab9815dd69b188a091150f20d9a50c805404d5e0adb2642948a41910ef2859e0e06b2d0722d6a5ce2e92e80482000481000226ccc6a893336eeee05804a8ad30c8621626502f354caf8d33428f6ac487917480a58619675018b65050950240800094a080062540a0018956685793299a4a414471733382201506b804b2733ac692603aa38195b2c61ca75b485a7928c4b59c6a208ccc9555ee61111119960dc07005888105d8d500e8dad50eea485e31e2ada6a61e1b269e616588a57a2893791333222111000574674a256431201240303b21815c6ba879789b53697c956c809cb9c1250400312a05000c4a508800704800904400904800684d8cc8889d610d250526a2804815c4d1ee98810d422491965a29f16de45b2ce069625b29d322e60822004126c66849288ec22a57440240ce2602f1470a069348c864cb536f142caf330574b3904eb11c13332a9922b3a0a33c1980902989023d449cc35a02d5ad58c314bcd58ba4145ad1bda649c80e8c864c4b06ae86aa23644680260f2cd4b8224520901184e528d0af742b75930ec7493747753303334545d4bbba922c421992b12c80998a10d03c31bc3034843d82a148de54dd2a112d4e1e25ba5e4f0a05000c4a634899232444727a666535a20120135147a67590420c594b6abc816392a85b37c897bc8629b89809a69955551285d858cc04810cd081e19ce2a5640d15b1c6a0ae46a589e2eb16dca2e62823276665b352553476434012013812a547a9082b09b6268b9a167447853c4c789ca5bc98e10880110840108a4924400024100024080019492484448ccf110e66aa2a4c246602609530b5048a6165004c6e53628ed50d8f7482f792a334b795933819992223293badaa34009009a902bcc1dc01ad323e5bcc0a5134d40ba0e54d364c11d4c60ccace69044d4828eca66024108a56914b2660ec40792c63694ef2431434ecb039528b537204199a133bba42d29899100c0212b02db9929249b864d9bd58b424c350da0cd64942d34b5c802703752c6f44e44442220068b210d1284e82b605828636426b90c0d4b26eb70f341356c6ed92c29b3196c823286022211100345348a1942501ab06412327006c598ab76b5c598736bc97a37ac960d1119889490d5518c04c0595ca94499e019d081aca26e90df2a462e2561ce6966ea1848200048100022b5490d1332ef2227046cc4852e0300a6a2036f08d8152930f4d24af56f8566848cb1649567878d382408000975bc8b37a98100003331112257a46b4a395402930104592731815c6ab789786ca26b8a7c62509129e19199f30c9e508ccc445a214949ea005c129964e8462025b00f29ec92d64df2950ae54a11eeea0da6e8846c6aaaf4f1054444ca8ca8674a31402a02ec40516d39206e68b10752f788b483129634d298574cf27442bab3d444c92112a1ba329aa380d80d11b5164b9302c0454c4aa45b3a18e4b1ab8da5961c9d4b084200825222001894922000121000120400121000d0a81400312a09000c4a508800624de0e5554959110599860cc0540a4ada90e5d300d429514c5e26ad8a06dca4e9f2e22da9f24b2604752353332444665550130128206ab568b083793434a974162815c96791a72579a689b8c2d4614cd8b1a888844410c268a14a9c521c24804e58525a1cf14e115a9e72d9286ddd963022228011118a5935620049a4735c13612cb045212b7a05b6a9387907386b96780a6358c09015695ddc91d0999190d54e8c05806509d2094602f15241d8ceae49a330c6e69ade88e62ea32a5848100012f6a7178f2502000066622244af48d0944ea80c26020864472302b8d56f12f37946cb3538d0a12553c250400312a05000c4a824003126666888cb4cf6d2b030844402c0f6a47319064127804934978a2cf52334d6af18f49516aa492c121133444218a98b9b00b0229a902cbb9350145b54118cda2bd38a3598d4be4c3cc5c40caaa46ec85308894ee66a024032c652956ea10ea8a072959042d6e2d31750254f28cd171c2aa94cd4bba31a431a1122a480b00c190855c2943aca863baa5990b454a51b5b3e5ce519c5ca06c6aab3324ef64450710ea8c87742c02e0366805130caa472c0af8a98d62e547437314c99499705395482488800625248800048400048200048400342a05000c4a50480062528440031266668aa44448f170f6cc2c0340a8c978cca61126460b8472f034a990392e95752e2d156f1853302ba919199ba24340b2809822b13c24a9505a984121c54b58a3e0b9dab350c3ce4c14d64612af0a66c54d244422208773430a4802f003241872c48cb1476e708ad4f3638548e6ecb1811112c0888d3b453390024b829818d1a12c023108aa2135e3c9d4304dbacd43ab59c358e480c66688d13270aaa62e4402608e4c0b30ea448a720975935626cf02d4f1936259574eb14920265554b224729664175153340120647297395ab30c5205b658b169ac717c4831c2798a8b3a83960ddd62109990d9954c04804dd0a192545c2add820d9e6890ef2d68a5946a3214aae618482000129333312229a3bc0aad6541119ca00a03c5c02b9d1148321b23b1c0c95ae20d4bade5589cd4e15e34e14aca8ec71690226aee44b20280c66290252f4580a616e4cb314ce9651392ad0959364779204b62bad5b4911088800199bb42305283d2918c00bc11d8cc1b922b4b22cd0a5bd3625994d9ca0941000c4aa4bb432a53c9999c3411122aa300a00c1081e146141cd2831d2a5d0bae4b53c4a5e3de53db1cd14f08e9524c4ae6cc6886b06446a02a028c300d69314084514ee472e316aca78d734af395312572824910000904000452585b97322364111a35559622701b04384c1265180a5220b4b596c437a88796ca698ab739c6ac79a2121ce5495a099991d0d5404c0611c8189526cea1541d94528e6e48c629e84926f18e32a3846914aa6eed2d68cb0a4840280246c736f2a540b0ee0aca50f426937931583136494d8d71c1b343aa9219a331809009aa29024ab0bc032cb9b4dd123c6364d38d5d14a3dc3f090400025ada15511dc44498c9cd18d18050160a1406a605e992415e9d08f2258d2ac8dae4a9f24cb2e508b3749827a00003331122247a5675a3b94501c301432219a824c6ab8797846c16ba8697092196124400024200024200199502800625282400312a11000c4d2c5bdbcd8ca999991110328509231c911c084581dd3dac25338ca530cabc432e621aca64808af508a464706c2c02a08ec64072ccf35712184a5502f68b2314769702834a6e59083bbcc92aa218a98b18090219b13ac5b4c04ba84a4218ad1435d0b6248e5a955b4a3c310e2cf094c844422200a74b28050a4602f60a34324c2967530ce70ce93577986c4e81101b3143c2a9199baa221b300980aa11528a2358532b041bcabd459664dba5438ce4b9dcd470accaf55310442462e6868c6880260b24eb2490f604d2c1510c62ead5368336f42657790f5892c2490a0011088011084010ca49220001208001204000ca49414002412002411002193233557574542b2262446313012079754a13988b03403a52b6cb8794a962ba8a871561bc698c9a9c20900120880108a93ab3b1931a2241d2aa809809495d24ad4205a9a8326320dd3bd409198bb4c15bc4d364c81044008248888ee04444dc251e10816528c0d85db0a541588485416ade610da432122dceaa2dd32c5a4822225557956833b731924401508466039124a4802c72535b396178a7b89acac531a6b47a4b94195189ddccccd52165308895298050056e1f0e099c2258cc31d468b1ee9a4551a46ea32e8a52ea67048200048100022c6cc8aaa72551444e422ca88726a026104ce05522a980c464cb58b4309339166f56f930368f8778d4024080009a777a9484b355511167a62223337a01224a498153012057337c0597c6a49b8a89bc65c8418c62b6b8a21249282800482400482200432b088444466c8ab2326eece02a15883934ce45208610e4ab6c390a9433156d16ed476f268732841200241100211326655557479414686015032322a4876a0b965065956431c89127a8871b43a847793882088010493112199a23aa8abb318090249895ac3b502c12031cd4b0a39d42b5cc38e52cbc2e544513312954eef10ca2ca8ca06a0788254f97341692e13510c62984b4a4762cd07458ea825182333295bc2c494999abb2ba200950ab994984b0051b42343c8b2e21c50dc93e589545e25624a0b4768c89056a332cccce44666a02a08f530124c64c0686f8d57522e4a30af3782914b97050f93049c3333bb9ae29a444229b1592809109a48b83c0305439543662da48e1d4e5295d5a4e5a3a5b4c084400884200845248200048100022c6ad6f288a844422292f324eacc4038068a70255236130c8c16564b956ef2719556e6b0f394b090d4024080009858456677782111364322247601a05393581b291260870b62a649ab546583a7a9c14ca9837b961125cd56a88c88a48445cd8da15804c11e5e0098458d412a2966d672e19b216ceae4b12df09e9268421004129248800048100022eb08f32d645466222688892b24c40240eceb82d4903341040927646af4d70d056b958e636a91507340240800095444566999a77713283626429018057531079a8467049496b9a2538b21ba8c125a28cb733c6961d621a59152a0444c9dcc998909c064168d4406d1f1a8e1101aa0b21e6cd68a616e4af325d0e9a684902000251124ce4e5e15495589989d08c048065ea2559d850292500eceac5e4896a2d9e0f2f299622f258557469884223226366a4535018013473592ba6702588092b5b8a473961ab41b976a27c98e12492200012080008a496155e291d11998d050d454888c06c19cc9d3096a498150129a0c61ee72a461eac62f0e662f298a702292446a7857785122330170465360ab12433c02a2499b9a7165883c48197bac85756b8c0a489119ea15de14488cc05c12d4d82ac490cf00a89266e69c59621a5ee84f1321595ae3088895533343224637655a26301301b984b7a25782058309521acb676741ab96147a9ab28b99412080004caa4b3343bd4bbc18899112a4280c031d92538d091304b83b5ca8dd1c24ac6542a65ce29a1934c114b532ac448e6cee6aa6884c47002802d6620e58b68e1445539078b14c8ec62f914b36936b371342482000137438f99390f24444222200666ec9074b24ac40c284062c618b0f29140a9750e8f135720f72b7302bbc2b424c88893b119a22380b9ac11b2c0d0009cba255ccb94562b5ac53d3594e13125c7090cef3332550644468886a6ac62403602ac8f25948ac04d2c0f1071824974a7037553796f44eb9382488800684800884400884800685248800048400048200048400342a05000c4a50880070480090440090480068595690d10e1cc8888662451d005814e4e4b116c8114c2250985e1a716ef05da0ea861e5ab2df2ea7082200412444471622226e128f0840b294610c2ed852a0ac4242a0b56f3086c721708990e7578e962d2411112aabcab419db98c92200a8423b01c89252401613a9ad9cb0bc538b44dd65d29e352525ca090d115555c888da589ca0561a005c0e252ca28532415080915a2864dedb246ce98de6b2eb1e996683444565225243377463014013852972861706a420b538b6a439c791a86ab59c97aa988a12080004aaac2333539a3d909134432219cb3b80b4a9a15165c0206299a905835cb8d243d0cc5c8d3de461559ad20941000c4a81400312acd0af265334948288e2e66704402a0d6500964e6794d24c0755122b658c350eb698b4f3189738d3c12b311999ccbba222331c4a80903ca895238b585a34c841b8c6129d5a52c63453ac1525cd491144f25132f666664442220008eace34408ca604a27952028a7098d750f2f16946d3704cf92813021100209492440002410001149249599948a1110e4d20d09554804c0615e50655b02e991808dcb1d6269a0ae8e4eb05e69f229ee5848ac36c866aee6472c048162a6306f13640f86136e8e4c388b0b34d524ca8c330b510c31b111242bb288809023c191b0a2d4b83204134ac9c3dd6350a52cc1a3ad4dbe069714468eccd02eaaa02406e864d92ab5300ce084d4835046f32c3685750b62b36f9101111300888c5428b290024b21bc1ba0dc93802a108855029cc34d433aacb41dbdb2dd1c60accce68488d03092aa660260ea4840944a346e0c92f173162cb5943056f7270772ad6f1811111a1acaa3332bad3919b80a00cdc24ad311c1b012811b3e58d4b38cde38a645423ac4dc90a6cee55e08ca14088844400d901a28c6589046ac15ac8c9c171262adcc11d261cd72469eb248344467225243154630130ba6572a5286870764206b9b51438cc9181b95a3978ca8212080004ad524344ccbbc889c11b31214b80b02992880dbc236054a4c3d492b9dbe159a1232c5a35d1e54c0e979166f53020000666222448f4ad6b46128a0526026a924e63098d56f12f0d944d7158c4922534248200013738ac54e0af6666644442200ed08e34a72ca690592256606510e348b2c8f4a096cf35960320d303d1b4cbdb100001999108bb22b251854c205918109d8a4943c2d3132c4b8ad358ac3ce0c70911000c4a48800048400048400332a05000c4a82400312c88990e66674b4b1548d2844403002a4c14768e45208668556a2f90d72d7302eb58330f6b2f39340988aa3bbbaa3131c42481202b418833cc58d280bbc35a4961c2d141e5a495651323dcc60ab2aef068e86cc8c84aa52402c024e870846a30196a940ec57346d91583712d8f31356f752442b44ac915321bbb9aa9a2191b200b00d95083e12ca484113ce31ae233dd51adc4c8c35bd2455cd07072b288976c48cc46664a484830028032aed2d6e758a0680736e50a2f58c84b35150378cf114b38249249214002212002211002210802214924956251999ece6d49c886a9910ccd9d005821494acea10814c329970daad05e61e46a2e462f1deb2492f12a0a7086cab68b7333222111000674961a8524342315306012c4706c7b9a85983a596b7a8972538509c2331e8a24de44ccc8884440015d1a128d550e4806880c0d2860571aea1e5e5ae09a5f1c996c246e7069a74485b262558549742233346014017a305c71270a339542b24b9786ca6819bc8cb956bc85a2c9e22161994d929c511221cdee494dd4c0701a54811ca1eae10a01b152cc6528c68a6f2d4daa4c71caa6e88367738959472221266555444873650170321802c4652b744a0829481c3b97a796cb319a6b5a8c6ab3a212abdcc1d23b2888a1c41b31111bcc00d82a4880b143142e16053529be4d25c39c525cd1dbadcb92615107328aa648c510aaa6e84f44e0240c62e2118b8a125530ad702d2f0694e94c78931775892d52821200221100221080219491910d4d4ca984889dde64d22ad96004c15a080a1df25ed1500e691b06e0ec5a9d62568eea4499f292888a5cbbcbb10000441112275473623a46a8307941032b20b18175698254a78965976c2450915962569a2c7224000151444489d91cd20e95dacc1c9440e88b04205d26ac9a9162532da259d4270660422004421004228ce4f130960aa5c889ccd119d9d4454ad005c061a2486cd1030e00f2a8dea60ad5969e5b26d51966aca1b2a857746a9355535231275482991198015063432031b7c4c7a80a5971a4b76a86b2a698b4c8392b969c108401049a223b4d3151910923baaaa4219b2889b80a03549612c38a862302cdcc24dbd4631d33c5d8e4dd411bd5ad50924accc894e96f04244d32668caacea26e02c15644059134720d6b88708d02af572f631358742912b876f94c22aabbba5491112b999aa32a3480a00c318c151b9812d05b9492b50c24da64dc535cd65bb541cc06e774f526c000044422888ecaf70a8946e4c60a4502072830100eb2762d39744b6ed522a972c3342bbd533123a88c1b11b12224bab3880d029c1180a5d65cba2052bc4de2bc19614ac4b0d5cde31e4cf0ed09333284442462e6a6ac6aad402608f0e924b8f80512c12504702f568ca2d56834b0779556d34249090011088011084010ca48884aeef6b726c6627434d31844acc402a0971006d34ec7896560e8f82a4f2a37358334b0784d5077194c2d2ab1b999322222439b31112d400b009cc882413b24291281ddc38d1b2e55c3d3ce5ca3d34dacd066670d10cc8e4424a34a92b6e8a80260cb0f204b553046d741066a3396882cf3436858f74590f7382110022108021148dd98d526208884449d1d551af1640600e59280729ed481a19d0a2ace72261c91d4eac656f1caea704555468b6931112523335767015042782491c3830a560b63656497aa9847a9ca712892ba90151115a6a62c8489cdd98d0e200641688e980acdd881251e6e26d46a05ed4c615daa09eb1248421004128cc8eaeb45044444cee666ca8264e02c02b3280430f67009556e76d570b8958eb11238a6572d3493c24649b55c3b2333139197226864c73601b05875403c29a280456952b71b8ca41a6891973ac96b2a84a025658cd099e2050d54e88899c04c1d06d5a61c960224880dd8d691dab16d2706e2eb0ed264049214002211002210802194923767588b8a859991c2737444663936018057250ca4744907867a8989bc3125aa1bc316a522b6c43b2ca41f21f2698218ccccc888444001916069e4990c0944c9000508e1b15eea25d6e96ada25e6f26b2607763259a6b9444447752233351301201a8ca048b72407b367a465628c9a59b8b1569532c879c39a22e4db25605800000cc88844568d1ed28e59501c8c832c449142171eae1a5f14da6a20ddaca44a68472b6669a2573733989a552442810120693b403ca9590b643865c28c41ab7178c8a1b2793a5b5c9c1088011084010892d2e5191cba088baaaa22411c1d880e034d1348c228a05a982e21d3cc15c33c95d633b9cc5d3db4f084200824c8895551509844509e259e6e4e484c0680da6114662ad82c901d5b25f18a2aedf0deb172c6a1e10e80492aeccd111336226ae6444a8eb6a2860324c74e50218184c13150d32a6f629949166f4a996f74874d442b219caa310bbbb441122258b00a02b0ab983e4449033a59965c48b2d3cd4654dad9a119549092428004424004422004329256995c77723a242212616444333875c0170568202436948b9336074a81c5b7a97ac6951ba2c88cab9b5a621a25b1f15112ac9e08ccd5569005418865c2ce58d022962f1328725ec9909a5e06328548c90e60386655549b381112324447637c8701305879601baa45c6b6c058c723a9b9a82b3b27c9a41722949c22e6d8e5631880000cc8884455a8d1e128e4550084c982f04116a171eae1a59cd629e6adc0ca70670424004422004226e6cb6b514ee2224ac48890cb1550028865324e340028187534af4af972d0cf678d930b6d8485073c21100209492c6665577aa99911436432226467c01225384391090b2506a8b59a684c73ab7a454781bc7c823b59c0e64c95a15adda1ccc88911d80491604dd6428e8b026130829c58d6a25ad145ae46dea32640bb9ca97a2b0000033111226768471a56b3950833108b22178864a75374524697ab543092592259996e1e9e4444988ccd119e404cd4a109605d00c2d9118269aea5c961eb166e2a068cb2e48555444337a93323526425257710120198a68937a6b4053034a75697bca1922cb168697c8c49412344532cc9190911323aaa9c3509c200b0498db811bbaad5c4c055e3160c21bd633ca25d6291a5ce50133288868a704a6648c484a4a2602402cf6ed0630d341361290e54ac6f70b7477430eb8d39528248280122524850008848008844008842008848012a65259cde0a62c889858ccd51611a952100641d94409590eea49481ee4e329e491db2ac6ae1306318eab0ea042200442100422888a6ced4f2e4e846aa48c955023260280271240ec62b788cc075188f6705432c556f0ab1356f38b4021080209384a9a76b566623325544271b859301a01495206b3859047469b7c26ca738123aba81b7c56389749e12452c31321b3308cabaa39910c3bd980adc25190308ba9e035b48135645a4bcaa64654149bad1c9650176d1436a22200044888caf06f67452a0c624084602830512d17522af50c0f2b58ea928d1c2492974a4a4c73110c88676ce4a270ef4ac803202d4e41068e6c084e91478b035932d976338a57930b54575021080209883b56668777485422536331740182193a52b069120c866450c34879bac9b51ba937ba449a9431aea299660ccc444001551a4de189f02951c408d44c104a94c4a1af2251ea592a5da2d4e652e60490a00110900110880110900250e5b958130cb6088800222199bb4d5d4299d13aa10c05a046098a0443b4950b2cd102d5b4bba9e4b250084400826a0d5d5929a1858ccc88912261d9406815c648c190e4ac2912ca2a05d69a6dd0721a55ece5f0a60888775558a564764322353519a601501732248917920c850b72a3c8a6b5bc6946b193b4a4ac96122880001292492492492440002420002410002408002146666954ad2c45110c42226a892d20320f0b70e22969006c0745952d894b6f592f64cb72f82b85085874841b1a3112aabbbcca943121980a0094384d3b1ca381a9e5bad35a0c2e10d4d8b46541254b2e5cc090800090400090200064d1ceda4a45904444ccc00089da140291d50630e01acc486920ddaeb25a549296dea58a5f02e4ae7048200048100022f384eb11614b2000066622244aee8ca9506480c278268404112e2b8cf51731356d34f6b66ca3936340240800096bb58956928100003331112256a747b4a3c5402130104b22631815c7ab6896879a2798a9573b09caa0125455b9c32744233311158862627a01b0485893711680a5c03c4742c7a93b6a642b9629b7a697358aa0121a96a488d044d9599d5ca49406410e05e049a9ec1881a9e90972e50e16e9a69522e4f1cf22585558b9ab7746396b34224546012218341709852875050c7c543b8962a6b71a9ab36bc933ac94124908000904000902000672485841ed1accccc88884401da142a91d90de0b144ca0084e05ed52a595242d6e5e9a42d30e6c670482000481000232a8cb510d322224e64c6870c0260a4e4922f0f61530815315526ad6d96a6cb4f76838465792824080009aa78539ba20000333221175646c4a375740123024ab103289769a825b689165898751c09b1940d5d2d229ec8889599910cd5c5406806158c08599101c8c91dd16e272aace2725d46aead8a27260496de9aa220a484448d918d0d0de591c06c14a0a0531a8642e01689f0e515f2da8d510da69c5edb24a329048100012a66accef0822246c4886e6d40260b052b02e938806e16c94874cb0536d74af358503752597285324365643800022221108b3cb1c90d45881839a310260a11bdb63cdd42ca952d34dbe3a945acc08cd955629c8cd0889959ad51d165e04404c069930a2d85008e9c14cd929e62cb16df26246e0a9da6e326987887339248111537753422347a01406596181a27a0b89203ca935874ab643625b948a9c525b69812491000090800090400065463450be5bc91111088899980322d9d3b0212a0b018ca018940b62c3d5cbcdc602c55b4bae5c854e0caa504674e888692cd24a6026032d0e0974ca440a6b2489358c36f043086314f737470f92024200024100011855666774411126324637346014052825017a8190577964ab4b9823634ab938b9ac3ca72cb9412080004aaab33444dc90999239321214200902cbb9c9dc3b302c0432c2965a09d38d4da0bdd6651a54e4c0d7712ad304000066644422ad4e8ec94786a8024604962206504b8f56d12d0f2a2f30caf6139530248cd8d525e0a08888994cd11299626444805405d9c0a68c51300de52e0da065696a32e6af21959cab2deeaa0760ab468751111000022467a4913963a8285312c01b21084bc706974a598a45ba967745c628529a15558999a9dcd9c89490d50c625005405d0ca9ee4a72015809ed92286e4dc6ea15aa120e6ea5226833a59966c7b24215337744a51a4201b86986582073207236057a3c4b1925914bc47ac8b9b2496a9c1249248800048400048100032eb0b56f99304444422220006ae8c01472a85282ca024a862504b6d50f92f0c774d174f7260327538242000240800115444527982333356422278501201768103b84a23049793869b56a459a7bc61ca568c23a7b9212040004a2222a9c43b919993212b112b00a80bb48c1dc24b852402bc9935cd1e42bdd30ae15649b565cb0c888b6ee6a67468ccc4a488ac20280304e4072ed65408f370e6912c36b4b635137527126d0593043cd5a50c4088880001123ac2339b11d23ca988303e104d21440bdd4e12d4324b3ada590a84adcd09d5645e6e80000088884515e5a8d84e915d0c0a0970416d041c16da69f226985ae619230a63126055548864233325652642860170146243b36b5a0958a87852a371b49c19779cac7969ab8c132aa53c5391999aa331112aa34b80a00cb418195b59902c4d15628d33ca42548dbb8d244db43e4d0e9524f140000066644428f2ac4b426862a0d0764090240e098d34f711934d5362cf33691c24924910000908000904000652666dd0db29c88884444000cd9e14c2918109a062404a70c4a099d6e9325e94ef16f1a9cd5c66ae784840004820002308af0a8c6c6666aee44488ca028030e5406c4f2520e695946ca372eb1629322ad57318918528241000094e738ed1234c222244400066ce8a095131882b64e04982640e2d6af51930744af572c0ac73072c1a1b2a4bb28a999c11234480a03ac28902d1d9501aa5bc9c0d5cb5bb20bcc2344e156146146668f2d28aaaa6ee2226c68c40460534300ac2ea2a073196946f9450973658d0d68f14eb523302caa131ba199b9a92aa2534908b180a40dbc16188285042e594cad358a394e35d3539ce33d1c55ce0a99d60ccddc444c991890909e8a4050168d9604a586c218e71dccadaa7152922532166df2e0eea6876659996111327324242640120573758914b710a6989a6b2a876b53a849423bab843c58c1191ec9a9544460d110d4c8de8ca00541a2a5c068905d4130ad5d0dadca6326ce18ab2596a2e26e7049249248400048200048100032924f086e44ccc6930222caeaa4403208e6742b6a245612c0c51930e957690eb2719492f566ad0d9304b8ca9b5dc11111088821d48b2c21040cb950800a931a4c33ac3a1cbd9d32629bbb2c40ccace69084d4828eca6602c104aa40914a726e0c897523394f2431434ecb0265389597182c5129b4213522232a9980980ab91025b2be1c85221d3c52b3cd348c5c09dabc9424e5c6044c4866a888cec8cb1107564028036b8e122f04670048546d7482b271574acf39356f0b8b328241000240800115854967739b323313815222447017068564032b5a2c05948627819b7aa86919a3bc14ca739c69812040004a32242bab944911133a199b2db00998b2388165201cda15104e348d2c5ab3e44dd2d3e41ac4dcc08aaa8d3053144244e26ecc6a714e032096e6c0550f8d60a4a535122915628779262e92d6f8558b382490400090200046e825d9e72a30cccc88884401d15c6986190d4882c4c10090dd965eea61416de6a05b0ace31a5848100012accb2906ee22248c48e66c0260a5124b036f3812c6614f48cb156c748f193483650597183c9d435d4b800019999108bcaa39531432280a9894180832bb23cdd4a40a5cbd460d845b481110ea6b4ce44c4cc66672494b342c02a02ec490d5863007148064b342b6e5928f74b70f6d928e933c249080009040004699eaf2025e5888884444ccc01d14ce9a245094472cf1080b12196a2dded94296a25ee58c242a60482000134b372750f0a222244466600ec96d4a5032c20e466c401862eb3694f08a08f317596a5319202c32b239d4109130b22219bd00982c944a813db220411dcc3c8adbd0b51dac3539e21564c806eee648888aacacce666444ea25116c02a0315528d9670c0d8e908b2f27718b6392d742a65357950544249242000241000114a28ce5d51116d9998cc4c889004816a2f0192ce989c0d11ca29c5625c6a6d457226c9da6572502222b1111658357200497a60385a136423804521b445a96379a8765b7980b73b1084164e60d19d915c5cc4c8998050161e8901ef0e48a0259a9646116c4a2c70e9e52e8e1b23048200012866690ad16cccaceee4446a8028034f0520d44e64e07079535282b6834aa30d72e92d12520223a4b34c90889c39a912a3c00a03419bad0d940906248314abcb5d3c2dd3239dd6411e5480f32f4a88ad10462226c484eae0280a72506116c330c12894cf36eb47484a58af16356c797243cad99c132088c2aaad211195009834ba4348922b885ac15a1d43b1ca5b54e39dd5613c64c909249249220001208001204000ca491192248cccd6aa154e5910888054061e6d6b11c88250c0cab245a2dd6a85a1f245ad9e172cef2682222b81111c06a16720039a398455b17024b036211b040749866987a9574668a57b8c58c08889804445eee4dd880125ea00d568e048d01188452d2e695cda1a61edf2182568c702307727585492ab8a666555334018017242063b57635074465b1a9c63819b9ba12824a8937c39212080012040008d599a422cac333332221111a980980bd408312a11201aaba349c53cabc9dd60dcc4bd415c63cb090200025599148a60ddcc4cd95489d9194048214dc40e1d6cb01a3249e99056a6e2472925e190eea6e9260490ccd209565e19998d110888d4c04c05ea681965189c0d558ae0c611ea6dc722af0661db1268a60484567539337366662224450140197a2103a6b2604a48295a387bc89157b538ac9639bc8e15562e6e9dd18e5a8d089150048860e505c2614a016d431f12ea2588d9c72e8dade58eb238b9ca8c27198311110000332279c754584a67a6413205b34012163875a9b3652b5b97a82c680997a9e13ca1aab55591133322a2129b942080900c239d35e20bc03d0329612d45b1cace5d8cbca1e434d44e090953530b644446ccc6a686c02602ae8e404b6c8a0929156e630cf8b72631035396d14f92024910000904000462da285f31e4888884444ccc01916ce9d8250950580c4100c4a1b161eae5e62d62ada5d72e72a6048200012eeaccd33108224c648c68680280ae46434336f410f320d109276a4d0b476a99596f25591c463cbdc0c8000019991108a52b4151a49a280a9b90628918426355c4bbb0d33cd5b40ca54809e5de8d1191559898cc8d609162325805404de89da10f200f1d10d65646ae2146486ada6f2698aade80978824a67956463333222451701a0195465861b3b22034029a5891b7978a4c876aac367c5921246444aa88884f0f08c746caacd2c202e033746519462aa10480af6d792474ee313578f0d3587297383555c0314d088899998001242b82d14b23a8c99a00ad4900c25bc5364ba1633dc5a18c94480ca694ea6cc4443133288f6e404c0ae2a6344f3256816e18d6e690b26d50d18b342709829204343ba2aa4120a118993b912a00902a4d31ca2d9bd384283c310b524d9c35e09cd4e55d634909246675a32923923331178455272513019064874b38b1a550c620ac92c753468a94b72198b7ba38c69e1911155a21ccccd154889192005005e58840dc94c8c12196a532a259edc72aae626d4e28a40a7309979a82222111100437965605a47318524112b023940a87963bc6ac43a9678b0c2984921244000098ac948429c22221111003345633a08b79521710501a235c84c6ba8977643647ac6b190b8e1555222a48ccdddc90948048051a9d8c0e69d5016952d8a1e6ae44a2a06590e22da1049249248800048400048200032924933332111a221cda41b92aa900a00c39cb8aabb045b23015d15ca1d2bc15d4e1d60bcd62c5cc4b08a8c334b0e2e66648c0480ad02206f6c72c095758f5162c52b85566f048a33167319101a51291a3b3340baaa80b0239c100dca95c833dd131d20c49bdb3e5210ac250accbe440cd0b2a8444c6e882aa660260ce8840856af0720c514762a69732ae351562d12b4f7193181111300888c5ac1ab10024b3b81c509cd11a0229090da2dcb41bd4d433aadcc0532de0460ae4a7068848f0ecccaaa66803002e5440c96ad4780a88a6f2c391502f35737425136d8f872424aaaa8e448886668d24ca4c028024cc6f316b4e074a9004783092f564370d7432f9173479202a9abb2111299a2b180a80c22395414b0b84529061b98a4b1dc34b3add353c254c1068892a44a486ee8c6028026cea54f04c300ce840b50b52876c63312ceb673135704242000241000113473b6c29164111133300022768500a47254189380cb3121a4876ba9c69524a5b7a96c76092b9812080004a14922ad385bc8000199888912bbc308d21db201c190c590102c42bb25d64be2d365bcd3218cd2ce08cccf3124466e266d0cb0a5448e2038130aa80744d4a60c54d068502f299512396792f763496af384c3991a2d42c3333090919a25c0d2280c02cbb14b0a0b9863b201c65d2ce3c64a5abd12c5e5d4d5e50095c919a266168444ddd0d908a615e005816e50c0661cb180a4b1aa26cd62932ad8929d70f06dceae7853356677841112362443736a0130582295814c9140370b64a3a65829b6ba479ac8cba27b9011109dda25514d599c908d4d0e845e005005598a5868b2ec11829d68ee09eb254e61ee3066ce6322a8048cd4d5a1e2248888994cd112997144405805e11e4a28c51008e010a1946ea572de6aad65b1f2d9e6a80b67a4368722222111100367a95965a80184523c10b01b831276793a498a34ba9674c768049220d5dd25a88898915550d9ec5c05804d10ca8a6962c1d5a5cb1e606d6dc64d992aef2a230e4849248800048400022eeef174888aa8acc666644488a028036c550c746e40c6e8f6b48331758cb92371230b8d07653302420000993b896377111112220003764564a3708541702b0148732187896a26a58395b6a692b9a08e1ea4e09e22844444888000d1e159d68e410d45908004aa0c06131a29ee5f109a6f0daca6d24844467666556555472238449170143172832a5b02083546075c43618a9187ab8ab929bab9a921d1281eae408888444400d1ea558168d05cd49b0520052cc49d31aa5ee26181aea24c820f24849249249246666cccaab044444c870c8a90c90f402c0334e0557592406aa6d6eb029536d302f88e31797258e86b34822222aab9391111321a9c342d8d00b18d1cc390651cc20022dc945be532b55b0c3dc9d1363a4acd08888aaacc444e4a86aecc6b11002a0246e3250c80568cc0b108763358af3596e71277344f747302a224344ca909109c331a1cba9b00a02c1390154c34024a4c2be48ad598d9d629bb65d5be353b4d0706aaef55364444a8ca8674a968e2403402ed0d2498c4047460b3074296b14f7296c318af730cf27401a9b22635110914cca5c1a3b2bc080a02b5b9013c49d01e44a2be25b4e2e0a19c2d5bd48b14355ce0688aaab52444c4ad06a894f1102602a0306e405170720948eb3695786d2ed4378c375924f6d8e938653e34dcb0000011122219bb12b9d42a250bab082c11a01c1c48403960d4b4d0de2dbd4b5b8948e4f0922422dcc6519999aa21113c2d2bb0e500910b43c81bca311da0381c230ad2d64bdcda8c545e314d35d1090b7321580000222668eb12c64c8546ea2e41422664a0874e10c92ad0934d70b72e3092f7242abdc31120889ba9a222c94d3100e031d439c0a138a02d05a4ad65b15cb462d394b45cb9b4ca0a888a4f4f66666acc444f2a31516d0602e036c928752d80788ee472562ad50b193750e34ad73195654425492f8accd06666a8e444c8cb49222a03802f52406c4e24a0ed2a746d036e8ae99129735911679165403333abbd0889c11a1212312500b02c1cc2b895c08533cbb34a641dad4a391a55ad5c91e2c80b06b509800006662288caaee4f0542d36c409662246083912d4b706af3508f4b2c92138d202488a92af34d446666a88444ccac359856e602a0330f007449846090c8e6f5792b6c33502b4f7304d97397505b521a1993193bd252c419328c3b80980b2ba163acd443859865cb0ac10b64da54e523149dc2cc091112d5999d8e4d650949a561445c0580608e4e8c9d04829182e1d86296e31ea7168deae4a30a609849a80a000022211445693683a17525b301b241340421879a85a6984657a76299cb881248908ab2d0c854666a924a4c8cf7234f18028032e640765345808d66a58cf5390a394ed8314b2e7170d74c24caaa66ef2888848c4c6644b103403802d504e090ec6680af268b42d313785363597952cef4b2c2c9b8bbd00000111089b8aa33a50a9994205912881b9c53c32cb4c52bb4b0c9044d0c40c852ae550e8eeaab484c634032030698460e36ad41136b078cb3342ed7264996e50791412222c44a99199bbb9434cb351b80c00d322901b3b8b5822da9a4e51bc559428dccc53e164b4b0d066e88a92aa8aece222712e94ca05036ec4624b34f421268616136ed495196d892b050eb9673024926444353977a62122bbb55349c7615380140a62120278b35a0424b367c96b786c198a985a3c95c88aca2149599989e0c4451a90e4948dcda0048231165005e687016d69b1cae60f21aae6ce09f0ded2a66076cb6ba97800003332211679674514a8252840a330201913b876987a395615b67a9c13082b94162ea4a05540000ccc8845955e51ed2899c19004cc892c04c961a1668d69e605e6ad84e271a5044845668ca23333544222785c561b8012b16877903c9432a3407028615a5ba679915a8b6c93a799c1111155e20a0dcd59888aa962865c0540658d8c0cad90a412254aeb21add6e85e1c6966cdd32660490500204a490a0021088021084020ca4666888b054e4444472f36c6e682222ca0260b30f042d2c360681295847738b094eb8cd8b156f452d75175024080009444ab7223325224543399756101301a65782c948304202a3b47b618c5a1978cb6557a8c6a86960d5d150e1dc8889599910cd5e24405006a1a809ada52dc8c91dcd722ea69644ee45632f258a2b26842200842100822c6c6e928aa8a8866c6a514b264230e02a02e50c08566344ec90eb48e252b35790d8735759172730f40210804094924880004840004810003288910d0d32cacc8444a688a02802e64aec5446a608c1130c8374e6b0e3352315476f8552f24242000240800115843358722222444335960130158661027a4b3247532ab9b746a195779a856c9a88c68a12040004b3299c43121114ac99a3c080980a293a315bcd183401939228b45453cac8d4aba53545c614950f10c444486ae6a8862c028032ae6524a6f4175158cd483370a6ec336a98cf9311731c2a99ba42222251bd38b193ca0118142db0aa38d4b42e01db50e143a9b13cd09c4a350dc2c80a1a09965625d1cc444c895650a5aaaac06018dd0c1c706889e156929670ae192e58f211a72ede88d7288629933267515244483378a6110190627c45b5c3415943098c378a2548269ba186a2a75ab79212491c4bb93aba2a2b3311112219ad0dc0980b80d434835a11ca14b9b3a3ae544dd1e5c8c2e5a9356446551104aaa6c92868884444a6c7323402a030f4cf092c556b0c04a9279630f5872c3346f0578f59283bb4ccaa222a121991b3392b18a80b80da914021d1db33e3d4a52cb0dc464d960ad45b9b4c54b0a2624730a8888884444011df189cda6e95d100ca8c600060d469e596196691e5ae31096c20125889378455662633235224a40150184728376ab36a59c0754a519917821346b4b968c9881e1e64888e891115954cc884de9404805d52d8106d724d5ca25289d8f21aa26606a0e9ad1f2e585310c6ccd8e8a4a8646e4848274e02802b464acb8e756e10c0d92902b2f1236526e9753875712c331c4aa52bb908891b32d400c821a913a038d8db1b631a42c53cdd64dcc514ac5121c4092140042110041154aa8890ef3324444ac6c86a6b315622026030ecc04f2c2492af04934b9174f2b516676358c7856f89445aaa3241b911112b32219abc180a00c2b30813d34a1299e213acc3dd518c5ccb3d4dd44654908440102524845a68793333345445268591a0152172967039c4a0234760398b1a5876cba1598bacb876b9411d155a9c88c91520d9d4405c050d4e0809a922252995e9e459685ae4f1e624ae6ce1889806964111100003266865b4aa7321a7512603c351205694738b244b86a97b94738880e1090888e095e4d1116b2d58c45c04804da65625a905682082e2f108e9d68e5e1c5ad299db1e60 []
private def s2 : State := ⟨[5122,800,3073,225,31],(readVec13 [0x48424112048904442211104850424211108483041420910446103041810a20508282124091048422811208884302141093021808,0x12209083201880c206082a01480a2050a42120890248062211088824406121088842414209104481840a2048a105042811404910,0x5202881420a084a0248]),(selectMasks 0x27effdc3fffdfe2f8980 initialPairs)⟩
private def t2 := readTree 4 0xc04003c0200722805803 []
private def s1 : State := ⟨[5122,800,3073,225,31],(readVec13 [0x482240912088844222090a084842221090608284122088c206083021440a10504248122090845022411108604282126043011804,0x12106403101840c105402901440a14842411204900c442211104880c24211108482841220890308144091420a085022809220908,0xa405102841410940490244]),(selectMasks 0x27effdc3fffdfe2f8980 initialPairs)⟩
private def t1 := readTree 438 0x2006910a001894891000c89001088801089000d0a451000050800050400050800685220001210001204000a20004a10004a080048a0004890004888004920004910004908004860004850004848007ca81400212a0a0006090006090008cb2aaa1a21a4b91113bb9a500a00b3e552b1582c84c212b940cd9b2e4d58a41b1c0d3d9cc3b5615ce11128b2c4a44866ee8c60260a24f64ce20cf04114725552ca8779526b689314eb0348cf193243a222ab2911121b1bc229c809830d4152d6184a103929a2dc0ba54b5b8cb441bab4cd8c5394dcc05040002514100091400091200091100092400092200092100090c00090a000909000d13656377788864411272449595389501703691847b40c680a87484692a35b6c5cba23b519c219c2ba2a3a60a080048a00048900048880049200049100049080048600048500048480068999bbbddd114aa31b2b2b2c4600a8108d4c463901d81db953c34ba41ad5ca1632454b0ad4a211cd088a0004890004888004920004910004908004860004850004848004c1000e8a4908006251b99aa2242a94d291219a32b233500a00c31349e4859a859a539923d60c14b0c54be58d3acdb946545d205735144aa86630accc69306803004e282cd38c12b20f47654778f048a8336f45990ad4ed0a773018200309444466658a271229935383510140675329390294a4a067a6b35a1b82751a7898cb2c51b98b76980c20004c100048bb332a2a9ad111930b22c1c180984ba415d325035833acd2b46589bd49cc20a93cc61615a5c3cc045000244800244400249000248800248400243000242800242400324ccd221a5c8891a0ce15162e56c680600491db0ea808dc0ee09d8e2546d9e95066aeae556f11a64968022200412922220022180012140012120012880002820006288880044a2a21e111d1acbbbbc5a12c44b3308b9280c009a3b520b05ba1b064e21c4e1a955cd45a910d35be5bc12d4e570908000902000510004504004490002444002c65da8ce5d5159554ccc89980580511d62cca08c1900f1a4e29066e6c69e0b1625d69ae09cae5022200221800121400121200128200052666a889244c76448f48aa930f14d0a40260c2e2538f58c0652086784a5758e902b2cb4cf716f8b130d74c22220022180012140012120014288880044babbc4c9911a3331cba4d54419888a280d8293b318b8d8539034e43a54941a5ace252dd429d5c326612d3049000244400244dd9192209cc4911165a8516805821cc48a5529429e029ee11ace71e945a49ad4cd2ca5720e5022200221800121400121200142ccf9544486a8cae6accb0e222688a038124f0430e2096c50129528d746b0b57387936ece71568773c222200221800121400121200128200053466888cec774ee469093290b0654b2c0280a304f13059606c0c974ed3626b88b53874cf04b9632e4c4b4c11100110c00090a000909000a1244355b04000023c5993111690a3b712aa8681017255a477b5447b9c36a53429b8962036098268c9e1122001894430002428002424002510000508000508006c52424003129222001894922000121000120400121000d0a8140031286892b0444474eeef088c73602602acec498a11284411544915626d2b630ac79362f1396ae7953382aa21411919b23bd32c580b8092cd35adc4482198125158cbb5621b0d1448bb2e4b3c21e48090200024e665111ddc459458d959594c094090ee32e600525dc1069f1a28caf2559ea04ab21a962ccc52604277a2883a6911324256545442016098351bc2160b7a07897ca597468a34a5273c85c966cb239b9c26a99d24cdaac4440008cd1ac21d608a24104141709a8cc5ed4c532ae259dae2a7305ed91c4a5cd27848800048400028800128400142f38ea15234a62220006644a8d0a5308426c0ce60825206d62a90f5792959712af96a10834f5930122000894ceef52d269564442220068d6704b0c1120846224a0a4e86aea3699370d4ed5136787441362d4e993c399aa2ad332b31a1a2ba4380a810b993609bc831ac134b1ba50cc25b9455c494c55a2d4dc80910000908000508004510004488004490004c540a001095048004250ccd19d555d9454c4c8805c118ad6b0e60818d4229c8e06d1ea5862a52db2f211ca624ae402455824335775620150812437ab687076538b463a341526921c9459a87619293c82154964d11908dd9d4dc0480515898696e6421501094de1a44eae5e328c9adee1e632a204430002428002424002652444a46ccce9188893566af6e22f36d140260248a833561584ea0d8c8578e72d14f14772a326ae69319054c1240008938635577744745852757819401526383240b19240379500ba51a69c768ca96ba4a14bc889a9409100044ac66382dbcc088910019abdcb2a3054c29909a1300962200aa59d33cadc344bb0515939c0bce4c0488004490004462e08d50cd8d299664a09318404c05d0aab254641e0c167160ad4d91e91aea0c69a49d5ade250218001214001212001329ddcc8d12aa1a5c89552108e0e55d00694c618582e0941d15e402dd1a62f212e4eab18b086da5f0a7824400224800223266cb10e4e668484850c0240c3282af06c14e710ceb26972b504eb27544d6836f37510221800121400121200128800042924921b64312a919cac92253a9aa138880980c23cbd20b581a85e1e491ac2153b2b14c50d4bd3464a35bd009769982332ca2ca6ccaca9404a085070f53590162039326ece497470ad05686f344ae2629242aa49a2331a112aabbc5cb8b80a009919135ae482a385352bc525e1dd48c20c3b3c131cb654a0670f0b08884ac46644a4b32340240292ced286d72700708f7842f6b8d4b8f5702f4d93471592c1db3a1111c08931a3cdcd21bb00c82c3228d6538b85903c595641b4a4da9934ad38a4b519424b168ed44aa912b24664f166e8c6e02a0826c5302737408a0d174f075698eb8ae8590cd43364d95305d53411994ca4aaac39c61b88a00d009232cbaa8c04d19b5631c26195bd55a4c10bade23cd934c04300024280024240026511088a652c4451aa54d400105c5e8600e9ef19442020b126188f0929dae4d64d29dc944570ed9a5e80488a00108880108a4424002510000504000652490a0011090011084010ca49220001210001204000c9b3344aaba221115a3bb1b2aa1a00a010e3d5b2c284b206329412489bdc51dc8c51e4d3d98d65bc9651090800090200044d8cd5112694c88888e11e4e404c195449c611080ec1a10a926961d861a5ea61aade69d722e72604810001284448aab26650e626ab10534802408e6c70eb700a4606caf6b4389364d22f52c3509934d70d49344499c55dd2bca80001999108abcb258cc390329e1031b8995b352ba45d4e264add092604a0b83e44f08480088420084551499d8cccd51224c48a9268455c050159c8c6c9dac214c0d930ea6059262952c5e328b0aa62df26804210041250452aaeaee6674668a48a894910c02a0c2e46f65140784ee0a71698356d2b70328d351883975338d442492440002420001152888cec4c44666aaaed4f08402c0632aa5156806a8440c768f1963295142d6ef5390b914d279301999aca9111223cb41ac80a820b33b139d584c19102a1d8d4b45b8c2d4db23c40bad26460908000251119d5e4eaccc8c9d49898048106a60e85daf012421d211a6d6b08d45ed64e309968e6324045554728385a33357265624015041832389760ba58807a9726b4179a619b76b324a9c6ab4920d550a0d11a9919a2a0d55e5c0500860c9ac616c1951409a69e926cede68f0e31e49c61b28a5090a9b481182c111000233477563398a041650a4270131b55147698bac689224c379a6c272b941210001204000a20008a080089200089080088a000888800a09aa24ccc931129999932221c39009028bb345238c482106249cdc0ad3952b65b3c5d2de53b455cce0424002504000452490a0011090011084010c91110888e0042d80020d24a5a1a4dbb551c2b023bca8c1013809e05ac549a31e5c4b29e262dcd40c95108480088420084510d2154888d9d998e1d66a286406c051d499ca31c2108115e96c64e460d6a6e8db0ea5ae0a526042100412484eacd0aa69066eecd10a32602c048a24632f6c164a0ec9350ea728295116734f0f3566b452c199992b92c4ba2249b1353134bb80d528c0a2349803a1ac18659b414dad58c92b425395b43be5cd0504004490004484004450004444004a51114cccdc89e59c894d9a1655c058106048a68d18c10a008e6e5ee9705eaddaa31616e59ea32604424002252490a0011090011084010ca44498355b832228621995677c811a5016043b721a940724b70c52a2ca9815636538caba96c963b7b7ca404ccc48889cdc00218524dac5160aa9c5001945280d5724ac8ee58608dda11e6a6c1a19271e658424004421004226666a88b654e24536688d4ad020340af2c44ce688106a0695479632ced0b6f915253424f1139302108020935554883449727251866551196301503482221b1a6075406879c58a493b77ab9ca36b96ca286c9a1222a1311d52c899ac4492dd0b3cb8090323899d445c85a505126453e09b45dab4962c39b962bcb4e06892ce6c88aaaeee65043002802c6464b70f20e8d00e88a54c307374c378b504b0f357181240011210011140011110012134b65558292633122a8a3867471b013059b4827aab057b270953c4c173686419aca23a8c649b959c08480044a4889e998d8ca20d5d9d190d110a6695c804c085d6151e42248e42da2311ae964d6c72b2dcec69f16a528842100412cd311488ca66cf0aa88eca602844326246f16a0ec937001092c6f6f430854b56b26d4b31c12ca29b992332aaa13c3d0ba38090099b43352e04549c81952bc8a5b458c922dd25c615bd49049000448400445000444400484445ddf3328e951945959620e40940c992d2621dc286c071ea988e16e8e51a24d8a52d50c648222004128848004a080008a492468894b644446672f36ec6af4d4ca2a026030c92c4c92a108404a6998f1674f74331438d2f374f90591482cc2b9191a220b22cab31290880c839c1a25e28b0549c03a1558c333acdd0d165ab1544dd1bcb06ad78444c666ee8aab135242e02602d088f14af60e6521866b57230c574d228b0f452ca96912c345451919b2ab9138c3ac98c13009a323a495a885ae0183e2d63a8931dd43248d4d931d5964c4c06889144444a6aa4d2c71533706a0340e268cb38c820ec8570a8556386f8f316d52f9146b8c56f3421222d1919e63bbdb3294d41c22900ccc0d93398b2003b21986205435ae4d28943d2c5963cae5d4e0444004254d551912aa48ddc4a2219a4e144c9405c0d2ea6a26059821682d0d6dd325449f05b2e0aae49db0ae80212001129239335577a4ab444533b2858928ac665017661c2942130b6034c30b0458a1797b9a28bc4257c89a9c2a21cc899599211109dd5485451d005804e4d4926ded428981a1a08625ea0eaf21d294e6de6b2482222a31115941a42004b6a684379003568bc175280472163771b69a5349a53b860ab9848c39408880084aa2ac3b9112a3333bbc22dd0b19a80c00954da3493b01ba9183e5e09c4dc0a29b54e524dc564cc091090009440001149249249220001210001204000ca46990aea4c44868c250b06b40260e8505571352e08404a98b578c272eb026cf974c3196c772f2c1a223a929121bca3180a00a9b14c150c033a102cd944aba1d355ba8dc3bb1cdc6534305044686a6aacccaa6e6402602d508a2d74408e4a406c579314f2e8316e92717394f14f18242000240800114464757aaa93323275262501501438831a7603b4a60748952b9ac26517965c7b9c83298b90120400049111099dc3b000019a323a0acdd448d20329c88192a91811a438dd363cb43c60520bdb541490b0ab24687296e48eaacce47300261028c4962b4c18b20a766cf57225192f075959658f534d12c2655a233324449695558b236310120147879845160b5370a435bc18628b6a9279cac32a96ab7960d11494d61dedd124da9a00500854c99e252c191681622db06acee484dd8a1f1e696a6288ab89622233389256677a787110154432c42c161003b2a203c07ab85649197559a697a568b389812488000484000225324ecccc6e6a66a44a8a8a02c0e3150682552172d00c6c6b6858f348b634f166949653912424200009983a82a096000332211654a1987b1407538263513265063a978468ba94072b703762881d9cd10a9984490d2555200501d8e0dc564c415ed411a2932a248ee5a0ad6a6b248b222848d0cd960888dddca4e550eea45004c05a509eb271541cc815e9ed86a1215852e2e56e51aa0ada609558182794222111054163600897c742b315a0153384436598ab569a7b21a1670274c8a15da1108955608d8d659e040540511c8eaccde241c8255db185225aa06cdae8d268acaa3048d4cd221111651989cc9c892a240481461cda84f181a4d2ad6d49ed229b1e4572ae6ca721a1ee6073784555665663434554801502187326ba3a980750269654178a49ba3c628419a37c28a095d1a51248ccd998961d140481060dccf2994681d018a5a2ad24b1ec6966d8ae16b21e304a5d9a6088898e629910d5a0d5d4c0481c5952ad122d431880b0a8d62451ef25ceeb1e906a16ce66835574344a2646a57395b4801502173626ba7890654972bac41a8559463b2c86817389b8c0d551cd109519a220ea551c0540850d89aea1e419529d5e164518cae472cae1a05cee6a30492538853264448871163a322493251018057c691473122c0840ba88ba5674a635b99ca2a2b973c699c0d65188d91555ddc848e605c04c1911d89c68ae42d5a0096a4520eed84eea0a25d28d63238484000288005228ef0446c6a8886a4c48ce6026122accab3456e04e6e0491630b347431737504c36759318124002894544322333553672642692701301526647194c809a439b5ab7318a65a78bc7a27b898a98e1210000a20008920008ccc08a53c5da49110888019b2a04c3e5816589b0310d9b132c4bd222d4c5baa1ae1939d4604240022513324421ad492babc11b5348cdb11c3aa80d00a15a2c9c3603b282c15e33d161bd8c9d60cc42559bcde5309150cac888d1dddea1964e22594d0048105b16de26181e10a409cb05a0e6e952ae4eb04d66db260248002128a890ad10ec66e844ceb202c4a2926e461694460917000c33912a2d54b6736ed2f90c10900089491c42a2d3bc333a14c92da1b9c88a5a100c00b11b54dc8aa843812b1add3c62459d638e4d261955935d1108ce4e86ca666c44b32a4c6602e082c6486a251816cf56af934ed88b1735285243517135201c4113b92208a1d32ca9b9ac180d03949b30bab488243c125e1dd2cc2c355e5e52e14a24dc9176b10a888c66e4ea4a484caef59520280c2ae64e78af611688106722d654c33930d56b5931153342244003224004224003328a20000a10000a1000cca4828006252444003424004421004424003429244000242000240800242001a1502800625422001c120024120019955532922424436766a638801205136478ab089544502626b91c37a8734a129b896771c3899b5980d19219494890ce5d18c04c05509ca985c261082e0eaedd650e9a1856cda29d969e622e6383333865567442222826364014017659cb358a0234037522b1a895478941761b9a67a89b2ac9412040004a11122aabc9944189aa2c4cac200a833a31c3a085e13c852c512d42135e418d3db6498cd1e3955ce14c66ad290b164422494e926692ec0280cb42390e605670740a506924f956d318d4af72cf89904573402108020999a46332666477677433854ba685530140218278535ac70960b37b98c1623a7acb15429a5a1b49c9c8a4122200189491000090800090800665d445e5294cea4888844400cd51a00262d498c5d82c84cc50985521eb2e52b2e165eb2422d09f1270555548283b49333852766a770166148323b0570a45b652090b197824a7a1984c137ac62c9a941221de99dd8cce55914e10d11804c88564a42c2e2a61e01cde8d451aca5186962a72f05595b258490a001108401089c54daaaa3a211b33a211ab311bdcc500b840992312d0b02c20622b53ad5c1ce4e0bdd55e41ce13dde4d308420082651e59d8cccd51210c48a12685c05015a608f089d816a4ec192a1ec591c696e5e32ac68a331666046ccc644eeef94a22b26648c8c680241506b22e86d0156cee0596c8a72514993517432b04a98b7345bb848c12e45911088819ab219cc039495308500b91b8b32dc20522cc5d25d2e298bacc609100009080005100025080024500024480024900024880030540a0010950500030480030480046555528888cccd1d9ac5ca0804c1691edb09640a14cc2c9a721e86519268619ee31e66d219ea5034445962522433374630130516827b2671098420a8398a95467b67a5b398ab1a76ac98a24ccc91111889d9de94550c0481a570aaf20e9d40cac209f1ae450e205dae4722a26955ae40492492140022120022108021966653333898244122764475751952a01b0c821294633076806a34a47c512ab957ab8c759ca5b29698ca4109001108401089999aaa4943b0912aba43c3a400984b20913b2d5059c85299abc0a3544d25b45938a42b15ce4b08420082448884ce200900000dd10a7050c29962a9415c119ed18ca1a4d20a71c4e8ac62cdc66a541e06e727055554bb248973339526868662c7701a0419133975c07354a0b7b586b1924a6829c483a2a6827cb9c1110a6255588cd1999ed648aaee4c9d80500c4861adee40e1188324d32c5d6a9625f2a1ee95099e0ea884488866a71337742eea84d2ca2d0f0a8024106e32f528e16693218778a8c384f4d144ad918c4b57567441111019c2ac8888991bac1845231d54c02b8a2a300a12a918d9db0454bb4bc3e5d35c8143c90450002448002490002488002855a64d90d489e208899921d52c5a406004d8d4aad9203249480e292e8655e2ddaa7106eb29ee5ee70794b5b224737836a6544956655333829b2c01702169136a50389240ab7746bca895287ca58b3ca1498c2baa1228800012924924914442aa935b999b39c4ca2a250a2080b809311a4ce2a86458429d9a0d3414bd5bb1e524bce3d3165d5109020002555551119a24cc8ce5490891c0681861c8da691c2d58150eccac5e4e29065b1eae6c629d62e5055554988786a72294534774460170612322ab5c30a58059ac37b14926a4961783b6c198b8c3961554c8cd9165ea5d448e2e5a05c064190d0aa2cae0295a00e716dc55927184dcb1eab1d2c9d2a602992a536638526b3994448141201601527ab489ca709609a8cb4152386786b334cb372b5aac79822651555e9199a98a08d0cd5e94c0501c60899f08e5025c215a58e685612d6ea1b0aadec6530ee6836669832224574268855ca181a7401601353225a8ab5406209cc9b87634a1497bc48ab859739b79c0d56a60ec89188896e0d9de59c44e0064052cd4b1206981d4821249ee194e6aa1ef10725aa50f2de7844ce4ab06666ec8226eb2914a91432a02e0c484c2952371204606a97512e96b8d56f70ed718b358654013bbc432222a92a51992bab4500a8309921a359b8de03a042cbc9d35ac0cd5e14b55c144e49090886444666aaa6ea28855167430ef9402412d16ab7892f40a86084b718c62534f0d3358f4316d98d748246d107324aaa888e8f46648b686d0e40280c2654eb47221790aa1293712744d898cf304d4e36f91794024400014400091888373447255555933627801704126625a938bc084043587ba1962cb4196c372a79ab68c1210000a20008920004ca8140021244450e22221492a904007216cf490ab4246e08642274696d30f4d30eb0ac018af78d1021112c1999a23339200a028bb31431892d04c119ba3cd8a2bcdaac34c4bd4d63f09258666ab4e8910888a64af2b6cec50d260380c2e42970644166808b1354790ecac32f0574caf93571354422222ab99c199aa12ccac335300a830b90b9c5a11582182c51ce3d5b2b0cbc164b4d413d5c908888758445104c4c6f12d362e66c03402a6eb05306806c852191562e6c2b7195936f74ad28f33029112cb5521c222331c112b23a53009028c389a4534c05950549b93a9db48de3e3259bcc555acc06666a88e4ad04252694ef4a2f2f20280d0a4244d13481864068d6f2ad7156290cf97556b0b27302333444975366a2234483a886811ab292760130152562894180b377046b4a7c2958679ac1bc82ba5c965ca820cd1c9111999218d4d52a56045a40500494c9dae8c65c0d029da6a55ee15a0af06a60ae96e6260 []
private def s0 : State := ⟨[800,3073,225,31],(readVec13 [0x41820a10488223081820c086022881420a085022481220908482228112088844221810a0848422c086023009802a085022809402,0x88444122051018484222109082828412208904281840a20490225082821408a02488242120890244822211088824282121088842,0x5202881420a084a024812209083201880c206082a01480a2050a421208902480a403110]),(selectMasks 0x37effdc3fffdfe7f8980 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 7 0)
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := []) dictProof t9 s9 (by decide +kernel) (knownNil 7 0)
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 7 0))
  clear h9
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8,s10]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownCons h10 (knownNil 7 0)))
  clear h8 h10
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := [s7]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownNil 7 0))
  clear h7
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := []) dictProof t5 s5 (by decide +kernel) (knownNil 7 0)
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 7 0))
  clear h5
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 7 0)
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3,s4]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownCons h4 (knownNil 7 0)))
  clear h3 h4
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 7 0))
  clear h2
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s6]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h6 (knownNil 7 0)))
  clear h1 h6
  exact h0
end SupportCertW13_H222a3

open SupportCertW13_H222a3 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222a3 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222a3.solveLeaf _ initialCheck_H222a3 SupportCertW13_H222a3.v0 L hsize hlin hL3 hhas
