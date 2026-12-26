import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2` (`n = 13`, 1x5+1x4+3disjU+{8,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H221e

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

end E19MaskW13_H221e

namespace SupportCertW13_H221e
open E19MaskW13_H221e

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 1792 then 38 else if m == 6400 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 1792 || decide (rank a < rank 1792)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 1792) :
    rank a < rank 1792 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 1792 || a == 6400 || decide (rank a < rank 6400)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 1792) (hne : a ≠ 6400) :
    rank a < rank 6400 := by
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
  (s.fixed == [6400, 1792, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 6400) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 1792 || a == 6400 ||
        !(compatible 31 a) || !(compatible 225 a) || !(compatible 1792 a) || !(compatible 6400 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 1792 p) || !(compatible 6400 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧ b₄ ≠ t ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧ Disjoint b₄ b₁ ∧ Disjoint b₄ b₂ ∧ (b₄ ∩ t).Nonempty ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, b₄, hb₄L, hb₁5, hb₂4, ht3, hb₄3, hne4t, hb12, hdt1, hdt2, hd41, hd42, h4t, hother3⟩ := hhas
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
  obtain ⟨v, hv⟩ := h4t
  have hv4 : v ∈ b₄ := (mem_inter.mp hv).1; have hvt : v ∈ t := (mem_inter.mp hv).2
  have hb4t_eq : b₄ ∩ t = {v} := inter_eq_singleton hv (lin b₄ hb₄L t htL hne4t)
  let partOf : Fin 13 → Fin 6 := fun x =>
    if x = u then 0 else if x ∈ b₁ then 1 else if x ∈ b₂ then 2 else if x = v then 3 else if x ∈ t then 4 else 5
  let S : Fin 6 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 6 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => univ.filter (fun j : Fin 13 => 1 ≤ j.val ∧ j.val < 5)
    | 2 => univ.filter (fun j : Fin 13 => 5 ≤ j.val ∧ j.val < 8)
    | 3 => {⟨8, by decide⟩}
    | 4 => univ.filter (fun j : Fin 13 => 9 ≤ j.val ∧ j.val < 11)
    | _ => univ.filter (fun j : Fin 13 => 11 ≤ j.val)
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
  have hS2 : S 2 = b₂.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁
      · simp only [if_pos h1, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx2⟩; exact hxu (mem_singleton.mp (hb12_eq ▸ mem_inter.mpr ⟨h1, hx2⟩))
      · rw [if_neg h1]; by_cases h2 : x ∈ b₂; · simp [h0, h2]
        · rw [if_neg h2]; simp only [h2, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = {v} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 (hx ▸ hvt) (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 (hx ▸ hvt) h1
      · rw [if_neg h1]; by_cases h2 : x ∈ b₂; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt2 (hx ▸ hvt) h2
        · rw [if_neg h2]; by_cases h3 : x = v; · simp [h3]
          · rw [if_neg h3]; simp only [h3, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS4 : S 4 = t.erase v := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt1 hx h1
      · rw [if_neg h1]; by_cases h2 : x ∈ b₂; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt2 hx h2
        · rw [if_neg h2]; by_cases h3 : x = v; · simp [h3]
          · rw [if_neg h3]; by_cases h4 : x ∈ t <;> simp [h3, h4]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 4 := by rw [hS1, card_erase_of_mem hu1, hb₁5]
  have hc2 : (S 2).card = 3 := by rw [hS2, card_erase_of_mem hu2, hb₂4]
  have hc3 : (S 3).card = 1 := by rw [hS3, card_singleton]
  have hc4 : (S 4).card = 2 := by rw [hS4, card_erase_of_mem hvt, ht3]
  have hc5 : (S 5).card = 2 := by
    have hsum : ∑ i : Fin 6, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_six] at hsum; omega
  have hS5 : S 5 = b₄.erase v := by
    have hsub : b₄.erase v ⊆ S 5 := by
      intro x hx; obtain ⟨hxv, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => disjoint_left.mp hd41 hx4 h
      have hxu : x ≠ u := fun h => hx1 (h ▸ hu1)
      have hx2 : x ∉ b₂ := fun h => disjoint_left.mp hd42 hx4 h
      have hxt : x ∉ t := fun h => hxv (mem_singleton.mp (hb4t_eq ▸ mem_inter.mpr ⟨hx4, h⟩))
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hxu, hx1, hx2, hxv, hxt]⟩
    have hc_er : (b₄.erase v).card = 2 := by rw [card_erase_of_mem hv4, hb₄3]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hcard : ∀ i : Fin 6, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
    · exact hc5.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have mk_u : ∀ (X : Block) (i : Fin 6), u ∈ X → S i = X.erase u → X = S 0 ∪ S i := fun X i huX hSi => by
    rw [hS0, hSi]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact huX; exact h⟩
  have mk_v : ∀ (X : Block) (i : Fin 6), v ∈ X → S i = X.erase v → X = S 3 ∪ S i := fun X i hvX hSi => by
    rw [hS3, hSi]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = v; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hvX; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [mk_u b₁ 1 hu1 hS1, map_union, hg 0, hg 1]; decide
  have hf1 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [mk_u b₂ 2 hu2 hS2, map_union, hg 0, hg 2]; decide
  have hf2 : label g t = 1792 := by change encode (t.map g.toEmbedding) = 1792; rw [mk_v t 4 hvt hS4, map_union, hg 3, hg 4]; decide
  have hf3 : label g b₄ = 6400 := by change encode (b₄.map g.toEmbedding) = 6400; rw [mk_v b₄ 5 hv4 hS5, map_union, hg 3, hg 5]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 1792 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨1792, mem_image.mpr ⟨t, mem_filter.mpr ⟨htL, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 6400 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6400, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf3⟩, rfl⟩
  have hm0 : 31 ∈ big := by
    have hr : rank 31 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h0_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      have := maxRank_0 a (hbig_bnd a ha).1  (fun h => habs (h ▸ hr')); omega
    obtain ⟨a, ha, har⟩ := mem_image.mp hr
    by_cases h0 : a = 31
    · exact h0 ▸ ha
    · have := maxRank_0 a (hbig_bnd a ha).1 h0; omega
  have hm1 : 225 ∈ big := by
    have hr : rank 225 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h1_in habs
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
  have hm2 : 1792 ∈ big := by
    have hr : rank 1792 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h2_in habs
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
        by_cases h2 : a = 1792
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
  have hm3 : 6400 ∈ big := by
    have hr : rank 6400 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h3_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 1792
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
        by_cases h2 : a = 1792
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 6400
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
        by_cases h2 : a = 1792
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          by_cases h3 : a = 6400
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            refine Or.inr ?_
            obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
            have ha3 := hother_3 a ha h0 h1
            obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
            have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
            have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 1792 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 6400 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
            have h := hcover (label e A) ha_lt
            simp only [ne_eq, strip_zero] at h
            rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
            · omega
            · exact (h (by omega)).elim
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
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
    have hc2 : compatible 1792 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 6400 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 1792 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 6400 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H221e

namespace SupportCertW13_H221e
open SupportCertW13_H221e.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xbca9876531420bca9876524130cb9a876534210cb9a876534210cba9875634120cba9875634120bc9a876521430bc9a876521430bc9a876541320bc9a876542130bca9865741320bca9857642130bca9865742310bca9857642310bca9867541320bca9867542130bca9876541320bca9876542130bca9865743210bca9857643210bca9875643210bca9875643210cba9876534210cba9876534210cb9a876543210cb9a876543210cba9865742130cba9857641320cba9875643120cba9875643120cba9867542310cba9867542310,0xbca9875643120bca9875643120cba9867543210cba9867543210cba9876542310cba9876542310bc9a867542130bc9a867541320bc9a865742310bc9a857642310bc9a875643210bc9a875643210bca9867531240bca9867514230bca9865731420bca9857624130bca9867532140bca9867514320bca9865732410bca9857624310bca9867521430bca9867521430bca9867524130bca9867531420bca9867542130bca9867541320bca9876521430bca9876521430bca9867531420bca9867524130bca9875631240bca9875614230,0xbc9a875621430bc9a875621430bca9875621430bca9875621430bc9a875641230bc9a875641230bc9a875641320bc9a875642130bc9a875642310bc9a875642310bca9875642310bca9875642310bc9a876541230bc9a876541230bc9a876543120bc9a876543120bca9876543120bca9876543120bca9865742130bca9857641320bca9875641320bca9875642130cb9a876542310cb9a876542310bc9a865743120bc9a857643120bc9a875643120bc9a875643120bc9a875642130bc9a875641320bca9875642130bca9875641320,0xcb9a875643210cb9a875643210cb9a876543120cb9a8765431209acb876543210a9bc876543210a9cb876543210a9cb876543210cba9875643210cba9875643210cba9876543120cba9876543120cb9a867543210cb9a867543210]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s4 : State := ⟨[2082,6400,1792,225,31],(readVec13 [0x90448124052018484222109082828412208904281840a2048c806203041810c04600aa01480a10504281140289044422110a0848,0x1420a084a0248122090846022811206403101840c105402901440a104c0250124a405102841410a0450128054019404902441210,0x490244121090445022411108844302141090520288]),(selectMasks 0x1e0ffd73fffdfe5f0f80 initialPairs)⟩
private def t4 := readTree 840 0x10a00010880010900010900110880754a4a08008a0400045310000290001a84001b01000281001a80401a9000039502800902400045282800082200082400082100082400482201d6292904004902000229510000490001c88001c84001d01000481001c80801c80401c9000049412800812400045495511d0d998d0cb0a5e11aa7228ec0410b2295ed4e5810ac1a1668dc5a2edc72896472d0e1ea285f24da6cac03344957798525962367486945a010152a68a7035c0b76a3b42c978b4a9782b65c681ca3b2139842cb7a4244000e42000e41000e40800e40400e40200d8aa454726738386b64742323b5886590104231c907462078b34a51acb8969b8a5c27ca517b69ab519c6392caa1ddcd520cd9d51a20a1989950c0464a0182ce11d9ea4068b2d25706caa5511618aacecdf1688e69e78908003a0200090200390100390080352a8800004a0940040920002268744444b30ccd2e6b10aea8688020c64368046cb20508d992a370f51937486f43192eb76f234c6b9454c1a22292c99159131bcbaaa1d80813a33d084212d02bc58c9b53a443150d9cc98c561c65b4da32cce0642c890642950ca00004286ccaf2f258160eac80f488d18b36642a7518436550ca36632b5066397140480801c80401915408008252a2001e12904a00209379342226a6244539b825554676010871cb6603450a25626c99187a24bb9781c3ac93874a19cb8325aba609221cccd54a95d94d99d110041584aeacc229820e52152a44e09f1c522d9f2a4aca545e909b0e6811110000326b34438528c56b79a9624657401b772041170ab3652c8ca293865395a543ba8348109c0e965ddcc995296529108e5d8d806148412ede581aa51c1aa6d44ca20588e924cb1628c71e2ca31ee80935947282a2453b5844b666632a0107416b806924a023692c51b384781359a7c35a7985c71b832a65a20c9199e32954ac924da595221ddc0408cc6ddc095a718a0299ee6284d52a520c8726e96a46d1d9162a8890080312a8100128080008a5440000258d0ca489e218aa14dd69715511d0ed804224696dc0c97188d0210ae864da1d9e5472ae4529adf32a2ccaf26b875496bb33482762528225965a4301078132a06c320b5cb53b918a74661524897ac8714699cba23a9ba219ea61ccd495124e998d2c9489e1004055c9302254ec0d0aa2a44dda2dadc54b261ead325b2ad8c9626902634a48578b522343799953886b6010426191503c9b642805369b2a1758c7a8b6345ba4c7bca738792a412a04004a0200022951000009412800812400045141129a1bc3552bd9241cab24cabb8081a648b5e154d01c383c924e5c329b2c10a658c32d9a52d0e3b15d5508b16cae445466ec92a8b2d0200a64523025873966344a2f89674d014a8ed1280f3714cd78ed49341a222942bc9311219ba34bc31300821aab58852165829b13c461a0cd5d40b3a94bb455c8e4d43951d00ead12a6f2446686d0888c8b4aa5660210ea4994764806a14d795362f04e4a352d136298ce6315396d8f4c33e4c51da92d224b9b331a196113e40080a412e05ba9b05a1355489bb45dc50e12cbd1da64c64d2c3924d40904a00209244539b8379342226a62555467601087516b604350a5262c699178a24bc9871b3ac93874a91bc82aca20a95d9508e21d1115599cccc0415984ae902a182250e0d6e50609e9c60ed9eea4b09645e8b125835749789344452556635842601012767ba06248b0a563862719b34ac398a52bcb98971ca34c99818aa14dd695d5512d0f198d0ca4b1e200414886e20094dd8d081262ea4c5a1d85725eae5e8532daae70f2aa894000391000390800390400390100390080354001f52001f90400450401f50201f50081f84400444401f821000f2911d0ad4a0e2648ccd595959a5e29c040e51a852c125994e00d53049ee26a8859d6e21f0aadf2c4a8966b2a83a64555988258499733276660108224176a09687059658cb197c34a4ca3127b3c5bcb1a43342b59c250000e44000e42000e41000e40800e40200d500015480016410011410015408015402016110011110015108017ca0a400409400509200509400409201d528666b0d70c22226886aa8d1204068f2ed34a632188202af0ca649579504cf7256cf913454b6835174032331cabb911d233a2aa4c40081c11414883b1582bc33a8cda529e564b0a59da61c50d3ca2d434d104800884400e84400a6650000e48000e42000e41000e40400e40200d50001d48001e41001140801d41001d40201e11001110801d08801bca09400412828409c49a562aaa9b315da1a23cb443918082413dc284e5c482a134a8d1bcb45db89521e1c8e539950bb29465d208af4d64664467090ae92c202648a133502a582e506b0e0d96953516e128caf74d2d416a90c52c5a222d3b19291219b23b1c44008a3a9603c44a100151c18535a4bae3645ac8bcd358cd59b1d162ce0a10006a08006a04006a0100685281400481201d22941200241100e914a1100121080748a4a4100124080748a492a04004a0201d229222227538643894569a3373466a5b5010172a93b025308624c59a7148b67819ca5b8b3497ca4cba6953b72aa1ddcd520cd9d51a20a1989950c0464801a2ce11d9e24304aad25472caa5515258aacecdf1688eade7865754b42923568647482593330101243c7b0524b0453c91b86a78ab6297cab91576868a93c432ca9e0c852a194c85a1680002eeed0c9e5d8530015d181eaecc72614c912a16485a55aa04c8966a30caf06803265495b35557774a4423b763601852017a7b25069cc0469a5b132886b13a4932b98a36c78a24a69a00cd209d895d525aeca089659690c041e0c68ac0f082d716ce6e069d198495225eb1e051a671a8ca6ae882323784a654895769b44a45269373010823b92602540a2c5a39a7158b6a6c91b87174bac6851cb7954ca61236ba74772224769642838855a523150107328590c267802b5a63419bc184936a791b3a4c64a1b59b485ca81d69d61d2550a20e198d95080464c189ac22ada2680c5e6c9145d4ea491532cea09f12508e1e58638ab442b3758a458b3633222010a492950ab04367828cb14675c13b5769b61a985c5261982379a088891110ccd9e4d6d7299da25ca6c5a64040d4927010a15518cae5f05aa22856df26ad85e631e2b0ef196d2b8222244443636778553a953668c7baaa6850104b29a7b027a046234c719c56b81a6b389551bc8738a19cc6532b012a04004a0201d22924c8946ab2225569873a6ac9583b70101423752085a0aca2cb684a3b7947619c38931b4657987b56342a40cd4dd1e2ad50d999888a150c046481c18c998ca1d82c6a72117162ae5d0616e924e6168d0b1e60853367944a685222659783340101237249034280ac3cb1957a6a67195b8689b4a75bc6435c2a980cd0d9d65551da0888910d1d8c0421484b1c0d482922705a6ae1e6de863199c6cd16a2da51acd668424a875562369792b536663440101248967043b5760594271639a8cb31728ac5a827c5a943ba89a0cd0d89e9495e92e18a48a14ed1280419e5606c0e882af14d069af1e25ecb2596261c690da4610c9e804a8100128080748a2a22653744b568679833436848725230101a2a980c263b386435891ba567cba1275976b849ac5749bc3cbaa149e26650c8ce1691119cef09480421d90f0260d0a72c986e1d6b1ec7288d71586de2a924594aa670a26843543789b7a45442527633010926271b06940c285c317936a8b684752a9b5189a5317cb3b89c0446eec9cd0c9ea180001aaa89cd656102e69945c06e94285ce259308a5a30d1f1d1a4a0c6e0871278822023a0400450402350202350082382400a90400450200a50400a50080aa286d04a554a98b2f2872ecee4d00022a7441376e1384e9520390c48770378c72e8a71794cb7086d8554441080dd0200228100da8200da8040dc10803482002282003281003280403514222864c000c96e9044770e38c6b3536b0af942040d6402a70938d4f7868cf14c85678f1240221069403c31a1aaab23a1b21c49110083a912d185ad581c1458ca3d353409cba5a4d0b43e5cb21962ca1208008a0803ea0403ea0103f08800888803e88400ce52a0400450402250202250082242866704ea4a8accef04a44cd66906c020f268d85206c4ec0ae83715892770522b583374f0b43719057934c32001150200228201128101128041129a874a22b975656bcc6574aa010183425604b270b5489a763c27491385627b89331a95b6534296190007e81001181007d80807d80207d4800022ab39993b0888a31e52c4d81610cc2a040ac365492b9a5d9ba493531d2ba2549b39a8814c1208008a0800aa0400aa0100b08800888800a88400ae52a0400450401a50201a50081a429209400409201d220000eb6c30642caf4642b58c92964025308e0caf99161238b470cd0af2462eb74c24672f007591381199a3a3292331c2a2c48081a291548841b2a33b5db89d144b13c0a4aa8e3cd455ba35cbc81530a86f0b2e86cccc444a8602304c856018c052d40334f686b6f3146a9430b36e6f3946984f2c190ac3d190a54280002193e3b4b2de0a003b2a059d3e0c4d9a15d3c4928ca52c091cbd419658cc0c80035408008a08034a04034a01034a61d30a50ccd19e9d8d55b08804214dc85832e540dc99e272892f2851e194529a6e2e04cc96e658640005a040046040056020056008055286ab10e44e864e8c4d73672602108a4d5612b0d1646f522a8d82f97268a8cf42590394e64d2f30482002281003a82003a80403c22002221003a11003412002211003a11002d1525546764372486a32338999b55b9bb840101752bac0954336939b9246a78c741a52c887bc6aac14826b837ae140a00240900e914a1100121080760880c20840c20900120880758a4a4100124080748a528006122006140800940403b204061202061201060e6a0ad555ca21111da569890ccc042094c59214f10150cada45ea2866d8a1ee9c6709a6cf29d592ae78910030a04004a0201d9020309010309008306350ec888aec530e4aaa666c020246a8752ca0906f1524d6b5624d30e552316ed174e68ac5692850200250100ec8101848081848041829732194aa97632140000321785897c00c8b4a70a612b43a69b65129346325174b312569216379624040c24020c08b3230acc985e10aa1099800318d43c492d95452831a1b0618b94d5ba1609ca8cbb252b8a05dd0234f12010602551559dac9cca51910a0ca9655a508041e18c7229294819167062adccc509a61caaf05ce6af26ca172884a810012808074899d3aa43bb1aa3441433132a19c008c940532bc01b3c580e495d22e094d5aa22d314d9db9e249dbcf0f10a84aeed2c9488e52c666020a46c846e8104e8c7137424eace394b723136b5662d355312434d6214b285dd990a190a80043c49a5d0c02582b658152b9cb09ba0934aa3398ad113d601b4a1208008a0803ea0403ea0103f08800888803e88400ce5110ccdad2dc91a14ee0dc94d5556e80451940941ee5320e8068a2da5f05a629ca1d1726630ca98a4ea9090400450400550200550080584400444400544200572e792a86ccd0e970a953444552714c0022e6a45578c00c0b04a92796ec3675308f0392af69789290c4748482002281003a82003a80403c22002221003a11003412002211003a11002d16666538555834442777253419b45010849a2460543677ba1c2893b5a29c1b8318ab9ccb127a73c26a0140200c4a6040041298800784a5028008252508800904803d04403d04203d048008a52520800825292001e12925408008252a2001e12904a00209379342226a6244539b8255546760108715b606345a025626c91987a24b9c781b3ac93874b19ca832caba609221cccd54a95d94d99d110040d84a6d2c229820ed2172b04e09e4552319f2a4aca945e549a6e68111100003243348b658b2c6c79a58244697c1303107c170a9348526c428ba65896565b92a0a8139c0d555ddcc995256d29108edd8d8061484269ed481a73101a6ad44ca1a06ce924cae628719e288d9e68029b6533325a44486374a52229790106574cb806c309342397ba8125ca196758b51c46a981ba723798a22eeca685f2531d328088804441121a254d700e2c4a2c946c491e91814e429a5cf196a5d810de884ede88459676887a322254468837953620101763b82c978a06290842b9a134c5931a657bcb4a4cba355429ba20d591ee1e09628cda4d11149658a8043144aaeae492010d42129e46acf1861f095a659f2ce05e4cb1e290854b62336a9799725782666448433b01092a7c3c3896a03b409431b67a295b7a8152c21c48b8b17a5465a808888cecd111611d95eae1e225a99286724040d44a6180a710e010caf29c55a5646de299ee8d731ead2609712c03b332222547c8796565574344a9aaa5b61a01026b3a8403250c2644a71596cb8cab1387967198c91a8758394bb2124666a8444ccc4c8705110ab86f7464d2020936331607310c4ea0cb54378e490f56938a32f88eac34784f4d544aa91d342394319332a2a1bb8085918a0d02a303dc24c2bbc651c9349d1358c4d1d5cbe123cc4c092a4eb8ca2d72e04440222067151294877188659056362474d8a026e14b2ec0a8ed20ed22418d3432aa91b9a53b3aa41913cb421b58082918c65d2c9601ac0545b8959b4a24b45e30e254cdd0ba3154f092a0400412206620442088f3711651668e8652648ad4ce212ab4797184a9690ae02c693832064f754c10f3193586e4354394999bd31913421942aaaa4c8085120b5a84dc049929d2cc8bb2545e539a43c0936236391abdcd0eef312a466d4a4934c8aab646020e83094b8e746136a0ce7443890ca2d09374584f162c44a73134244425abb9333567673567888822010451a870849730b48b3827a16c35916a7b59c5c962a612c32a9e1da609aa9d5495da1120ccc04190c5084c26902e90ece661d6ac9aa5a049d56f231e24ad64049502002094a880078494252c3bb42129a24b3bab35911199808528e1e4851b01ba114d98c2d395b34c38ad62a4de558c26495c540a4a74ccc548b28f24890b10666020c426f810ac8130ad678e293655529024ae574f92278f4c917383aac21a234d29bb49a199111444008328a1506291c82415c5c8b53ae55b48a1be4bdb50dd4c3962cf196873436b28af654044402220890d12a60ae7182504763824974ca0e9214d2e6d6b52ee0c69424f3c42c311b4bacb91bc13332242199808490b261dc232855a04e1dd33894ae38c5a9565458dd3c99bacf04b0950ccc4b4eef08729464ac64e0210a6c398cf73208ec0d0eb722659463784b485028b33956477404110102804102240102210052220032949411010a804109144888666aaa476d0865158f4a92c8a202064257320c8b0070b8af3142ce5899462f6f1536ccf597348d97501443a3c999aaa2153344a429808390b2dc4ac1b01ac83228cbb4155e0953ce211d648da11d3dcc0c8005ec8005b044042a0104285f31261255aeae2a661497118c04048d88ec1e721d42a12126e98f2946cdd05d499d1a2e95890e6862002f62002d822021500821426888cca4446c532aaa4910926802e0c34b951280a4130562f1487786312cf366f94eb62464b28d38320017310017304016c11010a80410a93337444a5888b5242257564601083127166038294350296ba198c7b64a5b9a578a7b9c654c2398140207e11001111007d1080190a520800825250082212988e6676aaa530930ec510c8acf28a382020682430c168b0076b4a733970d4e512d4248f56796538f4e53955c502002320016320011280411214aaa455236967286b768b823760105412389ca605a80689134ba5927214b963b7859c7123a67549c28100118800b18800894020890a925544398a3276963664858777010124257bb0576746867c59123abac8952b3a98c91ba4336c8b9c10e15e9e09cd599990d48a00464d0980ac9a9a4288615ecd2545e2a4d2616de2f114d6e9e4064002562002560802560402250082252ece864a6d310d344666cea89002144a836380f07052e12e936784ad58d734b5178c9634a690533432000fb1000fd0200230200fb0040fa9434359572225243687776a63b501024138ba0b397054692a5a97218c31896b5acc9681cab536749c14020161100111100151080150a9040041294954d10dd90cda6dd19da95c9655a2220c042d08a072694d812281ae1e4d8530ab0856e5c69f2e66b211ad4ec0a0400462002b62001a50081a4298889161ddd920a8ccde55a210040994e44c28a0c31e5e2c5329895b268516f2125aac5d5528ee684852878584766664253330118423603a8696b0b31b29a7454187952aa7c4599ab225a378e19000a98800a98200a98100694020694919993b4baab45a2221cb1928083c128a0d01ca652484d135139ac5abd45b465bb2de0b1241e4c1024026a0102488401884401484800c84401885001884800b05281201c50080c92001e328889155559e732e8a0ccd91d0b249584004d92a4dd4b0e6145056c1da2a6f0229edade632a11da8b08d16a0637a98c2223587439a456688010234415c0872b70ab626891c7463579a135952a541ac836b979818800318800a60480714020310b2331199929aac9c94be45d230082c3ba548532c81e2b54210b9ac9450a30dc14a10e5bd49b934d0c80024c40024c10024c08024a01018a591589c88cd0df269e961a110040d44a2e3018a82caa0d92b26d5da5450e959e61c72cd11ea4a60500807844004442007422006824004422007422005729482002094a0101724003c452a0400412a88007849a4cb95ab21b32144bda93a4d1c400831298d5404b1062c4b6410bcd9a2d9a38a955d63260bd1aa45e52064cd0e222ec54c00018664aa93626a5526a8c2008680ac51526f736ed45182f176b30e4f410d304c3953b192c329ba2221199ac8080d4929d83452205c1e24d3b1ac95c0d1338be533ac5c992634d0b35070f64e64a92aa950cccc680213424390c13701708d6c768e42b53504a8e788f52778e86d4538502002310005b10014280405a14444333322567a859227ac6784010351629a0c432036294186b759ab716a9587cb8c871ab7254b9c190001d88001d82001d81001d80201d4aba21154abcd23b1991c2aab2008391d8b405a519813a9c4d0adc4a34ba4350e1545e0b4aa6154d144003cc4004f408008c08016a01016a4d9994a2150e98b26155508d21c0418d086a501ad42a19132ec55e0e68ec61e8a705cee49e09d6a704a0500104a4a0900104a4a1100104a4a4100104a52754443b9a6c783aa6258875b56696b644010125364c059a0c8a489891a23b7379b526c2cb793ba14677482cb20da65129db1cd0888a4e2156d461ddc0410d489d4260812116985e4ee26e2858dcead319ac6b16e325a904a6aa8892978c4f047312cb15233002086245340a84b9208eaf430736d076ed46f0d44d1436f6ac75402ba3b4229b9b111123321c18083a8921833c96525491dcd40abb1dcd2c2a5c4bb09d5c25ac906666eaaa96cf0444f593490872350c020ac244c107248752b899236cb0ef74c2991172cf496eb69947482442ab0c84294ad6e000191996e2750c7328500186ea80478b586ed14a43734cb028f684ce22ed51636d4831cb2a1a143cab92a9b331a2008410a315852101355ca0d361bac4e3d89c2d44b98d5cb9c4ca1782f92c45332e8000042884270b12d416687640d29140628a64d4ef6ca3468a4c2f22af628f2c2804130934978565c4b7984523332665a59ac311010b4262a10ca80c33b9645362b9778415c71948a89ba5763287a814020284a1bccca1b43c53a52b561b442ab3ac00888094928128dc305c624841be53215b25bd1ae0da1d3d9ace1d4bd60a0100c24e5e262d2dcc9cc8919995562a92a599c042d0496981a0a55822945f2e4d08f25c522d2e9f0c4e288d71ea050082044802044200a444006424aab68666e88b24ccd2f4a8eb515340d0e022704054192a6c98d721039524cb8f714966e91832f5668ad975828040fc2200222200fa21003214a4100104a8838c534447c6956277b336a48716aa401052a42a30c847837cb413276ab997612bc53958cb6195b6928a8140208849099aaa90ae1b80005409c39ddc24a2d30105a39a8632db0bc4951bcb540994bc0cc39308955e4d0c1004ac08044a01044645928164496cc6c00910a9a2e1dd468c660e508212e5211c18854c9aac149971aacf249302650a0400460401f60081f328466ccc84f34b24ac70c6ee6c020850a436e0773960caea31468f75627052942b32d0906ed52c280402c22002222002a21002a153634449849a682722373a5aa7b97743120106952573a0342a304ca17b9c58621987c658196cbc71bc38b4ac14020491080310880290900190880310a0031090015ca14445a133257c1222bac7b305bcc02909848636c90743212ca403a5cb14717598a7b3581a9b567852a6a6204804d81003181004d402031091a4b3b9a4a11a344432a808c990145d44b82cc4028db2511c8ab59b9be255d3292362bc70a0100f08800888400e84400d04800884400e84400ae535a519b49939d3b43b942dcc2aaaa82220089a4012a0654bb629a840bd4b158b13c5d66524cc1e15b94da551408008c08016a010166591e594d1d896088a8e691640419e08c682a4cb1ea291718862e5e458d215e6d4ed508ee5e48502404825250440482541400f41200f41100f41080f214924a88007a48009244009242009241009240409240209248007a0992333c29aa949249b4b2a443bb80811d0cc3862b5e3140533d4c209ae1ca4510ac91de20dd3a2dbd511220049210049208049202049201048a5510ca0e659ea088e912e5d550041885d6a011cb210251460e5d5a8ec5aa1ca0edb04eae64d8b268908024904024901024900824428cc46b152b44d067064888d32c6020a42e96e0d4612709123496d24f4a24d65570eb238f6b092753c482012480812480412198842567774965972533a398482701062b11b308a507293c7545a964b4287b69512a3a98c46543cb9e24040924020908d221914dab9c3114b9aaaa252128c008318bc8d822904922ad923c4b5d1e61b41c4b3d5658bc61354511201048254dd311489a6cdc911d9556222d086c04298662f021902129649205d66c98cec689db24deab1cd49b0e904442735b8c624679333925c57664a56aa01082513ab04a309345c5969a6b18272ca7b818c27b7c1b98694aa14020411200411200291200190991421b42351ccddbb2b9a122ad2aa4b880843a892b85125825ce34931e0c51d2e34543ce5dc8d31b1b96550a0103e89003e88803e88400c8524930a9ea1e25ad8890eab322d9da2acc005454e4ac1af26901a72082629ed14de18ed05d651c608d58d0a985008221246d0af44ec8932a886c73766ea02144a2518166e81086976ce3254b264ad9430c2b30ce8734f3028041109974b5a7ba9763bca88655568801019324286045ca5c80a65c973b4714b9379823176a25634296140208849221b9b135bc1199a2aa3baa98808310c122d3a31855a834bbd1aa14c0cb54d45c0d4dbca59c4c0c0103e266651954ad161cd110d60dd815c04648e0a82166d1e821164185c8e92070995ee9d8ef18d09b26050080544800544400544200543388744524e971924d06aceeeaab4a66260208ca24a6158f00f79250e38c95276d8a51514d7297428e50d75428040ba1400ba1400521400322400ba2200ba14002b933325966457374b22546a499a8baa67c201038175ac09362805746a9a19bc214683b4b87ac2cb15992487aa140201d12001d10801d0880190a001d08801d088015cab384ccb745682332666477755aaaaa726101034928ac0c97650c2763598b6124c1ab4895a3bb15983457b8ac140202c49aa93c31b92d4a22213332c2c30081bc090d852b24842324abcb50995d3c129bd49d4e5a14dbcc098100118080008a62000012a0500120480008a505000104400104800104200104800904403ac529040049020002294900000949502002501000114a8800004a0940040920002289495922250d0d118949dde29a4ed40411a1ea81c926420aef1cb2e44e195a50c6b2070e5ad68c6df28af2a8458b657222a337649545968100532219b21c39cb318251784c3a6b0a5476894079b8a66b873a49a0d1114a15e498890cdd1a5e18980410d55aec290b2414d89e204d2e6b2a059d4a5da06f0726a1f28e8075689537922334368444645a552b301087524c3ab240350a6bac9b17827251a9689b14c67318a9cb4c7a628ced261155d4c88a59c91a4dd6a2140404e897020d72c10a921b1eca8e6ae45d319245d5a29f226d8daea058668b64ead334444a970d0e6a6f340204c635160731928461192e2cb794530e82cb48f94d6b62e90d294c432a3cc31111199b2abd3a4300811a0ce5481938591abdab5448da65cb0c53a2ba522c5e32d1cc0c550a6eb4aeaa89926ccc6985456f08020a50825604b8ec68418d157262d0e38b66f530f429397571277354209400409200022aab088c872cc696444af88d4ef14720208538e258b6f60846134b346e2d16d63146f942c9739074b912550294caba3b43b6413213aa241998083a4990d81ce240391cb50c2bcd5e55c3094ab2d1da2d8b452ce092a04004a0201d2364450c6c89927334f0c6b05288cea4802026caf2085340c928566f18d6550b43276ed670af5943718f6b9542bbdc9335135a221c4a1c3d12900831ba8d603d226503214e409adbd59e094aa9cb3c414e5b125ce08850b92a6e650ccca6ab12f244e020c8a82e1290a0d346c479436f12f0b427790392e55774c45693c209400409201d22864d110caaa864b36c8650eeee022a500f9340f130f0b804372c8758d572648292d45666d58a9738122393332ab1ccbc31ac3c00809aa1954024acb402d4d93d31a510c49bde3c5d2938a5d5c8092a04004a02000224a5466670cecf6e8488c930a4ab69246020e46a29804f01268ac723158cf717928a54d4e3371973834c97558435cd52393249c3c29aab11121c0084b528e6041282d411538cdb51a25a89b639e423c9dc8ba11bcf0a4a89274cd7530e78c6864a44f080202a84f018b4760985515262ed178c36a4f317868f2d350c77340292d224b9b333e4c51db1a196113cc0080a294605ab9b0259355498bb45dc0d612cbd59a64c654ac3dd2092a0400412951000f092849587a6842534446775669222333010459831a0936037422ba3185b72969b87a56ca41bc97a18cb5cba808516aa884e1d21c0000ccc5531a5a0ad70dd94c028ce82d1e614ac6e61c85506dd0b29e461042a70a5554344649537643b38222277701043b1260752390482a7bc961a58a8146b39a89c6b6b9a873759e0aada9cd09114cd5de1d64a64d9804109856272d1e018e4125ae857090e5c60a96acf22b2159ca6a782ca7968ba3637a84496bb7a3455301016525480c3b0b68c7b456a1b9278379186a28a34599472432a01164da18e9dd15e62a588a19d110ccc04308c4ae825c815a911ecd46a5d322e45a9632b2e0960f05ad6904a8100128080008a54400002504a002049000114525666c6aecc86f0b446caea9680204962910048b587280a5372390cf4c331596f34c62eb17944b4744492d412991a1b3bbacca1b0082a414b38655c1843d1cbd94a8a534310d1a5a0ad135c0bba5ca02222000064d668872a5338d8f14ec2488a082f3240822e1706ca553585076cb12c6b7174a721305dd9a62cc14c24c1aa92b32355180b8128d4e3052e5b5b051c0ce39210e44a1bc3ab0921c59ba144f0573359550e70e50e8cc6caa4b32802144a2d0a134c0d52b72e2918566462f16950eac2648f68686f4011933b44aa61913a549b522c23dd80811c0a55816305b122c35d0d9cae3c30a29bcac8bc565449ae5008250010248000899b195113aca12339c29adaab2420081b48c63c1a2a813a0251658c54b3b0d14de2dbb18d44dbe4e5012d324c90eab194e8d088e666022c924640073893700759762f50a4c34d124eaeb476974eab2842200222200fc10800194a4100104a492a04004129233732b528489924445656566978a701049336acb0396654804531c27b89aa21675b88712ab7cb12a29ca62220da55089c898d69d526e9c0441910def1aa0a4821e080dd2ad5a5465d90ed726c4ee31668a60a5534b88874376662252436975011b82206a3829508c26071a59b431c4b793a4795ab39764b48a9c14da9de20a08d0daa90d1255895c04225c90a42f0901cda9eb058966d866d4d20d86e72e945e0eea7852a8a926366222444577786496a01023531c8c04677b24074bab371589a36b98821a95ba9c854639e10da226648c895259211721ca8c8c0419ead71e41c94e26826ce86f1d15b2c508da92a05946e30ca680482900102500882480882500110922c1cd9b3122b4433bb922c80831193d603c5c85c3ab3c0d9cd12a1ac8e255a0d1acd6309a5cc0124044250a49621dccccd9d09619d40405a4a90e2c08db218c1eb2d0aa16669855d056e616d1ea4a407564293753222565889a426801056b483c9b062aa95b0a8617a932437541c6b9178a3184779419000884b92c199a222c593e34ccb43929b0b300825311b485ce1a50249cc0d33a95590ae438ae5d42c58a3bd6520c40044251110ccd99a561a9d888c95e62ad061c0419508e882d2080f11aedc6a2572722c55ea944de71da6a167298604022124888666b6a58d14e654ee8ca8d08ad202064842f01692e074b4a78d430852f96caf235739192c3171974c301011094244333855523948736288645679451c01032a26cb9045883c505b9bc196a788961a2476731baac7b79ba82110011110015108014ca90400490201d2292540800940403a452412800812403a4505200205100e91000036b7ca11118a72b64327595c3028145601753c11cb06b92a487726a934894a38276496832b9c00002b21ec4446ee28cc9d2528b0d5a411405c0ad45831a8a4de24dd609a8a2dd8d65a1cc6480000c52c7213368a6821733494a27156894503705a3b3059a68271267891ba7c1b6295683b0961219d4da6a949590e1d2cce4a8804161dc86ceac314c150aa6d8611c5a269cae2d85324e7194eb270412800812403a450ca1ddd0c995562210c9e5a404211c96ae825acdd6630f1a852c908658eaf1ac6890e31d5b16602a6b786444435365533780101722329870b43a439a9821a576c615ba89a5679b59685c48e1ca1ade8e5a621d54909550e50e00405a88d6e822571a24256249cd32ad9c50cae90699c931ed31a78414800812803412403412800812403aa44447330a1c0002298ad90c9d6570dc82c59441c10c56ac1d8e6920909aa4de0e5da0ad251a2e601033557861022338771072249431c0b52654327b5322a7a98bc160c86a901b10786a956889219000684aa04004a0201d22642a0006425651739309826aaa8cf440320ed6aca04788ca326f9490685633157828f1530768b213c343a2a13bca933222199a9400839a118cd3a02b9855c5120cb42cde50c312b614bdc52a9dc90c400342494a110dd5d9ede48d8d114960e48568041c95932c249d01215e8e8661b2ee144e89a1ab06ce66b225ae9860201a124444868a6a7296b187514eb2ecc4b260209250f2c0a49408c54b8cc356e79170722ea8631936e38d9174c422002221003a11003412002211003a11002b14a4100104a92001e1292a0400412a8800784a09400412920c40040a401e0a201e0a101e0a4004526ec64444a88aaa8770cc020ae46332166a4e05756d162a8f13550836e728cf35895032cd072805100f05080f11000013317687467c39925a36144245b208c0a328027b165983157b398671a985471b6908e02840784a2a3119929c3baa2b3190080a11b44c85a3cb81abb55e1539cc538a145cad8d165c35252c8000010d70e22225468e64cb2b66c482508a02ea361880cf172654693504cf0874cef530063242aaa1199bc3331222b9cd33a8080cdc153603ab5481a5d9a64c3193bd64dc10d64bda0c129424c0c909526e668ab310444486f0ac0212e484ac148640b071978e2ac959634ce72d1632e3734ac797384b493aa191133229baa321199d48083b4289cc049204bb1e3d65a18a942e4d458da435540e3a955cf10890f2cc46668acc4b579284447002028eea52c0874166c4d477904ea93522b16f9570b9232f454d401e3bb135c24ac12199ba9b23292add00844b14a8d03cb03b1ac65615389a5b8e2cd9250da44a5d6143d20c400162551558d988cd889d612ee1ddc9564c4041a692e601d4ac19ef2a871e0d08acc71294ea0726050eb31e69060200b12222200004aa5970ce76ee7904cc2049294a63872d0032ef20c2a0d50486b6e4f97514648d169854ad014c3020058954080082551000f09412800824d9cd088aa8ad14d5a215d50d9804091cc72c28c964095ab25c65a312d31a06cde46b1222a5d96e704378222264965558465333010293477b5a0825062536a1acb9478641938871a69a1b4598900c88924d1216194d9949dd0a40404caa5a01c91821d1e1d6e88e58ec56a327146e4dd1692b25069829a6325865b7444423335901012aa95b07834b0483349791b5a2c81a2676958c7c7ba27696140a00240900e914a0900120880748a508800908403a45290400490201d22924950200250100e915188ad3466e68ccca4a5444eb30c8760202f2474c16640d192a73428f16cf18494b716832f948b79344f75012cb5acb3d11199c3a3cb29c5a0080aa43c1855b8119e2d23c14b24e55ab133d8a4ad48e5325194e0c94f269124cccaaac44a8eee87402104ea78e14640ceceb738348c5157826912963134312b668533c12a4bdbad33d91199c4a4b331c158083aa40cd81b4e13031d20cbc156563892da44e50a2dc1e2152d0082500102480748990b42d000025a1631990a5632bcbd8a8242bb021a63db034c6518951a8c95a1654b0c1e4d2c144e042ed6800007424ec428d16b2ae2818726b008b901703126c48e469522ec8556e30654d612029c5224bcd433313bb9ca412abd9de380831a923853ae582328c2b949d509965cc1609a454ce58b4435530445088eea986ccc696cf54b2b29982d802105465920597408cb7342cf07436b26f07631892ead2308ea55041bca2331d22cd411111b1bcaae40e6280821b916584a1041a2d5c0cb2bbd0cb1dc48dd43a33558ab9ad5407368aaa70af4ecc4564866c8f4d0330c020a6844ce14a58e60ad3743287189936314e2f9735482d96791502540800940403a4523331caa1cb93b129391441c32230082bc5094031923c065a5e1d0a4b65893d2cd0c49e5adcae1bd500b72ce68ccd12a44452a72886020ce5025418840d349786e2b50e36750b3142a72f750c868f284dd3ba1a41b12b31112a3a9d18084a390c38521052e3a9d0e134c5b609d5a4530abc9c64925cb0a91532ee86d06c4a4c448a9666e02109242721964f0812a778ac2f514e38c8a4c367512ed35793424c98ca435a9cb666b85344477738b3306110129285231067a70440675c8ab439bac983253ac18ba1bc56c76ae180808c4b2214432c3b929999a92d2324bd80843a190c8249a3a841a54bd8b4158d2964b60d4b5ad459e3cd0a4100124080748d244b4321bbbb9112aac56349a59b462a8080d4116283caa3b05939a53465ccdb09a565345e1ca0e59ba9550c0803625ea6e95d4e4d1040c411040adb21a25c08ab212cd4d22d0815885ea5da84164c41a5d4596c4de6084400444401f44200632948200209933b85462663783745277599864a5a1aa69010b2562a940367b905a6712359c88417c2ab9c1a843b81c4c73ae1810088494221b2b33549ac999a5c232bbbb808d13812386231d5cdc02895a4e1cc12bb44e3da8e4c529d64e0c04044244110ce040e1c8a84089acd11d0de565686f05895d0c90ecc91e6a30583225ec298225daae6001a27884400444400544200532a4100124080748a5244486ca8ea53052c7474cc90ab08f6300204e6a714c04a78c096ae3257951917228e734308f6d8336b4f5465e4ad14444d13b1c3b1bb1c2bb980a0a28103d6444dc6035a9b954c958b22d548b1aa133aca194e06666f2c90f34ca44452f0b6810aca023506484a0c72406e16314a938388d70f336ca8f1556caf793c30100d095444a62b22874533336a695b481601027635ab094238482391cab75249167a8b55c179b91c63789c211001110801d08801a09001108801d0880158a3a2429999aa2ab2494561353ab0b331a8d3808249193582a1c4ab5e18dc33ce550ca13c2e548dbb94565c65d80940a002094942200241200f41100f41080f4120022949482002094a4800784a4a8100104a2c2538649555424468a36335299787230104b719b702530a349543718a9cb56a9716c28cab86268c1a78baac24d6196919cc888d248e211911554041da0496c32a02ac92d46e0ca71e25d04da8e699f2946de59268087469339325956665444273657801012452a60b340b453436aba175829917a8b79c2a89a8b763c99e1294535b99992aaa222b331bda1b8081430bd4d21b3042a0324de4b8a950ce43955e4d4590e5ca1c4f0a4aed10d104c84ea88e666020c872254167090144679762af952d350c24eaa38934f648b202643d5c991111a99b33adab3a2241d00812a0ac9d412c051a01350dcd423e3c628dc9dc64b3d58b3e4d20444e9068c72f9748688aaab0e4aae90a020d2824b9452812a076436f92d51589026ce75916d7034e72d7502559423473c67a2683444727596b934a601012485a0a574b03a77c264b93c88b196c23c1b29a6c8ab57b8a809658d9ee159d0d10e8cd4889d200419644901258e4190ad2e886615c5e3294d96a2de72ac5e2e6874423328588467533bc2455599773b795010a621156048c08395ba398b253a4c7c6ba82b7964c9a127468aa127574336c888429ba346652553487862b01012c93ba0786863750659ca21394b97c6452a82a7419abc5a7a80918ede1590d294d2654956898041cec4a2809a42a5151e5866dce1aa5a8490e2de3306dcd62588884365775943b66326942a532801074821a40856896ba0568bc92174a91bc2a37cb7921a59cb9a12a04004136ae86c92c88a6f1106466a4f144d4c22016b24590348734c306314188d36aee1344a76b6d2f8e9969194c4b3da995222b3342a4119c93a00831c938d831c465a18533d5e094bac5a954cd23ac20e491d4b04b4eef084b0950ccc729264ac64e0214ae26ced59380f3610ceb722649430764b485188b3836d138224010221005222003194466890b889076f53456d138aef860d54a0aa02284ce54af268009740b4ec319247719374d258d0636eb0d1276041101089011238403368bbb022217a14718c595302604b5713252ca28b67a96104397a86491748a398b6ab9c211001111007d108018ca520800825249502002098448352b555b4372a8777243566647010a9c1296064570c7b3786b3819a4282ba193c9c3416b2c55a8a4258a9edc88e4d55511159960cc0409185e100d89010daad4c6b2e249ee85e4a269a68562d4de5874aa68346635835b525592748a010627143a0b9650a8796ba1823b79473b12468238791ab25c980c8e5adde09d952d66515508dd8d804248d21682cf1031291e5b2854a26ef204c9a9c6b0699e6e270578a7a576c3babc66628b289699920141c535099860a9b60b984572c633b71824a87a47125434239e0951999ded59ce8c8cde1269292468c0419661ca82930c18ede9526c4a33086116a531ae2c65cacd6803552bb4a7b92945388827a49c5717701602a9437ac5b85b07b059861753244a12c61c636c9a4328ba010d2e21488d9d1d2095571b0e4d09aa8041d9464682125422b30ace259e8ad6f1d04da611aa6dc8f22888440044440054420053294820020949e610de999990d672554950de20a15e6c0418e04ae812194195d6a6071ca8d2d0a5c6cf0ecb21306eb0a6a059743594a56668888435222859a010632123b428068708621c59ba47759a1b3447ac5b71c6ca99a1512de9c8889164ccce15a25125d804096868f02508c0d18ae5e8616d859eea165611e721c5a19e7024437682b386492676555433456901087512190a4360365b593796a128428b97aab7842ac953ba9c18cd0a15e72c8e491115e499aaf15c040dd45a2e80f1212a4211a69ac5d4c6d65e0aad4f246ac9e27844200c42200a42400642200c42800c42400562d06488e8f8e466a98aaa652cd554933367110020e4c2d31614ea1086cb3436e98c475036525892f797426ab9164422002221003a11003412002211003a11002b14a4100104a92001e128d92c96e0dddd899a921661090dd696ea40418ac4ea0319e1c159231c96e44f284f116ca564a3246d0d1eaa83664289725a74363883497a25564010829135c0c6a970835b861792a3459b71452a6c8b4ab179b9c000049d8c85d6e084ce15ab1c2b2f125246948e9181cc1d4ec1cda60855ae61c4a81a2e2da97062e785442b2635b64968323345756242919010872a5790c4a330295389ab7c15461b28ac1cb7b16a9868ba00d2a09598de109a5cd55926eca11612c041d164c6c82a14295adacb06268d168c5e6ca2871f1a4d9f288 []
private def s3 : State := ⟨[2116,2082,6400,1792,225,31],(readVec13 [0xa085022809402a00ca024812209084822409202900c242111084841414209104281840a2048c806083021802a805082821402890,0x244121090445022411088604282120a40510284141094049024211808a04481900c406103041500a405082601280925202881420,0x490]),(selectMasks 0x1e0fdd73fffd7a5f0f80 initialPairs)⟩
private def t3 := readTree 649 0x22200209494100104a54000350800350400350080342940c000c0a000c09000c0a00221508200225422002094a4040044a90400412a4400044a940003a10001910003908003904003a0100190100390080382904c00084a00084900084a00221346385a879222246457574880105632c18b03280a493952698a17cb8159346776bca491cb5742b36a002480044c91119ad3a22413ab4c9990083a32e09d85121a1bc15b0ad65c9454c0b5c3c8ae4b453aa92534c08888919d0cd5569a69cd1158044a0e66af01c9521c2d40b2529cd5a84de25adb1206e69b0d163268111158380000543a4369914352466b251067010ba9a728453598473b2ac783a87872c08c284000644000e42000e41000e80400640400e40200dc99328888005e22c94a58119318bc53e28a4053d80b95013421de4d2ad941a34cb18e21aa40490cb2d01210007208007204007202007201006a4ccdc96da268a1d199655524dde8c804189d6b0ec0e14098e5e6d862930694a532306e9912e45e1d530a98a01001901003900803324666aac4894b692ed8ea86f072c76840202a512e6107596b3188f2d642729182ed56f596ad4d6498a905554480401894a8100104a286844473335637928254987c664840103521bc4c08a994bc0396517382abab92157c71846aab76265caa828e21dae488d961515989651cc0404912572c20981cc95dae852632a52d4da1c68f2ee5e8d89e2685562278a7235392439485b666010754813cb0574a26b049691b38ac784235a3a21989c6742cba9a2d295d5a095c8d150d0ce2ed8a40415d848e182e4c14ece125e44a329ab1d45249ea2e72910b19e705402002255020020954200022522252438736384455b79a377a6668401095221a6602470c56cba2ab418397bc3918a485cb9638bac7395a619994c891ca9d0e196a254d1c0418d6486b2c19e409af1169f2e08e545e90e2cec7225055ca2a60758a9c3333222444565a7b486201035652480350829734291a68c7ba75168b98b719c619a7426c9c16e662dc888d14dd5d511a248e4c041d1988e3024901d09cef2a45618c5965ea1706a2e04dab092e783746655867829546432247857c9010623318b0a982a698854c91a273cb76a543bc197a7ba14542b9e218eca8a890895225ee1568ccd1d004095a8532c24941e0da8d31ec5a16624905a9df2e4e1a9e4d6e804a4040044a5420003220007210007402003202007201007220002e51121989c8d54d0a52de1d6496980450dc825d8115e98260ac2c70d5a26152ade4e9a306a2e494af0e88908003902003901003900803420002442a9776d1902a9284cc4e7570a810c8416ee508ecb42712c40a2734684352272ad4c32a134500800c80801c8040199333255446547736b7468658700011a24280708350357694b512b9ac6b389ab927a618a94b43a929c240200c49aa9b44a23badd4324523c93b6498808299120bc82bd065cda414598a32d0b61d2d59c4b10dc32515d1044488ceef0d524f056b28b0d5528e3560264a66b608e41788e00f74d630b9272a430d1592c930294cd2f5024a4100104a5240007220007210007208007204007201006c52094004129915a6ddd4889150d9a21e9440588cca26868a22d085da5418ea72ef240d16816d1e0231d14dee682225434646756997435010623a89ac1028b7b2069a1b8a7453874613a54c759813247b98e2a5cd215c954d18a2ce54041cc9198668256ea194170628a58d0af0612de10e4ac5cd2dca4057b111a95330007996325484a3721361b4b39410550262a7853bb5786a298c608a76712c092244000e42000e41000e40800e40200d4991aaaa123a4b443d2c1a34a8080993543a81dd2a0244dd4e13c365909a33bd4ae589639231dcc1210007208007204007201006866650e199a90d5561d50da1d40048508a6941a4c2c159adec72290f2ae1d0c91c56ea1e68df1aa6890200390080322aaa68c50f330a94e5068acccc0402326487960cb254ce0a16c3450f6683194936f5079254ae94d73c480401895408008252a6c2228b9a5b596549b37c87a010146724780c3b829c0b6a59174a383a65794c9583516a653429a0ecf2da61aad491921de268040d25449f00e111c31e9e8660995054a5a8e15da6c4d950ca40a69132449b65a21300021687893a510b0894384b0a636792a15c73216595704274621c35901289cd84c9285008806c29e16508d8301ee0ca1e865ae1d944108e515daa9e7056e486d8e404ac8ecf6c6a7047694eb35089044e622020d2a52342090e0e49874547890b370ec7738b72c34f16748594c4ca3a9d3db21abc341421b2928084a1190dd04e443cb01c2e3138d25a0b5929d3524c0da9e3cb102400225409009894924929400039200039080039020039010039008036288cde596e09110e159c95991ed006a0c8872c2acd00261c1a5eacd0b145a716961c66a5c6e159530e805555222368934837647a9b01034762781cb0527024ba5913786aba18c4946b98931a6264a594248000e42000e40800e40400e40200d48aa180009410de14442a2d833d3219843ae3450329483c8a19450a925c8a3cd2918bcda0498cb12100072040072020072010068408891a29c1514a00445eb1588e6e0150d4698c94528c971aa5c2c6d9e6001e192ea591e1d304a68902003901003900803326664d28cecc4eea88850ab0e68020c6442b72e06c8086b496ed0b5353631902b52f9152572990738480801c8040191677432b65254366723a35859972a01062441a8a8075302655b9b1674238b1c89acab3cb914735987a0240200c49999adab2111423522abcb64c1a8a00815bbc8ca84192d29e151dd3e4a430c234de20db450b931e3d510923323545774588272694aaa89685350107432a81b9038a052979319a684cb845b674215bcb9c176562a218ce11c89658de291121694e4041d895057280c901194a26acde7260c5aa1e996ca8625ce4a50236a7852377465498444395b60107322814ab06740b6359b619482a757b139c658a812956ca96099a969c8ccd1625c9110d58dc042148984f2c18d02d1926d5a84c9e066e9d662855e32a53265892000390200390100390080354001550801550401550081582aca714ee66688caae9073754022084c4974f4a18a096ea5136c783852f02d2970f4d1392650b30490001c84001c80801c80401aa00052840052820052804054135745732282433556664298a010548749a670b26063225aa13c794895a18b1b36871ca92389b98250000e40800e40400e40200d9000318200318100318020311200291200268a3ab93529191234c31b4c45b808921b2cc5805b930645480a3dc1d1229c8ac3d61dad4b3a9d24c09412002094a1100104a4a4100104b911251be1b1a12ad32c524c9ad9330b31a8083cc232ce0591d622ce4140b92e5d0a535c39d8b4d458a1d94be59120200720100644cccd21d29691a6089c995624e100405895d97024d0b20d4ace5d0695a12a5af2e91e866e1ece4b2789008031284aae768664ea8cc716c5124ab6860214ed02d9180aec16b32cb229646f4f2682556357309584752f44252554337732776668438c42529563410107b82569c9057803627a6a14893bcba1952c4ab1cc814a92baa604131d8c40cc89a20408ad11f1654c42922ad950c95c90a1e51aac4c2d8e680725da1a5e8ae25892000390800390100390080354000850800850400850080883490eec4a6aa70d28cee90854022a64c4137808af2e099210346d6a4ca8715753830592c906f730490001c84001c82001c80401aa00034820022820032804034143968678436555224a59739a01064232abba0c65065352b137894ac4981a3769c17198b8527c98250000e42000e40400e40200d50001d42001d41001d40201d12001d11001a8b33121aa9a2142c53c4123398082a593c564d03241ab2b18e5c399490d5ce48d2de38949b3dccc1280007210007208007201006a8000b208008a0800aa0100b08800888800b4440cd8a88408910cc4111ef21654ae841332194c9192dce242adc631c4a6831a5da21a5e12e8e6050800350400350080332940c000c0a000c09000c0a00221508200225422002094a4040044a90400412a4400044a5402002255020020932a73554247785a6695ca4488885401073248130ac65749468bc32a695162c39bac91b572791b8a56b2a618d92554de2a58a21cd949100440c909d6da281da14106128a4ec7296e64dae9d2495e0d62e65855247ac9225a4498ba46578701312306b745c87203047bc18964a9ac1836ba96b25ba75548929829d30e0e88891d556dd14a6accc05a118e404b014c28094d1ea6d8a286125edb2e851d86d61ca32704d2ce444710ecab246888b4f806b8e0230c605888d60509003872b4f762a752d9568e532f470ac557944444c21baaaa1ab13321ad14008c9938302c343b02e10dcd1a3ba56159b1cdc520955a2a93c909528666444aec90ee4b24d26a64eaca0208ac62b608f86f7450774f230ad152c97035928d185752f8554c2324438752594a3366669554b74b5ba101038252b9046c6456534713c289aac21b7899187ac719a84c6aa624ad9cd1c968da225ce15551100440c90a296e19016c210c5e8a61a70ad9ce855cea5af2596a5844843332227897b45732582969932b16601045a6a67943039cc239b1a75c68591ba7867851b48c12ab25baa122431b1193a15d62d63ddcb3328baac44448081a2b12cc2663258153560da9bc89ac4bdb8d4e4c10bd23d1957090c86c46aaaa5126670f04cc0090c022a840460f6752b0eb0c348d2f842696f59169532cf596d593c19da22111329b3c54b42dd3a22a8d2cc30cc8081cba12c49b6215814238cb56458d35cc2bd5e0a9b9e55b651581024002252489998910cd956eb1d2e22e69515455de25c0419e4c961c19cd160f1684ae7192e84e721c852b066e2aea50ab050801550401550081532aaa65088ee90506d332a40f0ca0228ec065536aca0f2980270b6d64d0958f274430756924d4f3028400528200528040519444232558559a6ab89967616670105342236974a02595a4ab136789c3618b8b27871bca97a4398204807142006d41006d40206e04804d42002541002540202608d18000b11d4adb4908d024229b813c959ca018bad1c0b3a94cc3b528b4015ad4303589c70a10018a08018a0101920201aa08024a0102489001489001304e08d551291e1655e6298004508d8c81d70d56c101a1a6adc62891c4a2ea66921d99648e384a0900104a5088008252520800824de98888d1ee19662652aad694dd5640419cc894502a649e91b228c5172c65ece19631eed8c5231268a9033332226498a55554b8a935698010176227ca0355237b53bc6147988196a474c8a9b648438629814d988890cde69e22cd5519884dc0429d0951e41a3099720a1865d4d26cc591eaf0662ea6ce96668536657b23344294ab2369c56753a01187204ca99640746065b658c7322139a8cb87bc1b59283479c1420021410021402020ca3239b91ac1564dc2a14b38cab0081acba15432583c2163430d49add9c8d3b1d2dc8c51612a3cc1208008a0800ca0100c65e11554e0888d98ed112a6de1800455ce8a5b308014901286de5b20e861a4ded1ed6ae18d254a6050800b50400b50080b50800750400750080744800744400682592a7508930ee6eeccaa002284ac6416b0aee0c9403469257038e74d2557747092e6d651c50200228200d28040d482002282002a80402c22002222002c14555237396a442269858501012436798205225a745861a349bab318769b879ab683567b8e140200c4a49281800181400181200132a1040044a49480800894a4400044a4a8040044a4a84000449a231529c3c9122b33ac43b5d64a0080a1be4d06214412314362d9c3ce51d12cddb8cd2b89db2b15e1d212d0cef446e8a4d288866b10e020c6428b018c692e8751956432ca594b72a2cf1634e56a685373011123c60889393000040bd8b2cd121e329ac108582c5182c95a53ba09b445a4bb64c1b3830da4c0066d56a0224e70044436e34a9286c0a32c906250c56e4752f1420b78e614f12ca1530ae4396d30399bc3321414b1a223255519380a82908d65599220354305ac3d8e49bc12dcdcc3b23c499a154cd0971056b52e8446acc8c6d318a4e021468e6d2e104cc47012c5635128eb962b48b8272e83794a5573c222426a567787b3564633358a9999c50107425a980260b7327ba4a61578cba1c48816943159b8c69342a41999a65095ea89e1e661d491004c0c8522ada724198211d06e14c8b1ced46d6b1ed304955ae5022223334645a7695888644977b71a9b70103a5127840238038447871ba569a6c9b569cba35c7169c6542a808889d10e21de2d4d295a166492a9554041d8d4566009ee530820a60d59d32c4d9d86932ef0ea60c993298222234436a65a47933355b4872993b95010a589197c028364250ab2813c96a4b61a784156b78b7c7253ca815008008922224b43b358a796854437836997c3170102c53476092a4c498a329981ba5766b1ca5ba8c675813b675ba819d4e60958d1e1e4a0c9555110041cc8485281d082616ca5268dc5ae0ef21aa16e8db26e969a58444367322bc49aa86348297965515598888010a65125880475069242a9735c4b3a89b77136bcb7c13ac392bae0ccca589116e5d16e1aaed333250445621a220040dd4486200e6b26ac10f1a49611ea9cda9ec9a6d89711c9726c84666888445190756d68d52ce88aaaca72f202038ac4af2078b68640566f630d39513974f4c28f10b2f874515815511992b25a5231ccc3d9ab18144008a4293ac60544c9d0584d30921ac38dbb62e3995b265b1ce4f102800302400245244427626359b3a95777c9c8b47515588888301064522588304c7074c37b193a5bc61a98a1926c9213bab3a64b020500654020608a199112ad3dbc4342d2b4b0b320083a1c9934601ac0122a948a364dc0a5d3b8dc5d38e4ad4994c102402ea0102c45290cce26215a658d51d8cd5540048509dc941152020c1e2ae9866d671a90986cde6f29a99ce260812001129249248890965599e191aa64ccd29e16d46b3200419085f1cac0a0c14e9b2cec6a5d227162924716619ead20d4aa02999233244887637778c436621b701595ab8078609873b49056213487ac5631c2b6cb21a442c3a9c148c92590e11595dd2a8e5a9a85c0421c854eaec0a5c196a0a59095ee71a10ec61a468d2c8df2e685555722342349a27648a93652666010173687690a58bb25a4bc9b7a8243179cb6c2a8143932ac59c09e5d154cc952289121aa15d94598040d084a5ac29d51d4e8d96a45d89232ce62686dea32d162e670233366694284353625548b986061410173721291c06385a60b9b054b3827a8c7474a1968a594c85aa014020544bbbdddc9c23234611549bddb413c880a862921c24cbd93d848538cb4510e3431c0d58d2329ab11a4f0a0101424d1088999da1ae5e662ee9154552e804194c4c96281164092d89250ec5e2a9631e722058f1dea4ca78812014812013500809328886aa6e4cee4b30d3552aa2248020e842c62c809500af4f1778652b1524f71526cb162d2a4693428040922400522400499000078cc222abb55432678058517c199a436345bc1702510b25193876a42879a7846b8a635286309e124924912221299519abbc33caa4421a2e5b31c8080cb13b450521ccabc55e65942352dc9be30e14118d2dc1ba5d4045452886eef68d26acb4c48310020f246ad16104f2694a6563348f122cb0f43174d82776ca853022a2419929bc119512a2ba21cac8083490c54b8423939cad63dd6309c162a4b5dacd0c3591b25cd044508ca86a6cf3148886c70a4a262020e502c832184696a475732c8b56f106aed974335196d26e53c28040889111000343718b8097537807284462a15b295864416060154068397ab378b9a532ab27398a09549a14020204999a2214b253142c42d12d20aabcc8081bc8b12c381a4021d95a558b2be44bc1bae5db50e1415634f0a0100c26e54e50e7216ca8a971a1dda09d8044148d0e2a52c29c2db09d84f11d60670a9962d92a615890e6882401050080f4480084480064200011084ac8f042458aec175867331694ad6c46e0c4616306298eb4ea8384e35134ea822596130280403a24003a22003192555342644656798835ab458174a10106873327acb054839a674812ab95cbc799b1a14273b94c829e1402015120015110014c944411a49b33a1a3dab29293ab080843a29cad084c339db6455313a9c23c8a515d4e095d2134e4d09281800181400181200132a1040044a4948080089399222632624487c784b555501c8cc950601a23714c793759c0024519368ba73b6a48a8b9c646215bb5783ac11d88d5f24a8e50d489999b0726c06290c417098e1808169861255e890e55e1e7052eb22ccad1e684296ac8bca32235964867572a5a3501014567450ca72389c27c96a384bb154c36319b88b76293829e1293b19d4ab3ba2a9d9b24c9c8dcc4440083920c14c1a83b1d1bccd242b61235ab0d95625c8e529a1551152f0b0ea8c85152644cecf0a2202086a2c463960ec5504cf48272cb072f26f4976952b104b282225291cb911b425c4d3b91dd199822aaa808b43d011aca8214a5b060d1c35ca9b60c5a514b3de5394c6540e4e9506e68454c8aab2d134d3328a6aa020e6c2a52b360e8b7458d627350904d96e38e6917035886c54840a000c09000918579b6963244224a596749a76505553330118a670265362480c3401c3b7ab96a5cab97c817298bc4283a620480044c652491133254d3e42adb83cd3a82ada9c2180989a3b13ac100132ad31d0e5cc26254b48bde5d4e23e4dc1560eb0f4cee54d44978d133634cca82aa666892026087124ca6f4960c19236ed904af458b796a92543710492f582503000302800302400302801c8542080089508801c25290100113464ca8886950cd0eee67904b6af177692f8020c64a3781948f2b46e8d4570af30c3365522a782512d86f8495c48040709366752b7a3842452949665689290107325419b06928c690b465b1738a2437c31a58758ca46a239a0ccd15a231a58d5090ae16a5eaa2864040d085d29c0f08126ca1714aa30eda15e5869e6f2586d549a803266b8a6585924342a977578777c2325b0106341597c0274068a48973a1b26483ba1653c1a5b89b294ca61ca1a49948a0e6e169d10e254689dddc0419504ce9c116420b2e6932c59615eacd84b228d91e522e4a888120011288510cf04f2f535056ccaaab2aac8c36c6668026084a24ac76814912c14b0f73596f872c3916f5625946f895c2504801c262252911126d9d99a5632a01c5cc1954ccc0491cc549d4c211819d4e029ade72528b2ef0546ae24acb28ea0500807448007444006330446a6ab344714ecd68888d22020b08e2648c124b4f6ca48e966b5590cd0363752e70738524280402a24002a2200299033621552b1022a5a53ba47498980a561a74635242b2348ba130b6507119789067017638e1302002094940c000c0a000c09000c0a0022150820022542200209520200225482002095220002252540200225502002095420002251112be2a1d9bbbc2234b1b24bb4aaa808411ab495013d85213a32cd8c51be589cb46565d0a41a8ce5a465416ce90ac89044599952e6ac952e0202c6a5860992e500b97136f4ca8f5032ac6c32f64b34708865381aaab4249332c3aa5a124319bbb808ac9183d3d2b04a01e3c09adcb10dca51431d5ce4613c5d15e4f006658ec04442cf550022366f78cb2928176a6b064344a6434b0ce36086ed89009314ec1530ce3053c295c1c5333bbb1a12c991c3caa22008b1954a0202b9d82663900e433cd5c0d5c91aab455ce452965d00e99931250cd330c684ea6464aaa8e802126546b8a1925726a14a830ed5784d903694ee3714d56830ed4822221999112c4bb3cb9c2b94b19c50db300822b193382581a1413d6450cb2dac8dbd435cd1ae3e48c54ae5508a089124d99a529c9d8ee95565ddd0e04404090e1455c0b2c11d59e84ee5a332e04e4aa693162e4e299ad2a892665875433555684424863377701159270ac7a6509043b78153b9621b49a286b3a9c8c728bac9a08889110ccdd0e8e619561a6d9e8a0c6ddc04115c99e68091611700e09606d9ea6b06e5ed86a7268e32f14eb052a53243884338725949c86667575463cbc0102a561c17053804a668c79c32a48ba42b1975ba9c6473b989bae1480800894a4400044a540200224a690ce15b1f1088d5da211dcd48e08040516132ec27200c9e6289e8a5950e45aa1699f0ed6866d99ee90665a2784a4887295375366244010932621bb0645048667547a913b525c31a938a79b7a89438961cad2158d8d5908aaa8e225a89dc04550e1268031a1c09ada822df24d084e6e144af164edea55268333244267648758aab9394884551501075622358039504b9a88b2c167416a35bb71249a1867c69c9e0cce1589499d08e1156a899e228590040d268969c0dd4212b0a5c652dd996c70dc5b2a2d8660a52e78333646242a9785364457a29a667175010385224790394b682023b8b1c9a7564b19ca81cb6a57c958a012904004129199a221114aa3b3cc643dc352be230d3280849a9136181ad823959520d5cc362d0cdbe3443a0d640d4ba9d50e895464b2e5486ca4b0f906d251100208e56cb02098b58129472430ed62cb2e566f7426c71694d33c199a221113c23b4b2dd29c2ca58aa8083b4111ad01a3024914e2db8cd4548dac33b38dd6429dc324f0666888444f34708d16d2acf48aaaa02076e442b406a98864048f7238cf50ad1538d123752cb10f93c199a221114bc39abb4232ab5d248d28081c49136381d2021949253d0db4c2d0b3cc65c0ae58bd42e501024002252492492468890b0d3644494d6a6cca4f25011520229472656e1084d70c0c18b956468e2b0f3592b6f02e72b8d954c01992db811142d8d0088b29b424a1281830e23990895d58c2d4c3039c54bb2cbb5ad3cc1bc64b04cf29107446668aed2b4b7244680202ad0eb7580e6a10e54d10e3724872cb496592916922d74f341a331211cad9d23b94ad4b401d3a808a2b91404033b15d4b8489d35ae4a31ae0d2415db9cd462dce04aaa666890e6f530868ac4aeacccc020314448ce0cae8728d77254b0f9936d51038e733425787153c119149b224c4253acb23bb99bcd2a8080ca9932c381450493a29d8e2c531dc4a650db39b625d2594f04888466aaccd2f06ea748b0f6874f4020d34a4351208d40768a970246f739634b0f246cae43916d3401a2213d129c122dd2b12a4c3ba31330085b1b9cb438242852cadb8c9351a4138b55c5d09489dc2ce500222000a676f86911992f1028065032ac5578a0e90e302d8c08ed004b83734864b3264814a4e73552b441311b39a3a24ce543dd2ac34b88acd30082291918c5812583caa44c59d33a63b0e45528bb4e1d4629510686c8c451791270caf4a56b4ceaa08802328e464a08c7600c644f838f0b356292cf970d5932b171474422400522400491520201a24000332cd550edda04445230c25508a699171ce5c4a0144ac040a6db1e8e251aada1d0e95e0da1167860400c128d0cb286e6f50ca6aaf14c020252e4a4681556ceb618700c835362b4e6963290d2250cf7202504800825284400412948200209488888e4d51cee29a30d3112956dc8d85ec04219d26e9414ad10c953098566dea06e4f299f04da9e066f21aa83444225388b65a65994334753957010127462cb049029385ba937468c9c6175baa32881ca76b789c088a10cd2651561cd999d6694946300410accdb1e80958f1a2959244df06a5d522e8632e325e9eca78228253654399a6735554769a23577010832561710729593844c2b65793a8c9a67b84bacab1464bc9e149d508d20d125c94e6a9999d54d2a4040a5598706015280e9a31ef10a0e6a8cac65d5e32ed321e6e80022011041c729618b98776bc103844453a598b768744259a1975829301ba262403ba631cb37086294a210d9554890f1a29a11d4df25d5c5e5a40421094c9ea41b1416b0aea861ad0e6d861cd32dc6245ad30a88448007444006228a48a8d10eaaa1218e22d595d45569c04126c8c95e580aa2919189d8614e6ce5471db2520c72dee2a8060400b1246ab0e8846eacc5288674ab0020e4c8642d416ae8f468d7630b452f83126b92352d173712042200222200291252264358999523243b458a626587770101874439a7062944ac7b9c961a853ab52638c16bcbc7ab82a21281800181400181200181400442a1040044a84400412a4040044a90400412a4400044a4a804004499b3d2d2d45bb921231c292cb5e2c080839a4961dd651ba8295c0bb4a5e4c0a32953489bc25e0c31255206730ac4ccf68e4b0e72aaa8880220650846ac6c08b6c08396e51532304cf750f374b53709952c1db112c3311ca3cd43992aaa220088192a3dab5e022b1020d4bb41d98e4bd5c42d1ce536493d4c048accd6ef0a8e76c48ae735534f46023046c0556d0e00d128b36f4596392708a2f58a9966c8aa753c2aa9149d3345cbe2dbb1bb2ab3de180a0a12806134d2d8144db0b9c53c8d3421dc3aa4c511dca194f0532914cee509268884f5776cc2ccc02b247406d4e8920ee7202aec704830c4b854318b7902b4b793c21acc334ca1bbbc14421b292d455350084992b8d5cc3dc3043a95cb09a62b0d961a1b652595d2a63d008886e6f56b10444e876c53488d4ccc643320210ae84ad2d8690c06554d036eb26f83376b4919836474f2b5425208008251322bbc2cc32411564d33a224aac54800989ab81482de15bb3903d8c531cdcc0e1b51d644ddd2a2615108884f3308aab30a6674ea1032a02c8c5464781808a760d70352e5523650cf728ad14e30eb7281a3ccb222ab99441a312abc40c0084a1329942453ab049ab658951b9e0b250b4d3d945ca53ca08664a4a48526cb16f0c7086422e0212eb4c902f4078d64c8d156ea8748a5197336751234ae52c409000894a6e5a215711991e1e5d4cd641e29d41044cc049ac8d09c4d5c258cdc2f051629a2e46b322e5aa9710a272aa80591b277031253a90663b713782a8445a296907b788a1685747123506053a1ca361909c2b62c9811200291200248c462bcbdcaa44219535cd4a345808aba50193e33c4062900b1daa15cd23d1449b0cab11a1bca09412002094a1100104a520800825655659932088992aaadb1d4ab1ba803c234488a8532900dda84131bca563994c324b963921dcda0cf124ca8d06ac95324eeea866c602306840406f7366f81632d490a3654d0a90f868d24b4b57203a2bc25392cb33312299b3998085a1b1109c9b0346549ad3a0c15bc55a28d4ad4dc3aa5bc8163462262848ac168a0a4180250f3566112e4a2914ca70412e8d9748e2a064c94f6c6526a3240660d13b848929e48591bb89bb134222855b483b3c460dd43a3891a8321489aa9b0d9d14ae4d4c072d14cd24ee86a54a88b92356450020e5148c78ad012e8f723268af510b4625784352b96c96730224003a220031194966766384423995a5b75a6180104275832b906943664b7a9152b891735ac2145387baa289421100111100148e1830819aa2a08224dd503512a1441d863e0d591a1d114d3a02c8b1c4aa58388bab4b3aca34a09281800181400181200132a1040044a4a4040044a4a4400044a4a8040044a255487a667642233324835c7bb85360101465938c056ab829063ba819524771c4a54a78929ca3b72b6a41da951090ccd99956d64a25cc04189164a240d1568e0118c5e6ae285e0ac54adeaf2459ce125029467744576b393236643955501074281320b9465a698c351987b246b93a82ab18c7518b45a961ae130e48ccd1995625eaa5c8dd8042115caad418e8f1882559ec6a490c65d2292e070a5c562d2687384973abb6952596333888525355010742314508c0483a2589c7612abc745696319ac192a6786b9e0000ee0495904448ccd4158040a8989e71ca810c8601cd0c55eaae258b126c15b16611861aa52ed628025b44937c79a4b86635537272635660104528116092767495834739a8b6b32a8ca5c14b9823bac79a010cd215e256c8d0a99e6632eee952868040d95c9aac0d5818a494edc5230aeab0e21f06524691e325688252637a333a4586465687892226b7440103492194082365648bac2cb7194a5ab79c8187b56317b89aa21480800892b858c8462b239374a9796254a9742310108465354102830529ac32187bc66b7ca991a5477b61a3b6ca4110e0c8cd0a5e15552669e15654040d9e8485410d418a50a6a0d452e1af29f26daa231ed9ca50520200224e1255dcd52221998d5b132d26f27170004049c8e44b02c1eada321da69246cc97128d22c568d6991daa2a03654822396588874769253477477010893212a706c70a59b28c9a4b136543b65b149a8b5239a9812b2414bca3999421dc25c92d41a99b5b30083b2e0d1b034c641c84dacc2b89a1145e538da51638e125353066484d30c6a8eeaae729508aaa020c744242a074b08b212f55056f2c9304c76d89118366f72840a000c09000914ccd9308888710af6f2a6f4d2790f6012226602486ac256078c96d9148a0eb430738f56d50f256f378a4b51585312322212abbacac34113b2840809a49b0992805a2bcac0395d48b95449b5cb0d46255e5c3cb102400225249244a48c9128886f076ccc6ab34eaceaee000228a5864e10e48d4cea0ce3087537951787179539516737254c199a2b33d342d14a4b9abc1a3c40083211890c281e10241b4c2d3c4da5bb4bd25ad158b2dcd4b00004248eee80b82456ccb920246f0708ce32acf180e5832c94f2a4742976680b34346572b6c13012ab4b4119a42392222abcd2c98a0084194b9363829a04c2dad18b25954d0b58c5b4bd643d21cc089750cae68a68f332eef0d2b4e0220248a4c264e38901360e135268390b94d0ae76d9476d178b34441ab2551922144b11c2cd05cda1300b8bb491adb5c01382422862894a1b5b3ce455d48d9ac524d06c0e6a2ee0aa34592066554655025088a16c337514cf0d2a718e8e624a0d78044a6334f2c219734224005224004910007cb222248a3554306780b54178199a450363471802514b25198b76ac07a9b68435a8637c629a1249244b4c968892e44744ceea66b060d0760ea0228d50e46b6148e124766142cea519950d72ad303137893954c119ac214419ca922aba3b31823008c135bbd6481ba901bd030d24d92c5aa54e4a55dcb42b1ca16c494444666a8a6cf4916aaa6300204f2d0c8b21646046e69638b174e34ad22f915302c96f32c13483a0dd033091660209cd21d409c2ab04a0b854c4be43b2414aba09903659d35d19dd0a1163cd06e490888a66b330af54e403202e02c8d04a653406900475720370af2d4f82d64f6b49172b472c224004224003115530a10114a354043b57c29b147298a836108672751402b4520a97633490767b68c9a5365b196112001d11001889aa6531111232a9b324acb83bb80c80c11de0a1bc83a9313032ddd60c9a453ce498c655aa42dd4d089000a88800a44954cc8ccd1d2891121655590c60041e1944a504254d2de9e99a8d2ca262558ae6f22985ea0e58 []
private def s2 : State := ⟨[2116,2082,6400,1792,225,31],(readVec13 [0xa04501280540194049024412109044812405201848422210908282841220850308144091900c106043005500a105042805120888,0x24212088a044822110c08504241480a20508282128092048423011408903201880c206082a01480a104c0250124a405102841410,0x920488]),(selectMasks 0x1e0fdd73fffd7a5f0f80 initialPairs)⟩
private def t2 := readTree 152 0x801a4a10006a0100645409000095050001048001042001030003028003024002c52902000901001229510000508000c88001c84001d01000500800c80801c80401c90000488000d174569682223a48755b7994a233601084563c61b439067292531ba9c2484981a771b6cac5ab8323bc5a2242000e80800240800e40400e40200d4c219392aab3324cbbba3449d49008821944b3a833d902a918c5cd2623d5b18a1565d1ac5e32d1e4e1404001402003202007201006859dccd4a08d0ad9a0e9ca5515c080458d16532add000ee708146e19eaa1d0a46630ee172898ca96e789008031288e66644506d2b27132c88aee95639002070ac5722095346e8c48f2e3750cab937150c6378f8b6e8b854c2a02000a01001226d08446b2ab88d84f4e4e8d31100536022ac68775140af05609210c26552998b26ceed585631936a4f74c4dcb4c5a4422a999551933ac28088219393b62c5502bb502c0ca13638a54b44d923e4e1da9dcb1048001042001028003024002852520400024ccdd6490a090d0dd555ee266a86a6810058d8922b1680c95812cb006e699dc4f16b11c62ee461f0962d2a090100390080322c66d549176f913988ea57532e0202e84652a74770158a8d70d52af0e2c7314eac2a490ac4872c4804018936637544976a3b878694950079012a72521010469885ac4b04351a66739b839857aa3245384b980d98d55d31671a8d5ddd190e59650404aa0909e406da401611c2d4f22a62ac58f116628c6b0ace1678494120010949248dd4d10dad98aa6d52959ee641222218044de08a29c241a15241a2704ed90a86d5eb2729e88ed72d710a98908003904003901003900803422232ac064676c400e2cf42908656ea0558826122634d00ae4770ad6530f2d4f30ace174b20482001c80801c804019933021041b6c4312c5638b3279a428560971736cb276437a69158819ba05b241053845382092240400e40200c8808819025dda48c11bbbcd89832d2544b94b2b0b959b3a432900cc21c28da9854101a4d03e0cb120100624d98908d1dd569a15225e2c00d004594c8a428299d6c965d806cd225a9d0eeb262ae0d1e116ca6046ea4886cccc4e6b0892546b4006c0230ea4481418ac968ed7014272f04aad7539396e395366719381a94a30e30d28904d05a01c3bc49a54d8d92b4b42db41bb208192ac80d102359952052c60cc70488a8eef72f4b77840aaaec90023308664af04ca140ec8182750acd1259558f02487536d2693c4120010911146c30c01741b3306a01585067628245b793596a2103a5c74a8c9756b410930856a87946c0b319e10cd65b1dc8c8d11995e62aa9d445520040d6a49a88580dda62daa2f20c9167105c672f2c9e1251eea88355448a344667b3865959087b011a3012437262bc15054646ba709b8c53a257b93c19a89817c86a7a0140200c4a81200012a0a00020900020840020600060500060480058a520400120200245490000488000914a8080028040048a777555832669a759b328a66575a01404321a6c870b65b7907638942b13984c4281a5b123ca2593c9e22154c99e8a18d6e1ca65405010c85d96602d96628224e9310e85ec49951f04d9c8966ea3897119bcba99734143230008589143256080a4b1936240c9567aa4726b2a51736720403169022215564ca9a59d4ddca0999405010c85d8962de940a01d926cde84e612d8a8514c5aa6d4e65033355522259326776b298a34414440105684a7470387c53b24b86c79a1689c961a5b8ab1922b9c39e0ac91124d908d22655568e9d1dc5dc040a0d859f2896410955ae8e6e1b2469e0e1506cab0ded6252784946b3585b85ca7725899b42aa5a8a3010164324a7c46576c9059491b7832856ba6932b7b31a82523a220900020840020500060480050b3122119a4b35d5a42e44d320aaabbbc3b8081a4a892c3831dda329accbe550d9644390a5614c51c95635409282400212888ce6cf8c94b76b3952680222b313326024d0a4e4332e81700995606d30594eb167183566ceb594a694c412001096623357478a63a74692611499590108475132199064a3b5569a38ca7824b821b52a6797243b96218e4c964a192c9e1e604515dd540419168cc85dc226e6f29a689d1ad44e1905ecf28a24929658656a2333367277468a991488820103284165978063729b3ba7a8245b17569521a84cba6459941281200012a0a00020900020840020600060500060480058a902000901001229490000488000914a8080028040048cb1cd94aaa3ba331995556395c41c3c00832192c5081bd55b2ba9c10ca5ae32648bd4b125e28c4e15a1d31112f6f48ee8cc664d66504cb20214864aac330f612c51472f828d4b76f290ac842b9079464f2c2abb22199a31c4cbd94d19293aa0084339290d02b51a4949960d324dc3b45ae55ce0c22b8d9d34d04446aa96eec8752aa864ed344c8d2cc02030864ad804eb0b64f95283706cf153977314c6638e93951441113ba42d19ca13b4a99a594931b30b0083b2a42b4811ac3d99abd8c635255e0c95d0cc648d43a265510911cccc88a0da564e2659115dd2ac720040e15b0ae412a68dd1891e5c6ea195706e2a18c6f1f16dd4a883972665a866749324482985770106432514c5964b64a0a978b371a25cb8953a12bc878bc39220900020840020500060480050924a9ab233345d5ad19a4a6442c5c43824d008b39299c52383182c23100965d391dbce4a2c650cd15e63ad50928240021292239245246663c8774443a85975247c09901163754a7890a64b5c0079812acb35342a6835b819b2c8c67a6088a51d55255a19194c8dc882998046514c8ddb20ac0128d432c699d262cb2626d85e296d0e258366242347756884a8577695835501015329245a067b82a7786cb31495aa4396b9bac13896b296144000c9cb2146709dcc6c085d1991a95e8c225e195d102dd242cf18868a2c558e42c54ca4e6260824002128cc6684752d30d6e554b2aaaa092022ce90464b580d4e6a010a28f67484d2f737183128570e73023ab4349111caba19bbad3889b53228084a2c5c10930391e23dbd56345a1ac8b1d60cdc4e2d6194e06ccb4f44aa8ecc4ef936667560226030b0694857820cae1732c112e944b794e70452302692e8d34281200012a0a00020900020840020600060500060480058a90200090100122949000048800091958b76777666832388992555aa78a3a014043251a165785067970528b34a483acbb92c463b91c2c26a225e1e148ca6aea3155589edad9c805068914c196480c2d56f1daa52618a8e84de321c659108e5876865abca236855c7b97a995999201408425319a0c5380cb56968526137a487b23a76214b423981519a0aa0a50d8cce1611ddcca2a40419509c46f1e8cda60099d6e589120d6ae9606e52a5e70a608240008210008140018120014290d56da619110ce92a22e54f2b1f00060049a09d44b014e6a55200ddf2ceac65b2da1529e584ad20e80b867656b93aaa7a5252797992014098451319580aa7950a88b6486723b652134362b4238e1e9aad5a572562332cdea4d1554d0444cd1100481a09e4944ddb1030f01196a2ddeea5a06d522a5eca61aa0 []
private def s1 : State := ⟨[2082,6400,1792,225,31],(readVec13 [0x902480a403090844421210505082441120850308144091900c406083021808c015402901420a0850228051208884422141090844,0x141094049024412108c04502240c806203081820a8052028814209804a0249480a205082821408a02500a8032809204882421208,0x92048824212088a044822211088604282120a40510284]),(selectMasks 0x1e0ffd73fffdfe5f0f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[6400,1792,225,31],(readVec13 [0x81840a20490226403101840c106043011804c015402901440a105042811404a014482221108882428212108884241820a1048822,0xa8052028814209804a0248122a405102841410a0450128054019404902441210904481240520184842221090828284122089042,0x2481220908482228112088844221810a08484221480a20508282128092048824211808a04482220c80620308182]),(selectMasks 0x1e0ffdf3fffdfe7f8f80 initialPairs)⟩
private def t0 := readTree 241 0x90a00010880010900010840010600050500050440050480050500110480010440c6ca4a08008a04000a0200265288001a84001b01000300800a80801a80401a90000288000c1500805828000822000824000821000818001814001811001812001814004812000422005421005620000610001f3440001420003220007210007404001402003202007201007240001220002a4000b208009204001202002a0200be504880084900084a002049000048803a91210001180011140011110011120011140041120001110074110330a80000a20000a40000a1000098001094001f2450000444000448000442000430002428002422002424002230006424000224006222006250000244000248001e6231a2aabc34911299b1c3a3c1ca300809594d852161029d29ce6350bdcc54b3a465c38a59b5363acc1a652d60a10006c04000a04006a02006a01006a541080041200220a002a09002a08802c0a002409000211002a10802b1000051a04004a0200050100b50400b50080b920000620033904004902000502005501005500805828000822000824000f295100000941280081240001220626509080009200209100e890818a1081985400005100005200005080005200205100e850818e122800022200022400022100022400422201d221031821033214004212000211031811033128000122000124000f30888d6115d9911518cdd94040c8866820925c20f192055a9e4d71e45aae5ec6152ad71ce092a2e68534652229342778a49429a6660103571860b67c7024629b75a42c85c3b198a81435a9bc9a183427c8a2115a5e22115dcccd8888a1256ab14041888e0225c80dce2945ee1325ef245519146a5af2f2854d9252f0ea04424768355557643683b2292673c010125c9a045b05842439ba6c78c3ab7869b621379a6718a93c249c5a810880150840148c82002282002a81002a80802a80402c22002222002a21002a20802c1200220a002a09002a08802c0a002212002f94a5000da4800da81001140802d40402d41002d40202dca0a40040a201d0a103109103609400409201d091031724868f3144e6ecccc4aaa02028ad20c8eb4ceb6c94f7250665235178f315668456307395078a930219355c0888821d2193332cc8ae02b03b0a9533dd9504239d48439a14843d91a21b9459a0dd4b124000d408008c0800cc0400cc0200cc0100cc5999661d5d6591110cccc88880418c88c19120c10b16c629e47295e6e16872e25e256c5daa5f11670a04004604005602005601005600805526674f2caccae44a530e6888870020c6496086c570a8b837314f8f2316b530d42ae433506ed64a93540280401894c08008c0400045208802c0a002409000211002a10802b100003080193950080b920000910032610033904004902000602033500805828000822000824000821000824004414005412005f295020025010001154400014200644520920001224800824403a22406422800822400082406615000014400014800014200014800814403a124064122064128009e48a00008880008900008840008900108880748480c88440c88500108480020480ce0440cc4a0000488000490003cc091032124464a86ac934b12cc668ad30020624308f650c40ad40b4718d6952f348e2b16a879375378f0d2e5940291aa11a331c4b43bc2dba24d280830944a052ca5823e3a35958c1bcd0e11c5d2e11d0b2c9d6329b95d20ceef1274aaa89674cc696584af4900202456f00eb60f484b315226ed176d3065953062956c68b2d886b93543334bda99a29e2c24b393b9922293400809123e031b834d2539cdc50a1de2a5d2943e28cd432e54dc31c5e560908a00208900020901985400005100005200005080005200204a00d04900d04880d04a0020490006922800022200022400022400411401a11201a21400421200012201a12800012200012400012400412201d112032f302440684aaabdc111a11a14233c4c88012c98b8dacc2d60cdb945021db3e041a53db24b15426351a532cb110ceeb57242e43042934c88a060462e8c8b0f618f290148a265936d936274ca75902cb394ec4b13821080289904004902000602033500805828000822000824000821000824004414005412005411005814004812000422005f29280405c90000114a8100128080008aa2000012e6d6a6aa92d10e8a6444588f36c70020a25241192560b194b06c296f523678d48f12942ce69536d8c7175542b3bd1a34233a91113a9aa24200850994c63d10428121c0b5abcdce18b538b52449ae435cd2925ccf0558d268668ab2f422220000648b171242f60f86230ca100b94486af2996c552f788c5548f26c4602d445433c3292a21b1399c9951132a4008389ad58229e2ca105acde40d3b34895bd60c33a49d465c9a14e510a0101624cccd3119916a1c888956966d90c66e4041c48a420e481154d22c6b19e5a9e0532f26de961a9a1ef1196cea850080b12acaa8869108ca6e75844452718a83376020c24f640b1610924a78352ed72f966cb592e834715192ed0744958280402c22002222002a21002a20802c1200220a002a09002a08802c0a002212002a11002a10802e94a4100104aa2001ea10032910035a0400490403590203550080b92001e910032926eb4918f931244c8666c88ab731444020f436a185298104b2d864d74306e832f0d6951974ca6c2b36472f95850200248201ac8101aa80405a125a4394569695aa3444526788882301092178b82940c3860686b413c5ac75b162953c7b219ba73437caa6240804d40202c8a23a47548857b23a24496c836559a581017406c18a549a52cb18a5094c62b3b9037239b78c2b96374268aa809215a694a610cccd11a955e80421845e411cc2ce52ce5166858a2a249daadd588aea171528ca6060080712919b14920dce55a14954d12189dd9cd1c0425049c2d9d69b25140edc492ae0db2a448d6326eac86a260ef2ab056a47346a54952773233626601048921b0837964530a396812495a7acb126781a8ba9b532c7898130200230100030080099502800902400084400a84200ac40000c20002c64800024400058400ce4100124080024040058040ce0a0002088002090002084002060006050006044006048007ca540800940400140200265510000508000914122002124002128008124000122062a44840004600044500044440044480044500104480004440c50440cc2a0000288000290000284000260004250007c91400011100011200011080010c00090a00090880090900090a002109000108818c08819894000091000092000798564a66c70e88c68aaaf0d2f1528c02064535618495506a8a0f2d6358f31936c30550e8366d82caf3698b5020940040920000910313290840cc4500104480004440c50440cc2a00002880002900002840002900102880742840c7091400011100011200011080011200211100e910818c1081989400009100009200009080009200209100e890818f9884c8af06667328cceceaa020c4652b2086a07728d574b02f8498e36550430f2c96ea35131472c5b3cc1c2088893b392221151c828398b12c048905c38ca4b5921d3d62cdb1c1d3b2e4d92e4522544f09049000091120321110321140041120004120334110330a80000a20000a40000a10000a40040a201d092032091032094004f245000044400044800044800844403a42406442800842400102406625000024400024800024200024800824403be604881909a2ab5c339873987298466344010957246b0ac603ca45c3bc21985b71798b25a3187466153242679c229e19a25508d148d5dcd95e51004058cb22429301d951ad1eca04da6b0c4a16e4a14edeb2a6f10aa804122002124002128008124000122016a44840004600044500044440044480044500104480004440c50440cc2a0000288000290000284000260004250007c91400011100011200011080010c00090a00090880090900090a00210900008880588a00589400009100009200079927084aaac70a4486c677532ec88802070e4381785520a68a8d7194a324e32750ed975038cf34d6e90b4821080289904004902000901031601033828000822000824000821000824004414005412005411005814004812000422005f29490000094a8100128080028040c4caa200001282500102480002440c4ca4210331140041120001110314110330a80000a20000a40000a10000a40040a201d0a1031c245000044400044800044200044800844403a44206284206825000024400024800024200024800824403a242063e6234a2c19111b2233b9c328080a915c382144e5203a61ab5d3c9d8cd342d318acdc2c39dd161cb0504ecacc893504670ca6736a80210e65620c48740c789783316af53424f0acf74a3298b894f258d3c2cb3da23b1ac91111c9d343c22bd0080c1954162184c0163e45a2b4b3d65c9acd0abb5c1ad8d3a32a152090cea6b0aac874d332674644450e88020ae425612a613884729356c28f142b8d16ef0c35876d56f189535020940040920000910313290840cc4500104480004440c50440cc2a00002880002900002840002900102880742840c7091400011100011200011080011200211100e910818a1081a09400009100009200009080009200209100e890818f901103424590863280569795a6237881653792785294631637824546c11a92e0c888d9119dce194040549ca02509542d11e8f159e2a6ac64da1718c6ea61a24ded2486875b97922223333555984b6401054327830a290293c954a671cb8c741a86b18794ba6ab165839a11999d5254a43b5d291115bab44ca03ade008d1914831c90519848a3b5ae430adba465e352c23c5e2b3ca246570c6668a8ec8f2711044450b2cef280206a4501072409150e35278d6b923748acad432f9778f42ac974025408009404001402062648d91dde0a950f0cc8d5d991ae52dac042995ec21a9e41cdad32604968906e4f206ea514b166071288f22a065372ab522334944847665298301017468c03240b2363a89b2675bc1a958775a1894b69b75a2ba9c0a22d594c95d5190da4d9c88ad0e004169e52821582150acf26049e9cc6d25b2c6b0de5b26c690e3280828000822000824000821000824004414005412005411005814004812000422005421005c29482002481000115240001220064452a04004a0200022a8800028400c88a4124000244480c84440c84500104480010480cd0440cc2a00002880002900002840002900102880742480c82440c8250013c91400011100011200011200211100e90901910a00210900020901a09400009100009200009080009200209100ef981220642619d55508cc8d9199dde25490041944ea031cee4d59d425c66eb2092e8865921230aaca55229cea708a68778954234523566375694401017324809a4c6075474b62b81379a3c1285b99823b6a5a9bc5caa01299e8d555590e1a6a4ce4c888a1d100414849ec194c25708e526ad851e1b285e12c5e2e70eaa19ef0e6aa05388764777b5a2463362663949a285010781290ba76608b9b9738c294153a14b523c65149ac4cb82534ca8120920001222406422206422800822400082406682206615000014400014800014200014800814403a124064122064128009e48a00008880008900008900108880748480c88500108480010480d04a0000488000490000484000490010488077c80881a12353c92b0419bc844132c9ba38c12a4b0c1bb2a14b3c12a36012206426ddce15988ccc9199516550e00419ca48601ce4269adcd950709ece0b0516a2ee12716a051e6a608a68778954234523566375694401017342809a4c6075474b62b81379a3c1285b99823b6a5a9bca9c12a04004a0200022f4a68644ae70cb64c8688ae4f52d74602033098175091476e0572d634eb8ca39269178b4d24ead85264d1544cdb5442bb253c999991112a4b80809a92021599e5c901cbb0e2c255be522b458c52b533e45abb4e0a4a886d4f2cc8f15467064a44ca98020e625374ac60c944159571832ed9242af1638f69072cb69315441931dbc92abd42233323c412e62551b5c6160084988e05b64535a6404b53d1c22959c148bae125cbaa91d4ba535a095020025010001154400014200644521140041120004120330a80000a20000a40000a10000a40040a201d092032091032094004092000d245000044400044800044800844403a42406442800842400102406625000024400024800024800824403a224065e4044094c9cc1259e29521c1a4594a10e18dd16485259c8d618a550db0091032124c72c8eaae6a54d088866022c912415240900966978d62eb913434d12e4aaf747956e654b2422a1ab411119ba32a5143cc3008245c9d0521de01bcbc9530c2d15e0baa44d342ce0bb5b113acc14c8b32eae4668b06c4769492e4e0210c426136e78f26808ec30574b2578a2d156a30494cb0d68f93c3654bd914a2399b08220819881142c4da88439925c121e25992e300dd3bb0a864d0d2cbb3d349234f0f0a8c4f766668e4aad29330f4648d8020b83461747360d35276b834f70c85852290f48f902a4c64b1748003 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := []) dictProof t4 s4 (by decide +kernel) (knownNil 7 0)
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 7 0)
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s4]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h4 (knownNil 7 0)))
  clear h2 h4
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 7 0))
  clear h1
  exact h0
end SupportCertW13_H221e

open SupportCertW13_H221e in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H221e : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H221e.solveLeaf _ initialCheck_H221e SupportCertW13_H221e.v0 L hsize hlin hL3 hhas
