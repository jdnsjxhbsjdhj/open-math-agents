import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2` (`n = 13`, 1x5+1x4+3hit4+tri+{7,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222d5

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

end E19MaskW13_H222d5

namespace SupportCertW13_H222d5
open E19MaskW13_H222d5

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 6272 then 38 else if m == 800 then 37 else if m == 1344 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6272 || decide (rank a < rank 6272)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 6272) :
    rank a < rank 6272 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6272 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6272) (hne : a ≠ 800) :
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6272 || a == 800 || a == 1344 || decide (rank a < rank 1344)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6272) (hne3 : a ≠ 800) (hne : a ≠ 1344) :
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
  (s.fixed == [1344, 800, 6272, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1344) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 6272 || a == 800 || a == 1344 ||
        (a &&& 255) == 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 6272 a) || !(compatible 800 a) || !(compatible 1344 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 6272 p) || !(compatible 800 p) || !(compatible 1344 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧ Disjoint b₄ b₁ ∧ (b₄ ∩ b₂).Nonempty ∧ Disjoint b₄ t₁ ∧ Disjoint b₄ t₂ ∧ (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, b₄, hb₄L, hb₁5, hb₂4, ht₁3, ht₂3, hb₄3, ht12ne, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hd41, h4hit2, hd4t1, hd4t2, hall_hit2, hother3⟩ := hhas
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

  obtain ⟨z, hz⟩ := h4hit2
  have hz4 : z ∈ b₄ := (mem_inter.mp hz).1; have hz2 : z ∈ b₂ := (mem_inter.mp hz).2
  have hb42_eq : b₄ ∩ b₂ = {z} := inter_eq_singleton hz (lin b₄ hb₄L b₂ hb₂L (fun h => by rw [h] at hb₄3; omega))
  have hzu : z ≠ u := fun h => disjoint_left.mp hd41 hz4 (h ▸ hu1)
  have hzv1 : z ≠ v1 := fun h => disjoint_left.mp hd4t1 hz4 (h ▸ hv1_t1)
  have hzv2 : z ≠ v2 := fun h => disjoint_left.mp hd4t2 hz4 (h ▸ hv2_t2)
  have hS4_eq_z : S 4 = {z} := by
    have hmem : z ∈ S 4 := by rw [hS4]; exact mem_erase.mpr ⟨hzv2, mem_erase.mpr ⟨hzv1, mem_erase.mpr ⟨hzu, hz2⟩⟩⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by rw [hc4, card_singleton])).symm
  have hS8 : S 8 = b₄.erase z := by
    have hsub : b₄.erase z ⊆ S 8 := by
      intro x hx; obtain ⟨hxz, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => disjoint_left.mp hd41 hx4 h
      have hxu : x ≠ u := fun h => hx1 (h ▸ hu1)
      have hx2 : x ∉ b₂ := fun h => hxz (mem_singleton.mp (hb42_eq ▸ mem_inter.mpr ⟨hx4, h⟩))
      have hxv1 : x ≠ v1 := fun h => hx2 (h ▸ hv1_2)
      have hxv2 : x ≠ v2 := fun h => hx2 (h ▸ hv2_2)
      have hxt1 : x ∉ t₁ := fun h => disjoint_left.mp hd4t1 hx4 h
      have hxt2 : x ∉ t₂ := fun h => disjoint_left.mp hd4t2 hx4 h
      have hxw : x ≠ w := fun h => hxt1 (h ▸ hw_t1)
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hxu, hx1, hxv1, hxv2, hx2, hxw, hxt1, hxt2]⟩
    have hc_er : (b₄.erase z).card = 2 := by rw [card_erase_of_mem hz4, hb₄3]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hb4_S : b₄ = S 4 ∪ S 8 := by
    rw [hS4_eq_z, hS8]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = z; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hz4; exact h⟩
  have hf0 : label g b₁ = 31 := hf_b1
  have hf1 : label g b₂ = 225 := hf_b2
  have hf2 : label g b₄ = 6272 := by change encode (b₄.map g.toEmbedding) = 6272; rw [hb4_S, map_union, hg 4, hg 8]; decide
  have hf3 : label g t₁ = 800 := hf_t1
  have hf4 : label g t₂ = 1344 := hf_t2
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 6272 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6272, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 800 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t₁, mem_filter.mpr ⟨ht₁L, by omega⟩, hf3⟩, rfl⟩
  have h4_in : rank 1344 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨1344, mem_image.mpr ⟨t₂, mem_filter.mpr ⟨ht₂L, by omega⟩, hf4⟩, rfl⟩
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
  have hm2 : 6272 ∈ big := by
    have hr : rank 6272 ∈ big.image rank := by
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
        by_cases h2 : a = 6272
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
  have hm3 : 800 ∈ big := by
    have hr : rank 800 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h3_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 6272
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
        by_cases h2 : a = 6272
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 800
          · exact h3 ▸ ha
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 h3; omega
  have hm4 : 1344 ∈ big := by
    have hr : rank 1344 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h4_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 6272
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
        by_cases h2 : a = 6272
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
        by_cases h2 : a = 6272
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
              have hc2 : compatible 6272 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
              have hc3 : compatible 800 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
              have hc4 : compatible 1344 (label e A) = true := M.bb _ hm4 _ ha (Ne.symm h4)
              have h := hcover (label e A) ha_lt
              simp only [ne_eq, strip_zero] at h
              rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
              · omega
              · exact (h (by omega)).elim
              · exact (h0 h).elim
              · exact (h1 h).elim
              · exact (h2 h).elim
              · exact (h3 h).elim
              · exact (h4 h).elim
              · exact (hno_255 A (mem_filter.mp hAJ).1 hA3 h).elim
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
    have hc2 : compatible 6272 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 1344 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 6272 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H222d5

namespace SupportCertW13_H222d5
open SupportCertW13_H222d5.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcba9876542310cba9876542310bca9876521340bca9876512430bc9a875621430bc9a875621430bca9876532140bca9876514320bc9a875632410bc9a875624310bca9876524130bca9876531420bca9876542130bca9876541320bca9876543120bca9876543120cb9a875634120cb9a875634120bc9a875642310bc9a875642310bca9876521430bca9876521430bca9876531420bca9876524130bca9876541320bca9876542130bc9a875643210bc9a875643210cb9a875643120cb9a875643120cba9876534210cba9876534210,0xcb9a875642310cb9a875642310cb9a875643210cb9a875643210cba9876543120cba9876543120bc9a875642130bc9a875641320bc9a875632140bc9a875614320bc9a875643120bc9a875643120]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s3 : State := ⟨[2082,1344,800,6272,225,31],(readVec13 [0xa01500648121090448124052018884422209102880c14209104482140c20510246083021808c015202841410a04500a441210904,0x6803081820c08602300924091048424110c08504241480a2050828212809204882420c80620308182a105042811404]),(selectMasks 0x1fc3e943fffdfe5f0f80 initialPairs)⟩
private def t3 := readTree 669 0x248400048200f229282000281007914930200030100791502800102401245282400082200f229288400088200f229290400090200f22922222223353895444465399ba8b111016047108122334702a3bac7659b87a95bc8698536a7c56918c45a7caa0044450a16e0000195211aee4d69d1a8c846482f02424a158d2dd1cd61aae8e115c9a0a861b1c268022227a8ab141511646676890243559679002a1c1066138ba479cb7c56348534ba8c783cb97a819c119999991113ca2aaab54228c0b00c90420d019d92b902d23c634dc648d5bb5b23cc653b48a513db2d00aa2aa66672e8444548c802e60c8500aa464860ec92e357194c3730b0292ed5635136ead120222222aaa933994d931c34c931980d28409882622bb22c04c315b9e55bb10c49cbd59a3d614b29455d1088888aa4f14466653731552cc4c020c06ac3086aa74e96922f0593577942512f124e2d8ae96d8474f4418888d3523b61999aa3c4e42ac2aa00b81512830d0d1e01c9dc63aa4d949323dd45ce3c1323245ae249d3091111111d19baca2222cc54c2dc60c1a980b82434018919a601515d63a8cdb65d4bc32acc5e548b5aba4b3d560444446666eb4a90b4cc9568b0020608e38ce4473473856942b2d0ed6b428f034d09330e52716b3418888aca2c4a1999a3b435bdbcb00c0112960288a9b01c9dbdc24956524bc5ab4a3563a3453db51cf042444488a98ca6666aaead1376d7683288020072f6e904487658a751582cf2596d2314f42af38d10d56a7359602520800120401e45231333385974c422225455a6b448b90100265ba693752c38524cb813a7971c4869aac981b6717a94b267a60e4ccd111894948a55de1da404100c85ee0d50a8c9e2945a4e29ea606dd8a6d685a31b2512f25833333322227b45555678451816019208b41a03325c205a4786b9c8cb1976ac647a8b976914a5969c0ccdcc8889955519619d2611a5004080d4522ce8aa6cb1d625945d2a472191ed2b2ce285ae25ae670011110000543799c353b4c854382a6a19b82810091173096457239b7c425b6a2b3a465767543749c1480042810001410041408041402042410001810041808041802042210001210041208041202043491111122a232b999d2a2bcc480b019d483c91221c92a54530e3dce3aa0db40bb2c5d8c3539ac5d4e0a40005408000a08004a04004a01005208000c08004c04004c01005108000908004904004901005a5110d11969c544888945e62c40c1821a26ad30a8850486cd95e728d972a25e54dd2e31e4f05ca167042200213408000c04006c08006c01006a40007208000a04006a08006a01007108000904006908006901007048000844007e4888848d4cd9511114d5625e405810a01de0a8cd24816ae5a861f0694f2d9c65adeb2c5aa0d2256704a0500004a4a0900004a4944200009444444ca8ca6666acab16f46d0e68888202013226904b886e46b598ed2315714ad738f345970f62d516b4e9580000298b4911118b2adcb3b1a3a5461c4ba00109395be140b1a2cd2b18d5c48b1c82da2b45050cd04aaaacf0d4444493173328c892e62602a06e30874b605205254f0c837466ec9977094b831746d4d3854812aaab3c35911123454cca3222418d980a81b8ba1e2a0148144d54320dbe09bb4565ca29e45b1d134bd5304aaaacf0ce44448cf33328c892626602a0662e870a8052052550ed8349634ed67914ed6b916956d3454818999a14512aaa921123cb4ccc38a3b80802a314bc99dad3592e1e50da43e09243d354649ddc50b4abb531044024c0101a90401a91001a90801a90101ac4ccccd1552c8889611a1de9268580400985e9acd7149ce09c5d169a611a462ce926d6252eb2ca1e6786008108840004840104820104808105200000cf0c8444486e6e998cb662232b34474162a1002483392f8c8751750a76ec90d6290eb94486c344300401442000242001241001240401290000076874111143836c49c5322295ba13a6925009214291bc67453a8a853b674487c06872a71368a020480258020154800154080154200154100154020152080152200152100152020150880150a001509000b899b19aa22911122aab54ba80801309c3c9a2a1531abcbaa0b54630dc3d41cda0d5c3c924d64a0c01006a40007208000a04006a08006a01007108000904006908006901007048000844006844005a400002d14d888890e1ad0ccd96466b1071c5400a08cae6628d1add69d8c51621d82d5a1e90c9d668502800102401e45282400082200f229288400088200f22884446930e9588889661252d621660cccd00581e6e0dc44c0a00a49b1295a6dde16b11ae5722de92cd297298ac0211115869576222245847477b586b01003843b711aa27724279b568ca3a38564b945689bcac9a5362a20844465e959cc8889525e6dadb14ccccc06022912cd84408c0a48eb195e6d325d16ea1ea319655d931e8aa04a41000240803c8a00000c3a7cb42222543863b9cba918a2354916007290c97634c576a861b4837557831b64185b27c9e0c444d554d11259ce21d1e58040814856ac51520ed319e6e88cf25a8adca9a0df262ad23164800001111325632b5b69b732748a86959640013701717453826a9ab254968a53b2042a3b1c92104444908a95a51ea6d71a1dddd8040c20d49d844aae8a26af22594d0e96e618a25969d2e70dd2684a41000240803c8a442222686756a4444c6f0f0d710ea02080ec716a2265324656934caf7958f308ad90af4c92d316b55402088a22442919129bc52ca80c303921d008a12925843e329d4dcb39e5d159abc4b545b64c80022220000a8777586a8eea864c4331138cea2016d40d48ae47392486b0f50e6494b7648f2712c18889999aa4b2b5bcbada52b400810394a54099b59b66494add3a4355bc2922b8d435c4a12d4b0000022228645593484968c864cae317350c60c2c82120f708a64f4a474f173344ea690a12572c442000242008241008240408212111185a48b6222264697bc989433730160357593b11202c0626bc8a5974a85467cb3a84b774983ac5aa62210001210009208009202009090888c2a345a11113243bdbcc4c9a1980d019bac9c88901383955a454e32b42a51e5baa465d335a4e2b530a40007208000a04006a08006a01007108000904006908006901007048000844006844005840000328d5e088890ddb119ded246288d964540c28a4326285d16e199ecc517105d8ed15a1e8a2e704981000180803c8a81400081200f229412000411007914944200044100791494820004810079148cccccc888aad5111261d61c6005881d6100d0c92f0f145e1a6ea705a29eee9471e5a9a4560a25ea782444422275653935677018032710a4242370493976158a7a51b69851698ab38a45638b98e00888800019525ac652e9c94e23245c88005d01e2d9064ea8d592065a5214e86cd5aa52b240333332222457567999476599018206419b3a320930767451c8a41567ab8a85b63b1784525a869809a4688888ccd721d999d9c5c06502dcdd68b080d40e11945e6a8672d21528616f262693092e2605555522228737877984366666010204636157527625aa38419bc4971a83b183ab4c9c9b3a824c9a100888880002a3b332a4e32a1b4bd1189545c3150b835904cd2e1a3db9a42ce5239d2e59ab3a62c20500aaaaa4445072f0d5286cccc0204092e6c2aa5524b587082f563471896f122c792f877048d2425212223363b44555598b77777618012306447902a357b54a1b6948c9ba168c23c681ba9c7a9c3895a0155554888a1cde2a9e51999804081260d8554a9896a6a105cf04de2a52de0c6d32658dc9324840222220000a873486d0b8ca86d0f64e2550b2c562015841308b36c78f28c71978c68eb154e69727194419b19911143a3b2d245d43a008103228d09b94e11db2c38d4e4c3b1a52dd22b43cacd994c4911080009080209040209010208518999995112aaa2223dc4c44420cb80b1052d43819a122e2dcb0d3e196548dbb0cb463adbe4b21643510c01021408000a08020a040208604444888952d0d590d5c0402a49ae5c484a1e30e965921d611ece592ea54d0f2194db230884000484002482002480802428ccc4cc9889d569112ae2666651a0405c8196a6c0cd09271561d86ad085a1ef2af285a1ce1f150b25688600802a04000504002502002430222244456c686ca86ce0201524772e24250f18c77528ea94d2a70eb06f6d28990a8b918482000281001a82001a80401c42000241001a42001a40401c12000211001a11001590332330000657bba865865479134a79c7183900b8b9ab6714522a51764882635714ab2604852981281400012928240001292510800025201111000433ab83644222226cc791586792c17c0b2b079846b35a5b396a4832a501a589c3836409c004440010e92150cd50d5cada0566545c01c681da12894e498ee92604ae028b192118e6303111746743333b85287560100954228131a3cbac4875ab26564789a21675899684273b68e0000004451960ad89088895191ce8615e4c900065c41e4d169ae11aa0a70d482a0d92e6c57265822222353944549a5686488717a0103056198722348c2b5c681ab939417586c72aba9c64a37b498222048d0d5196a888a9d098ccc041c091a1ce0ce8a6ac69592f26dd1466996e71e245d714a5a58488444c8895115126cda55219804200e58a584491eb1de172a4ecdd16e3286d4dcae1da950ea50565552229463748ba7778010206433175729c25ba19654839b1368a49b584871a32a88a110d088a158dd62ae61404080d44c691ca71ae5e61854e9294da25c9d2a19a6d09e21848200d48800d48400d48080d4242226444c8accc76f50d2688880212078af282244c97152ca716f49172b950e64af79504c6eb304420002420082410082404082148cc4cc889591112e695dddd244058829609c0e1091cda8566e1b16e84e721f2a6e585610ae1a58a04000504010500810324ccc444ae86a86af2020108e6832d7850e74e2b528710af227576ca574cab0985043004085020002820082810082181112226443564376010055a342a1122877b8b69a473564793b8bc5297c86349b822210001210009208009202009091109199bab22ad243a22a33bb808181435239149ac438dc3652cc8ad3265de0c950cbd9d4dacc0a0400aa1000aa0800aa0100a90400a91000a90800a90100a84400a85000a84800564d11128894ccced9d599805082545d812608dcd49e872e632269ad5920aade056a0a5ce30904000502003504003500803884000482003484003480803824000422003422002b20222200086b270b554864ae56d0a938ae22006f4f06964ad2c47368b048212518c610d4720281400081200f22941200041100791494420004410079148c4444ccce5191e29161955155aec064821496c44cc18c249e1b12ae191d726a91b2609f1eac91e6a80011100005433953c4b654361228869c61100a6a079c58734b834759ba7a3548292973b4a90088888cccd99a6c5e68591111014202504d09ccdd189ae1f16684562f2a5f1e56c62a169b04a58000001111547c6c5967222273bb8381864952b0c1a2107635749baa543b6792694ab435a79c209a084468c888dd11251a320e51d9dc055426d865c48828822e0f25a89b1cee16a8d272e1969cf20e684e2e224444d2b4a730a78666a68880200885446822536d192b74f18c3930cb7572ad470ef178cb9382aa89111222343b51a24b0808102a1a9cab93a152463d8b51b8b45d1cdd0cc1ab44db54611080009080209040209010208400000444551a196d1b28888a0f11cdc620a68a41406f01ecd6125a8f12ad965194cad8f269050a708840004840024820024808024262222666728c8f368b2aaa8acf10034410a52b022660a124f0d8957728ec51588d5724ef74c78f38482000281001a82001a80401c42000241001a42001a40401c12000211001a110015901111000054879bcacc5436316824986a105092b79358742a28473a59a23b577354b9c21901260400012940a00009494120000949111111999b243ac2543aa22aa28ab4b334c00d1838acb14118211d854c3253e5e5a50abcbc35c958c64a9a3e5d9080000044450e1513331a0d90c9a5ea24b2e9cd59640052407065e11498eaacc9e1961d02098e96e9c529041112322738446598857b735010064312b912247478ac6b75a8398a37b52689a59563ab5a494088888d4cd9591115d9da5a85dcd4cc04011c61e0c8cd2ac9f1a6e945f2069631a6cb2e6125ae91ae56904445654666aea8886b0ed8b34332e6a020084312ce466925708ad3476f9030eb4d377058d596c2b4993484999911132222a43a9c2b3a808103b20ac1d14c11b9a44b20bad50bc32dcc8d9d454db15d49090401a91001a90801a90101a8488888d4cd96912169e9a121051598040c1c4d2588b0d28aa6a29965ef195c661ed5a0b06d2268de6e8888400048401048201048081042444446666cab28caecf14a88288b4d0020610248f0584696792b78caf3154c2f1937094ef2c2b46b56d4c4420002420012410012404012100000111132888a5325c353255676949ba72854600118609194b3572ca7a2345b6a8c760643ab3718a220480254020152080152200152100152020150880150a001509000a4911112999aca221cac53b330b498080240bb5412d9a3134e54a9e43dadb0d42493dd0bacdd5a439cf0a010071080009040069080069010070480008440068440050488889111194ccd5e9e196284d959804101c64f1888d0e50aae2d95f26aa55c62f1da8ec67161d262a884924911112222d9badbacccce536621a2a3938d80c30389e213a204c9404d609c35a93d63435e5190c29dd5b3cad6091002290802290402290102284000285ab0889926559d0ec445cf2096615c401c4a45db1a8c52e98ec109162824d29a20a5525848200d48800d48400d48080d428444ac6ae888cae4472b3122ee02100c6272e494c844a5630ad2f472d754f7189714272c956b302440082420082410082404082167224445a3653b5a227881899590104061378926946228b92b731a65ab5847ab9331587945ba39a12200092100092080092020090911119b3c2222b4c2aa0a22b400b9848a9a01151a2a4e40dbab4c55b0c3954e59333dd49d43cb0a01018910018908018904018901018850018848018850005048889991ccd6596a220cce59405d018560c084d8e0a26d05d6af18a5ea9e6d0ae55d2926a1a5050080548200548800548400548080542200542800542400282c444888ae6ca74b724f1030eea02080c2650e4d88d2851352a636d96b152f456662b0f36952730280401a44001a41001a42001a40401a14001a11001a11001412222574533375599988435161010066412312a3739925b8a5746bcb62a47a1b3749b8ac798596128140001292824000129251080002525208000254444d4cd111d51e25a611219dcc04081589cc44cef293251661da8adb2a1e6cf260968ae691ae967836833334446464579947550182067215834309b3904a1768529a967586a128b214ba795a901ddd654d111a255a28d21ac040814c871d51529dae528626d88cad9460eac5ca1aa4d0eb24044442222a8565865797995a65101030613264b82894299c75a6138bcb95a738876ab43175ba498144459dcd111551e61a1122659d98040814c8e5845d69526d0a61eda8e2acb186d60aa8e1d2f2a6703111333344485485a6a9456877777010205621971334b34ac45ba8c629bc65a298c7ba28b9c6a949e0000088890da60592b1a84445d971d52e20e645c0085c0489cd51b26eae8d5a126192a4168f2b067031117a337499294288cc422422555501060a7532512395a9bc86c74a83bb8429673891b65768b4caa012080352200352100352020350800008889abb962ac9de21a135c532d441cba4000895828bb61ba4d95aa31ccb2c10594ba1e094d110800090802090402090102084c444cecd112152169a9e515a1dddc04081588e5c44cd1d2ad166a2d8b0b1962ae716e322e49aa527888400048400248200248080242622266668d1134f308caa8aad2c02e412850ac36260c6a104a8f317550d2964e32e556f4b877534280402a41002a44002a42002a40402a11002a14002a12001413111383347275aa524ab422a850106084532819137bb3a76b4c527968bc4219a685c6579479398140200e21000120800d21000d20200e09000108800d08800a0800011112a34c24ab522088d1cd39a9436480d03890a103bc529db24b1a4ad5c31d8d9c4e2a584d0981000180803c8a81400081200f2294120004110079149442000441007914422224444c8706b712b926c8aaa6aa8928020e12cae822a55965854f8d15276d6930759946b6cf15168ed1256010889119541bba4d34324bb42a80828341aa08913d23dbcd9b4e42d4dc5329a549b3a15dce4161ce062222cb90cb66667092c92444532aa8a0360e84c54a2206407276f8d149730ca9934eb8f45150d6f98875018888bac53aa1999c23ca4c11114aaa280d8341390288d1901c9e533c5a64c3aa4b5d34a3e455db61649d409482000481007914950200050100791311812222a643533948a45644010209695771a23423c34b5a9786c8c6435b7ab9816756ba875c9a0c445d95d8cccd1112664804022090ad84e8e4d525219d6f28971a1eca85da2d5d6689a63831117765863333847645a5018027274a5130353099ca65894b2c98462ab2b678a54619c9900954548888cce5e65a28ce245c041020c9a5964a54b0e862f191d329c62d95071ea2ede8d312582111222284373a7984854555501060957456122b43492aa38796cb6b43c8a77315bcb783a699608444890aa11dce69a18e5da1404141a0914c449ecdede6d1a7216a6e29950ea519ccaee6a325888400048401048201048081042582984444cd2666714ea90cb4aab12e020068ccaf78564704b8c83512b6f3034e996b282f436f4d27194c4420002420012410012404012100000111143254346b3586b6432687a97c1a82565a09014b19098746352b763b82cab42376857c2a184a6221000120800d21000d20200e09000108800d088009c98888ac622c1999a34c14dd4914aa2a80b03b9510288c61901cdc52a63db3dc324d6233ad95a4356651d30940a0000949412000094900005acda911121ba9e66632d508888cdc33c11ca50805410c63e0b2da49d3db29ba4d1b2d04a3ab4d91a5500000748f4444486eb6b2b348a22230cf047226a20104318e192ac9674f6d478b28d812c8af365693c00002d4bd0888a1abe619b519111433c094a2990040946385c9b25ad3a351bdcadab184cb258924e0000049388222264eb79474d4e864890cb025261480e43918e36c987374f6c84af272c540af2ac76b40241006a44006a42006a40406a155552729783334a98a6a6666b170190382426b54503a0a5aac9418731769b4817652719b4c38c9a22100012100412080412020410800044cad911121a9d2a3d5b1888bb6411ca03884b8928b9655c231caab59e54230dcc32da52184e1108000908004904004901004861da6acc8a1161d165c991190454040c1484906612e1a6dcaf29d64d8e1929f2696c9a0e87257268482005488005484005480805422005428005424002726222e8b26666cf28e54c456aaa803210e4cc4a22a0740735172c8f5908f658f196494a8d1677334442000241001a42001a40401c12000211001a11001392111b224534453abc798a4333887501060796a3811224824c99a4376527c5ab968b3c76854a9b759e12504000129260400012940a0000949412000094944200009492904000129222222294d293199994ab3b43090880850490c38a5d1ba1e1b53294e5c2d148b3dc4add3e3dac34a9c653062222666708c4cf48cf4576030a0484b362261767812ed0924b5528d0a4eacf3178f4c92f072c23333332a2244455559b456117018206741b03325c3046ac197b82ca76b89a896cb97814ab29659a0c4444cccd91ca9909dc0614091c94044d1cc251da2496b2d29a4a15e5a2da32965ace280222293334445647645774656601238911678293070baa48a97b53cca6b25756a98b14a8535b949c088888cccd51655521a5a15ddd8050c25c5e0088d68d681606af251ae9205a726ca285922e4d9d6702222233335484554697966546601030b4769a2135832b2aa654b7898146a97cb81a971265937859c0c4445e551e14cccd51e1a5a9e9500600890ab18440d80e4ee6dd63292de1165b195cb27121ead58e8044444448888b14666f4caad32ac73703603480d0f2360487846a1512b42cf770cb382d378f86f5308af875018888c42a4ba9999a343db5cb200b8112296028c1d81c9dd64a392b53b4e232c55e423cb5351cc088488891212594cccd5695e6edaed05d00540dda2c12490e8094f0b245da2a859f26e262b1d69ae70de12a0311114858495333374866bb496017022452c05183b0393b8b4796acac947256658ab7769c6a39811111113a322de1999c2d63c5650b0a22a00cb040989a0121d93c065328e3dcbe5acc354352cbdcbad6244d504444466668caca8cb34f5690a0210042638e6469450f56f88cb173142b2e8ccb592f29789572c411009240406912222123333765b44459565c44514b666a019302b74860223453509a17b96c8c681abc5978a81a7cb35a78aa120204049111111999bad2a63ad4b4bc2444288b24e00d1820bc30c111841586248ad343dbad4a63565ce5cabb1acb5d70901004248888894ded4f11111d69aa314464e220dc04011d5862188ad20b130e94659e1f0d6ea5ada9ce6a4728e6f2b0812009480805422005428005424002528888892aaa665644a74d4f8d110ea2eec0270153916e084a548466c32b718ec562f02f8d5722c7977952b54240401c12000211001a11001214a2100004a46aaaaa8e448e66670d08d14823044402a130ec2042a6476071578942cf334ec91977394ec9537490e548111311999a2aa22ccb3c22b808183290bc3949a4194cd4a28b43c0ad5bb60b53d14a31dc2490000002222a854e4cb28978a87072354a570500024c20d358a7296ee68b744cd2f8c698ae2e52c304001b02001b00401a90001a84001a82001a80401b971227259556433334844260140321750a65253c20449861b27a798a6bc98a1ba869368b4902810001810021802021480022410001410021402021c9111092a2ab21999a2a23c00b01c0b95043929c01248cb563c5cd22b5be44d30dcd29bb24809249222222a9459333367757647a67744445412990180365174a2903b027351ca6879b29658a691cb8b85c4ac3b8ab012020444a4a523bbe291111999aac2b1b8dbd580801248a43c26392b1962dcc1b56235c8ab455db50cc491ab50090101a248a08961168cccd955d919599911d0440400e084992c864e914f2315adea71592606de9eea5328de6288480810124424508cf4aeb88891332ed2670638a020066ea5276588b2c89438f5712d6ed5043270ad156f516c944240401090000087ab22333276cc63b43111175949a1786831400536a9c975b24836275b08a46752a52162c8ba012020310a00310900310a0009092aaab43c611122224acc3d33331a880a019b89534ad81481225b5463e5a9c3cc0d5e0bc55e1b4b950090100a84400a85000a84800484888896116ccccd95565b15a5d110522c0680d9c72520880d8256a315866ddd2c9b262aed069e0ede969048080342800342200342200242666668aa8444ed1891988452d232ee2036a0d2305206ea58658f588d70b2b08d46d74e3294f78914d442502800025250480002518888d2ca42e1999a453e3ddc5da1111112d480b03543d928881901d192cc2655bd62c23cb3e34aa4a3dc6649d904222389278ac4444b30969510b706666802c0f2b4506e20500534d298ad74ef0b588d7730f898694b6d4c240406894900000416642d8888a3b5a2cc2191149bd0a435d128010c848cb5421dabe29ba32a3b559bb2d46414f0948884aaacf12cccaf050ec3020346042664208aad8960cf15364a98e331730f655730e74928000003653d9a0888bb2e4413999c95d0b3ad2c1a04898485933a1e4192629532c263a9420c04b10440242488489dd9eed0c610d5295550e4240220e88565c9e32d6ae270d285924594ed299c4d2d9d8a50480810129442000095b555c766333b289769a23444411130100879224145768a3aa3689b5c729a76b2c81c4b8a9c3b534a0155555e9a4ee1d121a61cd11044c040818489906d592d326e30da5ee9c668f22b1de60ca94d25842222256f05586888704cd8526a0b409366ce0ae2e8c12390a473969255196e6b530c5148c32829000850200028200819411112ab267544445558601530823372801249450cc76983ba9ba8c62757b996ca48612020084a88400012422228a88eb0564528b4d12eb666660200672cd6742284c4e930aed953658a8f31550af8d58b1905402aaaa9bb39c3125c3251622208980804d411320babc52d4c449b59638d24de3b65990c9e29a4b090100a84400a85000a84800484844450e1924888a29916e5154ccccda40681dd2e14d4440940ab1b1229e6d8df2d5e5a32b2925aca62904808038240004220034220024288444564d16488892259b222d0cccce540681ed19a0d4440ac0a7271519eeade6172929cd5d1aa3328a9052000890400050400850080842822224c450c8896c4e6670c02e0aac6680b02487207579152acf52c4f1792f50f7345311c24c080002528140001292824000129191999a8aa90ca53b5db3333230d088b9044a83a5b4099a85a853d164249928d4e3a44b955da4631613cd55022222266672cecb2b974444a908604e110b7240826a8035752d90eb12d8f748cf5396854c68aed380000000888aa3b562345911111ac3c9c8d419213400a1084da29bb452e2543db33e2a5d1badb0c5cf090101a2500000008889b4561ab941111125ddbca30d3a1192d848cd84c59a3d32c33a95ac31bd5229c609bc35002222226666f2aa4952544450ee10c0c5068a40e274e3514f92b68f2d4572a974d178e6a93728240408094a2100004a5122223a3364455559b4777771860123086497b025357b44c6189a231a8b6c9c78aa9614bc389a9c1555548889ce229de12d9998040812590d85709d9684dd2a26e2cc5d3262cf2a706cc9163852221243334bb5a758b666691801230914546a023597b3b4978ca796a85c768a812b7b3785941448888d0ce131559ee99998660048c145151a408d72b1f2066e88ed262b1e9a26de5acde165048080212888888aaaa46464e570cccccc6310f2020a0e2d6d1084a5484f4277930367930f5536e79526ca4f5944240402a11002a14002a12001212212224444556a7965b3333c7558a010307142385244a5951b7c86a961b937b9786aa69cb869a879e120200e09000108800d0880090a5108000240000004445531f28dd088891a165ac69ca4c994244a025e1518eea951adce22d520e953051cf26850800350400350080332626666444488ab0ec82aa02040ca8f0aec64b64936346d182d72f5314d50e2928552f1448200028200428040419333333222284555547145018207146956032573ba916b478bc41896a79a8a86b2a9768a1249248d1554ccd19b1ee8a888889a4665ef005601d084a54cc29025f11a62d6b149cc59e62b22c51a0de9a800000011145a28ca6b2222643473518647992401c710763495ab8b2065aa53869835b9a16b9212020444bbb3ba22294d411991999aaaacc00820339891abd251b94548daa5cb3c0b465cc48d95594634b090101a248d556888d9262d95a265e444589004dc26e8724548818215cd22af24d4a9a1cd11eeb22c91b26048081012eeeee8884ac724b6466662aaa2d002080c70246aec876e4390d4b7298f531530b53705964d5330240401090000011136928cabb222253a354746185379923041c70754396ab812056aa648594623815b99612020310a00310900310a00090930b32222a911534999c0bcaa80818542391cb2a155a8cad9bd4231cb50bcde5b8cc22c5149090100a84400a85000a848004854d554888d112a1f24e5a4444a1004181ee456455091ea228f15ae5cad9d28e32da2a4c91ece584808034280034220034220024245644666a888b16aa9032d2f480200d026e5124e6977396a3152d504ca774f082d2ae694f9282502800025250480002510888ba3ab5cdd1119cc34444ca3cd138082825b1c488b91d9e2e35d42112dd3263a49b2d3d64a9e4252095555444451e592a1ee250888ccc0c04190a188d4588566ad31e60a25d32da9daeb22cde61265855152222444876a34461901020514353952742a47b68ca39ba19635887b6a38796a861202034482a3b14112c488bb5d50a8899b1a3824919ac51098010d56262d45b3bc249b44be55e5b3acdc8cd090102026999a0f0cd1115ea6311255c444e16c040815d089c5ace9992b2560add6adcf22472e3226918ee670480802126222266668f388d6b0ea8ab14d1740324108a44b02260e136e92b8d556e9912cf0c556d7346ed34240402a11002a14002a120012195444212256333361a5681111470408b95232a147236304b5a978c876c159678abc8ba56bc296120200e09000108800d0880090a0888cb994ba2225b653a9999d34808044393129889a5a5d64b143ac4bab55e642cd93ce364a4c0924924888888cccd5dd215295b2d151111dd9dc4868064c214529c84c1ccb01e31525ae8a631ad86e2a7196ea6ce26ac048081112666c6a888b6e4452ad32442c51766e020106a2853666852594f0ae2d2b74ed103356d8caf152d4994024040689000003442386b7b238616111112586739594a78cb156004b601c9743258ca8210a65732328ca4427aba412020404911112199a3caaaba44bc8d551a18b380802b20c561931ad13948d24e435db94e2db656423dcabb45d10901004248a888cccd155531599e5c59dd62050040c18869e6090f1cec94611699e6db20aa69932e1ee4d2e568048080c42800c42400c42800242488884444d2c6b86a292c2232eb3700e1416a26312844d885932f03576ce90af476d106ad354cb6740240402a11002a14002a120012122222444457365965379533377677810104085123972a4a742c78a5b639c8cb3b168a91659cb94a8ba2120200d0a000d08800d0880090911112a222c999bb2b3b8b43222a0d400c81b28bb021121b85be0d2ce345dcd411d35cc5ace51e3c5d10911989229d52961e6631545488889dc5d8ccd2c040c1584d499caa4ee53196f2a22b192e9e2f2466d21e52f2ac048080342800342200342200242cece46d488c4a55770306666f32020088c2a506f2496d256f2350c946af8770aa318f56534b2c4cc325dde2bd19ac631428a88911111cbd1a221ab008204a89894d59925ad91c25b53e4d63b433c64d3b642d43ddb098100004a502800025250480002525108000251088891112a425bca5aac64999999d25380ab05241b50890191a84cbaa5465b4a5ae43dc3b4e43e5cb6515504a2c4444666f38f3750d322c802a8163072f444074560708af758d7432b0ceed88b112c988f2c28b08ca3d4a62aaac54bdd94911a22200818431095a0c2db2d5e39cc56134a3163c3c9dd653cb1a9a5104222244446f286e8c79712868890d10034a1072e8b0240c49615386d0af6ace77359738eacd5939054410888db21e321111343a5bd2ab2a9999a00c04bb2e2d18812814143a6345d4de34a3ad523ce5c9a565bd3090101a24000004444dd9b171ad121d0d0921eb1a4ac6a08d5164187202c2628dad1d51c8eadd94e2a8915cc602904808101288444488892261dae1ea510cccce1e5a805541cd10da4448108c25b121e6eaa61ef159daaf16a2d8ab290000001111328b62bcc35663267894a1a7c55464901b70c097834256a832ab675823b538217096120200849088891112433241b53d5e19999b644c80ba8524a1ad889061384ac233d65e3455a2bd342ce39b495452090100a84400a85000a84800485c444591dd54aaa52da4954ccce11a728040c31148e6045e954ed721924a9d9320dec9a326a25ac9eae9048080382400042200342200242800002e8d2e888890dd71d2e9f04444da19608ea520440cc8421e65ad1729d928ede555a71d9652cb0290000005932c711113275acbaa4324678132959a4405140c7786b37a9265923c8b368b652a18096124a21e11c95a55726acd0eccce8d99859e69488804081f104da14958a2d19eae453172a4de21c6926a4ef16f22b8480802130d1088844d272ce6e5467262a30a02080ac42463169250ec516ad8f52b47691526b6ef634953302404062140062120062140012100003579222275439ac9ba11117b86482a3965a1008218c7113649b357a046945a7b436792c59812020150880150a001509000909088a29d311113c2223bc343dad4ac808182db4a4588a9395262e53b21cc6329b544bcde51b6394e0901006850006844006844004840002a55c8ccc95d29ddd8c444564a1922e864b0c4020de31c56dc9a8e6572c111a6ad90966b1268 []
private def s2 : State := ⟨[2082,1344,800,6272,225,31],(readVec13 [0x9084822409202900c44221110488144060a1048822410a0610288123041810c04600a901420a08502280522090848224050a0848,0x3401840c10604301180492048824212088604282120a40510284141094049024412106403101840c15082821408a02500a803240]),(selectMasks 0x1fc3e943fffdfe5f0f80 initialPairs)⟩
private def t2 := readTree 192 0x21200021100791400d282000281007914981000180803c8a81400081200f229412000411007914a21000220803c8a4a41000240803c8a48888888cd4e255111194e66ea2c44405811cc420488d1c0a8eeb1d966e1ea572e1a614da9f15a463129e9839333444625252295778769010403217b83542a2b78a756138aba125b7699cba16856c9448c96004444a60ad60000150ddced586a99011c984482c325b262d51e8dca90e615660f109e0de56e260333333222279455556a84518165019208741a03325b20ca478c69b8c91a7b6b64798ca76914a2b69e0ccdcc8889955519699d2611a51004080d452a0ccae4af1d625945d2a586ad1e121a8ed5daa26ae678333332222465654b58879ac46a701020341c173324b26ab99a4658b78965174aacb869758ca95799e0c44469a91da4cccd51e26e256155005c0a949418468e40e4f209d5b2d27192caa2d25f2189921d72e8848888888dccd9651111621a6e22dc60d4c06811cda00e48d300a0b2e194672a71c6da946695ef05962529ea033333222275a5485766aa845801b203471869320a32b0b4a159687915784c65a689495742ca960c4445e51e250cccd1da16dada540600a91cb0145ce80e4edae12568a8a5e2d5a518b151631aea682122224454c653333557598cbb6bb4194401003967b748243b2c53a8ac19762cb6918a7a157c69886ab59aac128840001244444466674b0888b34b0d2f2ca92317603460c8f236044698541438d2b16f12ae2d96b0d73988b4f06f95400000008889bb5e665b1b2aa992d554a48d41ba2a5280928484c61dbb2953b415db411d3125b98c3d00000000222264f164516ace6a64af752923504c8a94c02581212f670ca551456ae6cae9076cb4e30740288400088200f228b08888eccd95d11522165da919510444040c321d046888d28a2e29db166c8d965ef2a2dd71aa6586269ea0211112222543439843c65a8954301070a276a851129b9a29c354678bbc439568873c4a566b3879a00000004444c9e2c8a2cf3314c95aea5246a09d1529404982425ace1d4aa28acdd5b1ce9ad914c61e8082400042200342200232944200009488888891d1294cccd6219a966dc6d1500400dd1ae124890e28a330695da6259c72ad6e6855e05ae70d9e984446422223553359967a9357010206341787482392499a9351687c15ab768b165a7a4836b8940c44459111e8cccd1e1ae56221405c0a518a014450e80e5e49932e96f29da54aa614b2959e2ee6055155562724433332aa4a48693777701090a225a87b523483a41962bac87169bc1786b9b9418643ca008888895199524ccd15125dd61d04580400dd26ae86c98dca130d95ee6a2251729af06962e62f31da804a0500004a4a0900004a4a2100004a2222265465333356558b7a3687344441010099413482543c235acc76918ab8a56b9c79a27b87b16a8ba7a8000012c5a48888c5912cd9d8d5d6a30c225d40449cadc0a058d526918c6ae271a4c06d51a2aa58222225865433334677c94976b54555010038611b5a283a8273979548cba5467cb289ba6a61b49ca9a0119999a2b2291112a2abdb42453a88880c813a89c0c181501a94de2543cb352a4dbe3c3555ca3463b5006222caf2a6666888964492ae02010c64256a2c64729894f3196a4d0af3974d14f0f2b595201aaaaa59239999c342343ba0c1111100804c1b5410ad1a9e42bcda50b3e0a5b6454dca3ad124db63d00442450acf488e8aab13332ed26706356020066a8527648a92cab438f2d156e2d8714e570d6d0f59975481111133a329999bb2adcc4b4cca22a50c00801bb094a493d1ca39dd5b0e2cc0d2b5bc642655e2c256455306a666b50b444448e8e9768b28222c73002004ead483071056685672b74f0d374ec990f592a7922d6ed48211002a14002a12001194666668448aaaa4888cccc8357772ce40200b69114ce784ac6c8cf88435134e3738546f3839350eb314419999a2d214912a2233ba3b0b3008015a092bb41d13d9a4d3a0cb2c32d8cd1d65c2b3c4cc64a104800084400684400464ccecd6631088891a2e9d9191994555462404009ec4d970e5499e628631ead262919e72e572aa2f10c9eaa04c08000c0401e4540a000409007914a09000208803c8a510800110401e452520800120401e4523333332222ab5444498758718016207b58403424c23c517869ba9c168a7bb951a7c6a69158c979a091110889d594e8d5a500600ca9c42d088e4124e5d8562aad45da6145aa1ece2d15a26285515533338a42222a664017306542905832639b41679ab8b8a179c51c49b8a7a7814968c119110888a0dd95ce2ea60d640408194c64518a7092dea190e56a4d5e1b21e6d2ad5c6a32a25025614222233397ca4a5959140168042a3976c203203b15968478ba714c5751c9b868756a4b940985588888ccd32cd5a24e0560069c14e261d8881b00dc65316eae4691d61916ea27128c65d258480444440000c9d998ca5d8c95a5d1452a02e192841ad02654f0a1edf0a164e8dd68b2d4d9e720a6844474222293565738b6936010204534161429c7ba579613a8ab356897857a6c87b52b88c00444400015191698d62150c86ca9c0df208418c825a1525eea591ed60d5a252e8e5215e384a6266644c5688aaab316eeeeec3002640ca88f2064af6a9436d29193742d18658d037538f53913381088891112a1cc2599acaa180830411d3cb0951e1543aca35635244baddc9a42b3bada44709442000091222291111478763b983a3333376880245096c93582110a0aa847b9565a76c84bb8473cc6b457b9aa010ccccc8889d55119225666645e004c819151a600c92e956d862b1c6e5ea1e9866ec5e960b225841333325229594447b8a666619801320895746703246a95a817bc32b5918a71c65abb796ba89608444648889915592d6a8ccccce992a72c061c258d4de8448282a6da115f3151a1e6df152e5a22cf0a72988240004220034220023294420000911111133334758b95a472226744402060a835294113b4b4c6a7b5899578ca6b7829ca85976c36a9c1121110888994cdda695ddc5a406082594d1e8108e8ad6d8726a1d62e6865e31a858d62ce6483144442522853337a9b66618901420685736904236ac57814ab92b58197a1a65b8b789b7992128140001292824000128d4ccd599689c8a6111112105c458d4c0400ae92504cd8924aadd627299485f22e6b1ae1f225e959ee8800000111436ab869222225a3975718632942901b21078a45b639643a59b83c046a5839b64921ddddd11095a6494ce0cccc56945a00410188c48d5d924dc8721a96e69a2f152deb22a4a2d66b2687298b77825c633545544344111183709001b256241997356c892cba633c564ba84a1778a62c5ab9c09916888a11cf2696a0cecde22259819041cac68e19882826721ec516e50dd46970edc965205ea684220054280054240023242ccc888a4a450f7266630f2caa02061448e472ca8576ad723158e34ae73508c7396e3309152c412000211001a11001192872835235a7a2c9c81444133316606040b79624386bac7a1536b4278a5729b1b3149c5a8159c9a1302000094a0500004a4a0900004a4a2100004911111999b2baa3aa4cdb3a22a0a3433300d18428a4b111861958543b28cd5be2a55c4cbc36158e23ce45550444446666cb8a90b6ced0908892ad2020616a228f2475745659142b2e8cca938ef64d1392d50e74f401088d11111bc234233d9c21a224cb4c80ba85118a34890515e04d61a3ac342bb49d644addabb41ad5d10444446a66cac888aeced2d42ee6a6602008ea30f06469564f8d374a2f9034b18d365973092d749734030b4322221291b91cc4ad98999aaab350082031511cab3214a6395e09bc548db9d2cbe2dc5448dba55d20a222486892754b86864f76ee6e516d712a0200c48f8f76228b6a6990d35856b30694e4d46d0d18b354535019999ab2ac2439122bb224088bcd54d9808015ab30cd1e2921c2c495a53e35ba2c34e161cd3d60c23dd2084400a85000a84800465199991111549d61d4a220ccce6165d84040c1d048e25992a11ad5ec630aa6a5d70e9e6cb0496a72eb29082400042200342200232667268888eb044af316ce4b04cd8cc32e020814a264cc7484c857636eb915330b974ed4531032ea77954c24924922aab3c35a221c549cc9b199dbdd93d200a813c309dad024824c53d30e5994c29b6238d2d8c531614e5204444888b26cc70b0aacacc930802ee112266c8480b44a132ca630f430972451956637396f528333354944a222aac392aba989b24808019d10929b2522a2e465c89bb3c5c944dbd3538c945a44c0422e4448cc74d4f36866666d33428030a0ec8ae72224165013728d4eb07924ad19359148b64f734000029da89111aa2335b2b40888a1e3cbc5194e130819908b814d29a435dacd02086554a2dc4234e0accc552f4aaa884c8f0f08266332020068a42506d36b0c8b836f345074f6d84d588b730e76953021400621200621400119676732694445228a2b81833337550100476152837534c692ccab985791a86a93274c18b9a4ba9810880150a0015090008cb3332914d22212bab9c4b8b9999d5c008022909939b5923b4d653cc0a95e34aad49c20dcc53a45ce08500068440068440046400016cd4444d51198d6a0888892e9e5e318653188008586dde614d29aed6600c4aeaa514e0e1a68 []
private def s1 : State := ⟨[2082,1344,800,6272,225,31],(readVec13 [0x90448124052018884422209102880c14209104482140c20510246083021808c015202841410a04500a441210904480a141090844,0x3081820c08602300924091048424110c08504241480a2050828212809204882420c80620308182a105042811404a015006481210,0x680]),(selectMasks 0x1fc3e943fffdfe5f0f80 initialPairs)⟩
private def t1 := readTree 343 0x1003492100004a4c08000a08002a01002a080008528240008140018120018140004294408008951080002524a4100004a920001a04000904001901001902001900801624444448a88cae666ca8af534030066c136e484874ea5556c30f9322b8d6902f0b378336d06915938502000482000c80800c81000c80400a961666322224445584a3944017055320a96bc25a6438176b9cc19b83a757819a18c74b843a2942404006408006402004c99c19b9112d422212bcab4a80802398cb4999125351650a943db254c39bc30adc0adb4a2dbe4b120100224889c8cccd955519619d2e11a50040c09c52e8894e6cf1d625945d2a706192ae32a6ddaa254eae670900801126666644448caca8cb2e90e8d40204076362e66a55052eab48d72f112ca2e95950c933975251753410888aaaab3c12114a33b4bbb55480c01a39d02889293862bd9b4254e165a31c4a45e49e4d45b322d004444448888ad266712ab4ad222278cf98020806d03182448768a52d6b34f198d72f574f8b14f12d6a874f54222222233336854546a5c8caa645a311101090467a11b2234a3c28c96a58b79a456c7b857b9c96b8b5783a81545548888ccd1acd20e9e0e05804081a5261e94cadca14dc65329aed059672a99c6128f1c91a604844444a6c6b188888eb10f79962c266a6024c15282e60466934e1978b430d32d0b4f970c374ef30b96b53544d19991112b2b2a329bc52233808103d28a0c1a14d159acdd361bc44b28ba55ba344c4d995bcb10240022524888848ad11170cccdd965561b19910552805c0eca181208910d426a86df2616a59f2ef05a9e5d4628d62aea8000000c2774b111127556bc8a4244939a1c8538643007180997b425a68a2746b56426352ba12a879e08848891250d54ccd6a2da2259d5dc0690190862dc0890f0e9704d5eda61c55aee5aa32a1e515a4e7822622294445833334a56b57111947501803962a17912203c0bbba54698756a1b7c8795a6a587c3c8a0182001581001580201542001541001540201522001521001520201648911110888bb4d835bae3e2192554832a5290c0863c839acc39db545b41ba9834c2b8c6048094120000949442000092222224a4465333354886b51113a546a01009a6717a12c243b285bc65a87989a467bc891c9b675c35c74a80888889521158ccdd255ae445e22180400e9d146604890ec9727151daae1a6ade2870edf25a8dd927822212245446573335497686578888019037621708a224380c93c6597baa154c67b1b5a89ba43a6b9e0888889151194cccd51a1adc44615180403229cc4e84890e4a2edd962a726d51b1ea246f2595ed29e8060800360400360080350800350400350080348800348400348080392eeeee466668aa888ad2c540306052c53540ee8692d62c8b97156a30d230a4b123566ac5720502000482000c80400c82000302001300401442000242001240401490222221ac1440000318337952a63814395429010394c573b8a68ba1567c574b86c706b819014020044a4924924888888cccde9552d71a269111512a61a8405cc2585228ad0c24b02a69d45ae324a1da151f2d86d6a0d59f2a800000111148668c6575c222227a354939ba7426254001820719ab46378584c0c635ba8354abb6718a0088888cccdad55295de6921111d5a4040c218451e488d24dcb228551e5aae189d7225a6d6b2cea1a78000001111286a7c33862323336a5694bba7824346001930319762ac8b5c8657056427a58c28a7159e088888cccd955d2161da55110519598040c29c6121890e98af166d945ea2e8b25e85326de62d70de68066616444452297233bab333135886599010406ba239869842bc721b938567c5985871a9a137c545ab2a4088a48cccded61116a2b1d11611999871ec040c0a449198ad0d1ae706dd6632aea5a95f2e2065d68deb16a046666644a50ca888ad0eef4e2ea44d82032094c30e0466448ee8d4f0ad9379750722b37592cb76991344199b9911122aaa52b3a4b230ac008104309d34c1a9545bacba28b455c1ba60d65a4bb4d95cca094cccad531bb22230b88a911299b9b5330100253c0909cb1520c359c15baa39dce535c62d9bac0ca2d652102801ca0101c91001a90801a90101aa4ccccc89ca951115615d8618804011d864c648e8c915732da29eae531625eee245a9159ca4081400b50080b81200c50080c48800b48400b48080b726666644e56a888ad0eac02008ec312d1467848d7922f74a9730e62a54f34c2aa930510244452488890ae66b2ed506ae6ccccc35120208150246cc52486c978370b8f53678f6b952ee330a58950b4c280402a44002a42002a40402a1011110000755844b98c4249632a3a87c18436170051b9972b64649595a286b245790587690140201a04802a048025402025220019210019202019c999b1911122aa4ab3a3a380810430b1bcc1d194bdacba28b4545d20dd4248b2d9253cc509222222544458333756a8716b644541299010036917674224438c791a59c68b38a9bca65b8b57caa3c8ba41402011220011210011202011099b99a9112b2222bc4348c2808023c89b4d519592445c290bcbb1d5a3b2dd8acb52144d470a010069100069080069010068488889cccd59110d5d55a220d404011e865e2688a0d1631ad4c5f29a6885ae06d69a5169ce48500808488002484002480802420222200004f56c908f84cd5272b51848ac702200d932ea54708c6e8b02b6ce8764090e51c2468692e730b46b91150aaa2b044452d6cc888602004e62ca48c8ed08e772a3974f2655971394d438b739156f5c40900389686648457227555b931344454678790103076122346744259b567c3a87ac8a891bc8159a3b59a29c14e4d112956488cdcd989c5de56892e8041015a1e19ce7114cca9061b2ec54a5ee9f2b246e0921ae784c08000252814000129412000094928840001288444488891d991eda6e9230ccccce9a9c06542920d6844880c8c261d1a696d59e6d322d9e17122db1f29ea82516222233379c796a8b9916401540a48397a292038b03cb5716a8b6197ac576c58b8b45a4c96199986c888e9dde6a2e90e10e11155540408190c51559c9d1ae5e84e26cb32916632268ede46e0cb16880000011114386444cbc5c354325978a92b1a7536569041481c097846253a823bca76827ba25b36c70a2084444888951d1d4e1ce6e8cccced29406182925cdac44828a0259d5326aeb11d6da25d61b20f1728a8844444535523972a839c72cb11111c36680695072141864a5015c0aa623978bb539827c79bca82683ba7a61ddd9d111094a266a29b148ccccd445aa60041019c88e45e2d24edc96861af2628c716db296322a4952dea044222244448eab8e8b3594666666b4f296030c129786d4224414615388aed16caf299716af139087652b4c0b1b20888c1cbc513c4b5991113c5022a831dd893cb10866051a43d4ada49c3b5664d25ba141acd0924930888aa5599abbba54acd1b911424400810529a96408bb3c9d9d4ba429342531634e5d265ca1b4c6500000004444ec2356b96eb082930f26c954e4a68b2004321930ea8d686d6f10c6b42e36d095032c00000111124088d65e42320a93c49cad3aa31ab10010b84cbda1c2b541de23c35e40d5b2538cb0a22224c8c48ae6a889154eee8c6020126a4a4f5222cb5697924d707570e785086d73912f4692c18888a439251999bb4b4e14cb111200d02c22b9c8108b9d84e65a3d34294324ddd462b2b23955cd091000a90800a90100a648444488891158d5aa90dd8da1004241a5d5d95044896b10e2da729d920eea14de4eade0a62504880064840064808063252e2844452a6666d08cf12ad4202006c8a8f714856471998f2ca9702f14cb0a32f5562a6d9282504800025188889999aa35cab52e5ba11114442d4a0081045a31340899cb9bd5bab5624caa535e3c62963aa54bcc530622226666a8e52f05690b4484b0aa020c10c8e64ea226eb95558b08d36d48516f312592d7949334244001a42001a4040199211112222487333795a8b46388010605b4759781122389ab94756a368ba495a49a6c7b4239942210001210009202008c908889111219a51c23acc29ac20083029bbb2b488911cad65243b5cd49a5abc4525bdd4149ca0924923111bb34854435986c9c8287265666a13701020b275261a8b4c4bca9c45683719ba733ca97579842ab65a801d20ccdd1899aca69e6c888945554050da9f0609400d94ec2725c52a1589e2aed2b261e246d16684444aa5c68681679971b333222456602030895113246ca89a796cb235468c3a56c7b1957a1b87b9c32d685cc5af252e19891050d0a596954281c244c9d19561f1a2189c6ce130656ea26c8f0e850ae72784444756958939a68aca8983121b46601002375158146979a67ab29a5836423b8ca5bc326712c379c1c6451a169c9e2d95495a0d1110465ea4040c28d488d04511d56166e9b1eae271ada689e61acc9eb28046642945828a4999b69533337777b11a4801030625123761c78669c4851b2cab73558a49b8ac25b9b8a41d110e04c9dd8a1aa6f1554445a1221ccc10141d4c89452061f0ea670c9a9ed2256daa4eead8866d9e88494200054020048a4a060006050006048004ca51020022524911111119b1e2aa2222d3c4ad50b4d4280b8231dd044911a4851ad8e2bc348bb64c630d5bcc38ada2d9b531202003204003201002648a089cccd5a1110d5d5a9404011ca4686888d16e4f1ad4c5e25a1c9e1aa6e256da916dce4090080112444446666cb4a8cb0cf1570a80206104238f2446967537142b2e8ccb136f4d08e8cb53472e92c480400892227233334675469459b44650100852115932a38b3b2c7b1965a8864759b7649aa2c694ba394046444888a251296aee1264ccccc1a0815f1cd80448e4ac29aa31525d659d0691632d1e1af054e68333133555682424229478ab9969881880105093b49a863528293b18b76a724ca6a416b7c671a5547a2a4111491119a9c4aba222aab4323332b88808183994b60d91a55295a50bdb4c44e5bd5ad3c653641abc251062222ac84ae86666888f76ae8030118a4c560c2c76087534b18ec58eb35148f38c534e9272411111122222d4999bb5ac6532b334c8c4808201babb44d121b1a955e2b0c538bdce454c62de0bdd421e53102800302400244888889111154ccf2dd62a4444ea1aa9e5404100e1b05e84950e09569ac56629ef25e5b2aee325d930e6ea0812001129244442456888b46666ecb2d0d8cc882a9402e0764b0c0904486c135436f930b2d57782eb32ea31473157480000002a29460888942bc43b212249cd0b3929b521828d84cd64123b5a435e35139ac150c5bacc0000000aaa8d6222270f6ef14a64b25342ac68d44a80a30132f4c6569190d71648e68e742e6d93012aaaa9111231d3a6325cb251b088808405c1b9508ca91aab4cb265c3d4565db3a49c1a3b4a3dcd090100a24988889129314cccd5621ade1053240540e1a98ac124a50e1706596dc625f15c6a69c6db0ee29e684888888911115cdb30d96aed4ccec45ea1e60041029d58e460a532cae2194e9f271da6aea455c55a252dab2a848080312444424a888ac66e68aceca2e82d34020064ca70f0d24486d9936a830f4d72f758f52b19767509342404010922221254445633634586a5674881019038a732708b2c4387a165497bca65bc98cb6195ab39a49814020044a49111111999bbac24dab252222a23b3bbcc0c1300e1844a8a53941839a83cc329530dc54d2e5a30b4d5e59cd6571114e286668d2aab7595244428896e604c0b63270409066b5393682ecb4d638ef4d970e492ae38d38111113c3a52999cab558db32222a4c43d00e01bb2893021439b04ae22c38b45d4dc0d6522dce1d4be510cc2cce888ab26b4ae546266e30f2d0a9602080f864476eca98574b952e8d9370d2771504a3534917944211111333254856cc9c9000029b287385a740a39676082133a9139852b615498b2754072b564c564ba01202008499999911123a3523b3b332398081033c8ac32b99953cd525c2c8ba2d44c0b0aa49245ac6092492311113333457cb45cb79a52222229c99ab8bb01760954826911302320a5a4c796865b8ac874a6ba87c54493ae2225c5111148ae68e4dd88ccc4d556e2004101a0488ed6212d71ca698dd69a72e2deb1a644e89d326802111122224a7c46ac7b8a3333396b98420175064c8535b1120330a9a4c7b68649ba76859c874a9296a20844448889d511d4f22aa8cccce5d6708061825d290dac4482a02a55d2db2295edb191626e0d70a5e802464456ac6a222235379b67793b115a24a010085b1787314252443b61ac79b653795a8693ac9b86c93a41091109985ccddde2e8e2d4d54446521b1182414208589645319e9e9d28a24f1aaf16cf2169864acea1e984938888b3aba21554ab49221999c2b4dd38081831aa11cc08bd22625e32c153e1345cadb6544e593d4d0090100824844448889519a56d61d0cce164040c20d5190d9c449a2e9d6ace6132a5e269e5d592aa4a40480803124222244448caaf514cf2667095202061068cae6a8224b19352918d6ed6751368cf536b7452424040109211112222744636489873334890105039a76536a11268cab5749a687485b9534b89b7296901248d0ed554a211ea1088aaa9ae8844451110cc06540ea19e84d1408c80961b2e5f11a6da1e6f32e5e9a24e98686744422a8693827333335819b9010405a621235794c23624acb68a985b7b51879b9137a59421ddad4d12221ae9aa5e68455492d225008041458c8c55e16272d2691e6e84f2e88f190d89e1b16705557449a86b78a722233341115769440103089126231594624ac58a3b789c37ac8b6697ba58b49a04446e96c8a8950cf3318800012ec6a1d9e25096614806c0b05dd158ee66d228cd81194ea60d06684c08000a08002a0800065282400081400181200181400042a2040044a8840001292520800025490000d02000482000c80800c81000c80400b1444444353365722265357a9a0180226309b74c32a453aab6187c991536b7817859b719b6828a9828100024100064040064080064020054a4220a11112ab1999bb2c180810241a9db2591cbac8d423b5c3cd0b5e0b3d2cb0ce4393dc8120200320400320100264ce0cdc8896a111095e55a5404011cc865a8cc929acb2854a1e592a61cde1856e066d952de4890080112444e46666caaa8cb0ce9708d88020604ea29744473678eb12ca2e952390c9571358a2d513537304804008933333228246565465978a546a0102032b1917332bcc975ba4659788965174aa74689b4a82c8960844448888e11154eda61e0da6118040168c9d9e044960b30eb26d91d4e61a9d2ed2a59d6e50e2a7022222244445693338955a5691113c67cc01040367818c1243b45296c59a78ba6b97cba7c58a7896b53aa612211118222236743aa43cb8c43444777019508626457012ac2c0aac34b6895a6398bc87935b9b75b86a20ccccc8889d695215d992e116005c81256861acc830a82d28565a1e615c531a9ece5a2db26482111832223564456936b999356018704a21a97012492b0a75396b82b653a7c84653cb86a549420480044a491109112a222d1999a32c44c3333423ac00803bda1344495a1b1d660aa53cdad8e530d3acc54a8de49dd2044244488a8ca6666aaaed0ae710d00208148a42771248774b18cf5371234ed6b4d2f8ed31695734000000613ba5888893aab5e45212249cd0e43a9c321838c04cbda12d34513a35ab2131a95d0d44d044244489286aa666b516d112ceaee03480c864316e0487874b826af6d30e2ad772d51950f28d334120a2231a9b291112ae3dd3c3b335880c84be1a1b834211922e0b3ae45d0c3b529dc4e448d5add4e09412000094a210000491111122a2329999ac344b3cb8ca2a3200801d3ac4c249521d94660b2c55bbb28ce55dd0b58b63c9d3d20444444a908ac666e92ad7222f110c020074e88a330248764b938a8ed570d356f143876f92d4ed3411109122a232b999aa4bb432bc44400c81bb290b845121c0649e32cbdd50aa633d8dd644dd2534d0aa4aaac22288666829154ed3228e4404120d230b30f4a42758978c312f4e50d78ec987496f14773820a2221a99b2d91129c3d38abc9ca580b014d9c5384d22193e3160ac5bd5c298cb64bb5432e6544e092492222223333765547578ba941454466968177c01030a8614962734b3c2b1b7548a9a62c9895ba6cc8759bba8ac00000044459532297195088888d9a15e4e6ea185109d800688465588dead619c290d61dcd52f321e783339322227b5844598a67aa5846b661b70102037513a663c24ac9b1b75984cc496b5a6c881975a247a20ccccc894a1951115a21de9c5d489b0406c129a461c08cc921e5a9e15b26f2ea4d0566eb2595d3227865466a342347778a998b14113333665bc0501091a2217366a79b98458316837c4a94c28b52a4bc79ba214d999d55510e6e29e2908889c45df2a564058820d50cb05b1421291668ede1ac49ae26b1e46cd322729052818255544647678b9c3313b6bb77458401a306359237b8750c5c49c2618ab86ab2ca469417239c9aa431b32d5eda20d2a4666108a444444d1d9554e1c081410e0a887296256604d099f12c69a5daf1299eace24deb0 []
private def s0 : State := ⟨[1344,800,6272,225,31],(readVec13 [0x82441120850308144092044c206083021808c02600a901420a0850228094029104842411204901428212108884241820a1048822,0x21210885202881420a084a024812209083201880c2060a841410a04501280540192048424112049014806221108882440a203050,0x3401840c1060430118049204882421208860428]),(selectMasks 0x1fc3e9c3fffdfe7f8f80 initialPairs)⟩
private def t0 := readTree 206 0x121200020a000a08800a09000a0a000209007a08809b94921000120803d204004ca4a08000a0401ea020266528040089481002480802824000814001811001812001814000424002422002421002520001604000504001501001502001f3240003408001208003202003204003201002c20005208000c08004c04004c02004c01005108000908005102003e488888911165994cccd9d52e1e40580e82249090ec2908db2245699d705ea26e6e145f29c571a6e0d1eb2a060400050400150100150200150080152a09000105000904800904400a05000109000908800908400a0d02000282001281001280801280401482000281001a80801a82001a80401c42000242001241001240801240401793333132222555544446a78501020594633924524a5a18bc6971679abc8bc6817a9731a896b82a749e209000205000604400604800605000109000908800908400a0d02000482000c80800c81000c80400c82000281001a80801a82001a80401c42000242001440800a408012404017911111122224444879503020589611424c24ba5386973968a7b556379a8b837ab569724969014020044a60400060200f22940200e21000121000920800920400920200a09000105000904800904400a05000109000908800908400b8a904000902009224c44466668a8948ac92ecb2903114e02060318e4487906b6d08b72cf5842ea94d138d722b4f6f92552751758308001d02000301001b0100128040129333322225444454967990102061873342595279347954168aac1987b656bac8ba58372b98a94140200e21000121000920800920400920200a09000105000904800904400a05000109000908800908400b8800006666088aa1a1d2dd42211113cb40c92103838a8639d9caa45352b249c5ca41dd3289b15860ab1520a01007108000908005102002902004901005048001028003022003024003028000848004844004842005c40001506d188890d95a8dea5a04445e72324dc410849cadc06cda925632610dad6adaa015580e8a10946984c08000c0401ec020266544200024200124100124080124040141200020a00120900120880140a00021200121100121080169520800120401f202026652540800140401f4020266484444888a950d5cd61ce5262e405981260068496d4a8828e5a312de2d5ce531e90d632d30e5e9a2dca903111558768333368474b960170224951c103b309a3b2876a4b99c6872a4b6849a52a786c56a398104444edce59e11111a15d571806080ca8045cd17125015cb1a2ae4f2e24a99add724e9661e98ad278610002128cc2c88890444eaee4ad33332a03061252ec96814c084631784b595702a6f67430d8a38b52716c6f40300801092199222236a844458b7563516501004375c92824796a42bb916a8533a68157c81abc63748b3c9a79a0221000121000920800920400920200a09000105000904800904400a05000109000908800908400b498888b22c9999cba365abb1115aaaa280d04139288c81901c9ba345615cb23dc65645232dcc5cb23d65e1d51108000908004904004902004901005048000828004824004822005028000848004844004842005a4c445d4dd5998db11652262655a5e1ddc06808925c44c1a01ad22a15ead30ce5532e88b196a62ee548f321ab04941000140803c8a48080282400041400241200241100281400042400242200242100252001460400060200f502014500814e2a2100022080248a4a41000240803c891111119d9b52aa22242cdacb43440c1808024449b939a5165a12cd30dac3d8bae4b551dc8b3e60b3d4aa651d812020292010284488888cccdd6615295d992291405cc0469a088c2cc9c2f128565a1e256e931965e10a61aad18ee567890081412444446666ac94c8ac954eb6b0802060438f04c736774536e2ac953114292ead2c962b0f50f9472f14018888bdd2ba431999aba44b4cba5480c012148308d9c81c9ac313ac25e64a3ab512e523935db42e53e1d30c20007408000c04006c08006c01006a40007208000a04006a08006a010074484888915119598cccd515e280580d46822490e80950d89c6f22a5c551ae63269e2f21e6e8e1d927060400060200f50201450081442920200a09000105000904800904400a05000109000908800908400a4a88400088200f229290400090200f2266666645850c88aaab48d22d23202e41082a0664b64a088cf3957156d0292f6582ed1594d2f7156eb44199b991112a2ab2bd45cc24c808101a0c89a94e11babcc32565d5a28c3b433d9d353a5c615c34c042ea844446667516889114a802f2106d0cf840640472a34ed97795032ca32b6d90f2ae8749853020cac2222111151de43490bbc00ab81933b4a20160211b8d2c34d8d1e32c542d8c9b4c63d2c9d4d1408000a08020a04020a01021208000a04006a08006a010070545cccc8889111155560d004081d05a60c9514d528c5a62dec5e98e62ea5e1a62dab09af164848080282400041400241200241100281400042400242200242100292a21000220803c8a696c614444a8731b9b7bb2555505020743b56a4ac64c289613791783bca1ac789268a3219362149c0c5c44cccd5550889922804181c964854d4acdd1aea270691eda261a691f2f2a114a2ce30a040005040105020105008109040005020035040035008038248288866664444e802060cea2d2865084a3152f6d1342a8cf0ead34f30b56756c50828040a094c080002524040141200020a00120900120880140a0002120012110012108014922222333356774a9b5c47645444477a6791201830514a72c30b3450279c5b846a1b6a7c982865a961c98bb398ab4120200a09000105000904800904400a05000109000908800908400a49a2aad3cc199a44db955ddd9111144c00a83209592c01905c9be520b2ca30c4bd664aa1b0c363d34639d309010048300048280048240048220048500048480048440048420052544100a89000063ba3b2223644aa2c3c211111b79785394210612a0c7407b563948a960cb553182c8945a6a685ca4140200c4914922232aab1abcbd38bbc2c4008201099bc1234155e4a8c32cb9d4b8d215cb43549e5a3452cc0981000180803c8a48080282400041400241200241100281400042400242200242100292a21000220803c8a520800120401e448444488899ce5650de50d5b1110d11c06201d916c44828adc0a64daad632b1e4d96d64d31da9a0ee9728aa844a2a4444666734f350910703202ac02692eb6406498046f71348d99234ecb74d36ead56f094853418889999a22233b13cacd0084012292889b221e1b23e492c55b543c95a8b3d4143cdad1c70a82a932e444576714f50708306020c0a530caf364499524a69034cf8e3490a6c34f8768ec7767338288b0c5a3c4912aaabc5495164e1a22200818310e520dae32d5a154c3d91b39cc53164234e3c3c9dd29a540901005048000828004824004822005028000848004844004842005254420004410079131111495a3333864969c22266555450180742b251103203939a48b6c77c86a9b4b95487a6ca7b28ac3a40c44472560ccce125d2c88ad55140681a49dc9440c80e4e5b211eea3252da9629949191e32f2ce68480802824000414002412002411002814000424002422002421002928000269d170c910c9d72b09188844445ce1962da4c840e10631c055c90d66af2d8a691e58ac2ab15e4ec42a800009a75c2324432759ac636411118658b39126108418c70ac7253c9a496325a476b03a2579bb409e1282000281007a80809995048001028003022003024003028000848004844004842004a40002c08000a08002a02002a04003a5442000441007c40800994a41000240803e40404cca920001a04000904001901001902001900801630aac2a504474c88eee84678cb40260f01734a44f6a06e58ce68335629446d7342d88b316c83350a93748502000482000c80800c81000c80400a93318332222555544449876401020454963c24523751a67b9c86319a87ba18c37968c7a16b92ab9a240200449999991115bc2423ab3322ab4bc08090b832d19942d9364a4a02d33dd03e424aa5c483e5365cc1955d10622228ae90af26666b08f2d96ccad40300544c0c2286c072692f70b259492b0f57924e8b9574b8f16c57502520800120401e448888884445924d1d10ccea9a1191e2814c41162c24852f04c80e55a1eaf2f15e5a29ea5721adb2e5e069aa890081412444c466668b76a88aecd1568a02e60843120469726e057428b2d0ed8b23174ceb452a2d35075134288a0911143a49c19bc3bb24e43a00801c295b5091bb4b99655c4e322c9bc25ad0aa5ce5324b565d500c08000a08002a02002a040028541200020a00120900120880140a00021200121100121080141510800110401f10202665290400090200f9010133295556948888cd299222a68da051805c820da4154a28ac0f06192e5c69d2e5a0d91c72e66e85cd16ae68831111333344445ba269ac01070362541138493a48975b6a2786b295c628957cb57928cb6c92085d508888cccea2d111206a10056408da19f080c810e5c695a2ef2a06595c56eb25a26dd68d3268540800140401f4020266484444888910edd50e550d00401c9a6a4449e09712cd625b28de32d659a0ee915dd6e98d21a5021152227654344536701004268381b24772a96379a5b8576b9384195786a35a182ba881298999911144a632aacd5bbbbbb0c809902a23b0192bda8656430cade448d231c0a4b5e55d3c4b15c510a2aaa444488891114ce682d202041290f50a5084a698a274cf262d38f75752c278ecf527672841200040a000c08800c09000c0a00021200121100121080141510800110401f1020026511bbbbc422911131b29ccccd0ad008401234d3bc1359209cdbae0d5e21b2c58ad261b4658a9a6534f06222354ec666650f288880200a690482346926f92d650ad38b16e4b6514ed314cf2a5771c2220a21999ba9135411553c0c00c98132a942186185e438b4d30bacd65a5c8bc2b4655bce34cb0981000180803c8a824000414002412002411002814000424002422002421002829442000441007914444446666e8cf8b70a94d68a08aab4d5220e6320b544463185036ec818b573788aed3130c816f51388c470f5c208891192b9c52a42bdc4be2b9d00b035195008925864615a3ab651cca3a9c5d429bce135c2bca4cf0444446a66caf0888aed2d5363386a6602e08a31206469416e475596a330c34b18d372ed758d0f8489934c111111999ab2ab2a32d43a2220a4b2c48081828924491dd1e5392e3cb0c5d55b2e3c4c48e323dbca45d3d4104800082800482400482200502800084800484400484200504d51562da8cce523250a333308888869180541cc4b09580c82e4c521ef1aa9ad2255e5c611aaee95cd1e5aa882400081400181100181200181400042400242200242100282a204004491491d1aa5a2e22d35bc38bbbb23430900c9820b3b12985d938560baa53449c4a9562454b9955e44b645d404444888caaa6cb2ee6ce2ee8b296034108264e8411617864a30cb2e74d97227510eac5352d773538003 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 7 0)
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownNil 7 0))
  clear h2
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 7 0))
  clear h1
  exact h0
end SupportCertW13_H222d5

open SupportCertW13_H222d5 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222d5 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222d5.solveLeaf _ initialCheck_H222d5 SupportCertW13_H222d5.v0 L hsize hlin hL3 hhas
