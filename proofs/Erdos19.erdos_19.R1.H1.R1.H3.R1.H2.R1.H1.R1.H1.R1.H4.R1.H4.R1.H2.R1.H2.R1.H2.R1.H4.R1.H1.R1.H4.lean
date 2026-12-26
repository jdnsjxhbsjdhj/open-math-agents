import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H4` (`n = 13`, 1x5+1x4+3hit4+tri+noR+{0,9,11}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222d1d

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

end E19MaskW13_H222d1d

namespace SupportCertW13_H222d1d
open E19MaskW13_H222d1d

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 2561 then 38 else if m == 800 then 37 else if m == 1344 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
private lemma hq_chk_10_18 : ∀ q < 32, count (256 * q + 1) = 3 → (((256 * q + 1) &&& 800) ≠ 0 ∧ ((256 * q + 1) &&& 1344) = 0) → q = 10 ∨ q = 18 := by
  intro q hq hc he
  have hb : ∀ i : Fin 32, (!(count (256 * i.val + 1) == 3) || (((256 * i.val + 1) &&& 800) == 0) || !(((256 * i.val + 1) &&& 1344) == 0) || (i.val == 10) || (i.val == 18)) = true := by decide
  have h := hb ⟨q, hq⟩; simp [hc, he.1, he.2] at h; exact h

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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 2561 || decide (rank a < rank 2561)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 2561) :
    rank a < rank 2561 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 2561 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 2561) (hne : a ≠ 800) :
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 2561 || a == 800 || a == 1344 || decide (rank a < rank 1344)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 2561) (hne3 : a ≠ 800) (hne : a ≠ 1344) :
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
  (s.fixed == [1344, 800, 2561, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1344) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 2561 || a == 800 || a == 1344 ||
        (a &&& 255) == 0 || (a &&& 6144) == 6144 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 2561 a) || !(compatible 800 a) || !(compatible 1344 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 2561 p) || !(compatible 800 p) || !(compatible 1344 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ s ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ s.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧ ((b₁ ∩ b₂) ∩ s).Nonempty ∧ (s ∩ t₁).Nonempty ∧ Disjoint s t₂ ∧ (∀ q ∈ L, q.card = 3 → Disjoint q b₁ → (q ∩ b₂).Nonempty) ∧ (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ → Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty → (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ → ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b)) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, s₀, hsL, hb₁5, hb₂4, ht₁3, ht₂3, hs3, ht12ne, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hs12, hst1, hdst2, hall_hit2, hno, hother3⟩ := hhas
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
  have hq_extra : ((256 * (label g s₀ / 256) + 1) &&& 800) ≠ 0 ∧ ((256 * (label g s₀ / 256) + 1) &&& 1344) = 0 := by
    rw [← hs_eq256]
    refine ⟨bit_hit_of_nonempty hf_t₁ (by rw [inter_comm]; exact hst1), ?_⟩
    rw [← hf_t₂]; by_contra hne
    have hne_i := (inter_nonzero_iff _ _).mp hne
    rw [← map_inter] at hne_i
    obtain ⟨x, hx⟩ := hne_i; obtain ⟨y, hy, _⟩ := mem_map.mp hx
    exact disjoint_left.mp hdst2 (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have hq_chk := hq_chk_10_18

  have hq_cases : (label g s₀ / 256) = 10 ∨ (label g s₀ / 256) = 18 := by
    exact hq_chk (label g s₀ / 256) hq_lt hs_cnt hq_extra
  have hg'_ex : ∃ g' : Equiv.Perm (Fin 13), label g' b₁ = 31 ∧ label g' b₂ = 225 ∧ label g' s₀ = 2561 ∧ label g' t₁ = 800 ∧ label g' t₂ = 1344 := by
    rcases hq_cases with hq | hq
    · have hsm : label g s₀ = 2561 := by rw [hs_eq256, hq]
      refine ⟨g.trans (id13), ?_⟩
      exact ⟨label_comp_eq g (id13) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (id13) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (id13) s₀ 2561 2561 hsm (by decide) (by decide), label_comp_eq g (id13) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (id13) t₂ 1344 1344 hf_t₂ (by decide) (by decide)⟩
    · have hsm : label g s₀ = 4609 := by rw [hs_eq256, hq]
      refine ⟨g.trans (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩), ?_⟩
      exact ⟨label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) s₀ 4609 2561 hsm (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) t₂ 1344 1344 hf_t₂ (by decide) (by decide)⟩
  obtain ⟨g', hf0, hf1, hf2, hf3, hf4⟩ := hg'_ex
  have h0_in : rank 31 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 2561 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨2561, mem_image.mpr ⟨s₀, mem_filter.mpr ⟨hsL, by omega⟩, hf2⟩, rfl⟩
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
  have hm2 : 2561 ∈ big := by
    have hr : rank 2561 ∈ big.image rank := by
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
        by_cases h2 : a = 2561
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
          by_cases h2 : a = 2561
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
        by_cases h2 : a = 2561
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
          by_cases h2 : a = 2561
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
        by_cases h2 : a = 2561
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
        by_cases h2 : a = 2561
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
              have hc2 : compatible 2561 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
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
    have hc2 : compatible 2561 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 1344 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 2561 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H222d1d

namespace SupportCertW13_H222d1d
open SupportCertW13_H222d1d.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xc98ba76543210c98ba765432109cb8a75643210ba8c975643210cba9876543120cba9876543120bc9a875643120bc9a8756431209cb8a57642130ba8c965741320ba8c9657432109cb8a57643210bc9a875642130bc9a875641320bc9a875643210bc9a8756432109cb8a57643120ba8c965743120ba8c9756432109cb8a75643210cba9876542310cba9876542310c98ba56743210c98ba567432109cb8a57643210ba8c965743210c9ab856743210c9ab856743210abc9867543210abc9867543210cba9876534210cba9876534210,0x8ba9c657432108ba9c57643210ab89c576432108bc9a65743210c9ab856743120c9ab8567431209ca8b65743210b8ac9576432109c8ab67543210b89ca6754321089cba67543210a98bc675432108ba9c576432108ba9c657432108ba9c756432108ba9c75643210bc9a875641320bc9a8756421309cb8a75642130ba8c9756413209cb8a75643120ba8c975643120]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s18 : State := ⟨[2306,1344,800,2561,225,31],(readVec13 [0xa0450128054019404902421208902480a3011108844412203090844421210505082441120850308144092044c806103041810c04,0x1a00c206083021808920488242120886042821210885202881420a084a024812209083201880c25202841410]),(selectMasks 0x3d8fe9c3fffdfe5b8a80 initialPairs)⟩
private def t18 := readTree 539 0x130200030100291492814000812005229412000411002914a1100021080148a510800110400a452520800120400a4524950200050100291211112222534a373597b584a2901460319881cbc20a36a02a7a59b84c653794cb594c76b8465987a72a40c4459d59e4cccd1110a6804821885144ef00d24110e5d5a4a2e9a9e164ae1869d62dd68b29e5831117657693333444492201208129051404a32354a348a76592b7c69a8b567c8b5a97b68cb3961604448889d2cd4d559ab10d005081e49805a00951e596b06ea324de951e0ee4f2ea5e190e5b216704882844450e74f4b0a68ccc2c02640218ca9304c48c817750f8a7312f4778aec3308a6750f38b2f3808889999a2222a92bc2809b01010a89a1ca4aa824c3563d933cdc1565344da93dbc534a47092c01014c01013a04000a0200542aaa6a44450e73312d66802e402842cab40538a1946914f78d72f146c8f062c94b12ce76c912814441111b2a1a229c00b820a8a5c4b01244413bc9d32de52b0b9ca1b14bd1d4bb294d4504c32444caa8688a6e02a083473124c049048eb66cf4b12e83726d03750cf8792a50f7143ccc4800021d2b2b9b2a14d013a300c98903c4165c1a0db2bba1dd28b2b544a18d2e1b40c808844488890da951a5195e49515406a010c56472a082dce40aa191cd6adacd29e25d86572618ededca8031113333444467762a85a0189025295114037ac340647a9682b56c82b59a176b8286a95b392110889121349b4ba4bb1c213bca80c283983e08b5105a1d41352dce1c25a4bb42d2c9b5215c2de651500622266668888ec4ed32aa029002a52a389060a65406914ce536af92d5704cf196534f58c7242520800120400a4524111144442222365a36892776701b703817501045472a425693acb838a659cb9c68b7a3b89a56c32a010444615de0ea51111d96004c814c858041d10a5d33261daad61d5a4a8e62972cdaa61b2d248553552222638a96a8a44444017406325415420b02a1869c7ab7a369b85638b1a97b7183989296094d488898e5e6da6a29111005d028c590554809280a9cda46ae224ef1d962591725e18ed60a5825532222763a67a67a4444401980731641552028402a8a76c93ba36718b97c3a6b95945c582961290400012422224444e9138e690ea8aa4666674a032c0e826b635040b86a05328f158d6d88f1375506d390c974af455430200609266622223333ab5a8776231101390454a186902b3628063859ac7b41586c7971c4aba759874298180803049088911131c4222cc51b143a80b382a18ca084124b15d043d34c1addcac5339bdd29e63a4e514c0948200048100291492a04000a0200522422224444a6946a66eb5328e52028c0a63310356409674054d4af1298f86b4d16b2978ed08d318ef401888b3ab3c9999a22214d009043190da8da01d03a61a3c34d92d353c2c95cb0c5ac4bad154906222ecaed2666688892440241026520a2094656c94690aed5256f4d396b0d790eb52f12b724220a1111439d3d2c29a3330b009900c0632a493123205dd43e29ccc3d1de2bb0ca4299d43ce4cc0523324444e68c8c6a94611068c0300a32f71520e4d0052e2794c96aa86353198a96e6d54d8a77738228aa2124514b3bb154daa3b8c80c980b45bb2d023c2bd0251543649d9c095e4a993aa664d9c31ce042224445486ef08f146a84aa8a02ac02e70b237440b8d205536cf869158912c76ce750972f2b9138251080002504445112096a5a268e298ccccd5560049c14a4d9444130d2cc3299e24ab2ee0ab19e696e191e62c9a9d2a02166422255547ab7a886a1a357501930148ba85652062680c59317a84b47a3c9a9c7b264b937c329e22210959d5adce4e950ae695a9c4440580d4902846280eded632e5169f188c9aea711f1064edc9226688411114447295876876a99cca8335555687b012304213b51b540949a0ac63a82bc78c27a3b67896ca2b5938965b21284400012944200009494820000921111222263795b6a34a5b42443447019807514571a9820c6c029ca63958b8c346b7ab7634c68a3b5ba2a810480204a8aaa1111dc54ccb1a19bb8b80d100d21bb2b401499184e138b2a41e5c53aa43e5b5d43622cbcc0824010259a6d9110a888cce15c96096004900d8721ee82d0e514c090562dea6daa449f245f1632a55cda60811115487242233339249549962601573b7019061283603a2a7594b8cb942a6584ab596874ac5c62a0084444888925e20cd62a6688cccd61405d812dc4d705008ece80a5ad225d6a1af1159d16b2a259ee68a904a4100004a4b0d104445288686ab4d686c492e02e40278af430104b2590096734e8ad522ca7177934cec76e9573c00c3000642111152621bacda9018da2b8a88143d011c339ca5e54c2318bc23538cb45546082884444e7530af28acc2c0264027410ca8e4c5281774f0738aec3508a734ceb8b2e751120108891111bb523b54a2a92aa80ac03a318aa0cd9029c815431d5a3cc38d364b39c5dc31e24ca04222464546c8e8af2d4a4aaa02d0028e72ae30049854195670e8d92d07975254d66ae92b7328291912aab1bbba33c345a22208c300cd01992a08936284dc013e533c1cda1dbd2b520dcdcb5643c15000222294cf51086b71496aaaaacd17202e46c842b2c390c0e1619074f90852e55167287934b774a7453482844000842005229442000441002914a410002408014890888911139c4aa1d421ac39221a2480bb0238a2c8d5e1045e014b4bc1ad6651a4b2dab41dbcd35d2c51540822010255454908ace28d20d992dddc4068805255d94e80a30ac27232ce9a509c59520ce1ee969e59a62604111144249a267839a83883256bb0125087a187b1b404a0ca63972c5b9538c627c92375646c93453a008444488899225599970e248cccd960051c0e904d646e88318c0a5e596a12e1d3166eae29e71ed1728a90520800120400a452a04000a02005225132c44448a886666eeaa8e4802960326ae612c04730f44978314ad394a3096c374acf916d0f9342aaab943b44cc9b2451580901892884baa304e2e5a51c3b25594530b9219c35bac51ca46082884445074f4b0a86cc2c0264107404ca8e4c96817790e2b52ec2a9127235166eaed393202a8a91111999a3d43a4d954880c903a1b5d32c011d94029b8cdd2632a0bb4d4438e2a4534a4a0a4264eaaec72d10d33270888c2af402e802652940558b1253610a6ed1578f6c38744874ceb369596544250480002528440001294420000949482000093111133235559b667b48985444446a01520738460117036553a45b287c96a9a7b682cb24ac9298acbca3a81088020499aa911123a1b3c33aa213300c90098a342cc015a292323d0c5ae49bb54adcb3e555bc9c5d1cb0844010240000444552121ca2d0b05524d469c8e9882e6c5b0064261968d09dcd20a9590ed5da152b1c25831111228746733337499a9aa874501205c261a081a230399cc847b965976485ba4867bab754283b4a008444489c91a22a95ef1612520c1998050c2c946558418a928ac2b291e60d4da721e1f1ae5e14d26cca90442222911092a4445092eeb706664aa80260c8f4276a32104605318d2918f758f28ad56b4d7876af58cf4c1088911132339d39c24312a80b2809ba5ac08295b49403451be25cd3a1cc35cbe5d254abcc9062646aaaccc8d09331542892f0ec034a026569006c0ad4ad2ece4299672b568f08590f74f1257925401b8bbc19a2352b4e65e5c90944c35180a1042a612c39b9863d60235c48d29d48ad9338db2494d9b5d2d208000004444ddb332d8ae198488b1ee5c1e50c6960d891402487186425ece921969e2d49d50e891acdeaa32a800000111268a7b6cc4cb248309351a775694380021951c093b264a75863274a52684842a178961422000094a2100004912bb92c452a14ccc22256332b488a009818956300bb83c4a4a45dad449be192db563b0d2e5a359c4952062223291249466668cec40ee680240a8c502eca21526412754a496d1988cf6b30f97590af3673020888922211b1c19b454bb22983100ca813cc0ac1085a1d1d055d134e3a531c5bacacde3133ac3ce062646888ccced2eacaa2af2c0290027054b0068092a74ad362e705534af68e4d572f744d2528282400082200522a1100021080148a510800110400a45290400090200522422224444cc8906750d696a466861802ae0ca272032d446b8560d16f588b2e8b17935788d52f152e950550210804090000111143636726c3241439541a625a720b9817401909674a532885362a47367c8a58b3c80961555561a521a5ddf262e2184d1110048c9c8272902d1dc211e86258f2ef18648e84e5a2af2eb194d2805208000240000044450de12ef1d961050d66648c69e0ad4a42986d407025d528e2d9a0cad1d51d8e29970f2028042100812000044446cb0662d6b64728e55028b4e212c47905212c874b02e6c36156ac2f096ea1071c29040009020052292888891111a329a2c355d1a11bb00b903528bd488412ca1605da1c533cc64b59aa64b53a1ac5bce4f088850f04666b4d2d2a222030e0286042c891507207934b6ce4caf51256f52c4b785678b1c1088891112a1b2a519a12a1809b84b540cc085951905622b43d4dba2b4e43d1caa35bdc1b49042224644c94e72ed28704aa030a0cf280ae2d44166945566cf4913128ce6577230a712b7724198992aab33453c55e4da0a344d3b80aa03195a401b82bdabb13563c0c95ca0d161c0d5aa39624e49d10a1100004a510800025290400012908402049088a91114531999e4c24284200a018cb9dcb090311c851552c63a35e3a4b45ac35d2a2c3a2bdcd084201024511c8888cce5a9e586004c815140a590d0a9ec0da065d52dee1465a86a2d9dea0e9522842100812eaaa444491068f346a84802c402c63152af204ec50b1743306ce794af2ed72957508a771c2c8cc9111199a2baa345bda0809903d29cdd048129331b0e2543ac238dcd65c38b23459922ca062222f128e5266668ce540cc680240ad04e2d4a217074127952e9650aa4d948f308d68eb73673020888922211c9c19cc535d22984900b284bb40ac1083a1d1d855d14e33a561c3cab2cb96435293ce082cee8864c4b12b56ec2a310024602864cb00f0093698a5872b4ed6ed4913370ad47744f53282502800102400a452824000822005229422000421002914b04001308001241000301001300801300401308000621000220801648888cbad9999a2222d3911111809034859288a1903a51e3d4b5ae432c4e55bce2c3dd3453b2d9a44f1820009840009208001808009802008a444454a1d1110cccea599998048114085944d1818d0e1e166b0ae2ade570ae99d665e0ab28de58c20003c10003904000c04003c02003c01003622222ad486666ce912904444802406a0c24a2e6417073908acf35774ce8b312ce970b5492c4f1302110018911112959746333395768bb354568012047021b51c7305373964289cab8ba42576859b6aac682493aa0108400c49aa1caa0d14593cadb39355088891981b043824d099d082dbd6144e2ba332295cd42da44b390cb5c5a5209209001c2200011111157499a3b9c77ac33333894857b015604221381b50c3c0c9685974ba46729a5874386bc67ba2a82a4104800c49991b3343bba224220aa0a880b0390193a41b39ca49b0dcd64290d5ac3c5924aac4b5d564c9082400625a555e68cce1a929911110455c05ca040c990564ee40169609aa6ddee6994a08611d8d1ee2ce58482200708800108400a65208804608002482000602002601002610000c42000441002c1111176258444333925776801204732ba51104c0334545b89a6c9a67b25889265b7ac96bc9394104402304001241000301001108888992aa1a239b12b330090233918b2882284a42c49bd92d4a11bc55dd34c3dc54bc4c6082200624ccde619aa5d962181110455c0490854c9904e682c00d9725a2dc9ea15a72e46291e9d162ce504a0900004a811165736438bb9974444455525717c92017026038451ca3b03b4a1268a97b2c5638a959c846b7ac92635aa110800c48888ab2b1cb1ca5c222243aba8090118194a408d202a22bc1b4dd12d31c3dcdc4b2bcde3b3d4b0222381246664cb7798c400094a8ce33064f702402e8774e6871854b2ca08d248ad340d4b092b013849a251d2d2c4d594c8aa80b20b422009382b11ba82422ca58509c4e13b309d5b9443e51b145ccd9cf0a0900020880148a44100384400084200532908402304001308001241000301001300801308000621000220801648888bca9999a22252933300901b811b288a1b032244614d5abbdd42e14cc2be155db44d24490842011820009840009208001808008a444455551110cccd9e180481141c86944d241ccd7261dae89aa631caeddaa60a6190e228441003122222acac68c753308894eaea02404c06529022980b48af46d3704b6c750f313668f12b6cf7281ba25132aaa9bcc9c8cac0b50b5220090438195cc2522caca58c51935bb0939dd41b55be65933aa4f0940a000409002914a0900020880148a508800108400a452c4000fc2000f904000902005c0200fc0100fc1000188400088200592912a2abbcb9111423ca4419998098364398a95a814014acb0c525e60d24b2da5cb8e5345b51a362ce06c3174e666688884440240a284eb268c06540922b6d30f51742f2cad4f16b38f90d7891853bb92220cd40caa929301b203ac203d38255b62c89dcc2d164b1894595cc1b0d2990a34c8188001f84001f20800180801f80201ea4e46648ccc9111d5dc9c14554060105e315a418d1cc1e50e2e89b28855a6e2eb14989aa32dece60c4000ec1000e904000902005c0200ec0100e62432b266664444f094a9010eb00360c28550720c653219699436af2caf1497832acf095974ead93422100709488401184001f20800180801f80201f108000c50444550d50d999961ddc048251881e04641da9d924e309528eca6a1716ace1d6e8ca1b1e40442008c2000fc0800fc0100f4282822c8ca873504a6a02ec090432a020d6ecb88e4730a94c5506e6f136b1446f35251022080709488201184001f20800120400b80401f10800110400ae50444550d50d999960dddc048251885e05a41ec0da8e2e8953170a62acd16328ca6add671e48441008c2000f904000c0400f4282282cc8a692550ae6a02ec0704334020d6ecb8e84730af514a56692c5506af169725142482401d08800045209004620007c82000602007e00807e08000c42000394aa2aa44446666888f0812202406c8c60eb752468085032d8f56b6350d2f4f03939136f48cb28332b14b9999a2214200901ca109c3582b9a022bdc4892d50cab439450adcbd3425bc3082401188001f81001f80201e84c444591e0cccd19ca41a004815a49c714429cec26a5d928a2e0992d56a125921d688ee23841200e128668708ac8ceb12f0b2234024048c641226c60cf7494b0f7284f4a2d1032b74eb15376e720209007091222256b11143636cc9c00397a98053841c02707122726a54389b9b83a6546b5490a61954194120880742200042100299482201188001f20800120400b80401f82000310800110400b0484444e2a088899211d81d9004c16a4c4144a6e098261e0db12eb15925e8ef120e9d71d52ae258411008c4000f904000c0400f4262222c852666690f0e0e80240a904c2ea2172781272ac8515752916ec544eb696d4b1471c20880709888623334a54777b54791a4063016a82b098a0359273615427bc4591bac24b6351c214c75921282400012921100742200011484401188001f84001f20800180801f80201f82000310800104a60648888ccce9dae124961c0514c4131c26d9c8c24ad5929e32c661d916945aa629b1520e8a60422008c4000fc2000fc0800fc0100f5224445733622226ca94c99405300ece658048122a38ec8a74f12aed16870a8d4b4873906320211007094888435435466663577761140120a863207189907b8565a9c432b3ba14741b257b29a35ac69410880384a244421aa1ab33341abbbb08c2009050b19638c4c83d82b5994c562ad4da19620e12bdd1a5634c14eef714228666ad68d60ccc0440668a0431347230c4e60e2780d730a2994b924c8858b74e96b194af44242200e8440002392518e4ef27552b0ccc08880220ae02e862a64c839208f4c0ca7531784f24b47704316a8d7131653c211007096111174a365a7934884501202757321841680690bb97a5362397b46a39845a8549ba88141200041100291484201d08800108400a65210804620007e10007c82000481002e01007e08000c42000441002c925455779722228479488333301306c84731525b028029c618a4b961a49c5bb49716acb6a38c598108402310003f08003e41000301003d48911146620888a1ab2ca45814c01b2b11813820d8e3d3c22b49dad1bcc224a9d3bb55e28c8084201c25122210d50d5999a0dddd8455004825d8c81c62a41dad196ea720ca68ad0d70ee85d0714a32e58484201d08800045210804620007c82000602007e08000c42000310222258990000436a639547198b57b83c1202b9070768541a934a1368591a5436364aa6290108402310003f02003cc9888891491999ba3348200902a53940828d411d84caa3d345db23d4b5c3a2c32db39c4084201c2519919d14d0d55e65e0440480a0d0c82259980e6946de3290866ce1dc696195ee5692204940a000094941200009494220000949601000c4200011494820000945038444eb4666708f290a176376002ac628f75840c473816654b8f148d2d228f14b2f6a588d2eb11394860100309255522233374aa94323666013607189655062a32a031a87b94ccb7914a87b25644918cbb4894099888a15cd526ace54221e405c104c5259818a24830caaac65cd52961daee895d95ed0e72ea584aa4e93304e6675504f0d685402c80a330ca619270a756102e96c59388436ecb94874f164ce7330013c888dad80033a2a3c4a89921b5c0130840c240521934ad3d4abb211d3813cd1ab5c5050c444b5686b6d486a08a8802e0f26389140c530418658e2b6c873174c26af344b0d6e90d372c20889a21c333353d954611111343c4009a84a9d940c8234236064e21bd2cd945bad0cbe122b559bd3a5209482000094884459cd9cc888a119d226daee004c15906ad46700ac0a0a29eda690d4d5d262b1aae70dd65120a70c0200a128284452710ac748cc2c032402b0e8c804c54c1746f31956b2c3490a766e9506b2eae7146010030909990005c34362430b8b3197176ac59b9150680a42835b2467724a5386872043c2a82608e099a488ccd0d6a5520a21d0061c2858721a98820ca424d5e6c5289165da8f1165d6e12d0a40551242a3889986a64777170142076835750329c49a60b9ba81634281654737b258a59a939011088a62a5d9111424bbe51999992aa28098343dd1a8c5814814e2dce243b5d3cc22e530b251c353ae4cd3052c444e8686b6d487214e802e0b02439520c513019256caf62871728d46ea74ea4c6e991202088a23ac1cb9c43b49bb1aaaac0a00b1019151a8a2a054dc065c4b9db1522dbb4dd0ca334bdd4652d10844488b2cad14d19796666676a22b34032e0c2506254e806876052b6ec3950f8d136b469378b52e8d054c24111446759a7ba739633373555586101620422a351154034830c9876bc92a937a6bc8b7a864589bc85a4111550cae90d9ddde8d5999c44404825a0925855c1a00df16970a2a6ce12eb0ca4ec96906521e604948cc9549d9e9de6f31a511111c6c4e954c05a0084b104d4c15e4d02dea0a6f1952285a5ad228e5b2e2a25eb0777835522249845866414416150123076328407505a6ab7921cb483951a94c8597b698bca9ca981488d559ce2225a4d9de905aa6405d0144ca100a65618a541e91870def2e8526d89d28eea322e604a1100004a7888222ac9777a93a6993331330516451014207529308a4b2798c80951a9c64b1a43b56cb3866bac54768aa129040001266b06884b47544cc50ee8eeae002e80c3134e10d294eac6143738b08446b23791658d962a72d301349113c39aa359ba82aa80b8209950cac8314486193a58b41cd545baa532cc55a1b5c5050c444e8686b6c87014e802e0b224c27500c530190572af6286d708d46eb4eb26e99314312b1994c43b45d2a822208b4009a395194a0ac21b83002cb394564dc0d9a548db2c54e3bdccb000002286c784d9668c444515358f28b0528a6420f02ec1616f2a9166d54c7896b04142d238ca334250880002525804003108000453c33999912caa24ad5411a22200880918489420ba859a1263015ac4e533d632dc3cbd361c55b2e4bd00822010254554c892a0d2590e29dc5c0688118e15d6580a70ac26c9c594e12c691a24c69d61ed925e403111a28729333346996066634501205a4279651078340983cbc749a858265ab18267a97b4ab39810445129c8a0e6e2a99d21d6009805d410cc6e08415270aa80b25e2994da14edf2709926e9a58a68216a222835344456b3850b8b05670189419324b71072480ca259a856374153679accba526ca6779c148c9558e1e25ea0d9d906256805901c4cad04a914196c09e699e0d2e0e859560ae6ae6a326e58577735529984a849964414615150123046328407505b77c7596138b9a213a4862b9a58bac698c9a1249249601000890000425451111357472a9a77122228698c633572009b81a817016c43579b76542b46bc09b543accb1a20c44564948cccd11129c1dcd1540482259885d442d0f2410ea9619e625d6aea45ca2c9a2b22ce603111b42b23333479859872a3545012064561ba518a0370399c76b425a8847a9c6c249286b7c939a084588891cd1131f18d9c1642e298065604cd1e6c42091c830b16d224e996de9a468a5631d94eaa70575153665648864781486199013205232c407903ba5788619a3b46a9472b618357849abab694000010551c8cc95d31d1884454e1a62c8ee40840ee0ea31c655d09b0e98551e9840a99165de8260515735a64564868879148165550132012329407503ba7584bbca4689769a472a639b86935c8b980a112665988889e56a924dc055aed8c058c056109c12da24aae418ee1d7305d6cf06129ce95e2eb0a8037372394683889422779a556116a86401a50312375078609876c8bab49c25398415bb4a9462bacbc9a220e21999665554c99110968044a27088051c05cd1ac6300d9515812314ee5ea44a9ee6ceb226ac9e96884a0900004a5088000252c020018840002262229909306667092ef94444546aa8a0240c8af84a237206a07372d4912f790ce9794ad14530ed955674c1888945b459999a22214834c9a2a80902b5138ca88239cd021a63b4594d644b5ab0abc5bd165e1ce08844522514c888a1258e15998c955004c1d2a305946ac0940a5b2f120dea65d52a32dc70dcda6eae786662327984358794372740120561391546802a70ab48a978143bb897a3259256b94aa8a0c444ce549a619ea1d51d1556280490258c8114450c2e729d6ea5a1cb22dd8ea496d9e290aa0e600000557a43243275a9ccc21114308698b2157a210685418c709b6734a923b62794a6cb045a10359c15925999cd33bbbb4c4352aaabd0cc5a009a824196285dc81bd3e13d5894234ad20b449620b4156363d10844688cecf14f326cd6a32e02ca0828640a24f280c526d956f26b0af037344b107751351c2844000129601000c420001110701116782222bac43713b423959652a9a785906051281a0637ab948cbc780364c17084634cb9a0c445e25ca4cccd19c98198d0048169209c59442e0d824eea5d2ca17099691c6ae611a68e40555366287498b19a67846870440372069159cb450a6bc4c0aa289371b3b7a182965473124194104c911a26221de4e95465c059405d0ca140d812289ce72d864e8a62916e495a899dee2304a0900004a5088000252580400310800044c445a2960cccd1a2592c88a4d51540481e11b09469d40ec0e66e29531adede1a52b060a72a9f0a70e8831112b728333344446892934550120596670951a50348344cb827c69aa86b251928a7a87bc43980c444ad4acccce125d2609e8d5500481a1186e9461c0e40e67258a292ddd6d09aa1b0955eb324e680000b334a11113257b59776143248698c4250c740a83158170195436ba26ba2749cb5a903962b59c145d4d69919521a22052059d6c04c8048ca501f00ee29e22df291a6d55a68d158ea5e69cae26582151458452226466b6456989812013034773ca91290260266985479ba31854a7bca5828ba5b679a11bbb9993324334de244aaa848bd662009280a193283e3e1b49d83558c92462cd5c2409d29165a5c3500828e68644c8d2b4ea2a2ec024602c8650a0ec06d2f7456b12f4993516aca90f3505371182844000129601000c420001135556298233334446cb08ba311012078169ca1545403b04342789a6bcb6289ca7627597a27c3980c444a99e0cccd110901d0d404815e4a185144228d010e319e2ca6971e4ad85d5a56a6ce383911262a684339478770763550120564429a751052370b781ba94863836429ab61b5b7a8c920ccc911da2561d59d544640590204d09d40e6d25c9c2465e2da891a9662cb14969aa0e28 []
private def s17 : State := ⟨[1344,800,2561,225,31],(readVec13 [0x8c044422111048814406121088842420a0a1048822410a0610288124089900c206083021808c024c024412109044812241110884,0x244121090443021410908442901440a1050425012409104841900c40610305480a105042811404a0150065012409084822409202,0xd006103041810c04490]),(selectMasks 0x3dcfe9c3fffdfe7f8a80 initialPairs)⟩
private def t17 := readTree 578 0x1110001108015104034ca48400048200548100d329302000301002b00806994940a000409002c0880699504800104400b04201a65422000421002c20806994a210002208016204034ca520800120400b20201a6524a810002808016804034ca2511133a3cb492222486a6454301930467711b0832452420c915ba678a5b879c6834695b7b69c87a5c82a81555448888cccda92291a40480d0c1d4ac208e95e96d2185e7059e6132e066dd929a86166de5b26823b76468972222a1485455039601655ba80162572c2094b8397a183c174653a74189b7839b4ba29c02488844452de0000161aa1950e5c4d6990ac0c84208700f1aea49d51e6e2991611ee55aa5629d2db28864000812a48006a81000280801680403508898b299221a4cab32a380a1000bc0cd49421cd0259539b42935d62bc439a8a131ae43d34acdcc022308c44466670ea4024800b0e2627344c7204934ad0f6ca90f73574cf2a908d850ee771c44040309540800140400b40201a65000008888cccd459d6220a102084c2283124c92091cc5ae9d626d5a685f145f25aeab26d9d4594e782888222793434453780160471958a2602488849317a956b47b1635a5a3917b635b9a22ac9018040204aa04000a020052284cc88891726666f30aaaa26256200ceac863286b42aa8775052ce10579412e41356f18f850d534d402aa911333399ba3244c809018a402b28311c954ca359cb8a453c8a54658c15b2dc3d299bdc90a410002408016404034ca4c00081282222888950e4ed36ed94aaaaa0246042ad036a8130a095792f064c730cf578c6f351978e54d67286b48502000501002d00806c4080cc4040329555352222a9386a8960172074261554208c0a137b8694869ac37b9a381b653b8149a75439013000204a2224d5511113b3c44acbb2990810529a32d3a3ac2118ce58535cb9e30808349c65dc20b3e0bcc0a4100024080148a4902010255020005010029131111749574c53333674886a96012024a6b511b093c03938c247658b9854796ab7684ba527582caca3a40c445a159d4ccce119d29c04809906946c260e8c268ec9da152a719d26d49585f2215cad1e4e5848100812882844450e74f4b0b08ccc202640610ca9524e48c817430f6a7336f4278aec3294a6f50d38b2d3444040309540800140400a45554d48889d8ea29991d0a005c80516055824990b0298de6a32cd1aa1ee5e8c66e1626cdd250e60289922275a4344538015041734199602488c2b9b7865a3865a73b47129c63a675826a8a1204020490c09111323319acc543492d280b381a0a9890211cb65c0363d4a42ddca40b3d55ab9e43d2a4bcd4f0a410002408016404034ca4a810002808016804034c800000888caa1a115662e259c8bbb48d01b94062b894d8be049531aa45ca2b5c1d55a2b1cc329dc52145306222aaaed26666d4908ed2024046980a2210a78eb167454ed693112d6e5494f290d64cf358b1301999a4c523b932923932b888881c082048a998d5e5bd03d9234bc2c54de12b2a41534db3dcc2a134f0a810002808016804034ca00001111199c28b1abd991a0490e3853024c1239239b0ce42dd42dd30e48d3c4b2e2e45d1b0acd04232444caa8688a6f002e084a75036c0490528b66d14b2e8cf527170352cf66ac32e57182888a292a194cb19154b1babb9900dc0520bc0946285e3902cb5262c9dda1be3454b1521ae1d0bdb351094420004410029131111333a82589c86ab59644444585c0127029465113a30434b0ca7b98c526a78629cbb52a8679854a9367bae0c4444d611510ddd5199a91d5a260048088c5c205f25d025aad26296db0ad95268f1632ea4ee95e31a290520800120400a44dd5dccced6991125a715d9ac624060088dc129ec0d214e525b1ac69608495a5ea216885af066d30f2883651333658444788576a65012022394791b0348038a7c816795a2b65a17c9a8465b54ba63b941422000421002914a2100022080148a520800120400a4520880409540800140400a44c8888ccd5e51119991e221d4d0094405da008aa40da0e719145d269aeb2dd0566e4631e96f28d6229a905555728768aaa38474244012032109655a960a454b4a31786b92786912b3378c65b817398499610440204b0b3121141bd3ad1a1adc0b809901ce5ab540119203625438dca938ab241a8bd4c5a2543acb4dcd082201024a160888914d8d12e4d99425140581cc626e2881c9182cb1985324d5dcd68626d4d26a245ed6aea27895a99ca8b448777468cb6666311101232407601915b760ac49b58ac3283acb2592a8bc475816537534a40844448889925d1aaa5ade548ccce95805e02104d546ac0ab0f00a721a5d2aded1a6169a2cdd51cd97268aa8520800120400a452a04000a02005228888044454a6e66a70eaeccc4c20c42873902974246c5108ca1538ed778ae11520e6b1739560b2f3402aaab943b45551c23a1220090192884b2dcb0522a5a518bc35c93c3489599bc632d40b9ca490c2cc484566f4eb3286aaa2a034407012b0d6e54c8c18876e3350e42ac90742f27168950eb332c10889211521b39adcbb3292aa80b401d20ab894490354e0536459ba4bc21dd61298e3da354abccd0a4464aaaec6ed08d126e88888c36f202f4065082252b4a197204f792c275146d0f396878cead57092b0550282400082200522a1100021080148a510800110400a45290400090200522921080409540800140400a4485d5c8889a24ccce1aa1111080640d4c111e15808d1ca2e66872dd5ac61b16687169a2ddaac672aca88391155597333374586669012026456a11304536306a8219748abb874a29c9b8752ca879b7b59610840204b0b12aa922253cbc4bd48c00a819a5d032932e023ba38c9dc51350c499591c48bdd415a52e3b4c0c2000c255020005010029155555222233396734443210821743605a58a21421306798bcabca096789b8a076c49b638547960a620889d50d114e1c05810dc66a2898092212e05e594e91d684e58d6e5895865e88f2284210081242224444d506672d0912e4ee02e06a94f2224c047208a770ad34979374cb18830cb4ec956f06b9382aadac352433bbd64c444309a222009191038822aca3dd02650c4e1b5ce30d91d61db4d2bb4e0dba9a520a410000498888b2b24ad1999a34c44d11141a80903b2095a8b6031d01ca6564a2c5bbc2b64d5ad3d944a413e4c1d30842010258444d4cd1e8999ddcaa15005140a4c6e05824d9d8dc332926ca1adc68a0aa116d66922dc8e50520800120400a4513ba8911134a9999a5342a449442980d81a3e424b93011c83c1d58b252ce0acd3265d4ab0c5bb0e5bae530422224444a68ca7488684a68028e0d50330241654921586ad0f536e6ad390f492a6d6af7306d3013d291113c9999c22a42b93c80cb0218e43513011cd1da9d8bc524e2bca0c35d262bc40adbe5cc066264aaaccd09714f928c8293134ee02ca06409126e6ea18d792d58f032576435087894f6b0256d48b25502844000129442000094a41000048088880002a312c512b636602a3cc8a1d11e39588bc98464b04d32925bc4522935bab3da541d2ba34052084201024a1a48889cd8d12a4d61c94054120c5c06289809222e716dea4d910ed5ea99c654ee59d52b25031111a25492533335477cb54012068291c8613c03087974a528bca52487966597b494756a3b4980c444495e12dcccce11ca50124d80481949c429856b20e420eedd27096a151a891d62d9b1e92624e7821c54222277633336ca547721b39901b0354870998c602372737c416a58ba1bc645886519a64a98baa2000000444ddaa2db3121cd1c824946a15a509c018c6547024acd92a161d2ce9d88e1294ded063268502800102400b02201a6542200040a002409002408802412000411002c10806b94a2040344c60002502000442002441002440802440402608002610002482000602002601002600802610000c42000441002f91111582b333344442599012067b4511303430494389a62b757689b52a6528cab728b7a65ca9798220201304001308001241000301001300801188888d2939999a2223caa33300901810a28a51c03a1b4c65cb92d3d645c92cc13e2d5abb5cc5c34d09800074080009080069040069020078400078200072080018080078040078020076444468960cccd11116c94048190c414624d68111ce2e9a5cb1d4a6ea19aae1ca54b25e9ae1e5041100384400081400481200442a30001281000221001220801220201304001241000301001300801308000621000220801708888ac131999a22154a80903a151a88981c0224dc3cb5952bb44d5ae32944bdd453a2b4e34911010098200092080018080088444449154cccd1d94a99980480dc90594580e824e15e891662e251ec96ae5a29d2e1da6a2648504800104400a45220801c2200042100299484201182000984000920800180800980400984000310800110400b2444449ad0c950c9aada6525c2615cda405f056e85eae1410eac9018ca25560c81b10a99260a0660421008c10004c20004904000c0400452222330a66668888acef0024060c434a288700c876f4d16a53370ed4a50ad34ea534f0693202208018911115656396349b844448757501202032a4811ca40544578369ba2596387ba39b6c7689a576739a114962f118992256622459dc60848cc04c0c116a5d498da1e972c61315a872e1249d289ecc9e6eb31aa90502800102400b02201a65412000411002c1080699508800108400b08201a65288100d1318001f40800140400b40201b10201f10101f88001f84001f20800120400b20201b80201f82000310800110400be5555448888ccce591291a40480d0c1d4ae008e961291a245ef2c5ea11a4726ddaa1a86165ee5b268481008c4000fc2000f904000902005c0200f626a8aaef0e666708f353244440240d30e42a96a07207272c31956951682cb8830f794d78c854b4738260007502000501002d00806a40807620007608007482000481002c80806e008075955551222233339644a46901203459075c8023a2a43468917bcb17a8469189b76caa718b95669611040384a0a2aba43218d4dacd5333011144a0143980e312c15bb02b05d1e0daa4badd0e41a0c4d1be395b621ce530904403a110002108014ca8c000fa04000a0200588200f411008c4000f904000902005c0200fc10001884000882005c2aa2aa444466673290ec8024068c610a532046cb2a82ed51797834af0c312994f750e292ed728208804620007c82000602007a131111747733334769260660120582416513a50360938b24c9a59a472b8c9a68b2498acb7b894104403849999a32cbd24b2c4432c08a3809013995009e084bc42ca2b4d6593dab4d264d433a30a2dd5c1cc0a0900020880148a42100e84400084200532a30003e81000280801620803d08402310003f08003e41000240801700803f0400062100022080174aaa8a91111999b222234d00901a4983a95c011d2d20cbb425d58cd3b46360c2cbdb458be2364b084201188001f84001f20800180801ea4c44458a68cccd111195e9dc04821188c1447028d2dd26d6298b2249b16ad65eda32e5e1530e5842100e128911086a86acccd06aeeec230802414c658e312320f60ad6653158ab5368658974e72e384a958d38242100e84400022a30003e81000221003d08402310003e41000301003f0400062100024a8aaa91111999c24bb3a00901a43183a92c811bd5a58c4d2b0c4a5b3d4c50de0bb524ab448084201188001f81001e64c44465998cccd9d0a9c1c048152090dd444218ec26ea58921661d6c9ee32a54925e9a8e3842100e128cc8ce8a686aaf310f022024046864112ccec0708a34f0936513758f234b6c2af752b471c2502800102400a4528240008220052294220004210029149600800c42000441002994a4100024080148a495020005010029131117a276933334444952604012085c45113840366043a62876a9b5b7a9c528a698725b97bca27b4a00e191918cccdd111555404809c416119e00d68d0d65851eea48ad85e62aa62d9e684ae214e48311187587a33337548666601202461b15a49036036369a5894c7228759ba4975482ba781a9539830040284ccc20a5933a2b32bcd554019082825491c24dcd385ae1bb10c33e228c118c2bd1309c5b24ba4b180200c2511122218cdda5cda4d5595c414840e951206e1cd204c25ad4b2b0a681adc99c2a56e62e892c9e684a8100004a3a9dd1b322232b2bbbc308190902c3a40b5a3ca338b101cdac56502c91c4d1e121c04d2d4b4b0690d1266690f28aa0240422f0a6c0ec6b410a764b0952cf2c28a552e4688f152cd5710033199bca42a53c91110091ac0d1b4a339811050292c8de423a54b8ac5da44b55cba1b3470950200050100291239c2223654445876563060160481ba9c207246207496713598ba3a7815cb831cb9a573625b898155589a0cce11909e00480e451d696680e02e0d1c859ed26ad85249e2185c972d4969a2834763339765554c922220180851a92346035202b23c8ab417694b1c69a8716ab894743a590111999112a5354d33a222b83acb8a0881a80b31b8990595610264c53ab4a45ce23c2db0e4c2d5c1bc8c5d540904010249964889a90cce9612141dac05c0c4529e48188e482ce321585d2a652d5a1ead21d96d64962a58520800120400a45108b1113a59999c3b5a4383e2aa800a29c10ac880311ca159d3dce4522b55cbb462465b0bd4d2ce355d2180200c2655d6248cc91111d4d8e2d804d80649595032529d00c5a2c9ea6c9c615a9e0a84e6e2cd692e504810081250c444e8686b6d486e14e802e0a2c375040c530419316b2f6286d148d26eaa74e994b04737282520800120400a449d2888b2e0ccce129921e427264200654c4aa6dc0188e5d60cad6f0692585d51a329b2285ed11ad49da982112227584359994375087501706326ba1106289409928357ca486c45b837a94c7531ab5249961502000501002910c4200084b11176865470839a31625b92032018a3b1584957b62a7849a56267a8945bc740794155489dd8cd91d22e80480d945215de40f0824d1ece58522a6851a32c60add6694a21833a1376783a97a6c46646445888b9a351202007481b585b65462981a67429c9b7a1c03394cbaac793b3b8aa1088911165a1ae32e69a4cccce4546962c069c0498c4ad1500d0e40a725629dad6df05aa21dae7168f1d1e0ab84a1100004a4b0040062100008a3030538679b3bb46654791a67a2291071245ca203b168b916b598964a53c9a7504822ca67408ca734b8a61048020495cb91129b1a2449bc2855180a820ab3d3950312404412e258c9b38c1cb3d59b50ce6292245cb0aaaa44f32e8c669151320ccc6e2024068492c2aa1447212b12e6297194350ce6cf638914d6a550f3c10889911b3a3a253c646121a24cb80b282b0da48a5012615864439d35a929b3dc4d439d2cc31de495006222446ed0d27508ed2f814ecaaaa0240a84780a2290558196b526f16d490ec95366d168f22f166534429192ab1bc444cb1b3bd20b52a80ba00994a012902c344c2bd230e1bdb1dc2d65d0a4db3ca1644ce0aeee6aa53514917338c8828c2a2a02460c65080eb40b4e98eb4c25127562736984d3684d130b9317402844000842005229600800c4200044100299520800120400a4520880409289c2225aa33338b648790b56b01503143ba42a062390b72a175864a96491587c98c617547b5687ca01044020489b91921c32b2a53c89a80a1032054bb5c1493385448d1aba139a8a4328c4d59e463ae5c48082201024268001148c9598c99c191466062c9e5a6d45015c5a80e092e8d5cdd6a4ae0cb192d02331d2505208000240000444c92cd5a8c890854c95de632251ad5c0228589e805e58d16f22948e52d8d254a84f2f1867041100812eaa44510c6e9346a8508030406a2d74af204ec560b0e29366d5432a872d5068308e7351813889113e29999c2a2a3c8555d044a00d31a392d4880311c961dcb0bc5aca5be2d23464b243dad8c1452004a90e4b46672cc888ccad54336030e62e46d4900c0684c0942e5390b736a24f91378b076cb29353c250480002528440001292c01001884000228c44522124ccce125996ac88a8d5500481d5b094606420ec0e62de5231aeada51729ef1d2885a5f0a98e98422008124ee86670c44534c90f210c02a0a2a694e460c652e10523512c97992d430970834ed8a49397281888955149999a22234c0141a2a80902b33cc28883d1a5021ddc13e34d5cb2942bc14d8cd463e21cf06222c4ec4666688891340d5668aa0240b12e36a2608e75009484ed371594c4f3970b90d64cb37929401888aba2c1999a33c33dd9111aa2a80904b3539288c601d81c4d652a435bcdc323d62a394e0ce5125d10a2ea6b4c8ac910d0f02902cb3202640464e80f220771530acb948d2f69726b8d348e58d746971538281112462435547443a9a334925201b60587130154085aba439a829b36726478b9c26a793c12a67c9e10446612a14d199994e9d5a2c04808cc904306425da61959d2a2d4c96a2dcd25ee629685d32504c6cc4f5770b166f44666eaa0226d964024811294a2d6a12f06d416c987452f8330a568e34b97284b12f4c1a21b41912d1ac3bbbca8c5009300a19028a54a403dcb961cac355b5d0e2ad414b39a433a490a1100004a580200310800044c44488a1a68ce51d1d9c1d9cd540481510add4464148dc21ee9a2712ce31ace92625dae9aa166a27831112a6783333444274074350120592861451308a340448c678b29a5c792ba6975b61b59b8940c44525094cccd522096c1e0d500481a98a86244c1d0f02115d89662aef25099eaf1d6a586dee60336734263859987695517a012401342650783045ba99ab4217a6876a53b598162b29798a90141200041100291508800108400a452c0100188400088200532a4100024080148914c888bb4123c5a3332bd0999d8301a8822b9d4e1848c548b03a42dcb5646325ab9154623ad995e5d453084201024324001e10888d910da02ad65d498e2685c0540a1728a1adce52052a584df0d2986d2dc08f25031112582593333847949b777735540120648217517a083c039a99628a4bc6c5489ab5b76c461b2ba3a214820004810029144e88444d306667752c90f20b300030a62e4742800c4728569792af490d6b34d0f8d7122eb4d6b993c429c2b32b95d8dca5632990193020da64c283b5e403d1ab8c94409c922d3c909d5a53930c80ccc464e9086b0f286ee4e80240a2722d6d10054e1579356f0286ab28f465670d29524ad520012a4392d499cb4422232b408ddd80d398c91b0a58301a0245d3a94d461d4ab63943de0ab592ba4ad00a1100004a5802003108000444300445eec888add90da06298a2566948d0ed641c4144a02cae19ce532a931c0e19e529a1adc5932803111789729333346724606634012054827165180a83b093bab7492859265a4598a46716b9a39608556cd2cd08889111626421885c04c1e94d2e2572980a410b326c4d59d84dee269d22b1985e266842324466778a799366b519701650143205127294064936cab793587834ba5781b9a85289a921302000301002b00806994a050002048016044034ca84400081400281200281100282400082200582100d729608001610001482000602001601001600801442000441002c40806c94a810002808016804034c90888911129b54a49d5419400b3850c4a8cd903250151badc362641a2bdca1b45abe3aa1b44dd394f0288000828004824004822004248000848004844004842005055d11495ca0048c1055a11d9429ec2a4a5e860d0c4a629964e069c9a188d2d0d6001440004140024120024110021240004240024220024210028288888aed2aed060242652068b930e92966c4a0f51350ec02b82ecb16540b0f44c290c2408046080016100014820006020016010013131111464586b5333364877a767012028417051b4303934a9586a2bc89645ca726b8ca59a579c2c93a0304000b08000a41000301000b00800b0040098aa04000a02005a0100d328000088886666ad50acf046402427005521894846e8630cb4f7356eca330ad0f7382d930f74ab340a200020a001209001208801092000212001211001210801415321321321407c981860b54793a4794213a6c5853280b1602163a8550267a67c211000205000a048008ca482201182000520800180800580400510800110400ae55020005010029131111222946ac3333674080120542107513a2309b387a4685b94b6798a569a4cb8759876c9b6980510001050009048009044008490001090009088009caa2392a943809182109b024c2cbdd04b094539abd4091cb2b3d25c3d0b221abe082201182000520800180800484c4445d0a9d0b0cccd21821900481589c62546c0c24ef1a1d2e696712095e949b2e529e61aace60c10002904000c04002c0200242a8100028080148988889114a3561999b3a0400902a11883a8d1184d9c3d2342dca5b3cc52b4d265c3acc3b65ca0288000828004824004822004248000848004844004e54c94ca0c9c06101c8c51a56e026829dd4d86521449e18e4ada9d4e469191e0504800104400a45422000421002914908402304000b08000a41000301000b00800a210002208016098888a2baa4b9999b243d23500901590d0289c2981cb63d2344dab3ca61544a3c362dcc3a3665ace0842011820005840005208001808004a4c444592919d4cccd219e59c0480a09064146d0c0e53215925eae99e2c965d5aae261d970ed658c10002c20002904000c04002c0200252622228aea92e6666c90f48d402405646340a30a6072d8f48d136acf29855128f0d8b730e8d973018888b55b52199ba3b33caaa539809042c10c828de185b9962345495bb52144ac24b1e3db4a51aa4f10ea897564666cb112a76ecc02505288037406b58d2092970920714e2ac58434b6f12a38d24c4638e7894c281400081200581100d32a090002088016084034ca84400084200584100d329608001610001482000602001601001600801442000441002c40806c94851000105000904800904400849000109000908800908400b0400568100028080168040370a8888aaaa809301a01388d2842d2b44a5b991b44923d5cb9a3144bb45121a1abf0288000828004824004822004248000848004844004842005059111898048c11442128d8099ee4dc496a184a5e169ea1464ca699e110d5d814400041400241200241100212400042400242200242100282a2222ab4a026c04852022ea90b4a90f26c554ed12684d86eb1727504f2d68f4240804608001610001482000602001601001315545528a63333648922990120347839157030b9548c619ab6a847c52b6182a74167b2aab592241000301000b00800b00400908a200020a00120900120880109200021200121100121080160800ad02000501002d00806a408076080016100017933133555501252403589375006a62176894ba31876941a9468724967128a47a1104038488888d4ba193993913100001bd2b4c25ac2100e02a8b8cb621d45bc59b4d251b14bde51b0495c0ce0904403a110002108014caaaaad242088bcc35db59811123c81218308c192a820ad52654c1bb3d34649dc9bb5426493de4648d0082201c255ddd4d951164a21904568058c208ca501ee91edd6a248dae8d8a6d614631186699d32de38504800104400a4521080742200042100299484201182000584000520800180800580400510800110400b04c44459918cccdd1d4948804821e5c4984e80c0dd2962e4b2f1d2966215272da92d4a2a69248421008c10002c20002904000c040025262222c8e8666690cf2d202405704832a34060730ac8f952f57184ad2ecb94caf31674b182108070993711385679678844405571012420632845195905871368a9219873bac4ca5377ab6c46ba92121080742200011c700a5ccc59b879a222211143634217698521060cbb64837950a3ab984571935a434a08278a9610840384b0a21b31acd2bd0a8b8094023a1932824b5c65192bc24d4b9b28c4ab929d0e1453420940a000409002914a0900020880148a508800108400a452582000584000520800180800580400580200510800110400b0515552925d9da59e26088888c048c1464a95a1031202e45a1f0eeaf1c668d1cda46ea12df0954d270482008c10002c20002904000c04002c0100262000110c536648864aceaaae3314a328a20f0816e6f75846d7296724348c46ad144c7380c8128240804608001610001482000602001601001313111769769333344440222201208457125180330443a6879abc59768ba5ca697c5b8629bb4396304000b08000a41000301000b00800b00400989888bb4bb49999a22201111009042298928c01b8221db43cdd2e4bb455e2d34be2dc5b094d24b0822288ceb34734e666e6aaab0c3402c40a4526a348090e1930ed39654c6f539708b0797662ec99094021112322cbc5d45e199999cb88bc5d00ab018961892a023c814bdac0cb54535e3aa34bd5ae41a55d415209422000094f0ce88844b4b546b66706612b236e02480c24872f409518c043906b6cf74cb90f276338af66491931446080014820006020016008012131113239277466745355501980542765a1930350b94287cab687246b93a7b984123c8a68e148c9558dde61ea1d90626ac05900c4c9504b140ac25e6d9e2931ce9a552a45a2a1518ae0a48777735529a8448a544146151501230963284075544b70a6128a39b139a8b26cb9268547c9869614220004210029156652254ac795b78a3333330111549a014206927316a02bb36085847ca9b45a8b9c7927a846cc1858b7a614d54dce62a19e2411104559c0490804ca10565e9401e158de272db260ee88ea4519ad15daa504a0900004a011147647959934ac043388868acb72201b253251381c20990a69a5436c7b6a7495b84678b2bc1a63784a818cde6148999a25d5111605e9804900c4c812cdac311589d6606af2ae071e5655e10aa4de6965882559662738783799940116a855016402332b40585685b0764237a8b1ba3498179ca79ab46ca59a1dddd99a495556b2c045608c8d48c058210d1a461dc194256ca26af10cec926b20aac64c6add53270504800104400a45422000421002914908402304000b08000a41000301000b00800a21000220801609888bb4bb49999a22203b10090422c0a28e051d821e543c92b5cbb45592934bdc2d30939daca0842011820005840005208001808004a4c4459d5a54cccd21d9d9c0480a50906146c0c0e6ae5592e29eae61917195cae186b0e9638c10002c20002904000c04002c02002526222ed2ed2666688880ec4024108b0628a21476087950f38ac52ed1564a4d2f70b4c24f7200000223d49929923ab1088e1e434c589a381084a2c63ad2b39d5c95bb11cae14a2d0b1505084b0e706c54c4af2ef50a828802c2d0aa024807264e8070b4f781838d45092c250f2748b7390b56d36b3c003 []
private def s16 : State := ⟨[2178,1344,800,2561,225,31],(readVec13 [0xa01500650124090848224092028c044422111048814406121088842414209104482140c20510248113081820c086022441210904,0x1a00c20608302180892048824210c08504242110a4051028412809204882420c80620309480a105042811404]),(selectMasks 0x3dcbe9c3fffdfe5d8a80 initialPairs)⟩
private def t16 := readTree 652 0x24840004820052298100018080148a4a0500020480148a504800104400a454220004210029149210800c42000441002994a4100024080148a492a04000a020052280000b6ac726888eb0d2ceae2064240f4218b0a9469362650cf27752f6ad8514c506f9298d14ad09402088b33c9a2243ca9ab8098112b8308b4b238252455cb951c2c54bda990cc55b51aa35944c908222d2b12a88930cace6026044620e2931496174c964b134ce74d30ae652ea506d4a28eaf92820888b3343c9a222c3ad1a8098112d8488c0323b22a351bc1654d94bc1dd2c54bda9939b25e34c06668d105644aec8e9442222206420a062e73105430a0508caf374d56ea85292ad578f74872cf2d382468784446333999356455a551052173150874841a99a3286a037bbca05267027bc6a869cb24c289c0e0620ccda5d5515d18058089d16e2e80d6020e8518a5ead9e455208a5e85ad2b24d172303111333a85487875b46366662019202486711a9305c360ca5498bc27a587c4b915769b74a853b239e0cccd621ae691d91d966a288888414848249cce2e0714e0529e99016e182dd26952c19eb272e4f11a804a4100004988b8999b2be22244642b8492cc8300a9210a4d30801a41dc41e6395cad3562cb395c3e34d3dd1aa5c55312c314944444aa97516e4eee024e06874eb3214a50d4a0438c8713628b6ece36c70d182a926d2c320b25521112aab9b94bba398095018cdbab38529143a8130a41dd4c309e4a5a4dc61c22b51acc0a4100024080148a442302444cb88888ed12aec14cb5402a066434e628049081564938cf4b7114b72ec6f7902cb3738f9374824144222835655a7a48a815013205362a7492b48504b7189a36cb61874939b5a18376729c959404444ccd1111a49eaa004d408c0a5444da91e011e25b16c99e24b16d59eae0a5ae292204691a444222258b97647791701c30352075a4a4028b628165b93aca981765371ba6588794638980da20ccdaa6d11e655d815a9c054088c6152280d210270ec859e56a2dab05d4ae51a1c69925ee604a4100024080148a462b546676af28890d16aec0ccaec02e04470d9356069081149393634ae442ad2f516ae42d383168a69482bba11129d21d1b32a428d080c1019860b3d93939c8420adcb63da1d42cb32d48a45ba352e4cb022222444eee92a93484666661144cee166022c46062af890cb3750d2b5897395708aca91652b302088a45c93aa1c3ce4ad54c280a819210d00dbdb48549c131cc3e15da43b1ae4b8ab262d42334c050b044476d28c74b2f064e6ec02e08aa38e10c04cf715057227788ca942b307956d226e9259553421111220bab3b3b5444b19b1aaaac53b810981891d293a202a4d05acb0bc65d543b5c8e3dce1c5cc0e2643560a1100004a490840062100008a31111323628aa74ab88c93444440a60125062c456113037b4970ab76a85c9982bac53a8469b57823c897a8104802049c39199d49522acba33853480b02920be0c1c01ab85c1d2e34da13924bd345c950c35c9a5a14b082222aeeb70688950b12ccccc84e0260446b0c0e220e948d39652b4716ed50724b16d354736a97294018888991b1453cb3d254a1a222044009284130a2c09d9864db852db39564e3955ab1d433a5ba1e54c51042222ad0a948444d0a92e0eeee526a0280668c2f323610540f04950ad896678d4b316b56f9378a52d748291912ab1bbba3c55b22220d0c280b481994a0d92ba85260138c339dcd51c22ddd234c34d45abc14f0a1100021080148a484200310800110400a64844448899225f26b25e288ccccda9900614115cd5845ac80cec0a625ab1d2e6d3215e93226e99dccb3292a852080002520880409554552326466a6896ca326b101320b345c9056728c4b9068cb71493124653871ac97b718aa879810440204a0a211129cb52b42528809902918453a51324a05b4ad0c1bbb0aca418cb53c343e4c2c50822010248620888d65911599818406410c9ce32a2c09181909a9c5662cd145e2c66d4eae95d5ca30520800120400a4510ad091162bba225b42bb0332c80c819a1635b8a012404513c3e5d2c998ab4bd44ad18b65c65ca4e0a864a86a8657505950a860ce21036194d32e4b8e1128b6c278c694f2564270b4924c7431c1b50999b2bba23c2bb03b280a8112195ca5501a404d1bc0b3cad1632d8bc4cda32c40de64806f0b466f172d2d2b0e088822ad2024848650823520614f80b8b2ed1744d912eb74d6a287378cec73c25048000254220000949210800c4200011411114b455582a82b96954938306766015303213261bc04c557b057a98263ba8729b4c96a87c8c94a7ca7aa0c44456a2688ccda6956ddddcd514048111885ed05a40ec0dd72a25b14adea1a52629cb2cb260e18e802111167a6932225565379888829a40130445618c91ab02502583a967c3b43694b7ac7a6893b872752a21000002b92a5088a1bacba42a58911434c61c9e43100510d8438d3daa34d1b521abcda9b525dca90b8d10c4446e70eaa8cf30b1210e0260848c36025946d641535290e2ad6b4f3086cf7152aa77932018991aab333d3ccc430a24bad2d00b2049962401d1ae335483590bc21ca55bac09565a2bc0954494f09044455a0d8d1131d65cc1ddd09aa73004c0894c5e6072e811c150ca9726da21a970b22d8ddae612ae9298562225467a548876413788019303542a1802829ca580c46b13917a9686b17499a756463b90142200009484d10888aaaed24caf1866e6022ad20366044906230b56818ea0b5924cf1726ec5174d72347956d9494810a8891139b9a242c9bb84985280bb22c160db509012384a3a64c59b2b49a8c55dd62b1e5c4c4c0a2644aacccf2f534c28f3002c8066a548e058ab94560d702f2864274f0b7122c9516f12520282400082200522a1100021080148a484200310800110400a6548200048100291490840204a0888a9d2e52224bb2b1e3ac3809811323c908d482405cc653ac5b195b43a9d49ad34e45daba6324f0842010245554888ccd9e1a29861c04901c8329964c94d580d646a2d1d922469ed05e1a6ea4eead1e4042100812622226674c8b0ca8c0ece02e044a94f2238070e07129570ac44ad528f770854cb372706b72421080409378133365a447b657606501502242cb483a03489063c816795a2a65b17c98a465719b379c9214820000932111494298333586666029b0601747235cb5a110436406681a25b897749825ba9ab72cc98a8639c10840204a13ab3394ba2432cab10098191c0be0520322a5cb4a8945cbd55bc124bb1d28ab64c1450a41000240801489088891129ad21bc1c5b3921a0280b482be0a4289012452402c1cd5e3b4b9dab653651bcdc36193cf062226668aea9536b5208a02d0446e541022c6f3060153694caf96eb348c4af708cd68b31c1888899bc2c3433d4d3222aab3c00920219025a8c0984c9d35356415a3bcc35d1642b9e494add4e4f0a1100004a4842003108000450444509189de15e6662ccccc1d8048c190a4d58450116a2429699ca6e2acb1e114de9ae62d4e272784736655573b4449a58707841012023236509b64954a056b1b79386a13ab78a18729ac14a85940000004450ddac8d0e1f050e5e2568690982d4a41a848dcc25f11960aa14ec9d18dd5321b2c62603732359662787595a44187016404532a41136390b8a06b9a785237b5148528a6789267c9901281400081200522941200041100291508800108400a452588001f84001f20800120400b80401f80201e84200310800110400b2520888b4622243b29c53b1bb8098112d3908a4825864a2bb449dd1b4bac55dc635299452b21e5bcd0822230ec888e54aaaa026064a43228c608a08b4d50e572716ed3458f0d59365730ec9118620007e10007c82000602007e00807a9411119834445955a7066660130225816216504b405a7c983ab2ba89573c9376ab37a9849a494310003f08003e41000240801700803d488888a449112a1b21e3b2aab84c5d14a2808bc928e39c1b28254d3021c4dd851e3421b129634b188001d82001d20800120400b80401d80201cc4d5560c8d892e6a1c901125c05c1968e1056c0da14332872e5ca2d86688ddb26851c89e310ee58774367b74b4bb86222200004377158a930a52017bb2112b646a58c393a5469784832678695a49c09e1209007422000114eaaab3694ef537110662660c30ac2028404c4e60b58a8f0788c33498f6345276993876d51572cf30f44209004620007c82000602007a1411118364447655a90870130225361a2180647094968735ab5976a3827b89ca9543bc48c1048038488888c491932aab158049b84c531c22b808bc9a8be4db1241d42b04950215b5129a4da3470904403a110002108014ca411008c4000f904000902005c0200f4210018840008820058224444952222a8687926b6e130cae39604e252364f50c6a0952a148712c94078d0b8d26d0524208804620007c82000602007a141151633444898650980130227314b61b034808a7a9236b5268975ab95a762c7465a98a10440384a9aaa9bcbcc343a2208ab009212019420a80b052dcab1cc5bd35cc1bd11d34a38d5b3c6470941200009484401d088000452422008c4000fc2000f904000c0400fc0100f42100188400082432cc4448887154aaa02f002e086a698ac4c048ac1550272f6ce2736d1537830f316e4974728211004620007e10007e04007e00807a9411116374445595980690130225371a2145048b058a67b932938a6b6795bac963474868c108802310003f08003e41000301003d4a0888bb1a2232aac4403b0098112918d40a2824202de3b2cd1cbb1559e31bdd4cd3a64347084401c2584d9a15125ddde4511455a004808dcca5159a812c11eae255cf14e11a456e6a22686c9e8e482111148422287555507aa285979970140335641a319204250979c8ba63786ac9897cbacb5427b689e121100742200011484401188001f20800180801e842003108000c44888a6e84450d5d5da5c0a60114e89c084da85c5d5a528e2d22ce55aad15a261ac60d230422008c4000fc0800f3282d226aa888eee6c10026044e482d6a280a8e0f2b0546d74d71263350c790acf530821100709883217942432bcc6490a5053b3810c789206c7956743b124a37b6192456416526184141200041100291484201d08800108400a65210804620007e10007c82000481002e01007a10800c42000441002c91222248a1115436967a75b029805692b02c13a1b1b7837594ab5784a6936493578c364c4c394108402310003f08003e41000301003d4a0888bb1a222bb2cc83b0098112a28d48a4024d82953c359e1c315abd39b5494d1c643c6084201c2411ddd0d0d9999ce565845d0049615a0b245c06c1a818eca1e971216acca506e4eaa492f2a48484201d08800045210804620007c82000602007a10800c420003141111637444555989063013022548ca711450490527683acb9a36b8726725b39a63b878c108402310003f02003cca0888b1ba222aac4830098112a1b8d40a282482cdb39c5141b54db392dc4d3394542084201c2698d0de19155cedd45004809658ca804e1aa6c16e1d90e490625a861171edc5255e104940a0000949412000094a1100004a49210800c4200011494820000948ae4488d6919e20e119410d1100541cda52af0809d48222f1c4f251586964dadecc6109686da5a2a78c0200a12448670e8f0cd48eccc80326042aec50c6e46c170292f596b4ae3691334b0846962b56a51c601003093771335a945546708588018022663879a0357047c215984a6c4b2169a1a3842a9157374b900c44cdea51599919c15d5405c089099446c0d624190eae5e15288625930e69ee2268dee9b2483b2533b28448795550891a901a0427659576034530943821b8a7c6192786ba1829ba1367c62960c44ce8a11561c919c25ca4068149186462c0d5d0214e1d6a491aea0ae59d0c8625ae8ded8e500000a4c1923325749975695111118698b5220510178398c73ac4b625a3761549ba6cb04b943a2c30a00000254accc90c9d6561dd8dc444461a611c4a9c432312c21d42ed48da6910d89d669ab264d6af328288000075741222437535a9c642111118698b43702101982c8c732c65743ba9a743659bb64a05152a5a0a21252080002504448a0e0d10e259968154d5080541e5a314844092a8266e2ea4d9d319ce256e85ce149e98b12e7036633854449857650787017022141976b034830ab69258917ba45a67c6835c2a4b953a8c0d664cd5d911a21d94195d805c0890c662680d210232e8855a5ea2b1ec594ad4e6c691cee4039733286455a7246708280160524317a990357b0845c512a84679b17264a6218936a39b8e111dd09692199995d8e0d45565224048c0c4b0d5e5a41ee981daa08571ed16ae6120a8e62a4491eea8048444a8ad35352d11666666c22314a02ae0c248624b2806e6c05338b4cf694ed378b078976f0995905440088ac1422a33332a219a33bb8091b9c9489b8858354303b4615d2a4dac5124e409aad4c15e4b0a6b2d0796f56f92c884888842224aaaa4402d006e7282aa25009480b9506f8d72434f2cd87714f734c51535828440001293c4454d25bbbc9d366199899828b22880a10129498451a4be3e405a8d4b5a60d11dab25cc33653acbb453062230c4c466730aa52130d2f68024088a4633830e07214a656f134ac892d164f4c3514b6f4ed303888911c2a33c54a32d5525041c80a901b138d18d013add3062e1c5a34a3c64b2dd8c25acc23ccd0b0a4cf250f093289488234aa02c606265282ab0c0848159487052aef3436cf74ae52d5116f282508800025248420031080004529040001262e2671308ab4ec8d01044400304a488c5226006b0796b0b974e92d572e2d082d4e47572eed730208804093113392645724670aa0160524891a13a035707478bc98246552864b6218936a9c27b88104402048088801935d93b1882992d1a414a3528dab8488a883c39d3214ca13d1b43c05b406621460a2225250ca8ac8d0e0e54a6602406690d7462212ae0ceb88e5391579094a6315652ce4936928000008993322b21d98a19254c3c96464ab3a480d0bd81853e29b2154431249daac10b095da84b0aaaa8e8530664c52f412966222028065105962a20c7804ad2d49136e7524c8f90f2b4962ed553044413a9cb234a19a0a0a8ab009b82b194a04313d1c5c058a2b4d9509ca2b2a54b949463d5c9000006262cb6ac4ce4444b375692e91927084216a9440416ee26b2d5126374eca6038d034ca72c2493b99bab4bccc441133450a02aaae53e6180b205914881e29c4b59c065630c925a2d8d3bd5a61b49453a59d50c222aa450d05266e8e8b14d5202e808665680224acead204d53078f7905729714b4e6b6d3592c04a4943a93b245aaa82db88a144200a9b1d31cd8cc5a03a8663a6509410a54494633ce2db9251cce0a4a5cecd9a2895d9dc1110044155404d20848d90656c2e9d1415e0ca5aaeb2051ac96659cee22b2704322466483955675198016703134205129a9062a568a31747895a68372a7548b8b2860e1e0cda8a909d6e20151846d5d15806425c88e0061c58ea030e9718aa51d05db2e54d2af2c912f2784a09000049108965ab14dbce55629a2221aac298bbb9980b204510228bc9b82b263c0e5bd344c5acb6155c21cb5159d4dd80ccce6732eb14b88f7608aa02208cc8026504264ea2cd2075612d2904b8f74b503898b2d2e875117540284400012644aed0ca66752ef1288880232b1402c8042478804c774729618b3758ed0f6d318b4f6b0b02f5253c19211ba41c34dca3a88b00ba8289a14d01313451d848a3b44ad3249bde3a1455b42e440941200009444224aca4ed0f5333274880aaea7517666026814e528a36a7012c541958d0368f0cae59742d887172d992f5831ccbdbdb31bbbc9a0a028a8b8092122993204c64304d3c828b9cd460c5d1aa1455b55b2be5cb04445574c2226acc66ea2000ea98d0e9300b872420596f2262eeca9472d1610956b4a90528c356653c28440001289d5659d88891115d01c709a298404c0e2cd53216e68090109185e9672069a5cef06326af0a60a6846265757444755a8905741101303213268a1650b4905489b582a7cb972836aa76b9b14c8e1c9098cddd525259445c04d81450ca1409ea1cca80c65952e29e515a22e4aa61e6ca184c080002524a0500004a4a0900004a508800025248420031080004525208000252492201a4444d1bbbbd4ae29b33010090cb231423d43d93cae5084d629de28318da49ae209bd8345aa4f08222ecec6888b0ea6a0260442b72c29009408b2b54ce5673074d2eb04f276e750c850d182199b43b43a222aaacd009011b0acb1a58228529a295b40cbd4bc0dd3153c945bc24bd1c7082222b46ad6c888caf10e026404a4d0023729899260d2ead7075934a6e5106ed52af136892430c4911222265bac3a189998091832849bd61245210238b6454aac0db39cd43cb5dca893b2ccb04c3124448889596b0566266602860c2e06f388410764936d4eb18b239476cd16f2b14a58f4ad3013549111999adac3d491a222009a0328e2455c101d24011b8b2c54dbaca3530dbe4acb8944b94c08dd5ccce171112a295c1a05805808865da9d00d20c2acf32e06558865499e2ad91d52cf24a6a58381133325554486757015042126401903485373651728659abca9276876a989a3b4a8812a8a92131bcd24c34ba4430c0099030be452c990629405e5cb51be2140b2a39a3cd9d4c22d5b4c0622266688894ec4ecb20330104a42a2786092680e8ed24b516d50f256b0ed6b2c344d142e2dabbbc33361de4dd49111118222200938418d9222839b43b50330c6549ae54a15c8c52e3c8dd1a9a530a6d66488ae22195d96aa3011110c2044048dec4a52864092a029f228ed96326dd9670e9b1ced471194d298261922244445757b9824313014303568c38aa20496b0247165b98a5917a83676a99c25b52921252080002524894554a48de1d111cce6169ce806190c4b28015890148d15c6cdf22a61a46d70a629daeda6a32e68411176763444587535013022145b961804a04595aa672b398376a9582793b7396a4888104455a159d1119695cc04c08958c4204291dd1521ca95a24ee9d8ace2672a2c9c66a62811112229385b83656a73750172034841761292930ca689a35b49538b6a7b89a56c5674b490044444ccdddd151ae488888820819d0de48040f28469db22ad525629326da26da9692164d648555522294aa894b683233330132047a1831562035970bac694b8a7a4678548c9b6976128692088885104e58d6d64e5154d421901d6c4960a9025c683265061cda9a8d46f1e98ca1a692de485545232c4b9968967432661601320b98a5685720cc4b0acb179a438124653874b18739125a9410444511d499a1aa1e98cd8d555662c048c0d884e946d0152682d661daacb1ee50e1ca26ea25cb12a1e90411114428567676888963363555587aa0123034213a51a40549807596278bac7b86c92aba39b792c4c96a812511110e979979332956cc66266602cea2e02a4048526c114a92c7901836486eb42a774ed758eaf572c89315418888999b54aacbabb548034aa22200c121293883a0c1e5981e55cb2c563b45e4a54bb5c62b1c594f0a6444aa6ece8f0f4c8888230a02d216664e8224aa0c9604f4708b73483916cf1351358cb3052c291192ab39bba3c55b22220d0c280b481b994a0d92a85260138c339dcd5d234c1c2db4d45abc14d0a1100004a490840062100008a41111424528a977958a833333309501a60532736011b47c4340a8c592ab7a925486b8b6967298cc95a2104802049888919a33332432139b24009284a13e4388a985d481b5423192cdaca53e15c53ac1d4d34804222244528ec94a972c54666e8e02c6108ca26ae32418561950f296d4b2946f0f0b78d34a57053429040001222222444ee6869752a684aaab00ce41508f8ad03240a4a02ec91587727752c99076f48c763353020900409245522246a838a96529401670746315915a205290ca894a137536948b78938b4273288120888a12513c419c3d5ca2aaa81380ab034350acd8821b9648513b45e49c513e4a5bcae64511a1ce046664448f48a90f4a8192e02c0c6284358a6050e16649362f4b0cd0f568b352cb1257718188889192c4d35115b1324a9ad00c20213c0b3c8d184b10649a9545a39abb4d432dad5bc1da64c0942200009490840062100008908889112a44e5be5ba4119999cc2b80a302ca09b28e49019d014c5ae3a355625c34bb43d2db9d65d1520aaaca4ec50d1066e95088886022025212ec50942a0e7876e11564ed1263295972d564a3874a69342011112225a78c56c58a8233339450132445a71364092b3080cab85c9a7667b5c894c7a6b9876b99c08888d4de6669e0d14d1d00581a1d68490080de522166f1d4525986ce16b29ac852ce22887585337b969824a544441167016307232941158304bc05b6c72598a3a416859a67c6ba2729960dd554cde265a5a621c1110455a40490904ca128564e81c016565da2f29ae25f28ae10c6e99d8e684448884ccb2e53598eb6e666660e2e2a8d48a8e02c61025274294ac0f178168eb1374ca37127735850ceb93590568000000889b4435429de111133a2b83aca5951c55c9288028b48c84bd1c25b2ba29e163251bc6309b8d109412000095088000252484200310800045044451115560aa0ae5a50ee0c19d98054c0e0a4d9845502e9ec15eca29b26e9cb24e329d62a491f25290411119859a24448995706664935012033a82167310846b094ccb987a255a6b73572672584bab49a20444491c9195550ab2e8c8cc1a5805cc24a104d58421716f02a6091acdef109ea25e9a5add6a5670482222848e51272474f508aaa0c4c030a0c46e2b2c209313941566e5950d4e477892d6eb90e76873831111b9c3aaa33cc2c0438098213a30d80951b41054d4a43d2b5ad3c8a1b5c4aacd9cc5088888447332accd10eaac22f5202640e3660ac29240c92c92f59370a642eb510b4757064c549301b39399932ae464d52ca222048d3dda80aa0341962083dd1e49d02b9348ac525435e15ba4489e1341510a1100004a3111133465756ca6858222204497801720a63512841c03c93b0a796ab5c8ac568b79487279346949e08544488a0e4d12564dc20c29405d9161ca472e84091c24a6da314dd1a4d462aead8de2e9a485132255666484ab91418a016703135294802658b2b06ba74893273a584ac67b9487928a1282400012942200009490840062100008a5208000252aa2a919325cb3cb5521930c40009905b1e4382bd1462a5065d348a3c092329c3a58b9cce414d5ce084201024e4664ccd28951950115405c18858a5626c0e1c0f05928961dee8613268b1921ecd4ee630421008126d22666d4a88f10ac0ca02a08428570f2606912107630ce4b5294ecb14b6ec43526e55182108040932a73332a5448665701a0150421498697303487063c172865a95ba1279856278b932ba8c205556a49dca21a51a55050c1c5c048c1e58b119d426329641eceb19490710eea09acf2e8614d268442222444a72e86e9732a48680ccc02b016ef4290c2054d8521318af727534698b16b4716cd84af381888999a2baa3cdaa02280b41149b90840b1d5d18055d23b2c4c3acd2313c2b35e24c406222266eb2d0cf1548c8aab16024808e64090a2260b394d312ed94574af2714d168452d6f472c38888a3c11c9b1a1252aab341c180d282ba10ac809bdb3d905d944e253c211d64b1a2cd64c4b14d064a54666cf2eccf113889280235170a032804e64c8205746d8701716ceb3588ea371936a9594caf05441a92a991c133cbd4e35a22200ca8c53280b2044993a082d29bd9e050e45135cc5149e33b455cdba5be5209281400012928240001294220000949620007e10007c82000602007e01007e00807a10800c4200041482222d8e888ed0ab5670f6026044ca964232090192c70cf6b530f8d3464af077552a68f9492820888c3b2221342aa8098193a90c8d9822a03b3b414dd1c63b154dab54c154aa5bb43188001f84001f81001f80401f80201ea444445a10888d952559315c262cc08dd406dcb071e6958d262d01a296116a4f2514988c638c4000fc2000f904000c0400fc0200f5282223304888b2ab4e0cc4c0240670a82c62a096e0b16f3055875712ae59256d4eed0595320620007608007482000602007601007600807311111144465ba9876522222034208768b20174b912c9397ab6586389a5b7a93c85537c645900444465c8c9d525488800014ea1a6315291c806a0c061e56d09a4df018acd9d6a6cd91eb2cc658508882ad6646cd346c66053311008eae46028729116012d4f8a4334ca2c64f7939058348af64d306080074820006020076008072101111575466665433401239376261371b08b0608429a57bab7824598b3454ab27a841241400e128c9522aad70d0a240666604440a814276f242c648a0b640f3570ce3290f946cf5188292b19718d3820a0070957577565484976441150163039232041789077a94381568126a4a6482558926a7ab861050038488888c491932aab158031b84c5301c22b808c9a8be35a14c1d6025d12b4dd129a4de1450904803a1100008caaaaa4254cd1a3b99899830c2b0c00d9011b13982d2a4bae230954dc60a41e35d53e443a5b4ce24f082401c2444446588c992548c01adc262a09211cc06dcd45c5ad4924e8e1824815a6490d5aac620584aaa538eef751100868802220a6ea60268c84e5282b418f0130ac57358677358c84d516736c34f174420880709538553797986a7444115601242810329415060b4b85b398a766a983752a6c31a977bc8a12343332662b7a9992a55555088819367943016508192a5837960abc9374ab26c41b8c54ac72b671c4ac84a80cc8cd8991de1992555542065ddd00668205cc9944dc19e4daf06092a50ae29656d2932e4b20e60875558132227a46904340110576305932486892415708290b5ac7b63931a4b6a947cbb6a1ba1981282400012908803a1100008a88889522aabb545c319c9822223d63809181b5909a0b832cae55413de4b5bd36414c4a1ce415ac3a51084401c2444446808c95d1d4880018e1a63148ea5c804e0dc61ed149a8e59142c8192719269d1c63012222b55111365b374680002561a7498a84c39b7021251327a6435b89a04c6b96c063591ac8098220d55dde0e50ec89051005945a154049c1928c9d01615e49704d92ae71864ef2a0ae9aea5270e684a0900004a484201d08800045210804620007e10007c82000602007e01007a10800c4200041311115b833384657c64a801202457b9a711603a0c9465897b258b462792869a4c5833948e108402310003f08003f02003f00803d4a0888b13a223b42c833809019b2928d48c025a041c3394d5b93549db9a94cabde4243084201c25554561cce511118591c5c0480d950cb02961ce6c11c626d0a8eac59e49aa2ee09d66a2842100e1208eee8686cccce74b4c22e8024b0a2d05942e161560c7650f2b890b566533686324738d1c4b1d18ccabbad5d5811102201b9c0209412ba8b121b84bd061c32c8bdd6425b45d318a58b4ab4c1107116f747287644828802ca2d0aa024e0c8a64e8110b7251826c934f8c3276f514b8c574b387342492492492490840044a4923181335aa44497867505577700152421697a13034820b64a8c2967ab17a5c3bc86594b6938c9b9a3010018498b899c9322aa382a9280c0410a31a8d01ab823dbdc932540d1449c93b254349be5d2c506aa66f32890d4ca1111002e0442c330a80690a107530f2c8b526ae454cf96c34e69695181088913a2acadd5191999980bb042b25188b902311864da3ad34c11c5c25cbd4ad3a12c4c8062266f308accc8e0af0a02e0442854a2c06b080c6d36af12944326f154cb7314a698d51813b914c322ac1ca3849c180b0298a0d9b9012bb85214ae0c5a3531cc15d44b21b55ae54470884448a1168dece6108cccd555c0518255a6cd4588228a4324e2e91c4c932e11eda91629cb1ee602832297675489350555016043913145a027870b2abb986546925a3a73468672c8ca862044490915556deed8e48ccc11190068c1c9854d042166b2ec25e0a718e9eca1932a1e14aa5b1d2702111224865a4834c5a23333666640197036591361820c5bc0287c48b5a9b3179ca94b756b2ac729c08444c8d212e12a2a54955140dcccc05581e9a2d4c40b2672a825e0d2e9886c95f312195da250ade7844818a82c92b7119b27666183703a057235cb64a0c108b96c1a2b978592a44839713216457649810889159666a59a2cccccd8445730055c1a049cc4b100d0d80a571a6ade0e6ae569ed2de116aa0a706615680a69b7cc4b22220000156835a39124a7201832b38c46a158b47a957a821046765874b9709c01ad9494a66652e220111d0d546a868cc049cd184a515a8c26161825d692ced099f20adf285f16af226904a644cd3568b072d960eeeef4223452640361068298e2520cae0cd185527896af724b53187178b4868d482c2933c943c24ca252208d2a80b181c0994a0aab0212056521c14abbdd2cd3b394b5445bc80058caa534f10f2ccc1666602aac351288028684e2586b928b0cb3614344f739156586f346d0ed968f0b4c3bc3a92d24cc9d4441989980ab20aca2200a1053e14183ca34c4e3848929d635ad1dbb35412e25e455b5309207675668882a92a5a011405555779733013434822b1577398b80a5c9b1654691acba62c7998b2634aca42219ccd9e6ed091dc1154044199004d64a048dd46180ede9029ae469709911895e61e8ef24925833763296358b4979064551a8885012054612394178a0890c7a58b176b426739a24769b25cb3960e220dd99111d6aa01518459d19406c264c88e0061d8d28311b05d6da5722cd5e4aaec85528a5848a4cc9a9b262272dddd15555004450da8d0c059628ac9d44e90a00170c0e2a72d9285525af29db1eca21e6a8357718149333584790a9a32248554021066a271ba275403908348c15b7966c5a89b5c941386b39a022e09dacc998ce894296a664c588c055d12051f2a618c1940e4edd904b17262d6e9cb3068a26e68495a66d609b0da06a684444000009196088dd0ade3129c426095e8e68312a1a6f15a0714c04c9490eda4c2a038882367277ab42855550118496401950614237518603788c064c9a327b6ba9ab95a74923cb7980dddccda91122949c151845961158064262888dc05e18d1c14e971acaa2668ef14725ac85122e604a1aa26d6b331a4ac990d11404454e20d54c04d1ea489d0621670032d80d15acaa2a59d0da8ae1c5f1672aa078b822ab377394984155016417440125053632850874278a40c17a3b956acb46b9ac89c269369822556a898e226adc911018558615404901a4cc9d01616a096c2d8725ce086ae59d9ef072925ce60 []
private def s15 : State := ⟨[1344,800,2561,225,31],(readVec13 [0x8814406121088842420a0a1048822410a0610288124089900c206083021808c024c0244121090448122411108844412141090844,0x21410908442901440a1050425012409104841900c40610305480a105042811404a01500650124090848224092028c04442211104,0xd006103041810c044902441210904430]),(selectMasks 0x3dcfe9c3fffdfe7f8a80 initialPairs)⟩
private def t15 := readTree 4 0x42400042200542100d32805803 []
private def s14 : State := ⟨[2114,1344,800,2561,225,31],(readVec13 [0xa0450128054019404902421208902480a3011108844412205101848422210908282841220890308144092044c806103041810c04,0x1a00c206083021808920488242120886042821210885202881420a084a024812206403101840c15202841410]),(selectMasks 0x3dcfc9c3fffdfe5e8a80 initialPairs)⟩
private def t14 := readTree 521 0x98100018080148a4940a00040900291504800104400a4528440008420052292884000882005229290400090200522924a8100028080148908d3111122dd9999e5c2a3c8400a81a1c4c8958311cd4395dc2652bb33adc24e60d233acab38c523e52062e288b0ea6666aaad0f4024048ca10286188736a7524f156d3922ed0557282f04eb356d56b2c024a800433088899ab2a394bde2530c1091180b81a833ac24b5e5e3cc2d24c5a9a3d3041a1d4b080000888866664444b12cf0a20624ea42e00838846748c7712ad58f56d8f30b8af316d530d4b733822b67255a33335866978311110130424910c51b530a7838a256c7427b8a9c6a486b792679c85b929c04444cccd11125614a6804d8080a545050de90c11a1ed7249da2ac9655d8a6e2a25e9962384920880a208809d02000501002a121111222286434379437801505469b011c06298c27578ba439486a937ba348b79573c65a392960a2208895acd110de14058129c52628980920a3245698ed2d5a45ce8d6e49cdc656d4f23009990002a6543654371981b574a39c92106780a642c8537327b6485576a234b208305a8c144444ccce11a56d5d0a58058c0908dc45428d4b029ae0a925ea125ed95d1a2e68965da2e248255522223333679876ac8234444013406184957254203ba0539bac168761879acb76cb48a19b8cc75a2104451111b0a2615dd49a9d30f0cc058c2880d4472cd02a1dd2561a6cb2a4aa158ed9ed6324a25d69d29049044066410002408014ca411114444222293ab56827767012703817501a04c4894236a5c9b8c893b56a5b6a379ca8b965b349e10444511219d5c888a61804c0d14a01c459082909cd5a69ee1b262e94ea55a0deee95a25240217722223333496a93188401380475c857902b2a0239614587b61a9b5c4764a89a961c5b4294094548889111224e28ea468c051c151b299640a4a8091ce606ad9606cd9f205cf2da629cecca584a41000049088891113244a34d429ab4119999ce00db82209ae0d38149dc014d3b22e4dc622cb3d341dd633d5c2ad15508ccc8888444474b126ca84ee6024e07038f0c972804d20a4a3512796eb6d53634ea75362b1275341088911131c4222cc51b4943ac80b382218cd0904124b5d045e3cc1ab2c9c533dbdd29ce0bae22ce0a4100024080148a21111222273895a3a587843244344901b603714591cc02a4a4029ba75869c693857cb568793ba6cb58a2a80a46648889dd1d18d524c0ccd0c06014c5e8da481c9a0a5ec729921552c6a722152dcdaa3159aae704aa2a484567147706cc92eee2034408696ecb140578ae13903674d284e2ca90670334b530cd2f300088800021ab3cc9d2a310d9421a4890c9184d03603b5242b9cab1d3a5c3a8b4db2c50460948200048100291492a04000a020052248222444492ac6666cf0a8f00e02a06858f56220c472b46582e8d6b30d12f499692b0cf7557390d14013c89112d29999bc323ac00a81a123c54db011c841928cdbb2542b520bde0b6294cb0d43e4904caa444f706666cf2a8f003006442e94b6c047216a78832d4b0f1562c8f36d122f48990d5240cb42222111129a9b5290bb38092035853acbda122c81640b9cd32e518b5c40b5d3c99c54ad9cc0920880a208809d02000501002a10543600005437a89a6bb312c1a50792168140abc093752468b6348579a8239754647b238892086d888a958d110de1405410ca8e5eed8092122550624daa05719e4d9c65485a695e220088800047a54365437192124c758b80210680363649a5bc6a7c9435479b6352ab783880d454cc8e28a59dea5a2a8ddc6406d020a29d95570c29a80e9063258af0866e11508e572e4851927021112222a34779378845a8255350156037485911602cba802a9b6734c8c63a594bb743ca69798c89e1251080002529040001262222666f4a52d12ceaaace8c8a0248084292a307460a7416b4cf24971714d8e5396ed07250f79913441888999bb2cb5322c3a22200b901128a40d181ca3c065c4935ad3a30c5d32a649dcd33c1d4ca06222666b0b50f0e88cc8f0802c4044b692226a60c72c0af45168d3490f92b70c8f47516f36b2c1bc88999c4ab3d43a24c22222aa80b10110c2528a5982ca01e3093dcd42cd343bae31dbb5e451dbcf0822228894c66d12aaae6752aece02640c502b0e2b68148a087654d2e713451678cf9491372af8ed3c00888a9b642345233329cdcc329aa80cb94120dba8858266302e1a4c52b9394559a4e25c1d5314b9d510944200044100291520800120400a45044451124dd55e55e62a208a89804c808c4b186dd902128121ea572cd964ddaa2e95a4cadd612a6d68831113337965686857444440172032514819ab3047930b8926b5a7b298675ac61928548c6a3940c4445165159cccdd1699d16e5a404808ca06c2466e4e820e9d951f22e72151da891a9d6ead22a0e7824434222773756756ba971111956904a80232016944820171a97bc953a8683a69bc5453b67ac8c5b5a21284400012928840001292904000124222244446f12928792eb46486889002ec10b48b02297841580532c6b0f56d6f38a747172d8ed566b94550209004092161222233474539478303bc017054781ca12b06258b623a8bc649559a76b34619a57a93848c9810480204aaaaa222311141bc311b321348092029884d2e5d4a034ab939b40954d8bb51e440bce543d9c1acd102222a90e48446467252a932c4c02ae68e0320c30d0607654eb297918684d2b5348b8d0f974b6c53c10888911122222d5429bdc9199984c00a303b289a809219559b824b42d3e5e3db44c4b9e2db464d65452042222444490f30927098ea4666730a02ec16c826aa27405398052f4912cb78d08f7348f70b8d46b74548252080002486850888ad614cccd611d6033298006d8e90971e440188e30c95e2d691a472a25ed261ed6ad9065e688515542223b8a9986463877170142034b35765ca0293a09c271654838b7695187ab66ab184994084448888d21dce5d98d989a54061414dd056c721081a809aea5e150f251a8e2de252e9c6a6a58245564224786ba9b857ca333118b801730a465311582320cc0cac64b957247812bb8a67976948529aa220a1a0ccde595690a95e51112459e005cc1148d2e62b18c272c31a84ad61c5669ed88590b216c6b2a28850480002528440001292884000129290400012444442222d528f108d4aecc266b61206a20e8c7125161430c540cf3894b71894d2f0a6f792b4a697368550302006090111000045824728bb570469156a423b621189304b790986423a5715486a73856b58a273a709618080304aa8a9111199a454bba41b9408099022364bada831539b81b8c4b25d2c8dd4365b609c564ad24cc06a8ab0f390f66666c8f0ccce2220240504a6c22ac8060eb68f0d573996e914b39302d5592e493473c20b3324229c2b999aaab5480bb9a8c0090121233d43185a1cdabe561bdb448c4e3d44dbd662d095cdad20a4100004cbc08b911199b44c945ad192220180aa022c52318906149be01c8b92b540bdc352cc65ba32d5b354d0090401824044400011616a950ad812458e8c95c588625c2ae2424e914a1d9144ca94e1d92091e9c2384a410000490e26111144b9999bc22a4c05cb8400db1aa91dd5600311ce414248bd2b630caba5d4320bd0bcdc22d10022200008acb484d04e408d22e74a4b02e4332c1457212748ad04e6a369566c8f14c9671124008880002a3235212dc3d82a48b9d19340b90cca855dc84d32a11bc1d232c13c1aa3b309544a06eaa2e94504667692b72f531102880240cac41790a870076754428ed4b72d08f8629258f9432ceb314419991aaac3b34cb5d3d588a2b43c480ba041958c81c9e2cdad0551433a64c33de521210b43b60ae21510924a22224452f08aaca9108f26666084f603260ead86c0225564af41934e9718c70f4929518c6496d3516b4c1088891111a4a3baa441d11c02009b052b38c3d890493c405529a4b5bc2529da34dd1cadc4aa4c04223044454ea66676a8aee14a19002ec689243738200c46f458eb5708d36e94b14cb318cb0336938188889a1b334cbad2b3aac4500b2021b94a900d081cb62b5ca9c3d4592e3a55c14514bda3e4a06444a66cf2b0ef12aaa2912e02c8066c4a3004e526eb61596f1348c3356908d2374a2d748728282400082200522a1100021080148a510800110400a4529040009020052291088891113a3a9a1dca2c4b91a1980bb062c9d0089d011bc493b24652dcbaa54635dc2a4b563425e49520c80010248888444550d0160c1150d88dab0329808a58505c65ed5224ea5501cee210e6c15e295edc6486100081242222444496ca872a87008aa02e0ea6c4b22380c5315986974b12f075299748d1672f58cf3053030100409011100004363267b38440439145a328c72119a70949b09654a23785a32684716b52a567bb809600000150d950e6625330888b105a85ca8e1e48681a9a42c24ed52319c610d6dd950d8626dd50ae0278871117222444568826a5a4b333002601439357130012b928c4a748a7215b69b568a7c6cb359a964a6ba41482000481002912644122227c83333c9b487905b50a01853462359a40062397c2c9176a48b17b9685aca8b176917b5aa2084448889a590d9e10e148e806ac0d19472049c09a27318ed5e52a29261cd95ec650de69524832a415a56a83332b674869988811301750472b9c04190538a638ca62b79452ab647c17ca3919264b3a2142200009211112222476b9897554772333076a86801430b549350181a6297c0aca475b696c75b4a83689cb8ac3b92aa0c9488cda1666225d554525e0059010d8945c0a0a8e16c2b2e25d29a15c4ec66b2dd865e90e504a0500020480148a8240008220052294220004210029149608002610002482000602002601002600802610000c42000441002c91111376596835554447a38aaa0120240ca4115594059842a376b8c8976ba32736892cbb938756b39e3040013080012410003010013004011488889ba2b449aaaba3d4333009012018b20aacb82cb5459b495614dc521bc23d31649c5abe5cb1820009840009208001808009804008a44444ed91d0d9d0ee9661da40480940ee5444a30269ee28dd2d95cd51aa09258dd6a11a732a258c20003c10003904000c04003c02003c010036222226f2b2d06aaa888ec7154024048123482ab280ad68546ed71906ed7524f97064d36a78f19300d09bce6423dd4c8d91111000021b3a9b2c0854100be15ad8a621bc4b651dcd0a3b3b4920321d3c4d8520222288890cf0d37346666690caeeae034046042682e874192a992d16b4544ad3970b904cf36f70d7394824824007088000450888aba4c51ac53cca99999a4223bd80cb039129a089b04e064ca2965b55b3d162c423d1dd35c29642520824011820009208001808008844444dd510dd90e56ee2404809c18d31444a326e9a18d1e54aae4d961cd5d2e11aa5ea23041200312cab2e752706c948c888822ae02e504064c82b367800b4b04d536f4682f72308ecf34cb1167282090018969557aa333869a644444115701728403264159b3c005a5276a9b878b9652c9184763a19823941412000094eccd2b548a4e9313109088a0222eceeec603064605682ce38b0128ad86f74b265095396e38975356a59579582210018900004313243266612a611124709854b59371007468769284395ab45a2b8932861ab1532b6a941dde1ae0894a6b332925584591d51806c090c8e005dc58b31ed15a4e2e9a9225646ad5a60eaf172678504800104400a45422000421002914b04001308001241000301001300801308000621000220801608888a929999b2392a3393300901a821b288bc1b04d2bca315d44b1252c3d5c3e214cc5bdd44a0904011820009840009208001808008a44444914cccd1d955ca00480d41905d4624d424e6d8926a1e251e98add58aa2a090dae28c20003c10003904000c04003c02003522222a546666c8e4a8ee5002406a08c2ea37470126d708d254b2c494b0f134e8c5770f331c221003891111565a369388894440757501242403284011368aca57b3a6c925c63ab79798b6c8b9567c941e0cea026569d21c4444400090d4898c9b2d261840d68a444550e9e316cd611eeb1c2e548b029e6e784a0500020480148a8240008220052294220004210029149620007e10007c82000481002e01007e00807e08000c42000441002c92c9a6222233337b854790155580150347354c2b06239a896817a59b719b846cb9a167c4cb618a84ca0310003f08003e41000301003f00403d4938a891111999bcd4aa1256480a31a809c80db3918453a8a3c4b55434baa5b2dc6265c524dc14c188001f84001f20800120400b80401ea4d5155a1e0ccce5213281a9e804809e672854c160f0e54ad9c52a2d851e54905e2e9b2d89231660c4000ec1000e904000902005c0200ec0100e62886e208888cccd19d555005180640d5c8f1628188d61a6a0525ed9c52f2269aeb065d2e69931660098a5430000bc45437196213cc293a0126080c4649ba5735a87946b78b463255b7678811091199a9f29cccd454ce05606dd006580a080e132ad80dae45e68a171449ee529ace255eb256e9d2885555544486786c39773b392226a660214046183256204ab5907b9813aca7869c1bb91c873a23c74a5a21241200e844000229209004620007c82000602007e00807e08000c42000392a646333322227948970b7101505496ab362306329b891a764855b7918a4841b57c18a7b48c96104802310003f02003f00403d092a08999991113ba2b82c00c032ca0bd98903194b930adc2565a544ad3cdab4c353a651c7082401188001f20800180801e8484445526488891ccdc1d004c1960e041449aa48e4a59d2d6b2a51d721aea11d4dad32e63841200e12aeeaeca68a8510f6d0822b402c60a465880f28068f6ea6c51537230c8b17432951256d73924209007091222268c1114354b9850094729801363a502120617779ba4358cb6834a594c5b9046a5cb6921412000094a1100004a4b10003f08003e41000301003f00403f040006210001c908a0999991113cd2a4b84ad500a832430d189183194e525cc52be3e2dc24d3da0c2c635badbe4d090801988001f84001f81001f80201ea599984d56888891122500e004c0951c4b15981d4919284dd626e1e6ceaae0e72605e8d26a4048200cc4000fc2000f904000c0400f5242222c6ac4444889512d260260ea8e820a2560c5249316e758b4e6cb136d516a792e790d202600085020002420082410086200076080074820006020076008074904a9922220000ba3546719521484c26790132080b36c4958759ba3476758a63836b7578c11100404ab1a8b2cb2c3d4d39a4a038aa8092120194201ab5e4035dcc38d193dd4ac0d4ba4548d9b63c4b088402024ccc8e155999e0a269290045640551900c9904dedd580296a5ca32e89e252f204aae724562ce58509112cc4d4aab566eeecb4a02267106024c06e852a310a08caeef6945318367394c374535389656794420a00709611113653445a87544580192048632b4011a0649b96b583275a8b7927a358976372c88141200041100291508800108400a452c4000fc2000f904000902005c0200fc1000188400088200582422225050a66696eaf36068880320c54f08c22608478b92e714a8c4cb6f539596f2d0b34976e534241004620007e10007c82000602007a9211116a662222467b576770130354b41751289027093c849ba59ba654838573b998ac2b690130003a81000280801520803b10003b04003a41000240801700803a48264c911100001c532a38cb10a29e143c80990405aca1d33c239c4ab5343d1a2db2dbd46088401c25044450d90de56a8d5e95999d0048092e08d5870642142dd626e8cae2950de5e69a0d9e6e72258482401d08800045209004620007c82000602007e08000c42000312a891344422226637890b80140537675c3a2b06429618b743959a8517b319b68a1ca5a6c90104802310003f02003cca8aaa99999113224a580809814a143284ac3d1962538c2cb58cbc5d33d0a4c33da3544082401c2522120d18d1598e155c500480924eca0061a819e5a9d6d0e48ee8551465e1ab2d65f2204940a000094a0900004a4a1100004a49601000c42000114948200009492540800024dd5d918964ccc919951482406420c5ae1df01d8d498e246892632e8946d25d2ea5f172849328e6889281947461b46acc1023507532ca769b80c8b08b14972a531485964693175623146748c0d5d995ccccd111d5dc048094521a64c118ddd0ee0a946e272e5e856096e0a9a1a6b2923028a922256b44446a5333301370714b095860243352431986a7b5756a189c8b29caab16589923008028488880019322211aca1923886414b3a08d203da05bd41a95b4ce1431d2c1029d2b1cd462a48180400c255555110888dee8dca50999804900c625956c192c9c085e270eeaf2461e8cdaa1171e86628da5821122274845396478306a66017054389612b062587ab24a57964831ba73546192a58b93c39c961555526498988e298a0de9de0c05d010641d566f2420ae9484d22db2721a848ede94da070dd0ea6855722246b3786783ab92393301420311b35854620ba907c9a8b736458671a49684c25b6987ac981229442228a7333398a4580a5b60c5017635114bc40062392a32a5a89746b9c87b57b2549971a8c86ba014555088de929dad0ce2062004c8119a56162e480cec32c9c59520c5e2a51f09729c5a526a482662225383449953850959018043117496906248296278b5173a453a78b35b96a865cba290129040001242226446ec8c956c6f2e4868891202ea10a3492250048ef8190d2770b4566ed92b47856ad477392d40133491199a1ad1a441443a00c3820d0e4315b10434829abcd8a514ab53a1b934bade51a2c8050c444e8686b6d486e16e9202e0a82c277040c53059194b2f6286d508d26eb4b0474f3937241b31cc1ac24d39a224d303bbbaa42a809012889bab3825be4a35e162c5cd1dcc09d6155c31ca6156525209290400012930b31c4944991125c1d5b820a200c82e39526342a015bdb1dc28bb1a148c2e51b9c26355cd0bad4e022200064ca8486a48648e219072d2e82300f6416f446a8d310c49274a260ad4ad0552b182b3091124b9a2a9a3b1525380d1021acb5308412ce05dca3d1ac1bcdc2628c6393438db1c49052a444e6c6890c6eb006ec02e08624351360c49196b268af4c716972eb12d4ae56ca335520134b911323999aca3ac02b4280c01a0921ad50311c3ac9653b0ca5c0ac4b3d25a91dbe0cd5ca0422444af086b73486ae10a802e0c864c34360c512f865194b7087290f346ad342a4938f57245da1c31233cd2aa99aa89ab0b18a2200904c3902b5a62039bac1e0d1634248a459d54c615cb512bdd3d209393b9a59332d2e531a4b088d5dc1bc00c8294160dbb8b02c8349b251631cc42cd121d8d229da6452d5d206444666ad10a91334a888930202ce1424c69448e612b2050f2b034d778c30af57886e9739252c31112a33bbc41cae2a4b888da2980bd02193608108343de493a5d49ab6534ae21d8c3a459cd2c4d0822288ceb35174f2c666e6aaab0d5402c4104426a356a8068e1930ed7925526f4d7917038c8a69790b4824924b0080044b3331999292ccc522a151a22200bc00918289523b4b861ca5b010c3d5ae4dd643aaa159c5cc0d3e4351042224448ceeeed7311050e6888030606aad90823204eb605328b9148d58763256d96ed34b469301c0c11154aa199a3ae383bab9a580a834a40e39410511cbb4648d22b59b48a65cc295ab53a559cd04222444e8cc666d731446668d002ea10aaf2702280475619368ed2b50c95916388f24d375505301c0c1115d3a199a3cad582aa9a1500a834a43e29418411e3b160b5a4bd1bd0a2cdcd32c53b0da4ce0a644aa72d0d12cee6ee8c313002e8082654e05056b0f6a10a72cf8d342978d52a56c327494b2c2bc31ab54b3a4bd1a5222208aaa809d810993a0c2cda84602cb45b91cd3610a3d624434bd1c934d0a446aad26eef506cd4c8312aa02c80a264e804a50aed541736c3869091635371492472f98f12c250880002522a6692247c5558a4bab7253733011146801730519a316490c25bb50b684ac9728b74a3c9c268bc978ac85aa084448898ddd0cdf2530910d21e00594116585204a808f30326cd9e56a164e9d1aec589e6eb20e6827842229ab3333b847980696601810195351427617006239a32a5a9b64c8bc5817946b5ccb4a87c9e0000044d52ae30931488896126de51a0e68dc842c086ddc31d58e52ae214852cc98592256b18e60367633955b784759448441156701520813294067303b49a658c945a276a27c9b88a6bba13ba898124924960100089555788c9ba2224447633066624188013025179685c804823346a129a7bc3b3916a56a97cab79c4b45a20d99911654cccd555da41e0d51c04809048581196a10da54e72e0a9e6af1e326ade1d4626ae0e6022123335578869447a934440b96015308625a4b220438c7405cb8917a671ca56ab27176b9a8969a19d4de11e9998d1116541e59220048094486e614c29197112cf1c68ae5e2ae4ea72dce8f197126031114347b236628985874780555501740322a185199b4086b053672bca9ca8654b91a73c9a27b69c15d454da1592219e245218555404c81c8cad01d440ee262996e8d25aa51c9dae8d2a11a6f26a589a57a99ac282444773688411639013025125b817946027047b69ac5b38a351866873acb34674a9a1455cd69915921a1e05205966404c8148c9d01e500ee2a2197291a5ec66adcb1868d6e4d2e2a5842b54222b6584516cca612e0cc0302092685904748d4360824d0360b2f14a792e1974ae6b2f060ed9401ba39a332c4562b328bd00b48191a14283d581c363b0c942d2a50b9389caa0da2cc1440898c91099d5549e4e1e261541c4cda8c06100c492d40e9659162832319ee8a5ea471af1cd9c66eb2ca883276342638a986665518701450313420517729406c7acb2987a4a98152a3b86b496898a1412000094a1100004a4b0080062100008a52080002515d291139e1a224449bac049b4800bb218c24e5100312454160abdd1e22e18cbb5cda93b28cd5c64f180400c242664002990c994c9d421886606d8d5ea26705019c2909ed8d72d5a908dd020893214cd6a40286222955344a7375809770150431318782a062486925479a635b4b97867b52ba619ca3c9002e8001e1c888e910e182d1165d4858e2905c0540a1589db2ce52066e284dd92dc269908f2482111897867222274864ba84a25550130365971a51930924082cb487a6938645ab61cb4798ba6b29c1110d98a1d6ae84ae321da1ec15540dd81a4532d50815aa6a428c60af1e64deea04a0dd0c4948567028463338a62222b97489707a60955501a354142375c006329892b198b64acbca418677b53c61a799a00c444cc96661a5e1dde2515562e80490118c811444d4c1da9d628a592f229e4da16cae58aa1eea683111332a57687689958a4555876012403732045161b3099a958627ba4cbca67428825b69a7c939a1c9260cca9a1ddce9998955940451e21100594144ca54520d2cc1b031e88f22e72ac662af131a68aeae6984a0900004a508800025258040031080004529040001289e5c88968d112a54de1416cc006190c632c5c8018921f0a92d6a4db197245e0e96e49dae964f268c02006126222646b484b284b00b202e0eb04c323780c73074e4b5290c96d0658e762a4898cf175181c3919d29224d13c283300ab240909b450031a4384da3d48929d2e3922d1cb3cbdac64c60112c001786499464ce0ee632e28644b2f3402a08f17188d71264b68b504c78c094cb0c77201888abc539999a342b24cc9aa2809014a345ca88d041a041d14325abe2bb1520cbb595bd63e1cc0422244488af10af2d48466608ac036606ce3468241250912098f2b0d56cb0f9573864ab5372eb341088c4dc491112342a32bbc92a2a80981ca345ba88d06128412e34249d59c4b5a3d0cbb59d3e5b4e0a2ea6b2c8ca90cf302902caaa02640e465880ea8077570ad5128ce563746a8ed927152313172c25108000240001909d04450dda8d50c88a16605aaac4c8009c8661c324d52da9ded0d6a59b006550dade5088286659743352945339501760614218308a0637b927ab95247c942a85a348a1956b88a1044519a9d0d661a0d4d6e6004808e10984ec5281e43171daa6e1496de28d2585ce69d6e389aaa999b773778b2888415016416744012506332850a794a978c0815b8263c173cb46ba59224bc963a214220000961119493724368554a50aaa68957330170235241a913908965cac7c3862b4b275c468b1368ab7cb8a024444d62911158d96115e404c82498c850066c251a92e9a15cca56991cdc615e296da228 []
private def s13 : State := ⟨[2114,1344,800,2561,225,31],(readVec13 [0xa00ca0248121090448124051808884422209102880c242111084841414209104481840a20490226403081820c086022601220908,0xd006103041810c04490244121090443021410908442901440a1050425012409103201880c2060a901420a085022809402]),(selectMasks 0x3dcfc9c3fffdfe5e8a80 initialPairs)⟩
private def t13 := readTree 188 0x24200024100291400d302000301002914940a00040900291504800104400a4528440008420052292c10002c20002904000c04002c02002c010028840008820058292a04000a02005226c2cd04456af66e668884802412a9080ad784608c762f14b2586ca30f9542f38b70f903533473050080c09411152632644446301207538ab51170409b4a273695a896235a871769253682b9498881055689d89d1110ccc048214ce0195c2510d5325d8568aed89c626885e6daa20ae6ad2284111144469756559562901303422b07110455a489a78bc3629c7268ba8659ba7336897b490304000b08000a41000301000b00400948888891113bba32e4a299199998410339a51838814d98cbce55c322c34ada562c55cb3242d5e28ce1820005840005208001808005804004a4444448889ddd196691648ccccc20818dd50c20408c5e85e72ae1915a25692f316252e992b25d4670c10002c20002904000c04002c02002c0100262222224444eee8cb348b24666661040ce6e8610204e2762f39570c8ad12b89758b12974ca99752b38211112224ba8bb43b4cb1d9aaaab43b810981a891c293a025024b65389dc45bb548e32cdc558c4d356253082222888c4eb0ed0ed32666aaaaed16024606a4274a36809408af8d04774d04f953756ed125972919134c250880002524824011820005208001808005802005108000c4844448888e1e5d20d9098d9806941d97196446882c0a520da9e6dee10e728de12f2e8e15210a60412008c10002c08002c010024242222444470b2866a924868034e10cca28f6304120538a69137490d4f72b08f8f4a76d2c524209004608001482000602001212911122273b5745a6752334013804965b4601826b90b1597648aa785c39685a3c47cb27a292304000a41000301000b00400909388891111b2aa1db24919a200d401bb2da480c962d028c3a32d5bac4d1db2559c4c634d3dca0a4644aaac75108f148888234ca02d213664e8224aa1605546d192f6874ecb1282ced0e7590e53029111baabb51b5235222208d3b00bc024992a089328581541bb55cabe3559c4b4a0c59cae4c14c0a0900004a5088000252411114244923a3b6c3845535072772801950276c5871104bac0a239ab8678623c9b45783c9936a58b64a6120803304000b08000a410003010009498888ac3cac21999a22111009033a34090288499a1dbd2c5b4e5b43e52cabc95c2361251c81820005840005208001808005802004a484444888a4e0d650d589cdc061c2ad285dac40a61829524e2b19a4d521ecd6b1ee610d95248313235556667a879a1446789ba01540263204863a505b969a1724384a958712a7b4b7819ac93980cc48d55599a1ea1e9051a1ea6c0550118c81218f1416c9ab1e064ae685c90e04a9ee6a55ee4e60546666888c4a4f554d022220a8af4a06420b2c462e874095004b56d0f930b2d6e33784f2d8f177093c18bbb19a913244a48a0b4009281b9a94a403c1e58152ca35c38dc234a2c8d1354a3d1c50a0900020880148a844000842005229608001610001482000602001601001442000441002b921151222244467546952333301b80a3573601b82a430498a65c7bc58967ba1975ab86b47969298120802304000b08000a41000301000949088891114229acb1ac13a00a383c1b0bb58814cc04adc1a56344a29db51ad3a5d32a519481820005840005208001808005804004a44444510d0a4dd89e0c90a0c1501e61a9e024411c6066f094e5a94a8edb1f18c9692168ada4800000326325a5a8b711192463b9461a297851420b6a09096b38475c3a2475683572168351a70981deddce1988aa666629051005859d5404d4108ca1241e55a700870e12ad986e8e1f169232d4aadf2e804a0500020480148a8240008220052294220004210029149608001610001482000602001601001600801442000441002c11111144435555b632222220792048652413045189637bca987a869bc3879cb63aa3769bb5194304000b08000a41000301000b0040094a888b2aab1999a2203ca2009012a1b0a408299a2933d4c5e564bc135bc5cd15b48bc651c71820005840005208001808005804004a4c4445592ccccd91d1d91c0480966285d4480c24e2b1916e65d92e296da5d6a0ae1d328e38c10002c20002904000c04002c02002c010026222223300c4444ca8c74aae73040ae84a02ec42f9086c134b4d0a69216609350d28797571c20900b899555544463b68a36330111867017429502a315b4940592a687bc6b72938a41a37678bca2cba96104405c488888d43a192191921000033e2b4c2c05da900cd28bd361a14dbba31dc54e32153c9cb18400cb12c532a4aacf54ca6890802a34d1266603060e945681326b59944ed9712d24a2f50636f0916858cf8b4428240001294220000949d85851de14b314ac094880cccdd41a125ce8588c5c1f22e6d1706a152ca2b254e8a51225ad6b067048200cc10002c20002904000c040025262222c8b266668ed6c802404b0e4e36a34061316c92f4b2c8ea51530c8b7318874d0c60800ad0200024200824100860800161000148200060200160080149111114a5a2222546739820674a29017a2178a6534906534908b35608a583496080111004049d088bacbc354da2202a8b80921183194228c9c058dc51bb4bdcaa44ae323bcb451365460884020264dc44e159e59e1110155c404908c18ca114656421c4da2a48661cf2adead933295daea304226228888d54ad244440d0f5460f64a700a32483409596b2ce714c6f3704d27970ead379032820a00709614346635a959151701280647432850466bca325784958a1721392c797539a37e141200041100291508800108400a452411016c10002c20002904000c04002c02002884000882005822222294124444a86706ced3040af446028f242f270ac9416d48112aa8c741136c798a3182410046080016100014820006020012911111c0892222436ab6759820b7452b017a2178534069a6453a0893864a0956334186304005681000280801520803b04000b08000a41000301000b00800a4aaaa8c3b31999a23809012a1a2b832cb19a10d4dc338dbc354954a38945c8bddc0088401c2651c452159e59e0ccc155c4048cb0190a0d4656421c51a2a48661d32ad3294dead8daea302223277375555a80165b16165440170468932a0b27475c1c8a369b61b8a93c439bc6c49a5a296125028000252824000129284400012925820005840005208001808005804005802005108000e48444889d1a5aa258c8ccccc05d410d68d059c820c326d9e691626119d6ac6931c95a26eb20a58c10002c20002c08002c02002c01002528888accaf3174e66644506024c0a62384092d766812f6b390d52eb850d8b4975024e6a6920608001610001482000602001600801294422244e712873096c4c6cc034a06c962ce344118173386916aeaf178728d2548f14a58a5202888aaab33544a14300981b92092b8b048345b5c493d21a4bc51d95bd29c24dd2411820005840005208001808005804004a51111555a26ce19e648888c049421c46881257325026319e6ceada070e9da8a12dda8d4d240c10002c20002904000c04002c02002c0100262422244e712873096c4c6cc034a06c978ce344118173306996aeb316e7482c72548f14a4b202088a23ab53c9c59b99aaaab4c200b10399109a8a2055864dcb9b51422c3cdcb8c32434e5d642cd0f0e0ce77372eb36c44444222260d0807491794e421028a48366112ed8a0d36b146c470d4b26f2a33c2088a233acd1cd199b9aaaac30a00b10229149a8a2063864c3b4e59531bd4e5c09d3b22c1dd43cd080aa8960ad9d32db0d111005546664cc060dcd84ad16a4d426824649a1e95ed3262312adddaca31b168852235567379878764189ba01640531320412a50b5279b678a4c4a9168b8542a3a69c828c0894a16e159b329a4c11110c4455a24ccc0611d4249d04a8ef000b1721ae69da9649e2ec50e19f2a668e988b9ba55a78988c773313006516518444650143492c2730b8458a78061ac9725369cb85ab639172ac6927a814120000948322888ad4f396f34466664b0ab03344402c604ae806a34480d51716aed59234d2f17984713578cef094c09089d1bd92a91bab2b91c35843202bc8a5280c52cb85e2190cb53139cda64535c4995a148124664cc54ef332f089080c2c2eaa0348090a656806ead3818c24f2750e2b795156c31654f3673025048000265ddd999166626898c4cc1a918526d514054c11c8a0c1ed5a5f0284d2a0af1054b2a2e6ea0df056f20a9077772662938883a44456161755012454033284079568c706c2389ba19bac51a2b7619ba7839426664a98cf23329d055405859d10049010dc8e142651b2c0c6ca95e19869ca32d6ae2ce15e2e58 []
private def s12 : State := ⟨[2308,2114,1344,800,2561,225,31],(readVec13 [0xa105042811404a01500650124090848224092028c04442211102880c242111084841414209104481840a20490226403081820c08,0x3401840c10604301124091048424110c08504242110a4051028414109404902440c80620305480]),(selectMasks 0x3d8fc9c3fffd6e5e8a80 initialPairs)⟩
private def t12 := readTree 569 0x4c080002524940a000094a0900004a4a1100004a4a2100004a49482000094924a810000492440911122b31999b3d2a40300a81a0e53dc10311cc49934c233ae58cabb25d25d3acae0d43bcdcf0622288b4eb2706aaacf40240486c30e2b608780a8d70f52c567282f054f70d24ad3507292048cc2259bab519aaab438090120b403ca82a1e1aa4a9398cb450dbd1c31213c4dc53b5d24806c2eaaad106666888ed002404a2900af208a74e873034d0e53657238d4ed75385317574720188889999a222495d4943ac00a302910b009a01d46439a542cdbb633c152dccbe5d2dcbe314cb022226666eee8d4896c44444402e60b3064c22064e414f713894cac90b9752b5788d492ed08b13024920880a208809d02000195155522223333947864801c2041326759a320b053781956a4b68a74c94a679819ba86543900862088aa4cd110e1405411c596822418920a1e2685ced0dca698da9d644e596d2ea182817222836344437501504316570720624842b1489a3759831675aa9278ab95639b860a0608895190de50d40541d058e022818a60ae84d6992e55d064ea11b1d4ec95de6e18088880000a65454365471971236a391801206880b64a29573b56934c727b34554ca72b8c084448888e15d20d199d490d11005e420d71184680b2e680a1e4d2196c691cdad5a1e99cd67224a704aa2a484547717326cc86eee2e030409486ecb90052cae139234717884e2ca907792b71426cd2f3418889999a2224c933bab00a4028a9630c859ca25182412e53b5b543dae13d133c93451c6082228888ac572eb0f645098b46602c60ae407022d68053189766b2d94f52cea79104b4d2f314f293c235455978c978b3333647696666711101202945861156030735bb796c48acb748a52289bacac81244a3a4094d4888a0e6a61e61d1111006981a0c6d055480900a98e246e9de4e32ad6a5d8edd53158a482111122224a86ab64a36852333339555401870746135519320cb302a764ab8c997cb45a8679c86495bc92aa08444488895229296d295a08cccce59198061c25144d9864c8320c0ab295259edd52ae326a15ef1f2dae4aa849482000094925408000249060488891e14cccdae55201c0540d04adaa84188e724c9c6119d6a5726d9229231d5a71ea16e6827512229863333765458019034124708a06239ab32c1597648a86a527685794961785b8c0a454889d18ccce1a11e005c0d04acc124188e7216e069ed917260595e9295c9d96a26a302155222896333368454801903212470a5062395b3c7941675a81a98647b8a47967a85b8c10510889e8e1dd6650d9859804c8085425952c9a1902ce29f26d5d86a114ea254f2de0ea664821111222237587345935043a5401a063728149106279928c53648abb4ac835765b49a7b9a56c980a198888a52b114ddd1cc1e69c0641504861cd818966dd8b0ee619295529ce12ae24d46a0eee58211122224378947963462655501850317305918520b4a62cb649837aa7b694837a59987a6ba9615555911088a8cce1a19e2ee45c05d014549ae16810c8e03092e471a9e285adf271ea6daa60ce604844448896ae2d0ed3134c72c6aaaaf0042606c2474a51680a9408f516cf2398b28f139077582f7537194c312113335bc49bd1a4c25aaac98880c28399632d092b04d4815bc89d4625ba0ab243e5d44da519ce09288400012904445111e8cd6615999e966154ccc05c8250ad58c44d01a9900e69d72ca20aa55ef329e5ca2e99ace883111333585a878744664784016202725b49115306396057a28b469a487c95b64a3a8b79b3920c4444cce4959a61a5de9d1d1554049010c98521454c2ceac16ae5a1cb1ca522b1ee26e0a9a29668520800024c4444ccc9d561a619d5619114049010c9c52545cc14ea016e9a3124a61daacb29ee7269aada583111333765a69645444401720232651481a3049b30b8926b5a7b61879584ca978a988819919a88a115d56c9e9e31c44488cc0600d491686cd809642a59ece25e931a51ea32d460e26d32b27831111333525569a79a6544444579bac301280872146b1cb30454035a98726cb8a2957b669a82cac9737ba8124884444888a29910ed9273308ccccd51569a4061c1d22cd544680af300a9aa115ee59cee55da62b252a1af24ab821111228235894aaa439c32a344777501860b59b14771602a930ca8634a5cb35b7c4c89b6259c8376a214c889554dd9e1d91d0d11105ad406682a0c9d04496d426c09d8d1e172a192719ea6ee584e2a0a6882688333765954a2b57744449161801730645234b9889307cb0c6a12b5871649c85b3a19acb2ca29e19999a888cce655caa2c1622454804d1d650d832d880960288d46a7109dc72ae06e9f16606dd1a684a1100004a4a2100004a4a41000049088891111999bad54abb411a2220009a034b8a280d5e151c301e5432bcdcc3adb653622acde43c515108240102545550888e2aea219259dc5c05080c50d5d962c0a25c2709c59520ea1f2d6acdaae7191a4e4841200812aa2a484567515506cc96eee2028414692aecb460553613919662d284e2ca9074f0d0f6ad312840888b1cab1bac443acb911122200b12429809020a4c0453ce329d3dab9cb5d65d12329d3cdd3cd08844448888e25e11166a0c90d11dc04d831e14515c6a4832c0a6d8e5216ae298f1b2d59d64ee68a7041200812a2aa84446f7290ed69754203241468c6b4cb2051761184e2ca9062f872974ed22caf1518108889111244b6219aa3291999d2a00b38523409ad0d811cc014bc22d34dcbc25ae53dc2b4be6514f0948200009411114244323353cc2357643828001ba0589c18761094c785037a92b5c6a62348b967abba926759c145550888e2aea219259dc5c05080c520d5d96c0a25c2709c59520ea1f2d6acdaae719263821112222333774976646269501850574a3164183206a0239ca785b47a56948b89ba71a8b901084451128d9a5e258e995d6605d004d4160ca972c51902e81186ca58e1dcdb1225d6dee268b20a708286833379655a42a5744449161801730625234b98ac309cb0c6a12b587159a76b264b85b4a8ac9c12492492499c444c9b1554eeee250eb1129102405480dcf12006d65ae9a41469e24c998b11d4a92326269b1dee28822663273444278a3648555501450213165a62a930b4b047b965858a746b93782719a8b8c392145550888e6d2a1ad24dc5dc06481210f1d9682cab15c309c59520c62de4e5a966e04da29a480000111146567738454c14679251a6b32a73009817cb90982465a37c2864556a34857bac839424444491d69d5aaaa2c8cccd1110054c1a4a04e00426ab12b2ca159e5d2d8e59cb16255caf1d9268221263333555aa96449b434740586017302621b4a52053acc405c9b8769815b68b97ac976a48ac29e088488cce1555aa699251cdd1015a005cc0d886d254814eb3101645dad2a31855e22a6df32e12aca78a111143334772a9a27b68b54550336801450622715b31073acac07b542a689c6798568b94a9284bc9a20cc84d55599aaa165da4511de2d4059008cca9200d41699b159255ea04a61d246d20ade066b28a680000022238673b75c835111274b5c9461a37a681520c12b90909ba374865b456318ab24685a73709e0c48cd5559991a11a2ac5125e1d80694144c81224d9d432f099e450a8e109a2de9e24aead1d64e68211112322a679976c755645550784894601b304a231590194c29550b7a4cb863c7a8b6789c87ab69a82a61244222244448aef6ccf328846660eb12a028610ec826c039064c9815748f2ad0b13566b156af5793525441088891112221acb421dc12a84300d381a9ba0ac80d212e602633c51dcbb24dd45cb4d343d9cb066462888cccd2eacaa2af2c02900427054b0068092b6acf2b49764cf52f56522e714d451c000000910c3a9e59bb09d204a41510ab449ab805164c84a18d3ac33a1c30c259b89d132c70a0900004a50880002525108000252520800025226665222233349ba49885c2111401370615b18063602bca8237ca4b8598479a5bc9c3795a478c429e05c449088cce9cd91d555406c8115005584cca5940ede531aa0aa1c525b260e2d9ea5ea2382111122225444599483253a901360658749b110729804685ab4933a6c95b77b63ca873bb8294091d08888ccda61aa91c955404d4261041592cd4832288dec5a6b21e19165e6cdaa05eea4a48515523334976746a8278318801230492908656ab30c5b5c78165234419ab726b847718aba4940000010d550ddaaa171c4447090a4ac690e25448805682425f11618e9a0d09ed59ec69cee18e026849044451110888ea95e64f1198c0806180c9d459c06e52a0a40a965ecf2322dd8d71a2295f264d2686080121242224444688d074aae4a02f20c8c680b237440b144826d8f4b0d36eeb073476f14c510302009096111433542a2667892854014502a8730981a730c6a3cb5479236c2894b79b5a1872b38a14820000900000111143854c5b78741435999231ac572b5290a615308098a4bc7366832b4756ac486bac709a18100304a8aa99112539bcb39c1080c10189b22c4ad31065d06390b29c23d4c2b33da3ca44da440884444c888d6526d93156988d102aa404dc1d1a05228430ad6f02b2cd25d89d966e8e1d625660dada805111542534873746483653401890356721a710b57ab408963ac82b894623752b98916768e0c8c4d55599aae295de4913321ed40990068c41230d71419a55a4ca8522ca962dc5ed2de0a6aa4e700000032432887a6bb87111225bc09534a4276815200b4913b094c36b87aca2537866ca1815ba769c1221111222287498865b4552333076a7b8014308954135018ab285b0a7a8549c637a6cb6c37b46c79c92a40c44450cd98a219dddd55aa004941190c9d600440e1de5ae9254d524aae694ac9aa621ce38316263335554447969147b3015a0316829480650347c45b21786a9c7b9a22985a8473928e12824000129422000094a2100004a4a41000049088891111bc35d3b2d41c11a2204009a023ae22c088493c5e053d1b2a4db43dd1accc529b34de549510a2aa8444716934d28d6e2ee0304062876ecb300558b7384e2ca90690ed4b57268d2f16d47242a8a921159c1a41b4a63b8b80c9051a563b2b059452d8642598ce3138b2a41c322cbde1d44900000086aa86cd554b082222a44524e34d913424402b40a139096ec74c8716f8a6c916ee6569013410888911123ccaadcd3bd1199833380a181c2a09ab08312d45055d24e3ac4bc1e5d4ba5b35cc4c14f0948200009400000222286e6e4f19988c286d52ac3486418c541702f33812ea9046d5146b684cae8570b70d13410888911121b1a24b2c921b00db821ad40cc083925855aa631cc3c9b2d65e32c3cbd44ac70c222444472e86cf090e46e0240a6d12a3602124d09594d06f492a9234d74f076892eb1180088800021c1c51963e021c8e2d3d9438b10ca0535a04d42192b3ad1c2393412d2b1dbc6062664aaaccc90c931742892f0ec034a0e264a9006c0ad9728ce42877519568af4f125659159253420000022243767a68337c111965359542a768b21590412a901097c4638ba5a38b74673216b14a809c0a5e6488a0d8d12de0e1a0598405410c5d49029a4091ea0971e2e8d5058dd6269b0af2adae48223132666a75247a8b548644408137733015604225c4b037396abb07b1a8956c8c9a4b9517a89c18a8ca61422000092111122224868a998a7562333064ba980173034571354180c29bc0a6b48a759968ac5b7653b7b64c92a40000004885a1ea8edcc4d902520a985d608d18014aa6425284e1c94dad46a118d46ce9da384940a000094a0900004a4a1100004a23226b5893cb53a85a4444440111110323028796b1a41230648490bb7a9c856297365ca65ac7358ba7c7c1ac308000f04000e41000301000f00800f00400d888c3ad421c99a223ab35b32009012881c328d1a0239d5d2b63c4961cac3dcc515e0a3c314c9109698aeeacb0f6904444422226ce075358a350420ea0a408e73908ed66b84e2876d30d271752c3380c88e3b2323dddc8d91111000021b3a9d2c49054100b95ad8db21d44b3e1e3c8a351e20321d3c4d850110917599573573992c6a2ec6ec6406a20304972f1419180f8c774ea487356ae8ca922c4e52a42938166531ad12db3cccc8222218889abd19980c242939320e51d80064ad31643dd9a8a442cd33bd35e14db530f5931472eaaaf77380888862226b0f46660308d4244c83946a000a6b90f752d0f572d856c8ef259172a55026a72685bb728c7a6844443011135773335015496202841a73b60c385968ca277391546b7ca9a5289b9cba8212a0f2c9dded268d454185185d1004d428988e1421d1eec1d84f249e9652b1b2a106e4d5a4a2605048000254334daca92ac25d4e23a228088db3c59980b9918814a0b59aa0625315c53ce3daa49541dc3c4d633d62d308840062444455958d18e6611125d5d404809180cad20452825d5e8da6e09658e1eae295e6ce19ee38744326a5555793929958614615440120867032b984a45c94b61273ab836a9b71b6a1a327c5cb981282400012a9a6296dd155d262f11d114044665e4cc048c8d80a905a4d71812f2e9e0959f152ae260e6b1c611af1690442007122222acac72c697088890eaea02404e60652902348168af06d3744b6c70f35298f12cacf5204a4213d1dbb9c4440aa80b20ba20092829b1942823a3c6010bc9d2b58bdcd335c14d6514c9b4b086672ae44448e734d14422ed0e7002a050208b9426f65524ecf28a75108af72d5908c2d8b3693024a0500004a50480002525088000252588001f84001f20800180801f80401f80201f82000310800104b06448888cccee995201151900540d05cd2048188e5ee862b1d65966e99232e59d6259ea1722e68c4000fc2000fc0800fc0200fc0100f524355244446666acce802ece02806e2ab8f140c46e4c7502ad36968f138916b92d9309536524620007e10007c82000602007e01007a9261172222333348b770649901a035481c951062372c7b169a8454ba8596c8cb576b74935292310003b04003a41000301003b00803b004039892ccc91111999a3b33210a4400c01a8b2cc54b811b0318baa44dd2650dc3ae3dad235e523e4a0aaaaa8c8ed2e690666e68282cea02404d305602aa0975394d52f916498634d834d0ef50737169342aaaac2231cd45b9e1b1981114b45013a0b100e192d5a30285c8dd3c263538d9c4cd9b3d4c60a62cf0844444f248890dae9ad680001a5d660acdd22805db0805c99612ce6a52cd6a1965a290170cd0660c1000e904000c0400ec0200e4302222a8ca87524a866c02ec0914522602190f18a8d344af6ea5348d14c46a8f67370c2490500384a2555a34442222673750766601910a01848b1932615a06427cb4c76b398a1b69c9c78a38a39575b29e105002310003f02003f00803d0908889aa41111239b83a009832c49c8828d3416495d3a29c35ac23d323cd2e359c5144082801c255d5dd4e151225a9a10464058c1608cb101d4251aecea0526469ed29a4c9660ae99eca2841400e1266cc26aa688f0cec908e2b202a4046e64c80d80a8d56a24f51737522f1308b3037475711c20a00709575778534542a9686411501630482329407a0a46b75382b96aa197b4b6a359b815c928a1241200e844000229209004620007c82000602007e00807e08000c4200039238c41111222236436098909a058974c914205128b65b63a478a4897365c5733a7b6c7b190104802310003f02003f00403d092a22199991113ca38088098328c4290d203194c9b4adc23d538c65d32bdcc53b25944082401188001f20800180801e8555555dddc888920cdc6804c09a50d0825581c8dd63051a6eaae60531a06acea26d962041200e1396899732ee2d146a4ea2a809240e266d5009612f4d2a9672430550ea2d4b6842c6ae311820900709522235556846873444618a017904163204125a507b78916cba3ac78639b94c83ab59828c124924b10003f08003f02003f00803f00403f040005890d4491111999a333aa00db580b81a8a41dac90311bbb548a345adbd4ae2644d3e35c254ad4a188001f84001f80401f80201e84dc4451128cccd555941a64048091d484e505e40da96ade1a7226adeda0a6a29ad5d70e30c4000fc2000fc0800fc0200f4222223307444446a88176b6ed30414e725602eb2582f4c06a9188ca114ca87208d4a983186200076080076040076010076008072927141333322225a945707a80180641542ca3106329bc1976845a79ab5854987668ba79b8e112004449888b29bcc353c2ba2202a8809211b01942288a1c805bdd1ab5d3c2a3cc565cc3539364c708880222559985d54d122ae6d90502055c05c8e500cb101aa1501ad45e24ca8a686de255ecb1da26a24844201113102230a70ec44d2a8880aa20268ea406528a3086e0042ed57279152ca8f6d531366cc551c2483001c24adac48888ccce315141e2810418055cdc6564a92d8188d7132a1dada2529d661aae06a50d0a5841800e12c222328eac72ea90f09202404ac6a641082340d169314acf52690ae90cf526556f0820c004601007a0c0071901111643543985450127256863215b107608c49ab52b7934a7c8349b6a34a97c1891120daaeed4b10ca9695c441ae11c04e5d8408e54501f1ac819e0a92720714eb2a57262d4e2f27850480002528440001292c4000fc2000f904000c0400fc0100fc100018840007262a2246664888eb24ee10d1003608512e914220c68e71276ea54842cb317592acb4d7398e728620007e10007e04007e00807a13166655543333444680a4b012025782160567953a348ba1967ca7928b98ba947b8acb38c310003f08003e41000301003d09bb331919a92a3e54100ad00c8228d93e0c3031ac9e4d63b41223a8994c4d3c45a4b52c6188001d82001d20800180801d80201ca485e84cccc888a16951c11e004c190564ab2c418ca4f19d22966c65da116ad21d626dda63844401012022228c68e734e870aaccd4e024a4912858ac234c1217671348a4af57078ea7350e7676d202210080911111c692224363b8580003a75982b03b427019a9271765b43c9aa453b689468a0562ca1902d2220988aeed718d11d455e841860dc04ca6d410a56a01e0ad018531ce25da7294db1c716a4e2ae784a0900004a508800025584452d109655aa5da820ccc1191c066c060c9d70a8d06c0d169706619c8d64aeb1a1dea62da6e331d29844400e128222268c68eb526b2aaccc8024048f4642ac31210a16912b46f66f5709713464cf36f6d1c221007094111143643795aa357a5666740120246b821561990850b7589ba32b8a543799a8367cb3c8921241400e12442224cec46668d1080aaa68c02030a6a49056ae3812c700276934ed952eb750cf73349738d2c20a004601007a0a00719411114384356a656012024757320b8119076c39647ab798a246a3588b355a97c10500384a42441a31a2b31c2ad0a0090120c9b9050c5d03cb4bada1d118cd42bd1a363ac5b420904803a110000890908c14a1919b23bb02aa9b204880c29aa3415ab8e0521b84963545a09d245ce4d2bbcb65594c082401c2504444d18d1e94d655900481d1aa0cac18441a16de2690c94ed619226889ea696608492492492496020008949249240000ac6a3644446ca332f32e9314270d220156e524f81774a6830c8cb80708ad22a68d146572c1b3b4341999aaaa3a80901230a0438d481d9ad9a95b4c253ca53b1513cb40cad2c9c30cecac70a6c6888aee02404a62812ed0806e68f7450742b2cb152c43164ea31535290c2aaa999a3b14341223ca00b98490920aa851c5b25824dc133d61dd4bad3cb5c3b50a1446180801424510888e256251a9859805880c55c99140a5282ea5c56118ce2d892a0d65e26de96dce28c04006126442666d68eeee92468aaa028a1234d8a4f0a6140483735890c5136a7572c91702c552e72010891234a2b1ab4d992aaa80c383a1a3288c61051c85c8b2cd43ac5955433d9ca53195b94801776000990649946ea0f531433024e86b756c2c09098f584a8f270d6ec12d44a670d4a58a12828a9912454cc351a33b8bb8099023b22bad0594e5d305940b29ba1bc212c51ccd40b1c4dc804cc444eaa6a93566ae0ee7602e086302b6d40c51258d2a963306b5356ac47568f12ce91852462aaa14c143e5e4b44503331822220091b9c88c32282a635d484354b9653142db959c5148dd3a9a4f0822286926ab114796b24444a40c6cc032e048c344c21690d3881379074aec4e96e778b58b47310f7401888999a3444422d54d9111144acd80b38122b0948d01c61d05c3e22cb5d210db1db62bcca3ae39cf09248aa44888ee10cce96121415560006dda450f15a41c8e0b240c632a51d9d4a6eaae1932e06951e6005a900083736243740c83c1981236457aca1506860b278593649c075a43b285b79a4268c0844891a5154e5a5a09614061c1d0cd2545c08e6ac2e5586ce064992ae1ab0d92ae09e28211122237848348967293660165053487161a0236ca0b95834b9761b3247859ab89a7458e0a448898d4d1158d600d9406810c5ca32e4189229e48d2195cf2c5a54a29e51d45a6a2282662227454539ab45907740170341861396062892c8abab198453ba756254b3795a76a8c10445116a69ce221a0da4d555469005881cc880d452d016e1e31165dac6a58d1ade4aaa4ee1a1f27042224546597a673996333339111b5401580a71283124b403c9029bc67985a3a4b65ac8458bc67a72a01a0011b1e909aded6e088884444191cc2a4f096a0841e44ed6cc701e6152999e8a11f1152961ee6c680411144765378a78393733555561a01620372283511a4054c0c9697ac3b8c78964968b2a594bb8a9c12bc97556a96bbb84a49a3444431113555301620372284175305b4505a91c67874896c69ac83968a2ba8ba6000004518e21a888e888a99271e4d61064d60841dc60dc31d5258a9282d4590ae4daea2d72485223558637778a6676481550164073132a40259576a70a48b1a9b8a39296184b3985c928e12489a688a1d11555526aec95cccc044522405cc0985a8c5902496ed4122dd28f260b2af25ea2629db32d69045502444ac86666c88b0135280ca032e6a2f0592b00c4718616314d28eb74a56c8f58e82d3592c1349113ac1aa359ab83da80b82289930a5c83144e493d60b41ca55ab1ada3d4539d430634266ad330c94a888e8ad4602e40a250528a27460b6072ca8e772cf58d504f4ed69171320188899b2cd5b5243a223a2b2d180b902b1410a489e183a01cadb54493d8ad2c1dd3b5a45c4ca0632266eca95292ae8e88cad202e40c246548a33060f606ad2e94a5150d30d36f55097707202492955524a76a99994b8883331306715670182063c29305a57498c8066b7412ac7b46358acb1a3cb44b9a20000044499588c995504c8e615e0724ca119ce026849dc2dea498d6d2d690058ee9532710248611122ab7946634897a895504220175064336b5218520cac09a8b4397618b75a79b87c38a449614c8954e199de58cde518565406101184ca9009655cedc2dce46161ae9ca29265862eae8a40a2a67532b974695734444115550138026132741a5b509c05b682ba7935476c487896b3a982941488d559cdda5d8e22905a9e406101184cad04a69422d422a59cd22dd97249e6e8e8672ca404924cf2e884aaccc5152aa4670608828b73202a607024e68f2148cad80b9503377590f2372e5591744d589483538aba913335c1c9b8a2a8c40092020999022d44285363164594bc34acb9a5455cb9e5cac90aae2a6d4ac90d0f30290c2aaa0264122465880ea0774f116d348e54c7368d26b748d0f317242abba9c32ca44a338a3332a809902c9190233ac185bd3b24c0b5c4a39d0c2512d89a4d4470892e844c6910c7332cab4a02334e6c024a0a82490a2f616513418f0638d654e6d2f754790c8f67381a20cccba9999b2adbb33028a63ca380b90251411b024a449dc85dd30abe2b544bc635a8c15541ce09249258080022524554244470a8886b0aea606ccc0a032c962f38cf440c4914a0a30772ed916a571926f1234689793410891234a539c3cb1942a80b28121ba5a88841531c848b54ac415a343ad1ca5b9d53c450542444cca6896c6b010b002a0862e7291440c4914e4c3936e6a8d2a46f16ea2d34d75141331113ac9aa4d59ab83ad00b8218c18e533031449615a58cc1ad512b4ada3c4d3a41dc608c2288b46b10e6aaad413106ae60240490e439142129196ad874d6f366d326e4d6cb374e96b2c0888999b32c22dc4d4b9a2203c1013182410b4a38861a3e4832d3c14de62b1dc92d3add4540cb0a0604888d116a0d5a531c8d981ddc05082cdd6259c418ab11812e0d6529ac648566f2aa4d5e2a60666433b9845279845735501302517461256803a90baba91784329356b982478a76a860c444cd5aa69e22159a1155610058811c8ca9d4460c2e6032550d9e695eda90a62de5a9272483111332599869877778945558ba01240496320451153076a758a2964bc85b2a736b962a8a73960c444ce1951e51e5961d15566805880d08c81146acc15aa566a12d89dc6a1da62eaa1d2e4e484e85466764ceeef2ccc4aaaa022d328026a090264ea292146ed216b90335690b44c9730d565970f381909a2433bbbb434328b80a2829ca194281d523cc05dc10b4b5c54b0a9554a3be14212734444690aeef08b760d0aec34d34880240eb024760334864f7956d2702b4e990c96cb31478d8a9402492492c04001124425066aae893578eb468880cd0c02a6112c548c561868cb60b37142e79904b2e396e2f3956f31381b33222ca9999aaab483c1aa38090123890d8235421b329ce5c153cd5be454dc3a8c4d641c912422466ab132c7570e88880a6c02e804ac4328a214737180b424730ed4a86f78d90d4f37452800002cae5888892b533c30991ba4c0c212cdd1839a8b038643215d49a2845ccb5d5a1331949000018996622226af4caed22868505302c64b81280f702d0e34cb6655296ae6128d354648aeb2c2ba8a9b532a434440a430adb80990389195203b81dc4c45ab49d22b251bcd395d234ae44c800001438966846aeee8a4222ca10d31284e7744201188f0e16ca877452a8022cb4ac4734e632800002c9d91992b2b41088a31ba4c51922d390818b9d8386451922cb4a84590b4c5a48db0c806885332ea6666b0b4f1100a492f68e04e20982c2700968d27520f56c4b12b18d7516f8a4c354c7382448a2231bbbbc515d2aaab40b1e39b00da810d124a813b023de239e34495d1c4e4d41d98e545624f0924a1221d9a70c8892e9ea95554dcc4421a0c0594950d094420258a9f02aea505d89af126272acdc64f2ae698611187522a66793394745556a01240483321401a056989626b8ac379b1659734baa82bb9592145d4d6591951a1e605205955404c81c48cad01d40eea629aa2519cadd8e692e8d6a52322e480496722793333855cc888311479440172346552b81004a23ca0b87415678b69aa95b7c16896a99a154089911ca53d42ac4033302180ca009321d2a93b18883154603d49c12bdd9ca44abde5cbe4e5cd122226b14888ac6cb08af202641284c6428032f28d4174d0ae652e30b4ce6f14b6d10c277772236648889246655509168a740135051423b5177092866068c1934aba2cb739ba43a9cc829a11d90cd0add91ce215469804941464d09d461a8c22833189ea6d0d19ed96064ae28e18 []
private def s11 : State := ⟨[2114,1344,800,2561,225,31],(readVec13 [0x90848224092028c044422111048814406121088842420a0a104882240c20510248113201840c1060430113009104842411120888,0x3081820c08602248122090848221810a08484221480a2050828212809204881900c40610305480a105042811404a015006501240,0x680]),(selectMasks 0x3dcfc9c3fffdfe5e8a80 initialPairs)⟩
private def t11 := readTree 4 0x44400044200522805803 []
private def s10 : State := ⟨[2180,2114,1344,800,2561,225,31],(readVec13 [0xa085022809402a00ca0248121090448124051808884422209102880c24211108282841220890308144092044c206083021220908,0x1a00c20608302180892048824110c08504242110a4051028212809204881900c4060a901420]),(selectMasks 0x3dcbc9c3fffd765e8a80 initialPairs)⟩
private def t10 := readTree 521 0x49080002530200009492814000129412000094a1100004a49442000094929040001292375513337a66444899567087c880160252984b53b034849536617895a2c8a2167b1ba43c21ca79a9ca20de244ccda119111ea959c05809495c0a52c0d20ea8dac69e560a72145adc530d9606e9e724861792224444cb858b43133301230690a38ac42624904816c957a571b8a3667825b7951b8b5796098628888cccef1625cad0511004d02d9c11e988c826d4e45ad63296072919ea2714b2545da16e683811333494479b55a836665201a20624b6719103647b8041987c52a896ac5ac57835a98b72b3981185911088896e26965cc8c4cc048c169ecddb2190092810a06a6d71d4c6da5e210d6a605ee56a683111333a84587875b46366662016209248671139305c50ca5498bc27a587c4b97498a3576bb299a125ac558887c9ba97a98666663411012323407601568640859294a5bc7abc97352b18c7a9b71245349e08444888cccd965d51111004e0190e8114448091c8d625af1eade166b199e162a55ed9ca38284122274766b6b999413017304375c95a6202c027a186b435684b195ab192a8698b8348e084445621526a49d1a2d19999989655404c0ca9c58145820ae9a1e8e152b1c9528e6d260af32de50edd6982111122248a66b46b8ca82333337769701a5093413571b5209c302ab8467c599c8b6a47782ca6c84b892a8084445496522509d2e625999199d695404c0da8858146c15f22ed669ed20f08e119e6b322509ea2ce5d698494820000948df144ccdf19911226d59c19e2200580948e61096c0d212ea1ac5e255895f245aac6691cf2c69e6a786316222738854937589319017203460c9568292a50841753b8aa63478b9b19a767ab154490044444889ddcd95295c91110c2081acc5d500500926c5e326e98d65a0ed729aa09668e61d965029a622233a645bb4670414601705433894b9202572bb835a1c846717a6957a1982a63189892155148cb12e66ee590dc9985805c80da4d5a16e0831e82b285e612cc49194e1ec4952469e2a505545232c4b98a96c4362661601b20378756859920bac0acb178a493124653874b31289c65a941088891055e19dae22a4ce0d5555d998084c0e440ed49890152a595e85b226e1a51ea9e0712e1e6b32ae9842222446175767688a8c333555597660213039103b52624084a8c99ac713b67816ca9ba78b14594aba5a6124a5eed911322a1e65e2a88cccccd444559c0690158a0c46e4d502a02e18b1ee255d4c719e8b1269b0add0a2a82111122294764a7b96c2a333545016304869135512b20c80ca8794a6b534a79bc794a267387859a0444449109dddda10a9a0cc8cc12e824d42d55e4dac4411ec841e309268d8ab0da32251a9a68a3167853222553776478a68444411c850169093327411254506b02753874bba4198c9ab65b673ca9829814888d559e8de1e659d91046568059010cca1244a8542ec09ee99cd232c61aa56a5da0ea1720a604a1100004a4a2100004a211112224896c69b68b7233333a76401850c45b354119a203b029764c859a9a86cb47732c869a7bca4a4326ddaa995558ed4ed1110c44404a0a6181d04416b2a4161a4ecb1cb22da5cdd06a994dc94d258211112224444598537a233330a8014607365135018429ab704a685c79bb736a8972a968bc5ba99a0844448891111a6d95608cccc194051c20de44d40490ae8e012de1b166a99d6272e6189a9d72ae68211152226899444a95680bbbb0a950183463721b76100248c4298c6a95373a89765ccba5c3517aa9e1044611195e1654de4cccd59c6005c808d0a4e9862d02b012ea095ee5994d1e5e9b062d66ae72604911144a685957587333365179018206342a37619b40ab04c12a9587b89257ba68a6953c7cb498124924000004446ed0756ab98a2222333798ed284346d502b2052e4780a12d47690eae8d1626e97048ceb50b015011091199aaacbb4254ac1a2205c300a984a13d2459301baae02e0b454bdd8a6534d1b0bb5c54d14e0000002228d0e88cb6f62445331526254f0ea84b212c296181374906ecac6b1446d496306558e1341119121b24b4443365d48088bd2d500c82a29230bd113846431d65229dcbd9a0d3dce31c1b5bcac4f066462aaccccf4d11082930eb4c02a80726409126d6a11784c934eb024d348af025542e4939473018919aab333dbdc430a253acad80b20249902451d9285362b4d0bc219095b64abc09554bc449cc04222c466f0c54f97330b08812eac2ca02a60484749202cea752818cf15691788cb3164ea2cf71375944132a892133bd5525e3319898242bcdaa80b981c1351c82d92953603b8b264c5e25c3cd48a48c25e645520a0900004a508800025251080002525208000252275112227b644489956707c8801603535984a12b0248492b617895a3c853167aab4236ca79b9c9a04444888ccdd5159d111004c81a5c05146108ca40eb22e55da61d5b2e992cd6629edab230311123b68444769263552501a50b569057141830ac4b68479a2a9b78263abc212836779b900e1e0ccd965165d19c1a50058090a072860ec0d6168f1e9a552c9d65a12de8ca6c5ead32380000111436b864738714379231a5682a720099157b909584b3a67673a284557416b4ac85900000010d90dded62f04447088e4986905a5c48815a824256d219ce928ede19550de9cc962e0258555512882a7666893ba02437774012065461c0b753986cb38ca1289b437a93249b7a4712a95349a1044450928a18e58e21d154c20a805d4095d856686c126a60288ddb22e6e08d1f19acd232cf0ca684a410000480000088a1b9b945c3390a1ad4cab0d1a10629504d89c4c04bda2e315429da3e33618b3a59444c062226668eaa936ac808a02d04e46e42102746ecc01516934b8cae3092d72b2b56853102088a221aba9d4dad481a80b41192390840a323cc0054e1d32bddbacd1b1359ab8c34c5000000464ead4b0ece222f8876128634434ac2841727312e126e4a8d714f0426d6a70a8f4c119301888899cc2bb3b444b222aad3d009201a19023a8d0982cd35365b9424bd434e159435acdbc61cc064ab666652ceeed52d08888022cb54b003280a464e942b4606ed810b84d731493035634e92d65196f94825048000254220000949442000094a2222cea889055652d36a67060cecc02860e65276c2308a195608f8514cb374e4b31915258b949792f480000021b21ad452bd8888d9914960d1bc2b0910234cd849c2295b3d29bdc2322b1c53a608434b0000002226ed0b6c6ef62444b28f298544719449202c2b202129670f4cace65156ce8a2b476701341088891124bbacbac4549199843a00d1821ab09a80961324c0554a3ac5b23cadd343e5135bcdc64e088d110888e1d65966a29c44441ddc120404d59059d0ac830a82ab0d521a4ee256b1b1ee60a58dd670011100043636a3228704391b5a842681721990a7b709a74325685a364827610a543b88a0c4cc999555e9e62145125da9a80550124cad200e8db216417085e50ec6adda19e04a8aad624a604904446d108dcd9a6cddeaaa9a2012405d58cad72820460119c109d6e50f1ae68a0cdee5320a9496e78000001112768b832766124ac79461a75350843a0991869096a2c473547b23876231a54b28920044459219d52596955a10048c94e4cb16dc40642ac292259d61a9d521da508e2d2b122842927444568688a962933330119b5765015303724a3112740489b0c8c5ab6795b69a2c78c1ab7caca8a412502800025282400012942200009492c4000fc2000f904000c0400fc0200fc0100fc10001884000826eb82666888f32ace0d773602c04a49974276069092a42cf2b150ea42d5839086d3174e4f592c620007e10007e04007e01007e00807a942551a67444286b899999013035281a9754504c09461a25b737683a23b674a27168b8c28e310003f08003e41000301003f00403d4940cc911199a2bb3202a3b80d01c2b41bb49011b4b928c253dcdca0bc2d5611d658a2e5ac8188001f84001f20800180801f80401ea6a098554d112495a15dddc04dd188091c29655022f06e24da89aa4860ecd96710c5d6af238c4000ec1000e904000c0400ec0200ec0100e62502ee4446668accca0a9320320708ce334e4046c4d0b5082f736e8330b4779144d974a952040988a4d2bbcd3a3b31111199c81a02d310db109884383d2e235d44ad1e3263cc22c4aa5e4d94c0cf864b6ccf150e2222000064cc86b72c494e204d56c882a734f0b644790f2b5074b8e1231301302482801c252985524447968a786333330111550143052728315510498b469a827cb31cba676a49cab29689ca9a105002310003f02003f00403d0c14c8ac4199b33a302a00a01a9310c23cc841d31d0a943a4dbd2a65aba4d0db136143082801188001f81001f80401e8608465a2111155cc18c04c118948631c64210d6a458a9ce2e9965d0e99e5e5496ca1041400e1266a66af11575288922a202e80ac4654926c6e15809350ca2ace93036a4e2c53757051020a007097353365949aa44441a570168048232041391703c68b695a27752b4a71a2599b65b8c881241200e844000229209004620007c82000602007e00807e08000c42000393157744433389578015a0140252668ab73a043884c71695a2215967b89a439b216c78b8c104802310003f02003f00403d0b4bab443222112b80900981a92233842ccc2515d30cdab9d389cad5c31950bc2d942082401188001f20800180801e852045d4d511269cc22404c0a098c52d4641522e886259f0d9e6acd4b1915c9a5e961041200e12b2aaa706f507288822ac02c4e48065282a18c1690af35076c6308d3562ed0f346e5510209007095385537a768974442256021417403194250b6a80858369cb7659837a1b9262ba37ac88125555156aaccf97338e068880a22206ccc60268504c4e834c20ad8b26b79308f23708f4f0a773856e71354c29a91b2babccc4222488abd00b2021c190209b0c8444adb3cd1638d9235953ab545ad39c70906003849a222611199baaac852d088bbc82100c35c1250a31811ac8bc56364bdd35c291ce2b4db9b44a083001c25044451516c9d58d9805e810c914a8c046e25f268e1ada6c94d9ca616e0da311f84c4cc26668aa4f32f0e2a0830ccc803060852474a0ccb06b3778e434b034e97193493744f98973020900709312335544829664170165048735294037254b8ab6139c2182679a749b91689a7e1412000094a1100004a4b10003f08003e41000301003f00403f040006210001c940cc911199a2bb3202a3b80d01c2b11bb4c1011b4ba8c253dcdca0bc2d565b5658a2e5ac8188001f84001f81001f80201e850954699d110a1ae2666404c0d4a0c525d5941302606896dd9da0e8ad9d19c4a28b1220c4000fc2000f904000c0400f4282223132888a4a6c10640260ec4a8a20e2952978b2f0c47757064cb4ed30750e4c53106200076080074820006020076008072931987444333696578015701402526938528a043846a71b95c8c1a96782c543b7a16cb8a044446a4c8d5e95588002eed1a61202e5d0806c61145e194e689e814e48d8a8d89e6a9c2381111198323267a65200075c459848073b42019184617856379a253b2ac96a62b3509a038e12333215a4423cccb81aa80881b31809541aca13a8b3605c4a9a13dd62d09ae3e48d45593e4ba4c082801c24cc8cd55e5e22910440550119d4ca100dcd6698659ca2e84ad920624a6959a2df84a0900004a8440001292c4000fc2000f904000c0400fc0200fc100018840007310ea266688952aeca12f3202604c48512d093408c7638c56f4aa2f3571996a28742b379120620007e10007e04007e01007a111111b5b2223659674667498a03293a60177026175643098a45689089542b345a28188310003f08003e41000301003d0a0888c1ca22292d35041b00983b12920b38ca8255acbc3159e54192b4bd4c1cc1be1445188001d82001d20800180801d80401ca4c4445110ccca1555420a80501d895cc6986010d52726099eea6c9e9a32d950e268a2e28111116923275604220009a38498b67575820131830179a42563b2064a3b35a96942a67c8e1c9ddce7111154eec1a2d1855a54c04c1189689ec5d70312d584aa0de6a6058e62e8d064a329e60482401d08800044acd448891124d5541db026028405d918e0c9322ec80917285e4da306d8f1ea56a1245e16a65041200e12a22226a6b126e90cc02484c806a534022ad618d49126e50f346b6f0d34f0f16fc249249249246ab6670f2889930cb01555540c2ccc0e02e48a4394ca76069174a0c3318ec57134ae699126e5362f925950188899a33aca5962d11111133bba00d403428993893183a905bd625b2c4ce21cb621d44a55adc1ce12b22b4acc854cd71740444406666030e8b8e2c4720064ced14d42a90f9338b7091646963358b8738188899a343d53a64491111343c400ca8122a19408b185aa064db23c2cd09349dcb63d1c5e3d39cd091c3a99c34a224ddb2c05551058b00d123109e50b801a445ba4adc4bb164b52b9a3649a9628bddcd072c66b0c8a92ecae0eac03004a42632f560690978974eb22d044e8ac714730c52f49101b319c22a24c2bab03c380b81210a0cbb581a41d5b492c48bdd341ab9525ca9ad36544082228b0d1476ef66666aaf2292802c410a4546a28680ed6192ea709631472970ec552d4b6f0f93421112432cab29dcd99999c088ca2a00cb85389318926201c1814d5b2ce3c5425e2db4d3c32da5b94f0d0e2ab216524e92444400002ace70b58c2950402f6d66866e034b08f2ca53942d2f0a96859341340331292c94cc9c46501b99a2aab30b32200d3a618949ab30204c5d34bae1da59963c0bc5d6410d3de42d309252f8f33444496b8556aa8a6a2222c8c06d008e240a2ec71214af649147856c8f935793086d4b7930340000008923232a59909919bc4bc8e4144aa51c02b8b1585bdb121d62985d4a1350b52c32d4812b22aca8e85496f74044440666078d1226a2e47200c57717934a8f0c2e992c918f4962b4f5282a943493bc24a2225208ad280b18298994a0aadb0250463ca0b53b52c14bdb51c14bbdc4702222008d448f8e444552d3672c700b2a864036270f638f0e14d68a48d728e0d0ca54eb51c255995c8ac5224336a466662111338583401a02b877061981402b694aa28479cbb396a51bc25c8a73c34a60444401961159d088a42954e5ce00a518c80544e9f071e9826e151d8906dac294a6211a3049de9d62daccee6a9a90d8d015452dc6d1005a09484a4d5ec100e830f216ce52a5b21deea59058b22625698443c4575487512b712220001434163b6089a89620c451682a190b59a72bc057381a359a7478c9822648de9a20a9125c11158658615404c161848ed1e62942271294e92d992e88f2c94588de6af26048844b096e6dcaf2a560d1110d6154ddedccc06501da081145c4e815b0de296e7099d9266e88e065ae2a9b2a8277a225b9888559b744440336656503940b1621843762028b508436a9513a49bc82a59a17671c9a133c931bd9dd9564cb822a80882332009ac25091ba8cb5835ce06213d1e2c452b5a0b4993c54514d064486d0870f68caa22e02ca06a26850a04f4f1361632ce971584cb1472930f537043c563bdb11144ab44019983088823aba52a300d9951a1418d3883943284a2dc34e554de1a8a63ab64da4ad560924988455511998a6dd10e0cc16155045ac050c289ca4d44541591ec1232ca9ce6a4a32da6b21f1e26ea688771665599ab23514551777013807423204577a8056c9519a6348b1346a3298b642a9ab8c18445548a1a28cdddd1615aa805d0090cc85c069559e6c09aea0f12685d6e4e1b226e92ca4047776b99444553730354669715a0130862182b3679c06435498a1b5ca978321c84bab2ac5269614c461498ddce18891d102a88555804901a68e612855c15cac31d60c5909b2d6da0c9ee62b26a609333424a199861aa05502206886703457c511435238b0c9ab0a674891ab763b5cbc26874296c981249249249249231111333486aa54a5bb62222222c985801670894325811c308920ca674a5bc9a8576b46ba73b74965793a812aaa9114bd25424dd191999809904230c98ac3101ab8655bca0d3423cc55bc5c9323cad32490822288866664c534b2026e10e4a56a23480674086d3056af50f2d6a930cb6d524908243222266728b48ab59544444468c0f040993024e6260b41756b28ed02c99570eb68c730f96d8c334108891122222cbac9999980a4031ba309a8901184a4c3ae5d3434d5ac8b92d3cc5bc1450444422734e6f1474888880b2c08cf22490420f4034b9366ed0ca71366eb0386b450c3142b08899a343cabac5d21391110222180c903b28e152081ac2e583db44924c5bb546549ab49d26559d00622226668888eb12a4f244444415350028c0ed0624b42076898e08d9134f6b6eb8d32516ad173594b44231111333487995a85b9222222448501760284712541630c3c0c9b648597aa8579b97ba636ab5ca39e0888999aad20d1e5200e8cc05814d45060dc819eca18b2d28de2556d29e50d9c5661e4a304924222225284ee8ed5768f6664666010720eb1566ca213573620ec8506eb4958c4b9084d7084b8cb341088891119a1aa32c02b2a280c03a1b598ac8813c159c3b4a2dd545a4bca612b3dd4b654705244674f0aeb6f116688880286c6f4e3082006a93540ed8b084512cf6cb1378b4c37371811110998c42b42d341a222039c80aa10b2395185c205c5c0a9b4d54b13cd0d9cabd433460a2aa8447714c70d290ee2ee02e40742696ecb2416b4138502ca8e717268d0c4ad5730931c2aaa9114bd25424dd1919998099042340a98ab101bd8655bca0d3423cc55cc3e1323cab4708222288b2c4d0ecef07066aaaa8d2024612704274a3280b4e0f2cb5668f6d4588d2574c514f76f93c20888a23adb1c1bcb49c999aaaab43a00b10139909c28a205d384e4d91b543ad2445cd323b44e55d2d10622226b0af46968d288a890f14e7602404b0cd89302219417274f50b258c4a8e766ecb3972856d13c248a24891133196df26a98cccccd44455e405902e48a0c44a55028c2b0de06e5aa5d6ddaad22971a1d2e290811117229b6588659b9333354444017043562813041028c9a29a735b49b5ac7b627a8756a9ca98148c89560e191e998d111185c6806e42290c95260a942300a0691adce96dc5ae5459ce6a5ca5052223556663499884444189a016704733254912a506b026ba4189b79ca8918b5a3a5b7829012492442222445128c97490d0466866aaaa02ce1274d06aa22e41301932f098d74e76b4936e58d49177453c18888999a2222942b911114bc00a504b3b2092809959824c3ade534e5ad43a9cab4653dd1c90422224452c8eb375545466690802c610e8ae26a82c411419472b890ce77690ac52f6d4b9052810888911222234badb29199982b80a4031bc509a80a14a9b024c3ae355b55acdb95c3cd66514b0422224452c8ed96d0e5466688e03460728ac26a8304150055792d0f4ad276e8a578f6b130b2821111124427777864aa63323304b09350c5257a36b1047aa107c9243b68a98668c924892b6a5960c5dcccd6d291225d4206005409085519e19c0d22e4f2a4499e16e98ad24e9aa55e618747372249385a99ba58511697018206434325117720b90ca54617b958663b82798a4c5b6a9214888d55998dd1e4d1110669ec05a01204c95240ad51ab018721e8ee6b25dc67168ee561ca4849959a54cd6a221e6f22880888904451999004c9d324e0845990dc001a25d6f228d6b2e11285dee56b2b2ea0411114465575853783333567a90172023442b38611406b0a589257ba6b3699ab8a7958b9ac941060451195556161ccccd5e10058810c5880e9c5102a66162496de9ae618ab2a52cd9e9d640492485555644518ea12e24f0888880ccded0158829e454a0d52c431ac29269cca921b1f1a68620dd9265c68841111444555972868c3333086a0153096a2713801549b480537b6a59267b8b9a274628aca494000000889d9615b131ec44466cdda4c869e9a83052c10a6cb026ce15c4de952159d20a158f122603233155666676a8884149875a60154039732048936508bc261269a49a5857812aa17249ca39408c489559999d9e205125e1580550124c8c12249942aadd84da632c5d0a15e04ea69d728a40277563269568884b99444401a967b5019302752384107b5289b0a634ab59ca4651c9876a1cbc829c09488511199a6a61edccc4c1ed6295405900a04924dc099526f01b160dab21eae68e5606f1cea4a704448884ccaf24eb9134a6666610223696f68a802c6051254622960cf4d01696b912ed57878f2cb4f358b13055c12b309212bbd5525dd9989824634d3600b981c292d9c833e155e03b0aa43ce25cbd48a48c22b5414f092442e34444a8d1330f756666660a8aae8ee802c608b05276a2e0538d81298b0d52e28ed5717270d4379585500000011942453b633888c9a9b84aa0d10dd230a9001c4dc849d13ab25c309b5a1c22bd36394a0622226704acecf128c8aaaf4024806906408ea2260b34d8f50d9256d2f4855056b2cf167203a928999c933bbd4b42222030acbac009a02909952402ba9bdd8624c355b154e45cd24b09455d64e064aaa4664d0ced97768888102b14cb803480f12656820aca6d72150658334ecf5736e95025932e73c112aa93324b923c54d49999984088e2e62a2bb00b181c115188ae033cb405aca5bd633cd25c5bca15560dcc5d809249249249620007e10007e04007e02007e01007e00807e08000b9319593334447a7570188a8016045217982930348b75681b259a7ca62b46593cab8672c2a90310003f08003f01003f00803f00403d4aaaa8bc1a2243b64c24c80990290b35c82d1a594ac943d99c3b548a339d3d8d6465244188001f84001f81001f80801f80201ea44444581488915992cd32dce62830c95ec065c905da94d01a2501626a588214e6aca0628c4000fc2000fc0800fc0400fc0200f5282222d128884ab4070640260ec52aa26e216948b738c56b0f50ce64d52971307584d106200076080076040076020076010076008073131b874443336965601aa701402521639a5b043846c281a75b9659782b9843587296ac8a0444469cc9d5328ac80001d561a624d6d12080560c05e40d8ad5a9649dd90eaedc9328c0640992229b964755811110000264732aba9413a810270133752b64578a48606759b84568b79809415555510d8da21cccc0445d98049091e4094c559242825ed8ea2722da9c9262f285cdae16405333236628eeb55406cac04440eae6046d08b6e30c52e16f554c4878a94b0c3690386a372d13893420c007095577753544269641150163059823204177a06a8a19274a9436556248ab816b89801241400e132aaaae893349910666260ce2ace203640c4745060b4a93068c2498f5790ceed97303753873093020a0070933533587769944491510184056a23274035879a61967455b488192b7162cbaa738210500384c1a99b2ca154a220d2b00b382389190209b401e5adb154bc2a5348d142cdc543dc10966222654e53ca9c0911100000a2b8b20db62c85410238cb12b23ac9dc51bc50e1903ad9c38cc54d082401c24cd554e4de622511045580589ca8c0ca50541812a172a62d9c6126d059a1ea4dcae1041200e12e44474c8e9314882a202c0aea7064090520f12c3348e6caa34d1736c96692f85003bd3badac449e6551a20a003289a8b99b280921234814203b9ac54e0b1e25b5d13aacdc518c4de356352092666a65558c28777703444051110369a301b42391c27416a05c7573298b4ca89b46a38b59b2ca8875a0044445248c9911888003169d662cd8812dc8069cc05e1588d2695a624d16ae9588e0620a3253626aa76bb544440178696501940831732b413606a8c4987b52694a5bc7291725ac839216663e5d55caa13c091100009a28b18d33a5844b10628d3141c2a3dd499484381249c28ba4c9082401c25c8894cd1da52505c04c21d4594ca00498de6eea59d162a590629d68d2909e05137304f195196ed268888602226aee666a02a94c84050832e6f400eb4596d0ed96b302d074a53792d9482b645468379b754a827201105ab501389c260439214b08bca5a6734891c92c516672a35ca79210500384bb939aaa34d20a0880a8321bc2993043cadc60dd49a1361324d1459abba53c0924ae8444dce12e24e70155540888c05e805d5a88e51948680ef32452a259ee1d2af260dd189a16d0a70532225587b8a64449198801640437832049285095c93b175168a3971a56b97a6a7286044445a48c9d58108800268e1262d9d15d60804e0c05e690958ec1a8acd6a5a50a99c628181114443336475075a32288890250386a96140218b4379b286a5976c58c54973b725a61902e52ee132aa95dc848880004d1458e1a856de61882d45a888d255e32d06410de2454c31c264877777a9a3938a2841550164174401250953623850774a3cc1cb8265968a92b2b94c4b893692124924904451169a6ce6a2aa0c8e4dd5ddde05aee080588094ee8dc6e1029681f06718d0972da5aa132e58d7211e6b007cc8759262999222211115673b58a0746a82107163433a952947007a85c65b084b42194192166494a309f1f2a64c11110c444d628cc0611d58a89d0668d5c0025ac515a32add72ae0e09b2ea6da803a8479b8933357a5755650b224896846029108bc21a50a8473ac30cb57c96b68498734a694517c1ba00aaa94a52edda1f20c0ccd044515e5110054db249c98c6a90ac002316328ca25d6d9305dee619662e80a877bbc96ca9484883331300651451744650123236952830774ba89440cb7a6c827559bac8169c5aa46a6310b2721a1b0c4a90444400000994e08911d6ade0f169c4120a5e9040d8c632415ad60a5b0ea52da6c290a925ab677c5b964411110000026372225483418a953a810272a84560c6ba719469c7b430c3b596790ba41c9de7162ee999a18d11001624c89ccd62408504d7285901c8f2da9a4172051e14a5ea60eaf2e951da690 []
private def s9 : State := ⟨[2114,1344,800,2561,225,31],(readVec13 [0x90448124051808884422209102880c242111084841414209104481840a20490226403081820c0860226012209084822241110884,0x3041810c04490244121090443021410908442901440a1050425012409103201880c2060a901420a085022809402a00ca02481210,0xd00610]),(selectMasks 0x3dcfc9c3fffdfe5e8a80 initialPairs)⟩
private def t9 := readTree 3 0x805803 []
private def s8 : State := ⟨[1344,800,2561,225,31],(readVec13 [0x842420a0a1048822410a0610288124089900c206083021808c024c024412109044812241110884441214109084442120c1050824,0x1440a1050425012409104841900c40610305480a105042811404a01500650124090848224092028c044422111048814406121088,0xd006103041810c0449024412109044302141090844290]),(selectMasks 0x3dcfe9c3fffdfe7f8a80 initialPairs)⟩
private def t8 := readTree 4 0x41400041200541100d32805803 []
private def s7 : State := ⟨[2082,1344,800,2561,225,31],(readVec13 [0xa01500650124090848224092028c044422111048814406121088842420a0a1048822410a0610288123201820c086022601220908,0x6803081820c08602248122090848221810a08482901440a1050425012409104841900c40610305480a105042811404]),(selectMasks 0x3dcfe943fffdfe5f0a80 initialPairs)⟩
private def t7 := readTree 563 0x484000482005229302000301002914a0500020480148a504800104400a4528440008420052292884000882005229290400090200522924a81000280801489088a1999c2a911153cdaa3c8280a8338d4e09183194c019abe455aa4cc63523da55cc3e33258c2dbe520a6aa6886e444e8cccd14e2102440e34b683284ca6cd10068b73538e07156b394e87360f04d32c1888aaac3b1d19b243a33b009012a3048988429b59a953d435a64e5ba4149d4b63dc23e4d44acc018452222375600008f0aca9072c2688ae64164621021516f3094c4b914f2b6d34b0e8d94d24eb938233237427a526748945681121035104091637317aba98548a6295b62cab47937245816598c62ab89c04444cccdd92549a09d405cc090a546c40da0d82559e522ea9194a5e1a10a5e95e296d2a38488444488892d950e550e01115405c1d5896447018a600ea4e2e971de2ea50f311a2cea68f19d230a7809990002a6543654371981b574a39c92106708a642c8537327b645c576a234b208a05a8c144444ccce611569590a4058c0908dc545c0d4942a9249a2de6e1e9099a126e9d6da1e6a24021112222a4773b935796425553501a8064c59113052ba7269a8469b7c3674398ab1756bca35c48b82a208444888a8d258e54d19ec954d5405e0192d6444814aae9166a31a4d2dde8ee5a33210e9dadd631a32884a4100024080148a000003333765578c476b22222291a3a89421102632309096c758a4bb567c48aa7581b6474b6c5580a01554c4888aa0e25ed999850059014ca19d480b242ace60531dc62b24ed6cde292646dda2916502555222633398698a4444401370231047554202b4538619ca7bbca81769984b5679a8636b2940954c8889d8d9e99e911110066014c590552c814902a8ddae632699c60ede0e996e65d30a16504a4100004a491425891114349999bbbb24383c300a81a0e3d4d90311c9039ad4c6322dd8b22c4d44d2a628b53c265d106222f2aeca66668888456024110c434a27480640c8690af38d56f6d152b92af164c36e96b242a8aaa11123c9999b3343d480a10341bc029b011d5132c95248bdc25b8ac4e0dbe250d424bb4b030d0444466749268ac62ee802e409004eb1264eb12c72c34916f79482ad22d74eb52b6c78872c2211112222537349587c285380186044718612a02bc50ab753a8499a34576b37968c69a35bc4998144444ccce1255d564a8058c099085c5600d48c2ad229e49aa51e1ad624929dda52a2e2846664444222389b893624277301250391c78670a47664ab2519ca3b8958b7a518c378a9125a349a084448889920cd66291a4b1d64059c14d070c6c208e58aea2e9e61159652299edee952685ce24a68520800120400a4484444888a1d124edf15525c95551620069824c54e06f1481ec942a5a1e90f191f2268ea10f1a6dae91e4aa8211122226483358884692c95a016709341a31208239648bc9b6ac4757c59a6b458173a7b5a8b59a129040009020052292540800140400a4484450ccce154888a9e6d51e41405419c85e704c18ca600cd5922ad726631a91eef2a61d1a92c616e8026a62224933338a5b9564014735213096c782306900b51c8a974b671854925b6c8a8c14b5920c445555e58cce591d51e2c04808e5042054194ece156ae9d90a62ae519f08a59ea2d3066a25017a6222233347b3654758455018204302591c3286a59385c9a647a147958676ab1498163b7cb98110b55111149a229aa41b12a9a00cb845c32dd10392c2d4b9e0d25b621b0cbdc8a5a9b60be4b1c4d011100008f4a86ca86e3242478eb0d00420d081676934b8ccaf928648f36c6b556e07101333111144daa9d24bc218221a00c02ae0da5310312cb04964e450bd998ca5c3d4db21bb8dd1c3ce0422244649292e72ecc86c4ceca030a0f282d4251640c694096af39507472f08b6b36ce65102b793824a2100004a8888aaacd214c133333d44d39222200b9811813208e2285acb426549431bd9d493c64652bdb9c4d5b5a5406222266736acf2c953688908aaa02500e4d28ca2206ea79416f12d9654b499048b66ed0529574f33c18888999c12bc24aca2d22222ba809303940a3589c9859c485564392b5b594653ca2d3d9ca3163ccf0022229486eca716950a6ea6aacccc02e532482b0c20c80e0b76f04738af5374906586d57898515677442510800110400a4404444e0ea09991e52b2e6e91d15554048d908d254041cd94329ae2e9d30a72a24acddd892a63161ee722a000000111437554b7c8cb54359629231ab78152a04915690c09674b2a382a37b84667435a6831b809e15959a16311c9526af2e5269240444060ca8dae40585a1c1d42329ce6c9148d29e5ad71ee90c87162e884a1100004a4a2100004a4a4100004919918888b422394234abb30cb4ac801a881464bd19c850c30cbc5c32629525e313d29a5d4e2d625b95c540c080182404440001196cdad20514210cb20a9da72085c0a81905466951da24cdb05ee54edeacea5515ce6060200c120222000086d94f7388b6108702654e4d504221300f68b72b296ec74ec74852b6c86b8b2798ed304a4cba52aa4459b5d1c33331888809291a03b00c8c2db05442a51bc91251de2bd0e3b5cbc51629a4f04282244456ec666736c90e0eaaa12c030a68838b54200c472564f0f72c995308b58acf71372d4f078548000000888a1bb62e3ba1a40aa1acc54918d4316295834d0e38384c2a359e555992a4323ae45b259bc05209482000092146122227a63333999489709755001a53442c5b810062392939a57b648c67a418cb167b58b8ca76ca21dc4488890d0d65a4ea109554060818d91d645700ae8a81206da4f2acc596299721ea26d1ea5029692222354435a64359088501707b36198192062890c2c7c3a1456a456b38984ba57a874b940844448891e20ee26e5e8ccce12508059425584d5c48f081ca42add2256991eaccaa0d92d1ae29ea728833353775b664448ba98b4b14615a5017205328490353074b4c766ab8192c1c2ba8591597a88a469a6a21422000421002914a2100022080148a520800120400a449a584888b270ccce32d21e42d6eac005d4d1b2e11880188e4a8f06d62925dc671a16a56ac5d21c6d6132a0602008120222000086d0f0a86ca8108658654ed59043225410a0a32f28d87757072ce8a8ce276b692ae13042adac4c43a263db53cb3331888809194a03b00a8ac230524a3d5e1941cbd1659655b9ca8b6529a4f000000222286ee888aad90a2a86b315246350e58a56013428c2a130c8f96754e65718caec716d86ad09482904000902005224c88244452f8666719090f210ab80032a68c4eb54800c4725070392d48f762f8d1352b962f4c2f6b744108891113c9a1ad321bc843a00b82a194dc508831448634a9bd3245d2a341be41dba2b5d2dca00000022286f087984e8444450cec6ad6b509744a2063226418132c90f476ce7369146e5122cf3990144250480002528440001292884000129290400012438824444f26666ab72912a0eccc1402ec68a6cb42400c47304b772f148d83738f0950962f99136ae95950008880002b142de31e2282a3c8a3d191db908c53044c864b3ad99240b13aa29d323c235a96404c002220000a8c6ad2e976e0a8e428546d78e4233500b641132eac69710a94c72f46f128d8ea7013025208000240000265650cc910c9d620a045a62de9d21840065031c549cf2e92d4c9a930d58a25894f20e9260747648864955ba932230128556014217a9858700784a136b693c273a9c2b9637a45348a1999ea1e1116d24e888c04a14d8050819e6121811e2944e6e544eadf05e8cae5b094d22848c4446191a28cccda61156488a4d40481dd904ad45a818d40e71d21af2a629ec965209f2152a6ee4e80251a22226b333598574297016037514378a2602390abc16a5739b584a419876b9864c84b9018585cccd08996254a20d5405cc15c5016852e4c218a9259e288ee0a52eae55a92e71ca2e4052080002599994888910e2a8e1d2550844c100648195e862db01caad89132e8e255e4de296f0670d1d47260da80311133334828866626435901750a27409613a93068268584a927bba175957ba4929546b890110888d2552a1111234be3aa999992a28098443d61ca88b0512814dc3aa4e5b4da33c56264359db3a4e3d30c2235546e884d0f284ef2e80260b270b44023314ce17596cf0684aca8f24705136a8756d72419991aaacb45d44ca3b488a34354e00ba811900c31e5a28339cd534c13da530a2b89645d5bd4e22a1d1080000250d508890d5e55dd1c444d61a630e6e9c84080609c21ecd952e6b1ad0d6a5d1968ec590b2868000000553291113257a72c64324698ba791561400451c0c7487236a9ba3927b8c63528a86317961249244cecc4444886a891967110422610035206ac8300d4b6c4905893950e6b72ea394f23746eb793586540212004897888233365245ab2456360163074219c487c803765c9536a127b159b4a21ba56a894ab98e1655526211e8dddcea198c44049894901d80562e1f02e124e895e6ac58cc6a71a520ead4d248311112a224a33337848470883401205572618751a0623909b8475bc4a68c99684baa94b769c39808444488890cd554e9dd2091424051821d8c61e45424960aead90e9e168e2d24daa6f25d9294a602a1112222453444a5636750490a601798b372193b10082472cc564a1397958b6aa65c9b876a53b9c0c44450cd9a219e59ddd55a600514090c855c060c0e1e09aa5d14d528a6eca596ae1a691eae504143466328575b98a7815199012603432a57049506586cac82b3a4718a275c391b298b56b4941422000094a2100004a52080002521100409289613333792222ba44879079015054568ca3823063290ab1c7b649a4b9c1876164a7817b5a4c9a108802048a3a111119c2cbc9c0c009902a183d322d213151dc8c3aa335c28cbd0bc9d34b5c12a45084401024211800028448ae8595c1ce5cc958560e62810c09dab1d2ae454886d91c6d215da52097238711114522467377596aa3220148035461a90170272b6864539cbb859437cb869a3ba58732920581c04445b0888a2ac19c694a4e50ca81a1ce24050c49c332ada1015da695d25ed59116616ea6011111222259856845a976423304503920789b13871c0a2842c9cb54a97664a57c8b54a36b635b79c0c5898ccd55221249955d064c055c09aca12c1a900e15a5669c49a2ce2c69068ae5e6b1cf2250502800102400a4528240008220052294220004210029149608002610002482000602002601002600802610000c42000441002c9111196943254326ab699843cc70985376c017c15ba17b985043ab24063289538b206c42a64985219e304001308001241000301001300401148888d4a9999a2224ac23c3200901b810a28b51a0421e3dd4492b454badb14ab3dc314dc54dbcb1820009840009208001808009804008a44445d48cccd1112a55199980480e40859452cd8190d216e6b09ded624ab2629f16ca19d6a5e58c20003c10003904000c04003c02003c0100362a2aaf1444448888cf066667202604c0906cb4a520a84832f18d577902f52ae35316d952e270d300888b2a3e44d1c3cd99999a2222b3300a8110109a0b1b2031dcae34d3dc45a94e53ca5c3d4bc5d2bc652137628f4ea92b99722444440000a86ec750d6150402f856258d8a2734f0886eb3942734830eaa64930148250880002559e6ad168e55a5b32cccccc0445ddd1c05201c898c5dc40f0f152629592ca16d8a92646ea192096eab26a0424007132aac4652e728cc86888822aa0250ee064c82aa2e8a004e712d97506975363530d34c47117528211003892227a9684984777744145151016305332840264b72a7951a8b69c1cb4a568b598a6879b9c2941422000421002914b040012410003010013008013080006210002208015c8888bb14222199c92b3bb450090229925288b823019e5e2c4d324d33d92c44932dbd5cc3e49cb0904011820009208001808008844444920cccd1d94a99980480d5c90594580e024e1e891662e251ec96b15ae9e61d2ea6304c0003a04000484003482003c20003904000c04003c020038222224486666e8d0a5202406ac4e32a28072126496af914cd2e96b15148c4eb350c9110211001898a5873b366994a844444115701726503264180164809b5b73ac267c2a85b39543781b9789b941282400012942200009275a4429992756784c333308111465ca01430562931ca109483b46a82759b52b78ac6715b3a7a6cb4b92a804445955995260d1d111d6269804c0880c851c5ad9c19266188ee9dd6a0ed62d2a68e166edf2583663a98587aaa63b4440115870194257326413908c03a05ca769b2829b35c71c2b458c1475a9615553dd9443b4b91d9a2a80882332009ac13193a8d34841858241b392cae20cb20cdae44be524954e088801624444514ccdd18a61a1580480cddc92814450e426da51eca2ad61e998922d65968e2a1822223a1111436a6bbb9c00025538675981644a17025721b270bc64a8939ba3468c85693085c93c09e12814000129282400012928440001292580400310800045252080002524884588891cd1129558d9d4114c05c20eb1646d02091c81691af2a4de0e5e29af06ca4d9ed85662727838646463337944455550120237105834a8035754b96b4912a729617b8a8a69b278c64598e09d9d1921888a25295556404c0c85605d19e809482f26f2244daa5d92ae0daa31d0ea2e54a48c0200a12aaa4446690e748706ccc02c408210cab2a4744f862f0959737934290e938cb12e370648f2060100309279b22236444365630839801804416c8b29072460561537a89bb39a1587a589327a1c354579409dc88a54d11564de142e60c06010c5a8dc64189208172d2e468da1171ce9e8a6da1a6d6969a58571b5452236276a97a283a13301840769c3bb5805392bc0261a7cb48531674893a5b4ca1297969a062444590c92adcc99c2ee8c25b16b166e0401451d9009d1daa4c95cea60ad21e984c920f0ee58462224b24e66668d2ef68ccccc6a8a02410a858ca23500780736f3648af5134cb8830d65512f496f674413b9112c9a24429c382ac00c82408b243a8312410439cd30e1da1cd2b59a94bb54b9d5b47094820000931116446b33334698595aaa82a3501207951ba514704350394b9c6482b787c629a5782c628abcc93a0084488a18d125a0dd4261cc05c10d456a44818922c1b292e258dd45a9cd2e6899ea5608ee4028622274435b6a4370a743017053161ba820629820c9b597b14368a469375a5829a74c3b900c445a2da0cccd1a2550a64a64d51540481d51a254469c0f00e6f0a59216ddf21ad288624b2a9ecb14e9044222a92b644448d2ef8ec666e64a8aa026108d366a234124e05396d8a95172f28c795030967514ead994c14b1112a21adb521ac822c00b83c1b0d449031449061a38adc21b4d8b51abdd0ac155ba5c809044511d6a5ea249a1e9ccd5555864058c20880d447150211e2a625e9acc8d6d31b26cd9258a9eee0a883331c46baa1999187497207410265a7563b903c0ca9849a07162b854ab82714b1763521643896124221495a94386acbbb56a616555134017073829652c2608b04c8b31a6879c4c9a138796347cb952b3aa4122114d2494d1999965dddd84404829448c1c61ec1da4da312a6f148e90b24d6ea2d2e61d59258a2229943853a6666538c354611101407512a9012279a6806cbbc3845a75a87b3c49c4a74b98369a1455510659f1a2ee5e9cccd18920a200a4c10870d161a102d4ec1ee85965f0ae605e9a728c562b2699290492496010008955552729783334cb866a06666371901203842a615bc49036065a7b9418a317a9c48c5b9291b4a7c87a2155549ca5d8ccde926681998c640480e10929a5562c0e42ae469da0d9e0529463189c532af21e60464aa4664ef4ef336b12728881002c81024ce90a6166f892b37442ad872f430d88742d653550f3024200489555294672334726b0760160321241ba588703c0957396472a849816a7a6949b598586155549ca5d0e991de2ec199a9040480cd0a5d855424aac1e24ec51e3299e44d161b24aada2e1260311123267a39748ba66607695555012053423c05114829606b78764ba395ac8b4187ca2a9b47c89c14c8954e61a69a5dcde91866a405d0204c9504a5ad41cac1e4ea11526071a18a96e9a4d1ee16583357a59254479a7b694144161550128036328403540a46bc7c1729b85615b2c9a34b6b7a929879a0cd4e55a9161229d9d0505855405c8208ca900d4c26dd726c6d9228946a519da2b24dea5ae32584a1100004a4b0080062100008a520800024a558888d10cced591a542e2060005e1e710a2a4c0208e4f1ad58ec529f0516da6849d5c5a9626b2782782225a3449837850b5960150471318b72a06248094ca45b13683a97566c9293865a76b90154c889cd1dee1266e1e0d00588144a72155d8c826601c6a6f10dad0c5a972a31186d290e4031112972933334446a70a2a63550120564781a519b803404489728b6aca9752b61a5cb92786c39a09555a32e08889111a9012a1084404c0dc56710549d409011a6a2e719ccda1ea6f19eeb20dadd66821112227b33334585497088ba045901763547218910062392b3c6b94a5c7cab58469a182a6cb7859e29d64cdee1aa12651c111045960048c984ca5056280e91402dade25688f105a1b2d5625f2ddae60367533a768a68b79a044411568012423132941580430c5b0958a67b9c6b7895a29ba58c147b3981284400012d52c888e511115376e7286666a32eacccc02480a25860cd0a0912777032b5658f56522eb8f8469367951955829192ab1c444cb1bb3d20b52a80ba048995a012c02c394bc5230e1bdb1d8c2cb15a55d3244dcb00c4c90b64666a9490eeeee282ac0312683058f6cc0c06ef416338b48513448b16cf6c7584a739342492492580400224c445d55ccccd9e5125a488a4d55500482291ac94456814e40e7231dad2a629caf321d8add9322e6ce883111a72b3333444498602834550120586a7c851104a3960449b6582578cb21928b7927b6ab93980c444a6c8cccd1111a5c0a20d154048159dc6a144c150e1812a609edab31a0a6db2172e5e8af12683111868233336489422929355501207b47689511a0832039cb726c4a995486b1897c6a7524b39808445159c88899e5125e4ccc9555004c2169a84d45af00a40a6625dad2b115ceb3205cd1d9322ee705751536564886478914861555013207232a4075b03b8758b46a3951a9472961a34b8469ac9a961ac4615c9999e64cd651d1554658049020cc811459ea02e1a7066de8f0aea0952a2d69ce50ae7268611135266672a839844555a17013405732045172a50b6bacc8b7a392c8297419843b986c8a5961ddde0a28d5552ea6665054185185d1004a018cca141dd532165e6528ed946d2899af2a08728ace58e88492c9944134aabcb41e5b022200882a80d239891b209ac0242d835bdb4d1963d58e264d3c9433d4614f04222666d44508f0ece80ce4aa0260a488722ea340a64e13716c85593156d2ec36b53168d124434421b2aa991335ca8cc00a03b89a1328c41482b015c31ad25d38a4cd3949d25b391c506246894aab112ccd2a32e02c80b06854a06e208ac51739426f652e5794f538d30f1851433c393311aaad451bbc24aa58a333220094821995283b2a032bb554c1589ae0e45d24094e58e543de5109412000094a1100004a4b0080062100008a3111c468433334698a9a522229354501207b561251c8b703a039a79846cb58c46b9a77182a6845c9b3a40a18889510d6da90d6016e805c1e8d852e24818a608311c56d90e6245a8d5e85626dd0eb24031119825a333346989546666354501207748216516a083b039b7b5489a25a67c47152928a4bbc39c08444dacd8888a11e52a60f30999004c17115c7185a1c0b00a66e4e1169e5590eae1c67296ce9ca704422328b4844448d31916a66664a8a0260ef91426a32c12560536f148d96b368d0f58e3476d08b913c333191ba212c3ca13b9ba00982a8948b5b4401d3855cd4bc0a15ada3d11c49ab434a54506222664ad12cf52eaf288aab2d4024810c6408a342860f074f364d14992ae76d04b8d53964f173400003ce2992192bbc8d55088a1e434c5994add08305420c63a12b1a3ce3b291ca5ad580b1501acd09244eb4cc6f6444478c88860e8816c1403130a2724974ac0ec4809638e752b06a2f1596b518c26f9253c1888b4c349999a3395b83b9a00902aa4130ba898541e04954b212c5b4c25bb0bddba54d4480622248a546666889310e0ea6cc0240d1724830c260c870094f45192b792eb6ca34f6b24f59281ba3ab4ca19ab2bbc350c20090120a99050ba2c81bbacb5c1a542a0e134d4634c5d3c3460e68ecb16692aaad11142ea0240462865202eb40b308b6f7068d52d88344c76f316cd5318284400012b2565cb1e28a2e9619998111004415c05d0d44c990666c272d819949ea0f2dce168a7231528c522ca80211134b3522224755499095246013064783b196127a02809ac83475a6a957348b51cbb8a689411cc91199e21e68d995446405941c50ca940e6c121a2d8669e0cad625d2a8a564a95ed2304c08000c0400a4540a000409002914a0900020880148a508800108400a452582000584000520800180800580400580200510800110400b052540800140400a4565c648888e0d15561da0ac04c81196f2a70094ca24dc6b2d159ae1c4d29245aa2dc5acdea116604111796794444333301205532a05110844633a8976cba26798a52b178a967b92689348a10445555da51110cccc048214c84145015250cea31e6ad89e5a0ab2daa5f0ae1861e8d630411116a638a74444555501320652b901176464545ac87b92332a6987bca7832b98397ba490304000b08000a41000301000b0040094a442222444526aa87168705106032e0d4830ec2e41456158734cae92a690d970a72d8a907736c5302088b2ab4ba22219998090441b1082882a4a19d44b3d15abe4c5d3153cc15b0baa1ac40822234cc74f08888aaaa02640cb4432030c8c8a8b254c6f1774f1847370f246e7317491860800161000148200060200160100129111112222777b64cb543233333092a0536a368172017307c8ab9564b495c6a85984bac647c84519c304000b08000a41000301000b00800b0040098a1111133337776b596a472222208230579a260143931717c896ba54548a6bc9b9ac8546648ac259a10445555da51110cccc048214d08414415250cea31e6ad89e5a0ab2daa5f0ae1861ce2041711444a9587697966a3335555718901230752038511404396c7ca8632bb697ca82b5a4c8826b9a9baa61898895914521a1294ccccced2d58ab0085c18c60e6cb2c1f24299d52686c947126a2ad145da5cd6262e984a1100004b33332222112d2be544999999850ce0ab809203c121cdb382631b1628d4dbc0d3c5ae48db9caac4d15c53550a4644aaac6ce94ecc8888e316a037210c6549224aa04c0d262f179427094b94830f6f5872d05300000018b18c5e55c111110c2de4a2b5591bb12084b48384a39dac655d09a2b38c23d2a918d384c0a1100021080148a582000520800180800580400510800110400ac52a04000a02005226222244568f46666c8e100240ac84212a374461270f48d0b72d6e9314a8b4ed317714f2c724208893c93222231b80902a991b4288c0204a63c9342d1dd3193c48bcb5c5434cda4208222266670ac8896d0a026408ae42f226c605414b50ce5376caf951350cb738f36d09142410046080014820006020012131111742a7423333476086401205562718951b03093c6b7428a99a47b586426cbaa849ab392304000a41000301000b0080090aa04000a02005226222244568f46666c8e100240ac856212a34461270f48d0b72d6e9314a8b4ed317714ed1c208893c93222231b80902a9949b428c0204a63c9342d1dd3193c48bd35c5434dc000000062c62b0b4f64444437991286d4e46ea48212d21812d66e90b494366ad0ca431708b50e13025048000252844000128844454955118a21a66cdd8cc31d71ea4068c190ace70441621651ce1ae4aaa1972cdf2d1a9e6ac9d1316a0c10002c20002904000c04002c0100252222224844d4a933656c4c66074e0b09227302052f97788c74b316f44c8b26f8ad150d6e8b2419990aaabb35d3463a0a4b4d4400aa0139902449c2829e555bb0c942344da895b2558b9d23c94c000000eeeb464864ae8c422296f0d318826b44620ee810f484a6d7536ac47298c2a5532d57961303b9bb94442549a22d5014ab40d8d93009032d1a385c3db4205650a2e49b4d1ba930d9648ce1d962a500a1100004b88889c442ca2bba2cc111022d3d00995a33189000d4c394664aa41b3bdcaa561aa4995532ddb4ce082cee8684cb50b342a30c02460ae8654b00ec96995264b18ce2d2af12742c57052f291425028000252504800025250880002524b04000b08000a41000301000b00800b00400a210001caa1a9115ba1b421cb83334b009041b8c30ad014584961cda0d2c2db9e4d23b1d92a4bde36524b1820005840005810005804005802004a4c44655a54ccce1d92ea59c04809e1131d46c0c0e6b09a61d16e55ead85a5f0a1914a8e1a40c10002c20002904000c04002c01002524222445088e714e78466666032a0f4a286c324105612f71528acac8f173478c54d16a96e524608001610001482000602001601001290000555693244325654bc47198a261984107540c737b463289a63821a492539b036b8a2090304000b08000a41000301000b00800b00400989888c3a439999a433b53320090134a9db2890181ce53e425ad4ca3c55a90b3d62423ae5cc80822288eb12e756e6e66aaaac32802c41064586a28810961356e6d138eb518c32f4c92cf56570b34211123a2bb2d329c99999cb08bd2d80bc0318941895a021484bdab0cc554bab45a1a55ac5e53e314f12d02c996b3375764444000086d0e68eb1754e4030f2256b886cb23146b70294cc65082640d2153420998b5526644867804444015816663301a3ab212945963540ca718b6c75236b7c8b2897c7c89a3c35a20cd4e55991612291d05855405c82d84ca100d6726e5855d22ca8aa51e1a269ce29d688e307777b52b899984a8341444016516593330123064a2840793293c791cb4a652618a25bcb8c55c8ba9a67a612844000132ccd4a8454f336e6666660aeb237402480ac2506ad809338c52983156e96ae315366e490f07750b3c29192ab1bc4bd43b20c4d580b20418992a096281583cdb3c52621d0cad42a3154b5dc1460cc4caab06eee8509088232ce026a048264a82cea0d00f39084774d065935746ad523153120282529479b888b5993333007167169555440143ab262830295484790719b8c6a9b5c631cba2761a47cac5a8209125988de20de6654045aa11005941c8ccad41211a12e9948dea2e05e729e6ad5ae8571ce504a0900004ab9112b2859b6a9c88344443557517983301240b5720451a320648c1c8967ba765c28a96b4396a3c78aca60e172d5d4e9e19e511004561c0490a004c9907258c12c165e1aeb21d68e589ed16a44de6a4088872b729aaaab494515061618440125083632750884baaca612bc9374937c64957179265934980cccdc9e4a22629d105540585a110049412a0c9d40e11e0d2c726896d9849f2e6a5d96ae7258e60 []
private def s6 : State := ⟨[2082,1344,800,2561,225,31],(readVec13 [0x92048424112049014602221108882440a203090844421210505082441120850308144091900c1060430113009104842411120888,0x3401840c10604301124091048424110c08504241480a2050828212809204882420c80620308182a405082821408a02500a803280]),(selectMasks 0x3dcfe943fffdfe5f0a80 initialPairs)⟩
private def t6 := readTree 402 0x11100011080148a00698100004a4a0500004a4a0900004a4a1100004a4a2100004a49482000094924a8100004920a39999c2a91114c4caa40280a8320dcd1a103194a04ba8bc352de348d3a45c65bd353e5c2e59cf06222eaaf2666688893300240cce420a2808a7326868d6f054b94e2d0b12c556f53705507201888d2acb9999a2223c9009033094828a0229c59a1a45cb3d29353c4d963b42bc4d95559c806222ceacf26666888853402410ac528a228167806878f6d250b4d4f0b25712eb44cf53747242a8aaa11123c9999b3343dc80a10341bd82e4011b5132b95248bdc22c0d5ce0cbd25dd424bacb022226666eee96b0ace44444402e60a8144c22470e648f912cb496b316c9951536ad2914ec6b33001999800032c252b4bc81111110e48d3b46109a0905981cadb6423d4c2d5bb2543aa5da3642b384e04222444468e8895130f44aaaaa02ec10678b222c048a856156c7590f2292eb94f12d6ed35673053823b3a2221111b49b444121a99980928318e1c3cd3a041240130a9d65cbc8b5ad665bc5d4892c4a4e042224844c6728f2ce6904eeb0e030a08c78f222d4410874076ad34718af6d285150eb734f6b3853824a4100004a211112222333567a967a444444013806931450102c2b49368abc5978796abc5b6785a57ab937829c154d44888a0ea5da999a4500610144ca99d40b1829ce26932d50df2e2626d8dec69a1310a402555222633389689a4444401370213104754202b453ba18c7698a4b56689a7b79a8638b290084448888cce59d59d1111004e0184ea5145080a900da2af255ede5aa315962561e68e1ca4025352222839967967a4444018405a31241502a54b0a73891ba6b936c58769783b674c972901249226449222265b3333ac7c450b1a101503416c17840623920c3b596a74b885179a9a785c79b8564829e104445a18ea25111155564c04c81a1c854054192d9152ecaa324dea18a7325eace1e68c92406179222244458b48743333012305150738a3242a4941965b87a61893767b59889c7a6a569009d144888a116664d288ccc4c0581a5d62cc1c14a68b2a8632d15a92e0dd169b2d84e1d1e4a502111222236453659684255550187096341571902ab82b0a5318ac4657cba49378786a43692940a0448888ea91521a9a095654065c1950c55040c925cae2a9ce05a6e1d94e59d32e68e15aca5021182222366454998692959901670414379a10824962986cb5a8673c7b53aab83c5ca75b4294129040001292482222848924666f64b32b09104030c0a4630f4320870e7214d5258b6f924aed48a6f4d6d7916a9381888b4ab39999a222110090440b94a28a029901a1d4634dbd2b53c64adbc34e351559c5082222e66733088890aed4c02640eb042c02a069299272c4f1586af14b8c5730f74cac569200a0891914a51acbb9aaa2a80b101a4c0ac0812b1505dd49b3a413a289c31d4b5bb5a3d3c4804222244446f0e68b060a6eaa030156e8c2a820c4f20515278b08d0af2c769396874d4af72528108899111bd23aa32b492aaa80d4049a18aa0d410639485459a3b512b8cc34c33da32d9b494a042224444e7148f08e6c54aaa02ca16e862a832055165214d2f67908f0696d5316accea71252824a4100004a52222348b248a6444eb0d770d110ae0280672431942c1256057852b4f868c6c8b592e8b0f956ec91574424441111199a5bab2198b330099020d0132c394436598c4a3b52ce50aa5ba5bacd3e549abc90422224444e72c96728e4aa6aa02e0c87522a020a51857496f52c70ec6b095913968cd06f5692c1430911142c999bad23a84c5080c81a092653b0311cb051cad43b24d9ad3c35a2c63b8e42ddcb042224a44c94e72ed286cb0cae030a06e48312374418694178acf4913388d664f50b94f30d672c134c9111352199baaaa3840d380c0198924bac8311ce02ac0a33c2d4de50b243b2545e5d3b64b110904d2ed72666a8e494acaaae2e331002c068240b8310a07996b5724d9694ee28b069356c56e4d52745502462222666aab2d12c888eb71728eecf1402a40c64178e23660ab486b04d38975484d2f18f59135178588d5018888999c12bc24aca2d22222ba809303a140a358c9859c485564392b5b594653cad59ca314b9cd046686ced4f64450c8f708b4ab122202a130e6d8a0274c4a07056e35396a892ed5178284d78e93513c33088a22c3ab1c4e453d19b99a4aa0ac0090123151820c625d01d358dc4e3a92c3e59b4dac4bd4b9de5254092492462222466650cc90d518f3668888813002ea1244c8b222146d676f570558ea7708d38ad18f74e50b99274c128b1111199bce3dc3514cb200c2028c1e4bd5a990515818d2be42320cab3bb622c43db5214a11111088e54cf2733694626662ce02a40944b27610092f9182556ec6a2c7752ce98b6eb424c92d34000000888bb2b666241da0a2122c5c950d4139e21c82c8e58184abb425a3129d52c3b1d93b22b404f06222246664ecc8e8cf5506888810e036a1044c28b021869475356e4d8b26cf3718acf317256b5073c2462222444932e66668d2ed4b30aa0802ea108e62ac4218470759357098eacb516c96ed314c9356573c108891112541ad349a592aa80c38309d25a98b490614853d2341dcbb2ca5c3a9e3d5c24c704ccc444510a8a7368b20eea02e07428430f2c0c51218d1563388a6774eb32b66e890ed51c299112aa9bba43b43a5a22208ca80cd041993a0892e2831303d1e3a2b558a4dcc5634b3d9d3414d0000002228d0c50f976884444b718d2a874e46f24a21943281813068b6cf50c4f971483476b0cce13c19a99babb44a2c2454b25220b2a80b90289942101a83db363b0e524495a44be534c52e0d23cd9cd09422000094a0446e0e21ce888a9926de81959988d0e56405c088df190c6416098323165daf292e8d31e1695246e5296a62b821111222254747439738923333b9701860a384136c1b02492a09a759c86b6547acb8756c835c5a29e10911118889aba32aa3653d8a1a24bb015c0325a92439480ad0d05629a3448c52b4b9db9e4d4e1dbb5004222444508ce72ec86c54aa030a06e7282b630a4165414d26f4970f48d0736d35922caf1c291913aab9cb44b549d623208ab480ba040995a509422859586563b29c5c8d62b4c6535cbd24c14e0666a6f0aed2889173328e28c2c2a02e41506529606a10929912c25156b838d6f44ab4d7928d747382508800025288400012422224444a908b749170b8466666e932e038c128b06d222e64124614cea9513794916acf516cf8f47972554108889111233b241b4c5491999db400ba8522389ad0de1051604aca363dc1b4a2e4bc2d5c1b4e514f0422224444695472b4f2f8a4aaaa08f202d00e6742b002d646e5994987530d7748ed9130f296cd68b344291b92aab1bc5245d3b222208bd80b4841992a0895ca831605563439cdb9dc22c3d5b14a0e4c14d0a4464aab0c6cf4ce87088888c2f0a03120ec6528364b6a085814f50c273826cf1356690b35794e53c2492492491088891111c2199a5dc35511a2205380b283cb622808dc11d515cbd1a634da3cc62ac63b54b45ae451521222244448c6ac70cea84aaa03440e6696b02340536e5752c870f572f0ca8d0b306d492d7324143b111145199cba22b845200a8198b0bdcb10311ce0262e45324da0bc2d4d5c2bad3b1a5c90aaab4c912d0eeef1130d626888802464a2411608b78ef40f38c36474696d595126d834d936a6934108889111222d34dd34da1199823400b985aab89b408192e215a4d641b23d45e5cb3c552cb23cc14f042222444492b108d796ac46660ece0326108b226ae2065148575148d6b2f8f4d275396acc8f57053c2211116a4a94222249865b53333254501307b66a130518ca25029cb794c6a84578b39487ba78649cba018444d4ce1d189e612a0e1c04c091499470065cda82eae8a1e515a125d4ede0926461aa303111179a553334a786b666b755301202744286bb11503b0345a8679397a865a978c25a9c483499a0c44458d1a24e5195d569916222ce404809509f2ae04602542966cd91cb2a5ea2da2cf0d31a9e5727861111557223667858398445756b012406832c49011056993826b87a3494ca7b2a397cbbc5abac9a0c4444c8ce9a71d91ed55915571e122518068812cc856406500f14d6daa72de091e9a99e3261ee9a6e0e98495088b5539259c445bb322021982a83880a1439b141ca8d02d4203dbe25b1cc12cde1be4a8934dd4e2d104223444448a6888cac72a0920ee0330f6c744386e2104920ccb4996712f0b4d6b6f91342a772c30888b31ac2241bc2ba245300a90319a93a10088324a55429db254bc2944d3d9c53ccbb470a24aa670d4889052ecc833002c6102a64e920b0068c91536c34ea54e57390f73728d5851c24884444888920d154d3222490cc1e69c06180d162cd40469c960ae5e50ed9699d0f26632d9dab25a8a804222224444b28ab2874d72466e810c406ecb427002e04a657574a90d2f28774f1358c8d092f2818889199a514bb49251a80c2830b94a02b8b29859d5d4a3193c144b22d4594bc534206222266cae8af24a9288ae02d0084c6529002206f4f754b2c86b256914eb0d2d4b2e471818933199aaa44214b2aba0c980ab810b5942583501c29cacd389345a515cbc5d1cd239e44809412000094a1100004a4a2100004a4a4100004a4422224444e8866f2d6e9564686602b00cea2720392046d44d4d0f4a936f6994b12d7190af3697053c000011112a30da0bdaa1bc9945320cdb88101303acc1ad0a33b2a09bc531add1bac2640470aaaaa4444c6e8f26924cee802c409706ae2a2104f45552d18697746308d338d5914d3728b2410889911251cc34c1ba12aa80ba81b3a02c88b51059a52543b49958d43ab44adcb4523c5949000002222867550af978286f2483506b78e4130c32ac2b34a84e70c4e6d1698ce96a4e010d24211111254423366b8882297a43407506a7581a041c460b88b623a9549237b5acc9a36723b9cb1981999ea1e1116d24e888c04a15cd805081a6121811e2944e6e544eadf1e8ae5b094d2183111155592433334698846666354501207a68216b51a05340394b72498ac9867cba7b2798c2b9c39e0c4446929610cccd2259a688a4d5140481e91a048145e28ec0e731e115ae6d923269edf0958b258e784422234954a844448d3130a66664a8a0260eed14278a2c14560532f0a9936d368d0f596f876d08b91403088b999bc21343ca151940098293a328900cc1b585d4d2bc621b5b43c922d4a920d35c604222250e8a54ae888d28ed33170a02606ce47957222815204936a8f4d070b64cf0d8b0eb974ac938108889323b13bb22ad2bb2ccc5c200981a311e05488823cd5ac5abb5461c4b22d955d644d93a2bce09248c4444955c90cccd2d62d02664d1680481ab208661c68194ec2719c9162ae521f1a9a5edd49232ce78311118947293333674a206634012055682716a510b83a09c9265a4498b6747cba749289b3920c4445d111e8cccd1d8a4198d0048155a09c5a544290e4272add30a25ea2f189d6eda2a60e484222224444a8f54b36ae6c4a60810640eace3530821254c2d56cb30f47691872f68706b368d2838889199a312bc49531a80b1812d13a02d0c4985a5631a4495bbb2a5444a348b2dc20ac442a6ad0889156d02833602e6042a650920560a8e9966d08b3712d4e752f2f750cd451c28a9ab319423ba4c448a0d3809301a29942382b833db5d54921c2b8c514a1cd14c0bb5ac70a1100004a51080002486e44888a10cccdd5521419141e800518dc6e4d6a848188e4163159e92e4652de1b271d322d61f27831111684a623333476290773401205b7826179510c83909ca564b289427ba5465ba8479b3922144448888d10e214e51648e415805c814dd286698418a2ca7224d451dae10dd72af299e9a5a5831622333554884696674183015704165294802a0386b95ba71892c3b6489ab579ab73c28e12814000129282400012928440001292c10004c20004904000c04004c02004c01004c20001884000822222b18444508cee7169176e026048a056a22c52170728cb36e754f086b2d26c94f94ed0aec93060800261000260400260100260080229111195744443333573876a0120489021a51943063438a97b52675689ab786526297bacb690304001308001241000301001300801148888a93a2221999d4b3333009024a810b289a3031a1bc2cd615c513cade4dc153c33ad49c81840007820007208001808007804007802006c444455d8cccd921c89a121880480d142c61468c82e0e51edb225719d2a56dda50aa49d96aa48222254697893a8a4333334446867025011901a3422b307cb98659acb784356a5617a8678b4578c9c0684dea591da6e646c8888800010d9d4f214482a0805cac5256d0e1a729cee9061da6f0190e9e25828089394ba523623a5a22522111133308407360492193c10ca6ba78b95645862a74c8a39b517257cb9c1ce1c9a92a2922eec9051100594c560ccc04a421d4a501e0eacf1e870929a5458d1f1b2256d66cb1aada984a1100004aa9447c06b7bc9395a22222000014361458b9c3a820171b20c5c4b7a96533469587a0276653ac8980a0308000e41000301000f00400d0888892d4222999b94d32c009023a9918db882601e532143daccd2b593c3cb1a42cd34c5084800e258d9aa0a69d110cd1d5055d404826440cad21aa8d51b062a714aea0d9d4ad1d45ca2a6e2384220071266c6f130ed0f3332b08a2a202484ce0658807746b752a2f148d6350eca854d6a3314d791c3cccd45ba443a54d5220a2028b1a8c199809902bb14a04c1c55e3d28e3cdc30e125ab435d12e1da652b5309248d112ace088d99b26e56649844520e100541f299c245210a691aede8d7098c6096d725e0ce1ee9709a88111165546547b377444758986013022403214a16670c7998623ba7584b96593883b5a9b7a920e624a0d68ded9e11100459804916cd8c9d06594026c2548ede2905ca2962a49a98521e63811110622226535b63a5000ccc367a9825a748250179211706b4359396b8036549ba8396414096212a8acddde12e689454185185d10049424d8ca1429d1eeb1daca24de8652b16e6104ec95a722601111b623332645bb462000b439a7198a427c81201793b07348b2653aa56049a648590596583961282400012ad9a6d5d171d2262591d1140446a9ea8cc048c9c40a505a8d59b02b1ade0965e152e6b322ce0e572ee32988a639a85987b363444011587012425173264169900cb053986ba789a735625ca413b97ba901d10c995555e4ce66456185186910048221c0cae612916526d849ceeb0daaf1f2c9868c9add72603777b235b835aa9a565416a16b4401208940327597b4bacac16b32798612539ba1c264856897981249249249258080022524622244f52666694d338cacaaaa04802ea05096a42214478794d0ed8973153056af52c8f70f28d7967442aaa91119a3b53b21993bd3a00990248c63aadd101994818c4de25334ad533c25cc0d65b23ca0532444ca688ef070a1502e02a08e26d95320c49160e59096346acb452d6ae68630cb48f720133111439aa4d59ac8443c80b822098dcb5031449061d250cb9adb55ab92bda1cac3b659480622284a846666f2c8ed2eeee6aaa80241108c58ea336078072d528f58a314e5744d1736a92d51673c2311194584333349689a22222a3545012077861c2518b036039b875c4b9a67c259467ba6584acab39e09a488ad4d51aacdc1dd6005c1104d865e418a24830ed285a0d6695ca96d0da95e2e0a28311152ab233334879598889835455012065847c8516703b039ab2674c5a91829c79274b6a6c2bc39e11088ba22c911124b3e529999992a2a8098443b589a8c8213014bac4ba65d3640d1a54b45e353cae65004d24450e8a6d568b2114e02e06628c33520c51241890762ce8b3750ae4af668cb4f171404cca93522161dd393c4432b328c80bc22189d434cb02384e5bab0d4129b414955abe65d092a1dce084448a90af50e77136666676a22b48032c0f024c6248094785612b70e32d46e96eb8d292d156b0e5401c44135d119b5aa2adadaacb8b9d1400d03ce2202bc5381acc5b618db495260b413d29910a5b644a500aa4a8924f4ce8d312e66682836d4030608a24062b58812a770f752f904cd4478b24d71512358c938033b2aa9922392be4410225a02889bbb999809cd43094a0b39daa4043161d8d3d2db4e463cdd5cd216642d5092d9162c5a19a9a539340333331888a2a2100c01ac8c6309203e1b0353ad5a394c4dd13a65d1dcbd464d65414eb266f70d509328e088822cb002464d4265282b00748a016d6f12b44d96b88d0b12f96ed72800004e361199235b5add88a838cc1990d245883ab9d03921e3124c52cb035242cc30ce104809252aab48f8d33327491106626602eca2ec038414645260b4b6931170c2f8694d6f58ca9718ece965891348222325557786394a98b756660410175036423c6b20a56c5a97ab94183c719b82a34881947b8941d55dc998d10a8d481a40581104cdc565421d182619304a0ee8aa559ee24a2896a0853225537849a8973444815a50176089132b412565072b0743a165982a4b84baa69b37698900cd5e9649511e6dee505105855404a00dd8ca100d4291931f070a6e15ad2296b25adea4a60e503353957a4854baa747416155017206813294035098a5b8a12746b856c4723296b8a97a6390125233255267777acb9aa4444471913b653016809212a41353b50a3c07b82ac96569485386bc9a8416c97a618999554e5e10a61e51250459804d40904c95059a9425a42ae60b1e8e8d1aa60dedd06deca48523255638889693767a416a980174095132b402805862978a461c37b967a523b4aba1459292124926779424566268bb955533a3044415917015308612b34770a46567bc3b8a9c9ac82785c2a91a9273c84a4184455e0999aa5494d21155de806101668c8500682d8d8ee532895e471ac8de29e0ae524da4855715365648684789148615550132081232a407503ba958b69a4727638a46935ba4697c8b92198cd649a1e61e54e11555dc04901584c8214dea42d8e6d28496ea24c9849d2b1e85252238355a333661116b977b078942245548027014cb1360255453170cca2689482c576ba898a96b79439c1554e20d199866a1e441e508915551009c1a4844d809552a1b02eeca4dd22ae5cd32ddce28726a27006664759222295a489088271966330143275154b81663602909a8bc14375a8cbc9a7b4c8b5a379a124924884451f1248889e612554ccce895552e004c1a12df0d446e80940a56191f26adaa0da61f2a711daea0a9031112b87b3333444429079934550120557a26195104639a044c678b29a71568b6a2c897bbc3960844551a10888925a1718cccc9515404c1de2ae44d462c0a80a71b212d6a5c70dd1a72aa611aee68311133528697a69577445556a012408963204511430b8caba57836825b786a426a9c72a93920c444cc95a25a9e5d5e5115565ac04902298c8114450c1e0e966c9a293209721ed9aa72ca9ce580000754523325479ca5c111a08698bb21243910087318c73a642593c56b0654a97263a7c49210c9d252299a1b229dca5954044e28cc06542d0509d40a8f119db3160c6e6e68daa16de1eb0a72da784a1a20a4d949ddcd68a98111004415540651c8c4c990614165e81721d8e4aeae11ab2d64eadb1ef27043224439987ab733551a9016508714320512654032b793a14692a5986ac67ab9784861048d11a1625628cd94624059c145d0cb140e4124d2eee9861ca6169a09aa691de8a18565668892ceeeed310ccaaaaf439126028a187084ca173808ecb2f562506d385462d0595463378f38209922333c43d49b32a8c480b2848ba195a81c824345b4548e195d14ac4a3d13abda44092493444922293333e5492a999982258ad48c80a98438931a4485232c5e654abe135bda41d5d4a8d4db963b530aea2a6cca90d0910290c2af602640a2465280f807714f174d26a8ac946f34e4f48d37713203530cac93b42ada9d2222b8c5b0092034c195201b04c64ba945d389b64ba52da15b8951e5aca0222320e46648eab4e4000d270d31604aa824026f06b18f548e4d2776934240d726af58812044444914babbd5d99d20a830a30ba20099032b9942843a5939e5d8ca5e2b562cc54b209e4d2cb44e0f768444d4ee750b110132a14208ca8c02c46f82651236e164f019086d42af937895128c8b476b933c227665547322249a684089011027b30185331a456816b075260ccac7423b979c86bba971b94c9a9a105d0cd09991555d614698048c1c590ca601d80d9616eb086dd2651e26a0aa0a5d6218 []
private def s5 : State := ⟨[2082,1344,800,2561,225,31],(readVec13 [0x902480a30111088444122051018484222109082828412208904281840a2048c806083021808980488242120889044422110a0848,0x302180892048824212088604282120a40510284141094049024412106403101840c15202841410a0450128054019404902421208,0x1a00c20608]),(selectMasks 0x3dcfe943fffdfe5f0a80 initialPairs)⟩
private def t5 := readTree 410 0x21200021100291400d242000094c080002528140001292824000129422000094924220018840002292904000129246eaa2666f368897930aec0cecc02c04a52c94a7606908179702e52ad571382f443528704314ceb19402332bcbc422211292cb00981a90b5bb1240230412450bc29cdabd0e4d99e28a34c53c93c70e2222ee652c888a4b4ca602608a4b40c2430e920ea9578514d266d24b570ed3077314e6d72430bc91122241c24b41989998092832861c5219395c4238b64dad2b89db54b3dd4954a0c3cae4b022222444eeeb48b6e488886810520a6f88c228048c34ed3174b86b135966d1584b726d0f56a7301333111199ac3d4ad191a222009a02b8e24334c90529501d8cbe2c532bda440d964bd409cd3c4c08e3288844aa6ae652f0866266034c0e5187124608b129744c36f5390ac26f512a8d77582c4ecb34408891b11bdaa39dad2211a20093044cd22889bc062db8543123dd4b21d4ac5e39932b2515cc4c082222a6ea728926cf152cccccc8a6aa0240490e2c0a2c0e9538f1452a7196ea6d7597358855786519094c2411115359387493b69788666366aa85012027b9160a1505487864924b8a73c593b62ca8c52ba93c4c74a60da20ccdaad11e655d815a9c05409c8c6152280d210272c859e56a2dab05d48699251a25ee4840000022286f1287964f2444444830cad4b519864a202a296e18132c90f476d66e93154f6682c47370148109991135baa2c4cba0225a00b82c18b2a499012c5049e4d0c1bdb40dd323abce155b214549092904000128f0714ccee21112a6ed5e026c664006091c8d659f000d218eea206ea55d8a8659f151da94f294588a801111122277758a5872444430642083170461a92041c7b98c65a36593b8ca8a69255397a459208444888ddd1622121421518058250ecc6304809e08225ea56dd18d6c592b125949da8d6ea4827782223955a59c38472ca1101606433451071025982b7cab418693689a54cb5276983b7ab940da84ccd95511e215d811ad005409c8e61246c0d2142294859e56a2da885e71f2e98e11ade484922244956767ca6a56963355582b8702130731c38527440a4bc0a2697183b95b684b7a9188165b9abca61266111645476385a77a33b3344541a0120265273941c403903a8a1a587c9bbc45a8696798b2873c9c5a200444688c8d24aaee19989a11404dd514e459e0402581aecde6922c956ca91ce11b2a709ea2e58555557a26932628679424461110140336859481510340567cab29c74837a289b6b9827a17a9b98124944444625aaacccd2633b99899980bb2880a9051149b84542a4b9dc28de51b3a0b1dd63d24b5b1625aa4e540622224664f2ccf50f31468888152024a1084e28c026a6d736d50e5538a6ae991730792ae54d70d382088892213b3353c5441999983c00928439309ac8c82341da55613a2cddb9d64ab41264d5adc3cd06262246556ee6e8b30b40aaeac8cc0240c68462b0c2e04ea15193949166cd703294ea57369395133c299112a9bba3d43c5222240a8b80b484199520d93da831603b9d22dcd245b34c2dd0b39d4cc14c066a66cb52f0b134ee94e82c2aa02e41086529606a6d6eb9722551728a30958ccf3058348d04d302508800025248440031080004529040001242222444e6aa86b87296488688e034c131228d0344e416981566eb2d50ca7308f6b664b06f4d92b3c14c41114aaa2d523385db380b01a1c8ad8c15812c05429c4e2a3b3d4b21a3d16318bda3e480444430832d2d752d6666660e8a04a8306e44750183014ac2e9370f7342ca8c6f69566cb120000000889b46652c1bc0a992b33490dd39ba62a30348d40404c5193daa133add4210d91aa65384d04222244528e8e70f69046666d0e032a1169226ac25441876157530e8acac8f5136f464c6b590d3410888cabcc59113a2a2d3b333442280981a3158b040903954365d2cba5e19dc24ad3a4bace2c1dd4f10aaa48c9426e7252e6866231580a8c114c526e2b8b00234176c8712e475290e3652ac54e8f3730000001898c353c133911139a9ca2da53934212884824b9e04dc1bab0d1e0c5d4b42e5b10dd3c4c0a1100004a490880062100008a311113235277a47a989b34444407501860952c465114034c398a9257a86bb72a96836723bc8c5ba92a209868888cd5516d21d8ad85005e410de31268c809614ece85ad271d5851ea61689a305a7164800000111276c547226214244978931ba8763543909b1560209ab238c454768ca86a5b1542ac809a084444888e5e18ed911ec90d1269805d4229e051684a4833102b24e116d94e5a9e2df0c98e6ee0e7040000022264eaaa46d0e62a64b29128f7504ed8a920342a602128c65197514468f8d6ed902d457138008880021b2d4b39a48421c5e153892dd4108302c1a0cbca359e54b1d213ab3a829b4bc60a4644aac6ef4e97088888302d402d210664e830544a08b61434ce7137268ad92f8d4b34ecb17302492492422001129244222244466ed0ad30e6648888002680eab0920225254669674d196eb374d08f6f2c50cb1374ecb3828888a92a23d43ca1999980a183b2949c08a82c4d23154dbe419345243de2954e1233b54706e306673288ed2ace030c02a04c544f8967606908193148b6e2af2d162d468b122f52d91c0000088ab1aa9bc3b58aa3c90a53a1e5b984840adb2cc9329bd24513c35b0855211e4042c807110666ac896ceeac0b6e02a04e443169076069140ed2ca42f7434d2b883347928cacf91c330b32a9cba225d293cc41923ab809822930e403b582a4cb55bcc55940c93e5bad1a51965c152cd0222224664a88af57352a648816cc0c460f10f28cc2206942915864f16b2af4538b8695136a4b3938000003992d8889aa3a2454a0911434c62539b489005c0a043dd5a9b3ce61a94d2b2389932de20cd0c42cd1064e888b6af6f404e73333202608a4d18152ccb09940b22e5476d9236ae48f027566e550b3c19918aab353ccc3b320a4abac400b20149952401c1ae335cb255bac0955c22bc09558bca1e494c0000012326464a8f55244222ac70d3184ae944c207707410e8af24967882a592c68f56ac376e13019919b134ac5d5b4c4d222200cadbda80aa0139932409d9ab04a650cbe45d158e2c2b15660cbd453b51091c99141c2ab9bcdb12ca22200b28dd00aa01b11ba5c154043a9628e349955a0db53e53c6535cacbe5008c44286d1135174c2a2f0026a04a6854ae05169353702d5268d3036f4e72e788cad651419a19ca143b3cc440a88b80928229a142b81b54b41dd8d93a52b0a495d455bd44b3b1c50eeecf4a74c88910ad30a28803302eec02640a4654992ee80a90f123256ac7837952d8ca750757971944250480002528440001292422001884000229482000094998599e4c891121d72a2d544d404c11492140999c2532e70a71ec6a0e985d60ee28d5ce4aeb2a6681111222633785856434401240732084511a2764b979638ba5a6375498769898a3655ab8c09e858889d2e559d0a6d8c060c24d50256a8a0811a051ee196ac5255cd8724b19469dcee38000011146ba262b2614379317a5825a720099145b02967438b5a463280561783a674c848e000004450cd9d62ed050de490681d6f1c824e066d8566950a0dd8a0d9e931a0ad590c21638666665524833397548701293518012035474a9b866053a6058174928ba1a792bca98c2417ab759a08444488a5115529ae248ccc1920064c20d5c4d4053095a49aa9e52e15a192a6f1df0a1ae8ee16684a4100004b30b344a4119992acd3daa921b80a01a94b6283b4049e5b2d8bc14d265590a3c33c0e42495d54c08222888ae6ad5070a0a602e04c48c421228e931817530ad46e4ae2c72d52b470eb31102088a221aa9b4429b21a80b81413c90d00a025b59c4c51b3acdb5acd1b9355a38cac44082222894ad0cf50f26c6aaaed402460e684070a34280b394b134cf856d6f092f256c51347729301111119cac22d4cc4b3248d0d9009b0231ae3401129a3c14d0d4aa45bd8ad4e3c3de20b9b3a54c084aaa4884ecd0f51536666602350eeb6032614e84c622af808d494f164e8b3875633138c72d057990b482844000129211000c4200011411112442338368a76a4535062017906579c582112043b35ab42679c8a938c6759a427b5a86398104444888e5111d555819518048214c8dc42a0524918171a4ded6a2e4e1a9ea52e69e94e38000005b2531113266b39561327498a6cb807614059217077a4536892c8324a5986214593c9215549598cddd24a685045c04d80914c991c15e19cd68c6e90a6306e519e0ade62ae3162849249249249211000894924e2224c488886574b52664666003300f0a26c2e60e9498b731646cb352436ed4978caad45319093460200309011100465a452602222792385b9ba217110720876849b53a56034136845093468a45a8a0ddccd6911a259d425a18054098845d9d2c0d2281b251699c948dee0ea2550a28566d323039713395448b25550a251a0150672463a77a034540bb82b9a1786387285c93491286acb2900c44cda11564a11d80988805815c91c486240d5cc292961a491ee48618e0ed6a62d92dea3831133794566647606755017025242a511b03588066bb97854a239a7b849a37c8c64ca98c192c585d48951e161c0888820ccc0ea6a124548ec818a2c21b2cd2b1e9d6c51d71a45055e5a612686166121a555ab797a8884350922904830b371a82620c5b65c7ab41a6739b9264b79853248a159c9c0d151c9e4cce1d5e6e2aa8a19c59804819504ee991d40f00df2459ed660924aea3149a4a862e2d2700000a45c2332547a797577111118698ba5223710098378c70c47526a39659b04b643a21649a319a01d0dcdd199aae6d11088889a222040495a704c0a022e5911ef224de8572d72688dd268da8c5e15678477445264868875666355594414012307312b65748807748059ba634862c9aa219bc1a95b239a9a1dd452521e62eed60888880000591cd9329c42a0805eec8ccad4c5921726d89c5a165291aa25670278687144966927559222200001467384ca015a82017b0633c2531a485b974a97b169784ac5269b09a15a196ae1ded2ae250d11d00444d5554cc04c82588a901944d5e171ad066b0e12e5aa629cf1ead0a2e5a984928779aa448883a959733133301654160142062529307a34a897c841b235c69bc676ba85c5c97b476ba01094a6269112159581a59904404c0d4849ed84901d1826329a62d5cde6ace9611e18e96ca4021112249344b65366034aa086501a788572b1a81402460c36964b537a918579624bcb5973594154a1a89e11212665d0455d4058c10c4ca245569810902eea45d9da958aa2ddce0a5692e38552566a878944446441175a01630731328415a9904240a7c382ab978b25296788a1697b8e1248c88d2d6f0a72af760aa6a022208868034510644ca2882151616f716c74f9352b8c6393472b84f2ed441aa99b339c3932b2208cab80b203a1195a0ad44032d031bc0cd4b9da28c944492d33d5c61105466eeaea8e9282882e2aa026c16ca654930ae615080e252b68d56731850b0ce538d79200888d2d9192b535b1004e2b84c192c423900adc9b8b9bb1a94c260aa34d02136305520c609244b3354a656474f0ce0c2cc4310626028090aeb6d12741452153832a770ce96ad2546e5696ce8f193c2bc2bab92221d331301b9a088090241b12e18c0c82305b55cb9e542c5192c933a0cbdd4c48069684b16466ccc4eeceee032202ea0483490e28c0c6e6c78b71865357350485750b3302b5242b32a99bac391b43a08aca809a03a119020b2d4834d418dc3a2d39c34cb942d0c95355c60c44c6a6eecf313088e822ccc026a0482650824d4a10d214b86f35714e8d4f06b3283730520249a1e554d998c9e5ddd12d015544e5858cc06d020849d16994159e18f1232a6e4ae32b0de2a46e4a928b298211189c222643b397b4b000156247598aa6039cb0127172b1765864a05c318c4529453698a309821488e6e22966dddd11018558615404d021848e500a094e1dedd1966e9a7090ede94728e59eae6042885964447655a6777461899980130352132071894804689b62b15756a3b2a65b4c9a7bba296124422544b9365394f4cc688886b0aa6ee2e6602c81512408a2ea6e0cd79918b3744d70a92d447636f391519543b3119ad3bbd4c4cca0a200ab0ab2809a0314193a0335c1bca4c8ae455d1630d59aba9455e4dbcd0911a9b3b29114bd44aa222008abad00b20418996201d15d14a5cbd34dc2e3b642c0bcdd63b461cc086448730936c72ea22c02ea10c28652a04c550e96ca730f586a5356e2ed52b509043a3ba1144293330a88a80c98429a195303b95c32590ba2c9d5954bcd435324ac5c1066e754cf2ccb892aa08aa02208cc80305084264ea26d414ca18c964b92f156f30e8753363136f3424913b9592b31544dc539a2202d2a98ccc99809a032893a03cd9cb5365c0cdd4612dc123e64b2450e39e32d304244e82628eb2aaa000ce50d318e0c286a0454e6b30f2c4833476e836546c960a7574118019d4339112bba2202a9459c0b9980a314a8a362c9b818121bbd60ac5c2cbdd5e548d5e3454dcc099ddda68a2a7288cc11540441199004d60944c9d45da41a0c2e920e7096d29daf05a26af1249e603333776897b4415115014209524328603739a46cb1a7986255b86a7984b6558a801333344c1555a3bbb82280882332009c9a29193a8b3584d383d2645d14ac229e5dc0d0ac5cb94b0844488cb4acef02a22a03060ac686411254481097632cae750c92f4f3134d6af7042492492492490880044a4924900000198a43dbdc23164111114ad1d320e12883c9dc58484d3a2b640ac3b2543b28d989253a304d082c2aaf128884caf3002606a424e102aca90192974ce5730730cf4472ae8cec777451020888cc1cdd2222aaab980990393152808ac26322a51e4c3dd365bd49cbb41e434d1924602222884eee4ac6ce66664602e810a4146c2286e912eb3194c5774b12c92d144c52ae70b3201088891151a32a3203bba3a80b84a9c1d3b088143815da54ab6449daa342512cb461a562d4904d50444888eaf2b7648666602860ec23873530408c7608af074cacf512e32a5150ad296a52413a09114b231b51d211998980ca83c1c21abdc902395852dcb0d2433adb253c9609b2c5414904eb2444666eb0eacc646888802680a82368d31441738c06b30f8d56d8b30f6a4ce31477945281353911199ac2c4d591a222009a03b48e24534901d2481b8b2c55ca8c3b5c3d892caa1da94904222356caa644508d313110d0aa8aa0260e8ec6300a334481938b29196cf6875346d2576cf50658b4044443d915b32e3ad5bb3022221830888091cad594a08c0123305c351dabc963ad61ce4a3dd3e1c29a510956954ae0a9da523211c11110c1c44048dace0a504542269c2232e89b1ce5ab2c969ec65a53294d2782811222846334a9bb9984301650387a7c951620b24b0a198a4567549a8b61327c45b328c110888a9949c3d11b4cbc3331b352c2a80a022dcd8b028cad604494c159d3e239b215a46153e559c3bd1042224452906e6ed124ee8e032a068d502ea2c41725414b527908c68eb1770c6a4c3367182aa0aa14a0c1d451d999b19114a22035b84488d1b92a505dad059cb4212a464d40e33ab11d38bc14f092444896acecf94d4ad2c66aab0570e04260e683470a4e814978164d2e3870b7136f522902cb7394d4418888a9abc59a32a422a223bc39cd809011b29624b8884a502351d2db44943b55ccc2d1ddd645b3cf0ef4e2b50845333196a46066668aaa90d488024734ce5278af49120600428d8b03516d9178292c3658eed754252444255288c7ab9a99333333019148cbc401860761253914c450943a88a2b7c65a7b9719a5bb6a28c675aa0000005060ee99c8c88894631a54d2ad9cde494419224242690560d9e28990dd6298852dc248492490880044a111112225687956957a333333b44048207652139416b20c3a0a8a56b7c9a6987b834c9458ab5719c0844488a11ce120ea6610c06540d1adf254458828902a9e2e4d59521cedda0991648de2821111222946659654a2333395901a70846a4135b1720328093a6875845b9a6382c745ab682940000004885a2e32dd14905119aa4d4a9d056e50d81cb242424e06d14aa98e1d604ed52861c25011b113336595695a8892a22a0444047302a136824410367b2197965a8cb95ac788c27578b96c980d5548ce221a2da241110455805d1d908ca504560e814020eac51de5b2ada6894a25f1ace40555526368aaa846434744117560139078a3294115890c240c7c684b928b73a71b526b3c6b29421e1564deda60a9151110459c058c21c8ca504560c1170318dc966296e99e5ae8a9059ca6404a48884aa4cf6f6cf1146666676c228eaa8035210c4586228a8a108614f24c394b0cf3974f1739387530d50291912ab1bbd3a5c222220c0b500b4841a993a0c1528215850d339c4d9a364be352cd3b2c14a0924c080accd93352eeeaae44444222220c900698561134e462100d266cee830b84b89516d3758a90af75343501b199ac1133b3c54c3a288b3009203251902489b584a9d13ab0d14c3e22bd42cd8cbdd61c80446264cd4a530d50f68288030ad8ca02a804626569006cad9537896d0eb4f30eb449353196f2e7382616665b472333249578788359a162017035984cb8056a043c62ca1b95727ab4928b31a927b6949a1151119a8aa260dc4c5404981d4d18a5e0121a9d0ec5648ec6a24949e4e6c554d2087177785833444a853b054466698790130652123a4c67790430536915c7b58a2c1b98caa2cbc2a9a124924646664ee42aad754d3284888022e330e11280b64c68c2780eb2af550856d46f3828e30b9350d7856a348000002223c91993a2ca34d0888c34c6528a93d188421c843db5b92d1e135d1ca3590abcda84a00000066af42224ea885172a264670d3196ea8f50261863610ef78c5492a4d5734ac24ca853493019918aab3cd3cc3c20a3434dd00aa01339902431d28429bd0b5ad414a5cbc092d8d1e23c9490c22632a450cf4726888aaac2e02480af26569002ead50964d53078f774843476d0f31938b2419919b1342bccdb43aa22200c2cab280aa03c09952489b034d9e524563c95d24ab53958c165639ce044444000910b8eb708222387926a51526834cf8e962a04520c8132748f70cacb6314c0a76f50ce13c20000011134abb8436422229a3958b9562a8736c02510b91b41794b3a56877482843c6165737809a000000cdc5dcace088d0251968a86195c90400de42261c984da896c4d1d95206a0e1049249248440022604444ccd1961aadd9d0888881151804c82a54c49d06c0e2b0aa62d159e729a72dede15d5a5226b2780000035479222547378b6a11118698cba6c438210952708791753ba7b4ca31632563a492a0940c4444cce5129924adc8888212005d40a58e4496040dad8caae251d699526b1db11dee16a0e5091111a335649647a6a522220585601320a7b3412851039c92bc89546a37a678c4bc8a7469587981044451165a1daa25ccd555a8048c1ce1080d944501672ae55ed19e5a8c8a5edaa26caa12404111144856867a89a36355576b01230738420395114059caa7a869c2b574629cb6b82a38749400000255d48c91d669484469e1a630688d2c9841e0c421d291c964ed951e68592ed4eb0c24045255424726a8ab79833330115ba5801930a744263115a54095c73a61c872ab699b63b67289c879c1095549109aaa9a2d64cccc045edb164064c1da10a8c4570129d22af09915e19ee6704da2ca721ea781611164364555a9889a2220330118b07c25a26549283110a5c0807b6a48c9c47b9874363b7969a9c12492a88ae45dac9bc4c4199999a33333262baa221100d10294bc1b0aa30416405518dac8c3d5e4de523b94de55a35900eeecd15285094aa0aa8a0234ee8e66602c653156c4a2ee6d8a0b7592d5093097847638835057137402299cd3da224ac44334b301111ba5b9813884ad08c301d9d24252bbcb59e64a8b425c63d132e544cf09265c466899aa87844822222000003657331532bb790a8201736a11683b492485b7c69ca345748c99a0a2221630d9665e99d1811100881d5d408c66449cc590a1c326c31aa116d29e558e2969d8ee06a50797722aab83a839a451506141744012509536328507742babcaa294698c7bb486183b65936941999a8c62521cdc6dee15109c990085511608c6ac199c26c1e6e85a44e95ca2b26f224f14e484933d4aaa33313c4bb999982aa8a4e0c2200a184150959ad402b3b615ce5c1d43ca3a5b448e4955d12d00ccc6454888f270e0328a2ae2eca0240b072e65490cc0490177472d8f7035248b72794d9152442b994d445229bba22030ab442a809485b20994a03c2943c5e3251c932dbd60a0c99533d9c90f330574eee988668280a2ca30a02640b08c64e8132c4e7294b59316b94c276ead0d571972028a88c279992a5ba344440016751785553301349a726294088529a345012cb7867ac8b3cb671b36ca56a40e912608dce1e0a155405905d100494298dcca1411d24e9208724959a9ef206f25a6e26da40 []
private def s4 : State := ⟨[2116,2082,1344,800,2561,225,31],(readVec13 [0xa085022809402a00ca0248121090448124051808884422209102880c242111084841414209104281840a2048c806083021300910,0x6803081820c08602248122090848221810a08482901440a1050425012409083201880c2060a901420]),(selectMasks 0x3dcfc943fffd7a5f0a80 initialPairs)⟩
private def t4 := readTree 526 0x12100004a4c0800025250280002528240001292844000129251080002524a4100004a4922ba412222776333386c48970cbc01503473c8712b062395c9719b864a541a6589b86415a659a7ba9ca214445895e0ccd511189dc0480cd51adc546500dc12b2e5e298972a26c9daa608a5a2ace924041116226894454233373a016052b7108124082434339a762b985b58a679c6a785491a6539921545560889110cccd999e59005081e0c98154e808f119907226dcab29c6256e69daf2e6052aa5811112222777364693544443401a20857246114028a407c9a8b6355386a9cb89b3a66395b79579800cccc000195d216a6d5c088888871c6a11a484d004c0a4e715ae11e9e962da521e596d52b1eea0e784666444422258757a682323333012905a16386c7b940643027195bac8b53c8a91b5878a71295749c08444908a12dcde9a58e215e14d4061418d2d6445c289e0adee562ad90e891a4df1b268ea52d5b0a7855152422a383a3469468777177018204a95765a3b0238370c81a4b9c62716548348b169b7c569c9c11aa2ac3e4c3d9999b23b43333388880901242e308a9b01839dd3c325ce4dba4529164ba55cc095254d104a6a444507330f3088888034c0ac63682a48404814e7122d56d2714b6f12f758e966acf1c2452898444510a666756e90a112ccc0aa030c69226cea800c4728e518334e8d6b56f92ea37156394b15654c140891112331a9c54b4c12aba80b38519a0ac890211cb5c355a40b3cbdd2a652bddbca42c9d4b0a2aa8444714866ce912ee2ee0344092d0aecb74047278184e2ca90630f69295630d6ecb727282520800025248845448888d210cce21919418d00641de855b2c48208e4a329d8ead1666d1e9b1615eea5a1522ce7071779245a83335444628012033516908740a93b244cb751a682c1a652b9894657893b98c144445cd8dd2d495589d268050c08dcae404600d6ea56ce9d892259d0a256aa1b261da9164074652222946bac694333330192075784317302b2c0a189ba645564a197863ab9518466859009d144888a116664d61c8ccc4c0581a4d22cc1c810a632a8632d519712859ed6e9d84e9d5e72585155422238a683694b37717701a204394b7651a920c5b0c27165483c8ab75a7868b963a398940945c8888ccda71a5ddca645006102d20f25a894c81dec0ec55b12299466e2b1f2d6069690e504a4100004a45503244454ac6666d8ca900890c802a0708388ef240c4724d6b2356eb195718c8f2ac350f68ea79740088891114a3ab9a449999980c90423b59a88811918543cd5a2b2b23d44dd3c34ab22d242c8042222444508e8d12af046666602a0cc88e260321452794cf16a952b08d4f372f570aa7711252c28aaa1111c5341b3a543b8bb80d1021b243b2ccd9062d86138b2a418c3d4add48c35b9d649ca042224444c9066b5308d24b2aa02ce126682b42a10472d7476f3508ad16934cf902f6f0a8f652c24a4100004a491288891112bb1999b5c242b83ab80d01a391e4c888311ca65c0c2bd234d2a5b44e43262d3545badcf0482a666ce444492ea8f0030608651376a20c6538f4e2ec94b12b432c970d8ead3971551813209114229999b2c23c280b819213c85488311ce59d8ac3523cdc22b3cd328dc3c62d5470aeeec484666906ca906a2220344084e1832e6e56c72650a82d2e8d512b9716d48b79314b1240888891113bbcb2c532d92222181d102c0bca30b82145c3b6449d2da9ce435d5d1cab51a63b2cc054824444eac6676c8f0a132c202e068a50731560c4708d78a2f6c9918b4f26ec83354392af72c10889111423b9bd34b1c25542980c2831ba0b4890593c15e3cac55b21ae2351bce0add9ce22dcc04444266630acb152cb08688880f6604c4208e5572608a9910a34ec72e3536b8d2ae3153950d2c2391122232d3cb3d555ab1999aaac13c4810983b081c294a1a05a55b15cb8d644adb1a654bc0c0b2e4d5e5509288400012804445221d670d665d0d4cd4ceda8060990cb0eac441a01e2431adf29161c96acd1a522a6df1490a680311133395574745a64874016207325b42131830669058a9745267964cab8c89ab89a9a78e0de464cce155d2092a61111155406d808c861196528c167015861e6ca9c91a2e85e5eeb218f0a60311113338257849545a4444575012607828146b14930b390aac87256b6b28ca795a73946297398004444e8d319522ce151d5155999805ca6d08c5618430c182e9f092695e1e68e10b1aace4a31eae704cc44488f12ac6f470b7867266b4a850804202923660a447093810d98f152b630d27758e8b6cf558ecf755021a221911cb534e45c358888913c838a811aa40b924e100b6055b1d3c2a3acc1b55e34d5c45e0ace09249244222244448ed68ed8d671846666732f2030a149166b222540498612ce9956b12f4c78acf31690ceb7949501088892911ab3ba1b1b9b3a2aa80d4023d48bc289590585449e25359acb415b21e4e49d34122cc0422224444ce8713676d2e466670ec034a12d2826ac3140519814ec6b198e86d6a8f531916e8b7253c10888911122231d2b2c9c1199983480a3831ba89ac890615245263c35cd2d4db1c363ca3ac5e4564f04222244446f0c72908d5248688eee036a126d028ae24b841581534708cb68e771971592cc96f5273c0911108889c3251b26639c8a1a22aac01382adb5920290840b3e4d3c9a36459c525e534c1bc3dd49cd10a6444aaa6ee9157486e8889036ea02ec10c6548224a52a1980e8772eb9530977302758d4f72d15383bbb92aac31ca1c955522220b0b380c283a192a483bd82a55d58e449db10b61449d4630949c4d64e0000002226eaa54aef0c44451896b28c3566c624900a18253212946af78caf6714ea8d50ce435193825088000252510800025252080002484444c888de11a6699232c90d111c061429e3115c44a80a72c266ce991494dda632ee0e959b0eda9e885155322248ba4a63646771770182039495765ba802a6b0c27165384187b35ab3846971c3a994088884ccc622565aa1510d11101e0c2960491c9a680e510232c59e0d5c66ad71a89a55c6d5aa58000003244327a6aa25532558819174a8c79a51800b4a9096532174b432576ba1732866b35b869808444488891d98e128da2c8ccce65c06d4291904d644a9c82f026f129d9619cd63159ea2e10f22a67821111222237846337648a2434499601a509487145912cb20a70aac38b456537698ac8c5b6bc7b939e12904000128845448889914ccce311e1429d1c0640dd188de2c44188e5eb315a2926d69319ee055ae265316e68311132583445649677377014205245017613a5b78427351486a826c93bcab86989a798a086848889554d12cde1415e805411ce0986606c18922cd5f1a24e912e9e62e9c658e59723821112222943435a9437505940170684326b5a1106289cc3739a845b8549b3768c7a7ba5b901c9ddcccc959612eaa51111045a5c058c20948d285dc70c2b015a4af161d2ea0e69a16f0649322e7072777333265584a85944444116970163084523411772c30ac09692a85b7a5689b2c5b1aa9b4b8c9c1249249248844448888e10ccd32269a88d11029c05941e5b114044ae08eab25e8d325ad1e616d62ddaa5a2f1628e9021113222463976973888259501850a33405b112642088a8a746932b6794b567a9b976547ab940a218888970d11e8d61c15dc054110cc61e60ac189226ad055e4ed9c65972f18668e9d5ab248111114344955aa98b922223339064203c4782601104a1baba96c58753c8276579b8a79685583981555548889d8c45a659dd0a4cc111821c82ce860e91542485d65f20ead1920ef26ea31b05a51ef1a78462222554ea8666a8885730b1068c0240c6a4e300c30094774998eb14536d2eb9092d16eb92536738108b11113d1a24c1ab83c00b8221b0acc2890312395625bcc1b2d1c4abd34c4b459dd450920888a2221993b3954dab24290180ac05c350c398a01a3ce49bcd15e3294d1adcad933b642d93cd0422c4444ea66712a900b002a070ec28768240c4725342f4ac7530e8b2b4d08d6e8f1714308899a9a41333bb9452a500a28511498d389b81b533dc2a4d9535cd242c0cb9425de34609152221999d39111443a4c285b884600c9b42b125e2a0031949c4e0d33a4ad2d8be538dc648bd2dc4f0622246668c52ed2e51106b2030a1444e80b622c86111514e8d2476cf296ad74f72eca951c3088a1111ba31bca39c91b80902e2232de008d4135855c29bd213544ba9cbc61ad44b4c606c222a66d132f54ed508494aeb7605080ac6328e0366072d1548d84724b6f88b0556ec4f09392338191309a9c34dbcdbd4420a2aadb380c204999023a93921844655e448d338adcb2352dd0bb61649ce14424488ed06ccf166aec66aab0940481274e2460a54308d619996cf06332304a77128e2b6c9379382122216641743351a99b8b03330790a2a502465511463a82a30c63bbb87c19a9ca478b47859289ca6c97a6110c518da09d5661e285466404980d10c995c126c19632c6289d68e46ca0ace9e6159e9238492442222444490d354b308ae46660ce80306128b166ae2240654995348d70aecf35879172acc8f752d3c3088891111a331b4ba9b93b8280a104b41a0bc00dcd133d5b9cc2e1cbd2a5a2c1d2c6265349042222444528875496c764660802ae06ed2a26c02512557757528cf0a8b30748d90f08af13240d9110888a29a225a9b4282283b0154bd99c8943390038a46662a591b44d2db452b64b9c52ccb068488666ccaaaf4d0eea22602d21648c50a2087406a98c74eb30e556d02f7135304f3191c18931199aaa4424b2b3a0c180ab821b294a4011d01c34ae138c4dd0d5a2bdb4c4d0bd614709412000094a1100004a4a2100004a44222244448c7314f366e884aaaa08e802ca0ea62b2830416509975708ec75358d36e70f94cc753913194c04ca800023992331933023b0cb8d951c5b0cc80a8231355425a9be29bd216412bc1e3a64549022223069446aaaa7104d5286880c40b350ea1682810a30f8c4772e8ce7345788e5774c7853833010888911123bacdbab4659199843b00a18452a09b40c819565e4e5a3ac4b63ab1d44b252b3da4d14f04222244448f2c892d74b64666112c02e6146ae26b0241849095370934ead48ed2b9118d6ca779493c23111133338472cc724498b32420555018605a7a127513063c5b9969874acb8b42c96a5b289a47b86a008444888a190da5d0e20224060168d194690481c9a0af2d625d18e6d9e8e15ea54c652e3032621353869a79b7b88414555a67018409432047527263088caac891b6716b53c5a9cb17642c939c1008892252cb2cc2c3c41c9bb2958121b31a0c1bb880da0454614ab63dd594ad1e3d4ae5924e44cd000000c64c622264ef36ca8648b3144d3038a280084360e94ac64f36f664d3150a752ca2f20248c444488891ccd92d22edc919825425c05c9624ead83044c148eeee7129a1d59e12721ab1651e8e2b288281852222b433337b47570b50a401c63947c2397a8006237ba15b7946ca41895c9a565418a6960d9884ccd5669d1d15451e4c0560125a0a92018c80ed714691ce6de4508aae245e98ae5a380111100027a5a92388237704164a07569134810520a8b97829b356a759b3632c5263a8c8e1422000094a210000490888a13ba41919bd334482c29ba000b29d23162ca08905b9b05dc23e54949c53ade54c63424d65cf0aaaaa4444870f10ce73254c0202640d4e68ad12b808512c75682e73836ed1228d6f63512b24108889111231d4b1bba22121c4280a029d3cb0984090294a5d54a1dbb2adb3cd64461dbb464cb062c4c666aa91092cb2e830602ae04eca56900c7407132b12e2d456956271256b748f3851c2502800025282400012928440001292333a8b2499942667a877457601111102403759cb1a7132309b8c90b984c65a48b275a6528ac43ab8266c1aa304001308001241000301001300401148888acd1999a22312dbb1580901b4020da8cc1b821e3dac354932cbd954534b944d2bca4481820009840009208001808009804008a4444499154d5111a6560d2c0481cd4086d851d641256249cdae8f1a2e89e90e0aea61b25640c20003c10003904000c04003c02003c010036222230c8aa4a888c6cd305260260e4a0a32c288ac096b570e53864ed1673588550ee731755240888aa344e59e45d19999a22232aa80b01150109a0aa2983dcb62d4c5bc21bad3b15cc43e534cc64f1124916274c7496accc6ac2222444412a0eec090c2453821742f90756a86934af978f072a86d17493c220a341d38d35c1a3bc93c1b0dc9581282cb82e3c25b4985d599356448cdc3538e118a32e139a50cf0a64b1a2a0ccd2c959555515c4448a1209c0580ca6d8146605cd54e28d91e32d06af1ee8993132e69e5ea9862663237447a9aa44145151601380925328406644aa7351879bca729bc619b7857c349a290144aabcde63643cdbda21a20088829c42980d9541913a0ac6065a302b3c4d599d4ba432cdd3b6318a563530ccc4672f54f32888828a2a2c02700d6a65080cd5488e6a34f39042512f78b3874e5713652024cd6eb68b0a92ef5130888a0222ceccc666024650a05482cc26b419312a8f758e3298737590f94f25766b5008a4d3aac29d4943911000099988b2658449cc31009a0ab32bd14e0061953ada543a4d3de3c2cc0cc6d26b55568464482aee3090a8c0300e8a04734ed14d445887362b5036873027936f1378a4d3025048000252844000124eb888533256cf1886666102228ca94028610ec5663922139148d504eb36a4f7158c2b66f4c56b935440888b2ca34bb1bba223ac2d300981128190a40b5a383cac311dd3b2d21c45cd49b52ddbc4807510d4ef86cd26c8280a2a2e02484e8a64c81118e12c0a2c73156315668a4f8d57358f372032d1b2cc444e1b354249112aaabb825814a898b0152bbc3664634a1d092a4dbdb8e218dd34bc4c0f06751334ae90e44444000286a22c62d8f6930c406b43244a874f18b66b08f7583814172af373024924924924b0100044a491422111531999db524c383abaa8480ba9da8e2ca100311ca59b34d40a3e535a925e0d448cd33c45e5004b04446a88754eae6162d402e088732b70560c48ef50e27516c62cb042ad1358d626a9532013bc911331a2449ac381da9980a82418b39b950312465235258c9c2e293ae58cd0d4b3acc5ca04cc44572688ab270ae1106a03008a62f70c320c4904a8f296346f8d4536738ad4736f0b4d240bb8889b119d213238525504b64214abd3880289b981335a44929da5338e5caa411c342dc80898448891cd555add9908e0cc1110066018e854d0481c95a732e118d69ece0a632ae5ee5e92195e702862224633397487056701503341142a8a06239b7c574956a8a2459961587967837b88124a4ef1104c6aaa994d44084888ac03006643368ce80f0ad1956f243868b68f02d375993425674b341089112c999b4bc2034b300c01baa0a1b090311c93450ad3c1bad13cd342544aa5abdc50422444ee68930a6ae0706602e0906a2d46240c490512e9712c74b52e534a974b2ecad71814a9113a9a2459c381b2b00b8221890c34c831244d9da5bc29d652bb3ab0cd533ad45c50ccc26676a84451548f1324920aaaa02e60c90352ac40a656d4f842f1499676cf28b35168330f14b3c30b3619cba11144424c1913902aaa80b982ca0c12b105192a45459c8ba53354b9de3dd4254dbcab4f08a844de4ec88891de169015554910e40541a0d1f14c4819ca21eac5cea6f1ae0567261b291a6cd2b2802952227634486358703760170443121539b06248ac984a7863b586a572b6519aa975b8a104451159ce2dca8d8de4d55545da005a41e08acd461710290820d6d2685ee591dab0caa61acf28a7848222888b3913972f7466666e4a52b8054c0ec428643026814e61336b8ed5166a8af05756d38b0d09403bb92da33199c532c23088cc2c80a01a9413e0cbdc81b051b254c12de58a3d5acc2593523d4a0ae2396e0a4b36cd30444400002a6e827952ad50402f606a896c034f2d870b524e7305676d0f93013c2c889bcda92c5db4c111100000a9ba09e52cb54100bd819225b20d4c35e3ad4e399db43d0391cc04f0924915e11d25aa9eb222224ccccc044555405881508a4c55442d2a0e24c6db1df0da52ae7099b21e6d2ae8814901114722226774316662aa59b5b34839c5a020512868294867073140bb7903ca76843a920c445c89e0cce29325a02a19555404814dd08f01445288f2a6a1d92d45ca61ae26991d92e2665835375a95244797b6941441615501280356328403540a4bc7c15a2c6934a12b7696b7a8298c94148c955cea26252cd1120569405d82144ca504949941ec1ee28525e26d08d22ada68dda7240353359765848a677414615150172085232a4035b09b7c9a17946c68ac431648abba96b839012492580800224a5a888a1cd1126ce61c3330f0244405d524c5af0688018926d21d2e44e9a31495daa2e0f19d696e78211122294583a5a9c4254550990147067368159120b236bb9a657438192a465c837ab487839409dd488a68d11214d5c0d8cc21406592ce2450edc0189228a587228ed06d5eb2568565d9eca5045832444a66889966b00b0700e034c90ae4370f200c49172a835926d714b8c62f34cae7965241441113c9a24c9c284b980a821c0a8b11c5031244c4d238b1dab94b53aa2d3b234c205088444f6666716930e0cad4103202ea7122856d2800c47346eb59028d2d6a4f63519956ceb3301bb899ad433224a5254248ac300a90393391a03b581b4a5a8dd1c34629ad48a4448d5ae13c90e44486d70b062946aaaa68f2e04c10e82c36084e40f1551952c76982b92972a7356c63923242cda99c3d344a3a4822208ab400919328994a0ac059826062e44bd313db2b3dcc5520bbb54909249a6d91109e222269ce650cccd65c559804901584a0c19b141226ae2ad645f09f08d245ee8b30eeb2a2882171222573333487450556048015634a97126a1006239c389ca4876bb8245a7b89b9a5c4b920e4449ca1ce0cd1e95301554d098054198921f1484c248e9e705e52db22e0564e9da12eea72a5811110053c5c22362222695a57934864934820157a07321705b96a6a18b0935a68482bb60900a990889d8cce9d9dcdd4c5654806c225059200524c08df2b2f1e91961ecc95a462ee29724a5052325563888a6376794169550174095132b402520586a879461c37ba67942398aab14c8a90124933bca122b31365caa92999982220abc8b00a98430959a3b205232c5e1de44d3d641cd2c4958d4db9645530c222aae4cd536b126888aeaecc02481706642802ca0ad1592f5256962cae477352f0745715282ab8a9b2b24323c40a430cad009903a9195a03d601dc3c324d0b94b251adc9a2d234de45c80c2e2b24cce57106688aaae2c02680ad0654802d212c7356ea5508f2497564e350716f14b204cc1199bb332d5c412a532808bcb3a200a1842891da84be251b463bdd0e23a5ae54495b15d2bc65cf10eee764d10b1326eb212a8c2ed108803408842478a2f168c10f2cb5826cc594a73674b85739785382492492c04001128846908918da18eee5e3090ccc1ddc0514231668dc5842c9aa2df190e568b0dc95a6e28669316e0a7828622295344a73587097701504431318782b06248695479a635b7a52ba619cb978a3c8a0402488a984445d91d0c9ddc62ae254972cd1a5ec041886232129d4eda9c298e5156500e8d2e5895992667a53384442a868b307170126035124c37970463ba4c16859237b5a6ac785ba18294c960844498919ce658e9ee88ccc21a005140dd5d04e04820a726a6e91a5d60c6c95ae90a316e9da582964333a6222287a49780b670881101535b4142ab140063293acc7a914657b5c96ba7857c68989a0c444cd5e199e1556511166a1d804902298c850058c0d96d4915e8da05d21e4af1eeb24b22e50311133a5687687959a845557860124063732045161b3099a5b8a6742c825b69a7827ba4c93942268dde6e2219dcda505014545c0490a0d4c9900e311e025c14658ee8b1a906ea55b2e95dae500ccc00013222274554305b4158179a1169362789c3268cab16025b841a87b708153974aba493547ca0119c39a2541b2b5d145c02ca808913b900a4b290a1c28bb803a34563655a4c392e3cc2d59de0d511cf065046f4a72ed2b0e8832c02a80c626a40824c48c1179974d2af13744b14f342ef670c249249258080022584548890d992692f21ca8cc1ddd0060818e56cdc584289a3272b10d6da228d4adeea45525e26d27031115c953333694466888355401202a862798511a7036094456ba81842b7a79ccb4597673920c4462520cccd261951edacd51404809d96862d44dec0d42726a1189d5aaca5e309a252b29e5031114669333354949977736540120247528c7611a0639098b695a28c1468b7a85bb75a9c3920844626608889a511956a1c9555004c0ee11a729446dc094254e61ad1e861dacedeb1d920eb2585751536654864987148615550132087232c4075403bab8b16a35976c934a918a9467298b901a04615c9999e4cd651d15546580490210cc811459eac32288661e8ef26d96ac969ce50ae625061113526667833ba445558970124084732140176056a6a9ba27839c98142ab927a35ba8c901dde2c8a6eaaa622225154059059d1004941d8cca141ded30aa32864ead064996c5315b224ee58e70528f48c28a73234b542c666044eeeea050c0a6429264ef816d35916c830b34730eb65917482d597380888b449199330651020ba4c190234a9900bdbc183bd4492329a950aa54834c0dac2135553336eee916511062a02c62ce66024a06c8850a14f2752f1902b704c98d74b244778e9972c938260400012940a000094a0900004a4a1100004a4995556ada6b21d1de528110d1082044458c04c9d89650457019e2df1a2a6cb0cded2a1a6a324eee6a30d492b0c10002c20002904000c04002c0100252884444888a514dd28d549dd1c06580dd4c5da064829429524e9ae1a91e632d52f322d29acca50411113333869444965901320425621781a303a0a9c86ab75ba659287978b75986b486304000b08000a41000301000b00800948888891113bbaa554c1919999833904a1ad1b00b950e43b455e2ca5acc32564c35e2a1c3a28cb1820005840005208001808005804005802004c4444448889ddd5269adc8ccccc2308150d28d805ca84e5ee6a3159322515ae9626ad991e325658471114446597867966393355551787012307352c3851740490619a72bc865a48bb986a2826b9aab9a0105c45112a561da5d9a8ccd5555c624048c1cd480e14450125b1f2a18caeda5f2a09692209ae6a6ea80761115475826976333383344541b6a01209453293041a49037c18567b2abc852a7662ac89a85bcb4a0124ccccc88884a4f999146666660a34a33802480eb048720d96992c4b4316f92366f4a2f75313144b6f4d48299112aa9b32454ca22240db280b3843c99520892a848321dd32dd243cdcc09d33d1e5bc1490000006a26f1458ce44454f099290b4c566d248218b2c136a750f822e8c55063682e70aac124000000b28c2e55c11111459a649a355e12bc9188634b84d30a9a5b8c1bd222d8c52128b38490942200009489111088894e2d5eae44444454d4de812181d4e1064d0a480429e96e1b2698e6e1f1a1e72db06add680c10002904000c04002320000086aa870f0d67844445228b4e5886c42212b72137086ceb54a7890ed14d6c434ae11c60800148200060200160100121000004355438ca6c87222229125a73b48a211095c909654837bab8374a5678416b632878e149089555919e2dcccccc62de805a41e8d0a4c409970d58521ee72ad295a1e6052eae1a9ca48522425557a469b69333361b19017806a342531a275030abc76a489186947cb4c659bc89829212492211115527446a2a694336330575479801830534213a51c05aac47c86b92a7b96c896ba8789427bbc5a2304000b08000b02000b00800b0040094a8888a92aa2459bc5231b180b4813a2b89c80d2d9624d3c165b415349dd141e45a53b446066264aaacf2d1554848ecf73004a8032e62090e70a0b548d650a432d696ec35125068d5392419918aaabb345343a0a4b4d4400aa01239902449c282e555bb0c9409435d35cad8d1a3bc949000000e37966846aed642228670d312494eb04a207080f936c68e54c6a435564d2a8c37941242aaaad4113319db4c04b9a08c5b22009021d3d12808ae211c34560ca24496344b9de5bd4b631acd00000026662979772444456eaea752ca8d45910804c206c7672ea329506ea5682a9032f152f8e13425048000252844000128c44454d55118e2196c9d88811d51f24068819d0c4a5060162a51ca1ae4eb2196ac9ef1aa6acdf2f1688c10002c20002904000c04002c0100252222224a452ae8f5652466606ac0f528366d0204ef9589374cb130a4e8d706b6a95712f1822210b333aac52db989cacd4400b1811ba101c4a43036555ba8c940adcc3145e58ba9a3c9490d28232aa44cccaf0666aaf02c02460a688546e02cad3850334f698368f9153164f512d96b241888b9a1ac24b332bd11152238cbc00c131a029b14a0e51b003d42dce31262dbe5c10abd44cd9cd0a1100004d0988b9bbaac355433b1102230c00a903121ac9580e5bd3ab64c591d0b9b54dc45caa49e463cb0c22228ccaaea6e866f4c03040e728a4264030c74b2c8f505752870d52eb1694ceb0824924924c11444567b9acb83333337575551c8692016207a52b351c240430818bca695ab38648697cb698ba2974a802ec25225ddb22248888844441520d50ea82f29c8420c8e18416699d3149c15da521165e1a586603a3349625567965655222283490840115281752340507accb6184393967a428b7b76a9c9b794154951249e99d25cccd05069614060c11644acc55501ac1e9a5ee0b2688e1a099eea244f19250546c6aab0550d50e8e8880a32a32c660248172e250806c6b58f291792cb0589424d57938f04d567381a99acb32c24523a30a8a80b904930994201acde535d4a3c344d218ba462c53ac91c304a44b30b7774d2c6088886222d0b26660308f2a0c4e8254736018d4b24f91828716f94cb0d7953474001334ca953de23c9a23a042a8d3c99980d1c4a1095a2b49c84b646138b2dd5a433bd0de42a6565acf10b74d8d911153946666002ce2cf2888aa028696e525060b28d0b802f3966256ed4d974b2e3512544b4445115b4dbc4443be198998030ab0ac2223280a1a319293981423453830dd4a965e548bcde2ace53dce3d3092c9276cc9aa3ab8711110000036582224564a39b5a7102824a410389576bc68193783075b79869329e2220d99a5111e5d45018585154054812cc8ca1c225592b066df15a6e8deb1484dea612e2386666259844445503974113863b012043971c25016ab545a3ac9b2783586b81a8972ca679901ddde598aaa8e2515418585d1005142548cca141e51aa6984a0e6f06e15d84ae2cd31e2a38 []
private def s3 : State := ⟨[2116,2082,1344,800,2561,225,31],(readVec13 [0xa02500a80328092048424112049014602221108882440a2030908444212105050824410a0610288123201820c084c02441210890,0x1a00c20608302180892048824212088604282120a4051028414109404902420c80620308182a405082821408]),(selectMasks 0x3dcfc943fffd7a5f0a80 initialPairs)⟩
private def t3 := readTree 314 0x22200009400d24924924924924884444888a1931dab26a6208ccccced10061425d04d505acc8220c295a32a6de9a5d7251b16f1ead19e4aa032221333196b75aa475355545024807161a58226c309ca0a791b48639a4b869a74946158b739608444888a0dcde25e2a6c910d10069424d1b1184540932ac2ad60dea5a4dd96de271d60eda24a60211122229476886a7a3233333019508b67135184028b930aa496758b54a97cc749a6613468296140888923c123999b3adaaa2aa939100a499b380ad10ac1c0306493b5d44a2d65dbd24e54d9321b44f0aaaa4444666d314e8888802640ac262e90a840480718356d2ed4f3177318f4c946aed141088891112225d3a9d2ca11999984c3c80a30433a89ac88195c21da54e343c3565cd43dcab3ad266515208844448888de120cd2326c90d111999805d42a4dc51985408eee82694d225ee5e29722f1a1659f328a882811222284733349b8998430165038767c951a0238b40a198ca7565496ab7a4c615c2348e1108889111233d249dc1d5919999a3ba00b28523b09ab8c6105ce04aca5e5346342d5d3cc3641badd15104222444471088b350d24ab2a02ce128a862ae210492d17116738cf4f3476d42f8d6a748520221111377468a92224ab3ca555555044a301570389b15b810672a2c9cca69837268ab343a64cb74b6899a6084448888e2525da5220a1550061410da4c55c5a8822e822a4d9d22dee4d2925e95986d6a4041a114445a29867967a636335555984012307312c38514b405a7059cb684b79c28928b7c8962ab7bca20c4444ccdd49a259e5556111115aaae5f004901acc81328450c14d616e258ab1e9d264a19f1ee630b1aa98544456336a77759ba8bb22226366349041208251729649037a580b3a69c8158ab9c17c6341abc7a87a22088892150569a698ee4ccccd5552198085c21e848e5498e02ecc2a31285e59c5b12695326dad325d688492492211112222478367a6a87c233333464018509547c36411b0239c0ab49a8697658ba8b67c85abc4592a008444888921cccddd1e661cc06940e5a9325446c08dd82a126d5961e92d9e2931a6148e238211112222849387a8a33333555014607697413551c2090bac3b58a786b4897abcb6a8942a594084444888919cde11d32c8ccce5d0059424d1584d646808f3029d2e5a219d66dea33211edae4a6021111222276438748b3923333a87016509a446135a1b0249c0ab7983c96857b547b688bc3c92981000000888bb2a9d2ddc3a0a2212bc4920d4329e521c85c8ab58493b465bb11c542d139b161a3c4d062224464c88b07294e4aaa02e4064c7082b23604d94090cb28ef73194cf753102eb510291912aab9ba44d4a1e222240cd480bb043299024894d283e2b8d5c249d25e0c59d534e5bb414c0eeee4aaad06927251488882cce030a0e8664a922ef6a156162c8515712d447432c25271357281a999abbc4c2c2453324d230da80b903121942081a83db63c5948e534c52d8d25cadd3a631ca09249244222244448ed66ed8d71846666732f2030a148d166b22340469412ce9956b0e8b8acf31690cf979454418888a199a33e4d3924a3c933300da8142540cab0b181055ca43e29b4dc2bd495e43d2a1934a04222244448886aca7530466660d2028e0ce70a26b22144a97696c793138f550d72a8f5178f45300000008889c3d52532c18a992cbc4918d3412362a584b8d1b04ba99645a462dba5d412a63d304c000000222250c84a598ea2848930726c34e48ad887613024f81314486d6b0f56ec70b4b5694e1302000001111286aa24665c8152539879351a78246c54b0961ac609832c75b4837b7623baa34b8279a145550888e290e59229dc5c068810c68e15d95808f2c309c59520e1ee52a6e1ada9662077772333568495b2a544441616701830762523490770348cab15b43c6ac9189ab26129589ab961dddc8cce1965164a9511105859c060c1cc94ad241e00d32eac5626e989b225693184a560e9e58555553336228468776494411985012308916234a155b30a702946827bab49787ac6b194378b96124924ad48884445511268da53300d4ccc1a009c62d6904e609c186f3290a15a50def255da5aade1cd6329a80515542223b84886946a77177013204b13a57658b920c70c271654834b93a683659b7a6a9900844448889110e1cd60e8ccd61c0518269d904ec0408e492a19726de562b2ee1e595ea1724a502111122224679746378323333a740185096456135a1c0293b0a743ba886759b974a8c8c76b9298084444888921a190e1aac8ccce71805d428d11c4d7067082ec26e521a95d619e6da931ce1628a6025555222237448ab7847c11111b783051608b3a251935902bcc0aca37946b47869c64a879691389c1d5ddc88952ccce6158da0d845c050821ad508e41dc08ea6ac570c99862690629166ae5a72250727773332565894aba44a4411697016308215234b1770354b0969248bc75a3c9685ab1926b8c98288948cce1d5d21d2ee61d0586804c192954b02eca80eaf0e45a1d16699d262d64d861d930a50492492491088891113a4abd4c5e421199983400a1842ca89b30d8195665d544bb1a3c2d3523c5ccae323bc94f0488a4444ec666d32ea80eb002e0708322772840c473914a2d0f4cf50b6d4a74b6c8e9171c10b091113a4b1bb49baaaa80c283489a3ad0d401559665c3a4ac9b243b25e1c5c39dc9460c22228ca72b4f556f044448e8802a40d2670250020d5974e92a4cb2f748ca778f670f2b2e9281088c11112329aa3dc3302baa33200c81da4448ad308392b1649dba4d5259cbb541e3c0d29e14c06222266668d4d144aa8a444408c8032e04f4b024a82167586b50f6c84e8d3714d16b338ed70730221111222246637a6c454b24330555019805a67a13751082a9bca48635984b3799674cb6947b859a085848889d158d59ddc95405e01644d92960430a5deb1ad66124d921e10eada6e8ea183161153368997aa76a8424a5759902840a6231b4701903988a9c5b7646c35582ba7627c45ca198000000cc5a29e9aee14888610c250ca9f115ac944248e61ee4519eca9a1d46144cc519601ee506631357722689a8753414555870124054132049537a70c9b278a9426a8bc9b19836c7a6ab694112ab119993b22213bc3b188a044ad52280d182149338e02d2d9a43d34d8e538d46345bcdc4e31a59500686268cd04eeb31102a32e024c08626850ae06e0cf176a9256d152b24a94f30aed471010888991133cbb4e3ab2a2aa83c244a300d98425118ac80ca614aadb1e3d45b3c4e43d5b4d265d415009249249249221b112222563333a8648508699015038414397c1206239b9a895a647bb875567a89a4675c7cb98044448888cd621d4d111004c819d140914460a4d0e3195eea69da5a6ad629e70ede1a2021111222244865a95423333019307685413516032c74ac789b56a76379ba58c8ab498628e0a864888994ccda161016600540e9051cedd08188e69b21a964eadd5945e2466191f22e300000111136b8a464b4c13279217a50345a74009613cb49683c257a5286684b82a673c858e0a6448889d8d1298e1c21a005c110c4d6a1648189225ac6de98d72a15dd85668e5e132a30211112222364b44955568a3733016a4973401a031824c037a59c6b89b78968b5cb8c7a6275940c4444cccd1d5162aa270888825a005c819215c4964428d72eab12d8a592de9dae612629d4e12603111133334759846945a2222076701a2062854125710b38c3bab74695a8697c7c69894ba598398113333111122452acd245919982080b986422bc98833192e5a265b8ac4d453e54e0dbd5c9c294b0c22246a68e4ccf3051494028a144e5261522f6610b4f0a8ec4731296a32d7188d870c21444411115338593a976a122207350462078569429b4021867caca53b7687ac2a35cb98693a589a184450888dd18ca50dc8dc05c159211947006249a82ae54cad1a2a54e9e24d605ee61800000331747a7c4b8622216b5c79532aa7184925107b37909927836b65245468a131b468a80960c8984d4e1a6de6dea1051556e5c061008d8c811d49d0c2232af224699d6f29a96685e591a4a5855992544815661b79b33344862702a3045151b3709204689cb6281c9a7ab38c18b7a27537649612238683222557777496964444019685b015a0c313274908ba8276c5a3b4c8a456861c9b5193bac729e0d8984ccd552de5e5851d4c056810c5a0a5201ac0edb169d0a6ca552a11e85d608e5e2055315636827749898141a701260354532647057067bbb18a29439a292438798148a5881221111222284cc7c9358423337479bca018603b75813501c902c3aa4a89b56763b46458a97b46a929e000000445cce0addec891c25286a1494d84924024496e4dd50499ce28d1e195aeae0e203126233355488496674183015704316529480230386958a7129cbab57b6489ab7ac9881249249251111455247866629c879333330bb9a017305322836b110b56a6c9c9425876479ca8a4b772a498586a2155555a111a1ddee270604d1128048ca58482c6914d1dc0271a288eda272ea46ea9da2f14d250311113333465785a74bb22220974016207c456125910a35bbaa84bc29a679587894c94a683859808444488892550ea1316c8ccc1a10065c0e99644d58420aadf2b1d22965aa51ee18d25ed96e0a605855522224c3396c76a8421a10484601a208b635c19450723c97bb5487ac6ac1b89691873694a79c000000cc5da2a994d9888850ec252ca949e158904264e99e645d8eea9921455c6ec4d1e02165032621353869a79b7b88414555a6601840a453204752663088c9ac891b676b3c5a7cb179427a2980000025aa5c8cc95dc6508445b21262cd8ad5ca040f28dc1dd92496cea915a715244592b0c250447064ccc4ea8f451690ac8880226f2602ac06964b09427272c11984f22914b0e523596f374ad9653c18888b1bac21a2b42a22c80b901933194248088322d5dacd43bc2d5cbc1cd323d14c309108889111233aca523c3119983244cd00c183b22b89a80ce192c5d35a52be4365cbcdd5c2632d494f06a4426c6b093150aa290d202ce04826a548e052072b910b46c9296cd70ec3094ef451028aaa9c33ba2214549a0aa80b18218c3152102a832393cc18b55e44d95b94cc5bbd44404326644c4aaeeef4d2b6828814c78e6602b014824b28e06e784eb8b9034936d72d518d75108d7145402492492a9337118758a9b3ba2222220000001487916416c9756a203918262504c7a395b3b978c84cb5a754ac1b80aa0444551a272d722e8ccccd1111955405808a8c084d054d01ee5b16a62dd15a9d8ae621f29a661e6811115649a86a8953333344448660150223702134163407b98b52a96756ab984bca9785cb78b96155551119ea1cda0ccccd05e6a540480a9840a0d156cc32d2adc71a25a1e68a46a31e4d2f19e58689b24a589a8a5445555521112333222014708763495163204302a1c95ba487b36a98bc7bac6987aa02e65ad6aa95b1a72c11110c444da168ccc0611e6c489d0668e8002196f25e095d0e28b15971ae2a4ca887999a5878487a9aa444140561351833301320657b29409838ac7a5127968b65a2bc164bc83b45ac6a01333c2bd14d5e43c61a2228088ab331aa9809a4d95013a0b32d38654658a29a95a453cdc1c941e3c595107069396eef51110a2a0c282e88024a14a6c470a06e8f1582f7928d5057225374c984b36d202a8aa5c77679b2cb83444501115396a355301c4738122741aa5700b03b59c46868a49c3b676b289c892a41dcdca56ce16a5e5955185186910048211940c9d65e9326b1a054eac92ca464c9e2a2da2f2484924d332b510aa8f528ce888a02236f14602464eca05283366a8194f6ad3498d8e477162f074d97579381111329a54c51b4a223abacd013008ab818da39125864ad30c1cbac1a45b3c1d4ab63d4612cf2b06ce6d10a28802a2c02484c86064e812d4b37636a7094eb0d2e54f36714b18f100888ad9111299e2e460005ad25b8cc4d0339b0900ba163a42a01cc9ad45d324431aca5014811494566eef17344a2a0c28c2e88024a12a6c650a14e8f78ec25126f5730929582764ad391244c223d1bbb9c54c0aa80b20ba2009284a9b1942823a3d638e4995b435c14d15e4e542c9b48092492492496040008948a46488a14ccce2e161029999811d00558edc50d9248188e7229e5ed58962deb2d46a10729d162f2782662225a437ab9497088480150334171a865062892c6b3a246995b374a65741987579a8c0904889dcccda121c2665805c0cd05562508188e5e91c5a90a2ae171ae8563219e4dae2844222444e8b477353284aa8aaf110028c10b6634b02f841172138ac52f4c86c86f346d748f9053010891122341ac4a92aaa80cb843b18a5a882132b2ca55a11cc3dd541dcb31d4c394206a6b06d14ee6e888b213252ecc300240e6ac2972ca096f868b9586a56317585524c4d0335891302a9ad54c13b9ba2245824223330b009039ab0962328253e5a532c9c161c094db918dcdc4d4e2cc092088a1a499293c43ccca292a819980cb0123b5629884214cc448e252bb15ae539d45e5c39b53cc06224671084f3328ae128a02a0c846f4d7220c7127250356906e984ad42af0b64f570c1409113b199b3243822300b819a0a92da40311cd3458cd2394bdae53b0ac4cb3c54208444888b0f306f0b666666a322f48034c0ed025662498806a6137348caf596f122b54d19730e5342088a22cbc1bcccad1bb1aac28bb200b1039c1161a88da04dc85d39e322d233cc2b5341dd14d24d0822288cb2e70e72c6d06aaaa30e02c40f264546a2f080a90163692d52cf570b5691274c57592c2a92a24953b23cccb999a208ac580c1822b09498ae6204b583ad11c354bc15c133dd4489db24b092abb199e3c44454d550212220088832b90091c5aa49d20ac861c524660a295d33cb3de492b493e3d5d10722266cb12928ea88e8acd402e410c246408a35660f73508d70d344eb506ce92b570714444299bd3d4d222a22208b380b184390994a0c459822033d612cd35bb512cdda8b394c50999a5555c92221265c8c1110d45cd8598cc04aa0e904a51598f160002e9325e1eeb04b2de5ea4af231690353359788548a774846151501720924132b403509b7ca7689c43296b1846a56a859a38a19899615c9f1def121011110d464d59cccc06024d684b1059c2d5d122d6ca9b2df0a258a462b2ae68f290492492c08001128954488a24ccce2e161019998229005d8d6851f1a948188e56266d4a62dd30711e2edc6924eb26026622287333774870814018033415697a62062395791a42b8459a17a58bb67834b8408444889525dad5d5288ccc1110068c20e59d44d0414a5216704ca95e2d921aa5ef299a0a4044342229668365559509bb651101208346147cb140a26c25572933987ab863a57a9bca73900884b1e298ccce1969e911100185405d0e4854a0d00a6f0eaa026d91e99662d865d72d5a1e6503111335766687555944459a876012408a3932140160365b52817457698792bc7bac92c8a900c444ce55d25d25621d1556a4058810dc8c8114468c15aadd2e2251ae9619dda6a0a68e30383375abb8976aaa41405116012425436327403605ba9c078455a87691b97629ab88c58c11d95999d32aa2d3321034a8088555200cc3a58c19628dd039ace655b253c4c312a3bcb6145a1cc084e6892caaacc66ca33403010a4e28640a27520a6d324f544d16cf3159428f690013bb9112d2a29c53c43589a20c0ca300db0621c92b983cb012c62c239de54b40d4e59a1dd5414c09251111756e4644d2932c8d2c00222946f4802ea54a2650c11499653940ad6f19926e6f7948f28ca76b1442ab8a9b32a342440a430bad009903a89195a03d01dc4c33b251acd395c9a2d234de44c50c2e2b04ccf3074688aab02c02480ace6656802c10d2f5913484f30b744e273476936b1428999333688a8c5222541504164174016304b572385099693822cbac9acb44678a51b5c7672b961244d1215560d8e1466805c9d1848d0815a6a114002a19ee1c9e064ea8d66d91f8077722368858aa7530a506176884401b24439132cb17846287a863b9c5c4b5a69c5b9c1395a96124a68a995da6665f2e22111100145895a88804d0d51c4e502a8ad6623015ef1a85a0d6ecb29b2c5c9e268863639528768793584555770124054613208537a90b69ba893261274aca1257a1b948881c444de555156e06a488881205952c18c81ca18e688056f1d4716ae11e98ee6e529920e6b21e583441559b333355bb75680914a634401620a91772b80434853b5ca982c6b7a8a8c66917c8c2596120ce59891dd2e0a21554058c5ccc04942551d0a140dce9923306e49a18a26aea72c6af26da50 []
private def s2 : State := ⟨[2116,2082,1344,800,2561,225,31],(readVec13 [0xa01500650124090848224092028c044422111048814406121088842420a0a104882140c205102464030418109804882421120888,0x3401840c10604301124091048424110c08504241480a2050828212809204841900c40610305480a105042811404]),(selectMasks 0x3dcfc943fffd7a5f0a80 initialPairs)⟩
private def t2 := readTree 267 0x400d24924924924924922111122254849a8ba4cb2333333701560948c3671125203930aa758946b64b572b89a6747a8b5897a0044444cc9ddda11a1cd11109024d42895e1184500e9edeb22e5949a4aa0d6a6e1a490edb14a5025a82224447b9b385233333014607561b39a7a4203830486b9a5a5927861798b98b15457c920844488a51e99f2ea308ccccc0654210e30d8585082dcc2ad651ea1925495da26e56d1daa0a50387133385244279555048414015067426b49a7303455b3c9182b7a6a57139298a219a68cb2940844488a51de1d920c8ccccc069421252cd4449882a4c2a9a5d162e119e895e6e19a4d5e1a4833333b5821546a45242444411511079806829c47133803b0a8524ab6961579ba5726c7925acb619c14a21a449429aaa8bd55888888a911024304b19a0b920bc8658855463494abc65c1da53b153d9d314f04222444c906d52f44666602ea12913026a24841574156c86af492ce4b0cf36e2a6d29142442222444a90f6ae6b17446666688e030c1358a26e8252407661548af0d3692c4d1936f0ca95992f3c1aa8999b54a24cc3ab0533c00b012b9190da2d01a42ca564358bd163a44a2db8d4b44c5c70422244528f0d0692646666032a10970826a24e4072e154f308b6c86c4aed536c34ad0f1823116133387a444ba8650a27220959017246521b2991003483a4a5a8b76c987c365c67bcb895765a9e189d8d8c912995520d2214050c14c886e25d9cc16941244aad1d9aa472c625ee60b15e2852a2229328f4a54b0d0e6c666608a802e6116c54648221378f8d8328ad0576f0b251448eb6d473153c18d4999929223442a820a200a83ba113ca44b01a299515d0b4be432d0c9b544de32c61c608844455ca4dcf08da2265998d9ad5d54050116ea858145816e4a625cacf22924d8b2d1e8f0b2a2d1e288375a3336c64498576097980160275231a915b03484856287915ba6cba738a297bb46a48c0044469527258cd9dd99959e92e8ccc0494a2d0858ec4c201dcc2d531a2aa62d5d32628a55932a1e680411114426576896786963355559484012307432138514a40b7b0c9b28673aa792c85ac9ba6892cb5a00000004c552e2dc9e0888886f0599925a8eaf115c984180e4a4824d46de92215c4ea916e1dd3212168054426555a7279bcb66a333333011149b794401a8097226311493450635a8971cb87c5a6a29b8c76bca8c82ac1249240000022290ccb0f0ce82444454e79326374e98ac4b8121424f213148e6d6b08426cb175670a8c8f940108889112225329acc1199983480a38339c289a80921541da5b43e4cdb15435cacbad5a3d64a042222444888d52cab0466660ca028e0d06f226a03485507096f0d8b3530c4d6eb4ea937945280000008894323d26310a1224c2c98dd3c2b9e21b0058ce604c5123b5ac120ab193d2d4153aca00000022270d478c88f028684b0ab24374f0ced68aa012351213046c978b04a38c64f5448796f30491111c0a9ba99a2a1a208c4d814303d0bb623095948218520d3ac2a1da9bc5ccc5d2b538c908222288caa7130727066aaece02c40e7485672a2e280ae0b04d34796f7137490c51735359241111120ca8bc89bc99998c322032d0261ba91bc120a06584e5d0b3ac2a45d0b2cbb1dc4c149092492411114247a293b9ca874553550227018603456c592112043859ab679ca3883cb7472a96b8b57a639e1e9d5e26511691aa19998c444048ca0d501d805c658250a629cd6eae270a152adc6d494d24031111333b52444aa550b586078015647622916a7100345a3b87265c45c398829b7a9ba8ac2940000004449d90a921a1c509115de4c6ea2f18e50dc01465e0262891af15d8871896294caaa32580000011126876a724c14244578931ba75b639438085169909ba276485a63521842a5a28c709404d990444e25e09eb28c4888a5e6012d418d55909e586c43302aa4dd1a2ce29ec7262e9d0a0d66053222553767a4b8444448161a016908933274182a2504b0aa3456c97c6a516738b9a7658b921488c9559cde9ee1111106059405a4214cc9d060949412c28699ce26e5f1a94d2b269daa2e48492495550650592221e659988888824ccd9140d88145c68a0d60c261ae690deb091ac6a1531ea5c6b2d31e69051111255446769aaab33330a820143028957c36011456cba47294a367825b2a79b69b84985940c4446eca50ccd9912496554c88900541da1dec54084e2cd81b0a26916a614ed91f26b2920a5a6032331557677996a94149868b70154027632a48037357a59a12b68487c1256a58b16943c9292198c4d6089a62dd4d0515561dc0490151cc81294df202eac85e250a2685b1864f2b1da66ea486666244497a3a7999751330185a8655015406822473a066c54a9c9187bc3cb35173abc82917b9b29e24e6a5d552888955d1a22209dd0515005009d8d8f201e56414996c4ee1d2d1868a684ef062b29ae7049249231111333749846aa95622222076775a015208973c26711303b54aaa476b9858c42b48ca69546cb897a2084446888d90cede91895142220059425169c56204c08e0f2d9eae508e5c99a6e2d299d65ea502111122235433a7b4707980556019867454a18a51002372c3cb7a9486b723956b8acb6934594095554889e45126dc5e49e44ccccc16a12c59315b0c00091eb0e11e6c5aa2ccae5aa3069da62e6041111445268798998a3555777012306354203751144096a58c7649692b826abcab8c32b959210444512559da1e24d8d555da8048c20d5080dd468502e695ee5a28b2a0b2e51989e4eee164800000a95b32375c5562111bab469842819742710b084507b86539a27362aa6279315393c192122a92a1239334544d59999808d43b280c98523a15988ab28235639d58cc4d61c93c2dbb415ce424e0aa6ab0c44ed70e68830c02520748a64e820acb195653682ec744f0e26d7508d5370827a262747a486b599cc011103302772034188215461b3273078cc92ca549b6c9b6846a5b3b5a9569c0404440c21a9cadc09d0650d68820d964920518da666941cca0588162c9951e85e2104924924822231124c888ea56ed44eee92d30a02606ac462e122b15098178d84f67536ca914b44f1254d9973403330b2a9c42224a94c2a1a3c3b80983ab110da03b202a4c54395d49d4a9de50e5c995463594a09999a488910e24de9510a8cc10405481e69658c518dc812e906e8dd626dc8de2ae16471b21a50711143359459645605b013027426321061893767ac8a5974329684a89581a54ba8208444488a512952660c8ccc2120059c0f1d584d60480966ce9ee52a15a92d589a90df2ea62e502344422237659689a7c11110778704a1051b6941674232072bab9364a585783a295b8a896c35980ccc8599569e61d5505259da2c05500924ca9200f0db156546adda19e04a8aa6205e90ee4a480000069732324761722111c538598b267b4825103083107a9b72a634a34596952a169a647921995aa220cc8ae2d54c1ddc8455998c04c08a92d21e4599c20964f2dc66a962f24525e6ad0d7122704928888aa1b3abd1c4c5911102243b00c902931ad14208a62045bbdb1d4e44e1a5b63b1c5d3dd2cc0222230c712aaa71384c4e8680e408d356a304082a0cb7195706f2c92c654f18f72474b181a910b1ac544cba8a43480b201421a95a3814d1d5cc0adc1bcb9b360bd0c32a3d1420aaaaa6654c8cf13282ea0246090ec640822b4c61331344cf0975092e854ce3516b0824800000444ddf2d61ccc4889a8e12504aa8955f091824206ce66e0e91d58de05adb2e951882165800000111275ca4b527124879321a874563a438009167997623854a7b166cb25a4b0868a1a8445556a4d89e22a40890d00540d89de984a105015a9ee728c62d2e6158d272f09e5e3056222546a5798641385a014305a346271902ab8b99c16a7389a85477186b714b32841249249294436ab6593563bbb05555511111104934047279a82b514410a9b80ac65ac987b6923368c2728367cc18a804445124d4a5dce9ec154d59d999821019d4c869586412725d26d4e904aa12f30ca1ea30cae9e6041118459753a5ba33333922245840286076921b3214340a79093c4a65b7a8a875b48659cbc719811dd1254d222268cd8d5455d1a005881d144acd5e0e026602dcf1a92a450996ae18a468f29650a4445956761997375392224868045022831103248a0a9b9c84638577915a6653b7168c3ab194124a1de6ed12222a565cccc4cc18551840508194a8a4c1eb12e17212cd9d96ae2458e6b14a5f11f22683a29337244489550562608101564a6213746ba00345c577289cb8153921a788962ac38a04444cd1088951255989a41610218c1ead45cd80468c91ed259e8a168e71e2e566d215aa3852335274989474444115750170664313290135a5a8c87b24562897aa619a897b2b938814a1589de251111290456a0058c214c4c9d055ad812831f2954a5e1a8e0a5e505a2e6204922222ab3194b51db29999808bb54bd03ac05c091618a5202cb3234629a4cde2cb95e538d1465c0ce10430674f4e8e8a82882f2b4026c050ca6588112e76931496c64b12cf458b6ce335539141aa99b339b932b2208cad00b203c21195a0ab8c035034bc5a1d4148c9d4492d353dc306c66b652e88cc888a2a340240eb0826409074614c8d6b370474c4e24f2b5370cf190c031312c94cca4654023a21aaab30b31980d399e2094a2b30184c5d4da163c0bc5d6410d3dae25e42d00922112a2959924a75884434405535773173018603267294517c0a986c84b5889a23b35b4c7167ab9ab9a224d8ee9a65e318d05014545c0490951e0c9900e32e42701d9156a26c85a8d5dee99d6e288276b397888947a3111105566269205310a245437152680c8aa99b71ab5697c4b326493784c960d554699cccdd21ad21d00894d8d80984121ca86d014e968ee59f2162d26b25e906f20a725e5049363634bc344c95951a22180889bcac9980ba41aa11320e4e1cc00483d5aa35289d3d9642d953b42b500eeef0cd2d0746280a2a2e024850a8664c80f18b21360ad56f370d42d47054728f370c1199cbd4115b43384000bca2d28da1d00882b311849ae0c922229c3e593c53db65ab53c65cca1514b32ce67310508280c2ac2eaa0248148c6650814f2b27198d34f64516a2d658eeb9736724249a22554d998aa5ddd105016d44e7060cc071022ca89916214159de9eca63170deda70ea46e4a9289a801141336bb75a5a708952224444608302569a1370214163bacb695286537a498c9c8b7a5769211554ce1106c5dd825c08815215824e89d8844edc96240d1ded64e29a1ad2a32ea451a3186487727596444558880446618795601303562132a4175405485a79a3b2b689acc21aba69c82901249249248c4444ccd9157196ea6c888888911651218061c25a9049d05a0c2cc82a995e2e52f1ced72a61e295b324ea000000331548a4a8758222222cccc596b3a715478261093ab4909b5678164713a824b31568ba709a1695568da262dd25a641111082044404c9e8a14e52c540d3225e1aacb0ea5acf2f1ea5871ad49268488d110888de5565ea5dc44444561e0105814ee6d05a12881cb02b0de1ae5e8d49a6eb20e271ad66838673338624425b560986901904a62131c9570348a27bb8a795465973275451b268a88249e4ccc92d950d122092006015588646e0240e91cced491a1d91e26a8549f19ecaa184111144598938a37b33a6357558a69016207254213b5194074a0c5876b97864a8936b623b89c759c1284451299659dd958d8cd5561224048c1d0d8ace145d0329c2c6a62c926ca3172a20996a65ee60771124468576899883833555649702430b7311c3a51b405a9092689ba4ca2679568ac2c637ba9812a212292c413e54d4c9999998488a545d200c303ab0961c8a522849ac53dcb8cade415be55b514633e5206a666af30cb12929088c342a02e4144906529606af738f254d8d12eb62d174a28cf7471824aaaae44554cd19795408688802220eac60265172e854822b20495514796cf37238ed1966af872cd374423088a25bab29ac1c99b2ba00b903218c159c00a2549d64db3943cb22c1cb92d44e52c5134a4a88cc532e6a666622ce02c8150e4852622b080780cb4f9717152c56b4ee62cf1314252333255286888677a4444448aa13bc6301b907a612549a3c350a40a726bc5b8759c96127b1c49678a21488c9559ce1229d1110461405e42118cca92449541ec2a5a29ee1eae54d87051a5a0a28933536882599b28ca5111110000026348225473a1b964ca710038289757742616289ac354acb4a65bc9c0aa124923811c833847779bc9922522444546580160758a3392041a63790241895a69b2556abc28ac1b67b49e044444cd2599692ce6488881d15c2248169ecd84a1c40ea66e629195d610b195ed2d0e319e4841111445268798998a3555777012306358420375114096a5c749692b826abcab8c32b948e1044591155d9e9a4ccd5d460048c1cd59080e146102e696a5e0ade4aee11849aa61a9628838185651b63ac322244485079204521310274894036cb753986ca71817a6995625a48a122a92a123944cd5539999830ac5e280b984230a151c82e2a4d53d5c30e49b9345e5b093e4c24b06a626b164ad2f2e834c02480c8e2a650f406d0d759708ed251442b272f0b286fc1111100021d3a643e0888a1adc15dcab0d521abb48b8115824cc9a533c3400d1ac3b2d9c6424b0924927555247243888ba6391111104344970591071622a1845c07898b3643a7979a82bac63526ab3b649c10444a15a29112949c1dde65a004c0d58a4c51ee46811ede9618e8a3159256cb18ae0a52387111179726333b525644443969201403562a7814091a73505a5268b9c6ab73982bb8296a5920ccc855599dea26a90529655a005900925ccad200e15e9e9a71615e04a8ae59866d0f28a38000006965335271242111c68498bc674a5328109931075765a9bb42a397452162a6308a08888910d55ddcd5684444121518a822e41058ce706209c11d59586e926a0deb2e6cd5ab09f258422224436698537ca11110376bb960261041785421a02b645ca6a539b79b53783b8379acc8496104444d1264d55a9d822201dc12cc06495cca98862dc6c115b25498d2f1a92cf225eace29f250 []
private def s1 : State := ⟨[2082,1344,800,2561,225,31],(readVec13 [0x9014602221108882440a203090844421210505082441120850308144091900c10604301130091048424111208884422141090844,0x301124091048424110c08504241480a2050828212809204882420c80620308182a405082821408a02500a8032809204842411204,0x3401840c10604]),(selectMasks 0x3dcfe943fffdfe5f0a80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1344,800,2561,225,31],(readVec13 [0x841414209104482140c20510248113201840c10604301180498048824212089024482221108882428212108884241820a1048822,0x1420a084a024812209083201880c2060a901420a085022809402a00ca0248121090448124051808884422209102880c242111084,0x1a00c20608302180892048824212088604282121088520288]),(selectMasks 0x3dcfe9c3fffdfe7f8a80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h18 : Valid 7 0 s18 := checked (dict := table) (targets := []) dictProof t18 s18 (by decide +kernel) (knownNil 7 0)
  have h17 : Valid 7 0 s17 := checked (dict := table) (targets := [s18]) dictProof t17 s17 (by decide +kernel) (knownCons h18 (knownNil 7 0))
  clear h18
  have h16 : Valid 7 0 s16 := checked (dict := table) (targets := []) dictProof t16 s16 (by decide +kernel) (knownNil 7 0)
  have h15 : Valid 7 0 s15 := checked (dict := table) (targets := [s16,s17]) dictProof t15 s15 (by decide +kernel) (knownCons h16 (knownCons h17 (knownNil 7 0)))
  clear h16 h17
  have h14 : Valid 7 0 s14 := checked (dict := table) (targets := []) dictProof t14 s14 (by decide +kernel) (knownNil 7 0)
  have h13 : Valid 7 0 s13 := checked (dict := table) (targets := [s14]) dictProof t13 s13 (by decide +kernel) (knownCons h14 (knownNil 7 0))
  clear h14
  have h12 : Valid 7 0 s12 := checked (dict := table) (targets := []) dictProof t12 s12 (by decide +kernel) (knownNil 7 0)
  have h11 : Valid 7 0 s11 := checked (dict := table) (targets := [s12,s13]) dictProof t11 s11 (by decide +kernel) (knownCons h12 (knownCons h13 (knownNil 7 0)))
  clear h12 h13
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 7 0)
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := [s10,s11]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownCons h11 (knownNil 7 0)))
  clear h10 h11
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := [s9,s15]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownCons h15 (knownNil 7 0)))
  clear h9 h15
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := []) dictProof t7 s7 (by decide +kernel) (knownNil 7 0)
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := [s7]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownNil 7 0))
  clear h7
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := [s6]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownNil 7 0))
  clear h6
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := []) dictProof t4 s4 (by decide +kernel) (knownNil 7 0)
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 7 0))
  clear h4
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s5]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h5 (knownNil 7 0)))
  clear h2 h5
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s8]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h8 (knownNil 7 0)))
  clear h1 h8
  exact h0
end SupportCertW13_H222d1d

open SupportCertW13_H222d1d in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222d1d : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222d1d.solveLeaf _ initialCheck_H222d1d SupportCertW13_H222d1d.v0 L hsize hlin hL3 hhas
