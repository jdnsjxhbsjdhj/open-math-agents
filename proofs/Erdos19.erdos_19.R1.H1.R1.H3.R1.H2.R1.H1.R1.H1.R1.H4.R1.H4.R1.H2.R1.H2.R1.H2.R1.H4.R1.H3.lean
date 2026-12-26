import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3` (`n = 13`, 1x5+1x4+3hit4+tri+{1,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222d3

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

end E19MaskW13_H222d3

namespace SupportCertW13_H222d3
open E19MaskW13_H222d3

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 6146 then 38 else if m == 800 then 37 else if m == 1344 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6146 || decide (rank a < rank 6146)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 6146) :
    rank a < rank 6146 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6146 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6146) (hne : a ≠ 800) :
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6146 || a == 800 || a == 1344 || decide (rank a < rank 1344)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6146) (hne3 : a ≠ 800) (hne : a ≠ 1344) :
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
  (s.fixed == [1344, 800, 6146, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1344) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 6146 || a == 800 || a == 1344 ||
        (a &&& 255) == 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 6146 a) || !(compatible 800 a) || !(compatible 1344 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 6146 p) || !(compatible 800 p) || !(compatible 1344 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧ (b₄ ∩ b₁).Nonempty ∧ Disjoint b₄ b₂ ∧ Disjoint b₄ t₁ ∧ Disjoint b₄ t₂ ∧ (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, b₄, hb₄L, hb₁5, hb₂4, ht₁3, ht₂3, hb₄3, ht12ne, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, h41, hd42, hd4t1, hd4t2, hall_hit2, hother3⟩ := hhas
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
  obtain ⟨z, hz⟩ := h41
  have hz4 : z ∈ b₄ := (mem_inter.mp hz).1; have hz1 : z ∈ b₁ := (mem_inter.mp hz).2
  have hb41_eq : b₄ ∩ b₁ = {z} := inter_eq_singleton hz (lin b₄ hb₄L b₁ hb₁L (fun h => by rw [h] at hb₄3; omega))
  have huz : u ≠ z := fun h => disjoint_left.mp hd42 (h ▸ hz4) hu2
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
  have hzv1 : z ≠ v1 := fun h => disjoint_left.mp hdt1 (h ▸ hv1_t1) hz1
  have hzv2 : z ≠ v2 := fun h => disjoint_left.mp hdt2 (h ▸ hv2_t2) hz1
  have hv12 : v1 ≠ v2 := fun h => disjoint_left.mp hd12_2 (mem_inter.mpr ⟨hv1_t1, h ▸ hv2_t2⟩) hv1_2
  have huw : u ≠ w := fun h => hw_not2 (h ▸ hu2)
  have hzw : z ≠ w := fun h => disjoint_left.mp hdt1 (h ▸ hw_t1) hz1
  have hv1w : v1 ≠ w := fun h => hw_not2 (h ▸ hv1_2)
  have hv2w : v2 ≠ w := fun h => hw_not2 (h ▸ hv2_2)
  let partOf : Fin 13 → Fin 10 := fun x =>
    if x = u then 0 else if x = z then 1 else if x ∈ b₁ then 2 else if x = v1 then 3 else if x = v2 then 4 else
    if x ∈ b₂ then 5 else if x = w then 6 else if x ∈ t₁ then 7 else if x ∈ t₂ then 8 else 9
  let S : Fin 10 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 10 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => {⟨1, by decide⟩}
    | 2 => univ.filter (fun j : Fin 13 => 2 ≤ j.val ∧ j.val < 5)
    | 3 => {⟨5, by decide⟩}
    | 4 => {⟨6, by decide⟩}
    | 5 => {⟨7, by decide⟩}
    | 6 => {⟨8, by decide⟩}
    | 7 => {⟨9, by decide⟩}
    | 8 => {⟨10, by decide⟩}
    | _ => univ.filter (fun j : Fin 13 => 11 ≤ j.val)
  have hS_pw : ((univ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint S := fun i _ j _ hne =>
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint T := by
    intro i _ j _ hne; fin_cases i <;> fin_cases j <;> first | (exfalso; exact hne rfl) | decide
  have hS_cov : univ.biUnion S = univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact ⟨partOf x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hS0 : S 0 = {u} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; simp only [h0, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS1 : S 1 = {z} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huz]
    · rw [if_neg h0]; by_cases h1 : x = z; · simp [h1]
      · rw [if_neg h1]; simp only [h1, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS2 : S 2 = (b₁.erase u).erase z := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x = z; · simp [h1]
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁; · simp [h0, h1, h2]
        · rw [if_neg h2]; simp only [h2, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = {v1} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huv1]
    · rw [if_neg h0]; by_cases h1 : x = z; · simp [h1, hzv1]
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 (hx ▸ hv1_t1) h2
        · rw [if_neg h2]; by_cases h3 : x = v1; · simp [h3]
          · rw [if_neg h3]; simp only [h3, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS4 : S 4 = {v2} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huv2]
    · rw [if_neg h0]; by_cases h1 : x = z; · simp [h1, hzv2]
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt2 (hx ▸ hv2_t2) h2
        · rw [if_neg h2]; by_cases h3 : x = v1; · simp [h3, hv12]
          · rw [if_neg h3]; by_cases h4 : x = v2; · simp [h4]
            · rw [if_neg h4]; simp only [h4, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS5 : S 5 = ((b₂.erase u).erase v1).erase v2 := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x = z; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, _, _, hx2⟩ => disjoint_left.mp hd42 (h1 ▸ hz4) hx2
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁
        · simp only [if_pos h2, Fin.reduceEq, false_iff]; rintro ⟨_, _, hxu, hx2⟩; exact hxu (mem_singleton.mp (hb12_eq ▸ mem_inter.mpr ⟨h2, hx2⟩))
        · rw [if_neg h2]; by_cases h3 : x = v1; · simp [h3]
          · rw [if_neg h3]; by_cases h4 : x = v2; · simp [h4]
            · rw [if_neg h4]; by_cases h5 : x ∈ b₂; · simp [h0, h3, h4, h5]
              · rw [if_neg h5]; simp only [h5, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS6 : S 6 = {w} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huw]
    · rw [if_neg h0]; by_cases h1 : x = z; · simp [h1, hzw]
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 (hx ▸ hw_t1) h2
        · rw [if_neg h2]; by_cases h3 : x = v1; · simp [h3, hv1w]
          · rw [if_neg h3]; by_cases h4 : x = v2; · simp [h4, hv2w]
            · rw [if_neg h4]; by_cases h5 : x ∈ b₂; · simp only [if_pos h5, Fin.reduceEq, false_iff]; exact fun hx => hw_not2 (hx ▸ h5)
              · rw [if_neg h5]; by_cases h6 : x = w; · simp [h6]
                · rw [if_neg h6]; simp only [h6, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS7 : S 7 = (t₁.erase v1).erase w := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x = z; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt1 hx (h1 ▸ hz1)
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt1 hx h2
        · rw [if_neg h2]; by_cases h3 : x = v1; · simp [h3]
          · rw [if_neg h3]; by_cases h4 : x = v2; · simp only [if_pos h4, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => hv12 (mem_singleton.mp (ht1b2_eq ▸ mem_inter.mpr ⟨h4 ▸ hx, hv2_2⟩)).symm
            · rw [if_neg h4]; by_cases h5 : x ∈ b₂
              · simp only [if_pos h5, Fin.reduceEq, false_iff]; rintro ⟨_, hxv1, hxt1⟩; exact hxv1 (mem_singleton.mp (ht1b2_eq ▸ mem_inter.mpr ⟨hxt1, h5⟩))
              · rw [if_neg h5]; by_cases h6 : x = w; · simp [h6]
                · rw [if_neg h6]; by_cases h7 : x ∈ t₁; · simp [h3, h6, h7]
                  · rw [if_neg h7]; simp only [h7, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS8 : S 8 = (t₂.erase v2).erase w := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt2 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x = z; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt2 hx (h1 ▸ hz1)
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => disjoint_left.mp hdt2 hx h2
        · rw [if_neg h2]; by_cases h3 : x = v1; · simp only [if_pos h3, Fin.reduceEq, false_iff]; exact fun ⟨_, _, hx⟩ => hv12 (mem_singleton.mp (ht2b2_eq ▸ mem_inter.mpr ⟨h3 ▸ hx, hv1_2⟩))
          · rw [if_neg h3]; by_cases h4 : x = v2; · simp [h4]
            · rw [if_neg h4]; by_cases h5 : x ∈ b₂
              · simp only [if_pos h5, Fin.reduceEq, false_iff]; rintro ⟨_, hxv2, hxt2⟩; exact hxv2 (mem_singleton.mp (ht2b2_eq ▸ mem_inter.mpr ⟨hxt2, h5⟩))
              · rw [if_neg h5]; by_cases h6 : x = w; · simp [h6]
                · rw [if_neg h6]; by_cases h7 : x ∈ t₁
                  · simp only [if_pos h7, Fin.reduceEq, false_iff]; rintro ⟨hxw, _, hxt2⟩; exact hxw (mem_singleton.mp (ht12_eq ▸ mem_inter.mpr ⟨h7, hxt2⟩))
                  · rw [if_neg h7]; by_cases h8 : x ∈ t₂ <;> simp [h4, h6, h8]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 1 := by rw [hS1, card_singleton]
  have hc2 : (S 2).card = 3 := by rw [hS2, card_erase_of_mem (mem_erase.mpr ⟨huz.symm, hz1⟩), card_erase_of_mem hu1, hb₁5]
  have hc3 : (S 3).card = 1 := by rw [hS3, card_singleton]
  have hc4 : (S 4).card = 1 := by rw [hS4, card_singleton]
  have hc5 : (S 5).card = 1 := by
    rw [hS5, card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, mem_erase.mpr ⟨huv2.symm, hv2_2⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨huv1.symm, hv1_2⟩), card_erase_of_mem hu2, hb₂4]
  have hc6 : (S 6).card = 1 := by rw [hS6, card_singleton]
  have hc7 : (S 7).card = 1 := by rw [hS7, card_erase_of_mem (mem_erase.mpr ⟨hv1w.symm, hw_t1⟩), card_erase_of_mem hv1_t1, ht₁3]
  have hc8 : (S 8).card = 1 := by rw [hS8, card_erase_of_mem (mem_erase.mpr ⟨hv2w.symm, hw_t2⟩), card_erase_of_mem hv2_t2, ht₂3]
  have hc9 : (S 9).card = 2 := by
    have hsum : ∑ i : Fin 10, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    have h10 : ∑ i : Fin 10, (S i).card = (S 0).card + ((S 1).card + ((S 2).card + ((S 3).card + ((S 4).card + ((S 5).card + ((S 6).card + ((S 7).card + ((S 8).card + (S 9).card)))))))) := by
      simp only [Fin.sum_univ_succ, Finset.sum_empty, add_zero]; rfl
    omega
  have hS9 : S 9 = b₄.erase z := by
    have hsub : b₄.erase z ⊆ S 9 := by
      intro x hx; obtain ⟨hxz, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => hxz (mem_singleton.mp (hb41_eq ▸ mem_inter.mpr ⟨hx4, h⟩))
      have hxu : x ≠ u := fun h => hx1 (h ▸ hu1)
      have hx2 : x ∉ b₂ := fun h => disjoint_left.mp hd42 hx4 h
      have hxv1 : x ≠ v1 := fun h => hx2 (h ▸ hv1_2)
      have hxv2 : x ≠ v2 := fun h => hx2 (h ▸ hv2_2)
      have hxt1 : x ∉ t₁ := fun h => disjoint_left.mp hd4t1 hx4 h
      have hxt2 : x ∉ t₂ := fun h => disjoint_left.mp hd4t2 hx4 h
      have hxw : x ≠ w := fun h => hxt1 (h ▸ hw_t1)
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hxu, hxz, hx1, hxv1, hxv2, hx2, hxw, hxt1, hxt2]⟩
    have hc_er : (b₄.erase z).card = 2 := by rw [card_erase_of_mem hz4, hb₄3]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hcard : ∀ i : Fin 10, (S i).card = (T i).card := by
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
    · exact hc9.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hb1_S : b₁ = S 0 ∪ S 1 ∪ S 2 := by
    rw [hS0, hS1, hS2]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h0 : x = u; exact Or.inl (Or.inl h0); by_cases h1 : x = z; exact Or.inl (Or.inr h1); exact Or.inr ⟨h1, h0, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hu1; exact hz1; exact h
  have hb2_S : b₂ = S 0 ∪ S 3 ∪ S 4 ∪ S 5 := by
    rw [hS0, hS3, hS4, hS5]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h0 : x = u; exact Or.inl (Or.inl (Or.inl h0)); by_cases h3 : x = v1; exact Or.inl (Or.inl (Or.inr h3))
      by_cases h4 : x = v2; exact Or.inl (Or.inr h4); exact Or.inr ⟨h4, h3, h0, h⟩
    · rintro (((rfl | rfl) | rfl) | ⟨_, _, _, h⟩); exact hu2; exact hv1_2; exact hv2_2; exact h
  have ht1_S : t₁ = S 3 ∪ S 6 ∪ S 7 := by
    rw [hS3, hS6, hS7]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h3 : x = v1; exact Or.inl (Or.inl h3); by_cases h6 : x = w; exact Or.inl (Or.inr h6); exact Or.inr ⟨h6, h3, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hv1_t1; exact hw_t1; exact h
  have ht2_S : t₂ = S 4 ∪ S 6 ∪ S 8 := by
    rw [hS4, hS6, hS8]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h4 : x = v2; exact Or.inl (Or.inl h4); by_cases h6 : x = w; exact Or.inl (Or.inr h6); exact Or.inr ⟨h6, h4, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hv2_t2; exact hw_t2; exact h
  have hb4_S : b₄ = S 1 ∪ S 9 := by
    rw [hS1, hS9]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = z; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hz4; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, map_union, hg 0, hg 1, hg 2]; decide
  have hf1 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, map_union, hg 0, hg 3, hg 4, hg 5]; decide
  have hf2 : label g b₄ = 6146 := by change encode (b₄.map g.toEmbedding) = 6146; rw [hb4_S, map_union, hg 1, hg 9]; decide
  have hf3 : label g t₁ = 800 := by change encode (t₁.map g.toEmbedding) = 800; rw [ht1_S, map_union, map_union, hg 3, hg 6, hg 7]; decide
  have hf4 : label g t₂ = 1344 := by change encode (t₂.map g.toEmbedding) = 1344; rw [ht2_S, map_union, map_union, hg 4, hg 6, hg 8]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 6146 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6146, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf2⟩, rfl⟩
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
  have hm2 : 6146 ∈ big := by
    have hr : rank 6146 ∈ big.image rank := by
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
        by_cases h2 : a = 6146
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
          by_cases h2 : a = 6146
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
        by_cases h2 : a = 6146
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
          by_cases h2 : a = 6146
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
        by_cases h2 : a = 6146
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
        by_cases h2 : a = 6146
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
              have hc2 : compatible 6146 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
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
    have hc2 : compatible 6146 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 1344 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 6146 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H222d3

namespace SupportCertW13_H222d3
open SupportCertW13_H222d3.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xac8b975621430b9c8a75621430ac8b975631420b9c8a75624130ac8b975621340b9c8a75612430ac8b975641320b9c8a75642130ac8b975641230b9c8a75641230bc9a875624310bc9a875632410bc9a875642310bc9a875642310bc9a875632410bc9a875624310cba9876534210cba9876534210bc9a875623410bc9a875623410bca9876532410bca9876524310bca9876542310bca9876542310bc9a875634210bc9a875634210bca9876524310bca9876532410bc9a875643210bc9a875643210cb9a875642310cb9a875642310,0x9bc8a57643120ab8c9657431209cb8a57643120ba8c965743120abc8967543120abc8967543120abc8976543120abc8976543120ac89b57643120b8c9a65743120c98ab67542130c89ba67541320c98ab67543120c89ba675431209c8ba76543120b98ca76543120cb9a875634210cb9a875634210cb9a875643210cb9a875643210cba9876542310cba9876542310abc8967541230abc8967541230abc8976541230abc8976541230]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s10 : State := ⟨[1344,800,6146,225,31],(readVec13 [0x842414209104481840a2048c806103041810c04600aa01480a105042811402980488242120890144822211088504242111060828,0x2110a40510284141094049024412106403101840c15202841410a0450128032809204842411204900c6022211088824406121088,0x6803081820c08602300924091048424110c0850424]),(selectMasks 0x1fcfe9c3fffdfe1f8f80 initialPairs)⟩
private def t10 := readTree 732 0x41800041200041400041400741201252911001d1080008a490800e9040004524a0800ea0402445250400050080022904002901002890003084000884003030001024001028000850002848002844002a80000a40000a10000a04001e6500002480002420002408002410002402001900005840005820005810005808005802005300005220006208003c90c939222a332b1999aaa2c3b5809018443162d021db3a9a33d8d4c610d4d93c648aa535be38cd429d62540890002888002884002830002828002824002850002848002844002a40000a10000a04000a08000a01001c5480005420005410005408005402005480009410009408009420009402009300005220005210005208005202007cb8bba111141ad32d5aa34100a10034cbd639441183c0d5b1aa65b18ba2c98ac4b525589cb29a65ce0a10000a04000a08000a0100085242800142400142200132a08004a04004a10004a01004980002910002908002904002901002890002888002884002830002828002824003e4cccccc8889ad1d55569d90aa46a80058812b00d4e24972cc150662e9d86ada1f25e105ae71e452a30a1e6a842800142400142200132a08004a04004a10004a01004980002910002908002904002901002890002888002884002830002828002824003e48888a6114cccd5e6258598c05c0d0194aca8d808e531e056e856da9e6229066d5d66129b229d26842800142400142200132a08004a04004a10004a01004980002910003104000904002901002890003084000884003030001024001028001e48e4ccc888911114d54285ac005dd19720c8020914d272ac5e186a558de185ea26f206da694af267050080012981001c4a4a01004980002910002908002904002901002890002888002884002830002828002824002850002848002844003e54820028944444466668888d38d4af31068aaaa002c60ea204494a69106ae08314d8f73791432ed2d5658e379359530d58308003308004b08000a80400a1886882222333554754632a0142013a78189a20320b3761b95a4c9b6745889c6475ab7965349a981900009840009810009810005402005481a200001bb2acc3341b909955890a2a2102d82be04db9c354a33e41dbb49a52c8bb434c504a0a01004980002910002908002904002901002890002888002884002830002828002824002850002848002844003e40002d2848890d9a80f3230c4445e520a54c4145cb031c81e8ed25a165a0ee951a812ce58e286c9952885008024c0001488001484001482001480801448001444001442001418001414001412001428001424001422001f2a41001c493d551111199bdc32b21208c1a80b482188555b811b2945a2cb8c654bb5c2a6629cd3e0ba4ac4db1500980038c08004c08002a0100286a09f3106061199c409d418cd6a2e57019864052e08e9ca52dc4929ce090c559219e6205008024c0001488001882000482001480801448001842000442001818000812000814000428001424001422001f2888354d198eef8b63370aaaa60c4c0526104ac98e194f7496e124712c3970b52282e872cd450628c62b4c2604007602012229260000a44000a42000a41000a40400a24000a22000a21000a0c000a0a000a09000a14000a12000a11000f1520800f20402445244222244450e8cb076c87750e85666802a0ae6122260c58f94d654e90b7538d6f590935886d30ad728e712558211112232559b8888aaaabc31813009a839128620d422a099cd43de353e3449ddc4d233e44d9d3ccf0c80002259858890a1cea8d60e11ee1c404c8126d59700ad8ac1b12e1e4e9685ce1650a05591cea05d2726a7061000112a81001e8080488928dd91111b3b2221b2b18300a8233d45c103923014b489abc55e58d4a9c09bc54e2e489c21cdcd052cc44507468886f0a026090e2ed44c049138968312c74b0a742f72cb7265432b0e4b9183010008946654444822298578527664b890173021b165cab4062670423589a2bcc39817a5879c3aa583c9634a013000052200052100052080052020051200051100051080050600050500050480050a00050900050880078a9040079020122222224a8a6666e8d2844f84cf66a02806418a23106419346b2c4ea970cf099356ea8d751350f64d72d4426000dd02003a4200db01000a1455629733347874290140320185a653b05838b216478959a1784623926a476192a6a58a13000052200052100052080052020051200051100051080050600050500050480050a00050900050880078a9040079020122262223328e6666e8d2d8b6444566a028104c4a2334127607330b4e8d96d0a8f974f68cb159914e4b9674826000ad02003a4200ab01000a10666444385397922220154528126806740206937a1bc835b197358a3a79b6ba13474768c13000052200052100052080052020051200051100051080050600050500050480050a00050900050880078a490103490103320800e64a5d488a510ccce1995225c19ad80600d05870ac188e5c18c929e61532f16dc62692e949e959ef16328829622293834485637850555013047115aa90624820b42cb498137653c79a65293776b5a88b6961549509209a4cdddda2212624c0490205a571dc10e14dc2deea24588c50ad69b0ed1586f26a8ca684941001d4080488a50200050400050080032910003104000904002901002890003084000884003030001024001028000850002848002844002a40000a10001e529040079020122256444466c6b8b08a898a755432d48e02a09140f2440696586ca2f6d5305238af6c914c36e7314392f86f0b584804000944434111125a25695771bb50381022b704401a917762a385c769395ba6285a384c6359a46a9879a10444511108889ce65cda10a21404d40aa1c046d26508189965ceb2f2e8e595de95b22cdadd62a0d2805080005020005040005008004292200052100052080052020051200051100051080050600050500050480050a00050900050880074a520800f204024452a04007a0201248201832b554c46667088caaaa682006248f315426b7828d91208f731618c4e4c170f92ce9124a658d28188889999a2222bc900bb04212808a1bc982314c3add2cc5e351433cd592b529449e245150ca4888866666222402c80a602f5497206a52f96d0f316c54b14d24eb6a2f12490587181999991114c223b2922aa80b10420ab9c816398240cba55b55c30a4bcb1dd28abcc55954349140800e9010169010186555555112689e999991805cc0909856011a9428f206dca64cab21ec69ee4f22606cd14d238488001882000482001480801448001842000442001818000812000814000428001424001422001d20222226666e912c8aaa04446050b62d4a432c60388b0f579378e9152ce930d956538a8f4f86930280400094c0800e25244000a42000a41000a40400a24000a22000a21000a0c000a0a000a09000a14000a12000a11000e9222226333488754574aaa1aaa533430180571a0329035bc72381a48b69c7b941c656c4b2976c9abc4b96a812200052100052080052020051200051100051080050600050500050480050a00050900050880074a90400748401722444452ec8666aab10f100a02c80a2700574c650b8994e336c28ed37512a586e3148f26f72d282aaa911131c23b84c300981b8a102d214283e3c4a0b518e4559b4db24c28ce55b33ac40910003104000904002901002890003084000884003030001024001028000850002848002844003a48a08ccd711155261998580d0cc049c319d8095cd6ea6432a6d061d60528ac6ae549226dab126a2704c0800ec0402445244000a42000a41000a40400a24000a22000a21000a0c000a0a000a09000a14000a12000a11000e9520800f20402445957159ad9d1de9d269f21a2204c00050c94a0015c9925af29ef2684d0a851ef0e44ef2615a87262d4d29821112222333345946923774016703b87511c20b230835a94b68c9486a5cb164a75a98754a429610880044c82003c8100924040b244000a42000a41000a40400a24000a22000a21000a0c000a0a000a09000a14000a12000f93119127aa33334444055553401608524571c0a39042b7289c6aac7628b918b9762cc5b9788639812200052100052080052020051200051100051080050600050500050480050a0005090005088007498c0e429429999a93ca3bbb9aab3009033a4bb0d20181dce5c5e54b210ac15cd25b89652ca543651500928200389492020051200051100051080050600050500050480050a000509000508800550004d48004d81001d41004d40204fca8840051292520800e252940013920013a0400790401390201390081362692828aaab64450666538d08e028a02d4e09404a76a786c5396470f43792c90f0f4d722d2f518b16544490009d02003c82009c81009c80409a92122233335498856472601130507692a83932a20b945817b66715829489647a8465c753a7494281001e41004e40804e40204d0b0b331911152dba2221cd12009900aa48343c121a065cad0bdc30bad5c9c544ab9bc2d5cb11ba4d120402720102644888894ccd5ddd110d95e181940601045a5c8c28d2c8250de994e5e2d2962cae1a7286e9965d6e327890081312444446666eb70a94b76cf4748a02e60834c04570698c4e138942b2d0f18b22f4d73850cb52987317401088891111a4c231ac59acb4929a280b3824abe08d5904e55814ba9c5a3541a52b4e5d1c3b429ba5c31530444444b913467268886ceeee2cea6aaa0300834e0b24ea804e4869947370d742cf9312d5197226d4b8770d583200013080013020013040013004012a00012900012820012840012804015122212254445666333345786701503210b692a043b26c4367154a698a859b791b87a98c7ab347a59c12020051200051100051080050600050500050480050a000509000508800548004d81001d41004d40204f8a11111999a3b5ab3b9429a8aaaccb44d8d00a18482c49659b91b8158ba2b15450bb4624c3525e48ab453b55a580c0800ea08026a01026652480801448001444001442001418001414001412001428001424001422001a2a21001c4a494820038946666664444e88caaab5284a303802e410832066c04b76a6896f194d35902d2f736cf94d22951854eb4443d0a911122223b41999980a900a01b52511948234c5e3d28c3cdb2d3cb2dc09c4b3c12e4c90512d24444888866731048ee6022e0c8aeb395640920497502b2d9342ce7036b94d56eb2ce78530144441511199aa2ba2991b5a00cb0418dbc546101b811b58d3a2ce0d492b24b53ad8ba52b264cc140800e90101690101865555548889cea2219e51c9805080e4d856280a2d416ad9ea4f11e8ec51a46519f2059cec9165048444444cccdd1de57315515688098c11dd66068c0405e8a26d318a1165aea49aea290a164f1ae2683333322224444765858a01620344187382020949157ab86b5961ac76c9515897a72a858c281001d20202d202030cb8888b93b9999aaaa98091049a32b083ab829cdc265135a1454b3c55b624d3425ba1c40a08004a10004a0100464cccccc88891a5155559ca5c68005882110540e2496d4c11ea065b2c5a69e2f1929ee05e6b0a9d670480801448001444001442001418001414001412001428001424001422001a30aaaf7388668730444444022220a80b54264c42ae0770620a9712f4c972d158ed528f89642d1306ed44240400a24000a22000a21000a0c000a0a000a09000a14000a12000a11000d1510800e252446666644456c917584a8aa02202ca0f30a266064f97914f936c8f68d14b342930d302a8f28d4534502003a82005c80409992517533332224750014061389a5206329531b98a476651a874b482576b58972b4384281001d20202d202030c98888cacc9999a3bb00a841239008b049bc9bc12b265232c4d15dd3c2a23515c1dac31555534666659910ca4eca20886f20210f4e79752b84962cc4962b0eb68c5130c2a46c42b20282001284001280401198144442222383347017760150512337640923b4a9815a476b67a958ab5699a67b826b988e140204c4a492020051200051100051080050600050500050480050a00050900050880068a492229223333455554a54667b361666c8501430216702ac03a783b2951845967aba49287948ab861b979ab75aa115991110a489655d9a132aec04cc2486e19c9d01991c18a06972cdd644f21ea146562ae54e0a6041114668a9224556962276babb01930472b5180c65242670253a89b7c19a385379ac88ab7346359c25664d6a99488911099dd5ddeeda804e01449e2e728125c108594a5e8e52ce1a05acf1b0616b08e92808840055008052244844666734af08b88aec6ccad4e02860422d0e540778478178b2d149348f656a92d02b2d0f0f72b402804010922822555534444334a667571770c4a0185021376c20a5379372041734a689b82668a9bc9b1c6ab4a98a412020051200051100051080050600050500050480050a00050900050880068a111235c9cc2cc123c0ac3b30b354c809818b84314d5e0261658b21c12bab5a15254ab9cc33d2dc3d2d20901002890002888002884002830002828002824002850002848002844003452495ccc0ad555a5d2bc4b3bbb95b301a9009a3b4d0855b4da8192d6420e324c2c1a61343990ca310ace090102a251110cccc9899e94d4805cc0960491224c326dc15a885e2586691dad525a168a8de1a20555522226384a9777086901303614205a49287507c1b869a43b65c8979b3a8194b6a5788e0000026a84888d96116c4445e0e4921d904168831ca9a0ee516704ec14dae7056129ac990e485008051244444890c666aaab2e7260ac02880e2a2604f687846b71734ed144acf22d094cf53715390d282804010922222644433346965418305550168091523520743ab27c9b14768a9836a86bc77a159b78ab49612020051200051100051080050600050500050480050a00050900050880068a884014129244444666eb0888aeaf72688b60002e6d0c280430a69848b581924e6d2eb704caf573032d57673093848100a48040a112933222774454a9872760196031581340a25932ac07b372b6a85359468a4b1768a48728c24020504911299b5a2343bbb1cc00aa82188c91049a3a35385b44d19435a95542e238b4c543c9c506a930d30c6672e94ae172202a0482e42ac9806a610e770c352b92654950f6c4c90f74d5320000035365091132194490888bca42b49b9080b1063b2bd34a582c01921ca2c5d9e450dc229ca0a01004248cce2d61148891d1f26664914405c19584e44e8c09c2d30aad61a4e109e11ee9964722d91e0a604c0800e252480801448001444001442001418001414001412001428001424001422001a2a21001c4a4a41001c4a211a12222b7c5333349b85470c6666001463156871206239a2830c8cb4a5795b7984ca9ab8549cb765b4caa122111122223333458b4572778014609a37b11932075023a859b46cb687a5495a86746b8a9564298084448898dcd110dd404c1055d644980920ad291daa4d62a0e59ed5a4c9e295a662e180324400003265667623b143185b59140190636c07b83a4279a42975b826783b589b2a68c115231111445b199bbba3a845280a018acaca10311cd83b9465d0b24a98d3aa35e454b5c2e51bdcd0622266668ab0b0eb2eccc02a40ec852313660c69206af08b255656350f95096d0e985271c228aa22211111bc9bcc2d24c8980bb01d44b2961202aa104130d1e45bd58bcb463dd2c48d31d9a4e0aaa2a8eee91551578f52ccccc6908802265040c08acf76a0f35469192f73714247843278b2d7904a69483a3bbe49645dd2aaaa34dd303331840880a1ac11308b85e2b4053adc9c25d3954b21e5149e2558c14a9a54090100289000288800288400283000282800282400285000284800284400345442003891111547542997267a63a3aa955425701608230a51179b04789538649abcb7425693c7683bb843a292ca427246ee89e0c48885d61522caac19c0e10062e660814b26d8d691e0699525d298dd485950cde660480801448001444001442001418001414001412001428001424001422001a2a21001c498888a2d29999c24be14393bb9aaa2c80b03215ba88c829e01cd15243b5cc4e259536535944bd4615c1d3000000927822226ea8af0cf424450c702d248c411583610eb78874b2eb2c5872ea748a84f7356134240400a24000a22000a21000a0c000a0a000a09000a14000a12000a11000d1491088a19b4d51111dbabcb2aaaa839c300a2054bac0d84193933e05cdb1e2410dacd1b4e5a452c34bd4153082228884e476ca72caaaab474402d014e72b424809121251726f58c36ae484ed1670a78f56c5301888ccad129999a2221103939a2a80c0439333a88249960249a2d43958cd43e5936542bdd4b559ce042226446ea88a94f46f048688b32a02ec070c2923404978941916a78ed04f2570f78d2a73174d253c2504007502012229224000c21000221000c0c00040900040a000214000a12000a11000aa000029000028400028100028200071510800f104000452520800f204024452940000920000908000902000904000900800620444442ce298ea0000ca8eb76927150336264c522160536194e8d8b7068caf142b4e8782c6e958a9514849000048400048100048200048040029313332222845945a5538401120707683ca2923530aa98415679b176384b45a879696a47b4b9962420002408002410002402001092aaaa91111999a222343d118088213d01aa82921ca41c38cb5e56538cc5b4dc30bd64c5d33db54e120100024ccccc8889d6615296e59ee8a91405c8106980ce6093189c2f128565a1e256c5e99662d0e196a532e288311114555468933335478989a5b7780140272706116c53903935ba84562bc9b64c8a2c2874b6a98bac7aa808488891111dd58d4ce569cc4d4e21a20065019ce200ad0d0dc09e9466d8b186572ae31d6865adad632aeb2b0221222544456963933455779b47517888880190346708a20c437265b36ab54169c371bc9a219cab8875bcaca6b211200051100051080050600050500050480050a00050900050880054800014200014080014100034a88400788201222432458666a974eb0d0548ccc2cc88a88e03260a0d0858e7265419746af19730e2ac52843314b8f5628d16f95c10911599b624b22bba92bbb8bb32b009984c23d3101a95bd0448da451e438ab14a34de42b48a55dad510a10000a04000a0800065244800144400144200141800141400141200142800142400142200192a21001e2080488a4a41001e4080488999999911135a3aaaad3b21548d5000b102a5401e4612ca982a0cc5d3b0d5b43e4bca0b5c63c8a545e3d314c8264444c8f2aae8c8800c8602a4b2101157264a85572e2d951262e930c78ce394a2e76d187734502003a82005a82006192111142223335456945632001478b030a1178290b923569c247aa7b89546857ac6945ba36869611110911d19a22232aabbbbab4880c183a23c8101ae12a50c364ad9b548e5c5e30d414e3cdd32dc4e140800ea08016a08018640444488890dd6114e4050aa599e605c80280cd5b1e2516b2611ee0de916f16f0e1ae204a41001c4999999911253b22aaab4392c0e000b102a26481cd12e1d82be40cb5d0dbb544e0b4dbc240b94d5bcf008a4a000086c506d698128f226f4d642e2aa41391612ce90366aa708588c74f04cae9591524502003a8200591511112222b34354556462601420533768189206a5039ab8734cbca6845769a78479bac8c9011200051100051080050600050500050480050a00050900050880064a8840078820122288888a4450670d2b72b13244c248026070a1248e876148562b8d4e6d916334e34cf8b70334f8d8f54028aa92223b19c14c44433bb900981aa00c3aa1d04b250cb6159ae0d3495bd4dc13da4355b14a089000308400088400303000102400102800085000284800284400325442003c410001149482003c810091129155422223333548906666001463c8767520623953819ab5c4b581a47919cb784aac17689b498240200048cac6088891121bb03a04c810a19dca828940b45bb521aa32bc9d41363c5455b2a155c5140800ea08016a0801864c4590cccc888921d4004408d65e06c18ca4c9b16e921d2de9a25551a45ea12315daa20111111333346565968222302407c9aa021036b176548bc9cb9a5847684597ab2cb958387900921910cccc88899541614244c05aa495d145020c96c9e8661b2ea632d1d85ade16dc66a328e584c0800e252448001444001442001418001414001412001428001424001422001929442003894948200389222223a3345555495c664783616660701430a168a250b39c9272051745968a89acb437b927487618abcb8aa095508888cccde9e92564a65d004580e625970e082548c1cdae9c5321069ad6de152a29ed9292e68215122228486333b5a46590ca4b01503b46c7120823980732896ac74b5794516ca1ba5676a874b99e0cc4cd6a694888910964905121ddc056809991dcc290d202ca454a2e9acc5721a6a571cda45ee322e802222253335799444795b786888c49330170461580326c3490392a91957ab6cb16a87bac724b518a6ac8a608888911114ee8d70e999651859a24ea405500c5da24a011ec91832c5d4e9a26e4e855e2694ab226df1eea0448001444001442001418001414001412001428001424001422001926a670acc849250e753243328cccca43602e090212c76a8c19476c4b52f97028a586f58f50699136a556f50224000a22000a21000a0c000a0a000a09000a14000a12000a11000c94a21001c4a4a41001c4a2444488832227655a67817aa001630215a044948272b9c1397b5a659761a3b3b964235cb89b689a0958cc88891118d94145100581c86650ec209180a0d5c66ae9c5a0ed4ee9d62ae561de2a384444333326267ba535260173025816448930c937051a26789679b54218a469615a2ab88c1555488898e91eda5dc261804c0e05081552c8de82f1ea60590c5a1d272adaa2546729a1e4000000a9cb222435385511117849238165107b20c7736a4859ba583b9642c01b36513ac94692004445512c000d52b09d6b00889e265820cf085c500871d1914e2a6ca15aea8ae406d14e9ae5a604111235b744459828a0a5a49666012064381a6106b4ab0978c35927b3a57b82cc942785c36c929a11200061080011080060600020480020500010a00050900050880064911119b252d222abc42b3ba3b834b358d580998240bb15861a414ac058ba4e55b55bc996512a4c0cb3aace5609242003894941001c4a418001414001412001428001424001422001520013604007504013500813a2a1100144a4a21001c4a48884488ccd522115196b1e24dedddc2214044c19f21c5ac0d28932422e9585e72a514a2db2690c9ad65e90ea72c89008131348888cb44a44666a4f0f7332a02cc0833008981464730e654eca319702a52ed4e75832b6f04a7753c11999ad8b54511122222bca235c01b8832a4819a061561215d0c34dad3ce5b3c0ad4392c8c34de0bc5104442448d48b14666a996b2a32cd02c02806af20d24d86058477428b70f914c8372f70e55356b30c70f4950111111002c3b63ccba2a32a22220abab09800c1a4b512084dc1210dd1c3e35cdbe532cb1b851dc2d65ad44d604244448a8cb2d266a8af4f68e2af11110032078ce11444086e4cb68c6e33956556a82d3937470eb795874c95c22611223335487454659a7893aaaa0c850113066a9871b034a43c207925617bcbc45287978942bba59864cbac2911119689488ccd49e1ee4a54059812866013028c8e610c9e994632e054a5da9cea4656de08ee68610002604002608002600802520002504002508002500802484002488002480802b2444444d088866870eec802ca0aeaf2245501284f00831476d2f7306d463714c7428b3476cf28302003a82009a80409994830002828002824002850002848002844002c5422003894944200389491111111ac9e5c8003d6439b440220a28831c0a1120a866395cc1b5bd2b3e49d5c523ac84c35bd5852cd2066666444e8d0cae93452a9202c410833470605796618b22d694ee28ad314ce570e352b4570b2c1bbb8999a22244dc329aaaa80b9012a2b3ce5182401a60cd5c1315c48b650d31cd8dd2b4413cb0222222888aaaad30444446f5406c80e4a5342280300a74ed7912f072d59731788d50652f68caf3424456444666c8890af746aeaa0202c61284b0242861772094af0992d56ad0f82ce752f94b10752d3419999911422233aa4924480b904228ca98815e1b0254c33a5ab0bd44b193d2c4b5d93c347062422666d6928aa8c0eee0280a4e2cf43206ae47972ad50964c530954906cb364d507151c2331333a22478855578b2666608101720645650334259cb0891a8c7243c71a8b9b79a961baca2c949e0c4444ccd1549519518161805028a0cb2c440de2e8d65a29d491e9a493227118ae595d5ee404a41001c4909111199d24332bb42000a4500a9ac8383d1161bc15e54c0a5b3930a4e2d39c60a2b4525c9cdcd0a6c664449134af288549202a4068c38271640860f4ec90335730ace712ce4b6f912c4f31c2aaa991122224bb43b123300b901a28b42cd102402a1d0cdc63ce540bd9bd134d631c11dc80a10012a08012a01012a08004a10004a0100490800491000490100524cc4ccc8a1251e1e1004481155ea4cf081a8191a6285d15ec648ca5ade9ad625e0952a2841800141400141200142800142400142200162a11001c4a4a21001c4a4888888666ad2b7444444031402c6104a5888206d46e32d6eb50ae3137952f4d79124eb7672f1302cc8b999aa2ba305440088111b3449e01ac2be2540bd913dd2a3620dd39b94b242a5c40c000013026484a442222cb10ef36042022cc6eb87530948a4717328b67468b44e874f3180bb9c39110889a829a8231045633aa42b38010a8bdc5249e335d21ac9d8a14c233990e4d4806a2eee8886670ca0b3205160228454c730e008708f52a42ed79742eca5936b6d2b14c7175241ae666222199c3282c48143008a113b1cb60021c23d4a90bb5c58cbb52db8d29dd4ac1255c90a10012a08012a01012a08004a10004a0100490800491000490100524220621151514044c8dd88e602dc1aa18a6c50d56da91d07214a8a55915329df050081312920c000a0a000a09000a14000a12000a11000b14444c4666aaac9916b576682888eeeeeb3919202460c28ee588a61746a12b383148d6d4512f136394d2f8916b14d6c280401242001244001240401212222236a444454959b55156460133071859627430a2b8024b6a4197872c618953b658ba798b769a10600050500050480050a00050900050880058a462eee88867396aaa104a409088117660224c4d248f68086ae1950e334c57358e70cb430797314d916a74c280402a44002a42002a40402a1018135445aa54a8366015723962b610a70670a44c59b31ab53898c1459b3482c732888140200921000922000920200908112952a2cc5240c9b3300a1b98c11b12850302ddc38cda1aa5633cc0a5354493d35bcc60830002828002824002850002848002844002c4c4e98d9edcef2129091110819988cccc8804565661184d881d00d202eac71655aa1f25f20ab21e589c96aeb04c0800e2520c000a0a000a09000a14000a12000a11000b1508800e252510800e2510888a5245661111b4bdcc3bbabb821a200b281c3ca0890214164d864ac1e5d32bd34e41c5d3291bd2dcd31d709444565d51e1229619d999d8d210044c9081a901a6a6dac129f216cc8b1ee0d6721e696e5cb294d27821112223337798798a984013404665a511202b3023b897c5a67c89ba4562c878ab59c438e10468615e5489111655a25999991cdc0540cc8981c441d2ae9610aae4f209d972e686a132f1ae60e6d690520800e248444595a552888a255d2a19dddca80540cd25c2847189c1960a8ea61532d214eea5918b2df210ee0a8865725425482aa49889b6851034101b23a97a06abb7cc089654382724796a3956285719714921290400712930b331c394539aaa14d9d2020a200d0294126633c82d98531dc28bb1a158c14d3e3d4c62bd8a44ccf0a864a84a8654d226750a860ed60312152eac6578210e8b45319848c30b5672e8c42947232018888999a5a12a32a302b2a80a0394592c8881bc041a33c54ade3d5c92435659b496532bd49042304446ab088b350ca4acc022e86d26c034e48104016b536b90e6f22d688f8535166b4d5242aa8911bb5244d24b45995bb00a9023a1dca88153456486533dcc218e34d39c563a8b399244a090800491000490100465044451254960e25a9a4cccd55805dc1488d946c50310e8216ae6099f11e4f2a09aad20e6c9a6927041800141400141200142800142400142200162a11001c4a4a21001c4a21111222637b3876bb2353304444016505983411202ab9c87c79b865a8a53796cb7c9264738a9a64a0000001e84c90c9d6d8d444461aa31652604005021caca4d1e95ed88e9250d8ae895ae4f1464847a1182244476565a0666433501709325163140246206ab18759a2ba97839b524738cab98c39600000250c4450dd655e1514488a1aa30a44d4802e05c21e5f192e68dad0d6a5e9850950ef31c66001a115553428492c9b7222063460195387682611750a508cba93c67413a469c8a497b3824ba7b9a1210009220009202008c83bbac2a2b333239a230880c9d193120b85c8340329ac5ca1520d44dd5c92c140b9a3e2c70830002828002824002850002848002844002c5253114b6ac2223849433088882776731555014026a9871580523a0c93c1c63a45b68c7b4cab942b97865b76ac1220015210015202014c8088a393aa33332a2aab3b80c9c99412b885b03a3b403a1d42c9d8a95594d4254121dd5b480908004910004901004641dd6160a91599991d0d11844064e4c84905d4182dd181b0d62e90a6715ecaa316a05cee2da504920c000a0a000a09000a14000a12000a11000a90009a84009a80409c949249111111199aca3a5ab5cad31b2b330388880a183ab40e1601a4395105dcab3d6444de25524d9e0acb43c9d4257062222ac4acee6668888f52eb3202c1104536a22807806868f52b16ec50cf6b574c65852b570e8d381111112aaa1cb9da33ba32333550c4809a8523b45012e12b815d8a1e4b409dc4d2cc09e0a4b43e3d49d2048444498b594a666b52ed6e30e6cccc02806ea4ecd05607405927428b30c395096b12368a32cf1593694c111111252cd32999aca3a33bb8b9b33300a01cbabdb41401e01591b58cac2560d4dc24265a8cb3c4ae55d4044444494aef2a666b28e8d6f6366cacc02806f7178d05207805654f930a294c353189528b06a32cf06d550422002a4040291222122657483394344a99994317016507189a702b69428402c57639aa43c5bc812a658ab7353ba69e12020084a088bb99db33222ac2cc2daa9b19b200881399281c8b9a2832d23365954bc5623a645d4cd46594945e520a10026a010264520c000a0a000a09000a14000a12000a11000b1492492494cc4cc8892ea55569c991998006c80c519c0e6095b0c2c6522ad9ea1d271e86c96591ea14b26268555132227444a64624666015203148685a7204b064a7396539a87b1a972817968392b358e08c4cc8891a9d6de40106405a14d01c20ce0ae70aeac5169da5aa0d4589f1e871168a51a38222223335444657aa3c789015308641ca22430a602471564b98a859b76729179c86b3985900c4444ccd1e24a109cc948806141525c98458c2900eee95a09d29e255a628db2519ca8aa640111181333444465c45a6a2773021a0a648a9713090742856b7a9c259b8b692538c7b65357b49604444458994955d668ccccc112811da22488c1041969471524dead8a2dea6b2d9d2ce72219e966048c4cccc88a21915559c9dddc04058820529d40e496d4c213244daaf2d92699c9521eae60aa525844944222759365972a7a0192084351a64320b40b5b57619a88a76972415678362b838809515488a52a8ead20a21005981e60e6055482280a86a4ed19dd298d584adec650d0ca2811111133354557567c35222848802b084a3620810369917549acb768745bc6a6937b72ca4959a9a12020144a0888ba22ac35419999b33200a903c191cb08a02c852b54bc23954e5a42dd4b44993c15bd4909010042504445911d555658ccccd5e2640588210c8ea04501d0256b1d6d8a2ea1ac9e99224edeb0a59658418001414001412001428001424001422001629199858d54d10e0222201c9dc1110c05948861e1d90151b2856a70eca709ceee7294c6de2a54eea67848080212aaaacaf089262886662e02a40c8f4480af0873024f1356c74d76431532d784ed173510280409894830002828002824002850002848002844002c488988ccd555931256ecd10512221e171d664048c1a851e0964c2eae431720a99d851f2deac4e19531e6ce69ac04180014140014120014280014240014220016294cccc90915de4dc20620088881554c05219a45e08d4095e81edf28d2586d16a6e8712a722db2a59280480802128222ed08ad266aaa6663402c04e8464a630086194e2cf2914b6c92d50512b6f534f0d1424830002828002824002850002848002844002c5246222266714e8a92a9455444444596b174e802cc112e4b6238615264194e90b6d930c96ea8f58c692af167315c18a88999d2c3a224c343a85ddc03cbb80b1210d1dcb881a461c2031454b3ae52e314ac355995cad3e51090100a24199995490889d0a9e89266c45c0614d24ce6858141ac11b096e072690ae1de2ad4c5d2a6d5ca60480802128222e88ab0a6750b7126c66b4ad602240e8c47202e86a87920ad855172f70f57134c8f7344d1593820c000a0a000a09000a14000a12000a11000b1490445a5d91115556e00a2211cce94a940440cd8960c543121c1589e632daa5ecab2ae509db1ea4aea68848080512822228a8d2444a6c70b0e028606ce447022e135640b1348d74b0f2ed48b72d0a6f365142404010907775853566663b43361158017494a2623170a07b069498a532b1b438c92a528193aab68e10600050500050480050a00050900050880058a4ae59eef0f0e4f260954888884444419c1a9290d6084202cd4c215c5a89f2d1669e1cda569c8612652e8874a182cab7513bb19309990b36c06725419649c4087aa8b80b1389c42c65735a872121634539612020144a111224aba9bad9c1999d8c500ab033c891c14a04245814b9e58b2dd43ae0ca39dcb534148090100424000251f1095cc9e48884459219e2d464cc841611e31c29d94a8251a9698d26d48e506c42404a0800e2520c000a0a000a09000a14000a12000a11000a90009b02003a82009c9508800e2528840071292229212333544745465767893acaaa0b8b0123064a8ba26034a436904c95817ab719528c61b759871b98c56cae240204c4aaaaa9911a34a35c19a353d1a00b10418b8d2e4905291865149c5a33c3a48b55b4bace3da45c3cd0c2ccc70e514e7548538768082880320a556990c4a152e12c770a2ec6858304f67274b178f8290b33c199999acb29392221412da8dd9333300c02513de349820191a148ad65bc538c2cde238c64b28e4d643d209110911199ab22222b542bc9bc3b84b008983213dcb901a521550244ab0bde2b0c65dd429ce2b4bc2cdd212010262485990888cccea56a552c8c405201895e5f1a080d8ec14ee06a51d8625d296892946e1e90e48311116a7288733344446505550160923725c5140388043489827b6acba6c29ab9c367825ba4960848889151965a4cd51729ed1c55e222200640f119c218810dca96cd8dc672acaad505a7269d21d6f2b2aea841117736b8c6445585a85b55363364011027c25039193450a574c68b2ac7968c743498b6a6a38928aba4181001d41004c8a41800141400141200142800142400142200162a11001c4a21111722248a964a9b32333336699978a01450823359117203b0ca8b4c95a7a784cb5656b4c29a6c7bc78aa1198999d1123c42aabcd9333304080b906422b281a12b658448d463921db8a4c55bb4cb0dd6564cd0422224456a86a8ca8c111002a14770470c204f0f258c934ea776eb268d498ac772c8ef1820888b223aaaacb19999abc4a00b1042991d408a05d022cdbab5144dd3a3213d34c49bdd5cb4b0830002828002824002850002848002844002c5422003894a21001c4888888a2233bb559111101ac4001d12aba01408823cca1dbe4354b4c29d5e3cda631cdc12db54c03119364442226a0aaa1588d0648f2acead0042d6328f4079614692b0782412f0a0856918130d54999911432832b82440089a253c13c501941cd2b20bcddca8bb5265b2de4ac364ac70444444f226f3422001670ab0cc93682047061052742ae8cead820e8b57208334ec6f1024830002828002824002850002848002844002c5244441a22dbdbb3d3161191b112abaac5321808984b9162c542014dd025e32b8da4b0ce45238de34b2d1e5d4d806222266aaaa92953568488acead205100c6428ea3260a63416ad249516f4ed370e586d296f55373820c000a0a000a09000a14000a12000a11000b14d62cd6446688ee880aeee644448acca0220712b4e4cc04692096b9730f4d1235678356b30f538b491442911151a2a3bb9c0c1999b500a04b28b9419502c013db5d263aca5b1c8c25ab489c53db470830002828002824002850002848002844002c7088aae900f059511044444000009d948a1eae64dd440a0ae11204ca1e70e99a816f14dab101458e659298 []
private def s9 : State := ⟨[2084,1344,800,6146,225,31],(readVec13 [0xa08502280940194049024212089024806301110884441220309084442120a104882240c2050c806083021802a805202841410a01,0x1a00c206083021808c02490244121090443021410885202881420a084a024812209083201880c2060a901420]),(selectMasks 0x1fcfe943fffd7c1f8f80 initialPairs)⟩
private def t9 := readTree 585 0x4941001c4a49302003894a0500144a504800e25284400712928840071292520800e2524950200389333333714469a76664498558b4c02110558203960a465b343c826ac71bac9b2178729a8ca8b95767b54a60ccccd511588a891555a6a0068088426cd4c1d0a6194dde5505aa21b2cd1a61ead86e1e4961d26002222688cb500005486b5b4937a76493120c9210bc092c136587a46ab45c1783a23614b554a769a0044465c899ec000151d92d94c528d560c84660c82f024309e952619b1d228a651f1aed9d6a1a027034133822254565669344584990112037960368524326052c8ab947a9451376c715b8b97ac8b4a8c9e0cc4ccc88895559211a728a645e40608196500cec1491cf16b22c59d2dc6a258d1e1725a6af1d8a9d2883333344445252b725868874a86a0124071a103b305498348c57a826cb9925a639652ba9a17c658769a211051155560888cc9e1a2656a28c04540daa412d01d4e656f09ea0858e52c6721d9ca91b2ae1c98e9e88311116b45695333347687a47b868701402b28051189cb370393c5964b8a2c2976a54a7654c5892ba6a3a608888891111d654de165ee0e2231445805d00e618408ad2893030e4569a1ef165ce9aadd71a6c60e91698ea84444444a888b5466668aab4d698d0c6a2203206eec02c441087254b9578a94f136338d11358d6f0378d476e95c000000888ab1d2aab61a3b48c2a4130d395c14821c0ab38404c9a93d32533a65d21de49a64dd0b84f09482003894666666aaab2484844e8cccceac24c0030a0e8d7226614a4d84c75482f9712f24831571536974f396af0550438b4455511992222329c9bca00b4840dca842065219a990bac34de3895ac33639153dae54a194d0444446666a8e88aeeb0ec7352028616a32c0541268e46ed9635390caa857510d522b2d0ef9709341088891111a4242229bbd4abb9a00b302c4bc80881925d13955c1abd34aba44b1e3565c61acda294f044444494886ace666b38aed78967630ad1002e81537300460a87744a58d6634f1382b2d48e2f8b2cd43970917641b88cb3d23e2199c2c44e2aaaaa22233980881112da509a401a81c4636390cd5cc2db1bd5e34a4d5bb4bb6457062e32c8f68f466710b152aaaaa9688ec60220464a094277166a0d118f2974d84d8e433570b935298ed24d915c2a0004a90004a84004a82004a80404b20004b04004b02004b00404a60004a44004a42004a40404a24004a22004f9442444755533311115976636022016490634540a516891389b527cab2a9877a8c3b8ca97b316b79c1500005480005420005410005402005900005820005810005802005300005220005210005202005120005110007ca8aaaa911121d1a19b233bd40089033c3852b1c811b932dd420ade4dc9a0b544c5d54a45b9233cce08480048480024590000981000982000980200950000948000941000942000940200930000921000922000920200911000912000bc999989aa222b114922aab333809811383d31a2c021335ac0c2a5d4e64c0dd655c4bb0cbc5125bd4e0a05001c4a504800e25284400712928840071286a0895d8cced29f0b1511511198599804c0ca51949ec0ea432f21d45892485ea7162a1c56dad1e2b2ae62a811111452545594a693333222220743068132012551a09ab47c69867549a8b87b49c267b3ab96859c1d1110ea8888962591ceec608dccc06409416cc51a8a01292b20dc5158da26dd865ef15acde20a6ea80211135ab24aa285835775776666601404302767188ab0a898ab52139432c495ba6597b96732b593aa00c8e8d96d09b2c9554e260545ddc9c04c110185e4eab2c3162e499316e921484d9ee58a2a85e6095e2881117293844455556a3596533337880110420253618c45085487a9826bc93ab67b69ac7a73926a4b29a20445ca18d1115555a7261a4cccde9404411c0a4d856d3021515f225a8ae89a25ef2e8e4dca1aad28a2886080096040096008094c000948800948400948080944800944400992244448f46888b2c574aa2aa803207014b6e4c90925256ec2704a82f16d26d834f4caf078714f30304000b02000b00400a60000a44000a42000a40400a24000a22000c981882567336345b2854454430110339249a87603b0c8b6b54127aa2618759a6c57b9462b527a9810900044b020013040013004012a0001290001282001284001280401260001242001244001240401222001224001212001793554566111138742b37903a1492802595516bc9647a30258078b466073822487a571b648e124924924924a0a08921654cccd52d9309d99998dd40500dc59e4ada82cf02b0a72dd4522a12a4ac6ad4a5465da24f2a2a00c9110005722267a38650aa8a49642135a817b140284072b975613b8c710389a657a9583b26309a29110ccd5c8959d5d258d958048c1045a12ae00ca50ec0a695a1f2edd522632c9d45a61d6e4a581790111782222b38a38651aa549342c66a507b0412841c2b897b0365931750598a608a957603c9a0911116ad4c8888ccd9a198ddc5c0541dc519e118c0810c8e2d645ab26ae152e85662da9e628a54e782222244495338376597864333bb6ba017406113b0220943723c898675ab569a42971a8559b68ac48a5a408888951d58cccd155591ea1660d85980500e84a19c96ac0e00972c61525a9ee5d1e62d31a85e26cf26a98255559789a222274444a6066624133017033186395b0572aa045cba914378965b87bac68b169ac2487a408888952958cccd1555a120216cd85980500f05c19c966f0e0816a061525a9f289ed2de2925a469ece6e98461667393444598759555533337640110228253a64360450b88bc95a47791a6c6719ba37b8ca97a28a20ccccd1a90955491d1da6221e6c6692805816e4a068eb029600d0cac509f1a606d531c9a8726e1d49dae98371667474333895595a55544446730110238254c63b60350a589627a198b79cb62b14c42a87c97ab8a2209002180201930001921001922001920201911001912001a099999aaaa311314253a322a3b8400ca810b3db99185a922d1a448dbd644d1b8c2534b60c3dd214c4f0c01012980012910012908012901012890012888012e488a48ccd5d1151d65ade0ea1281c4054c184a860a7024d2ceade295c5b2596a12d69e1a4a2f19f2d2886008014c00014880014840014808014480014440017244c44888a6666b34ad354994e71002ce1224f004a410874779158b22cf77492c4c3172b6f072b6874040a002b00402aa0002a90002a84002a82002a80402a60002a44002a42002a40402a24002a22002a14002a14000f90222247a5000076545876a317a341861322032a0b0c9c64759b564827b8597a94168545b8c941802009500009480009410009420009402009300009210009220009202009110009120009090009090007891c99a222c1112bc42b49ba2b0092050bb031c5d02149a45dc28d33cd65b0bca9dc28bcb4ad594d0a05001c4a504800e2528440071292884007129221111344c6ac222246a7b86a99957234301650389301140742682ab6ca347b585ba6c8977b895cc73ab4a92ae004455556c908ca119191d51a404d4d9dea44422d41095811aae325cee2518e8a0aaf2e9e632a26871111747298255a5496866a945945016304325b1b18075675c063894cb2aac8923b7cb68a32879ab4a21455569e72a1a1221d2ad12119998c0448cc81181559e261ec0a686cd72ae104b25e6b2c9a6b2dd4d288211116c5367a22224967b7399952333301608c449351180c27029ba7864cba5b78a53a5694bb753c4ca2a8084446130e1248889225d5eb2a948cccc05818ed28d4464309c0a6e5f21256d96522dab1dad4de2b1628aa04a41001c4a522223295268c4666eb091156a668a030044f2b5622c1270078f1758e84ca528acf75970f52c8b758d4408889999c2322b3bb22c2cb80a1029184988c9c55ce4352a5b94942535abdbb4a434293d5c900ccd20000e78648864ec1087032e37458b16c02a0902d892f14657307484ea4b92e752ad04f2c1888d1b9d2a2aab33235c9b4400b90192a4008841ae52b3295d49a63d4bb464bd592245495bcb06d0c6666888ab2f130c8e692e03040a4a340d2146b7668c9832f505656f02d53788c32e4b552c10888c5341b1112aaabd9bcb9999cb100c0222a39b090c812852a9ce4253b595d43cb64dd4339e4d5465306c230d28d286672eab514aaa8888ec6022046e4a94268a07416b16f0d23784d92570f557909138cf38b4c260004a44004a42004a40404a24004a22004b15111b595563322224443476046827330110297543a1b50852404c39b67c38a698acb8a67bcbc96a7a98a61300005220005210005202005120005110005890888a3223b41115424cabb84bb1999809019aa81e08a45a1384a4e33dd4c2d3b242de535e42b565db9530a80004a40004a08004a10004a01004980004908004910004901004888004890004848004848003a485044ccce6c88896a15e55025c060191568f048c18ca70162ea5a1d32d2861d9e6d62de92592f2704981001c4a814007129412003894a11001c4a48244466668f6aaea508eaa8eaaccccd2320306140acc52b46c64a162e91457248e3175972f89152f88d871576010911499b42322bbc92bbb8bb32b009984c23ab1501a95bdc50e25c9ac38ab14a55e4348a564a5d450022226aaab0c450c8d24688889451202ca060e934238a4b88166f054d7364d1346f2f970d4f072487744088b92222aab4a9c331999c32c3cc808a01011b40caa35a602be4b5415c559cb542de3b994d4239565102222493356d086690a6666aa8b6d20300e8c460a22738126f76f504992d5890e4ab34cceb7455705344260004a44004a42004a40404a24004a22004b16681644442525997825333335770184060237766394c49021c95b7a81a3985a8b12c1a563745b2a9e130000522000521000520200512000511000588000019221932993c2ba29928bc48d253b328d864ca004848a1a9545ba91b425455ab10de4413e1cf0a40004a08004a10004a010049800049080049100049010048880048900048480048480038460d0dc891915595ea0d455404882c0d65ced58b2295a8c651ca0632a5129a61d2c4e5e52e9a584a87115ed6d8a5a65e4888894d5550d998d10de004600c20951951a629824dd6b22d1ec70aa866df2f0a91e6cdead05200055080055040055008054c0005488005484005480805448005444005428005428001c266864a88ab4b2d06b3202440e02d306f94b66cb08432f16f4c862d49049226f490ecb14290001282001284001280401260001242001244001240401222001224001212001212000e1000011142562b95691435736185a9057020b17c4678b43a2568b519346822b34a8a16948e140a003894a09001c4a508800e25211113a7a36998a889b60444466263882015058424611c0a6708abb739a52c236b79c597ab23973c42354a81c4de54d911165229d95215999804c81408619e4ad1ed012c657288ea064df2cf22aad5a266a260111122228396793ab352553544440172060465411924a2509c3869ab78537b6cab7a8396b583489c2220c88990e551d199e85a45956005082814dda16498ad02ec6a5d0d8916eb066cdf0dc56262b26813116564242379a474756866819012509083761c662a4b048392ac5b17534982a7bcba3798b499a1300025220025210025202025120025110025888889999aaacd3134b80433aa80a1a3c110288851a984abb42594d4bdd325b54a4493db41e44b0980002910002908002901002890002888002c44444cccd1e5e125148d51599805cc18089584620d8e826d50aa5e269e2d30a2d5d94ad2aa5e585200025040025080025008024c0002484002488002480802444002448002424002424001c222226666c9364c4ad06ca02e6128452023786b06f08ad1452ecf49374a4ec88d314b6b91c24c0800e252814007129412003894a11001c4a4a21001c4a494820038940666660000ec96f50ce840444442ac35844286b02614567308f78d354ad36e90eac9308b30f72f18144540ab91112222db399999808903a01b524c1192a3dcb0ae432c4e5bd40db22a9bcc3493e44912830644448d0aaa66e8008260324a60e0f3714c4a78b5029936cead5092c378f10c28764874d301189991112222c54c3b8050c80ab2c02039919a153e5a30d2dcc3bb0cd41ab65cc60b5cc14ba4c08044448888e510e591554a5b004e2989594441e08150261cea516ed31d8e2a9f0e6e2dda526ca60288822296737943784011054653a8a260298029c71a634b456c17931b527b943534c880000000cccd962e1b0888896996450e9e64854008dcc25e1852f2ad96861d051ad6209e96e0dd1a70011111000058663896c703333b7bb2452a7c432b18a109c219845796ba68357c94a58664378b69750a2118999993912aaa2525bc1333300c00b9042a32019ab124e5a9cd0e5c3ce5c0b954bd363545cd144ad00a2aaa4444888cec7146482c02e40693150aa124d1968b433966e62cf7530f69534270c46924229a33344445ac222238574666607701140752687360b42a39c8a5913cb5ca189b3a18b59b697a847ba2084ccc888a922165eadc005005996421c1cc8d095e8a96c52618e452e9a1d92ce30651566a4836666433355bb598c789147779a60152098287766b63073059c2b18a44a1397a15c4bb94a2cb24a5a01da1554ccc8899de129121284d45c05824c890295f2cdd02cb1c5962e4662d96b326d2d2a722628ca804c0009488009484009480809448009444009628ccc4cc888966d2911ee249999824405c80d51a00cd15892f2e2ea45f1465daa2dc6a2719662a892328860080950800950400932562cc4444f2a68886af040260912ea14d64c04909322f7470d630ca62752eaae33749191c260000a44000a42000a40400a24000a22000b146626664444af68948f1724cccc12202e410a8c80674ac4979719522f6b72e391472ed50cb3954590944300400a84000a82000992111622225373444375820130468750a1b2602489b4957a368853967ba8b956a195749c8e1410009420009402009300009210009220009202009110009120009090009090006ccbccca911119a2222bc3958a000a9039b5d04ca1b123e1c0e3d2b4e409d5d0b5c2b40dd63922b4d0a05001c4a504800e252844007129a2e21d3155165e08888880444410d81aa8648c861b016e141218e729cd925eb2dd6e10e5c850e52b1690111138295aa259866666448401704360264113a705aab89352785279b3497bc8592a68b45394295e164e5111d4e4590ccdda00540898084d6250c2a6e289f1584ed1e19c5662e05a9f1d26a5025585298444a794614313618015033b02435824507a612ca875189a7326b9468796ab9a76b941300025220025210025202025120025110025888889b2aa2221dabc44422b980b1218494388c0265849329d5bbd45b4e1352cdcb91d5239b4a0980002910002908002901002890002888002c444445dcd8d126288888914dc1641988209c44ed2b1d6a2e58d2b24d612d671ce1cae9a12ae505040025080025008024c0002484002488002480802444002448002424002424001b2c24cc88a88e473066680220aa60470cf8c960936ea2550e3746d654d2f2f1446a512914249249252c288d32d64445150a04ea466666888022068b0468840f251156f6d4392ad7358ea2ed7590eac72d5974c043330005091111b281528bbba49a5dae493b50a014233dcd409b2c583099d3c0cbad4602994b046666444ae9333517012aceee2028090a240e6e6c53197316a8352d4c79642d4b6ef78ad5319300911108b2a42130000645ac8bcb1c204d0392da8a3a13c32a189b158d49c532ac81d459a50ca0a4444a6af0d34d2888882ef50a02660a8248e504ea0921170e34c738eb4c779353436ecb2d17302aab29b1b2224bbbba099b3300a81238939ab1d0238448e1c54d95d2c4e44db310d9d4925c4a098000c90800c91000c90100c88800c89000cc41599800170888a18d42e5c6aa9261285ccd298b0500a1ad9645e962d84262dcd44e56ddd4b02604c00094880094840094808094480094440096266666445708888eb160ecee823002a094e26026472c48b90d1934eb6534d72b90d4c379344b0d34260000a44000a42000a40400a24000a22000b158884555372999733309346166012024317068ca8b593591932674aab54826a1c7c4ab6b54789813000454200154100154020153000152200152100152020151200151100150a00150a00070999999114a22a53ac32380d10340ab819db0123cd3c48d315649c420cabcbb42dd92b2460980022a08004a10004a0100498000490800491000490100488800489000484800484800384c445088958e4cd196896240508255ce40461c08dae9ad6a521e720aa19d519eea630920e40502800e25282400712942200389494420038954222338788890b54ca9668ac60ecee03040a84ae2380f95756997314c46d566eb1251728cf264ad391480000011112a363648888a42ab999440cd0a80213b83a329cc5d5d241b2cb1d25cb4a8a5958ca0a2a22ca6e888ca90c9269060eee02c40b2430e2f56e18b685586ad727564cf935085707395395342a8aac911199a23a4341434030980b904c2245ad019244a9b0cd3d965638cb2dd3e1dc8d6361acd088c4468888d151d124eee2611c15404d82298a14441492f2e45cf26989a51e0eea9e570d629a5ee7055152222444897834a2471018205435395906294bc46b7a1893a71b635887b667ba3968c0488884451d5aedd40001a55e6e08ea1b25014886860061e9519e6ced80d464dd16951b1e6cf26041111437957436a35666795748013204a22691819805c0b7598ba23ab5c4378ab63769b4ab5c9813000252200252100252020251200251100258d6088c41c2222ca53e5b1a31aac400b902d953408c104560258ce5391b2b9cde3a4db59ab64cb24e0980002910002908002901002890002888002c4c4444cccd1a5a912e71cd5161e200588214a56046880d2c25e51a172af1a9249dedb2315eaea4e705040025080025008024c0002484002488002480802444002448002424002424001b24222244448c72ab0888486002ee108ab182240c4a96cd486b0f36f274d274cf93197474d32424924924924924924666644a4952255277879947331301830413c065b6045996775b792a85cab2786218c3b2a1c3bc2894a4120cc8889155658d1115199806080c5da8e5809091416a52c4ddae5e8e0626d685aa6df09e9658551554444222366382b46661601340972685a69a402402817c93ba5a189371a5c398cba7b23979a20ccc88a2691151ccdd599598048815859cee830ace4dce925a96117261e0525e92855ade2e5260233322225564845635725777014903617138ba028532705ba9416c89a438b4a96657b9a658a2981206511108c968d68d989909f04055c2499da6e27101a12c0a8614ee730e61d4c6949a8c5f20d52702222233335564a78555771768660143471070629537230a596a814cbc926b4b1ac896b89ac3a8959e090888cccd55919d19615cd5c5c21a0050c1c49e60982ceb28ee563125eb2e609061a965945f22d6a52902222244445a633c795a574751766666013038197062209437c482a8c571ab98b23b1ac59658caba594ba608888a4ccd621111e5619e625dd0ccc05811c45c0c8ad4d302e4a2b05ee197295892daa3165ead51a2a9086333484c6552225593767bb1b9251701602a44b073805427a35c5196ba3783ac96289c16bc9ba8427aa60e85d8ccd6625d25d6151111555da404481e09096a500ed4db01671060de6dab186628a1e92da2ad8e88000002224867c87c1b64111127b258c9533a74a1520929281609095647b38a8032b3a86465741b4876ca61733315569119926e6a21d841c9d940cc49e120032f2d58296e51c68e492d8e9c72e4da6a05c958492884c000648400648800648080644400644800662466664444b4c890eae6b44ee2eccc02809030e0c724164986a752b4cf6b306c962eb34d035734b13744260004a44004a42004a40404a24004a22004b12222233335a6448a957c5c375176666014348127062b29a30c390a8b5a17c986b4c17a5b65987ba59b8a613000052200052100052020051200051100058c1c19911125aac22bb3ba130b302c80c1018a3501da9d963cd3e0ba2cb45559ce44b0d2bd234e13cc51102800aa0100a98000a91000a90800a90100a89000a88800a85000a8500034498888ccd655111d4e219cdddd2805812049c20a6c24d228aea8596dd64a9906d69a54c5e2ed224e785008024c000248400248800248080244400244800242400242400192444448888ac7570aaef188a2e0ccc02726e24e0c5440a96f68b534b827170ad9835712cf93511728d4424928666823444559a585a8a7a222225997936701104930a269c6450654537816acbb21c8771ab83392b7cc4b73ae13000192100192200192020191100191200198800048d11132322b331b088b9c45a4bab081001313b8d218c4d92502c9b52c2a1c8d25c2cc90980012910012908012901012890012888012c48909554cd1d9199ca06215d9404c0d068a14a540d822d5305e2e6aea0ea5add5d04a9b1da52584c000148800148400148080144800144400162000084a44468a186f266222ed102736a6205484e0e0f4d276b08c411750c92a8c723654b324280402a60002a44002a42002a40402a24002a22002a14002a14000c91112a6333555672988800701443965280110a3897508796b43a74b5647b2a68a927b3925901402009300009210009220009202009110009120009090009090006491212a99a3b233390d52c3b00981c0da5294d01b10428a43dd4e644d5cb23aba095b63b4ac90924924187a389944459a773755555433637986820110282653185290470bca9951b8cbac6436b9a378abc62ca7b4ae1088a4e19116595a4e068cccd9540501dc54a8c94a81202e721e1acaaf10ec5aa61944ea65b1d268477796a6445558735b83636440110242325374b09470857c61a879ba15631a9b683a92a68959613000192100192200192020191100191200198aa8acbce191322223b055b2199809014bc2d9acd05c92023d49e3460d190b45bd18ab3c632544c0980012910012908012901012890012888012c489ca52294cce55d55e00d0d9858048199060d8aa42e4d415f2e4ab128f0a506de95c61255ee12684c0001488001484001480801448001444001624444aa6ec8892af132a8880d002e614306804594ca9293362d6e4b8f50c42ed74a270d6730b2c280402a60002a44002a42002a40402a24002a22002a14002a14000c96222333556547579274a8180750193061428026ba83693275acb8b9a247415879b8146ac3795981402009300009210009220009202009110009120009090009090006491394242999cabaabc821b2b580903320b9b10c05c1ad02cc4955a51e15a0d3c2bdca54adc24b092492492442236666950544f6ccee86c8cc110b000326a48ed03621064e418e1588eca72345936b371490d894b93550083811112dd888e51b1a94560b4b44a12329bc3050390c58c1dcada65548b024bd01ab1cabe2a5ce0422c44448b46898ac70a1126154b40372ed18914200e4904998b2a8ec7176d26e6b5374c2a6ed653c1a9ab41c22239bca552cb235044c009902890d42c0243daba3a158c9d645cba9b3d935d34966324e0742290668ee4e58f0b35264844132a02cc128ae5226166534590e2e950ac7702c6aacf7497098b5740238bc1d4cca22cc39aaaa9b1a3480881413129bcdc823865d49dac23240b51b0cd1bd42db13d64d00000b156582226a8a843304445576f2b0c7298241636e2618ef88d274b164028d0b29468556c6d93c14b1aaacc391529a2254c23b89280b5810a1dbb2c029223e050dcd6341941bb662bd89d44be434d098000c90800c91000c90100c88800c89000cc50512a26accc88954dcd815589cc0440a19d1652f01688c168e6c571b211e49a5c6eb225ade0ea684c000948800948400948080944800944400962422288e950a52508ecab4132e4ac60300654d72c2281684a0896af596d07046f4f7138af952d86f3c260000a44000a42000a40400a24000a22000b1311133336948a98946553555b870162084245711ab730535092968b4a7a8c62b769a4972ba9c39a14020153000152200152100152020151200151100150a00150a000648a58111166088e5bc29a14c8c534a9341b9cb03d8310c40e6024d3add0a8252d81a43ca1d22e4c0a0100498000490800491000490100488800489000484800484800324a5d8cccf1888a121e6102442290054d6461c69c8018ca4ee2ad2545db12d4b2d1a29b291edaf2684c0800e252814007129412003894a11001c4a4a21001c4a4a41001c4a2941422227b633339a6b48970c5515001953475a84200623942b3cb17964ca6cba1879716b586ca758a8caa1555548888ccde261d1a891191005c8218d056140ca1894c662adf1a698712df1e4eea5069aeea670211122224373a5375674425555013806945811cb02a462c0b8743b6a913579ac9738b65a9877a29c1695c8888e4d21db192ae4a6910054810c53159cd882e0980f06a551e1ec60eb19a30edc652ae327025455376a37b2222647783868711101409a35801518a20272b97364baccb743956b69c48186c39ac2a21249261111333345927662a5859437401530a4278911a036863b0bb742a59665a7c882579498b472ca69c0d985555ddd0ccd21ea1a00580a0850158de54e016cdf0652e8caea0a51d5b0652eb261e382111156697892222444457801703539405110462c624283678a59bab735cca97b8968ab329200000888958d14c4d5e151e2eca9e85a041208082026595ecd04d951ea90d458e59c50de64031222337344466662893997901a5038149627b430820485b1c27ab8a597c794a557b9c82a39409444888994d1122a561829e405412584ea0481c92581cac5a971296ce1ede8e14e5dae126e50311142224693539576ba885501620583457117023c2b60cb249768a4659a7a8b3975a4b9b4941482003892119122228a733335448485058a50701463ca15b71006239c24246785a4b995ac786b9b7a68b5973c2a40cc44c889190d6a561a2a5554059c208d168665c82c9181206e499e95862cf1529e168e5e12504a41001c4a4944445d554ca48c8a0e1de1a1599805101da9b0046414a09622b26e95d0de88e52f0d26daa5ce9ae2805111333b7852554666647a012029384a715b03560b636a7b498c25c72498a817389ba7499004444000194c91714d9219522e429e89e087200404c66cda5d492ad524d88d15aa4d909e9e482111122224446395877523353016a057943811b42072047a96b85cc9536ab8a694c87835a9a960844488890dce94dd5dd10955404e01a591604a4099292c2f2d0ea1a44d726a25ceb1966e1ea58011100005436756344cb908548162a7c398211a805c708c92b56439ab94357266b253a794b7960c4458ccdd661116e7255512115659e8044819c928068c0d14d2ee5ade268b216918dca72e9b2de2b2e2986611133527564485777a84494785166013306224a01640349ab7bc1528b79a9c75ab28b9c35a2869c85a613000252200252100252020251200251100258a2141122225b933339a779540aa8a0901563486acb12006239253bcb698745a4c18778ab5c97a4b847ca418100244bc44111132c9a2cd1a3293300b901b18e5c450413b1624d20cb9ad8adca3d5cb9d0aa62a6490980002910002908002901002890002888002c5482003890111100005436754bb8639407547a2c92a83372a1b0210596b198759c64ac54738966c7b38547b681a21810004480888000231cda3418c384216595399ac10b0128238b8cbc251cb2cb60a5ada41c4b2d4bac9098000490800491000490100488800489000484800484800304c4445189914cccda6122e6c90a4d5540601d8aa414469d58ec0e72dd1b228921d70b2a126d50ab1dace98502800e25282400712942200389446a773154b448a9305688288130320626064ce37892674148c08e10b652c382d38b1654ca4f10f638ab595412aab3b933c93462e3cb888a222200b01d1810a28c5582e2bcc5129bb514b46599dc33cc0a4d124e0e22327470c8912748cccc8aa2ee0260a8404ca2f2d80c916370e4752e74d6b251747528ae5491340aad94c199d223233b3533bba8c00a01990133ac51b82a5a4c0d2a5955cc0b163e4c4492b51e5cd0980012910012908012901012890012888012c444449a60ddd1126495d61d95804c0e8909d845c1e411196ca1a9ce28d2d6e270966a15ae6ea584c000148800148400148080144800144400162222254466668cee55110f068a02c06e4a50a22806c132575298eacf74c5308d1488f314b56b2c260001242001244001240401222001224001212001212000c1111195333344442568788345501603724285119035b0457b962a8ca68b97ab9c62278b9a9a4961249249249249202045202040892c411133a21a2b35bb9a8232200984abda0c5203123c03165cb28c1d2d4491cd659b8cb2d3e194e0510444726674ec888808c802e0ab22a91040c46860857472f0d34d04f4ce337436ad36e7201088911239a31a33c4414b2b00a28349bb08905954465cd52a1dbcc26291aa54bbb4ad1dc1ca052c4454e6890ac70ea0aaa026088e22b3520c49041736975026ecca538678f4ed6b3170d201888b12b29999bcb23b13aaaa80c844125ba88d0181c9ca5b394d60c33955134a5aa3c61451cb06223656b4666688894caeeee68aa0301124c4ea2321668068d952d0ea32f4514518d74f2ac5687381088a112299c1ce5254491a19aaaa80c304bb09a8936105b9e0465a4bd415b955bd2432a64dbd4acf062231331466668888f640e4e68aa0300aa4ccea220927940938590d4f363316e571454e4b6d68738221113a539222269747b46ac362555017085349c51180a2b029b94b3679a818ac366b734c54c6ba79e18460cd5c958e265650d600480a1d19284dc0da42ea56ea0dc9186295cac699e6116a628000057412227543437252111a608648b79392100218248c73154612a75ab096543a96397a5ba59a0000152b1c888dd51732da6c445e5219608e44ec4101e0b231c31d18ed669a80a515ae9d0e6c48c678000055472332574a7139a1119758668b5924a105085318c70397426a3bb5790a163a742b9c2c49a13000192100192200192020191100191200198aaaacb9511999a22243b024218880b81c93120ace5581a02350e3dcc2cd45bdc313d140b4de5acd0980012910012908012901012890012888012c49551ea1e4888a1d1164c0dcec8440541a0c64c56081a0ac2132ade710d99d69a9e72e504eaf2ea704c0001488001484001480801448001444001624c32444ce6667708e9300e88150022a68eac952400c472596eb8d62f313168e5634b48d0b871934260002a44002a42002a40402a24002a22002a14002a14000c1311192aa3333444497680283455017058266851130c438b047ab8c57c9a72b927b6aa62b95ac49a13000092100092200092020091100091200090900090900060a1900222cc111184c538542a441ba69826b3534607106218b28ca4b903754b70987a533594a757c9c19988ceac951e609dd0e5c054148c505daa600e9c2af2529e08d64d5a1a52e0509c92e28 []
private def s8 : State := ⟨[2084,1344,800,6146,225,31],(readVec13 [0xa02500650124090848224092018c04442211104880c24211108482841220890308143201820c08600aa01480a105042805300910,0x6803081820c08602300924091048424110c08504221480a2050828212809204882420c80620308182a405082821408]),(selectMasks 0x1fcfe943fffd7c1f8f80 initialPairs)⟩
private def t8 := readTree 223 0x90800e250034941001c4a4981001c4a814007129412003894a11001c4a4a21001c4a4a41001c4a4444444f354f3000c110aea6aa8a6822006ad564d1418464734e9962ce93962d568aed30e996a0e33144088894aa44a99cbab32b100a2011833d08dc35bd52c993a41c2cbb15ca42d3c2b151dc9344904424446666888eb126aa2aa02c61288ae044076549034f396d342b0ce4ed57191234af672cf2c130b1c1112224a3ca3963b9808c031abae325903458251448a9ddce353c0a2d653ce29ca1d14b0aa2ab2444666888ccccd36c02240866d40aa04884d065730358f59630eb30d6ef39157908f32c18888a55da2a9999ba3b3aa3b00c8413138288e5981b9adc24d2964652594b53424a936453a49cd04444454888b3266670d2aeeece72228030076cae02e58860525378b1348c38d174d158ae2af759476914c221222245446563333545547157668601903c8a706a20432b536871cb9a2b1549a789b78871bcac3a94a40c4445d115d94cccd219e19d80500aa54a014690c0e4f2c9d1b2a25ea32d4a58b15e1ae5ace50444444488886aca666b5108622332ce02a80f503120588647006d34b6f916caf9153538ad6c336f48f748111111999c252aaa421a3b00c029250e03901a91a2a3d8ce53448b43dd65b3cd30cbdac9c80622eed36b34a66709288888aaaaed00220508480b431060e874e5314d97396a6cd72394b934c536c47481111112c52a4999a2c3b33b508cdbc00a81bca300b11618151cde2a53cc3d22e4358c2e538b5e41dca520910012908012901012890012888012a48848894ccd6591210d54dd5dd199806011189c1a4a40d1d6a6c54dea6145e2f06a326da85f2f0e2d68848800148400148080144800144400152442444a666acc88886aa6ea2ecd0c03209714e0d4440684a8d62a6f531183752e52eb9182f758952744242001244001240401222001224001212001212000b92221224555483337b444541366866019502a737602c053234a8c4b1956169b8ab1a8c7876bc3a59c4a2124aa666a930caeee92d08f68e4442452310cc86602b41264e4070d2e77219236994f03970a942cb78d059578d56968244000a42000a40400a24000a22000a9222225537384443b754448899016508a1a490227542c09197abc363b7682619b37195ab58639612200152100152020151200151100150a00150a0005c911111baaa2222aac60a0019980bb55c34200915e2492849de53d3dce10c54bb2c0b1cad5cbcb0908004910004901004888004890004848004848002e48888aa152cccd1ddd199980069404d8d6449820add4e49c22d07296652e126862ed1f1a311d6268502800e25282400712942200389462222b490b446666934d8cacc4444451720280f0d2c4a2380607476f4a913797952af0928f96a4d518f5075810d08a3bba3631149d4282aaa819a20093cd29b2a58839382c653a345948cb56459cdc1e344d1a5e50082222d12cee8892b44aab46e70e802c072a44a7022080f56f14d38f6474ac90f1646d2575068d33820888bb43b422213ab2aac999b4500b819a9129d8882024a53439655cc6355cb94aa44311d5d43ce0910012908012901012890012888012a4044458cccad15549dc8dca11110054d59ea5d20068d41c332caa18e4ad922a26cb2909a6e1a6e6848800148400148080144800144400153222224a890b52d2eb506667288802a40d0e4680220929975970b44cee4b52d7966b4d16e72d6734242001244001240401222001224001212001212000b921111567c532222444405823333016099347035114c2b04aa857b96ca6958c876cbab87a539a29a1260400712a05001c4a504800e252844007126626668888b324b340aaccceeeef4632024058c8cee760950934365192d962a7144350b378cf6b12b16950233331a2252abcda889c41cd200b901b290c43220302ce13a9dd2589c3d3cda9658c1cd94d3cb0822224888aceca66666eb6f3202d0097447182280812f2ac519518cb4f65526ae6b2574a5692c244004a42004a40404a24004a22004a9000000222258784bc11111ca779342a69151370862409b75a3864a8367b34b5a87615ba286549812200052100052020051200051100054a0000001111546bac51333378a9241a869532809715092c567b4ab54a286773b462837b6184596281001d20202c8a8888aaaabc931cc2a00b8199231200882cdc9c3b4de54351db9643a514524b4b2c20908004910004901004888004890004848004848002e40000008889a1d1a8444561964d0a9645c4d402c9266ada0dd5194c720d19e2e2d6984a1f1250492953338bb728c4c00000111114758222495abcc324013929c6314b5a6837760ab8564a7820167486a72a41220025210025202025120025110025480000088a32a5d8911161b439a54293cd9402b8d839da2b4d42030d1b244b11d2ccb28dc70910002908002901002890002888002a4c8888ce555111015a1c5dc04c11960641ca88d11471ade2a6ea58c9d62a586de31224e304880054840054808054480054440054280054280017244444888b10e60d0aaaa02e070c8260a55291732e2b6c4c94f62d56f2b2270c8716f10242001244001240401222001224001212001212000b900000222466aa81111769b734285c190170352a27a34659b851469346bc639851825b48c140a003894a09001c4a508800e252510800e24044450d124d59560888894e66406919a6dca405d16024e29af15d90e9ef22e1f28d48e1ed30a60a711133334447b6934890565017205432a85103a2b41c67b2a9658b979b6784c965b8c43900c4444cccd226d2a8d515dddc05881d60a15c64c2c24a52da32ab226d0999711f1096f18e40217772222939343306665018a0145ab768b6c70233297ab1c854953814bc54a869cb658a99225559659ce1d1100468cedd4058928c0884d56521031ceae09921c5adda256dc628e66da38965556976374440113739790168443022135994a508c6ab5727a3268cb8c16712a394b58e12200252100252020251200251100254800001111232c2b30888b54db9994453ca0d82b9303d321dc2c8b29cdc9a65d28ca5d160480910002908002901002890002888002a4c4444cccd2259328d515dddc05881d60a95c464c027251ae0a8aa126f19a531d6092e2ce404840024880024808024440024480024240024240017282aaa8894ce4c44030eee6029076a0440eb72858d583730a632d56ed14272f2d518a6918249249116391999adca5522a822a2204cb48c35bc0091d3a8a449081d182d4bd2a65b445ce1330e14dbda34659b43d70cc2c48f48f5114f306660aaec80226aa08472ac97007900f8943256cf4b042f2d5246992c571302420032440032404032220032240032926222333344455547747175830160574127032b0353a94ba6798ab86928149a69718bac58969612200252100252020251200251100254911111999acb245baa8028bb33300a1a3a890431549d985d452b8a4e4b5260d4c5b4e3d41cbe44d0910002908002901002890002888002a488888ccd1551d55266645c12004cc1e9aa620940d4a6d586931ee08521e9862d2c721b11e9a5848800548400548080544800544400542800542800172444448888ca6672af135268a802c070e2f208450861738a2d7518d4a4756a32caf175366f0b2c242001244001240401222001224001212001212000b9222224555463397445417066660138376127062b053a24a984b1a7587b9c1a98b69a78b8a9549818596aaaca261e6c0261c8888aa598cce911540450dd7100998ea1201729c6f1a6c9da2066f148dd2e5cd6a2b8492490459e4d9e5911162015d548ce4ed998880440895e14c588128212ae9d661b224690e4f2adda8f26f2d298411738738744655555a9374401102452625a14040956a7839ba62b816799b3878693b8399012100192200192020191100191200194bc38c49133323a2a822219980b81c312921d281202cb0c4be2c48ad38db6548e4dc1b59470910012908012901012890012888012a51d15d925f2612a26c2044198c0508eac48859641a83232a5e14d2e9d51ee63166c498d4d24848800148400148080144800144400152a8aa8f108f53536c0c2c0e6028472c244ceb211211182697054b4eb68774e74c38f6a691c244002a42002a40402a24002a22002a14002a14000b92494222266333aa80810a6601553461a7864202340a695b18637945bb19857b8c79a9748e1210009220009202009110009120009090009090005caaaa4bb9c99593ca448919b180b81120b289adc0105cd244b8d35dcb55631dc1a462b642c80981001c4a814007129412003894a11001c4a4a21001c4a00000314431676bb88c2222222981595a4a8c32510694b70809c63a574b4b15763a37c1a6623817b80a40c444ccce51519f09c8890805a01ee54a0464c0d2826d6b1d219e90a596d92ad5ca26a1ce405955578289aa66648ba4044430711016367a224b1508670a8aa39857c241b39c92c8b3c4192b5349e155555922192a66711aec0888c2044050dde898ac5422602e71f1920eae8d1adf20688e5c70a94d27842222244446ea8c6d52ee0ccf0aa8a106093642d4a204d80e592a698f5768f31875166b4cb1536933c108891114a31ac1aa144200ab81cb5d438b1049584ba51b5e29c22e535a8a3b41ba51c50822e28884ab2f526e66666aab02802ec106446ca28815660b145396cf370e9432f4c5165592d4b380000018a98add5a99411114a1bdaca3355cbc12082bdc8284d61a3b0c5a89a533b10e2c193d6404e0910012908012901012890012888012a400000d050ddae2eddc88888a71654d2a1a989441e52c1c2710d96a049cc62e854f118a1c69202684880014840014808014480014440015200000628862ced771044444522b2b49518664a2112961012c874af97962aec94f834c4702e90134242001244001240401222001224001212001212000b91111163352542449777029745550880bb76a74513034107cba2986375826b4698ca25329a6ca19a1249208b2222d151b4d1db99c18292adcb313b808b84ac11a8b3a0265e5dd2ce43b4d0e32461d59531cc154954090800c91000c90100c88800c89000ca5ddd91194a266168ccccc1680510194848c5e012231c8e6da9594b1232284ad8eade669e384880094840094808094480094440095200011358a48864a6e8868222ecd034b24082158e88f38a6c53156d96646ad30a6552316120244000a42000a40400a24000a22000a900006a9bb24432637444111755811c9384100b74073ba852369c2658a0259ac369426828e12200152100152020151200151100150a00150a0005c9888bcd51999a2220141a2a80b82c2133428c839d025ce45a90cc13e14bd35d315c2da1c70908004910004901004888004890004848004848002e4c4449e0a4cccde61109e8d5540581924962944500c0e66e09d1ab1aaca5e0aae11d72b2ce48 []
private def s7 : State := ⟨[2084,1344,800,6146,225,31],(readVec13 [0xa00ca0248121090448124031808884422209101848422210905082441120610286403041810c015402901420a08500a601220908,0xd006103041810c04601248122090848221810a08442901440a1050425012409104841900c40610305480a105042811404]),(selectMasks 0x1fcfe943fffd7c1f8f80 initialPairs)⟩
private def t7 := readTree 456 0x801a492492492492492492491110912a222d3199ba4aaccba4a80c0192c835960521c132dd3e2a0dd40c4b5bd0c363b55be19cbe251066666aaa4884448f2ef0c030a0e632c06414a56a4e7136482ed5530d4d2916832d568af1524115112221b2a999ad4bbc300c20108bb0110521d9a4cc5318cbc5ab5493dac34bd35aa2dc1ca04aaac666716c444570e890a03060828f40a40c652658b43516c92ed30f5722f50cc2ea927372c38ab9911122234d459cc4429808903a8435bbd122164a51cb0dae58cb39b2d1c5d4349a949a44c06666664444888aaab692522f3202c40f492a066104ae589182f752d6f2d914d02970392f4a94d138115111999c2ba3acb2b3c1a2a200b18108a4c15d598311e05a414bd3aca534d32bc0acc23c2b5d4e0452446666ace8eb0cacf068a8802c6048291445406972781762b14cf2d25112c2f42b308ef356b3819999a22229493952c34aa3a9380b201c0b8c9e40214993054e2d3b5c592bcb35d64c0abdd24594e06222328ed0ac666690cf4ab356b4028052c540a239726a07270c56994aeeb09970ec856cf3144f874049111122222b39db2c6329a999bb88b80b204b91c081524a140650a9b64dcb65d44532bd8acc1be25d4530442444888910a6706f4b2f486266cc30c02e80c4a72c04168784737036f3952d4b6f9512eab6351948f9154249aa86948888d1d19990ce14ca22200c0508145e26de8209a588eb070d2d5d9525f2c72a5e30d664ed5290222223333b54445765763ba6017308151c9020a3472379b68a942a598b676b91596844568b94088888cccd691116595d8d99805cc24945a0082cd290dcaec56b1e62a6ddda28565a129661250311112622597333344449504590160882720b51c4235b0434a758b96c89765aa6b979c8ab3c4981244444456888ace666694cacb56f6227002c07168210252e8780544f95082d2aad30f952ceb98b157274f4c415111999aab232cb29139a3a00c1838b0a481059c111dd2b5a53cdbca542d35cc0acba3263cb1052446666b4c8caeca84e68a803060eac2960414716477394cae2931530572d0542b2e8c8f52c111111999bac2a52bb33d1da280b9810c0db01049a391bd6250acb43cac5d34dc2432d4a254cb08222cd2f0726888b5174aaaaa6666c802204504b8722860940d90756ae8cf24d56cf1793172af5374f94c19088934c364199c2b62d22b2aa2220c180b839492a2509d81e01c4e0e33dacd55a9c4b53dc61255d45cb550642224cf4ce86676cb2aaacaa88882602e10644a09426946a18b2832cf91750ed357388f92d6514d70f4c412004240403222003224003212212223333a654454b5ab97341446166901830757496c22c03492b0b1a96b8a67892b851ac5ac7695378aaa1202025120025110024ca2221223333765b4445aa667344148588a9016302c7488022a93463a0a9a751bc8695bb175c95c87b9c596bac1500025480025420025402025900025820025802025c9111092a222bb19c1a2ab3809019ab0c53b15c81e02a648aa433d3cd44dc530d3c49bdd248090100289000288800264884888ccce2d65111569aecd105024596805cc18a129ac9420d2cd4aeb2245adf1a1e6a5f296a31a6d5f26b0814005480805448005444005428005428001624424448888ca66a6f0b18ec82660c2cd202e8125074d65210874471632eb94ad572f50a2f6b36d9568f9154240401222001224001212001212000a9491110915a222c1999a5ad5b34c8c9b20b00a81c8bc833915421b065e432a65bd34ac5d2c39453e4de1bc25404442448aaa90666f6888826d0cc034a042f26ec056a646951296f8acd31563914f0f6d26b1349343200013040013004012a00012900012840012804013901111152284800006854bb93aa77452b93219120b109c356ab4386c86534a84572645a70901900011820011802011500011480011420011402011c9151092a222b1999a42ab380901cab8844b95021db5ab40aa4b3dd4493b450dc3cd29ce2480924a0459a1293111d6d65e5e1d5c88888a99518e80440cec1ca45292411649b21c56acd3225966f1da8cae32d72a2c84808064440064480063200000a4c46670cb90ea8f0222217285478d350281206e12627642ce950ae56ecb04ca9430cb8e538240404a24004a22004995155584a33334449ab3699227246701102287592c5403504346a8b19c71a697b8ca6a9b87684c639e1202005120005110004c800003291199942dabbbe38888824a450d94b38a0181d84c9ae51241b52433ac3ad12b3d091db44e090100a89000a88800a85000a850002a4461568d0889199a565110ccccd540440a5c090e8618a431ad590de26ae171f206acdd2ea289e5a70480802444002448002424002424001524aa2a744f1048892cacec66466882032104610c6ca95180a98a364f3472f6c2f56d3424aed6e9353c249249244444548766aaab5268cd08ee8eb031112202c0b290f16572e0ac0544c2e59687734d9426f786990f58b2c7582aaaac1121999a4b3a3e55551c88c00b9044b350828591e29ce19523dadbb4125bcd0a5344a14c1cf0444456912a66668eaccf154d47091002e06c82b5125216781964f694c50d2eb5828b6f2a330c87954020bb34bc49a222d44daaaaa9999b200881145129db21825822c1e1b23c8b55b3c0d644e2bd4bd954f08cecce726888ab1332aaaa6666ec8022044704a76c940920cb12e38d74348ecf037472b0f72f4513c208d13531a222c2ac42aa9999b200883a14929b0a182285ac1b38d953b44d5c61cd4dbb14b95d4d090100c88800c89000c648888a4d5d51290d59ddc29a21045c2404e11144a040ac1a51dee9e4f19b0e2ae4d5ab1586e2566dea8848080944800944400932ccee4d50b08888aaa44409286626b1602c066e24870f8b80840af9134f6cb735722d511437934b65344240400a24000a2200099222224445733338655594353071782016408719379280c4352cb728ca46156ba96ab78519baa49b6a012020151200151100150a00150a0005492aaabb25a11113ca34d483cc95999a880c01bb0b49e2a29814d84d3c5ad38c658b25d4233e51e2451520901004888004890004848004848002a4ccccd1114894a2d5de190881995aa6406101945c9a4e6ad020cae720dd2d86705d6f295c5a6ad22b2884924924910888be21bb191112533d232aab2919999c80a0443d29a88cd81301555c33a5d4e5b462a3cb6259bac64e495709108889a3d9a311112532bd2aa291980b8462cb29c0e05948155351a463c24b3dcd323de29d4c5b94f0aaaa6670888ed0ec73068e03240a24c2e0a08772b530914e57252d516cf8827504d4871828c8891114532aaba43543a52200a98489b1200cd12db93053c21cddcc31b9bdd46354bda24a0915a2a1999b5411114c4ca2840d06580b9ba0cb0e5203194984942e35c253cd43ae2bc5e0d2b5a314f0eee30666888b4a7312c69002e40b042d36f606a8ad2094307256cb94ed948314c53887180000008889a96465ac9dba8b1ab220c41cdbb504b092d0303c11a53ac92cc65a1d115c9bd04a0884444dd0d9e888891a9f1a16e5548d0c05940ee294c0424cb20aaf26991ed631daa51d225b29d22e6690000011113529bca3a953163564418b29a76608a126b0a072534b97895b73a40522873595901044625e0e4d1115a69d5554cccd9004408a1894dc52c10c1320ead65d1e4a9adaa6de2295ade6ea782188897b95a22264948a54445555762011033b6345789402a0848a7a91c86b5a266791cbb356c72b4a20c4445a1da1ccce095a5555591d28c06010d88952846c0d425a6a9da326cae1e892561de492acede7848080644400644800632899a9948915d0cccd555ee02060d111805c0db24a12194288d8172c5651ea86e61e6b06dd06a24adca8882400812000019856a962222d090b934252714386cf664a0d243012136a694550cea8f09568ea4c8e128240404a24004a22004992111197659a52222784a6a0a9423338b4016037985035118372a0acabc975468c6b44b8c69547cb3792a61202005120005110004c90888abb65bd11114322cc84a39199c200b019dc281a88c56148564a4dc52bb53b24ab3e5d239dc5c952090100a89000a88800a85000a850002a4844462dcd8c888911129a81a48cccd2405416a11e8d845300aa0130e2716f19ee565d6db0e1e5aee8a90480802444002448002424002424001524222298a756444514e8954f4a4666717802c0c8712e6a231205405576f50a92d8d6b8af2d728e78a9254c2492485e9dd21119562e09f248888891519315a2cec044c1e80ad1e2d31d60154d85eb2662cdb1a6854f0a5aa298e6ec848080644400644800632aa2aa8e8d2ed30f57066666d08ae02240a804648b2a967614d26350cf2557430f2cce71896f14d38240404a24004a22004990000034243866318b71111157a0469532a419215a0904b01b95236487c8b677236a86857ba867439e1202005120005110004c800001199942bab62b88888ba14b4a45d31558a1834980484ad93a641d4232bb8c2ab0b9512b41ce090100a89000a88800a85000a850002a400000d092185d2ee1c4445dda01654cea8a505602412c82e5cc9a86a158ed891631a85e0ad9f1270480802444002448002424002424001520000068486d78c2f76222390c40ab2a695432e2a40a09721930874cf650ac484c70ec255194ce713c0d4cc325a1e3c4c991999a2aaa8543d112223480892e35b9ac8144a483051de1448e3d5c538b5a41ab3b963258092494199acccbd5b5baaa533230d25d519c19100b902881351994a49e062540cab3ad5ba440be595ab54264bd4022230b50a68888f2ece6666c802a40d0044e6228712806d50b6e532ad9752eb5512cf7529242404032220032240031912225585b7b65466604743336a01103947624328052095b8a1943b7698aa851b79473a8985941202025120025110024caaa93e34bd422215c850b199a0c00a819342101ac262825d0dbb5144dc9a3b0dd4c13cb1cbe4b0901002890002888002668445a192a111a0a896554ccc040594cd1c894c6018ac24062932e5de1a689ee6921cd6d25a504808054480054440054280054280015222226f073688893320ec66668c02a04f0484062287320956af4d14ecb72d0b79570f4d912b28240401222001224001212001212000a911116a5a6b4444953087333348701502862420311ba4904c8c6597ba3785796b5ab83c6769a961249249249249008888800013ae45124a0212222ac9b31d42a21a8d9881260cc49633dd4bb415bb514aabc5ce51458510426664444888d2ad70002d202eea740810646853718972358c6aad6f90f34d4a312d45309242aaaa9111199a3cc21b1333300a1044b1b0aa8514dcd1be4d0a45dc0bd20bdd1a543b5c9244a00000004444b0ee94c222230aab26854d83226a0a4d61356b06ec87096f4e95790e630b64ed693020111110000765a5ca680442495b9362a874343b1910a871927846c8652baa276c553472bc58609a155554888a60d9e1a109998060810e84d856ac825429e50e32605d2ede6a0cef125c91630402222200004eaf1549208488ab26cc750a8e86a262157633164ec9352ed056d84aa512f945161342aaaa91113c1c3bbc2133300c1021b51b0acd903285253d8c1c8c254e489c1ce255922c60804444400009d5e2e90a410911564d98ea151d0d44f0286c662c9d926a5da0ae9af0954a25f023270045250000472797c5c08478153ac4821815630789b9a64b1235379a2636542694ba06a8c0d99990ccd5e2d65d1dc522128c05482c5c86a18e0c1ac3254610e4ae952a571ca26d3298ae9660444644555232333c87a9aa867943011507622ac0430537cb29a781cb63158416b89b9a68c598729c0c44448ccd95d591e511115de8c05a00ca4921c468c26c2a6d969e0a15aea66915d160acd4ada60480806444006448006329233313322225587444b8926666081017203154640335624cc58a76b99b8ac7b9178a8659baa27949c120203d20203889088891115a329c22ba02009852c3c33c88831449225d1abd2d9b4c9e33a34da2c541450442444666e8894aaacd2c2f002661448a8ca0406a4838cf5174330f30e2d6f2d1574f70b20198999911162ca22245924200c80b9051ab2a301d49241e0d3cadc28bcb5c33cb0dd4593cb4a09010128900128880126525110f046666a888aaaf24682240ccc02f60427232d0a186ad0956a98e52d94f6f493142578d885273c1110914199a222baab33348c00b9844a2a350101a9218c4d5e3dbb5538dc94b0d45d9ac3c800222220000f0acd0cb60848d5726e54c92a68763220ca324eb49706f9450e96a965150ace1280088888000142c12a4b02125351bb9d324ac21d0988460cb615aca543963ad92a1345c93604a0901002890002888002652011111000038557aa8c20222235934664a75c82431b410a219793568ba98673b62cb58397ca07b99e0848888ccd911155d5dddc5a004cc185151d4080d6d0ae8721a661af2a5e31a5eae2a6e1640011111000087464338c03337872552a69b9432712103b1938697c87546a5a78496a8ba46c09412020151200151100150a00150a00054a4cccd4c44448867072b6f266030802c412eaa780d4e84738836f1892a35176308b55236f055099344bccc91999daa2324240b100b98132cd408481a1e45392b2d8953da32bc2c0d9361b12460a1000aa0100a44cccccc888955119220850005c8119594600e68920d6de85662a5ef25da1872ea68921e304808024440024480024240024240015280444440000db3331cd00889ad986e54ca9da509586060325e6d0e95da21c8d520ead952caaadcc278508004500804228222264444ac9088744a6c032406ca8f0e02c04939774b306cf50f334b0ceb471447691828a1aa8cb5b459a904566222223477333458401162580762a7350a0946871cba5c9b67814ba9b3c672943c5ac12020091100091200090900090900054bb0d33ac2124132221999aaa80881b3ac921b2825c2b53c8c15de54cc0d139533d9b965cc80924921a2111168eeedaa48c4cd5455621ec888058820e9cd620812f102e4d1af0565f19f186a6b1649e8a5eea0480806444006448006324e2ce4452c66670ae177140a2a0c02886e34af6aec0c4727997059308d50838b2d34f0b2756530240404a24004a220049921788422a633338570a7c06650110144392b59c681062393a29b8a7b14587ac546ca75bb3956981202005120005110004c9a2221113419b1c32942d038ca380b102cc09d0262511ddc3dc4922b0be53e534d0adbc95a9cb090100a89000a88800a85000a850002a4a1c6088a58cccdd5c2ee815e4180510e06d4af218188de25a25172919c51e965866168dea4a58480802444002448002424002424001528c888666a4524d4e64e1030aa202c60f2a28f08a16659316e8c72d90e25374cb50f79473652824924913088aaaa31d11111998431c05dcd80ca00aaba61cc58a03291d150c3654a3b9a434cdd33e63c24de4153022222444ea8f812a000ca8e506770c85361025055322ead2084ca6f52e6b49680caf54832009111088a3ab5dba800034abce411d435e4a029140d98c3d2a33cd9b180c9ba2d2a0534d80ca08222268eb4e68c6accceab28026408f244ca23500b01736af46917512473566ed175296d202404032220032240031931111a85cb87333365607692222080154267044621109a36372b8975b8549a897b5ac9ab82a639a1202025120025110024c880000888a3aba296630911535505bc1a4c3164a9501858c643d9a32bcd31a639aa4da9533de58ce09010028900028880026504444d12cda08a899551554b0cc20059c8a41dd4c44210964328ee1a529a1f2e58ea252cead6a6848080544800544400542800542800152200002222cb9910d48245092c12e58708af344c0e0630caf08a5726c93512774aca568737432c240401222001224001212001212000a942000022226b275538c2450b10eae4690c4f3450160a34ecea86d5370c69329678aa4d6929812c2840022804021131117333344546658360011205682748019736ba4ba697528b4a59b275798ba5a3841249249211111999b2b223d62e2b83bbbb83333012d900a1c448bdb15831a5182cb14e5a50ad45e50dace640bcdc1d4a5906eeee6672b7291291108888aaaed20224148c490af2e6107900ae34a538346c5239768b4d904d473c008c1324323ccb33553999b2ac48089aa9211ca8c984d20303c30d94d263c5d3dcc5a2995b9534d090100c88800c89000c6488888ccce959122dd7170dd45d999a6c050d21c49c18ae6cc30d42a19d216eb2705e965a462ae9672290480809448009444009324cc2c44448ab34746c98466660eeb2202d0126a86eed2b0418578b68ed15536e31568a274f371528544240400a24000a22000993333322228654445755a07717452990160497187a2390b2450736b836a41958bab6c7581a9ba4c96a012020151200151100150a00150a00054911112222ba999d2bd4b008c05b2b0380a21da890d31383a1d485e4e5b65cc53d32c4e2b8b449cc65d10901004888004890004848004848002a4cccceed6e90889115d982618a86912005c0a4596704d022c98c12b04de09e25a16eb1d166b22c99d68849670ee89da15a96ac1985888888dc5cccd1100552224518b1ce010c01eac9726295ef065ab1ca9ae4e68ef2b0480805448005444005428005428001527286ca568ec8ce6230aaacaee02405082062a7737816f4f0d54c513692cb46a8270f0d75324240401222001224001212001212000a971753a489a86555664333358901102432026378745096ba31b479a65918ba7a942b847856921249248d552a9e8ac8cce592eee666e4888895b2805c22105a4959428ec2e4c931e0d46e19f31d852852715a1cea04222573858444957838173333940150667192b324b04c029a8c543156a8b975b8aa713b96829611c5e0ea66511661cd5554d8dda00440a109894de2412c32d26a0590ed6998668dea1718aea658411783783744656655553834901102472625319a04b0966a481679b389a295ab79358b7a8921202019110019120018ca211186a7497222444b5b045a2333901603875b703119482b04c4c2365986abba6c59798c538749a145c4cce111151650e58d1aa6005c81618945a06acc1a8c12de60aa5f2dd09a6f20aaf0e3848080944800944400932d170ccc54e8884aaae40822786b3402c0662ea4271614c8a0b09349164f52b5790f32384f6f2d34240400a24000a220009968116662a84442558a254a833359016033179203195064a45741a48b5b897a2bc797ab289cb69812020151200151100150a00150a0005492e09999ac11154bac20220444c0380a9b58a3b246103194985c4e295ad3e48d4bc2d8d23e535cd0901004888004890004848004848002a4000090dae844590e8edd604889da5e52318a4714819f18682de8c82051196aa124d64d6e0ad5268492492492492311112c6cb94333346a898a5b557502401650247582110bc383cacb8a24c976a967b8769b45482a979a3a80844488890dcdd69d4d109555404e418611645e009918ac2edd298e60ef2a61ee8d96a61f28a5825152222333698b98637234440114098374659b420352a03a79c16b861957a85a6a8b7468729610444509124a0ce8c9ed55555609e00598cd2416a0550e41502de4a1b2a89e1af1e8a6e326e9cd9e7849000000888ab1222b3e642b0bb1bd49a8d45913a505b8a4c86049abc35c3192d21dba9141b5a6404e05022244448886686cd28ae6030a06f42d2c20a46c58970f5936b314d4e91735738ae4691c00000888ab93bb5a2cb0c1b41b8d32d21420540bdc8c04ca99353a05d9a4a9149b2a2b04706262464568ee6b111080aaa02c0c6e468b02144d041118b72e8c297345436af48a72f351c18888ba222e29999a44b944cc949aa280b035493c828d621a81cdac5ba615316435bc35953dc61659d109248955448888e9910d21a5dcd42eedc04c1106cae294189214266864e19eb231a4dd9f28ed8655e267000001111573429667585748b91a6432a82001817809ba54963267532a34972537b56468c0844448888ccd1a568d4a5650059c152a0e6042c930b0de56ea31ae99d629258dde25691a40211122223473a56758442555013906786459170234b260b5316caa4cb98987ba365a987a900844488890dcdd69d4d10955404e4186191646009930ac2ef129cda0ee6a61ee8d96a61ea40000011113626532b367b18368451ab392a8409815b70809b73496254672ba5079234a677900c45c4ccd66a1d2a9ee5525115544c05d8210891944e8c160e82ed65d0da62c9c49ea5a921a4aa2e783111633375b8965496a5544445596730112069724ac1b4305834056c98ab278a737298cab647c8ac3a208444488925552d51998ccccd952f005dc09664da84608288d826e91659e2291ed9cd2160ee6b20a7848080644400644800632422224444889714f1866924666752a8a02cc10e8e6a02380548476953706b2d0b74af96d30f52b914548240404a24004a22004992111122224a793739a664a233337c786901450678535c118023a2b0aab49657864cb98ab4c76cb89b92a61202005120005110004ca88889aaad2499112521a32b33313da380d011cc4b058883a9232453adce1c11a5463c355ce431de3ad2090100a89000a88800a85000a850002a510888a911234443a2de4a39999832b480a182b491bb0885944c1651aa5b55a2d4bd4de23b52b9c3c1510000004644e82222a8e6f31542450cf026d32b4a411443210f88ca6f76e872b2c98878b567612c240401222001224001212001212000a948844453316548889a610dad10ec955640581d14eac14466b0ac0a621e5b0ead9e0dce29ad521f0f28a88311118828553333698469829355016079b2a49051b583a0395ab67c267c272864aa429b7c43960c4444aa9898cccd1111e4220d1405c1560a4a25842e8d2c1129896de72dd4b2619a326af1ce5849248887370ed06ecb358aaaacb1222286c844402e047040a28851809356792f750d94d26eceb375062b6578f542404032220032240031935547873784784b6a669a0115401820a3622615750cb9374139b5b879a4c98463b41a59ac8941202025120025110024c8888a223cc9bc1c25199982c22a00b3039a111808dcd2d4a2d33944dbde2d295b641bad93ce4b090100289000288800264850a259dd1cce2a65d5542461805142898c9408e1e5ceddb2246ad2a45932d1d5a32d4f2925048080544800544400542800542800152cd439907033242b76b30ee65520880662a170ecd5161739848eb4a8650f3448cae312c436528240401222001224001212001212000a9111425333369749b6286355577801103652046517a360a9bbc26498a782c897a425428b79ac961249208b5a22d491cdd1e452a19c192a92b333393808b84a411a8b3824e4be05558c2662d5b4461dd13b1ac15c957090100c88800c89000c650444d10da65a60cae9c888899da2404d41da9689c460126908270ad10e172960e72daf1d62dce68480809448009444009322222666cad0a97494a46888cc55120ee610924a842378614380d16f2632f052f56aca9851390d34240400a24000a2200099081839627252264a8a60bbb267490153561943b7894702a048c16c875a253c91b797ab694ca29812020151200151100150a00150a000548000219210888baa1d2cda3389115b4354659ca9c9005c18d40b8b160622bd4b523ac91a4daab8ce0901004888004890004848004848002a59d9d19222dae30d656404c11101e005a89cc94851e0312e6432de18ace469ab26d4e144eb14d268 []
private def s6 : State := ⟨[2084,1344,800,6146,225,31],(readVec13 [0x9204842411204900c6022211088824406121088842414209104481840a1900c106043005500a4050828214029804882421202890,0x3401840c10604301180492048824212088604282110a40510284141094049024412106403101840c15202841410a045012803280]),(selectMasks 0x1fcfe943fffd7c1f8f80 initialPairs)⟩
private def t6 := readTree 328 0x44400712801a504007129260400712940a003894a09001c4a508800e2528840071292520800e25249502003897558152222434347794863895240132056a9b0570a27852c8468c9137a9134a6b716849316b5a9cbaa20ea29488910cccd892625940601d4841c68d2c8e40d0925f18616f092a1ae619e9a716ddad65044464333256522257797698017304218a0450a32b237b281b5a7699bac16858c9a61489a37b960044466089a2c00010dd8f19d46295011c9446e883032571ca90e619ae0e509e4de1aed91e8e260341338aa2545656693445849901120357970366a4386052c8ab947b2451376cb1852297ba8a689a0cccccc88895551111a1689205d0064821d5280cc2c924b1632c59e6a985ee3259e4569a329eee5a78011110000563bb86659137075472462a80972a18250b6c16193c57498a46b13ca4c53734785bb839e0ccccc8889d6552166d9de0a116005c80d061b0ceac81d8ac2d28565a1ee168525aae5259629271e78311116b45695333347687a47b868701402b82805119cb370393c5964b8a2c2976a54a7654c5892baaa208888891111d654ded65ee0e2231445805d00ee61860a90093030e4569a1ef165ce9aadd71a6c60e929a984666266c8eec8a44452aacb96e4c240888032e06d05096614e5664b9358d22af0299357635390ac9194b51543b330911121c1ba2cdd61a292a2809903d8c2c830413b3164db8a4c1ae29dca55e54a1c0d2bb54d0626666aaaace8544489972d0a4c440e30e032a116854ec608a58649976ec353070394d72f38f49630d55135800888942344d1d2bde4e3aaaaab3335400a219c92bb408db06056654943d1a5e4db2bda543964dac11d9540a21001c4aaaaaa91121b1a1d25cdcbba1bb30b00c1049d38b02ab11c12d854e250dbc0b9a54c643b1b4a3e5dcc520aa2aab144664888ed07192d34e403008866b2152ad4960a76636cf305442cf70f05856392c96534224004a2200491492222222333345ab4465a67a5838468911015309478110229c3472a0aa845cb966589abc67b58961847b7ca80844448889194d110da99664a50c05a01c9d6a0044289252f26d50dda28da562e0daad56adf0de682221226333555444435aaa1a366019042375a0672834b5458163c79bc98ba6c1b7988a1b67b799a0888848cccf155111165ed6c15ed18c06812da26e5a081cd281c947161ab1a865c5e616a0718a728e80222222333345a54445b9b8634160860153064791b072a934c2c248a957b6cc51a898b7aa9168767aa011200051100048a884007129290400712aaaaaac44468e868906cd71253292003040c8f3614ab4e498b18f7862ec54c287573152302c735670f482232211112b99c2ba9d3b15ac00b902298c88220494593d5b5ad41ce1be523534b9a8b44e44cb0022220000a868f458f2776a10a902cd4f84705623300561192f2a846d54a8f2c64ca9472ea96f340000005bd3ab621aaa1b4a92088c95d089c34c0904ba84831b2a15bc5611a42d9bdd6340d1ba44d0442444a666acc888874ad4e6caf33202208e704e1304166984d4d74a62cf0a2f15336b50b2f9695940222001224001212001212000a1492444144355536222273338ab75312066601950437276a440652ac239bc37985a18c69ba18cb96b17a88a9a8000000888992666723192d8c995d6ca840d1cdc262885c0b24618d52e94632d296e18d144da22602221224555473338a4444137777016502489380b2053234a594ab68c16ca79a198b6781ab3b969a0898888ccced511116662d5e0610dcc06411b0aa1cc4980d1c0a6e31659d6986dec5e16961aaf166a805155552222433334668489677736190182063a4799050a23b5263bca15894187c9bb8cac4167926aa0140a003894a09001c4a508800e244445f2c8cccd22a65d316961488888a65e00500dd81494458f0328caa3116ddb26e1e99225ad15a696e2d1eb8111145662223569444989977648501302760a978112404a268a5b963c2b5384536a8ba975c8b749c0444514d8888d5e52565eed9951e804c089822da044ac12a71e56e10ea9cd65a129ceda55f20a1270448009444009222222399646664ed16d0748400002ad28f40473040a32270326eb7448e6c0c8f6a90ed4b6c4b416b140224000a2200091111116823244326b76b3cbb0000125957a4b398b051914b19304a5328766c8257a4a706268a0ca78a011100091200090900090900050b8b3ba99111222231ac2d411999c8c80b014203c1abca1385220dac634d4d89d35d32e39cd42de4d500924924924928282248595333354b64c2766666375014037816792a90b3c0ac29cb75148a846a2b1ab529519768bcaa4091110ccd60889e56515c1545c05819ca4c0522e8c908252f229c66da9b0a85ad62171ea65e258a4443335722567574963656012304511694a803294b8029a5687cbb7c43982ba75169879b9222eca6870a2206a58cc9040e5415c1e691016e1b2a2f01acc9a68dc52a58ac455f1088d4519a58255559634322227444a96a33313017088b14a3955020242b8697cab4569ba7b613793a1869c789a08444d61664888a1528cd02aaa6550c06019491ea5c42d48c82b26b218d0562ad9a125f2db11cedce80222225475633334555647a85983616601403a5128672ab038025cb185496a7b974798b4c6a1789bc9a2089c895116ccccd1555a282160d859805c0d904a1a482d0dec152c61525a9e6ae1ca9e61a06a72a6e8031777849433358a699955544447601102236254978b039075398b143672a58b68a1cb465ac89ab9c155555e8d20888ea11f19999a84660c05c0a68500594e249942b222d0e5f29d58aea131f104e6cae6803711269693337a56ab455544941601708b3425481650370ca3cb2671a98895b27a5939648b2ab29c11100191200188932222a9d1911139bba5303bb941d4c880a84310a3d4a485a9383dd1b0de4e41a328d9d461de34c34ad2089001288801244911920cd708888d619314156ec8dde6600501d885aded2428c9032b0720d9eae4ee229472586961f26a9844800144400122d0f4eacd344444888b14e853666668cc03006842a078ec80c54c98435316b8eeb91379633432f6757348224002a22002a14002a14000a13333344452252b857878642206656a99018406c1726939ab40832b9a6159cc8374b175bca57169ab8aa411100091200090900090900050a3333354a5622224a5867870598261667101402a91386b3b0c427c0a71754a698c49b9c58b7695a8bab7a60e4888cce1551116220998d102168065c2cc485018ae0d19ca219e568af2d68db26946df2b1ea604c0800e2540a003894a09001c4a17777434465c888272cb322322454648796a30113095028478a4bb780c536179cb9c5b126a6bac5392a658ca9b208848951951918e264cccce915584065c21008dd4ae2688c260551a9ec711a1ee86d65a28d71ea670448009444009220000068486ed9176d6e22222c6e08b2b45487242a6100960372c46a90f42f58d1850b4cd62e78f0940224000a220009115555244466673998ab333738a45570112096023845564a4c068a1792b4729a183bb6c7a93b879cba011100091200090900090900050db3b3220a2a8ab8b6549919a1222928139830c09ca32826358a91dcb3c5142bdd40bdd4d6449dce5500920e62bb4b514d2cbc9111129aaaa1b31a21bc008c01d0412e325cc5d051bca62b5bd8d1650cdbe339422c9b57089000a88800a85000a85000286db0c99de9e6b2e8c444888811016460d916048100acc2a452d6599e60695a1ea5d48d19e8e50444002448002424002424001424444d2e8ab49349746706c22eb2a028614d024624a0e4c597368b0cf95897128f66b2390cf5730260400712940a003894a09001c4a508800e2528840071292520800e2524a81001c498b4a211112aa9999b22b928089021ac3824d011ad9aa58bc354bcb58a4534e543d45bcb65d4b04e2ee444d4666690ea0220685280cf60c47247116d428b2eb9144a314ed28cb152b710122221112b39c1ab53a8098194b884a10211db24bd28b4dc28b46549da3abb0ac55c5450a2aaa666689444452d4803260ca8580b9006546a8d4e372b03712ed589302f74f08d6d185428b9111199ab1b9a22200a903c182354a11c51b8cb62dc0d44b5bab2d8cd0a3c3493e4700c86e0000ca70b678c40444428835805242ea2e172d134ad0872ecb947668b0ce78e4b5715280329b8000329dd161cb011110a20d386410bb8a85c1dcc9b22bc534ad21bc214b195b2e2c4ca0422224444888c74b132a466a602ce0a5287022085739094f2d70b978a74f0ced8956f06b5352c088888a221bb9b2b9111111c3d042032bdc9050e2100b9d465b2cd9cc52e3353c599cad3de2a4c08444444988a65dd555eb0028d61240d9a2240812462c973065328d5dacdad1e9cf2e91e8e6d2d4a706161122224443695845245301620534175810a2bc894b79368ca9ba738a397467895a3a8e100888880001934cc942982992dd423ba540332a58a084c60cd11e3b2dc613da9d3ad13149c64c1ce0c22224444e8ac6c8b28486802c4106af07234e41981978f4b092b50772ed5366af092771c18888b199badad435a22222bbc480b1041a124b88b983185de3ac4955acd39c952db543a2cd434d1444446222e968ad186ccc68a772050206ceeca044035835978e9512b348af67112a96c86b393134224004a2200491492111311222258a9a55968427737044038201565744110b257baa35bc98678ab6493ca876734b96989e14100354100308a888899112549aaa9c239380b101ab9a3c08d490306412349d2a54dc34b525c4c53a5dc604442450666888aeaacccd23002e61128a8d40406a487912356e32f4d74e25736d13956b12019989991112dc222255c923a00c80d1033ac32481ac1251e5ac3cd0dbab4bd0c59c30cdbdb4cb002222200004cb2532a9008495146ee7500cac87426213833084f6b952c4e98eb68a90c573172c224000a2200091510800e252331333222257844a478a9266660910172094546c0335624bc48ba917c5ba715893b76a86c9baa989e281001d41002c88088891112439a329a4a9480a159e4d44b083c104ad32a5b9c61bc5322dabc33e529b1c604424450666888aaeacccd23002e61128a8d40406a48631396f544e313972f4d6c35136b12018999991112b4222232a922a00c80b904e2b42581d4122e31d28cb438cbde53c56430cd5dd4cb0888004890004848004848002851a22221111329999cdd3908d03b52280c903b2c0d821a411be62d33e4c58bcde35c352ca8c35d54c5006288884444b2666714e4ee03203040e6acaf4089246e7956a330c830f75370d52c2b756d3242814007129412003894a11001c4c5cddba62aa2cbc11111100888821b03550da9190db02dc282341ce539e233d4c3acc21b390a1cd6500aaaeac6e89512683086662c02a044ec0486ac8a12636d30f943508f6f03734f46c915251c0888898225125811112d02dba9b4453cb100b98c8ba81c4a5d22851c34ad90248155c36470890012888012454444da611110ce4ddddd160c06805890d4289e07010ec065960aeae5da3289a57225ee966ce5844800144400122ecccd4a850aac8f532b30228c66024050b27522c60ace988e516b56eb52984378f7832e69072c222001224001212001212000a1711227584a487264443333555011036b592431504c8a6a79182b3b6a7998a2b75b96a376c921249244a888ed6b6444532b2d2ad2666669502802e07450326829805205956a2cf9116f4c990f6b36d90a77594c4109121d5d242a3aaaaab0b1d00b84941b12b1558438261cdb8a5455abc98e3254b2c1e3dc90aaa4a66ce8894cc92830cee02a6104e2480ae068d75736c3950471364b5286e4315390d1c22200322400311449088444ce66acf12c066755548802a0a84e30748816479358d34eaf970c570a338e26d30d3730122221113299a9c3b04c1b300b819940a88322511dd4cb0e43952bca3acb2cd35c5c3c50890012888012452508aa2219911129aa85b4d93442b00b81321c55c0884a12a1b0d65c4bbc9a9cdd3e64c35d63acd048888444b271112f612b0ccc02606c4e2420c88a50f52f6a32750a986f752d596af71318224000a220009110000111348cc643321222a9aa0b6793586cb942a07071c387b539486a64152052ab46925b5639a11200151100150a00150a000509c44c199abb93b49322203332aa808a049d112342841bb1aa0ae5cc0d4a1bd589664c515cbe4b0888004890004848004848002851508a911221999aa2a834d9b442b00b81b62465c088491a9230d65c4bb922a4dd3e64c355d3acc1330c8444ae66670884a6028034408ca316612ce46996f6a3508ceb4550acec37133891424924924924666668888aaa4a54b739508504440e2ee02cc109256e6a0e8586496b18c3734f4e2d0722b56d56f13993154111111999ad3223dca82b8bb33300a1a3a8d3c31498182904d2d8e3c454b1258cc2d355bc4e4c4d0444446666b0c892f0acae6ee2f2ccc028092630e0c41068d96654caf538b136496318b4d42eb7537401111122222d319cbaad3c23a8bb333300981c20cb83102a1de5a15462d8d3cc611d8d63cb644d5d4c510444452666b90888f2b0d6f7376866602c08f22b6064ea69817255952e30cb194c482d510af7534d14018d3b999acdca44a44422222aabb0089039b1242bce1841d602c8c239b952dcb548d95a2d36435ce0000004448eb159178e822222f0ef6d268550a2a2ce0764d24121346916eace096c6a956a702d590940010911b31d4cc4bc3bbba2232ac4808a2ab19242952303b0603c61c8d5b4d65940bd9cc1aa59dd4e088800c89000c448cccc8889619115d5cf209dc5d99a654050124861c18e42c930e8ea9659f2e28d91462e9d94626ea6e9044800944400922488884444b4c6716eb56ae4ea2ecccd312026070428e0c9218468cb950eb635930d6762f8b4d4f13753950224000a2200091333332225c8544457867a07177452919016049c187a2390b247073c1795b8a6b836c4b65c582a9ba69a411200151100150a00150a00050b31391999aab442cbdba9220a01c9ac280b203c8925194061c5d45aa42d4e65b394d8ce534b89253e55208880048900048480048480028511110cccd5889e295aede965c1a19ac64048c1d452ad90420cacd2f32961a5ee2b0a46a171971e61ca698492434d1724a88af3172eeeeae44445708a6c6022070c60e42869617359396b148cd2594ab4e32c4d4f07891502220032240031147bac8828b9b67ac22220001441495068358201412916380c436969b7a0579a836b235773a941120025110024891113e623aa42b34b448c1999b2880a01ad8814193e3954db4e3a2c5d525c8a454b5ac539d2b4c0890002888002472db281e509d99ea888880004d44e62590d6080544a82928e11da56d81e2e4ec91d82d15e165044800544400542800542800142a2ab6688914ceeef3086666aaa022052c40486aac8e0b2e75033736708d0c36547734d158f28222001224001212001212000a1554ab322289443877182333344a01602451058359b260b9679b81a6c9c3aa16b87347958ca7961251555170989328d6d58a40c2c4a6665170444aa028e6b22ec75041134b0013482d37296f8636c98f96a64ceb960224000a22000916166739a588847a44474a453356601120679224066507843c8bc41a97ba325c1a9357b9a398b9811200151100150a00150a000508a221111c088965421a85dd83aa80c849db3e42a5aa10310c38519539d48a2e45349e44badb339ce0888004890004848004848002848888cd991d620d2dece501999a04405e410c549188628c2d4a22e891cdda726f15e84e9532b2e68 []
private def s5 : State := ⟨[2184,2084,1344,800,6146,225,31],(readVec13 [0xc15202841410a0450128032809204842411204900c602221108882440612108482841220890308143041802a405082805220901,0x6803081820c08602300924090848221810a08442901420a084a02481220908320184]),(selectMasks 0x1fcbe943feed7c1f8f80 initialPairs)⟩
private def t5 := readTree 497 0x1249249249249249199899b2aa3d9112ca334385550d144400c813254459a502941832e58a2e33cb3cad938a1cd5d0be4614bdd60444446670888a8f156a68aaa02c60b02b364e5260c4740963094ed342f36cd173522b0f14ec93018888c22b4b999bb425b4c5c5a00b01139582889d29e0649cca33d5ae2e321d3a42b5ba4954453ce0844445288aae70a76eaacccd42232026c12e4d02042908540ae9275791156927678b4e2b2d0f8b72744111091222b4a9b9c2aa4b5448c1b33300b819c2c03492521e012958b45cbe4d0ba58b94d2a435d22bdd530444444888b4e70b2cea78c8cccd6f636026812ead17845281448e1742b2e7914d662717942b2d0f8b351502313333444a5a22264995749199277701502866907a3304283b9bac916b583854ca27ca58b17c6a2654a40c4445adca9cccd1111a951540582249c94144424d0ed212609edab2ea4ddada15e26894f16504444445288ad866714cb34d782c2688803006eaa208249686e054594cb192f6ed238730d596eb6d3474f4c1c8b4999c3b222abbb2824200881491922c4d81a4302ae63450bd94b8d41da3535cabd2564908ee2ee6d34c88b0ab50ab6a66c68d202205124a064f2e68a16af8d378869502d6d6358ed27145891574818bbbbd514119ab2c42ab2a9491351808821ca2815be151b852b9360cc5ba54359e5d0ce22b44c24e1d21048010254910914a21b62aadb1b134440c2bb385580ca2b9a453815e022b159009c3dd5360ca98b49461c3d5e25d1d50424444666d2a888eb2b70772f50a022610c4968c045468f7818f032ad12f4698ea32cb2d14e75738248888888ccd69d1e1296598e5658045aa2c050c215e446ca8b0c18d4ae2951e6daa712d295f1e06e719e312a8000000111385bccb8985316327446481a7959644a0b71260609a53b78c2832bb285a359432a1759c1480029420029402029820029802029220029202029c91111119bb2c232a4300c98239ad43891598495859bb24d34d434a8c38a3b42c3252c40a40012a10012a01012c10012c01012910012901012e4888849a128cd0ddd90069419d15d6e084e0249c32050e995ea7226ae0c491a4d2d9e2049111111566dce888d959ec2a298846ce0c05c09a26b0650d0149c0d0e0aeb19e55da6c862b2546ea2cd9d6a82221223334555445a66aa3546777011906828677022034a3ba59a4516c8c9ab43185b86c97b4a39c148000d42000d40200d82000d80200d22000d20200dc9111114321a21c39a300c2832ab8cc891540495821d40b4b1bda43d1a29bb4d1a5b444102800a85000a8500026484888911714ccd55525d81e1cd599a93280440e609d99ca8810da416ee86719326e8f2285ed522deace616b04240024240012292383333a4a562524c5767c09972a116838015022949c1b3840a2ca09b3758b64c1c5bc45a76671b89b8769aa0ccc4cd195148895112664220914405808e29e325cd028a4c126c516b1d9dae71855e9686e1cae2706080026008025200025080025008024880024808027244244466888ad08b1002260ec4f0b34492611650874cb9162e6ac8352ead356692f510304002300402290002284002280402244002240402392122225573343764890115086476a892b250a95b9a471682b871c463a34798653ba488124924444c4986a666aaad736eeeee688828ad0cc024150c2e8e4c8a07606b8b3194e50743375632992cf9096b1275c238bb99cc222dc54aaaaa99b1d3400881143101e3c19a3a05bdaa61d490b230c4d3c52dcb5a54e4e08eeef13488b0ab26aaa6c66c90022048c64a72f0e08b40af4c334f0930364374d04772d24d573021b99a24cb35c113cb8335b2aaabd1c180882d14232c9c3023381148951e0c53a1db8ce55e432cb95252089e1de9adac88e29e4c0ccd155519990044151648d59d88288c0e722c5f0ac6a1c6326daae116ad26288600809488009480809326226a6cec76e4f2ca8022086846409430b0d4194d362eb1524b2ed0e52ac8ecb07081888cd55a999ba42a383bb911120d1c00b0114a2b9288c401a054e5be2b555a31c434dac5bca65349d1085000a8500024519999952ba24913929282b34140c3b8b80a025309b459b98522d014345ccad5e20dbc92bcb645d94ad52102800ac0100aa4000aa1000aa0100a91000a90100ae51884959d12cdcdd80614108c8e42492a11d94eee2a55a85229e61c594a5db20e00424002424001228222acf4848cc4d54a0ca6eeeb43686602406b3100f628c6e9520d43936a454f76c5909730b878730548249249231111b4cb5233378a458a9aaa422222295c01606978a25112903a0ca3784b7569cc58436746b85247cb8b93ae0c4585112ae0cce699d9415542a6080590a49c54944010e30e8eef2a5da09e60d1b19d62e55f132a7849200000a436852223654863acac41976ab3512c1700b92c0c9927b63581438642184576a74138589a1044591115562ea08925e0c045c18c98a40501149716a5cee18ae269d14ee5e1a8e6e32304116444555587989a34582011206236390150457a49c5a71628b8746372b8a368c3b7a8c104591115562ea24c96525cc045c18ca0a40681299532d5a5e2ca8e05928e56dd8e5ca16384112444555767829884867011306232580170465a4895b8679a3237ab64a1b992a3b798c10445cde269116a1665554cd8d1a004408a1894e4630126415e9e30d2d269ed98e2addcaf18ead6704111737387449a5a85555363364401102496253814b04a0ca9a6a398b72782c6b957b7b35868c99c13388cb33645a422aaac382221999ad4d00881b92921d0d2032282b11e38cd3c65b4cd1645dc93c1c5b52104801091001090101064c8ccea25e1115556650405c19194c9060e8c114156468a1da1e4ae869e21866899d220268184776ab2225a488505453333a76a4901103469253b8a20728098b7a651bc9acb761ac9bc49563b74a81248844465d66948891129981998a1cd00640e0d158f0449009812ea2e55eb0de256c9ea6d6f229e9a2784111644425289583a33497032011706235672b1aa4034a925a8793b53864892c659b788c492000002aa9e0c4449d31e265048e55e850da1a4d426c850242d610ad8de1e85589cd1618aa02501111198a25653258998a03334440750446b2134713c03b099cb825796a7582ab7a5862ca38696122000d20200c8ab1112bc53aa33dd2548980b01c9a2148d13904d065d3c30caadbb420c5b3dc229c1ac5085000a85000244c4456a32c8ccda52a56d9a08888aeaa940441d925189c68dc0ec328a298a572e60d661316d15b21ce129842400242400122910888d3e549113d2a2c45a391999c25600a8361c359b08bc8140151a4d3ab45ac4e53ada4ca1e5be49520a40004a10004a01004910004901004a5444454da14d2a1a4d005481d08ca9e4459c224f2e191ed66ad592268a1a8dd22d21052000450800450080448800448080452ac228aac46656e88ec022068ce657502a406e1590f2c42917370b4ed24930d49350824924924924900888880013ae64d9202122243c1b31d45221c0a81848e0cbc935ac55bab104b513aa9423dd145bcf111106444888aeccc54f3402a40e68357112840cc0862eb975372c24aa9262e753784c6b1c18894199bbba2aa3b03321008caa103b48dc01ab9c3ce5d1242aa61b55130c4c5d3211d64811110c4666888aed2f2a4222403060c4892230e60608d4eb7385956ceb6ae5538c364f4772b28000000088c3abab21091113d2e499dd344b1260048b9204e415ad53a1b0c1aa53ac3b5a5bb0acc002222200090ce91684044454b552a874ec4e4b4326123233068b6ed5188166d098d0a476d0f61340000000889c2c132e091114a2aca3dd31899228048b3c04d59a2c33b43a58b952a9c5955c350cc02222226668cab32d6e7244516e804c60e958516230614213588b2cf0acf076958b6ca48f146ed3424ccb1a22dc2b3bbb89c41b5480a9031b93d44cda03a060ada31b58ad250a9d9430d1cda1544b08a4aaa8d10cf14666662cc2f002920ea6462caa4817210392ed565654f89568cd0725552f912c3340c42223bbb64c19a9989ddd22ccba80b1041391cdc4a2a01838d9e44e528b250e33d94dd62bae2552089dc5e0889552555a98d6ccc1199d1dd0044c32288d99dd4095a550ee4722aaf1a246e91326ce29320a9048800948080922e222246e70d08d2868aa0300aeb2c480a236f7352f4708d6506574d06c8744b2654f10240444440006eb930b62022238ed47068d295142a28c46e8104530c6f2b756eb900d36ea6c2f7471614000888880013aad55a382124c49b31d4123aa1c8818508cc3935acd53db283612294bc5cc3c9091000690100645588889519dd51d1c4e24054c10dd886a4a8a41c1c5aa521321a562c6ac610e6d8f162042800542800122754f543036472794c0000422246664a92b2ce100a3462426cb968c18ed708528f351648f700e4d714021200121200091474e2ee666b91112b4444408cceef88022414d2650cee60716ac98b432d739093628b996d449168b9402840022804022440022404022161666627392a25140134054829cb06697387a861572435b3987b39a15285249a801261c6b46389c6abb222223445436656337750117068a524b62340b709891a2ba319b55ac87982453a9378caa10a00150a00048931b3113dbbbcc2844a8888a222301980ad4a100b23b13cbe435ac3a994c9d465da52c0ac5594c08480048480024549cea18edee62400044448ccc89520058f124048d496e571a3281ed91d25ea2cd1d885caa5a584924b2626e8f356aaa78c0cccc177761133268022e464d0d67360ead4b715242788f588b043188f89512594b5000888bb41999112b2824a1d2d1bbb980b49423ac250881812d9cde53b64b4292d5e34e25c539424e09620609564e89988cc11118dce69e4804418925d50e260158e2eae7149d8e85df06e2aad1cb2d3270488009480809220eeea6accc6a6ec29002728a8c4a430e1414eed5168a7253847430704334936d0024b116444255b5c777452733396ab90118062738731bc640705a52b189cc8a469953a6c29a39259a122000d20200c880888aa3332baa33a180ac9a1b1413988085b534dc3a1a5145acd5ac3924dce540085000a85000245e2061ddd6955a664258cccd1d9d00440a0a5080e1cd1d616ecd329a56c69184ab2e996d0e2ae6042400242400123031112b4d52448ee0660aca08d08c0226526e846b1160a4f38e4c35316f8acd7438949966b57334249232b9233354544a59797656666077778a828a2401160a5867728403474b535a1cb29b413ac2cb19889bc6293ac5b4150511556b0e88edf0a0888a65ccd0e1004419ed948250d416b0adaee85e51e27104eda0f289e2b25e2904117544426ab9a9a863a3330885744501130526238814c540a4a9a721c8bb6c9579b877926386752ba210a00150a00048b43334ccc5113ae4443c22999a1bb24a008811ad9281b363c94044d09d35c38d2258d629e2da3c9655d208480048480024508888e531900321a5261c811113b5b43cac2b1ca0210b13e020dbbc18a8543065ca1d431cdd1545ae510a01008910008901008651451591891aa55ccdc044c14c908e5d62a02572ea58551ddac86920a59ce192e0a10491be34cc93d99dad55a82aaa11111333233a1980884342529631849a985cdb90d64538ca620c3dab5163a44e570c224ccd712aa8930e0aaa66748cc80220664e84a62ca0cb408f69433053156f8f39124f79570534214002a14000910682555b74368a773511477478922401654921a317220850705ac9ba29b6a38a38c6b7b1394b969c10900090900048b08b22b44133da393a22c399c34ca2808d1a1a91018c84483e43c358d14e4dad3de13522dc9de24e092492492491aa8a999c3da224b3532c039391044c00b1251394c29801a462b2b50c4bb5e0e5d1a58e4abdd0b94a55d30722c6672f089116eca0b2b40220544aea8c760690c10984d342eb76e348768d3172ae515924088889124aa2bbc44c1c9b1a22203283dc94182099380c0ade4ab51bbdb156344d1aa1cd95650cd0f0aef4951364446a730a84484c6ac0220ca68e40cf6145304758d0378992a2ed23591772b8876753c5408b29344b199cabe2c383b939a2200881aa133da0d051c406565b448ad14ad9c93e5b35cb922a5d00c222ca4d0868886aef560eeee8a6a02212a64cf5028048f40f704ca759738930c5973074b0593673c2488444488a14d6114ce5a909111218055c1a6a51d844c82f08c2ace159ea696f209e716ace611eda703519333778445866570a610150262732a49b034840b971b4695865a3471895a8a1762c8c0a85488a5e11119d5d582ec405c0d8e0a6d2ac092102eb2324c5d95d208c5e966165a8da380000111362632b367b18368451ab292a8400915871809b734962546735a5c70234a6778c10445d115a4de24e994ce0d5551a404481e188e9466d029d2832560f110a5edae0da4a5d6da2ae2706525546828393779a739337119650144065823a155160bb27089b432a6782b649ba8c1937aba7c9c122061111a6cccdaded994cdce5ad69d14044821d48ca610d501930325aaf1ea58551c6e4aadf2a572a29844accc444b92770730caf476660235312802a8152e4622d24840ed2d970a78d4ef470e970b93038979174c244004a40404910000012183a851668616a9472ab53236490502799509421a36878b7a514734186587b8a1000000889aa5e45c9299911114239a5db3cb5421a93085830c18c84a39dcac53ad418be14a2bd15d40d20910006901006440000045949e16e2d5d5ce4d86a0a891ce42245ac1025d9486cd6d1a91da8a0d5d0602284280054280012299de451115599ab24a55ccccc12e54458060c1c948f11c6c1195da146ea256a2d31b2a4a2c4a9ce58b2904880054808052282222ac5488eaef4ceecc02a06c6464e0c32328e14f92b156544b12912a9464d1316914212001212000914924422224448ac90d48ef9246660aab402860eb2c6c022545136753348d6f90f885149972b6c6f4f0b3c1888a4143a199cac3bcc12b3b008832a11a2830c541d81bcb3cad15295d9453a252c934d9c90c8c2ce50f06668aeeb40ea70802206a844cb70d1207980f56ce82b392af643751294575932410888911229a2335b1b482182aa80bbc62c4934a8881235032dd24e1bc3d2141dd3cde4c1d54b09100049010044504445114a19ea19d4cd5405cc18c908e1445102672aa55d921a4aea61ec89a14e59ea2848800448080422622224a54668888ca508a02c12b246f16a22e0680689304ed758ed0ad251516a4f5871424961e6541bb55b4bc91989111000000bb23889aa542b38a1063d8c29994acc314dd31a560a5bcd431058bc86560a948aae7110d5296caccc06688f08e0224126e44c09194b1317712c38b4e2b8e35649734ce7927383b8bab44a2254accb1a224431baa98089035191243aa1a84bd84bd0db2b44d9e50c662d141cde4d085000a850002452049e625112965d615e1d5999a9091c0440d48d8ed8926811413329ecb2146dca860e65db22a56e78424002424001220228b32e4f10488b00cc106688ee94022c686a44c62e156f0af193438caf3577052b9296d47945382492492444444528d56a666aaaf8cee2eee6acccd11300280714ee0d250126b44a4a3516999629272943970f6d93678956423b8bb99b4b222c2adc2ad299b1a34808814351281cbb9a285adb45a1a4c0d1350dcbd9464d41654d00442444aa8ce7068c933330e62f5002ca10e2926f454a164a819686d14ac27654cf2f139470972d382212222333695494b589b0098b6666aaaa0117447520a602a534b6a3c718649bc3878519c586c7ac9b38a62090021202020880000018c30d5c12b11108ca41d5a8b3920b849dc0484c512a3439d29208a132bd1bb2c60444445474d0a8890af0cee2ee10ad739720266178e8e80259749054502d0a7372b538b46cae2d394b2c950439111441aa9a223cad4860d2333315a900c03339985b512942502e2c8bde55d1c4a48ba9e0cd3bca5e53085000a85000245109111222d2999aaaa3b03c39ab334a6480881cc513b3394821b502dc8db254de1e450bdaa453e59e42d3102800a90100a4488488955dd10ccced10c5c0654119da12dc0a8d2494de272ae84a265b1da06f294f29a3042400242400122885ddde654d4889562aad9998cd0cc1710045913209a8c1f024adc9410c5f2a2e597206ad68e27216e4a9848080412a222246d688a8d32f72e840261052ab180f0226b41728d6854eec47468ad4f6514924718249248c44456b1588cce95d199de5e888888992f00542225d1c984600d8328ee562d911968f2e9d5249272eb24ea841117389994458559a556336346801102863a253218045095a9cb464b87a263a9b787ba6379c980c444729190ce121e2162a508ec05808c9e5e294440d02e311726d88d9255ed9729f2256c9a5024222888aaa4675699b09957113a6cc501407735629182c087a0a8a14c36b58c453649bc91b35b32a00844591da69888969ee81514ccce5b1240440d15e094e47240a8222ea561b2ad1d9ea2f19d710dd0a8000000a5b374222543c7826811119b34965a1b38ca217034b290909c65a73b7452c564c4367817809e10a00150a00048a2d92bc3cd2223314d304c1b199aa5a280881b94b101c2a2ba538360d5c548bac5c10ce54c359e3950084800484800244c4444960a0ccd72b328199f2ec9e091c054111a5cdae045c0ee432a8951f2516216b24a25aadc98e80492a12b22444697a8a99333333555550a76279401145a6803c52024a9480961c7ba9718c7b628c7c3b656489bac0544444e64ea968ac8288881120155811dd8a06cc9105426ac698d5e632e4dd9d9320f096e4f22a7042800542800122644252626898cb6e6aaa0eee9250804d4114b62aee50860f4959092d027842c7730b92376328d342120012120009131aaaa3335c8585b24b20666777490114086293276a7038c56451ab78c979b2154c76b29849b39a1249246646747983a459575555bb1b361ac201470638925b6c670980a29ac3418c24ba1238738b5a29349e195d560e5cd1a405cccd980509215c0880d5a18296c65289a1e8652a4d8c625ea6161891112999a82555860564033307aa40114362b872631709565ca63798a54b4b728c2bc7a38c99610888910da5655ae804460e20199ec091e0c541d4608811aaacda5ea268d26972dd464ef32c65861a113625ab444826999022201a301734256985921a06474085c3a71a7b687b98b85236b5c9410a00150a00048c220a2c44dabd1103b1999a3cca00881d3449101a4a4512e55ab3c90c2b0bae5de34b9c354908480048480024584444d59ea291dc1d6488a58e5406008c95d1008465a9eee9e0d1a0e95a6d322b2d0c8d6248492088b2222c54d4bdd3b2939111029aab4b49b1a0089063d415a8c824aa13bc9ae435d459e341d3dcd35e41de2590a22284aa528f76f14d30f0e76cc8b480226107644ecc348a0cb81784f52ab3049552f895126d2793c214002a1400091818a83a354222436b55729903365244701170346589b0847325a24c1c95259a76ba61c84bc69ac63a0109000909000489888b419aa23b4dbb56111102a2cb5a4808905abc194a8dc986465ad5cc1b3d21363c52232dd3bd1d00924924924924924955454de21d9088a11de51a25e64044094e241ad56a0a429f1119e070e8991ee0c692dab2da4ece67838817444997333ab56675011206235a408b043894c39cb2a167576b43a215a7876952898e04cccc88925d69d0d59859980608291e5940e8a0f182dd854ea116684a121e56dd2da54aa2482671572226454447560a688801103732989c74024802ab56817a3c4ab293b1a565396785cb940d6198cce96511de995c110500540988c91eda80d20c1df0691961946e4c63256e685e0a2e6500000011146282462776517437936ba8c1a759089145c01092a43786560515326a4273b8ab85960e9d9ccce92112159d941551404409c8c966de80d20c15aedaa05f26506e8c51a61a55ca32650311118468973337584a5b6a8a4015022732a0611963b0c93bb4879a65c9543674865b7482ac5981555554ec8e211108ccd99998c446405c12a4a1845941014d62b0ca5e2d29f2c8a61ef32849a6de678211119222574aa375bc5723333444440156098a93640162a782c0a457b38a75b9278bc564389abb98a208888891114dce1699d6e191999b1e87004d02a5d5a300810ea49cae056adf24d92066f20c565a1eea69022222254456633a4555ba475879991901303a74670962043b285c6ac54167818b9a3978c187ab9baca200000004dd51e8a2edc8888861059a59cea12d4986418ea642c245ca12ed605ea8515cd18a144e16784a82aaa6472e8c866736cccc682ea032416e70d0e0aa4d56a6198268f25152290b52cef037485753818888922a5b19c222353bba4300ca81ba11bd300a9c532062da463495cad4d3db3d5945c149099dde1d99b2b111155561c11250cccd5a40440eca8914f1d8191415f0ee8662286f2644b22a249ecf0ae98321333689985566779955148016045423250483865b96a9ab2174ba132779a8879ab27ca9011999999112aba4cdaaa6314cd3058b2c5400a10354bcc0399a94e12e2c60dba355c0a520dbc3e35d43655400000011439846508eccac42b2b146e24e8d22a010721338b4248ec64d097034e8d42468f20221111849546c222947bbb0747723338a9016033a257b351180260abca849c765964528967c574389ca8a60cc48ce225d19d555655d452c0581b108c94120ee1a9d62c669d1a5c608e89151c668ab2640428005428001229999959edea511265d5669eb10ccccd4440580949c900c5861d14324cc6af22ea311f2de26a54eae260a98221222397544555a866a5184013304a797ab8024945285c137a8667193286195ab678b499010900090900048a4706667494ac4a498aecf8132e5422d07002a045289383670145941366eb16c9838b788b4ecce37136ed4c18888b2ba599aabab4aca22400b0112199502488b9d842e3a451b453b42bb54d924d43cb48062222cb2a866eaaad4b0889202e04c866500902326e12b936af0d44f57172868556d174d20249246666694e4aaa9648f32cccccb233124290402e0b5172d2c6640b20696e34f8c683758b08596f78d50550f5423bbbcad222c2ac1aac1b19b4808812329901cbd4a3a02bd30dc3948c255b58cd91e345c5490884889aea9111556664121e4cccd61c0440edd14a4e4ad4124152a2b1a058925db06a2dda30db2a70313238985566264955148016075724325483a05606797b9a8b1342a918824a93b6a86085e20eb288895d9ee415550dcda191004412149894e61900b02e72169f2ec4da8dc6e69964d2e6a78111118575222543b8b9baa0000c354968a2c3467a071c492ba910357a1867458246085367042389c10a00150a00048a09335bd3a121991c5504442aaaa9a3180884a35a942bb21825501e53c35d0e3cb590ce3c165ab9cd0084800484800245122222d41112d4b635bbbc3449a50a00a81d49093c3a520158235dace39b52d8acb1c40bd64e49ce06222d3266eaaad10888202e04c86a650902206a14b54f6d24f53092e72550c8b6d08249249244222324450e8967554466666c8cccf202aa130546cc22e4156152f096b8d4f88a50af96886d2f793144008888800242ba45a10111153554b21d3a81393509848c8cc1a35bad462059ac262c311dabdcb00000002226e994c8c244458a892b775078264a80e331213146a96ed4f0ac2ce4884ec74d072820888b222aaac499999bab6400c903b2991c008a53dd2dd4b3a64ba14412d4b3c1dd325b4808aaa4a890f4712e706632e2802ac08c54462ea880b6142f0734574f3704d706506ed2d392033330b25a2aac49c61b99d98222288a80c90413a91d230aa05328ce5c5645cd3d5be4990b1bdc654f08088888000e15f32e0404445deaa721e58d29e82545a8a500c8a710d96e2a04c192e14d61852edd67872212237386446a43455101805753a6240529746b91b3879ca894c168363ab957ab8610111110001b2318c6600888cb454bdcb9ad450620bc15c81914aa1b3c5d6321a82b8da0b2c5d45ce0ac4444a8ceea8e8e2712c02a60870f443524d2140f2d628a990b3518ed6328716750c214002a140009121222249855777a9a3333098657850113046b5237027587a45341cb69ac48b86b19ab46c396ca9a10900090900048a217777b2256888a5a33330466749401130b629238677028a5c47516b29ab8494a15c65b93489c9a1555494cd8911dc50604054c1189dc920158d1e6871aea0a6690de6189a6ae0ee2085ca3c65187b4a6c00000122221333118745593a927850402c3154c958870a6b716ba44ab865b37216678a8124923a600333b42cb56b55511111122222076408aa9c0734182080385315577b269c64ab03496ac72b1946957aa0045e11d0aa68ce20cccd111dc04595d6488d904024e00d6ad069a58aae6272add518aea2e4897b774495252256c151011110333087708443962821a379042101656ba3825a4b7b65ca8c63ba5caa00911108895a55a59d68d8c4c21d2e120054c1e4848e1d2d0829329b165ea1eb2e06594e586df26ae78347c722259533497ba88888045931901720c54168b071923c29a53674ab294673185bc68ab4ba59c10a00150a00048908bbaaaa49132534202341aacabbc980881bc94105a8b9a96585560b3e235144b24564e5a41d45cf084800484800244ddcdd10c960e566e1d9998088a64560051824944da09e412b1ea6d4aacdc7120694e2d6c9da2a5278 []
private def s4 : State := ⟨[2084,1344,800,6146,225,31],(readVec13 [0x90448124031808884422209101848422210905082441120610286403041810c015402901420a08500a601220908480a241110850,0x3041810c04601248122090848221810a08442901440a1050425012409104841900c40610305480a105042811404a00ca02481210,0xd00610]),(selectMasks 0x1fcfe943fffd7c1f8f80 initialPairs)⟩
private def t4 := readTree 4 0x42400712805803 []
private def s3 : State := ⟨[2120,2084,1344,800,6146,225,31],(readVec13 [0xa105042811404a00ca0248121090448124031808884422209101848422210905082240c2050c806083005500a10500a601220901,0x6803081820c08602300924091048424110c08504221480a2050828212809104841900c40610305480]),(selectMasks 0x1fcfc943fef57c1f8f80 initialPairs)⟩
private def t3 := readTree 563 0x92492a0000284000280400194a0600020500008a8420001292882000129249233033392226ba46664795585277747110021937518336b72656a5b8a64092c9c04a8a47b85a97c84c2859aa24200024080024100024020010b0b33211112d49999c2429180d1023a9c0349bc91c05a5a8bd630d4da463d0dccc62a3b123d4b12040012080012010006555954908a91cd8d11dde0ac0580cc86c1d524288ddd1712971a292065a61aad466e29ce249a5890080012022220000ae744f76f826a10a908cd54a7050373360505632e8b58c64e83988ae6c684b3746d213848040009333332222458544566b772646015203a16703940824737bca94516877198b59ac4b6ca98c2a859a118888a22213519992b4bab9059300c042925be08a0321b9bcd659534ac3b44ae54b5c665994b9ad4f0434e444b708888d0e6666022084aac175120c4864673302d4f6af723190eb30eb34c8651c11111122222cb19a9e2cc8889d5bd500c201b30bd010e219484dcab5463ad3e5c642cbdb0ad3da29c3d204444448888d2a6726ab0b4c9222618f98034806d03182440e86c4b732d56f8f578b0cf3516b0392ea86cf5411111125221aaa999ae5cbb2288b8333300d203a40b30910421b1c92de1ad4bc4d463dce5d438e5ce2bd1d50444444a888b1466668aaf5921770c6a22202e072c97830421686d4a5534a90f8d912b4ecf59162d731872f58408889322d339b9ab354a9b19ccbcc4400a201391cc8089dc1e5306352b9ce35952adbca63e5a945a953540622224666d8ead6a889348c88eaef7660330074490e0362e775881358cae9050ac539538cf8d04a6c54b5040a00009492462666688890a45056af2b2c8ccd8b2b8003684546c18c6e60e853014a3794c3136af4f0378af4d3849351541091112224aa9999aaa3d30439ab300d81bd14bb341102a1be2acd0c5b63c30c4e55ca0b3c21dd2cf000000198b6d02222d089179542a4b26d424ee752a6013442e130a6c4948c4b16b0d6e9964b028ed3c0888889b99ab22222bbc3ac04123330128254bcc5b408831a40be14ab559ad13de14dac3155e4a51d00000000d16442230a84ea6a444f126d429768b2461014c32124a918554ec346af0d686af038ec934408889234b4c1ab333bab3a224400981baa93da48c0e043835125cd65b511e2e244bda924b6154d09249223313354445a22228b5ca9c651624414301707368604a3b43842c0bc915867abb91aa8659ca58b96c5972aa0888489111654ccce152630058e65805c0c9a14226892ad0dcb2c661ade9ee6c55a1d5072990deea7871117244445333376b52564590a620114062879ba81c094353ccba56827969baab89359682c48239e0458444ccedd5111160e295e649215c0a8119c4e61e44580d28216c9d5a2b18a70aaf166cc9da132a80000000a8262111854465342226193bab468741230109a1409956821b57cba356872435a75a7689a1105112994d488960ddde5e9686c05808920e629d10e409c0f06cd62b19856ee2996f226895da6686400026080026008025400025080025008024c0002488002480802448002a22444442222eb2194eeaf0c87294d74c87704244820af34e6130cb8e61930ab46d00030d7204a0000484000480400320000b04000b00400a60000a44000a40400a24000d17141443333522227654556011309764860a1a290325ccb85694a7a918b87a25b698239b89014200014020008a492490888b9999a34da1425e111111452b4653b00a183c812c08949e1d855624c33abb2a543425ad492bb5d9be4d600000068486ed9976d6e222228f4d2a45487262a8000973712ac6e90554eb0d6c50b4ec62f18f0338088b92222aa9ac4319999a32a43b808d049011b20bda1cd82c51a3b54b45be429353c4d315d14ace0222e4888aaaca70d46666acb0f320228048046d032695580af92c5175536f714d8ee7924c8e56b38088889199436282bc00003bd3a594a29d594b0238ce18c28c9b1422dd54233ab901b5c503e1ab14e0a42aa8488c4f34eef26e6668c8b4d0aa022610c04728b08a8f80e6d0373257518c32557152c77654f948088a4132a93231d44d19999cacd5ab23808b842011bc8b1bad604c6135a3aab145d55e4a19645e14525208f0ee8c44d331511706626cacd0b94b2e02860a40476cf4f250f78292ceaac334835196934387770a494c249109112abaa2525c4cc99c1abc4a3d5008982bb11d015122cae23dcd0c3660b5c3a5e1b5e543b25cad00a4444c8cb1508a6626d0cee02b20c60842ec4e2c73508a6cf74eb169152b23748f507691c1109123d353d25b349b2b2b808983a8214c313923455ad338d9c3c54a8cdd241cad59ca470a1000ca0100ca10004a0100498000491000490100489000505541144406121de5704ca069d8c10c996d2856e66081d9ea608219051c9815c1a62105080015008015080045008044c000148800148080144800182626e64ccc88caee86a02440a806f528716acf68350ca53633517128ea27132f94d082804000949249229872333365748485aa563445440666677177012309714a62740b34a9a8cc689b21592cbb18c5275b6caa3bc9b200000088a1529595dec44446e16ddb24cca9d0505ac2424984a4260c2e14de998d52e11d632a89d2280000003237846a784b1111194488895b3aa42715408083a9290967540b8126527b63456182a36b79c14444915521a4e2e18ccccd110594061c16988dd044ad421f02653296ee259caa24dad0ca964aae70488cccc888a959121d5dd5c9d45d999a626805012284dc18e6c0c91d72a1b121706e6c5d6b1ab226e966caa08512233375687a765a4446678011302345249629cb304c0b72695b1ab1a75967a94835a989200000044610ce1191e088969ee5506aa08d89642dac4e5c26012d52de99d084d9609c5da8e4848ccc8d11115955c8995991dddc26d884804d00a055eaccac251daa16ace3245a696c626a09ee6b125a2900111100084363996422227a935745a6328b25a11c1034409870194786a7cba39286b3968092194598ccc95e209526211da8044c18d14a25da9e8c1302ac995e5646c689dca6e90c92e2384911910e0cd6c88995e15cd4481ddde9aa98060c24c509dd2882cc9e6f2b24996462ac59162d6729b1662ea0666624748a35a7975894441a01303721620b46a604895ac5ba8b891351b49a725b97592890205001540201530000d22000d20200d12000d8923221111299baad1d3144000bc0230b1c482214c13d52bda48d5c9b8b2d9a8b44a9dcbc7092632335626589995ba78a611407773bbb30154064821773b93b60a8c995246ca157a25c838b1c27c24a6a60c4448d4d9a529ddd111985406601094c91d856d8c1e31ae8624966ae698e1c9169e0ace385008024c000248800248080244800252666664452aa888a54ace02e8a02c08f43261706477048aead9490c3834b2d1250f7544f3724280402260000a44000a40400a24000a9333332252894445a8867660018207615264033579248989c4a3bb71c569b15b67942a878e13bbb955a22312dd2b232b0042c92111199a2a0089c4654b03901a2d138260b39450cdaa8b564de341cca1de5708288eaaaf74cd4d0c600c692e688ac023046e525008e08acb412e36755386c37512af65126d78b38249249249248844448888d290f152adaa54955554191804e01a1d6584482c8d9ea6b28d1e26ed269f21f2e4dad171ea0ea825152222333698b86a3723444011409537465bc542039a03a79c16b86198a785b6a8974687296145555dd1e2a6a6229d99998d111c044cacc81811559e24320a46b0ed62a46ca91e4b26eb1914d270a1a112522b493343645967277370884016205295788110b23cb6a94b789c14b956934867c547a8c63a20850448889e64cccd61d1d42a9a82d600518d6a46a2c40188e4b0e66dd611b1522f1a29d32ad5e1eca884884444c888dd51731dcee2890d126805d82a6151a84640b1f1c2630d26d499d4e2e2d914d29a2e8a782199222275833365584085601703b4814ca9206239a72817a5839517864a76b564ca36b8e0cc448889190d6a561a2a5554059c20c8d16c5240ae0981206a719ed872715d1e16acde2640291142222c7a33339b748790bcb80aa6a011534c82b5a10062394b3a7bc91468576a8998c67547b5866a60c445cccd5a629d25e5111211555d8c04481c9892944e14c12b032552d8dda26e98af2a65d5a2e6ea8031666333177552a9267a2222884649045058371208692b35a0c37b41a697c9b854a9b714218b9a83a028444518d18e1e58a61c8888918e66405d422ad4950647280ac8270d1aa15e18d1edf2cce5ae2aa0e80211c4222265a8788cb9999383330764a624401130b85539012c4a28998a36a7b4a57b6c67c15a4b5c379b8ac124a22226aab0f444448c6976acccd2e68e8030047754c1222a0ca57856f917268b8e751330d94d8e696914c1320b111143b9999d43c4a03c4852008a9a2cb14d5b00311ce1badc50ba665a3450bdaac525ce4d06a444666aee889514ea82822602cc152ea4900468069196e2b52862d795172ed50b9731252419291199c2ba225c53aa4208c80b3051ba924814901a3e1d8ab5e53cad260cc3542dcbd61c90924910888a9112324cbd35655e1999cb2b400a182e411b80894014e3d51aa4b45a2b53d463da35ab9c64a5106222248448a66a68895120ee68a0300c6a524f2c221646f698d70b4e938f94b0d2af734d5072c1088891112a2baacb4dcd12984400b1849a3a4bc088412b5cd63545a62bca3431ba5bd645194b02222244e54a68886cd0cf65268aaa13409164c300a380a490ed8966b593506cf6734e4af3706d3430888b1b292cc2953cc223bd500aa03219923b8d0d303b6544a925adb45992cc151c4bcc5c90000004f8ac222ae888aa2454d067164d3923040c344280f366aed54a72f68c62c84b2e94124260001a44001a40401a24001a12141122229733338978940950401853457675ab12006239ac9b8a74a9418b86b57964ba36c9412492221112337472999888aa46046607750101335b6426971920839aa881546cb39bc855ca7427b6c458aba4084444888919dae9cce61090c22005542691da5e0440c9a2ceb191ea54d64f22d51a9d2628ca581a5002222a7111187338452a81bbb6942650c37896010621853b97a8034c54b7c3794a79a5c849a0c44458cd6555da1aa6111a2dc05501908c91c05c40d6a5aa168edda4ae8a2e5e5e128b21648411113647a3749a53595566a701802532425061b1a6850bcab79834287cb9a48a569733b79213000092200092020091200090808b880005c111145b39a05314acba9351a1acc8c00a813de45a5339b5c53c09a454a31b264a098000291000290100289000284a4444888a90ccce6125942a014065cd5199f1d4480208e6d2f2a451a16a1ed299a2d6b0e32504920c5a63ccc1e41b3e319999932b322a221112808d12d381b5a194b4804ada60d3c428bde3d44e5b9c2a1535d704424ed288894f12cc86c8a6ae6ee6a0220aa6c04924e948d71872f430d76d193503792f5707945380888d33bb92b2a3225441a231aca99c80b83de481420a89ba02a34dd41dd4134c9362d354159e1dcf0cc2ca66888eb5544b2e86a6ad2f66f2a022116640490d68c9414b384e36917390f4252c76b84f587402492491cd3999ce22225d59111014b302aad038880c422b90b2b8e031a11d95be34c1e4b5c55c54be60d2cb229d411903764e6c6c2f4386e5414ac44440ae8c317314515216d961802f68708ea2726b52f862a48c9343111322c41d2bd3bc29c99b88db300a204ac09189315b04c38459a2dc9d3e2bd425d48a9b55e4c06e2e66ad509508eca888aaa6c602240e6c448ae69660af60b156ed35231430d24c919353152830889a3a29b4bd29c2caa220cb00b811a9412a0b6503385c61c8ab54bc51b53dc25449955a4a09248a218d1258888acd4d542f294044005d1cea467060a01909562eae1d25d8d5aae5f1b064e8d6a6029592224733335857408a804015639a717184900623983cab524b85ba587661a4b76b28c09660889ed0d12a20d41d98140699165cc85ae40189270dc6e290568e329dae1d4e628a3010401117722227b843518ba25969362ca8547690b06128387a1705bc943a470359ba58439014444d2e1556898d19992200641dd0c8c99046e015a171f252d96726c8ea0a918dea62061117374546795438883660170235294283161a068b9b8756b7a94257b649a3855ac880e221564a4cccd5eae882ddcc4621a1180541128989c620c1d4ea6ae5712dd8926f059f26849db29680492488658ccd5088891195154166c121c0044dda962ae04a41cc971332d8d96f125e6862d1aa61ce9a68a5527617333317c2c2196408805740a9681a98530ba3c3cb79467b82b697213251462488e1211164988cd8d5561681dcd440580cd08509c51c2e4f2571da0ada256a99eca46a1e2d2382896333a722224a697840490a1a015354971624c80063293bc4b57ba167579518c76a489b9210444d1e14d26d94e566219005c0a4c98ca6046e01f032e695dea1196dcd21a694ae922848843422534666538556174013095421b25184b9076062a25796c73a7ba3b918578ac8a130000d22000d20200d12000d0940c9113da1a23541cb83304008aa1cbacbb5c9003124d5b5c12bc09a60d29e33ac1d646099a18dc4489caa4e6b3008804440ccc019621519d324858c82d4b14edaa26d0f0692a2de46dd029e5a884c0001488001480801448001426222888466668c44d4106802e0f4a4cc50a322108653628af514f13316c4d4b134a71024a10000a0100045281800081400022a1080004a4a2080004a4900000009998c2d3553ae11111154c4a5dd38c92090329d1c84c28ba631bc22b5232e5c2e0b936339c511201000254888955551d8d91e91510c05e025886e2caa540a831865ece29ce8a0d85ec5260db0ea524090080012444446666ca92ca8a72ca02e605083236590604e154ad0328e8ad2f70f6c8ad53166f4b1c0888899993b92b3a5ba1a22204b982d442300b01d0e5be4c5d2932c95b4153ce3122d9d128ca08888489695e0ccd110da54d8581ddc06280ad91a5d48150a70c60ef1e6b0616c58e61ed729a8d21e7831111aa528423333444a945016067947290510a334cb2869b5b47286859a6228975a8738e0444444dcced61111159de65e50d4cc09811ea6240e068d01c730a95da2c9672189b2e0ad66ad1a9680490888889999aaa4c5aa329a91103014983d2413010d1d8b62bc565ca35bc634a452e4a293c51cbcd12040012080004608888ccce95125594e405cc22498658080e12cb1295cae169d195d8668565a10ede187222255554463b4a9454830175086261c90205329b49c8a16b7b392a364b71498363a88c088888cccd9525952ce59405cc0a1286440a0d4a82ad5a0651d15a5ede2d52daa60e1e28411112689369444598558533339a601707b232503611b40a4c935847967ba8a89256985cb268a249e105844a99e99d11216169960ccdc6c0640cca0940e86e50212df2a56d8859e5631591ec8eb31a0927881400012904444911115ccf0d55514cdddf1caac805980a960e1c04410e569da72ac96e1a6a71ed9ea60aee4a1290212222585493336948a777940115085726a67024533b497184698a1b639ba946a8753b8c901244888884e44711114f74aaaa662676f0c032a0ca84a2609005099378632cf4ed52f563931476cf4ed25480000004562213294299088adc9b532a3c2148984e304a55992c3b5b8d0c15ba98d13d2a448091000490100489000464884888cce11155151ee5950c044154aaa2c0e0880d651f1866dc51a6921da1e70d9d1aae4048800148080144800132eeeee48b4a8c6666a808462403206a4d0c0230eb8a76d748b912594931255682514e72d1202804000949330b322c252bbbd4e1011111a2224c35599a80891e50415a351a3a8054e3db1c2d8e4b0cac5bd5c9439cae560222224444c6a946000001764786a8f12f48ad0c0e426e55832ac923906d2950a18a106975692b3429999aaac33cbcd591090025438ba3480a92241b19601bb2cce04dd3a30d5e0dd4393de4355cd42cf0eeeef4c4cb93335482260d0731488d002a80c8644360ee8d2d4b3578f118370578a7825166712ad3c249249246222266672c90e8d164444444d54f49002aa109524f42386076148d316b8f0cf9372b8c8e84f739707482aaaaa44ca333463b6501111848880a1bb9d13160a84bcdc354a361c5bd25c4de120d459629a4c08000004ccc5d1919a1c88888a4e06556ea31e9098424d98c25d0572acedd161a95c6d10a306a2605111222243355489074701506643283791025b7239b48763aa869bcb185a4b798c8410445d11159a1a69a98ccd555e28044c1e5488e146901281916d8e1ea32ca49a2ade48e2ee525832343211278777b8692491183ab04550328a69613b107b0a342c9a567941a486598629abc519600000054c54e1e6cc888885464cd911aa24b2c9c40da9ac264c55231e152de90c54c965ede025800000331384557a78c222227b6c55ca9683a75b442610593790918275bc4b6816184a35c142a3709e184450d954e521a23088888a256aed1c045c1924cc9e46dd4282eacf191d7254ea2acb10b2da9a127848222295104486cd2f6aaaa410f79264028ad7814cae02250d560792f6575086f86f529386eb53653c244001a40401a2400199000001222747a7bc6233b89572a843161354009279921c5435786a1634c451863a8788119a09ab332bcce4c2d110903bbb5d24300a90213b19439e034cad352c0a5e25ad58e4c1bd25e4549d009100029010028900026411554888aa121d918a4c04050de4d49a25856e88271f2920d6ee2a45db2186e9d4d2204e2ceaab5932d26c64666600b08ac8c444a8a022510e74860ec4b34720b8316f14396892cf5997484cf735030b3393ca4441ad019a2a2cd4a532808845a19291bb483c35e4195e3d8acd24893cd2291dd34b092a0000280400114a0600020500008a8420001292882000129248888888ccce965112d617159ec5d9d0c06011dadc0f08828d2316e861a5f29647225869625dae915328e9890200090400090080032454446a676ae888aaf0c0c030092c42c2e46146974a5712e92a74f0f4c304f72d948730b204804000982a2244445563659b522743730184076113902a0b4822bb567938ac3a85a689c15973693b759624020004911111999b2a23aa2bcc9b4a80b9814a8c8815031d494635d2463c2b23d3c5d228e3421c4b4a062222ea8af246666ae9712b712802e0ca48560c2358a7612790ea56d930ec8c8e5144993151473429222223333657b465865445447111016309a72481c2039370c968bcab546c88a657b159847c3ba89e0c444599ca908cccd11155640582224909414718c10f1ea2f2611f2ae5da948a5629d2ce382222224444b573363c65a84315308188016409757388a20b439bc2b1697a895b1a6a65375b89aa4976a408888891112a54ce8f159631199982462405d00ea69a26c8190dcd4a95c6f22e6055f06ae1d5b262d0de98811112645a67373566a9536339979888014402732399011b83ca60ca549c6b2a55b794c7cb528b52a6a40000002e9b204c8de11f332884446e255e8c9910a4541858e4265d6de09ae095cd606c50b2ace91a280814000129246626668888aa44a50b0d4e82440eeaf2602c8134b450f8721684d90ad7926339170eb74d342f79694d14c2a8aaac11121999a3d23d3331c0c00b90428ca364028491d5d1dbc1520cbe3b5cca463591d4dcc04444448890aa66670b2ef803274ca02807972f0154e56c86e48ac2b038d53136a34d12d8f46f7342088893a42c321d43c99caaad380b03399214e2c88d03585dbd2cae2351c64943a9a142513ca1043444910ee666ead4acc8892e0220664ca4c09650f06a18e8f312a39574a332c97586b72f28249248848889111194cd4e561ee504cda459805d025960e980b0210dca6ed9eb0a6eb2a146dd61a6e951ea288cc9c99aaa64657bb2448726661033811c7508b6099aba4094512b37647539286a285746215940884889511158ccdd156a115cd9980680de2c85c1a48190ead671525e06d722af19f224e4ea12602222224444a5339355668a463051a019406ab7c38a720543625a8617c9985bb198c7561ab837b9a0000002a098844610cd914c8898656eacd8a1cc49426684c265a0511d6e951a1c8e129d21d86580000008765211178325412226947ab6538b1a24099612099a47865764338712385ab38c5692120200912000889140912999ab22222d5b480ca2b3d00c024b09183b5953d1a3652bc644e5d8a964352cbde249c4d090100289000244cccccd111148889595a992dc85d8069019e262e440cc2d09af3159e6a297065e894631d49a266050080012932999a22232c55165b911111488cc9d5c19aba80b203c281489c1a3a5053b44e5d2be34a8e5c3410d5e623db580955555c888e19d98cd1112444d6a29a005d01b24090456948e4a9f28ece1da625f2ea28652ce1aca78480803448003230310866c6aab3094444ccae0224148ce8652d0a0718b6b2ee35378d628f3744d0b487143ac3bca94b55415531989b20b38c23a480a98239011db3c3cd4e623542dadce0942d9d1235c5624dd00924924924422224444ca913950a6ccc4666668908802ae1348c6e8236640cc6152d0af78b36f0f0b5969715395254c000001989aba22d943911111660bcb29d423d4930861ddc84d2b240b3adc518ba52a1338da404c0422224444888f126f3486466660ccc02aa10728e6cc21651895290af57938ad4f368b16c78f74538108889111234b251b61a411999bccc00a2843d5b1ac8bc90656055a32c3ab44a63d5a49bc2de414e0422224444c8b27328d6c9446686aaaaa02d00f395270a36052f96134c90f6e86d9515968cae7518f401888b999ab3434d355d2b2222aabc4008a03c9912428c61829d032da43d46595934d63c9245d4b4e06222e6674ad0d36d34ac888aab6602280e6c4490a27660af60d350f84b4f164d350f308571393040b08a22b92c3459d399999bab0c00a2032c911d38c0243ce062bde1509354c49aa2d11b4d5b4c04222844452b50f11292aa506c60ec96d68c0226098eaa760369450b79135974af12ccf35674986cf3854c1088991112bdbc4439dcc9423203b1b519808a01a42aa480d1b144ce44abd5b33d5acd5be59aa355e15204ef448884d10b046773746626a0b8f0d0af20288ab42c4600f0f890127172d96c2539834d659674cf539502491440b91112b9999dacac20333055083900ab1cb8a2365410311cc2dcadba64e5ada0bc63cd2341d65000000050928222c86c6cc24478eab17505374e6418e42c0f92c274a92ca87128737448211c208889b2451ba4d2acaab3180c0129b9212cb08d04285e5449a133c5bd2452b4b9bd9c509010048900044405a0400031c888a2dc502eca0e4e554a921c5ecd068d809cf269515ae3122455e592a1a824848080144800122c22324444688c669773406e080022eb4704acf70240e47749268aed58910b9336d591587202511396a0f5389254a2222220000048ee444ac714c68f8ac210e462c264b68f528b7359152b7819084f2815048d32a44543bbccc9998022b22ba2a808995b5139184bb44c38659a228e5bac5096235e1d4dc4c0222d066888eacecf2e86a6acd66d2a0220546a404903748e15930f68d570af726506d516b8b33024a80000a1000045281800081400022a1080004a51040002524924a5000024800024200024080024100024020018a23a0a2999abb11111aab33380a01449854b264019332958da9c4bd5bc2d23cd0de30d3c4ac5cc1240001210001204001208001201000a4d2110a488d5561929600648108dd9c12d895281628d45258e45ea06a18dc5a2cdcae6289080009020009040009008004204626600004ed4af397040a82e95840ca906686159730256eca62ead7442eb06d225713192448100048200048040019449442522657333a597860a018034621a17440a23b782b56c943952a78b9658a7516b938b92240200049149122222c31b2c3adcc3a1a980c201318988110521e55bc4bac35e53d4ddcb2c3b28b9cb5d4c120100024ccccc8889d615255991e8a91405c80e5469a0ee3081ce83128565a1f15c51a62d21aa6d1af25840222200008c72b330ccc9700e8cf84550614eb632620f6ac3374906c4b0ca857846b486991751341a9a91a3cc11b3c43942a00b03121a0d8abd4835842e653dc91a14d0c34e2d43d211d4502222224a6c4b2eeeeb24e4a6eccd4c09070d440e0d632cf6032864b37952a979147891284b47795140199999aacada1111233a44c36333140c400ba854923440185a941b4e0de3d4520de3a8be4d920d635bcd3044444494886ad8666af32ea8a22e0cccc03481887030c240c86a764b6e6b39153518f72f74d2318f8f54c009111522c441d9bcb3c2b3334a2a8c00bd19aa134ae16301b84dc50bb228d25e4d3dc265b4ad21e451104424490a74ec72cf34eac6ccaaab2203080a864d2b85370154e16e26d89703476f23718f2ca789954440a0000949231333344448522a2b58c5c6466675957001b422a8360763a0942cc0a51b786189b5787a1b958967c29ca6084cccd111594888955229922c95980681df08e6c1a0dcd098172686e199ee06272ad50662f26a6888189527224433334b66b5a7a322201103a5954a02780423c8c4cb4169971ab66b979a85676c59a1844449519e8dce5e1664ce5d60051009a988e5404618e6a71e2c951eace2dd916a1ec96cb2500000004c353111684587a83234926ab4717b193509a41609582635aa6248b78c1342758587941249119999aa222d1111452dc434e0e122321d00c03cb13e02099cd21405453ac0dcb5cae28b63dd2cb65db3d40222222444cace889164f8a0ae9554066098f12c154a3124983916ca72f086d57374ac56b2e4f33400000014133888ba19ba2e1113cab559c0a58c9284510b04b21b90c5361d2a3c339aa559a44a0442444aaa688c690711070a8b60ec12a492316ae440ad0114e269734ce357946c86f4374d3282240010966a66422229533335984972773885901120476647380650b23c9c59718a81b4c159ab5ba7c8ab49c11200044bbb8ba1999a91114b2a3331c40322d00898423cbc485392e1932dd5ab0a4e54658dcd14dc525b24e0a1000025249242222e66668b369908cc44444514cb138ea02860f3404d02326c64154a9790eceac950b09795384eb76f350290912222b45c9adb1989b3b33c00aa0144811bb142526040ad9bd3b50acd0cd9ac9b653dd44b04a244888cb114746c6626ceccf002a80492046ec508b3810e2d156b2b37563472f262d6e9572c1109122aa333354bc3199bac3a880c982a3011c3952e5b0328a5cd438cc5bd0e21ba41d5a54cb0664662222e8b810e6c0000174f18b69244356a92c0ce728318720e84b5690f4d44ca6ea16c9030b3c38a2211112acc19a4b91b19b4cd34320089033a829c4a5d14982b53c09ca60d425d5e44abdb43de4f02222266468d99090ee000194c42ad0d72a8150d72e0e43226f6734b648148eb04c4a748d19654709402532324ceccb87144f307066eeee44a480220858cac60f2a8d00d516b83469694f43193794764f2573c22400109111132222645533632739ba90162038745485011a235aa6758996b797846a4a89b7b3c8c112000448888991113a32a9b1939cdd480b101c3a2a42808d11e54d3b229c33e4cc5b22c3d4d9d460924924730e64444cae9094b54ac488a880ccccee2e026412f0294c6e1649535198d73062b27976318a6eb2d7557958000001113aa532be3d88888cc3dc6499954228a0b583492d9484b845c29bd361ba32a60c355424d062c246672b4cf4f4b10888acae2032804870496a2e0730741173944cb6c62ed2b14e48d74592c290911aacc33252534a22259ca880d382c9c123d945a84b604a9e5393c18b50d21b25bc1e54cb068c8852456b06a6b30c8e4eeee1110cc2c802a41452e6e3082164715378b494a37398ca697134f8d7594c0489e29112c9d53dc4441423a5331cb99808a33e292a53001d9545e44adb3d3ca8a5d8e49bd6235e4510896886666b8444caf0ee02240ef6e0d8d3203075592282ce8a1664e6af2590cb571330d8a992356d4514c249233333222a754447b6796041455556301708a9218465330b2462799758abb6a7b18c96521abcac99c0ccccc8895951115de60229248058126145c62c8c28918e7158de905aa5d6d95ee0aaa62384184863477934a653855ab74011209265325b08406978a79a461c5a62b137a698359c78c108488d921e50d6961562100458150dcc966092d81e6eda28ca6a4544eddd661a9f2a2044800212ccc8d04454873374e6af06722e8202c410f4aa4720d68052f974d7231262f6b489518a78af282240008944434222255553366662aa076301420375198a67430a25665c897b4ba18197b7389abb9890270ca9425072e2a1444444000008ccc88a5511ce992e315c40cc861ed226c31a9966eb15b25282158a60aaa8 []
private def s2 : State := ⟨[2120,2084,1344,800,6146,225,31],(readVec13 [0xa08502280940194049024212089024806301110884441220309084442120a104481840a1900c10600aa01420a014c02441202890,0xd006103041810c04601248122090848221810a08442901440a1050425012209083201880c2060a901420]),(selectMasks 0x1fcfc943fef57c1f8f80 initialPairs)⟩
private def t2 := readTree 72 0x801a4a0100025281800081400022a1080004a51040002488488a122594cced5f259ddc5dcd9a59aa80500e095c1a8a9c20f2309b26e10e4516ead146695eda714ea12b82222224443533357759a4918906166017406a859b6922043737231ca64b85b197acb865ba98a4783a00888889d1a1d4cce55ee1a60444d99940500da15c6d848a40e828a2ea710f1d16ea91662d5c5b24f228800000087b4c235848b22a21111664968a317452916060139097c3b57a8a42583682b741a25b35749e20500004a4444445096aa666aaeecc022e6cd2cb52a02806f3502cd64a4166c4ab83695098f72951974e3318e73094c00000053a091421c3a9088c5caa531d8b9940a84849204e5c19238932a45389abd3539b5c80000000f856270e8d110424af2ad4636469084a12126c136d034b428e4ae4d89142f462cf2033b13342c3d22229664baa2a1d199e35c2b380881b591201c34204263d5b3a8cc48ad58954c54bde1cae5956092492492411114443753579a2bb7222222588850136085ab26811294084c0ac395b4a73c6969a3c752976b784a2145555d1e2a261ae299a98d111c044ca5a88181155da42e086e55e2a44c9d22ace6acb114d25041111344a372967757ab4552503a3018806c5b659311046bb79a8c2ba32974c295a8753c927629a00000044561150f19f0c4cc8e662a4b2e9ce850da4258562d825d6190609ea8916e11c8d595c2600000011165383256c6712222377494bba83a152770291378909c653b1a5468746b23245ca68098044444889111e4ea72e288cccc2996c1a481e1504d804d08f1ea13219ca565daeaea5215e16b2d67041117446593793aa5338355546901120748623a516b40a7a0c4297b6583ab83c92975b689b89614884951a128e60da4cccd1115a0045c16e188dd0a09426a0295a45f1e29b246cd90e9d6ee52584800000446151ea1091584888a4da52224d6e9e2f1c9982024608426170694d1db0d16ad08db2adc67831116335557676584447560112068453249916a308a05b897a4398275a976492aa87880000004610e189a2c88a9da5546acc904c9a41805e6c260d6a915e19491cd8a91e1ce2052aaab0886f52f34d54622222104b05204e8128c66360b22a9358d5074f364f6d18438f8c76308d73c293112a3b3aa41ba389c3300ac8249bd10d01314d39dba6455ab629c58b58c23549dc40ec2cceef4a6671951104444008ac8ae8aa022468d366500ce0ce713417188943378b3835693784b195483b3132aaa43bbc954cc9999802a32a322a008e5b19411c833042bcbc82a58c3e0d5a09456419655cd3d20940c00040a0001150840002544100009221222848965333b57cc6777177366966aa014038259706a2a083c8c26c9b8439145bab4519a57b69c5a8aa088888911294ccd5dd6ad246241859805d02258d66da8810dcdcb06a612e16c69db268d66e1a9e2704161126956544958535b683333a10170742862803a14a4b0bc5ab9247167958358a983c629c29820500004a480000021d95844615310a10d04888a5a4d6ae1ec7124981e6054244a0c594f2ae8d51d9920a9ee9e782212824445333a695674163717012406853856b7020439a53a6b395b267798c8a17b9b9c90104445519dd0e68a4ce9dd60065808d52caa1ec4581d31ca71b21660eae56ca8e11a56283111165859335556a5a4449016023745820b481183735c7a3695286a49b8974ab27a68a1a5899a2a1d511149dd669290e0ccedb16200440ee4a0900e9ac211e31da546eac6b1c4b1595ca68e72e98 []
private def s1 : State := ⟨[2084,1344,800,6146,225,31],(readVec13 [0x9024806301110884441220309084442120a104882240c2050c806083021802a805202841410a014c0244121090144822210a0848,0x3021808c02490244121090443021410885202881420a084a024812209083201880c2060a901420a0850228094019404902421208,0x1a00c20608]),(selectMasks 0x1fcfe943fffd7c1f8f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1344,800,6146,225,31],(readVec13 [0x82841220890308144091900c206083021808c015402901420a085022805300910484241120289044422110a084842220c1050824,0x1480a2050828212809204882420c80620308182a405082821408a02500650124090848224092018c04442211104880c242111084,0xd006103041810c04601248122090848221810a0848422]),(selectMasks 0x1fcfe9c3fffdfe1f8f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 7 0)
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := []) dictProof t9 s9 (by decide +kernel) (knownNil 7 0)
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 7 0))
  clear h9
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 7 0))
  clear h8
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := [s7]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownNil 7 0))
  clear h7
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := []) dictProof t5 s5 (by decide +kernel) (knownNil 7 0)
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := [s5,s6]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownCons h6 (knownNil 7 0)))
  clear h5 h6
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 7 0)
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s4]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h4 (knownNil 7 0)))
  clear h2 h4
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s10]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h10 (knownNil 7 0)))
  clear h1 h10
  exact h0
end SupportCertW13_H222d3

open SupportCertW13_H222d3 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222d3 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222d3.solveLeaf _ initialCheck_H222d3 SupportCertW13_H222d3.v0 L hsize hlin hL3 hhas
