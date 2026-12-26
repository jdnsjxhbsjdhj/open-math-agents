import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H1` (`n = 13`, 1x5+1x4+3hit4+tri+{5,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222d4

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

end E19MaskW13_H222d4

namespace SupportCertW13_H222d4
open E19MaskW13_H222d4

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 6176 then 38 else if m == 800 then 37 else if m == 1344 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6176 || decide (rank a < rank 6176)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 6176) :
    rank a < rank 6176 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6176 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6176) (hne : a ≠ 800) :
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6176 || a == 800 || a == 1344 || decide (rank a < rank 1344)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6176) (hne3 : a ≠ 800) (hne : a ≠ 1344) :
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
  (s.fixed == [1344, 800, 6176, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1344) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 6176 || a == 800 || a == 1344 ||
        (a &&& 255) == 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 6176 a) || !(compatible 800 a) || !(compatible 1344 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 6176 p) || !(compatible 800 p) || !(compatible 1344 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧ t₁ ≠ t₂ ∧ b₄ ≠ t₁ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧ Disjoint b₄ b₁ ∧ ((b₂ ∩ t₁) ∩ b₄).Nonempty ∧ Disjoint b₄ t₂ ∧ (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, b₄, hb₄L, hb₁5, hb₂4, ht₁3, ht₂3, hb₄3, ht12ne, hne41, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hd41, h2t1_4, hd4t2, hall_hit2, hother3⟩ := hhas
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
  obtain ⟨v1, hv1_4⟩ := h2t1_4
  have hv1 : v1 ∈ t₁ ∩ b₂ := mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv1_4).1).2, (mem_inter.mp (mem_inter.mp hv1_4).1).1⟩
  have hv1_b4 : v1 ∈ b₄ := (mem_inter.mp hv1_4).2
  have hb24_eq : b₂ ∩ b₄ = {v1} := inter_eq_singleton (mem_inter.mpr ⟨(mem_inter.mp hv1).2, hv1_b4⟩) (lin b₂ hb₂L b₄ hb₄L (fun h => by rw [h] at hb₂4; omega))
  have ht14_eq : t₁ ∩ b₄ = {v1} := inter_eq_singleton (mem_inter.mpr ⟨(mem_inter.mp hv1).1, hv1_b4⟩) (lin t₁ ht₁L b₄ hb₄L hne41.symm)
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

  have hS8 : S 8 = b₄.erase v1 := by
    have hsub : b₄.erase v1 ⊆ S 8 := by
      intro x hx; obtain ⟨hxv1, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => disjoint_left.mp hd41 hx4 h
      have hxu : x ≠ u := fun h => hx1 (h ▸ hu1)
      have hx2 : x ∉ b₂ := fun h => hxv1 (mem_singleton.mp (hb24_eq ▸ mem_inter.mpr ⟨h, hx4⟩))
      have hxv2 : x ≠ v2 := fun h => hx2 (h ▸ hv2_2)
      have hxt1 : x ∉ t₁ := fun h => hxv1 (mem_singleton.mp (ht14_eq ▸ mem_inter.mpr ⟨h, hx4⟩))
      have hxt2 : x ∉ t₂ := fun h => disjoint_left.mp hd4t2 hx4 h
      have hxw : x ≠ w := fun h => hxt2 (h ▸ hw_t2)
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hxu, hx1, hxv1, hxv2, hx2, hxw, hxt1, hxt2]⟩
    have hc_er : (b₄.erase v1).card = 2 := by rw [card_erase_of_mem hv1_b4, hb₄3]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hb4_S : b₄ = S 2 ∪ S 8 := by
    rw [hS2, hS8]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = v1; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hv1_b4; exact h⟩
  have hf0 : label g b₁ = 31 := hf_b1
  have hf1 : label g b₂ = 225 := hf_b2
  have hf2 : label g b₄ = 6176 := by change encode (b₄.map g.toEmbedding) = 6176; rw [hb4_S, map_union, hg 2, hg 8]; decide
  have hf3 : label g t₁ = 800 := hf_t1
  have hf4 : label g t₂ = 1344 := hf_t2
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 6176 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6176, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf2⟩, rfl⟩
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
  have hm2 : 6176 ∈ big := by
    have hr : rank 6176 ∈ big.image rank := by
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
        by_cases h2 : a = 6176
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
          by_cases h2 : a = 6176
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
        by_cases h2 : a = 6176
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
          by_cases h2 : a = 6176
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
        by_cases h2 : a = 6176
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
        by_cases h2 : a = 6176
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
              have hc2 : compatible 6176 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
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
    have hc2 : compatible 6176 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 1344 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 6176 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H222d4

namespace SupportCertW13_H222d4
open SupportCertW13_H222d4.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xa8bc9576432109ac8b657432108ab9c756431208ab9c756431208ab9c756432108ab9c75643210c9ba857643120ca9b865743120c9ba857643210ca9b86574321098acb6754123098acb67541230cba9876542310cba9876542310bca9876521340bca9876512430bca9876532140bca9876514320bca9876521430bca9876521430bca9876524130bca9876531420bca9876542130bca9876541320bca9876531420bca9876524130bca9876541320bca9876542130bca9876543120bca9876543120cba9876534210cba9876534210,0xa8cb957643210a9c8b65743210ca9b865743210c9ba857643210a8c9b75643210a8c9b7564321098acb6754321098acb675432108ac9b75643210a8b9c7564321089abc6754321089abc67543210a8b9c756432108ac9b7564321089acb6754321098abc67543210a8c9b75643120a8c9b756431209bca857643210ab9c865743210cba9876543120cba987654312098abc6754312089acb6754312098abc6754321089acb675432108abc9576431209ab8c657431208abc9576432109ab8c65743210a8bc9576431209ac8b65743120]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s11 : State := ⟨[1344,800,6176,225,31],(readVec13 [0x8814406121088842420a0a10488224109900c106043011804c015402901420a0850228094029804882421208902480a241110884,0x21410908442901440a1050425012409104841900c40610305480a085022809402a00ca0248121090448124052018c04442211104,0x1a00c206083021808c024902441210904430]),(selectMasks 0x1fcfe843fffdfe7f8f80 initialPairs)⟩
private def t11 := readTree 713 0x222000221004a2080a9949210001208025204054ca49410001408025404054ca49302000301004b0080a99490800290200290400290100308800088800288200288400304800084800284200284400385900006810001810005804005808005802005500005480006410001410005404005408005402005300006210003c999899aa2a9253591124ba3bb48098404b29e150293ad254b150de458a4ac36420bdb1c8e3454db943e254108800088800288200288400304800084800284200284400305808005802005500005480006410001410005404005408005402005300006210001210005204005208005202007c8a20000a1004c11005412005092000091004c21005422005062000061004a11005212005502000302000b00800f9222225431702698017275392a4876054813b8643051a4a30165993154a68516a3821110005104005108006090001090005084005088005cb00400aa0000a90000c82000282000a80800a81000a80400a60000c42000242000a40800a41000a40400c22000793333345947622225486657704a6012021a793b80ab2730671745a69886c415b95b61498a9b38a5c48a9a611040051080060900010900050840050880058aa0000a90000c82000282000a80800a81000a80400a60000c42000242000a40800a41000a40400c22000222000f9540800140401340202a649c444cccea5588889da52521cc05cc120144ad80ca689311adc5629726291aee965a31325a95ee26f29040222f0a90a0000ca9176c42f454c64208472178136b06d2f48930a74ed16a8ec72b029672eb2c2aaa9d1b24213214d8081810c43aaa4d9832e450b213c4db210d1ba538db491dba9d34509221000c12000212000a10800a11000b02000301004b0080ac15200019040005040015010015020015008014c0001884000484001481001482001480801844000444001441001f2929000d502000501004d0080aa131433222255456656873401320076936552a28651ca7b8494b1a973887451396c18b49a7a298c9a0cc4e1c95d595212ccc05880125ce9568e4e94ae1851e869d62c921c85a52c631ae6c9a5e401111333368472578842501030625417193bc3a95762984bb285476a68492a75a47865929ba9411080060900010900050840050880054a90000c82000282000a80800a81000a80400a60000c42000242000a40800a41000a40400c22000222000a20800f9242234854565989286a74660103079612b55a924b57136cba8834512763a1948c7c8a63298ba79a11080060900010900050840050880054a90000c82000282000a80800a81000a80400a60000c42000242000a40800a41000a40400c22000222000a20800f94a4003540800140401340202a844444cccd1111689496a404182094c44d0de515229a709edee695a09961eaca4b1ee25aa92e50545333847722249a501030621852773934289a6714b2a14b685c4971ba8639856a5ac8a110800609000109000508400508800530006181000180802580405520406d20206eca6000fc82000282000a80800a81000a80400a60000c42000242000a40800a41000a40400c22000222000a20800f94a810002808026804054c98888a111143ab1999ac251008102d4c089be1035da343adce4a3b5c65342d623cadb4bd421925ccf018800018401288202e88402e84ccccc889991115004c14841cc9c209191a8626df16d5e06a71a50615ea98e6095a692280c40000c20090c1015442017426222266668888aa4e0270084a0342806b2e930f4d6590ed25596ad16e552c52eb1752c71c24902030c08000c0401265402005300006210001210005204005208005202006110001110005104005108006090001090005084005088007ca90400090200422922222233539756444653867b017160130411892c20a34b20cbbc96587a897a165ca65397b846a98254a73a8111118a64d6e14cd61d9eac410841f0524e064eea6289cd41ae6e825c99416de28996130dc996601114867b83555563439869c90142030921515b3b7552b876a9c7968a423a876c24b1c798636a489c0310000308025108065104065300036810002808025208035204035202036892a1b11112a1c4cc8810d538834a3094acc832e1c23c2a5839b2c183a352431add1bc1460c80003408000c08002c04002c01002a410d400010ddae199524c840a9c4856198821ce1a64d2d69e1e4e852d55f252d1acd6a92242505008014c0001884000484001481001482001480801844000444001441001442001824000424001421001422001f2908894d969d11196dcc8ad66ec1c5c05200c6dcb2e29808a6dc615a5e8e72958e2da970e6a06530d725298600801124666444cb2a8a9132c422e020e029026867641344d32ecb1588d8a94f7038656ead06ad12528280400a60000c42000242000a40800a41000a40400c22000222000a20800a21000c12000212000a10800a11000f9520800120401245236113393644a5557a847c6368770152042701b3a035649b41a6794288bca72692698ac3b9a185cc95a219a088891111e4d4daa6854058804c1d92d0b2c910e25c56af1eae0e545629d8e6169d8c966500c40000c20094420194410194c000da04000a0200948200d48100d926222666688892c4020e0a48a263486106850d2af570f2d4b656d1524ea2e56d0d090c34e5550bc3915c613c084c102082b99835e2cd5bd043e2ca195b2142b18cb24c15b1209ab8d4b09810001808025804054ca60000c42000242000a40800a41000a40400c22000222000a20800a21000c12000212000a10800a11000a4040c79520800120401320202a6524a810002808026804054c938cc9999bb24111142ab4a43980a9825d0495b0194c92b233d8ac53c60d25c8e25343dd0c32ba642e5200570222f500001974cca9072c26ab2e56064210099530e94cb698d72ae45712e94b4c4e2829930049110888ae3c000023b5c32a1cd09c2329581908400de35d493a2cadbd342423b4ad5e4c53a2b64f0666692f48aa50ec8444a2222207220402c6e63444b6ab6952d0f152e978d48f390d6cf690b2490d3c06200006100486080aa2080ca60006d02000501004a41006a40806a40406d12111122226534434a010709698112562084a8365a79c47539c8b7a386b59b54a39782748e0844488c9d9225ce5d910d89d95404142116446a2c810d2af0de616ead59e6a0e9d1acca461d97268a884c0001884000484001481001482001480801844000444001441001442001824000424001421001422001e294820004810049145088444f946667752c90f20d9760026a6e3628400c47291732ad1498eb394d0f719522eaced6a494b948062000061004a2100ca2080ca60006d02000501004a41006a40406c99111222333548301567240a1216729030786a45b99b87546a465c98a71b83528b3840068002e8c889d210e18222165148dda05ec540a14230f2de529a5a904edc929c4ea418c49b2585515222338463473767726144010209b8453c98207b2a3a164bc895417869aca931b684a567a59a12504000502009501015329260101513108000908002902002904002901003088000888002882002884003048000848002842002844002c08000c04013e52904000902009901015329199819accc2d11222212bcb2b33308230933c09d0ca59913c2e05b49055e3ac1d83ad4602c4de53ce253d404442488892f06f0eaccc2c0208126cac4e848f6b734307926f18b756312794b0e2ac5269156b30502000501004c81005c80805c80405a9222212333344445555301230449502503564ac86197b817ac6b91b6798ca6a19b72873a86921111104445ca1895c95c5c9640d0418e4c128066c621a5c962ae1c972e694adce9a619f1171698a70490103540800140401340202a84c44451191d5a8cccd9d200500a4821446d0cc26969dae326b15d8ae20991d6ae5ae31d48e5258411172276944443333013086250511024943a82769ba57c69a85b6a97c5b81879627348c22100012100052040052080052020061100011100051040051080060900010900050840050880074a4a41000240802489491122233a9a99cab343529bb80820309bd1642011b38bb4ade154da8e41de28bcd424155cca65c5006444666eb2a92a9268b0020c04c31054e60c754942b2d0f72a834f0b2f648529167296e720032a0cccd5e32a32a4c440818390b9c505e4c55ce29531de091dab53a329a53892142a3092ca06222aed0ec6666e90caaec032050854a276060736850ed5790ce9654b8ed128a42cb39552928442000242000a40800a41000a40400c22000222000a20800a21000c12000212000a10800a11000e94a410002408026404054ca4940207a8100028080268040550988889999b3a422323ab580810292c488d181a5cdd33c14e343ae4d593a34dc54b465392a51cb0aaaa666c9184d68528020608430eab260e69142d84f12d284314e96e34d2516f4ca74d1854c099e0adb8de2911108301812213529bcade3adb48c42b48ba518bc25d4b4093a9a4bc480844016842016a0103d40800140401290401a90201ae548002cc10000c0802540802d40402c910000908025108035104034850000848025088035084034510000508027c809918102bc0ca2b040bca35abab0cc12348a4153924b39ac21ab404aa24444888931370e5122020c086734b964084e8e31674d8d8f02756b0396c752d4eb148528248081aa04000a02009a0101542aef0eaaa6ccd68889364402808c4734ea0a8c04c563391478756251353036e78396d26b0f242088a223b41c39ac2d00a012992c88821b82cde3b414d63b4549ac943dd318d3b212440c0202a90203690103666210001210005204005208005202006110001110005104005108006090001090005084005088005810001808027ca520800120401320202a652540800140401340202a65408888ccce11ed5554c414c492684a2cd4b1a6011e8a9d2422d901daea2422de51a9cda164801111000543839a72169478251070b379652384a284356a96a3429583ab160406c8860c4444cccd11108888041811c950464c0d22596df29ee6169b1b22e569d59e6b2e0e9e28111123487348734662010602756511ab99438562b79438c6aa38479528a793b45c62a48c0ccccc88896125d9495ddc04c82105d8d80b2b2455d2a1ad618526a2856e591e8ed650ae164827819222244446ab325515010504c45699c20843876b9acb98a1736631b857971a3c86b5329412884000484001481001482001480801844000444001441001442001824000424001421001422001604000602009f294820004810049192222334387486956470166668701305216b824039a078c416a7955c741b8a9845ca3b2a7cb9b5c38a21d5d08888ccce1a18962100408246619f0c81c8ce9d60525872992d6545e922e596918d29648216522223333b7a97921858010803438769620b293a61b54874197c5ab7b5a1864ca79565429622100012100052040052080052020061100011100051040051080060900010900050840050880074c4b3d442b14aacdd0888891111101d0a6258904042a85124549bb29cb5d23e39cb0a31ade3cabe34f1108000908002902002904002901003088000888002882002884003048000848002842002844003a51112166e15d9999e600444488888c0500dd48492c319829a6e1d6b0df1660eea8de3256e28ad254d2884c0202a26210001210005204005208005202006110001110005104005108006090001090005084005088005810001808027ca904000902009901015328844448889d92212d216588ccccd0040c29cd7045882ca6651e196b1e1ab256d592e31eaa61adf1628a90a04000a0200948200d48100d48080d52422224444ca6886944020e0b2d30236405546cb0f38e8a6d156ae714d726c9572b08e51812cd1111222259bc1b92b31808302a0b456210594250ad9b4bbdc98c52c18bdcae4bc531c994b1108000908002902002904002901003088000888002882002884003048000848002842002844003a51111999e60e16ce3288888c24444405181c94852c1ae5aaa29cf256df260ead6ae3255cd9e31094d288494100014080248a49302000301004914901003088000888002882002884003048000848002842002844003254420004410021149290400090200922924a8100028080248999899a2aaa3bb111142343b42809a8244839950293d943b2a58cd648d25b64250b1c4d8b4dbd3b154d2044544888a6e6a66eb70cf002c80430124740876471716a32cf5346a2ed0f6b084ad538ee92d5301311122232999a9cbad43380ba010d0411d021da1d490b4ac65c5a8cb3d4b1a8bc664b42a3dd4c00000054a56ca82222ca8f897263430f264010e4338136870cb94e574ae90cd4a87650a6ed6890538110911999c3a4b22bbc12a8aa808180d2b49229d91e5ca4363dd5e3a44d3438ab14a34c23e1c55ccf090101a24cccccc8889d921655d32c844440408250544ce28830ea61da932e91ade615f12a2da561dab18a616802222233334695654658a7b3485b0103011b79229830cc3ac7b465a988a159746496b2aa5b48765a74a21111111999a32d32a32bd3a1a428081810e3c934c18611d5b8a3455cc50acba3532b8a4c55c3da4c2d00622266668888ec4ed32aa027002a4a0280874b908914ce536af92d5056cf196534f744d672410888aaaab43c12114233bd4ab4bc80d01b1c8288c5a93814c21b45e5493da5361e23d44b5dd61ba4215309290400090200922922222211111aaaab43a9c3888880a104d0b00a0159652b41abcde5bce431d1d3c364de539b429449d0062222666688894a514d30020e0484b6832618728b1356ce52f0d4a570ce596b54d0f6b587242404068912222211116547597465478018a32380b281a299765034b04596b7ab9405763a7465cc536194088888cccd91d51592199160040c11c6464a8c08eead592a5e2991c562e1dad4b15a2a4de2965822222333356486456475647010304819192a3023bac85617a9b564a987a648957b8b523b7a596000000888950dcde94f19150de040a8da606030a8a6e6d14f25ea951c6f185cda51731c552c98268640001a04000604001602001600801540001520001904000504001502001500801b24442448a88cacc666708aeec02606a540d441286d84aca3318f56f0b2369583712e30f57308f933829000e442000441004a8100e240400c22000222000a20800a21000c12000212000a10800a11000e94a88489dd7214ce951e28911511999840480d411a4adcd0231cc66b20ae72146ace1d458926b1ee5b0dadea02622458933374552445a701203601a82c6390a9bb9175a868156724a9b8514679723347a892044458a58cccd11121d9d56004c0d40958450e41d1a71d62ca9aca5f2a28a631ade29ca6e12a584808018440004440014410014420018240004240014210014220019294420000949252080002519999aa4da4911122c3ab3c3233108189203031dc58960cc53c5a4ad64ba5032c2d9be364bd5ad13cc52090101a26651c8cce11d5555e10051c0541458c2e5a88d5020905b1eeb1d06609a28adce5f190ae4a0e5022223337955445996a734580103016187229830c649a4a159687598a24ba5732758ba6a3b6496088888dcd1595115a61d8ee5a4048c0606409024d1b1252985721e62d5a9cf26c9d59ea2dcea166822223337595445996b734580103046187229830c629a4a159687715a8bc6b817329a78a3b65960c445d95da8cccd1110a6c1da404c218891444294d2c132a1e709955da2a4ae196de669e3092ce68222225b65463333464487634155550120a719359240303448651c7ba7cb61a89a86c27c6a89bb8974a2220801180201150001148001142001141001140801140201208000042232b91111bb2aba548856099c8a034a1395cdd389ac2332bdd42b46025bad41ba9424b0c01002a80002a40003208000a08002a04002a01002e4000022a191488890e195a19d6442b04d24540de0a4ae6ee99171cde04da9522c3315929e909ce6848080184400044400144100144200182400042400142100142200192a2100022080248a4948200048100491492a04000a020092242222c6f4d0f64444888907200240ac80ae2297459009766d2f194cb3566f070ed536af90b272653c10d4a2243c111131bbbb280b200a9a84904214a13c4d0b1bda8cbd431da5d2c4db61ad3c5c9082228890ae4504b2786ea020c0246f4292c80e487156cb86f390b356c6d2f16b459508b7124332b111122221cc449b08888081029a08b3b9412422c39e4dd5e449d2b9cabb655d4e5b9b524b0884444888911114dde4d899d4042014d1e4463081090dd96a62e6e1b0e96e171a8e726ad8eaca600c40000c200984200d32aaaa667088444402a6084820a41465268c35368f158f02d737122cf94f0ac6cb002aa2ba3391111cdd3e1cd38d080ab021c082d863d91439234561dcd5a0acb1bb0d25b4e41d493cd0aaab293244446d4f6e6d4f0e202120e68e2ab792044ae4d518269792970d46683174d8d06b2493428888cc15be132aaaa3b6333a4e2200a981192008865ab44dd55ca4193dd63cc1a1c135bd4bb4d6425108c4444ccce11e58ad1a6515155dde1c04142ca55e85cc0d664a61932e9b10a962e11ef289a99230af0e9025515222233334688467c78160109074538b532025739174ba864c9617abb61a4c95a6c9b429615000054800064100014100054080054020058a888b9111324a21aac343a191c180a900db1d008492c21423e35ca2d5bc329ce24e3d1cd3b5c64bcf09240400c22000222000a20800a21000c12000212000a10800a11000b02000301004d951080011040124524a4100024080248910911e19cc25d3ac4611b30b32008180b32a12b9c963de24d42dbd4c5a61ac38ab14a4be24559d4bd10444466670e94c8eed66aaaa020608a2a2534644714950d8f3716f42c92c952a572f18cf2d712c11091999c3a5bb2a212aa8a809182822c93b1a1a45d6458cbb48bb5c65438ab14a5394d9b4c4b0222288490e54d290f0caaab202860404ac2348cf6b4750cf25766f3518d0e556692d2f66aa693024662670cd284884844aaaab0f02026a1004b906cca49230f974d6f48392552e3679192d56e8572d38110922222d1e33abb0b808200c29bc9212564d2b61c5b2d3dc9c438ab149c35921dcc45022230c450f52666688880268b012496240460d90b74e4b4f04d37134f8b6cf2d74a86d18290000c82000282000a81000a80400a92122233337489457682351550103019456a2b35236b9a74c8b687156294b876a579b48a64a879812020061100011100051040051080060900010900050840050880064a0a803346987a49a7911111222222054c5a1b3c512080323642596ba8744b957680769b1368940794736a614800064100014100054080054020054800018a18b2531ab1111144c140e4a108025a853cb1a3a8d598acb3a3510534b9a9a2bd470901003088000888002882002884003048000848002842002844003254420004410049140000864a864cad3556c22222aa9044f96308f2240e0b6614ed0987453346850cb0652ac958c73715614800002192a19292e60888c93a1bb065c10cb0b83cd3342a11d3cd21ae4dc2d924c1b9ac5a55d0cc0a40003208000a08002a04002a01002a44444cccd1111a2489cd554040c194a15058d1ce525e1b0ae8a5a2deb31ead4aa6e09edd64048081b1298100018080248a64001d88400088200960201d480801844000444001441001442001824000424001421001422001d29290400090200922925408001404012450c5ccc888955551111d8c804c8056280d1409265461a6df29e46298eef1ea0da6a6e1db0ad96600c4000444017441017320222200086c7730e42b26d04e208e1626e5086cb5334684cb0b29420ac5094c0b510c062000061004a2080b992333322265444640107035188323920b49516987ab7b51689a97461ab8b562627a486031000030802510405cc988889999a2224a95009b01212808a01bc4a3c34d62933c2cd952b4db95443d35acc1c5030b4644448888d462eae603240280ed4964f894a2ed307671394acd0b726f512ca764e78b24134d19111222245acd513bc1808381a0b8d6261055a52b45c9e2b4d89e44ab3c1cc2b3db39e14c04d03444446666b7308c4ee2e020e0268eb566e40ca734cb9169591728cb0832b8f5350cd0985302b88c11111a5c29aa31b91ccc80a900cb4b0a0412cbe0d1bc324e3a5a9b5425e539b5c522b955cd1108001104012a0403890100308800088800288200288400304800084800284200284400385233333479a2222748555582111101302640513ba23066a4879bc9c76a48b4bc786a97a9bc882b599c04445e098cccd1d9e11404c0c900a4468d42ed5d90a25a6169c9128a259d559e269aa228000006ca3432752932111118578b691021078a53649a726bc359a49472c63b435b29ac4639212020061100011100051040051080060900010900050840050880064a4a0402d1080004524a4100004a011110004363b856a40222279b28379261512087a7954a63b8483b9a653c142086954ac654096151a0889519958cccc04081cc64e2a88d9e116c5ea4592a55e0b1214d5852290a5ee18059a0007463423670b68192124637b95150483c4a7593c894a68598b7a0a6b253c78a08c00c510000c5aea14d808889e68a07254910481d9dd90ee5462586acd529080da62960d582403412333487555642041201a05186609c87352b8794c862b92174ba63b794c7a92542a38c022200016a90d890dc19e46606d9cd5a08541a2aac96a50ddd0a54dad301e08e6c95012a38508004504004502004500804420222200048d8573820466cf02728f106c2ea1748ea65568d2c846b52a42614d124b64a8120482000282000a81000a80400a13333322274955554627b1800152074631039825b6aab781496ba419678972c496a8b8257a92126040001292020061100011100051040051080060900010900050840050880064a510800025222222333374b945a4586783546669ccc101030476ac2b9b308236c581496b7894517a6ab5c92198a75758baae111991dde2ca90a1ca1555e2484040c105655af29c15a5e8ca269af2a2c84f110a2e987224d58ca702222233335655476b56144448886801230715490203c34a5a614c9b79b6517ca786a29ca689bb379aa222080114020108911391999a2aaaa22b53418b332428081810bb4c14b98511e28c22cb3d54365cdd642163d5cc52dca510a0100225111111999cb42d3a52c2b9888a32b28081830c8bb14498611dd644d5aa3d5b4c3e245b13ac24ddaa65520c80003408000c08002c01002848888cccd5229151d94040c118859ca60c2ccaade4529a16851e165a295e9d890e61e2048080184400044400144100144200182400042400142100142200192a444b75066692e50d293126ccccce236024068212c42e72194d56a9850e8f9350b774c846a2f57386f0b50240400a24000a22000a20800a21000a14000a12000a10800a11000c94924911111b2c52a222ac1c44ba2a03300938318a315054a45a2e3e40c9d59d15bb650b148ac3c9c3dcacf046664448ceb4c8a6642c3002180c2ae2748e406650f308ceb742d256c90eab3749189125201999112cd22a335392b300a101c08b1c0492d3dcd4baa0b541b2593d22b9cbc2b5943cc6068ad30d3066694eeb403220260482e42ac840796116b6c90f350c2b48f274b950f6c4b5320000031565d0998b228d0911113c1c9b422090391863bdd28c34a430ad83584d2cc25a8e5cad4b0a0100e248889195214ccd55de41e5cd584048299061c482d8f1016dd26adad89e26a0648e56e1eb14e1260500804124666eca94a444c88e9332b2482202e10ca35226760480499948d6eb0f127742c650b34f6c9705342804008922824446555635787841aa0b59801740213cab20a4682ca51865973a971b4279636b839c349c59a12020061100011100051040051080060900010900050840050880064a51080002524622266668f30d64f0516e68aab9938020a0c84b8234a612c6f3348c50b652f1568d0d8f44f049357474805531a894ccb1ae39a815e020dc313a654c504bd03c9d92a34c325c118bba0ab1891aa8d480aa8a4644c950f356d4e704c2ee020402730eb496410af9788c32f66248ca70f74992a714c92d302088a222111149b49b2aaad49b4008584b992d0aa021293c349de565b9b5448cd45b5c3639c124d0a010082484468888e2512de6dd0c95500e4c05d42a1994c4249a28b262ce5d188e2f1685f0d2f11d61ae8a705008011262226666e8d11250e5526a8acccc4020a0c842ac37860f479336f19485148e52b6cb78f049359473c2480801844000444001441001442001824000424001421001422001480818604000602009c2a2100022080248a4a4100024080248a492a04000a020092288656088892530cccd995952004c0c5181e08188e68992607296dc5669d22f1ed5a2696add321ee7014400014200942201a42101a12400012200944201a44101a0c40000c2009422013b2b2ceb36802604241034ca90a1970c2692e4e936650c52d0e69528ec7086af01888b3ab3c9999a22214d009843112288de01a03a4bab4945d353c2c958b3d4ac5bad1251c906222ecaed266668889244026102440a28094652a8914ecb256f8d3516acf316b58f6d156724188889999ac23ba3ab242d34808102493508de184e1dca12b454dcac25b3d2da4615333ac161cc032b088884444c6cd0b02eae603080640ed24e8c94c5562f26b8c3478b1772b438e731758b86f302404068944222244446666a8cb08c4d0a020e17070e23864124728d914f6f934a96d52b78d08952ed168530062000061004a2100c9921112224448379010501463712ba204247958a63b958b73a6839765ba9c42563800844488890d9dd12a61ea09155404140d8d64465482eca29a12a4d6decf1aa605921f29edb2720a70211122426a3897497633427a5501050183591c6a20343ac7569a8b4b4a765898736942b8b579b29c129040009020092292255152222333346a846998910107043396b552027937184a9c64ca6178b581a6cb4678baca429810445555da51110cccc0502048c814595014ea2de6b189f1a0a6adaa5f0ae1a1d64d220411115638563a444422220140735920612c4082939578a6b8a63579c5c386ba77b985a48e1202034493c0c911122223559aa8a808280e4a2b4a101244bb1e5d31c55be49b8dc2cb5d1c3391a4700000648864cab6ec6c64af0391468d302109604d352624ae88c4632aeacf5602a4f356e12000002192a193b4c929a19340ac523be40842c8494d9a0cb3d511a0e2b0b11ad25bdb04b04808000004444c99f33294ccc9c4c9566de25006b19152c24c72304e5ecd58a2a2892dd961895ed9eaca2a02a0211122226366445a8936285a019701643a410824962b6879ac35bcb58a673a79538b7457c29412020061100011100051040051080060900010900050840050880064a51080002524a4100004940c1113ad9999e23ca42838d485809b18aa4dc10311cc03e2dbe5234b48a3c52e55a9455cbaa2365004cc4450ae6a935672a10f2028082e632cc0c51241955832e6b74b0ec7744aecaf687277520188c991d2c3123d4c12852bb80c830aa4389839b4a065de53a429632d3941da93944a5b3654a050c444b5486b6d486a0a880300f2e629140c5304194e2b6c873792c26aed44b096e86797201888999c22cb4d635d111123b220081064329209181bdcbd465a2b5aa34bc50abc11c2d5cbcb9cd06222a84a8466668d0eed0ccc6a8aa0361284e4ca301678071590a96f52a8d58e334c5944f370f873c1888baa12a1999c24bbe494c49aaa280b834950ca8db01d01ce561423dcb5aa16543415c23963659d009410001408025404054ca49810001808025804054ca84400044400144100144200182400042400142100142200182a210002208026204054ca4a410002408026404054ca49502000501004d0080a99333133555524444222469797685013502890834a052b25c416249c8791a6c7b87b19a63cca6b187967aa6125110ccd948894a5d5a19e4050c086c291680cac8dddd58522ae45629af1a6945e09db2520e2e68011112b974b6700007654c845319a3b5832106320cc09c86479ab545b678a227a54986ac74652889e1105109ddd54d60d59a50ca062005081c21a5155e271d5cca1aaf286cf2499a0552e8ecab04da4e6a802222223444381717816785436166090403569622ba40628743a9c8b91a3b7c5c51ba8768b79c53aa5ca4264ccc888ad9559519629d2c91a900408145068e4e0832c9d55ed8eb2225945d29eea192719e2cd322e90540800140401340202a64c60459198a254ccc92512514980519cd428071e18c0c93214aae71eda2451689e7216ae6d5e8a0ee8004c91114b5000073ab543869716b5a86206210810ab9348a5722573948ab45973281b27433941290400090200990101532922222211111aaaab43a9c3888880a101c8b00a01595d2b49abd645bce431d1d3c5e34c653b1cdac4d00622226666ce90eac8eac802040704b3038607372a8cf745884ead3576e8ca514ed09378b5241888891999a2225abb342c10084036243d0a181a4935bc2d3e5492db5c2bd4b155cb29639964b0444446666ac8ec8ac90ac90020608e3232546047758eac31536ac952f14c8f2b170ed6a47152c08888911121a21ab4da3541cb840380a14b60b90092252c5e1cb5c9c32e529d3463db43d5c9aacd0948200048100491492a04000a02009225442448a88ead2666708af30e8026068210d654087725985950b2cee2a8d15712c24eb4b2ed70b7340199b1a2229312913abbb3c00ba0118c841d021591bc40ade34d35928bd4b4ac21ab0cc5a3d4a0a2222aa6b0ed24524d49090602604ac816e394a561894f30d48772cf5916950d2e6a4926f1993019899911143a4a42d2c9b30b00810423b2c9d1311b5cdc20abd50bc4a5ac30ab9ca3cd4632d5cc06666664444c88eaaab4f057034026418c98a06124b64968d034f31522ed97362f18d42f2950b4d381999991113ad4aa42bb34c922c00810238c359d39049965a48ad343d8ad423b452da1acb452364ce0000002222a86d0b106c8e8f62a872403505705212c31782f2f6b8c875588a6ed0ca65948e8d46b6f40290005442000441004a81005282005422000222000a20800a21000c12000212000a10800a11000e9458244eeb15866b88f504a88a88cccc2c02407368d04e069412f792a35066b5912570ea2c493230f8b758d7580888929caba1aba1dd49229d00c032815b08b46064ba192bdd34a2b9d15b91a44dd63d1a144c4c1088000888002882002884003048000848002842002844003052884000882009229229222444a5333539756867946b880a11c0174031818220a43b34aa627958cbb957a68cc63517b956c9289cbae0d111088a960cd65d5e2500662404c189ca4529ac0f10271705ade2ae95c631b1a1668dcd2a5ee2701009111b5c22223c7c5438143869262ba5640706128a0cc49b3a587375894ba859a03749b174079c088889951a90cccd1191a62514555404c0d05e560ac0c09331da462aef1c5962a251b2adcaae5e2ade88222224554763633749796a543388a18801250417380207539b377684a1b5c1a84b6c9b69ca89c2a6bc9ba811491122262999a9cbac433a32c40650d00ba018945310521d9a65b5bcac160c2bcb5d5e1a8bb4c4d34d5d406222eaaed266668888d240ed20261084240a294a6d6088b0f357854ed172590d2f8556d0eb52c2844000444001441001442001824000424001421001422001604000602009601015b2a210002208026204054ca4a410002408026404054ca42222712d44888844c6f64aaaaa02ca080af022958ea49590927657134ce7872cf5791277904ce4734008889999a22211112d4c008301b92988a194a1244b562bdbb4c55e2b545bcae2e3cc35d24809dd5cc88891110d5ac844440608101059e5ca0916618eb2ece617298dd69a6f196a72e0e8ee5042100f12608000604012a0401aa0201a48800048401288401a88201a42800042401284401a84201a18800018401284401fe405094c0ca6015d982059e9095d45a610d89060e5c5cd50a191903643222255458657436c974c01320501c83a526b2956198b74a7a169438874a13564a897b2b798044452561088a518c8e99d1d5c061c1009d846e730a4a8d2149d9aeb20d14dd5a6a2e7216d8e8e684a410002408026404054c911094ba24ba9999ab330b1808201b2b5b92161d22cd3dc65d3c8e2448ac653dc38ab149d45cb04444ca86ca8666aca8e021206e43425364710ac834f736acf094728ad70e86b8c58f1142aaabc34a222434b888880b182029092d22e21cbc365149c35593bd3491dc45cbe11d1c6000000a86ca86e976778e22222ef0af25834b2824e00d8c1724cb476906e9054aca864cf142e719750d48422000222000a20800a21000c12000212000a10800a11000c14a210002208024891214b1cb2b5243a12c430c2aa8cad00918483c295d5e65c6264b0b9d18b5424b8b2a11bc4e32923d5d20000064864ab4654a022234b508f2c307724300e9418ef246b70c87052ca962a6d716480358c93000002192191b6663b08888e13242ca8c25498c002e582b93a4d41b4c1b13a551924b3c3d883b5cd09810001808025804054ca640017884000882009881015602017844000444001441001442001824000424001421001422001d29482000481004c8080a9949502000501004d0080a993684a42222555533339764201620357904c50239354b6718ca1a89b76487b1a69c9c1a847bacb9a031000030802510405d10805d099999911332222a00982a10839903124a350c4dbe2ae3c0d4db4a0c2bd2b3c1944d43018800018401218202a88402e84c4444cccdd92111d004080e096446d8c28e689da2571e99660ae2d1d9669a62dca96a28785832222444497631111301920540168ab2424837a956b5c96b73a785b6a9367a9c3b543c940a64648888cccd52a11a49ddd0041c08d9d66cdc8268c5196a32d72a052da60695930632d5212e68540800140401340202a6604444888a4d5150dd525c80602f0a41c4580a24e90e6e959dd4e99272915a0ded6530de19a500c40000c200944101744201742cccca850e6b24602a804f436cd0152f3847032a9470f628a48270a55299064d300442000441004a81005282005422000222000a20800a21000c12000212000a10800a11000e14909051499e4e55e2894a221999d80640da0219052701e8572dca2dc8d2169c9ad6b0f0c564a90e6a781111b9253333a27644440130354824110349672b69a586ba582795a28796c8957b62a78c000000daa9d0c8f0a484444615e12e440841e2918d6aca54d9269c996cde712514b18ee9da4884400044400144100144200182400042400142100142200182928080b442000441004994948200048100491333332227554444597c27819001320856903b6a24c45ab7815968cb1697a19a678cb593b28c479a09998889de10d50de40510068149ce519818a249d706e10e616684ef0629d0dc6d588eb238466666524c8eaaa8d18434202041490c26b6e40c6912cf69598542f3708cf315963846eb120062000061004a2080ba2100ba15555333649222010305614259893073974891ab61a48b697cb7164a88b5277a0868488ae1d4d520e50920c06994819f06d9c942410ee5e1b16e284d24e1eea7106310ca640000001114353a465a212227b85578a1932862507c16207b64385a99538ba46954b323c49104699a0ccdcc94a922d51216599198245e005481184da0c28932ee5eac6130a505d61ab21ee54f1ca726a704c08000c0401245422000222000a20800a21000c12000212000a10800a11000c14a2100022080248a4a4100024080248a491d99991294bab222329433c808a80a02108c49985125d844be5b2c1d44bad365b5a90bcc5364b9e53d108888866b2ca4454a6d156024046e20c881264f087378e2ad50e2cb317536b034cf9726b132418889999b523aaabb4a3b480a901a14808c01ae1dd45133da44cc5b39253d24c315b3cd2e44a068665650a8aaeacc6e82833202e40a202c71452772b894f6d13508a264d738d4e90518946cf1302aaaaa22211111b39b3c239899808204891c2acd20121433cd1e5d3e58b4489b55bcc34e43add44e126664444c8908a94ead44ceaa020408c2a2727041764e912c82eb4f7950ad2b58c6e907537571342aa891193ca5239e5b239b1440c0081064d432dcd1042bc635be0a49a0cdd39b3c0b29921d35a2dcf0444446666aacac94c8a828890d2f20206142a9325660470b8f4c31374c298f70f0cb75937052f46f744233b3364445b77222459675058882a4a0130246181a30a4297087975486bac9b137565a986cbca532697a6086608889d118ccd9691942a980640c905e944208e482916dda12720655db2da31ed4da95e2e584a4100024080248a3333354445a9b222458a860777620140296578130c427304b8159ab6c9ba518c6b518c6a9c972a67a01111108a89d8cd554dd89d85404082450d6d2608310e19e6cf2a8da05ee4725da8a32d96e1a502333222274a9454965725460108026316839320a75ab5a149687a74915b69a476398c58c7920844488894d1cd4d169d2494d004180a45e606ac8130e2a29531daed8d6a1e59d2d66a1daf1a5884400044400144100144200182400042400142100142200182a8ab0f3466729096f02d2cc444444a34ea02607220c4ab86c0b24350d88f750e9738b7930f4c894517916f58422000222000a20800a21000c12000212000a10800a11000c1488ccd2211648895eae4cc1e9dcb045a562804c18905c4d41e08f02b23116da6a995f252d19f2e2e4689a6e2b0222254659733365b74a65a8a07177013805412a729b60a42bc185697a4c695148ba89687bc32b399e15556c890e8d0d922daa0460199ddc05480c6505d41c8f0cadcb129ee6268d21b2ee0695aa5f29a678 []
private def s10 : State := ⟨[2178,1344,800,6176,225,31],(readVec13 [0x92048424112049014806301110884441220510184842221090508244112084c106043011802a405082821408a014882421208901,0xd006103041810c04601248122090843021410908442901440a104a024812209083201880c25202821408a02500a803280]),(selectMasks 0x1fcbe843fffdfe5d8f80 initialPairs)⟩
private def t10 := readTree 572 0x24908000904012452504000502009229282400042400142100142200160400060200962a1100021080108a4a2100022080248a48888888cce55ea915d172f18e212226c6d4040c1e1ae08924c2289f072696d91e950725924569a1dab24ef0ed9ed0488888d1470e72e714b2e6aaae04c2024a40894159669474ed053798716ce3232eb06d738e9302cb3c2088aa1d4db2a1cbb2b180810141450d8cb851a6633d4a2c1d1cbb412bcdb41aa34d3adbc80922428892e5666774b10ae95054026c64f4a0338c86009818f36304b0cf44b38324b4ed0b908f70d74411111152a55a4999ca3d0da0b4442c400981bc8843144181663e54a5ab50da62b3aca0d33c64d35ab23dad50888888962952e4ccd15e2e19999ce84440480dd580648530e41aae3152ae5e6915e2f105eb1b26d20ecddb2b00000022243577863444582437910bac15812099264c6496b475a38a531c87675c38ab7a3523609a11111112aabc25a49a33b359a9c4cd520d0082843cb5591628592b61c8a53438a44e39d58a3c1e35e49b1d4257000000222a86ed48c6b0eb02a872417464f05803228f923370ac7894ce84b471566b90ecf1628c1381111113a33a2e199cabd653588a89c442400c81ab8c4310d81c016655bcae2363a2d4b5a528cb3c34d2599d5d81408000c08002c04002c01002a40003208000a08002a04002a01003108000908002904002901003a488888954dd19190dcdd8041420c6a04ac942494e658d21ee925e85a2ed1e9a16e5299922ce50824000424001421001422001429422000094928840001244444ad6906668b6f8cf3292e6cc2ccd002a06832d2517606e05954ea83916308b2d4e569539914ae6e79155c111112b2a1999a2b35e04441b23bb80d03a08c3c11049c6035ce2a5bd33a2b4495265c598ace2b549d1044444ca8b0666a96ed4e8f0e6c2ccc0240682aed44f20761394308b2d4f78a83513704d5138e78730948111112a2a4199a2a24b403259bb8bb80901b8adbb16501dc024352c0cde0c22d34bcd94534d31e1d4a52088888ca6b2444a734d5711024ca6cc028046f90c290e0521957738a2ce72ca6f57952769032eb04551484210023004022900022840022820022810022804022440022420022410022404025943313458845262265501470362a0a3327b898281b58a6797961ba89b5437b1456652c98c18020054800064100014100054080054020062100012100052080052020068911112a9bb2321b9bb4b880828421d40915284a919e34a43dd24bd0b45bdb158ca5332c59c91048000848002842002844002854220004210049149442000441004914920888a2244bacc35c3115d21cdb2aaaa808181932b88aba05d25a9b44e13d154c3e1b5c3b4d6145124de53560866688936eb6eacf110a92cc02040642d266f480d88d0e33784b4b94e325654312b6eb5291493024417748a9c25455666679a89bb01430232b0765085779665198b32a3ac129471c294a38c5a18b89c004462ae4ac0010c98f1d45a148e514405601ec1dc9d92cea5e28d1a48e6c99229a700a3044a62b4d74d10444e6ee888951432024126ee94caa0408f06350d37992c770aeb56278d2d922576854000000190990aaaab194990abd65c34ba33802282cbd2189434c891b5a4418924db5ac18a0c90904445112de1655cd9cda1309962160040808cda284690326ce71ea558aca5dae28f21ed5ad71d29ed29044444a7529866667598885111014302372104605686c863927cab5ca752b3918932a9bc5a7496129040009020092282222888ecab30f70e45749066aa0206064e6b422c819496b0af2c4758ed0b724572f14d945892c9402088a2244babb3b1544a3480818193ad40b12029a54329bdd495bcb142d538cc3295a44a48082222aacf052894d2b10eecf0c0206046a54e232a0e979792ed06547912574d704b346930f89302520800120401246444452aa30e2494d1998940948a580501cd8caac442a6e01a3150d9ead5f120a5ae4e1171def2569e88411144468757676383946890102023759814a4052bab3527b89ab786a359671983ca364599210ccd11161d61d6e561e9199804080c8c5a8e65019d1949eac63269466dca2c6568a1ed29b250520001904000504001502001500801884000484001482001480801920000134f0aa6464ecad66682948e5062a12128c192a4d662b0ee30574b26cf96582c556b072825048000848002842002844002c08000c04012c5422000421004914921080b44200044100499494820004810049148c56d98ccdd71d1115d806220064089e1298ec0d215c9872962ec54a5da9d72c5a4b2a52cd0e63270311113334444675679010802425a1314309645879b62a9682a7b587652acb79b5833c48c06568c88911116985d5cc06480d01da92ca312a05cd6598662ad4e1d6e58eae1849494f1e402698a222444473989267730105064171ac7b204948367a5cbab931856853a6758b239423c694088888ccd115195ea68de158040c210624ac90c2891d45a2f26b2d4659e455d321b18c98ea16583191133374a465865405b55016022a4581a3038734247b86c9c7b915827ca2946b8c7b9356c960000000445521d21f144888a50d564c2ea8588d40a44b3261d50daeaad0d61d961ed0add9205d1a86804a4100024080248a442444466748eccb6d48028e0240af3210647077594a82f0c52d68a32f142f098cac9076b34f2c062000061004b0100b993111133344446750108024325b118304645876a9b29682b7a5a769258b9a563c5822a4588ccd11109a1dc48060c1d141d6a4d0d18614b2e6b26054ae485ea195ae090cb1e282688722265554457606a9017033521c48b0248458163957a36a917cb9b46831a645297a8e0c4444ccdb095d195181a9005c2494c920440de2f22da895269ae5d0a164a299ed6d90dee404a41000240802489b2aaa999b5c42222c306590800a92151e3ca801a43c50b44adbb4de0b9515d0bb64a0bd31a4dcd06d110666caaa88aec0d22028044a6f4f1606916b02c52af58d362f45568d303934872951c2aaa9911543a44a43a1333008101b48b0aad1032d25cb8c619e44d3a5dc3d621ca59291dc81208000a08002a04002a0100310800090800290400290100304d98598cd55565e9d1110058821091c194cf10d44a26af1eb0a05e6e46d9d1e6ac8e6e962408240004240014210014220014294220000949130c433b2591143a82aaaa199b9a53009019aca9c55a014dd8a34c5e3e420b3cd45ad263e5094cb561520000002286cb06b4244456d176f34508f285600e26c0ec6952b712c71748a24a0ad274270a832c1111129a9b25a45c829c33333009025388c313382663cda8bc1d261d2dc4d994ac344a524a9cb02234268690aaad3406cca4f240420aec48c42700b77148770d2ef686531538f42d92826aaf12c28400228200228100228040224400224200224100224040241088834a5945456660172736126180a0769c5c2934ba45b9368ab543a9c12442b388424100014100054080054020062100012100052080052020060844442a3bbad2a31b300c191b8932405833cbd948d29a0a9d32595c2b55c8a2aa514c4104800084800284200284400285422000421004914921080b442000441004994948200048100491411114445655987ba643b97201030352a2118540c6586397ba2b9685a279a87263b7ca498c699800c90000c858689a40c95d2160de5952c1c2a71e50c4a16914a0d8648514ee9a44806ea3097412227486685a3a2541010204a3359b5720a9881769b43c948136567154c39672aab68e0c4504cce25699588882256c05819209ec4c40d8b2aa62f1d51326a15ec6952e25c9e54f1248238882a236664446503b10599901274365a1980024686793518abb7a1253c1cb75947cb256a3980c4444cce5a15b294a4d1121a4a404101149d24460c2ea6e9db16096db209e8b229a6dd6c8f1ce684222226668eb2b2cb4844444108c10640f4c25038077532f2996ad56ae9138d516d28eab06c96f34409a91139ab4ccda9909a8081053a524c4b1025bc18d35aa609b3aa43c2e09b53414dc51208000a08002a04002a0100310800090800290400290100304145dd51999962520640408cd88a8ddb031ed9ea10648d646291ec6e611526d6a32ae204a0900010900050840050880058100014a50880002524a2100004a4888889112e1555aad159d04e6641ddc0d8404e5dc8b012620ad462e8d67168f25862b2dd8ad92b1f16a12a0222233364668547864774770120591370297035463a615a4b8c9ab491678592a8b1a25b486396111a52f0888915d9e619c5dd4040c0c49e26deb00a09c8d86166e932da16a66918d59685210ea604222244453b93535a18888939a7010607128692a40428b1853967a6c351ab75739c2b9a56473ab49e0000008cc9a169f14ed444446190da52c69888518020e6c1f25d491aa0e195c6b21d6c294d09d69ece88000003243286a867cb8111119c574495b1a7231540094ac04c928354b676a27583486108632baa37b6a408888accd515d1916219e5859821d5c048c1451a9cb24c2ace14e6d062b0611659eab2dca1e9a712256903333355547692424a96951722866460105071a2c63385093b9618427acb9274168aca8b73b9a458487a421080114020112200112100112080112020118a0889223acc3344cc1999aa808182b91b28b8a05265d5c3b4e514ac21d8cac1334493a421534b0a01003108000908002904002901002a400000c8c9d9a9e2dac4444dd4e56c69ca054c10126c072690dd58a18c95ea11cd809ae12b1a10a70428001424001421001422001429208bda2c134344dd51999982b2aaccc8c4900d183931a8ca920521dcbc2b25d65c3e120c62bb414b65e23d1570a01008910008908008904008901008a408891622116d918cc4e1e4040dcc588e096d41a89a1a69c516ee4d12c9e6ac66917126a240500801488001484001482001480801521110952a8af348a2a6cccc0286462e46d100c0e1979242f6875522b0534ad6b528eeb64d20412000212000a10800a11000a14a1100004a49442000094111444a5658787353949277666636b0102025376114b4095ca597a8c5b328b73a9c86ac2ba83649c97a610445112a195e5e48a90e6599898040c0d49e5846102d729ae4dd4a29a256c85e28ef14991ea126821112b2345943b564607aa0c8568012785961a813023630cc7a3b549697b5c82457abb962484a99c000008890dd65256f32c8446aa5aa1a0a1ce5068054870c31ed5258de9ecda9167196d016c841ce70633152c727166ac2198a98a10bb820345079b6ab330c6b78c7925ac1488527941a54286b31245649e140201122001121001120801120201148088a2dd4c22cd2299c3ab8081919311b88e38325d64c5aba31254c1b34dac25c34e2e45480a01003108000908002904002901002a41ddd6626215262550e459998040c8c50a99e1981dd66130e856c94a62d0eaf292c4a9172e6505048000848002842002844002c08000c04012c5422000421004914944200044100491494820004810049148c5a64cce1721111dab15d8055ddc0640895d224ec0d2102e3185e964ac54a5e28a328596eaf10d9ab2901958444222263669831757301840a20769274bc462a3179c8561a3c85b9b5a137c48b593b36960961a0888ccce92dd9c8444500424170c5e286080c8d916ae6332a515add61ad326a69c991d226044684b722224576765695993010303219a8872b06b572a159c83b78c6154ab79a8461a4c543a981199d1122888a14a165dae25ec040c0e464590a901992895e0aa6f0b2a2dcd4e1d4726d61d30d668442443238285596c868111113b36307010ca817343304188b29c75a654296abc75a6cb29257a9b962a21290400012632f2666caf88891110ae04b440c030484a256d200690731994c32af762b8ce558f4d72f566a8915401c94999ac15224443a82b300982128bb0cc81a41035de2893d35432ca39535ca559abc3d4804266444d6f4a8b132e8096802a0a6e2c926404b0413934306f6d8374c8f10f6d4952847152429040009020092282222948ec4aaaa44e4cf06e66604034616c87002328a4a85906f58d7372d0f588d84f3156b27192b441b45199b2aaa23c4abb034a00c01129963d501a4284ad8b3cae5534c0bd948a355d8a3ba5c9094820004810049148c56b0ccd95e51121a2d5d8195e0068089ce1246c0d210227258a95ec855a5ea2d5e85a4872d14ee78536422253a4ab976545181016203830176b2742ca715a968ba43b8569b5891437247a589900c4444cce4a119519501599804c1ca2c9ac440de031526e9b1d1caa562dea2492d6130d6aa4800001114356365873c4143692b1a840c8207a16590897642b358253acb47a5643056721a7920a1608899651111dad5d8196405c0ce486ea10092102b0f05e966e054e5daa966c5b0d2d49e5088400048400148200148080142822228904b2d0d2f4b46666ad0a02060e446ca2288129975350cb64eea51752d0aec777345094f13c412000212000a10800a11000a14a1100004a4944200009480001f1d048890dd4d6a592a8444461822d24e84086609631d595d24eaded0db269592826c55c8cc8288000113248ac43b2b6132579a183296509071540177b53928468423ba654b56204a58c638e00001295e4c94c9d1598c444461822de4a584045631f1d94c92692dcb294e98ec12e516888c2582111579b322276755606669984501204438369110728a07cba98c5349b6a851463bac359277a29a10ce89c9e91119555680a2211d85c05424c84e1cd01923016e9c98562459e4aaf2269a6ad892d5e7034458787a33368c55a60226379170150942182743b03240ca978615ab1678a9bcab4629b532c679c10896a2a19111ae554d80e652986a80541c8c626891c1248270de9856245a2e8f1edf18cb196d0ee784880044840044820044808044200013446262ae84886842450c116b22e8412d07518eaaec2527484a7434ca812c6832f6e124442000242000a41000a40400a101115828454666654334367770103732a237118906956b8c2ba549b98ac425893754928aa6b961250400012928240004240014210014220016040005294220000949442000094444444a96a8ec666eb52d94b4354709111003606eb510c452070058e92a34cf0e28b78d23356998d2366c7969641111112b52a54c99a2a20888bc4444300901bb2084096185a41d2dbce34e5ad33a2d3dce5cd2b1d1bb4530444444aaa6e868668cccecd22c6e8eee024a1350d0e040a78a6c757882f122f57399231683709956952750199999ab32a6551122bbd382c8bc4440b009814aa04459e315d83e10aa354bcd228be58dca545631513b4550444444a92a98c666eb52d96a22270911003406eae310c56070059892a34cf1368b94cecf52978d296675754421002240402114111124475986768ca8333355555b01030b2236591140547caba76c89245873b897ab678a624682b4a212020044999989a229453a92913ccbbbd528d5c1808204533e5499a01219358cc63b2c3128cde45bce50b4d925b2d40850002848002842002844002852492492490333342421111223a3b28aaa8200b299c4ad0b16504d8210ac5d3c9b9db2d1a3dd4cdc0e3c13ca4e0712a6690888ed4ca102a02e0442c55728069060e90f4d6b626b2530ceb5834f06c6b931811111321c9a9a9b4c33c440082038a8c491d30415c1dc3ae4a535d12c9a3b20b54ac9d3ac806b2466b0e88d10ea03360280842cf56460690a10e30ac4f52594ae70d25922c74c775318113929ab42221aab402bc80a02390b4c9501a4102b0c29cb539d3cb1438d4dc0d9dad41c7062232b2b466688894e12ae0280cd044ea2210686096cf3174a50caf594ae52d752507287202111129a9ca221dad29cc3bb8bb80a03438943b102065bdca98d43541c9609ab4c34d2a5e1d4a4d0222226a6af288ab4af0a88066666042c1504486e21096c8b2c792e9302f94eb4d378e537152d6b38111112b29ba221dac4841bc2330b300c821b8ac35105a4106556298cbddbd109ab4c5bcd42624b9cf064444a8c8e66688a8a40c926eee2e024110e352ec41673608f12d62b58b564d228ad31926b895073c111112b2a3999a5ab6455a41bbb8b00901a38cc3c1501d865cdd2a0cc32ca4150a2b4c63b2d19e54f090100e251985a0e0d115d565c5ccce4da0050098549ce99410c2d4de629319ee62aa2f24a065eaee28926048080412822270f0f288eaaf2af26cccc6b40280470c40d42388d60b6b905734787158f346553188b055693824040089466667738445757b67553331389901602371253a69045085a8c791ba2a268c53849c81ab4429bc9c20900010900050840050880050a508800025251080002510888b2bb2bd9112a4ba5d4e3e119999980c044aa61b08d0118649cd32ba5e33aa5c54a3c6352dbb125d15509554562f20a98ccc98891ddea986004c0d1a49e9d40c148906271ade62d869316866131a2a6ed16700000021321548a4cbb1215476c98519736703403b79625384b84126a53a56928b4129a08e1044451122595a15a30890cd5de5ddc040c0e098de86d03293266e1a895d5e28c89966ea14ae532d280543022696796cf44c6d70c0aaa0686802eb2a644a922095900cd386f71443790ec535652f0f694d894000000088992a21c9191550992bb05c61ccd30838a96393db1a642ca291b5cc42b4a524508490929040001282222888f6ab30d31657491350aa02060704d0b42e818796b8cf2b7452b7054d946c4f36c4e94f382088a22534acb4b11523cd808181a932db8c2059dd43b1cc12d430d3914b3c5d294a3c4608222888d0eaecec5048d1202060624eb303480a77564a6f71356f0d44b2f305944c8b3180000088992a41c91a528992bb05c59ca533838c1628bdb1ad214ca11b2d442b4a52480e47090100825045c55d4de112559615e0ccccda40500a95880e07250ec169ad69e249cf292c5dae2662d1da8ae704808011282222eaea7088aeab70eb0666c752c028046ec40702329960b558e56d1336af14c4768cd1295794b4025048000848002842002844002c08000a528440001292421016884000229252080002525022224666e8d4cb08e6a8a03060548b80236708d736ed15854c8b6e524cf379952c6ae724b2818b4b9999342222b80a0210aa814981a4344b90b2c50c3513dcbd5b12c539c1be4c2062222666a8f090ad202040e924ce2346167324a90cf4b490f24ccea51690cb46b470c14bc1922152ac3888888338819500b49a422b292549ddc52b391cbb55c1464ba421dac50666664448cecace848eaa020410a82b473440e6cc28b1734f168a70ed35762f4538530d1c1b109199a22234149aaaa808283b23ac9421851250e3394c353c0ce5d2c4cd89b159c4a47066666444e8aacaf524f0cc034410282d2660578ab2aec95710e2ad34974e9136e468590b2008888a223bb99ae1a91111030903ca3930a024c4bb54de1c2d9c352e49d65ac29c352128c8000000044470ed186c2222328caf2817550262841258f135668d0ead156a2ce6b756ca86586ae534000000088a1bc1bc33891114dab5ca815120992d848a63cc3a1ab65541adba333c51dc530a1b60ce000000022286ec6c8b02444526eab24175462c4aa12290936c86af91586e8d6b0f96d58d0e62915382404020946661644755557933135719860102081323a966403b58275b9accb8794a97b28c2a473478b59612020044a3330b2243aabacc9989ba8cd420081033991cdb2204b2d093ade445ba8d166421e5d1bcc9565cd08500028480028420028440028520c442229d33b4bd913900aaaae1e651c00a1010d310465a32b61e28c4bdc1db94c9dd63bd4a1b51ce3530901002250444d195de4e19cd5556450040819ec8a1451016a6699ceca066e0d1592b1e2a4ed0e9a38824000424001421001422001429422000094921080b442000114111124423983b67a455550a26aa0175092865a11043c99842c976b2c3b8a763768bac87624b939c12044511259d5dca90cd599998040c0e5488d86102e6c6e616b0a9ae4e2dc9629d6a092a52480000022243575a35711118764b8602846c931b082a927c347b59a5b36c74995437b6951a1094044445111999560d6c888881e0e41c4819d0d0a47102599ee32964d71e0eea6e4e96296e0d1a584808041222222464ca948c001084526e03710592a04266ecef164b34866d2054ca935168d4b34631c2404008945555697988446aa1133638790142331022135004558a97186bc7c98ba26c9439b647ab7c92124280014240014210014220014291c33b999a252c3434bc911111022a225d333280c9052895a3b598219522b0c53de3e44ad8d363c42c8e1e44d9d90901008251a09912d608dcdea04ccd555545c042418848dd5a90152f2c6a4f209d6d8da1ee6a4a9e1226ad2704808011200000484d0776c4ee2222f094aa92b634c5862b40a92e02f31456d8684c75010c9486b04ec8e7738214000a12000a10800a11000a169827739b66347990000011111147658443a5acac2b50188476929017308b26c1283394bc85b73649342baa10a00050900050840050880050a333456499da23ad4302888999c99dae6629100a014d4389b61025b061adc90c3d3d234ace2bdc45d3a155cd70a0900010900050840050880058100014a50880002518888999a433b5bb5ce2e11111122322a53cc008104a412a08d18299655e233c54cd45b63aab4bc5c3d5a9e49d90929040001242222444a72d48a68a75248688d0020e0e7369102c419847536b8d4f0ac691358f2b0d74d6b24f3800000910a32a430bdb90b2c9d95322864185144c834bd09aa140a1ba81b0adba2b8c53c60000042642eaca256d6642b29674e501508126b78132ea428c70862f144cf0a0ca8314d182888a9931942221b33d2b1b80a0231bc138082a4e2b55131dbc4cd9c2d13d9544ac0bdcc709010082400000909d8e9da0d8c444669ca12542ea09185481106645a630a9ced0de148559ece2cd71e8e02704808011282222884eb10d0ceef326c6aaaaf0c02060684474a2280b52f92c50f47716ed9254b56cd1258897540214000a12000a10800a11000a14925224c4b5bbbb65cab199e104428c35d6500b9014989c25043b2565da4d0ab64ac59a0b5d12e3c9ad12a54090100e24000252e90dea88b2884445559420dd262084145a9add8916e44d1c825d4e60ae8a50d1c2404808041284448acb1130d4f46667422f2a02060d0a24624a816855336d194aec876cb2f6970e3350e5282404008900009a47242573ca62211115948608b5193321091478c7a5762394b756a0246a5a7349cb50941282000281004914a0900010900050840050880058100018080258a8440008420092294420004410049149111111199cabd522ba2e5e31c42444d8da808183a435c114984513e0e4d2db23d2a0e4b248ad343b5649de5b58044444666a92c8aa9354ec71030024610af1404806b2a71722a994ced6922f9429356cf0c5794ed38108889232ab2923d1c3422cbcb480d481dacc008853a92daa63d1c4dc359d2391cb415e25e33a41cf04444454a9569266728f43682d110b1002606eb2210c5060598f95296ad43698aceb2834cf1934d6acf74c24a4100004939511199a2e22a22b34439cc4c8300b983214d8c901a5213250bab459462d8bd4ae54bc58c29d2b65106aaaa6670e4c88ceeea10d202a084625232a069060f557024ed34ecb09054d368d7346f712411111199aa4b32ba2bdc9aa3808185230b8c1418591dd4baa0b545e22c4b3acba45b2c9544ca00000022286acd0e6888b0286d24175864b042122e98e92f68cb4714a6590cecb87156d4ea2f2c1111113a2ba2e199d2bcce300b2b1c442400d81c23b5431501c90660e3d2da34ba28e5d24a8d33c5cb1e4dd6082222488ceb2eced19306666aaaab50c0206168470b22280a879558ce537174ed1924cb1956d34e48e5750412000212000a10800a11000a14a1100004a4a2100004911112b2a4199a2c3bb54d24b9b30b33400901a28cb494601d85e4562a0bcd8c22cb53dc2514add639be5d5044444aca866668acd7811106c8eee0340e86230f04127180d738a96f4ce8ad12549971662b38b533c1111132a5c199aa5b353a4bb9c0c3400d01a2893c39581d015e0c22cb53ce5a0abb5462ac35c9e54d0044444a8a946668a892d00c926ee2ee02406e82b2ec540770096d4b03378308b4d2f7450d3538791740233333b9ca22abbdb3aa99989cc400b011a0929d34022842d4e3c0dd159cba455e34a8c955a5c64e08cc2d4b4b288aeab30eb1066626f4c02804ea65070d60860cb6e345371956ae3125388cd2294739540282400042400142100142200160400060200962a1100021080248a484202d108001104012652520800120401245244caecc4450ae8888aec02ae02c06650334c80490576f134b8702a72ed474f62cb38836e53592c1b2d5199baba222bb00b0111b884d201a41b95b0d2cc40a94bb52cde0b4145a1ba5c30622226668888acead2021004684f422861268f0d24b752b054cf70caf7584b36ec791014bc2119952acbd888888318822d00b4c1cbaab91a55c5c52b392213b55c4b4611b925c60667664448ed6ace8e48aaa020410c82b467440f0ec28b1735782d29506d536b36e246f312019999911222a32bd4d13c2b0081043a0c49da1051a3a8b45e4d65a8cb3c8aba6436291b5449062222666a4e8ca8ca80b2e80261457052c2206f1974eb72c510854eb6d6af248d4c986b3124000000088a1bb1bb620911149aa24a85d538c12a0489664db21ac3d559aa3b423b5993b41d8b454e094820004810049146228226674b53244ae20ca8c08204d2a6cf02065154e5728b9128ad4f19908ec33734e451728091110a20aaa91c8c398314038a205312162dc0bb29a4d43598bb5b9ce454dd1a9cc304d132444caee88aec0cb60320674a4369204908f02c72af54cb02f27948d7034c878f14108889111b2aaa32a303b380c859bc11ba0813c2aa31dd2cc42b54a1bdd449b264e3254608ccc2c890eaaeb326626ea3350802040ce64732c8812cb424eb79116ea34589917279746f375934412000212000a10800a11000a14a1100004a4908405a2100008a22225a9199c534b29333038bbb80a2815b0b3a182d351ca91d5c60d3c14e5dca61444d8ad6414d06aeee6712c888ea04c40b1100284846c2250e069077730acf95734d0af34a594c32a73572008888a22aac3adb9111101b2481b9032540948822caa9cbc5e35459b53e4e5125ca1bc535c9066466a4a4c8897120a50ccccc02809452230c6e0986f30a2f655564a70f370b346d6b192f2420889a32bbc9c339aaaac8a0081033d91428a202d4cd339d941ab5ba0cb41d63c549d9d4708282308cf4a8ec6746444c8aa0406070e42642b21536930af74d16f42d93366af512c96ad2428240004240014210014220016040005294220000949442000094919999aaaa14e123a51353893bbc342008284c0bdc1de28531bc8b55c9624b920b451c65932e525c534d206666444c8cd0a8f0c8ee8ee0260b2424e07204a8d56c2b49719356922cf0b275162e6b70d242aa2919325ccdcb3a1b130c4008105489c3adb9042e5655b4ba1c092329c3cdd322a4b891d4a084444888a7726a6b4311112734e020c0e8250d2480851630a72cf4d86a356eae7385734ac8f57341088c11124bb32b2d5511999bbb3b8081843221ab8c905595546233dcabca9e40bae45ab5ca1544cf000000648650d5087970222232ccaad2b634e8462aa1295812f31868b64ef446d1690c208d85144f740222222aab91111945364a8b553b933808285909d63a428622d94c09531bb3dc09cd6424b1cd6359cd006ccccf0ea8868934c223290eb0ce02604b644354d80680c8912f758a50a32f770b274f72750b39382090c22512b9c9cd3d3199aacaab8e0083031391ca8a202da65b5d1bc148a94d5bc2c31e3d4c2545d0085000284800284200284400285045d116cda1a26ed4888881595564c460e6406881d0d89446502d0ae4e559f2a1e328d32195ee0e6b1adeab0 []
private def s9 : State := ⟨[1344,800,6176,225,31],(readVec13 [0x842420a0a10488224109900c106043011804c015402901420a0850228094029804882421208902480a2411108844412141090844,0x1440a1050425012409104841900c40610305480a085022809402a00ca0248121090448124052018c044422111048814406121088,0x1a00c206083021808c0249024412109044302141090844290]),(selectMasks 0x1fcfe843fffdfe7f8f80 initialPairs)⟩
private def t9 := readTree 4 0x42400042200942101532805803 []
private def s8 : State := ⟨[2114,1344,800,6176,225,31],(readVec13 [0xa0150065012409084822409202900c602221108882440a20309084442121050508244111900c106043011802a805082821408a01,0x6803081820c08602300924091048424110c08504242110a4051028414109404902440c80620308182a405042811404]),(selectMasks 0x1fcfc843fffdfe5e8f80 initialPairs)⟩
private def t8 := readTree 564 0x92820002810049149302000301004914a0900020880108a508800108401245251080011040124524a4100024080248a492a04000a02009226662668888aeec4a450aced10802680f12e06581485174ec2b72f18314b6d254a2c7396ad23752858b48011110c0dba800032bab2e49952434989084d88104e639b4255d1bab40a23dd10daa1bb22d43cc088888666ca444e510aacf2028606316090414652504f6d22b952ea34d79432b6ed0c90e6af593028888aa9aba3b91514b333a400a985130388cd82923b3a1c4d365e425bc9d4d9c152e1ca5c3262ce0e2ce6444488893146a6d12d2602e40612b8f708464894d1236b99430aec6a2d4f37034ad16847733c23333332222756884948ba521111010206514c3316720aac97648ab785a6bc985697cb4a8795c429bca2155454cccd919c888a59d0054c190a016c828c998529f26e30526a1ee2e455f2a9e0524da248933332222465565485a7c4246aa0102061a1a35b3820c785b5469ac78965174a473b989b784cc28b6a212220a2933293b99995c3cd4355080cb022d402218631d1bbc32c8b95b895acb4628c15ca4e41939d5d1062227466c90eaab0ec8cec02640484a0322106acb56f4d16939968f0473538cf690f52a9272810888aaaab43c12113a44b53ab4bc80d01b1c8488ac629482c21b545be13da6351e23b5d44dd639a42153092904000902009224444446666c8aeaa8d588c8b55002060b743124586059328d50f78f08334d78ca830f42ec930770eb44111111999b23aa2b24322c008183b8c8c9151815d5ab20cd45323cac5a3b5a962b2449dc52ca0444446666ac90c8ac8eac8e020613032304546057588ac2f536ac9530f4c938af70b6476f492c0000011112a1be5b9b2b2a1bc0815234c0c06515934dba8ca1d51a2bce30a9a5bce6398ad9304c092904000124444446674b0ea8a88cb12f062ccc94024092ac1264c1669958b182d72f5830b4f694e2d1374e306e9367541999991113d4aad22b342122c008104b8e3419cb9059dda50acb43a52c398cb52452b8a33144d4d0444446666eb34a94aecc9068b0020608e38d0432e6164f6942b2d0ed2b74990b2d569450d4712b38134309111245a9999dacaa4054280981a0a54e310311c93e60a5bac4cdc5322badcbe53a8d4343dcf09482000481004912222223633557b4444635b78016994701204a598792305349bc517a6cb988b61a739a67b185cb8c634ca6aa0ccccc8889d6695215d9289160040825c71acce5c82cead28565a1db15c52e126298e9a128a256684111144248925953625a9b847720107093b76811a7408ca95382a9b68ca52b636b2c537456ca2349e129040009020092292212222363355754454635978a316a0120485a09b230c34bc75b71629a88a6317b94175c89679c6ab48aa6125110ccd948894a5d619e4050c0c868211680cad9e145a5229ee5469a3218945ee5b26adea5074333222a545565643877416013202506893652c8659a71b438ab451376b41a89c7ca87b979b9811555548888cccd1112e61c9c5a40548190e681700c914e85e2f25b205a6adedda4632a2c69f0a1e783333322224655654958784246701020651a87339a2083b5c146ab978965174a496c7371a9482b89c288888cccd1955952166dd20d19c040c194721caa48c30a16851a6f1e25945d29ec6592a2ca24e6e78494420000901111254a97ba7337585486666445b40106322684911a603b9ccac9725b38b7594a23b8c657ab894352a7aa084444c889215e5d25eee91ce2220041815965a28460830b2a9d26d58e61cd2d16dccadd0ea708d5280211113222487574a74b83483555501060367965911c2052baba47c893a784396b47c9825ab9c2384a00000000b0a315044551d2d5e69950d8c68620a8d88018864259e614d2ae5712289d15f2cad0dd65ee2884a2100022080248a0a2aaba459c4b219112e1d9b338bbb80a8541303caa15bb60164258ca9d509c5cab4d4609da4d33e195c5508aaaaace46650888ec716c36444402a1286f7852a5408a06742cf9173302d6f5965530d02ce8d507401111114a34bad999baa5238b8b332009041a9883094c31d851c5cbad624e3a8a5d5d2a63cc5cb625451108800088800288400265900006810001810005808005802005500006410001410005408005402005300006210001210005208005202007c81111100002a3b0b2ba365a2498452898dc9134900a64b1aa3c5d65232db8c3a9d64318bda3c504e0a0900020880248a50880010840124525108001104012452227229c54b8735544a251b58864664601203a08612c69b505a139a84c7b4c87a93395712687439cba569baa044464990cccd1119489dd5004c0d409d84520c812e8a15af25aca716a171a26aded1e26a29e5800000735465436541311b222222918ac72012106998945768a3c743518b66c5437aba635b4538749e08488a95a20cce11d4add5dd9985980480d511da4a80deaf0c6e3166a1d45892619e72e6286d2ce562882a1224b565a335a48c2775766661601203c947682a03b97ca14598b335ba1428875162496b7ab3895a210d111a5e08889ce2164c4460954d540500a4185451e890296699f22ceda4e95330ea2e59de184e8ae69000000b44343243889b98881111135b3656a671721503460094925478abab73592c3c81b2432ba9c9a72a614d5568dc49e49e2d6a25a444444c8cc19410c124714e6442ee1a89ee5090dd96a1add2b2085a25e0ab29844400144200123408000c08002c04002c01002a80003208000a08002a04002a01002980003108000908002904002901003088001e451ccd9660a1c9510e9805009c0ea58e154ad6de986520ca5504d9c65eb08629a718b2de384a0900004a4a1100004a494420000949111592a42d51999c2d3a4c333331a22a00b8190b23115d601c84d0d2c63dcdcba8a644535b94d8ac261cbd56002c20016e6444f5086d01134b2ca4289522f82a050b8f076f28d530d42768716c0274e44f861301388ab23da13112222b4cd3e200901ac1d48da4381482589bc52b4cd62b9942d0dbb325c61b494d0444448b49126666c90ecccaa8a2a02406e30cb24ac06152f08c33755708eb39314e4d78294a696f34019c89a2aa5511112a254b040c3bbbbb009011b1c3e1a85a94d2548a2dd633cdc362d0e41a0c634dcbb253044444a94a906666caaf340accc68828802e07224c90480d8774b334ac2f17168392f5516d96eb5166f31502888a52a9c3911149da4e29e13bbbbb80d302359380881a96464b61cc22de5c1d4b20d9c52bc364c252d308ccccd621d2888891915d9019189695404c09c61960eb2409ad2aade45630711a5eadecea626c7114a5e98363345465722254996a80650120231419a350742b89bb865397a795416a8387a647c89687920d9999d5d14ccd5611a1d6105110666404c09c48129a7024e996849e6d32212dce6e15a8a94a32f161ce9849442000097222254698689389a5b33363cc9c5010405123c6272a70bbaaab9815471789a465b97346183b84b56a2000001555ed0444da2cda294c9648685c91e550019464271a9ccad232da28e16c2108e9aa0dd260722225469868936665933368150104041273ca22b70a96b4c9815a7a781c4b5b85363cab8a569800888951a618e8d9556dc4455ea40410e1c9862c8640f116dd25a16e8da2ad25c668eda69d4eb2688111634777a95a9534b55544944ca780102062254c171780b3b7689ac32ba3b9648c1596c3a354b9678a62088011802011500011420011410011408011402011300011220011210011208011202011120011110011108013c99999a222bb12ccbc32bd828098128b0531ca4524e640c2bb15493d8ad141bda3b0c595bca54b0c01002a80003208000a08002a04002a01002980003108000908002904002901003088000888002884003c444444165e248889511622dced8ca88106c187059c0a25aa5d4d22e68d015e1ef0124de956ea266850480010440124528440008420092292884000882009229252080012040124484444ccce1f2488899151914d6eaca4050c1dac3044a00c926e56a19e72f21d25a96a716de19923169ea2a858b5a22233634649a77789817015206439056a03247ba321895acb481b965c961b48a71b89c739a0c444cd4ea12619619ddd5cea1804081491ec44e50c1caa55aa12e72e61a8915a2de54d3229b25a70442222aaaa94884454e8d3716114e02a070c6122248ea576a8c71752f93950ec8796ed0752538d4e94033332a1d4c11113d3aa1b809012b98a35b4c01383da5d0cac1b9cc0a52a8c4d1da5c5364709188889999c23cbcc234daa2a91140082841329508e181dccdc323e56324c2bdd4bc61233b25595e1d00622266e6888ccaacf0b0e02140848536272617894ead7052d51396e478f0c536c34b88b1c12a8a91111999cb3dcb5448b008203a29cc29190151b8c4b525a63b0c5d5b0e43acd35ca43ca0884444d25d92f08889cdce296154910d005d422995004419cae5ee15a70eeaad0de1a4e6b162f1a68f20aa0586882222749b435596a4362343015204a17308b082598b7b619a45ca1465378c9a7369b176a89a129040009020092292bcccaab11999a2224344d3c38b00c903a2c05c9982a6241933d0cde590b4563d0b65b9290db61b4f02222666708ec5088cca8a02060a452ac2346a752cf056935569124eb12e95784cf176af1c00888800023bae51a4d58219316341cbab3880b024bd2a613d9cd992d244211dad4acc55c0ca0622266668888a5504af06cc030c0c44ec026126909296f314b852b058f574a2d72f56ab6924000000888a19293d49a1add0a194300c14be3281c20be59bd3a132cdcb1a15ad2d93253cac9e04d0948200048100491492a04000a0200922885714cccd1a6888899dd521c054c120ae814418ca4dde1c5ad6506da692312b2da165aa31ed2600c40000c200948081448081342ee2ed0a552c6444020808648b0ea40ec5662d570b36d122a754ea32d06326d6570413312194c53ba91a4a1d400982b3c8c5b13483d065dac98a4150c26192a4dabb2d0bc25470cccca875304444eb2a86e024048ec294d730054177634f2b07472308aeeb12274878eb11c08889999a22a134a91333ac809c029584a08b9961a54b12dc3c5bad4b6252dbc4b143b55d4909502000501004915551533334447222286a4301830625460590732c491a78bc61c89b67acb917a85a78149690086dc88955ccccd1e1404c0d18a926ed808e16dc6251ab06919e609465d85da96721031673334445554222201308b2425ab5063524b7c1a968c8a6179b6197b8ca8346984004440000c916f294cb04c0c95d8660a6e19c41d42cf11d20d8a56aac8d9260d146b256922ca583111335397498658677a573b760102052846b11943072a9bca8624559764ab8a847953b8cb69980e8445d6dd520ccd9d6211d61112505a6804c0a98812c69c2ce2da449e9672db15eea4a1170da6091b320ea84a2100022080248c8888cbb523411139c23d2aaa3b2200901319aa58e0a8158644653b259b4a1c3d5dbb41d4e5acbcd2d1062a6ae873132cc6444b230f4ee02c0c64480f2ae0ed125370358a86631729959714af4836b87300000066643da088a195a1cccb219328d0d9c3cb280310c84b29425bd1dd39aa41522941bda394c4e0a80003208000a08002a04002a01002980003108000908002904002901003088000888002884003a5188889999a2b42a225c63439a2808102913d6089cd185dcc322ce3d5cac3153db3ac6344d3de324e00504222d0e0000ae64ce923784b0752480a820e896f2b074d350ea4c76e72d4c30a0351824c08000c0401245412000411004914a1100021080248a4a2100022080248a4948200048100491492a04000a0200922286664444a8aacace694402640813506acc56eca96352e714e8a270d6313894e2cf51384f712c2189c1422aab39a23009902034c1d2aba4d2bda289930d133dc48bdc9c150cb3a15cc4502866444a8acace6900264040d126ad4510ca96352e70f48a272d6331894ef6b248f751408889999a2224baac94009b01012a0e0b9a31a543dab495b414d3ac3b2d15cacd3c5a41c709dd5cc88891110e9948444405c80c1059e0709916a18e72ed663298ce16a5ef1aa56e248ed25024400024200950081250081121400021200948080e48080d0c40000c20094c00104c000fc2222202640408482c30caef0ac69536f0b346cac70e52934f06aa68d834c39111222259ba9c91c9980b9030098d32511a5a2c360bd4e549ab3c4ac5e35c2e4d413a54b032a688904444f152c6e82eee0268080ced30588e565502f36aca3518c7736b426d114b37264b300cac2222111151b32c320bab808202b93b4996234e1448d39dab0d1e2c5d9ab4c3d5458c9a1d4c06666734d444448c8aec89110314026a0a04990695684a32f794cf3782ac936c34f91832d6f4d04f3c409111999d22ac2ba943b8bbb32b3009182523b31581c9dac8d42a15c38ab14a4e3b5455c8c659ca551000000a86ca8708f9790222230ceb125834328250000d9392d0a4768e768e54ac486ad17506f746f6b44000002a1b2a1bbc243dc88888dbb29d100d2e6092835304dca4ab9c3611a32bc5c39a15e31b924c0c4d2022a22888d0b39333704447114d0b6d804080a624f038290934b6d9346ef9156ac6ca54f8d2e7972876f4c08888a1921941e23c400004c33d12194a8dd38602b894b0ce4c5a1e3b5351aa593ae121d5b412859bd3531208000a08002a04002a01002980003108000908002904002901003088000888002884003855d9cc88891112618de08444c05c80c1462df050a7122966d9ce72a0d5ae585ea1a6a2d688d16604a0900004a4a1100004a49442000095555867863333b25901112667662301504249165a13059334a89cb72c8672ab9817cabb7a89423a86a2000008cc9969311184444ece15e68609e484c000d1f1e58ad628ed914618ae9421669916118e5800003243267ac5671111157534898182b92150004c6c7963245bab72936a46a10a63975c354a9800000c90c995c5980444589d9a2d520aa64580611805a90cadd66cc9d65292e80ddcd44dd64a58111239b39873852c744946666601740205346118a65a62837b59aba73824c189cb2a897b5425980ce1d95aa1515114511859984ccc054a5c08918cdad014069b2249c691e25e722ae62ad7225eea6828887462b66755553333949994176015302012398ab958ca4a21876916b724ac593776acb4c45b69e0894912195a2565cccdc625c6998041030c48dc9892d2a069d972e6ada3255ee5e08d6ce952722685080045040045020045008044c0004488004484004482004480804448004444004442004c26666444c91508eec4aaa020408a2ca862664ef0f6d4919309356b6cb2475236cf24f7118482000282000a81000a80400a60000c42000242000a41000a40400c22000222000a21000e1a6623335444562573171201630209a186b843744975a68b27ab512891457589abcc32798e1412000411004914a1100021080248a4a2100022080248a11113333846972268ca354559998690103085259119732b292c876b4aab4c7865846bc9a7674ba2ca4a404445d0d9d0d925150d5d9dddc04080d4a15c466d21a1e8eca499256a2eb0ee49965a132b0da58244423852375859b7a911173577018602062174149ba9737285c64693587ba58163bc5b3a9ba49a04444cccd1111daa0a4d5562d8a0040c1509d60468d5252da5ea0b261db0ae89daae722318b15268000043254326b4bab691111168c937cb182795190005b6b72c483a59a63428954825c63a36a49829e1dc68ccda5aaca119d52995198446405cc1008a19c6cdf2196b2e124922495aad6c68d2ea4960f267835553263269b199973442262256880574040114258289ac9583b146a6321ca78bc6a379178ab97b9e2410001410005408005402005300006210001210005208005202006110001110005108007088889999a2221433a91aaa808183493ab0d0a1c224c395b6515364bc5e452d95cb95442a4809302000094941200009494220000949288400012925208000251859a112888a95d69e1a48dc4ccc08058c120f099142d16568a45f2e0d20c5e9a569471aeea709f0a6dea0396322224448545687a29a7a01620381a13540924aba48b95367a75c8933b97657861b942c7b980e088ccce11655518a110045680481ec5c588d41cd5226ef22a491a691ae31d96a4b245a90eada685464222273bab65863439211b101020313184867a20349ca9785bc69b3674a55ba8746a7b9829c9c1111128ccc94895e549d5dda22060040c2989e61120c1088ee945a7305699ee6462f12e0565a89ade800000011113685a7b5c8661222299a8694b1a73324900521b6029463ab85756c782784cb0854c3ac1765a6119999a32242cd3912a3b2a088b9665400b014898861a5d21485d4dc2d3b1562a433dcc5645b62ba93cdd300222000086ec6ceab68a086c42a5470370420520f78b2ec879135566d28f0f4992c90b68a728222222ccca93319993bb3c2c441b33b00d01c09403220149bce30e2cd5945a938b56252e598ad3e1bd4d30444446672acaa888cb0f4c7429210d100246062a910480a698f4b58ec317234cb6f3979344f92ed74d7350252222aa91949b9db43d30b44442199808283093442194a842d965d1a34bb9b0d43dcd260c953dcabe5d3092133322243acbcd14e5c1899aa8aab0808185c11d2b229a06462b0c14bd58e3cda995d323cd1464965bd300000022286f0d0ec99044586a72b634654c4a6008324192f08cb974ae75708ce6210f6434d69300111129b43d32a23b2cb888dbd40081a18930ce114025cde1b43d2e255bb49c2d42dab43d4a5ccd082e24888cf2b2d2cf4a6726aaaae2c80210086470a2c5680719578d2f14432ed5857536af8b7868c5534c41100228040226000224400224200224100224040222400222200222100251011110000247687486c24025559393c5a266539119a1076b934287b5aa4285b87b24176a348478c0a014020053000062100012100052080052020061100011100051080064911111999cb42d4a52dbab1888a032c0091848b8bb14a061a3dd62cd5c23d5b2e4c2412e42bd35d9a645309412000094d7374792888ca6d0b02b2a46c266eef6ee444028050e0a76f849014f174c272a326ad59179528d538b658491364448d9e139141b23a3333bd3888900a829201b388c93836259c5364d3cac21dc11acd3e5a49d594d0a0100898000891000890800890400890100889000888800888400926660959acecd091115ddcd840500d9689c661c0d119ad5c4a28c695e2b262ce6e294ae109a485008014c00018840004840014820014808018440004440014420019200008d54444a8cb886d922222e6b02d2e5220e0054e5146b6d2946c8b31707616a6912836c52c24924924912aab5cb4611122442c033bb9c4999a00901d30b9aa483d9442509b4d63dabdd34d40a91de0b4a6425153020e04456ce22356ca64d543133912a48c86f52160e43115192c8a6974c406d2a036ea06984a633411111b2d3aa222c5cb8442c24b8d00902318b4515041a64c3bcd28de35d39db2c921a8c3ce24b1ce08444888caaac6b2e4603330eaeee02410c26d2e561490558a30cb2e7492ad78f2479742706b569381b91232a32999ae11103cc9d33300904320a4b14c601955d8c22d5ce5e2ca4630d1ba8bca9d43cd086886aa6d64456cf94c06cf0aaa2024046e320a8916a595728c782f156c728f8d75282f30d6b15382089a22cb33d31ac3b1aaaaa0ca008101c11428a5d202dd4cadb3a531cc38bd611cb3c5d631cbcd111049774d266b32ae86a6cccc34f4030804e2461158166d74c368a52f5270b390a84b22f5988e573c2111223ad559d4cb99b1aaaaa8c5c008303c091a9452a03a4d0e3d4b5c559631ae1a340d9ce34ba4f08c2688d4b4f4f06ace6aaaa29280204090450a298c80b79236d5126f4f66d12ed654b7479472f34280403a60003a44003a42003a41003a40403a24003a22003a21003c9246622245897978aaa2783555010303816756124620aa974c58ac7638295cb46b814c7a43b79614020113000112200112100112080112020111200111100111080124808880012a512d265a81199b343cd1c124d9b0b88983de3ad954a1c13604a9430c24d2b22b584c0a0100298000291000290800290400290100289000288800288400325a088d961d511164889c25651dc4048118c625c9ac2590aaaea144f1b2562cde690d461e6932ce684a0900004a4a1100004a49442000094910889111234b9c9d4ba34122aaddb580828321ad8e0d29039c4b4254e2dbd349a640c5339cbe5c54395204a24444666e8d4c8b94502c02100ae870b652640e986f936294d902d2ae94d970aed12b27241b4da22214c2999342aa92148880983e3d28de43021a8263893544dd14c0bdb5c1c9542d313a4c062226666888912512aaab50e54020a0ec48b422a6068938f056d4f0d39564330e577054d2d67301088bccb3aa6111222d203c41a19980901bad3418885c942a25cbb62d41abe450d9531d64a35cc3cf06222666708cf30530ce86a8b4eec4e020a0c842ae275661997379134c84d2904eb6ca590e52953914018889999a343e4314d439a2ab3bbb808282a112b88cd983d94c4a652b5d634dc210c31653d26659cf089e10888aa590cce611e60055942ee004d4dc6c96dc0188e6b2472a591612b205daf1ad51e51aa32a80311333354777575a98638690102086254b132430ba9789574a6b6a457928c9184aac6988e0d98d14dee610ee255c88955560e8c080411c44958ca2819e3229ee504e6c90d5a6d692e269d92b278a111546879659379583222666b698790204042312619c7a0b58b4b87a5c33a7984b5963cc6b73aac1a2111550da61a90d9de5444619e292ec04c0909c8616c682d426ea258ded51a1e4e8a5b20d2861d69a785008044c000448800448400448200448080444800444400444200492000022224ac9571599842466eace7630a52872140ec3798ea65528d10a6d350c8b20c9165208b34280400a60000c42000242000a41000a40400c22000222000a21000c94a4100004a276922223655443786563016b012046183b598907246c51537a89b7368b5a9a7944ca1379b2961454cccd1122249d65c6004d819c88256ad0d511a9e04ae56069da49a2e920a69ecd220367333344496465558389010205827157432730594ab8619279b7a8616ba694a8bb598a0dd8ccce5261191a15ecd5004081608855d8e68c3266f0520a99c51a562a85d612de16a304c08000c04012452824000822009229422000421004914944200044100491494820004810049144238844450aaa6666f12a8f20ceccc0026c78ad342400c472b6b290f6b5996f148d235930e9774830e97954241111444422227356a39645868010805a287114bc40229357a86b769b53caa865c9733a9b67c379c144444888a11a569558dd004080d90dc5462480ea520e9adde12e6996ada71e0da5e12ee3855152422b389aa83664b87717701020a49765a33920b57c8cb3169427165483187c4549bc866a99c1554488c9e5291dae992ce0a20600408124e1959e6882d63305ee924d0e685f19e0594c92a616af2784822228849124cac714c66646732d2020e0a546f223280992ed158a57194c4f6ab046d6e98d73156a94412a991114c1bbcb3cb2222008202418a0a961015d354b8c1db9c4e5d34d9b3d42bb2e2b4c8089e510888a22f0cccdd615201999821d404d8eac596900188e4a21305e96e6c655d32a6f1d96706e1f28aa000001111435636754bb8c14379201a78628203951acc99a6437b585a36284745b73a604bb74961482000481004914920888a2124492ca9b12d4dc23b9008384c1bb588d3a04654a9c154db465295b1b59629ba2b6549a4f0523304444696ea6a98eee700240a6c359736c04b20ef14788f6d2a8346d06374d098d08a52411110888aa1c49ac2a2a1b6060d2385b81130c8c4d1aa43cb4c21bab54498322bc31d931c80945554888911119ae8e4c85e405480de12a1581098d2e86561f0ede06729866df2a1a9e70d25004325000043268a97b26150182c469159140ac723487b9a763b5249a5293678673b0880044400010d5f120d2dc410da485a9689e08424c16f2655d0a18eaacd15da114c631e2aed92504a4100024080248a4aaa2a4464f29569774ecc86e51030020407930c6b752410b1988f42d26c32f4996f02ca6489538ed744111100002a1ba5a9b21aa1bc8905355cc094b8101cb5a8bc2551a3ab5c0c1aa53b63c0adb4904c2ac44446666936e954a502b00210099670ec4c64146eb3429789632f0cb22b6d8e994f2b6930120a911123cb199b52a3c020b00a81a394545d8311c4e3e0a34abddc8d322c1cd3de3b28cd64b042224465128d2e72ec9070572a020a070e8ae24d64111519572c8a66d2f4a97528d664ec35953024a2100004a811114bc325283674743536775540180932270511b9b87072a63924cb9564a38745ac69bc6854ca6a00c444ccd596a1e1d1259d100408098952044d4c18e55e8a2d1a6ad9f2563251e8ea2d22d64031111333aa5297695ab544459801040722646b11c30835a7589cb26b974c845a7638265a9a73980c4444cce0965a9da2d6511166004101089919446cc24f2a6a1ad49ed4a329da16de4e5e2e9ce600111153687464a4688538876335301092b724b9311c048a8cc286759a567ab34254b673962a75a9c128840008820092200000222a870f0a70986a44442f0d2c054b964c2122432997294af1876b690c6f5506d6a8f14e26e14418888999c14ab43b2aaca222cc00820211323588e1851ad4d435a93bd9464d344ba65ad39d39cc10d102668f282aeace637244588860514092ca4a10406b3977578d032e2d2f974b7886f42c2479538260000c42000242000a41000a40400c22000222000a21000c121111222248768445896cb92333347b701030465357112a720bc99c4856baba897c6597a83c865a9bca4a81412000411004914a1100021080248a4a2100022080248a422231452f3068897344ccccca8aaa0260ea48ca22c0c548b346f96504f971274f250757972698f16b442a2bb13199c23a143bc1400981a900c2ab31b8434dbb0a15538a594aa093c534d4da5cd47000007492a864a866ab2a22222c0516f22ca200f4cd086a552f78e87314f487305690556b8432c4088b92d44b1a22539b3332a2ab80984a92132888355260e3c591cc51ce3d94ad5bc3d5c1a4da4d000012942864a86556d258622222f8d0b12e862020b74e30b285566548730caa9046d356d256c1340888d29c911139c9db2442392a9aa80b0142054288c9284e5cd39e326529cda3a3dc6351bcb255b4f000018e8686486cd578d4422226888a0b0b122e42080b52e86f084d52d8e7305672c365464f2d1793c52aadb43b1bd5cacd19198888c13381282340218ac59885cc95d2b3a13b24c653263d5cc3918b8e4f0980003108000908002904002901003088000888002884003044444a552a8e5114a1de2219d580680d480a184512b115eca2558cf25589ede8e2dad269f25ae604a0900004a4a1100004a494420000949290400012b11086accc44446f486ce1332e4c02a049632911210a4cd2d4f6628b8358ea76875730f7438e78f54013b11141b1a2541bac042c80b821a88db9583124349a4c531daa54bad9c52b92b58cd54e4804d2e444667095092d32550e8020a0c6a313846e41336742d08af77428ecb8784caf4368c91280540005599115be21b4034b2cc2909a230bd8a8142b59bd5ca40cb4389d254831b9d3913e4906222666e8a51685370924aaaac021410ecf2a22a6072f6905394d44916cf8367284ca855784930333091152c2199bcd23d11bb82aaa80d903420bab18291e25498dbca4552cc5bc5bc934c0dd2362cf042224448b0e94b2d4e92466671110a0206096c270256640cf9358936ead2ead89755864d0b52e8eb4025208000244e68444e1c8889f190dc4d98916716ce1259008144a171e24dd9029ee240e92985e2ead82caa6076632758b344aa32509901604321159670874689c2b51837448a2677b9523b8923ab8814554c892a266590da9c5dc04080e990dd5e108326eca0594dd2f2905a0e68961ed966230494820000921112224533336848a954845309012705a6689110b235c89b945ca76a7549c681c27ab73684a79a1998c8a25cd50a4ddd011c04814dc6051a824a9daed6e0a4de965a10ce496125e0516a28269722264533359475806850130348124c7a062387bba7619458158967a4b562b5a19ca8e1998c8dd210961e509dcdd0058150c646daa00e9c2e6ade05095651e08e8a6d58e1a4aa3007174588843356a475666c5cb11190172328926c71060380683c25b49a319a748a67454abc59ab99e1044551da2d521ddd5a4e0cdc8891aa8080c11884c8686b02e5e925aa16f1722d8ea670d32e25d6e5e8800006cbc33243269b9582111156c67578489aa2106017490795cb326a445823b9a36c8b03512b1a9e13000112200112100112080112020111200111100111080120948b9115361999c63ca4053c0333809a9ca2a5b4900311cde65d40baa3b0d2c4e5a390a5345ac64e098000310800090800290400290100308800088800288400304a65888a2dcd112e8de60171f00684065531c4f0648018926e929718de20ee85d5a314addaa0d8ee78 []
private def s7 : State := ⟨[2114,1344,800,6176,225,31],(readVec13 [0x92048424112049014806301110884441220510184842221090828284122088c806083021808c015402841410a04500a601220908,0x3401840c106043011804920488242120886042821210885202881420a084a024812206403101840c15202821408a02500a803280]),(selectMasks 0x1fcfc843fffdfe5e8f80 initialPairs)⟩
private def t7 := readTree 209 0x12100012080248a006928200028100491498100018080248a82400082200922942200042100491494420004410049149482000481004914922222211111aaaab3ca9b9088880810318bc0a2d10252b49ac5e3dc4e3b1d1d33ce5c3d4e45c945b500622226666c90eeac8eac02040504b1223860772a8cf9536d68ae514f50d368b4e8b38d4720110912222439cb42aa8aa808201ad2b493a15d9dc364bd48bc1dd3438ab149b4b8c62451cc908888888ccce11e55654c4444040c1e105848a8c2a521f1aaef12a5e1a29e5af15a62931cd5925821400021200948080e48080d14400014200990080c90080b832aaa312e2062c4e00956b0b3407304e8d6e4708c3450c86f52c26a48ae2ec12bba11111999d355b12c4400bc021cc303d0151d9b428ba64a0d364add0a43a8ce5ab5921acb0444446666e8ed0ac92c6a8aa020604e2b5845260f2f6c295192d68e2b51032d8974c94b8714d3022222332b14d5453cc2db3bac0081819138b255b02654e1459d29dca8d140c2de3cb640acba9a4d0911111129bd29bb22223ad8288ca41c009021db0c4310525661ca8d33c651abcb58bdc4d3dcae35a4d1d20444448868ac7150ac6a8ace02481370322040956f478ac2f134ad1926ee6ac99059788f272418888bb123b121999a225baa009844ab16030859d254d3a94362bb45495d94e2c423dd2a49ca09482000481004912c22223633557a444483531699470120468590792034b8517c69a2b8a61b739a1756bc8ab9cc48a3a0088888cccdd2691651cd520040c161c71a8a8c09ed64529a1e6d205699255d8a9a618e2d2401111122227734a94b3542983081069757a02102bc576498ba354b8936acb8349576463a35194111111122224a9b19a9b52a0888ccb3c808203d98c48942016552cb63c5dcabb654651ac35bab44d623dd30444448868ac70d0ac728ac602480b503220409195566ac330f58ceb672f072ca9904f68f72420888922233accb3cb41999aaaaad5b3808181291c2d08a026555b4963c5cbb64513ac49a44bb55bb15a5408222248890ceaf0cf0c6666aaaaacf50020606a472b42280994d90e535796d0f45350ed9724b7290c52950442000242000a41000a40400c22000222000a21000b9222222333358a9454495311146a676010306b8176822930caac5987b6b985ca745619c7597a8bc34b5a412824000129284400012445448ae8ae6666e8d2cccd2a28aaa3650e026064c2cb04f206196368eb1356ea935184d59710f4973491795c23b333c39c2222aabc299989b48d00a01398901cb64a5ad3639454dc1da564e3b410c52dcd12c5ce0666272b28b6444a8b0e2d312330eaa02404ed481386b246b902956f8cf6a834d1670f56c90768cf54021109333acaa22bd3ad199b1d8b580a04339901c15b24d4c0bace250cabd45e35ace1589c62d4a4e0910008908008904008901008890008888008884008e444444ccd959511d60d110164a4086c2989924c5c0d31a2e54b1e9d6a633206acee095e695d8e608840004840014820014808018440004440014420017244444e6e870a8aac812ccca682602e0a6c24c70560eb57348c3179566912eae76d9029530952f342824000822009229422000421004914944200044100491494820004810049131111333384792224b6935455aa010508625a7119302c9698b4c7a8c46975bba79c846764ab2c839e0000084d084daa63090855d6d20da595c29d2c31e0494e924d04965a08c7242584a2b0c23898912222747646a4552541010208c335b98720b576184b3a9c7461b38941a386b645aa759010444511254a221d961d9199d8040c108c9a844d016625d62b0ee149e6f29f2d968a6b16e5d25849044451112088a4de24d51554888c042c194e14a85901d4b1e25aaceae4df21a59eeb25f0e2ad8a70411144443336b2c6564580107073223981640b63a95b87c27b8a625957c89a6158c948a084444888a0d5ce210de898d80418215125ac5c832a15e4eb2d2e4df1928d725ae9d4d24a404a4100024080248988889999c23b13243b21aa2cc808282b912ce0e1853cb4c5a1653c235295c33a4d59345e5d1cc0622266668888cb2ca6ae020e0f04c528286174952ad6e5116eb452c2cb51313659071028888912943b4b42c34ba222008182d1b1258d9042564c32b9dd33ce1da9e33c4d14d6224809482000481004912111922223468454365a7377706012704c5470b1b24968573c8ab9c645983a836a59cba9316589a190c622210c9cae4aa10c4042010d716719e02e9e8509f15988ec51d58928e4865969e28411144745336355676958701080362329a1a40c63b85923a76987cb2a4c7ba289618bc8c11c445d61d4e1111615d60ccccc5a6805009cd880e46a52d6849ee1aa5a961ee4a0ead1a6196af09280616118684a535645244a5333336166018076322939160b0abc7452ab914a25987bc54a792374c789a02210001210005208005202006110001110005108005ca22225199acbc42cbc280888333180a134e110b52381cdbcde41d3ac3cad165ad8c35543ade29a4e09302000094a0900004a4a1100004a494420000940000064aa650cef0b6222222f2a872963452c29218cae193186a56d48656d50a50f8606d490f4ae4744188892a212c4199a2032ce009839529058a3a1c2433942cdd5b2b94548ce31dd634dba51c80444446674caaa888ace363686a66024092a302064e680eb58cb730ef2d75938d049950ed6c91353800000192a9943bbc6588888bca21aca58d14b10a2032b84cc29935e564159d32c6081bd24351b2bcf02222248884d2b2b8ea64666c88a8100614e527082c802f38a56d27512ca556ef516c2b1976cf4b38111111999a3222d32a18aaabcbc3008183d8e2c392184e2530ace45c4b23d5e1544b3dcb0c51bdce08e224888eb30d2d46666aaaa2d5002060eb046ca308099434ed71256b5268d2f45751256cf2569382511122242ab544bb9899aa8aab0ba0081852b11da94a043ab0c515ce09cc635d659a3b4c65a43dd50082e24888cf4b2d2c6726aaaae2c8021008a6470a3481194f4d3905638ec575392cf64b7268c5573824400224200224100224040222400222200222100239222223337b4444554066765433012059618683290357415b478a9b16a97b98a25a781b6c7a94982210001210005208005202006110001110005108005c80000192a9943b542b88888c93a14a58d139b0a1004ad64c61aa35d1b13e5c2c16053a1c32d35c4e09247a784459bb9ab9212223515551876a3333010207586257a3404c3125b486a89c72479b6ac6ba9c894c63aa122001d21001d20801d20201d12001d11001d10801dc9111199bc2dda49a2a43bb8081843a8b23914184c238ad4d342920cd3395aa0cb49b55c60910008908008904008901008890008888008884008e58888d90e51555022121646405c1588c4a249819626e8d071da9e2f1d2ac8d065e292dce3848800148400148200148080144800144400144200172444494a96a666b00f26cac2c0300cf28246c4814738f68a314d50ae85678f2a31756b0f52025048000252508800024c8899f259c6ccce111a220444445e4ab008c15e1aa04b100c24551a1eea671d2d5a8b128d6ad5a52dce9847776689338448591833335ba601402632520376647535b981ac21a684bb1759aa819b5c94941088ada698e951160544ccccd96240501d8c6084ca410269a6d7211d6da05ea4d2e225ef15d8a601111324324689c70002632439150b5836a970211585c742367ab9342ba978849b61602aa4b941220011210011208011202011120011110011108011c98889999a2223d939aaa93940084842b132c08a182254b3dc613c594adcbd144bd635e29c81108000908002904002901003088000888002884002e4c444cccd1da219e28d156624a404141ad09d64468c325a521d4aef1ea1909a8b0a1e52b2ce504c08000c0401245412000411004914a1100021080248a4a2100022080248a520800120401244844448889921e6d167288ccccd20040c1298d6045c82f269da5216d611e6da9a62af1d65d61b328a80257722224444b36a32111301090574818754207a4935bc8676b93a5c8163a95ba6893a329008444888a11d915a9608cccc040c0e1e4d446c812a9a632d1d61915ea6d51ee9a2591f2a4a48400000648864d0f10c8642222312872a175738e2b21490c338c684f14b446d6e86cb8425146cf6e13c00002192a193d35ba22a1b4082d1e10e4083ac124daa39d365398932db11dcd384b4b2460a41000240802489088891113243aab2cbb11999d5808181ca31ad0c102dca434e3d5cb23de4563c355a2bc263d14d00000648a648f2d646a64d020b4d8e39020eb08736864d2b54a428cf648740ce9792c114252080012040124444444cccd11129eda9d4888881026c8210e099054c0711e62af196965da2f25ea32d5b1e55a9668211122226348a4789255501050386a35919206ba7b683a498a3964c714b57c48796b78a0c444cc8dd89229225cd554041415da49646cc2ae929e318a5c9a6e9222c9e918d066e2304222244487517687696393555568770203035113a522404a56c8713b98b76a91c6c948a918ba6ab9a010444511309d61da1da4ccd5555da1c040c0d488d9445012aa6b208ed9a09f2a6eb2da249d6692e12808840004840014820014808018440004440014420017200000648864ecd54f862222330652a175708c2b00929432e478ac94b846d6e86ea5834c46f17013825048000252508800025a65b1daa162e9a170c4449111111ea62c0408294ec526cdc1b11caa1b0ee9a14ecb26849da15f24d492984111447568798aa333555561890143075622301949ca96a78cb9235b74817463bb628ac78294015c99119c96216a8e4ce904515d8040e1a6c48c419232ad21945ca649d94ef32cd1ca729628a600000879513253252421111537a646868193b2109a60755493b8a78a42379b7549b01423ab0941220011210011208011202011120011110011108011ca3a39214ad524ab19999834880a104b409183d4159d2dcb0d2452e439bcae45dc0a2b633c81108000908002904002901003088000888002884002e644448dc8d999961d091100dcc06503229690c4425a1adcb2691548deb2608ede1ec969a1648 []
private def s6 : State := ⟨[2308,2114,1344,800,6176,225,31],(readVec13 [0xa085022809402a00ca0248121090448124052018c04442211102880c24211108484141420910446403041810c015402841410a01,0x6803081820c08602300924091048424110c08504242110a4051028414109404902440c80620305480]),(selectMasks 0x1f8fc843fffd6e5e8f80 initialPairs)⟩
private def t6 := readTree 511 0x9282000094930200009494120000949422000094944200009492520800024888888ccf1a695111216d5aa1a06210c04811a200dc9c2cd2b2aa6986d61e865719ec5da6f2d645cd52f0eb045553444422226986a35a477730107036178c59274055b281a6c39ba68b79b1a9836981aca53249c1111111999a352b2a42d3a1a4280818310e3c934c186145baa30d5cc50acba355bc52dc23d9cbacd06222666688892e4cf2ac02100a2a4c8279660896914ad724ed30e4b56f504f24d1474f182222223333465a654657a78348501030211c78229b30ca9b79465ab88a159746657489a687b39a49c0c444cccd11119c99e5668066009949504500ef0f11ee596289aa1ca6d61e49699eade8e38442222444468ae8a6a8e7137468a024c1353500220c4b9972f668b159789072f50a6ed6cf49706c53c008c00052211111b1a1bac92904b9b5083281389a43d4b265e5cb51c3dbc0d325c09d8c60911111129be2cb522223ada888dc1c4009021ac8c4315820651ca8d33c3e1add34d35bc9b64bc5a3dd1d20444446666c8b08ac8ecc8ae02061290323054605756ac9530f4c922af78acf530d6476f4b2400000111121b3dbe1b2aa1b3c081523acc0c051592cd1a364ba8b1a5bce5b0a1d6398b59284a0666626e8ef48aa44452b0b0ccccc0b3088026c168ed08e618e564ab63538a90c973583315978347134a5935824a41000049111111d19bac4222229b439cb0b24009023cab04095e1a38544d3ae45b64298d4db8b2e55cb652639d2000000222268aeac68cb026ad24034ae850521363518f2f4704a8c68ce174ac870f67562d8728111111999ba54a2c23b29aa4008185138e3594b98593dac8a5343b0a54adc562b4b42d1c4a4a062222e444eb286666888b34cb2026112ce540a208479898d4f36a5178b152ed12f6b48d16f673024a4100004a46266668888b56a44450aeed482ece02480d2af01472085070b6632f94d034b8d734ceb9793635084d4418999b9134a4322a39c28aa8099010a02d59a94b26134c53e5c38ab1ca4c355bbb4c2545bc90666666444528ecaaaaed2502e202640e2a82a06164b5909236ed5394ed168cf29514d093656d3011999911134a2ab22b3d514228084040b0e3c99d9055d5c50acba32ca439ba34e54aa5e3953cb04666644448d4aca8eb4e8490a02100c6c38f26704174f72a8c3519142b2e8d536eeb58925372c111111999a32cb2a4ac53d9a428081830b0e3d94c186155be232d4c450acba352c25bca591d3cc0842224888ead0d0ed30b66666acaaa3300206144472b830681493750ec2b928b4e78ed137530ed658d5695420888922233accb3cb5e5c1999aaaaad5b3808181491c2d089a02a6555b4963c4e3b5d412d9a64bb45bb1425708242248890ecaed0ed16a6666aacab2300206064472b831481892b2d0f565970ec2b52ed137574c98f569544110022404022240022220022210022948888888ccd5ae55111159e1820621158cc0481255e30e8a82cd26264596deb1ae46285db2e3145a9ed29f2a82222223688355544445a11147369012803685170b208455783c9ab6a613b939a7cbca6b97a54979c190001982001981001980201950001942001941001940201a09108891999ac22a22a32cb00b184910bd040d01a5dae4b3c5dc3acd4a2c53c5d3b129b4a4809010030880008880028840028528840001292520800024848888ccd96955211195e1cc51900048c0da1241cad68d1f16b058a6e1c6972259ef265a86f32e256880111100003475583541403569216a834782c1c9a0b499a63527b854813c728b25376ab764094088888cccdd6a552169928d160040c085c71a48a5cc2eed28565a1dad69d2629a12629a8e1d658011110000437669a56437804362152a369c828112409b797946538aba34c75873aca6548b750980044444ccce9e2515552c889521b0080db25c4931c20d66eda93261669e132da09b2a5a1d0ed69e706400026080026040026008025400025080025040025008028242422466668aaaa888acd00306124e2ce14360694cb368aed05912f57713454f70ca736920320000d02000302000b00400aa0000c82000282000a80400c16111123433547965664528016302485a80b1703684b9758c2bab345697279ac9ab83527990128240001292844000129248912ac39999a3b945333332ac4aad38e00981c2032b10b9b03ac3da496520d4e459140cd5dbe524d4e5ad60222308aa6444528f7094d846666603205080b86a2e4612b0c9596af5728f0d8d6f3506c9564f0d382222234a99111199c2cd45d91888880a01438358aa39181e2cd3c5e3434d62bdcac63561b54b93ccf142224c70e888aac6ccaaa6e666310028085404a70308a0a636ce4712d96f3530cf654f2d976f2593c000005be1a1921c44d9449088889b322b2d2b90b90b032804e1cb23c55c539e4922458c995d459d3a51022c252a86a8ca8d510a9066666d2c0340f240506e2d26117792a944eeca9314428cf70756d8944b3c2404022240022220022210022100000b7473452388bc23821111104596ca1429a2160705c9767b348c53546b13c87b48625a3b5a73a012020061100011100051080050a4111258a7838a4729466665455571a0130395026561b786cc1754c2a9a28793b4a9b687b4a294b28a0031000141002a81000181000580200550000641000141000540200649191132c3a1a229809024183a8c49324d550b2c3c9cba98932432db8d49a4bb3f0924924924919999baaa5c91113623b20233312aa880b81548b2c19862955e5c5a363cd54db418d243e64d8a44943ad304444888eb2a66b32cf486b00208042c30e4530818d34742b2d0f74ae84eb174d3147496c7240c80088bdd11115d3a3a89c4349191d62c40303094232d29c8243dd0b844db9aa3d24ae025ca044444a90a92666690ccecca8aa2a02406f034cb24c0615914a8372f316e4ce8d375742912696f33819999c2c32a11113ba233dd384ca54809402b8abcb1864151ba230dd4c29a358aa4c554d8b3b4165d00444e5492a926666caaea0accc68828802e065224c9040d4798b738ac2f71570d6830f512f4b94713744111112a2ba5b199a3cb529a1c38c4400928438c9c010629d33b8d425b64de2493624dad353dd24de50044444e88b746666c8aeca0acc68282202406f230c3441887579136ad8f0952d64ef6b1599516b272f441b3332ba5b999aabccabc220a235180c81420902531851cdadba5c1e343e510abc4d5390dae144acf04222714d1684448ac72aaab33366d100240e6988b3022e04a156d509876eb44cf4d90768f2d54d265441b3333aba2999ac2a343ac20a220ccc809813d09025b4849b32d093ca5d45bad41261cd29645e2c51d1062224acad2666f2a8eaee8cc8923202610c484e9033406e17716af88543351856cb35134a98b4473c240403a24003a22003a21003a181115878a7422224466506993a33341701202a835939140b8264b4a79c31ac97567cab97c6b54865baa412020111200111100111080110a2292233389574445c7b606656411138c017048a12616280934bbacb8597a483a6b9c57295a6cba4735a42088016088011802011500011420011410011402011c913b12a22bb1999a2b3a00981c109284495821be48baa4b54544a33ac4d30d13ac5a4409010028900028880028840028524911111199bcaaa222d43b9a2a34cc00818328ba4d9134983e48e3ad45b5d361930d462c0dd51c3cce0aaaa50ed0e6666885720ce02606483254caa940789372ce251512f6cb02c42f0d28a9118111112a9bb1b2221ca1a0d5500e28318bc25015aa4b8d49db645e33a93454a9b8cdb2c5bc80c01006a80006a10006a08006a01006a488889110e55cccd56191404902145c61808250ed658e9e62a4a119a2ae54699cd1ee628600802540002508002504002500802524444488872ae666aaec86a024810a2f30c0412876b236750f2d7054c3516b22cf48f0718300400aa0000a84000a82000a80400a9222224445763335786a05012039516701429743b88a85716b9b62a54798a6a53369b48a128240001292844000129288400012924a4100004a4a044450e216994888a92d8d9d1dc06240d09d40442e098994dd2ae631b2914e6e5ad70ee5f2928de782784333796222268b5470183031515042063294bc9471856aa798645b76c8959a743ab8c000004444c995a6918cc911ec0609655101dc645de2cd8916aa08eda525a88e19628e7082402222233336664471148635554052308716552b9031668b7ac49114978acba8bc497495bac8296086a88888e5d910d59d4c055804811c61eeea01891cdb2a455a2cce6d6a15f262f1a24d124a50255582223333444a997b271701060854877545320a3b3bc8a1962ab1976c86c47691cba93294155548888ccdd1e2a6d1da605805482250e41680ca2caceda2851e528661dadd86b11d5ab18e585111182b9726c555546c6764744c01530723240110ab5689aac74982b3826b7a99673c8bca89449c1188889999a3c4ce2391122aab34338082823912b58b18194d624c2bdc4be255b4c25e55b3d41651cf0e222246ec46ab3328754470c100c04682b3634e0f4b4a47168f8c704b689058d76d8e9332019999c43124b62aaa955cd40888234a2009b84a290a0985c2d2dcb6215cbd33d265bb4e4159433e561d20929040001292c34411115a4ba1aad35a191a480c1020d598840492c3e6338d4a2dada339c554db9b3cb1e3acc02222666688884d0e4aaa02060ac508b2366a6e97124ed954f1784d32f1564d52eca910008888000193a4514de0192b2e3411cba3388b055bca1a943d4295a39cd2924c249dd984706222666688892d2ac4a6ea020e0f04c52829460b78918eb654c2d51374ace5315659071818889999c23b3423bb11aa00828509392d8d398143cca45635936244dad3aa6324ddc9c60a2223053344ecaaaaed6ce948802a6084704802152ad317974f3048704d6f52cf6790d57892824a4100004a48000006c61932088890d8db2ded654a8860d245c2904a4271d692ce1a290d59c4d59eada15f0e2686111643978587248754901030362759a1ab60c6cab79485a23978a4252873542196b8832306e106664528ddccc9840a141c5501ef26de5a4ca921458922ad94d90ea1d4498d1e302511a222253673633a7c9536701040654289c14b20c819576a4cc836975aa6987bb7a159b920000044448d516ca6ea4c4951dac614a7298c1e05641dcd8a52b210d70825590ea1098e52400000111132544c85ba92132476b18349ca6707513209782346a59562b39485b2094658a290000004444c950a60952e544c95dac60ca7299c1d062831e14c92ea52898e56256cd291940e48322225785478333756bb57844444a6c02301a56104b220934b5aa95786c1749386978a6b6817c9ca9a20e8445d6dd520ccd9d6211d61112505a6804c0a9d8812c682ce2d9049e9672db15eea4a54da6091b320e9886111688673a535239796539444415a01804562204a1a0857b9a1362ba895c73296b73cba29784cb3a212020111200111100111080110a491088891111bc224b9d3b3401b34aaa80902ca5232b088294b63de1d3a449dc652d4bd9c3a1d45c595006222266668ecaaa4508ccc68ca02160ea44f2c231660d915890f3650f29598c8f356b5092728008889999b3a4b92c3db1125220081ad3c44923021c5d2cb3c5e12b9255d22e343ce5b29c94a0a8000ca1000ca0800ca0100c84c4444cccd111221cb1e54d60041826098a528690c32d1db2e96dd6a4ad5d8a5e0ad6b24e4054000450800450400450080442a22225244e8c8a6aa88c646c03040cf4b59202084b68873178d4e52d0756d507370e68eb20240400c22000222000a21000a14a2100004a490444491108de0e4ce26a9954d420805140a1a94b0441d0eae5eca2711994e5e32ddaf261edaae8a783111333384759547892736401060982526a118630bc9ab8759429748256a74ab547c7b38e0c4444cccd11115aca595c8dd5c0420164891dc46a0c1311aa2716ca715a9e2daf162698b0e503111133334444286728555287b01050672945ba1530446872b9caa968cb7286cbc972a83969415000094200094100094020090988889999a2bc3a123c2d1a3008304a12934d8dc18654c323ca953ac4b5b9363c2dd1561c80a80003208000a08002a0100284000004444c995aa0ae94c4c9d0060ca5591d42dc5a6de30d294a650aacda18e2d64aab0240498100004a5048000252508800025241112333b4a7859894b545552666662817010304275961c836a561a4b9c7278a942cb978abc38cab9b3ca5ac000000c99cc9a32f2e044445895da53068565051801f2324a0e9add55890e2dcd9e8ae0d6a8d60a7000000325532767688c711111573cc9401a32b614c0950599263758cb4723ba65b7468aa6247818a9e0444449d49a15b1520000258d231f24c6eac82c0e071c67256898d21d1a9482a0d951149e28951da78444485625692976b9b3333a25aa2567048015a3107a44abb6b2659c781516789ca9c23c21687928b7a20c8ccc485899965dcd1110545c49ac2010115a51c4e84ce58a615f2e9a0af169e25e8aea056c96a6784808044480044440044420044222222466650eab98ae00001051128f2837450cc08629262134e4ad96750e4a0ae57956a8f4d8ad4740240400c22000222000a21000a1424448293525375ab5111117398466606a10b3021684649cc5bc872a3938257b94a67893a857527b9a229929661f131d951c88889455556869a4cccd21004082a2c496a8e110cc59f2d6621f18a5f1a6e9925f2e52e0ec84a0900004a4a1100004a4222266668f30c90e5268aab332e52d7002060e8a4b222c794d37498f04b16e9458ced156451729594b4812221199933332cac088899ac982008093ab89a59b4332415acd3953ae45cd44e3acc55b54ca00000648864ca8b2ccc22222c4b46f6030479282c0e818ef2a659095704b52694d6b310a77531300a089b39a34d544a1114b49cb45013a831828948d462d4b61dbca442159e2342bddb9c25638cb0ee34666d2d58508cea916a8d6223402e609204516e26e70cb57909249124ad5982a934c4b7935340d5d999954342ca33a3b323328c00c98210293b5c1b9ae5d48aa4124560b13d44ae233cae154b09010088900088880088840088444448ccc9952695300002118f159c6ae149e480c464d01e2ca5590e196ac116a1a590a6a2f026048080184400044400144200142a4aac50ed512894a8022e666610cc02ae70328426ac178132ed7158578512af514694e24978d7342492492492492491555512124cdd998ddd4c84a0880c05482244b0152691970cc4a631ee9dab262a1ec92ea44dd8eea28823332222746a74aa342455501050698651389520639ab7a84374135b16a7b8b81749a49b2920cc4c8889111d5159e8a65a405480c59e60cc249292505e961b2e96de0f22999c56e20ae92482654222233337a7a54b29954010905681976a692033b381a7c54bb1746575a8948bc6ca43294159108888dee1955a12e485c44040828c4c65161c83127260d9d2d69dacd1ae29e6e1e4d8aa258111113333757445795222223657306020b48926312301a765acb498a56b41b958ca8475a9498b79c088888ccd6619511196da9d9dd0d4cc048125c61c0caa0d301e5459eb262ac9059662ed605ab12e56802222233336555984587b344140a56ab01730691248a20539c9758a6517bc9648678acbc148b9b3ac5a2088888cccdae556116dd8e111259598040c254451d8a6cc30ab228565d19ee9a0aa6e31d52a2ce9e2802222233336b85844577693141105566012308c1819620a346abb9b68a74c4a5c27b8759a7cab95379a210444911165d9a2995ccccd55545d8040c269c8e1458d0252e996a0d064962e5daca2da1e8a2ca52784666644455898b3899a7113575557840102073121b56464056957a2819b3a634a8b72c893cab923aba211c449111e959a5aaadce4cd555459d804200a4c8e1459500d3286dd8aa26256dc968d29a5e2f1cad2884711244479856969a53333555516901030328236519b4084ca1976ba8279652bb897a65b74872a49e120201d12001d11001d10801d0999999112bbbaa222dc3cc8cb22913e5009825b0c4811e06123bbae34dd5d1c320dad4c52c0b63244ad20901008890008888008884008848ac88cce9955565171da8d10501599a22005cc0c849218a02cd1a9669945ef2532aaf25e071eea6e5e16a048080144800144400144200142924449455552769322366652a1a08886013504817ab8440a52668c72319ab9728b46abc19b37ab2379a0140200c4911111999c232a23acc1a2b830091823c40d0b1051a5dc64ab3de22c93b4ad5a8c3cc9bd2490a010042488848cccd15555115a8d06414405cc08598a628824d2ed6291659ede12ae1e6da5ea30e9d250500801124444466668aaaa88ad062cd4a02060d432ed16552610ea2e8b2d14568f52ed9753708730b24249e6e5d8e9113168e5545548cc4ce1a220889c050119e814e60914161adf06a2670edd84e1aadeaca72b09aeb048080744800744400744200743776c8f07554f30e444422220a8172438c8b0420a1507828b24ccf47227128ea930ec6f14c72824040222400222200222100221625763451114b5966a5b33a334220290873c01b322419b17a64b598378aa4875c859a6bc49719812020051200051100051080050c264ab0e5ab43d49111088881aa02415ae39c908302d509a2c3db4ab0c1dba11a61cb3bb54c4b092491222449c599112b3332aaaa919989a5c8d200b03cc38a9a52601302d655bc4cc1d923e34d589c653c5b495508ccc88b150e70ed2346aaaaa90e02040462e52acf680ad56918d66b66824f53114632f687352c2089a24ab33b51ad3b1aaaaa0ca008101b411428a5a02dd4d31cc38bde11adba4b3d45e39cc4b0822688ecacece66ec6aaaa82802040712450a2968077534cf1362ecb152cf446b7498c71324240403a24003a22003a21003a11000111543b58566a12222b6940c579a284b3932407071b677a421c594b06453a8539a86856c19a12020111200111100111080110911122243ab41b2da9a08b3bcbbd4400820530990b9454a02dcab0da143e54bac61dae49b1a3564e090100289000288800288400285955511269d9992e88cc4c1c615544050c0dca08e154251ab29d26e89a71ee2e6305ea0ae58ad2684924924915289999dbe211153a2b84bac843333000d1b28a44b0903194c4e0bdd4262e3da9322bc5cda653c1de52050224444948c667748a156e0ca8c024e70d2a36c20e473969590d2a7508b6b350f92e94ad1853018889999a33c41631451a2acd494c808283b210ac8b2985d5cbd23142db3c643924d5c6251639cd06222666690ce50c512e68ab4eeee020a0b4844ae356612d931884cb56316f352d0964f2d99673024000022224ca8cc57993424666af2e7630a49206e0ae2c956f3446b8910d72408b1734c855135301b39999a2c43232bc9a2d008102a4130d3c5183dcc38a34294ca8da5495390a5cb2c306226666930eaeaf10c6caa0204112c548a32861052ed68ae558f2369578f4d156cb11018c8c4b254b19ab222aaa23a34b00981409392a0b281a02d32539c0c1bcdc4b55bcb3d59542cb0c2230e708868ad30930f466646d7604a0a84f23463740d8168d65348f966d32f0b4d86512e9433444341998aabbaa4ba49111a29d43403010518a091c41185dcae30a53acbca565b59433a8ca4d2cd000004664a8d0d3978222f0a6ccce375064928260d46ce0ef4a5097264b3960a97350c2b38412c240403a24003a22003a21003a169996666cba53cb58280817414459701303c47220499596c85c14ab378bc2a41a27b875b1a268a9c1202011120011110011108011090d09ccbdad3911231a605a212ac2d3500c842b9b3a28d05c924ab65a49d460b10d341e1bc5e36395009010028900028880028840028495508889e250e20d25c84460e66ed6c04181a9cd0656e94826e5a5ce1329631aad870f128dd5f0a784c08000252504800025250880002525108000252442222444490cec930a8acea466667957402060c8e6b423864172b2f0972d94d3098f6b0d34f88f14b6b4554111109998c42c2cb542b1a222039184258a394851ce2a4528b3c1cb8cd5ae355965ab8b54314b042224444874f28f2cec8d08b6a020a09306ac231440c5555692ea712e6d4916d6e6b8f172f253020888a122493c1999c532aaaac94b4809a994b82d48aa1a00134e53c5bc15635a43b5e5645bd35315004222244448f0d4c916ab4e4666733330020608ce86b22b64198b4d89714eb2ec718f189574d0af3725482520800024844448889d21969552da248cccea0040c0d1dcd605b082d726d9d3226b212da5d6619eada53128a785155233348aba4a692631770103021b427659830ba7c871652349876456a9482b8765988e155148c89926a19e9a0c986004080c650edd6508296b1ed86610c49194e1e6dd6ade2a1a384948200009490888891114c23ba52e35b2291998181023c59b48c49030dd25ce43d2bac3524e2a5643339cadacd0cccca84e706867154a900204082a636ed2f416d5944f12b691262e84a9164b3350d31030b3121139c55aa423b8c500a1018b985ab312b562d39e45c940ab239e449a5cd43dacc60aaea822232f0913329462ccc8040210f734c4aec2192595168e708e6556a719695684a6c724108891111a3b223cc54412aa8082821b21ac8da9043dd359cbd643a0cae4bc355d33d9cc48042224444e6c928f2c68c4aaa020a0630e6b230a416958c953076f4e6d2916d4b130f4c972010a891111ab521a31d2cb11ab00a4049dd3cb886124c355d1cac638b29a53e6353acc0b5a490a6444aaa70988c914cf4cecd822254804a0270e6d2248209219654778f12d14a82e8d73579350f14744243466b48b92824538a2a97777a1118640150527937c16860790a29ab3c24623986abc1b94b8c453ca3a40044454da1d19291a214e21d8cd4c0424ae9c92e4c70122a330a19d66959eacd092d4e58b1d6a60433334446965289289b68ab2555597403010426127533540c6a69c82b71aa19876b2bc9a78578b415a212020111200111100111080110a21111222287644656a59ba233336758c70103074b435811c820baa7c8469b5a7983c96578bb4c5a9a92a600000044449963322ac96c4911dce4c069195710dc1a46926628acd591d90aea94e09e18aedc26048080184400044400144200142944200009442222444490ecb890ad38e466670b50020608cf26b422c641572f08b7395730c98eae9798d2af69454400000109990c365dde290aab424a01d130bcaa3039dcc9c13a28dc60a931d4152a350c3d384a042222444490ed6c8b8d724666b2a020608cf086b22f041952d49916ea70d4b6e8796d0f35945300000008889943ad5329c38992cbc4a00d459322a58498d41cbb1a95e546122bdb4612bb65d304c09412000094942200009484445a61e21e2e9a9b08888e1115125ec040c0d490904640b1a9e5b28ed5726ad9d2a1ee719e716cd529051112689b97869a1a33330444405730b52423410b686c9a7581c25869a27b6ba72898341a49404444e2688889cd99511ddc954d540580a0d021d4649c1d528e31a6eb2ce552325a292da50eb2603331bc727a126a95692a555163b0380471904a53b890bc6ab4872128671597a28632156475296000031e4d0c90d9ab09a884444d2ed416160a45c84016a5e4ded25ab1b1cd20ae1ac68c9e521066811116274596296743333a49876b01505327023a113c0ca48657b296b29a478876a4b9b84b8996120201112001111001110801108888a22255bad44331999ab4aa3d008183aa111b08a03625e2d3c4943dc9acb43dd5415ce4494c0901003088000888002884002855c45626c8888dd16151124e658598048095e0e124580a926e54c519f061cd6ea9ad1eeb20e9a668492492492490422911424b1b359d24e11999b3b80a9323c89b85d4134864ce458a2d21ab930a52c5c28d5be3c4e04ccc444a688a7148c652f5402ce0a33634ca0e4b174926b148f64c730f92878372707171c1489113429a2451ac052980a0218abb549031245bc0db439ae454ab15bc9ba8b4d49d4504cc444e726a93566b40e7402a0862f034cc0c512596963306b574eac52768f134e90a518253a4ba4bc442a54a8889b333300a191c9280b035c3cb13cd29a5d0be5943a9654c5e52a9a4a12aa72490578ce68894804cce90f00260eac422d0a172cb698f1584cb6752f443073366495951301888c15d1241c9a2246033332a2ab80984ad138b288259b52616559c3cb512c14b9dba51644aa4d0caec4ed0e866668885213330831002606ac42f30b58068488cf034578b792ed6f4b85937594b3022151333758222297a45707c8046660193651842a610632934b5a7b849c17b58ac5a8b4b8ca7699a19990ce255148e611dcde40480915c5869a00e9c2f1e60c516926158ee609d16a5ae184111445797a38886869355551a401020736223514b405b8a4597631796346ba927a93b8678c9610889151965e5aee5ecccce06196a4040c15a848e0a4d0212e465b15ea150ead669d2a186df1ca68411144956a738886987635555718a0102074622351a540c4857c9a362bb71963a9379638bac859a1044512194de4de69a1cd5556450040810d888d452d015a971e0e68ac5eda11da62eaa1cea625848080744800744400744200742a155512e5e6a220ed998cc4c1d855c05081c6488c1657121b26f2a1cdcea5159eca68690ef2192681b90111b7c22225c6414425839032a56879480371284a4ba065657401a790b66754b518c1202011120011110011108011093089112ca2222b64b3199a183bab0d009181ac3c1b8d051235c0dab44d6495d5cd4634a2e3de524f0901002890002888002884002854446155b1088890ce981ccc9e21146406809e1a58e0502d4a919f22d4ea44ef15f25ce6eb192e9e78 []
private def s5 : State := ⟨[2114,1344,800,6176,225,31],(readVec13 [0x9084822409202900c602221108882440a20309084442121050508244111900c106043011802a805082821408a014c02441210904,0x3081820c08602300924091048424110c08504242110a4051028414109404902440c80620308182a405042811404a015006501240,0x680]),(selectMasks 0x1fcfc843fffdfe5e8f80 initialPairs)⟩
private def t5 := readTree 3 0x805803 []
private def s4 : State := ⟨[2114,1344,800,6176,225,31],(readVec13 [0x9014806301110884441220510184842221090828284122088c806083021808c015402841410a04500a6012209084822405120888,0x3011804920488242120886042821210885202881420a084a024812206403101840c15202821408a02500a8032809204842411204,0x3401840c10604]),(selectMasks 0x1fcfc843fffdfe5e8f80 initialPairs)⟩
private def t4 := readTree 281 0x22200022100491400d28200028100491498100018080248a50480010440124528440008420092294420004410049149290400090200922924a8100028080248a2320a1999d29291294b2c3b4980e182145b82505195952d8d4ac3b0c6323dccb928b64338e4dacc500888c8666a4c4a44eaecf3003061242f408a146564e522b74d18d70a2f52b19268ec29147532824a22199b2911294bac33c80a18190bc022851959593ab0a455d8abd344cc5a8bb5364b9c54a04eee2666714ac4444cb2a90e02e60849700f80c65252c33174ac9234ac916d4a83178b836f353038aba11111999cc5233ac4aca00b902404b63e193919d0c4a5b2da8c353a34ad0e5c0d32c59a5cd06666665844c88eaaaaf6c84230f6026411482a06a124b0948d18f73254f78d10f22d596cf229596d404c9999111232ab2a32d3da12355008103a8d0d1c9c1065e2ada31d43c4b28ba523c5c9e5c324bc5cf0aaaaa4444692e868e754d725103002a4108d140a60e490937366394ecf2862d742734f6d0eb394d74010888911123ca9999b42aa3c0235a80981a13dc5088311c95be3a35acc4ab45265c64a33ad52ce43551092904000902009228848888cccd1152161a550615e0048c2152182880e0ed2dc6728998656af1e6d505daa9dae7329e70633333222244876566a157501620583459b30264c7a918b5ba1567899187c4ab87149a2ba92088888cccd91d5159219160040c1d1c6464a8c0aead59066a2991e562e1d6d8b15aa24e2a4022222333356476456485648010309b719172a302bac45618a9b564a978a649c58b74b238a92044445a4a6211dd20dd27151c1440ca28829842622624f1d1a88dd50b2daf115c98d9cd6eae504948200009444444a55523783233828a8c6661638014509326b9040753ca8c5c21ba797a3218cb17a9b61867bab97a60ccccc8889ea5569159a20916004081d1c61a0e6c820e6d28565a1e695d0c65aad296c519b1e58333332222759a54a546688245801020747186839b20839b4a159687b95417a6196ab4a5c36c798099d8488891e54ccce569520221404c0d08522a18188e4ab28525d72e71ed9169671ee1d46a1ae684a41000240802489111111b19aabe222249ae3c00b4ca38090231acc3e1029a5dd28bdb654c45b0d39cd0bab465e5cd654530666664444eb34a90aed5448b00204128e30d672e414756942b2d0ec2af699112b6874d095932c000000888aa1b9ac51b25e40aa1c900d2b95c1484b0d663cb629a5c555a29bb43d192c233e25b4d0844442888ceb32cf2d19706666aaaab52c0406028270b444680a99556d238f118ed3742cb0e68d2f156e3758208889222433abc33c34d61999aaaaab3d808181a11cad08da02a655643b495e1343d5ccc3b5e512cc2415d610880008880028840026528840001292520800024cccccc88a561d5111196dd6085998004c80b21926cd02891b15e05af2a686165ef25c695ae5c6296a290036a32222455557456a7424770102968317bc358320ab5a945168778c943416b789a834b6c99600444400010d5950d6db22c10de4b1e901a9ca064640ee660d1499e898d16ae1d4922d8dc561a600111100004356943564b63804362172a309c828112a09c795c467b8ab934675865a43ca6598b79a08888494da14da51112154c51999804ac2e1e51c28821326a5606cde04d5ea70da572304c9eae9e7022222233374885544459a9634960116012303475911b20834cc886457ab9ca9b675ba196a5867b6c7a211309391999aa55a2a232bb49ae603480b981240e4cc1051a5e210ab43d4d58a933c355ace5bc35c550042222444486ae6888b46f2486020c064caf51631441793728b06f52c74eb70eb1536f2d8d242824000822009229422000421004914a2100022080248a444e456cb552e6aa9084b30b10c8228202406f410304ed960b92974d18746d3896e72ae24d17472a98974c0888c9321999a2232913baa00981aa013b08c19025d142b5e4b594e2d42e344d5bda3c4d549000000e6a8ca86ca84645622222325158ec20424133128aed1478e86a516cd8a86f574c6b68b0f34109115ab249b9c23a943abbb330b300901acd23b5901dd4318dcaa6543a8b124c4be59ca50c65c2cf05424490acb466b49164eeaecccc2c024078b28ed040792f7428b3166691436590ea2c492d6f57933c2221a328c9113bbab3b2dd08888c9a01b812c0450b221083e49b562dc1cac3655d8cd315c1bd493ad0000000f6788648650f0f0c422222688acb4b163242c08a013864e8d57319264f5794c536e74e2549140422000222000a210009952ee4f26aa8888ab4d92c2cc66266ae202808e504c78ea098aae331457834770d2534c771185735375440000038e6190b1963db252992ca452d14b8a2a00364bb5c1a5095b091bc2a90b599bc5d5c4909412000094942200009494420000949111412a3ad41c99bad44b3e33331a22a00b81920b23116581d0650d2be45cde228cc1c55b494c0aba54dd408888666eb2a44b36cf5664b00206084c30e8930618d54542b2d0f56b02f2cf6b469316596d282cb09113a3a1aadb421bb152580c90229bd04c0412ce53ab658a1c0d2359bab463951d8d3644b0444448b49306666c92ecccaa8a2a02406e832cb04c06156f28c31755728eb19134e4d70394a78f38111112a42cd1999b2abdc02b39cc24c80901a30884b964a1ddae4528cbb244e53b526314355ac3bdd51044444a94b946666caaf360b0cc68828802e073824c9040c8714b334ac2f17178352ed596994eb716f348111112222bb1a99b2c3b52299e330e6009203a8c1e010421cd43de2d0bcc0d42db64cb9525b4dd3cdd106cccceae8a666aaa910eb0848884d4046032a42090d812716b442f7295148e712d374e34a2f7931540200000b73b4311143767c5836222225b951a183c462609921c09957b486aca583b76470b27354a6ca8a21c888951a61a24d99964ccda054041011849cf28adc2a5ad3260569e9e0712d6e14d8f2ae965000000b8b7c3243277c6b7211111838959a48b3a21508194c0914c5327a63a7258645706b2c613c68a01120011110011108010ca48d1110ccdd9548895d9e64c94a86aa90072018c60a81102cca6dc6a16db255a71e99d710dd7062ee5a880000022ab7511116758bcc61525930a18234385409721b995b64aca73658a708b27a24656489611b109199b2aaa3bae4cc9ba382880d4011cb13859431bccad8b2d1424520e3e5a1e20b55cc54b06222450b3066668acb60b00260e508c240c2924773574a92d0ef314a8af4530e94cd102000007bc8b3222238793c9a234540a21b678545068125939a8347613b1c96b8130946a71a794084450e12548889d16961004818e1d64c145c0c966ee91ce619a6129c52da8d5aeaa1884400044400144200132944200009333a352957c4444657b69056664212270180475136293a0c247bb9b5618ca1a75cb89c862ba839cc87a4111111954a88cccd498a5e5dce858055c22c521e810294ca4a5ed45b21a8ade6172ef06a588da602228253354a4944756783547019a01b30941627a620a34c5a135796a8c84917b6b58268b789c9813020003010049150480010440124528440008420092294420004410049149000002192a193caa43dc888888cdb45300d1a60b382d2814c9aa5943e311ae3c5c3921de2a3934c641d20b34e44446666c910f2849288034412a029156c46766e2ad175397282eacac3192f6c8af0e728088891113332ad4baa4999998081835c11b88b1523b654dc3aa3a4562dcae54a5c3d2a4e424a0222226666a8ab50e44444a8aeca1264094024ca2766a8f39714d5290cf97374f88d190d34f0f73410911199ac235a2bc92bb8bbb32b300c981dc23d3101d15b5e420cd2c38ab14a0e3dc555cc261cd4f000000864c86510977902222250ec52b8342d282a400d9372a49076cef06a548c684cb0f514f74e73c08888992193b39b63b800042295231ca8dd590582d0ca0c4ca41be3156512b41a1bb4201b12d43c650064667043242cd9356c888a2232250c080e052ae8e26717574572d94eb0c54b3877432d8b0c8378b140422000222000a21000994a2100004a1999a13ca2e2ad1c563208c2bbbb0099022810db9db3d42c92289bb6315245cc60cadd4b65c454cf02666645448ef0ac76ac2ccb320264095048d32604f4f0e2ac72836d30ab4916d50e2b6eb7240999991392454aa1adb0b32cb8099034c1232c9815e5438ab1ca56420abd8bb422cdd3bdd49094120000949422000093693ba5ca58652888044442122220156301847b97142360b890215ca268953a6b9c7a5c43b359ac678ba60948911961d9a1d8ccd1e061658040c152448e0a5311a16d9c62a5d6e8d329cecaa45adedf2504444716716ba79ba839511a1122203080865b491422967c83765cba3c1a785991c2763ca55a2981c94911d95a6a698ccd1a511454040c0de048d0952dee6e9da72086da69d62298cad452aa32504480044440044420043222224446a88b498a00010b7832ccf345186d260e2c24e0f2a71748d6b4900461743692a708d930422000222000a210009946466242e4ed3354c88888c302646112804e0ca82676354e4b0d9374f6530b8ce387138ad74b7300c19911243aa1abb0b32bb80990344a92339813dbc38ab1ca55c20a9cb4a54d42cd644098100004a4a0900004a4a1100004a4a2100004a49482000093a333222857b545485b6c70116164701304651197320a24cbc5c7a63b898b7596a45b893a982a7cac9a411d908888cd554d5a1e8a2220058810e860514248eaa0e6dd51b2966e1f0ee5d91db06e6ea650933322226484454a75a6267550102034615c393820bb848964175a7b1a8569483a97ac65ab7961201110000326563c83b82c0324184a205b741149065c7957329b8a96238a57a6729c65937b8940d54d08de6188e210a5c04c18951c6d62a01a423245e8d2c99e4688d2d5d92245d6a1876953269843485532601304271210a908746acc7968a5326a95137448b267b895b841111128888d4cd5e54dd5dda22060040829d8de6120810ccb2946da7055e9a6e8632d2e0565a5aa700000011113675a8b5c7661222299a7694b1a85332490521b6029463ab758a6c872874cb0754c3ac86a212000001111327623a634cc132449c7895b1a274645c09812c0697c3584ba8a2356747b8056a378a8ba008ccc8889d269152595c951804201498c5a0e4c829ead68525a1e9d2456da631691ce31e382111222243755435a74724350106042917981ab207c8aba458639653a9478786c853a9b69011111166654998ccc9dd9e16220d99d80680e244a01900a4de7187166aca2d49c5ab12972cc569f1ea884711244475a6696aab7393355551670108024323851654034ca1b762a8965a934895b72a6978bc2ba01199991125562a0ea326c5c4d55d561e804081d0486d59990152560e6b1cade8a066ce8d9260eaf30ee9041712444679596967a53393555571101080463238511b403acaba69782c8c769ab269257b5ab342ba01120011110011108010c9088c91112c3a52b523c391999b3b3cd8d0081829221b388ce103dd44ad5a63542b1e63ac35d2465cace54108800088800288400265288400012726664458ecab3092aaeee488280cacce03040522696c740c48f4b78f26b1534ca31794d6839715390f4c11111199ac3dada22c34b840b529c80902318bd84c9541a345e3c28dd22bb64d514b0a9c3ca33cd04c4446666a8aa8a92b0d06c3412b002460c828f510412690eb94d22e562e8b2d15654d35716f9342504800025a0a28e5d112d71ae945554ccc4ce1da2088a40501189c14e2091424dc5ae722866d59eb2a4ef1a5c86aef2ab8448004444004442004334a790e26ccd4e3304444022206a80b256ed09042aa0d4806b14f7286f6258c32796873194f3930422000222000a2100099644453882a23546c5737788898511501402a3196784102c78ab56943cc235769bba7291cb362ab9c1249249249225452226641991347bb233336616080a0527136595320b4c6bc9184a783572ba81c957486a1c7b9c1250889694d4dda9e0a4e005c810e18611424969a96864d1ae11c6c8cc65d51ee1b2da2829622275634458357808560140472137899062482babc1563a718b562c5a73836a19bb8c00002aed498d04d9464488889e6e115a4dc480ad01dda14e6852185680c81a29186a0ea16401060222a7c11137653299518bac89624ba4379b007218838ca946547962037150ba650345bc9608888d95dd511160e9c221625d85c0681194c4a1ca601332ddb2944e6e2cd91ae8a4d465e2e6a60422244465556359723019987577701208641369720a482ac51865973a4956bc7923cba1383ab9808889195294ccd5e6641ddce95a8064218d051e882d8e4a4c691722d99ca92e2870c945e2e6258411344596a76633876355554190102036822851c5403a6995b7434ab98717562b9678bab399422089111d960e5554ccd4d859861c0410225c48d8ad9016b2471e5a8ad690e18a6ea569cf12ae600000a856c34135abb991222226c379b84659351207724b0778c536a14c5168060a14c138aab6981044d119d619d8dd59cd555650404080da88a1472501eb266d9ce0a91ab2605d6e0d6e12ce650448007444007442007330229110b66444acf480cf26746a2aa02404d6f49262a13058aa7972ce330f6cd67528e7497308d38224002222002221002194aaab1106884448f32c12cf472668220240578e2a06a295053092c796e94d16ed6794af834d3157382499932cd2a2229d303bb82c009bc3210c93d1849255e0c4ad9d332c15d0b1a28bc35c4608900028880028840026550cd9559e888920d1242061dddd916c4048099ea661cec214922d45928ee4c5ab15e2cc6af252b1a80 []
private def s3 : State := ⟨[2180,2114,1344,800,6176,225,31],(readVec13 [0xa085022809402a00ca0248121090448124052018c04442211104881440612108884141420910446083021802a105042805220908,0x1a00c206083021808c024902441208860428212108852028814109404902440c80620305480]),(selectMasks 0x1fcbc843fffd765e8f80 initialPairs)⟩
private def t3 := readTree 514 0x92100004a4a08000252604000129412000094a1100004a49442000094911111129d29b3a223adb5c4a888da41c4009021b8c43160c8240639ca8d33c3e1acdb55359ca354ae5da653d709322688904444a4b74f68cc26020c0c70caf2532810f64a305946f794a2f07438a92e76b847493418888a14a2d4199aa44163a2bc0098312938308cd49d84e4ba2c351342a513ce5421ddc3ae3259ce0444444a92b4d8666eb2b762f091110024068f5610c510619894a32cf1834ae8d26d2348c36b2f26f49481111112a22cb5999badb402c0c1ca4cb00901b3bc54c15821cd6624a8d33c0cadc56358a18dd2c3d9bb2540444444a8ea96e666eb2d920ac2c7091100240690ed50c57607359892a34cf12e8a397572c62f6b4d8734954199999b2da2d41212a2b50088bccc24b009815428ccd9885965ac46254b3d932a3d44e53a3160bb513b4540444444c8ea94e666eb2d752a222709110024068ae390c43207019694a32cf0ce8b97537528c78f6b4c71554210911223ab433b54ac9999ab2aa888b808585c11ca9909201a62dd3b2e44b0d41a534a3e643b4d3a5465409088849121ed5d9da694cccd5595645c050c0e08e540a09316ad6461eaf1869dae631da712869a6daa12985255552323664437b69231996901504287a899a5b0490b6b723165861372a8b41c3a7a1843789820880104a492491111111a9b2c55222dd348088ba4b009023398cb0959c02665cdb2bd4242b8b4d45ac9ad44dbe239c5100222200068cb66c88c206cf242f474a5052391216b134e6a48d1686cf56c86e0a3168af41241a888999abcb2224332b82d300a01294954489d81a43cdbac0b5133dd2c3db261c354bd9a64a00000006aa708f948ca4444ca7122175168e430412b533746c90eaf026c428ac754e628d86ceb30110911199a2aaaa22dc39b3323c3808185494b3bb115183628a2e33e0d45b64589d0cc63da9d4a4e04424446668aaaa88b511468cceb0e02060ec52d0f6458610cb428ad36f432f6cf470331957675893c111111199a2abaa22c541b33208c8091833bab5081081a35ac5a2bd4e48b45d55c61cbd4c49c3a4e04424446668aaaa88aed4e68cd32f402061304acf2c4566158b148a2d6f63138d92e8743158f67573c3040033020033004032840032820032804032440032420032404034942281244a55533667601303728576a5229036651ac894ab917618b4a7b91a8264c758812844000129288400012922222225335a67444756ca85a184360120467980682b3034acb3a5196787ba51c896a831795bcc49b7a2088888ccd519a952595cd51c048c15206840b240e1eda5d51ab21ad26169e5c6a0ae6cdd92480111100043766956437804362152a3b9c8281102098797946538aba3467587340a6594b45b940444446529d1dd5daa4888a25200c49a0940820c5e9c1cee6b1519a924e2d62d2acd15a5d17266022222233a495554456683716081801230374578892a0348c59c4516ba196b87ba981ab796a56749c0888848ccd515515195e0e918295c060c1da49b1e4900d2b16ae585e306915a2dde2eac65b0e2d67022222253957b94447563ac5a14388012043767a0862b0c48cb3a519678bc75139689c319b5ac46a9e182000981000980200942000941000940200922000921000920200a49111111c1b4a2aa3b4009029bb2389b16502ccd8c9a3b544339dac8a54a50c3aa545c41408000c08002c01003208000a08002a010031080009080029010032485c8890d0e5954d22005416da9e29a0890161324905a8dec4dea58a6ce1a468e6e9e20492492492111122c5a999add6534b4acbbb3b8b900981a40cbc95b901e065353a8dcc65c51225d2b6428cb3d2e42540000010e96c442d0aa926b4488829271456c2f286016e5812990d42ad06ae076a34eac3085458ed38111112a2b2199a3c4303ba39b328b00c81ad093b592049bde5562c8c25bdd42b45c9c20cb3e1c52cf0aa444ad148a668ee52c0e8e6ccc2c02406a82aed056166f6f99508252757304b530d2830cf073493c0000025a3b0910c363551d120a2249cd13a8c521803c9604adb20bc292c1b581bb0d432d8b143ace000000cacea2226ed69914882a6aa525343064e8a80112361374ac70e98ce69618ec5436a4d462713c2333339cba22bab48bc19999b0aa80a01452941cb2d82182d09d44e53b5e40cc3a5db8d494bd924e08ccc70f14e894ae76aaa6e2e27310c028047224a30d1408a1972514e778b90d7442874f3784cb36940552aabbc4262312a8a2309998c3d00a81db1121c2d60628340cba31c143dcd23d94e564a1cbb594e089111198ced4899dd1c2568c444d1256d005820e9c80612c6189ecec56b2718ee5671d9496eb261d6a4a9882200760080750800750400750080748800748400748080782a3104a94ea926e802a0c8464734f1140cf9928270c3248f0d462b2f6a48d652fc222222874b755563b4403966011140b7a7301585b6126172720854ac3c46ba79b9c69b3c4a87ca9348a93a82088016088011802011420011410011402011220011210011202012483333252ca299a300b39390a1c5430182b1d12b8ca5c1439bae0c24da92a1cd3f08a22a196e6b0895e6a4045cf0cce11999200540f1d084da1ae00a5650ef09a9e4569f32c4ee91d6289e72a06008015080015040015008014880014840014808017246c4488d0aa68cc802a0ace246e345060ad352486314f48f304d7270e92c93150025048000252844000129251080002524884444888da1d21920ee4c8d1129ddc04142dd51e444a882e72328d215a54da272aee4d94a1db0e9ad29089493335a56652a46523776019305421709ac03878c5481ab62c21a49568b832c6b1245749211999112254d624dd6191de8058814c85c1a50129a3148624d6e9684ee0a729c52ce89cede48238bb22236554445776a7039110120463761ab5b0246875793518ba9168a53b4ac829ac9378298155554e92e326259110444488888c051d8dc80485552e001dae24f29ae2729ce728eda9da3254d27048000032ab2edc8851d9daa0508cce5668ad0d44d402e4a025e2b12dc5859ce11d5b2a3104d89a067041114448653523895847501070532367b119406289a68395b2962b7a859264387bba48a14444511266099d6291a11e18068c1c8d4b004411666a5d6a098ee2dcc9ae11d94da6a0924048844448894de4d14e65d3090d1999804202a19519c468826e66714dee2a14f291eded09e14f1b28a780000111325453432c9a13276ab8589496100715a077863a2b49542369a852914320b818c104445111ca269d621a5a11558040c1c8dc96446d022a28d9e8a72e6adf18ca1951a568f12484c24cc88914b6666e4f5932ea7031002c80a465300d0086f4f99702b4c4e344cb728b4327730f6b33c20888a422d3932ac3cb422b300c18311b93008822c9d95bac5314ce5b942553cdaa4d1da4809290400012c24cc8890eb6666e4eb0e932b20e02c80a475212d788726f65502cb7978e430d50b46923518e4b3803bba22112929cc2c1a42c0082329190c53cba04511360cd2d9bcdb1d1ac6234d309ddc612332666a8a8d448ecb062d402060a84917738e6172e84e292d50c3144b96f46594430cb1c23bba224d294294b42bb33400a18291c8b03b0253be2ad89541c98d492dc5430a5959b5c70823034ea70e88eab0ab0e66666c3340280512c40743596876b2c4af1536e6d698316ec52e4ad59294020aaab53541a20c365d94199b1c95201283a1c8d992a08258564d30e42b965433c8bc355a1cc5e3ad00924989998aa9326cccd56ee0061d051114404c0f1d48129a5968ed5064a1f1a871d26226f289ee4a15b2a886616644475532223787797325850104053261a59669405b5b173c89aa813cbb742c38ba94a996189999112555ce0c9d5d04409d40590148ce0405a690ee56de49962b2a05ee6dcd21ea4b14a50621663335b5888427b7a37a79294010305246879a66530cb51c924ba69b1572ca7134b842a959814200194100194020192200192100192020198a8888aa33332a393a3b80c01a99213cb08d85363253ac1cc193d2c94521dc4a135d430a10008a08008a01008910008908008901008c50444512195dd589c8d4040c10c9d8e6845902f26ae1a5d4a194a6a14aa51e16d2e2184a1100004a4a2100004b3333199dcac4292245b9d0a03b93c80b182a1423db654983a3d4e0ac158c4d5ae12e155c10d62ca500c8ccc6674eb0aa4910e6300e4e03260a85482f4cc06b56ad72851942f125763257042e992b284ab08bcca9a21d11b3ac91222200dc03b4299200904d66234a98bc50e1b2c5bdbc9515b3db4a0ccccc4448eb16a6e90ae42234f2602c40a8708340c2057396b88e715330e96a74a3877274f113028400128200128040124400124200124040131000001123659352a224740b8659b6474013197a73b264a58832591619aa5328958086241000141000540200621000121000520200589888899a2223431142a808282c91baa58b09823a5bc3164d53395c64b6394d1b44d4309249249249248000004449d95b16ec9c49111225e4ec689690e401a0713125e098ed515f0980dae06994dea2860968033132224aa6575689247570192034687833c0279a9a1b45a687b91843c7255614a862b459008888cce11e929515cd91980418121c584a0e4c1ca29e62c5296d095a69d6e4d65896e4ea403666333a5494597467015190160242121763b0358a7b78a954b2459687b48a5389a17c38c920000009d8a11aadb044445ddcde4ec6914a04dc01e41653098ea15a152c0921b2958cade9952e60222223334665645399377578898801070651178822a309c367456982a5c4b4198bab54a7c649a39c088888ccd25959161a1c5dde616524040c25449ee49e8c33230611659ea6d9ceac519952a2ece292788227233345555456622316660959901230a714699250382bc51845a679ca7948c63a87b14c73ba89e0000008cc9d6195edac444460dcce52c685c8850c020e6c326a09d194d1d698316e09a116971a9e70000001113765a45763b122229983492b1a35652490071a30c98735c6b4a78c4036741a6547b818b9e10445911624a5de94cccd565461d0040c21888dd45250329e8d7192da06a5ee6a091ca6d5b29a0a70671a73a3c4a6481b8355822222467605909673152276106208c4c35b9a1b542a41c387a438bb489aa011c44911e9959aa94e4cd55546dd00420124c8e146d900e3286ddaa0a5a571c9da8ad16e4e9ca52704a8888aab24cecd4f3466666d2329914a80206124e46328ac8a17747302f98530d6ed518a2e5591751854c411003a80403a44003a42003a40403a95514b53222457736160176034842690b528a7c26a3198b7a359317965498a85c248412454444666f28c894aaaa630300d6f6ad2e024616c28396530068b92d2f5905764f188a274ed153946b294c11111199a4b2b22bb3d18b3cac480818328d23c4915984658ba2cb454ab9433d9e62a0d41d5cb0a0100c91000c90800c90100c8514889115dd9e6260d8c44040c0d5948c44909026de965d2284caa62d9259d629d229a288220058220045008044880044840044808046242444886f14aaccc2aa020808e646ace51280d57442af126f52a90c27352acd53070c23444433375666a687722222965791aba840102095132874a49307c61a7658b9456b8ca8cb51abc8c69b3a8140200522000521000520200509bbba19ac2ab34b88a300b901a2c10c839d1c2cad4134e5a4c23935589b0c4a9253430924908891aa1a1626656cd4cc1ddc5f3232b08064c10d84dcb0ad025adca128d62adcb1624692985d6d1669aa01111a2c64063b3bab222229536797845693c0215c74217596b58021a3893a044a03866485094160455988022880008888c5590e72584de0085ad5911d0c2ad446ca69d4e1ee8a815d6a62404894d5dea4c891110220d02aa804ac805e194d866294a81c91ead5b06e54c9a51f2ecc721b2124e68500808488008484008480808420d469110a8ca8a2ad20284ea62464b34160ed9114b3728772c24ee3668d4d87100280403a44003a42003a40403a106664a585854a7b4010234312621468c0768cab543a745679b12589a357b397c1499d3ba9310ab95884442322229aaa901b8213408c21ae03cc659b392a2dd4d93d48d35c8e4de534f0a01008910008908008901008841999216162951dd100588d0c4949d182c1dae062559e690e1684a465ea568e1f8480ccd1e2548aa120199a665e15454c0498ad7051a4d40c0a16ee9db12a0d25e46b31505e9d2a2668500802488002484002480802428cc68aaeeaed226ea02c4106248520d1496d2b6e30a7487114f342a72f8870afc280400a44000a42000a40400a1466349757756137016208352421068b4a999973564a876237b18514a5438a7a124924900001111baa23d661a88888cdddb59e54340c1d2c8d813c941813bb1d622cd325c822e339323cad29852068a86670eaee4f3530d2cc10e50034c0a8242d08ea61476f2d0eb659957284b2c76259129472c21a9a224bab94152db0b083bbb80c30298910b9e5203a5bdb4952c62c4d994ad4325c4d1ca4a064a466710aef0f2930c2ccc08e88026c0a4284c856a6151902d6ea9537592494b2e772f631553023ba321b41a2abab40ccc9a25180b81418a904ba4d43da9e4db522b449de410b550b2d91d5ca084452b26ea88b2f022266666eb140280cec30426544086126d72af519694cb5168f2ad1756f3302292b1b1dd2394d0cc99998a3a80c04228b949ab182503e0db44e512193dad593b254dbab64a091bb9199ab3153242588888244492d903d08492a30c391c9865b0acc55e43a54aca541b935aa1e34e0a010109100109080109010108415dd519999611d0450c05e8d4c4a4859c1821ed920868e61d22914a6ace50966e08500807488007484007480807420aeea8cccca92822803246a704e426e160d52c91432756e84b128b754308b6cfc1353c2ab1d3912ac550088a5a224ccb49b00a824b8d90a4c902952e1e35bc521e5c45659933c1e5b9ad21376f333488ea4af94102c6889518d266602a076d444097287254c9034a4f8c2b96e59026ce2b18f97442604000129412000094a1100004a494420000961111946943b22273aa8c0555752443440016525795a4114062c80ccb973a68ac43b89793a6b27b893ab87ac044ec48d88e19221999268911019554165c09e85154582a2dda2f0a4d22accb25326c8c4db2a6e1f2804422224448cf34aceb170e466668ee802060872c6a82324197150c99752b4ecb3196f744b2d4f1905401c44199b2a5223cb2bb032b80c8141298bdc501a423250b14abddb2c8bd10d2e523394dc7044250666aaaaceed57686828812d3202e6190a48d25206eab6b032d96f56434c9194f826d093794f4024a4100004a46eaac667512c888f34ace1517602804a507638b60690d522d4f2b644f122d96f829072c54f89300a221111c32acba318c3280a10429b853a51493dcb0d422998c4ab53e3409cdab1bd4c5062222666d490a8ca8c0caaa0260e85164b22206f168ed52b050d52496f4986d2f174d851c1bab199bc2b22442b383ab00a012949948d581a4645d33e0adcbc234d0add21c30cb924604222444c6b270cb068a4c70020e0737290e24e4156b548d366f0b470c936a2c5934ac891c1d28999b2c5a23cbabb032a00b812931c248d81a453e58b54ac1142c8bb54c5d61da34bc7084444882af0ced51146706aaaaeccc04060722276a4c480a94cf42d9136d928eb4f036970f3593574020888a23142c3433bd1999aaaabc22008181c911da8a0a02dd4ce343d954393654db539642cb253cd00924000002226e8cf46d8918244452b1128d2a17496264b00cf234453746a8ed18e90c54986e2ec6b959014800000088932c32133e209224c3c985d24529a1c00c8ab8cd3932e5a5b1923dabb10c15d3384a0000002224ecaac904b0424672ee926174d42ac68e0f22d19378546b084e79750c49634a84f1130244003242003240403195322255377698a667444110104093732411282506b763a549ba9148a96b85b6837a5898c1220011210011202010c80000090b2c345db40a211c98250d2baa1905c94bdcc20d1b2bdb0aa53298c14395d3846094220000949442000091222211147867548a7c8133335954b020307366359221b109caca4867b5847ac69b8ba1a64589794a008444488911115ad69e88cce260040c1cd194d60450832925a16df2adda4e25caf1ae695e9a5021111222444469765582333a65010308347935a11420bb4b786c59ac67589ab982667c58a694000000444ca18b309a0dc4c915616502ea2c5d91542646a26690cb1ade289d0d961146d8c9e9e60488002484002480802326222266cb2eaca8ec8e8b20204048e6491223461177124af74cca92e735714f0ac8d4718442000242000a40400993111133565565856774495010203476248911530845a27846cb89257ba6ab379ab43b98c1249248d111e5f24ccd998aed9c8a8444445952410c21e0948524580ec18725e14aad25f0a2f1e8d625729aace9861112927a464995580888aa37501903632428a11094b49a6c23a57b17c8b3b75426b875c569400003114ec444dd72559e6450d10a08229ae4ae5005a05e1ede94cb25158e42a8d58731094dc66041114598748829a7335555146401030736223514b60598945a7b6a719347b286a6892ab8ac9410889119665a5eeaccccec455d958040c29e048c49890212e5eda6b161d0ea56b2116186de9e6604411476547972693635555147401030436223514a80582a18796ba2a7b9389687b45a89b92941da1949109dde615a0cccd154719e5d10040c164848d59ed2832d0f2856225aceaae09b2486a2ee52804cccc4935632f505550b4aa228716936206cae2a464a0d610175999134648f238895192276f284e2d40244002242002240402190111486645b84555538017235362425310b076c66a8b749c915aa78924ba83b9a8212a2d4bc65491239dc0333108899a2a9a00b814b41c30aa88395b655c23ca923b5628dc9dd1e424dd50091000290800290100264c444d9d56161d9115c04081d188c91c604c26a6a595eca060da51e569528e62e004924924925244444888b70c7326b9148a6626ccccc2c4e020810a274ce584815798f8a7175316b8f531568e2d6ae748f13601111112a3aa33199bacb482c8c9c244400901a40bcd431501cde324a8d33c622db3dcd18bdae531e52520444444a94a9786668ab00cccc6a222e024072f68c22c4126d8b938a9174f0958f3573906f14d670eb441111112a4aa5b199bacb4d2d089c244400901a38b8c431581c06324a8d33c4a2e33b5ca51e3dacd1e5520888288b4ca450744f2a30f332d34d402806ac251336941121446d8f126a4ed562ea86d4778f84eb140210911223ab433b54ac9999ab2aa888b808585c211ca990a01a62dd3b2e448d1e534e3a643b4d4b543d2068aaab3130e4668f0e223444444e6602a0c6c883642a60641457128f8b4d0f5372f1569922d0f4d34024666666cd6aa4b0f0ea568888804c44b2ea12620d5028e486a0d18ab35684f52e39784d370e335796314d504120042404041152322255737668a99a44491760154073132497026587c7ba69483a4b819b5ab613a9a68b592208801d20201c891109141a9ab222bb98bc44009021b0b2bcc515024e2dc49bd49b52bd8b94a35c4a2d1b4709249214444611198533753a8a1222293999040206b35279844610ccaba935876872b75a681835ba7a56b1a00888888ccd65d19551159984464048c2619d184408d5263159e6eaaf20ee971e9231ee4e1ea500000001116854468c7812226bab9302a6a54723b905169c986425a837b357481a4538784716960000000444a1d54e1718848cddd1e502e9e95a0d1c4244f266f0951a0e0ae9d886950a1949a86600000001221857565277213398aa9403a6815b34ab09257294318cab6846b657412713a726c5960888848ccd2915911619cde641604048c2945926ee480d2711f2169a6e9e269a2cdf1449d8f2a6048080612a84424aa96ecef508f46c2d7202a605428552c058af176694cb912d56f0a732c28710878f24411002c1100224040219222222343478684461165950120565137095324a894b8b3a76c947b597b38681baa46c88e124e444446eb8d2a888ab6d542b5312724f9802808f14d4138580e84b6ec7037382d790734ae6a32d16b0c75024040189411116445557753793337568010202364238b91140aa57a3468927b8ab879875b96a49659012020084a0b333222aacbab9b40998ac4b80b1011a211b85b3a5462cc13db51c1cd5cd3d4a8de5cd42ca090100224888888d0e1dd9d298d9a062805015a0e55822c891ed1e94e459ec62a6d4551a4e2ae6b1e4049234b35c14e22242c62c08c391129115355399c00a01bb42895351826041358cd3cdabe564ba5ade0ca9bcd1dd80444446c756aaac98e12f98a222697568802c0a7302582e5680b9512d0926d4f8f4870b570ed30a873441a2224bcab999ada282b543888a24b4a4031846138950ca4c018d5bae5494b58e2dd1c3395ad5a961d1091111122d42999d2db83ab9a0a24444480901cd30b3a394031dc5cd2e138d2a5cc4a1d2d8bb59cb54f0901004251ddce199912d5d60d84e440540a4d05081a9ead1b1a6e1cca560ea324608d69c966e2048080112000017226a8a87542220e57503448d242e08ec3260b6750b2906c272aa4c872d0b0824924918888d3dd3e3199c32664d3ca111111143580982cb2449388c01e05132d44a3de3b2dcde251aa32bdc2c9d5000001194d6e42662cb18d68444445293470c8aa24e0f87212476c2f14b16cae28ea3674979501342a2a9c51a33cbbbdcdcdc2088b334b300d902a6128b02843dbdce5209c929b4d2413e451d1c21654f082302ae770e88b2f4b0ecccc63260280506ec40d43928d79526b14d4b306430ea932e556a76930208c0d3a9c3a23aac2ac399999b0cd00a0144bb101d0d521dadb12bc5e49dcb0c35a14b92b564a4e08a4ab4d4d268904d6222666c768802a0e87504272a808a146ed5179250c4eb752c56f63312ed3009999b2b3c64a08b4dd0224911114443ae01b0123cd0a1419830dd62ba6495c32bd55cb28e4bad5ba8d20866634ef596a882d0b0153244444aae6cb0068054d30324e660e9939794c32f0d564f714838a290ccb74c248915559ae26a08892324066cccccd69e00500da05c80e55958a6a2ac531e572611ee9ecdec52b218a80480803128222ced0f0c88a4aed266202a06e6c484074354979092aed52e5146ae522d12a51691024040109425227978a9449556113a3860150373164213b2704a6b8a79c5b685a4a19ca986b39728c1202004480000119232aaa3308a3153885c5214ac090819abbbd41235c9ca355c344d298cdd0440924921999a222bb5c343db91114902aaaa9c444180d1014b09429c1a02a533ae5b48e454be0bd5a4db0be33d4a5608222c88eb253114a6666ab2a2f0e02060ec84470a2c8189156e34d0ae775365890536ad96d5330208892243b2b54a9999aaaa8bb008181d4391ca8d204a4d0c5a94cbd3593b59422c25c21634a0ac848aa4ece54f533266666032368d588802b00d0e64722988a138f42c90d5972c336b544eb78f51654802ad2a2213c131cbca198983bbad55d2a80ca3411891e3ad2a065944bde33c353448a5d8d49e62594510845dde050d554526a5998994ccd44455c081818d091a4dc56027164ee9d2325eeae8868ae132d6a3280480801128222c88eaaaef0666f220304146ca847202294b6acf305544f71350f7068ca4d35082493b223c15c612db4b3019990d0888a442c2201b00e539280a423ab544e5d4a8cc36155e493aa91cdbbe5d308a4a6d2cf68e4f22e6666aca02810ca434406aa6934f9136e842d1734ce437173476c9180b90ab8cdb448aa5b03b419999a4cca201281e40b208194a2cda54c6193ad35d35ab8dc5133e43ce11233110a8366682204ceb4eb24cf08804606af6d420b329062984b572e98d4c34b70f6594d169343bbbaa2d25cb12dd80c31c2248b399d00a81e45491023c9a95ae0d1623c263495d23348c51bdacd0924924622226670ae88f69354c444444aa8cab930e0204192904ca23860c7553708b4eccb2f170f96c7496f1372758248000004449d959b209dc848cce66a4c2e9a1458d241059d5e6b0a0d6d21cad2ad95305d50aa22603766333794844895701a801302521a45ab603486bc1972658a964b7493c5b8197258614555088ee2a8e1a519c5dc04080e45cd1d96c8316f0a05951ce2e4d1a1c966a2d9262037853337b5244a265607950140452193196803488bc6b1a2598ab27c6b569732769a88104445116589a1d9dce0cd55551a4040c24e088e94450169dd96acd1e5aca9224ad98a1eae6ea604111144258a6867797383355559a6a010309342236511405b797cb69a825a3c489b266a827bc789c10444510a595a1a1dcdccd55562a4040c0e5888e14450152962899f26de60eea99ec92e51daa6605464255276728ccb9a733333019a4b654401830562723a04545cab73981bc76198ab19ca562a879c89a4149105554b299ddea320ccccc2a052d6551005cc30a988e411515daeac4ab25a226f1ae05e65862af1ca9849248222284f250e666f5148aaab253204026a64a916a1222087614553790ece54d170d390f8d494cf3810888911243b3aa3ab1199c428081841a3239ac0d10654ce23d35ab42dcd3ca9324ddd1470e2228468475533276d604680aaa03312ea54cf0ca20f379578474d0947788d648e28c718b24240401894111144569758359333566010202689423a711403bb753a649257a69a7367859aa848812020084a088ca232dbaca9b99b9ab40808101323a11c50ca01de4512dbcb29b4dc29b3c8d45d3460901002250604511a2956969cccd5e0040820c5908ddc65018ee2896de59a2aca6ad5d64d2a52204aaaeea5db1a95a1ddc88888d04444e95a8ccd004082a125486e8d01d3221b2ca65e316d59e4e9b16251ceea866665289277788b8473345a18578644010305342123a66450b8b592a368bca79c1b4b21a9c9ac9a1d555ce18d1e6ca202d11844615dd98816406850c8d055d8322e968d25ee4ab21a0908e5af2b2668 []
private def s2 : State := ⟨[2180,2114,1344,800,6176,225,31],(readVec13 [0xa0450128054019404902421208902480a4031808884422209102880c2421110828284122088c106043005420a08500a441210901,0x3401840c10604301180492048824110c08504242110a4051028212809204881900c4060a901410]),(selectMasks 0x1fcbc843fffd765e8f80 initialPairs)⟩
private def t2 := readTree 116 0x10034a0800025302000094a0900004a508800025251080002524444444a78a6d8888eb6d712a223690710024086ea350c59209018e72a34cf0f86b36d54d6728d92f577155411111199aa2aa2a4d4549b23300c1813abb481101b4acac8d2643ddb228d438c521c8b5d53c4b0433324446af6888b14eea02acc032c8e76ed4124048e7594c2b316762b06d950f78499662b11301111112a4ad36199bacadd8bc2444400901a3dd58431418662528cb3c60d2ba349b48d230dacbcbd500444444a92a94e666eb2d20a22c709110024068f6e310c4167159892a34cf028b5737528c78f6b2d2d5481111112a3aa5b999bacb6482b0b1c244400901a45bb5431581cd6624a8d33c4ba28e5d5cb18bdad364d530466666eb8ea88444c9293422364aa8aa02610f04c32a27404614934ed8970f6a92d958d2e57917316f480000004d61e5989badab0d89111139e2325243cc0a930392284e2d31dc8c61b8d91c2b54cd8e53d3c51082222488cf0aeced3126666aab2b14c020606a8472b42281699578cf145356ed3904d12548b0f6e574424911899991122aaaa22e345923333bbc3e600dd05491b3b81e0121b2c8a2b55c60dcc35460a10cc3de2d4d304424446668aaaa88b511468cceb0e02060ec852d0f658610cb428ad36f432f6cf47033195775934111111199a2abaa22c541b33208c8091833a3ab088101a35ac65abd4a5d30c4d4c61dbd4c4c3cc0a64444aa6eecd1533488922f1602a80e6c6492e050b138e274e9774c290c32b756c2753517282911192ab3b9bc3cd35a208b528082021b99208d94a8363dcb39a466540dcac4db51d42c4b4a09422000094a2100004a4444444a74b8ce888eac750b03086cc024086eb300d05616998e74a32cf1438ae772d427833156f374000888800193aacb2993c0192a0b251584e42408a04c3cbc9ab1455d11abb4391852b49db4800666662228b0cc8ac88ace524412025456275250039776a8d2f152ca914e50eb98ca90f0f52811111119ba4caaa22c539c43008b809181c222c50c901a5dccba2b5658dc3538d635ab4bd533cc0444424666a8ea8a8caf0748c14ae03060ec924d8f2406958b572c2f18348ad172f0b5632d9173018b33319aaacbaba340a20ac4b80b10122992385b39d462cc13db520c21cd5cd3d4a8de5d44a0a2a4aa2626cc887532270ccc5604a083072f12ceb408c6c5438b6f16474390e56f551888f328249249221119787bc222874b94676662333333cc018059a246361c50230a34578ab691769ba9b4825a8574cba9a608888951590ccd1e2181dd1cd994580640d69049dac824def2ab164612deea15a2e4e10659f22a6899222565a493347728607473666160120354a1576820b37b7ccb541283ab4829ac968419679859a000002cdf184885d6d622288c4cce5168a1c51e0d824c9826529c4ed899e16c2c552b1928696260461667397445758917833133665014028375283b6604a0531bac48978ba2a984cb57219aba9961044596166111d56695ddcccccee180500a594c9ce84410c1668962e5da5d2a2ad309a0ab2e6da685555576864a46299144613331770150376822439570890661b74238a8acb54982acbab43a97960dd45cce5591119aa1c29b2664654cc95c09011458a026dcd4d2daf24a986f061ea9632dc9865e322a8844442579158aaac771010eec888287532602a0a8ce64e905260b129430d96f2e92d946317782546d3544013331d5c1a949aa2a3bbc080b23aa109923d3048365dcd141b2c52bd2c8c140c9ce5c509251555669b747248bbb01743333385a901603a972203b5c867b995c142a78a84c658a6397c124b469e0e22215aa4cd5528519d1840540918dcc81f2214d1705ade4daa62ca855064ab2d2e62032222437a84369495556178a0105075313257a28607cb9b7614a39c46a8b9a8169449b8c1555561990d8da9c4c51054040821189c8d296201ed865cd28ad5a6e8e62e924de69e20492492492222223334b65645868b717777a85caa01030c54179a22930c38b1845967a4a5862c6ba496541b8b89a2000000994a0d6ae3044445dd0da52c699d4a051c1a43254ca12adb21cd410d58aa94cadc9da50222223334665645399377578898801070653117882a309c367456982a5c4b4198bab54a7c69a98088888ccd25959161a1c5dde616524040c255049ee4a8c32e30611659ea6d9ceac519952a2f22a688227233345555456622316660959901230a751469920382bc51845a679ca7948b63a87b14c7ca9a0000008cc9921d1adec444460d8ce56c685b08854c20e6c326a0995d0d5929c312e09e15291ea6041116445792988a53333559517801030764223851140c48a95763bb79a6879a2b4829b56a6b961084611095ea4e6a9ccd8d5555466004180991c8e5461015f2c70a6ada1710e5e8a11a8ede6a2e6847112447a65669a5383355551140108047632395114037cabc762a8968952b469ba25a7392b962664a5111e14a0e99cd04d8d5dde86e1540410249588ede65502b305e1acc609ce6d6b1198860eb2ae8849555559925c52051e269888a0e8ccddd1c0940e3188480d5c1866eaae70610dd6e105ee5a51b2aee2688542225546669aa7433371691010807853423962a506a614b365a2795179cb1894ba87c8c108949119995de160ccc6185c04241a90d48e58a901a986e1d672aa2c9061e6d6cd25f230468888666eaccd4d0ee444452cae839708020412a62651294860f8c34ecb1738ad7155136a35790f37441888b99ab2ab34ba2233c0808103a1a9924c88982a2c51364dbd33c14dc354521ad3c40923638a32ccc354875455152222224333144401090ab61752834a057bcac895662c78b864a97197b689baa608899729e66adddcccc4d145d194510040c0d8a108dca5301f226e19ab16495eea1066a2d62da6022226793733a444b08443185197859905601813752012a96344b7a2c689c8a83b67c576ba1ba99a155544c5cd1e9228111244465dca6240941adb0c8d055e42eb26e8d161856269c8530e09daa1a60 []
private def s1 : State := ⟨[2114,1344,800,6176,225,31],(readVec13 [0x900c602221108882440a20309084442121050508244111900c106043011802a805082821408a014c02441210904480a241110884,0x300924091048424110c08504242110a4051028414109404902440c80620308182a405042811404a0150065012409084822409202,0x6803081820c08602]),(selectMasks 0x1fcfc843fffdfe5e8f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1344,800,6176,225,31],(readVec13 [0x84141420910448213201820c086023009802a805202841410a045012805300910484241120490144822211088824282121088842,0x1420a084a024812209083201880c2060a901410a0450128054019404902421208902480a4031808884422209102880c242111084,0x3401840c10604301180492048824212088604282121088520288]),(selectMasks 0x1fcfe843fffdfe7f8f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h11 : Valid 7 0 s11 := checked (dict := table) (targets := []) dictProof t11 s11 (by decide +kernel) (knownNil 7 0)
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 7 0)
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := [s10,s11]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownCons h11 (knownNil 7 0)))
  clear h10 h11
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := []) dictProof t8 s8 (by decide +kernel) (knownNil 7 0)
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 7 0))
  clear h8
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 7 0)
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := [s6,s7]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownCons h7 (knownNil 7 0)))
  clear h6 h7
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 7 0))
  clear h5
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 7 0)
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s4]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h4 (knownNil 7 0)))
  clear h2 h4
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s9]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h9 (knownNil 7 0)))
  clear h1 h9
  exact h0
end SupportCertW13_H222d4

open SupportCertW13_H222d4 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222d4 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222d4.solveLeaf _ initialCheck_H222d4 SupportCertW13_H222d4.v0 L hsize hlin hL3 hhas
