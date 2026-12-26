import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1` (`n = 13`, 1x5+1x4+3disjU+{5,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H221d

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

end E19MaskW13_H221d

namespace SupportCertW13_H221d
open E19MaskW13_H221d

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 6176 then 38 else if m == 1792 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6176 || a == 1792 || decide (rank a < rank 1792)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6176) (hne : a ≠ 1792) :
    rank a < rank 1792 := by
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
  (s.fixed == [1792, 6176, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1792) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 6176 || a == 1792 ||
        !(compatible 31 a) || !(compatible 225 a) || !(compatible 6176 a) || !(compatible 1792 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 6176 p) || !(compatible 1792 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧ Disjoint b₄ b₁ ∧ (b₄ ∩ b₂).Nonempty ∧ Disjoint b₄ t ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, b₄, hb₄L, hb₁5, hb₂4, ht3, hb₄3, hb12, hdt1, hdt2, hd41, h42, hd4t, hother3⟩ := hhas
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
  obtain ⟨v, hv⟩ := h42
  have hv4 : v ∈ b₄ := (mem_inter.mp hv).1; have hv2 : v ∈ b₂ := (mem_inter.mp hv).2
  have hb42_eq : b₄ ∩ b₂ = {v} := inter_eq_singleton hv (lin b₄ hb₄L b₂ hb₂L (fun h => by rw [h] at hb₄3; omega))
  have huv : u ≠ v := fun h => disjoint_left.mp hd41 (h ▸ hv4) hu1
  let partOf : Fin 13 → Fin 6 := fun x =>
    if x = u then 0 else if x ∈ b₁ then 1 else if x = v then 2 else if x ∈ b₂ then 3 else if x ∈ t then 4 else 5
  let S : Fin 6 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 6 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => univ.filter (fun j : Fin 13 => 1 ≤ j.val ∧ j.val < 5)
    | 2 => {⟨5, by decide⟩}
    | 3 => univ.filter (fun j : Fin 13 => 6 ≤ j.val ∧ j.val < 8)
    | 4 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 11)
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
  have hS2 : S 2 = {v} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huv]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hd41 (hx ▸ hv4) h1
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
  have hS4 : S 4 = t := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 hx h1
      · rw [if_neg h1]; by_cases h2 : x = v; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt2 hx (h2 ▸ hv2)
        · rw [if_neg h2]; by_cases h3 : x ∈ b₂; · simp only [if_pos h3, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt2 hx h3
          · rw [if_neg h3]; by_cases h4 : x ∈ t <;> simp [h4]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 4 := by rw [hS1, card_erase_of_mem hu1, hb₁5]
  have hc2 : (S 2).card = 1 := by rw [hS2, card_singleton]
  have hc3 : (S 3).card = 2 := by rw [hS3, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv2⟩), card_erase_of_mem hu2, hb₂4]
  have hc4 : (S 4).card = 3 := by rw [hS4, ht3]
  have hc5 : (S 5).card = 2 := by
    have hsum : ∑ i : Fin 6, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_six] at hsum; omega
  have hS5 : S 5 = b₄.erase v := by
    have hsub : b₄.erase v ⊆ S 5 := by
      intro x hx; obtain ⟨hxv, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => disjoint_left.mp hd41 hx4 h
      have hxu : x ≠ u := fun h => hx1 (h ▸ hu1)
      have hx2 : x ∉ b₂ := fun h => hxv (mem_singleton.mp (hb42_eq ▸ mem_inter.mpr ⟨hx4, h⟩))
      have hxt : x ∉ t := fun h => disjoint_left.mp hd4t hx4 h
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hxu, hx1, hxv, hx2, hxt]⟩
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
  have hb1_S : b₁ = S 0 ∪ S 1 := by
    rw [hS0, hS1]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hu1; exact h⟩
  have hb2_S : b₂ = S 0 ∪ S 2 ∪ S 3 := by
    rw [hS0, hS2, hS3]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h0 : x = u; exact Or.inl (Or.inl h0); by_cases h2 : x = v; exact Or.inl (Or.inr h2); exact Or.inr ⟨h2, h0, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hu2; exact hv2; exact h
  have hb4_S : b₄ = S 2 ∪ S 5 := by
    rw [hS2, hS5]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = v; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hv4; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, hg 0, hg 1]; decide
  have hf1 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, hg 0, hg 2, hg 3]; decide
  have hf2 : label g b₄ = 6176 := by change encode (b₄.map g.toEmbedding) = 6176; rw [hb4_S, map_union, hg 2, hg 5]; decide
  have hf3 : label g t = 1792 := by change encode (t.map g.toEmbedding) = 1792; rw [← hS4, hg 4]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 6176 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6176, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 1792 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨1792, mem_image.mpr ⟨t, mem_filter.mpr ⟨htL, by omega⟩, hf3⟩, rfl⟩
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
  have hm3 : 1792 ∈ big := by
    have hr : rank 1792 ∈ big.image rank := by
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
          by_cases h3 : a = 1792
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
        by_cases h2 : a = 6176
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          by_cases h3 : a = 1792
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            refine Or.inr ?_
            obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
            have ha3 := hother_3 a ha h0 h1
            obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
            have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
            have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 6176 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 1792 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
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
    have hc2 : compatible 6176 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 1792 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 6176 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 1792 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H221d

namespace SupportCertW13_H221d
open SupportCertW13_H221d.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcb9a876542310cb9a876542310cba9876542310cba9876542310bca8967531240bca8967514230bca8976531420bca8976524130bca9867531240bca9867514230bca9876531420bca9876524130bca9876521430bca9876521430cba8976534210cba8976534210bca9876541320bca9876542130bca9867543210bca9867543210cba8976543210cba8976543210cb9a876543210cb9a876543210bca8976541320bca8976542130cba9876534210cba9876534210cba9867543120cba9867543120cb9a876534210cb9a876534210,0xbca8967543120bca8967543120bc89a67543210bc89a67543210bca8967543210bca8967543210bc89a76543120bc89a76543120bca8967542130bca8967541320bc8a967541320bc98a67542130bc8a967543120bc98a67543120bc8a967542310bc98a67542310bc8a967543210bc98a67543210bc89a76542130bc89a76541320bc8a976521430bc98a76521430bc8a976541230bc98a76541230bc8a976542130bc98a76541320bca8976542130bca8976541320bc8a976543120bc98a76543120bca9867543120bca9867543120,0xbca8967521430bca8967521430bca9867521430bca9867521430bca9867542310bca9867542310bca9876542130bca9876541320bca8967541230bca8967541230bc9a867542130bc9a867541320bca9867542130bca9867541320bca9867541320bca9867542130bc9a876541320bc9a876542130bc98a76543120bc8a976543120bc9a876543120bc9a876543120bc98a67532140bc8a967514320bc8a976534120bc98a76534120bca9876532140bca9876514320cba8976542310cba8976542310bc89a67543120bc89a67543120,0xcba8967543210cba8967543210bc9a876521430bc9a876521430bc98a76541320bc8a976542130cba8976543120cba8976543120cb9a867543210cb9a867543210bc98a76543210bc8a976543210bc8a976543210bc98a76543210cba9867543210cba9867543210cb9a876543120cb9a876543120cba9876543120cba9876543120]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s7 : State := ⟨[1792,6176,225,31],(readVec13 [0x82841220890426403101820c086023009802a805202841410a0450128053009404882421208902480a2411108844412141090844,0xa405102841300940490245480a205042811404a0150065012409084822409202900c60228111088444122051018484222109082,0x4902441210904450224111088443021410908442901440a10504250124091048423011408904441900c40610304150]),(selectMasks 0x1ecffc73fffdfe7f8f80 initialPairs)⟩
private def t7 := readTree 819 0x88800084800284200284400284800084401c842060e5248400048200e4810013294800014100014200014080014040014020014800052800154100092100154040052040152020152800078a90001c42000281001c40800a82001a80401c22000412000c10800c11000c12000211001a10801a12001aa0000799400009200009040009080009020009010009008009200014a00039040024820039010014840034808038a0001f2825000024801c244004ca0a10071224400224800414400614200614800622800412400622200212800618800014800214200214400214800014400fe45100005200005080005040004900004a00004880004840004500004600004480004440004a0004490004484007cc4454696a37772c38a455457650100282b614984ca536a7582ba13789c192b6733a1495b2a9c3b645b9ca6106200005200305100305200005100729555564347a33363292c79401c02125843805370a425aba981b46727b91c869134a678769cab34ca6a01cd115721a08889118ddda405014ca4621e810ac09521e69cc5af2f06a4e1986a56cef1a1dced4a705040024840054820054810054808055294200014080014040014020010c42000242003241003240803240403422000221001a20801a22001c12000211001a10801a12001aa0000282000795208004904006902006908006901006a529400009200009040009080009020009010009008007282500002480382440c0ca0c40000c200e0c10303336692ced30ea4444aaa688860200458cf18c84a8caa9463316f4d2762f59032f4c716f4273178a9527485a419c1cb3332192aa93bb8080212bd59bcdb31ab3a8c4952be5894e2542140c9dd450e4a11d434e064d08ec876c222246664896540a002f52d092903508628ea64d734ad7524f058cb0f7364b394358e74449000048200048400048100048080048040031412800412401c122060651110cccc8889999661d5d618040089a8d252a0d890d722c5ea705e96e62964722de6056d9e8d17268044845275333864875467501603229a140490583bb217c69a892a17651b845a793769ba54b3896190000e4100024200024080024040024020018a09400209200e091030320000ca86ca86a87844452872e3944042f6f00d32e4086ca35166cb309942a90c772c862b750a117940111139bacb2221a4b42aa80a8211d0db40122be3e1d8d3448c9d43db5b2409cd3c2e4b1942bcb1240001208001210001204001202001201000a800072080049040069020069080069010078504a00004900704880819b3ba82224656244755653c33012035719a0b402563bc942a687ab91837c1758c96abca7184934cb2a00002599855550c990c950ca1daa3020841418195609cd06ae525cc86ade908ee44d2de4547252605020005010005008003310800490800c90400c90200c90100d088004884006882006888007048004844006842006848006a08000a10001e550200150100724200b24100b24040b46001cc82001241001a40801a42001a40401d954400722504a001049007048818194444333322226665987575860100426a3a94c236243c58b17a91c7a5b985b918ac78915b67a435c2a01129149d4cce1921d519d40580c8a2450d20160e4ac5f1a6a60a85d96c69165e1f18ee952f2658c4b37a923334888295a3bb4201307651bc0b83a8b247a9c651c4957266591a2c478651342428769c241000920800d20400d21000d20200d4aa04002a0200e48401648201648081652ccb0726644848a4ceeef268a602c0e65834c0644f0b1633895193748a634b2d708935830cb24f173c502001301001b00801b02001b00401a9444433332222876587650100432a79432439561ba78581ca9671a8b9756b7a916853652c9012020144a50400250200e2294800c84a40403422000221001a20801a22001c12000211001a10801a12001aa000029000028200028400028100028040079510800110401c45240401c50019114a41000a4080388a9400009200009040009080009020009010009008009200328282500002480388a0c40000c200e0a20320a40000a200e52aab4c868f27866c64456f48a0200e4312764a795884b8ad370348cf8d342f1634692cf0d57124877854821a3adda91112aa9234241cb0830218cd5940a2de3d894081a93cd5be1a5344d834d3cc1bb51953ad00c486aaf6d1104aa666ce8f0e920260259236b406ae10a750e58d57092d42985370cf29896d254e55874848200048400048100048080048040029339387662a22525a76b842489375330100145436bc35426b285ab19c68718a6927cc79138ab9ca75425bcaac190000d88000e81000980800e4040024020018a4128004250000109990bb0b62aad9c1c465a485112a3b3a824241a83da4490b9b5650b4959b48dd28b4d3c18c02d206c664454b1088912ae6cac02002296844f06967451173362f8ad518b34ce6d9454eb36c8b3473012aa9199a23bba2b44c9b2b80800910c1cd4ab9a59b524c310e5ad6255c4d4db3c33d245993624d0650864aa64eab28f510cf4cc02a04292371810b612b4cf174652e98984634f274d668d31648d873829000baa000bd0200150100728100bc8040031412800412401c44ce0ca889951549510d89ea59e1804010672891cd672c9156cee46329d9da886e32851da0e6f260c9e6e987477263654a62645897334501608328917a07630768aac1a29b8459b471258541b93c59b23ba69a241000a40803948000d90005d20200d4a94000090400090800090200090100090080062825000024803889a1b4213aa92d16131b3a4a25bc80d01a8cdc029938632a616450dcbe5a4d41b389644d5cd0b3c1a5a9530686caaaa48f2444868906f2e020064c31974a64f2a98ac25172f5148636d2f93517342d0e656c93848200048400048100048080048040029321732150000bc842c5154b83369ba27064967b0560234137c5b8852c14a727159a8439184a1a830a0250000248000241000242000240400240200150001d48001e41000940801d41001d20200f0a094000128310000290040290000ce294a199b3331c22492a993b808010c3b0dd6233b1ae33d1421dbcae4a93c5265d144d0e4dc21d5ad00b6890d0e4c4666644e8b14a2022c095336508758704486d4196b2ef960caad0f52b8f374846cf341913a2aa9cbb2221199945c200a010b432c829245029cd438995322cc0d5bdcbd36338cc593de1ce0a08000a10000a04000a0100085240403422001221001a20801a22001c12001211001a10801a12001c9510800510401c45248080312948200148100711490102c252a04002a0200e226746accc565304b8d4ee888f06ca66c0300289964e07280d44eb34a370ed8e350536330a7578b3964944e735c22215532b41339999a933c43ce00900a3c5a04a419d431d0d14bae5e3d8c932ad634a2ce3dc431add012e70864448f086d32cf4aaa70802a024d95360a8c14a528351792e6722d0e95966350cea596877854024040b092222333347578699947547a6a8b85a1030821812a2393b791b6479c580c954ba6605478cb4ab56c7463ca823000662800468100094100454080454020458800010b39099e5dbc331159c2aaa4dd0a0a2ca985903d9821c1630d3b60cbd1c4b63c554942b1341851118002f14006740800540401ca0402e90102cc504a00104900711246a2977111183347b746b8a059021538c10a3707b1a36a295834a59784624c5296a8c94623b619c088c950d95262629d96600580494861e80a181ae6ced451e6ae90d661e54d2ea91cc91d8e4048080312924040b482001481007194666694b44444d088aaf30f748d282a02602453180681464b4f6832d18d23098f758aed3710f6ad368c6b503a31a31112aaab1d39bbb4a008009142cd5aacb93ad48a439b0b21d45cd9b0a4c561d59a545cb1140023408004a08022a04022a01022a51110cccc888a9e1959e5b160040048a5e190d0e890e2c6b15e6e9865e156a2d9f26e1698d7126064001da04002a0200e50201748081652642e642c0000b8cf7170e22693944002a96e88d61030c652b4ee656b50d4a326ce530b44306d30240401894a41000a4080388a4808161266e728ac484484890a72cccf46722a202c0ae43161268d459543318b6ef88b251714a36f879750d2858d15450200150100732001032000f24040b297347566622223785655448016014328907562b4185a96b3cb31a897b31974a84b5a8975a6294190000e81000980800d81000d80200d4800019438888ac35b9bd9932ca6540812a0c835c8c9251dbab45192342bb421dadbe15199300cc0c8002f40800540401ca0402e90102ca488894e158d1214d9dd10da54048211c69e40a1151d4c66b1eda306e95a5aa244f2eda690f0ae60904002502007504007480803424444888866674cb12d6ef7913448aaaa60300c42b27804a808a68563158ed2f82d17354d72f934316ec8f875c240403422001221001a20801a22001c12001211001a10801a12001c9510800510401c45240401c5001a914a41000a4080388a940035a04002a0200e902035901035480816632c92642ad5806428487776000f0ef4b6171389536a80994ca42630d52a64b290c64250038c619233c50200150100748101ac8081aa4040b29555833938675678444222501001324635254352ab196c7889a1c7b61a97836bb72984754a99428100094100454080454020450e4ad8888ca0192b2921900003c3bc51b04dc88b20a852945b61c34a52994c152a12065b1850e4c140800540401ca0402e90102c861d5510d1e2158dd50cd888940600508ae8e2414d24865af1e166c6971d9ea4592cf1a5d0eb22604808031294820014810071178354aaa22224389545667983662015186006a7255206917b38a4c78594b31438769bbc734943bc2a0281000980800d81000d80200d0aba3111132b9a22449b280800c190ce15d123c3ada3499d0cc2bb324d5aab539c2146546140800540401ca0402e90102c85921c8889ddd0d95550d8040214c8551d68a1e85a6e0d2246e990cd22866da69d59eca63090400250200750400748080342872a4444aab06d56d4d128706d0802a2640f084b41585615886d6f322ed79089747302d12af6d8e540280400094c0800425240403422001221001a20801a22001c12001211001a10801a12001b10019514a2100084a4808169200328a00369040028840368820364808038a003282a8040d84aa0400212a8800c84a41280042521440021240321210321240020a40360a20361140020940360920360c40020a40320a20320a4002d26666444488880200a334c6a86e49647084c2ed570b30c2b34f770f2cb4f6d3046b09100510190984443932555536462765010018216a3794bc85345749b8165726abc39297ab3b762a842a98940d4cc88996111254d58ddd804004925e8ca0d2ed8961ca286f1e58654e19e972a5ab26110ee166025552333447744a88693657013012218c4b054304385458b2197a67cab96a9b678279abc576389a0ca10c954c9d5651ea219e998054049064e03216e41699e0a8ee5d32d084e9e5e9af11a62d0db0a70729a484a545247233323655977105140368b1bc53195437a802976b69b402a829a8b60a768c42568a00de9995208d989116665509ee9e80400c46618adda6b192226add144cb0a9d4ed72d24deae148d2df288358727668252484a3b376529544017081a9610b426c07496b48c1a53b99ab8752358ba32796c23c9aa2241000a2100da2080d920200d0a4808161284444e5a0888a1b2d1e1a50d2adc4dd815018c9d6808710244a4670e15ee9629b0d2e19e6b2e169cf050a2a843947722263268a54585574301009128cb7ba2557a2531346a897a6b9138446b9c87c36325c69812020584a222199991112bcc333d33dcb0c3808028a1549a611d921cd360dac2e0bd4c5e44b52dbcc651a2d150110405290100645288202a48081692003232466d092c496d2b6eae6a689138e63542100a454e994629782e7662a04d7318c8af5218d12f2d9654c6b155431001c31001bc4101524040b21333359482222855b7a476c45301809612710b3520a32359751486b497ab6a487c9b8467a4269a9a1900025880025820025810025802025499999111222242cd3333aacd0080408bb3d49924211aa3154635cdd4c3adcd3b448dad3932a1cc090100625290400212920205a4800c88a540800425510019091033102210442483362b9ccb98657ca170561b534c4a235453601279b8780b2a96968aa70869238c4a210d11959888a114ea9d9e5d40500dc4a1ac10a9971a8a6e85d60e04d2da5660edc726e0c9e525814413a16b0c60ba03337264a852917b085ab487897b6b387610532451a249c9369526a713240981112554c8e0e1ce9495a5e1880500d85e25412302d690d6ab24589ed9c4e6a0a9ca12da4c9ad660a04002620027620025480816422066210e2044cea6f10586aa6935402c4a8986d770848ae4213147300e246d34b62f2ad006d6f34320003b10003b04003b02003b00403a933332222448468676957595a013014617b023a440239492ba1659875687ba9ba85ac87b865239818800419000428100098100418020414881988110822114a3bb44a19ae150b3832ac9935391aa29e50d824c4e00dc234d45c3b4883c14c090100d08800488400688200688800704800484400684200684800725288400212924040b46001b45001b48200144201b44101b240401b95455637a34b357252722b6a4998611101003821a58c592c7b72991637a847a35846b3ba64c4acb982496caa120205a2800da41000a2100da2080d920200d8c966252a2a2923919c2d333592880b81099b406284da1b5d390cc64d923c2d22cbd450bdb4e2c324f120800510806d10406c901006848ccd111495cdacda0959ddcdae9990048105e1a424d1ad21d684e4b2f22d8566aa6e170571ca5d628e908820364808032291110cdcc889b261654daa09056ec8c0581c4a6cc2108dd28ecaa45ed5a2a31ed55b261e2a59730e69290608009604009600809328888aaaa66d1773724d080240e26352e086a0a8b6d7124e78f30d46d164ec25512ac4871c24040189472cc6aaa44506e8c8e8d534d5028a6a602e074448a16c592eaa9342716ed91923496d90963735916af9150502001302008300408195455233334778532a24550170968129a059607a3a4612cb3988ba1246578b91746326b78e120201912000d10800d10400d11000d0a000d08800d08400d09000e4a88200f1294a0007c90007c84007c82007c80807c80407c9001945001b44401b44201b44101b240401c50019695b022267758311168b5cc0006a149049a3173210374821072ab7a98536982675591b6368ca5b82c0ba222200da2100da2080d920200d0911ac1a4234abd9199353cad90b1b400d00a3a340614d02da1d8dd3c364e09232ac1bce3992d3594d652110806d10406c90100665e50ccca55aee8891d5491e1aa2222c8040285860ea12cd64c9c92d5e1ab25e150d258ae9c671958af2698480803124aa4664d4c6cb30a88ee8c76af748ce242030056328214acee0729299724b51865506d7894d95136e6d18b58250400250200e50100132a11000209000608400608800609000108800d08400d09000d500001480001410001420001408001404001480007ca88400088200e88100132a2800044a520800520401d202002654a0000490000482000484000481000480800480400490000c1412800012401c1220026506200005200085080085100085200005100705081839422800422401c2220026488884445d9517120f11a432900c9de58a060866e44921c194ecedb21d6981530ea169182dcc62e7033332222654746845913ac0011959a3286b23992b568470aa654b078804516a774865c27b9211151a5a8dddca4e2915515d94040108a2f27292594da9d60ca86de26064b2dceac50d70866ce19f1a88418800018401c14406414800014401ca5555590d1e4ccd8c88a5e900400c8862d1c94e2950b3166a06d19f1e686e1864d299e1a2a72d6f270454433766672325497488501004328aa67b942c6b39682197a85b9714b58a5cb139157c6a32b9824100024200024080024040024020014a412800412401c12206065052001051007050818192252a863444333368975b7580160229743092380c44ba75a1cb98b18a67598a179562ab3614754bca0155548c90d1e50ee9a0a08c04025522b071d6cac9094d866e1eae0d1ea59c6628dae8dc5a499e60469522a2333769a782869555015033487ca0b5a2025321947b86a9ab1764876a4198b681b372c59c104a001049007048818190000649baaba21334321432157c89951570a6605a30137248c662413cb884c72ba94726198b2309c222a1d94888dd95110ccc0401524b286090a0cef1ac6695e9c6716d9c6a1ae55650dd8cb24090080012a81000a8080388aa2003212904a00104900711634a29227545585446326677789330100218b752c357752435caa973168bc61ab892b146c9a88a4bc93c9aa11110cccd556d96cb2e29a24a404c15dea5301d14d40f1165b22c69ca45ead8a0a98662c609a908e7811110000432353b44b86cc8628790a1256573741301304771584b926ab93526a8cb298a5669bc480a0224d5a69d11cd99494b089e2218d0c040164ae2da95091a1d4ea44de2d9c64ab16c70ed1e69906eb0f2a9841220622504a001094465557a727563a23437936228016041398ba0453075c27459b12ac688ca3179b1a98bca28649289a012a84455d08c002e9c40951a422948d86596885cc4195aa0e5d0ad325ee12acd625c2108432507937a475625629688444333014051228390a354804b358a2761859c61279ab176c9a76bc3b496288000588000e81000980800e80400581000d8a09400209200e0910013282880042900082880382840c1089400089200089080089100089200105100185080185200188a00104900188880084a001854000852000850800f9333322224444012046a938403250a2434a7b68c1975c571b869916ba75857196a8b588288ce9d165191151a18ce9dd940400c8ac6522cd30d5d98e30a865ed568ac5a245d2ad64aa31e6e278418800418401c14406414800414401ca69da88988ccd51116221d8804008d522608e93290a1cdd871662d2f1685e595c6ea709da46cee60495922233567235b58886701602443789a0a928802538174ab69cc41b576a915cb7bca137694148000c4a90400290200e90103032a5000024100024200024080024040024020018a09400009200e0910303283100003080383040c0ccd9e4b3b4c3a91112aa9a2218090258d3b02a13032aa665cc1bd31cd8bd6430bd49c5cbe18c25294d00aaa0012ccc2864864c864af1956a0e6214caee0ccae430873570847363470858372857122193303933a5354430888999c123c9202c838998e301b8c051c55d2934a6365ca93a1432d24ba2e45944dcf1208001210001204001202001201000a504a001049007048818194444333322226665987575860100942a63a4c2362435c8b17a9c17a5b98b591a8c79815b67a35c9c1129149d4cce1921d519d405810c8a604d20160e6c85f1a6a24a85d946e9165e31d8ee96f24890080012a81000a808038899a9b22a141121233cd29cb333c1d980b0210e3c501a31a3965c0dd2cb3cd8ad1643d2c8c59ad63c4acdd402224b9776000d0958a64cb0820f2d39646030820e6f16e32a8d065552c684b90b4c85500b861573828200189520800520401c454a000049000048200048400048100048040049001939412800012401c45656190d1addccd8c888a1531299e0c040144b25f094eae90a5f0aa586d1e186561f2e2c5318e9a2ad64eaeb041880001480641480006495550d188dcd0cd4a8951c0400d1a06dab14ee610b2f19c9626eb28d059e04a61ea68619cb2660464235537783332268b4c0100216481579543b79527a6b387ca52c69abba91788a42693bc922410002420002408002402001099c9c3b31511292e3b5c212449ba99808030a2a1d59aa135942dd0ce343c0d3493e3e489c55cde3aa165541201000251110cccc8889da7331e295a965ee710d840400a16a52f108ca0f108f2459d62ade8625ad6e069d95c65ab16ec050400050800050200050100042a11000910800d10400d11000e09000908800d08400d09000e0a88400288200e8810303292520800520401d202060652540800540401d402060652412800412401c12206065052001051007050818192252a863444333368975b7580160327942902380c44ba57a1cb981b8a6759a8179562ba3614758bca0111115d88888d4e5d61a99c410084c6694a10f2dc986595eea302e961a4f01a25eadd62e698d260469522b2333769a7828695550150734c143b05a20253b1947b86aab78164964b2a98c9681372a59c1ddde72f32ea485090c850c84000195e2400995b1f1d9880694d22e49504eea23050aa4d2cd46628e9e90412800412401c122060651d2a55ac88a4e1a18d4d921c41c094612ac508eca056e4da2b181ed325428de561b1ae5e890f2a702225867444486533395601304242a170924389b5cb71698a819b756917568ba863a572c390110e09d895d4e5aee4a08965968d0c0601d068af012882d56ce6e069cd9c4961a72a5e04d91a72e9ce7298412800412401c12206064cd4e5e2a5c8911116ae0a15eecd804c289adf240d0812cad21e586b14a5c6196a863254dad4659ea0e90222367776555a45893764338010052429618b25c57357a16897b4bc816a499613a48bc43b9ac9812a04002a0200ea01030329554d110c8889e26a59f229d6d8ec0540ac9e1017012892cc5b26a1f1c4dae6072a5e18e24d85169a5690c99344423ab2a873a874987201006946a529bc4592178ac5375b1863aa31b7526875613423879811cda4d1ce21a55556911088880400d48626ad6091609c50ea5acedc5b26aa4ec61d9ea1ae569268412800412401c122060651119dd5c8888da1656658eac0641c9ce081241eca11684dae32866e14d9ad468f1f0da86115260556544443336a88798650150324228c05a04539ba718296891cb76a7c6819ab61973b58c14080584aa04002a0200e226746c8ae4844a4cf389088d076ea6a6a0200543973786484b650b12374acf42930f8cf1582d36d192f49275822cbbbc2ca35c3391113253199980d8292b0b839e11bb139e558ca2c0cab245d64c5d2248d46151cf118002f14002340800540401ca02022a04022c504a00104900704881819414800414401c14206064000150c950c920971ee4e32d862880c5d5e41af259b008551ceeaf106629e54c9322d0c9469e62700000432432534c2b816555979a30511686b095b95b07c43218a21347a6834276ca14a728689400000c85cc870ec9e6c45e2219628185114da42041e18248d172dd5c8ed2a48c565d2ac60aa66604a41000a40803a4040c0ca540800540401d40206064cccd08895554aa189112daa25a9c804008d1e154e709550c590a5ee22e45a9f19c62b26e72ac5a1cd9e988768562225792444495a733330100c341a8b3cc4224361859ab7b89a17565761b9a89b62752b69a1998d110c8889d55660d965e960d004018896111959309920c655ee8f1c6ea632e6861cec4f2a61ee80502016128888666644452ed0ecab6f15326ec20200644b52a8786849374f832d122cf97150e2d794b90d4f68b548320006d02001304006b01006b02006a9412800412401c12206065d62c8888cccdda2ad1699d1405c20ce5b02c809cec965069db2ad5866106a56e11b186a5162a60527544a4833964975467501604283219059049372a81c36b982a1675b1a457897b68a3b8e1290400290200e901030328ccdd1994888a11125d4f165a9e2dd205f0040108f298acd198a6ad50721da326c569e9c5626f24572ea0d6eac064001e122222ca860000a87690ecb06cca87259562130402f20e34ed0876ae6a517496a8c55064876caf42e14028100b09111143260000c268483273647c14329baa8105859410390817b4c65a2c6375284bc267a5326b87c673a4190000e81000980800d80400d81000d4b1113ac2199a4429cb3ca221933a8080414a50e514259cadabe0b510cadd3e3364d5ac3c3a0e1b56500a0800625482001481007114a040482550200150100711337356662928825b69a74447836533601b02414cca03540692759a51b87671b28ca9891a37bc58b9245a3aa0000c90446530cab0ed06a69ddd5a2004a55e9c14552841530e5ae0acc9b1269b0c81298e1e45ee7060101e126666aaaa44448f730d0ed34d6b3020200a6854ce718a44a6c32956f97502d28ee82d39576f95126914428200b0933334444222259658cabb678a79349101003257a82436bb482348195a76b6c1a7958561ca9a7189cc54a6211000910800d10400d11000e09000908800d08400d09000e0a88400288200e88103032a2800d44a520800520401d202060654a001ad0200150100750081848081ac8041ab1412800412401c122060667264690ea6984ac90c850c85d5a25c1d1729ea5a880d4b12e06c580e7204d6ca01010d45af0ace708a998652223765444333010054724a98242933b6a81b95778a915b6cb187a651cb36732c90281000a80803a8040c24040d64020d54bcaaa225c2bb333519999139300802a11b23129a492cd58e3c0dcd43e2de094c53cbd8d24339e4d0a0402c25a15d11121b1d5d5a94cccec8a6985404021088d1cd6acd1cb25a860ae686dda162d46b2585e6f22f2690a04002a0200e501011502011429d0cd95ad1ad0cde55aa1d26088880700d48aacd300e58ca2f0565ea5e285915605eaf106af21da6680b7bbac79214443214321000056a8950096bc5754017324ac8246138b7861327a972a619832941290400290200e90103032d49244448d386666eeaf090cca2ab402006b04ae74e647136c3498b03972d498c32b68e9530396d6e54828100b09439b222266654388885437759010067a216b68c287a179b345591ba734cb9a14533b95a638296281000980800d80400d81000d09509800018e13334d4db2190ac3be2a05b285e0328c9451ba415a48d1c98d43a1241cb158cca0a080062548200148100711673a22225444736888895943686c3c40100a297c1b42849284a165b3c7961b5a735c3a17b63bc6a5259a614100584ab4b9111329a3c3cd4421999aa008029430d5991e4141c8ab5bd225328cdbbce52348d23a95ccc098100098080388a84400244200344100344400382400242200342100342400362003292944200144100711514006425290400290200e22a4800c84a4a81000a8080388aa2003212904a00104900711634a2922754558544632667778933010051b872c2357572435ca9a73168b6c1ab8921b46c9a88a4bc93c9aa044440000c9eded10a54a654f21869cd11600c06e2601060328d949e5b09ee8d5e589689d92e96467811110000432bc3b43b866c4828790a125567b2810717048719c4b365aab392568c52394a649ac385a0112caddd5b21d4ab218888a1930003c0c496382b82d8d8bdb84c1b2152c6321d49325194ae1a3604906520d66cab4444f2a729086f4c02e0b0442c212c480b6b7568330e78d734e7138e8c71472a89152824825000849a22cab43953a1992a9db33cc100805495dacaa635329c3aa0c3139a4b90b5d4c20e3dd650c119e4501332710c8464a88b08ae6ce02014224af17924925096934f6a306cd6e758712acea4ed4658d282d3a92344931bb43aa2419980a028891cb5851a06241e5542b894b3dc36492b26593dc549de4b04c6ed0eab4ea48d128906660280a22526d60748190875750ea252cf6d1924a4f7152a9965792c0c0c99d233bc90c18b2111233d45bc82900a3dae180b90619521cb2d625cc54e0ac35a52dbcc31b5e415540904a0010490071145444c928b476868c4aeef16d076a028182f1340a4918084f6e434b678d2ac27731917342ca6792f4d14819a9a223b2d1114acdb1b4380901bc940d851949824d4250bdab463c8ad45b45ad0bb1ada4a4b0eaee4c6c8b0c4d2912e666a9402c0eb2563014ec6e0d19474292b05770b4248ea8793643295173420c40020c200e0a20320a40020a200e52aaaa444488866d0ed2ec0240826708b00a64144b896d8f437138c2f7530272d0f74ed2852022a21b33c4111c23cab280b0209194d384214a83242ca9c0b539e0cd2bd8bdb1d453cdc6092a04002a0200e2288e8c4aa64670ccf284a44cf356a9080200627703528c48b8791358b70cf1852a6f596352f08f3596cb455433254a11abbbd9a4d4caaab91b300802510dd9ab3cb62bc320d5e4196148d5c19e415a420e3ab42cf1086cd6f2aa8cf0c44452a9266860200d4424f8f5246d2b6697182b4f792348b1236c871516f8b873c31a1b3ddacad3c21cb1111451aa23a0080589414ad1c125e2b254b58bc18b62d5bce40d1a4bbd34ac652092a0400212a8800c84a46976a444a98e4aed66cb509288c602019233578f65556508f6502b8c6f2f0352ac6b8f2706c3194509482aaa9999a2253c955dbc49400982b434d6012a1b01aa263e40db490cb5d3940be590c4d3a11cb064ee64aa688d48f10ab08ec02a1224431880eca14b3690e47752992c5874f67230d475710c72c095d2aacccd1e3000010b29099ba04490e3a2b1b8583ae19a3590d45d120c1b4235cd34ad45902ce06f0aab2f076d12a8888466e4ccc0280a42590a0d6814a874ad436e46d2f433190f453722f5666993c2aaa1dc9c1923cb9a22434c131100a02d30bd84a92105ac5613db0d1a4c89bb4559e0bcc3b629944f08b748c668eee52ed067114a4aac4cc02a0e831380ca516074af6d349826f0963258c7849734597512b48502001501007441008c4080ba1544006425209400209200e22906200106100705101905081905200105100731555544443333b667a81a802004939ab475636345c345a68b2971c27a81b91c287a9b26a81719602840c8491192a4aa1b3abb3545da808018c90c34313dbdcb3149e2a0cc55ca1bad4229e55ad421bbc90444466d0a88e86f4acc6a9402006250f236c51924768c5562f2a9190b3694f18c6f4b2773552c12a21199b2b1e34bb9dc43a2280e019410c304a54581ba322891d5cb9528ce35cdd2b4548bac3cd130e648e84cd4a50b96e89046660300f2cb4b60d35920986c6f842c916562b314eb4e82572276d7383a9e3446221c53b1293112ca2d1a500b840c925854a1052c2d0cdc639b65a90b49d60ba1b59e3c5cd5109482001481007114919a9ca2c959121233bb29bb353a9c18d280a0489634059a304b94c5a8b3e45545964a2ce2d8c51b3a55e3c557067290caaa444f06c870e8acf540200624e4b7864ab58a93528e316d8c32f5162f6692d16d249953814913c1c321a19ba53292c4a5b3d380801895d42b11e2c622bd4ba0c5b36092cd58d9bd2341add4e4d104444888caaab12e6d4c7772f50f51460200824952a5768aa5034e72d177038e72cc70e33952d8e68a774c31000e091111325600005387562487ccc313289b7a1204946013996109cba356284a82b547635b8a2c8374a570a4281000a80803a20804620405d099ad422a149121233cb29db353ac3980a018943e049a302511bca8b5e450dc9643add2c8be42b4d1ddd2094820010952400642525408004255100190922224b554893a9433356b69b87857a01003116a23c28bc25383b27b4ac695a41675b86974ac9c476a47ca8119e26648889514d29155e24e180540844f2c260941665f22e99d30dcc521aad2e1da90a8ed9966704697557a32223395444876869820100583126b392a2c536a42817594ab9785b678169cac17434ba9e320c44712928c002eedd40c91d45a41a9e1489ae041d8412ac6a715d0e30de56891270d4a4a0c422784825000849c19b1153a4d22aa1db9b1312ba809018a2dd061a96014ace45c0a54b3cd418b3a3e455b354bc594f04c4466668f3488af16d2ed40200822a5076648e96659578e8b34d10a32cf4f0b2cd3714b92412aaa32249d1a1a913a443ab00a8188b944d029c04a156335cd612bc50a4bb1e55b3c1dcc64a0c4004c24cccd1110888a16699dddb262a60d85c0400854aa72cd1dd0c9d255ac632a287256db2269aede1a9514e9860401612cc8d1666aa8aeb5592f04992676c7140200a8255366cb4ae758ac737028e582f13744918cee365308474c320001b10001d02001301001b02001a94728864aa64ee4b8912ccd734f0ca80201866f0cce8b574a8cecb306364f5965433084379303651935440819881108333419a59292c2bc9d300e22a3d9b63391db9228d81455c80aa54534c22c4d644a09482001481007115240064252a04002a0200e22a8800c84a09400209200e2222220000864e686c8d9304cf192b614648acf382604a038ea3729904f50e696d538856f531306c301441a19911132542b21bc1bba300b810c2cad901ab8513cd12c8c5d2354218db48a5cb43cad9c54b0f4af32d247046e46888b9134ec02a062490c18f280f72942c6596b1642714ce74502b2d8d56f6b3821c2aab194911a1b2525294cb4280c83898d386415c029c954543c925b5b1a0d3e242bb5db5394acf082500082480388ab99b34b414422312a9d5abe11a00a853ca5e049a440329c5b38d4da91dc150be4d148e323895244f0a4aa6670e88c48caed30e9602a1426c53140a6e046e892562d314e2d4b8571917493931572431001a0933437267525527486b2549839633b280170b915c10837507a5bc6cba92484a2189b6928c346aa6c4a93a618080704a222199991113b3dbd2ac54e5cb21b08080163ad4d9a12929c2121c8b3de54438d4b5e538c6344b2e29d30c4003ac8003b40800540401cc04022a504a001049007115355666623444498a92577ba3b20160538b9a0c546506a44c919b8c7322731b8c53b891a27127a79e0e0cdc88991255d1618c9924064205c956ec0dd80ca290e15e449187296e25f18692f29a26488440024420034410034440038240024220034210034240038294420014410071149290400290200e22924a81000a8080388b4be4499b1a3c4aaa95111c32a265a80b0489213d829904a9aa4d0b9b5c63cd8d410dba6435455e239dd5409314cea4e706a9686cceaaa464402011242d5752ed26b4851782e8d2e370658c97395186308e4b53c2cb43b221b31c3a91113aa519a18080309214c3d215b6629d60cdabc645d0cab8cb1a5c54654a9dcf10ad2f994444a6ec888ad890f072660201624764e725539148632f490acce272b5715722ceaa996c514412132ac2b4d39441ab21bba1e51b99980b092001db94c2bab80cd32465d43e1a4920cd62dc65d314ae5d3092ad2a1a2321d42911145b539bca8cc00b06093ca042c92a13e18d434dd3b45a61c4d289b65e539c93dd20752c93656c860000864c2222eb5138204a30f60e0e304b2874d6d4a65288b344d06c97076328154996323249dd800021930888bad44900dac60b83b80ca9325d193529a4c1a2d14c36231dce4c086670d168b526c4444e970e93472f3202418ea32a126a4c470736c34e98b42f6912c94cf79962d148514c2540800540401c470aee66a4d1aea4d1800010c984446d5e2249705646d4005a405a9cd32c9f190caad1cd8a268d1ea30290487a9bb852a734443336666722201005136182a693576b4298ab7423c75a18b9bca598ac974529a0ae68da1ce1d21c998da652554940503055a29426982e72545d22c8eb085e2e8de1944d09d0ade683433649555893622273587a9a6ba7b441440130cb22b403506b52a81697acb19476c38a7c81b5971468c58aae1290400290200e22a84b4666e9459538acc4c9168b031306024062cf0c12a6d06a979442e72357928b08f95652d53916f8f7500819881111021bcd3cdddb1882bc2a418c933c5994d955d2882339cb020d1b822b8cda8253634cd140800540401d10402310206684c856ad00002e8c858c85155615e732e6011e1d4116dd45aae4d08d2618a86490e871882184da60468ef0aaa445396874a92d86ee466d544b2c020102434b14e56f66b4f7912cb48d6274992730c9898530d96f5c502001301001b020019953397a8422247a3566668b2352301b0716482c03260a8769ac591b4318a7b49591b758592834b9a1290400290200e2292438722c2432777555432a8ba8976660100c6516acb79627b257b81ca49391ab83c43a81924c953b4b8a421d15a6a8889e0d90cce52196d40401c488e9ad48d72a916685d22d859d6ea26e10c659ef262660210421030057cac7932144421078688029537a4c40a3b4b1296537a31627b56b05197a6bc99519a18ccc9489894d21092699d5cee46c0580c521ec20e530add720c5a6a6dd28a16a46196f29d64b2a7060201c1220662045256e66e4e182b52620c8f07928ad166ce4e246d4428136b280344b0097512eb576a130502001501007301008997594a89222269544475869a3334010027313ca64282b4a439b18c7657a61b598b195ac76238bb9a211000910800d10400d11000e09000908800d08400d09000e0a88103112a2100084a8a0032129290400212a5000c64800c681000a4100c64080c64020c64800c9ca091031128250008492ba4b9199b2292bbb9c25b13300b048c0d3c86358652b1badd1489a425ce429565d21c93e5421b4500eee704c8464a88b092a6d40200e2a54f16ce4b3909492316a946cb227967032ced3704658d28134bb43aabba92345a2419980a029895cb9813a064219d543a8dcb0cb45d1295b454ad4db264b14080052080632040632010628548d9ae929499e650910dd64e220c054185d22824e101b2a60b05cd62eeb0c49d06ad94b2e5c99e6e80902031900831228672ed4b44a4846ccceb11178686e202c12253850074c16e915163124a86e8a37596f4b86b68ed290d48480418894aaa86846474d2f66518c554e898a9060201702512c8b50ea9344a9753826cf8c624f16b7922f936d4c94c53ca19164a3d8819881108222b644d3082a5a91d1da913a32180d4c1c0b03a5bcc5343c961ca0950200109544006425273723659966685987342554b764201608214890c765a029b9cab3a819c5c43128572acb73143a6bba00444000c96ea964dd25729eda2a00a4451818690841ad8310d4a69ee0a54dd14cb214dd25e482697687557752468b448333014053192b7302740c8433aa8751b961968ba252b68a95a9b492121e56ead4a5cd110ccd9999c88804016058e09b28e8999086e4dd1731d6c626a5e96e16a5d2ca6889b73647a586979233324442555010062132a5b94393b5449567c128a397168abc7a681a8c7659a15c8d255908df1ace0cc9269d55404c18626c429d0d41a2d315a469d4a0af1920e72e49eaa70aa6838c26275552547943664a4c3283999924288010071459879354b2a569ba14c687acb7186319bac26c8b3acabb0142411994c9e3a2a533991343aaaa9953da4d80c020b0bda8461051a4cb2cb8d59b612452de3d4c1d5e33a3615811040242660ddca611910f26eed9cea6c896de404011d4570aad3219ceeac90662997260970cc61e59854c91a8048ccd495ca096d1125589a61a1e8d16a5ace8404011c724520ee4e952232e9b244ade2c95b1e8995f0eea51da2c024923324756473baaa87b3950324501814266957b06aa93c0709c124856315482c7bc3b5985ab8a9e09d91e61548d52d5d9b3312e0e65a45c06c144ca3029a70c26995a5585cc92109cc62ea95d20aaf12e88 []
private def s6 : State := ⟨[2308,2114,1792,6176,225,31],(readVec13 [0xa0450128054019404902421208902480a4031808a04442211102880c24211108484141420910446403041810c015402841410a01,0x2441210904450224111086042821210885202881420a084a024812208c045022411106403101820a805202601280915202881410,0x490]),(selectMasks 0x1e8fdc73fffd6e5e8f80 initialPairs)⟩
private def t6 := readTree 583 0x4808051294100084a54000050400050800050080042941200009494220000949442000094924a4100084a5280001240001208001210001204001202001201000e520940001282900004a199a53ad2a91111c5b223bac009030b462d849952cd92a18d21cbe34bd0b2c5c6533cd0ba461a14e5108488d2646ee6d644b0d0ea20226095134712978b6471216cb0f596a4074f2d516418caec4a9530245556663332328579548460160212281a59052606733ba915b487cb93a48b479a478ab934a67981111599cdc8c8ea1611404009c8ca6599e90ad1add20695a56c6a1c4e256aa06558d6dd2384148000251558c8d09f0c89525999cc04c5d166a820254ad8d0018ad325d62c49e8e246e629d1a294a2da603333685442222695794012041657ab380632932a4ca891746569178b5897ba1b8595c428e24800024100024200024080024040024020018a25753384b44766523364674520161290a043356936b4301b298a7571b849a228c75ac9ba87456ac9e085e0000854665ae25618d2694400d09ee0ec0e16d5c85269a2850959d1e18a865e88196e40904000908000902000901000900800526667170844c4ad12f32488b2b4c603004e8f8772070912538d742a4e9836f0ad4a34d974b62ec493874848100048080048040019344466622255925877a376474854610100313c9498c426268a27ba81543b95b7a985ab9c3781cb5ba762a824040024020008aa04002125326a8a4906cb066d528a92ceef2a2020468f5858f2290a6372e104d753960850ad596f0c7790a68cf54c3c464955be62d4c49cb1a1ab00801090b242dc64bcaa5cba5631bc11d29341a5d1a8b5232a194c1201000251999a2a11112a4c5bab533bc4e4a1a4a8080328cbe1411cbd23991a58d2e343e42a0d5b30d5e44565b9b15d60428ed4d40007886f042718880b37654270caca8060a914a992e6c56306c5234f0e2521184214f3424a81000849d1ca2aa1112a2234c29d5154bdc441a80801b3c58a341a652939544d2295b60e39dd4b60dbc4db60cb961d6086c4b0f4e444670b28b4b0ced66020082c374978651246eea5928ed570d96b534b1388f432c65393c1dd3cc3522a231b11939932c2a4808015c2a4e3c5a324b4314c8bd29dc538992e20cd61d38e5993cf091d926cea89c89614d26695598c80540d1a06a425896895aa485d2ea30cee505e332c4de31ed8962780008a32ab1111673c78326b591427260c5a7601558015cb47a936293a78246c9843b9801c92124a4100084a9200009040009080009020009010009008006332f08a6445074aa8ccef8e8ac740280425953612a06ce4f42b71868d183568a74f97127032d6a6c5144482000484000481000480800480400293733695622255864444a3785013071421a90354c2459c6ba287c69a37b86c7859b8196a54b32982408002404002402000c93332221199caa1ab2dc5b53a10080149c4c3d32321c1da65950cbb2893cd0badd42d0bc4b9a964e120200120100044ccce558888aea5e1a95e125645404010492a31ce4e4a898e286d15f1d96a522da2dd9c6f16c90da7890080012a8aa6664444f508b0930d752e728202a1284d4e20b606b846f17282ed4f8950d736312ed079786c4b44222224654833bb44339576a76c89541701008138ca2c24253b3a2a941c6759417a568b798a66bc579394a6151e1a0c898d988d52110add540581ce1c6e4318215091670e8549e850ee5a3285e6ee8a4a5a5849290400212a50000241000242000240800240400240200189c99b3512c2a9112bba1a35a391d00d820c23cd60195b3aa53c0acd615648a459ad5b4c0db63c91e42d21208001210001204001202001201000a51119dd4888a0e15a64d729ac04011c9e24ad31e0a52d854e72862ae54d9946accda861e54d22609020009010009008003222226ea00008c652eceb37988271454ce0b296e0317020f17468ca526e52968ac52744698b8ac033c48080048040011333344422226896b6a457b87439101005625a874239b432a37b9615a8691b78c57a89861ac4b3529a02402000488889928000159bdb3a9e2632d89944c6551024a433884ac80dda9bc1235195ba62bc1d3239a928360d208cccd13088899629d65d6d19ea624c59c040190b2a0d24cad24926d45f1a2a6d945ea15ee31a2c56b094ea03336b47555222987486454629a0100513a1837932b2954aba718562c6a874b99478a6b6c329c98124914a4b1b41aa9a99a3ba3155b2c3bb6266180c8109650e3849e033d2b3d3924dac21dac642154dd8c2352b5c9d8121000920400920200920100884088821c0446d55a12312095ca4ee97005526449524861f0c1dae96a0dd90dc29190dae29c18866890200490100490080432b04a8886667048ccaaee914ca8020042438d334a6e68ca6ad734d04e371534f853114f296c97473848080248040211033105602212cc38bb6883c6360495aab7184947328b6422b496051a3705861a95782170b3a17059e24020104a2a23353915919ac3aa3131c6233c009815d0c0e5821b034a154cd3a891c4ac3da2d3ce34bc5921dad10c666b1245849288eee6ad0d4b2e757420200d685494e469992e657319662cb431936ab8304d2314ae6f15024a4100084a5280001240001208001210001204001201000c5a599668e29094890cdd5de1d08d804820572eb0c189c1cc91da6946e10c5256b2e2ea132466ad0c9a690920000904000908000902000900800530d10688a4aa6ace4ee4e6a90020042c94f6b0ee8d6af16c33446874c392a45957273874a771330482000484000481000480400213533459422264665385247676301008512b69ab368a325c8a4172b9715364cb41a7987b9a528799c24080024020008a22229991111b44b3aa9acd3d21a80803c30c0d4e21291a592a532d89cbdb53c4bcb565d459d9be150120100024dde4c9689121219966c9521cdd4480601c58c58a81e0815a930e70d5ed2ae8855226f25b2a6d0e1e688466668a84444a908eccb576d2f312692a02010b452c77468588c6568394b6cf102b92f74e33158e38c919504bbac19111c415b22a2323a1a8080190bda4ae3c35433924458954a9c8b521da8d4bd65b2e4cb0929040021294a000049000048200048400048100048080031482500004a0a40001286668eeb0b24444750c888eb00240a2956ae14652ce64a8790374f2c3314cb97390d74ec37126533c3492b5363aa2222a9999be00803ca945cd59ca61a2e1a60b453c9328bc50d3143928b542194a0ca50d6ed528888666aab97402e052a4993460a9616692a42d14f374c2f3034c4f0d02f468652c1a4cbab123411121a29bb33a808059a46430bd493152492de1c8c3d0ba1d5acd35ac398d615e4c1240001208001210001204001202000a485d084c0002ed31e4e4ed9910962e9c7159581ec0ed40d20cb1e684b05e0e6aa09926504a98a4270904000908000902000901000426a672d04448c896a6af4a48f07060200ad24f5112685964b02f2d949796c2eb47632f14c8e372575404810004808001123336452777b663544455534869362015021a9bac40365068774c79218b3a812a46892c5b1cab89387a424040004aa04002126a668b4e44449246b0b0ee86cd4700320ca4316f806ce15924ad6325148f58b0287796e88379346d54413cb522a9221a9cb119bba4c00801328c1bd2ba1a52bab448b1d142650b59644db8de4d25c4a08cccd1508889521f19659aedea250d254040254865aa88e2e108c8f2f29459e185529f2705a6ddd328e2ea04246685772678835952854346010021713a49b468c6898a629c75ab3a71b42359ca29a373bc9621080a52020a48a508403690103645244463623923337925686b97854a61a7540100512584b37436c62826a9a1cb875c394a7a985bc8719cbb3ca2ae19000be4080124040124020110a221311999bb4c539433a4a480802892cc21d21ad94b9d4e0dc533b0a64353cc28b9535a1ad94c0c80056c10057202009201008841480d004444d70ae2cd612519f2a9d01d90a545a51846d0e01ee9480f262a608eca00d44a2726090800490200490100490080454002f54002b84201b48081b82a95108f2446664ea88c8d2f4a0300c247873814730449772a2d94ea374e6e8b12c3718ea8ed45344900024810024808024804022a0017284015c2100da4040dc15756462422444a583337658a01603127381c0543062923bb1a8c974bc58ba97858976ba54b629812020404a51080002524040c894a4100084a92000090400090800090100090080052cac86e445331086cef6b976874d4020042795584ed172ed04f56632b89092a2d47916a832ae86a9653484820004840004808004804002158678a3333579444457a6922201005823412b4c9324342197a65b8ab861795b1a686cab75398c9a150006942006a40400240200109939ac55422bb314ccb5a2139808010a18ca65145d2b2549bc18cad965c34bc5bac252bb11b654d0a80033408004a0803320100085490ddd89995890a4e21a69515c040204c626f1d2ad8ca98ddf06616d268915b2ee26a8e710f1ca7090400090800090100090080090400264001a6400194808198286c4eeaab086f110ccc486af340200824d74b70ceaf0ad54643692e98344773926830592665391384900024840024808024804022a001428401430200ca4040cc15465aa5b262224643777a879401003635789a7c2b8a422746b531a79931468189c16bc8a429539a24800024100024200024020015000424100094100414020420a2bc2ca1b34939a2292acc33398080109a0db4355e3c2332d652194dbcba95c61ce5460bcc1952ce090100c2544200009490102e25290400212a4800024100024200024080024020014a4128000250ce16129a9494ddcc9ada090060185e5ea4c0d6821eead4690c9a5dac492164ad269886710b21e70886536467255244383750100814212a73985ab349736a41b7599ca6b72683abb965539b49025cc91098d88955629d1ccc0501a21728ec814a8114ee6849925e065aade318c6e5c514a31a5090400090800090200090080042688ccca4aa6af04ec6b4e928020064497523694cd8b098f23465743172ae462f1398d14a8f97302a000c28400c481000480400210330220111797825b15168784a3a5020541b8364c2431b86c071b92a89567a7598663c9169c298150005e81000941005e4020010b121c1b94cb39229ab2caa1a00d03118adc5824c01e4caa46390b55b0922bc1e53b0d6411d5bcc1208001210001204001201001208004c80030c8002e90102f04d5a118d19d2514dc8889d662804024e086aa3092e15caac4da5eb1d92454e25ae9d7052cca71a6892000490800490200490080454002d50802d60401748081782aaad2d0e446668508f324f6c02a0688374d60a700cae52723098557084d2f430f79834c4c74b30411016240404a21004a24004a22003294a0880492020488a4a5000124200124080124040124020114b2b21b99111199a4c32a93a2db580b830c5c55e04b1bba512d8d1c2964a50cab264c5d48bc26294e1d11210009204009202009201008851554dc888965519d1e5a0cc0401060a60d695de989cc5cd612eac529a52e0e5a98662cd6aca58540015902004901004900804420000ec222388cb28caae977715146446a9636210b020216cf928546ed932c86ae84d2eac1247302a000a28400a4808024804022123a39957442854666245337801207153b6ac903749c6468185432abb19a87a62cac1b59438b998242001240801240401240201190005590005208804920204a0b1999122aaad395a4cc11a35008030bc5be1c9a95aacd5430be1a20d15b3523cc0c14a392cb5cc1280009204009202009201008a80012a10012a08012a0101305048804893347845255a62273443497010061561ac9b53298b254a2b7ac9c28b67743896a91378236549429646ee9a1111154ccec080259e151ca8e1532d4f0caa585c5a0ae449e6a2859d94c522848080784400044200344400342944200009490100625290400212a5000024100024200024040024020014a398839257752b2664844546742301605124ba790c826a687438931a5721a9847b56cbab13ca932c9ba21651148ccc9a211a95c9e1c0480d6661f2c43120c920e9c5670ad92059e6969ef16c6aa58d25090400090800090100090080042851086a4aad6d08874d0a732020042ea2f29914750a92548c738ec842af70c575946ed66b2e530320001b04001c80800480400212333475555277a6462643839a01709161a83b90375b5c5698c4932ab47862c948221ba48326879a15000468100094100464020010a94429a333313d4244991cca2a80982090d4ae054399db34ac12d5b3a238c5165e1a55bc92b3e44e1208001210001202001201001208004a80006c8002290100705156a1cde4d0e2158888ae5914060128c86f2416096cc92721c529ac5da0e6985e5eaf1950b28e68940004908004901004900804540007508007504007480803826888ea6d104445068caab6f520200c72242f71484ab090a57868d2f5126f4d94ce74397285731344a0000482000484000480400320012c82001282001a40401c1412800024e629d4958909550d1ddcca98040224871285f256dce89e218514ee529618b2dae2aa58ccad92602333654749496353a65a015076412a1780a34c9284a8b23756c69c1757cb8b689928b38c1410001420001402000ca50480042525088004252510800425249290400212924a8100084ab4a999a11112b23c43b3e2a49a98080209bc5592bc9b41418b59645245d0ca2ba4e53ae0cd5b32e595208ef56506af24cccd2a6648803204262c8e0f4d7070c90f42c8a51536ea6b2495538b06499712c33321aac21a9134452a1bd3809810b9664a3103ab2938cdd41a63c48d59a3644d0dacc2a54dcb0ca6cf2444af68888f12b46660201025570c873886448634d2f6b172a350ecf3956ad78e471493010aa109800055de4a0c9d2229133c42884b185ab31da0310993acd5e50ab9c493a44d3a0e51a15ce08dd60dd4d11099dd09a2a6662aec405408e5299c21a611e584d712cb21cc4a989469a0c716ea50a2e804466955222286495356383901574120304a45522401b9367a89a1b3876cba987781ab965b9208a891116555e5c90ee4d4d90905aec0421854ef1e082900949a685cda2e26dd69aaf2631c6a5148db29044b433322227658997386573a3617501005124582a4cc37429a6bc189a59a1b7568b69cb7a3868493ba41122c1333a3bd2c9c5b1da3ac2c308a80d018ba0c9045db4bbdacc11a35665a149ac1ae541564b391b55210ab266c4564f0eac6c8728a900200a2428ef8a766e455157098d2b34368f0c5674d3572e7352c246466888a4aa4eec716ea96ad98692402e0c52b30386808e6a9503456f8cd646b513634d314e33166d1482b521ac421ab13314d21bbb80d010bc165a3403ab4338c2d1621e2894d9a49c59d8ad49ce4908eca67644b0ecced0f0a8686020042683052d1674c4c6f48538b757228f0b94eb319752b952824948200109a58533322225657477868433b1494501a0413246850357279b9a184c6781ba964689cab9cab63cb725a412510ccc8889a15dd9d60cc5614058144c915d00c9c9d2a06e5d96e716a25b2a2e286d8dcae6a6084943332222767584645336175010051324ba4832a2836b81459aa81b97659ab697ac6bc25979815554ccc8889e5aa51e298cd8690040104ca2a570c9494e6186d1e9ec652a1ae1259df1ad492e6685c774442862625333b6975545bb1010032438b97a478235985a1b677ac19628ca985661ba945349c15554ccc888a61e61aa24decd11111245ecc0401848924e958d0951a8662f1c5da326ae29f2dae28df161f2ab85555333222287a87a3a79b343444451a9b010061c648b25753422641768ca9b4a78c979a6bcc198b383725ac15554ccc888aa1e61cda9a5ad0d1110a85980541071d21ad480c948d22c699f245da32a6f25e2eaae7249d4eb84948200109488888ccd555722f125e5f19d90c8c65c040244d719a0ad0d494a85231a6aeea45da11ea52e2ade30c92a9852942a01b905316664a632128757108936419aba58062ac4b6593672054317b23c4cb092ca94115a51609488dcd1cab1a5a2695840400c610a9ce4a2c8e219165f2ed144f25dda6eb30596908ea70466433b22226a59887a67573631870100512248ab4a93a4283a71b9865b9758a5b73c4c71b964539e09d109548cccd1e62eacd1595165c40401a549a60d2ed6a0f17289c58d209c5a926a1ee849e60dae7824225557466b2438a6396a785251990100315b798a29852a6924a136897c6413b783b47caa4c5236a012020a44a4aeb86c4644f116aacd0f4890c2d4913332a02e08264972ab213044a831946cf6c797526e997594316d6b0595c284015a8400da4040d994946362322747a656a47969758010051323a884bc672267b1a59893154c4958ab17b8a9b45269821080a94200a94100a94020aa1080a54200a54100a520206e0c3b41991212332aa99a3b38080289242cd5ad9b112b3d40d9a4d8cbd413c54a31cd1a53cc809010202528840021292020644a44426623338a89a5679a75786651554970100913258c34b468535cac29763b721a9cb89bc48712a6b6a24aa228006681000941006540206509cc9a23942b44a19db3aaa1500c810a90d59cb824ab9d45194db25e0bb54145bb2e25a1b544a0901032251109988cce9e99525e9a16545d5a20040144c916212da8d30e49a1f2e6c4ab1d6721e9c49a70aace8050802850401f4808193250c6672888accae50468d0eeeec02604e8a2eb56606d2975032b648d71934e33052c2b504d47934482001282008280408196463435457266239995b78a3ab26010052871a9563836759647129cb8b143529a81ac74ab932749c12020184a241112aaabbb9c2254c354b9b0c1e30de250808049a91be226293daa130e4d5c18e5449b5cc5b565d3b3a492d9090101288401289001288800c859989551109ecce57162a9d8c4ccde1726d004030508e31259558d0dac85eb262685ef21caae68961ed9668ab8480807844002442003444003429442001094901006268d560d0d126dc9dc9225595a626d944c04028d8a712b15def11d94630aa6c5cc951a062eac8c625c9aaea048080312ccca6644452eae9534b0682890f40200c26a4916c6484d118e3752b2a2f499749198b46f26538d38284013a8201324040e284003a82003a40401b14864332222645777736534010054291793b4a3422788b1a9765cb98a66b5a6a139b2358b90281000941009520207241000941000d20200d8b399913222243c1543a29a9808030ab955da1c11ca11acb0d5a3b18c2bd4cb55c64d412cb490a01000252504404225250840422524925180043140043110043108043102043101042c52540404224d111554a99aa49210d4e219e5d516c0400c86e1a9d52a0962db245c930da0e5db2b04e6ae71c49619ed2a0a839b96622268b7a4597545801004311246b7c292b876b8859c4a6397583256a775a13c564329808e91e2569ddd18c8951148d9805c0c606ee1809d0218a49ab185610e5e8ed4e96e52a7209325e6822675a54bb438879622355786890100314385cab2852594429891ba3761a896776a4c3671bca5c29e2280086220086210086204086202085491412222999bad993b2365c4a2dcbb80902bc9bd0816021b1a4d0abdcc635ad3c48ac136340dd41e51521110043108043102043101042848a89129596191208ddd9e4ea49ccccd00401a154f2e0c91d095d069e6da0e46af19a8726eaf05631268aa0884021881021880821324444caa66e786a892d32b395555508640200e30f5236846c4a867256d590ac32f692ed1979168b4a48f150440810c40410914444488866670c92f4d71934e48aaaa6620200c2acb06f248b48e46498ec37135571312d579236f9164f875422222aa91111c99db4b3525489808041d3b53de21292ba12440c9b55bb44e43e4a8de4d621a94c110104225248cccd11088896ad5d6219da9ae00571404e654516ca10c0810f0a02e855a61e5a1eadb1eae5dae9ca90e9844443332222689738a77c5316a50100561925874343a7234ba15c86986ab95a9b5877c6873b429a0cccd19088895dda6561e1a0c569405c145109642cdc924a4e606ad5db1e25aaea1b1606ad8acea70565522233339267878c54542444016091bb1470a593823c3828a67b47658a9a8cb67142a3295a9a111115558888e49e8e8a2e52984c0400c5962a49525ad51c96e61870c9dc66a0dedb231eb08ed268492493999bd31512a441d9baa114ab459b5d808020cd5c0cd9c1136493c2d39e243253b2e6252dcb8b5d29c953004596ee80235470806631748b22a04d8724b0426d74ee6d08d360252349018e9150f2c875728151a43cd2aa2291b33bba319100b81c0a8dc3012384134b15d328c219d65ca4bd1dacd64163cb093486664444d2ae70eec8a94e2cd00200a3064d668ee7844f54e3730cb928b56b497313036c64b53c4999aa291114bc1a2a32435329b20880803c8b90c511da2992536398cc5c232cbe5b3d44d65c29e5500666accc8884484b10ecab3646c32a02006348f315278d8d2a8c6579152436f191456eb6a3484ae73c1999bbba11112ca392245c5c82aa8809b328bc2d039aa1381960365d094a645cd34b2558bd44961cf06666888444534d4f92e8cb5746834e0200f024b536c6498906475162f92cad16eb32f4b6cc3906a9402404058949240412450010c42010c40810a40406a94445553373374a6666577a850971014289120653b49065a730ac8419ba9b62887c3b2b175a9c2a84a012020922100862040852020350a221b319114d4422bb9cc32b88080289925435a52b1124b18dbd5ad3cc1bacd5c8b9c3424d94b110204290101a45110d98c888d9e561a6d2594550c04014689d61312e299c89524c5af2562edcea6205a5ea5288e6884400d48080d230886cc6444b30ecad4892ed12a00282b0646a00e92d4c484c027571370b52e32a6f4f790ed485342404080949199933122224c45553db3d3c332a8a9dbba008029912c3a51ae1b44a52d8933a64cb8dd448de60cb45c256157090103224880ccc4441cf0a10e22e5cdc204558aa81a5a146c9454e5051652dc211f2ae589eac0c91e8640e704808191206208804428d112678d728802c444af152212eca546a4a91646a6c0f8953302cf6d54380c9650273c2804080923324425a594353676b77490169030188631729cb03950457560152368a4a6cb89ac9bb4a75472a9e12020184a4920207a28008622008621008520205d4999aaaa2321216142b5353cdac4300d018b3c39e01a282ca2298cd1365b90d5bcdb3ce44895a295450090103d11004310804290102e84ccd11888956a2590e5a5e86580401d448e61d0ead088eab06256daea195e1a5f116c610df0a58884021480817226664448888f4f0acad306aaaa60340ce242b26072804968a56cf152f50d3723750d186e86e553024040b894754b536562273b4cc73804526aa0171265398aa9720609a608184b5673ba82c548399cbab32849c120208912006d1200411200190a3332556662787b5454cb7a73317446966580100912248685a37c536659b91a4ca1794b97b8a4c2a3b8b3ac2ae208808a202084880001989113c30bc59dc3483b41229d4bae0ca12083198212010bad353c5b4ab448d29e5d84494d090100e8900068840068880068524920200c4a44444cac76666b153288972b0e53434602814cef50d81246885272522d56f0b6a2d918317036eb8a4e874c24040e095333572229827644437385369010086541c427a384ba92457536ca61a978a9b7a9b1265283b96222008e210045402044ca222291999944bb92d4c32d2008038b32bc5cda4191e1ba4528b14d8d2bc4cd610d3411b23ca090100624cd8d5488892a6ede662919c512140401d58c92560e94a09ce05ee51aa46de918722a246d98a8de70480803124444aa66c69548930cb4ea4828ec0200e8270936f0546a527256e92d5316d4ecb78c30b96a5479382404018928845a533366594b23477a22665850100827416937b86cb963b8815a73c4a926c1a9912b4aa37c59e120200c4a2222ab91114c93a9b45d3d1999d100a0418b29b402a4c2a6164cd410b5be4d5bb0ae45b39bcd594f0a0880844a4a1080844a4924aac5266d8b6854a892750d8eeeeef10d110402825660f046e80b7460f238d146430d792ac993548b9376d52b60444010c42010c40810c40410a1376345a9934422258469b3b19960170831229609a748298a3715b6abc8541687a55a3b4c46c579a2210086204086202084ca19814ab2991088d10b2595dd803c3c304e1d80bdc993a8b2834a5210d2dd32a64c51a16310a2cd110204310104246495d96c888cd1114e5ce056208d980641e051219ca808d99086b22d65eaf22d5e6b32e45aa88d72788808211275490b6ad36845308cd4e67232a8a802c0a62453419714ed658f896313570864e2f0d8b92e788c6b401a213bbd4d3a92a22ac4959a2c44480c880d310983c09d2823cbc05b2e421910e355e5295b35a1e4a4dd3090101624d4d9eda95de694ce191111e331195804404c89600b1870d0dc181306e2a65dad4a2c5272e965e2924de984808101294aac9dc2aa31113b35939d5553d30899400a818b9250cab02b1315434a39de58a4c1e43dbc4e5a6421ad3090103225ddca6a92d0c8de1949a19601940504a6008e02de5eae9c184d2254a572f0d945318e1cee5250500810121740d98604c2f6b25226a0e4a7091069436cf214b4ced668e06ac4229256a6e3328e54a581282404030922a4b443c5759a379867c3733365884140100b21523844b627842ca8751396967acbb1c6a98a53c49baa6120208912006d1200411200190e219c52492a393bbcb5ab0b59999ba200c8410a931a043ba99be5ca563294d658a4b546510dad25b451090100e89000688400688800686adece51c9114a2230dda59110ccce05440681905490c41e2a0e15ac993255d6ca9f0658df0aae65c9ae98504800104404245284400084202122928840001294a0000490000484000481000480800480400460010c50010c44010c42010c40810c40410e122210b651112747500081aa5391c49678043821060b36325986249b751cba7458a98675204ab9824800024200024080024040024020022800862200862100862040862020868c431a113139b2429d2d3c8080118aa0d5c149b41449e54ba5cb52bb54ba2bb18adaa3d947111004310804310204310104284889e58d0d0e22a9595ca20aac60c05c18655218208e661aa2449b2e9cd6f32dd14c5169e54f0ae708810218808212200058cb0444d14a88a16e199342ece32466d8f14e3004b6300c026d28b44e8697274b3094cea0965404404108933325856222389494637ab3945a2666017049518c6083269287692b7c43a4819ab15a7b4b15ca27b5a21119d2a3225344592a9349b9bcbcb4a41880801238d49e59a43ac4a1395e2b52d195c0b53e4dc60b29dcd310af070cec5254466688aaaa7560280c2e443920a8606a8c6b16ed3542d7936854f8f196731282404080934752825c446678842635377663ba899510100879126896ac83546263b527ac4c53ba81cbab7149c392aa812020184c4dc949a2112aab9bb3952a0a1999abc8080240b121e6421ad931aa5c8d4653cae10cbdd36455c1535d2090100f0880008840068880068592266e25097308cce21ddd6629d98d453004011848a9b16f1ccea2f1c56a6d126db28610ee0a694d5ecaa0 []
private def s5 : State := ⟨[2114,1792,6176,225,31],(readVec13 [0x90448124052018c04502221108882440a20309084442121050508244111900c106043011802a805082821408a014c02441210904,0x1480a20508282128092048823011408904441900c406103041500a40510260128092048a901440a085022809402a00ca02481210,0x1240910484241114089044421810a0848422]),(selectMasks 0x1ecfdc73fffdfe5e8f80 initialPairs)⟩
private def t5 := readTree 316 0x248400048200e2295000014100014200014080014020013000154100092100152080152020168a82400082200e2294220004210071149442000441007114a50000248000241000242000240800240400240200230001628001641000a2100162080162040162020178a412800012401c45052000051007114888d2ea44646646cccb16ef440200950836d3886a4ac6568352af178b63194f38e7225150d536e657914c09200105200285100288a00104a002849002848802b92226546547c9810ca25012468732b183b9123b65947a405936a857460893870b953748a0ccd16b2604555511ddde6280800c588d91decd6a1505cca306e5a872c9a2a6e62992520b1a85e56786466395778223a4674555473a0160222a19c890627057b758b14953ab196a483a4b38c38a1b943c86a21052000051007114424a32932698867455a3b301415778035ac04838049951ca627b86132897c972a65cb26ba325c49e1595488ccd188dd5167180401891e4694e2d4a4c9ce6629072da9055da61862e9d2cdc9522a509200009040009080009020009010009008008a0005904002884005882005881005880805c2904a00004900711414800014401c451152e945c44ccce0515d2880c18649a51d0cb04c49a82e325d56db2629c2951da61e296e504ee270555583434736338422220180627ba75305302c425cb91a7861734869a691a8ba7914c326b49431f326ee2858ea592191554080284d5ade2f28ee16168c99d26e09d18c6645095d064a1d94c5260414800014401c4512d61da1d9da6488a9680c01048c531c9266896695a0e5f0625d8ead5cda32c5296e19485250444476765677755a2a030081923acb6547495849276381b8169cba2b358915132642158c241000a2100162080162040162020154a9400009040009080009020009010009008006298d0de215554a888e5911b1ab2e1cc0401084ae155ccb215526a5cc5ae31ac5ea49c518e6ada72e2a0e9d2a82a823673447366555882438010082515bc7592647548a1379cb692a1b3673bc918a2794b43ba69a24100024200024080024040024020014ac4434b9111353a22253cb199980802c11a411c265921cba8dd3435ce0bd2dd0ace3b0d4e33a359ad0110200b10100a45482001094a500002480002410002420002404002402001899532a42a4ca2a231b11939ce3bc350080128dd4a3c124dc33c93652d89cc40a1dad61b8d659b3e5d22e41561240001208001210001202001201000a4ccc91e2664888a12eada51e1b005d4c43024b0e5a08268e985ed5216ac5a1d12b1d6e09b114958ea80904000908000901000900800426666f70844c4ad12f32488b2b4c603004e8327720708f85276c82a559836f2ad4994d174b62ec4b5914848080048040011404440aa02233122ed6aecf125984a86f4c61284a8252f6a902c958076a246ed5300cf15306a174d31834c32d34142111bbb32449ad2bb80801209bcb3dd14e5bd133d58c24ab621d8c52c9a8c59a31ca94c110100a25482001481007114a5000024800024100024200024080024020018a09400009200e2282900002880388d1a4b1233aa93113a9a24229b8090430e5d240513812caa51cb0dabe48bb41d5d3240d9cde49a1c495114666d2aaaa44446869149002010cf04ec72a64852ab6582c7356e38e9714d5282d034f26972b300888bb964500005d159a9942b4849ba5b638aa0830bb060cd2dc1a124c52961d29c3922c5140254e1240001208001210001204001201000a61520cdc889921d6aa99cda1650c040084a68ef21e8e54aa6c715a91da5472e13186cd1e1b26cd2d8a889040009080009020009008004289290ec7466a6b0ec90445134ea880200a24a5974e8a4c676b74338d0f034d26f8f123596991652774d4c48040009333345422226ac7a69b5497865cc349501709a8961308329c4322bc1ca65b786b5a14895167ba85c42a74bac1290400290200e2294a000049000048200048400048100048080031482500002480388a0a40000a200e22c692d08ceaa4450ea68968a6ee026048554316124e10b2a8432d94af19632c74f0c979472d70394b8d484999b52aaa91111a1a44a42008041bc13b2ad192152ad90db1d4e3ce3a0c5b54a0b458cb3d25d4d0a8aa6cd0f04666eae8acc8e7002608a45319760a740cf1153428c47742eb885291833434d2f85733c19b1ae2a431114b21ba9c3a34c8080399594656599292d4cad4a38c358b623d5c38b1da45250ca3dd01240001208001210001204001202000a5209400209200e22444694aeee66670a93490f2ca202246d30f964ef472f24ac815971017892cb520970ac8740b68c53c432c23a199b39ac23a4b280b0119154d4042021a9dc8dad3b65e340d3cc3a8dca8a5cba14c9086a8444ecaaec706c7308802806e45303409604a96796f42d135230a6ec2eb730d4b92e54928482000484000481000480800214904a00104900711414800414401c44ccd0a6064458889110d85e81401ec5da0e24cab1050a96de58a32e69459e6a171ed996e10c6a6680000a8bbc41111723843759653b02174152018ab30382694c77a8963424b9a6c268a7403c9208cdd1519609198dcd515d805008e4aa6ea00d95230ee18649e8856192dd5c726862ade5ad65074668ba22239335577a596c0100532419628c63a3625ba841796c1b9847394a15bc77c8275a961de5160ccce516a551561a4888804011c989f20d5ccf0a46dab212a46192d51a06de6a324698eae7090100012a81000849311299aa4dcad339bc22bbc141d3341809025a40de6015381b42433d2e24d98c3392cd2c8dd62e0c9d9b95612f2d09565156eb2a68886aa6ccc020044278916b2c88cea8ad1436658f723144652f15966f50cb93c2a04002a0200e2292412800412401c4505200105100711357568764741114345353a6c02001821b644951cca454517a6923b86723ab893278b69a978b3c79c088a110dddd8d1a5a5555405009c4d59e240914129d4ae85a5e0e06a58f2db26ea31228eca4874776662223a245295546c7016032139ac9b07a5068a27ab8413c9381574bc41b289586443696116a9d5a088ccc91952521e6180680d62f26f2c28c81ca49c5a1692f1c552269916f05da4588ea6854a33a7a97c476952666543288801012738c8b30696b0368149c2a5bb729a54c21a794357cb45b29e143adb3d49113ca32a224a2b31c180801b892411b59253629d48bac5b5e398d4c60d24ac5cd6129dcf0642c888000264d0e6430ecb239694a0eb2e8c0a5491956d0624d952e477270ec39530417201a3443bb9a3b635a9292ad11a34c809823c0acc504ba8435bacce10a1d5d8d6124b59641d58b616550124000120800121000120200120100114000b20800510800b10200b10100a980021108000908020904020901021e5048808094128000250dd99a221d0da5d4894a954d2c04c60a8a299e4317180a081c56690ec72dd0ea52572e91da6f2572e290a375664446553493786958016022289a17b0a5406484cb7231659983bc7a17395178c9a43b2a9822a0c892a49dcd1955598d1c05815095eb2e821d809a255ec4b24d0e2866d30f2c5e05a4c92e16689200009040009080009020009008008a00059040028840058820058808054c0006884000484006482006480806f2904a00004900711555643627b336292894c4867aa0130528c5a920538032abc5a9614b78c64917b21894b6c7173a64abca4089d94da1219d1114ccd9d405c094a84a5280a300d250c6d94e5ea7228596d96c5e32e24d272e6059544a3666342227846b78b3010058227519425ca642c68a937168bca13b9751b8437a9ca36b959c211000110800d11000ccca0000482000484000480800480400260001c82001241001a42001a40401aa0001c42000281001a82001a80401f9412204a2504a000094148000249999d0a20c4460d19ddd0e50140048566df29d851f1a1c5608eae5b2ac94d24e96e52ce0b28ca6a280374465552226a7433336501608249115728042bb953aa964837bba7c987a8c69c2a157438b996215119a1cca88a51559dae441014ca686d4f0509990456c20d1e681d68e31e2a6dcdb2e5a49e2601111b5b830000867a3326a749c4325729b105410601a6765b893c2395a7268a95873bac801c2b9a14100014200014080014020014100092100152080152020160a82400082200e22942200042100711494420004410071149290400290200e2294a000049000048200048400048100048080048040039482500002480388a0a40000a200e2288a974a2e226667028ae944060c324d28e86582624d417192eab6d9314e14a8ed31714b9228771382aaab1a1cb9b19c2111100a8493c58b9829d12c9448b453da3c0ce325da654333d8a511d624a04d10888f552aaa666f0cae02a04646349290a0871563052d4ae59702cf2f5236d78c8e6cea553022d5bb39111999aa22d34b5881810a0c4493d9d3a190dd22cb6405cd42b3a853645cb63ca3192cd1240001208001210001204001202001201000c598d9554888a5d0cee21da92640400c95e04da94988e51c662f28726ae1d228ec711eea3114a519678904000908000902000901000900800536c7088e4444aa8ac68f10ac6af20200645839726a9053473742f8cf4c3396636e8b4d0d5690e8cb194448080048040011540800424c998d128a55dde1519195e8ce19004009062ccad9e9231d0d44c9a6ea68ac615a26d5f0c66295d72a690846942553963a244656233301002717b5ab8989a6543ca1345721b825694bac89a8167243799624020004aa04002a0200e2268886ce4a4504a84e866ad6ef0e80032300d9744e91413640f62694cb918a536d42d2b94f14736651694c22d3b1b193c1199222c2cd3d80a821890b205cde1a9a5b4394a564db392c5540b4bce541942b4c0950200150100711b54433a2c226a7754594388b6773553010092297c4c47735b287a416cb8981c49a26b8a169c316b53a38aaa25651d89a96e0ccdc9121994a6804009e44db126ed0d990cb2dc6a16a60515cab249617228ed2ae707b3a53924699467732558883247010025b1c8a8799a786574196b2c3635a1b422631cab446c84899e12520800520401c454a00004820004840004810004808004804003174aa359111152c932400004325687bb1c681a0a6041062975ab348c5294a3b59c837232879542c70a024100024200024080024040024020014990b19080002aad9dc90e4ba455bb02a14ba83ac89b245123140dc9918a65430b61ac9ac084a120200120100044c9c4c980002e6d55df058a5cc92169c2c65211ed801d224cb1a86ac8e245aa0964d870ea40559e70900800126666cac4a44a512f08914cf26ea20200964d315478c648702f34b7972a304ec8a31934f42f38496b4024321432000066669b8cc1329b87432756aa010954876670c7a1453b9258329ab4c321598ab134c8286a41dde6164d998e910c88894d9c0601909449c1d9510ab0e46e296b2e4560d068e26da1eaeb265049482001094a5000024800024100024200024040024020018a877743a662622654369885b374010029151acb728a7c68a3589bc47cb915a3442635b9b584343cb2a015556088cec9ced90c9e6d00541e059a6281724994e5c60aa6d2f28659219cd2ac86ea8914e50920000904000908000901000900800528f10aaa4e4466d094b44cc602008a84d2310a6e4ad788e335030f97448e346d2f572c6a47312c48200048400048080048040021333354822224595469759a67301006212a9bb35b32386174a85b8a41b7964896759184a7436ac9a240400240200089b329a25592bbbb2a1233c41b2600b81209e455b38244da4289cd93528953c9cdc294289cb133e2cf1201000251110ccc88899e29eea616164d0e44040189d6a32d0c8ed090e2e455b1d945eea245a1671c66f0d49a88444433322225cb679b8ca37a869a361701005354a92246c3922a49a61b5788b1c67a518b967b7318965ca81290400290200e2294a0000490000482000484000481000480400316979585643a8a4533922224867530100721b16b395253ac299a61b847764a5c8ba87964b3acb84327ca424800024100024200024080024020014b2cc1111ab9a99c33d2d5222009021b250cd811b9c20bb64d2dde2b0bc4adc8c633e1451aa594c1208001210001204001201000851120ccc888a99e1555629a5d90040108cadcd524d495071ae29e6605b2e9eae459f22b22dd952e70900800128b146664444ec728b510f4b73268a02e0a4c3236146473854774990ecb12a82cf691374cf18946c4944222619991113b49bb2c3445c52cbc04db0098c82543912581a110660cbb55abd5b42e48db654abd1e5a29d509482001481007114a5000024800024100024200024080024040018a412800012401c45052000051007118454795222a3333496556510302146b17243b1a3258a684cb7980cba6970a5697847a869b53298155558d0decd8ce1088880541c8e6046414e895c9a69a05ed2e0de99251aae31aeb121272408aa78924642242555769b40100352331abba2c957496a81c9b77cb813468724c617c8654539419a5b088d1c94cd15215a4e00401d148626b1898928d9d7206a6ee515e0ea856f261d286cade589200009040009080009020009010005304b0666c8e8ed054468a92ae602004c4972b126c8856b42f378d8254af70d6a3530ef523867973448200048400048100048080021321432100006666984949b2321775ba8060852976670725a318b4c142b3a98c91358a42451ca19c9e24040004aa2a99991114553aa61b2c5cd4a98a00802193544e2d599311bce0bdc523da60b2c0ca3c5438e5b2b5d2088886664444cf70f2cf90b34b9546ec20200c68b52249786564956aec391338ceb1570e34cb390f264a7504420002420082410082404082152080049080329040329010328549000048200048400048080048040029a9a697b222856257344448736650100b2341bcaa6c32424659b8c76313958ba7a519787891c524caba224100024200024040024020010c3c21a911132d1a25cc29b3b8080311955bdc625123a8e34db98e3ac49b5348ac48da52a1cc64c1208001210001202001201001208004a08020a04020a0102104965960d4d1ce1111c88a1a680400d18aea5a6d90ca86c9d6a6225684dd95c6e25461f110b14e6088400048400648200648080642a41000a40803920805d20205d0a92000090400090800090200090080052904a00004900711546c762222333958454ba78013042718a74b30c232496159a8b789a514765b61c98a9b682a3659a1c99151e2a120ccd5259405808d48c5ea5a010e326adc865946611c96ed6469ead0c92daa406846346357532224495980180729ab9a14850a2b243a68175b1b369ac7c64973851c247b39224100024200024080024020010b2243c91114aba1b4552a1b38080211928d5a65d143b9c48b620cbae431c5cbad1b50caa29dc4c1208001210001204001201001208004a0800ca0400ca0100d05a119d58d29d4d12488894dd40400ca6086a21552494e5869f2c6f1a69ced9244e9eada196f1260904002482003484003480803884000482007484007480807844000442003444003b24ccc8846666b90cacae9193528ca2aa602012e4b13768c69466f2f84c3517042b92f4358b714e25098724d58003 []
private def s4 : State := ⟨[2305,2114,1792,6176,225,31],(readVec13 [0xa0450128054019404902421208902480a4031808a04442211104881424211108484141420910446403041810c045402841410a04,0x228112088843021410908442901440a10504250124091046022811208883201880c206082a01480a204c02501240915202881410,0x2481220908482]),(selectMasks 0x1e8fdc73fffdfe5e8b00 initialPairs)⟩
private def t4 := readTree 839 0x250400250200e2295000014100014200014080010a82400082200e229422000421007114a2100022080388a49290400290200e2294a000049000048200048400048100048080048040039482500002480388a0a40000a200e22c692d08ceaa4450ea68968a75802605655828e124a10b2a8512d436f97832c74e2c971472d70f94b8d48519bb4aaaa91111a1a44a42008041bd933d2d992132ad946518cdbb8ca5c534d20b418cb3d2454d0a8aa6cd0f04666eae8acc8e7002608a52517610a6f8cf1155228c47638eb485295833654c378d733c19c9ad2a631112b21bc1c3a34d8080399590cad319212a6344d238c35b0e5cbd2be09dcc5242dc3d501240001208001210001204001202001201000c4b2252d09d55e08ccce9629d6592d00401890eaf0f2a908d4d20495ade4a6c55a1df05ae26ae705e15a698904000908000902000901000900800529111143cab229c2ce353da3a32b499808019118dc5612a432b98bd659a4cd38ac5b64250bcdde4d342da5300001668cec642d570642ed4b2125788b0b08e0ca20d62974e70534e8c462f251428674f05812c2c1a3223d2b99c9b244abb9111008031a13965ba4ba190cd65b2c4e358d42dd0b429cad8d4e3644e120200120100044e8d91550888aa6f22215111a614ea8d52c0400ddb21062cc9295c8a2a692d719ec5f0ea5b06de25d8726ca4ec090080012a81000a808038899b9ab31511412b94b24a4a53c1b29e1b00c0258a499581aa03641264d2d8c3b3e092cdd60c49bd5dd33ae557068d10eee68ed8d6a4a4ab4468d3202609102b2f412ea10d6eb3384287576358492d65907562d8595402540800540401c452482500082480388a0a40020a200e22444f8a68970c688cef26b2b13402c04e543181649526e8925758c6b0e32a6d17518ca33567036f934011111a1a44c19bb52aaaa4a00804193b3cd2e11a5ab5a9659c0d4bb8a5c4d34d0a341c8b3d54b0eee46886a4cd2d4558a8867240320b56d50f0a0ec6094f785662a9303931744b842730e48314d3412223c391c9bb1a1353d42aa1180a0abab35486021acb85850e15cc22db1bd49610cb1de43dc564e09e226d14c888d1a1e952a509588cc04025f18c62092a12e60ee84c95d85ae56b1d6f2a5d90eac714a80913a4432160003214b92ba5768839c05410655302458173649a3712b8692b6179a8427a090225159cdccde91994964b089e2190ec0400d60ab26d94c9a1d6ea451e2d86e49316b052e9e4d3246a2e9046b2894f10a944664e8c6a44ccd2f20260a922d96c1904086d0d2a34586f756430b2ee9570a9342f974411b224491a23ab3ab29acc400a01b4092cbc8322825c6518c3d14db3d28994935bd1ab8c5c908738f397286eb11044e48650aaacccc02a06ec357740d90050b04cf383496782f52696792e254938b4b4c24a41000a4080388a92000090400090800090200090100090080062904a00004900711548b5362a2b393347645559860170252918c0c3037b253185497a6b642198a4b817a69cba46837b9e22a9e2491908909555da7100400caccc6ad689e56925aa0726df1ee04d1a2493185f219514e506696c22347253345485693801007642189ab62624a3675c81a9b8945b73aa15bc9875a182b79624100024200024080024040024020014a41bcb1911132d59accab5c222008043922d94a54a94a38e1c355d18acc33c29b8e5b3389dd1d44e120200120100044c998d114955dde151a5a5d0ccd0c80400a145e4e99ed22568e44c9ae92acb0615b2ca5e206692daae8890080012864c2220000eeec506499986ace28653794820b2a12cee338031048d74a6d664914b7450ca69042f4f94c2540800540401c452412800412401c45522d4d8a8ace4cd1d9155661805c094a247030c0dec94c61525e9ad90866292e05e9a72e91a1e682133000216b4643317c76b85ba23704548034c038874125c96a67125ab9257169a691c09902b13088a0d19ddd515a65d1805c0d4c8a46831c096165329a6de2d8e055286d0ea1b15865e48789a22225596a7844446c533330100984234c2a3822439b7a1c68ba1798c6c16ba9578b176559821e128c9654a9d48d111998c9d40400e13072da2a69d991d4906a6ccc5d66e094acf20a58716e60954953852784866379294b3ab2a010029651ca3b8ca6889a3597124c215cba7387615432b7c479a12520800520401c454a0000482000484000481000480800480400314c686f10aaaa544472c88d8d5970e602008a42516ae6590aa9334e62d718d62f524e28c7356d3971474f4c15411b39a239b32aac4121c008043128ade2c9323aa4509bce5b4950d9b39de48c513ca5a5d4b1208001210001204001202001201000a5190a19080002e5a35cdcb291e438d320432b825c60343e1a954a25909cd2a909bb251b90ac9484d0420e420420670eeeaaac934a0f66864ceac6ac184375305020937428124717529070b14480800480400112222666544495938376433357b8889010056218326c29364469a1b3c475cb9a158787ba9cb1ca783aba42402000499b9b4a9211212541ba9ae343a349c4b80802193456559a62c15ce4b0dad3db4a893a0c39b4dd0d4625cd40950200150100711489c88d5913258d0de2149559e6e28c040114a6e29708ed6114ea4dc5ae32c4a9e59c71269ada4721ea8827289534433343687685566010023427a619a236c745b716859a1b5897a2c83a14b9589bb921e0d1915925154c88899d68ce0c0401891cac4d2a5508ee9e05b24672ade199c6614eb16e61ea604349675822223743aa6535a79960140582512990425cb5a96ba31897c168437b34b68c381a76b9a254e55214998d9f12e4ad10d29c9c0500ad94721c2992f22df165c48e885662e8e1d854d0aa631e7049482001094a5000024800024100024200024040024020018a412800025052000091111c847ba600006ab24c443759152b62978561080c31a40a37294689c8a237b74c2b3839a763019e1a895a5b1d5111154cccef00402d68ae268e6931d170d071a1ee89585e24658a1c9459e10ca506528cc769a44443335557c9017065a2b49a0b5435c34a5126897ab6917a8196278281b934329619111a08e4888c9d5e1ae69140500c85ef269c10a421d2ae85a316ccdc5ae96588e255946d5d2609200009040009080009010009008005242e842600017698f27276cc884b174f82acac0f6076a0687058f343842f0735504c9308254c521384820004840004808004804002135339682224644b5357a5247838301005962a7a98342cb2587196ca4b8c6175a3b1978ac471b64b8a024040024020008ba222aa91999c2cb9329db2453e22b80801290d424d2459ae21de30bcd1d9634943c8be5345a8b4dcd5212010002550200109489284f2c666645948b2e6af14d7880240a82ca301484e7690738f64b278d0ce2b95792f0d545713174422994ddd800192888d48ba561b40452948b25b90330589adc9d23941d14aa3c3a9ca00e29e3cb18f56f2e0000466422336b47408d7038d24a887416086b22950c4e366ed530b4ea53064a062f2c2540800424cccd161088a5191ddd69aea28a561ce80401ad0a9f1c8d2b2dcc8dee105a495856a2e7285962566072daa0a7a87259344452236676524348801a06b98141b0a460823c687cb3195279a5cb37a8b5537c2969a28e96270888e149991ed1a6550de00400e865db12ea26ad9092207099d4f146ace1d26f1d449592704a41000a4080388a5280001240001208001210001204001201000c504a00004900711414800014401c464d258919d549889d4d12114dc04821062ab2c24b0096552f0d8561ea6c5a0e9d85229ce72e8cee678433348575522223834947501207386b9650a32552c54a984317a61b6ac987a41789a16b4cb94255dd998ccca0d9515d19161c05409849226a81e2c194cdef049262b049295e612c4e69b20b2e6092000090400090800090200090080052d4944e4a6866f2b710f0688ca4c0200b525909747452870512d42e6aac3712f8f882cb756d8e7393c4820004840004810004804002133938762a225255768642485375330100961454cb73546a269ab19c68798a1527471983acbba8c2c3a2240200049999a2a11113a33caddda4c332bc9a4a8080518c4b1629b1121b15d30d3e5c2d628ba4c38cd5e3e423c5540a81000a8080388a482500082480388a0a40020a200e22000064a769622239971484864d22c96a6f00ca0300b836e1247148ea8e4b27150752e56924f833414931c9a422199bba929228080290b32bd4591d153a15e09c4a5b5b48e2c5520cbc35e3dc804c6d090a948aeec4c6728aee02e06c30537940cf010cf477443892b90352a5682772b9370f28124e5b54ca4b31aa92c3a439c3900805b0e18d2cdacb552ca1bdc516565c3921c3b0aa1943b22cd0cc6cae4a506f28d29548a94ae66402c0713718b40d08d6b46e373855034e8b256b73826e482f953823a4bd641111299aa331ac3321cb80805953ab434a12949b135c38a9de558ba4d46548c2398e45ce094420000949290400212a4800024100024200024040024020014a1b4442aab21c3333bb924a949dc9e00802313cd58bd42ac33abc1d0c9265a610c9dd0de1d24b155e462d41208001210001202001201000853b13dc9999ab522222b4d4511100802dc10e42211ca19a158bce2b454a8c35bb4b8e2e45bd31d64e000042a42a2430f2ed3014954d91668682a036f0c0d64ae730b2248c6e2a6412519212d18480800480400114ccd4ea8444af308d653248906eaa02006c6337968cf2cb284d0e3864b48af516723590e91634b06540129a43cbbcc1b35322aa941200a8919a3563c138598283125d6498e34bc5a44d38ad25cc594a120100025554ccd1111f2ae4ad5a26a30a1cce1c0401d486a52cd7114e7118e6e1c5a8985ee28a6861d95a6e908e98540019a0400250401950201942870ccceee492a527726c879110aaac02008e597432d0b4acf0f0b47242996983247753877482558ecb4832000c894444b1488890af3326646caed510a3330c0200c6652e95258872870e2b0d597782d4b0eb442f95638eb8d754480400091113240000b375123c842547532691a8c504959016261025c43b987aba234758248ba773ab7809a18100644a4470a6ac890eae8446a66490ed335714402e0c6c3533618e80a508738369452d06b3754318f6b037448ed50480802480402115536642743943a785a7952866010023241a1b659786a995648ba72ac28377465b89341ba5bc962402010482201900888c0ca1b9d9e3644982d2543b934a9622dd9a289cc300a4b953044bc9603439958c5cd0c0403225482001095240001208001210001201000852e1d49999a4a8d10c9dd1eaa165404026cc729596e5989299d6c5cc93220c49f1672462ea2e908e2809040009080009008003242642800012e870572f666282cad4f1040ea346c0c6102a847730f642a8f35284b5916923392c480400094447663338a784696585b4577010142262350a03470a689367b91a5c72c918ba15ba49819b7b39a14420004410071149482001481007115240001208001210001204001201000a5209400009200e22b6ac86d4646745250e8e8ccf100200a5030ac6ea6d58504f334c368f04352b698f874336939568f7403331aba25c1c14a29d3b9a80b832216130c834383cc255589649a8c51d92e1d4a2ddb8c145ca0b6ac86cf266e54514892cf0602612b0450ac20a740850f734c368f0c375258b5628ce735899330482000484000481000480400214948acc66f2d3916a8ca6e92444020070e516e24996d874552a2ed7183528b17742a712f294c84738111329a2199c4babb23ac808021c91438d511a3423658cbad40c4bdb2d3b1d0c4ad5ada47120100025554ccd1110aeadad4a1f25da9cce1c04009586a62cd7114d3126a6e1c4a9885ee61b299e60854e108e90540017a04002a0200e50201742904a00104900711414800414401c44002dcf18d8445ab1ee510c9605431c124ad40594b059c0ea1a52c891ea0e6da0e5c9284e92a5833354947745477286665010037232a698834b9b77631b52a689624195a8b18a951b4a28c18e48918dd5d619a52d21d40540d88cae8b02560099dee85a4d23064d2dd69ee06906a616403372528545256436a94967830130a587296b1035a0248caa916b478615c92b7bc486739b1a94190005c4ba192c1333321b3bc62c2d1cd4b888cb5a80801b120d58dbcc63b449a1362d5c12e5249d64291da5d0bbc9560c0402e25482001095240001208001210001201000853a44911a99ab2c1bc4dd3b251280b02c10de210229811d1d650cc23b1438cdb62d45cba30cb9d64e0aab644688506cec513528e02a064e3735780a8c04ca93036495266c3136f56f4719028cb204820004840004804001921321700006743bbb6744192857a3b95064ca380840b8b523169aa21537691794a651241929424020004ab1aa211153c1cbab231c24ca2808039138e4a51c5da14134b0aba49c5bab51b0d64ac58d1de4c108800088400688800665288400012925208004254a0000482000484000480800480400294904a000094148000250d119d8a208c895166e5cd9405c2a26963302509dd0a250c59662e9586ace08f069adadc54ca5a703333845552222a4987594012063471765b083292c5367b8a159484a169168a7b9b784a59b9204446d9f1c0003196d09d922428ad4c96604d04221c1ee8e550adb1d0959b0e5cacd15a90065074446925832334795a52ba301002456b3867ac43b6482a1b7958ac681732957c1998c1672ab961052000095448b23332622459585670170326491abb094232483918bca5768a75169b5a19785c78463920d111a955499510ccd80580d08a1c8654291671d4ee191ce6a8649ede285a646e0ee22090400090800090100090080042e6ee8644510e6e92cd0c926aaa02004ed578a52ecb164cb37438a87146e29363371886335708c538480800480400114444a83b6953367892222993ac54a01207651754b904322c9b74c1a685b3c8763a96817c61a5893c2a224020004aa0400212a8d44646ee6e6d30b0a450f28c888020166a582957286514ef0934436ad8306acf379362d55192d794414bd5322225b9941199b3aaaa80804213458de52a19ab31a8cd5c163e54b3938c54da0bc9e4cb0c80007408004c04006c080068549561918cd89a28d1ddced21d6570804012ad65ec5f15ae31cdf306ea4c91218d4a68a85262865a0b290540003129482000484000480800480400482001294b06a8c92454888446b0d2d6ae020068a434f36a965047702952cf94f2270cac7152f38c2f46f73430a238c8db03d98483a34532c89190564625b9c420815232caa0839319db84abe0aa194612020012010004651915c8888e1d91562d28d940600d5086e88121dac95dc54e26918e9725c6e58ea245d8f2a509008001286ee9484444ad0a6ad74f332220340c67083620e53044738a94d36ecf8a87568ac3710b584cf30281001894444555176a88886a6ccea67714e52a6920200c4e26956d04874576c922e6cb9078af12a319350a334f6d95448040209122214100037629286b48b999215a7a6083495b59238405059a8126074a6179813674b71c368c9a141000c4a90400212a50000241000242000240200109d249b952abb1122a199ab25c943808041b558e4c6492bada9b8b1a63d12155cb645c50a4e0db134501208001210001201000648518840001de10ae62f18584d6691e08dd441acdc02c6989526e14865a29311968a71e86025090080012ca8ace645048ea6cc47510f2aac02004c68359370af4f704cb22cae487572788e3189719345353428200028400028100019504800504401c45284400284200e22944200144100711492520800520401c4524a81000a8080388a54a708864c4512cf56ac4eca4b26860200f09364390d492a5676631358ee2d44b711478f2c898356aae74c2ba19d1ac42315c21d111bb2b808034be418c4dc1193d0ce5b2a2d0ca5bb35d09ca2a15d2c1354d0d514a92b30468668a84eaf0cc4020086e62d39494ea6d78430d342596a708b504379317852e4eb382d1ca43bcb2c32d3133199a122008012a136449b3a59b9a55893acc0e5315c4c28bd5ae0cc51dbce14b0eb2c56f0466664f16892aeaa0200c6838ac757464846b72d824f194a2ed12836d513959284933c2412800412401c46612561c9888ccd1969dd9e89805c1148ee4425edce4a0da052ad72a605149a0695932572e0e9e6852554849333576667773501502846218a35704b636ca92183b1b89425a93b76a4a19b8a8e19a5888a1d5d5a0d8e0d1100400d48c905918e895166e87255e305cea26df2586e29691ea4049502001501007115565793222268784a447a5635350100692484cb54c2283ab1983766c91a7b4913a56877bc19a2a39e115658cce11e51e195e8888805420c8c5e4160a8ec9c6a1525aae05e59196cd1d2e85a4b1a4877798593a5367663a443222201806542127076544723c9b18a5cab1958341a839b698ab96a9415555e118d0ea6a91191e0c888805c19494a68152f0e8a7062cddb2e985e26c530da6071e62ce604950200109688867745222245754c58a93a338701004231bc62855728283916b7ac43619a4b55abc96a961b743aa20649996ace8a58194c08804451e2166c0dd291858cad06e95c064815e2a729660dc30c98b065028625748a8676354ba333722201004694918c3bb5834b26c2a15971b8647a98a96751ca33b2960d62a6d098aa215a50989dd50ccc0401a1c5f2a4c890dca4da86d325506ea571a615a9d6906e0a6844483332222b8a5977693765868ab0976501319204bac24303242c01c967ab5ab7865c961cab9578acb853ac12a04002a0200e229a515cd08889ea72da1a0cd55511d140401a48f04a94e0e549526eb059cdb2461eac6119ef29ee2b26290a3574344587226aac2234375650100b94326b982c34251c9b765871384b698ab9157661a87cc98168e521de59619698998ccd09100400950c9a24dad1cded2ac49d6607298ae26145eb170662ae602667a378b923444433a35556829013064561cc46304855468179b2cab9ac172878b1a932a78999a14ad2c99921153ae25e3361a3c9cc33338c0880a82431360a81bb1655bcd2a41c50cde1224d5e42bd59cbc63958088886664444af0d332af0d56672c340200d864950986525296f3430ad16c34af8f4396d0aaf6790b4024a41000a4080388a4a81000a8080388acda93a1999c2cb13bbc11222a2808051a340d1a9399ba4e545b930b4ac559645c8b22db0ce4165cf106cae444cec68888b4a6cee0200724428b30b8c48f82b48f67572306ed17592b7522d0771241bd3441112d3a1b44caca1b380801c1120ce1cc61438bdad43235ad0ba19a53adcb0db2acdca0ae6f2944444f0ac6888ccd06ea02007244d156ed2e49074388b6cb6923507026b734f36350b7301999a2211113cb5c4bad33aa1aaaa80c831910ad01c2291a50c3dce3460cbb55bb2dc53ce0d433a4f0888866644454ed4ed0cf4aaab6d02a029304a07604866440ae2d59173194e2d37522d6f90f5392a940119129aa2224139b3cbab41d655518b809034a22d40132da3530cc3de1cb98da94418be4d5dbc8c2b510929040021288886664444f74d311506f0d2686aaaa40360c8a2b45884068a519231974ed4e370d938d4f2af22774ce754222219991115cd41b2cbab29a1aaa80803438b2d125e1a11624e0db43d0cad43ab4e543c0d49d394f088886664444f36f594e6d170686aaa0200a502cb2493864848b230f94d778350f2ced6b5947730e7402222199911154b2e59c363bc34d1b0b8080293aa54921e19391a4e30c5d2c58e32cd0c5cb3dbc0e4ad109482001481007114950200150100711656643325229283a8a8897ba3646301005241a87268c3672a6b14c5a934c51b729571849ab9b37875a212494c446584c91514ee88001e1dc0726d8040f0e68542896192ce2f1965094618922898aae50432511100007bb2a9ca9754354368789b02961b5661b006138475ac28c35492ac52437a97c1b39a11ddd0cc8988d6316095a4d11d05a004021daca14dc8e8a52851d66ce706a2d956da0726a46b32927843334569578a234656a8283bcc6ca2010179845ab70a360896b164752a38159762447cb928b9ab2ca008ccd1109554ec8dd9161d60a618d086404018ea96630d1d2715e6dc8c5ab1887226ea3286dc99e2d1a904a2100084a4912088d98da56a610a8e6159ddddc6556ce0040109896ad125cb1991cec66b2168662cd714c72af2086e9adeb85020201286a222000188b8f13032872e62286c5550a0e52ccb962a00d7048734eab672508e856750e3681033c45000cd0200128200ca8100ca148ee8cb044450ac8ed2b0f5666602012c6d3578e46c564c6b49632f16330b9490348ae98314a73033ba44ac1db2ba3c591280801a121b5e4bc3cd1538d2d9b24a8c4d9b2318d2910c2944068c644a90acac46671056d3472cf4310020126ea9351704ca73586832e59682f4ac8379516d944e4f34828200f8944496322327a48996b8745aa8175a160140563235ab4908a229a1c98b67516c5b7735c4b97618ccb2a2140807c499388880001319618b4e4e5c589932cbaa555b84232db8a8b0062ca193543b9924dd432193cc0e304c520a21000a2080388a4a41000a4080388dc299a941144b3c9a333a22529ae0bae300803c11e5512359b2122ca8e55c3be448d15c4a8dbd1b5ce24ad50a0403c24e68d10888999d6521d6150d8d05c0401e494e1699c9194a4e70612e9f29c626d46af25ad061b2a708a0017a04002a0200e50201742d264448948af6ad52ca86f271100200c58517026a8574851342a6d0f432796eccb828f34f378b3421c11922caacd1919cbab133398b2d8c008041b123dc561629b56228cdc589cc3b10a452dbce253cb3d20a0403a25918e4d488916d1dce0c961acde5d8680401e4951ee99e0da89ec69522ca6f1204d5862e728670cab28884400244200344400332944200109492904002126f086c44a5098666ceccaa9290863980200e64592b748cd2a468f478331718374e922b590f3630b4d4f4c28200e094444632222639755556938a7489015084271bc2045a59248a98b1763a7c63b319a8669ab373589a14080704a9aabd21114b22c3233121ab9abc00b045118e4c82b565959d5bc8c1258c3a1b2a0c3cd5e3c931ce1180023408004a08022a0402284d8cd108889d596516ea1cd8ea004029098e9c9ced224af26e2855da2454db1c6f29257062516606266443233a3a7747859541555a68601009b52358664b6375921a7bc8ba231c891a9c4b8712a4492a0140800c4c43219911134a52bad9aa4c43aa8880805b9232c8d461c1154dd3b2ce220e3cdc328d9ca3c1b151cf0a0800625899910c8cdce19656ae661dd8555cc04014d09162e5ad298d5eac5c9722308c6adaa47211e72b28a804c0800425250480042525088004252510800425249482001094924746e8aa84445518f2d2a888d30a7546b7002006e36c83927694ae4534f498a4d1162c7539396d0eceb91652760434a21e2bb2111c22b112cc1bbb80901a0d3ad85cd13a1564b8b5bac619a8c4b5d41b5c2a0e3315cf068ecac4a468cef154a4ab246967802e16c230b014f2b8cf45577950272872b8490d5670924ed8537401949bab42c45125c34ca92aa19a5bb8080130d59c3c1e2cbc1c4b948da5630a2bd9565a54b13620dd2d2067068884444ecb094f530d6ae73562aca0200a424b888754878487936e2d0b3436ead0f1792d0d53786f354249d1d15a0ccca94d9f088ad2611e952580401d90b28e250c964ed472612adae187169d469a268b06e1ee698555428373498696466777232201003515b6a275b6277a21a9cb3489b1684a398c58c91a43a29604461cacccc95d04000116ea2a9a418ca2914d9c54004c68b21e4d2ee69149e1e6d0965e087026044444f10c96b0b4c928f28acc666030064e4722164690cb2734e2b16d834b6f28b952976350cf73412221332abb1bcc31ac3c00b01a0a19458523cb42d53948b59cd8939d413d2cd8cac5c5091a2233311129955b1c3d243cc3aa30e00801d8ae514b2155b52126460bc9adbcc5e555bac9bc30e29bc530b092f26e94d07646f24cc4ab00320a82854360b52130cd6ad62e58864e7159096e7594d07652c1ad2de213149c52da1313baa19980803448b8d4bac11d93961b64521caa34dc5452b23a4b8e5a4d091999a2a111134c4bcaa5a43bab651a4a808031a8cb945192621b92558d62b43d42c8e5b30e5d444bdbb5540668454e8f5397620442082066ac50f2c182b786a46588b66d0082f3528c2150ef1528d303652c23a264c291513b5aa42d2b5b99998080120c1b159a12a41b9218be544b2b54e0bdc4dd62b0cb3cce092a0400212932342acb9999a29b5c4cbbbc52111300a0118e5d29032b82bd9d156398cc5cd8b526444e5a28c4b561520d2a5310a4710eef24ec666888802004ad29510778e866e963952ac4d923456a4a2f56a36d9573021a242b3b333c12ca9113a51a1980802b0994c4da315d549dd094abc0b9c2562ae5bcb53e0c5dcd0cccb5276672ac8cf4b6af28444402006c3698648c6b85087443138f4a94c2f312f714b42f1371342aad9494119a3cbc12225b29b1c00a04bb58d48429a61a2e29be35095cc093b4d5e3c5138d3424d088f6752547558f37620442082066acf112298cb6a94446a8b66c1642793382c10e414cf300f2813824a4100084a23219991114bc4b2bd3b3ac499c0abaa00802a092ca5a1d193954b6448d5acd0bdab45b56423de1c3655d50908866644452eca6cf0af12634ca0200a6248af68f2648476f03752cb30ed95530b6d6d0353175382222199911152bb4abb44d5518caa8080298942c321d192125358d2c3cbe4a8db463dcc33639a55cf0e976a904444ccc668aeb6e90c70e3940201343258656cd0644f178f430a82e93758ab2e74c9518a6d4424a410008491113a49999cbbc34aa24355abe2aa28ab808029892c59e13d51996653cda434da50c32c4bb5d30a4dc536560a666b0e4444912708ccc6aaa6a82802008e24e8d2478d524cb78b508c77235090f57934312f6d653c1a19babe1411231a993ce5bd318b33008041da3b52b1c63c92d8ce5413240a9ba54942ce548d34de5007072f0eac44488c6aee4b570d26750340200af09356ec694f84f1628d852a53062b4ca33968d2277994824911112221999b3bc2d2cb4a43d5a122aaab80803188ace1c13ada19195cb8de3455b2d4c454e3b544a5e33a5606666eaac544888b2e44b48d10635320280c62e53700684a847030eb734d518d72d52f977942aea8d403a2253411119c2cbaac4bdd9a542e00801208b649321add24955c0e39a3b4d2c1c54bb4abb41bd94f06666aaa44e48cf31292aed5754ace8026085503500e6d36a464b536d828f18337484f90d72b8d88740119992a92222d49bb4423cd463a9a95380803193254459e2629d242cb930ade60dd3c8cbb45db894d3520929040021292470668a8e44589846b34d4e56d2868220300d82a34c4078e087056752f0d64b8f0974b372f97342a92cf4c3c9922b2322a1353dc4919aba80983b4240cb01a582b1b5ae4d8c39515228cc3e5491d14ad64b0a4aa8668eee6d2f04a464952cb00260ce82d14e0ac80714e57028ec7729743258b305563395173419d9a2211113b2c4c3d432ba250ba80b0290996401c825591a55cbc362cd0dbab45e4d3b48d5c2a4f06666e884a44a4c8ed4574c9926f42c0200af4b152986b6864792ce3516962b304cf139782d2f04d7402222199911144aa9b2cb3b39a18aa8080410c32bd9a1511da125e58ab454cc3ae553ce3b50c9d4bcf06f5464b24884a90e7696cca6b0a6500340e42ed0d20eb60b4c96a306f4493725829076d383390993401999a2d111134bdc5552a25c2bc9ca2880c0356314bd01ba0519151bca0ab5e58acbe4345ba60acc5b520948200109222244433336795757c65c8ab8992c1855a30100671459ba4293c4323297a15869b8cb715a667c8baa8bc964b00cccd955088896518912e9d6a415aa404e11845f2c1cd50940cac229b14a52469b22ea61f1ea5924e80466668a84444d56f5128a90f6cb2c692a020134a252ce477108645877942acf0c2b5896f42d396e995148191b342ba9429a1b3933c422c80801188ba54e1c3634c43514e2bd5a5389d922cdd14d23dc90924666e8c484552f70b2a88f18c74cc2b0a69260200b224b876e6c94d644a69634b8f0c9912ef351971523799656019993312222451bac32cb555a8bacb300802b9122c351a2b6229c895365bdc98c640e5bcd3894d9d5d10888c6c47052cef4ad5084af2caeb0300200ac646b30e9354ce8497038b7547632b31964f6e307294544199b2312113a39a9b564dd4430bad44d80802b8922c5c9a3536112c420bd5ce321adccac3cbb0e59d152108403625110988cccd9e119096e25d6a95c54e404028949962a51cccaf0caa45d96a2ed9065f06e1e647212b2884a2100084a494820010933362642445aa7856cc96783b9bb61575401005412584a73a6c69343b89152c7abc26948795a897218c3abac08cdd5d959a90ea0a5ce2126ede45004c25455ae280d181ca1b2e2e6848d0966e9eb108855f2311e783336264244747a798465a38bb6615501009212858cc35946b343b9a128b5c762c148997ca76a53a6a022040644c2aa221999bda6654c354b3c33a9243008052091d4d9aa4aa619c2cac10bdd0c35bd14bc4e38b16595108d4ca6495d90890d0d9e26ead8ad104600401ca995306ccb26de6e5491e9a1d94d23284e32294658e1e90a0400264001a881019326b2690e4444aecc9284ad06660200a828e74d52f70c486b674252e2e914b73934b836d157241911aab3335db95299d293a3da9d3b4430080218a4bcb415b5acc31d8e1ad49238a65443e16538ac92653086caaaeee4878536d086d95792b03134d402008424f1552cf16b34f0b872428d6962d8715926858a676b5025108004252520800424ccc89911115a255f1e31d69a2e5a695600400c849710d0eb2ca113246a55ef1aac66195de2e689ec6b2cea826655537882435833497a9ba5914010025978ca2c6a335b686a67918243179ba4a1b472bc15b479c281000a21006220805cc999aa2293d3543a14baa9312344200801c892c59a1b2d25951c4d2e0bc20e4d34396355cb8cde64e06664449088c8caca6a90f3722eaad54020104246b34e7344e853142cb72ef8ca297138d157578697144199914a2222cbc2c1c33d491ab2aa32008036090ac239ca1965259358acc3d2bc55b465b4bdd29bd151086c444aaca86d131486d36eeee2f936a020084250f5718f4658aa4f471228d6d8312748cb79358696b48221004a24004a22003194924912222a9199ddbca33b2c41da4dca548d180803109542b9ca5c2d19e4c3948b6263b52c34de3d589652e345506aaa88444550d328c974b146b22c0280ce66f50416a488b64d027930b2f6359134cf76306f38c93841100b0924446637332a486238648955541b010097127b5a9b45363b3655a1b92488791abc987a28c6a3ac9c222005620805208804cca2225d1b53a99c45b91113b9dcaa0090360ab42d48219593b62650c32c9c648bd9d43648cd2c394e026a428000088878f8650e562e4f300d294ea2acec00a88c019744330e6b06536272517504a3479174011112aa2223ad49a9b1cd34393b5234008042098d4c5e124acd219345be538ab44cbd9b435e2d3a995112674b8b10e4446c8d2b4f966688850b2020104ec2974e864c4690d714a2f379228b959724af87532d748411009093333478a2224455792889b6643155410100836275986734843c2761c8592ab1ab59c971ab46a59abca2211000910800d11000cca51080042524a4100084a49502001095446932377373682555222c846b9401004315ca918b4329a77547816c5b2b93ca7868b9aa6b9c82b4a21d1e0d94998a4d116a69acc8880400d0546ab2e1daa1ed90926c9968d660f1d1e6226c714c9658727b84833239a4555288534666010047121569ba7386a335682a956b44c8b12799b4a7a923c8980ca21dd1998ed29495d4955a10e4c04009c4d6e2daa2d5e71b0c62498e927056092b29e729065da702144210000cb32873bc8872b6215895ca7156096494c390049ab237641741653a27b8a3516a8b879e008881004446316eeed5a11d1080e24f29c8d5a585249ed0a4651e015868814ea1dc1a28c161ae1278103310102228cc5566653b4bc731089a6a801549527b396463259ba108274a407b8237c486157c83a022040444a2a412c9999b39c2a551143baa5b26280b8248b1631862395439d58c49d592dd2c8b623e4c48db415d10852c86a4aaf114a6d6d788e88ece32380300f484ae22130752a697284cf19384a356d476f4d64727194815552342aa9a23b194abdcb26113ba54c008015098bcd63525a2c2925e41cabb41dcb3e13db0c9c62dc5304666c8a9190b0786ee4a8f12cd554f072c0201274a34378e708c550ec98a764f324830b97396568d44ed502504800425250880042525108004252494820010949248c8aaab554ec4847130e5268cc91202006a24e74b5168a4a4c39166cf336782ec859375183368ed514462d4d491dd33308328818811239c448d82a5233251d31381d8c94460b812cbc4acb829d8964a1356866cccaa910648864ce4ea02c0f04a2720c916ac70f8254712979424e92b033952b564cf2c34bc1453bbb2a119b331a2292a80b0138a2e4dbb04c2422958c9d36561d8c291dd13c8d1c4dd4c170d70d948f33172e6724448b2f54402624b6814d4a187921236d194ef90b6c950d26ea270ea88473c224514a95cc3312bbb2b1999bbc8b808012299bc323a32b1ae50c95c5095ac4e148d4220e54ddb54f092e4b0b9184e6488a4a6ccc9763602006e2c770b0948cab2cd3582f051255685952f183536f269382a2b9999c9a4352b449122a22b0cb008033893b1a4b42d11da15b98d4c0c562ba34c65bd5c615614f0a9a15e51954acce11131e5d688a05ac0400da89f0e55122de4c862a6d89485b2a25d6c4f1a9071e0e809ab4336665548832443267275016078253190648b56387a12b3894bca127495819ca95ab692127364aa5a9c5942223c47cb71888853b0190451268b80752a283b169a8446c915372bc463a5cb36c97a20e24888a59dd0cd1165955a25c0401a15087296dd0a16c5a6a0d2ac5a570ce45e9aacdd1ca48678a99976894542333c86c8a5bb0170541323b808a395c42a9176b1a54b678c4a5266127432961d54eacd1952489f1e9591a26b131a20600401ace0b20da56cc9a68532dd6f2a45cd1ee8a2508615d5aa985554444735296357998a622333134225401907512b3468905944a2ab9c1786a83c6776cba88153abc7ba6156d31cd914e9895e22590ae0659acce9ec04010c495af1221719e2ca05a9e526f284dcae4a9cd72a52a6a0262937765a386b472344b5a5a83aac7677012096141a70c852847458a167b399c3b256a4c39b8b2acb59a814242bbd3c3a2b42223564999d9b334bc480a80a12c081348625c1b3818d1bcd92c8b5262cdd616543cdd65d60488caab0e5266e944f4d100eee0aa028312c646eb00096aa703934964c392ed53758654ed2d09342510800425246ee511106b3446a84e74a93928a88962602ec508129610f0f2b0122cb89664ca26595756d996a34c52f4c2a2c1c9ba9a32a3411123ce28dd80803189195d543ac91b60d43a49dc4d28b23b5c4badd2644b092b4444c96d26ea51056e6c8a942c0200742e651391894e50d734c4b062a69752f78a8ed632b9343660888a994d000534992a15d9cd363c3b9dc020de0d2d8829624c2b1c2cd31a150132c349201a4e12eea8aa6b270714d758f2ee314892802c450204748b60ecaa0e3726d1452d15696993072294b8f3815a1455222554c9c61e33e5cb2cbb29008042e398cc24ba5354a3095c29ba9c0e15b092de1b2a194f094420010926256383387424a8ba4459c7b71aa59154010032642a5336b2c48476179ac851a62857983b79cca1bc9ba819188e6d20c91565cd49d9de1c91804021054c5ea325896d616852e4c9d25a8e25caeb1e9ae9a60784762b4422333b9a9864471a5555019062132ca54704235346c791ba81b879ac625bab85c3969a1108025120025110018cbcbe533345acc655ba229999cdd81c5008880a1533a95d0835862349993dce42c60d25b4c12d2a43c93c255108800488400688800665288400212d9554eeb0ea0018d851028a442aa642880771235692a807187514064acf7282336aec490a2ccf8552e0d5005929a8e58a083180292205648ccc3c39d2a1364ac04a42822380a9b10d99548cb1bd30de1b14c104f955546893265718cec8cb2eca402012b886330f50495528c31664aea782d6f032cb66a486534282200f129284200f129288200f12924924a50003e48003e42003e41003e40403e40203d8bba44932999435a4b2d322a139980c03ca8d3d85b9b61b22e1ad658cc14a2c1394e55b0a4c151dd4f124001f21001f20801f20201f20101ea56e15d10e92de59998ccc9d5404009204d85e9a258d2d5f144a6a256091f0a6deae2690d70a5090800f90400f90100f90080f424eb3274c4caeee4666aab1108802a04e82772129072b4f0d8634496556d9238cf650d62a951330482007c80807c8040799224736b46ba2733734449555a301002619582a52c39384635b1a8791a86b2cb79686491b775498240403e40203c8a6213d3a9be5289110aa8a21a5dd83144489b582da01492285a3ab489e53c54d3b49c0cb9d29894e120101e2511260d955a68d08ccc9dca295229805c19048aac2920ce29ed24631c964f2c59615aa6f071d65f27848e6b9244446b0e96d2ead48666a97360200f922d631485279045875122d6aee9794cad0e95914a7754434b3b42c429abd11112221b9980904ab0ca4601c10512421d5b28bc4adcd1b8ad4bd8b5d14906e871748b3088446ef370a6d30b28355402e048c25340f00c8f44a3078cb577318ac703738a978c784f4c222359d195d464aaabbe4a4123a8a9130b00803d191ab44a5bda1ab38b45ad4d609ca4d43160cd165dc3d40911234b1a199c3ad4aaabc95c12c3a9a2008012308aa3511ade419c95b2cd3cdb43d4563cdba0c5e55952120101e24ccc98951164d9949911ddcdd804014e044ae28de5e25119dcb12aeae14e65a8ad6ada126a48225643337385549636488257544501802a1712a0b2893658367c8a7946923ba79b6a591b4acb98122756a44529457366298647bc33833455c0100258113b6a7489a7446c89c3726aac398b9cb2751ab92baa600880c044cc496edec70aa88c1592214ea51da848dacda456a7010a05c415cadd625024f16650444592333b654248325667954a8a016024a719a084623976387891ca352548ac9c78b7b159c6980d1198e9ca2a652d5556de11891626c8c8cc0400a9c46cda52155a7316630c6de92adf11a68ee09f2a1c9aa89c55b7ba8446a9744876333338aa3c5c0761014225162ac030b43549b037168ac9a75b88769c25c8169b47ac123a2b9753b4296683748889aab6c6677177550100325426758ab6ab9856a4bca13293175c27c43918b4cb8cac0d19d954e916e49cd8a6221da6544600400d5849245e2ae9d654a2e9a5cc92d60e852f09d928ee270345a7a9374882226594963855c616601b0325127c6087b0289928ac7163b49ba543a17c6a453b99c144100789c622ab5ba339cc89947c823297148752660100b54839862ca9a23cbc271ab854951b47616a7535614432a82726c889119b2e28a08dddd51d4c8040316858624f12ded90b196e469e0ceca16594d2a2550ca6084200f448010448006331046933525891667874accaececc12aa0890026284ca4ca81714619330c38f6a8334f656eb87595704f56758224001a21001a220019949248ccdd2a59130e0dc888a613158d62114404828e59a2de40d08b22a316c6a59d04e9d6f2e1725c55aaca902743389268b77233344555543a0100764161a7b84535949759b3812a68b962a8a7b68a22b394004528e80ccab06008885f1cd063164ac29199f25604c9095458de1842f029d22e61c2de51a0a605665384433a62279935877471898016024513278063ba992abc516483a6b745ac98549187c2b9818d91dc89d21a0ce8e551255552d240581e1448568319ed195cd0e60a962caa7218ef086628ea66845583292226a384483557658aa27490100721631a96952aba99877a8b5463c74b2b8ab1463cc759c26568e208cd591109d22d9599d8d6200401cc4885a2a24d11a6119ec560a8e6b1ed6eb1d66c931e70 []
private def s3 : State := ⟨[2114,1792,6176,225,31],(readVec13 [0x900c602281110884441220510184842221090828284122088c806083021808c015402841410a04500a6012209084822405120888,0x141094049024411808a04482220c806203081820a805202881300940490245480a205042811404a0150065012409084822409202,0x92048824212088a044822210c08504242110a40510284]),(selectMasks 0x1ecfdc73fffdfe5e8f80 initialPairs)⟩
private def t3 := readTree 4 0x44400044200e22805803 []
private def s2 : State := ⟨[2180,2114,1792,6176,225,31],(readVec13 [0xa02500a803280920484241120490148063011408884422209102880c2421110828284122088c106043005420a08500a441210901,0x241114089044421810a08484221480a20504250124091046022811208883201880c1054029014409804a0248122a405102821408,0x920488]),(selectMasks 0x1ecbdc73fffd765e8f80 initialPairs)⟩
private def t2 := readTree 666 0x24a08000a10000a01000a0800490800a90100a908000e52844000824001822001824000429440800895108000254a0000490000482000484000481000480800480400490000c50002c82001442002c80800c40802c40402c50000f941220022504a0000936657954843b54247277c99876019a32b08c24460909464701a59c38658123b7ac815a3a2518b35c6ba42a8c88950dd64d59d2508dc04a121a5872c1a808099c2e071e50d50dd6e0c69651ce47215ecaa6037768845556522473a3469701003222ab118875b58275a9c47a368ab13469c394cb64b9a64c859a241000a2100162080162040162020154a940000904000908000902000901000900800629209400012890ea64464a670d0ad54cf20200844328f16874b054862eb6d53374c2f90c62b36b1792eeac47342b491121a19945ab513c00801a22c5bc9549c12a54d28dbc30c3db4b1e0bc28935b92d21c80b0a8e94cc668cea456f08020064467234cca748ac5834d6f315632b0e8f79105628e8b913242aa91119b3a3422ca4bc8080399944d9292d4129ca30c63d5d0ba4db43b0a5d0d632c21b481208001210001204001202001201000a68d5de4888a298d152614d9dc0400d10b2dcaadd891c55225acee46a0d58e46b169a45615a2f260901001881005880805329510000c90002484002500800c80802480402490000b994b588663633577422428a568b701903212a81c073ab87262bc41b895ab4ac955346ac4bc95775c63a2242001240801240401240201108990c2000024bc58c259bccc9b2bd5408329951b04b044e5892a1d645c922a0e39212db9903e44d140200320200920100865555110ccca2259dddd2a1951500400c8865d06960dd160dee629c9ac69a732ae5958b12e4d58b270880805129482001094a5000024800024100024200024080024020018c3cc2ab39a5b2a22111e19bd32c48080190e54c224a992a3214d0c5ae3b5e38d34c40bde196559add1521240001208001210001204001201000a5de1194ae890958d98e50962200504c9c30299f219c09a28670ed1456ce50b0ea6d5e2d649ce2a689040009080009020009008004248e6aa711048acccc49132af720200466f358ccf18b10ca8e7225758366e94443578982b2a8d7538481000480400114665552333493767548a8628965101004272ca1336a595363b98716b4a2c987b44871cabc95a578ca024020004aa0400212c507326488cf248aaa8f19156cae0320c642e30a0b2953708b76e782c54d4486f916cb9950e854734014abddb65dad3bb19a43242808012510d4bc4d99bd5dbcc894232d3242c918b2c0b9b2a19490a4040044a90400212a500002480002410002420002408002404002480005ca09100112825000049b32bc2a4a1aaa12393b9c44bb00c5192584dabb0404232380d2c11cb1c8965bd2c8dd1d160cdbe35004a4eac889999092cb6731603406ea512e2d65881536962aec751330a6c86ca250c3530e865282a29111a1bc9a32c4abd59c80d03b213c892929c01319dc8d233dc2da4e543dc28ce30d59b64b120800121000120400120200085621da488895f1111166e9a0cccd0040159c92e32a0c8d090ee5d856a3286e5d9466a2de686f18b2680902000901000226aaee844850ead16e888b10d472af20200644730994b296e50567957026acc3793428cf4b1432d8ad548265635342282a99956783784653ca63b501002424b73996abc39626a1a4c827578513c4ba18cb791785aba826a90998c8eb32ed041040c40895ea25a442c156891970d949ce687122105c0ca65e11da0c71a608220011292494a0002484002481002480802480402460002c44002c41002c40802c40402d14932233ac44112a219c9c5543a883091ad5bc620a151a4c1903b544dae4833d904dbd4e285ba2931ce10b148e6c6c8aa5046ecc0200644922f31550ce8ad649743278eeb736702f42c8b72685572023bb4a444561add5aaab81002188daa3c933e2c9c45952438b4e14b59bd32d091cb2b18a480266322e41321408454870b2a48cd746e31073530716ac2084e620978eec2144098e418cf20484002481002480802480402444002c41002c40802c40402c15a9682222566984444a8333301005772b3326c64ba2438169b5c7ba198591a586a971b8587c4982208016204016202014c888aa000063d9ca24a42bdbe0a1c0312d41e14b010b0ba2b00234bc61d512cc1d24b8c39dace58409d1110200b10100a451b1a92a24a2c3511192544bbbb2d5480802398d43e1e1c9154a13c0ab5a6548ad5c59c35c8ac6213db5212020092010084511155ccc9e1292cd56199900400c89c6855192155a4e5aa48e1e632dead2a24ac6b0dd8aa48880805128cd1a496c9c95e918daa1491ccd9dc840400d925e06730cae6c899e2d9d6b106b22556e860c55228b21a9890080412666aa88898cb0537950c4ac720201244e3426886d2af696ad7342f058f35710d46cb14ac4872c248d8de89125251b08f29555cca2d8c625c0402089315471cd16acd0daac5a61c9da6ae1a32e56e6871cee2a090200490100422888aae6652e93046aa48ccd48020064f0362d748eab726ad30474f952317394e90d395648c72c48080209757a32289456437383a5564447a0150826b9461707b93252341ba4689c9183578c7a2961ab3ca9a04904c000325122c554ee6108d0559ea96200a58f19014d18190e45ee8a1cac671d46689cee4616709020049010049008048820058810058808054880094840094808099270ec952488aa6c64ab308ee40200644c2b578c68acb146e2f134938c370923578f13744a96e730250880002525108000254a0000482000484000480800480400460002c82001442002c40802c40402d149e25630cccc88d91512e96509c0401d89922b0d24955a4d08630ede9a46152adee46ae85b20d49e2788589b2b332266544356480160542741a89a0826764341725b39a73b185a9cbba917c396729210dda19554d4a61110ddc05c108cae4696c1d5a09d5285a2530db0a44eeaae2645a08f1ea4090400090800090100090080090400288400588100588080583110aa64d2d2c8864aaec648802004e6b691970ca8d4a8543738e746f23784d59192346e8b8f130440802c40402914a5000124200124040124020110ac42219113b3931aaa2cc33200801a39e3cd65c3921512b0dd642c9c8b55bc8dc2b58ca215c3cc1210009202009201008652d9e088894d921e21cd4c04010d84a969b22708a0ec516a5da6cde106516586d5d08ee63890100490080422888ac6e646d2aa4eaed252020064903350968cad346932af04c2f67942f70f183444b747204404028952080042484c8400022eccf31f21edac84c860255aa13125408e8ee50c0245c496e29168509da19d4dc5aac21b29090080012a93084e674ec91070c52b2a402c0a4e8356740b711247137834e6c928ac6f8a3538f668c572825208004255a09c9d1308910cce95ae2a666609c6404015d932ed8a608cd210e684b1d6d961c69b2ea054c5f2e8e56a090100012b28a6444c70e9346eecc8aaa8a02604d04362b0084f58c54b94af2769675290f3792d039690d3029d3341422ba39932a4941d3e54c8080291b0c8cde544b614355be20ad1ae1ba5c15d3aa6359bdce0c10006c08006c01006910006908006901006a10006a08006a01007259d508888dce2a1965169cccc0401a9d6cf10b18a126ca8c6e0de551c62b27186e2451d4caada6090400090800090080090400288400588080588400048400648080692d52b2488484a6c670686a4ae02010ecae72378c936f486a35251897134c76a5163434f86590d30240402894a10008a010084525050003048003044002652881001129450000894a4040044a4a8800064800124200124100128040064040124020124800060ca4ac4319d1d2bba11211bab44b808019093cdd44ade43b1942530e1adda534a8da4d630c2651a631511210009208009204009202009201008a5116e1e4ccddea1958d49891d00401084e9ae251cee8d932a44996160ae685e5b14869d6d8c92668904004a0100190100490080442aaa8886664f6ecf314930ca8a8020064252e966b7548b070b63912cd0f25434cf72e428d90ac6538500800c8080248040219755833222249ca3ab795b34453101007816cb52a52643cb28496145783ab9779ac65861a3bb24789e240201049d51a31aa929393244463cdd5c84cb80b0aa19cc625d064054ac0509a943a0e132393dd36133ce15cad208886664444ce6b52d57746a8e92002cce0270ca28121708e44738561302d56aeb753199428f14f926a4ad5424925280009210009208009204009202009201008c51d59988ce0dd9614911228a5c0400c8506e6ad5b194d19e50ee28aa61c962865eca32a5d532ce68908004904004902004901004900804523042a60000444e78266ecb29750a3208d326a4024a83174cef08d46276cf144c8ea64ea120482002481002480802480402214445553332998766685745401003216218574935436969b8a7c78a2b9a74b88215ba54632922408012404012402010c920939800043a2315c398e212cbd43100c2cd202ba02e4d135c09c9b46194d098db3a5831a4a120200920100844ccd5dc8889d95211a9d60ecd5005c1904862b00ef1cca4dad529e6291a615a6b246916ece49a60900804128a84cc46667131348eed4b285220200e426b757486cd26d2d0436eb4f30b4902e96b059786e5134221bbb9111349ae22cc5b456224b52808032d9950d62393a15bd9ca8b45434d618dc64b3a8c1a242d0095551120cc8d908a25a65ed7259d99b09e100400ca05ab0656dd50a8e51a28f1dc5aa6eb22dd6c93228d2d4ab88443332227673654684939ba939670100251429abb4a283c929c916875ab7c581647ab57163a3589e1252664cc48aab16ae6c92c910786ce2ef554030084b2f759876c0c70acf624a938642f12895237982f4a70555848100248040211566444223284379548669a64501005273181cc6abb47226a7a5b183993a8935c8ba497a3724962402010492a9221199a3c1b2b4a5cabaa3880c03b1313cd82b9d21c9cbcd10c25ad8b4c540add6421a3564d08aa8446e66524c714888eab13448e20200ec2cb5186a57846a68536958ed10f734d62f51323164c74029010011292a20001920004908004904004a0100190100492000173292b10c67474aee844846ead12e020064344f3712b790e465094c386b7694d2a368d52c3099498d3c48400248200248100248080221132174000049b883348392b73659aa71c065ca360860375b17243a47592c842b9112b584091962410012804006404010caaaa2219993533b4c5a4c3aa2a0080190994c23a9dd22c1c2b0d44bc3b4950d3b5cb10a55ab5cc14020032020084565911088c9d0e6961ed9a56611405814a08606c292dd098b12f14c5e2a4eaf0e6ad69a0f1cdda683aa34635525272648868794ab909970161543539c0ba5080a958ba13c26741b274c27bc6a28c7289a020900060880048a48892cb4515050866f33758ec18c660aaaa100282e64476ad0084b2864782b52f6390d752d758f51378d70f8960234a9229561122199b53de4b95c0c280801ac3258c51c95423d1d924ae3ba8b54d158ce63db621a95008f12ad2a4aaa88666793596472b00ccc0282e504e76d3480c086c6034f971724f958b174e3149247974841100089492492494a000248400248100248080248040229432a342898188060cd46c8a530e6f25650d2a34a8d50a8d0ae2086c4792b803276f8417402575300a58c8a98110205e1a943441ad3a1630cd213ca13ca38831a905ca8b385185ae28518c5121000920400920200920100884e5510a1a220955d995e4d00400c8492ada15921e165f0c56aca4de85a6e8e45cad0d1eb24090200490100490080432888aa6665148ae4ea48d3080200642c32f796906b366b1304f4d593716d28ee34ac448c7524480802480402115546633232649965247b7a551010023147b8a395b863b38a8b1972a476ab295c6a1c45249c69624020104822010088c3dcb3a64bc125a01a9c5531b14ae2d22894b8b10c81e4254394b984623b4dd93084c08ccaa6666eb3516892f04c4d0c8240200842e74f978ca6b5268b0c824f970579230d74a5314eb293c4cca3a5bd2b29991115c32e4319bd0a0080323a91e544a91cd9640a3dd630b41b3c8c2dd0a3c492a5510c88a576f444488666704ca9158422a0200eb4cf86326850a976682d15922f310f524d34d96b652a74023223547776682c23335899a2396775010064b41ba79c2655c773c81329ab41a958ba659148aa3642a015129888c8cd9251e955ee211e40580ca544a2e010dda48aa1c69196e46e1cf1eee4699530e5047766af09088eca46670d752c6cc982020084e4ad5975691358e7322654ad6338ae836b84f2d6790540022010088dc5a3b13c88cc2201a9d5431b10ca82a439228adbc830954394e41b84a31d49434a091aa9e5a222332a9441a4b5b51abbbb080c8510943c0b82b4caba42d6193245d5be1b4de558e14199551120200824ccd5511126f2a956698c8ecdc040209c946a590f215d116e2de8658a2db18e5d84a9e508e484554623333698a743a95256549010072428191bb5676cb3a668451392a7897b85a48a9b3729412020244aaa21199b4db923a44cd355bb2cc28808031591dcc622b421c9a50c5ba950bca8bb540bc965e2351d00924924925280009210009208009202009201008a4e1d98a2515551c8cce5a09ec040090545662add59ace4d5ecd26a0921ca6ae9da286f108f192609080049040049010049008044296cf04444a6c90f10e6a60200862c54b4991384506368b52ecb66f08336b6c32aee476d1c482002480802480402196645533327588668497576010032172a8939638546367b19ac449872ab159125a4b547a29024040124020108b222a9391b1524a9b9a32a480c0328b9e5590213ad494b5bc89b425c138e4509c54aa943dc91201008240cc08044625e618ef0e664c2151ea0818a55168c709c45646821acc9225e990dedd1aac580a585445322283667745553784a74a3101002816276b5946297825ba95163c4c38ab9b9ca18a7b33c99c11d1654cccd54d8888a1e596a28c61c0401e110aade5149a8ca6454e1adedc7261ac6a06ae598b10e80464752222833845456586a9a3241701009716ba87a243c5b2258618973c946a7b93a8c1756523c49e0de2915154950948cccedd99999095c0401e4a05aea2e12a9b14e65049cee3115e6b0518a72cea5d680549585869222463333ab9724311124750100785a61a71372b263632b6548a9798a4cbb91c89546a2c8a4211003520203211002d2020290ba2bab92664449cca9dd3309b0080541214db8c564e41c4e22d3b5b3a5c9928d0a5a9b2b1924b090100e24e19d5e6a95108888d1aed046e5ce500400dc55871d8a1709224ae6169cdb1e24d06a32ad25a0acd680480806128e94c6a64caa48892ed10910626e0200c644b187176d32a66914284f16d2e3956b22e2f52ca54938280402094a0a00060900060880060900210a51020022529200018a00088880089010018810088808088a0001728886664444d30eaeb10a8d86e6e2cea0300cae2f684087126484b59374ad436d12d0f957752386a59534c44400444100444080444040421555333222283a696369a574444142010047c18465a5293c24a98b67c67b8a9ba6195c137b8359729e2404006204022202020cb22199911141dbd3ad235a1a8ca91300c0328a3ad15a1c81e2929b644b3dc4d60bc234c0d3dd1dc950110101025554ccc88898e965529e5ad4d1191c9dc0401920451ded4c88e1090e2729db069ae6996e62325e4aad690520200225199d2132aa94b19522b49cbdbd3b9082809c3a50a38059cb2d582d665cac34a163431609bc0a15594bd20aaa4446666eab68516ce4a422202008c3348312b0664d67736f094cd6f514af28d2e550685282aa99b22223454e11cbb6451c3b0080640ba154caa1a9d3a5ae4514b5bcb410b2d918c5ba91cb10440022524cc4aa8885536acaef946d6c2e669088b300200c6244708b8d2ea688a7239715394f0f752d4437196b4e550331221999223c5445b4b328aa5d80804ab891ac5cb2521e1c2d3945ccade40933d133db954a4b06628400008c64ee4d232266a431330a9556a2e0b13068e8100f6cf2574d72544638d62a8c6539342404048966553932732785ab6484114a9a69010074213218a76c554c364ab8c97bab72698923a85564b398128440081291112aa22233d35ac1b44e55451bb4ca0808042b99564ae13a2a32148cc5e3c0b4d1bc55db0e1a9a5e1521101010244450c0001a5584ce2d458e1d1caa9924a4a1dec64100405d5a0ea50da960a1954e10066d248334552822756495897a3636912a801703621456a80329567243bc489ac9a7b8791b145ba64b398120201c499ba92b32a4bc35b13a20a4534808012189924549e54a431a2bb4512b5cd58bb8c5ad63592ca090100c259594888dd21561d2644521940402118cc85daa5e289c9655aea52560d2a0718e85dd524a404a08000a10000a0800465284400082400182200182400042a2040044a88400012a2800044a5202002254820010952800012400012080012100012040012020012010012400030504880089412800024d995e15250d55091c9dce225d80628c92c26d5182021191c069608e58e44b2deb246e8e8b066cb1a8023356647497654438b865301002542a8219439bb6434c7a2318565917a8178ca989b7653ba941eb0445aa5ccc00096658c9520d1ca84a2c4054e5041416958a1cee72a1ac9e0e9da57181af25890400090800090200090100090080052929cb3214212bc1bd322245b9aa808019315e24b4c235952d5bc8ac18d4391ce1a0be4a8e55b255ce0000428428888ed2a52ef5154a20066f68e08cceb2c6502b2f702a526ca851605036327184531a2a4c29b3bd1abbc911100801a421095dd63a390adca341cdd409ab1b54dad48b2c2be4a120400120200120100064e9a2a0a65aee4ca9cc891dd216321404c15192de2432c8a25e6a1e9450f0b2855ad84d6f05b2a5e91690900800128a86e7044453534b28466c98b5748622202e0ad0c3432090647584757318e4cb18f28b6cb2f70962f94d7542a0100112a8100084aa2000112824400449c2a12493aba3ab341d454cabc318080192155c8e43cca35bc3589e152cae15ba5198d465b28e5a350042600042aaab05928893062ce7490b608e1806aca0c2c94246e912f62473512ae57450353243ba412b11a91ba4d33552a2191980804c3e518c4bad3a4498d614b2a2b09de415cd6329240db5cd0e4cd10b3848e86f74f10aa4684802006aca751748d10c8b14858334f664e372c336558d6324b934243915431b91a2ca34daab35119980a844bc09d4b212812b549e0a9c5b955c20bce258e535a53cce0925208004254a00004820004840004810004808004804003148b50664a4484eacb2d32706e8802008d24f87172466a52942d9690f2eac31758374f0d42af6975385911b39a244c2d293921808023392c565a9454aa13c98a5e30ab4c1d3d09cbc1e33b2a461208001210001204001202001201000a4cad92800026d484cd5588529e1dc640c256ad6ac0d210e6c5898ca26906c56098a1299471a5090200090100090080032888d26b2706d08aee6b254c4ec0282a4e05756e80a580e522d166ea739174a6914c3152d67933048080048040011444373522223588a3ab65b947457010068326a9c947a342a81759b2c6ba731659149c381c5786b9c2402000490990a0000221c3dde2bc0991190a4b3d55862cb481a4a805946132d18b2893e41d2633abdc25c0cf0706a8e44e52af2748768d0ed32a6b6e20200c564d53986a89449302b2d5796ec631948e27172314eb94825202002252a20001920004908004a010019010049008049200017296b354844446acc8eeef0b6866c02006c52cf56f65454ce4e63499712a8278b0b92297702cb28713c48400248100248080248040221466cbb999545988a8423836770100a3512786869ab998661ab345223754c51a87435172b423962804006404012402010caaaa2219993533b4c4a443aa2a0080195094c23ad1d22c1cab0e4dbcbb415650b3db15a64431cc1201008241100880445e06edcd0cb21509080e5b28d5d9658ad2468af04e6101ecc541721e9cd8211caa06027893b6362224766488553c7a4983a56c55017024c125898962068525631ca874ba3bc79a71b9391cab4aa41252080042522b9e1a1115ddaa22cb9c1934c33b9b40b10080432a349653d9d9a111dc8a2c63d43e0b2d4a8c54bd34e65d571208001210001204001201000851109988ccea6d9620e1e11965004014a88e61191cd9ce262ca8565a9c4a26d5686d1def29d726090200090080022088064022266b391631776926860cf550a4a52c9686cc6362c7120e24a80af152e52090f72430138480400093253884264666745988724a53a583b017094612c1b0569687c48b9a3128b5b52a37499a5673ac4aca01168ccd0889e4dd11656ed7225a9e0c5c4040158d086462b0acd2095a691f2ca32de455aaae1e7318eda988220011292492494a00024840024810024808024804022949775092af04a686ccccead05440200468a4d567970f496ec42a86d2f7123458e3930a9922b0c6f380b38989105c8182b91ad426212dbb2c15043c9cc513a38829318328dc88349d9d8d35646121000920400920200920100886469900002d450d114ea44889e1dc580c2d49a6cae810970e1098686615851670e618e94b2a5090200490100490080432888aa6664d70aef354e8d0908020064a435286e874b186f15052ec2f36cb2348d6c562b30c52c4808024804021154457332386944b92276ba555450100234819853a48273b37571546b9a71a96b28a66a917826c9a24020104b3c19a22a29d45e42d53a1491c0880d02cb13090e04251cda394c353ae5dbe41b3dc232c8919d14e088eaa466672ace536a7112e4c8cc2ce021484a48d1978810b0076d0e2d274437394f5228f12ea3759442549835a3a33344222287697453771110100563627c184324aa29975abc86b1758c8397cbcb6498465a20914840000eef15888b1216cc8d65d29a0a8065c1a46240add49a0ec4d1d8558d5d2a15068e2588498b5527242a933386946ab366605550141372276056c305ba453018cb698a764c1298caa78c9b8cba4124446625557223a36b85b392a74b93210100b9678b854642b6a45ba1ca39582316c897c24a98137c39a224020104923b299c4143baab135423ca3008021a909d5cda452b99acc8b5415a50db4be34d3da93ca490888b04644733770a8eccd516e8a202006b246d4c4e9253684972ea3479186a31518ed034b6ef303a4bd1a42919a214cb3349d3c4bb31a8a808042912362bdc9b5261cdc5b90e4d0a52c3e109dc0b52d5c53110aea8e8aa8864456f146d52e3302ca20200c646536d8b0a849884ceb316634f7398d1536274f92997482508800025288400012925208004254a0000482000484000480800480400294a76d48488493086aaaaccee65002006e8530f97472d96e8b034c52b07974831242d9316358e6f53811432a1bad2bba1b1b4200801a2914d416592be3cbb50b4d9c20c2d34a18dd2a40e1de46120800121000120200120100084e47180002cc871295a5484cde1de92c42d65269ac010d461a4d0b228d6c84961a46189492a5090100090080022688b044e470e9526eed08aaa9402006c44d92b2a84eaf854a3156c729563306e37163350c6d9304804000953a6672445747326546283aa99790180527319bab0a866c246aac74159351374b8219c589cb2cb9c12bc2ca93313122199d531d43dccb8c80c03a112e55a03919a431c8cac55b3d2c8db615bae5c50e225009152c4f2ab6e68668cca6a510020084ed026d470ad566e70f182a84d972834e4b53656f372442bb324cb9221191ab3c2453411149cc8080ab62591cc02304cad55c129ba38a9c565db960bd1e32d5d20890acb64444b06c6cc72f492ea664348020094b70628ee84cd044c936a386f536794f923150b378d37481291b1a43a19a1292cdadbb53148c9bc300802b9524d45e11c364bab389a5d465c8952ba409de534adb53092213a9b319b24a4954d3ac410c433a80802d99944ac221c965b4c5e0b53c289a33d50e3d5b8e14e5500a1000625918c8c90cd115555e5a211580400a51c855da20d6924962da6a1c4dead86cea905ee4e4a4050400312ed0644448a926d6aeb26882a80200f38d50a8e2d058545692c28af06a6d731582f6a72535243bca9a2329a3294444a6593b9d428bb480801b2925e3db39c4b5243e09ad9255428cde10d1cb48e416520925050003048003044002654408008949450000894a4040044a5240002252a010011292a200011282440044b24b23c429d45ca2253be1e11008011a88e3c6593ad4e4211cb28d5bda4a9b13b5c2d4e341a11cd00660220c830c64485316ea744c0a2512ce70942cee4b60275300d0493080a748b7232918243ac53a539a9b199b3311210080212891c3db51cb531544b8a5aa454ada89cc20bdc2c9d94a0d4cecb13530ea8aaa8886664020064c252d0e86ab70908712374f2cf0554392ea396552865283cbd39a1c32b4a2aaa22111900801930b453a5c2952a2c95d3b09cc4e4560bc598cdd321e14a066b52201685226738acc82444f0ee346b64d0468a6a0c065509612433163482d092b940c1952c1359550224a39b00889e0cd83db429c201638d24b3d4534a0b33928a180ab98111cdbe0492dd5cd066688844450946ece92b4cb7662ceaa0280ca424b700738864f76e2ad1354caf12f0d5873582919374422219991115225ac4ab3ad39a1aaaa808043238ad13a1e4995931cb2dd45c8c355423e4b0e4d5c3cd00a886664e4529514d10852caa686b2cc0200af6c2d14487166f8586e2b2d4912e38578353094f7318544222199911151aa3a633bae5b55c838dbd009c3290b3e2101bc190104cc0d35abdb54e2e4a5d42d58c62d3092333555244447838394c86a653cbccc58017062312c9603585b4961b7894a2b8769a9a317ba12b7546aa41554ccc88890d9ad28de9614445004c11b249c5c14a4d4ad62a5ad31da2add286329b20e65225833344422226785368a587a3196501006531248b73244823ba81b96759a8b56b691a77ac9c5a960e8d110888992255d19ed4e2a0619c040195048e2e4c9d249ce9c6e5a15672adada84e31d2ae5668555444333277a8686a425754546626bbbb301003291867bc573749636cc129ab98ba271985caa2c1893a4aa12901001129110ccc88898d5d92a8d6df242869d40804e19505aa4812490deca82605aad5edf22190672df24d716e908443632222376566949457617501008521347a24a6b32a28b789b5ab9c7819476a9b13595c941210ccc8889965d1a561e262c5d4040194c50d6690b2ce4892a606ad95dadd71ec69aa5ecb225844437322227398543789a56847611010065413218a46b53b22468b6a1795b9cab9ca879a38cb59a1133129921a4da32aae423cb5cb2888c1d3b8080425110bb9b5ad2b3a2b5994e5244d1c65e1c4dd48be2465509087664444d2af0f2ceb550889230c0200cb6264f5698526944694e372cb0b0e76d8ce317934ab38412000c110009149222333bbac929a42ab54d95b19999d2c3380803c2091933d212b59b9db0e44d4c15d60d2ce25ac0e4e4bd408892ac444a68e86b271108ae702320200ce544d503085536e4f06d82b437198a87536e792b26d34391221999a24d1363532cb82aa9b180a0c293942b1c8262019c00bd2c5d435e4d4b90cb5d3bde4d06cc8864457274d50f728b2d02a8ee02010a424752e8c548ac548c7630f316f4b82d270f9376b13441100089492491331992222426549cd45b5ab1b28aabbb80804a9092c3a1b5d1aba4e63125cc54ae3d8e3545390c1c535310e906526cd36f066688aaaab06a0200e4c2c4b6f2f474a848b75182d2f2596271374308c9872c099890000345d99935ba4208898aa4ae5321ab84b951c815c818c10ba365359432e453da42b944d04846728ceed50a46d6b0502aab48c8020092e246b084e737271783490ca92b6ed15852ec375157384312219993cab2dca24bc443aa98ca00803a9c132ca1c3a2561dc10ae5d32d38bb14e5148db5d14e0ac4ae6665328cf114ef7688c2286f460200692a4a3076d2f4d070904af748d2314e339456d8b8853c12119d233b53a29434c429928aa9bc980802bd0922c1c1549a4541e20bdb4aa3de5348d93de4b4e4f0c284000107232459630706426cd888aeb546d71270c8c0aa6002648f6d4e499452e36e31364129382492492574672722cc44b333462955595799280100a6c1393a12bc385b2b58b547a69472896c9a8617843ba6a225115c8a8a61ecd96191915146004029c948f2de908cd24ad1856ae61e45a1ce986596e2e3250344572282398777369464655411101003285921b754ba5a2275b6a843c9a96873841b86cb9ac9805884c0000f15a194a4aec5496e6dd0ea2585815ddb0c1c1ae084d296524a2e92056490d46a0a6037456a22225748974835636892ba01703621419bc032a57b2958a6b9456978318cbb8564cac3980d16a48898c99510d7221d1d9cae280640dcb145ee0109a9d0922d05a4f1662cf26af185d68e2a68022030111391355549b262205584b87aa4c106358c128532815246037a1b97b4a6470969bcb969a18d19088d699a11161dddea565c580400a24cc971dad51e9499c52cf2698661452ea4c6b2120a604a265bba35772235aa6884833764110100862152394148769ab28bc8763257c431a9cca64599cb9c194d49511a0a659d108ce0621d2a40401e2c48e2516e9ce1124ed45e9a4a5709a9ec5a962db0e604a1100020900060880060900010a88100112a2100004a8a0001129480800894a500002480002420002408002404002402002480005cb312c1a53c431a2aaa22139900801930b8942352b1424a95e09cb1e3cd43acd59d5bcc22d5ca1210001204001202001201000856c8dce26d698ccd99911098040109605d23190e5a190a5ea1648569c4ea56d6849e4f0a389020009010009008003268f2d114c732aa8884464854020064c2b782e90b04a90852d4f3506ecb2f4c6c34f7276520480400099b576435867a6483239258959c0100427312c13b54a5934a94b6c87782ab687156ba87362494210959525d9a2a9555110ccc8c89440400c985d3218dd5e592e8e8866e261ee9ad7261c52cb26a6853aa9924493635a697442776774235201a062b188720b49a7964193a57b5c6286135bcc351829489e1121aac98c8910e6b0dee11dc5d4954d406416104d9d411cae0b291618669d6e72b24dac48e29b2628099aa4625522333629b5a75935154244401006831785479523a24637b8169a64c3b81b957c27aba86a020880044a4cd4aaee5892d34850f0677029266266aa20200b2d04526b0cf8692b26d71589897434cf648f5658f6b4819ab432ac19114db39dc1cda22200802328b955a39a92cbb120c34d1a5d2cd18dc0bc4c1349134ce4e6aea468d7128522308894a02004a6286429570ecf6f52a34ca937673184b478d0f0d2825088000250eeea568f20888e291d1116219ddc854404c15e45a61c41189ceaa12a6d6316de3186f172698cac92889488658a99653797ba3554441101022461332541b700a98946c75824c5b1ba57983a687390199a91d66221150c9dd5510440402558c8c9504df1caaa1da6294dd926085a6d06d626a30 []
private def s1 : State := ⟨[2114,1792,6176,225,31],(readVec13 [0x8c04502221108882440a20309084442121050508244111900c106043011802a805082821408a014c02441210904480a241110884,0x128092048823011408904441900c406103041500a40510260128092048a901440a085022809402a00ca024812109044812405201,0x1240910484241114089044421810a08484221480a20508282]),(selectMasks 0x1ecfdc73fffdfe5e8f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1792,6176,225,31],(readVec13 [0x8244112084c806203041810c046013005500a405082821408a02500a601280910484241120490144822211088824282121088842,0xa20508260128092048a901440a085022809402a00ca0248121090448124052018c04502221108882440a2030908444212105050,0x92048824212088a0448222110886042821210885202881420a084a0248122090846022811208883201880c206082a0148]),(selectMasks 0x1ecffc73fffdfe7f8f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := []) dictProof t7 s7 (by decide +kernel) (knownNil 7 0)
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 7 0)
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := [s6]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownNil 7 0))
  clear h6
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := []) dictProof t4 s4 (by decide +kernel) (knownNil 7 0)
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := [s4,s5]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownCons h5 (knownNil 7 0)))
  clear h4 h5
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := []) dictProof t2 s2 (by decide +kernel) (knownNil 7 0)
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s3]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h3 (knownNil 7 0)))
  clear h2 h3
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s7]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h7 (knownNil 7 0)))
  clear h1 h7
  exact h0
end SupportCertW13_H221d

open SupportCertW13_H221d in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H221d : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H221d.solveLeaf _ initialCheck_H221d SupportCertW13_H221d.v0 L hsize hlin hL3 hhas
