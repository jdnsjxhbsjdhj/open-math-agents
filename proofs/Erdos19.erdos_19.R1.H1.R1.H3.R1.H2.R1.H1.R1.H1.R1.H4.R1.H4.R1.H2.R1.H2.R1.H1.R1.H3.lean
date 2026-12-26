import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H3` (`n = 13`, 1x5+1x4+3disjU+{1,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H221c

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

end E19MaskW13_H221c

namespace SupportCertW13_H221c
open E19MaskW13_H221c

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 6146 then 38 else if m == 1792 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6146 || a == 1792 || decide (rank a < rank 1792)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6146) (hne : a ≠ 1792) :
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
  (s.fixed == [1792, 6146, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1792) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 6146 || a == 1792 ||
        !(compatible 31 a) || !(compatible 225 a) || !(compatible 6146 a) || !(compatible 1792 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 6146 p) || !(compatible 1792 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧ (b₄ ∩ b₁).Nonempty ∧ Disjoint b₄ b₂ ∧ Disjoint b₄ t ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, b₄, hb₄L, hb₁5, hb₂4, ht3, hb₄3, hb12, hdt1, hdt2, h41, hd42, hd4t, hother3⟩ := hhas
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
  obtain ⟨v, hv⟩ := h41
  have hv4 : v ∈ b₄ := (mem_inter.mp hv).1; have hv1 : v ∈ b₁ := (mem_inter.mp hv).2
  have hb41_eq : b₄ ∩ b₁ = {v} := inter_eq_singleton hv (lin b₄ hb₄L b₁ hb₁L (fun h => by rw [h] at hb₄3; omega))
  have huv : u ≠ v := fun h => disjoint_left.mp hd42 (h ▸ hv4) hu2
  let partOf : Fin 13 → Fin 6 := fun x =>
    if x = u then 0 else if x = v then 1 else if x ∈ b₁ then 2 else if x ∈ b₂ then 3 else if x ∈ t then 4 else 5
  let S : Fin 6 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 6 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => {⟨1, by decide⟩}
    | 2 => univ.filter (fun j : Fin 13 => 2 ≤ j.val ∧ j.val < 5)
    | 3 => univ.filter (fun j : Fin 13 => 5 ≤ j.val ∧ j.val < 8)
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
  have hS1 : S 1 = {v} := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h0 : x = u; · simp [h0, huv]
    · rw [if_neg h0]; by_cases h1 : x = v; · simp [h1]
      · rw [if_neg h1]; simp only [h1, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS2 : S 2 = (b₁.erase u).erase v := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x = v; · simp [h1]
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁; · simp [h0, h1, h2]
        · rw [if_neg h2]; simp only [h2, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = b₂.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x = v; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, hx2⟩ => disjoint_left.mp hd42 (h1 ▸ hv4) hx2
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁
        · simp only [if_pos h2, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx2⟩; exact hxu (mem_singleton.mp (hb12_eq ▸ mem_inter.mpr ⟨h2, hx2⟩))
        · rw [if_neg h2]; by_cases h3 : x ∈ b₂; · simp [h0, h3]
          · rw [if_neg h3]; simp only [h3, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS4 : S 4 = t := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x = v; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 hx (h1 ▸ hv1)
      · rw [if_neg h1]; by_cases h2 : x ∈ b₁; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 hx h2
        · rw [if_neg h2]; by_cases h3 : x ∈ b₂; · simp only [if_pos h3, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt2 hx h3
          · rw [if_neg h3]; by_cases h4 : x ∈ t <;> simp [h4]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 1 := by rw [hS1, card_singleton]
  have hc2 : (S 2).card = 3 := by rw [hS2, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv1⟩), card_erase_of_mem hu1, hb₁5]
  have hc3 : (S 3).card = 3 := by rw [hS3, card_erase_of_mem hu2, hb₂4]
  have hc4 : (S 4).card = 3 := by rw [hS4, ht3]
  have hc5 : (S 5).card = 2 := by
    have hsum : ∑ i : Fin 6, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_six] at hsum; omega
  have hS5 : S 5 = b₄.erase v := by
    have hsub : b₄.erase v ⊆ S 5 := by
      intro x hx; obtain ⟨hxv, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => hxv (mem_singleton.mp (hb41_eq ▸ mem_inter.mpr ⟨hx4, h⟩))
      have hxu : x ≠ u := fun h => hx1 (h ▸ hu1)
      have hx2 : x ∉ b₂ := fun h => disjoint_left.mp hd42 hx4 h
      have hxt : x ∉ t := fun h => disjoint_left.mp hd4t hx4 h
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hxu, hxv, hx1, hx2, hxt]⟩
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
  have hb1_S : b₁ = S 0 ∪ S 1 ∪ S 2 := by
    rw [hS0, hS1, hS2]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h0 : x = u; exact Or.inl (Or.inl h0); by_cases h1 : x = v; exact Or.inl (Or.inr h1); exact Or.inr ⟨h1, h0, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hu1; exact hv1; exact h
  have hb2_S : b₂ = S 0 ∪ S 3 := by
    rw [hS0, hS3]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hu2; exact h⟩
  have hb4_S : b₄ = S 1 ∪ S 5 := by
    rw [hS1, hS5]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = v; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hv4; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, map_union, hg 0, hg 1, hg 2]; decide
  have hf1 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, hg 0, hg 3]; decide
  have hf2 : label g b₄ = 6146 := by change encode (b₄.map g.toEmbedding) = 6146; rw [hb4_S, map_union, hg 1, hg 5]; decide
  have hf3 : label g t = 1792 := by change encode (t.map g.toEmbedding) = 1792; rw [← hS4, hg 4]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 6146 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6146, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf2⟩, rfl⟩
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
        by_cases h2 : a = 6146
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
            have hc2 : compatible 6146 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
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
    have hc2 : compatible 6146 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 1792 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 6146 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H221c

namespace SupportCertW13_H221c
open SupportCertW13_H221c.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xbca8965734210bca8957634210bca8976524310bca8976532410bca9865724310bca9857632410bca9867532410bca9867524310bca9867524310bca9867532410bca9865734210bca9857634210bca9876524310bca9876532410bca8965724310bca8957632410bca8975643210bca8975643210bca9875643210bca9875643210bca9865743210bca9857643210cba8976543210cba8976543210cb9a876543210cb9a876543210cba9875642310cba9875642310cba9867534210cba9867534210cba9865732410cba9857624310,0xbc98a75642310bc8a975642310bca8975642310bca8975642310bc8a975634210bc98a75634210bc8a975643210bc98a75643210bc89a76532410bc89a76524310bc8a976523410bc98a76523410bca8976523410bca8976523410bc8a976532410bc98a76524310bc8a976542310bc98a76542310bc98a76542310bc8a976542310bca8976542310bca8976542310bca9875642310bca9875642310cb9a876534210cb9a876534210cba9867543210cba9867543210cba9876534210cba9876534210bca8967532410bca8967524310,0xbc9a865734210bc9a857634210bc98a65743210bc8a957643210bca9875632410bca9875624310cba8976534210cba8976534210bc89a65743210bc89a57643210bc8a956743210bc98a56743210bc8a965743210bc98a57643210bc89a75642310bc89a75642310bc89a75643210bc89a75643210cb9a867543210cb9a867543210bc89a75632410bc89a75624310bc8a975623410bc98a75623410bc8a975632410bc98a75624310bca8975632410bca8975624310bc8a975624310bc98a75632410bc8a975642310bc98a75642310,0xbc9a876524310bc9a876532410cba8976542310cba8976542310cb98a76532410cb8a976524310cb9a875643210cb9a875643210cb9a876542310cb9a876542310cba9875643210cba9875643210cba9876542310cba9876542310cba8967543210cba8967543210bca9875624310bca9875632410bca9875634210bca9875634210bca9876542310bca9876542310bca9865732410bca9857624310bc9a865742310bc9a857642310bca9865742310bca9857642310bc98a65734210bc8a957634210bca8965743210bca8957643210,0xcba8975643210cba8975643210bc8a976543210bc98a76543210bc9a876532410bc9a876524310bc98a76524310bc8a976532410]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s8 : State := ⟨[1792,6146,225,31],(readVec13 [0x81840a2048c806203081820c086023005500a405102841410a04500a601280920488242120890144822211088504242111060828,0xa104c02501240915202881420a085022809401940490244121090448124031808a0448222110888244061210888424142091044,0x1240910484241114089044422110c08504242110a40510284141094049024412108c045022411106403101840c10540290144]),(selectMasks 0x1ecffdf3fffdfe1f8f80 initialPairs)⟩
private def t8 := readTree 778 0x8240008300008280008300048240048280048280028240730524820004820022292400084b08000308001288001b01000301001281001a80401a88000288001248002281000281001241002240402248000798900024a0005882000882002482005480805812000818000814000818002812002814002814001424005422005f3420001420005220007404001404005204007201007220001220005120009204001204005104009101009120001e5209400209100209400109200942222000230004224004228004222004228002128008124008122008124000130000128000122000130004124005e484800086000085000084400086000884800885000884400885000445000c44800c44400c448000460000450003cc091002130ae8cccd334466648aae8f4a86e0240567038cc0e7614cb2792e9705586b5028eb96299531522970ea4d15420a40010a80010a20010a40090a200952aaaac868f4666c65254f2802c0424b086f4a700a8598157530368ce4f72390d22694cf195366938b4033332124098d10999cba3c82b810acdb1a01b0cc5a1b01b9642dbd4e40d2a15cad942545c893e34e0a0800290800890400890100885302000a82001a81001a80401a90000a9884001484005482005480805824001828001822001448005444005442005814001424005422005620001520003f2a41000521001d20801d20201e2800054a54400032400072200074080032080072040072010072400030520a40010a80010a20010a10010a40110a203962b2b4c868f27466c64444ea8a02c058350640a70b285816b370348cf0f36394c34692cf1536f188658b4805080089454477322623338548546765015032981242a43cb0790278c15b6a9a1b49568c9ab763819ca34ca7a011910d5c88a1ccce11951a5d940540ca46890ad0e2c0e00a5aad45e7061525a9e271ad5ea06acd2af288640007910003908003904003902003900803628888ad8d510d0cd0e5d619599e24044089e28e6c8d815011b1465e2eaa587161e1cd06a5662deb10f2ea9844445a6222235396589a67105012389cb1243c414277b569a8c90a586730a68579b798a6734298288000588003a81000641000e40800e40200d8a1b411153e4ca5d1339bacaab24200b0128ac6039e2c813a4d4b89a3440e5d4ab3db18d42515c6191dcbd41280007220007210007208007204007201006a8000ca4000ca1000ca0800ca0400ca0100d864d1da121ad488899d4d513114eb004c20b06a62dc94214152e9a065ce72c58e9c5931e8e49af2694aad2a05080035040035020035008034292200152100152080152020150600150500150480151200151100151080150a00150900150880174a540802290402c90802c90102d18008714008691000e90800e90400e90100f45508021894888895ae51110cccd9d61d659e200540ca2aac2c8d10e09272545e29a459e972d9c726ad5e05a68db10a98225296744483333756567501603243a42a02365c045159cb8a7b16ac7899816a572819a74b89981161f16a62518cccc88891a1c414048d86ae4a470b0dc2e25518115db2a1a6915e2e5ae9d11c94e7022224c5611117a650000b7563993c00141372102cb2c5a896476b9a45787ab9845675a864548b29c22800be81004520805921005920205a28001542001541001540801540201689a99e33d11114223acb3a32cc008841144981a061d94cb0abc253d5e0ab1d638dcab53e34a29a5d4f0a1000ca0800ca0400ca0100c84894a9998ccce252b2c95e6dc9111d19404421cd2580c91da8d656b062da286f255df146ae4ae93226ca0d6b0488005484005482005480805418005414005412005448005444005442005428005424005422005d2a50009a44009a81004520805921005920205a30010e28010d22001d21001d20801d20201e28009b4c9ddad465dbab53ca4cc3ab380881a13e505cc5bde31c48a512938c2b1a22c389b13142d4ab2194e0a1000ca0800ca0400ca0100c8511188888dd55aeacda26655cc800505602e4b15100ac6a19cd728d659f2185ea2e4db268de18d0a784808041294100044a50080352000151003a3290100b04800305000304400289000a88800a88400b02800284800a84400ac40002a40006a20006c08002a08007e544200089490100f14000312007465290400112a88000648000e44000e81000641000e40800e40200e4800064400ea4a4148002150002142002148022128074122074128002e51ddc948920cd8998e691c954044125ae082dda99ca6280d5b2506d4dd2b084d6206a72e9322e4caf169009103a1282a00482840488cccc99111b21199abaa932008822dacd9a849b0512cc4bd53190c25b40ba5be0d43545bb211c63ce014202424d1d9219618c88955511004c04c84ae102dc95c294a5521ee4ea591e2da2a4ed862a5d5259e5039736686498552577274368ba401103225ab90c356306757ab6b219c8a4c891ba434827b5ac4954c87a4281000641000e40800e40200d09d99a929324d131421bbbaaa1b6651900a00ae3cc06192d013b1265d30bca40c5b4d1bb4d2458e5c4d39c59570c20010c80010c40010c08011204007201006c4955a2a4c9111e19488ce90d91de6140600472d0ac160c3209d9d0d698ad1d64ab26e1e729ac6ad8f10de6ab0a20001610007620007a04001604007900803628cce0888912515aa5ae19de61f0e940541871cd2c0e882890cc9215ac71d669c69b262ed1659c62f2114aea810331022106b27336826c7849ca10554934a3bcab234b3642018967c1602b58a98578176627509a241000548002148001d20201d0aa20001920003a040019040039020039008039200017268664ab4e93184448688a6d150b2ce0320256cf41664b18a920f6d039744a2e8712d552cf79438cf08592758484001c82001c81001c80401a13333574759682222746a46b86b31040521ab98132a273317605b948cb89c65a404879685b9ca56237a2250000e48000e44000e42000e40800e40200d50002548002544002541002541001d20201f0d8889a19b43321c4891109bbbcc59582c022b935950a6501930633962d8d3c4bc9b245e2c4d2d5ce21b560d60c08002a08006a0100665240402c12000c14000c11000a24002a22002a21002c0a000a12002a11002b10000d951080022524808078a000122948200089490102d240002452a04001129510000893496222254577aa673b88554346690130728a5b20ca5a52b4056c137a89b7c491b3841c96371968a68b42aa0c9d19998cad22224c91dde55404805d606e01da9a1c19532d64e8a6c6b090cead4932610e9ce71a784333b97b2222394647758598a10410562c31832721b4520ca76439b60a85945786ab80a96c735bc9e0e10446dd9ac1c910cc5000333166ea54821a8a2d5605002f12a59cca1a605ccdc31899c90e9cf06e8043485a779a22235335362472880150146c7b08429c083737819ba256c9a16435b8795a1c6b94329aa012020584915921a231b31bcc1a52aacc3aac4a80981212bb6314a022834564589bcc89d63b5be0dc50e544ba452dd4144002514004112002ea1002ea0802e90102cc4cccc88895112de61d9216a5699c06004959ec80e903090cd18596eb22687226ea5dae285659d160ca88a200018a001c890042a0400150401c480816622222000064e8f924d08668f9318b6f4428acc4a207340a20eb50768e536858f4d1306c936d143306144240403894a4100444a4808161295548cccd1d0a11ea2e5591aa2d645c07004ca618c169a8ec116c86271eaa5c711a2289e5895e52d15b0ea02224847353733655954673601701226bba02343450581ca895679681a7b3c9741a689b3594b96281004590007d9000ad20205909999911122222cb3b44baac80b0091a4b819214022c48d5b2b8db643cd3c32d5d8cd3c1429a4b0c8003d12002ea1002ea0802e90102ca488891250d8cdd19d614d961c05404885e280accd140d32e9d61a5da26ada712e8669a1d194e6606400076200076080076040076008075292d2444466670ead4d0eb4c802212468f041276a4c074ae9631391634ce8ad50f588af0c6b2530240403894a4100044999b929132a22c42ba31a133cc4935ccad0088291cc5059ab6011ca44b0d23ddb2e0923b8b55e3cde4521d5e580c8001cc4001cc0801cc1001cc0101ca50ccc88a55999288ea5214e1405005c96e830da700ad9a1945d0e6721d2a62add0714a60c9e2a60a2000162001ca04001604016480816526866a445290e4ec8710aa8d20280ea43741664ae0477382b7508d128e34d71358352d0ea4d2730282004a82003a4040399822233335b5c6a9b24444725aa2347aa680110639a950c2638034545a7b81c4298ba567b1c978cb8796c267bb012020150600150500150480151200151100151080150a00150900150880168a88401112a2400f04a4808071294820088944a45092ed0918ef7666928a585669772022106d74f205070e810a722d6f9596832b44d8a872f794aca944d58502008c8201e48101e24040b213833655758765227394443501106324a804392bb54986a1572791b386a241789769a586592a96142005d41005d202058ccbc9ac525c2d4311119bb32350088299234064a94e1dd3642d0da3c8d3ac1e0a591cbd322a594cd1408022a0803890102c64cce115e559d510889e4d158dc05404c8ae100e4812e9da6055e9905eae5a15af2204dea59322a6848080712488870cc4d7286669247792313262ce03602aeb2e09806c8d42cb0e486590d752f5970a5524f19857514c24040389244497a655556832233487087cc0b69301116455cb08453a20b8796c2439b7ca6822a37986ab97c42379a8141002541001d20201cc991122349aaa4b4a1b12d2822b284809ba140ad8492c54dc203b0c61955d33e1e30d1bca2b3d93dd4d10a0100625248080541800541400541200544800544400544200542800542400542200562001261003ac29248081692001291003a89003e88803e88403e4808078a001289003a92a8080f84a544002542007444955a5ccc9111e194a8e650d92ea2140481c721242d60e00d6de9260588d1e6e9ca71ac4a9b2f05a94d2af2b042445aa97772892653263463ba10210378481a479b1a8445a96023b580c527b3b65c930689c596a7a021ea24e150889594d91965ddcc900582044a6f01ca4ae55c1d68a6d930ce16ea6b18d2ee068d10d9ea88528aeeed064704c84e94d0732aa02c0822556e0b750aed2130ea9124386c684d752797699146474af402b3193a4911b2aa3aa1c00a03089544d03120492d2c4bbdc30a9a1e5bc55421b9cd91dcbc8111007d10807c90100e6524040b490009113333c5826964a5547ba7c87796b3211101604251a84c3570324606375ba98c2a9cb589872ab41a9bcb8762ac12020584911122221999bc4bacaad4bc10c380a830a1d48192282111b350be5cc5c3b654bdc52b48d45e2291d0110801890100e45442020a4040b49000948801d214888866664444f2b8cb10ad14ed286402c0a232f40487900649685072d6f94b0d72ee2d3794b70f386a8550333499a2bba12a41d11ab44c80a038895358339bd9ab03454949c522565c624928952c3a9dc94c0c20080c4006290102c64cccc88891112d5ea9e2166e8c80541845aa640c902090cd09e26d95dae9721f16e45f1a69094de70480807129248081692001291003a3292a20012a1003a229111889d8e5cdcc9611a09e165805c084ea25710e00c926c0f12246add5aeb245e26e9886e94916ea8002220111065b45c651862396a70543471a2b3ab1382361450c962a984705946885c7817209211998d555dcca4964d2d9ea0044090ca28299d6c149f1aa24ec51964a1d0662ae8ee5214de2658664773bb2a84a8398254235a10710580c6b16c7197b2c6b9a4a5367a94339825450643242879981dd088dad629228e249524ea841c494225899f2c70add05a6b2c22550ea5ae8d5d4190c94f1e26061003f62002e48081632666644448e88d70ef14ead16640221348ad6087852048649778334cb0f37990374d50ead2e6a5938320004b10004b08004b04004b00404a944443333222296a676a57595011085687bc0432bc324042b361ba799b8a5619a7a657982354c98190001d84001d88001d82001d80201d492ab119993bc3b2d1ca3252280b84210c8d82c1849abd5bcab515a3c1e55b5cb6210b5419564cc090100a83000a82800a82400a89000a88800a88400a85000a84800a84400b4524920205a48004a2800fa2400fa2200fa2100f920201e28004a0aa0203e12aeef066cb54444692c4688ad4ae7202810c550378f47806480f52306caf6a36530d8336978b0d24696f4c313a4299c3baca355a11993b00902898d4a839d854b9c5bdc349522a164c516325c0a2b1a5644c112007d11007d10807c90100e85d5491290cce59659da596a15e220c0441c8ca282d4d81212e2e9c5630984e5ea6d92b0972adf1592e8888803e88403e480807326666ccc4aaa97094d5172ae8ceeeea6022084a4e6806ac18d0ef702945393430b712397459734d4d1274c44201f24040391665624724348387b987a5a51295916b100042839a1a6496c2814b25a7b9ccba8438532763c57b973c56a6120201c4a2221c42c9991135e653db4235bca92aa80884b91da84219304125244518e4bb65d4b8d365ae5d4bc9d42d5090100a83000a82800a82400a89000a88800a88400a85000a84800a84400b4544200989544002524002722002721002720402720102724002522007512007d11007d10807c90100f140025120075c5492eecf30d90a21dd6e52a4e20805c1686ada01db31ae28271e10acd584e55d0e449299450c88e25e8888803e88403e48080732666444d4cd2a888f7050b50e848e8c60220d4b287406c4184948c50e3967630f2b8e32b5316af8a51874c240403894948401ea4040b49000948801d21565a47292223883553a9694854201107433860852bb5482c0258791a6417a6a916cbb3947a92c759e24200f520205889993212a95451a1aa2dc49800abb108b4bd9d04381d029a5ab4c5cb2154c2590ca5bd1c29490c0101225108cc9dca9a514cdd61250da005418845da4118e9cd142dcd2e1aa56e0a06a54ae9e26cd60a5860080712aa4884ee508eeaac7469200002230c64612eb8d968eb18eb3659149152736d454690c84d2f2825020005020022294400014400088c0900040c00040a00040c00140900140a00140a000a12002a11002b08000308001288001b01000301001281001f9510400110400445448000448001114a4080024080088aa10000a10002910003a02000a0200290200390080391000091000292904900004c00004a00004880004c00104900104a00104880104a00084901cd1547a93732222393a6646755b01405cb28302536a0362932588a17cb947149bc8a1974a8b6817a5bb6ca402440084c2ba33334cd1199922aba3d2a1b8090611d8c30339dd032ce1cbda41561ac50a3ae5a0e54c548a5c29353082900042a00042880042900442880e54aaaab21a3c999b19114bd200b01910c5a8129bd2a145862cd40da33bc4d0e5b0c9a533c54c625e4e08a886eec4c5070a92e8f4a0240e65502c8e091716f812cf226594b0c7682b4574272b94d273730502000c82001c81001c80401a1544000225209400109203922905200085400085100085080085200885101cb13343222265465855743b01105287660b3525924a063c4ba1978ba1897659841763a9b4a873a998028400449119322bbbaa2b3199a280a03114c0bc013483d1cb9da8cd2340da542e32d5e1a2c0bcd1e3ca00000a86a8706767139308433560e42e6a406d60c5924e8ac33162c8b0f34d076a94f034d0e92c219c11113cbaaaac234b331bc80a0292363c011ab281559ad8a4649d65ca0d3c4c50bb09d44d9de4f086cc4444e70aab0c8f2952d06026044b4a2e16cb4a05519130e628d432796e8d742f926973189373c25b3c531a29c333b11112c2aba220088194953505c1232ae21e448a5be38ac49d5c30d1bc9e4bd5a2dd21201006255020008954400034200744519999115e2225394be33b22b4a2d5c2c00b810d326059934016191a3428bda54e5d0bac34acbe55c28cdd229d802222000064cea6ccd305790e6953424aa96c0c298240c880c38a6f0573464b36f15072aee7187213c3d5339dc42aa1a3349a4b11112a2b809850963d8152e4b2a1032e4bc09d5b8ce259c25c4e18cbb452a1530f0ca5473286c97510a4aad2e66488802414e29316106b90b661730958624f2cc592f42574d98a2d4e77950508000508001310003d01000501001301003b1482440002600082480082500082440082500042480e5c88900008c00008a00008880008c00108900108a00108880108a00085200385100385080384900004c00004a00079444433332222011026a983834272034504236b671a985756b1a985b1a867987956a588024400849199922aba3c2ba33334cd52a1b809041940db4b1bde02b481bcda14651a8e213ad5a4d0e44d0a5c351148c856e4666aaa68ce73570448ce02c064b2b960e8a4a051504763753188cf17432d995032ce8277394829000389520800320407245510000c90001d02000c82001c81001c80401c90000b9482900042a00042880042840042900442880e58c3c4591123ac92332abd199980a029364585431c992c021e38cb15d0cba55b458d3e4a2c8bad5b9e500142002251520dce48a18cd890952aad405008d859e0b10e824c80aa9e472e1645d2169a16e5f230655d6ae709349684675a222675344845a7015043221ba0b92aa08c2548361c57b1635bc976c481739a68c7b99e242000e41000e40800e40200d0a24232c539111999ad3413d2b4a4a00b041949b85a1d054a14d4bd8932c628bb5d28c65ca30c2e3dbda531201006255020008954400022511149d99b2d229aa213393b4453280b0118be56212c041a2825dc8c63d350abb1cc3d25e4c90d3e244d20000042c42aae850acccb707374e0288738c07674c18ad224f8b08502934ae9250f4e430b1728195244449924ac3bb993a33330090428be34035bd63243a28cd195d4da89219d4ad94c5a1d1ad4d0688af4d1050c8664ee752d18e40220a8a5740e91720a7870ef225068c834ad25832f5524d6a7373828100389520800225510000c90001c88001d02000c82001c80401c90000c8801d41482900042a00042840042900442500e82440e8250005ca3bb92912419b1331cd2392a80881a34c5d83b53b14c051ab4e20da9bd26109ac40d4e5d2645c95e50012207425dcd5088999891255a0c9ceb2405c08562ac5a1d302c95e819f0d0aea60e45af16e8e254e26912727856663c3792243b4255567759a401206138b91076426035a5a277c96b528a81349cb9abc847a89348a0281000641000e40200cc9a19d1293234134323bbaaaa1cb9c1900a010abd9839b2d813b4b540d4b92665209cc5e4c5290d65cc365d51201006251199ba22152ae539c91b335baad4cc1a288009945c24a9e20e24ae0ab4d591833a1065b3be0545c953dc3b2d71912b758c6aaa68844ed530448860300aec25248eb580a8416c48f50c723966f07631354e32c66913c302000a82001a8100199504800305000304400289000a88800a88400b02800284800a84400ac4000345442000c4101c914a2800044a520800320407245490000894a8100068080e48a5440002252094001092039228988911d06222069cccce05258981541c8e52c0cb26010d9a0dec56a27329a5449c71692de6db1c68aae982522333864b4483675758011062479b2602498c350c3ab8c17659817a526ca41b897b3a93a99610ce09489d5d695611a5898de40501492f1e024d5a8091cdc6ea310e5a1684af32a45d84ea26c9ae785793222264687884656a7433301406258a396038208263b67c51ba49514b879a1bca495719b72bc9e10ca555650ca299a10c99ddde22180485401d72af1c0d9dd60e5aad30906e68cb072ae490e6196d1a32902c9cbb4b44936aaaa8739872a8740170523a1650c4b0cb69cc178a23523178659b85c794665132448ba4122231ab395b5191542b3bc9ccad400b0120e3a44a63e059484c1d30adbe4c3a8b1d2d5921d461a92c4d20d14444d0b2468888f24666030280aa6d4978600c4864832cb6f14e314d2b757052f794e72f282412800212407245491159b1a3b5431a3abbab2a92200b0392c60b8152849ba5d19e5c14d255b8c32cc8b5d1e40a4dc64d1064e6c88c4f09708ee6aaa02e06aa42d34068b928e10918c433743452d7064ce7715322d752412911999d4c43333ba2a2231280881933b9d58132049bc2a628c5cb5454d8a964c58d2454badccd0ad56444488f0d26eeaf0c86660220e50a778e1464124e66958a370d32a394d16d6f228b1356893425408023404072450888c992db335129b129c3bbc4cc882100bb3d2040cb04b9b4aa5d43e155a4611ac19252de4659ad4e5d30222344ca864e00014e68aa651276382112ca300190b6472c94f928ce654f52a64c8b48f644e13031abbb9113192a2224b2c4b1980b013a0ddbc51203a811d0e44b1acac0b1d5e53cdc4d8ac51a4cd08888a1cd2569519e0cd4e9d5a51004408c9b2280a4ee28151d856d32726e859e262855cd92da25f278222244445857a386536980110242376a492b504905839167abcb761a38ba198376ac8558e141006c4aa04001128cccc888951d6a519f1d56d29322998c805c08e2a2418c95409ced5872d9ea61ad06a632a472dc52e325196b056ab72ab86233344446265979901103473880c924c04369ab5c18729a1576282ab385bac7562c99c0f14d966eae5b30844440000994d1e2250c9d2812c645b00059d8d4a2a4e9e6e2b14a2d5cd8a940678a200018a001c890017a0400150201750401762904a00084901c914844510c68f466670eaceacaa4880220e496a61446b410e8b318c94325736e34cb918336ed477912d9441112a1b21b2b21baaab218098a9414d054105d842b860ba64b55b09dba4d25b541bcacbc3c90c6864e44cb0b14e6ccca4e8880220c48735160758124c8eb8ec36a73563124f8b89731134eb773421b191153dc23d4b39c2aab2480a0429148b811e2a81459c45389a348cdbd4235bb18d4a55ce2cd09482008c8101c9149502008d0101c9122224344b36734337659877a996558016032259b0c237049489c51a867b1834cb6aabc8195671ba857aca80001306d4884cdddd48552a01da698d2e5c1d80d431d8e9452248eceea60494ac228455d20862a685555778324433237496aab94267601203556ac06534076846b198ac423c128b9aab81c9273718a9ba0190007c49999911122223c2cb543b2c3a43880a811995481a21302658c3b2d4cb3d8d42b38d44adb0bdcd62a500a080362488891110ccce2ae56d5a655e9c8dc40540ca1aa4108e411f0d2e9c5625a606b196c62df29ac72a11729064000762000760800760400760200752000064286428284791371772ccccae35800d0eac096ad92ace4629156724e39148624f5308653793402520800320407245490000894a8100068080e48aa200011270672acf369644528ac8eeb586d020c08242477864f56e836a1316d95931468ac148f2ad193144af5748422cb1b31111231ac229cccb80a0b0105cb3c9015cb09ba5c52c29bd235b8d1e2c26539ac1944c068ea455724cae8689110ea6cc02609042d6149912048d6e34526ad4b8c326e536ae7234f0ab15345439cc39543a3321dddd92cca55300b8591ab5605b4864dd60c563922a0c3e29c91bc0a2b0ab1924d00c4002c255548cccd118a1d25991aa5d5661805c214ca84294d80ed30a6c629ef2049e6865a9d22ca56d211da806040161292f68ced0b06d8b504d47537996d9202e0a843950179406d590a4962d2e632f650b2e86ac330a4684748510000b10007502000b01007304007294366222279994ba768385555647a014085295b806250c2899a9713468c7ab1346b183ca741cb7a3ca0140801c4a90400112941005a4800048913b42aac4bb2999a353ac21b3d55159c20088594de65011a04ad1a9d3b420ae5a38de434c38d923414be354d80a0802c2625490d118d9cd1ecd19554add5a2404c2144b04296d81151a6ae248df1c8ead1a26f1e2886b25ee9a8850401612666644448888d8f3350af0b5132648202a084d153606840c527892f4370d8b8e356c30b8f4c38f572a74c20c002a0a002a09002a24002a22002a21002a14002a12002a11002c951080231040724544801e0949482008c8101c914a5000f24800f28100468080e64080f24020f18a4148022144072124078122078128022124072c4a122d98c8d1e66588d14408695c2305a1d6e611a552e988e2832dcd48e282d09cd825299725009103c1266670eaa4ae8cccc88ea02210644974166a86ced253682d51343164aee94312b52f16ad320221a432b4334ba2aa9d3c00b8319150a48232b5e041e0cd95395cd0c3b58ba49c2dad1ae1491240079408023404073204079201078a5989a1ca4a19d55551110cccc044090cd1819565014ef285e4a0a8626f1e24ac5daaf229e5f1660a04011a0203990203c90083c426666aeacead044452d4e88886a0220a649700872464a8d9562f3130356acef3034d9738f0ad4853828200d891111384b435b2a000054c4aaa22b3579663178a1281700b470ac23984569c52b368b496359a258c4c0a4281004540805d41005cc99a1b3ad3aa33c4491112b1aa24a1a8088419145049d1242e2a5e4b8c534d58b2e3b38e1a5cd5bb4c65209482008c8101c912262b4333a476555932a54263a96a501117900a252845b73884b39c65967a3b84b86c247a87a9c6c5ba4141006c492429999e4ba2d23cc29111bd00c898303651195c41938cc36228c54ba2b2455cbabdb522594b1140010c08010c04010c10010854d248889e1a694d59cd9115004c482011acc895a092c55e728c72e1ea5b25da90d6b226df2504a4100464080e48a4666ad9284444a9728c8af5061513602e320456610648d61956d8f2b0a30f4c96352d0f8a906b348f54411114ba2bc2b1999ba2cc3a30088d18103411995ac2cdb23d4dbd22c353a4c32dd24bb429e4a04444f086a86ea86f753813092022240ac520c5301679516a8f6f0d4872b09726f4758ecaed92c30200b09000016822154482144cca701739a360b564380542408851a92677269815a15b7ac987612ba7961810039808039820038caa3d91cdaa1b5493aa19444438098b833454c3b005c42495629b891cda62d8c951aa5bc92564b0a0400e25482008892422755554795ab9333427b86256668b0140523163802630b4c599815bac779b124a8a97c63a97b86a8ca814100584c3b9a5cacda4c411119bb32bcc008841922d303d9041e4b5bc48ad260cd24530e291d3a329634c098100044a82400182800182200144800544400544200581400142400542200562000161003ab2944200089514000312007445290400112a4800064400e88a4a8100044aa20001a1003a228cccc88af11129ca5f19d915a516ae16005c085a8f2c0c9820b0c8d1a055ed2a72ac5d61a565f2ae1466ea152c02355234463646695847aa89570170412183b9056a0b4a6c5675324c7984c321b5929387aabc867c9e1ea99cee21550d19a4d2588889515c04c28492ac0a97256d0819725e04eac725d2ce132258c65da2994a98486335799aa3294584455b877763a20110962a7c97835a03970b986bc7184254b1c6341a2bc54b6c23bca813c13b12cab2cd2e5bba222199991100b02c0993d851a04a619a2b960bdcb5455e28c34d65b10dcc545a530a4b4e8d0ec64d0ea88866602c0a32468e16a69609066912394f304d536c24ead4b6353859728246e66a910ae4d4b644492ccac9674f1002a04f35185076cc104618470e2b579296cf22a948353978328ed95404881d094344655a8372223435677756401603822b9c0a42772538409ab185a96ca93b1846316ba1b597c9a191988a08d0d6652a9da0c90dc04c18555ca831a4980aa708ec6a56e11dd5186f2121e96461ece68495020008954400022444448ccc911e5e31d8cac922d1a59c154308e2858050804e9211a9c94e72f1add6a25d6f26a6ea19c986a056b47787262483333ab555924601108752c709523a35074a614b8c94b91268a9a1b684bac966399c12151d65aaa5e258cccc8889511006019484dc30acf01ccad9185316a26a61ade6c62b1465da8f127843c436a9b6a29b911110000326457a89c0275b05a1c16505168b47362a763428b979a8c3428b3019e08a098d96dd1298d1155a65cddd62a8060084a692d09e42d91c1284ee16a7295e458e172e08c6f0d5b290492a20012a1003a228cd48e4f676ae4a6cceb33110648880300d4339780d12d6f90136c862924eb4474b38a3864f56246a5095034bc32a4253cdc999991112baa80b820b11d02c91e029965a8cb6423d40bdd24d33a4448d5b1dace12e70e6ce6d0d2b54aaa8888444402c06263721848b80a49708a52d1578f4330d0ed75276f13458f3c33323bc4aaa4c55143992a9922180c83190dd6535bb03ca83ad218e392a4618c54e4db109a45a564f08890cd2eb666650f486aab1554445202c08325561284a84cb5806c43794e70b962e71138d6e3730e9948502000c4200bc4100e1954400034200744519999115b2225394bc33e22b322d5c2c00b810a644d8193061419521c0abda54b558bac34acbe55d28cde2d602222000064cea6ccd305790e69534c56a8a2c0298420c808c2b86f0572744b36f15072aee71933413db21c312aa1bb541e49a9113a4c00a050cacb043a9d84391638e532925c30d5e1a3dca51b58d4c65109482000895240002252333859a24644c5564b2a77b2a6883321101604151c840359072b3342ba597c687264cb9a9726ab871ac9ab3ae1d550d19a4d1888951dea9a4d6004c104a0a42d4e9e90941ac632a5ed71c52e4e3098e5c5a296a27011110000326443c436a9bbab2ccc957a81259570815b1b06c0618934762ab4236a893749a84c329b0a20888911115555ecde5a1a6ad8f0a6a8c0440a1169c10b141329498e46e2b23065adcdd864ee0dea5acd29862002812666644448888b0f8f6aecf5732642e02a0430d518068e08472685362f4ad993750b6f8cb4d431968b348502000c4200bc4100e193533228a6444858497b3ca7c249663201103256b94038c0b27684bc561a947861a7593971b8aacb259ca61252400252200744524a88004a8400e8893b9c2b19221b332514daaca45dd5380883194d605bb23e295b022d1b920ac4ce0c55a8e4b41c3d4e25bd40cccc4e8b6a84670ae67048b5360240e2278c12d4720e6cd178a374e4892b904b724995308ae919383b62445d51122a9c4349a4dbc99008843b1cd45e128142db8546658d321a0bd5909b62ab3a19214cf084e71376ab26a884c694ceec5100241226d5010f356128f896d12c6a2944a3450eb852a6d79498f3c1c2192ac93bb49122229b3a2b9c55300b8108d5c30196052a1da3e56414bdb2b41d64964a5c0d42cb3d20c2002c24cccc88891111a66d5dd62e61e68c85c0540c5a2a700d08188d09326069dad5e16b2ede5699b06de914a9860801612888866664444b511932ecaed4ec864c20a3800f53828476870430468d172b56ecb590cf72a16d5932a94c308004320004310004302004304004294444333322229986bb7a85b75a75690150311289304920234acb234b81c5a67765c8a7c8b96a876c95a41290400112a4800064400e88a540800225510000d0801d11482900042a00042840042900442500e82440e8250005c99999111222243b53b2bb00a810c3c4de192019229021cb3cd8c528b53dacc35658b3cc51ae4b012207425555490cd998d9ca629e508044151ce6b02d5a158e6ec1961c6a4c90a1069e0aa6de9208dee50103310221062285563b667349aa20154597b324b425c2c640913ba78810b9c3a95877186387960a1994d5cd0d88a5d5d690d26e00441a892602d8d641490b2ea2c5c9a5b21c50e8720f16a5e0eae70478a222ee48ea00114550a46762d30d860922c2090ec20660f492a7174584f36a3650b52ea845173813312d939a29cb9c3bb300982e10a5305b23c05d3634dac918c25141d4aa4abc0aba1946065107548c4aa8ccea4872aef768d920221584f37810cf314f616b5144682b8d084392a636cf647493148310017093333222244446796ba5795885ab327101503168a9c03420723424bba7658c99c15a7b68a9c6c19a7452a618100a04a222199991112bcd2db5c4ac55421900828983b54e0a15db9a10b11a4582e34bc384ae4534b643d5cac531440002c2000ec4000f408002c0800ea520940011224800225000224200213000e12800e12200e22800214800e14200e148002150002142002148022128074122075e51110cccc88880440994ea40d09ca0dd18090de9ac61665c62da962a5de695a160009103a12022204440e646ceea316c692f42116aa88a26e2c4e744e8d405370212d915356c720cb11201933192a993d2ba4cb342bb80885194225dcb56032cbd03b491d8c229a10dad40a44c13dcc9104800305000304400289000a88800a88400b02800284800a84400b252884001129450000894a4100044a5240002252540800225e659cee21550d19a4d2988889515e5404c244b1ec82571a9508196b1e04e6c5eb12ce12e2b0c65da2a10aa872a665b8b2253674596433385920190a141a730ab608623b7cc59347a87c58964b927a841c522399e158cae6688cd21511121ddd58a580440d9e2f1c0c902a4dcd5aad6470a260689af26f2b12a16c91e785083664cab8422286cac640001718f27436190e0f78c90e202f6d5092a656a9314464386cb2c84b41404b14ab43bc191232a2219980b028a194ba849a05391e5c60bdd2b5bb50c4ad5b143d265e4800000c91086d0b62222b76644c84d266f355842260500e210ef6572d0a9878d2b0694992b4cb26c48b614c3aaaa1e244429b9a5311111e44aa4ce400983a1348902c5042492db389e2d50b5e21bbe5cb40d4b3dc515408928e66674b0ac6eaa44450e9766d1002e0d643137884a80704138c2eb47712af0d5922d4839752c5494c29994535585743685a36672222bbb925a7013051c9b8209b60956262b16a8c3477815ac34c84a734a17896aa12e9ed8888d0d5151561e6618ce005009e586b00c94148e5d4e4722d1da1ad05f2b1a8a8625ad6683233a59c5254389c98444b6573688859777011036428709354073a9562a1c84bba1c9256c917b2cba6874baae155551110e720a8e68988a0de5586a69c849c04c318929c11709812d545f0eea1a05e4db2e6ea1f2286e5ecd2c0492999a333abd1111a249325463dc340c3900c81c12c5a01bc9ab1502653d98aa3650dcc0e395cbd5b42e4b550666a4e45048ae6f4a8873966551602e04282d7206541052975790ceb2b36cf0b196ce290a748d53830400b09555722a28345666298754b44240110a93374b053906247564c9863ab1a8976812ab7bca588629818100218200208b2aa119999153a9e43ba134ab42980b018b8a4d0293dc1d4865c4b1ad922434bd15b4248dd22c54e094820008956aaa86886930534cee8d84cb0748c2e6a03614252f958a6ea09160e652d4378a2e6d085390f712c559137541b19aba491129b22229c3cd990c400b810d324049921025c65b0cd42be5bd4b1ae3d14e0ab5adbce0c080502562190e4cc91621d108a9ae625404415c8d9c320d2c0d4b22ea545ed1a8725d72992ca5a9caa660a04001604007226888c4cc4ae8664d472f44b1308c024090a335808ad0ec74170b225668ee30d3659752722af74f3820c002a0a002a09002a24002a22002a21002a14002a12002a11002c951040762528a001289003a2292544002542007522007721007720807720107724002522007505e194a8e650d92ea214955a5ccc911004821c526c2e0d6316ce82611a8c49e730aa5d84b29af145a9cef2a090803b90403b90083b3284466a8cb733590aae64c8d11064603614a2f12d052a1274c0d0388c56f2877585522e96a27914ae54448201dc8041d91666893a5a856747774255423382195104063221a3a657c19b56b51304cb890a9864b74ca8b7293c7c9a424020ec491942aa1b2c9bab52221d93cccb3aa45809828d160b815a4e2a101244b3c2d61ddc3659e3538d44bb54e540906947986aef652d084ccd0aaa56e90cb360241263538170ecf8d6aa19162e8c4b1498745364334e635928f5c1c452ab4e2a2119b3bbb5ca4249b9bba114c80881d12bce042505a9a24bc4da8bd350e345b095e1e5c9355a458092a20012a1003a91003b90403b90083b92001291003a726e858cb557295271044c9776f3202e14a230ca0f9008557795132b66ec92e4a6586d08c2a86472f3c48201dc8041d913352226644279679854439a3320160217158a03b60a2c4b6a5ba497b3926879b85c1735844a89824020ec4b551113a2a9c24b25b99b942b11a0840b04839c8b12629418e5b11be2d4e45d2a4db405b9a2dc54e11080202661260d9894e9eed270dd08962a2e9841c641423086e9872ac96d9222495cd270d9ce2dd281950c9e8049292001291003a22913a33214ac331bd222aa9c91543bb180c8310a4085bb2ae351185a3db918c4d565cbc655ca5e1c2954d206b0ec8e84a84704ccd2672a80300e24432166ed816c6f4c6a9530b96833513517456ae8797281bab3455212291993b9b2bcc5ca00b050915c483d355b1b8653de2c909a40a4c62e5a98ce2c234d022200068487842a8174f6b92206ad1103724ed4a2c12c0ae08d6e73484a878436f274546e938a1381a91b13d94baa1c333c4229aab220098490d0a05acb5832c4d5c2a1dd4bbd9251cc3e150ba31434e070c4ec96d2a4a8a6ee5329554f618204300ac783952e82f532f7150c0ea64817850478cb6906b2d3c289489366237abbbc49374225c88ba61071b2508c21ba61cab2536984085937a30a76495470654327a00d61da599a68d151d09508e0806024845cac0d9c2f0da9d922ad624cd526aeea328495e5240 []
private def s7 : State := ⟨[2084,1792,6146,225,31],(readVec13 [0x90448124031808a044822211088824406121088842414209104481840a1900c406083021802a805202841410a014c02501220908,0x1440a10504250124091048423011408883201880c206082a01480a205082601280915202881420a0850228094019404902441210,0x2481220908482228112088844221810a0844290]),(selectMasks 0x1ecffd73fffd7c1f8f80 initialPairs)⟩
private def t7 := readTree 978 0x248400112988000548000d81000541000d40200d480005280011410005210011202011280006ca814001129412000c14000c11000c12008a149442000894a88000648000e44000e81000641000e40800e40200e480006280012240012410006210012208012202012280007ca41280022524150008148008144008142008228002128008122008148002150002144002142002148023848900048a00048880048840044a000c49000c48800c48400c85000445000c44400c4900044a0004488004484007cc0a20010a1001226884aeeacceaaa8c653060280653036ead48b760e80c490cae273463530e56d530272550a594d340508008934882791117292636434740530216a812c1b82640260149593ba78c957384a6b5a9c5ba9774bc39c15154d98c9c8cce16255991c04410ae1e94e414dab1a01da11cc86ae62456d1c8b069e65228caae6787776352586288834945a4b93a7012042491765507840854778c9612ca35c1ab36329abc6a19b3a3b68a411a1c12aaba293921a22c4cb9180981355dd22b019484aa44be0c32e5953b240d1dc0cd3b48c392635d10831004449111199aa234abd2bc08201b20c593a9d160909d4a885cbc23528235bcc33cc52dc43b194809104b2cc6ac4886e02408a646f3550e10b0d280d8a286f45226af50c37362ce8b50d10448002444002442002441002440402295280007220007210007208007204007201006c52094011126876aaaacf644448ccf106e94c03008558326a06516ac050b62d4f2993439686ef36351678cf2650b34819b9aaaacb1111244ba34220088193c15d2ad99202c85ae38a5434d4a0b433e0d5d3dce33a61b4d07466aaad2e452486ec86c90028044b16a260a6560af4f17428ed12d146293629391596ec6c55334488001c84001c82001c81001c80401a9216421540009b7bc4cb907525382a935731ca6005b603514268b9a851429674821c74867a1a69049e24100062100122080122020110aa20001920003a04001904003902003900803920001724b4a8e896d2686d844508ef32ca7700260a582b6818a732084670d254af9630e9974cf4370d2e2d148513558484001c82001c81001c80401a14448673392233765ab259a6bc4401906325c47c0439a342b78152b696179b58aab817c81a657b2ac8a222080122020108a4a50000e48000e44000e42000e40800e40200e480049cc2aa9199b231b312d221bba392be5c00cc90d3861d82b2431a0283db891d42cc254de60dbd4d8c1651264356122000721000720400720100684d9995554910e526b222dd25c9d80440ccb2d71419229581315da684d0885ea2ea066f2adc8e211daa8890800390200390080332222200004e7332a6d8b84c848b2211654c692b0f0032d5202900d4578e6b6e48d4a8e4786b74f2e6c034c481001c804019155352232744847856ccaa74c6891241000239ab15c912a7a25154c9378b467986ba63bc498ab76384632a822020104a904001129510000c90001c88001d02000c82001c80401c90000b948250004492d2a3a23349a1b29115a3bcb29c00982dc648a6029cb5a1501d9548c392e0d3a1de45644cb8b45215d654066648eaac4a9084454c6ec9202e082b532256069476a58187182b6e8cd4f9316f0c550d364b1673842aaa121c31a3329442a1cb100a010bd4c8ad82b4bd24583613c2d1b49d8a43953dd4e511a9dba4e1220007210007208007201006851911da628ccd555a1c88952151d0058084ad50e6d1482680f2606994deea5851ee32a0c66ea1cdcada90a04001904003900803326866c564cf10ccea6aa4ae8698b06402c04298b73406c4104a93534c390f70298b26f7592336f50a744d50480401894951000909495554cccd11259e732eb21caad80600a48690cc15b01cd6b1215c625a8af262d9dc521a84ae5948d280022201110314433628178659aa70b4545c8b24342135162c607918a09a78c6a39b7683170294091108ccd54d5a221cdd180541848a1d202516a80e14d6d849d0e6a865da2a6de45ad09aae48299a675874552392339a6445017021634a80b94305b8794a1689273c1a58bb764816a2523cb798199988cd51129d4c9dcc9166a805c16052a182591d80e91a96c4e60b0a3166ee49e484d608df2e68976446c222593348384557aa201105678a6cc092308435938a791bc431b82671ab6b4572325a99a12904001129510000c90001c88001d02000c82001c81001c90000b948250004492d2a3a25b49a1b5111423cccb29dc00982a60acd5829cce21581c10b162bd5d5ba641b450be34b8b45145d60c674aeb708444a888cf2d0e7040260d4a257888065212a8449335036c6ec2f194f343796af4d8b874042aaa5224b1a31a9112b924b1b80b01ac1bc8d05a9cd8211a15be4289348cd3da4345b6538d3c9645012200072100072080072040068524333687962545663982522aaa4370110462bac89036237a029b89671453468175bc51b98c58479a2caa412265a09ccd09a9551cda94058124cad5ed4268e5d40d4a866119d060a9ed9ca05b306d0aae5079394853693465828862664350111278060a438b9698c0c5b29a7447a62b53b37c5a2ab7453cb9a281000641000e40800cc9a19b14933c435ba9da9293a1a26541900b02ca2d60849b14012a5d0db5643cdc20ae1bbcdb560cdbd41e156120400625274442223583686b7b59333c4955472420170661ba3852463a02b508c2817a49c5567a9b918ab7391c8a492ac0f24af296aed8d9644444000098dd2a224859d5c26c605d801f25288ed4f1966968d18890e1648067864785a898874563355352232744018026913bab028509b4259346a79cbc8167a74c3a5a1b76c4c29e1502000894a8800044a4128002252aaadd111ba11321cc3cbc99a3300b85d8cb51402918291b11e2d4dc0ba320d5c4e3c6238cd3421e2d104cc6a9308e8a866c4ceb00300a8e5632d20c90cea60ec758432f7034978b05235875725512413914199ac9c322b3b1aaa3b80c02309234d50142811ab9adc8c3d9a65e0d3cdc4d4b0a5d1d14c0aaaa666688f2964974d38c5402c04b0f539006af8e06b468c4316d5922ed57250e3722850847302444bb491931aba42abb5ca219180b82c491de58412c2a0521d48e5a33e0b1cd3958bd48d36412d4f0f32ca6704aa8e96d2694ca44508e0260b224957812b412684714ce426b7038e974d790c32ed14551402dc23bcc19522ae6334ca119993a00882ac314d63a9cd03a981e3dc0b9324a0d94550db43254d9e5d008900290440024650000e44000e42000e40800e40200e300012240012220012208012202011300051280051220051210051202053c92b9b54b299333242a3bca2219ac41008dc9244d3005bb26481e03c5a8a493d1a8e55ad40e59e54294161bd6089000c88800c4650000e44000e42000e41000e40200e30001224001222001221001220201130001928001922001921001920201bca413000c12800c12200c128022851dde0c90e4c8cd551da589540440996aaece41cd5e16431a0a51c5aea30c50aac632992a0a4d2f1e8009100613045466a88a8a64cce6cd44024108af837280e4ac06cec957512384f43693038772714b66ad173031b3212c395923b39aa9ca300c021950cd3e03b1482bc33a8dc1ad24a49589b55c5660a491ce5cd088801284800a84801284800c8650000e48000e42000e40800e40200e300012280012220012208012202011300025280025210025220025202027ca4905101a893554666679322257458c3a742017034a21a6c0652b80652b65b47913a8b17a899847cb9c843a25cb9a2028404848888a9b53000039bdc1b24da2913948d3aa083205b858b4d141ae542cb99cb434295189e504a0444acc7346888b70ac6ec0220e6490f3750049208d1649572a26f0a370f3262ad558aca4f592c25535a2844444237936662750110238c7a54b8054606a35bc29617ca28197719a384692b7549b39a1115a0cd8a94d991ed4050094c86646181d0ee80da9dea0a560a871dad1d65ae248de1230414406a248ccd555484644c9a8e225c10805d99ed0d540c6021686b2588d29eed0a9a521ee5a61ee0c54a6024445635255546843301103272793754804530ba8cb96541278819a766b193c69428a68c1220011210011202010ca54000350800350400350080342a0500444a5048022252844011129288401112924a4100444a4a50000e48000e44000e42000e41000e40800e40200dca412802225112da614a48cccd9ca956a0a5804418cf2117010e414ac952ac67219da25c4af1e86d62e9d92095eea9033735555962222489746844011032728b5350324059cba6714c8a99a416887c1a6a7b9c646c359a0e0cd555a5c88890dd90d91004418949314d40c9016a9e1ec529a25b20c6a6e286e5f2dd90ee5e68920003910003908003904003902003900803626e8cb38c444a6f48887110cae200264515982f0990248cf61346b14d36186aa8172ed52b6e6b6c93c488001c84001c82001c81001c80401a943445768578235564988876a9410002319a82b1458b314aa752bc96697c532b76bc9a8a76c956274a0242000e41000e40800e40200d0911121b321c1bc1aac53222d5383008ca812bb58511a4b2dd3e20c35cc49d8be350c1cbc262d39a5615212040072010064500000ba10991131de235d9dc63841aca5500cab960815ac659a2be0cb51c13ca363241bd930c53d1b02530ae4ccc666652b3488884b2e02b046e2817300680d2c68196acf4372a5112a2f542e5164f8d52c48040189540802224d0cdd56092a0890d14d9999d65cd48064209ed85280c9995009ac6de6a3161d0e6eb3066c6dd62b1268ea033345248566997a38222475501106347a2609362c6929b5bc41758a4318bc18752794a835bca9812a04011130444ad4a8c8666773304b0c9944b64a602c0e68778f604780b38952352ed16550c28f8b14c2a83152f64f158134163a2ca221d2b9d33bb1c42808892118405d423ce2e2042e11d4b5b562dcbd5cb45b11ba9cdce06864f04ad04452caa874a92f76c0360e6e3424c065216b2b978c50b52952e788d17195142e8c5353c24a4100444a5240007220007210007208007204007201006c4e6a1e6ec888d995e2151119584004d0932c8699ae04919642acde0ee701e96541d0a1670ddd5a4e78910003908003904003902003900803524266430c000aaae270cf129744720a9206b3406a6e42916c90256d4e30c14ec82eb0c2f6524484001c82001c81001c80401a12222444433a6533659856640157720290a423340348916ba75bc8517a916ba89a1c98b7654396240800e40200c89a223bb39111bb212cc2b5bd400c81c10d2e023dba814a30c5d1a2d5ca9b2b10c48c1b55994d3cd120100624c944c9c40022dd5564cec6dc0c93328810651a95edd180d684e4a19e1cae5a860c2449a6294d81e783333575b4792222644485a8b952a8101706249ac303235402a3b94617c88175a69bc1b78ab16589465a41252080222529400039200039080039040039020039008036222234e8cae600004a648c864eb135643840308c21008508f8b2c75672f884acb274f8cf2b66c794140490001c84001c82001c81001c80401a956662222333457a68974980110432389c06a02b36b854179a97a1b4585179b87958ab7542694242000e41000e40800e40200d0b93429aaa551a99c2b3a2210088131a5cbd011a2d4b50c4b923e1a8cc5c30d63c165cb29e514b1204007201006448889620d290e69e5a15956094405c188d2f0410a971590a684ed9e0ea5ef29e72d26c60d615b1270900803128a886aef845067492ad30ecd2e6a02207685319608640f44ace76305912a34e8c335952b91744ce74011112aa9a21d9c533ccb3ab9b2150d380c0514a530a816382ca11c8b55e4364b89c5dbc6321aa55e1c2d30924888894ccd110e299f331e56e5f28991998c04420959ed3008d24f0115a255c6eb1a862e5c6a5525a9e2e9608ec0910003908003902003900803424444eacce668928b1466b344022084c750d00486c065378ea350d2a2f50a32f792f0b74e697930484001c81001c8040199444455552223978cb783268945011034769820a45225a2ba91c8367c619ba8a71b978a639b63459c240800e40200c8a91145c219a23c31ab2b31bb94180b04928bd648143041e1d3a2cdd10cb23c50da3e2289cda1b144f1201006248889554d10cea5d91d94d1ad49524060249c65aec0a1295010a9869ece30c5aa6231ece45b14d1f2288222255534433835a69976564a7b25a9601108234a7c70239b59042b8b91c6a7a168c9c6b147358a4c385a812904011129294000392000391000390800390400390080362904a008896478b2223599333565577424801706391aab5063a025237b81b9c24ab956148c78bc9168a434c259e0ccd21555d088892a4dcd5c0442091ae5942cc95d654ae5a106adf10626a85b10de1a48db2250499a7233425322548866830191564768a0bc920038306134528795127a348bc7aab6c2459b94248000e44000e42000e41000e40200d490b990a18005c03b33425b98accd4312b2983dd2020329894bc5d3d091a45c8b61a0d39094604c1220007210007208007201006844444ca10002d10adcd8df220656e984819624051e5006228ed19c9709ecdaa16ad194a8cc9f0268908003904003900803324444c6668e868eca90a70d4b4460312c4214152a4e186a957302e6d8c2e8b156b152378cf2a76493c48040189335366667222445b95929c84bb627011037a898cb034636b0264c97512485197ac5182a75c8b524a3a20a189d550cd112cd8aa1a556272dc94c4405808d1c6c68092416a0d5ee25a95f31ea5a0adade50c722930aa84a4100444a4a50000e48000e44000e42000e41000e40800d8a222a184419371113339462646689058072176bc30216643036a591487ababc5748995ac8ba95b723b8a40d1e5555590888919120ce1804c2491e2c5d4249815289645a28dede866e18f1e86cf2ea16b25892000391000390800390400390200352d7064444888acd26f6ca8e7340220b16534816884c096512f42ca7462f2b9070392e714f2c4b934488001c84001c82001c81001a14000064e8222d044cf6868e4792a755620ca372049283218e6cb505484a70ceae718296cf50109343cad21b4c33a1a915121a80889049045ae153b05d1bcb5c22d4c3a31a2b651dbc1a2a1547121000720800720400664888a0e15190d121ddd6e59ad5dcc0440c909ea4309198dd21584eeb2721ac6696f0696668e15d6da809020031244448888aab34c75071266ed4e48a20261250f30360486c8a0a495626d2f98d71358f42b750ed96877482a04011124445090c6e68696af2b0c6b2cf450602a0848334c1049750f8654e2b8d572d22b068f8ae6d033967754843a2a91c919cd322294cd33a80b811a0b545821c82dc4a5d0c4b139dd0ac3be320b4512adbca105001090801091001090101105001a90801a91001a90101b05490001c88001c84001c81001c80401a93748878666364252275935a4cb0111302a2bc680654828602c5b7439a4957ac97a8cb59a43b36c89a0244000e42000e40800e40200d0999c4412a32222bb3bba9b00881211d3e481a3c0241e30d14daac8d33adc8b515c2cb21e15ca104401e90801e91001e90101f04400a91000a90800a90100b05490001c88001c84001c82001c80401a945635a7922833262756b7b6a440150399bcca1043243202546b9178caa156bc87a45b1bc67824893a0244000e42000e41000e40200d088899420005c5a3911bc1b4ac555a0b28648d84d814ab1a153c52129c33c30821abd300be24a091002890802890102889002888800aa5248801e48401e48081e3288c8b1118e119a4e291dd57166a1db296c04c15c966c91c09951419ea2f1068e50c6e306a0f2469a6e25af0ab864001e90800390200390080342b052c48666a8cd06eb558444030280a14f86e60d4966434d08b2e312e8d2471793578ea8b64d30488001c84001c81001c80401aa000f24400f24200f24040f416999635222477742a55376301184082a7c6c905202573b641a98a41b3661ba53ca48b342b9596250000e42000e40800e40200d5000514200514100514020520a3a9a2924311141cbaaab4d180881c3155a35839663b2c4a18b53a0d5cc628bd49421dc994dacc091000c90800c90100c89000c88800ca524880074840074808073294a0001c88001c84001c82001c80401a93433278256a222965434549788601907341a7ba80329c50548612a5c9bbc731469b8c681b7a6349c2a2244000e42000e41000e40200d0cba3539911224aac41aabb2008819312e3d822d2012a1b0dc4e3cd389dc3460d1cd35c3a59ccb0c8000f21000720800720100685155598c88e0c896910d99de0044109da25ee81499909e4c62916d32e84e26866cee1e6899e566091000390800390400390080354000748800748400748080782a90d76c4446e668e8caad50022086a58f141076404b15038eb2cd92e29074372d7394ee47292c4a0001c84001c82001c80401aa0003284003282003280403414344726b262322548577836c01103bc49a69a042778b7361598ac5c2a134881566ba539745c2981210025220025202025110025090015090025090019ca48400e48800e48080e3294a0001c90001c84001c81001c80401a948666aab0ce4c4468e90a9753002c084556358e064a0a8ca72386e970e2d71312f58d16334e6a52d3c22a2144131991aa53aba900a839946546204a1bb139cc8b2d465b38daa0cd3158db4995b4c91240007210007204007201006848ccc991896625cd51e269404458102a6aecd8da40f21c9a916cae1d6950a2ae10a5d491ece5064000e908003902003900803420000e439082cc4ae2aa4cc72a640356d30860cb900c58eb2297528f053508e28f651402b7528490001c84001c81001c80401aa0005a82005a84005a80405c1333366854754442292864a01102752cba303406298379ac15b4c1b87ab8156976985a3427694142000d41000d40200cca814011129422008c1201c41101c412008a149442008894a3000e22400e24100462100e22080e22020e18a44844b2f0c8c848870ef86b71216cb60222a0d75480598e84c1318b36f466e84d53139670d194a6ee86a55045594941abbbba1ab33321a8088904a3e5903313cb039e45cad22a494559d61adc521ab9e314b14aeec726444c974b2a7110ec802206a508f72f047004ae934276d196294aecb36299792d48c653444801c482008c4201c44101c44041c29948a54552226636478b3852111390140972616ca95602a58394b7acba4795837834b271c3b8a8352a024100462100e22080e22020e10a2221111199cb3acc2b59c212aaa980883213ad1ca28159a5bc48b56548e5bb4448d1bb2cc6531bd1511104071101070451110cccc889f09ae161eeb10c955664405c190d9627116cd80a0c71ae61e86b255e2685c856ea32a5d0aa088083812a4100444911119b9aaaca45323a3c35c59ac445100a01928c49591e1c02bcbd0da64b48d263b5be32b0c4de33a1ad4088886666444f12f4d4ad30864aa0220a46ecb588b6700487382ed156f034b3224cd70f350ce4934252080222524a81004449a1c32332a4111149bbcad5b5db000a0d031d3e5994b1101d8e2d23c4b8a5c4ab44a62bc2d61ba94500f30aa46916d26a8c48d2b40222460ed54b8c0b900f856f134869704ea72d695134648b652013c13c21c333321ad4d5a4a80889183acde3505335b81b94e2da153c4a29e41a4515caa61490aaaa66664454d1084d6f74432c02813466b518a46048aec393095632ce9190d62f8e38d30a85303a3baa2a9111cc3429cd523d4a080984b912d363c82c15324e0c1dc620dac9d8a31945e53229bcd06666aaaa44492e94c84d134745220280e6b6d4d86c0a4a478e32915974e917303256d1632f44913822abcc499112a1b33449dd526492400a841538e3329d4d8132d8a3e4299dc20ce3db138c239c9d14f091002890802890102889002888800aa5248801e48401e48081e334888aea6c6c4492e4ad254f11104802c0a86712a3692a40695234c4f964d16b34e38d235196ef05674424400f24200f24040f1966624443325887497893175b01605a324a8b64803688b152a9719457a97a1b3213579c452694122007d21007d20207d4200514100514020518ba91199a222a293b32b4000b8a819185cd121aa00e3954c58b44abc523dccb645d2a45147091000c90800c90100c89000c88800ca52aaa99991124dc3db24433d4a532288e180b81a912589cac1d012e563c35a4c534da63e30b8dce355b41955140802290804e90104ea1000ca0800ca0100cc51110ccc88a1a5595d61900441c8d4e608120d096f1a85e26245a95ee86c9e5aae1915e63848400948800948080944400942400542400942400672ccc4aaa4677150ed2f188a882898e792034126a491960d2cb06d5042e9578348e726e25145236eaaf24d50240402094950000d48000d42000d40200d4800494a49282801282401282201232924a2800484a4925280007240007220007210007208007204007201007240025051c1bdaaab4b2a321111bb9ad123cc00c020a14d3601a106293933dd4d8e2a41d5c34d8b54c39cdd62b641d506666eab4c8ae884450ceac9202a1024577314468c60a5812794e36a8d28f0d4e3957351368d14738488001c84001c82001c81001c80401a92229337754446637824836865c20180375b6c10a26b03664299187a4c5a1b5984a98cb91c3ab34ca2a2242000e41000e40800e40200d0a19991133c333311d4223c5aacd1900b820adcdb029b3c8152e14528ca1ba464bdd0ce5c31462561539d3120800720400720100664ccde1089555a65dee0e951959f0c944201092c56470e628c8599484268a1f121a6c1a96f1cf12e9dab0ea09020039008032278690544d285330a6c650a896ee64aa0220468b6ed4072a124a9734f3437850d8ed0f43178874d7908f93544804018949560c910c98d1d2ed61a5a0a715dd50441814cb2b2e6d505c52f2865cc0a25ab025ea19ea18e8b16e0acd2a866654a939443886a788577245011123527c03064869087c8045ba93679a25b49aba75b2384b269a1e4d2f09a2ce24a29198e9eb2c05c0d1469a01671982e6a4aaec5225cd6c95e051d854c90e15ca6849254400242522222164419887b1333347a6a69a705506163b24032b6b043228437a15c89b8574691795c8c1b97a4a8a419948ce12511109559628cdac059dc4c843102190ea4d416c22b065ee61cb0a2e559260ae8a9660544422687336334558995249015081769aba0943b302592c9b671854a83c67b16a72b12782b3980959911dd511ca48ce08cee159404449d832b24190cc9290c1661e8ada2ad5a5ee62b2616e9d0e670447429556292333357a678248980170214638c3042a0b53453ba81962c8975ab1a9b7c1b8c6a6b59e11de16e6c888d198d555ae1248e005811dc4a7141c98295a4996a28f11e8c5224ea06f2ce24b0f1678478573a8366254443774552836901602182cb709b65a06424a799713645cac95179ba881c23b39a9e2dd15ca6608ccd1998955964ec8dc044121e9a502acda015ada5731c48e1289c72ae056529e4a08ea804444474896aaa706b50c99352f70cacccc6eeee0220684d2f680478e8c0a8d186a3537303759430b39930f756ae477011121aaa9c5ac99a223ac13524e3b9bb808831933d58411b02a2596439a8dd4d8d4b4648dd433c24d162d40924a50000e48000e42000e41000e40800e40200e480049c99998b220bcccc8911123c343d4582a8309d5d9901cb86214923c0e2b55c62a338ad45bc8e55c23c3152121000720800720400720100684ccce73165a1adee969565e190044108c91e028ed432aea3246d9c9e961198661ee11895d588d2689040039020039008033222220000ea58af2ad8885298c211794ce65297402f0f410300ae8c72cb265486b65846b2c8a4c213c481001c804019133332222444957b879a658ca93210150b176a93b034204283428719c6b58a5c471a5667b89a925c4a0240200c49999aa223d352a941244b5dcd3c23880d0612b45b821ad98214d1d8bd632a48c3b5c89530c63ce2959d2066664e44c88aaaa9492d174cf1726f2f002c0e4a5946806ac0a48691792e350c3758d350393636f1350a9542492940003920003910003904003902003900803920012729132b0eed04444a6668eeac789402c08a263561924f20e6584f70b294c9036d2b70d598b0694e54d344488001c82001c81001c80401a144498555333a6327c88267440161295020bbc45845393c01b7a868a672b179b3698427a3564a98241000e40800e40200cc888880003b12ac2a1633e3c2084dbd2991c24c80ab288644833d9a5533a1431c395135d1a21280ce120400720100644d11195549dce612a0a1d88e915c4085a01a702852545d6a6dd5159cd0a8ace032dcae298e4d22f27890080312444022206616d70c4f238733042708b94d6c128ae25694629287840af314b0d4f2f91602a65164c61441ab491111bba22229bc3335d3c2b22450098448925e383214d12b03b2b9d45cc0da9d2d49dbc8e545ae2540924a50000e48000e44000e42000e41000e40200e480049ca3a398855b774444222253376a6901106584278503420452327346cb517a9b61a9c19b79a6cb837c6ba20c8891554da12108ccca5500601059c5dee80914294e6e1670cad92b1a9e2672de86588eda2509100039080039040039008034204440f0602230ac66e2c4b1649314c068a84e65097054276ca1383512f94cb2b62612cae02d6f34484001c82001c80401995440024254ccc889d5111a98d5550a9e640601c5885a640da01096d0ded4e91a32e1e6a6ae28709ecca1d668274387625637a68234499011126549a9c8b0a0c4096587b23a87a523469b68735b235b88e241000e40200c8911008881985bbc993660e33c909a2c550284a0d193a2389459a12b3cd43adc4b41b58298b4b13c5d0120100624c88991d4ee51108cc9a5ed62892cc40014d9706c68926610c5ec529ccad5a21ab1e632629d5a129ca882666344528a8c9432226bba735496472701305185797b069a08426cab49c21b836a8c593ca3714c7594b2aa12494a0001c90001c88001c84001c82001c81001c90009394c888aab1530444a8666eead2f78460340d0a591276852e0a7416e923596c878374d36f4319024f3846d4c19cba2aaa4622211192c313c00b038a18954a81a585294132dc264b3d4dbd3464b511b8c49d5cc122000721000720800720400684d9995554910e521aa0e9d25c9d80440e14b2d6c192a95811b21e704d08c5e6e9e06f26a1c8e49ee78908003904003902003324666af374884aea8cccc93104726a0340a2f1919606ac06ad0962f5384872f758442f49363304e4c744482001c810019133324442552684757b498c6539334510806272913b731c1b47ac5b1089a670a96c8a7cb8524359a46aa4240800c4a23334474b68885322756a65597834601704b2159ac034606425a6939cb312a7c782b76a9c15cb983aba40d2c44420928000a9d2ccc85964d5e02588440d9e1440d60c68a612eb1c0a62919e9ac9131e5034b29552372a854836667679a358b573a01104242a6790b576c54a07688b31ca95c184b9c16729bc3a38baa20900b52020b51100211200150a50480449010444525280007220007208007204007201006a6190d5562e5c888da111164ddf184000e085e69287095145d4905a1eaf32cda5e11ae6a618ee8e694a8891000390400390200390080342b0a4666888b4d0eceee930a02204c46f6952ae074809667523712250af9236d04d356a8ad852c482001c81001c804019945423336777562494362589b401502123c98790473734574a619856ab5c81b9c6a1a826bb38ca9a150009148009240800e40200d080002909a0a5e442c88aa5c4b3a553c8bb161c83082c3322861a455cc192939da09a954d0c014c0c8004904804490104464d108444001f330c184e2dda01da0a54e9cb0654ac132441d025a0dd2c55cda2a994e08996922c610288620024824022480822326664888cc4ab2b0ccef51374ee2ea80300a446f366806ad88cacf74390923157990433454f672ceb894824040a22400a2220029949248081e12925280007220007210007204007201006a52c3d4c9942299b2133bb5b9244180b828ae34d504d1d84945a39b410e2a545a4a0e33d1b295e11dc4d10aaaa4668cf5144cc8672520220490f572ab80b4ce6d4186d30e2648c372e31297384846f7128488001c84001c81001c80401a1884254936328846569b6774501402137c7b238b058703989c126ab4bac614395a91a2c565ac398242000e40800e40200ccdd22199b33acbb23c111232c5200882991a9538624901c2b4d3ca8da460d248bb453dd34e32415ce0a80042a4004320400720100684cd1c88a954921cda25a954d100580dd06e24814ca809d716d2ea259e72da469923205ce4c996e6864001e62001e60801e9008034202220840656462ce8e8e827790b55560e0cb84b236908b226ea6413902d24c90f864d077282f0d38320010aa000f24040f19498855a366a5332627578743961174015021321c49783052b067a9b4ac6832598ab67c9a14bc9b3785a41880085480079202078ca221199b312acabb23dd54b45e38ba980c029923c990622b01a2b5cd8b95465644d430cd90e5cd322c3d31280007220007204007201006a8006ea4006ea1003c90103d051109555988d5cc8a6151a2a5c0580c8c626b2c10da1490191dea26f1d6a646e9f086e26890d966894000391000390800390080354001452001450801450081482e688accb1445046668cecb128e0300429857354084cec64118632b70f886d723135436b2ec72b53824040322400322200319492404038949294000391000390800390400390080352911d0da61608898e165dd699cac04418d0ae920210a8261f21d1a86570eed725a9c70e949acccb2e680233378749244465685553015071221673608345076439bb9a8c234a857b6b986c19a425a792244000e42000e41000e40200d08331811008b9b11c5bbab5c24dd280a2a09433d15ab0924184d8bd549ac3c0191acd34013e0cb1210007208007201006648889d90ce9154de2198d515c8054104db20aa4095ae608e2286551ed1adea6f26286cd1dcd6b26854001d52001d904003900803428688b314506a48c8cca4673202ae6242c198f0920f20605724b6d9516874a350b0d456e6d90930320003b10003b04003c80401a10111042032464bb873bc6617599a483065245714b14b5a3517c0923a89276769823ca872381098190007550001d20201cca2a212c93b5911199aa43d2db929a00881b349d63821241d03a6560cc33ac28d5cdd0c4c5be35ae31510c4003aa4000e90100e654a0001c84001c82001c80401a1337346985822264a57775a64201106839b2830432a09a7876c19b54a45c96b71c8a526b425cb39a242000e41000e40200cc8aa90000a120a433b242a9c8d0111831ad2a381aa5dc893b54548bc3448d93cc35233e0471280007220007208007201006a8006ca4006ca1000e90100f05169e19c888ccce5915d0a2e80441915ceee2430c8e0ac094e931a6e05d5a6866dd163289669a6081400c48080c42400842800544800c42800662a050041202042280048ca5280007240007208007204007201007240024c6110d6cadd889c94ce2a59b1e91405c204f285ac1509a42ce9a4a451e161ea5b149e6f0e329150a6ce88904003902003900803336d2c444749106528aaacc68c02e102750ad680d0b24d8e496338eb56e92326f5639046846eb53051000931000cc81001c80401a111110000727c388362c4267b59aa43326519b81055c08175b64b27a96487396ab23847612840981480066050041202040c91112aa9b9b9b424a24d4d42a50a280b840b124a90613d02a3d5dc61cd4549b218b65b98b45ac9b5bd1090101288801284800a84801284800ca52490101d1400244525280007240007210007204007201007240024c51999922238a3910b8cb4235135e02b04894d61a861941820d8b1c2bde2155bcc3c2b5d2cbd6409354d106504caae688884666aee52022050ed350e6c048e08a7497566a32503397703952f4b0476c928484001c81001c804019934442ab8253222953597774c4013661809cbb784204870741528a3c9ac65ab18531ac965597429a190003988003a40800e40200d0888880002134b225c1921949c2b9d33d932862e0b050822a28d39c34c9d439c95e13ca5c0140b4d1440024c4002ac1002b201006850d0d5d4a88894d11a5e94d99ec05c0c546e2b240ca02d51aa52246df0d9e1a64aa0b2d6a0919e67052000e52001548080e326666eeb050d6448928b4d0eae94a84022084c6938e186500e847731438d6a3734eb234d14eb9366d13484a0001c90001c81001c80401aa0004a90004a84004a80404c148445b3b622225843a777566c013059a171960a42320b46674b589c38167b9c8732ac59854ab29a250000e48000e42000e40200e4800494800d542003920203a0aba332224544552666792468530110a97b8c38903570b26869cc7b134a51ba37c89425678439a29a0dc8a1d55151108ccd4c805c21485a5a042492ac14d11daa15cca5edaaa6d86a24cada23050800350080322924924924924924926222644437a535987847c2334525335011069a58468025b9430c857c6b1a29cb1387a1c87ba6c97bb392aaa000159f0e8958dc604460c9a925ac270865d1c1845014d1a8e5e096e18568a960de08ee8ca0326044452b83299333578682256474018051a6c4c09432789a9b3162ca8572786bcb1967ca1453632b9c0cccd111088aa1649e4ae550955540441d8d96a80d212c090de06a6db2e469e262c729a61f14d1cb2802222366634497b34438a755553b5501807142596a0264062457a3189b6ba579818c9ba1ab3794278ca2088891110ccd4de5eae1ee55654dd540442189970a40b1290c0d166069edc69627286cd99e63290ee32902222555433398a7a435ab87525366601104624679b0263058c3b28b1c49a7a798a91b874a5c697583ca4088891191d559ece616695e8d892c6cc05c10496eb200b1251c160865e95a0da25ce9a4ee46af1a94d2298488889554d10ceaa5ae4d11ee99495240442249e5e02c95316a92caf2a04dd8e0719d872de4e55a30db2902339856555568474443623701812a027b509354c46a640179832ab38b9b8a9c759b6273a892088911d9554ccda61ed0da4e0058104904ea008ed524164a6e14de9b2e9a1df259c52ae1e56503333555522278a4784c29ab424444c169b0170613549c03285902531867c9ba6a8b7998a7c21486ab327b6ac088896168ccd14d5b2121da49061115c5ddc0582848d1dec096940f08626ad1daa2592f18e26ee31ea64f2d6b8222255553337636a897a49ab244444c183c0170612549c0526865334186bc79aba89c7983ab719b48ca3752ae088895554cce1ed2290e8e2490d112da5980441d89d29940af01630d49261b2e605eea070e6992e9e6a1cd6b0488889715cccd2625d95321a96d0c5125840601049d2b2c0a4e9640d88659e922d729ee2618def2994960eea8222266643845379b478895253350160732145aa023696808627b15c4a9b97a9a8b41573b847ca9a22623331d554e558e18b12aeaed69804c1c4a52d1c21721d4162c5a8dc92499e4d0c6985a924948e784911115aaa19ce49be43a443335293b3d3ab00882391bc2d814c02b31c14ade0a45250b65e0d59ca3ad1cb62560666711334c4508aaaa974f307096802c0e26428ae072ab0c0ca6556d9336e49982d5059708e48f53c1111333219ca4b3aa4dc19c2929aa8088239342c5011d831e1d95c8e4253dacd3d0e4da3543a9bd4f04444a928666ed5712970c708a5262202c0f24e830a0476099472514ae92d76ead5143876314ea6d94024041a095556662442b365968a9c7bb33313a8a75b40190714238a605ca56c045b3a198c872ba941389b263478c5972ae12020344a33326662559a4b7875b759a84444465a593101709432485103460696573c62b798aa1bcb7a58c12bca88a9c2b020900cd4200cd4020ce0900c94200212020218999acca113234bc2a3ac4d480882192965d01cb9cb011cb4538a2db8d40b43a2d14322c65c9090100a2523335757222468758458b676741445169301a031224b9303a505cc259196ba4878c6b9a8cba986c4bb5a32aa20880c60880b92020ae08803e0880c120203d8c5b3ae4bd4c22365aa9b5200882c11921d0322865d5cd3b0c1a358bae0cbb4bd141ab11a48104405ea1005c901057044014a10014a01014c4ccd111088a255995c9a500440e1d9698c0caa508099326e29dc6a56dc6e2165da8a550e3848082d44400844800532924808221291999cd4c1133ca2d2b5d2e261b3321280883c1bb294c01e54a8129cc093258baa56548d93c6235d125bd31120048a10048a010486400021048c4cae5f320ce5c158aa181c596d240d60e8d428a10665c925184a8522a5cc5f0a4882402350802350082332ac44d286674f2c908926aca00222e404a115964695126412b6f4d0c8f75390690b2f668f97282404110944445558226928333b65796934b7011068a2a97404253023598617bb6197ac17b38a86b97843529c209008920208888000318920d8c6499b264d831c12bacd31023c2a9183b3da18949de5b0cc551c0a48b2d140d4a04e104805aa1005a901044655549110cc9acd9e251ce954ddd8060189485c68255a132cd2ae1e532686da24e9ca4de950d8ae684808144480144440053292490103c24ccc91d198a53329cdd996e164d8556222005c1058962282cf190f19e6c8655f2a552e5c4aacae168d0e8b2b048081e12266428400196cce8860656028e710b154392caed006ca66093362ec94516f5684f404312f6472033c24040f0994448aa2223833656a65cb748552720110794635620b43aa226b58719c43175c1986bcb7598927a4a014200792020788a2222aa9114413dd313d442141aa80881aa4b432d8241ad813253dc9e0d33bc8d1351c3e4d11ce4e0a10028a01028454889dd0d91a9a0a650e28948ce1dc05821cd4625c309adda9a56456f120852aeb26d04e2b10ad66784808064480064440063292480807124ccd1370668888aaa672d952464ee8d340220e46aeb9014c868ec6a939036ed543173956396f31456984b54240403891332172000549721b33c9015582686ca5204b5488398330b9961245a7a764916c70271a54719309c120201c491111b21b24a49abbbb342a9aacb40088419392be0514b55cbd21b0bc2c30a4d0d25a1cc2da345d4f0a1000e90100e448889d54e4e221199d921c92521804414c8d52eac0959640d890725e9e4692eac5da6921f1a0ee6848080c42400842800544800c428006526646cc4caaf0e9493330b7868888a2cb35402e1646490b40c6f38ceb263589702f713504c38a2995717524d5c240404a22004a12002a12004a1200329488ccc9999119ef22191722b14d5556aaa92405c244c962ae00f101a521c6ca719ce95d31c4ae04966ad8a50eb8508009500809224444acaa67070d352868840886022ed04ac9374a4610166054296f2d8f4f63527148d2f274b9302840072404071122227633443447683575652c954016071238b810c24bc34492ab95c3766ba81c69a759b8735a99a124941401341201341101319492514004c25248c9c91116a8dd9cad8d1894819731000444de63129e82c9011d5aa54b0e0d7261a1ca6d6e18ea64aae290904026902026900826332cca90aaad0f090e86c6c00284420678b4a10cf214ca345284f73503528f6a26c4eed69320481013480413111520130b11752379aac553186284139964c1275a83aba510cb97704202635c0c64b5b74209224020984a3329c9b9a32c2ab44c9130250088a381141cd03b481c164a3d5c3549c12bde1aa6353a9dca4b115448884670aaae90e84666116e02cc420a99526074a08a63516e52c56f8d0ae28d635304e737341a5b9a559999114bacd01acca422a2008b2c0114a5185c015bd1d8c2b2a0b4bb0d3e43ca2b55b439d0070b53124446b46d0c728c2cad30888024eca080c924cf452b8e317468702f754b7913662a8f66595404cac22233329999c99330129a014c808892d3b9ca34348021b65415a95bd6442e1da42d493d365a4f12f7674c46664aeeb886ca0aea68488034324110a9260d7815176324e9462ead188d458f2a8d86535402ccc9bbcdb9912a1341542ca3225135d008831a43a503b1cd6394b3d48a29a8de3546092d9459e295e52090105a88801089000a659a91dd669908af11d5a01671ce0cd02404454c08b0e9d519c1ca1cf1ad2d6272a6eb212994ee5922ca90480814448014444005334872cc4b4f288532f76ea0aaa6666680cc023046184a6c8d3560c8b0962e5922b70e983504f90752cf7550240403224003222003194b7a59875b2223335a793133441440010156683223406530c8a2b1b485c979b7a65ca497cab897a892a412020310900210a00151200310a001949311352adba231b39c423bbacb10250088a9049bcd82b213824a5c654e31c55d431a62bc65d43192d0090101288801284800a84801284800ca495f111e088e9a55a8d96eacd155501a405c62e40ad610b032901e848d9e2562905b24de196ce8d26ca905008031298800484a81402c129414009412009411009412016214925240025140059120059110059104059101059140024e52540805824f0cc9089d6199a1e8e5211969a4ed440010958505e8c92cc85494f21da72e722d2b29ee262dd6a69a70ea0c4c22217b46111baa460001859433c76509718525821020c58ba341b074a9874679863a10a2b98098d265e9524dd5b2ee0ea0a5005c09472e9941a70325ea2ae4dec9188612cd61cd584c910e09e68474769623955534a2868885327401102698aca6045808673b58721ba5339124c7ba19cc6432a3b99e22400b22200b22080b22020b10911149acb9bb99a4322a225ab3b30a180c0350935d5811a3cc0394ac1d65c9a2dc0ae3cd558e32a164b53111005910405910105864cccd5d89621556531a9a1aa891911914c04426c9d2af00d5821cea2a1466f2b04a5885f212711cae56e0ea888202c88082c22929200121266664444889490e91736b2aa648aaa2002ecaeb4c3265742479092538d53014f78090d2d0af7964f874811114199a222a4c4a44ab3233280882bb1934b811da1c8251453dc8dad44538a5bce42b592e54c066664444889530e912a8aa64aaa0220ecaecb48078418476872d513034f7037528d0af3546e51341999911122224d53a2dc29922a808834abb2d6019302151da194d3443ad48c5a3b5acc3c13e54c1101058251999911122252653bd44642dc9922aac8888002bb3288c91a8d993a3a11e543cdc4d5b645a634562cd239956066664444889356ef0acb2a650ea0220cea8d1608725404798846e350d3371542f6ceb53724a97342494900090949299586b22378654373a473a449559201706126c41b09625a23407b5a687c34bac8281935784ba9c3a8a2111d2154cce088a5899658ddc06410560a9c2d0d5014a69c5aca0dae69e2e459e85aa0ecb125074a76533552434a6882935470190261a2c83ba58b084903b4b6a5c1a928169c43b612573979409184442ed0c0020dd18cc829651485b0f081485d6040c6e2a6ae10269d2a1e51a4e189c1ea504452227789a35865362537464017098193a4bc472a0287072c59683b1659bab1ac1345682bc9610ce2eaa1e5de5b2eadb1e4d55d54404c1085095830e6c2a69ed6522acee51da1861c9628590948e78434273728326664a5587989644711101805a2291609467607c9aba835b6538b4739b8ca231a54357a0111148888ccf1cd922ad6655108c440601865d45e4108c109a68e09a962de5a2ee0eb1d46de909aa7833332222444c98577549c7a86a2476018051631a9b032404237c47297c5b856ac898b691ba956254a01202051120051110014ca4924040f094442333662379c6bb865b95a446515a8a0170512258a30b436036786b497c8ba95c7b1c9782159acc3a42aa120207849311199a222a2a54b34bc3a2bacc0088a9b90284491c1829a495ce53435bd33a4de433e55e35124e090103c251108ccd989e9e50d15961a905d6200581448a56200d1d40d5dae86f21e4eeadc4aa492a6e0de9927848081e122220640881788eeccd1638284c6b2b37472500cb27436a86e2a8cf2ed0e0554508d6087144e10253c28040a092422333646965673775848986958301105642a5bb8029393a4063291875a41ab76bca7c5b943c2b9e1202019120019110018cd0d53b23c44c3195da43ccb0911314a2219982a849089621d854e45d48458c3aa633b289d2e5c193b2661cbd58090101288801284800a84801284800ca52490101d14002445399e1149522133ab34c2a21cd993330888483b1ab08bd5992e412a540c2cbde44a384de4523561da2dd154111002e90102c4511124889962699d4cd620a90804425ccd5e1a8108c10aa192a255ec86e32859d5ee5b248f125848080e124444cc6c88aaa90ef286b0eeead402212e664f14c04b4ac884d02b35743138762912f077484b37382804048977332242a542465a926478726648801107a335698a03490b267a9cc894b15c915b245c86abb28739e12020384bb992221294444cbb321bd5ba432a80883a91954ae03c205a4c2a4cc0b1d0dd318dd155cbb5a31e4f0a0500b04a504805825284402c12924946001645001644801644401644101644041631222273c444576b6333a9948077a680111578483506243c022c909b65a4a3598bb6ac875687ba4392ba222800b22400b22200b22080b22020b14bc39199ad12d4224cc2a8542c80b3138a1cbdb815801a2dd12340c2ce322d0b18cd143e2d9a4b1120059110059104059101058849c88d0cce191095269dd515154c0441966095c2c8d92cd5da852e2245d8a86e25da2eb264ae8e6888802c88202c88082c3244454d2666888ee8f074c18c2608034aa30e5960c4730408eb669352d4b7030d4f922d0b6e473738441016440416113353444a228b9579ba563a666445501103762864703290c3a4721c79291a8bc5b18a89cb56957349e22020b04a2222bcb111b367533761a0c9a6022098449a1b92072135c03b78485671a3b546538a79a465136829e155491121a58cdcae155998044099cd0981161e92dd296468ca229e686e49b260ce1d6630444459762239068c8882c714032d2044812ea73499241042958236e06f6cb10c86eab50cf7134a6c2774811114cb221c1b199b4ada84c280bbc0aa20d8312195854816453b2329c53d4ab8d2cc349949090101a2726e9ad1218949955ddea52260cccdd2c405820c54a0c4311421d1d654eda68651b258aaeca0eb2909f29848080512d96f10e64a646890ecab062688896b202e0c632469214e96ae112b854d0e384b5690396652d544ad94424040a22400a2220029922426a594c5ca8846b2b991b63b1252177703a0c5398b27102987b058946c5a1cb7a9352467c3614c186aaa1202019120019110018ca5332c6ee66488c4aab10750f4346aaa80320842a54a90126a900f37658ec638d57170f8c43675868ed444440162404039184442226237575553464353201113890803c7a405ab246a784b95763a6ba9756398a498290120201c4a4a142b9c594a242b1b3331a1808813b1a9338525a925425e3d4c0d4dad0cc3cd131ca5ae49090101288801284800a84801284800ca62222a52da8b14aa91dccd5c5ce0cd59840501a44c9cd94212821edce690971a9ec52f24896db268b26298 []
private def s6 : State := ⟨[2305,2084,1792,6146,225,31],(readVec13 [0xa045012803280920488242120890248063011408904442211104848422210905082441120610286403101820c085402901420a08,0x224111088443021410885202881420a084a0248122090846022811106403101840c105402901440a104c0250122a405102841410,0x4902441210904450]),(selectMasks 0x1e8ffd73fffd7c1f8b00 initialPairs)⟩
private def t6 := readTree 946 0x94100044a62000152000360400150400352000152a0500044a50480030500030440030480228528840011294500008949482000894a88000648000e44000e81000641000e40800e40200e4800060a41280022496951d12da4d0d9488a11e66594ee004c15c726d3014e6a50ac0e0984b29d6e29d0ef19e8721a5c5a28a2ab0688355524724253666a567934401109a29cb85a08290756467a7b4c1638c317493a1b7c2583ab2b9a0215550d1218d0cc88a95a9258e00581d48a865c094ed410a0f16c61f29a66de050da86e5b269ed2f280910003908003904003902003900803529111139a231ac2abb549cd9ab332200c03915ca523129823044a4d38ac5b609d3cc58e1c54ad8bd61d65200000aa348e42cd14428ed07376548ad2606a0c80a78742c90e5970852c36f42b2f14f0450128522b3bb3332592cc3a4c394c180b822994c35b606583e52118cad5a98cc5210dd39ab28a11cc3cd140800320800720400720100684d0cd8ac99e21b1d4f14949d0d132a0c8058165168842cd8a009526a45ab21eee10564ddef1aa466dea2b2eb09020039008032292a42115b2999cba25639d493bbab5da10088122bd44302591e12381e5cda8b1c530e54c5430cdb3ae54dc9560ad54f332ae4668cc8686450b4ea02e04d0683211526c1264ce39174af2ac3748a2f19778a4908553c2a9dddbd121b4ce65c39d4394c200b8128a4c3502a6065b52be48bd9299944a340d3b1b28992145cf120100625502000894a8800044a41280022444440000c910d50d65ecaef1e5dda2694495e19c05af1805c5ac2b0d20ae6108d6a5e126914f0a8e42901111000023b364345995265c788a6b244570c01b772041170ac2839655963ab854936c2a939198044440000c9ecd10e54a571d5a229ec911583006d98810458168de0ae6b0a0e5d61529cea4e46605497bb63432782568222965543a019087132ab06c320b5cb5361524897ac8714699cba18a7462a99e1ea994e609551d2da4d0d9488a11c04c164492283294ec2508e1a9c8656e04dd2f1b2e1865da292ea805b8477a83224559c669b42333274011058862a5c7526a07530397bc17234a41a98c91b6864a9b2cba012a0400112951000089482500044a482900042a00042880042840042900454dcc591111b22999abbbcb2008829953d2065991813b39cc430ae3a55a48ad433458a4ac4b5264c0144002142002469110d949e14ccd1dd199404414c8a6e11810dc28dcc9a5d852166d65c62ada8661668ae32480a100112aab24468c6c8ef14b1366602804c49186f60ae7364a0f6b43712ce82ec9715263946304d55281199aa44a322a21b31bbb2b80882a1153c1cd1a5e02b033c3e118b54c5a0d2c958d4bc64c55cb0511086c6b4eeec8a4b0c75294e02406a642f39610e6186b0f312c43788ac374928c54b74c32e99382bad2111b3123242bc65499a2b80a823196458d82a1849454363d095ca1c8bd642dd48c339cd35ce0970f3344644accce968b0b64f26460280ad2651412c4a0d79287158e28ac2f784751634f09432f16b4439b422aaa9cc11112a251a453bbb4b009842b955de03c903293a344a0d59e560b49c58b5625de0c4d4d20ae9152d2b2690c6cef444c4888e70603004a4397214f25604c896e752c36b187956b0b46d193428ea74824128002252393a668586267435542758842301203b81719a0368b865c08a67cb425a9ca4279359ab7c7149b29c02840044a19354b54a1b14442aaa18098233892dd483b42e5c042d90b53a1e24d0e1b94ace0923e470a8a66c4c4cc68b50aee9203008b2e582356ad0c0680ce774258f31930b48e55731479371c2431ab3b139142222ca2a9d380c01b1895d5d0412812a4a62b63c0a1de4d0bdb44d34e1bd14a0a54ce8d0eccc5250ea89066602e08a62522d274c98084607718cf6b53751224eb4f17916b72824a4100444a5280007220007210007208007204007201006c50ccd4ad65e8948a9118d621aa6dd005c188c726f00ca21502631852adf0ea614589e2f169e866d9119e9891000390800390400390200390080352caccf2e6450a906ad307568c802a0724f8960d6cf00528742b137902a8e72c962b5914246ed4534484001c82001c81001c80401a1433355556a926283474469877730160432581a0532c054b79863b4acbca916821c79a621a8b947b9e240800e40200c8a91134c1a219cbb22129e6515c92380b03a28d8d0413e062622dbcac09b11cc33d1c4b5d1e4d5c455d11201006248c894eda111162498c8dde5e194a94c0641c90686818b1c1e6d0d9b16c52a32cca9626ce7322e99625e9844c458ae68932728d110c4aa7490ef082202c0724e3621853407148ae6f8d6b5134d786a4af8d693429795541239c434b9231dbb52aa9229c558088930455ccc602ac5e02c3d36491a364bd211b3dcbd61a5acd09290400112a88000648000e81000641000e40800e40200e480005c92d2a3a25b49a1b2911423bccb29dc00982a10e5d6029c84a119c4b1653adc0ba65d33d0dc34b8b452c4d4121000720800720400720100684cccd09e1a58988a15d52256daa805410c8ec6e80cb2499aa69055f223259d2d47262de30669d952789020039008032264668888c4ceb84d514ed525112692024126b72e30078816870c82b516e59442ce6e2b94d1536aecb3484804018933372b2266452574392848b6759992890110723695aa03560624968cb81a4797cb2185a1bc843c7ab4aba81421b11612a3c292a5221b4e5db39ac4cd20098421648d851add8122a9b4d0e43dc6254b9b0e3d133c8b455d604aa8e96d2694ca44508ef32ca6700260a85235780b5212846714c42e6b702e9974d970d2e2d1513824929400039200039100039080039020039008039200127291e1922baa493a221111ad532c33c00b8310d8b4d01a586294c4d1e422b3d59b465bcc0d2b95c49e1d6520aaaa8c87066668e445094d300220e684e54a40a6c1684ab372d8f15342ed102d75268f314d733019dda2aaa42a2211192c313c00b03a09c954b81a60529416340a2cb3d5d3cb4630d118e449bdcc122000721000720400720100684a49926994ccdde9ac8e11e9d64806010855ef2c09d0e1c0ee6451b0ed5a514a0c65a2986eb09322789080039020039008033246664888aae952acf2a8f075532680220cac550616791008d4b2f85628745234f0a336f8ea4d792d144481001c804019133338442555b5465a7896677248345011023a2ca9703b60b4379574c6198a89126c815ba97ac4286bca4240200c4a95532463273484ab56669a27775854701104632c876b54a904a70768bc2319852a18b91bc639c25a8bca6269161950cd4889de18951cd8c05c26a104db2dcca4209c09f165a12c5726eac6b104d5a0b2e583333222255446a54cac86bb997568a325a60180c347a79c03290b2c595321694cb78a16897b6a17841a56b8ae12904001129510000c90001c88001d02000c82001c80401c90000b952aaa870c4746d46a4eea88ee494d100220ca78f3080a6e170f2e490d52a389778634c5235795650d8579504a5533331219139aa242ac3b80a8190cc5de3051285323e3b5209e4d918a2dc4d2cdc60b921d4c122000721000720800720100684d8cdd9610889615adc9128e14dcc0582a4526cf00d509680ad6e10709da05a8de73226c66ea1cab280a0400190400390080332a8800044ab459111239ab553a4c4ca19b42a8088363964981454d01499ab5a0c2bd453a0b5e0e1adc23b49d5d00a6aae4c4644d1108886f46ac0272842098b00a497010b50e272d6c25566f34ed8374f2cb69284804018932225444586995268473652bca99246501103473a9bb72969046b0649c651832a581a7c1c8ab8c53787aa8150200089484e8653264ca6e6a954b0ccd1698eee9202a094643137886ce1356150f846a35134258b296b6ed62518d95422ba94111999ca5bb252132c33bd00a02e4a98904a9950149e38d635a2c635a0d44d43dc8b43d34e08cc6ea714666450b4c90a4d32ea802e0475233960c7014e53916ea27588d28eb96d71294364a853822400a411000914924925280007220007210007204007201006a499992151de5110cd620895cdae594c06aa50af18202d931c0e71e01d5244b28e456ac632de86ce1494dea0910003908003902003900803424a8622200198f64af612644628d1752b230e8d4d6038540c890526eb66a438ea870147192ea52138484001c81001c80401992333555b442a4786995973bb3863011024259a3a083b9058b486cb1324771a56987614c8927a676ca0240800e40200c8a221199b2acacc33a51a93bbb45a280c01210e3d4b8249c9b3829c5cd42b0dbe353558ac0e59521c1511201006249110ccc9994e3212614d9ea9eedd19c06415085e0b0312a40da8da6e18b0565069e0f249ac61ed6a96e9864001e62001e60801e60401e4266655556ca8885910ee730e52e930602e18ab5916d60698751608f5036b2d8452314c432eacac2486f482a000f09477765539896b322254a6947ba2b12488019068352a81076752c0347acb9146559c28bc1b3a9834cba6c7aa14800784a44443332625a6a96c97758297ab787539016053247a320b4a8034a27a189657b96b1c3196c281cb958b58aa240200c49b3b23d1441a9213ab9d524b2b100889b984de544b055844c3d295c1a314ae5a3963515a2ca2b4d0a1003c2522aa685924645447223338b739ca37774011084657ca930a48a823043c627cb971529b9516bc68a7952b6a8240800e40200c8a223199c2a91a94b59ab3a5d480c01490a4b8d021461b22e544bab353d9ce5d3ac0e535b9944b1201006251110cd888a4cde95a9e94a2e5080441cd5a1e6c090e80f08c92e2865d6859e3145a5a96e2660a6850401e1298d992108dd6eeea8e19dd0ad62aa9416584205188d6e7285ad1d29449ab0c165ee14c32260b264c0b1df12b090080312950a44466cd074f2eef6b1448a60340a68c396920a4ec552073912a97434a4d03706ce27084f9342240032220031151080222524a4100444a5280007220007210007208007201006a520940111268664ac4f12444868ccaa94f70c032084e35518d66540a9618c70e42b39562e709537931162eca72f4412914224d1999b54ac24b3b808821a91ba140411c8253b63d5c28a34bb0dae30d3d4ab5c15e4b0690caaae844ac869106f74c03006a4424f48130560a8cb9122f7478d56838e732a3558ce7732c488001c84001c82001c80401a13254111000b47b95971b23243c683aa5c6762805b91022016583b49a7ab243759830148ca7509c9c242000e41000e40200cc9b99da92242b323c21114b9d31a980b85a49364c501b135c522e448b2bd0d2d9be48d64420c962d1d012010062599891c94ccd691a58d112a548a18d406c1da06a49c31a901ee90e4b215c4d2d6f226856e49a1d70a3290640007620007608007604007428ccd0ad4a2629c910d58d96499e29c05810ea5ead2f0ea4152025705cb1a268a459d6e306dd0c4b2da880000522a8213376bc62163349942018576aa54036827343061a9825bb58691a795781b7cb92150001c4a90401112a44000e42000e41000e40200d0a6a65233444374956a8227687501703ab2981c063435c0429c1287b9a89175a6bc4185ab98637b9a2dcec444a911080024cc9a0d45dc51029a6d104181ae30a694dee24f1c94e2421c94b0630908003904003900803324286000426b37704266930ace5419208eaec9760c6cb68502b53942572b1065462f0943212448040189569422238478843654a76a9330160755217120b8b238085b895a174646a39cac394bca794c996148001c4a90401112aca54874f66714c8ad32ecf9318b0f0602c06449038e12a6e06b773794c29242ae50c9991564394f15375048040189a33344466224675388b768a535017052241c199034b64736a5b928ac3c8a597bc9728165967b98141001c49199934c5223ba9c29912433d4d9c5db95008829a2de54859bc04dd341663118a3ca30cc50b153adb624ae56088801284800a84801284800c85251400242524a50000e48000e42000e40800e40200e4800498a44444a916e2cb50222ed296e8accc6000830d4566265892462c26558ed12b6e8b974b152f97350eaf29482aaa999924131a3b61a23d49008815cb44d29e0292041e2a593d0c230bc5d5bb0d4d9bc94234cc08d110c888c9a215a55c96a1c04414e19e2926c12142c9529da4f04a1285b25cd86ea64de896e589cc175b92222444568036045171a89a20b42880b4653198a67b3579a65367135942188242000e40800e40200ccb999a225312b2b4491121bc29a180883ca9429b581a962294d4d340bde448dd3d0dc4b63a455bda4f120400720100645112498c9e49dda910ca0d55569908068090c6d4f1411cc1ca9616e1e5aea461c998ec62651ae31ea6889008031295110a48d5988920ddcdce115565908044288e71d6c2508e80a161e63168592ee469d872def228d96ae909259a46333558467445223276017058891bca0a234b0a5232994786a691bc7736c4a15862c79619000398800398100398200390b2aa1199b5bbba13432d1c94e2429b80e02541cbdd842bcb81b65e3a0b29d14950a65d0cb14450a296520a4001c24ccd256a621c8892119cea6316d869885405c1910d896ac0cb32522486f1da894561e6e6b061d0ed5aa1eea850400e1289888ccd5e1554da591d11ee215a4ee55805c24c866a328096c08da229932e29c5a711d2c69f0524d7310aa89008031288884444caf470b3130c6ecf48402c0e46a2f3920856084aec94350e7762d3190cb4b2277907734284007094a50000e48000e42000e40200e4800494a33328555695644222373582477601608341b4a90734c9052797aca8195461a68bc7b9613b2ac2c89e0e089955cd11108ccd5dca40441cca1aa5e01891d014e92ee8d464a2e072a4672de9616da409080039008032244a47108e88cd2f30e6d4caa403005262b747804c7904d0b3635086eb228f4b9729374f89852c48040189338472b2797546a3329455866620150274316a9a0359042a5c8687b2cac1ba76bc8993148b8529a142000d41000c8a5028022252824011129422008894a2100444a492520802225249502008894941114b2aa1d2a4cddb1a1993d412b00d83c9be10b014982dca5ad34392ce609d3a3420c55e50c3a31de5314a6c88ccccaf6730e930e530602e04a8530c0d819788f47025374a38f506b6b62f46ca2846913345ddb54c92c993180001932888ba142cd838a38dc83dc80b2291c4d561a12c3196350a1ab5428d4d06eed10b0564496a6888e4cf54a0232700591612e4890ec0cb6827398c364a732a2d15478d6a68f38549e3c2a9221b3392adc9b321a008813a925c04322a6352b239d0c95c5e1bd49cd0e3c4d193adc4e12cf444868b6af074494e6866caa02c0513784206ca4a46e98b8350d2f72e369906950d032f746ad3c1c323bbbaaa9c4d333112949dc21c008813295a50633933dbab65c60a1cd620d9c549d48aa4d4265e51044446a66e930d6874a8eef0d7554a2c0280b92f51204646e086562ea8d9114b8336d82957122b0d66c54c22b229573444a65833379286525276aa01106a43a849025307c45bc671a9889b12657c1984b3867a95c2a60d28d55549e5d1a1c8890d11a2805c0d495a26c0f08150aeac659e305b2a10de2ac59ec6a1a4e60222244443337387555a687a69c6253a550110842659bc024504343b2ac671b89b1c97a7b1a3c7a689598caa088891110ccdea6e2d962596f195c9261940443108d6eb0090c12e4eca14719e6ae58569e1c62a97261df1ab04a810044491133bbd22aa999a53aca243445c913a80c833941c56011a5bc02b9b560da9a258d4c360dce52d58b614d410eeb324666744b4cccc89684a603008ed235480e6c1296d12e31792a44f174ab83651742a469301a1c2342bbbbad34911129d525a00c01b118dc851b93cd614a5cc60b2d50a35c1aa44e30e2dbd4d08cccd111088ada5d5b19ea166149d556a9a40441c8d16a80c812ac90de6072d97205ae9e61a470a5e16f0ee2b854a453b8222373945a7677853b613a0150942286704309772b81b5c96a49831a765ca6184893bcaca01252080222511111bc31aac199a4bab2a543caca22180c031a925dd011ac0295309c5be20d3cc35e38d65cb0ca53e53540a6a48688c64ecd4e9152aaa273402c0e6a495012ac88cb64272f14f46397319243145174f90f33422231999911392c4bd5542a212aa80883124b2c1822d18151d64d8bb448adc3c38d9634a43dbd1ce08888b756464646eb0cccaf508706e034138842ec1086d6c569831572af2e2b451946f9922ad0b2d3c11112322199b445bcab21cba2a9aaa80b8341922c86144a419548c65b538db4a53e5d09bc8d65c2bd00929040111244448888666cf75314d311786a48aaaa60220c84eb460a4910866b4f122d78d62f935192356ed4b9372f95411111b19a224234aad232c5bbb5ba808841911bc8596521e24de0bac532e0cc3e50da4c2cb3d42d4f044448888666cf4cf4aaaaed505702a02d304a07608640b88665194c36f3522f70d8d592e39316ea9402222236a3449639a78563845554731701603722b755029803545a817b69c9c61a3b8ca41b79c4a8b8a008890e5cd5919e214e4cd155806011c88c5a8098c216e2f2a4551de8c652daea1e6add972404924444488886672d50ed726b4caea486aaa02c10462b5808506e91464918c3734ef0b7932f4d9636af39729501999a23211134dacc2cc3422c2a80b3a510828e1958199483cc0add32d436395d4bb4ac53dce1cd04444aec8666d0b48934716a52ad402e10c42942604e81266512a36d4e8f91736d2eb894b30d9073811113222199c34dd3b2c9c4a929aa80b03a10a2d5811be2401d90b4d5c4bac53448d318e2cbd4c3cf04444c8e86668aaed2950cb0f048aaa02c086426b7604b528a0745143728cef0d35736cf430f72f914022aa999991154b3d5a666294322992380b04560c388129e59be129cba55c2b245cb3d4b15a50cbc23510948200889492a04011126c6b332f0448908af2594d90a746840220925696d2068e13185274f1624cab0c3974e350ae74b6cf59484323939c92aa333119cc52c280903b1a0ad48429abd84b2de18c92524c3e155b1640a559dbca0c66f4444929176e4c728e68caaa0320e4b4b0214773647098b97502ce4e334990d88b2270ed53341999b2b33912542ba13a4b44142a00b82d48b4081e0319965d5b8ca924a2d3c634b9552a4dc5a14e044e54aa8668a8c7286d16d0aea23002c14e45233604d40b66a914ad2f756cf0939630690278e7153c11112334a2aaa21bad4399b56152a180b04a10cd3e0125831c29958a44abb60d3c5c51ac8e45bb9b500a8100444911142441b9e1adb3d21b5ab4ad14180a82390a5b5012c4c601b138ae5a54b48c29a3d4b9c8b5bd6501328aa46e4ef470a46d12c88a02604e832d9012e60b56ec94d6304e6392b71178634c84b520246664ccc48995391176a9314eeaa8aaad8370c02e13864b16606f60d0c90f2c58309434b3662f449824b35752964282004093336662442ab4588557473a5415770160923285870365067b486172a95591ba3a1b4c82914ba3ac9e1420020491142ac9d35c24ca2ba11ac43d3a1080a83cb1b3e6014382d954c0d45ab21a0b965d9cd4a0d1b422d00a2100444a494820088922248a945584436b5736729a78c5433201109456379b0243ca2052a7b481563ac8179b617c36a8c9b8bca814100ac4c1c34a4a9ae5a54b21d539114ab009832910d3c042b5cd02c938b24d1da1dbac238c0b25bd211cd1140055044053408022a0805284e8d511088a1e29d5159cdd90e405c1a088e2440e1651c0ae6f059256b059ceae2e6a305ae95e6011132840002b38c7285b3503254444968a1c071564419099073a736b258652c8b7a854a435ab2b71a0208803c480010a9909abc63c0dcc443a90c4b23554e0184359024a2c264b918ad5b28b9dcd38959c363abc94f0a1001e24088194c044ef2624572e095c42191d2e8c064e119cb049f3065d60118e895aea61492cc15a2aa56784480144440052292492492333854457746994b375556aa683001016229020a5cab3954a97b88c14679a19a46cb671c881b2c33b8a40cce25691155659c88898e56d005821c91ee0424d4b0cc9eeea2591d469a1f071a86ea25098e586662abb7435a42bb69872974983017025329c86c06abbc04ba34a1958791c83518974556124379a18d992108c96622edce5d6a9ddd404c109891e981ad240a6a866ce315cc515b20c4a861e56e15e68000054653627541111333a4a054a89bc27021918360818370745692cb93b574c4a65b69247c6239c14200a04dbdd9ca53a62562c41d36314cb44009832928c0bb05cc4b055cc9a2b923b59192a61d238d42a11ce0a08050248c896514d99a6ea1d554eed1200140445c809021ad0996ae5892a570de2ecde72a72190ea5e0dd67889002050802050402032ab28466508ccc4773150488a6eca0340b91282f660ad068156d825536e650358e5382f48ea572d3809a10b10002d859b259adc880aabc413c1d624a32c43a5b8503ccb09dad109b652db09019244a8e495106664888cc53554f76a8ceb7062eb110802c0a4654b101675892d77824b34ef382912e36d84a6f1294d4828400f090000742111c2b466777516b5014688383ba24052658910c781a160375a94a39b2c34b96a273469791a214100784b1b324a11942443b4aa5653c4badac35008825a91ac638341230134598d2ce3b9d8a548e5e1d5bca5152089000c88800c4544200889492904011128888954d129e620ed9cd122a62d5919b140442589da14a80a11701196684e1ef231c4e6aee872b26cdce52a82a227534445698333792682526a901106a483984b029359456b7a15c8c9a126b717b43867a95b29c141009c4a22355161c9932d1aaab65912244008833a1cc2d04212d4bcd15ce0b1bad8c3e1bc0c93db4215e4e1120039408022a08038652155a0c88919e6ae4dae955cd11405832090f0648172ed4095225c4d1a84e2f1a5ea09ce469e2670344437822265974339b5c8655a53418019074262568049ca023cb134769aac7185b91b388a175679ca214956a9d0dcc8ce5621111ae551a4dd9c04418d20a6dc254d294f3092461adb205cad46e9de258aaf2a90504007126ccd552e450928ab45568ae6646a8cc0220924f0b0c0ac954d64a73630858e782f7366332f96b149744222004a12002a12004a12003214922333266644b84aba774599893c355559b1c01709a3258160639746947c812b3ca64a518ca72b481a25b8c96ae091109998ce5e2595e6a1d5555446805c250c996041241a4d2e2c99e93169c4eedc8e286cb214e6a78233326664499493878453a3555661601709b5295860a39864c68c2b17a31a7cb4a7124812a5b849aa014100384a91134a419d5323bd9a2d2b3bbbb300882c9213d1c01518629bc20c2b4b48bd9e258cd44e25b55acf0a1001c251111ad9888e6d5e8d96ae261184e2005c0d094a960292db19c932f05e8d661e44ae31e64614ea4da805028022252844011824026822026824011429442008894a2800984a4a4100444a528004d22004d40802320804d20404d20104cc61de9554a25d111a15d8928ccc0580ad4ecc53165d0150e866d8a1f2468a2da1a728c865ea091a68910026a04011904026902026900826530ece888ecb30ecaaa4666e0300486a85572ea0906d625350f7923054c2d4e69522c4aa7720502008c82013481013480413218826345535847774533222a014086796a8257083b271394abcba431659124ab91a986537292240809a4020988d4a2e161d4ad932a1199888d630394348da380834219828cc3391da293c4d5892d62da4b429b4c120104c2571591ce51f2e8c994c91044725302220a46ce40419d514306dd08e6998dd4926c5eaca95d8ca9a70348635cb33345856557477222a9919014068922937355a70b726a3b18c4871a9645c81b4268a9bc7a0226dd112a128ccca32555420956c2492c0458914cd6de82c10d72e24499c9e86e259851f29f258a2b1e908365434388672234a927a589a19555550130984269508bb8c42c6b7132aa1394c7b21ba767196584caa40eaed1d8a5288cd5dcc926554555009300622adc1972e9e6c01ce5d84960d06ae720f049a094711aa5a904a4100444aa5bb473b64422233c689675b395970160a23819c7432b4032581cb65a44951a687289c1a9c78a659e281004641009a402098ca2bb21b34b29a19112c4380a04b190954318391c48a5ad43b38d24adc25d30bacd1cbc5120104c25e614c8a25cd88cc995111c9c06015d1857120c22e4991a6c4968c66299d2a4c6e5d68e8a4021402100222c49151666a495321374882390a7c21b5663ba8b2074959017b584416c05c8a969611200511100148a9ab2666888297bc7a47523383330555508401114935235608b0586b37c9a4682b79c4a9ac72647a9bcac4aa14100784dbb9b513b41a22aaa31c4b4a4010088a9481d4adc2b80323bb592541d13dcc432155c9b122d4b089000c88800c45442008894995d91ddacd6551910ce4889304e81e6805a0d5088ead7000c114b2d9c662862a5d96e6ea1c64ea22ca90766444ba43525358627493a59760111340220c646b80599a8b3c767b3a58925ca6b389a7ba89610d660a16219dc99990ea62ccd0c0444e01c940ea019f1dd668ad192e0a54eaa6d0aea551af2585040071294b132b106a8ee8c7044ccd0ea02806ac442d7508f012e5228b4e70e657483572a2c77477328222004a12002a12004a1200321997a6b78b5c5366634443988589c990031017285642890a86b94049416c372aa317c55731bc1582ab6caa81262001212924a0a004a09004a088048ca4928a001212924a4800484a49254842cb653339a44ac7329275556ab4201102467a58604b23924503769b58137cb1a7c8a81c9b6abc89c92ac2219cd11125cd552aa98c888970c0582104961f020a825149ac5f126cd66f159cea459c68de2566e78547868998874953a6636223274401302511a29a04860c8428964b379a5c3a57b5693cbbc175a42b9e154eeee9910da66962dce29ca25005c096064982953142e6b1ee4c49e25aac90ea05d8d944c9213278322475366787465ccb5b4233325801907611827c027b0a793b6ca853a2649ab598489a6ab1458493a012236a555a8b426543395776749923016025197ab80cb7085397bc31a89c24623846a418a67a519247a00c88d5556999908e1e22509dc06c11450de59c096c194dd5b3269c60ae269062e72862924aa5027265444588583776475366015038132921902840a4764ab7b569a3ca8b329b19a586ab9492111391a221b35364ba1ddaaaac43aa8ce009815092c34493582283243e0da534dce1bd561cbc540e4ba5ad40b106c4cc89554e705688eeea6ca022050a8f752d1480ce092d73824b06723658a3738664af30d342333ba7526c4c27a8355a546692293211101607345198403750b2864278694cabacb97895ba2cb1983ab86aa0e0dd155599969d20d51908889e6006410c4a886c0e902d589a232e5d529f2628f262d9c729ceee70466664844ccb78cf4e528aab705064eee02208728f0ca07681850b2c71562f3942509714392cb96cf57255022214abab3359344aca91999bc200b813509c53621aa02b1832a5d3c4e58cb9443d8d664d94524d09224443666555bab248235c999763746510012473cb89146518659a5967c80a2342038aba07c9a7c28b7ca62651569e099ea54cdcd1109a8805c0d460726a258d814d0211a8a15e49aae1c9f2ef052550ee5847735546523476aba32798256019034182ac6072abc549089516452837b97ab1c61b83a639a96113bb9199cd2b42ca59aaa3b521c00d03490b41063d2d81ad62bc40921b3ca0dcb5265c658c491cd04ccc4aaa8eb068ca8870e02e06c24655612ce8c0a8ea96304d2a7537470f035233155142493a221111ac1b4323cac999942aadbba100c03209ce32d231d812285138cbd5e42e5d4b450dcc39c89563540d28f524666a85736d110ee46a880340f22f19604870c150f483172ac845356a6a2d944f62a6cb34221b5955129a4cbb5c39d4394c200b8128d8cb0522e6034d1d3c9c592293c4adc5d3b1ab099244d0886d334aaa77774916e714e512802e04a3318c148b8a137476f226e512d5648d430ec6ac26485344a229b454492a13219c1abbbb11100c82a0c09650239859d3bc195d620cab2d434d94dc3dd2b65ce08965c999aa8ced22b155a229e6dd09110d8c40600b1d52db01d211b0295e44a11af2c494e4668edcc86a6ea26c04779822233343a5965bb85524466666017086c3265027a5029a374198574a25a18b9bc1a3418c96bba2124a4800484999991112d222aa4dbe34bd66659bab8b80c031893cb601ac0295621cd2a35c3a52cb450c23cb60d5cdc155046668a892d24ea7448cceb4e7582e0240a630d90126ec08f28ad4765196d28a5237505702b948f33c19992aaad5122119b43d62161c8b200b849b2c4c601a3052be55938cda10cc23d30db911d5b45a2cf0688c44446ed0a8b2b132e8c669071002211864d0a1485320566f4ec783092a358d74b6ecb6f4952f4019992aa93a243adb544d34aa3c19abd080b05611254601bc84ad1a1c8bc255b448b3dd8e42310dae4b52092524002424cccc88891116a9de56e11d5269cc91d54044231996b240e8a0c9ec108e616eb1c6a166e451b1a1f26eacea82222336344487a6b6457459524555016032119590b2c303a7428a758b68ab679a6749c1b5a8cb839e088929554cd1a0d11de0dacb26645d806819254a62c095c0d518eae85b1d072a2cde862d1e4ca21ae8026a475552995342b6887a32c7a53330110497693cb0a588654b09b53219782146acb1c348732648aa00ce193118a895d164d624b1c8d20d095405c0e8859642cdf20129e4b2e1d6adae9a71286ca258550e2e90492524002425199c91112aa32aa49c1b53a53c3992bb808831bcbc6459a93014a8295d48de324525e258d6421bce55b5540044402220a6aa93325436866a34cf7118612c2744acc43278ad34e043096f308e8179478e8b573441291a221b3434d5a1d34abbab5ad8098142895b85962024cb23e09d1432cbc64509b38dd4ac261cf06666a444a88d0ed344aa894f26e2ee0300c62c4f41668b604689032ace5151397970352d96f5292b4019b1dd2a91113c23513b1a549de32080022cc2a0cc1d896289891dbcd234563abb4614c54ba353e4f068846ae46a56c9910b0a952ef4e26c2080c744b51228eb16e33630e1264d698b8d33914476d958d3401a3152a91b93bbd59ac442a59b322be6008826314e4d5a3c302e383c35918a4d2de44989534924a9d4520925240024251a414ac91b93bba35ac552a41b3332b9a808824993564843d564db83c34118de22de0a448d5b14e29d259550cab3066688ec44ae876cf444872a0220d71059468a4f606e4098b2f0a2d478336d5439337508f3381aa91bb91a14c35da524343caad1c300b83118a50de2ba03c025a9518e4abe45d34c945151b4e4b2d00ccd8a4446696aa9065335670b152a3202c12f4853140cb2184d66ce2b344990388eae2708e3874779441d9993912224bcadb13b1ad541c2da80b03dc20ad021e140121921d2cb45e4d8abb34d60d4bac3e150069652aa46e4ecf346b150a906ccd6ae7402208e4494d216ead8b480f0d1678352b83097382ce57387514c222004224002914924919112221b34cce2a4343399ba53ab2bac809829392c558214b0231e314d18ada0ce45d43d8d60abe54251d508884666cc4f4f28aacaec90f082ea02c0a6447516128ea06b4d153827722f1750f65524336998ad3c412012891110440230b43b13622b874911375cba70860955891521427a364a2b37827b6a968a909c4314879c221009209008c89115acc31b199b22ba4bcd514191300882343ce52d011c9c35032c60d5a4a38b29dc8bc65e12a3a4f0ccc4666884ea9087772eb0a8a2b31202c0e8246b120caa74c096b72f5874e53716253584830f4f4d4019992223313dbc9a1aab2c3598bac4400b029914ac4021ba822bb564a0d5d8d643d3895c91dcd42535100000a426838308d70aab6658084ceb26f374c8502cf2f402a0acea960278c852d95449076312478701484120110932227443666658847845398a7b67594013056121589b026cc483064293a87b87a45993ab1b95a7ca2a211200511100148a492492493a321b1aa911ac4bc51442a23b332280c039894d350625c01ca5aa365bc0954de498b1dd28d4ab93c652088d317536aeef064464c68d2803224aca604f0e80544e0151228d36b714e2b4772c68b188f92c129b9b4c1222dc9c1333244a3a80b811890d35d02a333dc049bcc6289535e453d4e1d2dcc2a64c0d115726854688acd126eee4508aa02207368ea4d6108f56c404eb2ed026a8352d5836b27305975381220800118c15ba1d99c662da992c4b3d402884b24a1985bd1cab5960d23bde05a8b390b1452641cf08884666cc5310b54f4caec8f1282ea02c0a6247516189140748d1163852b538772e43784f2b798a940111008822038cd94422ba63c9121c31bd286284b0b510c10db52349abcd5b9d8d9c23c81e2c16424f0444ca88ef36a7064866756ed1856a60220a52cf7134e566098e0e9118a3492c2b954316d58b0486d404410100922965445a3a5538962433672988823501a075b64b8c8c253043203c8915a74b6a174198abc17b6927a21234422a911291d13b4e33d9d1199c4080b02165c9bc0419ad40149bca30ae5b2528d133c8a55be24dd10c80043104040449555910cce0deac91d649618c04408d9d16ead4c12a40e6e5c85619246a286dda21ea499e482622599333935a67a88bba86444445a1b01605242947b0c25b097332715a89b6617c8a173618ca4b38ca61110d58e660956e1291dd8a56109895e1c0440d1a8cadc2515c172726ae1c4ad872165a0688d299e2e8e98491110ccc9a2ae63249d955a8a5d2154cc41854c08164c5d2d44d52a12671e1aac9a32eb21c26ca9deda9060801f128908444ea74f32672ad4d1092200284c6eb944294ae528325120c70ea13500cad74f86d692432000f31000f30400f19277724629333579648944565b3012067131ab5087340498798b6b24597aa26c82ba15ca63c9411200191100188a4924944c11ca1b5219b3cba3bb2aa9142e1ca80d821892bc50641b8252e3293d1d8a34a4e5458e4d93c365359540488200046398c96d766c50b064f12ed4024212a929701734730ae42748d6ed14ac6ea2e46a990b382ab9219a3133d341a1cdbadc4aa5400b02d091d4885ae181c2b639235c4d4d923c0cb3924d63dc14f022204406618433706773968a26f0ce9442aa12c4d23866499472ceb69196e112890f40ea4319073844400ec4200e11222248435976a5a38838359766725016042134ab10926304c9b526ca19b7537c4b8a7bac9a75b869e0110c088046218532dae1cdc419971d6669840c995ed21c855055ecc25298a26de8dca44ec192aa0e804444333222835757a67bb6a845559790110546235a90243b034c2cac1768b98917ab819a658c9a672a200000cc48862edd2724c9491c09ded95aa6960605d991c2dacdc0c81d16632ea2e55108c470952164e884a44333222697656b5387898c585936a10017682459ac1492b34c123a8a06b579ab9cbc036587abb72a410900210a00151200310a00190a4a2800484a4a48004849999a2aadb91123b42b324cc4951940c00d8260b454b841931029cca9be55aa2593d650bc4dbc0a352b5d412444af0688eaf2c68d7314aa4ccc0220e5068d4e164ec0b884a9237456e27352268b1735078b953840a00d893338442255995b772b456638334701604a128b9150394082a6569bac765a7829bcba71738ba9629c221006a0500608a221b14d44111b422aaa9bbe2312280b03c09caddb821281d43c2960d4c35134de0cdd366389a4bcf06646cc4c8889136b4aaf19462aaccc032076448b0c1468a0c68ecf523714392f10572f4e250b4f394021111000052c237533c87b5b41037444699a71882764a01676c01b5b05473c29bacb3982523458a580a22880049880066050060cbd9119caa4231c42caa9da2300b81c114d3540132831c123d48a5bd5e3a8cdbd640b1ace48102802024d191c9d4a48891158e1d9961d1ca04c4000c9d672ec550b0c5d185932a6ce28a26f1a2ea71e96da2a8844400942400542400942400642928a001212923333222256885977a47b654468a842544830110936747390238bb02746c26b51c79aa19ca1b6c59485abc82ae0d1148888dd95ce6262155cd910a64058172e06628092a2c09170ad0dae69a5e8eb059c6514dd6e278333574446245236342295a59b7347801108395acb6b0372064852cb9a7184261c8a916ba395c728ba0220805c4a544422b8533624a74737729555664201902418576ba04870c2a5396c754139aac9619c86317a28bca014a91f2652a6ef1c44440001098d2164a94c1832d845b2c1812a55ca11d62490e1e4ca95c648222235553653347748796ba8434455a90110936724790a2390576256831c79aa1c8b1a68c9c4ba8c8ba41111088961e608e295b14e666d998c92100440c9e9da52c10a830aa6191ac64d45b2f2a055df20d6d4ee9848911155608cd94de29661d0891854a45c4002166ce6d0691ae855c9f061c8d25a9aa32af24d59e25b0a906080161266664444cb4ed130c8b49126402c084ae2912a074c0e476c4634f2b63592f96ca28f132972451000931000ab0400a99387324445a496235864226a59701802313176ba03920943a58bb71a64298c577bc8967b5ac9412492492492492494d4d210a66a19d89b20d115e9551ad980440ed498e680d1821312ea2468cadef05e60a872ddd96309e72a08333864695347777228235475652011126800595373727ba0498cab63a6c945ba984c95b6a482b9c16d4d110a65eca220d995e9599add80440d1491a6816618122a2468cadcec5e489c6d2a994ded60e789333487586574222239783553185501906412256a03820ca457815396b4697baba91477a864ccb39e28909d5626e64cccd99991119a51805c0944d5882ca0e118d71206689ee61f28529d6e2472aeaca7053334445636722a273847955346790110a69289b083425b4c4756ba19538271a861cb98679a2abc9e0925cd9caa9d98d095552220f251452404c09e6ad69822971602e32145d890c984ee9e46f0df26c9328877c534924423326555c3a94bb1b35a950180741a6b5074735048ba682194326839a1c9286567ab9c27a40cccd110926ae5956a29a6d92d6ac9c9dc0440921cedd80d2ac116e2469d719706ca6a47216249db248e984488930a4ccab46e466697308ef6ecb1002204b2d4f0108c66af879436c492502b6d7438f2b5124f269481ab15aa55da29943bb94441c1ad00b81a0cb4d0645be3c5c0a9a4d3112d25ca328c90b291a3cb0750698eb0d38c44448670ae73932ee48e02a0d42432f606a4127484aed795114d2968b57182d290ed674c1e1a2aa94d24c3992a5333db33535a9a5d808821b14b5b81d282b629c448a515bde1d53c8c64c5a39146540eeea888490a9926794d12c44c96724ee4e022108c4b6ec0f1759009451432c6b874396b8326a6f5373175051d2e29cdacb33c21b321ba4ca4ac2d3008809912a014d0b5043db42b04389e55c3a9625e49d0ca645e33d5092470974c6c90d0446ab598e90f4e38aaaca0261362458b2116a9181450ed722748ad6762c4e6d4e93912f4c1aa4441aa5c3913ada54bc8bb33300a85c0911bb054b60415654d89aa364ad0c12a63ca31a5d4c10eb1544886664cd4aef190c4aa2a02e0a712684a0e9206e6f43056c9282d72c2550378a4d97330421c2d321b429123c9cb32b5bbbb80c04a8910e384d385c9a931c32d5bc625341218ad9a525ccc06a8cc8244286015658e4ab524802b12d02920e76b064108d4c0b38e254b63966aed48636f858d343b9a222d2db9c4ccc19b91100d5a4ac9e4500b33a8915ce2384a5802410de2c351d2dc634e231d0dbabc155088801089000a45255576b2366c5324227a83c99a633308440501b1a67023450c5629b768918349ccba86419c8b74a37529cbaa19995088ca510d9dd64ea99cec1554044609c092d69181d19c98150e3266170e8a6f224d5ee7226855564743768595346b98785aa97040132251021a48a5708bb4087b9a366842c33a9415967c9cb9a11200511100148a49225553ba2445a86623334678975478c0699011125702c9a06543344b607a3cb2586c89b8a67ca879bc39ba816088cd9265ade169eaa4cc910a5c40601ec914e580ca6a8e8e11c55a530a31ed06d5a1b06dd6a682222778b73a7ab38bb9ac56a95612017465903098a2cab5702631b8459b68a1a73948315644329a154e6290888e14d69edd271446d0d100601c85898503149e30a725cd2ae30e2a8d96e6545a926de7033638827287a9695258b443577454401603a1429740c385365864217bcaa79b16a825291ab789b9c0d11099a162a8c8cc9d1d2d665e581d00485f241626da92029a982c59710e4b28a2d70a8def14e12784480064440062292288873a33746c29997855b32661665555401304a1926540b839659a8b167482ac74cab35a6cb917c28cba800ccc6dc0456d701590c60a2e058ca5642d192a189cc59c849e714c29028572169e1ee101b10e6022224a4333995b4583737097302801a682154138062399b9420b857a667348ab7a51c786b5c4980d598aa4e891d1cd119496eaec191404462a409ef01d8922daac217124d8914f1eb265d628ce166842400842800544800c4280064291d35c2ac3ac3b991122225cdbbba1d18300889d30139e04da1312204c4ab9e2c5d4e4e42b5abc653414d310d4c6e648c488aaac70ec32eeea0260c42a492e18c6b759714e9370c772b02534648330f58b2c5b511a1c44e52aa93b9c34b4c5d80b84a0a90cd865c2a53e3c34251cd34a11d13b0ab11a1bb4b088801284800a84801284800c85244aab14466b12b24889550c6c122608ccc0030ef23646ca0ca68e94987692a2590d90783573152ce57597501999a491145b44bca42d0553842a8088bda131d283194b5985cb42be2612be45b24abd42493d4c0f756f0cc530729124ee6c692d71802e068a44338616d016f14b0f2a96348c95172aa2c468acf302d224c14c99abdb19a42b12ab49c400d02b8920b45824981c1bd658d3124d4bb5e43bb162c1624d0a05004c4a5050025048025044025048026852884013129450009094925440025240027220027210027204027201027240024e49a1dde61d52159e8cccc910955406409c514a02da4cc1e092cd45e6adaf18aa6856f262c51a98f278910013908013902013900813426ee4d30b3446b0904e866c8c602804ac3156c0751846106c48f2b4388b4ea8336d38256b36f2c484009c81009c8040999685342779396624634555289c83016027415b1a0874093657ccb827a2a968b79ab3451ab234c89a240804e40204c8aab39139cdcd1c222199a912a944808833c23c301a9220131e5a14564cb8e5d50cdbc362dd19d2ce1201026255de6498a2519d58c914d61cd1c5904002248cf2ae9c58725165a84b2e29e10d5ee8b2c99261562e78555742a336856297c494a3326675b3a1016025184180b534b0453c3962bc7a49ab2787c69a89a18276a41ce6ed9108ca11e5d2a214d5521559999804c09d449582dca02e293172ad0e461aa4de864d19c66ae4ae98635434854882226a4777856b24a328751501604a319250b687704288cc63497a91c5213b6ac5ac9b3b79a8124949000909553279cb22237494493575aa5914a106632b801c87521b19352c5a70b46926a840a897b4c3873a89e14c911ea10d2598caa55d569a404c092044b02552012d2a5e1698eedd8ddaa4e20549dae5e48838222442a6847255b43a3323701106835657408a50928b4a91c267a75981b7949736aba69940ce1d49d1a264ddd611a54d595805c08d4491a40c9c32e6210eb28e5d2ac6b2d90a861b2a5e50336442527a63499245538834790150672161a803540a485b74827a9635b7a82c92a1639c9b940ce494991998dce90916521d4d59405c0a9444a030d8a808dada0d2ae25f1ee66852de6d6a11e604951ca09a4acd5588e55e4d22212c5ae1444001d90cade312c6849506b230a59d25a94ee26b24edd94f2a9890081312aa5084e4f354a868e6d06ab22e2000d2464d902b69369434290f4b68e6d1366f85172ca6d9282c43a13131d2cca3922199c33ca1a80b02c908c4b841a5424981a45e132ce2d5bb55e310ad5bdcd089002888800a4524a65921c889590e550cd969d20a5eee2a2200501a44cae302e48c22d4de60591f2d6eb145eb131458c9ab2a062a4389888743225463a955566660140725127560c89b78082a9ab4536c94a2b134a165393799822152a54889d0e1a6aad52199822680445c94c8d81d20aa69c02d2165a9db256e70d159ecd2f2a68442337257589c44b7896aa455566a61071843023569145ba385174aba7c80c906a2792068cb8929c2eec5014000cc844b3152ceac88051224e186699c9160c19c4c2006a5ac95dcc5255298a5d16b1e7044800644400622a21004c4a2425588846332a59a7647b473666b58531041920726503c2ba1538182b9865ac7a49b3b7c40976caa9ca61cde2291108cd8a1556519e5915406826c488ed419d1420dd605aa25e70ad28dc6849a6d21a65824257a7743a32374a982566958550140961323650b29c05abca851c9742b8c48614138a6b79b9811100250900150900250900190a4a2800484a49dc8cd5219a0961d110e989665ce659042069c18a68065d8d04e6af25632dce1aaf02e14a9ec952f0e88653242324997777488385552570110625943769068707298ab51a6219ba841b2336a4b7a8c94190eaa948d2de2a1ce61ca926ac41c71a40c2d46e57186ae49ee32891b21961d0d580c909ea50445b3288834927a6777653264476011158692509bc4078a7908b4376a4cba95a6cb235ac329a9804450b280014ed61194c485a029a9e5652c8cde289c41852de025451ad6a0188e16a908f190066072438843257778b825399a755566160130674124560b738a087998a9ab56193ca1b244b652c8ba9c151d5a6c444000ca4cdc5151ccc41122961da4988d2e1c4e318044c29ae5d5680b152e891a6e41e70 []
private def s5 : State := ⟨[2084,1792,6146,225,31],(readVec13 [0x8a044822211088824406121088842414209104481840a1900c406083021802a805202841410a014c02501220908480a241110850,0x124091048423011408883201880c206082a01480a205082601280915202881420a08502280940194049024412109044812403180,0x2481220908482228112088844221810a08442901440a10504250]),(selectMasks 0x1ecffd73fffd7c1f8f80 initialPairs)⟩
private def t5 := readTree 4 0x42400042800142401132805803 []
private def s4 : State := ⟨[2120,2084,1792,6146,225,31],(readVec13 [0xa045012803280920488242120890248063011408904442211104880c24211108482841120610286403041802a805082805300910,0x24212088a044422110c08504221480a20508282128091048423011408883201880c206082a01440a104c0250122a405102841410,0x920488]),(selectMasks 0x1ecfdd73fef57c1f8f80 initialPairs)⟩
private def t4 := readTree 566 0x92a0001a84001a80401a60002244002240402314a06000a0500088a8420021292882002129448001095280007420005220007210007404005204007201007180009220005120009110009204005104009101009c524130004128004122004651b333a22aa9129444a399a280881194b563843122a45c2a35e38d1b4d438cd98e4ad59c3cd22d594f0230004228004222004130008128008122008c444592195dd940968dd0086658c05aa0061d00918e1d65160e69914a2648c5c4ed610094002091002226aa8eeecc6444c8b0aec80221264514f3700a540f78ed0a98c72962f346290d52a6916c552b2c048801099645772332737434582856601102548b9a37b0c780746738a89b12c5261a513a492c95a643a6b9a0d5d5208d88aa5199dda2d5406008d0696c9d014ac099671e84f25923186a2cde8722ce5d9260e68a10002910003908003a02002902003900803910002890004888004902002882004880804c2ccd2666448f6e4b2d468a4f1280300a86f438c0ce06c4c473239508b79174ae833714a432e84771940444002442002441002440402214a50000e48000e42000e41000e40800e40200d8a836459483722223334667aa56c0110572ac898c062a053bb6ba84176953149c417cb94a958764253a01a20dd52509d0c99555aa40580d0a06ae1c2e1d71651645c8daa0e72e99f1065884dd4ae9248920003908003904003902003900803539792888774d370f4ad114f8022050850e7618c0938b0f22d4a46b6e2726c2f4b2a4e6cca4872c484001c82001c81001c80401a144b56b7222333375887856a4401104832ca9c024383a285b1a9c67a917657b61957b4596638429a240800a208012202010ca91000212a50000e84000a44000e80800a40800e40200d8a48576b36872322744555aa68940110323a99a50b52a5349c2548674a9713c9b6b17c878b6ca84c62a019158d6091cc8d111560a80540c85e9e6d0298e1b12ae564a1ce9d2a6da14589c7260a2d8e48a10002910003a0200290200390080352cca46a6884f4cb0c73308f602e06429036c0d3279009353450eab22e70cb44f64cb49648e792c482001c81001c80401994a448537222327656667598ab801103434bc9b9042608622851bca7ca3159791c8538a795276a49c22020104a49294000392000391000390800390400390080362eeec68cb4447072ae8884aa6ecd0022065378d6880e6b90b4048d50b224771439723148d512f84b39748490001c88001c84001c82001c80401a92773553244a678899684875501603215814a07b957404853b2179a6c9b36aa64c328ab94563298244000e42000e41000e40200d0a2224c519aac39b4c9115b43aa00c0128933a6482416181ca38cb42dd60dd33dd3c50b1ba9b164ce1210007208007201006665a521e098cc8891569529aa1e5c04450cc2c24a1e4809d64f1ac9e8d151aa16ea2f32dd1a6a15ae7890400390080322666692911444577332904c4ec68220aa940e4d16ce643082630781852b760ce8b34aee0d19525695404804018959624824725447776838b356a51814100036231b177a94cb871978aa8423596c48bab6c295bac523a9a41481001094a4400084a940003a10002910003908003a02002902003628f1127354c4546aeea896aab08466c03404ce4a3121904b66f53487828b6d0f0f8336d7394836478c78d50508001488001c84001d01001481001a927589532448a7869a94864755501103223ba5b07909a6a4c5c4281ab78163cb6514bc32c6797649c242000e41000e40800cc9b1a13a94db91124c4aaa5534399a80b8219350ae6019282dd5c5b164ba2a48bb50bcdc6640a31cc1d1140400520400644922154c919ddd8d6a8e9512621a15c0500c8a72e1d821ea96d01ea1886df2d04e5464af187254d96929022275445a38553247263ba778499743580110862689ac9025ba4c703b9cb581634ba134715c9c28ab6369aa1288200212a84000a44000e80800a40800e40200e44000a24001240800a20801220201224000acc3bc92b32a224343e12a9a11a4d00c89b9022d6303a2dcc043058d9a53d1dcc60d3449291b651964bd1110800910400910100864ccd1099c95a4d9e92a21169d1c5600581648ea232c0ee010ea69d8656edd46924589eca711e30d49a88880804128ccd11155615ad64ca91d88d2915a80004459ca28032e4d80d2c9d4a6a5da0e5a12add72a25ef2acc91698900803128802602404f2526867916d664b5552ec212ac828a7672aa47643008f136ce50c024f0880d6f2c290200212a84000a44000e80800a40800e4400094b46551199a13b4cb42b1e23a11280b022acdbd1d84599d4a01c10cb463b8a534e28b95938d429264f120800720400645090d55e9b20da1e64e91e160c0680c958a452c12a40e6ae25c71922b05d44a11adac8de5e1658220340110358c24998b5115474156aaab77209613426b648131960325bc85309478c90c75285879c1249490001c88001c84001c82001c80401c5000244800244400244200244040251492a2bc44c991122232d4333ad80b81198b4e548293042164c258d1c63b4228d3dbab18dce522959ce066e2220f82c001322a649168ae4d0c653487408206213504f2ad4b62530eced0a4602b79203dd1154a199233aabc23180881aa163562c829c0139c22b40dd3a4bd8b448b515e4b121c649032e2cc240ae132046c4f0811664b4a697512ad0d2f26cac20864ee82144142b78f42597320488001c84001c82001c80401c4800244400244200244040241954a742223335886477768450110362368ab20537780278b4951ca68c19b419ab4c6a954532b982220012210012202010c8888001b134328dacc959cb601b413a2d41e0ca13848b3b80b3ca51ac945d345a829a51241dd58c02d11108009101008459058c5506a95112c88ecab31d50a19e4c28026a71e3229e1d0994b05acb0ed054e0e45455ae80548d290880804129231aaa911239cd5cc4251bbb52bbbb00c81a10bd329036402d3e142d0c4da1b63adc8e40dd1e21b594d21210007201006440880441cd4deed85e4e714522e99640a104a890706d1f1cc2194aa4d8540dcda1e94c1a6e4890080312884666ea50a8e74cad52d06a028124e254d8e090706940b4902d2af73470256572af1872d72824954918e20a52256e4e9ddd20d999a06dc0501c8d725c70159e996022988c66b12e6d068e8af0ae60d59f2a09080039040032370b644668e4eac6cccb112e840220a8870d94410ec04d077916334a4a24f35522f374a68ce92c482001893325559429863a7a6a49985750011132432a7b0530ab56960a5694b7884967b8c2a24b8374659804c0480500b0e0edca2d1127249055a28e5cc2559d0e5548d29165a86c09e1e289a06c05ae9c2127081400c8140022292494a0001c90001c82001c81001c80401c6000245000244200244100244040251211129a67997b166255888744b93020a54b8c43ca319883646310215677c2a4b0572c9759bac17486a2248000e41000e40800e40200e2800122100122080122020120b429329c399b92222abc533008819124a5d485981a3e2b430acdbc48d250b43cbc59549ad614b1108009104009101008649089dcd56e21d150a94cdc98a8698060118e6a58ec28a0dd16a062f169ef050ac56a70c59ee549a528888200488080422c670d2f54eef0b4a968897472a8aa4402c05062a246a146e88eb948f2c25978d2b138d74573078e97314c44040209322236a44a6497776357548a88985471016095238712bb0245097245c83b1a4cb697a68cb1389aba35c6a8124a50000e48000e41000e40800d0a42222d58ee0000b47666664af69348a44166cf8a82068030f632d14eb8b2d15124ed507256c2593411112a24a332c553999abb008829b423d9950413192549e3d40a2a8cbdc0bce4bdab4235c804844acd2666b094cc8eae02e2a484607737204746d41802f12cab2d08e348f1318b696f1c490001c82001c810019965634435287b662989575a401103276498ac069049526a913b288513bc2a51873b47a847292241000e40800c88888a15bc2a295300006665a89cd1a4138360cc18a82b050b4c53a2bc925c93c3543213a855cb120400625110994ddd589eae4ce4a15199180540c89e2eb041d18e5ad1d1a70615e6e9706a614e68b2120e68344528266b254483329566b774290180235a1cb74604b802466c71a9c37b9812a89751ab5935769c248000e40800e40200e280012208012202011500021420021402022494119a3ba24b3c14aab49251808832c1d4a9bc012281b939658b4bd30d24c58d65c1b22922d5cc0924924a50000e48000e42000e40800e40200e3000122800122200122080122020128a0222c6bc801113876a03332a71599540b41c28b562131b32361a8cb90477948098a768a647023a4ca00088857040445950811214e64dc159d2e870d4850b1aec92c5e4229a5e026299611e986b0a489200039080039020039008038a00048880048820048808048292eb194446c66a48e9132d602c0ae65633460e606524f6328ad7152cb118294ca8395084d0f2c444002441002440402195280007210007204007201006851111622488895acd8cccd5ec05815e0acdf202508e2892e8659e17286585a69ec4f1668c9e12609080039020039008033206640a40288847292a4ace1503476e8b8c72c832ca602f50530084a16344eb1268518318441002440402116642353729335464a5a47698655937011092429b7c30863aa3497ab51b98cc81b8a1c462587b6b4825a422020104a733344279228b35566564925a36162501802747659a10c326b458c631b735a98a1c9bc8a974b2aa384ba6240200c4b1112abb1abacb419c9254128088243b2449a851299ab11953b0c5c8d5a50bcbda4d449263ca18948733623676c8aea2ab06f09052b5691040e0c26cb10565296b92856f4158c8272d52e358e762b0d586f35c490001c81001c80401c50002441002440402260005a44005a40405c94a766b23656454238897792301104253c9bc45076806478a6a19c8241ab2a51c3b892a36357b98248000e42000e40200e2800122200122020113000152200152020164baa399cc9ca333439b22aa91008821193452dd05cb01b2ce165bc09a528e40dcc53c265a1e13cc128000720400720100718000910400910100898001291001290101289000b45554910cd2209d91998c8d6140440aa4a269531c161926cf22c51e69cc6dac4e9e994a1cd1ae6609400039080039008038c00048880048808044c0006488006480806448006a24ab30f4c4ec7349048886aea02212c6486b73180ac8f46d0ecb5225082f75835126b784e578d30284001a80401a44002240402214a06000a0500088a8420021292882002129448001094a4080084a5220004254a0001d08001488001c84001d01001481001c80401b9a84866755527739532448a78690110325298a4c87069aa54b3b128a47b3169c9451bcb3267954c63a0284000a44000e42000e80800a40800e40200d8932a0888002db2c3a3b20949ad31589b84480cbc840b192a3c53b22d592d985219433a0c104a121000720800720400720100685a1e2664ef1972a21d6da9d91004414c892a62628261725d0ec5b29ac715cc52de95d8c91588d268a0200290200390080332cca46a688470f6932eccb10c6802a0648323956d1074c08d15052eaf4b6784b7952482f958ce4738480401899cbc888977a56c922257b683ca73601105324a4898c728c70728379a145661ba54bc3659b64356234a215010010933325445a2a75528344329788634950110764698bb835c4870a48795a162b21759ca61cb923acb6273a40a5eacd50514c488003126c85a3224ea4419ad942cb28c092286c95e151e71cc110d5e4470250493ab19113d1d5b52224c433ac83cc4d0280b0a9814dae22d01242458bc9c36655a130c1d339bce2d9a615d4120400720100644dc84000d856ee4cddf1c9c0d22aa55ac61011ed80d190a0e456ea4c094a1e845a2496454825090080312a892acc4446c68e8b93110c2e0280e64739750860cf05030a92f4d4eb6d3436522b578ac6492c452bb2a1192224999baab3d5209e00c0311c964d352021c12ae0bdc35398e5c5ac394bb0cd5ada4e094810010935159a73878b18533c6ccbaa64444423220009141422a658893258ca735a6b9cb376ba751c7469b1a3b97aa240200c493911a9a2431cb23aacbb411a380b019228dcd011c1a4d22958b453cbc0db2dd655e4bc62b11cc0686c59155324448c8aab30e6e548e022086ac6f71864049374a58336f1282f0d18c34b2f4d064a93c24923c1233199cb44aaa923c5365bb2a2a9980c049292e1883cdb2cd1960da63d434d20b45d438ba155e24d9d51210007208007201006640d480440c91110cd5dd561467329c841a5a1d5104dd14ac0721aa0ddac62da880e960c1c925090400390080322e4c066022077625850f0c706292d4b4241290916a696e3884f0ad564a06ccf8204b4e740ad92c480401891760130120b8522233768c8732149aa75250941c74b3244238691b0a758936698a07156b805639a0d108dd8d49999d5552722d1e9296a80442094caa6811a596d9669ecc4a612c4f21deeb0a25d30e1a80520400425291000212a50000e84000a44000e42000e80800a40800d8a4a4359aaa93bc4a9922441bb480b8192a10d65a383cc42a665b109d38cdb6535a95650db1cc634e1420005220007210007404005204006a49ea4d4c912621d951de1940444c824c212a8e1ed029a8a6151d5ece1b14ad1a689ad55b2409080039040039020033288f2ab64446647248d5512e8a02206ea4d1500866a9452f63394d14ca3172e297138ed6a86f2c501001481001916652353442377448a76659963401503248191bb67a3460469a829757a5c38259ba82c18ba672980d998d11549dde552ad9ea26591ce00440c914b27259c1219d5a6ac530a62e04f2ac55caea171a8e784a2080084a89000212488b2ca4ef064448874f79386e66648aaa0320d0ac62b709212494e98ea2757654cf2350f78c63571890c55859c888ba22ab0003e63218b1b055d944133d22b05a5a9083209d44abcc5009e1cc3a2b3c9d3ae18cf08c915706eb324664ac8b54f5244eca802208c47058f092146926d4b0433982b2f6c3797590af6ea8744290200212eeeb0a46d04466688cf28f4ca623880300a46c4358ee54a720690392f65370b9571588d23748cc8b403c91aaa2119c42cccba2b5003808899031904249d2c4c24b51b95ae3d42dd3a31355a3ab5c9092491c1a22111355b2db2444cbaaa52cabe33808859a12e3c99d02295162dd0b64c3cc0de2398d35d3e443d935506a422200102960f26b9264f6206ad595040e52ec8c3020cc1234a7790856a6f28992a4f086a30b38324b2c9c39112222aa9e338dda89980d013ac15e1b215203aa0cb5d3c1b448d62d39cc59e34a13c4f0d68c4ed6844466711092f5474032802cb4a0a5420f0504721172c38e8a772d4f8d169432f8e52873c25c22c353911199aaacd9b91491a8a00b023abc165459029b63298a3e54cd0a340b14c48d5bdc9a55008448eb114c66450aa8732f8f166533202206d0a9932e460a52d0a574982c6e3536c37548cf194476b4425c8b386c2233255444a6735237975410160b94ab7a1753035686499cb287a32c856a19c48a1972246a209840008c4e4c891c45a65c0c96229901d06571a540868d659c8e2ad20ac122e46cd19c5c2488140021291272e699d9598ccd615525ce222001451aaa8c06490a0a001e8d19a8d5a806e729ec565f1e46cb3206d1f1950ed092000390400390080381401048800f48080f81400c48800a48080a932662221442c00172664d4916a4e0eac9582688206068d2514b056c2af12d12ec54038f71c249248ce8caa5a51d1155609e2329489d64e258c0440d891726ac0d0d162c96a5a06df05e61e85b2e6e9b1f1e192b0999988b4b777522243473983766160140532257a69a970829c8661c3a45bc4361ab4b51873bc2a89e19989ddcd16e20898d230ed9456265c04c151c916e471a01cb269af056920e2d6ab0ec9866929b1ca804b49a83a637752223465cb74778623601109425a7c68047b32924b95a3186c1a8bc813a56579c8359a2122002d20202c8913088ddaca800123213c8bc86599c452be324859a9298831884c13ad245853cc5a33cd12122b0ce091000a90100a4542c4472e448000dc94da45c826d121a89f14dced200504151c2ae0d94b1b2ea61dad648eb009867048800e48080e48800948080944800552688040204223172f06888b02cb5572e6f0c0a4c8256c2c8073650f8b12a61500e73856528328244003a40403a44003240403224003295a3347472222396538689492011095436968750322acb5278419536ac181ba77986baa28479412020104a54000350080322940c00140a0011150840042525104004254480010949481001094a4400084a940003a10002910003908003a0200290200390080372d0b0d446e888e6ae50d9966852a02c04633956e4109714a80f936d1526a2d5962af13882a6546972d44508001488001c84001d01001481001c80401b1654211100082b567b0855c4396a84213707a6301252034b94785856cb1a496072798ba458c196242000e41000e40800e40200d0999922a44d33333ac23929d99a00a821093d9b049b25a4535cc5abe0cd642d0cc3ad0994bc3624ce140400520400720100666521ee1d8c90cd99668a95332698414108cab1dc5a4e8c596d872d7200d591f22aca5e62d092962678900803129111d54b188cceda964896719116e40440de1eeb0c250ca95323290a45adf2146986e24a295a590c9e884a3666532227459867595480170231318620cb26a679679ac9b485ab84c7ab315948452c3921501001092222953443366c7aa855a8844b726660110985467295026809a4a452ba13787193ab35b17c3c69b738ca60cce52214908955d91ada191d40640c84dee0828cae294ee19d32de685931645a6c5ea1150a6584a4080084a4a252c53435911bbaaab5e49111091a180b01a3a965082102bb23ae45364dbcd9c30dcc564609dcca9c255120100625d588ccd1124e5948d6219ce05405824951e2a02e40d2292dac69d8a546a318aac94729c9270e602222444333983653a746b8986386601105764269b02c94a2034ca819575a81b9c13a7b7685cb4539e10cd9694a1a16ca110f0d6f25dd5dddc99999804414a91f19c24cb0d5260e4612caaf0566284af1a629eed268ec84924450cab2e888e8b644666ed0b14b5434802e12c2758d5604980a4848770f738d2314eb630f2b0d598872550488001c84001c82001c80401a13338556272464495325973301706418249bb03425902546b9a78918a67a79b6158a352ca692242000e41000e40200cc999ba2212aca2942d243399a0088b1290503b51904a1b2db934c5435ba4c2dbbd4c59a9ce54a1208007201006449089994ccd618d1d1665a898c05c14a1060682ca0e98ee4c9a69eed1c562a5f1525a294deca5890080312aaa4c64904688d0e6b50ed2a68e02c0e8242f3560a94072b48ad1672d918f638d05670f327449342aaaa22439e4e39435ddd5314ad1c3809051b8a548d82e5624281aa4c519333cc2131938be434a91d00a4080084a5220004254a0001d08001488001c84001d01001481001b1444685722233936b765aba6248401503913cb4c2043a03b2b2589865a76a1b7c15978c1846794929e284000a44000e42000e80800a40800d4b219088800161a4308423ccad2513194ab85b280aa180cd413ca62458bd9bb04133c1d8cdc9121000720800720400664cce9111d6222095d5149cd0cd005d98860064e6ce01816f289e5aaed691e688655eacca616d260a020029020032388af0aec64866ccb311134e430c20a08468574f2c27070c34c39949606ac8eeb5256f35785731342aa9322199c2132ccad9d4d352a18880b0412138c8c82c1da1c01cbd65bb143d5a350b4c2d13d9de50094410010951200042523ab3ab21dd9222554355464c9111120ab08002991950e3c0dd54a0d9d4b4de422b63e3b1cc2bd9644b41a560666aa48c8a912f14b0f58ccf2a8c202e048247537006998b2c0946ec776c4f3923974e42b752b053c0889dbd5200022391b219352c1625d5ac1cb95b8e05e308282a5529908341ba651431ca3413cca30851076b54a52a44466688874d35051068aa0220ceacf08b40e4974640491833742d6737128b350cf24cf9442240b2d398a8bca3324bbe2cd893dc142904809a1b5e45920bd0c911b453de63d4da8329d642532dac9d309249d15d94d0da8911216622719888889059440028d4ca6ddec6a229044e1a9da6f2516f1db0a5668b2f1a0d2a81103302205724bb671b426b332749cca450609631912483925219b75846a47b385c81085a631879c261b11955cccc9549a6129d6469111006c0e448e891c2cd714166da49ea1c58a29299d852a1f14e2680559a4436774622284889754a68b7b50110534328cb9056a0427389a7b6cc14829b16873b95a562a3a010d916a659c88ccd5624a9ee730d05005429e21b09180c96d4c8254e905d886b2dec65a1269c8e26e80464ceea84cb52444867766b2ef54406a0310a828d578c07360e47607338b0c82558f03750c298ae52f442221493a9b2b55b1dba3c980080b411ac5105ce20129525aa4c8b1c3b5d448b6528cd9a63c910280042524923224cbb599d1b13aa964e3d42c88d444422980b03a090e449a821904b5daa465d635d3cd9965290c4be395235908929030cc66c6e3756aeb92466648884000f2ca274985686ed0e4d077394f51912cb42b74392e38b1442b2abd5b2222133119c44dc9c4ca30a80d042893c92b982a4043221abc4e630953d4d98933de5a651d10911913d2424222999939b2c65492a8a180c02ca33add648123039943d60c5db109e0d4dbc25e2b494b511204006244440c81011ca620ceed065c4d592a9da0825456052ecd450d5eea5a0c989c25019cab0232485552363446384595399876a5310160321247a9b0a56993484968c7a81ab37624b21a87b5729412020344a64b334429ad19314543ca33b8222c0088aa11938245b4a86302c34a53cd39e491c6599253dd1acb50102801890101446949dd24a52594d0dd951e1d9a1080044588d4d80b2a165a5e0302e2e9ae51f2ae8948f2d2310de6784924924925280007240007210007204007201006a444451da2000029e89110a0dd6654c998eee015c410428e069e48d2e8e628a619d91caf0831866092000390800390200390080342aa42000624304a116d6a9334e62ce8c854a0a02c609524cf112f96473142d670a04f6718484001c81001c80401990000417b734418a22183605949367128a056504250b56a2834c37a891687a7ab132316b490240800e40200c89129321c1cca14219b92b92008833a29bcab04149d242c54b54d8b5642b8d91a3b5e4955c491201006250a8954d8ccdc919d996d2095c05809c505e28c2c8da562e6e213249866b29e30de552a8ed4a587222a497333382b56a6568cb26a601109745465c90a236395886287192cb91471ba5437b8c42c39c123c293292d111199b24bd51551ca80883a2c355cc039031b9b5395245e09ca0acc5aa45e4d9cb94e088846b124b3126c8ef70ab4e022064cc659740920a932e9142a76374f2ec31458ad148cf20199a13a95a91122429c425490cb28b00b8348a1cd35d81942a59bc12bb4e3b50bcae5344a6561c5150086f68aad04444666a98d53333246ac02216d0e9390e0a6598a6514768b4ed42b032f1692d59464cf40519a2bbc412aab49b1b34c591b892a2200b0511cd0ca0c01ab03d645a5d312bdc3e6148dc2194de233d209010162525e21d5d554cc98918ea622e81d158044519cca8c232c14d60e55832924a6d2e5db29ca2af25590a8048080512cb536466888b04ad10c5682902ec02a0878468ef521490130c7962ca4f0b75372f58c2e534506b38240404a2400291466a8af0e444466aad091340b648800222c8f2d788061264c4730b9356950aeeb3156ed699506ce53c4a0001c80401aa0004a80404a1222087571110526330ab4914c68037638b54213b211a25976975885607390a820ac688120201912001889aaac54219112caa4441b291333200884a39b96342582943593d34c29e58bd4d8e554db9a41ce2ce0a0100625281800281400222a1080084a4a2080084a890002129290200212aaaa6664450eed286d252768648888ab402210ce494b0eac06e9849552370d71238f237944d93156d2e6b54222219991142d4b9ccd29c2192aa80882bb132d3c24c9a501625c8bc550d9b4c0d933dd2c623994e0af5044466696cf53870f448c46ccc02e11224ac92167046f678d4b128e2f458b942a962c90b27373c4a42bba91123321994bc390889d544ad00a04c2930b5483b6611dc521db4a5bd2ac61d928d3cc5e1ba520998d4889112edce5a2159d89dcdd215004414e4a9ed31900ad91a04e9716a46ca4c71ea28d5eed270a8853552228373334266b948a29310140951857a6052c2348469c7abb3164281a7b67ba9862439415554ccc88aad1da2aa4f10c91115659404411d89d2961680f0a8a0e606e9ec5a3266da1931e6f21cee90520400425291000212ccc8aaf5449270f734907246a6666022084eb67390d4cb50156d38249082f36a5722f8eca8647053c2a9a91122245ccc35b1329331808829b923b502c5122a15c8d41c0d4bdc9b0a5c49dbd339c90cc84686aa4f2926aacc96c6b2802e0653105238cb66ac0ad50f58356e6948252e5235168e7282242199911434bacccd31c31b33008822b9a134ba4c9a1013c50dac4c50e59d8c3badd3612d4b0944100109512000425e18899515dd1b0894e4d1c81e2d666a40444e2812e65b2d49c0149ce2d8df0a92a2f16590e6a30a8e2904443326627759a338966351548b401a059162758445037663a9b4871b3a91b28a25978b6392a981110da4c8909d196add969c54266405a2144c8e82526e431ca80d22e06e9dac95b06e1d51d70a60520400425110d98d5556269ceae619c02451004ca0840941d10e9966d658d9f226f1e9c4eb2e86e6092326075235344286755384776a008011132506240a7c93b7b45a9287c8a396598a29b4684638c13a1911088a5de339034da0000019a19c5dc2b55398c849c40095b10c22ba354d24a93283e1ae54bba310d40aaa6668910eed64f28c746ee333120280a426caed2a566a8085453174d436f0655190372d8f493440a001094cccc888b07378f354ab2e00a2755156c97680324702a40f56ed4c96b48127188b927703384f02784f846d15824040509555a22446587327486371359a49016093142878ab5702544b6a6399172b86cab91ca83c73259612333347748bbbc24442a6266568a574053250111a5709697323487b003ba4c895a6c75c986282a9c6c2b49aa12020251200148aa880820336422242d989caa494d52981339c2942a12423dc8b1b80dc89e55841ba880b5bc9090100c89000c44d554d889529ca661ddd164004459d20c9c25814a820a960d5a6e5aae2f118ee91e9508e38 []
private def s3 : State := ⟨[2120,2084,1792,6146,225,31],(readVec13 [0xa0250065012409104842411204900c6022811208884422209101848422210905082240c2050c806083005500a10500a601220901,0x241114088844221810a08442901440a10504250122090846022811106403101840c1054028814209804a0245480a205082821408,0x1240910484]),(selectMasks 0x1ecfdd73fef57c1f8f80 initialPairs)⟩
private def t3 := readTree 466 0x200692a0001a84001914a06000a0500088a842002129441001094a2400084a4a4080084a5220004254a0001d08001488001c84001d01001481001c80401b9499950e22a648c891162ddddd0d9940680ca09da720189de11826c86ea164f170c692d4672856d31ceea9009100212888972c744645510d2aaae60262eac584b921084a41088a10274f36cd0e63374c7538ed74e92c119122b23ca221a9b345b5380881922cd139a8125831bd3b3aa48c55e18cd440d632dc3cb45cb1420005220007210007404005204007201006c4994c444002e530992c24c88c55e2e9158520de9ef040a41d564b0d2e8da070a167018d22698256709080039040039020039008034250486aaeeeb32878cc6668f0d444a022084b156f2e05260ac8f79036ca7290356b6d834f34491878544501001481001c804019924645557997aa96523333478668453017042513c82904a30534b956b298a7c871ba8bc7691b8c626a4a4240200c4a222255344c3bb786a838a9749655254801103629874c602ba0524b4a5a91cb3763918c7b17c3894ac765a80d4aaaaf110a65a0de609e11e4c05c0996c669a815316a6c11aa32c5cc9726e1e18d94490ca1e6054040042511131aa9a226233bbacc4199b492b912a00d83421e390b812182bdd24bc89d45b2b0e52dc58cd64c13564550b2cf515446caaaef284892d0666022048a84716e0a680eb0a8e774312cd03457038d3756ec537340198b55d81115dc32400889e3123acd29841a10dab99090dd0db1463c9825643cb25643cc3a3064e09481001094a84000a44000e42000e80800a40800e40200e440009ca547752234a2a839997764a8320110537689b4072729a0b72a651cb4354a198318bc6ac53862659a255c844642ecec0014495a1509c30daaa0558c41ac05ce5610aa0ca6911e68d61c906f230908003904003902003900803436aab78e895154d328d099346030064a4a72e0b40f2c98f57026a4d032f62c4e902c729484728501001481001c8040199665235344234486969ba55a3401503287191a064c38404b5b82a978a7139a5269b26a87c27596240200c49228918800199ba494bda60a9812346522cb0cb05a9d1b03849c092e53dda1448c1048c2ba52bdce0a80800849aa10888004084bbbda624d941881b5252983ac39630b0bdc830d49da42912a45bda1c81162cc1ccf12d090eaa4ee6aa648954f12c0320648ac34216e08b58a9276e432d16718d524970774ec520249252824665b33c3b72578464aa9bc74477730110c3827a699023a065cb88257169aa1c546591b82347b89bcaac242000e41000e40800e40200d0a25ab5b9111999bac43c2b5220088245996548121c1d145a8d4e33d48bb2bdb0cabda2cb2c24b1208007204007201006650912a95c98dcc89655968ede640620d31066eac10d4288c2670a19dc945a305a5e16deb188d26090200390080322a666888cc44cf34b2e517075868e02c10e8a2f2614690490cd916b22475538922cf744f92b75173848040189aaa5222743427668889c375848274011093265b6a80abc0268383c74195b941b25136759a74ca939e2888912de0cccd0996ea555d21a99198406015cc9da702c8d4d168ea45cb2a2f206e528625dae453196904a4080084a910002124444888667310b94af6a86e7290406aab002232d8cb0879650008574604b5930f2f69597946cecb4f30f2d58482001c81001c804019933386445559452b7a656738334019162420b73a039654b05a16c7847a48b91289578a32c789698240200c4914135219a22531c2ab1bccb3939b80b014228bde581218294c9ad0cbe3450db4e45ad218d65c64cf04c46a88b476b8a6728e48f56d384942202e0c470c303204b5887614592b56e86cf290b30f947230d6f482492199b334a92d3b9cc1b42c4bd5da1b3a3b9100a85218bc15d81bb634d04b250a192be4e0c52da628c64d94565812100072080072010066666521e098cc88915695d1aa1e6004450c8c2826da480a164adb2de8d151aa171e328edd1a5d5a689040039008032222208806411106a92f98e2e92286d4f4b60412c4a830d08c2c6374ae53144ea68f7260a7653719384804018934442856665224b9573884a9b7426a011037253b9c9042802b686ac78a513491ba2816c59ab37c76a012244428866387754964223a57cb8948310005342a19cb1473581c73219a24b87cc5ba98a3697695baba20d19261e4c8955511295a0e95c0444c925894322c81c1602109eea5b2e9d4d929ee60da9f2489745aa382a664894752537369801702641b2b1c07650a97a3798c94a256ab8cc3b8153428694144100109512000425290200212a84000a44000e80800a40800e40200e4400098a553a29848643577522843626770140635267bc9056a0a763827b15c4914a89b8b914291b3ca7c89c019c44680d8c0024558cca1895eed0e610090c4840dec6165da902a15a61e991ee547163090400390200390080332000222a84a931710568492262cf55180610eca208cc308c36a4e124870b4e765524f72a69232c48040189a65b659958b476664c93337488370110a252584960abc0ca339628b174c71843b617952a9784239c0999d4d212a9ec8d564915a219e572240480d28d3062c1a9414a2915f1eda48618cade452f2b05ce6e8846aaccf332444727108d579164624b4202c06928e50b80a4c0c713035658b674af828f5938830f516d44319a22bb922a3144ccd3db3aa3080b831a141dc501a50214bc8d59b2ab0945d0abcd940dad4cb104b86c88aee76890d132446d47314844402e16a8c3425216f20685290f596ae770394c5590b966d58eb4c249249292000391000390800390400390080352935c119b2421a9334cad112aa1808b93b3ad404e01901b2d2485c30d211b0d45e4e0c42dca3965cd0d26890caaee64468b6ecc0220f5904e52c812f4a84c18850c62af27628367275370ad511c4a5b42ca3d3199dc41a200c031293e38e505d6041a1d428cdc3b132489a8acb9232a1946122000721000720800720100685591e2088d61d218ce59891540441d208ea4ac11ce180b1629e456d2461dab0694eca6992ea5090800390400390080332ccc728eef366aaa4b06c84b00022264e8c0a134ce112acf797505268708b75854f750692a592c482001c8040191110440320ccb5888b321154443766a9302087295147a4717314a62895526b9a5b68093a5b19398240200c4acc99bab12192aa43c1b335d91b280883a293e44c84b401ab5345c52a0b948e51d8d455a1b95a54e10b09478a52952a73144ee8a6cccd8ea0222e5064c176d00f14e0190d4af256872b94972d8a5538697441b24412ca9c23ae1159aba5428bbb34300983a114bd308355c60295548be1da5cc0a9dab195ba34264d204ee8d254accce44688a7497311104e2a0260ea48d17520ed00c56a9824eb287342778318796353166b4824ca3312abbc2911b411c3b533dd91a2008821aacdc2604b983143a9dd20b2940d163558ce425bd51cd20924635552224739ab9884a3876a57776019034c217a6206c905a24285a189b436c75b918c1ba37c3b5a0242000e40200c88110088319a41e30c115ca0abcd451d013a8b148a0a932b201be44ca58a3b4982435645c7120100625108ccdd4a151ce995aa5a0d4050249dc4a9ac120e0d28169205a55ee68e04ac9a55e1a7240444633572885249a36372875b3890110954267cbc0483a398083b976a1b25719c14ab257ac6a9820500084a4924924a50000e48000e41000e40800e40200d4cb243b9191111aab3bdad519b2a00a8324c65dc103c1553a9d3e54a0de48e2b18a4c6590a1b49ad4f124000720800720400720100686498c0028ccc99a55a8446ed22109c14056dd2d500c686ea1ca5a4a0c429e6194d69ca4b2a48904003902003900803324447508ab74f30cc8c6aa484402206cee6d2500a52d8ab149563132e29594292f08c46f696b2c481001c80401913334598a622254378554a6ab737015082348cbc290325073a69b716c85a16c19a6748194b762b9a240200c4923a99b434b2bbc5e1c1a4a3939a0088a12a964e055b81c1ba01d414b65ca53b454c2b592d4b5a4e08892d4466aaaa676d55510ce928017402c3704480a07868b0a4786e03136ecf7924c344ed2f493799442aaaa211b3114199a24353ca43c2dba808844911c5ad029011c1a2e4b0dbb0dbd63d0dcb344bd5d64d10a4cc66714af51644688490ced0e933320220a944b933806ce865476e372ad502c596f439169912e68d4822232ab551111499c2bd5ce621ab9923a00c04dab0992306214529e5615409bccc29b8db5432dcba4dd5313290cccee6c630aac36b1498846784e884001026a26a9255276eca4f72830f9516d8b498f3429166d954c246756538c2233394bba8896c212315401605737829584072b05388b61462ca395216a79cb41a9c9a7a214200204a211992ab334ac3a2cbc31b3280b8421118b4d1823501ababddd0ac48e34b95d121cc5245c91190aca6ee4c666494b37651333264aee0220a8cc93512e10c60a7675042e9595842b6c390e8575964b48249249249122a335c3bbc32111b1199a3c4ad344d3808822b151e4d85a399b13bd4ad4189258dd64a8e455b2cc6262d5121000720400720100664d154a709cc88950d999dea5140440d4adaadf1c149a1dd662886cd18661126862f22a4d0dae589020039008032200010e564882f5044428f75810b28a620ed2c46ae085915681937468346d14330ce51226c277304804018988834224625368a8244433575a24011097637cb48a085402b36a7954c126b91ab1b6a78539cb599c2ed492651cddc999960d110a965e26140440a2cd20e981add325a9ae5f1144ca8672ad4630f214adea884f7506447246668894b136cec6cc82e03410e44ac8ec16604953582a64cf16b29983734b0a2d6f391402222419a91b3a9151cb2b3c9a880b8349c12358823019355a56298cc3be5d48c53a92c5d4cca0912aa9d39a2199a942c93cb452b331b80883b19234bd0429cdc236559a094c0dbd450de13cd365cc6501201006254ccd1e120889a4d55110dcd004425598a269020c91e8b1e9d06558c6e1d86ae16da696de405373472492828936a56664373b701108a2254b6c0b326869ab8741c593179ca7319ba5742cc9612664235372933a464555476986559370110923429a7b08635a34bb5cc7198a8c1b812a462a8796bc8a0240200c4b9112aab199d12143453bc9280b02413a0c4b8291b1acbb2c8b94d58daa51c31c0d264a34804444aa726666b528d6eeac94ce20320906b04f58c046e0b4517432c96e839343370c6e2a9972c24e666884f445086aaccac904b66c2c4a03004e68ecb221265968b14d638f4b673192d71532e2859597444804018926227a343444a6633595a5270110728865953a024307b442a61b89c671b819a3657893b9900888910d4ce1a5ea710ea9d6189180602591c5584ac09a812c951a6e860df262d22970e71d6de60888554167c59c1bb1938b373533ac6a2027046594396820871059b1b72c368ab24a1ac967213546874a40c89911a1dd488d14e5ab1d1d19ca65540440ee2a1e669409ec10b22caf1868e1062529866d5d8e4d729044800512222398460000ac46aa6550f02ec1109292b6c5946c11328e20b882821518ec52ed04eb4774d04e76b54822400309489110d8d4954d2124998dde150ed5980483291e6ddac421159b1ea6284d2496e472e1ee8628ed632a80540007124e448acaa8c9146714ce30a02c09244e7072204885726f4e2b370cf8b54d90b6335096f1c284003895442575833332674772684630150694281639ba0437ca394a8526471c58a5b97192687b890142000c4a503000502800445421001094a2080084a51200042525204004252910002129501001094a84000849451a2192ad364bbadab43cc22000c0995203d9cd2aa6062823094c3d5d41e5b0cb163994b5d132cf0cb0a7490b0e8c4eee6a8514022264c019734aef500f895724c6a735168d0568a47528c4f924504aa95d1248a32a10888001bbc434da0e189b0290a91812bc54c63ad0d3b204da14c3130490d6ae8f110b74d26f046cc88402e064a84262193296d9148b2e46d1752cf6af14a624b52959284534c1119a299b423bbbacb11200c02a193dcd9b3d11c81b90cc6522b32c0d4a0d45e48b2da5cc08888444666e72d14ae6ac4a84aaaa0220ec850b526900496655036d2f97238f4d18346d2b9178ed3c22221999114c5dd1dab92c1aa192aa80883b2132d4ba5d9a1015b2c8d3c5409e4c0d634b3acc5639d010b2d54844468ace94556b1666ee4eee02a092d62e72124d4590547830b68728b038d8e6a330c8e7794454552bba21ac233c9e4e2cb5bddba4dd808829a11db505663db425593ce09ab2c0933b0c4a11cc2a11521244488d4aaa66488b0d46eeaeeee6ccccc0221344e8f0c448720a99073836a52307975836b172f4d167550431d1112223c29ccc2ddbb34cab4ca1d45008829a114bd065a15b24ab09cc3d5b0e2bb9c0a5529be465b5406666888cad4ca444c56569548d54471110022ef268b41007268116c41702f52eb62c922c4b92b70f5853502545b933248722b3932a46b55732277566601407b98171695c532608a58c9743aba4382ca468b17ac9b6ca8119ad555c8aad0d4d224a5ae6949c405828f08e6a4196159d08eee1e8509b05ea16072ef25d20e685104004254480010946436c322427868cb5487965b775508999016145232509340b908a289135a4c18bca6c62b7aca597b4aca82110c88d9999609deea615d5d5a8680601508c916e91809a5a04d32aee085e6686f2064e95ce6e68462111000cb52841368b5b10453333799aa2408257367a17070455396c2b469189b54253a866819c1246e86c86e93550d0d44eeeaaa444455098e220c13162a5587382b4f630a1868d7352f694cc518872578f0b540a90000a91661844c1b2a8099d95dba2548e3539c5b8483ab02d0924b1b2a14520d99489d444acd0aaa666890eeed24f28c746e2eb30a0280a506c4ecab746e8093433516d630f4643911632c5949344ab211199a1c2cad3d4d9211bbb2b300c843a920b8b29811cd9ae45c8d62154c35bb2b423dd545ce10280042524988a0ccd11d88e5695510999a5dd622a0d0044215d09f20c0964dd115a6862f2c4e6b2af065a26dcab16ea03724324646c63bb6a788550556a8011175202458897cb0686b04357baa283a2936c475a9c3949819989108cd65691d1ea261505661c05815c8c8d61e99c1158da7246ace06d529ca309066f2eb2605523726668a77764989b4044599560111342023489c5a5069670a3478b9cb8a726c8234ba57ab9a159949e0e6654ddd22114dd1245a2805410ca08d28699c1e62dd8552e9ae0a714ac68690acf25a6849246eae4cc55772f39536a66a8e28b3095850c200188e26318c4f90d676c2924ea7518b4d4a528f537189727543a39929b19332ccd5122c3ac4322008823b411c4a5bd02b233c5609dc92a58ad0e41cb95e4dd4c0ccc6e484b0b56a6f312ce0aac8f280223284064b0f4d6c0b2960e74d7938b08e475046e95115334135008e502a0b22c8115b8e39cc931c2c4b8e203dcb3198a9195c510a382cd28a3d3533ca052dcd089000a264888cd11d6a1a99e56e1455ed100581608cc95ed0098d310ac668e1d86b205e6eaa45d6261a58448006132aaa4c66acb2cee548c8888b50202e172a64683500aef96718304ad34f487785350284d2d6f2c24a06000a0500088a842002129441001094a2400084a4a4080084a9100021292a020021291112eaa608894da1d9dd4a60cccea406c19685f310c109c28e1650e2c99e986ae6056e6309c55b09a69034649b7a9683a7232275544401113265a840cb50260855b24b8797ca936b49a7c9386a732b941188d6eaccc9d21a9e0aa125cc05c3258462542e4f30decae25b29096e95d92a15958490cdee587996a83a563486757232255544401103269bc2850942946502b43a17b861ab35a817bc67a839c9a08889110ccee9eaea15cd65990d55940441611b16480a0108e0d1aa06de6c6691e5871ede1672de8e80282233a744cb37967436556ab2316660170829456b80a2c7437542916587b81a93a9b14ca6b39cc52a208889110cce2ea6dd0d6cf292090d55404415c99d69a80a1411670ca2245eeac711a60f19af269e5ce882222444333ab53988948768a54a277877011065c747a3602b7042b9382a81965b164ac5918c36ca59b5a619908d0d548e56ea2255d2ecd4445d991980640ca9e06181a70e94162caa6e1124f29e9309ec8595f2dcaa02532a3948444b558b85ac7b7266666757770110c24336770624a4a57469b18c5b1a95883129b9b6c8aac2aa12902002124444888666f4e70913327694486aaad322002ed0aeb52c24f3884a2765314d501969014d86d14b796f94c1111222599b3c24442bca2923ba8800b29d31bcd8934521389c941e5cd5862054db42bcd42e4b04444888666cb67292d2e6e8e486ee0220cb8eb0f406572c851674535713034c94396a6d2f14ab34244e448c92aa88cb306b4d0f64654b8e62222001468f26237848b48b88b0593670ccf7538d91714ed27165501111222199cacd3b52b435b922aa808852a41b2d819253a194195d0b3dcc8c238de354ac3cc5cc0aeaa6671693390e58470d6e72b490e02414a82275360b31870c08cb31448ece8744d684356cf2538288200212a2400084a520400425488001094666aa48c8b90ceb4e913336f4a94202c048a255326078d8ad20876f8710ca572e369504e31757053c2a1cb5bbbadb3d44aa1c413310088a9ba14605c5586054239b4e2d49452d9b14a3db11a4e490666884cc4af6f48d06cae8e8e2a02c0b242475160792090acf27910e42b522ed564917538ad2c199b312213a4bab2c3a4535320a80b84a909454181e4e353821d4d9c489355bada158a4adab4b0666aa48c8b56f136e926cc6eaa8c202e049624753006c98b0c0934e7396d84b123590e56334b134000088b214ca5a2a8ab6140a1a843039cd532193ab8604dd0bcb2c82c4210d631dac1121b45dc0ce0666cc4884c9090caf4736f6c82b475202e12a8250b1407780ce668b72b9562c530e8b65035393453c249d4d18c94e6eab322496de1120896299dc44001c98d225c69c7312ad87126e1968d62a6d88e4d4ade6e92a033344476248354255768948157770160524123ca70365043969872b6aa14b989a18b8a75295b981040cc0842cc8a231844d4c855d259e6eb1486015e690f1cc850a1e561a86d08d96e8325915a02683334442224577bab983979455573801108526265a8034a042332b4a91b87817c19566598ba97c9a20500084a492466670e8a8e4534f4894b8cd3222af3078982001046ac2d8516648712c43357394af0d68f758a94eb7972d54333122219d1a9ac2cbd23228ab39b00c85118942c3032025d1ce3adcbcc0d258994b92b3c5e514d08887594c4446c8e8aaa6f20cee035202b072d704e320e84b4cb8138c66c350f7943304966f296b3819b9b13223211ab3c41552bbb3aa49c80c02ba090e54d01a40345259cdaa435cd91b4e0d492bade4f08884cc466cab08f76d0e9588c2b333202e12a4246b12188b74c6e7792a7962f4d0e55054308d1593c19080028caba1224a9196381243588c31d5c80cba440d184503929bbda631606131ca8a32dd2cdce0886cc644eb54eb98cf336cc2a9169002e08a4264b17409380c4e5972b1702e752e6306ad79134d38249249110a14a0a221ecd8ce69d1550cd4e1b3044001a609ceb2c5520d86d245661b2ad972a964adcaa5f0c9d2a022228a5334346985837b60899065011153c77294506249a9320a8b5c46ba8cb64375c67b837a981ca4910d4ccd8959552e5c999a15e004421ca50daa02c8d6917169c5e0a05b1e486acda126e6d268522248973464853388a5b626667770110a392546c7a024804b279b8513acb17916c89a6b533ac9a04440014b1715d01e5aec500d06588a0d69a709e9224ac6020059405cd25ad4b0d5d288e59d2e5a7022100041096b35cc53b52033821587aab401943876320c1083438b75a96657b56921946b22949811200144a000083752216c8553172a20aa2b5449691ac331ab5847025460c4b2a67176898b7353821b57609a0444289cc882218cc1c98588d26d01855425a291c48d61cc49e1aa5ea2ad4ca54059ece30448006120222594eaa4d606642a2a2aa8e7293104146d4a8f28c2a64d67697420f172f120cef4a4600c3302503000502800445421001094a2080084a5120004252520400425488001094cef2ab13788cceea46a6885104710032064c29142c6e0f86eac8a514d3671394944b3628575996b3c2353c44532c239aa99214c1cb480b81930a948c05badc4951cb23ae1a532363dc0a1cd2e15ca10690ab4ad285044a68eeecccc4022284c600d36e4f520ae9192b47750930f94a7316c86a572843bcad24ac43bb12321993a92a0088212b19a45d3cbda0539e10ac4d58ca30b4532949db614a1536a69420ac4cca864442222f4ccf0b1412788c056e62e4ea4394d281072b5760a8328c61725301c1acd54b2aa1224abbb3330b291b980a01958bc31cd9aa0593c9563ae4d0aa0c3b155365cc5244e08884b2d3066914d24aaa0c22ca145402eec48266348a0086b69654f192b90cf14572f3024d5917382652aac2929a11a4b33c448c431b32b00a01928b943045da1b4aa5354dd0cb9e3928a65164bc61bcf06768b3334d446a6aee8d1135108a62e02c0e930451892aa6ce1275596d282a46ec37197438516cf3c28820021228351522a8d6b50f2938d8546724eeee4207012b67966e32e43121578cae891944d8a30c96a68c4b354849532a999b311359bc54c9bc222200883c12a12c21e04b19a9430de5b8b4d0cc15425bcb5bca0f32484f9509944d76d08f22e6c4364a2aa0740b92770c4af4135625308f922c7164298c68b8c90f94b4840a00109ab7c328c89796b96424b80666304443055a30111a37b426453560a643789c75982bac7b829c29ac7585aa81315bccc955354394b9d266654c19aaaaa3400b842309961a84e45d4caddbd2318bc58a5bb12b091a54253089000c268e2226549a1991e5d591014044558dc8c9901e58152029688f266ad50f2cc9ead21ee28 []
private def s2 : State := ⟨[2120,2084,1792,6146,225,31],(readVec13 [0xa00ca0248122090848224092018c04502241110884441220309084442120a104481840a1900c10600aa01420a014c02441202890,0x228111088443021410885202881420a084a024412108c04502220c806203081820a80510284130094048a901440a105042811404,0x2481220908482]),(selectMasks 0x1ecfdd73fef57c1f8f80 initialPairs)⟩
private def t2 := readTree 122 0x400d280401a40402115030001028001030005028005028002a5288200088200222a2400084d08000508001488001d01000501001481001c80401c8800048800144800248100048100144100244040244800079a359226cc8845543239c97a875801114324706206089c25a9c3b8ba796ba24757396cb548b6aa5873a224100062100122080122020110aa20001920003a04001904003902003900803920001728446a52970002e6c55914d98a2090dc180eac84105edb0569200ea1e595ce296519cd6516f065811107b2900017124546883537025a6b9210646ab4a01853948752389a479c3770c5188242000e41000e40800e40200d0800210a18a215c4e49842833a554891c3b5a82330284a2bd5b98e545938cc091c2c884e248110100825482000894a88000648000e44000e81000641000e40200e480005cc422aa191d1d33942adcb4c5c8088a19103583ac5042bd51ae3d4a343125e3c9b6214bdb22be1cd122000721000720800720100685954e0d089dd1958d25e15d40600d084aa45ad5cce409a9d2a16e5a2e9632586dd2a515cca48a0400190400390080332440220861188665076e42242b394e940d2c2b64a6a26ea308f784e60d1512d40528d060f6928480401895946687223352546b7378960627011154248ab7a043b96203208b7ac34596a9c8a897ab6563b29a148100048100111542000142000522000740400140400520400722000122000506211550c8e5a5ea1d62cd6489aa804450c901881ea243168a4d6ae9e259892df1e58f2d2315ad5ce78a0400190400390200332222000a85998f7128a69020e20d4950a4470ed8c217202cc34a86f2e85300a768e452a70e12b30499bba42b25c94553d3aaa9949d2d48088a1923503b01abe382bad05e49b444a1359455a5cc132d9d00941400009492222554888c39ca9579b6642b17737829441100073467a4158128725a685aac92b39bc5b3c9a867b34cc2b63ae2220012208012202010ca344cb9111421a5b22abcb2dab8088229992e3cd8312ca12d50dbb450b24598d63b1c54a11d44c11040091010084595ed48c910ddd96322e99192509c05418eac520a48192f2de721cd6246b26570e28850da8dead67088080412ea64c846444672aacd0f350c5000e0222ea969180c12e4d4c6e0b584f30d487930b6739690737453c248000884c6dac1d4115892e3080950e6b294c5c65ce0202e5896ce72d41d21b152904d9c509e1920a7890800390200322aaa8f2c4d0f24686accb0a022070484716b20ac6ecd30e62a9436f3350285294f64995184810018911032040438b72bcb1471313654a8927209650619ba3b64237189548a52397401587a18c90154de492a51cad9ddcda1556580440d08921b2a6965c255a997104de2cc584b28d22ca56324848445a426401d05088aeb18690298a5630cc1dcd16ca05440896c056e30b251aa1e51a51ce99a5f027857399449435878646275577050111342263a0cb985069a046587a9c98ab6524c2873ba5b292240200e202011202014cb1aa91ac4a144cc3138088b122193cb00632caa405ac55959d3a49b9c355ba9d3a4209dce8d6220a94c9559d9d855a4e45c5102a40098a6eb05e16d6206614d2b11af250ecc9a82ecf1ca78a74646255373426665a5201540178982329156c4b056970b07a643b8a1c93ab74318a23cb92140c00040a00040c00140a00140a000a9510400110400445448000448001114a4080024080088aa10000a10002910003a02000a02002902003900803910000910002928dd15e6ea999620ddca291ace6005c0d09606f0831aaa631a9e4ee99504e62d51c6e499450ca4927087895962434856a7664201a0432534c2970846b96286a3b14855271a91738951b5763c8c281000641000e40800e40200d0a99a213b954bb4c3432aa9a21a00883193ac52481d33a32ba6589d45c90ae50c94595d3c4931cc120100625110ccc88a21191d4caa2da0d50c998046595d29a81c120b00aec9c14522a66c4f2a055deea59614e805404001404004455080005080011166485b89a2346967b5774252333011024568c7aab62703626a73981ba459b18c4138a5bc947529a12a1996de29d4e658cd091d9c05810c950a72252cc1a925ec4e6155c5b2069c966c86168e4088797abb3682259677466432301704325456a198b709268a93a7c98564125c38ca164a5b29219d956a1214cd109dc9691a1f32f33212e05805418ca4f062a58e8151a1ecf066a92496ca46de2892de5c9ab04a4100044a2925447765778338568859a463433337201502647138bca278243b079a61825c9a54cb9a6cc19ba68b4a6281000641000e40200ccaaaa22191451bbb21ab4cbac80883194124d2bad2023a94b18dd45bc0b50dcc44d1b39b148120100624ccd88911116d1e69a4dcca0c91c0581d49145e4f0e240aead1b29a461699ca12a46ad5e214a5844433322232a82687588464756326601196572a460c043873b0b2035184a99a1bc782597ac96559c128280001292226554883a3962977793643a177378294811000b84267a8c51237c52b81abc93a29bc543a8c6679b45ab5aa0d972eb14888ccd99eacae1ee095540451d50d1a0940189e8c1a5f28608c62646329166f1e2a5e68535478b8444222738a976600694c65011153642302b07542a425b30c79aa9b8638ab78a69bc8959c0ccd16187110da8dea52e14c9dd495480025c4d05e96d8d1c94705ca58e12a72a322da29a6d62e67066418a59c15b3b8739a656339aa82b02708351143ca42069887aa36b8c772bab154792134655969c1dce8d62eca94c9559d9d85660e05c5102a4080a5a1e85ed6d6206594d2b0932924f0c9a42ef1a68 []
private def s1 : State := ⟨[2084,1792,6146,225,31],(readVec13 [0x8904442211104880c24211108482841220890308143201880c106043005500a4050828214029804a0244121090144822210a0848,0x122090846022811106403101840c105402901440a104c0250122a405102841410a04501280328092048824212089024806301140,0x4902441210904450224111088443021410885202881420a084a0248]),(selectMasks 0x1ecffd73fffd7c1f8f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1792,6146,225,31],(readVec13 [0x8144091900c406103041810c04600aa01480a205082821408a014c02501240910484241120289044422110a084842220c1050824,0x9804a0248122a405102841410a045012803280920488242120890248063011408904442211104880c2421110848284122089030,0x2481220908482228112088844221810a08484221480a20508282128092048824211808a04482220c806203081820a80520288142]),(selectMasks 0x1ecffdf3fffdfe1f8f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := []) dictProof t8 s8 (by decide +kernel) (knownNil 7 0)
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := []) dictProof t7 s7 (by decide +kernel) (knownNil 7 0)
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 7 0)
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := [s6,s7]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownCons h7 (knownNil 7 0)))
  clear h6 h7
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
end SupportCertW13_H221c

open SupportCertW13_H221c in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H221c : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H221c.solveLeaf _ initialCheck_H221c SupportCertW13_H221c.v0 L hsize hlin hL3 hhas
