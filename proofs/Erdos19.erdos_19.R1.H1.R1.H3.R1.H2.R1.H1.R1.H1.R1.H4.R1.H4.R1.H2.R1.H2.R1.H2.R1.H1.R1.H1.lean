import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1` (`n = 13`, 1x5+1x4+3hit4+uniq+no0).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222a1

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

end E19MaskW13_H222a1

namespace SupportCertW13_H222a1
open E19MaskW13_H222a1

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 800 then 38 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 800) :
    rank a < rank 800 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt
def startOK (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  (s.fixed == [800, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 800) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 800 ||
        (a &&& 31) == 0 || (a &&& 1) != 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 800 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 800 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧ (∀ s ∈ L, s.card = 3 → s ≠ t → (s ∩ b₁).Nonempty) ∧ (∀ s ∈ L, s.card = 3 → Disjoint s (b₁ ∩ b₂)) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, hb₁5, hb₂4, ht3, hb12, hdt1, ht2, honly1, hno0, hother3⟩ := hhas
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
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, hg 0, hg 1]; decide
  have hf1 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, hg 0, hg 2, hg 3]; decide
  have hf2 : label g t = 800 := by change encode (t.map g.toEmbedding) = 800; rw [ht_S, map_union, hg 2, hg 4]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 800 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t, mem_filter.mpr ⟨htL, by omega⟩, hf2⟩, rfl⟩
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
  have hm2 : 800 ∈ big := by
    have hr : rank 800 ∈ big.image rank := by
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
        by_cases h2 : a = 800
        · exact h2 ▸ ha
        · have := maxRank_2 a (hbig_bnd a ha).1 h0 h1 h2; omega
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

  obtain ⟨B2, hB2J, hB2_eq⟩ := mem_image.mp hm2
  have hB2_3 : B2.card = 3 := by have hc : count 800 = 3 := (by decide); have := congrArg count hB2_eq; simpa [label, count_encode, hc] using this
  have hB2_is_t : B2 = t := by
    by_contra hne
    have hhit := honly1 B2 (mem_filter.mp hB2J).1 hB2_3 hne
    have hdisj := disjoint_of_and_zero (e := e) (A := B2) (B := b₁) (by rw [hB2_eq, ← hB0_is_b1, hB0_eq]; decide)
    exact (not_disjoint_iff_nonempty_inter.mpr hhit) hdisj

  have hno_bit0 : ∀ A ∈ L, A.card = 3 → (label e A &&& 1) = 0 := by
    intro A hAL hA3
    by_contra hne
    have htA : (label e A).testBit 0 = true := by
      by_contra hf
      have hbf : (label e A).testBit 0 = false := Bool.eq_false_iff.mpr hf
      apply hne; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k = 0
      · subst hk; rw [Nat.testBit_and, hbf]; simp
      · have h1f : (1 : Nat).testBit k = false := Nat.testBit_lt_two_pow (by
          have : 1 ≤ k := by omega
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) this)
        rw [Nat.testBit_and, h1f]; simp
    have hmA : (⟨0, by decide⟩ : Fin 13) ∈ A.map e.toEmbedding := (testBit_encode _ _).mp htA
    have hm1 : (⟨0, by decide⟩ : Fin 13) ∈ b₁.map e.toEmbedding := by
      apply (testBit_encode _ _).mp; rw [← hB0_is_b1]; change (label e B0).testBit 0 = true; rw [hB0_eq]; decide
    have hm2 : (⟨0, by decide⟩ : Fin 13) ∈ b₂.map e.toEmbedding := by
      apply (testBit_encode _ _).mp; rw [← hB1_is_b2]; change (label e B1).testBit 0 = true; rw [hB1_eq]; decide
    obtain ⟨xA, hxA, hgxA⟩ := mem_map.mp hmA
    obtain ⟨x1, hx1, hgx1⟩ := mem_map.mp hm1
    obtain ⟨x2, hx2, hgx2⟩ := mem_map.mp hm2
    have hA1 : xA = x1 := e.injective (hgxA.trans hgx1.symm)
    have hA2 : xA = x2 := e.injective (hgxA.trans hgx2.symm)
    exact disjoint_left.mp (hno0 A hAL hA3) hxA (mem_inter.mpr ⟨hA1 ▸ hx1, hA2 ▸ hx2⟩)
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
        by_cases h2 : a = 800
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          refine Or.inr ?_
          obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
          have ha3 := hother_3 a ha h0 h1
          obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
          have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
          have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
          have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
          have hc2 : compatible 800 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
          have h := hcover (label e A) ha_lt
          simp only [ne_eq, strip_zero] at h
          rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
          · omega
          · exact (h (by omega)).elim
          · exact (h0 h).elim
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (bit_hit_of_nonempty (hB0_is_b1 ▸ hB0_eq) (by rw [inter_comm]; exact honly1 A (mem_filter.mp hAJ).1 hA3 (fun heq => h2 (heq ▸ hB2_is_t ▸ hB2_eq))) h).elim
          · exact (h (hno_bit0 A (mem_filter.mp hAJ).1 hA3)).elim
          · rw [hc0] at h; exact Bool.noConfusion h
          · rw [hc1] at h; exact Bool.noConfusion h
          · rw [hc2] at h; exact Bool.noConfusion h
          · exact h
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha; obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i, j, hij, hij'⟩ := (pair_mask_iff _).mp sizeA
    have hc0 : compatible 31 (label e A) = true := M.bs _ hm0 _ ha
    have hc1 : compatible 225 (label e A) = true := M.bs _ hm1 _ ha
    have hc2 : compatible 800 (label e A) = true := M.bs _ hm2 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc2
    rw [hij'] at hc0 hc1 hc2
    rcases hp with ((h | h) | h) | h
    · rw [hc0] at h; exact Bool.noConfusion h
    · rw [hc1] at h; exact Bool.noConfusion h
    · rw [hc2] at h; exact Bool.noConfusion h
    · change encode _ ∈ s.pairs; rw [hij']; exact h
  have hfixed_in : ∀ a ∈ s.fixed, a ∈ M.big := by
    rw [hfix]; intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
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

end SupportCertW13_H222a1

namespace SupportCertW13_H222a1
open SupportCertW13_H222a1.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcab9867532410cab9867524310cab8976532410cab8976524310cab9876532410cab9876524310cba9876542310cba9876542310bca9876534120bca9876534120cba8976534210cba8976534210cba9867534210cba9867534210bca9867543120bca9867543120cba9876534210cba9876534210cab8976542310cab8976542310cab9867542310cab9867542310bca8976543120bca8976543120bca9876543120bca9876543120cab9876542310cab9876542310cba8976543210cba8976543210cba9867543210cba9867543210,0xcab9867513240cab9867513240cab9876532140cab9876514320bca8967542310bca8967542310bca9867542310bca9867542310cab9876514320cab9876532140cab9867543120cab9867543120cab9876534120cab9876534120bca9876543210bca9876543210cba9876543120cba9876543120cba8976542310cba8976542310cab9867543210cab9867543210cba9867542310cba9867542310cab9867523410cab9867523410cab9867524310cab9867532410cab9876524310cab9876532410cab8967532410cab8967524310,0xcab8967532140cab8967514320cab9876521340cab9876512430cab9867532140cab9867514320cab8976523140cab8976513420cab8976532140cab8976514320cab8967541230cab8967541230cab8967524130cab8967531420cab8967542130cab8967541320cab9867524130cab9867531420cab8976524130cab8976531420cab8976542130cab8976541320cab9876524130cab9876531420cab9867541320cab9867542130cab9867541230cab9867541230cab9867542130cab9867541320cab9876542130cab9876541320,0xbca8976542310bca8976542310cba9867543120cba9867543120bca9876542310bca9876542310bca9867543210bca9867543210cab8976521430cab8976521430cab9867521430cab9867521430bca9876534210bca9876534210cab9876521430cab9876521430bac9876521430acb9876521430abc9867541230abc9867541230bac9867542130acb9867541320bac9876542130acb9876541320bac9876532140acb9876514320cab8967531240cab8967514230cab9867531240cab9867514230cab8967523140cab8967513420,0xcba8976543120cba8976543120cab8967543120cab8967543120acb9867541320bac9867542130]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s8 : State := ⟨[1092,1058,800,225,31],(readVec13 [0x842420a0a104882140c20510245082821408a024882421208902448222110888242821210848304142090c206082881420920488,0x1480a2050828212809204841900c406103041500a4050a421208902480a221108882440a121088]),(selectMasks 0x3fefed83fffdba6f0f80 initialPairs)⟩
private def t8 := readTree 659 0x112200389451000250800250800e6524140071292120038949222003894940a003a0a00c20900c244000a42000a41000a40800a42003c1888001884001882001881001884007484018482018481018844007444018442018441018824007424018421018f38172aae8888222465017234c874af058858a29300e72d74ce6115362b0f6c072caea8c2120241000a4080091633457489b5611114432222a93b97601258a5630c9412703ba270c0b976c8539c85b47ba9c63846ac842b7ac12040044a481018844007444018442018441018824007424018421018814007414018412018504007c266a6445488aea2222d0020c646082cf6241269304a8ed3714e990b538cf74b70f95316b44872c24080c22400c22200c22100c22080c21400c21200c21080c20c00c20a00c20900c59861478754ba33322030851576032230ab17127a94561a98478ab491b69249b526a84968c12844007444018442018441018824007424018421018814007414018412018504007b2f354d27022ca4444666040c96cf24906406b42206b42b42f30c88f734d192b6f910a8f706292c22400c22200c22100c22080c21400c21200c21080c20c00c20a00c20900c5129944644332651770103221ba88775370940643c41592a67896b8526a38b55ac843cb98c211001d11006110806110406209001d09006108406205001d0500610480628b112a2a2c198c423b0081909d2c43951c81403a9da894b2543bb0cdaa5365a4dbb62354c7092442018441018428018424018421018418018414018412018488001482001481001b32a92f70ef08c66664444204302c8f265840a260e06e956ca93174f3714b914d6a8a3728d6ed473422100c22080c21400c21200c21080c20c00c20a00c20900c241000a40800d17547835699711142230107421a08162233b9a60c9b5c678244587a393ab568b3645549b89012040044a442018441018428018424018421018418018414018412018830cd0af2b2ce444466620570290ed44206426c0068d20ac91374f0f34a378e69342af4b2692422100c22080c21400c21200c21080c20c00c20a00c20900c41583934887122355301636214895205a07894038a771c625147ba9cb546a974bb38a28812994e66d8c4444954ccc91ca9a28041609027060944c1ad2d6a8c9e9271aed9e0e5a6b1d1f22614ede904910406209001d09006108406205001d05006104806122000521000520400521001eca84400712ac90446668ec22228b5402106478a2f742500a6124cd52d508f64b0956cf37388f7928a48c71303a9b32293c9a2088808429933820c8c1b3d02364d2cd1924328d3d9c5b15b94ad51245c60902002251a9dd6219884449cd58c90ca2100412494284661ed42a121da18b0d066eacb1a8f0d14ed65f24d6ea8859b58bac97000044433322276a591014c761580274031422463a37c65ba986ab97c85b3829b8a8b2a5a412824007424018421018814007414018412018488001484001482001484007a2942200389649757177454222233690208338472b132c05971074a559a61c8bb168a459c4a6819cb676938981d4d9914a20d104440409cc968106465a1ec29a2d2194c9269c68d15a0a94e6dd5c8e3230567775432243419101054325024181a796bb0727469a2358bc813945a6b838a69a739c8c12080044a42801842401842101841801841401841201862f54ead0d242222666444160e8a8ca225674408c06a31296cf314af3870d6f0b39524d3046f2841200521200c21080c40a00520a00c20900c31b814a685222111333020397965412a12309a03178a7cb5846854a7b47685a456985348a115d0ea559e04444d10ea0888ee10c04965a959c22d0681e4ae8300f291ad5ee60dd71a189272e1c8e729849249084061060061050061048061220005208005204005ca2368285565a1111832224444070636a9215424b401c50b1b13782abc9ca379859786a738ca9685a9a022100062080062040052200e52080e52040e51200e51080e51040e64a2122b3342809b21943dc85210d482330022c5c9b8943aca8953c1b8c5ab51bdc00842030830030828030824030904002902002c511d694de18c4455509888c040d086e986496ca810c29a54d725d9a62ade0da5e91d7225d22ca6048100112b768a93513622228864445476f2e024af0cac415282461714c1816f0b2d86f86b4d31887298f70878f4851c1b4bbbc0a08aa192112baa1d280942134488ab861481bd05d82a1d45b4a2d8e31dc4b53cae31965520921080c20c00c20a00c20900c241000a40800b135c8b8b90922221111000341a3a7654c210126023434c70b98705ab6589935b766879a58a5939810840610600610500610480612040054c189354c300001999110a05d2ba8b2105498139a0a639d5944b4b42d0dbb42c0bcb448a948136d0d2b422228cc666849128020aea50e16264c2756e5076c8cb56709452f348b054c92b26f73024842030830030828030824030910002902002c5252eb2d0cb0e6666444402560a08ed064253406e228722ac93156f1348cb618c950ead46f812432bba2919a208880812a1943b2108bc83503b2dcac1925d1de3dd433549ac54a45c20ca6e8a50688222020cac64b049222e60d20f168f146492b2e54a756c43588d49170822081c895558434766135130102342207a674598a054a6b5163b79812a9749c8138769965b28610840610600610500610480612040054a533abbd0888a212a91809a311b3828c920ac839a840543a4949d45b5c6295b4c5323dac709348a72e22224884ce464d080208d0b614e26482e1716af345308c74ac6eb3719466d52a53193012ac4399a313b388889431a9c34dac0081392049bd88e55829ac2639b5cabe54355ca342154d634a529cd409222003894a05001d05006104806122000521000520800521001dca8240071306d0a892c96e222244454aaa02166cf08344438a41080952a78cb752ed746f31892f0d5926f66f8b401a3bc5a4129b33889aa80841a1050b2c8e32b03dc2e52160bcd33adca1dc94524d19419654909040022552e9520dec44451108888ceaddc048ea195880e104b028cd83029e56e31ad525e1e6f196715e11e6a8845cc4567b89111134422223a3b843012576a56207941280c6ab0c03ba45987b38597c6863498ba793aca6291da16215c95544444cd910a9d926804108c826146c6ccc1e131ed4a5d96ae2b21a4df12a59a4ae1d4d2a0a75972892832221111444353ab672801076a309b21415c4056594bc368a2cb5a9378bc678a46cb9842b3a810480804a4120211292490480612200052080052040050a4911b54cca232538888c19113aaa84039b5cd0a292da80920148e1c3653add41be5a4bc3541d65b3095cd204888b2aeab502224446660214ec920a26c4286108a4a6b42f6471972f5914d36f730d8c85192c1293534a222c23b0889998082cb140158989e18412253e23b42ce58e52adbb544d313c52a4dcb0a666892f286f0c26c2444024ecab487180114416724998e38a6d56c34f1228f790d2952e56b2c442000c41000c40800a4401ca4101ca4081ca2401ca2101ca2081ca1401ca09019d95abb769444411123280501a98045a3c62b44271b6598a37a89698371673960564510881048061208005204004ca495555ad0cce104445d991288c041ca4941870d8522d4cc296321a5e9e8a1ae926df2ea24924d1ea70744255556811174393010763220851ba713a045453b64879a96c8a83b92492a68562c98c1c9115595604451cce4040d9c882146e9c4e811514ed921e6924a9a2a0f24866e14c9a630482039481039448039442039441039428039412033728884e66a6510c2ae02124427566b30e810e8720714ecb82d2b50a2d2e8f744c48b57102408008948240302592ede2a5d663044451988888ccd0041d14dc206498480edcd94ad295e5ae2a52f22329a529631498ea9041201812d52cee8b30aaa82224444666c02508e71214a22c5786064136cb8f4952d69119528ceb36e857534235b345a666771111235244728629801053a40b7169314c03669a7925c89a4b825b9c527ab87c8ba3428a610480604cbcd3adc2b42330889111199a0083a2a1b80b40910349992cda62d3db454bc25cd2b40d62b1964d1024074824030904002902002510074508074c64cd6a2295df04444c8891d0d98041d0c82605c886d00d9ad5d4dad26ad72269d5ab22a616f218d2680412018488001481001288022284022529dda31929525551104444ccc888049cd4a0110044d8f1ec9e8255aad2631af22a6e5daa5962de88f280821022824022428039412033428d0acae4468866e222020c4ea52966422ca068540a8314f26b4d370d308e7175308f751840901c20900c241000a4080094401c14201c124011209010c150420702528420388410382244446a88c90aeef42222020c92c846f622530e04807773586b0b8d174750d2b512e6acae95284aa3a1abb4088800101361ad32b8d002510c1918cba4db4243b2c85c89ca43d409b6440666095312aaaad282c26e841650b52e76e27020b0c1148f4cf25080d964c8546a84110292abc13a2b220a89998081b321582a4d89c9852a65bb3d44940ba94c9453db8e35411b4709212003894911001c4a491000290800290200290800e8540a003894a09001c4a444458a33335626966811122201097830b61214a206434932c8a17c95bb5c9678aab955ca78b723cba211509a0ccc91c585520041148a4f04ea2c6010c2a1ed5a325ca9c49916629f196e8f11e5a40233549244473000a932661017255c140a6a0b618346974b354c2868076929b8782c35a793859618895a9251215920444ccc0419d4824a30468ce00910d5d66989e2d1ae9e722e5a86f168d1ee584240341291100d44aa112a488cb943199a22c581820a93c91b421ddd01085c954b2e43de1a43533ce0c52bb6228d4c110400310200251006e50806e49006c88806ac5090d5549cd100408d4c915e986ea026914150db261c66189c6dda61c4d9892720048100112492cab6eef1222228b466668448e4020ad0c116347626a0ce4ea729385174cf29194b395491396c68e54c250400712a888f52ccd06222284e646684c84020eb8a12c279627408cd7510854b96f253706f8af7534512a84d34844bc551b22888bbbaa2a9111a0083194b04a0ab8ad81313dad9e5c2534a541ce525cc1bd31be14d09100029020025100465080468524924674a186c8ab3333222211020574576a3922191073035ba56b48a9784b7a1b856481c969b1c498195ddd14a0cd0c444041508ca69cc485a429c15ce16e1892a6d92269e2d52719a0eea20b64979a458222111003109457a4382c1132053a096816b9276085b4967856a84772a5b8c1d9488cce9044589d11404195c8c2cc669e05018d89219632dea5d16aaca26a316f108e638366477754635511134010438220765a113840679c6965a8294ba97b83b29a1ba58429c8c10900cc4aaab333a39aca39888b1a008211914c2b8d0db302b83b2a0cc51a1dd43d4249d14c5ab3e14908480682598c911249d549cc44554c8041cc9d92d5ec45a941a025160e69d32ca4e3226a6b2c9aa11725048800148400148400728401a42a05001c4a508800f04803504203504800e8544080d09511000310800310400310200310800ea511194cccd95c04109894e085d2ac190e00f2e5d686189a4609d6aa61471e5ceae6108820018810012268932a6a48e02d0e642852e02e00c9157296a29646d4a74f05314acb666ca52fc293999ac4220b3008392a1640b425d183c031a4d3b0cac12cd90d3e259ccab91d342104203424d9d60d5525510444c04158c89e852486a0119422f21a550dc90c5e266c9db24ed5e9a2875622333b411167245b010457230931bc281406362486589c7baa96875cbb4a8a5c42398e10900d04cbe499c2b41511108899820832c052a51308c9993a021933e4c55a8845ab4d3b45d3b942e490910002902002508036510036488036488034c524cccd4e6f54aa866422228aa48020708552a7822d6b00d414b08e5707396912f4f25656e938c6eb93c11b34a1c2292208892a808411b9850a65893ac832435b41cabdd4354994bd428e53b22dc71028066251998dd1e49a1554444e0c04251c89acd6c4568c15a40d85e2d16629ed288e129e0add0a7248a57563343687444111222670108562389341b1522905309a5c7a8b69184cc7b8ab3967b742c96122000521000521001ca2006511001c9200658aa2ad31a3be2b9998888b133243900844a10299c08d33482bc365bd9541a493d4aa5e55944e5d62a14d20924924924924333556957b61111344222237837b4cc0125985630ca4128037a250c036749cb879b64ab785a68a9cb69b27ab012200612080612040611200611100611080611040610a006109006108406106006105006104806349221991aa233b80819089a5bacbc0521831a590acb413d14d32c2c4d5b52bc623c3430e90b78b6d4222288444466734ecd202512f0ac20c68460966561812af4c957930af50b8772b4cf085474c2433695859a811113422223673694b01254765810bc420b357290c73864c7ab6958c49ac8b369a8ac27ba612040611200611100611080611040610a0061090061084061060061050061048062c9a211193b33ba008218a8c933aa03c212813590c4b51bac1cad365341dcc523c4c1066664aab08222335244490cf0a4880208ece76229344186a14a6ed31456c99134f96b6d912d1538a6e54c256b03702f9800008886664455316f4c0c34b22d805280649448796b4e30a73178e90eb224b516f2e69854c3b5cbdcb30888d42222aa9113900a5419ab388d0022b1284b145645a3cdbc5359d4c15bc99a12e4e0f682e97000008866644550f30a0c334ce2a00468654a46b16b4e336712e2c8f503652914c91853428a459b7965627721113334486b58cca401072820a12c31b30494793c36ab8c759b1ca56a4b889b65a95462ac05dc672a6c000110888ccd6a22991855ed459008d0b140da4ac162472ade920a32864e7229e42ce704a1932515d5c4445198ccc8892a21500414e081f068984c1a49b2ecd1e616e9a96f25e1ea66d1ea1650ca9888a996781111a2432432436230105745678113ba90870a9569425bca3c26b7b43224a8c6583799a24cd161dc4444e1514888d2914049ce4aa4045da1602c9a02c0e291e6d92d5aa2b115af25cca966849245845aa6791111555339228644401273827b5096513c8020a9436894ca7bab57699a76bc8b3cc6234a210a00610900610840610600610500610480618bac53ab21110889a201029934ab01209a50c85d23c1a4c33ad5c09d3b42cc9dbc0bdd450850030848030842030830030828030824030c5d6e1205a4444888d100a95cd8d5904881242006261ce6ad9d51cb16a6d45a91ce6059230448a9a8b333322765764765cc03091516ab33c72904a08ab82785b216b129a57b9844675156249a072471ee8c000110ccc88962a2d8186d55c5802c90e2489922cd62472e9e2b1e52950a68ddc90c670492563944aa8811113432222557948795010697608a172312405a5429274b9c8b386ca45c63bac98b76b3aca80d159e21c44450c888955265d4040d19a42044acca80e160a6d2696decdd2a2a16dd9f1ad90a6a684b5276e6cc2223450848b14a4ee602869250cf42e4028157219614d0eb2a6ec52c7910b6d346918b3c24b2aa2bb8b999292233310081b941885339419033a2b33c8d5a2de540d4c2a65c4c229cc80d44f6f122222ac6a8686a8ca90020ea452f2029942164f0f374a918c686b4d0c7646d719456729382aacb41b1991888b21243214458082b914bc81c08d85abc4ad1b264c3a0bd6592561cda532b1da4e09249969066c62b00000ccc8889152a62ee5c1c61185d42c8c09cd854cac92722ac56964e529719a932260e71aa893796688a711112425642425a520103568378114b960a9806bb62c75ab345a37ac784a25c73928c9e125a5216284445908888ce611180416cd5c1c470988c260dcaca6e13169e2b192965cea2d9610ee704b29151076222348c6ecab26966a024ed2841182e142f4a0b57316906ec6d74956b38d278844c78f3c33c4c398888ab199a922328082a13920508a9c9825159a42b4e53c32cb4943d5c4b39c55c8136b158f920000444666a8b352a96202c74ec2e4188406370c5346a973950f2c856ea890b6f514a6d402b42bcd44088892a9999213ca43d0081b2490408e4ab1834a1c5a9262bdd33d644d953a53de3195e500924a976a90f56222288844446756cc86c02470aeae41148252166721814d2b718f7498d0d872eb394d168f9505141319bb0a88c4222392929d1808338a13528e242049584d1c13dd29b4ac9b43dc2d4de3e593a4e099e959e4c4445198ccd092a590040a15c81e450d84c22494ecd2a62daa1925e6ca9d62ad5692ca68a43729a0000441113397a95062986872500b141b45351b59672a179a624ac238397614839013ddaad24308889aa9131a1d424d0082391184b0c1a8905c22cd29dc253b4db43c4d263363cbe295cf0b70a48f022226a4446874ca0208ecc72102294a416e93564752a8d0f4e50c74b3970f06c52444de623a0888d4a991b151494a009a5b52bc18b2809e03b645855b9244a94251bcd632d932613dce09248688aaacb466222d174444508d87110a2602572ee0a8301785708084a731972d593476c6ceb94c334f8f45896020a01920a0189165b6944287171156633322a44a013531780c21a06b375225404596a48867c9bbc92a987bc9342c9c10500610480610480c10480bd0480b54aa22c9b43b8b8892a999a32008310c10520d4299824a59bd94adb53acdb163b454cdd4431924b082805c48803e49005a6520eeada5da04444d0c888955d0e680419d610230588c49422568a6e5d931f28d2ceb16a6f1e188d6e8841401841201841202c41202b41201e24801e24401e72ab12e6667022224aa48ec480204ced5126394a2e16a6073448f59084d571724918c97268b6d2c24924927cc45668695b11114432222a93b77a01258735640894120bc9a260cb937c8569b547ba6393c4ba78623aa810480604c2cd3c3d4a9110888000199b208135c322c9089811aa18215b63d4c5ad633c29bcd4d5abd05b4c0714c70aaf422226644448894cec02512c70ae2188641948856194a72cf316ed6f8a972d4eb085373c25d9b3acb4288889a11111cd1c218093a533ab084621505cd13061daa63c54bae4562dc9b42be14dd00aeaa888c782222e85292e66e86c020c50a40a23535300ac728b6f7478512cf568ed2719175086573c643dd3cd0c0000111222199d3c3cdb028ab928b601a1021319b5a5d448e248dd3d4489adbc54c2196510942cc5353cb800022219991135448de41b230b801da1192092885362c5d4bcd2e5ba92d4be343a11cf08240306100544695eede640000cc88844650114a8d9d500098ca07050e2a728d5a255ae145a1e6e9e4f063841201830802222b06ad774000066444222c804a4e74ca8008264c6231294d30b974f350d6f03172ee278b1c20900c209014a09014209013a09010a985587ba195000033322211164342a68645b0133224501025b6c78ba95ac978961b79a7b750989809200889200848aaab4b41399119088a21a3c31a3148082d3458489258aa502c44a5b1bd4e38de1bc164d4b5b9a995651082403082404c82404a824048824040490040488040e58ccd1196608888d104444d4c08159d9e00c87108410e6d064d65e9a2d6a26a6d5e1a329d056e60492491b1aa34bbbc58888ab31112419abd32d0081522049893b09581b9be162d3264c5bcb42d5c4e242dd4d62d9d60eecea672d422226e690a44468b4020d2a51202348f004f64e796696b52d08d1973568cb348c6f853c23ad32cd1b8888aa9199a324bcab808314210560c9a8983d2451e4bdb643d25b15c4b15abc4c1a925008aecb22a16d40000444ccd1116a6a5c1ca8d049d80d040f2d11c5ad660b2adab2625619b296621458a88308023129148eb30c2222c8ae4666b002084a6cf4022468f74660f78b6e8d30519356d50538b28d65243b3ab1a2c38888b3319a92213ab58082cd190438a130983ca563e14e2da453e345cd412dce1cc251d0049004649003446121aa6a9a04445554c8cc9d88ca004119dd02244d544d4229e8edb2c9e4992562712eaca1a5289e68024401b24401a23176a5284f5800002226666a8b50b56c0c50a8e4f8074206c36ec276b371484f49232e5896b153027934812200c92400c916b579aac7b0000333111145489ba2015746826c03230143585a2b4589a6b787b963a89c9467719c5a01241400a12921200509492220050956a5a89cb674711122223336a418b5560105749083711527063342bb26a84c7ac5b9848ca939ba6c859632ac1a6ee21d9c444c94c94e14e08cc69c051924919d44c2af02282da70ec6a56171ca5f1ad629e4908e2e888484659566611133322244414b5012a375208c6913307626a0477b8a9ca189b5bca89845b75a2349e2c2e28290888445110cce6169ca189825d701ac8c650c54c612d24aa01e2ae54561f00ea6ddd450e7854972c90d8664222aaa489110d26f478020752e40d66234b815090b0946d36578ed2ec4964b396ef04b74c53dc345290b909a9a23a93ac809c2a3194564a0298532055838c594ae4b15bce20de335145ca177672f3022286a444a8e8e6b22e6880250ace51562c0248173211609586caea7152730f4ca94cd8557482494a45bb32cbb29c4091112523aa5658980931a0c05ab54591d03215863e4dad54be2ba5649cc0abcb161d30d4d2e8b2ee42226a46846d0c8020b06852136e234a14e8f6ac6d19534d196648470973184b72c2b5d3d2b111000222199c2b14890a3c4858b19204a0299c025c513ab53cdae3541cc353ad1dcb049004449004246159eaee60000888cccd52996eb04056590985cc2480d05ad48ee971e629da169d12e9e621c8d268248020244020230ab0c8d4868a2244452ea6f10020ec62c61488430540ad3656b8e748f12a76f2951396ca5572c24848014254aa3d32a1d88b3bb91912234ae608b18081c9420558e389384d213de4a9b652d59c359c2b454a2c4a16530f0a6d0c6222caa666848e4c2020ce848416a2cae617494b38e2cb12538f7152513567072992812200d92200d11a86648545444111222233b7647012873538562410a20c3b309cb947a679a59b68a7659b8b47c9811100289200648b354242ca2208899111ab28b80843991b402248b904b2d4131aca5d2d0be4cad439dd592bb4a08a200044a4120141292485002884802884202865248201412a0480510480612200052100052080052040058c44000c42000c41000c40800a4400c44100a24100c24080c41400a41200a41080a21400c21200c21080c20c00c7944b0793331112524809bc6a3a45824326c171587096ab3b784910579605867943610881210005208005204004cc8100a24200ea4080ec4100a24100c24080c41400a41200a41080a21400c21200c21080c20c00c40900a20900c79555942775610104322b5916741305708a5758694736743b8218a699328a6a48398212040044aba3522b44b8888a21d499115bcb180929c52b201e20d13815d3e05cbb62c1be5cab4c621c235e4394dd3034e2b3734e0000888666444b31196c8c390a2c8184866d44472160b123974f34af670f62a548f0e40714c21200a21080a114921200e21080e21200c21080c20c00c20a00c20900c242000a41000a40800d17546a654b7333322220128c09946730221a0a131ab93b4768585604776bc545b9748a83c99210900710840710900610840610600610500610480612080052040064b22bd3d2c08889998108381cdab409918814d162425a33c2d3ab3b44a5a0542b4badb45090200225119e15aa04445d1cccd09999c04d14a482586e9c4e10083196a0972d0deae2325ee965a150e6e684879b55a111184633352a466a0105427909312c813b7553ab8a64bc24697836a82972b6c748539a10840504a4924210184180184140184120184880014820014810017290840704ca34d423439999911100095cb2823999010e03898abc332a4c55bdc4a54baa62c50324dc654a089003884203845dd60c95110c4440408d94a2410846ac11cdb1a4532255ee4d5a4a28de1952cd69e10421018418018414018412018482001481001628ec8af142222884aa460328c64c0ea27482b4107611744930f70ad3056e652b4cec91871c2408008986a859ba50000222111445a983048246c365019201723431a25b78a9c6b781965779a6b5841b79a1d1ead6e40000ccc889152a2a4404de190594208c08ded4ca9d2f2a165ad5ca251a966da1c91aa6848a2bc4611113323257786232760304875909c13537a54b7b181b264a5698a2ac569ab2689481799e1224ab41388899221a9932dbe5b008143994008e3252ca432be22bdc3549d94c3d5b1cd8e5529be4e0b2ad5000004aa4846532a216ae68ce2c4148a090263326572b4f0964cf46910d34f15871c2494a21d3bc348888aa19913422a4ce5b0083a9905c0e318912a3c3e51aa64b51da3d4d94dc56332c5bd215d4090400225d11a15a959554c44a0990e60404188cde8114a870812d22714e6055ed2728a2cda5ee629d96ca687a423698b11115473332454675010852620ac1b97138a693ac35a478b29456b7a68c7b495846c39c22dddd48454448ccdaae6218a0500c0951a5f004e4d182de5ea16ce8931498729aa24ae91712c72278686457543555111144223686758010273320ab51c18648929bb439865ba76c7a498b3a9a7c7a42c9e1242401442101422940900a20900c242000a41000a40800a4100a31473268b0b532c22224666888560210e4f34638c63680f41092a4a70d96b0f4cc54b78f64d8b0d3693c1b3439a22b22a8889b80829939340a950cd82b20635a3429ccc3d21e54c3918bc523d9460902002260959d62ade80000888ccc4466a9031e195914c05080e48448d2de9a62e6e95ceadc5a16ae61c64e78444589667711113483572424562010632859a41a7810b462087b3b5a9c46b9a3572ba97389635c29e10840504a490500610480612080052040050b3b54a3922c2220888aa91980841193482a0e09b28341d2bc3da4e614ab41d3cd64d93da4ae4b0828030824030902002654a55e2e5c0000888444cd32958da0d5082c4804190d065e9662ef18689e1aa2e5e05cd638677aa8851111374342326430103652468a0139710a789a5637496bb829452b9a25b8572ba922048051048061204004a2007d0c4c3acab888880001991201533b192a08818559b2120cbcc2dd5d62d59bb5ac4bc396346082403c25969a49c6144560cccd16d09dac9100c08615eb2470cd1ac29c26dd1da4a09ad6b1a0b26a1072451ea8849249248800148400148100132924a5a25e91a10d488884444ccc06d21551e484c430ec0809d6961a52ade2b0da6d1d99ea6324c96a68663874435545711153010432729a542116908640a5b18ca73c3876959ba6a7839846b28c2a11d95e558444000888c09d0568da4414068b0ecace11a1d6a6df11a61d9692259d0a72383664777546355111340104322297651a1b8086709cb65b29a488376a948a97b35a45c28c1de5a96ca25d4444000cc8904de1969148600070c1d08d2704ad42269ef26d89ae6295d8f2a5088800188200188100148801c48401c48101c42801c42401c42101c44801c44101cb2ceecaaaa6488020c6486b35068e3012eb40a88e2c5134c32ec55625275050b4d00242000a40800914912aab6c8c22228ae6a648e4026864d134a380026f1760b384ce95306d58eb458e56d30c8e593024200ea4080ea4200e24080e21400e21200e21080e22400e22080e4955544248561010432723a5b167916058084686937a9a7528497123a94583a7a1204004494cd435c2a393b9888921aa9b4d008413190523e08e23cc2cb3e344d1da3cc5a5ab51da52e429dccf0b56e6c544a2222ccc66688904e6020b12900e2248c66d6892cb5194e4b72546f97739538f4b65133c2490800290200245643ac55bac9111088899800520a3b48322910d89818585995d1cc3ac3d329ce53b644ad3ac364c088203824ad111cc95444598d0c80408da15e68059592129c1d171e288c8c62cb2629e6d94d26e28481001131348d14aa2222ee6864452c02086a4d3014264e28e4408b7374906d6f14ad06f356ca8d972455224caab0aab1c2591131880839b11a4d2abdc10149022e34c0bd1d0bc4a65bdcc33b21d4909e58cca19dc44455154ce92612e08042899d19c063144ce6c14de2b12c9da5256acaea324b208d526807679a9a860000222331115a7404358153469081203211236b5ca79b86a9b29ba68a7c7625b940cce5e648dd09104c461d4960860e880426115a41d0586b300e6b12e0ad69cb24ed9ead96e189d90d629049248800148100122941bd34d11911128888a225a8081bb2a44910e0e2203a83455bac1cd31cbc31dd2d5964b9c234b0aaae48eecc8c6222c660216846a4f2092224a10af0ec279493506cd578685134acf73141333a1b9ad91a48892c4a00839221b5809cd0b62831d3acc30a565e4643dc5294db91dd47090200225195159e04445110888cde80499ccc959401e904ae00e731e529a2b2566e9ae561ea108ee407bc8998a0000222111454a730127451436806a201235523a4b57a986b5679b8689a67914b921204004a2006c8dc2c351b8888800019914d20a2c9133aa009b0589dc901d4dac535ba9c532b4c3d5bc1c9480910002510034459da5615d15544444cc891c040d088d28157045a4ea0a6dd1e99662ee11a5eae2de9a1c8e4048ab546446c4666222290c4a4b107202108ece15670228b14a535184ace6972a572c978f2d378f84d54424200094400c9196b7aa95111100003322a94045682875491a003732a231ba358969675a389b5762b6128c90120900a0949242801442401442101432924100a09494080504c33a2255448888ba192193313a180ac1ab45209800c83533a45b14e42d3e4dd1a2965c995cbe2dbd1510a02030908030904030902030890030884030882030850030848030842030830030828030824031a5cd5554d08840410c850d58a5e102941d5256e5e18c69a61e298986c8e689e19f8882014482018481018828014824014821014428018424018421018418018812014412018c2aa4886aa6f2020864229526c50c0a60e8ab56d504e26ed132568ed0f2d8af12fc252a432d38888a2199911534e3b00942cb42b8861a195591c06054a3dab5bd61cdb25d34abc2149cf0aca9532c2222a86864a4ea890c020c654e12224f074b2594d66f29970b166f28ad6e55370d68653821200a21080a11510c4e55102222b28666a8cb354ac40264c8f2f1835202611541170d968b64c6f2964b88ad92e46a97443334bc50888b29a9b12221d0092993aa05089849bb41482345d4b42d65a9565bdc4bbcb21c908420282525ca54b77111164622233a84984570105698a07c18b6126c3329b2a954b68327457ab39b47a85326ca01eae669844448890d4e698e254041214d301c8630850a16da9e528ad9cda8e5d4ee569e1a552584456775112642325296b86701359814507c18b49340a08ba92a6b7695cc7a2216793832cb9215553cccc0888a121929b1b1599c3b00845ba948609a20c054d3e5a1de324b5144a93ab262b1dba9455112b4956000044488670b54962026b0f0c2c4196408746534f0b52c4b296ed6e692acee72c924248480288420284524820141310ce9553122222e84686aa5288aa020e64c41182b2e26f0aad573596f74870c9255965172d8d6879402224b3ab10888a11b31a123ab8081a93b1c588944b02285d661e44a52c34bdc954bde42a31d4b0930aaaf0222e8a6a64848acc024c652e334a2c00612c54b17094c8774f2a54f70f912c8e772821080a095b353b77111163622244839357401256986207a19461246040cab5a9874b3c85b79b378a582a99a12124d5ec44450a0ccd5508de698041509a0827056e04d9156aedcaa524f1d8adea2699e591f0e6849249f31cd6e0e10910844ccd89a48455c059e516822d0685cdb0190326f1caa0a268d5e2d689626d4cad2884b6876a9111145353242748501053266709112c839ba2a79b7b845945a3c85927a68b6473b941a616aaddc000088950cce996b204055218dc5e410c8148cca1eeae49b166d25e9922ae5a18b126892444755131137a57222537810107368436b215aab02420458579b6a3a81799b68c698495c29626d7161da44445548ccd11e4d6e5c0419c91082304e944d92920edda566f1aa28a2ca165eda8df2704bc458771111a9422233884879a0129c356256b03aa120c83608b946a7c7649b354857ab7c29b9a11119958e0445098ccd5211d6680415c85882905cca4e11d58f230aae52d721ee615e9a64daea60 []
private def s7 : State := ⟨[1058,800,225,31],(readVec13 [0x8122841410a0450124412109044812241110884441214109084442120c10508243081820c0851028414109204882421140890444,0x1420a084a024812209083201880c206082a01480a2050a421208902480a221108882440a121088842420a0a1048822410a061028,0x520288]),(selectMasks 0x3feffd83fffdfe6f0f80 initialPairs)⟩
private def t7 := readTree 357 0x88a000089000088800089001c8880314a28800128400128200128400728200c52905001d0480308a485000084800084400084200084800e844018c5242101881400781200c41201848800148400148200148100148400748200ca311000310800310400310200310800f10401890403090203105000104800104400104200104800f044018844031e59c49a2091110cccc1685e18e5040acf01012a0d20ad59e06686559ec989c56a6d70a25f28ee6604810011292040620a000209000208800208400209001d09006108806108406205001d05006104806141001f4a48101d88400722e6704444aca68892c02062768d74e44126a13048a54c290e7330e34cb70b88f42f134d94cb72c28400e28200e28080e1936643554856601a74165a2102a096b098568bb54378a283927491872332495b4c6738812040620a00020900020880020840010a00620880590880610840610600620480590480630a4dc30a42cba9999101040abb499118985c02533d5ab0c524bca5b18c3cd5a2152b8dc2bb490a0a000209000208800208400209001e08803108806108406205001e04803104806141001d4080334a88400788200c234b26444490ce6e00002028b0640cf2037944c2a4ef4a6d189368f2a714d69134d8746f0534973028200e89434422225634130103175b496522074509824a81a67983b8713a659398a656a9742ab88c20a000209000208800208400209001d09006108806108406205001d050061048062cbad24b4ac8c3999911018120bb49c118825c812b0d2ac5bd326230cc2d3c55e3a4d45dd3934a084200025222003894908406205001d05006104806122000521000520400521001e0a42101c824007228888b046666ad4d2cd0222444020ee870c622564c08612498b034f92b736b0cf955972b0b395177854f4c444000c41000c40800a4401ea4201ea4081ea2401ea2201e21080e492443552883440102324baa68579095480547b9837126a51ba63671ca5819637324cb88120400449ba22bd1cce30888a3b9315a19c3630092c2cd186438950249da84025bb61cd34bc12635d29d954632a14dd60908406205001d05006104806141001d4a42101c82400722ae16de19259288888ccc004c4015d24a8cdc086d8558aa1b22529d551a2a6de69631231e6d890268436926437711185010b322a941858108790ac7753629c45a5962a3487b644658673ab8a11200f51100f1084070c9991a2c3ba088ac80821912588d4c984a9b85b432b935424c360d2b416253c329ad3dc50842030830030828030824030858ede18a0cc84a9451112d4040c9e61d096ad282e0190e5ac61f1a55449ea068e55db260d4a9260490840610600620480510480612200052040058a3583797576461111233344420102827831bc39140670a76942a53c9b8b6a45c692a57a58bc956748a020840504c3d34a3ab411108880189821531d90a0848352ae13c2bd424b58de24c2d3b264c5bc2905c80842030830031024028824030902002a4c64edc6a680000ccc8884500ae1d590c294c0b2504925d2dce1a69ae172699c5546299e0871a60978b445ba811112743432552949010732680b1a3713c7b564a952c495678ba638c425ca6a289645c9a21222003a2100611502800f02401882403091000290800290400290800e90401905412003c11006114a11001e1080308bacca22451219992b40888808192564188ab9d84a0321e4954bc32dcbdab541342de13d3d5e5b164d0068b0cc70cea4444222174694cb0520216248c02c4e494d0e72a6f5712b8a992632f8b06e2928444000c42000c41000c42003c4100624200e3163722255544401043201684a78290b5a52452ba91367897836abc31b7986a514539a8811100704bcccbc0890a2292199ab018290c39a0d1bc05a488324e2b13cd5c5d612b43a3196565d4528e34c0a05001d05006104806141001d0d25bacab41b40888a2a9111199808423c05891a8902b9992dc9a64c353ddb54c263b25cd6534e3ab6152083003102402c824030661d329a71888884440001110c4166158ec84500c9d500c9c95ea5a32ea2e5da5aad72d1ea01daa68502800e82803082403091000290800290800ec528240071294220038994b6581114542222736602043548621a6c203c11084c7ab5978633874b6599b3a715b97b9178981d5991148c8d0c4440411ccaa40e0859dae0158aca16de9272604e95e92e19aa5550e72305677754322434111010343295c48116706c0672726a92358b85a3b49cab9856bab72a98c0d995d11d58d10444d40408c89da924460c259031b12da0a695c5eae1655ea0ea1d6152ca405559822246684a11333010874207362115930525a356a1b948c79a4867bc67834bc6b82379222da172726c0000ccc888445aa6101c69d9524048c095044f0ad1b2e269d69e6d4e5aa2ca1971ca0ea88488001484001481001484007288019282019428000424000421000424007228019222019c2a05001c4a82101912a0a000209000208800208400209001d4a88101912688844454aaa8ec622230e020e78902ed2244168a14a48b0b27758c7750ed39592cf76d4730c46b9401a19911142ba1a3240082289d05ba931361c04c1263638dcad38ca2d1b48c53b44dbaa154c9104400104200044d989668d549219510444c040c89a1d2c46a421197029ade4950ed86b1e52ae61ce56309f0d5ee685444b9a22234583331115690109524023c117b908423764c8ac795b67ba9c658b6a87c18a3a83269e22200062080062040052200722040692040720a00020880020840011200711100711040730999b22aaaa3a11110084232a590bc1b0491a4c0293b54daa650dcc38cc3d35bd0b1992e54808c1001c4a482800e252485000084800084400084200084800ea5248400712928140074140184120185040074320800ea08030a04030a0203110800e90803090203105000104800104400104200104800e848030844030842031e4e2dc88899550d0040c4eda569c810b1602490ac6a0da55d05da60e962e9d2a461d99d52a4041201812a04030a02030910030908030902031050001048001044001042000850030848030844030842030830030828031e5114ccc9d4991c040849651da0ce011c25cd92ac62899644ee6949a6a1d9c6952ad62628501018884007484018481018828000824000822000821000824007424018422018421018814007414018412018f248f5432956ca6606042cf0a724620cf20494b30c38b0568b2f6c9036af49635134970f18442003a4200c24080c414000412000411000410800412003a1200c21100c21080c40a003a0a00c20900c71344222759434317010315452782660c4b08924b78163a759197a5836c39a65a9279a4688e12bad241d4c5d88889b9a3211111db248092a32c085e3a61281049ddd1c3254be61c3acb3cde449d643513b2d70902031050001048001044001042000850030848030844030842030830030828030824031848cc9e114cc956004104868d55a0224d51824ece5e8ad15861dae5921e89dab32491e204a0a000209000208800208400209001d09006108806108406205001d05006104806141001f0a884007126e664444aa8703280212c36e694a4c406a0f0526b122cf4962c8f52715128aeb90d8857120199991112208880823b451c0ab3811a81d94c933aca545a0bb52a4d42b2c4b95ca1c3105000104800104400104200085003084803084403084203083003082803082403164910a1cd5109561c040c4869155a42612cd8252d21e4a8d59c96ae18e1e885db321cda28828000824000822000821000824007424018422018421018814007414018412018b2c8a686ef30444863948412ed042a2740e04e632296112d4a74a912c170a718b7486ed1421100021080011492490880610840610600610500610480614a42203c42103c22acd2a52445086310c2c8e020a66b25178d4900c40d5658722b970e308af38254e94f28796c8f33428401ca8101ca8081ca4401ca4081ca2401ca2101ca2081cc13233545554010613245281939a0735076b584c7696a289476b45217a2849b36a80108806108406106006105006104806149b1b3a22caada3089111180931c0bc25c881501a190501b3c5cad5abce4ab3a424d2c3e12c5cb0844030842030830030828030824030a63269631e54ccc888444411af19c9504dc906c24c09060ddaea6316958326d4c1a01e9640c6a58422018421018418018414018412018530f3451972a666444222208632cc0a866a48240d4028b16cf75318b70e0b4f19241476f2256f2c1133a4be4d8000220888999d4c4c2829533928018a0a4119e50d8d4a5c34bdc61c5cb12343cd5bd1e152044446d16b4888e22c666b2ad50760208eec40a994261048b6c552d127974f8d30b703752ae331684a7483344d3a4b30888c3929aa21539d64808229904c0a1c0adb2202b5b53c9dabe15d41bd64115e4c3b295d53084200025222003894921001c4a484203102800e828030824030a0800ea521081e412003914a11001c4a1877c4c595746333322020a15782395230a37510b8966b9174a85168a947ba644826b9a476b9610910ccd49a0560040849e4d61d902250d00eaccaa0595e699d60a51add465972d2a62047522268357111b701a64b3628103b19a700925529a543687716948892343578aa47828c241001d4100f14040f221001d2100f12040f189999112a342480828992dcb8a19041bb01545d23cadc30d3424abaa2454b3cb935c20888078842078448888d5650004461a9c6a4d9255c410842d89c9c1d612cd6a58c5ae42e611a950e0c823238421018418018414018412018431234b16f26a6660004444228c9420ea926c04461342e4702ed95316b4ad71378aed16e2b344193421080c40a003a0a00c20900c219805a68b59733300022221143261c1543370a2450b1047807b896a5c67ca98b5b679a3c8962bc9a292a1a4e619c444510c956caac9c8c0418d2a2446dd1582a4167316df094da0ad1e0df2e6a4ca1db096e98484203102800e828030824030a0800ea521081e4120039145492b2327411113637701079359a117887a042052cb256ca7b98683b45a9c68549682463a9411100f10840f089291219c3088a98082baa13208bb4b849401dd12cc251b3d9a8d264a1c533d9d4142084203083003082803082403084a219111684455ccccd4804d59c96504680d82108c2a8229f249ade46e1b254991e6cc9e240492421018418018414018412018430a10cf212d62222444666008274e4ea803524264a8069708ed91374b516ad378c0d2f00b26a553421080c20c00c20a00c20900c219362637596771114543301052425a01741c4b983ab527c8a679976b8451a386a932b368490108406106006105006104806109cc41b3ac932888a2a1180819213c83308d254c1e44d412cd39b5dba2d4ae3b4635b9ada480a54ac95122222a72c644688980204f6ec102396b204854988746b6f17270d4d30a6af752e8b053442e45e4ca800019911088b4d42039b1b52a00091909a0d215a365c4d3acbd42952b8c4db392b0cd0922200389490800e2652a6d5561ea444450d088898dd8eed0c0495a16240dd049825dc943019f2d4ea0ead2325ef229269b2e48f2ec0483369599811113722263443b94b0124a265810bc72a0394760c037b48ca5b385979857c66a5ba3274a422de1a665684444de0d55108dca11404118c82685160543252e6ae4eca169d9e0ed949eaf229c99b0c9298490800e250e9162dee544444d10888e9cedd0c04969a55a01ed0481ae8a0300e9d25722f24de159f2d26a3208e5a98958476a781111542223335a890123954676103a4205b3240c05b79ca86a87c9486a7b876924b39a10480810a00010880010840008a0080890080888081ca41202512920900c0949250500010480010440010420008519999223a11332a8ac4b80820ca11ad35e044991842364be5d2143d0c2db163d5c0bab4d2bc9cc0e6664444886ad0a020ecc2876b3444a0680f0536d0a34e73230f4ae39095492d465711441200041100041080019373876466255111330109422a8619231540360365b8159a44a78b975b98a67428a935a78e20880020840008aaa92419a13ac889c180823492b98b545044aa05c2dc8923b64438d2163d1b39d94d22dcc81042000265cd508a121998445e4c9004104d4214619ca980e2a49acaf12a4d669d5212f0b254edd9caae582744575969861114533301352220811a95b350494350946ab728ca47689698ab7761b736ca9414200e54080e54040e52200e50480ce0900020880020840008a00cc8900cc8880cecb99a91112222a98084b41a29cb210c101a38412c8bc535b8d348bd4a2b543a9d295cc4102407682403045a20e66589215d10444dd4e88980430d0a6190470c1224ac252e95ef21e5618d4729d99ee8970caae8041201812933c9bca221aaac438d29999110093b325a146041d4021605ae2cd0bb1c0cbe5d4e42d0cd9331ad4cf04cd6ea88ae8ac2666020a44241168734720c88d674ce38a512b3430f6f287314ea9171444081544201524401ca09019c12000411000410800114019912019911019d15754433392220104561753082644265309842ab918691a875ba72176a93239b78020480e1048060c200a90480950b333a9dc49a40888ab22a2113900829438408a5321034934aa4d1cc65ab9e5d3ae559dcbd1c1d215d0085000084800084200084800e450032444032c5248400712928200389502800e252505000104800104400104200104800ea54a61bc552d40cb1111198104babc1930990859c05e525b2548abc28b4524bce31a65b3ad422dcc069104444ea8662e020826d56af3444c10a11248b02c74eb22f0d2874992d6b4f28571144110004108001155524393427511138301036227a11b889089546035b9a2476b8c761a94a78647b29534ca90208400049d99a23abb454888c521100928b2b810cb219241805a664de542b3b2cdd39c44dd3cb11c22dcb092890aac4ad4222c8666020ce4412a3470270084e8b34b344cf168d6f93516d58796ae85672824201a41400041100041080011401a11201a11101a39637722424a4356581701031543628ba2990b7407825a1957638673a8bb42918cb56c45989029a95a5d55ea11c5184cccc888918049e562611c00ceca9480d62905ade72186b2e6da105b2d254a8f290502800e25641629a71a2c444000cccc8889049d6195244c04cadd0b010e5ee15aa719f2ea616e81eb22e00b1e804840348280008220008210002280342240342220347248a4cc670eb4228020a4864c722e82156a7208d74b052cf6e34a9112e6f134a550d0c18200d98400d9164485aa9a7871111463333222249010596580112363024a2b4a3b49c5b6879b7c687b5ca487b9536c2a4141001cc200648b44a55553aba8888c219999111420093b2cd4889801814d135d1dc5a2bb64a3e42dcb3de23624291bdd2090480584a490880584a42800042400042200042100042928120164120184880164840164810165311002d10802d10202c91003090803090203105000104800104400104200085003104402c844030842030830031e4c9d1566508880418c66ca99e9940a602548ad5e0c6d28d1a9d506e19c6251cf0d216204840164810162290803a90203a908030902031050001048001044001042000850030848030844030842030830030828030824031e4cca54950d90040e444ed920a680d601e8d5f09e2598a9d2292d948549d19e51a2084810161276f0b270f4ccc00444488892b10020273562f8c0048d8a8c3254534b0e796b26d0774af6af9146f0494829dac3d3d9b3300111122224aba80809acc0c635012363a30b95949bae55c2d9c533c81c555ce1bd125208480008440008420006696558d8a6c459dd51110cce2c95844041e0882b051c51c208d1ef0e16cea6e29a54a56e9969b2626d8d2a042100012927aa566c45994431112222a73b797b6301257885644103290aba209c0bc9768537ac5b49c363b684c8239aaa215da669544449091988cc925804d5c921e046818c164ec1680b0dae29d2469da72e2d1e5492da6818c59811722200055433398a9ba60614787163200b5a323241b598c5b484c9a2ab13495a87725a39e1b29a2e5ddcdc8444d55108ea5aa30041194c8205d0615f110256dce718ae968eda4608aeb26194aea88488402c2525972a1e6cca0444d494d10d8ac58d004115c826a045970269216ed4e0ae51f18ca2a49f2da29b1de4e92a8aa88333462361112462a32439420178a5b5873011290a3a980b027694bc54cb8693c766457562b89e10900010880010840010880588900788880798a502402c82403090802c90202c869e6025ad59d4444000cccc888904de1951444824c09308f012de6daa2a06de65b1ee9ae562a1c14a8048101612cb2d9175300006644442223534862ec6ae8b2046420e8216854f0d37570a1274af0d72b510c3613820a00c20900c20900f1984a965797a1115533234424010732280811b535c464306a9a6978bb719c6297b856ca5745329610a00010900010840008900648a00648880658a495532accd10a2224864aa64ec64ef160208f861422c94b974cc813124ea76958e4337565187318eb0a57354442a53d4b48889a1b3311111d4b809429a0abd8323014614055d1ce255b2da2bcdbe653ca9c1263cf08886aaec6c22eaca6664844a8c020d24e32063106148454eb76b70d4e728ad1355970f53984b2938003 []
private def s6 : State := ⟨[800,225,31],(readVec13 [0x4111840c106043011440a105042811240910484241114089044422110c08504242116043011804c015042811404a013041810c04,0x8814242111084841414209104482140c20510248112841410a0450124412109044812241110884441214109084442120c1050824,0xa40510284141094049024412106403101840c105402901440a148424112049014442211104]),(selectMasks 0x3feffdc3fffdfe7f8f80 initialPairs)⟩
private def t6 := readTree 272 0x504001501001502001500801304001b02001b00801b01001b02003b0100130080bd9442800e42401842200665114000112000111000110800112003911006110801b94504018502006450880010840008a0008888008890008884008860008848008850008844008a20004a10004a08004a04004a1001fca11001a0c001c09001208801a09001a44000a42000a41000a4080094400114100114200114080121400021200079888001884001882001881001488003882002481003482003828000824000822000821000428003822002421003f28868eaaa44446686020947924ca211284410a6a4902cf2b756f834d3136ed069835718ed26cb4f38242800042400042200042100022800222200222400222100221800221200221400221100230400730200ce2921001d2080308a502800f024018824030822030a0800ea04018c641001e40803140806140406221001e2080312080620a000209000208800208400209001e088031088061084063cb9c591112b2a2180809ab4ad3912062c04925425d18c3b48bc1b4ae20bb4c1db4dd39e59254a08280308240308220306641001e21010540406221001d2100612080620a000209000208800208400209001d09006108806108406205001fcbaaa1a1c311100838dd1132a204ab04c213a9c30d1baccba58c1b1acd3a0c493531dc546102400c8240308220306622001a20801a21001a21001e2080312080620a000209000208800208400209001e08801908806108406205001fcab2a21b9c11100828a9b13cd2102984c2132151dc0bb4bc0b5cad0ba4b41ddd39c5cd246105000104800104400104200104800e84803084403084203102800e828030824030822030a0800e61003260800de51624948988cc4446a0041148c459e02ae710208da49e1529a6e6d95ca93261ecd5e8da2d28e660428000424000422000421000228002222002224002221002218002212002214002211002c2920a002208802209002282003a42021241021242003b9488004484004482004508004504004501004828000824000822000821000428004424004421004422004418004f2ea4868732444020a25572cf4c8053012856a430d46eb28f0a366ca6d4e86370cf927091824101009738b5899cc11125265624442959b0143670711c86a4094609c93c245ba736ab2358581b7ab28ca7352a6a81a1ea2da6a44451ccccc888929a662c04150421c65cd29c88c172c8d16f21a9eb1a26d1595f26af1a15a48eb0448800e4840184510c00110900110a00110880114400094200094100094200394100649484800e84401845244400744200c22940a003c0900620900c20880c244000a42000a41000a40800a42003a410065188800188400188200188100188400788200c48201848101884400784200c44201844101882400782200c422018f24446cae8888666020462f3084ad012480986846b5032ed6e34b6d314d6e2b12d74e6b92b712824080089490203108800e88803088403088203104800e84803084403102800e828030824030822030a0800fa65ee91d5a19248888cc084e9dac8c0c8116d8594282146a2e51d145e629a53060e269f12e1d9660481018448018842016442018441018428018822016422018418018812016412018411018c252e66c66884ca2e02044270ed4ea941260c695362b254d0f2d70a5830ae8a970ed706931c284400784200c44201844101882400782200c42201881400781200c41201841101850400750200cd2a21001e20803089114625a32cca99998083143a1ac8c06193905cc9930aba5d42b8a3545a350acbe5d4254db1cb0a0807e250910ccd49a21404085d8d55e902610d00e88ee886195e451ae0a5ea4596271d6e1da628844007444018442018441018824007424018422018814007414018412018411018b2889124c6ea8666f100204248106d16a0e9347092c8cb22e575942ead242b86cf750a4e6b52414100d0984400782401a44101882400742401842201881400741401841201841101848800148400148100148400728401af2c83294eae2c244446666040b02c04ae651366e0782e8697934d0b7348cae2b3496d4d16330e373381420028982800582200582400582400782200c422018814007812005412018411018488001484001482001288005282005f29444000c42000c41000c40800c42003c41002b163722255544401032056a848724035952423b1a963b7871ab6c893b81976a6514b479a8c22040044a222bb39911b808190cdbd44b202a4a03141918b2bc54ad0b9b45ac154bb0aa1255c440e6c444aaac86272020a84ac59503700ea0e5146e306952d6ec2734909752ec796d728b91c40a003a0a00c20900c20880c244000a42000a40800a4200394400c94100ca2200392400c922002e9504800e264da26911915c44448889d5540818c2904b0a4d442d31062d4dae55e31b229cee525e1aa5e2e8ee056a90888001882001881001288034284034282034248034244034242034924a6684888c0204a60e94d22e7120688c8572702a4f50cb34e42f6d0a370ecd6b150822180022120022140022110023040075292120038949222003894921001c4a4905006104806104406141001d0c82003a8200c28100c28080c442003a4200c24080c422003a2200c22100c22080c412003a1200c21100c40a003f9424473732354010263b49851a70843067447a821b56a951738296291583a567986b3a98c10440604a8100c28080c24400c24200c24080c22400c22200c22100c22080c21400c21200c21100c20c00c20a00c20900c7927366244374010211a944589506a408673b7758932ba63a95223b745173586b2a8686140406221001d21006120406211001d11006110806110406209001d09006108806205001d050061048061044063c991ba21229bc008130a59c28c83c1a30241d2140bab54ab3cd11de2c952b3cc49655c4110800e90803090203108800e88803088403088203104800e84803084403102800e828030824030822031c5ca9515154cc48c04085950ce22582e941d4ee94499e922685c9a521d2e18a5cd322a4a304a578659b711116622223443ba84b7012a835710b36260ab4260c093ab47985b598c7ac53968975c4982c4ac2d30e1d6572844450c88898d9ceead2404add960426909db0189eb011e8ef2614e312d65acd69228e26709a2b84420211291080a04aba29db44c90b095d19d22213abab0083090458c4da182623dcbd190e2bb55e51ac32cb39451e45cce151d510440748840308820308500308480308440308300308280308240308220306100548840518699286d1c888a200a544d50c8a02061401acdc29ae9e06a459d15f190e44ed1ae51ea204921001c4a43c45ba8b6511113442223a93b97430128765620894120caac70c0a37b49568b9c387569b247a6b958b3acac211001e09010510406209001d09006108806205001d0500610480610440628d2b494ab3c199911025aa40bb51810095181b0c14aa464db8a30cc2d3db92d339ca9c546085008084408088203085003084803084403083003082803082403082203061004660804785986a91e9c8888d0164d8c596481d009a04a82280d055e62de2d24ed3065e145aa10ca2884400782401a44101882400742401842201881400741401841201841101850400730401ac33103494f0e444486b6c62c0ed2476a251404b308a9613062e6294e0d36e81588330e05182484007136ecaed131622228cc666444953188c0208aa0f4264c2614452a76588f39174d490f936b30c98f12e6b671558414002c11002c12002a1400c21200c21100c20c00c409002a0900c20880c184002982002e15662223617773801035215267a884067072669a14953a8794b853a8394bc495b379288108808091007c9100689080150b199a2c4ac08889a291129b9a534a9400853304a0cde09381cba15591d2e435ba43d62de2a4c3143dcc1bd5d7088800e49003248800a652484007122a8e2b50ed00000666444488ed530ad61942e2a81646046c96865650f182d52ad4eb1383538738cae9127495c20c00c20a00c20900c20880c18200d98400db13444957a4111143222547010253609112732804a768a948a6973b5ca89536ab757b968b43c296205001d05006104806104406141001cc200658b465ac34ad800011088899a3893b1aa084990905a1a0405bdcd432e33d45ce2de1953ab4c2954c04300044240044280044220048521100b094922100b094924120184110184880164840164810165311002d10802d10202c91003090803090203089003108402c88403088203085003104402c84403083003102402de488d51110e004085d16e618825891c124a8c5a6cdd628615a4d5a29e1c54dacd29e104840164810162290807e90207e908030902030890030888030884030882030850030848030844030830030828030824030822031e554d1091480408c4655aa1d825501d14d209e60e90d8a1e09e9a454e5dae91a1f848101613348f108e2226c44446887531300212a620e82cc561508b6545674d36ae96ecb2f078d06b48eb905340219aab34a0b09a12911a31ab42380838928598c39481b55a96121d6245cba8d3c5b3cc6545d4cb2d5d112d130ecceea242666889450b37140204a240c8f63461888e6d6794716b24b156f02574cb8d2e92ce874842c335a53911088999a2aa4d3cdb4400e49a6030938a9904a91859824dc33d2cd3de150b43daa53422d154091e6519e0998444960910962545c04d4a8c1d18472a42d2e42580a0d5d1a94a5a1e2b1ceee290e5ad68867876911127244233266647013452310891a74b9036096502c34b58aa857927ab8b589586b4961108058920068920014ca44d2bdbb3188891112245498cbd00831a983a308d13022a16515c65cd3dc39cb4de4529acc5a2e43952048803249003248800a6691ade15e44459908888ce6a1219c680420d541ec4d84a4114cb2cb26131ead6b2611e26d929af0d519caa0443000442400442800442200451000250800250800ee5244400742403e42203e4240074292040f84a4140084110084120084880014840014820014810014840078311000310800310400310200310800e90801090201090401108800e84801084401104800e88801088201102800fe59115d4d55090040c916aa25c601d164152d5849d8ea25a44ca1ea0ee59c986a60ed09a3048200148100122aa494d4f0c26662882cc32431108060b240e673098d0b64f510a82c48757923698f42ead7744f92b6d93502508800e84801084401104800e88801088201102800e828010822010824010a0800f64d55091a149459984dc040c916e5a1ce9016019149d44a0da9e68526dcb26b1e0f2e620daa650428008424008422008448008444008441008418008414008411008412008a2ab08664cc2ee510020642468aed0e0ca6a08d4f029304f4d2348eb746b399304d174914422003a12004211004412003a2200422080440a003a0a00420880420900451468523354447a11101032235b9a1160a8360948742684795a7852a6b9c9759c56347b88c10880804a4921100c20c00420a004208804209004244000a41000a40800c148440102616a19da9d4cccc8888004e41251a0c048ec0ac4495c495aa1e6d2dd19626da28215d29a9d7026088400188200188100148803948203948103944800842200882aaac668a020648500a734c4f20a76aa722c90f4e254d094c30e2ce9054e912f821100c20c00420a004208804209004241000a40800b93563128c000033311124b4a97654009b3714a0219612b8375aa68259782a659265878a3719212040044aa39d2cb40c440b99112235c9980829b128545b3a103b2546410cb9d2e358a4d2ce5b98cde252416500e22f51502000066644488d314f2a1936c82b004660462a8a56aed74f138339174912ce2556c6f428d4442081c21100441101c21100c20c00420a004208804209004241000a4080094401c14201c615a14681a3333222203b97745483902c31a002a602a67518918654864951716485b25c78c1244400712940a003a0a004208804209004244000a42000a40800a42003c153857a9967111122224449a01036468019421c428902673998753acbab56837c5ab8bac576352b49e12040044ca2cbc3e0000199888ab2cd43105d322921850980d99310d392b3cd45a4c2539dc48c4aa3b38ae34f14eb4f9130000066644488ed52ce216c8b42a410660462c843482ed74b930d74f138b72e538a712e854420c00420a004208804209004244000a4080094200d94400dc1a466575925551111334401326326700c11843b746094527ba59c8c389a787a2b9468aa589294205001d05002104402104802122000521000521001ca100560b4acb42c08888000199120932d12a18a380d98391a4303dc54b2e33d4c65adc61d61bc815d4a088600088480088500088440090a490a00f90900f90880f8ca48103e12928081f094574b99755111134436622238ab4301238a57c036416a502685c0937b4c9a689bc74ab96c7b2a875982cbaa12200212040212080210a002109002108802112002111002110402106002105002104402104802349baaa9a92210808190b56214b384bab82a592a0bc11cb49db421c0cb3c524adb5442130e909522222a866844ad4a90ca02664ce122259076145481720cb5391490b6ea6d2f88af6c4f8965443aaa54bc288889a1b49111b5ca198091c4b2b881b251281655e051cda43b2b5e23c5d4e2bcc5a4395d52084807c84407c4525cbc43480001999112254b42aac88663d30a802919118aa50db8d4a3c2cc35b9b544d945cb523e31a5208e8f5362222e866648f48cea02504ad412226d07080407780f7134b48ed308b4d66d6b2a47393021101f094a95cdadae8444564c889115e6a5a5e80614d2022c648c4930100acc15f2ae0d9d67255a9cab2d9d189d32a0457236882111543332458464a010527627011a8a3056938c3b5ca41b798b924569b7678ab84939a2e1da560444588d5511a28da1e40408d0c8254528856e91f2adda0d6a625cadda254ea2591f18ae70493d4bc3448888911199a2a4d3ba4d280dd23b0360991099042c05402543b5caca65595ae1baca6345ab1d308880648880624558ea9c0001110cc8a5ea2042ee196c54c12500c8486298668dd95e16692dc8e2595c98930e505648ca71111222343539a7439301b984670651a72140a520a8039a475b698a2b9547368b5823c69c1d518e44444990948caa910a404291d59e006a5841ecdb2af0a190ead6f096270e1d214e4caea6021800221200221400221100242922200521201f21101f21200521490207c26a29dd321958444889112616866140415a4c1e9a46cb2cd09da92e571eda0694dd4f2a0ade124cda10a90445678671134326324324633010751228b4139a0470a58c58315b9a2678b94b9a67689b573ab9810880f84b4bc3d5911088999a23d32bd34b580e6522a840918b1920201dc03dc64950b4b4bac1ad43ca4a1d950134ed6ccc622244490912628aeb2e020a87060ecc23451576e54588ac72f17934b25966e918cb856940003 []
private def s5 : State := ⟨[1060,3074,800,225,31],(readVec13 [0x844421210505082441120850308144089420a085022441210904448222110885042421110608283081820a2050824812208a0448,0x2901440a1050425012409104841900c406103041500a4051028521090448124051108844412205090]),(selectMasks 0x37effd83fffdbc4f8f80 initialPairs)⟩
private def t5 := readTree 677 0x88a000089000089001cca28800128400128400732905001c4a485000084800084400084800e85248800148400148200148400742940a0038949414000412000411000410800412003a948d110888a95d90dcc444624041590c59e084831282608eadb2cd255edea255b14e5e29e9af232096e8088100112868e4444aca688d0020262e94b6512048a1124849934cf67114e2c6b2d94e6f30d4a6d352019999111432a34aa300d620d5b00b99249801c15994db2a453c4d233adb8c2d4cdbae32b949104400104200044d989668d549219510444c040c89d906c66812194329ada09d50ee6071e4eae61ce6309d7151ee68821000126aaac846ccca8e22310f640214868a313037920ac184acb78ed472456752e984f9138e90746d6538262246595955844657111330101320978b1363a025c734a249a6278b87c5b9a6c69a8bac47b42c79c19d94a0d5509150440408cca192685e02d95821252e9d4e24a8e6d9ca0729c6d1dd50e63049555620e0de1d99189d04449908040c8e25dac695a415c17219c92b2cde71066eaacd22524aaf149ab290821000126884b0acaa48666e82602086c52af4c2f41128a16a6b64e28d302516f4d3151784d3471932413bba9c13232ca330899808092103b2509c1c5bb301bac4a5d12b928cd5cdc22d65c9ab9ce4a09414000412000411000412003a14688844454ace8a722228a0214a7962ce578052954105292ac6916ef072b6d51346cf02f8c64b1341a23911132aa1a448080a98b25ad39105a284492244b8b1ad3db4c51e1b4bbcc3291e546104400024d091d61549518cd444c0404d8ad25a85e02251682196249e992cd86e9dd164af0de6896f2481111858000045a69682239bb2470534017323610218a169a745bcba7984565a982c76a64c29412080044a49249414000412000411000410800214f77914b4e9128244446604122b0e48c642c1700774356a2914f2d302788d4a92e876acf6e72d301999912c23a2b208082a0939a4bb4841d01d94d92c0b25bcd4dab4430b92c353e2151c5104800104400104200064cde19d198954444cc041890a284a4c5410d8c195a45d6691d6e62929e2e650a29ed4e9e38822000821000228aaa86644caf0222b286020e8241030538f20a58c76c66d28b74e6f5196d50e950d2544b2728410800099744556a68771114533013372298102013b046c457a54869a2bc6a87941b9556b8a2745ac92091d155e5a61844514ccc04dc88a0066d44c1524d142592da9ca31a62ade91da25b2d5d4f2a50a92677283564581117744433301058228014371407a33967471b598c6a9cb59625baabc689532ca9e1234475266222733111458358701057192618b4aac042049633c985b3763c625bac98879ba4b72969c20840004aaa92199a13aa09c9808218b15d3c4cb04c2a059aac10a3b54963c3b450d5933a9bdd4504aaa8684c8ace2ac6602064e841717330700a94e96ae34ca5302739522cf1834d8494718285a78b9b911a550003322211464877a540213020351142b5376c8b9a59a6c386ca8b9c670815329c0911194c9565c5d0cc0408c5896dea518e011411aa69d460a6e631949a2dcde6211ece28aa9b39883444416b165455222233601289579a8c07520a82c50430b196ac46bc871b3c76693b7a7325aa61282003894a05001c4a4a0a000209000208800208400209001d4cbd5345a5ba8ca91111998180b2439299c0905305158d5abd4da34232c53c8c8e3b22c63dca614d1044001042000455549110d09d4444e4c040c98a905da44261520115520aadda705ce29ae9cda2ca9ded66a4082100012a11001c4c32921bbbca1b088aab0081a09238d4ad065abc83c5ad31461a4c9435a1d654134ae1bad9490aae48ec732a2290020482640a3310f40ad0d52ed6f46905862d48b92ce68b3287650c11111aabb3c4888ad4b18085322100bc58c8213e5a964ade1c5323c1a534d9d43ce29c2931ca0555048eca70b2c222ee888666020b64500386e296d466189492d44b97030b8f2cf315370d8a65693c228a32799b578541116644433010c532801b462469a730694495a2cb87a2b758c976cb513a573c99c04444d28002109a1a48966e0a8dd0415d4c9944042a01b24dd2eadea24d1a6309da8d08638799788a8c9454a61113333222249601245658701103b29a20a83934cb79568bc8647ac4b6b7c5a5263ba610880004a492200052080048a4925b72666487245554441111363320109c3a04131c630ab82765b4cb8549a7629ac582a97b78b2ca954c3a6089591a5111611d8444ccc041624829e045cce80930eeca2dd166996e9a306f16589e2b0ca6a58444448828a82c626f10ec06062ea966d10541124809256ead437138a26d534ecb7374d424b9281bc231b22aa28880809919032cd0c3dcc2032bad34211bcca3b5420d465a941a94c20aead24c85046f4888322666ea020ed04d087636a614a409873582973934ceb42530ead5371685193c2494ccd1c89998d559e04449200428a14e72c452282cd819159b1d4ca61269d25ef2a09e6d2c8ea668222246111187a68900390a7045b13782350432121b284b67a65c8a59864964578710ca8c0955a5891116119c4cc04c9ce0a81029ed8e25511c12c6254a9ac669a32d585e2654eea3022754664445841613301015372b0983a7b30924ab528a746b9c6a981962785ca3542c38c13b3b9291a5242c231888a9120082a1d059d60b91483a3c94423559ae4cbb642c5cb528cdb611c5ce04444d4222316f0ec009210c66b6328694a0a8420c42f34b0797530cea173156ce4ce27182410008999852247776411112593233a5b626010243878163913b097072669ab74c525ba6c5c8ba9bac548456c3a61de1da69556204444a5099908cca51804c951e1c42c05ae9d4c162f0a51b0eea4cab22b2252ae7194e11aa04904002252814009128de629a92091511504444888cc040e1d60130465c99e8f2ae4aea18b1a4f2d55ad326a5619de908e7842465525881114648201083233b51974a106450b874c269a569378aa65c27ab72954838c1aa4a24695a1444400088ccd30e141e9505302c88c04c5d06689ae1db21dae6a1a56e9e0815e582a785b29875111100033224032896a541400a631742ab1b9387c5856b2767a9b5c85371b9c94215d152a62444455d8888ccd6580495dad290271c480e8c902c165a1ea6e310f15a9aa5ee209ace70488800e25244000a42000a42003994a05001c4a504800e252508800e252511000310800310400310200310800ea4961d110991cccc0404c9258e96e0e8210190ed699644a1c6095a5e9c72cae5d5a1d32a3088200188100122a664888aec6620202845072f4909406e0c87674c432b0f2f70acd036a4d2f0eb2d50c44080089444433a222785160101623a78526409842403823b851a67967cb159a979a5367543798a044455199d60c88826951d1a08c2e410c486981c0e5d5aa2e6991e0d6a1726c8d609c62855523333674444711101027625348119540530934836a8279bc16a859a928976b8ab746a9010d9dd90dc8895584440410d4a9d6c8657021c25c90a4daa12f2e3258d286cdb16261af2a403458663867522221110ba834a6529010b27460162714a68739537ab895c97c5c9348321490132a933a2412ab220889b808411902a658b1bd02a242da414b39dd3d0dc9cd45d1c93b62b4d4a070e8c688aa8a22020264640cb2430eb5080caf54d0846f2ea37252f4d73090694d083112b524a242b2408899980832b94840b89d1841221ab92d4b13c5a45d3ce35cb55e29d2165cb089dcd2989122ed620c44494dc041cc9aae2c4719425d0232d1d69248f04a8f2726991a294a4d15e7033334256448811bc2201715645891500322083439827a6cb54997216aa8c9a9763746a8c14120038955547932222745a1186933301094675b1289c330652023534b1a897667a948bccba7c1482456b9a05446b08888cd925dac1025a1470a1ee9500e84824c5922a5d6e8d625d0def1a1cd94863093384a65557700002a3244425325391012686780b5b041c351947942c3986ba57cba8a2c7389a6b63a74a816269a51aad5491104444dcc9a0aa2a4041d4c96530460cc15011d72c9a2a72deb2dd8de1ae24ab1ad08f2a84880014820012880022840024280004220002280022240028292504400425414000412000411000410800214a2080084a1c191112aab9a2208c5300809c1a8abb591049a84c1223d5cc21e5d64b3cbc0d3533dace125d4d110200224cccc8889461c5110269c55ae10408c188e0e9480aa6d9d6326a05da252c5669194d1ee303333222276496445505a56413c510c22b830a032b068b457917a86919a74189a78821638e2090002088002084000ca22132c1a9b3ba1a98888082c91021c88d44e0219dc3d0b54bac532dcdb2945393525b213dca10420002499095a6555521159c444cc040e10811e045d8e80971cd2e1b16e69e6989e06b1326a2da94ace60508400424d899668d495219d10444c040d48b190606a421196c15ae589d0f22ae61ce26b09ede5151f2e587662585352444511010239326b4a9187b06506848938b672a7a538b1ca71b47a5439881282400082200082100082200242949d4ccce51109e085a1d8041c950ae2516cce8150128c986a62e605c9985e2d6b05a6f0d6ea58363322544476356101054852439a891a09347b0261b7a89b7635a8617254b86c32b88820840004911152b8888c2c433b0248531a9d8ca1a1582a1089644851bb54c3b285e433c9859328d4704e44c88aaa8f12224c6c0206f68af02b24341384a0497426f0d2cf074d15367094d4496720282200212a0a0002090002088000ca8820021296a50f448ccd2222666406097350e63246a380ac16ce2ca31492ea57148858f1458eb2f0d7283a2211111c1a2aa880809b3b25a9b391502184c12d44b8b25cb8d41dcabc5cb19254c41048001044000455da9112ee609d9d9540c1c6086ce4616900b2ac2d32494d1a99c8660d9e68da1519486303772466555543939813401013872065ba8a749075586cb791264aa291b34c6829abc248b90124924280004240004220003292492954877686ccba51111477333322224012459081a3713270c23c70b745a986bc6b5a4898ba46a85b96562c3ac12444879951a133522268457360206521ab2314b3904104893c6897c5ab7b6c81ca7bca9857953679c20840004aaa92199a13aa09c9808218b155bcc4b044aa031aac0923b54963cbb450d5943a9bdd4504aaa8684c8ace2ac6602064284170d32e700a96e94ae2d4a5304739522cf1914d88b671828ab78362911a750003322211404896a47051302347119c2726c58b9a797a5385ab8c6c56b813929c0911194c9565c610cc0408c5896a26d2cc1d1501aa1e9460a6e5f19485da0de62d928e285332ccd111294862c62c86e4444c80248eab350018e05304f6d370c2f79496f50663498a374a78a4797482ccbc2351aaab0b8a22199808531110431ba238499ce229c8db5450ac3c8e4515e45b2b254ca092511076ab5668892c222e666444024eac3149820641125300806ed358a76a8f1396f4ccb7953684f13c13343aa22ba0a89998083a92950254b184b225c1c5bc8e29355bca094d439dd4b1a5c450d138b230e6ae22006664448050d4148a260c658c843686ea0f63136c2f7530ad2eb57063792825882a4443956367111a223501b53218bc60102768408726436b58a979c9ca7b574c3b94289a9609d259955214584cc041924dc901629cc29168e50a072d89ead46589e32e0e54a8e1050032e30cf2d64422666008a6d64b48e54206528e078e82d8b7512f374cb20d502b850e0d92429ac34b43b88a200a0a991944b802a012b5233b8b54149db3ac2559dc54a9b4d4010f30f2b76cd896c2226666444492c0254e8af00226641564166d309390eb5762ecb55388d3098aa85954c265459847ba6a11115433332222a6ba0126798780a343205b23590c0a46cb56bc784594c86b7a9c8942b3a81955aa26a6044590cccc8889e5004255d5200498ded488328ec9e192ea5af122861d1eea19690f270493d243b32acc58888a3199991112480822bd040c9b1b5a1118345925cbe2d34ae5243de4d45cababb11d210cf30759432000064442228a906ad48c02464192224860eb6f1952d14d6f32af58e6ce616528343d52cd4a888b21999911153a0084ac3a4009318241165d1d950cabc3adb24ce5b23d62b2b39dce1512c66ef14222686cc84444748024ca329122e0c560e5606b406a8d15376af2f7088b7350a658d38212000211000114a55215199e1e844455548888cce92540491a619c28d448f240c1af02add18d1d6f22f11ea66f229e0970ea0586b9bb6582221110000333a97414b2a675421130293b3702b0a857c39187b689a57986a5683a09c1cd66a1a3180000cc444488aa1f10120de6914304c59148b2c6c699d60a2e8d5a62dde6e9958e8a67842200012924b9945678a7b611115452222333ba745012b698680a3512309832c0c0bca47698ab53475bca78ca6492473ac125ed16e22584445108888cce695c04a5ae159c2a108c260cb03026919e2994ef1e6956eb19e090de80485849776a611115422223336b44012a7958780c352b0833290c069b4c7a8b6a3ab5c4769b5924aba01612dd3255e40000444ccc88a6a271819d2e29180e840c548b04eca62d14e89c56e6a1e126e95c4b2288486748aaad372222268844446cc77093500246b0eae0d6825006ac4a18079294f6d72f949518d15378f2498f5c29259384a728111166633374a722901048556891ba61302a063b237ab9482547cab49ca57b8952763a01d916122a8444514888cce1940660ddd5a404c90ac0ce602c2295ed1ab0a9ae152a59dd16ca5041400e41400d42400042200022800d22400d62924928280008240008220008210004295554cc4d0c529c884a6c082119d4c99eca025442f0d724691a2921e45a470e925eda9c552250333322625244856010456612941730783930a24ca1875958b479796a289657b52a8862090002088002084000ca4a1b31b292c088aa008291b954093a085e2304b458dcc3c54a2c9c2d3b193d49a32bc510440010420004515550cc8995e0445650c041d0e09804a244e6d4828f1ea515d91e9af1aa1d2a1a4a0ca6e40821000124e88aab10d262228e66021064c58a26d566a09018b3296594ed30e94f632f26d450494b1c23922aac529b888ca4198083b1110509cc89b0256429dbe35c534c3a52413cddb29aa1d64809282800082200082100032a8aa457264708e222d2e0204c286b62c79500ea606a48d4f731348d4f725890ed345098b20411000410800114a47333352561594010128a623b52647890430936581b5ca4981567a9278b743ba8420840004bba921c1a22aa09b18081b092953cb53404dba381adc24d326348ad40c3954c2a5943022234ac000f10f3444726ea56c8260532846c2018a3094caf18f752f08d6b04ac097102b45222239b931588d4d911bc8081bab4230b9561025385e2158ac49bc9b454ac31d48e2a94624d09246a48d30e5066222a8acc8ce40209424e1038b6d36b8f40c7352907654a69172f971452e6a54d30410800096627b5445348513301065225207839a3906448b6b491587a794198a1c7239634ab841d8651e4d9088440014ae5c8e29948c542e04c6d4212a61da70c4f1a6903119c072a186887535b5443a5419733422201267ab968ba10c320852a9041c689778915bc64c7a39c32b6941399baaccc51430b0a221980a0baa9154c001a061c9b22d343e15bde30c55b15c54aa14bc70aaa904ccee22660262e8c48530ec0a680ad4a0e348536cf2a73511346ae550f8214000211000114001112001214924924b9b45858a296611115543333220138b740917051365b02b356aba64c89786ca7c2a984a27c9632cba22084000493aca3494439a08ab1980811a294009c35185bc5e31e2cd2093b4dd40adb3ce22d5a2d4c712888ab04ca8c2228c6660262ae44b43601261084e6b56f0d493790d53344cf196ad864f1201d313bc14b2a42888bba2219980832959040a639a381c9e5ba0d2e433564d14db4492dd42c1dd4d09282800082400082200032444468ce8690aa2934e02028ce6b9374e411248580ca32a74f0d68b315827716cec64b31c41200041100011334364762655113010284742571893180a3630654159ba9b58a64279a897693278220880004911102232b42c88a2a18d083a3b4909a980459311a4a2c843d5ce4532cbc5d6532394404aa49326cf0ee2a680202846c52034ca88124cb7316d4e2693570cf1578f4704a730c35534aaabd43b8a30a19999111320090bcac4c38019d952901ac5b2565cd3420b65a4a5bce42931e501110f556eb30686c222874c44448c025268eb0e022d5850040b532878f56ca793770f8d66a98a4d3940184003094888caab26ce8222f49134a44446024330f38c2180a4086516b87156ed927754d178ef28c716654b3c4c2dbb2b53cc0001911088a014c29b52a02099635b891b24549bacd45b3add4e00c3c118c8061000425247688710caaee22228644448aa0214728d2024b04f88aa050f490c75396f6d56f527370d8c6945342dca2c3133a88a1b98080a1929580b94984231cc552452893b3de2454b65d1b229c4310ce46665472a2230aa6888020d0f244e02b2cb6914814728b638f74d18f2d2506af465892043cb451e50c80001911088aa2c3b1a5328109958308a91823dc654b4a3d44e3639db81d948090500284a485000084800084400084801485248800a48200a2355167132688882d62ca8aa444466c02530af15380ea05524b80869630d588d792e3678ecd076f4e46b54c241005098bac97ca870003322221111a988462975364605323041124c0a1b9509b87a35a9cb886ba75702199e3160edae158000cc88884446a1f124ace5dd1428c8c104408d2c6a55a021729da6d69e6a1958a0427842200013106af52712e848222aa4a6cc732b72802108d240e8236ac114d969346f890558f646b3757446f9184cb4c2bbc555932911888a331a39a498bd28085a9ccc0130bb043cbe5b4e21c515da0ac552659d162b2936252085000084400045000444800485276786888c7959a4111333322226460129745578011a32a7020c83b6b794c9cbaac694b4b6c5a5423ba22a1a61a56a9c5050cccc88899200485d955e680e0cb28080e6ad92e5f2d05232551ad5e158ace603793a5b9b50003322221111a7481b37656450c32104c10c24ba9857093a68a7978a956621b09612288001129249249244000a42000a41000994924b8e52d28cf48aaa888222266664020f30149623867210c472b6990ca974ee5538b14c4f8c515792a4774c112b234a222c23b08899980829c94038c09b9851251e5a535a2cbc2dd3463dd2cb13c56124dcb0666692a888cc902f14444020caeb20d954464126864d6f8368eb1514a2d23138f77304684f72c642ce55dddc94291108880019a08433d2290989a0313d9821148639b4ac351be542cb5d4abc3cb64f0925337b48a2223750004845691013567ab06c4099813212434278ba59659b489a76cc857ab3b4269a0888a144445d619d800e42101506e68cd080d884b29c16e1d992e2a61d599e516895c72302556962a4458467133010234820a4a876939054b735b81952a631ab1bc85617899453b8c089d5199111610584cc04194e094262dce4c2891f15285d1a26eeb246589e16f0ec90ea30489110d8c955529e1e44448cc042a0993216c4e4c191420f1ed9f1096aadda2649a9ec625d64eae68453566422257731163010183425072b1366095286a7951843b489ac9ba574c7898629b8c0888b2844461de2d800e421d11465d8cd280d484288ad5a6132aa619d692615dac9c0563048400148200122eb33175110ce2223248cc486475280264a8af02d802d4130720d61528f0526b78e49747894f6acb06594c24100089665845a79bc96111154422223335a74012567868093412306b32b0c05b94a7c8ac43b759a8786ca99a273aa1543c54b2aabb888894a133211994a500992a43c0ad80b06429e03db121d35c64d951bd23ca364dd29b65d40f4aed96cb340004442222666d50808c4af0a8064029246643162d58f712b58c7358d134b6ee71633c2490800290400245e1d5568e9260d1084445588e88d48042dda62507059581e81d66e8cadd194e4ae28a0f2c9b1225d0eae984820011252af4af57920000444666223350808eacd0a818240790228796530eb675642d74f310b572ce24c73c22c1bb355d0888bab999a2264920084d114040d5b8982e229c91e2cdc34ba2b4364bdb5462d3211cf09244000a41000914943b44b252bcaaa220888999911009ba99042090b59e381203cd2cb425d65d63365c54d32cdc39a61500d12d0e2b36ae22200066448050d4548a3400686f624296e04d187278af70b52cb52f70a38d283b99432512ca929c08b31923808411ac85acd0b3b0392632a45c8a651e5e1c55cba64dd51259cc092aa93b45211a2224089b0080ca9153a1c0ab182d05b4e5b50c493cd39b43de1da3c2a14e481130cc66b0a282880202a6c6512e74c4e05060d72e8b96c394497314f6ae8a8c53044b32dc11299108820a3849cc2290c0858231139b1db4c52bb832a9cbdd2834153c109040022625dadeaf140000ccc8884466a10125499d50304c08e0450e68a6e958ed605a2ea721d6e99c609a705a538766a911114824924524a2201043637671b98108565039b548b2c7a9a4579ca8273bc83926b9e124880014840012292492cb2c11131998888a2aab9b00839224d8d1a8e38490591d2a452de4b1b3c55e43b45cb5211aa54d104472666a886c22caa02e2ce84f1578204a046c1606a833153094d766b0d28f51846b118265247372561113443801056342071894188067a7c59a7245b98625b9a3a9b6283b34a98c0d510d95464500405490c94249d1e2570115a065a08dea0f1a9eadaa0dd8ee5f073745835691116442901083763a0126471947805bb953b9624ac582368a92b5a2742ca8c2a9d55499d111224465648804058ccd830ac6d552a0815125c4ae2dd1b0aa31e4e9da1d498e5048a64cc8c70b6222eee8732020a86454c314f240ead20d6ea765098c8e3178b51386958d175281aab31a24408bb98080a19314d8d3bad032a0344522c91de390c2dcd4339c1925c112c52670c5176222000664480b18ab48c20802662e84c76eb8f3174d054ed3314f9242e65792824200089a254658767711155364422279301084331a019b5249a8204ac27536b8962bcab896357b96856c49c12d4a42331db888892291993293a80811cbc4809da09a533025db15ba9c54bb62514c2cbde4422bd4f17352b177044400066622334e80d66acf0a842046e822469692d4ae541630b34f314cac30e72824f24b66771492cc4c22228848af70f96ee021074412d822ec8c0a6b0989794af307256b53718ce735846a4995c248200112a25e6ad5d6088884444000ce69312d9d8d5083070c05acc4a8654ea1ed421e256adaa5e16082da68535866342a444111635010167322ba492159085456a88bc7699bc3c78239789b743ab8a19d29295c444510c8894de0c06691a0da404a104a41568281cdaad616cacde4d1e2d9916ca48765ba484968643151122247b5367010823530a89112b20547b9cab973a65167844ca83a6bc99452ca012492200052100048b33346199a2d1221888892aac99418084395b020a8ce28531be362955c2bca463dcd54941dba54d91d453090800225110e1a56284445cd08889515d004958dda2842cc4adcc25b029672a0df165a2e5711ea2e58caae70acc6768b97a00002221111335a8940453983460b220124c531cb15cb98a76a872956b86a9b776831a025d61a9125844455488ccd1ed9e5c042e094a0050c9c4f1d12cf2ada268db26a1272d9ea15a68d0b2804910002252b33aa984944441366122131306267257804056ba2c307ac943c169b85a851b98a1745b8513c79826c8d90c954d10445988e0040d509e71d0605a5814c3152eb2611caaeade21b0a5d609ea385552747496346111363010385422974191520a54879a3762a8bca8366a7bc69a564b88a10d29e55c444510c8894d60c04a58a1dae842d048116680114e62de1aa5d64ce2d9e9893224841400f41400d229248400148200122924b4e72d28d70eaaa888222244446020f3101482433858156692578cae94e76d2b14c6f8d90775247154426552687842554441113a010673920b41a1393b05848558267ca627bac8b4993a27b75496900ddd18d115514440411488c8296445a681d219625920dd8e2a6c4adade4dd4e8a0033336844446911178922201095785401b2713206343423bca596869a5b6a897b7c82a245b92129b2243436678577781113456010382b90c71a1c9480266a4ba592385b4cb935ac86759a2465a981c94991111a145058cc04058d5c82e4e2adce4092ad46589e1aa61d72a11ade54930e20752564492455641733013763282a509176030b54ba59a61784c96c14829bc89b328a8811d9122a1b334ac4440889a2100849bb3d643b0a5a04130624dad39929d94d4de53a8c29b124e4c04444d4222310f0ec007200e988a372866a406a424d0f2b497530cead73156ce4ec2910241000894668a5b97a87611115452222333a7012984638607c512036c32b0cb7489aa95b4a57b9786ac49423ba2129d91564e1e044455108888cce6e004a519a9e02cd0496e80c15f169326e722cd5b1e6da329e8965a88482001288013229226677795835455831111443620102a887b05141674b69207a96c2ba3ac238395cb3a4895743bc9a1598e5210d5510445cc040c9d88a191c46a42d902d6e6149cf218cee62b2ae569509e20737862a4594b4321186365720104a3329b04a91c66c75506bc28ab9c779548c8139aca65b2942051c5d5d69a0888d10e4d40a6ce71841ca950b2681551c0c5aa2e2c56a05ed8e1318532e40492492200052080048a499a18d110e4dc94ddc844455548d8041ce0af1d445a942d8c2916a24a9d32d26f1b20a6caf2a624d322902265a694445847611133301035982504b117a3082443bac67859abb76a9a62789c56824c39215d668991a091d5110444ccdd8041da14a1506c4e8c315826958712ce5f2aaca61ee0a5ab090ee6849142232b139ba44088a33128082b921d40bcb0da832381b43c1da152e1cc492d1dd65cdb262ca0e8c4b06ac888f622020ae64648d67235100981308ad64735138ea2b6c24cf0e55308229ab321112bb988b18080c1a49283958c3304a94b39a8d235c4d254abdd5c243161c404444d02222c0f2f0009394e6c6a4d22886408a42f00f71526cb4b0f21516ad82a07710241000894e886f8b938d62222f08c444674c024cf06b2a116825409869818d2f048ed571752ad4b6731649273c52c31412cbd08001108899a0242b1b52a04895891b39a10c3e52ccbc2b3c54d985cb8959c8092f2515619e5c44455108888ccd70049920ee1c28d04942ccc942d5ed261aa9f19a32b25eae2509aa80b9aca5c6862221110000333a7420b153a754261301734304bba92586987b85977a689568019961208004a200488ddbc53b21aa2a22a088891119b5b00943cad4d20805e12db1852de133c4c1d62b4a46339cdd391e450091000251000a45626a992a721551104444ccc88a600428dc98190c45c8c0a8928f26e151f1ae1b1ee261966de951ee8048200128801124800532cc4d128886ae66482222aa4ac908021074e40e6a234cb20c8d39918f75336517912ea94e76546591402440009440011240011986897a3335654553111122224343010468798951c1b720a830a2a4a579b6cb6a47b4c3957b865328a012492492664a2dd3cbb0888a221111199d4abba8095342b3839a09186599586056234c4db529dcabc52c64b3c2151d6090b28b5530c222288444466734a8a0250d2aece186846116656181348cf14d8772b4f0b592cf164e7442221aab5c30888aa12911ba1aa550092b139c50d0493ca004ad581e435cab3de43e5425c1b3b11ce500a552959e1e4c4445108cc9dca14a4a80431a158286dd04c11dd2b24e0ed16a5b2ec962a4a0eda994b2e90a5689649a113177222444555a0108632310a147720544295576b899ca68b3cb7b6c9a385423961a21915edd44445990ccc88aa1191c04256a141c6ad84c0aca0f2caad925e248e711ead1eb1594cb2688999868a56333321114624a246215a010657287831a19039ba08c934bc75a625ac8b4762b453754978a212444357a696811113342222a496489a7012689535708a312b049a70c09c876cba75b796c54385ba8236ba61a252965c95494445c90cdead2804dda520da1470290214c2ec1daa69d88a51ef328a5a248ee260567a76959000011122244a589a30352876836024102154412b7a8b15b9a649ab5879ab6719b898124443a895771111634222254564779012573868a1703120c4b9800a5ca6b36b59a8b9584673c9724baa21d0d4ed668000088844512962ad8994e1de0d8084844115142c2a70566add26e2a0ea6ddd260e604869372ac2222886444a6b060212c4f0d7825082409612d48a6d1970f52eb26770b4eca745244ab1a222188891129ac18093b14430dd2588102d483862bda43cd3ca99b2454b11c5c4092492b12594d3bc40888aa31999d232b30082cb923c0e1c8985ab81dc5d3c629354c2515e2b5624914a41d1176d934ad7244422200006672e90164ce2e8a46260436860857512b30b4e716b4f50d2aca0392c2c441d1c93288889a3b3a59232200832bc154d0b91b85c1041b45b2cb59c95a64d24dd2ba9a63cd1776b0cb53600006622224450f280306ecae8a06462c964430975873192b45350ceb734cc42f1306536434bc380000889999115456201cb9d0aa30128818a1158a54dc2dbb12b55cc433dd2b994acd082802082801e4621969966e00000ccc8884465d012c9d8dd14084c08e0464cae9ed65ad68626e9daa6158631e5841400e41400d24800d32b574c8d270222288a44446aea024c72e95340f0824094678178b0cea76d11738a98f12c65352c24924ad22e4bdbb0888a221111199caa2b8094b429b3841a090651995864da3545364dd2bc4ae45b3c613d530ae93312de5e80000888444ccea29819d160d51804c80708cda06ea4865d2d6e9e2612a6d5c8572687a425479911114522233365010746a35690183428b3302bb6c87a98785a75496a8745628e159e61225d04445554ccc8892a404a0e99d19c0ed44c940820f1326ae25ae2e9da9e6d1a0932a602480051267068c8ae6c444507022226a888a0414cf330c0583042187574298ecb4b68f68b12b2f6d922779381240010946837a597811113342222549470105796b60812c312a03b5a29b8743a76a5a5984987b6632bc98120a00489490a00250880248a491000290800290400290801285e5d5568e9224d1084445588e88d48042dda22507059581e81d62e8e6dd194e0ae68a4f2c9b1261d0aae9848200112f0eaab469866888222cd30e46a4c02117256148422cc8eb14a98e78cf72b590e713585672d56a725403c0de0bdc480002221999114c3d4aa2c0d330a849219ac111e0584bd459c5b0b9524bb8dd4b3101d500844012261a6a68d615cddc4444889118d92a61c048d590821c7066c9d8101daed724d52a3272a0eea56f2158ad29849995ca2a4e4444549dcccd114aa68c041914a02064dc70d1a11dadd720e98ae91e66eb28a56e189d2e8864832779211195553334477630101952640b15a5339c747b7aab3698c6b2248a69a82b824bc962250d1e1c8888d9995444e2924082066e8dc0859a49684572d8d5219e1e9662d2ade4d12cf1658493bdc4b2ad3da22130888c11a92c99c940083a1b58520a8c6423aad424de193d65349349e59b55e13a964d4092200044a44f2908e6d0aaaa2222664440a086ed12c0a742b66284098f6f2749453718d7374f0c830c52444329aba49a22088b3298082b1199155a588b434503b20cdc4badc54ae13c9d3a4e1440ee6b16a74444422260082926d18d48a4023006f20f14f52c6b35610af2cb84c4f790c49bc35d230888baaa411134009239ad31cd88528a4d12b803254bad91c24c1cbb5d135c47092410008976688334744443111152523730122568958941006a5063b8c7ca96a78b2bc7a93b49ac63495960d9d90e104445998888e554040e151095c06c9848166a2d6e9ce268cda9e5e2d2919f0a309b3488761111545343229301094572867815251b0b823cb9a2646a9a8793c6547643798c15ee914ced888891105984c4c45c08295e660208591c992ce6b1cf22d5a8e16de6865a1314c72a68 []
private def s4 : State := ⟨[3074,800,225,31],(readVec13 [0x488242120889044422110a084842220c10508243081820c085102841410920488242114089044421810a0849810c046012821408,0x12106403101840c105402901440a1484241120490144422111048814242111084841414209104482140c20510248112841410a04,0xa405102841410940490244]),(selectMasks 0x37effdc3fffdfe4f8f80 initialPairs)⟩
private def t4 := readTree 290 0xa08002a02002a04002a04007a0200c52885001c8480308a22800022400022200022400722200c528a20004a10004a08004a1001ca080314a44000a42000a4100094400114100114200121400021200021100011400111100111200110c00110900110a001794a05001e0480088a505000104800104400104200104800f044004c5288800188400188200188100188400788200262acaa8868669044440206a82e4d4a412a61308465756312ed930f82cb502d6e8739570ece95393044080089633724224243556901011a4985765b034098252c3b5968a378671a24b4ab97537986a732ab9410d108889a5cd15de0040c651d44a8a813019ca2d0aae2594f3216e4d18c5a1ed66a2555e5ae58821000128666aaa32a27508cc644900408374c524d614e620ca8a62f0546d370f8353693178ad2f17958270f40284400784200222a22000621000620800621001e2080094a2aa9191919aa38080b118bb435044a9d01229a3cdd2a4655b9e14b4a458b3d44b92294dc804f686664c6aac2020248e62b36f20a87006aa76d29024f5650f4c934570cf914d08d53183232939aaa122a08808219034898c3d032b4ba592c3929cdd51c23394c8c561d5c3bad5cc809414000412000410800412003a1486884aaae4c468672f2b402144692c35780b085120a686b0d6f854d96e2690330d4e3916cf64b533c21bd11112b29a224008198d2b5893905d284c12213c324e1ddbcc31ad0d4c3b643acb22d481042000248889000444522a19d80e4e114c685654010c871c09caea61d9141a6e2a6b21d99e96f0992f258508800e254e965d11050d5599c8080cc551885e241d9502115b228a4ef0646e08dea5e861b2a5e916da50555442684658110131432876700923a54094ba51238697b68b759c628baac7254b9a881414000412000411000412003c1100129511000310800310400310800f104004a5a449a2091110cccc1698614d1c8400ee52c120dce5499e861c855b2adae855e48a61d2a6e25063332222585344410101673b457622a035098244398a6173ba761b859b594688a97524a99015121c9ccd8915548015c404d0c6d82425f2850e19d49618a926f26e8a1f19c2e9a230a6950ee60485000084800084400045000444400444800443000442400442800460800f45242003894941001c4a4a05001c4a4a0a000209000208800208400209001d4a510800e2510d0a089494dd9d984040c4a99652c19d156409ee09c5aea0e4eb224ad65f0d2a05a69f116a2603884222255436a401016195a57220a8507829b626891734a34b96534c75984a6377a3988e0dea88889550cda0040d856a1148826941e0a519e604dd929a5069ce1c7114ee196e8a623882200082100022aaa4888684ea2227260206c5482cf22112a8108aa970556ed38e2714d734e64d1654eea5352841080009508800e24888951995260c445b1006a6dd4840f040dc94a982e00e915a25ead91e60d271a1d28d65960a58557247639951148010213250189870a5668a9734ba73482c136a454c926734599c5b28a18911d559de6044550ccc040c882066d44d691d00ea596a11eda492e4a31a9ab22de326dc9a8e6044ee6532ad06c8a222ee88866020c4410294f28b2f06e1298734a4d79076c394d7950b5166b2a4975401b99c3d52ab30b0a200a211944812b9a481a81db350abc514d8c3cda33d42ce433ad34dc709414000412000410800412003a1c7c9a86667b19522233303412a6823530140c602c657b5b4a18794568a791815b79ba489a7b89820840004bab921c1a22aa09b18081929054d5b445cba381aa3590a4d3433a8e18e348c3954baa35470a4aa886c48d22eca660202e8500f2ca6610a8ea94a56522cf154d7025394737714728757204159a93bc34ab2088bba22199808091040b239a381c9d63a23c9355c2e54a9365c345d4ae52c2d9ce5110f30f2b4999894c22266664444932c02550b0e0226785604c0792068f30cb576cf49142ed6ad368aea49935824a05001c4bd42cc3b4aa1b1b088a1a211110083d8c032092029313649ca15d4e43a99ac525be3e535464daac9dd5214e711022339844c8ca8ca8040f427524cf1181620631930c878b52ea924f6b2e88b674c2ca873029e12239bcc2c30a32d911b1808415e38452514a63985a611de0acd1332cb89c543c8ab55d1acdce089ce1d09661519845110cc0418c4a0194692f0e4c0a58e29672ca1e4add62b1dad6f2916529e58222555897837616144014c533298700240a29645c526a1b8397187a36bcc697ba5438a8c0c20008c100088c9bb245b45a388889991112aaabcb480824b040d299283d2c9d9495bdb4c6255bc1e2346251d365bc21d12d6085000084800084400045000444400444800443000442400442800525248801648401622940900b09a8c5857996664614b1333322224012457786b03326092035695048197abcb1a548ac84971c8b7a5623ca619e1924c88ea896415111dd4405d8cc60ae512a5c9c852a1282d8f2141a16e56af142e2598cb1e68575a74268969161744433301365220869744305835b09a417c8b2a69b6a85a17928cab4523bc9812100344cb3c32c44d088b2199991113d4a0084ba2840d31dd141601cd91bb44a650de3aca32dc25d3ab29de1510e90ad666b2444ce23228868d10af4040c2641852e36a86820d1068d12f74b96d4e6b52f6b7319558e294c2244007128860008848008850008a20004a10004a1001d8a424007129222003894922000521000520800521001d0a4a05001c4a504800e2522222c61999ab534b3408891100813d83098ba10321a1951a2c50be4ade2dcb3c5565cac2e5c4bbb451530696b03292ae44442220d5074ac40e26043721424f249786ceb06d50e92b0ed8a93687229912812aacb12322c2230889998081392823889d1842a21adc2c55cb96309d5cbd5c4b14b43dd3b25e4d0c4cd0664eeaa28269148a020684d832b157560ce06aead285078f6834f24d0a5792783096f14d3412acb9c92343d4222088999aa8083910420d89a9d82a2a1d29d4b6593c60c4bb4c5363b4c55e392365109412003894a11001c49999baa9111244db208b8080b4ae45109d84499102e11dcc3a2d335bcd24620abd23b4c1ba634c0aaa4666ed0888f020204c656a83033480a60a6988ce251357134aed52f14ed73126ec5182929a22333ab88d28080921b58bc491852a0423acd5b1e44941b92cdd548bd5b4122b44614cc2aa444466e92cf6080f0a25919348a126c40a624ec3531966970af46f882d7306ac43201111338888dbd4a4001cac23a891a0a1001b10841d9d3e34adc5d2cc23b3064633832bdd480a09001c4a3332bbbc389108889a9a2d8181a14b8c49d581633b0390ae5c2b254ae51a44dc2d4de58cc520964f044459422230ef16c00721088a32ec669406a42144436ad30994e0930d530ceaaed654e2b20241000894e66694850c6eccca222529512b128a021048e6d6239580700c8766d12af65952f4b648b356ea52cf98490b5843c4acc9a5251088aa293b91999008231304de0bad844b9cc1ac412565a28b5d543de212b1d3b3d1ad10941001c4b9baa25533464088892b942212992d1808131de0b438a05bb03a44c2129cd65b2cd1dc63d5ce1e4ad5b5292570889326b18d6eca0004444e8ae8ca202c6e753000843892252d784eb566d908eb714d952b50f6668a5548244000a41000944002942002a14a0480144a4a295994da6a208d0c4445d1c80410ca60c645c9c3182da28d896e28d26d5d2712296dd96e70959ef280821005128ca50666c8222b32ec020ca46843792e2108604946eb374cf90930b70e4c9914ae50b277201a33ccaaa21aa0889a00821913cad889903b285252b3453cda945cbb1e49343e454db2c5481391770a4ed4e22200066448276ad4a820e1026128496d242658a130b46f0f524cd0f52ae52d730253612d90c114e44422266084742f4a850e3646a2808ce0ced93156b00b472578cd920b12274b2c1111ba221c0b8c2a8080a9b5492565e32812031218b4dd39c22c95cbc1bc34d613c2c406aa886891322ee6020264c48b56eea40ca8097316d5306a51632cae4310ce7868d50c431c39bbbb32a226464ad58204110bb228e5a0653d84b4b90dc1cd2c1bc8d29b50c195a9b290cc091000290800290800e50802a852502800e261add9d16516951104444ccc8880494ca010044d8de80b1ee6915ab1226eae59721ee5d5ae26b1d08f290536122b0410ea4442226608d906f4a854c2726284042824ed93156b216eb930c0cf40b300a772c4b49b1442aa0a0a0080a1994c3d133982cc05aaca33995d41535bc8c512e522a364c309d8dca2526ad508c45d60d880418ca6c12a460a31a58215514e1eaf0b1e96d24f19c7292e916ce68437685557463114301243282b750a18008755c965c32674a9a798c64b961a939a6b3881422003c1200ac120039954811122248b6664390304215216b39560782a01789738c459bb759348a8ac47a6bc6a2190262598cd615050500404c8ca61ce99c82e4c1ad9d2d4a29f15231a45692d5d151b261848800148200128800228400224800224400263776d335528b8488622224aa64650c602050d5290236eae1741396b846d8b0e906e592d9472e6d0974e94ad58221800221200221400232924924339455869aa111134422223973ab74870123875607b412a0359250c093c5487b6a68bc4b9a6c57cb9688b26cb215d0e1cd2644445608889111995b3004958dc1c72a0aac190a01902b256ce6de1694ee922ce729ce09ae984879a595b8811113422223663ba7480123476580bc42a67062a8c093cb49576b98354a3c879abc59726ca8111004111003c8a529cab3938888a2c911233242c3808241c03896489053351943122b5e4daba4d29de4bd2be599cb4552095a168e65dac4444d54889d10e6d95a8042608c285314482e530af09cead591e25e96ddb291a1f0ea2ce52a83080051290c8eb4d562222a8666444d7480254d0af0e076a650040e7920d729590f7927536a8b2d712475938254a2cc3c50888aa21999112cd323c0082bb3040d9209851161d5962d4a45b3cbc62a5649b4e3dc3ca31d4084801c84801a49000a48801a862211e9ddd844465498d48ca4d498040e515e0596858321c2daf1e688ed0c9e72950ee98a712a124b2290248002244002231986a6d76d0222266844454972c9098e024d2b6ae13662541974e18157890d2af3486ce94b0870f8b046d35810c00110900110a001194848014254a9cdb29d50b0bbb921119c2db45508b20082a14048d389403d9b956152da364de4a2bb4e429c5c9b251b265714d2cb2b4222000888667314f2243768cf04a260280466e0548534b70d0b2f616ae6ed134ac07093812400112200111749b85a6a66611122224433334790108745509611326035482326a7c869ba788c49ba7ba9c55a32ba0110c00110900110a001144000a1490a00510900508a482014129220005210005208004ca50240282525a8476599a8611112222777003100544619321c732902733729684a5cba5b8968cab04b84c65589c7a20d19e655510d50444d00410c8a5d4684d81d94312095aa1ca56ee2698f18a29ede269662e406c80a819a53711100033224b2b67a4517406830612104903c9b259853a682b957687a957513c9815c2199133442d3b88891b200843aacdb8e0b99843051c2352cda133a1354d9cde622d14c312ccc0aaae8888ec34306020c64c48151706a60a8a984e35124cf76e6d2a253194e6b28d70c250500290480284629159499910cccc4440404949a8ca455c0e9a0151d1e9a0ae7261ade951e26d29cd30ee64082401412644aaaa9088822020e6c64c0830264e04b2aeb282736d24f715712d4f490cb68d5082aa9b9114b2308a300c0a1993c0148d2c8292e0202339dc4d48e2b451bcba532995bc409080029040024599a652a5dc444590c90c98c990c040a156686ae05c1a82d5ee1c8de2b190cb290cb2e4e271155932e884ceeca9134e80000444666222b3513602b08c8c1664064ea26576f8b2ed194930af87582515928ce25074c2b543acd32088800199911354c581b2c422a0805989394b8de3b3cc52e25318cb21454e22b98c94e084801a25522b95b4640888ba93999a24a955a18084a93040db3989bcb21d5e1ce45d22d3e4c1424e3d142db313e254148d6d5090000044422267314f2a1972ee68a02440246a6a36ad290d470d29634964ed1348d02f338249244000a41000914cd2f475268866622228aa4496e024f04b3478210aa0d640d860956e712b70ece57592d49371086b9401aac49b23a2220889b28080993155a3d0ac042cac922e13439d4cde1c49533e23db9a35c7090400225192a9a24444510c9cc8c9a8c040965d66061d05c1282b2ad098ee258ad6ce49a0d6619d50ede607a585769a0000222111335a98840bb7365460122012a4341a345ca897b6b98193828569a7791639c1208004a200448bb533ac2aaaa08889991344a0084211a502898931cd9645e2b5d4b9c5a54b4539232d4bbac91cc0910002510004469d9ce4d10ccc444514891eac0499624a24d4429d698822c0d1ee4f195ed5aa3271d26a18cb2e6021800221200221400232921400a21200a1188519596a60000222444333a65969b8b70cac15170432043873274b78a61cb26598a45ba193956b818c423ac1090050488ad2d30b0000111199a2532ccb4db8654dac0b81910190ba39dbc524934c0d1adb4524ab458c28da510cccb710e4223268468484c6948aee02052a270e3592c0ed14b8d365673196f506a857492f56ab871744003 []
private def s3 : State := ⟨[5124,3074,800,225,31],(readVec13 [0x82841220850308144089420a085022441210904448222110885042421110608284121840c10510284124091045022410c0851810,0x2901440a1050425012409104841900c406103041500a40510285210904480a2211088814242111082]),(selectMasks 0x27effdc3fffcbe4f8f80 initialPairs)⟩
private def t3 := readTree 671 0x301001c4a2140071288a000089000089001cca28800128400128400732920a00389490a000109000108800109001d0a491000290800290400290800e8622000621000620400522000d21000d20800e0a00020900020840010a000d09000d08800d06000d05000d04800fcb2aaa1a21a41911100841a138b2dc9029c04a12d13cd58b2c533c621c8cd43b0d4bb5d9a63ca090400225241001c14000412000410800214001a12001a11001a0c001a0a001a09001d163372282444356591701036189a42a02934a4025b577915b63845c87678ca92178569362b994120800e0a00020900020840010a000d09000d08800d06000d05000d04800e892a99c2219314c380820a894b3c843aa2d8195399adb4c24513b53c4b13409d4d9925450a0a00020900020840010a000d09000d08800d06000d05000d04800d41001e8aa5c9111199a32304bab880b24d41d38093e19c092121b05ad44e2bc842355b3ae4dd2c5ac394c10500010480010420008500068480068440068300068280068240072521cd56a4c8899d5440418d069895c942242614acd21c6e90e52a2d9e99ca5c4d230965a3842200012924220034180034140034120034880014820016290880204a2555476646433923311120107429381158b03540a735368a94b75c6b9ac71b298aa698b2c42a79a222000620400522002120802109c39112224ab00829990320c5130525214a938dd1bac6328a0c2cbb4b9db423c4dc21108003102002910016904016890010844010c510a155dc8d1004084c91e999668151c150e284ee9956072498e09e6604d9e1d26e10422003418003414003412003482001524b24cd066e8aee2cc888602064430f48d618c4760d348e73714b22b156b296f0314eb2ad0652c4d49abbbbb4308894d12a92144300a4998b8c006285cba53c46395a31e2d4955a3645ad131e5b145ad10c5088ecb310e2224448934b0b22020c6a6e36a43480580490a492f56d91386cf52af6d5136e6d166944244400712906000d05000d04800d22000521000521001d8a504800e2528440071266668aa44448f170ecc20208ac764cca61306440b99452f834a911832e95752e94e2d1290f97302aa9199bb42223c080811b14a408d48429829a29a30b944d5db52bccba153b5cc5a53146111000310800310800e9080108511195cccd950040c4890e4a1e9810c21d1e2695c7218a45a09d6aad5b0655692e610444008126aaa904844b06c22602e68c4f64020c130a5592b4550e8ad7233568627512d4f0908b391c444000c42000a44001a42001a24001a22001b137446552554401016324198863a09450549577b2a136838a72b96b782ca635742984120c001a0a001a090019946d3264b1112a222848a48e02ee6c7221002b8130f6530a484a6d759498d1358e84974a6c937530224001a2200191342435655811401063422817941098450677a4957386a26a87532ab6b3a8532a982106000d05000d04800ccab9a2224aa889b1111bb0093a94348c85954024022a0318d5cbb9ab5cb8e1b5c9d451943c80906000d05000d04800d2200050a94a9b571274811100033226039ac571680b5364121b661258497bac9c743809854a82578372a980d5510d12159a14c040c58891a4a9e4195012de1655c60e8ae294e5ca0ec5db2921a184180034140034120033344cf70ec3200044226668a6f412ac02850204e64e89033750c50ca34f966cb14d36e4721202485000084400045241200348800148200132925050001048001042000651554a48cccca122198d51c04246899e9f1a4214c194a2cd46f291e60851e52e5b1f0c4a928d22e708240008210002244446d0222268eb0ae13886f62922d400ca438408546cf308b35086ad6f5130e6ad50f65204108000922223ba111130094840597b33615812560652142b0a0b7a9843670b896c7844a9378704ca922909d58d95551e15844cc0429209e46c64cc2296c0f30a09d51a6ea5891d8a2e9dee4ecd62a5088400188100148800b48200b82400082100042800b42200b82aaca88866e684444020d06c842f6b4124a730084b43730e330f4cf42cb2f308746498d18209001a4100091333344447aa72b1117622689680102559a178432403a03c45c4875ba6b6a78986192b6985b73692ca01209001894937746caccce8e222b06ae644402108b4c24f021856c560cf26a7358916f4772991246b358948b0540412000410800214005a11005a193362222575443867901045613b857264203509824b7a189619b7a5ab74a69837c324a8c104800c4b334ccc42ba3a90889993293009c23924808b183b44604bd4b2d4d929565a3e5295ad1a3a9c4cc084400025209001a410009124ba56a943522235360687879a1010434138c6ca861239362a2b509c7765048978bc5ca75b42579ba0104800c4ca43a52cb344088b992991940081a130c8db3e2e04304d442d11a4d9ba2d665b992d3da32415cc09209001a4400091492495155c88cccd161da51a8804106d8e7229e4a014c0c954a069d26d99e8526c9d306da1ec94f258333856a8293744a214186920b409c54713b1ba9835c28a607756378959625703652088255d2319691c8884404064da14ae86600de814c990e1e5ad151a1d6470a30e9dd09ae2087887946668513135301214432706a9a0502866cb8557b4931378ba5ca9395c47628478c09488dd10d2545c559804064d082b120ad9c0931a90869ce62d62d9630d8dd662ad4e5e308b887766645831313501214432706a9a05078667b833cb9524a12b8c95ca7c495625478c1ad86a9d1110888cdd961600c24a046cd3294c0a99242890de272d46de5a61d61585e91948650412003126666884ee90c2d71244af0ae0214972a76f3245006e188746f02d72c2b9359744a428d184b15302090018993a7958174851110002233386028a72561400a3263131c6899274ba5498ba8b454a975b715bc98121400021200021200399491000290800290800e652814007129414000412000410800412003a14a8aa445066648aeeccc920206284d4f194112a660c4f8b43168f92f78328b136d5702534ae46d341c9a111142b21a3300818aba33a891051b04c121b4db8e42d5424ab9dc563a5b4295d4c61042000248888ee84444c025210165ecd1856049581948492c282dea610da5c2e0db1e12a4de1c0b2a4847776532855649851133010842209a117a3b075c734637598246ab62589acc968b3a4a352b940c889121555508cd8d444e494040d1db1c6c62ac20942710d629e6d8b2c725ea32ae6991e29099e7088800188400148800348400382800082400042800342400382caaa8688686e44440202d26824ead1404a73008490f972cb4f953686d430f0f2c46b951844cac51dd3b49300019911088ac3c2024d0aa0109e11a488ba99492e3c5d4b433dd1b03e3ab65d351e45314ee6cd08aa69944882224cc4a5134f0020469208b22ecd60eaaed95858b49077156586313731674ee6993542492490a0001090001088000ca492508003504003502003488003482003828000824000821000428003424003422003418003414003412003e2c8e844446708aa020c82ea77644a0870124b5252350ec8ad152e7432ed033506e68b8d18282001a81001a44001a41001c14000412000410800214001a12001a11001a0c001a0a001a09001e92754436362220104151268974902608942a52538a7473b869693758851b373b6a484140800d22000d20800e0a00020900020840010a000d09000d08800d06000d05000d04800f0a44999b2a91138080a1932d8a103d2844991a95cd3b22c55ba38d434c33ca549ae443091000690400705000104800104200085000684800684400683000682800682400765550888e9d1569d00418c455e18a0096c224948d69f24d92e68f192a5d8525ce2d1da2286562334377a811154947257b5590106342a197640c630b93ab38758ac927596ccb1842529b8a842aba2119acdb5cbb250889412213b952c00811a880be4a581e39c5a2a3134c3d2e549435a2e3c4db51b2a51d1105000104800104200085000684800684400683000682800682400726610888dd15459c0418c84d15d8ac228260968a62866cd1f19d6959245d0e2d51a210424000422000229589e71e6706000088444ce1da312ae695902048c40c90c9024522e9d4dea5ac9f061419eae15480da8868435737a911155222449789010736a1019a5250474278a2b9863b47b58c3b96583ba96635249810880004d4391aca313c51a208aaa9b453d3cca008411902608cade43302c5acc35d623955cb0bd9e23cd159c9a32d5093ae63d4c4b4300011088a222c3bb4185ad391832150a161a09ac89ae4bc55b44d2e1084a3c35cd35c10d30ca86c4a8f4222f268aab570c020ec4840375226130b8756a7518d2994cf1318a504696c468f73044dc2b53e4b0000891199ac3c5a01ad10b203e0810a61d924122e3c5d4b4ab8cb9dbd45b4b1c0ace08cdce55496daaa07055c8991131e20ab1c0514c5a46280cb00ed02d6a0ade563329a5ec5c91a5ca5a2a91af2b87599b337228511134664924244801075956014a3168b92903a83a4287b2b5c7a8c3746ba5c732c69e1242800042200022923a4c3c1d332a98889392a932123100859a400e2b8a9c2335042cb14bb5d61d3dcb94e5d25449e4215e5312aec4a851694222a888666d3602104c4e0366a940e66d65348d9530b0b8eb830872d974ee6b0534241200312caaa5132ee48222a6886ae6a02104c4322970940ae0d52948b86d3650e730f16675658cc6b95302090018999456857333411634222601265b84790118b2902c0b3a764859b35a46c73b897a5723a68e1088000499a94323a3b4888aab313dcc288083192150bca8b051b82e1c3ca55c63c4d42e2315a5149a1e5c4e0b32870cee7322228a4448ea8ab4c020e6c652365024172e14d352990b4c76f591970ca87570c8ae54024850000848000451de5170f299eec44558cd888a69d19c041520806ad44e09e8a432ece6e91f21ab1ad520d59cd26a20d8a6a8424000128886f844c6aa2c2eeaa6c9328e020c43674316e8a0e92138b2b79504cc4f14734d0858771126b7382861597b83ca6c00011222335879b4046a925403210274133172935c79b8a686a1c5b675c98a615a7a01122959ce6484450955091dc0410da8ca45e615411c22a5c914eddaca6145aea0eda5a1eea48490500284a4850000848000844000848014858e96295d2d88a446090ccdc9c45640419690244722c0dcd1d6dce68967189eda62a27192ea1095a09ce9842200012c9190e4ac4a440022288b0eb04e7353497464a16218868063086b12ec52ec0d256e2f0b56cc24193c4a9a2239acb8c311119b4ab3a230092a0b150dc01404b9d8281e48e5d3ae3b452dd43549bddc9454f0ae211595c8ccc45114ea26f2a445908041499e1c4d04c261c2b10f121a94a64ade6ad15a9a4addacf2290a3c857bc4a7b88556336a66702034214109289580ab375aa52b6749781b65386b1497156439412140002120002120051955599a7b72824611346346346b60109238787c169205705b92a5345ac941b8721ab8634ca8534299e24e1e2f164948800444cd61e1d02a69d8690ac0c588d0c50a5162de4a324c1b1de16ad988d465848a200044a492492492100052080048c44000c42000c40800a44001a42001a41001a24001a22001a21001a14001a11001a0c001a0a001a09001a44000f923339652444375010712348a8967083404c7ba3514932a665b19726c58921a6589657b8c121001120801121000d20800d12000d11000d10800d0a000d08800d06000d05000d04800d210005208007899992222294428081890d2c31b83c1a482423294db3c428b4b954ab5b3d92cba5cd43090400225110d5709ce9a444490999d1e9180414ca246a1458291c2d5a899f2daa0e6dd4c4b262d2e4f220d26e8873967888523222511144495975730109366824c1740a950a84ab295b7a8367c39b81cb45a26c3624bca418e2732655a1444400110ce15d92ecaea69f085000d104a4c24a44a2d5d9161b28d4e1c41ed6299a8dc69844ea6e692a9144882224acd317428020e64c08382574166ca7186d36b4918f12eb8ed369714b24f08d94841d43b4d4b0001999108ac3c200ad10820121d931a09bac59ae3c4dd34abd62d93dc534b38c94c09214001a11001a0c001a0a001a09001a44000a42000b95a86c85476972221113330134a5652101a23ca002b970847b9856a9874b6cb326879a58364c9610a000d08800d06000d05000d04800d2100058999aaa2cb3088a3b290082992150c3b8841cc82b41b35cbd223b42cd5b9125645db211c60c4cee9544b26a86e72e4876f2020427034b710d20d40ceb69279728a51848d5964e3370ac69973424444488e8cb16666283314f2ce2e90020cb2a06f025956046494d8534cf8994290b350c76f36b91668b34c5db943638d888800111bc336254cd329a0b281190821a0c0a3c5349ce294162b83453daa811c4c06eb3132af422200044470aef896534cb082c018642927292090e76d4b6f1478c02f74b0cc4b4334248911264ccdd2c94c444961e1d6219004158aa4c6c7268310c25acd1eea119715da269d6ca289ed908f2a9888834366948111252442529550172369381690140c867089a02c75ba43a2bcac545397a6645ba9a2150dce51884454d4d2229ae1c0418950806e946dc1660eb1629e5ad1a61ec9b29edc924e4d0a26866939c832a47211142454923c0154367587bc160076350ba084953ca279843198b29ab86629a79a124920a001a09001a42000a41000a1baa722534337856691118224401085350631129260a34a2bc6acb7897b84591c8964b9675a3724a9e105000d04800d208004cdb39914221b2c088bba911a0082b3cd00a4b8940322592d11c5b2d464a0bdd49dd49c349a294b0905000d04800c8aa22331149a52b9088ab44900829c43d3de0b603a181b2da4dd216311dca8d5944d5bb231464b0828006824006462225991e69548445588dc04cd098928047182a2de182415e690ee1d5cee8a9652e1d6da387985987645a4666111332255380127434206311803ca6260a56a8b97584b719c57b984bca752c39c120a001a09001a4200099506912c444666ae8222b94a020a488d6e38335806404c66caf0d34d14b736f2b2914f70e64928199a12aacd40c21100809b3a38354d99101aa952c4520b4cc0a3d3e435b415122bc2082800682400644cc919e2694d15499dd90c04204950696e8b1c0e431964f186a26269b1e099ec8d2c9612384905000d04800d210004ca2a1351bb92c0889a21b13b8084a91180bc258b5023bd44a6532c4d45ca9ce5b59b162c21e54b0828006824006469488cd0d1d620645998940425d158aa2db219c0900dd0e46af08f15d0e605ea16ecca5a3841400341200322a60e55c8dd488844400db02682051caac6d81448d9185525eae728e32d11e0d6a009262865576445391130121644322740a1800954c5a5327a6889b319878376563b77a113d9cb322a9a5512208c9442abce62134d808399182628964503aac35533dd4a31c5d360dc4ba48d9e132a43d808d55d9cb1188cc88444e215166c80415a4e80af062a2415122e4971e4a99291f066dedcdb29d0e967841200312cd212f70104442220066ea26f49248a5822d20ac46eae52d141714f8966093156cc61691c2492488001484001228ddde1a8d126d55548445a0911a00418c8a552471c16dd10196919ea2cf260edab06b24aa24ede170a888880018840014880034840034480034440034280037244c488868eeab0020a26468f70c36a124e0e8ad34e276d10cb48ed31531575086508242000893343587555661118428a54984010832276196bcac03503869524a65b84ba964179429b7c759c29a1110d6209ce9a844490999d1e914041cc8a245ad458291c2e2ae1f256e0daa54e9a710b0e560d1e678490800226a989565c9221d0c4450d8e50c04109d961ef0694229d81626e8c92e10a2e544f24d8ae9d4ea5a6879389586446111324437362010952725014b9c40787b84a4376ac56ab991ca236a58863279211ce99908a55560c4698c9caeaa404050cd416c861d81c9d196d49eea5323219c6e62a722d249b0e7847484caf2e474222888cad30710c02064ea542f88c2c114e0c709746b927712a536912b456ee8b713c32923a4c4b888a2aa133d5808219141c8d5ad883ad321e33cb15ad63244e55cc139c329e4809249248886ab0af8d6c2348532e9148d9910024e642a3801137098e0a792d14c527476ace32f4d695670b648f35032a1993abb3088cc9a3c31ab3c0808192a100bd4c504bbd9b363e5cc1a315d4e0ad2295245dab41cf0b8ed6e7090000228866f0d10a53534b6c41022a81846049084f52ac328e6f6c620cf174aa286134342e4ace2400008a2219c2be43155cd5a9903988200918924a145d338ad4339cbb03ad5c3328a1ce0cc8466e85562232ca710928ab0268020e486402b0c3520cee7898b96af375064d949311364b574ceb4424888930444c4ca2a6675152b8ce0202eb0685663260c841298494b8f6d2ed51636b0b4d30f704e7385dde1c2d52221133c3aaacb820418c90d23392015c4ada9dc531364b9d40abb8d49b0ab11c90d8eae910000442288f0d073534d62a61024c2460847086f52ca528e38a80cf156aa09631c248cd0ddd6888d8445e59e125e61144041d4a08c65ac6024c82dcf29a951da16ae932e1a55b292b0c9280858452b43a113662377835701014956a019a67208b786a97ab94872425163a3294b5532c8921d96ee694e400044ccc895da921229d84900c85cd04082ce4e1e5565a2ca3041ead6599430a50b96242478a111265553324843013786969a0856150cb73c0b074a82b9437ac6542b8a992375960d4cd09d25329a5c44889961446ded3004210d58e47048828d024a289aadd2315e2e1a71d5e9ae6d5a8e9854886aaaaeed4c2388524e8d494f70c02586432a2e0164d68ee0a70ac951272718b5718c93471764993485ba2944b2bc08891000242bbd41d1cd320298b010811a3263c8c5e12d3cc2160cbd5ac3321484c0920a00489490a00250880248a49040029080124622000621000620400522000d21000d20800d11000d10800d0a000d08800d06000d05000d04800d220005210007ca442aba9aa2100820992c9b38c0342c02a54a9c0cb393a55c511bcb3514b9a13db4209040022599a4664994a154ced29e25100c20915d9530c701a42e6271e09da86ce08ed5c692885ec5589260947547589c00044422118766b3ba9a6c130c240201312399438a675278b591468067b8a5571829a10880244abb5387c51b111000334857a47c2a99a64521400383062421812976358a79463c87078a5b66b1c49c1a5e46160444000c9dd809029e988d5042024cd90915c5255a20ace0c85e5a62e95586de384ad131c9ce4d95448665ad8e8c5004321149d4c851a41201eb26dab261cd84ae25e96a0dac920e9670799885a9a452423342492601341623185c008309578c9ac45679ba748b68721a6b5623ab90088e4dd5ce14911498a14c404206d12a69d932408da62db0acc56a059ee9a571ee8dc8d2e404ea6c8ccc6e44242eb28951512a94b6020e7246c33129880ec16c569518e6aa43029538f1566b984b7148199b22a95c8889a1411a9a940085b12338092a43cd1ad465c1abdb4c4d3d0d92e4b23b9cdb4a090a00244a48800148400148400932ccc5111648aae8622286c728602084eb50f962d20ed0c10b2d46497084a736397272594eb274f3433348cc932942a99da53c4a20184122d3b29b98e03485cc4dc0a353dd0962b8a595388ab124a04b574f9792e8c6672ccaaa2ce0808503254e3870b20b6172a7128c964cf51462d430e42ac652c2228000128a200044a492428000424000422000329248400148200123110003108003102002910006908006904007050001048001042000850006848006844006830006824006910003e598561c64cccc888812a10580ac415ec98ce82088ec5f1296551e26e45e19691965e158e640484004482004484003482003828000824000821000428003424003422003418003412003484001482001e2ce6c4444aaa8868020826f492ac4416ca11248a47570b322f14cd126f4e3527106d571424100089488865537a679911156336222576012546491ac013c08a20859b35b9674a8ab9c1732bc73cb4a8239ba4128280008240008210004280034240034220034180034120038312a8444466e8aa222d0e020c6828274c4416a61124b44b4f7309978f12d8cf328f4718ead528414000412000410800214001a12001a11001a0c001a09001c18254434362228a411010436516a9177a02609842285a4963b78a356b7997853bc32b98a20a00020900020840010a000d09000d08800d06000d04800e0a4b9aad4191133aa880831ba0d312c9284c04c2959c38dd21ca65b53394b89a4612434508480008440004524240084220084240034220034180034120034840014820018308eb6ccc86b114666444024314cec740536032e62ad0e7290d4aa17892a41692934a170878f2c212004211004212001a11001a0c001a09001a41000b982223334467577125301046861b79b2337024023a42c1598aa6545a798b815697935488c09c920d31a1a8000ccc4448a1ea42da91410254c84eca4a4c64a1d93296e99e315c5d2a2d59cc56704220001292422003418003412003488001482001526aa50cc68884eaee4222cc48020e6460f4236cd00a896d2a96b904753391436f3911356a744a9938211001a0c001a09001a41000a133387747559411163272501274828910a612a035b370045694aba5b71c968a36a849832bc922a06a56ee0998ccd555d91d1d240c20848e8d9d6a416b0315a2df1246e09926306992dc8645589270659c38cc9618111000332286324747a29b41a0023315c24c191897653765a6378b06ba9855062b9c124906000d04800d2200052100050a492aaa9b13199a449ca60891008433bab8d095904a9829241e489bb55cd3425dd41524be35a142cc11100031080029100109080108511094cccc95c0411c988c626e60190d00f15e145a9ca645da1685631e1988ed2004480081244450a2222f70cec09214a60636692a408c4234884c134eb530eacf90ccb076e4f0271422200409344255655249371130104633257611ab08945059a9927a46b8197ab8728c32a64728c8a222000621000522000d21000d12000d11000d8b1b2a412222a8080a91920cb9b4485b205ab2dc1a153e3d409b53c4ad39c3a14c00830006824006908002654ccd9199925462a1c888e1404a514aaeb01cc820d8ed800e7055d20525e9ee6b2c516190a72585553483777a611125244275256010236930179814ac577046942cb698a3a2b8ab6c53c9b8657b49c28e31a1c5099044400088cce1ea242da91d5064830ca4c4c566462dcb196ea1d81589e12e958952a784830006824006910002665a26d1c61d9044400088ccd40de8a1144140acb184c6d5c531a5eea25db0b0d1aa612e18f2a5841800341200322ea846ca932222e466b16020a8ce4d8312f460f0185326b19295077562a54c496ec854718248480008440004524120034840014820013292828000824000821000330af444446c7288890b8eee020a26c796ce54418860f049352396b62b0d312aed4d43270924773041200041080011a2226594443853641101063592571b129087240498a1a6bb36a97ac76584835a78423b8c20840004b4d11a3a21a2aa98bd40081b29120c5be15a852043ae4518b4d4b38a49dbd64134cb22dc704444892ac88f476f32660206370a8d4b36461048408f59562acea34d0d26f6b192c4e87120209001a410009168843557624899191756332220108465101ba5b395822c0598793864c9ab6c37abb7a46ca432c9a12090018950aa8c6690eed32222a4a646e402048c830336a66c0ae0b8734f2550c5949719344c9957126af73422121acb1b4408a9a980baa150940b00550423234c4ad994bb4adbd5962c4d9b91d24408240062599668d11155854664cd49c8048519ce181e60e819092e82c6b2e26b09ee6160e9db31491e4842200012904800d2080048b3b9a242aacb948889a21111a8083b65b00a920d9523aa82149cd433c4d5cde451d449db391e34d082400624e25e95599a204451c9149080410c9cc64499ed702581d6212694ee926329909cee69962ea484904800d2100048a4ccc924e524508c6502226aa60206908b3174396ae0c4193146eb596f447282f076ec952c538b305b34dd111119a24b4382040cbcada1e52a009b10419450cab23c62bd1bd348a9b290c404444d42222d108e800b370ce6864206b920ca422a15350e8c935077870134e9620e5102090018956666888cb0cf222d64446a020b0d05382e4864086a1294f22ace6b59183296d90f346f052011121aaaab88bb18080a3432128bc411839282ce549bb25d4c48d1a343c92b1bf082400625119a5413322abbb888923180812a2dc53b58bd039b3052cdc49921e490c492465cd421adc806c90aaaa8c6a226024e86c6450f4221410cb20f52508f56b2d912f6690c8b36fc2485000084800045248800148400122924a0a0002090002084000c99b322aaac22111138bb4480809a4a3e131e1039a044a92dd448aa6538c4b455bcd5e1c612dbcc1048001042000451489598ce5d1124c540405c9498de20982b08c2592a552e1a61459c66cd6e9e252ceb23082100012cee46948868aaa62ef00206cb040372ec54a0e8f14a915662d24315292777904d3248b71c3a43ab1b132a43ab089980832291548d89c9853b581bde412a5cd3cb12465c552c9c2195480d776f9988888444466ed3130060e312b669546a54168028e506d3972c2eb4b0ed12c2b48ac4330444000c42000a44001a42001c14000412000214001a12001c1366345555447222201013784517263b02a3480952796b854abac983a19787b62459a8812100044a9aaa423a33111888bc921329dc8082431c00b13e1482b2d4a15b1cd63e59d2450bdcbdc1d513dacf1132d18794eb24a00066444222af08093462c804260469222ed852b8f1752d0f74af86f4ad70ca5714021200009490800225d6a6d10d8cc9dc445116208d65404299e1804e10661024cf11ee55eacaa549acb2a572ca19c8da278444358877366171545227454010536921816b98209470a86a5c9a637583c2ab4ab3976342c9410ccf195ddc8d1089c44659a6e690d004256ca30ac4559830dc095225aa0ef152a55ae2a9e0af0dd26a904924850000848000844000652495309d2225eacd844558ccc89a5d804151a004e548ec31cab20ee25195ea9d262e685949cb2a5230ad290502003484003482003828000824000821000428003424003422003418003412003b266a444eeb28820202a4c8e30470406ec0e494b7148ae72d54c33172f0a6c8c73504242001a41001c14000412000410800214001a12001a11001a0c001a09001d183822275544373101042616a756240b8508924b5539a64813975a97391b637c7348862aa9d1110dc8b2598a18ccc9ae004145e0526cd432e90c190a8c9b25d6ca15e0d66d869e25c9166704ad648909312ee22ac66654ced2020a84250326a615681788788ed8a5178d2f518a6c550f326d5738414000412000410800214001a12001a11001a0c001a09001c144422273435563010783191456628047059247293867aa29875a6193a68b62358010900010880008a88283744aa95b5557267634a9661010712328569216058a0675c5ac977ab94392c38491bc43b34a6a01210d5598e504449149c9165c0408d1cc6866a1c252c2166596f289e29af29cad94ea1914b250422000129ccc9d5112958445e5554cd219840430a60a85aa45418d0c2db0d25ee89b1e1e3256a0ae91ed0e4a7856872857929000112233863040b7a3661403910246c314a82975a7a85517b29689ab5582c3941123a4441acd92aa8891b4bb4b0cb10083a151d2cb0c5842282c16248e123bb559e3e5435ce51c2c9a510ca8c64a8f4222f268aab70c020ec84840375226130b8756794cf1358d318a504696c4a6f72422251ca99b342c08894a92b13e35e0bbcd00811d3c00dc262be233201c5d14d92b59cd60c29654dba41a3d560911117156998cdc44570c8e4a261ae61e80489daf102cd44d41198114ee61b29ca629f2a26e272dea8d5d2a8594356b77828111552224479560107349830128542c0474c62a7b56a38a69c1b9938ab669273981249249248200113110003108003102002910006908006904006890006888006884006848006844006830006824006910002908003e5110a158ccc9dd0040c5890eb1a55c210c2d9ed55ac65c862d64a6196a050aa6611ea20484004482004484003482003448003444003442003424003422003418003412003484001482001d24444666830a2a20d58c28c620e400b246e46ab173470ed6932a2f0948f172825130824100089b567529a3719000221113376b4848a26640312c104633a219175b8a3859b985c706ab795523c09a1110d6a55e8d044649189952ddd80414e08684ae5983128228f12cdd628ad9e562d95e60eca2532e78a39789816756111000443387a09420b8a6b5210c043472131428396a45ba9876853c9796ba56715ca00d5e219950cc9118444e2aae6859c040c994812ac5ea01e6b20f22e498dd66dd07166a5892d5d5322804909000d08800d06000d04800d2200052100058a2394667752885314216301027534c57a43608b7b068a96129c88642a9ca5219b5739548c90222000621000522000d21000d0b31aaab9a200930a1194a083454b0382a029bdaa42953c1c4b3b8c1c21cdbc0848006844006830006824006908002a6e1e51e25ae844488ccc14d690851843084d8800d2de656a16a5e1997091ea61a08eb228b57529a739000223331176b4848a26c640132c316010239375b8a1859a85706ab795520c192127b7929466828111000222457a4913135a467316801c20376405925ba94885abc4b520798ab6680c7a015a4254606044400088e18851e9e8d58d04ac2d88190d0a0271c9e2555c6c25a62ad5604f2487592976828111000222357ba4145a367341680ab20563059259b3788a9bc120798ab66023c94124906000d04800d2200052100050aa2131b9b94a888a1a3193b80d5294580be24034da3b82ca514da9e2b4c540d359b16441a5e4b0830006824006908002669ca619ce25844488000cd041e9483104f0841590cd51ca6acdaa25ecaf1966a1ae182d638b52759a479000221114476b3838a267630c425103244109175b8a4859a8c606ab79552061922146ca73169110ccd9d9d55c41020a84ca91f0d2c0eb26e15a25edb206555ac5da84a4558ca50a54633947211135534887ba601072354201b851b607986ac579a682a97b5cb8b3249693428941252488d0ae4e7334222886c46ef270a24020cb07402f8836d608ee8d33730b476a5990d5658b5057125594c241200348400122a8e89522209918d9ddd5308041468d0a1ae1ea502a01d5ad706e44d589ce2706e50a8ca7240970755869211002241bc95383841280172406054676593678a9c260a3b25703a80104800c4d64634349d0001119988a90bd5a45a28499298a80859bcbb5413cb438245cd330823c409d56c88ce8d259904448915210041cf216c1b044949814d49a6a6de29e46129ed2e6299e48e25841200312444e888c6d0aa2ee6672020254b30a0a72f5060496f890c2ec337566d36d49148785102482400690800245690999cdc9604450d18c9dc042948ec805ed071a429ddaa6a25712562d2f0ece0a560d31a4841200312cc68e92ab02e26c444ec024690a8434212765006b36017152b9474f6cc90f530c4a910209001896697933868222111003351b7a94c0452301950263352798a7870614b2498ab662347881249244000a420009177a39684843557525111926448a01093627051c12b650744a65b8cb6932b9a83a9bca873b27354c9e12100044a221aaa939cb5088923133a5200839b11448b4a8b0523862b5d3a9bd5cc1c64da151c4c1a55cb04666cf64b088aaacc49152f300204306c26b88d480c720ae98f318494ce536b122f17568b472c33493a2dd99a4128b8b993598a8083a4ac1529d8ce0535b039de4323d8aa451649cd4214a1644c0f30cc2aaa444ea8666d934d652080e351830a58749812a06c56c8f343370f4e7748d0324ac633023833274446a6611b792294a961015286573014bbc32b0344083a8617c587c9a52976ab8c54a29815c8e1109a5999dcd492cc041c61548e1a91ee819d131af060aa454f228e24aea50ad628 []
private def s2 : State := ⟨[5124,3074,800,225,31],(readVec13 [0x824410a0610288112841410a04488242120889044422110a084842220c10508243081820a2050824812208a044821810a3021808,0x5202881420a084a024812209083201880c206082a01480a2050a42120890144422111028484222105050]),(selectMasks 0x27effdc3fffcbe4f8f80 initialPairs)⟩
private def t2 := readTree 118 0x400d2488a00008900008a4844000450004448004430004428004510002508002e622000620400522000d20800e0a00020840010a000d08800d06000d04800d220005208004a20008a100090a0003c999b22aaaa2211110083c5390b1d0491a4c029229db4c3aa55c8c3b0d4bb58dc31c922e5c8050800c50800485000084400045000444800443000442800450800326555a2ed812812400c884594dcc526140dcc89ed6054adde69a9262ce807084932815aea610071a704850000844000450004448004430004428004c555508ccdd909b044e8e494de65e0040918466aa24316c2a0e6d64d1ade0aa093071a9c9db11622cdd690428000422000228002224002218002214002626728e894b244c2cea66ecf360202850b14360c46861885486f1396436b38f50cad2eb512ac4730112000092238444456876267119856555a9778ab17010623375919b97025084242c6ab4c8817ba9136acb5ac893a45c3b01221800221400228800132924991d0ce9554e599b230a516b19c404884dc16204242d1560dad0eaf1a491c6e9a9d20a729cee1e52ea88633347b2774611252535355010864211598b0ca379076a2c3a76984b8cb6c98452a4b9764a39621a55c9550ccc45d125a590404148d086adc66c0d4208eace615a922dca5299e1a62add59f0a58828005821005428003422003418003412003488001288005820f20d2888445072c262e05517494a62588a2c4e9106c134eaf0d2ae9472cb008ca4110124002893b53768222361987445ba59014163421820ba40732503270b5c896b165459a7ca97c68c63a596106000d04800d220004a2000892000949a229399112a4cb31add0081c0b4cb5354bc02101212bdb8e29c243cd0db1d38ae4212dc48043000442800445558a9de20918ce52a25b2da90c8c0414871cee16a9c16009d324e30529a4ec8db256e5049a1e132e8021800221400222a22199a8c9cd4c5e6626b2504508040c9514deec5982280997226a71e10b1cd28f2d6450a9d19d627859577888664343343438101241292560c0b576588769704381a5bc4a9ab6319a2b593a78e1112000094428004508002452428000422000229444000c40800a44001a41001c14000410800214001a11001a09001a44000a41000d95575444338342222010613868257a920538094245ab9167718a699b675a7a943b243cb8c120801120800e0a00020840010a000d08800d04800d2080060d39c11112b2a21a00820998a32b91601a84c12512d5bd0c3b4bdcb2c34549bc2b4dc30a88b04446668d4ece252f682020e6ad1438244108606a5884f71348336ed56d2b8d53710c86b3021100009aac84484557917110022357a602498351b50a626ba53249617984c031b707b3185879ab4213c980d11266088890cc5d1cd6add90c0405a1545af2a141d080a4ca6af10de945b2ea60de1a6ea5cc9670214002129214000211000115443777222348988cc534abb165010462318c9c507842a0c799816ba54a6353189bab273567926b9e10880004a2214999a92c2ab433dc8a808211c092c325b8521839d4d33cdcc3130ace38d415b549dbc80ac668d312e8a22ca448b0f6a024ce6624218d64807211677552f0a8d4f3158b12f749305592810a0010949252ca8444666688d0f4f96acf2a2021028cf186433614c60648659734eb704acb9134e2a8d32e5573822a9a113b9b4209494aaca0083419c8b43d2855aba8135914a64552635b1bc8c1ba3a94dc8089155038e84e2200466a16c069124aa24c152568c6d44c2f309627061722eb0f536902eb201aa3c41ba2b3114c9a553ba8081a8c211654c0832bd0435cb23a9db141de1a38da62c314d49088a90464668a2f30cd774ca020246acef53174c0e86068854331825136cb0f64b394a86cf244222b4cd52b41108801a354db899cc2da9538ba01325201381a44db0864de1934c2d5ab065ca088a00004a2880011292485000084400044c889291556d08cdd9445a4958cc664041a131c6c66a700942250ec9adcf28a29a2eb2dd94e1d32a94a62a0422000128a93053022c84c2200446ca14e069124a36e14a4f682630ee2c7519396a8c12656b2d570852d9342483000682400691000265aa6d5c51110888ce19dee40c2886e0d2294dc831011c95ee4561b2aa61a5c5a6d9461194865041800341200323244f4cf6d0120042266a82d3142806a4e3404a7740a4e5930c966d0d808f5136c03671420c001a0900191338648b67a1711002335026987b415a0342135354159729a680b927861487a9b613b98a1211000093333755664472a2211686548881010472651b23150cb34403529bca987ca9b68ca9b89756aa384b9e104800c4a3442666355a42472189250105637287a986b9b0450364aba8135c28ab97cc17a934725c8e0d5551c88914d14c040e451d89885e18261481cee2914e6ada205ce691a90ae5f8488001288002428000228002426aaa444c6884aeef76b06528e802122c7168f1740f0a93404f8e290a78c393152d68c247544b2d38221a2bbb29a9212b0d3d5d388b11424a808549b3c090b01422d863915d4ab41d45cadd1a63b649c239cdd409233339aa5555878129244272149422010786a658b3ac4203503a8c5ab19879b744679cb2c16b9bc276a21ea960898cd106569e19198880406cc8d65b29e60128c213216461d2da5d07258b16dc914ee5068845a7222254611769963a1390108546351bc81990a82092c2b67c3a756a43b734b57aa24939811108cd99949d655684e10d0624041e494996a061202d182ce5cf06a6e5ea2d5f118cab18e9ee60 []
private def s1 : State := ⟨[3074,800,225,31],(readVec13 [0x4842411120888442214109084441820a10486103041810a20508282124091048422811208884302141093021808c025042811404,0xc806203081820a80520288142908482240920288844222091028484222109082828412208904281840a20490225082821408910,0x1480a205082821280920488242]),(selectMasks 0x37effdc3fffdfe4f8f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[800,225,31],(readVec13 [0x3081820c086022881420a085022481220908482228112088844221810a0848422c086023009802a0850228094026083021808c02,0x8484222109082828412208904281840a20490225082821408a0248824212089024482221108882428212108884241820a1048822,0x1480a2050828212809204882420c806203081820a8052028814290848224092028884422209102]),(selectMasks 0x3feffdc3fffdfe7f8f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := []) dictProof t8 s8 (by decide +kernel) (knownNil 7 0)
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 7 0))
  clear h8
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := [s7]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownNil 7 0))
  clear h7
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := []) dictProof t5 s5 (by decide +kernel) (knownNil 7 0)
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 7 0))
  clear h5
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 7 0)
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s4]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h4 (knownNil 7 0)))
  clear h2 h4
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s6]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h6 (knownNil 7 0)))
  clear h1 h6
  exact h0
end SupportCertW13_H222a1

open SupportCertW13_H222a1 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222a1 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222a1.solveLeaf _ initialCheck_H222a1 SupportCertW13_H222a1.v0 L hsize hlin hL3 hhas
