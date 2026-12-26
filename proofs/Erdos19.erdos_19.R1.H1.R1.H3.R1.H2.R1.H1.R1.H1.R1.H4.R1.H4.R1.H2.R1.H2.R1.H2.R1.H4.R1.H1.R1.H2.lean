import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2` (`n = 13`, 1x5+1x4+3hit4+tri+noR+{0,8,11}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222d1b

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

end E19MaskW13_H222d1b

namespace SupportCertW13_H222d1b
open E19MaskW13_H222d1b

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 2305 then 38 else if m == 800 then 37 else if m == 1344 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
private lemma hq_chk_9_17 : ∀ q < 32, count (256 * q + 1) = 3 → (((256 * q + 1) &&& 256) = 256 ∧ compatible 800 (256 * q + 1) = true ∧ compatible 1344 (256 * q + 1) = true) → q = 9 ∨ q = 17 := by
  intro q hq hc he
  have hb : ∀ i : Fin 32, (!(count (256 * i.val + 1) == 3) || !(((256 * i.val + 1) &&& 256) == 256) || !compatible 800 (256 * i.val + 1) || !compatible 1344 (256 * i.val + 1) || (i.val == 9) || (i.val == 17)) = true := by decide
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 2305 || decide (rank a < rank 2305)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 2305) :
    rank a < rank 2305 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 2305 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 2305) (hne : a ≠ 800) :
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 2305 || a == 800 || a == 1344 || decide (rank a < rank 1344)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 2305) (hne3 : a ≠ 800) (hne : a ≠ 1344) :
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
  (s.fixed == [1344, 800, 2305, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1344) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 2305 || a == 800 || a == 1344 ||
        (a &&& 255) == 0 || (a &&& 6144) == 6144 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 2305 a) || !(compatible 800 a) || !(compatible 1344 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 2305 p) || !(compatible 800 p) || !(compatible 1344 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ s ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ s.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧ ((b₁ ∩ b₂) ∩ s).Nonempty ∧ ((t₁ ∩ t₂) ∩ s).Nonempty ∧ (∀ q ∈ L, q.card = 3 → Disjoint q b₁ → (q ∩ b₂).Nonempty) ∧ (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ → Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty → (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ → ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b)) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, s₀, hsL, hb₁5, hb₂4, ht₁3, ht₂3, hs3, ht12ne, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hs12, hsz, hall_hit2, hno, hother3⟩ := hhas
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
  have hws : w ∈ s₀ := by
    obtain ⟨w', hw'⟩ := hsz
    have hw'eq : w' = w := mem_singleton.mp (ht12_eq ▸ (mem_inter.mp hw').1)
    exact hw'eq ▸ (mem_inter.mp hw').2
  have hq_extra : ((256 * (label g s₀ / 256) + 1) &&& 256) = 256 ∧ compatible 800 (256 * (label g s₀ / 256) + 1) = true ∧ compatible 1344 (256 * (label g s₀ / 256) + 1) = true := by
    rw [← hs_eq256]
    have hgw : g w = ⟨8, by decide⟩ := by
      have hmem : g w ∈ (S 5).map g.toEmbedding := mem_map_of_mem _ (by rw [hS5]; exact mem_singleton_self w)
      rw [hg 5] at hmem; exact mem_singleton.mp hmem
    have hne1 : s₀ ≠ t₁ := fun h => disjoint_left.mp hdt1 (h ▸ hus) hu1
    have hne2 : s₀ ≠ t₂ := fun h => disjoint_left.mp hdt2 (h ▸ hus) hu1
    refine ⟨?_, ?_, ?_⟩
    · have ht8 : (label g s₀).testBit 8 = true := (testBit_encode (s₀.map g.toEmbedding) ⟨8, by decide⟩).mpr (mem_map.mpr ⟨w, hws, hgw⟩)
      apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
      by_cases hk : k = 8
      · subst hk; simp [ht8]
      · have h256f : (256 : Nat).testBit k = false := by
          have : (256 : Nat) = 2 ^ 8 := by decide
          rw [this, Nat.testBit_two_pow]; simp [Ne.symm hk]
        simp [h256f]
    · rw [← hf_t₁]; exact fit_label g (lin t₁ ht₁L s₀ hsL hne1.symm)
    · rw [← hf_t₂]; exact fit_label g (lin t₂ ht₂L s₀ hsL hne2.symm)
  have hq_chk := hq_chk_9_17

  have hq_cases : (label g s₀ / 256) = 9 ∨ (label g s₀ / 256) = 17 := by
    exact hq_chk (label g s₀ / 256) hq_lt hs_cnt hq_extra
  have hg'_ex : ∃ g' : Equiv.Perm (Fin 13), label g' b₁ = 31 ∧ label g' b₂ = 225 ∧ label g' s₀ = 2305 ∧ label g' t₁ = 800 ∧ label g' t₂ = 1344 := by
    rcases hq_cases with hq | hq
    · have hsm : label g s₀ = 2305 := by rw [hs_eq256, hq]
      refine ⟨g.trans (id13), ?_⟩
      exact ⟨label_comp_eq g (id13) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (id13) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (id13) s₀ 2305 2305 hsm (by decide) (by decide), label_comp_eq g (id13) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (id13) t₂ 1344 1344 hf_t₂ (by decide) (by decide)⟩
    · have hsm : label g s₀ = 4353 := by rw [hs_eq256, hq]
      refine ⟨g.trans (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩), ?_⟩
      exact ⟨label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) s₀ 4353 2305 hsm (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨11, by decide⟩ ⟨12, by decide⟩) t₂ 1344 1344 hf_t₂ (by decide) (by decide)⟩
  obtain ⟨g', hf0, hf1, hf2, hf3, hf4⟩ := hg'_ex
  have h0_in : rank 31 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 2305 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨2305, mem_image.mpr ⟨s₀, mem_filter.mpr ⟨hsL, by omega⟩, hf2⟩, rfl⟩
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
  have hm2 : 2305 ∈ big := by
    have hr : rank 2305 ∈ big.image rank := by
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
        by_cases h2 : a = 2305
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
          by_cases h2 : a = 2305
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
        by_cases h2 : a = 2305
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
          by_cases h2 : a = 2305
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
        by_cases h2 : a = 2305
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
        by_cases h2 : a = 2305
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
              have hc2 : compatible 2305 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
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
    have hc2 : compatible 2305 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 1344 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 2305 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H222d1b

namespace SupportCertW13_H222d1b
open SupportCertW13_H222d1b.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcb9a875642310cb9a875642310cba9876543120cba9876543120acb8967543120bac89675431209cb8a57643210ba8c965743210ac8b975643120b9c8a75643120c8a9b57643210c8a9b65743210acb8976542130bac8976541320acb8976543120bac8976543120ac8b975643210b9c8a75643210cba9876542310cba9876542310acb8967543210bac89675432109bca857643210ab9c865743210abc9867543210abc9867543210cb9a875634120cb9a875634120cba9876534210cba9876534210cb9a875643120cb9a875643120,0xba89c576432108cb9a65743210c89ab56743210c89ab56743210cb9a875643210cb9a875643210c89ab76543210c89ab765432109c8ba76543210b98ca76543210]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s12 : State := ⟨[1344,800,2305,225,31],(readVec13 [0x8c044422111048814242111084841414209104482140c20510248113201840c106043011804a805202841410a045012241110884,0x242120886042821210885202881420a084a024812209083201880c2060a901420a085022809402a00ca024812109044812405201,0x3401840c106043011804920488]),(selectMasks 0x3f8fe9c3fffdfe7f8b00 initialPairs)⟩
private def t12 := readTree 681 0x1110005108019104000ca50400150200650100e3292a000029000028400028200028080028100031503000102800102200102400102800302400d02201ce5422000c2100342080019510800310400d102000652520800320400d20201c65294000092000090800090400090100090200090080072829288666ad4ca4444aca730ec02604b014e981465728a64c98e35371634cb18e31388f56f2a62d1857150490000484000482000480800481000480400313313322229845545a453901720057693ba2623530aa896147b9184a5676b178394145a97864b89a242000241000240400240800240200149c4132a222088b1999b2bca4810a00d4b8418421ca418acd39365965cd2b3b295c3cd613558babae501201000251051155d6a8a4ccc99589e02e2c80540dcef2128294e5015528660adb1e5c590a3184ab1e60a4628f1a6a0311114464758a333368475758997599016022190514ac43503934b8976abc26a5897bcc764b2a8b2a7c856cae1290400190200690100e32849000c48800c48400c4900060500120480120440124800024200024100024040024080024020034c90001982000c82001980800480801c804018a40000a20000a08000a10000940000920000908000910000a2000f99210001208001202001204001201000a599998c888aa11d5555405480d0945da081982a2e4711cc6a251ef1cd2a272ed1e068e64ee489008001288888e2ee4444accaf36d4a0702046966480ed8d40e502cb9573395162ea36b87134b0d228f373418888b43a34ba1999bb242aaaa00c01490ad28e0181c9dcc4b3a1653a635459313a65d45b243d2e5d009482000c81003114a50003e48003e81000680801a41003e40203d895109122a23ab59999c22bcc380a018a843595021dcb399610d42ce3bd2a345cc4b093ad65cb545ce51124001f40800340400d20801f20101ea4cc4cc888a152521555cc05080415d9ce49ac94c2e4612959d2962de59ac660e922591e8aae50a04001a0200690400f90080f4324d32a222266668888cb0300542046d08120628c28e76a4f351930d8eb74a4f5718d750ecaeb73448040789222223333759854a5766883a450143071ca682903a823b0bc4915a687b15794a6a95742586b946b9a00c44451d116da0cccdd21a1a5265d805c094864146f10e80e4d2e995f22ca25d196b309a2e55ee18b2aa98510800310400c45290400190200622a48003e81000680801a41003e40203d480000065d43aa888b2a3bb449e50a4349900290ce04c8aadc323d1153a9b4239d25c1331b95e0a44f140800340400d20801f20101e84e16060ccd95dd1115d9c04c08a5812e100d21ce5ec59e9708694a5da30a68596d45acd16b25090080f126d4ee666cb288912aaec8ca02604430164f406906938e8e2d12b456cb42f90b28cf522b6c73173420888aaadb49a224c32b49d3b480a01118d038ac2a385d22dc53ce31961b154c3d94b1d3c31ac26450094820008922222211154754554788689999803510741630a2015b5282853784a6bccb47386a6739ab4a9c16ab6a2240204849c40c199a94b22312bab28098210bc03dc01a41d4e2348ab13dd4932c5acd313e0acb9a564908222272852b4710a5526b6cc028ce52e2c162c901060116924b678f8f254a864b4ed8b53169130282400182200622a1100061080188a88400188200622929040019020062244444466c714a88896b312f0a633928e02c60d536e056186904964a2b0d934f034af6d98ed234772e34b0a95602222211113ada99acb353c11ac0099050e430220491d595459d0acb43b3ac0dce252b9b0cb5c3ce3d0062222aac8f126666c8f12f54cf8c02804a4340a2718a740737094ed136525896f4d712f84a8e90d797482520800320400c4528aaaa91491a4a1a231b31dcc00a103d343852e1222b022c18cdbe60d9bb4c0dcc1b951d48c5933cf0c20028258e0ccc888a611995844406081cd085e4c098daeea5d2316562ad1ce2d159e69146a616ae4072222333354445b4565660153072106a9283032864a15496788715c9abc96ab24861b94ba920c4445d691e24cccd921dd980580960858146f0c0e52121d966ca5d530aaeca61297251e9b2e582222224564b563333a8a57a901783464401603a527a4120c43bc0a3915b6c798b9581a6cb698747c589b987ae1488c899d19ed555d8e8ead86911127005420ca065049f014c0a9326d9c632b0ddaa6e1acd165d21ae6ea6a85088002254420008931444433336572222b85a65b3152717740139086a2870440932a4c2b956bc874bc58169ab7a85c1957baca6ae0ccc4cd51dd6248889165aa1d58a20050090c6e821cc25cae2ca705525a9da151e945b2aeae561a5aa886111127947a9356b7a85b7544801603362b584911a06c0c2c957b83263a794549875b74a2b5ab29c14800014200014100014040014080014a81400181200681100e32a09000608801a084038ca84400184200684100e32948000e21000620801a2040390a520800320400d20201c65211114798a558337954344656666015200462a11ca4b6807528739bca8b97a3243c8975ab79bc8253946a6000008889950d0c54c565c0b21e7060010a5d88adc5590e2ead15868e68d055a61a0d52e86a503958937572222686644344840a31002641959724072ba37415815a6c8b3785a9b1ca984bc35c6b9c1e04dc889e12599624e95554540508012d68dd8acb181ae89e4610cc62e51ea1c558e50e56a325aa78c20005c10005a04001c04005c02005c0100562cc2c4485307666aeae8a02640084aed0c4b3460d97930348e29134f6af02ac847436f270952828080289221225c338c4b4457ba277771766650153084c7962039b2420a915acb383bc91a8587156294ab76c9a6ba81210802c42000c410031931333222a568647483544144b5970162006247b3a2435403a51b68c979a1c3785896715abb8a729c98a41084014488889ac3a122121451a2d1dbb009280140d358c261903a3c2cd5b1b4da39a92be34d54c5bb49d4d0a1100061080188ad0aa91123543c3cbc2a199999a22228ca80b100141da2dd162182b8d343cde4e53c32db38cd5e40e31a4bcdd8044644aaaec6d3146f08888c2ed4032a0065882e56b89404cd152276e27314f96a768d0f69134b193c282400182200622a1100061080188a41100552000388400188200642a4100064080188a470aaaeece44c88490a9222220642010832eac4f4b68e52d47178a75718ad350c468f678d72369338088b1999aaaa43ab22380d100210a18ac9a61db2c3ca5b56563c4935b143e5cd4328b94c7150e2644448886ecc4aaaa02840068ead5144a4a8392d670f27162f4d62f3507902b28ec7924431319992223ca33d4aaaa80a28018bacb421d31e4259438b54950cdbc62b945b09264acd1ca082200a2484a0951114e695de0a5dc5d99405500c8ede98812d09c26516860ee1c558a4c6f1a2b1a2a6eb2670000004354375498971111c54722a2cbaa68312c026001809b7453968983467b54765319524177839e1d1dde5222528daa9cd8985a256e0488050940d1dae5c0a2f2a02064f2ad44d19f22cab24da7059494ee98508000504000501000502000429281400181200681100e32a09000608801a084038ca84400184200684100e32b04001221000620801a2040390a520800320400d20201c652540800340400d40201c655455568888cccd1112e31c0c04810d01a169a490d494dc689ae265ec561a86a1e72daf2585ea31e680287552224793333547801203417095b0623923b661b8a5745a716498489b176a56c8a28ca92155544cccda910888a91a4054c108e017200caa5c912da05f25865e12e86ae5da3159c6e6a1a584ee8ea22224445286a4cc8c0d020402c6eee253804b7073588795096b36a8d470f09358b674b33043b09999a222294b80b182013aca41c9b0249458ab3c0bd134a8db2c5392c8953dc64409502000d01003112638b222243945459463200127501607bc7825095a43b16a978a539146b418ab6399c83a68ac980a1ec8899d8ccd521c0480d150d6c5808e02a19ec62965205ea5195c5a54aa6de0e69a2809a900007b43543543719c127869590210681a0b367ca542738a9465524b63a843b75628e310001f08001e81000680801b00801f00401d8908889111199a2a34aa318093c01d0488bc1482931a3b64ad462dc5234c23de34ab62d59ba54b0a0401025482000c810031133333322a26444555549a29619900162048395037825c5b04a168b49717869bacc2b17a68b796ca4c7a409c66488891111a8e22c8cc4c049411a2ce251c822825255d872e95868e5ecd9ed7068d61dd6e60488200f10800310400c65482000c81003114666666444e8d4aab149233002c408d92a06ae4b36618942d172ef68394d1431368ec55038a56f3420888a222aaabc9bb180a10291d10088242a4b2c1cb5be53dc4d311b4bd41de3b5c9a64604cf3644488890f2ca8aaa02460a630a374840a4128e6d19375374e2c70d0f536f350c4c69242208038936666433375c5878498114a70172052561906038638359b2a45c7b8a7c9241cba494b137ac49981422000c2100311482200f82000910800310400c85482000c810031149502000d01003113447642222555533337649280132054b8904c50239345681ab79c17b8a6c9967184baa6b1877a99c08445c88a618cccd1e140480e9d0d6045808e4b2d6e5a921e52959ee0672096192d6a9ee385551533334447222286a401530462360597032c52419a78bc6c189b67abc917a58a781496922a1c548888cccd5998d111005c80d4091aa108dc0c725ad5e2862f1e56d5e4632a0526ad972502133322224444a5b6899001a901275086c0834342a92645b19367871a5b86937acb556b17ab949a104401c4a90400112884cccc8889111195ee230006a404a5421b01d0cd09a0a116c71ea4dc696e71a629ed55ac71ee6270575152222333385434440162035702485723603916ac8b71a79b568b9468a9164abba88c01149400010d8a0dad30251e44deacc861c5548272c2699206c954d91f1d8e9210995e9a2a4882886833379565ab57444441196701230452341188c3040bc69b2a587b59a76c265793a76b198ca9a01412000c1100311508800308400c45210803e08002442000c4100321520800320400c4584445888891125cd228d4955540050814dd628442c931011b0e5e2ea4eddaa32e9e24f19a72d5e2ae880542600005439996b2305478147a86cb7168a509b908135a64723241576a63125972bc3429396108401c49a0a2212aa9451999b4d2bbb840809a813163c8225a9b9854a940b55d340dce20e345bc5be54db4cf0244444222a8f718ce8000e6ac726214d15606a52032425290aed79474916ead8e8b02ed88a191538284400112908401f040012210004c92aaaa9111199a22433cd93b51c8809023a46501aa82925c9c8be43558c35d3ce30d64b9cc0d35c350084200e24c4cccc888995511115d49dc04060816258dd00eac91416e587228dea272c61adeaa5c5ad2e6583166263335554446b5147ba01290568234806a0347759b17c6284a837b97c1a212a58959b92140a000c0900340880719584000710800310400d80401580201508800308400d08201d02202704800304400d04201d85290400190200690100e324444d6b39490b330a6666660054e02f260442735018f9148cb6d15828eaa936d1828c336b1568d38600806096666884575975a811110210b43a7162016869852ab47934b9235a73879ab546284159c38e031000430801908802908402b08001e81000680801b00801f00401e48888a421199980983a295008c1949b23c4b65ad33c2a514a9345cd3a493c35ad40082200f84000710800310400d80401508800308400d024027044604e529d8a158f1155559dddc0540900f15c6ea70a1d0e6e1ab21ae8ca504aa26d8e71691a58e70504800304400c45210803e10001c42000c41003601005422000c2100339222127746433987833635545014057028352ba320371cb6a94891a4cb656a48179b5916ca78998108401e210007010028c99989bb2b442ba2223280b0138195a51c41824893b2d4c48b2dbd142a0b5489522bc4c51333327491106b6aa2ca02ca82c88026e084472e13090a1838744cf6c3456f8ae9794cd67590b1938281800081400081100081200081400181200681100e72b04000e21000620801a20400300404611000610801a1040020a520800320400d20201c6526d1108888ccd59a95ddc4dc004c81949c112308dae692246d7146ea2710619f2a6da8c6561f2a278900800122f3562222444ca8e090a12204b8d3146062502494f16c6aed294b66aec72990478f0957920062000861003060807220808e20003d02000d01003601003e00803c9311114446333301345022a81107438935697b28a75b6a92868752ab9496875aba82110401e21000620801b008045080a3332a1ba5ab40bbbd2a80a194c133ab0503ce5c18d5aa319560b44a0cdc1d12dc39a4e14a0a0900060880188a421007c10003884001882006c0201184400184200672a410006408018882242a0000111132a4063cb89c81db1323d21098141e40bd32dc0b5cad62dcc3a0d52c8ba5d64c082202024844688888ccd21d41d40480e6190f044188e49d6da92256a5da12c5b1d4dd22d6a29628421007884001c040113284424486a86cf2acccaa02700f4e40ca491614753162f8628f52716a38d2832d6a9193182421007c10003884001c040118440015266266644448888eb3814290ac02c16512f6906414499592a2ed66e2d0b34ad53782af4d18f32c210803e040089142122235436435766501480793420652b8a098a7c139431bc651b6a5758967a7ca841302000b0100311492814001812006229412000c11003114a1100061080188a580200910800310400c65290400190200622924a810006808018899999912953ab222329433c84809020a4c59985125b8411e0bd32c4dc48ad35bd32c8b942b649a35bd1108a86664acc44ceea92e0246022940914065646f2f6f04c2b34d6b34990b4d308b38e8c6f7282222219acb2941529b5648098130a83a20399665a9a4de38ab5448b45d3934a98dc3bca5144cb062226666d490aaaed28ed202640858a023006b8774af144cf6913316ce494f4930c56cf34b913018999111423cd2b21ddda8aaa80c1023e2b1d01299402dc8c5ba53438ab1ca24bb0c6534e539954cf09199899111222243ac3b51333080a103203299dc90514ba38cd642dae448bdd518acb3c43ae49e55cf00ef0c00174a666ca8e3382656872e042070ae17284b4d18d1492b854d1248eb6e06ad51804c500005ba2aa1aa1b8ce0916349d01083441863a5cd29c5abc4a5343a5b1a922dbb53c7066662222caa8acac8f5630d11004a20e4912673021983006ae4cb0935596c4e936ed478a53749749402211522226848333a9b94650c6ac01b03473c71208239506928456a87cbb6ac7495894516b71ba5739a2085848895a4cce11521d40480de50e845808e42f0b21e562d1a94592a25e12559eaf148de40222223533a59844457686b066166435330150417867320c349a07238b9a518c71a58c69bb96a8c9ca724cb9ae12904001902006228ccccd51116a6c8891626181dddd8805009971e04c290a4c310ae2d50729a46962db294631ae71e4ed9e9844e2c844446666b56d2e5322c025012a772af18406c146834b8d178e3492ad48d62f2b094ee99301b0c1999a2225d3911009a810a102cb218139d22cb5d463dc0d3cab50c3b2dcbe34644046664444e9528a8ecae4ca8c02900c62ed073640f478056b2294d0f028f2ad8b57127356b793302a04001a020062262224544f2986670ae8eb080260c824ea03184721506496aed8934d72b4e91314eb64d8c6b72c10c91133d199a432a400901a8ba1c4b011c83d922c48a3ad35d3c322e0b5414d3c9dc4082e24888ceb52d2d4f5866726aaaae220330064c70a22a80697809594d2f70578ed5052eb48791258f7457582884001882006226cccc666f16b0e90e975288368aaaaa0304024092ac6a60d8d4c6b5850372e250e95790f6992558e72f535419391199cc2ac3a43d54a2222aaa809b0090ca32959829a5012be0c535cb543dc9645a633d249c64d009422000894b0040122100048a5208002251859a12908895555de25c8f244cc0050c2920dc994191489f00ab26c60d18c6326e86a5ee2d5b21def29844742222355553568a7288880132066148a450923a29a059b3516a776b8341784b931974b79a98199848889ce1212a14d0d4a94d005880d9f2a5a6dc80cb016145e2a52e28d452e5065eb05215dae703336322224888555748947747759201605131870230a25b28a389b47a8c67b46a941679b6a3495b9aa2129040011266666aa4aee4f08856d2eb1390802a082c4700e614a8cf56ce37255189842d137504a2f357074d33c243a111119a9a9ab4511c5009903320dd0a0491d14b81cd42bb5a3cac2322b8dc5bc4ab5c80502c444466673793688a4702024e0894b92f4c6408c61076312d4eaea37314d2d82b4af12928291912aac9cbb533ba4a43a0c8b009c02190254934284ae2948dc363a509bace38d25b6391c5d35cf0c4cccaaa470751350768888942ec2024a0864a82ed0ea09360c73054c78e38f15653712f9552b772744284400184200622b004012210006208018ca520800320400c44e8ccc894a9d5911194a19e42646650048105d662ccc2892c208f31e9960ee24569ade99485f21b251adea02333222274a94549657326546014806713683ba9203ca02b5a1496878749156cba78539ab59c79a0844488895918ccda165194216a00480d1e5a1c44208e4288d92d5a1f2a9671d22ee51e99732d66e782222235337589444576968c9c1c453301a041278c0320b34837629a675198b1958b6ac5b6a98a574b69a6189958ccca1622626a95d111205d84060c1148d041b00ed0aae6254a1aadc6de49729d724daadf2a5e884a0900044a5088002252c010048840012294820008933383222245554a546687b21666a701a2013569034902ac72b651745968abc7418a948657c8a3b97cb9a600c8c000115aada67314119e059e92871c4e0c8232d64215d28658a9490e4cad19e5ad48ca565821112222333467b674c392847017805531861b082a3a290369ac54b79a46c58b4976bcc7194659a0889891511d68ccd519a2d2220dd5c05024486e01c8250f28d23270569add969e25ed9631a9ec8f0e688466c668aaa8d4444a94cec02324908028042e78316616a4cc0eb50e8b953746d30f79374318f304b3944188891112a319ab4aa3202a00983a1895850cc11a40615bcab455e52a3db4c342cbd359bcc90000004664ed0eb6d0f62239548b28c3450d229400a73661953784a90e70f662a2a84ececb5005073c4222231c33b9114b3b9d32919d18c00b280ca0151a0e404da613e2b4bdc52c8d41b59dbe52cd91be5d10925802008249cd988c89111ce1e9991945541d004a404c99611ac30a193012245ce96de946e1669d2eae24de72e8033333222255544495a9b0774201504186137923580460925a867cbb178a96a5c97963b84ab89600000044451a08aad551c5166e24d869c9c0d49826c4a05426a12cd59e98f1150eade218aa1d2603912234366688b77675561013504342a5702803876c2659b43791a25b147965b8192a7a6901c4888dd5999111662d4515a0064c21ccad280a81d18b11a5c560e8866b2d4ee455b11e5a2e505088002256008024420009191114956925333352b482b727405aa01560786178a130a93b3b0acb25a487b652c84946c72931c4948a4000000888919c46a31196c91661a4d0a9440ed4641e087090268d21dad5dad1618ea15dc6e9a1e68313234446668897a5691596701240538245803a04893b767a19352b1a784592a1657ba2b96941412000c1100311508800308400c45600802442000c41003194a41000640801889999991512baa22329633c10c33238090209db039d2c92401d228bdb4e45453cdb2e4c510be5e2dce4c5304aaa4444e948692c6ae468c02500ca36d0b412556eb61674292d0f0e92274c94b0c728e738f2c14b091111a4229bb3a41c01a080902dac4e54b8392c103b4309d6245d1a30cdbda8e31a4bcb1dcd0504448888ecb0a70b34f286660ccac03080243674c40c878e921938f0b457122b6f4ceb57916d2752f4828840011200000444a8f70ead6f82238e7926a54949227800c43303212d4ae76907690f4ad8ed042c2a0515380000011123b3db59b999caa4ab155040b98c821099041cd422dbb0abdd24131a3d2c30dc2490a11000449388c11513cd499aac32a834b225228b80902319431a0d8611a82ad8d3c9c5e3dcd6342255cbb655be2c540c22246cb6f50914e8a890ae02c60ec64292a354c1258192b70e6c46f50a915248b02a9857242502800302400c452824001822006229422000c2100311422245b63895a924559198c96616665ab8a01c03704962a7c50ba2ab16452387b15874c383791a4cc69b283abb2088c9a11155d8e8e1c5ddd11906e0058144095d0a55c2de8904da6b22ef2990e61ecf2a4f218972628022227c59574574999a845a33333111017061029a32183029b396485cab74bc756a87c54ab8638c4cb6a421a20aaa6655dacb2945154c4cd852191805c0c80a54e21a72e9e28689d6f1105d8a16ced255ae69d0eb2ea8508800308400c45610001c42000c410031922224758554964697a61abb33333014031027b325852596281a48c67b4ba61987965487accba3c97a00848a95dd4cd5220a99959dc5c0540d9092d9c80e428c9e4e9462d21d4589246e1a726ea2a265800003174c34327a2222283159b546879a402105b0b4bc7863a7c1965139a7835216a421076996135a13c01d465e4b8d888880000121b11121ab42d4ad38813150a8e14a53b49c59b45be4a59a041405a39ce3d71333350aeef64a97522c802c8a2caa02e6104472e130af2d8182756490cc305674966b508b8ce9753c282400182200622a11000610801889112549c344bdbe56328b999989a3288090450143994a4602dbe3654bda2a8cbdb520a1ad4e359ab52653054ab34866d1952822e0888ac024e62c652285060098a0b12d4f78d7512ae469632d0964f7328434453a199cb5d4c0ca80a2d0a3200b10391944843b1d1e060e54dba2a0bb62dc525acb5c62a9d4e0940a000c09003114a0900060880188a508800308400c452c10003884001882006329482000c8100311444543a3322263585996166662801a021956843703290c9b1b76c8a598a3b57ca7c51b48487cb2cb7a23008040492cc9999913c23c282a200983540ca4e03194982540abd24b35d40bae2bdc123892dc95b48030704444222e74a86e17998d396c8aaf9040c430304c736f4a810147296f36f406a9522e0692c2520800224800032e648890d8ede9eaa84460a56051a8401249cb1ee55d20e9a1d0dae54e196dd4f1808d9668c0401012848866664b0b34e6aa02a60ce428a8d0619270142c492f650d48b22b6d1142e4972f102aaa9111499a534c4040b00a818a21582bb11c28461d458ca3cb8d5a6344bd35d33dc9bc709482000c810031144454383322263595b61666280180217436847032a0c9515b679ac9a83c57ba9c51b489cb2ba79a3008040490c41999913aa3a82a00983248b12c031944019cc0bd25b58a54bae3d12a43c92bdcc4030704444222e0aa861772d344d6e291700c43042aa608f2b594a72e810e93407974e60b1c23bbdcd1a232ac5bab331989aca00d01141631ba282303ad28cb6455c1d0cde130c1a4d98bc2bdccf0a21000620801889911142c9b1cb2c5d308d2222200a838a118a16381a014cadb38c56452b4d9bbe4ab545e1dadd44e00000191622286ab550a4444f27032ec82640482e16f94d28a717290774cb0cb74441836ad2425088002252c1000388400122f362e50aa666aa52c80cd8d488803006c84ec8eb560780b3793024f42516f3592394cf1969247453c111111aaaa222b3d4b4a202c00a980b989201342a524d4d0ab9c31c35be35bc64be34945d44a0f722f04aa6668924c0ccc6aaa03606c850ecae940780922516f359793024f50348cf97259452c18baba5d1ab33cc0b30a2a8098114990323ab01e2b545a4d3e10c524aa5a8cb3d5c21ce44804ec3564466688aeaeb2f104202806b0c941036046a48643738d1592ac2f56e995138ce535728284400184200622b04000e210006208018ca520800320400c4521080809540800340400c4662648cccd111555cad8c060c0511a826540d18d6049a29ee72dd84a28a85ee1b2d689d4a4026664352227944379012503729486606829a4a19b7845375a9138481a7361b583ca861084040499a9bb93c4a241cb3280a900a10431bb3c9b1c9540a5aa50ce42d8baa1953432d54bc40842020249664cccc89e11e1415004c192086526c18ca00ce056a51d996e05f2a9ca514695de9a285555222269374a698b0981015031452b0574a23b0cca397168b378ba946691a48b76c7379000444722f00010d5909d6100889e562a484d9085c70081ed6e518e2a6a0ed1952d6899814e8da6032182559339658aaa17444690130476328042c453a0b56ca9187b9b16278c1857a39562b7a9412824001129422000894b04000e2100048a52080022488888e9951115a666e5aeee40005cd0422ac095e1924ae45b160de8f1d86a1545eacd20969b26270412010130d08a66644ce88886ae02e64a0c375180c64890114ac326e530eb522eb572ed744493142aaa911141c23cb33384c300c018a19602aa494350339ca0d658d45c9be38d25cdb53ac3c8002222b3680006a9586eb540444f012d04693442e361838ec8a7153672a56cb084d568260b86d301a8aa95dd999a2243523bb8048c00a14b032e382a2d9d5ba5094e4359450b4ae4c38e1639a1b44d004444b32006a9424b5422300f072d0268f4240d20e58ec8a7153726b614b0837588a56d36d281438c911199b3a2d2d5e2c2a8c80b01d2b23dac9011a8160a545bb4c8a3d34648a3c534491e5cc049050ee4ecc48ea928035276b10c66024062c8580b1074ec80f72298b446b3578b7832cd578b0f3540160c5a4cc9112bc5abbd50b9b220341980949d0294d2601b493a033a28dcc458bd2b60b42652e41e3dd20a0900060880188a84400184200622b04000e210006208018ca520800320400c4488888cd8d1115a669acc6ea40005cd041924095e0d2cae45b1625eae5d86a16169f18ee096b16270411010124b32666644f08f0a0a80260c9042e9360c65061542af296cd5702eb8ae529434b314d142aaa9111339a2233c584c080a818a29602d2491dd8239cd0b459b45cbd6358ce43d3254bc808c51548888cce51d25c9ddc005004c9982631c15608e8ca6d6071299ab10656069dad2d5e2a62605555222233347669908101503143429057a239509a78416b9681ab47cb968a767b878808d6a888910d59995e119d644404a005acf102840918a19eace63168e16de714711ca4d5272e585088002249c4648a89d8d5619541a19129145c0481214ca5905c2c8d41468df22e71228da6daae712ea5af2678336873553426978175560130412432905ab654a0ca4126987796153a8b276bc8787988125030001028001022001024001028002a54208000950880022544080009580400710800245252080022529400009200009080009040009020009008006288886a6ed244506ccaee02604a2552881064ee0c772b2f02d742ec72b517512a8d1748516f28490000484000482000481000480400293442223555674857013201605146b292a940579351486a796c83b9753b8387649b788824200024100024080024020010933d111342999aa4384809018a244d30311c011d8bb452ca2d0bca34528c939adbc53e4c71204001201000450d0889554d4dda29ca2004c82185e11424969165816468d1add1ee2a4dc6c92865d8ee5a4090080012aaaa4446948686ed0e4670c0264102f8cab3440f4520b62d29579112836cf8916c9438b36ed2c2448466a2743528b73526b1101460137a198096a74cb90b3ba298655728a3942c1578c7b253596155489dd8cd91d22e80540c509a15e5c0f00a50dcee58522aa451a32c60add6694a2184320022378a444cec6ec2d4ec51571348468b2d000a25180c6315972068ed8e875782ea0eb2d4486b4000008891a3a21d33998a922c8e414cc1a8328a1ba085bd414a39b31d15c5b0510e2340534804444888cb6a6cb8ee740e2ef28b48802a10264ce85360d561865630cb2e7552b626d10f7853513993148208c49cb9a232cd2b2caa9999c0a00b811316298a4023054b25c2cb55b94ba9a60bdac551cbdc5d450052939188e444caef0aaacaf0666234028074298a722604a04f30f178cf486ce8b317559730d6d24557484088004090001149266663887a44455c3a558b4473b335c6c01702912a436c7084504559b27a13983c19a76289ab1ab263958a81dd89126154da618e291106405c144cc9811e6d169c252544d21aada248609add62ce8ae8a4852228738a55983a4419944417015061432a942790540b92a1386ba7c6789ba385683c6256b7960cc4e1226555a2259dd511104406009d8ca950c4115816125ca1966ea46f29e6adcca8f15aca582424925a832ba67777967055416440129013328754b4a907570abc386561a58416ab8268359bab89e12824001129422000894b00800e2100048d1112221aca9de1bab4938abb8331b009a00b15bb1404254a13858c9e3adc4ba98b45455ae4d953544d2044448aceb2666ace936d4740ab2027008242f40514c789741992e2c9170acf28eb3872f65571334411122232aa9b2d4b9920cc83ad380aa009c594b905241634828c32cb9d365d09c3e5323c919d5ce00000b6a744468b598b4422326f2b0d2290e4216684e18e4ec8a7351746836ca0d474824190d2c19bc1bcbd9aab33544cbaa22208809810a1932a40832a02b4643c9655ad63cdc1954dbdac2655cd09dddd220aa4cc9a52498045955669d006c0d14ca055dc2a0e425eea49a12f1a856d28492e71a971a280464674729348273661895901205134320156a50864c6a9a724385b2a79871a9986378b8c14220008938b78338a9999c5526bb06164414551013046232864b50739b055c718ca23b1ca28674a7c69ca7957a224459129e0d5d20d5d55da0050088d0c816846025d6db2e69e0d8a9d1a4e256a29966da304a0900044a5088002252c02003884001229111122a4a999b243b54042d5bb080d81a891d5920621c38626454b0bad8baa4b544c2d13364de3ccf04aaa444c886870cb24230024e026ac82a6f44176b0134ec9912736874cf02b44e92d9131c1b1b1a33d1ba222cbd83380b012899654241056482248c359ab92d38c4b5dcd39aa0dc2c7058aa444866c7888ae851008e2e025012cb390ea1046e6a80ed5782b28274cf7635258268d537301111222399b9b2cab4d09d02b2c009a00a93dd410421e624848cbb52c5ce1b8b5455935c49a35cd06cccf0e866aae92aea92882c0260442654a8c2c06a10b3538f16944e83470cf136b0f4d13528223ba1b1521b32bdaaaab40c1c80a0410a13ac3d404a81b2d9c950bde4e50d9942b21b653e4dcc091212554e08895d998c1dc84cd85640640986921cd14294981cb06e96270ce2e9e726e292d0e2daa7842227667a34668897955101605134328052a0648762ac4731ab9c1975b74858392b988a142200089244435695222563744ab5ac7174610128031230a749c9604ba47ba95638c1856a7939b8685b78cb9e19859121cd5d0d6155e8405c248cd8ac2984126a111e6a1c8f2d6c58e6114aa1d50ae20 []
private def s11 : State := ⟨[2178,1344,800,2305,225,31],(readVec13 [0xa00ca0248121090448124052018c044422111048814242111084828412208904281840a20490226103041810c045202841410a04,0x6803081820c08602300924091048421810a08484221480a2050825012409104841900c40612901420a085022809402]),(selectMasks 0x3f8be9c3fffdfe5d8b00 initialPairs)⟩
private def t11 := readTree 536 0x1282000a81003114a4001ec08002c0400ca0801e85282400182200681400f81100f81400181200662a1100061080188a484200710800310400c652520800320400c45294000f92000fa04001a0200690400f90100f90080f72888688eaa4450222ad0ad1406a0242134e852a3680aa8570f26d58794cf136ec709572d172e30c53c490007d02000d01003482007c80807c80407b1229423335554666587401530209867263b736205c471a89bbc18974a189a24b73451864ab92281000680801a41003e40403e40203d4a1a222088aaaab454bd0a81c081123b02180da8e4ac39b24dd564c5bb131c3954ddd4b43c92cb120201f20101e450d112a58a48a0995ec95c8dc4d840025c6d206a3309d2095cd92e42ea54ca18d9d529a2a6d69667090080f12a810006808018891111199d2a4222cb2b441c00a9838a4b01501a411cb942e0bdb4558ab3cd634da8d3a612363c4d06eaa66f08888d32ace0280442ce14b406908726d642f12ad597442cf0b66f0496b31391818888b5a442d199aa3c53a66362e00981290e030dc49d0649bc3a32e15cc95a2bd3542bca3125431dbd20929040011294a0009490009502000c82009480809480409310000008a6774722254769b315a3486291303827029b074b15c9a691a46b85a675b4a561c27b898248004a81000641004a40404a40204949091122229cc429ac900aa018853b492321290598ac4d3b438d5931c49ad3dc33cd353c614080032080252020252010248666660c889111155e18a805480c5269c26c9508190e85b21ede3069aced5e8e1ae1e5618e40901012900812226aa2a6670e4c88ceeea0d002608424f534a0690a0e6ad230c4f748ecb17650d5383726897328480409095555522243443483ab64247301320716c78050289547954b1a3c698893174a669bac7152aa6998086664888d9591114ee9941c61c04810cd91f224091a42ca9ae45ea14eae0c55f0571da16ea092a704a41000640801889111111b1aabd225b1ae53c4d8b4ca380b0229e483c101a614e5928bc34d5e4530db9cd23d8c2b54c22e555120101e2488888ccd15a991525e5ce514050c1584a440a8edede032a25145aade952e5a2d9630a24df1ea6021111a584584222945867b9975801a03323190c10a246b7a24b87956c3c95487a647869b5cba8769e1111111223d54d1b1a65399a99a32bbca8aa00b05183c9120dc3a0954abb655c2c59bc836341cddce452645d60622224ec8d2866a8ab34aeab2d24028104862a12e366a06b58990ec535716c958e4d34e4790cf7454040880789504800225422000894908400e2100048a4a4100044a55555572234b43a83867b6211160014208751a0153924ccb808bc39a726a6438b9c39a1644b697a867a40cccccc889125d62a68a0554060811d016e4cd8829cd2561c6f185a95e62c5a1316a458a2dda58000003324569a567b7b34678152a49bc713085387087081a45692725064a7261a3a619b3294960ccccc889169d2152dda0915c050815871c40ec0ab0ca4ea99165e2e25505a9ea6d61d8f2261a60318113336994447856576065501302289154a14034830b59b862957a26b817acb75a697a6b43c9a11111114dace8888d6555c221ca84680600a558e046d0309d015265ace95f30e2ade9a463329cd8adda9044442449290ae666a8f6f30cccc72a802806a438c1305487005675630b8f52f6a9531922eb6ced891754820888c9a4d3a9a43cb2c30330098111a10b2d8b855d06365d4c3a9a2cd3c1a13c4d32bb5adca0a46444e8f14aac6ef6c22c88899002a12664e3682540ac04e9990ec7752d0696b2943917530ad2d14024908400c480000039342d888abb3dde55e0999ca351c144e21900290c848cd5c2a3933aa651ab3c1d25b10bb8c51000000058a8f0222eca918d428926d434506f528412430137108ed4aae648c6ad6e8c6ae42b71300000001392aa088a33b5c4c30a2c9a50ab9184d290510c448ac39a6355b39de41db2a623d93644d08666468b70492f10ea2cab6030c06924e32a26740f701896f4b25182cacf24b56548cf4d724282400182200622a1100061080188a4210038840018820063244444568b48a6672af778d232b271109002806ed7390c454070058742ad2f698f48a38d692a34cf116b58f55c1591115aaa36199aa44c484c39d08b00a81a2a6488b9029b50492135ad463c53264bdce43b5560ddbb5204cccccf2f2a448e934ae88ab0a3002406847682b4d204cc08d632f759070722b6f4eb965152f750740284400112908400e21000489110912a22b6199a2d4dc054b9c4300a01ba15d44492821c06160b2a64dbce328dbd28bd34dd3463b510424224a88b2c6668b4d00ae70c02806e8436111238870166d24a96cf4d2b50eb4f937744d4ed300000005640b0a0b43b9209b49651b3ac4a399004ab84a43190ad25d0b13ac320d9ac2555bc90c08002c0400ca0801e652502800302400c45282400182200622a1100061080188a484200710800310400c652520800320400c4524a81000680801889a38bb999a4352aa9110100982a131643b81a961addd230c4ba0c65b54cc0dd3a30d4b1e2cd4b06ce3466ce8888ace028044aac13540690967230c52af452f02d4a366ec4e83670719101b2c4199b2ba222bb00981150b05c201a439da13b0d2c4c0a94bb552bc8b593d9c2ce450622226668888ceacf2027004842b8348612c608b0f24d752d04af570ecb7584f3586b718111112223bb9ca9888888833a040ba8b1120c813d5c6349ac1d35ae4b54d9e2c21ae3d1ac490666664448888aeccc530b3202a4108392c66840cc068e30b9734b42f13972f747156c24b7512c2444422211112b3ab3a3b3ab80a1819083cc5e20144c118b54abdd65c8b1aab0dd3ce542a11e4c188000f84000f40800340400d80400f80200ec4d9644ccd95d11115d804c08adda02500d214e6c5da2964a854a5da095f05a2a46acd2a30494820008949109111199d23b22d4c800a00a1ab831044941acd5e52b0bda4138a5d3642bd5a4e3409a9cb4a0703106664c4888ae026084c2a8050069126a56352cb8f12c24eb552acf6f268cf50818888999a22252b4b8099012290ab881c2318243b564dacb42db9543cb55d4db1be43086848e6f07044822222130eca260e208e8a991472a596c5270acf6d5224b04d274cb514199c99112444ab3b95b4b80b104228e5d1a103c02c30a2c5cd1aa4b648b55b9cb89353c470444e466708cccae926aa8a02e6108434b656609204cf30c3975028b52cea2f5174a52d3120620003e10003d02000e02003e00803a9317573332654444650149026127a870348430c5a21768b916825ba95a72869b354b861290400190200622904446511088895a159d15d554050c0ca0560065309ac0b2dea5618e6de9b22b1a2dce6ad508e668646562228499b5733333018203c4823162660b9a589cb47b94715a614ab7c85512a57a8c0cce4c8895111d65a49d5dc0548210c59ecd082640d2855d2e1a24569b2ddae8e258aaea240c40007c20007a04001a02006c020075262af4666caec888aec02804526ca8140691166cf0394b6542a52ed054f62cb330e911028888baa9b19a1cd2422231b343a809903c10a630e2834829c1524e5bbcb1d465b5ca2d5cd294513d00a1100044a482400e84200710800265290400112918dabb999b32b2222bb020ca00a01133e2453981a45cb158c4ad3c2cd8be10a95342e4dc1b564c06d0e2666aaea888eca026044ac901236069068a34d72f044f502d722e54b0f3886d5103232b111424ccab9999980c102624118b31185c8ac5a4d3bb24dac51d0bdad2b8932bd460cccc64448888af11052f3002a4068a3934cc841010862eb3794ca734f22f74757024b707202aaa991122224bb43b1233180a901a388342e51022b25b8c9c654e540bd98cd5b43c95c1dc9082400e24888888ccde52995a5c4444591c20c190562440c80da8b2929e326d5e6951a1245eee1d64e96e6041200712662666e449132aab5304cccc10202e40c8eb8ca0684b961324f035687502938e38d7154e59573342919112ab1b33a1c22220c50b80ac85319020d13285a930dc39ce539da4c4d2463bcc62dcbe4b0a1100061080188a41100742100388400188200642a4100064080188a4a810006808018891a189911323cdae21a0000bc2b0218451b3962164c8b5e43ac4a289b50abb54c58b91ad4c906ce3466ce8888ace028044a6ae1354069167230c52af452f02d4a366ec48370d190810888aaaa4319111998092821acb5c0882919055d3b644a3cc52365a464d3db1db3a440c8cac445093294e66666030407850c62ca521736b12294f928f56ac29578f0aa2d48f5181999991122a22b3bb93c2b80a904230dbc9e2103982430acde550ab24dc1b452ddb8ccd448082200e24c4cccc9c91111556249999806005481915f1a40d096cc125ec4e32a85e324aef1aa621c66ea660422225439376a67ba1113637902410174521832840c0cab69c7a859536abc837b614683bc59961282400112a1100044a484400e8420071080026510d2915564898dca495d998044404d4208e5b052e940a009ea5a30ef2e0d25e985eae52a715cae278422007126ca2aa666d70888ac0d1216e0264852a2934ea069180f42d6ea53970ed4e432d0719568595282110038901111100065759647b03338528203a3c96a32b1108b418796524ba2b597a6474a5637450c97960ccc8cdd599a2a584515e56805d0118ca0640e96db01949e2e52968625eca871ee1c9659264842444442226eceacf860000c95448b282157306e0945242d85294716eca0ead158b6740ac70e37193c199909aab3324a30a2ac809383b1c102429ca832b0cd2a44bd8a1214c53d0c192356440a1100044a42200742100388400132022222000cae92c8ea06670a5040746f28c6502360d830f2ca497456b2f4c94996a6f4c15372c2110038938515533387b444560660a0132426531469b503460c218a75b9a7982682197ab7847ac8c0855154485a1e15801d8e4d02832c5200e548ae566985cd4905aa1c9d205820deb1da20504800304400c45422000c2100311484200e84200710800310400c85482000c81003112751772226584445860333300123436273b87a024890ab16a958c6a5c17b9598176abc9b549b98085998889d5d115d805600480cd48de25a8092111da86256cf21645eac691a251ee66ea30421007124444e4666c892ad4e6d1202202c61084b9362486154096ad2990f134b6ed8e2d7318e26eb128211411223b2cab551988bb400a183b21018894a05a9652bcb1dc45b2bd649ac0a55d29dcbc90a1100044a42100742100388400132452444666d2eb10b4c622aee8028112d15820e44070c7570d58b28cb28f5642f728a826b2a72c21080389011111000375967b3034858264a539627428110ab085a32794697645b45793a6c07a9b8c0c94888cdd59a95d1064404d011cd4ad06498c202869dad6619624ee1a9ee66e99e32204a09000608801a05003e04403e0500060480198a421003884001882006c02011c010118440018420067292904001902006229646ee894aab0f02222220064cac21620e848b112c779524e70c52f74e92774c4b1269759128480807c80407911575511122435084081027ba32957012651b386a479487a936546b59263481bab984240203c49c0cc999a222bb030b8098113a2cb4a01a45190c5d2cbc3094bad3dad0b41559b5e344188000f40800340400d80400f80200ea4d8554ccd1115d804c089d2569500d20ec65da960a184a5d68ae285a5da62d0ee00884001c04011c0101132444444e2ab0291102c220ce0a9066102440b32e8cf31675536c62e8b48c316cf58ab271840880789504800225211003a10801c42000e02008e00808c22000b111111142476679933333025905640837ab381104696258ba79674258abc25c3b7c6954249a94108801f020047004044cab3abb9ab2c3cc20880aa1218193d0b8183e294b543dcdc0b2c0934a3451a95a4c1082222a6886cd4ae11100eee08860264c50ea550e2208caca5347979357073790e73578ad78b2c282400182200622908401d08400e21000620801b008046110006108019ca9040019020062258f8d8000444a8612a92230402f6775318e204c46d096af4b8f3486c914b26ced500d671c208808090cb470002243509518b1a732b689b210267356a84b7a6587349489523450643780108401e210007010044ca8aaab99b23423211012c839c188212b98642c8c535bc8b25c3d34d125960b53dc10908401d08400e210007010046110005483a44b80011121b032a89a0c528bb15be29b9081352b5c264c4d239db1c54aa1c814de46084200f81002245499598d4d4d91040550121d4ca501aa31dd8864d68e6c52086a1a6a49e2dde84c080022524a0500044a4a0900044a508800225248420071080024525208002252492a04001124b552444ae88890cccac08024066f4d7750048ce0c4c862b12f7430e76b392350a6b82e5191330011158aaa801aa21534ac39c9b2090288345b102cd59a40bbac950a45391bca0855d3c506b33288d1066aececa0264048ec3134087092c610304b2f4c594e2d6b6a52b6286f795181bc422234c99baa2b380a10132b8cc5021c31a2048c13cad315d28b63c59b928dc19e54606f22888d11066ea8ace028404ca751360870d28810304f2b4c4f8a2d75366e4ae3747351c099991123cc2d49cab0b33300c1023c4b29d13193065bb0a9d5a20bd5cc2dce2a19448bd2d24b04c332444666714b32568288802480ca609138e406972722d14af8ae35096d4ed79114e24acb73023bba2214112cca93228aaa80a1818b5ad3e024312cb811b0d42e5e43954c4db9d5358c24994b06666444c8cd0a8f0c8ece8ee0240b2254e07204a86d706c2b49719370922cf4b275162f4b90d3010bb9111b4da22cc32b828b2a809021b1a2e3c0123104d3dbc8dd429d8b51ae464db9a4d40b144d04a2aad2ed6f04490f1088c88852786024066cf4806a1251374b962ec95792830ac76e34a590ec551574822222233354b8654cb6a3616668848a0153041726782930b5ab0cb1854967ab9451ac79c62a87c39ca9a408444956d1d89919dce661180494122cc64c694216e432f16119ce9e51a8e09f08c99e6a2a482222233354554545b96837717708658015307149768203ab23ba056a8419cb1845a679ba28969c68cb9a611c44911d6a99aa694ce60d55546d805201cca8d945d0252303286ddaa0a6568edae715c9a248d30ae88466664485557979ba3337335111897401520832c3116b4066450659b27a5c872a93b8cb1a449ac27ac8a61266666444555538b73ba7393330944596101720212b38466740545a059a1b83c73cab89c2a98b1a7c988bcaa0a686888d0cdd9a25d9d620480594150d2de228480dd808c66dcaa51e2da9ae5608712a654e505222255673a397ba44444116a7019806432b411255045a02a8c63ab79a7968b316c79b385c86981422000894908400e2100048a4a4100044a275772223333a688847824944401290545748c730238386031b9ac465a95617cb1a97ba169286b9c04ccc8891e616a4e5985998060811d20d94d49c9832dd8568ed2c5e92616594ca245ea69240269a222444477886924333012305165038aca204388b41967b8a5a16397759a79b126954900cccc88951e5152a9a099a1805081d946da8ce482ca00f1e1506a6e2455da91e62a54e2ade485545232c4b98a96b836266160192043475685a920b7b0acb17948a312465387b165391728a94088888ccd15995950ee0d91dc222004dc104871e2080ea68ec1a5916df29d51a6252328716e56a670444445953266232b968b77177026601250a18347b64053b39b06a81296735c9b18a2a7c4c75898a9e155554cca12111c9a21eed1a444048c1c548eea544c21a8161ec929a2505e6d91e6da490ea9a2604a110004494e6291133c24c4c3a39a1999b08bb42c809182a15188e5b1039d86245b4d622acbc25b54c652ddd0cbd2d506cccc66aaeaee9508288ea2c026408265284acc60ad410a370e9453568f075370af9135153281888b19abaababadc22223acd300a9032195a44889826501ad493e5c3313ac4dd49b4543cc35cc09249313bba222aab315c3ac18999824a52cb00a1810941d23b0232bae02cd89539c1c58cd5e144be4c5b555ad4044244666888b4d10a906eaa08c803460ce530b68407498500942ed6b312c2f6a32514d566b7133419919aab3353d4338a232b42809484a1902431c28349e2b0cba2c3950c2509b95ab8d413d5ca0066672accd575310c288d4ac2a034844e47290c6e1780780c373508ea2b2ce956b0ae33151653044444553a2d9ab3cccb333239240a00a81109a834940a02cdd463a659b20b3de42d3994db9a551ccf0422308f495644f28d920932546770f6024070aac32c631604a1277588ec6b34ec9914324f8944d8b14442199c4352a9123accbbbb93298d9980c0120a44b861d04149bb2b5d20ae4e0d35adb26515ce3acdd0094120008950880022524210038840012292904001128c6264ccdd5911a1d5e008988004c90951caae680d20c321e305a56e865619eaec58b19ed4d72a6832212333444767a435515013502a240592893045646c8917bab176ca986957a1b6377a88e0e1dccce1911a5d58152404c0894862c5e80d20c2df166085daa9915e6a591926d4f26a30265922265444785760658012033a714879a024820b9b316795a89b58176314654b92ba38e0dd98ccdd65122555d8055004c08860a529a80d2182d3059ea562ee1645e8ad19de56cea24000000233275763535511119b4bc94b8a8102314b0a395703694c2a678ba7561c64b26527ca58c9a088889110d5d8d6e1a2e8598215e405d01448eda40a90ed0a03060d659e9f16c62a615cdea5b2e670222223354444b59a59974176101430762809172630aa2b84ba54798c3695c77b591a583638a9611d999c412aabba454aa32200e528b80e1034995a0d1c043a9a0289359d64a535ce125b64c3dd4bacf08ceee86c452b5142b10c02460a28640b10ee81524e46ca8f0d5230a6aed634c9353710284400112888884aa46c74652d6a46e0c2d102024a0f2936e2c900b5684154a46f396306f8d73158cd6719313c18c111b2aabbd4c0a334809a0229c1023b13982b612e58bcd140c531bb142548b2cdc409412000894a1100044914892a2ba533b4c4441999982b2ac48b80b184a151c29202bc59c0548bb65258e2495d33b5e148dabe5d5506e22466eb2cd3756888aaa2c02680b06408ca2e6131597572ec34508b306cd2b6e51649255281b33319c3aba3a4540ba2aaa8c00b902899024ab598331d258d93a54c4d3a459629e3544dd64cc0914b331412ab99c5354a22200ba8c809203a99521835e11aa5028dcc3b650c5e54b3cd9c0e42c53ce00000066ecb06cec44f122654a86b6042e1072d2752cea8504c2f082b74e08c309150c19919a43133b3cd42a8c480ba82a21902889b485c49b6123cd5c4930c3d1acbd1355c450a11000448000011121bb45c3b3e0888c9ae59bcaa0d1d5340aa00594e01149ba5ab642d9c3d233c203390946501110508ce6c6cc46eaa2f6024a0a8864cb211094f0c1994e36724e328a6c33144cf36f1424a0500044a4a0900044a5088002252484200710800245252080022518c3b999a23432bc011129000d1212b6153981a458343c58cad648d433ada60b3c8acd9a34dcb184002024de1a0ccd115d806664068088516e60c0d202059ea560996885f2cad19d5d5ace932620c04010127110888728cea0aea028044d230b14087061484f522d966d2eb16e6b04c2f6873650c60080809319944433675670158014022564bc9a043830b92a18956758a2167b6837927b537ba8805da0888471090d82daac22815cd146e080859c270d65e129a61a9cd162856dd0ca46b230357774443388b750588806266013422161c86704384087b95267acba965239a57ba1b9359ba96044445620cc961a8948882d191c10e5e6806090420eec70e6d4a1a9d9d172a6e5cca8e15b319e60000003b91143664275844122227819c5823642079120a7c5b34869aa9834b56b60a1316b49a5981e890b2dea160044440000918d14e49a29c4098dc0ec54916a25ae4205d92e949e125d6a5ae505111158546a8764266732334b502803ab910631504671c842a67b9c278ab953c9459782b4ab99829da59eed72e66644888800004d54450dc920d69881946924210e9ee171863009e0299f1ce586a7068028988b9c2a65b7a841777313334166440190354620738640288751ab6579381952acbcb679abc42a5ca412844001128c8ccc95a21aa6dc4444411240d810962ac0a050cc1a31471709aa5ede569af0aa51ce11c5ade66855515777626982434406970163034221c47507a9785b936c84aa189b236ab58615489b8c0e221968dd6509dc909808c05850c41d2180e2294ad5ea504a56d9e29524f25ea6da1852555338626877164445901230418320645a30b57b597218a69b167a824c95a96789a8a1249363336443a2aa9a28220a39c19ac3480b8110a9521b4843ad82c4e159b559c8a535d4b98bd62464dd0006ccd10a6b152aaaf08c20304862e652a8d701216e966ad042b4f2d46856330f494531418899bc2ab54523aaa2224880c0133a1952a0c82a01cc5b91d3614534bb5ac0cc3d9355c708a2634f288d0d160c6c86eb52a06804250436ce34a0981474ac4eaec7139236e9370e8b1932801111632001aa55de65d808894b2bc8409ca9d3d893120393adc1cd32532a0c1e4044a2852534c12cccd7246b48eae424a66ec2864030468211374ec0d20ef8257530a86e94a49194cb9166a972c2504800225422000894908400e2100048a111115446373a6aa0526704434024587891a741904bab078b52369a25b3786ccb9563a2c8ca9980e259110cde9159c05540500885d88d66810e24146a1e55adef285a0a8dee192ce6e1832999444332a755018805255013462156748590435907b612a789bc86a2b2833a614ba7b900cc8cd55509099ddd98581d09c0514205e2959ce541cf26ca5072284e09ae910aaed94b2a2480666635328a3577755548101274418329756009660bab1283943b89c52a57b9a132ca48c326eee71e9289998800044448d094e5460da61406d09419d8d26a2f1c69c10a29c18c9e69d225853abb8648a9a77720001111243225386192798601b52507574c39a86b346a9bc84bc0c40179c981282400112942200089448aab538448f2f6b11310466668220240c62ecb06a2804a1536d498eb3492f6d18e73848315796d3c000002c188a1b2a3d42091113c8c614de32a10398d053d9d24ac34b41a5ad16080b1d9b2c80c4a44cc88b1262886671002ce0e30a408650c0b3954a2938f686a36cf56653308d6f314291112ac2324c4a0b1999a080a83b09a948195ade404a3cb545e0dc24bd35b2a539e3b547008ccc5446a94eaf233606ec286c0265082ea552ec8c40e142ca997313516a78750b797271732c284400112044447060086d56a8ac8022252cf270232e756824e460a4f38a94d16d52770a961834c8118b2c3bbbbca9ad4420a0a080ab0311a994303ba9a3d8a4ad4158c51b25cd3945a254c0092503001f02401f02801f02201e85199aae9e11172618d5455548c5cce45e5088806809e0ed4da481201318b06696f1cde95a269ced912272ae26ec881200f81400f81100f33111122688d62aeceac4c66666a884aa0434164e20c708b40ee92d8b36695036d9343390648b8cf36f44408807894a20e19a5cdd4965e6585555111124620cc04d80850815220d825e2d6872495ead6e8e892f1ece69b32ea9801110054386c543c0222794756579028a39a3b241170631a87258946cb1054ab6193564086b9609ddd1ae288a29115c1554064c06100498cd45cad4de01894312c6722918ea62e2de5aa710aa6e6881100f1293355361bb0aba20ba92a999199a1532401584cc20ba9d5405b853ab909ae544dca8e359e330a45e4c652022232f8a00a955575044457268c61051262ec0426ae0c2c8cb869252a290e8b814a8f2190f2800004c4b911a39a34958888b52bb2940e4d1821082b4123b03d2c9dbc229d8a85141a4dd5a3cb092666689331157a4b952773329344884550250174a167368501b09b832b857ac9973c46ab296c4ac8bc8a4215521a58cdadc94192452622540580d09cca8056260ec2e2866b1d3190a95d8552c729ec9e5077573139661848a08846245275502106b321398a7750680c592a3149bcb9c4b1ca4658374a9961ddd0ce209a4e8a6415184525615804c19148cac05de8e24326172a6c91a0eadd0531ee85726e60 []
private def s10 : State := ⟨[1344,800,2305,225,31],(readVec13 [0x841414209104482140c20510248113201840c106043011804a805202841410a045012241110884441214109084442120c1050824,0x1420a084a024812209083201880c2060a901420a085022809402a00ca0248121090448124052018c044422111048814242111084,0x3401840c10604301180492048824212088604282121088520288]),(selectMasks 0x3f8fe9c3fffdfe7f8b00 initialPairs)⟩
private def t10 := readTree 4 0x41800041400041100041200041400141200641100e72805803 []
private def s9 : State := ⟨[2082,1344,800,2305,225,31],(readVec13 [0xa0450128054019404902421208902480a40318088844222091028484222109082828412208904281840a2048c806083021808a80,0x3401840c10604301180492048824212088604282120a40510284141094049024412106403101840c15202841410]),(selectMasks 0x3f8fe943fffdfe5f0b00 initialPairs)⟩
private def t9 := readTree 521 0x9302000b01003114a0500060480188a504800304400c452844001842006229442000c410031149290400190200622924a810006808018899d1b9a22a33291114aa343b48300a011e4c0d9a85215982235a8cd463c0d29bdcbcac0b55d3b64c15e53092888666ca444b2f0b0d2e0246102cf408a146564978aeac29157730e2d946d930924b4ec7593024a22199b1292914abb43b480918209bc0228519595bd43ab0a455b0dad3c15c2d0b64b649cd5cd04230a6666f504444934aa8f0024608952e0380c65278c56d6e94b130f52c96b2b162f4c2cb70f938211115688843474639534467770172060172b1ba8c58784a3689b2529ba654395a632cbc93a4b3599e04444cccd1124a95589004dc0a08540664f0d181321a695ed5e4a1ae9da2acb159ed29523848cccccc8889f1511126a149060405082170640cd9c92c81295e325ae1ac5ea72e95da325da456a69a8005264000c273333654719c1b67a539632103800cb495a6284728956a987a245bb0746848e154554ccce650888a1d90064c1908e016c28c98964519ea32f2e855da1c5272e2a9e0525a40468888a532e546664e4b4cf3622202610ab8202840926c9247750f36ad8d64f34b054306918cf74ed14412c09999b5c9112d323ac00918223e53c0b01949c585c5b2d24bc8a533e2b4e29428b5c3cc906666644450caca8cb14e96488ce802a4063682e673041945018b90d356f12ca2e94f536c98b516f9734818888d3523b61999aa3c4dc4d2c2aa00d0159628308bad1c81c9cc13ab65a4bb265d45ce3a4313242965d409290400190200622911111119b1ae2a222329ca0e3500a03b29a03c149a015928bc34d65c8e2b453c530db9cd5c8e45cd500622226666888a454f134026c04e42a8032646980930cf6a558f3156cb4d12b96ecf508b720319899911164a332b5548ad00a9039a1545181318258bca42e3e4d8a42c48ab3d9e2c5cd35bcb00000086a486d0d58aee864f22654b832e2816b361812a48630d70e6a8c554c0e70c4f1495172c000002192a195431663a193c89ad460cb8a05acdb604c2a13d1b311b8c252d11a33db138545cb062222ec54ec4666688893332a02611084328a32060c87904ed58b6f6d18a54d84f714ab5256f73424a4100044a492aaaaa911121b1a19c2433d414238099038e45d028311c9942e3520e3cdb89a355ca54dbb48b2455cbd20666c6888a4c4a44eaeecf002480662f41074085648f2f02b78d34d24a2f50ac33172b0c9152800888bd213de00002a3b4aa98e51a128c190b1902e0486253ab4c144da3d132b3a5c3cb5c544b0626e6444f0928ad0a6acc2cc03040680ecb4684a656b73908374f0c2ae72832d0f44f135975330245555522223334444a782781701b2066357905032452c3b187ca699c167ba87a89cbab13894699a145554cccd110888a9d0054c19908dc1420ca89532e46195c69a71ee06a25eea1c525a28555552222397446936ba32434401720861541b57024982309ac378b9636ca4597c8ba9a6137b8a9c0ccccc8889d69525699a20a116005080dc6e1a0e80ae0ca82d24569a1e4572d1d969a6d255d1b1e7091111922235643337685a8cbb358015044721b7a16023a03b9cc637b4284b5698a79685caa85679aa012904001902006228888888cd8d5d5211194f2a1eec6da5004c11972c1e4814d30a30d45e1a6af285d5a2522986dce6ae5e72aa846666664444d2a88892f048302028410ca634061648e4e94ad192f71922ad752d6f518af2b578d3402a55000028b111132a1c839d8b4211d188143834c2e5b0a3b24d2c0dab8ca644c3a5c50666664444eb4a90b36c92508b002a408e270ce756412c5616922b4d0f62b308ed156e872d153953818888a3a22bb1999ba43634a4cbb00a011290c828c5a1b01c9dd32be15c5cba42d663b45cad435655009442000890111124b43b653a98bc538535556666601947224586711c40605cac8b39a527cab8234936bca879ab83ba2ac084444c949159a91a210e6520d5554049c0dd865d406caa0aa02ae51a8de116f0c95b126ea1326f0e68826661678a784222575594575544a4017036389504b65a260252b1c78b9a3a187c4b984c19a19bcb93a21442000c41003114a4100064080188a4aaaaaa44486908c68d51468222028410e62e02aa05384aec94d39706f1268d597974ce712d4333174000888a1abca80032a44e590a511b40b19083a04d8494adbb1c56255ac1bb3caa351c542e3c906c6666444c92eae9574222e02a40ec963026604f0414b2d789072c8af5710934d78ab0324f32c1b333199ca92a14caa5a22a00cb8190b20db1b98342c85564942bdb92d0a5c215c5346525bc4b000000222a867326b096caea86e48357182e4e13432f60c12d0a6573546858cb05874a90cc863134108889911243c22454c9cca41bbbb80a281530cab80b925934855ca451ab29c54b65c3e2d9b5b9e1b5109422000894a2100044a494820008949199981b93bb5e233323caaaabcb4883909954ac0998dbb2b4ae01324d5c625b81450455ca5a0645252d20888c8666a4e4a44eb0cf1202460d22f4128b40656948f02b74cf2d12a2f64ac2915192671928108889999a52911132baa3c009183241b8588b0194d495bc2352dcce52b243cb463aaca5c3d4b0444442222a8cca86e8cea86f20a351162e12524398c5208b166f4d4810ea66ce097468cb79073019c1991112b4222d2c43b132a580a10398c5c81e0592413d33b2d0cde2b9d4a0c32bca0acb44d64e0666664444eb4a90b2c90e508b002a406e330ce67584165616942b2d0f62b3498d74c30938e8d953848888ccc11ac2199c32e3b5831ab00982249633d08d281e05bddb1c2a15212b43d65c3d31412cdbd5008955554c888d2529d20e28dd9c44405181d161c4416c90a02ae4f299ca590eeb20e5c62f1ace68a26806116178637895559444578501502234205431b05a46bb978ca63968b327a8971c4c3a698a9211111111999a52db222b2dc39ca34d0880b1843a948881529a61a854523cde32434dbe2c8c5db653ce3c5304222244448ec688e73130e52860240aaeca341620c49691930e872ad46f35712d590766c8f513025208002255545548888d1d0d118d9e689a198007082d4dda6a14189289a732a2c5e4ec50e25e8dc5ae2a6312de88433337222555445257382588012067741b80830924a3a35a69217cb4b9386a16b89a5696c794144444888991d0cce5ed1ad699005c0d624868284208ecb0edcda612b2e51e99611d96a62dd266048c4c8ceea27251119995e5de1c55406c108c81d560d98131d9268ec49721326a1468a1dae1c66a5aa808212225836669469aba364a55014708328ba9502786b2b0617954331a5845b41a914c9377c3960a14554888ccd111e8d58e29980481195c72c1ad4c9224c8e461f16e91aa4a224699df2612a658510800224cc48ce2962a511199a6f1e1dd454048114c81d960d9c1325926b21c66ca4e856cb0549daee61ef2a80666165222343477433593974501620568ac980960273a3b317b45ac8148b5941a89cab12275961422000c2100311510800310400c452520800320400c452540800340400c451eaa90ccce4949489d5a19e4c8048c1915ac412828cacf1cac65d62925f151ae211585e6c6327226808446453857222235769a701502341609a430482b8c27795316a8a135896bb74a9661c789b92084544cccd914888a1a521d4048c2124dc284580ca6f0add5a2d2a5651aa1f205519e6a9f16e582222211115433580753754379641a80b170929a1228298754603b634587baab36547067b3c80980ccccc8889d695216591e0a1160054811c6e19cce40ae8b02d28565a1ea16452da6add0e5b21b2a703111146c6479333394779590947801302c52a856110863909396b4572a8c274ba85b4c7a562a84bba0088888a94e295911125d6456660e2005410d9d24218b210b0ac5ea5acf0e54699e2c5970e9f28669ee884a41000448000000888a1b2b99de62ba0ba1bcc918d4316394d05b09c0604c3a5b29d521b5bc2ab4525a9622c2510666c64444aae8b08b3744b1002a408682d14060e5184f2ae368d39508f6c722ad0f2c3559328288889111323c199c3223a2d3200b01acc10d0388511a159db9b42cd65ca353ac63d5a4c65b4cc0a2100044a222224ac95b199a93b45bbab8cb00901ac163834223c9c239d5d10e32c4b290d658b62d48d3dd45d000000002226ece88ea6d8868f524b750ca528502062921213686ed50aceb1754c6e82a47630d2c25048002252844001129442000894929040011244444496898a6666af172cb9114307202e810c90d20561486c4766f78a32d542af16932e34b0a2d8f593554222221999ab112bb2c53b1a93809183c0d3c02204995d9bcb5ac8c562365158d32bc90acb44dc4d0888886666eaa4eb4cd0f064b002460942f0c088166512776542b2d0f72b438ec32d6e54b38d933418888b2223c1999a3c32cd425c280a014b10d8289bda1c01cbcc3262d15143b4adbcc5d662b395d4f0444424a8ab09266694886826d2ccc028a04f006ed84ca04695631394ecb0942f734d179342f3719374423333335465a4922245489a708972bb101502656c91ba30852a304c87ac1962945ba7b678c9ab1478476a60c444595159ccccdda121f25a006c0895086c146694f00e72919e616e1d8b259229ede11aeaa58222122444435533356aa9876a56377770134062186c7020a43c42a9ab35698c9156a8cb98157b78b9cb9a8189999aa6290ccc961552285d1111a40680c94a1d5059ac0dc1972e68855e0d2b25de6092e45ee28ee690626666a89a833325855b7a17444461012037523c541664037065b8ba2c5791c879ba2a984cb4a89b79a4122b1144b3335a226279545573666878859101230b24a6880190c325695c1b7a4387ac896476ba8195c7abcaac1844449951e8e9e25e560cd56005900990a8e54046dab0f311e294e28ca55e24d4a6de119cae5861111279479356ba785b7544801603b362c584911a06c0cc957b832629845a74a2b5a794ab2961422000895108002252222162444435533357b7a7c435799901340762a789028064374c91c356b8acb571a6851b2896a5cba8a4004444000152d50ad725930151c40ea08dadca8461c0b25e691624c9a4d149a294f2119a56a258777175222243346634a8369450142057bac890870262a491b365ca16345b8931b895ac18265960ccc4cd511158888915699e55c9200500a4d8724218c210b0d6ec5522a5e99ee31e865ae295e9e6706111127475b365b7a8955a448017032362b084911a76b0ccc65b83293b7648c4a29598459a296140a000c09003114a0900060880188a508800308400c452c2000388400188200632929040019020062280000d2b1e5ac9110e28ad8aded441054c6ad60012f059231ad1e4c949ea6e0d8d619ea4a5e98a324e88c1000c1244424ec86e6728d0aaaa202a064098b04e470c72c2f5931706ce29354e92d79162d4af317246010060913a6c2423243884c6915901250377c90bba2c29c0c35149867568314721435a64a87658699230040304929132b3d1ba4a942222a00d01980c2313b520121318cbdac55bac0934d58cc1abbb4d4c5c9022230b2a86ea86f5256eeae802e0c6050ec22d1819375296a745064a9136d4b26851884eb747301091122bc99ad254592b32b33bb8bb80c819c25b3b101d4851598a4c5ae43a8b124abe35c54c0a6655d2183444eaea677095125888a88ccc2cc02a0670f68d240752114e758a32570ea2c492433578b0d69996f48211511ac3444675753877967332335902604501b7381a470174882a65c9b9ac2b3864352b96298bacbaa40525120d88895560e9ddde858c0580a41171e9d09c0d4ae6a06cd9204daae709a46eaa19ed4e58221527b34446765b97976993331358801604802b939284a0264c5c781b9a61b7c9a5a5317cb2a53cc8aa612844001129610001c420009111118c53222294669cb446442333301a02975c035118230ab3abc9567868549ab74978c67a6b589b8a208848a5ad55551121192630cccc0640dc08568d89d4a112d865e32ea9a25ccdc6922e271ab16a60218a2564655a444827776733130160320254737295454bcac5618b98961a27314897a9ab6cb99804c8ce9dd555998e256614511ec0581080ca9520dd69599e6e848e1072966118a2e6e1c66b2e66033233946555666a9ba78a11478012057032ba193653865c7c98a42b8a47c9b24621781a499b4981422000c2100311584000710800310400c64000021d150d950ee1e509a544444689a84721d4483298024108e152dd995d0e2e6e24c9d94dd64ee28800000c83435543786755461111925a1198c3512005b099b2b7438a64a832657427a63a64776898088c8a5299995552955e14451e004c19c0ca9464a5ac95b1f2610eae2d1f2a4d28c5e069632d2604a0900044b133354292ab924cd5e0cdc999999b0bc22200a02b812c98b322d86218953cc5e65c13d32ce51bc45c96553c580c6aab364644d30b1142308888ab2b202408c0656282aec50b45512d6e78f66388952d6f2f075790f40284400112ccc6cf24446aab0f2ce348888b02024088064d492d8a4d0a566e3153839306f7431572ea75736f380c1113999b2aaa3aba8a400983203194d23961c92dc338a54951c0a48a4bc54b2ddad450940a000894941200089494220008949601001c4200091492904001129111112225a9999abdc4b3a853c3500a01b8dd24908421e1059e3e5ac4d3452bdb64ad13b24b0d2c64b5204844686a8cacd25171091002a612217104cc6e46cf628b792f46e8a250cae91254e36a92d52823515522244333397542989901320764590560c2358347186c9bacba17856b71a281b8a46a79960a244ccde48889521c048c15195c2ac18ca0cad05a2569c6a5d9160d465da0529e6e180973000622225ac37650688819c1b354988721402870ac6b7c9435a62a7353b0647a4c95653698155694988d10cd26e5a5e10e06004c821d96016c2c8e709e51d8d06a2cb2c69a5e30d46ad1d6a7270444422275533597678a283580132046178b449023b62c0a3a159687b85917a6a7c84995a3cb69810860088bd91114523a1c30d1c2cda9433129838289458a559d3c4a6343e481b24d8b81a4bd31a4d0622eaea6666c8b49110032044c48302ed607006a734af368d12ea8c5756e35294b2f11424666674aa8e44452994c98a50c40eee02ea102364ec612a58659490b436d394e90d33708a68d52f7931482252299ab9111aab3d1b2b0098110a0d33a40195842dcbca98b545d44b3cb43a1c2d395cc802e0022346444574d46ec30d713484f2a791000a2508345928ce06b56728ed4c2e0b68b2c6b2824a410004499999a2d2391112a2232b8324331380a01289e33d984514d82548ba4d32c44bb0ad5d5b64e0dbc2dc5106666444b088aceaeec54a8e02840ed630e061648e6535322ad5196b0728d14e682b2d0d752419999113aaa22cbb3d1422c00a101b18dc41c8125b1385250acb43d0acc3db5c54cad23db49062230caec66668ed108f32f2a02c05482512a35607807276d2e8b14564cf48b0c58a8b12f752c111112a2ba3199a3bcb4e299a1c40c4400a2840be1c0103a9e11bdb8d425b64d2a58cb64d15ab34d5b4e5408e224d2d4888eb4d6b4aaaa672662ee02810464ca702ee0861949834ce573174b28792ca5712d9575654c25108002254cce6ea2dd5561129ca1105108848804c1988e909ce701501515d86e29f246298a6f315e1f2862626e902891983a832224b5bb65555333301a07464185379902502b9b61849ba753a78652ca7a18692469a0cac8a1d21ccce616aa55555111004c198486551c940ec0b0e9f2069a6da9ef26095cd12b1e25a6841712969644467a57c555553339371601908732453816b0430caba82967abc1a67c892c9b528b5a4ac2a612492c0200312911999a2aa591112da341d8524510b00903b0ce5351a84a95859d8ba4d32c2338c63e21c2c624bd5cc5108928444ac6aa6ccf504eee026408302ce08a124b6ad7550a62d734d28e66f3450790f315201244111231999bacb2b202a280c01d0d34adc10391b061b8aa55c3ca48bab42d4a13dc8a354a04422494d126666aaaf300aca688802c064e436a9020b46e0af93168ed92cb691452d72cf71557338138d93ab3c1999aaac5a04cb49a4200a819210dca490529e02ad50bb1465bc0b5a64bb435ba4be54f042244a8ac866668890ec10d076aa028076e4350ac212a7608f564cf91530992eb344d19314d9733819919b4db2aab3353cac28a23c00b02151902a41e202d2b560dcac3bb10da489459c0bdcd5bd4c062444f91546a6ccd2d6ceac2890a02608f2640c905540724d7518e2496a38aec8f8a6b123753753819919cd4baaabc35c3c4408a338090253192c0c9ce02c055bb24bd5965d10b2541a490b62e2a4c09422000894b00800e2100048a2a222333754448a755697396b990115014306127919280a34b3c486c7a258bb857a69c6c9ac4517bacba611888bd13c9999a224b4a84b280984323956288a401c821cb13c55e2ae53935c35e1414bad5ca06330b126666888cd4e02a044ea4c0d472806c68e9750324ea372f0b59094ca2f17082aad29111a2199a4554cc41b40209009b028abd413a8311c965ccc1a0d33da464d5c390b525be3ccf0aa2aa4446886668cd752ccd2c683002641716e4d00a0e4794ca95268370f2b6314f8e93553198f53c1408c24a51111a533c3bcbaaa8a00c82b1b183ab8a281512450d21e35cc3594acbe5dcd1c395b4d0a50669090aaa52d26ccccc228ee02540a2652c0e6e0ead0d731885374749136785694f5828b693425088002252c020038840012292904001129555564890cd9dcd2e1a109dcdc04c824631e41542c9e151905a4ef0aa9ce05a6d2e69958692e2a70333322247684796464660152081752673302b34098946175a1478a9b59a8623514aa898c111d088954d54d99ea0a22004c818645201142496d62d5ee4c5b2a1b1d0cda6890dd21aa640444442225337a9537cb27537019208661c7044952862c09875b139aa13587b6ac341a5bb869403324001e0888a1a10da021ed66d690cd315c48540a021a299ce52c6e519cc6a68192da45ca50222224447553335868794333a19901540817623902a643c3c091975a8b6758b9a56b7426b19b879c155455c890cd0cd921eda22220d91c05081d94721c14248e8e6f286da5c9268d32dda32968618a6a783332386895556664777871149a01805a432071936b057765992874acb5ba184a8b92312c6ba4980d905a8b288ccd515da222225c86804c255d9021e1aa40d694ec6ea71c914492db2688db0522d4a70492492580400624ccccd651488891555a2281621d859980540a450a1a0cdec0a2415c5d525aa31a9e6ea530ef12c69eeb2983333345542228744497852264696014506171c26030b5293249547a68a61bc88a375bb79c8aa8b9c08cccd612c888919e66d1dddca44600694205195c40c3208cca6a9ad25631f186e9eacedab1172627822222544533334587a967773a119014038a65271628043c0ca9b9548a6c18579b48b62717b9c699c19999a224ccd5c9d1645e2051840600c9148c229ac20de59e9e572cc4a52eab1949c56ea531d26062666598a333285554b11744446a018032452314166a034065b8ba2957cc9817aa7b3a87cb9b799c19999a62cccea8965285e2210580540cd14a5e0599c0e81a88715ca52ca26d1ec9d672962cf1260485c5de8590c4cd55563182151091ea80a40c48c58129e9ee8f017212c959ee521ad8661e24ad931628032122857a43366665a765510130449832065729b03656a184b952c17598c73b791a84ba8e0c898a5e50ce5d96a2055804c11d50caa0609980ec2a8651d5ade46965f20ac5a61ed62848a155624d08888ed16b1c2a9c999906c0481b04d669a96d180b03131e0c566d26e29dceda0c65d1ee688616665483387985743a55101320724628a5061a9374b851763917985aa9b5938a427b48c0c599911cccd556255d452805c08e618b01218c10d916ad9c6a248adc66895d2251e56a3076444875b2222585336309a293341844015028156c03b474972305397b618ac6c89ab8ab67951abbaca412824001129422000894b00800e2100048a222224449533357765869746a880b1ab0134061758b8220a43b327c6cb158a9a95c168b6c94935a7cc79a80c4c54d61a8ddd15a5a21825a805408d14b0206d255d9c1a0ca51eb2c5d96728b06ce2ad0a5e58222225a654333346777948969354550160381217959280b3c027ccb54a786546ab7859aa61b49b7aa008888952550cccd1511da82120da8580500e8496e1a48224f1c11e59685ef05d165aa1e2a5a2f32ae8062566a9a83332588875a1744446101a032452374166b034098895a2c87b7b5963a27b197b5a8c99c18999aa6a4ccc961561e85d1111840480cd14a1d05a700d0196ee68995e06e5f228a29ee2ae4d667049128bbc54c511112223b2d83331199a500901adbac31b3ca18128260e42d3dca50e31cc6364c0dd5a551066c66b48b244448aad100b043202804c286f57306174500ae2ea92d50ace39346ec9930d172819909c43d22233334acb0ab809021ac19502c1b84233b58bcc2a4d10bab9cd5c8d2923547000000b4e62442d10f6f026928344480ad706a092a5613254e2d076c68f42ca74306f4cf1c284400112aaaaa8cf6644446928d141332509662202e0482ecb374a2720541390d6f887558696cf18b15032f94d480000041b88910b3b59dd09b4a3d15b043959a02cc1584ca2b8b51940b229bc2d2289d2c47098100058080188a814001812006229412000c11003114a1100061080188a4a4000710800310400c652520800320400c4511112c2444a39999d2cb0988888814082848b4113c1e0981abca5d363524badc25bb64ad55ba34dd2d10aac6119988ccede1495554804c8240ed5ec51a540e4a9f2e1206711ca9d0662b2ea194d191650861833334445289014302042358a63770471925ab69a6712855619b82717a6455820cccc888a612251196495555406081806544de08cc94299e62932e92245ade915d8edeb25119e603a43ba22554865443765774701520301c7838624b750521b869ca321c986b9b4713a69754ac9983080017040016810007010017008017004015891110888bb2ab8340361909d0255819128c9c08cb4badc2522b4853c4d2c33823a32dcc47000000a8c6a8e90ad8f62222236f65724a75528c25600d92031270ae548ca694cf182eb07646d16f51948000002a1b2a1a1a8dc3888888cc14cd12b54621894853060384c3aa1db62b214c1bb21a93c5b8cdbc5d202ea22888ceb3670b2666646d2ccd50e05681202a70c2e8a8361558d256f114e538a24a6d976518759354c1110932a33a234bbc539999c432c08880a1828149c410cdd1383e535aba4a62b4c5d2ba4b5640d61dd653104ccca4aae490f931327667462b4b22ce88802861005872ace8b2a81624f1794cc24f51726978f543856719360284400184200622948000e210006208018c8888ba222111342abcb199999b4ad0092028121c508da43981454b62dbcdac3d633e32dcd4561b63dd1103104a66748e8aca4eccc2ceae03060a0494d2f126e6c1863492b650e2ac5284f7593722965530111912aac31bc21ba222230db380c2838192a0d94ad9205354389cd89b43d5cb1cd2e4d2353e4c09412000894a1100044a141123383748599a274554557677796101830602b59711937349b6278abc9ca45b26838a56b8abc42a62a814080344800002a1b2a3ca5e3d911131cc0a951c38a10b003640641ca8a53b53249bad91ab5a3dc95cd4b066426aaacd0ef3306828b12b4c02480ec64090a6eb766ed58f03257358a9025714cc32695935300a22241d119919a35aaab31348809283043d2db20d5a61ccbc0a6515c1934bd0b3e12e4549bccc0222b06646d8f6aacce88894ccaa2ae02681006568ec2306cc7944cf931697314ab5724992a4f5305403a3bbca454a1d95bd9930b44adc09100952c31a3b64b8105c85c0c9a2d609a5b3c2a414e350e1a9e500940a0008949412000894871f1252962cab28e08ccccd5515549906c8805e4081a8d72c915d0c21a6871e2d056ea59c48ee525ea1b22dac02222574576837a693333396859111018406012c392183a2b097b56ca48497856ca375b54ab97b6c9e19555d210888d68ccccd10511618049c1804a8d1726de080a6e185eb21d069ae5a4e16acd26ea26852b2687a190bccb9000001111235522245674843a7012528118493b59867a51603b80abc667b9a39c3a4128440011310f044575496eb700a82aa62660832024c692c50a714058e0f68394ecb23748a738b6872f714cd39401999cb4d2ac3ab40baa220c80c10282193421d59ba860dcd3c130d3db24ad3b90cb45ab4706674c8d0aab08aac2a928e202640804650a874eaea16f4c316523712c94f13952f6d74d1c18911ba9c454b4c4242423abb90a891100d204831da39093c1605ce1c5b2d2a0d1cb654e5a2ab3d34dd20926373c175699bb1b9000011111345533324628854a7013532b209949c678a5cb801580a67c6749ab9aca42085189a668cdd2d851c52665540499500ccac1e2559df246d4e9d4a6a1328518a9cf2e22ae50347412135baa55b08952224447b0830659a13602447150cb8b35a69c82b93781c29768ba5c19618995c9e8e26e54dd1505592118049c140ccae45a19e5b29244ee149ca06932695d2eb0ea2e504a0900044a687825265a29796663414455155a7183301230a4b20458a326689c716a98cb17524cb9c574897cb39aba61899a16164aa29d9050145d440490e8dcc991da418132d4626adc86149d1a6a26e62d62ae4022221114556c6cc500005b876b9b7319864924c0123712207a34569b8b53a8060a1b3c45986a9826665ddecaa116e6805945950591005c0d4a0ca41e611e43304ee895a184a2cd69319d0ea16ae60 []
private def s8 : State := ⟨[2082,1344,800,2305,225,31],(readVec13 [0xa00ca0248121090448124052018c044422111048814242111084841414209104482140c20510246403041810c045402901420a08,0x1a00c206083021808c02490244121090443021410905202881420a084a024812209083201880c2060a901420a085022809402]),(selectMasks 0x3f8fe943fffdfe5f0b00 initialPairs)⟩
private def t8 := readTree 342 0x14100054080188a00698100058080188a502800302400c452824001822006229422000c21003114b040012210006208018ca4a4100064080188a0333330000765c5c8957602222221401ac262173b13082839a876495b476b859a9a547b685496a7c8aa41d8d608889d8d5d0d110d1005882102906264aed658dec563055a9e0ee1cc51969d70e98aa6500653700006544a986270222221301ac2892175150abc79b364985a475b369864c27b639478a8c9a01951c0001952f2919480888884c06aca2885ec5c3219e565acd1f1214dda68d92b16e0e49322668c40007c20007a04001a02006c02007c01007621333200008aea86ca8703203750f64332240d140d0696eac46eb4c8508ce546b6a784e912024a410004499999991112222aaacd2160c56000c103a31e281bb12ddaa0d5b64bc4dc0bd630bcc55d340a4a4bcf008a4a000086d5516e80e84e24035872d6e2a2a14d9530c8e572a870eb64d6690a5068c71324021aa800021b65bb2283a1bc8815640b4b8ad184b65ca9209c3d431dba12a3391c142a14549188000f84000f40800380800f80200ea41518c000151e66251d84c06a1e6984988426ec25cd6e109a1508ddaa9e15090f09962284a4100064080188a4a810006808018898bc5211112aa9999cb21300990228bb4822811cd9aa58b43e540bcd325d645ba34e543cde4a042f10444ca6666a90024068a28e1300c47247312c2ea9550aec9362d50e574ecb490c2a8aa9999cca111143b00a9832093c02d81949acb0d3a465a530dbac55a4e343bc24b450ca6f24444ca67088886802a4128210833452f712ed66b14c6b5712eac628f58f8c655118021aa800021944d3a283a1b8b00d4393538a89055e5cab244b9d459cb212a11ac6359a4c149188000f84000f40800340400d80400ea4150d8000150e66659d4840aaa31e44989026ec260d70591d452de0d9ace915e1c4d62284ee6aee222474913572ccccc84450e0a8210c78d24ee420c2156a4914733470b7882b648ea947375194418888b199c3abac3322223ab0099032148a50081c359ad143ace5c5bae514bdca1d1522e4b4a0a21000620801889b8890999bab535a4ba3a222b2a813401a0d2428da984984c93d6230962b543dc4b593e5162c654cf02ac222888acf672ef32c644e0528074b093042c80f61558b670c22ac775304f387650c986f2825088002252c1000488400122929040011280ccccc0001d96de299c940888885006b09ac854d04c288e655ee1b2a91a6dd61d5262e11965de3278a71652222333754339444016205350248a892b73619478cb1b78a56971b468a69137b5c8e014c98000150eae11a541d49c4806b1f259c5ac4c2a624c971d2195218ed0ec9e90a0d5aa12500543600005437c8654507547a102acb618716c390a5a9b2573648934c127653874b28b328994310001f08001e81000701001f00401d4988889919ca2292a3942009829515c3808831ac9a524c5bb634dbd11abd3645ac4b23b4608c4cccc8889d69111eae49211005c05c81965ad240d60928f20dc55ae69631ec69b2e2adc6631a670c40007c20007c08007c01007424222244446e886b092e02410ac6ae2122c0512550e7348ac8f6731094cb72d86e8b0c00888880002a345dab4981999a43a1381541adb19209085e0ccbac3525be232cc5234b9e3d2b5464f0884444c88a192956ce1ddcd99a404814de129c1845894ca6522af0d55a1cae52d9eb2a522d4d26044400b12eeac4e6670ad318a8888202460e8a4c6822ec6161597134ac50b6e732d02965951135142d2aaa8889b1c23454ccb41112b83a0151a1e4812890b5d9add3e4323cb21d5c43dce120b4544cd0a1100061080188ac10004884001882006329482000c810031140666660000ecb16ed8ae404444428035857042a6c26178728cf530b72ec90b9548b36ed08c52f193c3b1ac11113b19ca3a221a00d9042304a0c4512dc8abd9b4d39b50cc2ab18a43e2e53954c700a84c0000a86f7486aa0ea8e2403586d04e2d83016b5374ae8d312e9846acc6f896551271328620003e10003d02000d01003601003a9099990000674543654381901b584762199120680a346b75a2835a64275742a3683c2788c118999991114aca2225b613bba00c80c9042b2e3b01d39265c9d40dae340acd35e5e343d538ca5c4e188000f84000f40800380800e8410d5400010dd9ca4f2c54068a0dae48545027025e9194ca114dcaa58dca129a92e21802222200043789b741111186a765635a8143b15a2020b12996487a3b673984ba974b80639cc879a12824001129422000894b0400122100048a4a410004480888880003b24bba4ab01111641815245491e0b8903c2c353a9a5c9bb55ca2e232d95a9b54a4dce0169300000a64664cea0ad4320396f1854326280708730ad4468af6d04c492eaed48a570b2004b4c0000129921933815d8c80a5d1ac58cc8a824355313d9aa3a2b511c13dab41e3926448188000f40800380800f80200e84088a40000d90d550dd86706d1a9d6048048160b19ce2916e61a94d1cd2e5e0de49a9628504008128266664444aa88ed36a511002c02840ea8f70c06704998b58e272d637152d52ed7134c2a8b9330281004091111113333665abb479322508402a3859a612071063b9b6cba84579489ac75b27c58442ca956982498888dd4e1111994ea84561c04c119e492804ae25182324ea2d5d45aa52de068df0e561ad6581111113334655b6779672832802405c754a9031183570a2b4ac6878264bac968b9c42639b79961246444422225c3333a6a92113067a545017206589c1aa450823ab49568bc7bc167a179bc6b87c9a398a20d98858ccd552eb2185155c04e411da0812159d4c216ea050c5d2a4a4ad1d64689aea7230515255393894446668416701230475329460570346bb5819ac2b9817a1a2b897986ac68c142200089484400f82000910800264444444888a591671d5988cd691c0d081da244e006e80a5a9aa521ed5e5ae96115cf2d130e316268422007126288884444aa66668b04ee0202640cb12c8f0095646eb74c329183512f6f2c2b56f50b932018b133199aabd53220a3ac809c014b4152403601d22ca0b935d5d239c8962c3bd8adcac60a0500060480188a504800304400c452c20003884001882006c0200ac0100a8440018420067291a2221bac2bc22de11111148b080983310610a3cc1024ab9d4a6598bb52cc44abdb1d50de1adc64e18020182464462111ae6ac888880d01449ea0844109da172cda69d0e5e9854da95e250e1525a220c20007a04001a02006c02007c010075222230a86666904e0260c48042634a6e16f2b4e8c508e4d134aec8b2514d30b57704442000e020056008051922122434644685455653a3301407750285329480b41b87c69aac3917b691b365c6859a79c92221000620801b008028c91109321cb22b42b22a99b980a03ba815a9955584c40b4aba60d264b45bb1a0c4d0d9b64c4908b0db0a262d59dde55455510510d868cc04810dc0a15328d5de984a6e2b05a2d6a5124e31adda4a26ea9044200b884001c0400a3333326e50ce8668888822030ac64064e832106d6b74c590f0caf7584a36e919429279102c20003884001882006c0200a844001842006634eeee9713136f5866666602222048c026b5062e4122f6c4950f6aac51499297058cb528a72cb30221003c42000e0200519666667383a78b4444411013522403274160766b5a9283b7895abc731c97581b949a8881282400112392d2f82aad1356a4aa684886cee666042094e030a92e6b40ec54319724d9529169718e730c5634774421d2211aaaad24e4c29491199b303c034d8a0b8121b2ce4e13dd40b1c1251560c1c38e5d2db4b1304452a90aa9222222000046644d4ac082712c20464a2eb536e918995172ea08f567750ef872c250280022525048002252508800225258040071080024524a4100044a48d9a188cedc95549110111c04c14906925a018d52d6cd72849e065f2e0ab1da60da065e8a6e502888225933334785012037541978a062388366a7194b5519a674b26197a4b524a98415555a4dd08889221c054c1904a016e824a19604da2529ced05b1e9daace50e45e1e18536822253746344344015208410b48892aa97135a97866731459b29683a56b137c978802254002dc8cc99d4199986704e18929a24500e2cb166de890cdeda16281d51ea5148d16382222266177587589733333304160834163220a6bc897cb89451a459ab8c13952514a7675c9209ddc88a110d50d5c0d514048196445d5e018a248eef22850daa11acd65ae950a71e26b238c40007c20007a04001c04007c01007525542444d08688a70e02408ae6c8b540c49173836f12a6ce312c6a84a32ce7236f170c2446666444ac888ae7448a88ccc02520f02268c77241981138a30f754cf0b6f4a72512b74d4f72c04cc0005291a13383b38c809b5152dbc8a8244251bb5a12c22b1b94bab01a4b915c43188000f84000f81000f80200e8495988891cd110e1c05240dc4694d8189210a9e9158e625e14edaca7162455ea200494820008933333292554444875281878001b20956348036a24c9c51ca698b7b291a7c69b2aa7815654794012600015c8cc994198986404e1f1165a4500e28e9cd524a2c9e9ad19c82ca9d532e2200598000673243270aa7a19014473569a915048c3b4b659382b87a6235b6202a752c888310001f08001e81000701001f00401d4945091133a1a229b809021ba8ac9d0312414638b44a9d25bcb1c2b4d1348d3adc009290400112666664454a8888eee483300028410acaf006d248e768374d0b9334a3916d503646f34d96f241199911232b44d200240093aa80b0d819b942514bb228cdc234539ac9b153d5a4c243042666445294a951600290028caa0d2f8066e497572b036f486c28b912e3264f0d651314620003e10003d02000e02003a1297922286434453801704351189a90624824c7a3165b85467938a3629755a76b80119c5d11966e9d8ccc4d5556a2005081cc880d5e21016d16ada45ca0632ea5ee592a46b0d9a62605615544461b7b3ca3a333278895602b407a81438596408b09ac62137559172c68374a62ca91c799c145555d0618cdd20ce0e89114a40841aa0870d15640e01eeac5b1e509e2690599e6ad66cd2eb2604924d3532ccd8e444b110a04244626668202c0690ab247280ec50ce278f568a295726e934d7178eb551740129999113322221ab032bb828c80d3a2b0c123c9841249b64d409bdbcd5ae5b9c558c34dc64a010b18000d444446ca15782eee934856c67248f028050af6ad2275912aec2d60a3034eb18724299112a9bc53a21a2230b3880ac84209902313b2825bb9db2d54c65b4514da8b3d1ccc647066226aaaccf4d2908888eca3002c4068e6528a340b680c364f935051374f86cb72cf859512419899aab4bb5ca22223ca8c00b102a1195a29c02c2048d33dc9440b653b4adb9be536454709422000894b00800e2100048a4a41000449999996152a2224bba940c3c000d104ab1a401db5923e20e534c5bc958b652cc55d3c0ab2cbcb0112a0016e4664cea0cccc338270c5694d122807058b36f44866f6d0b40e8f528a468b1413331113ba1aa1cb838a200902a3994da3303144d3ad0dc21cc2cd09e58dab453b1d645188000f84000f40800380800f80200ea48444889990d650d5c048295cc9ae44418a6118e1ea516de962cd26f15e1319ce20840d2c80014e46664e8114b62ef134a65024c90ec2c0718e6b592429652a8360ed2b429778924620003e10003e04003e00803a121112224734583970120857325619106289a47b5963a887a463b15636c479a7c199988cce5215e0aa8e2c481150058c2a55a5e1182ce2b12c66b09d44b1626ddc709c50a8ae50311174385463457666655539018204a2721651ab9050bb78934ca35b64761839a8b7247c9010445d0e290d9cd599995569006081289c8d944724142eae271c8ee6a10f1dae256d8e5f2404a1100044a580400710800245233333226ba5444a97687477051014205612970338b24ccb47c51a98b8a159c669875397b6a58980ccccca8a51556df20946140588291ddad4cd2481c26a05d2f1a0a865ad1708da4626e230c40007c20007a04001c040074243224451068886f0a02408ea66f0a340c4913096f5278d8372cf464c32ead16b5042c99994445bca5c89b08620630352764151a879024c99a675b38213ba6873567a438a142190310001f08001f02001cc93cb911299a221c280b824a898c2338312415d428c9b251cbc32b14bd4532d3e086a664458a8894c6ae0eaf02d002934c42846f07204981635370cb950ac272ef6c714eb6d92838a9399caa2252b2320cc3b809183b4296203b81a35632c8dd140ad23b5c8a9951449dc4708444486cf48752eaaaaa3126e028c06a2854b2590c12166ce35790d3502769707334b970f24249248a2260ccd49c89aa61051005999454048c291ca51a142cca8f07169da6c59d3162f2691e56e32af2785020091268888666a55344a86ac110026c12e2434d0816750912ca2e5570f72ad73484658caf2b182ba8ba9b2b23cc0a30c2a80b10399195a03a81dd650b51aa5448ba3b24d454a5c14dc45066a66cb25111568ee82c92c024e0b42658e0701316a536c2b4988b38e566c8d442969191c444443291bba220a0b20b00ba8211994b844033a290ad9cd3e0acd5b3614d44d1da55c515676a955133328aa204a08880f0f0046d2b02272c9740d52b950248e4e7968e578c704e2796b9342437130222846664ce80eee1534070138b54e568cf5020a26f8b096658c8b92c4d7038d308a4693030b3329bda1ac1a22a880b904491b1022b55484398d32a0c5a2ba5ba8d3c994dc410c44246926ca6eb2a88202c1092e6c41884340cf70b2f476c29570b08a54326eb70444999a223c440d3bb91102a39dc9982a304908b4101c9e243d2b3cdd0e2dd14e262b5128c5bb5cd09412000894a1100044a58040071080024525208002251a222111529999dbc290dbc00d104ab2188263011a4e2bd34de45c28bcd34c5153c0ab44bc90a6d0444a70c66868802a8104241290e8474e26af512d0e62ca9352eaad234ed370405ca8005b919933a83330ce09c312a3b448a01c5642dbd1219bdb29503c154a2b9a2c404ccc444f286a872e02880240a8e65308cc0c5134eb2370874eb34271636a914ec75910620003d02000e02003e00803a1211122266435943570120a57326491106298b6387a945b7958b34abc5684c67388214100204989999115aa2234cc942200b00c103ab1bd201ad924ccc1d8abb50ac55b3d615d30c663cc80a0401024c4ccc88a5511121e099980600508195cd6d80e6891911cf0696e68562de71870a9ee3226403763743a6493457555118670130225132b517980950b69a2b43846a175c8a448b769a988e1109990e690d5a1555445ce40481ce858a14591c2e030ee62989e5a8b0ed26d4e3052ade384512b2444f668886b2e155410ae0226024c93464d94f220c49372af18768e394a6370b6cb0e6997383330b1acbba23aca22a880c18249319022b55405d65cc09d10bd12c5e4a8e33bd9420a1100044a422007c020038840013268289444aa6666e8d04ccc102038414b08e6c096b246cb25502f9796e32950f5652cb157324211003892999a22287344437508307019643515a1237906247b6b81a3c4a5b83782966c854ca88244458d69dd1cd951162405c810c8d8a9004425daee2964c999e921522962e971a210 []
private def s7 : State := ⟨[2082,1344,800,2305,225,31],(readVec13 [0x9084822409202900c602221108882440a121088842420a0a1048822410a0610288123201820c086022a01480a105042811120888,0x3041810c04601248122090848221810a08482901440a1050425012409104841900c40610305480a105042811404a015006501240,0xd00610]),(selectMasks 0x3f8fe943fffdfe5f0b00 initialPairs)⟩
private def t7 := readTree 342 0x222000a2100311400d302000894940a0008949412000894942200089496010024420009149482000894924a8100044aaab291111a1a1c39b233b948099028dcd02c50143a93e1b40d624d8ba1cb45242dd31e30ca3dcce04888666ac44aceb08ec02a60422d00852065468e8cf2ad7194749712b52e510ea2d35311c222221a9b2c1129cbcdb00981430903a2051964229ccdb40bd130a9c4dbd5ba538ab4ac54808e886a6cace44a6b2d1002a0462320c86146510ca8d570f9284f0a62d345296f92f95751202aaad551c23b943b4212200a98109034adb4d0225d2a09c3b594c3cb091d9bc62b50c39ca49069065244a8acb74694a28ccc02a4062f4ce7004c6540a396d308e509826ad9568f1316eb979330248194dc00019512a2d94808884c06b0a5085e05c2ad6a54d91e720e16e591dd0d5ad8e109ee325829656222873334857012034174806b06239928571964ba957a184bc523158a763a4860a6648895110d50dd40481a05ce426c18a250905d7290d96e284f1daa1d4db1491ee1808690000ba2435436719c1587a431901205807b2578a46384a6932552b63463b27428812ad291111b3a1a1d453121a2009902b0e24adcb90551403bc1a0e34a32c5d28e5cc451cb3b43cc06aea66688cb308d09402640a2c490f2f66186e8082550ed273630af52a84d03344d51005328000531914221b3823b220c80e139da0a90a81429c65bb564a5ac534a9a3c9d31445bb515cd042c244446ce8ab0f4906c0f49520240a926d50380e4b04196eb67128d886d632f439668b134ec773c249233333722255a4442657560568880120471138b930924a70825ba6287c9c968abca3594a1b9654c79e04ccc888925d698e654556805482911cd58c0a0af02e1c558e5066d6999eea0ee1851e6a24027a85222244469c88a2b3333012305154039a742083b41a76cb598193679675ba68c1a785b940cccc8889111516a1d09155406881d986144c24ae1ca6915ed8e7256a2cea5ee262851ad9e4823332222475547457929459014083661b9030a2b3c2a8aa149b57691485735179b6a9b7b8921984488892ccead5e0d50a1cd405c8191a6de4420a910b23329144ee4edf2544e159e9625cea58494820008922292333345b5445bb6a78815880701430212b86720934b3ab6b1745968a9c581a67ac49a9657cc7aa20cccc888925d515199ca91a8050815946ea0e28818c9c31c516a6e1d4f225ee8d8521e66e248233322227494547657265460128036317683902bab5a0b5a1496878947156a98c5a479ac992099448889ce8d12d6ce14220c404811a2e522581c92182cb171e84e51c4d5a6ae99d685e54ee58333135455649b22457b6a777b772999601502384c70930952c8b75a1a6c8b42b14576a8391a6b1a8ca86a810444911196a5a4d9d54ccccd5695c68052025c98e146cd0152b02a31a5e8aed4e5d065ae0a9d8a2e4ae984a2100044a366663338a5748748a9b48744555501320712b49566530c36a0a12874ab97c14892b57c3a281b9cb9a20044400151919e196ee5d50c850aa262f1c844c1d480c259d60d26a551a29cd832e8d5a52248000001114677546547c2222984b9341a8263c25b091a210909a348b76576582a708b7345cb58c9a1c888aa4d99951a619656854cccc05811049e540cacdf00ae1922a455eef062915e0f271a2b2ea684a2100044a212aa1b41625cc454abbb8bb4b30091823963cb2c4303dac0629c48d132095c9d2d0a29cd0b39dd5006a6aa86d12c875112b622eccc034046448038cb00f7290b66f152964d234af4cea69562f0f32c4888b23a1bda9d2429a9aabba300b812110da838d24c02dcdc31d62c954ba59b4631d54366434c0924960100209616863333252442b9a8573414440555012306a284956b0b3483972671bac891b7c95c79568a8217c9aca6000000444595dee8d10f05109199a49c6a09d650d82146e4642518de2996090e9d8c2cc92e96e16702222235337594475b99900714a86601736413590862ac349202a8a751bc6b5ca68984bc1b87ab499e0ccd8c88891555255d9e09c5dc16005480c5931e68c2cb289ed45d165a2ab105e0eae11a1a6a6e270532225553a776a649a47b4196101380943254192685092c0a63a57cc97b46a7238b1867a486b9800000044519dcadade30888a132d24d86a2958494c25057024268d22dd95d88e29c06d0ed69de32703b13355566684867494444851101820573264903105a646b692b837cab21a47a8b92379ca7a5981284400112960100244200091494820008933363222245754459668a728158800152031398a7340c24b29671745968aa65b187cca9bb96c7acbaa210ccc88896a1161658dca55a40548119c4e5cd2c0918a02eb15c66da6ae10e28f18561e632a502333222275954576477264560128036317683b902a34b0b4a1596878957146a9a84a5b9ac9940a5648888d5910e1d9e14c1cd5c04811066e9e2581892430af2ce05d684d5ee2a5b16205a8eea6022222333365a5465867b834844056a01530b121947b20c34b387c8a159746657ab9a498c96a87ab9a0088888d4cd9611115db19e9986914cc05411c4a3280c820d24de62e5d472286962da7329d25ae9ee68066326555838989a8a73444418716012507432c41769b5045c081379ca2b63a849ab72a2863b59b9c0c5ccd5559a5251dae1905105d66005c8160c992f0ea941a6c1a4e92dca2c49e268e471e193172a704a1100044a580400910800245199c191112a4a2be2c35b93b8bb85280a1018a63b019cd12615c5d5ae0c4b0ba2cb4534ad9e4353dd4d2054b444446868670a8cca062900260f02d382d440e46c1946b78f290cf28a315771528b378b72c199b191112c525dbac4cbbabba2100a822098cb8118515c9435d5abb464bc2b4e455ab18b3e5cd4e0888a88cccd15d5215d91cd859815c054c0850a5a2c828e2cf21c5d165a2aad5e127325ae585f2e6702111222234583a7945b29340136074815a9817028b2b0a653794abb6437598563c6ac978e0c9488cce55d9daaa5121d0645805601914b10649acc24b0285e1ae926169e4e9c962edd20dae6021118222497b43b496733337478601250899ac35711023c360a8a4b95c6579468ab73526a47b8c9c1249249601002094444435573b222539689708888255660130a517c866440a528b08b193ab67cb931c6ac294631bc79927a6088889511164ccdd9662dddd8d1500680d86049a10a810e42de5161a69c5972b2da08e6972e2f267022222544458333765697019b3445401503617a297420843cc0781a58b69cba61986b238c57ab6b99e111110d554d8a094e662405a1dd5c05409c48e6add0294a6c0e460d5eda99ec6291ab22f29a721a70000005aa2411543ccb4912225b79486593871320a2a170c771253ba68425a540316693b48cb698000002922ac444d52f0ea04888925e6a1964d6c4c81dc87005dd1a4d6e321149aec305a124eb15a70000006836c11346a226b12229b79385a93481220773120b7754639a8b5846baba0514961ca45981226666322255355b8aa87444458769901240a132b490696025a5a5419b3778b194a7c8361b837cca7a01c888994da5121a25685216c058c105cca5200ac1d28a71daa254e9856e51e1861cd6ad63841117434225a29666556101280534320566199406422ba578983a5b7b9178a893687b8a13bbbb9991b5ad32c14e66222a808ce54200b184a11da88bb841d63e6563294dc2cc0db5a93c515b24c5d30000004442f4366713827528a96550cd0e46aa00642a0729234f0c749136ee780c82530f1c22111453335b222354b8a357799966140130946a8c70916073282abba5c7438985cb61a2c49675a248a20c8598ccc9552151a691168404dc125a49d201ac0e25b28689619e48515e150e1ecaa26a384a0900044a5088002252c0200488400122445248888cb670af2f390862660aaccc02a8142566ec540c879099730d62f5838af35714ca6f93705915503088b3911222ad13e4dd1999821220091844ab09d208212dc2e25e3944d31cbc5d40e1cadbd33dc4f0444448a894a666a90cf411106ea8e0280722c370ce41087241198e2b6d3534a98ed72556ed755733c20908a222932b52d5c199d3ac4903a1854b081c3891a05a0d4c92b655c315ac23891db2bc4e544d000000d56742286cd85142444568f270a32a782440e8e2416f92b096d468d472b1761032d58c8b34244e2305444eb266ab0cb80d2c8888a2e024096c658c68360e46a0aa34f271789572d1956f134f8d571441b1112a9cc21b3bbb0bc2c8098228a19538414c2a394e24b429cc50db514c58be3535ac6066ece6ab04684cd0f12aa20240862864f20af54a8eb382904d34f65530d47702caed7118284400112b0080122100048a22221c99baa9129b3dc00c4129d0098160cdbc5d220519603a893acb4563498bd5b55a532c364ce06eee466668aa90a85966240b2026c042f5082d2e0e759195748b24d16a8c5309373036c5724330b33a2499aa3bd2aaa5080984393194a8530c24db3e654a11dc298a4d5cd2d462b95c60940a0008949412000894942200089455576c3334896a688968182222225945101703410a82557360b9329874cb5a4968ac7bbc24a91a7b86cb6ac19c9d4e511955cde16220cc8e9a4094118406e0dd91c295ee895ae6050e0a6b24d5d268872d0666826667a854824857754a557333341101a03410265361a70979c48129567bca4895286b3c982ba8b99e18965c8d11a161da04620cccd6a8048110409c4ea90c2adb16dda60aad8a1f2550d95e6d47325e686778cbab556a2a92545153313648146601703420295378652597241c65b783b4ac6ba974319ab8ca8ca41344464d11132bc5acaa8aa9a0a21b8b19809021cb902a45192c64138e3454d8e4d5a2b563235bce549dd302c2913266f4a90aaaaaec96202604c4e640b0386c9353750e92c4396cf1494b6e6b31389203b3c4e52dad3114d28a2a9899b0a432300b81b1014a9bc3292cb909cd5c6220e32dbc5d4ba1da56546520b1191649de666aaa8445c0ccce51951951804a0114ca84d241ea1e692171cad9a2c715a4ec9d49ae31eeaa06193a52226b75884742683113301a0234095b4a913287c8c5b6978a61b45375b692c764835941282400112a9556608a6b262a218c58110c5014c54c0499cdd0a991640a20301466b2cdce62e9d932d944a532dee290625872336758b41184444560120361032714ba340ba45a76982b6527ba989758a51cb898e1a221d0ccda6956e454105590518064815c8ca2421d8d4f3105daa16d92f26ae3286a6dd14ea581888b2a36a327bb1674155b864401394475329758040b0b086ba527c6b23179aac8536a9a9296124924924925808006252498888ccd55196215089e2260601c054c1850e1c982cd88aa2965ee851b166e8dedea7110561e72ae781541116822a876430a7aa09102b6339a450512860b2826c74519b6a479a4534589378b78e0170c001608a1cdd501d5d9c6706cd0aa1cc8580a0c1f125d618d281f1ae29589b2e51529a484942225535376a7828938013204861b8450925a65ac5a1934687471b233197467b897a68e2ecae056ad85e9265c519988090c1d4e31a552a0265a830615cb0d1da16c6e9cc64c91855e481070222ac111b57653259551a4ac89a24463785a007218318b85a94634596209c15076b703cc639c12222237788444576a589666a608501730915136029674c4b8287c15a39b7b2acb25a4ac6b83b499a0d0c88961151d9e09e61c05080c585adcc24968ca92a5c50da162de6a15e5ae6157262038144286333964782098610130575a42b970643870b3ca18967256582c6193a51492ab8c1569508924ce8ad261c22060e5999804818e1d16194188de4332ded0724a8ac62966cdac517228de7819002224a111acc3542b5bb1858869a7653794b800621831c6c589a0374a425b07a14088b74c329c1199a0de1116a16695554e60d85c050089c4ad4db1811431528dc62e5a6de8c60e519ce2ae6a4a6846667837844a5896a555553b83117014022712a5361b04506c49bc7289a35c7698364a731ba9ca99e245e4ce1511061f1e12290c8d4caec094185885d0e6e811c32e70a606ad5f2056994d2969e1a5aea782819a5a52284479944445555111018062373a451140290947396a87c3b6a38bc852ba6b6572979a150ccd5411d99ab2b2ba332b11112088a200985a43983148a481a923930e45cd2e34c49963dac353e463d306a70acecaecc914ed0282a02604a48654086a12f6ed2e374c903790a56d348638f1913182492580800624a214888d11128d4cd82adc6818d806de54594a9a102090c3312f0e855e6c9e1f225ae44e9ae1667033335625744465ba2088984770150462121b8730964c053b85679283b9579a34a9182b6a9921088958d5d11195c8d9d6200664056018c4d0a248259092e9c615a5e8e9a266a0b2944def1e50433356257449657332a5aa0170158062194ca038a2433539185697a2a2bcb7168489c76b7920cc4e12555599de555dc51a005408c98c81d0dac15ddaac65e922130a606ad2106e6aea638313a93556532268a5b867447101504682320b4acb05872a57a913684cb477963189a7596b920c4cd1d25559a61a216051e805409c98ca410e81d621af1ed04e689d2e966d90ee055aa63848859e666a948968cdddc1615511110ce44c04812e0ca951ec1a49c25ea1c55af0a6b22dad70c5b228db2ea032229849a3385975a5555864110130687132054216035257aac9847b6b84382b4649ba797a940d851e5e4cd9d51555559d06c04c090a0c816072c0d6a6b065d92ae2de590a5e1ad5a2692404924cccc646b0910ea92aae94891466a202e417825286c2e070a760b458f6912cb528f70652d23959733c192a919933a23d3559a22203b009403c892c202ca9a62554d9938b42dc318b3d2dc0cde3b490aaaa64492688ee756122e84440281182c6d604b124980f52317526c8b035278e8b4cf78f32419ac32bb3ab5c223b40a0a80981412195021acdba064b8cb5228db4295b4d398d3e644c60aeaf08b086acd2ecd0cc282e02a04e46640c8f5406c8cb4391692a516f328f70633197352019b1bb3c2aa9144c2ba8a20b009022389902a1b502c294d0e3cd25b545cb9c1b5953dc4dc809250f6f1148a5584c8d6e6d2c08888e2b8660346102a56c8f87300f4788c2b296250d2ea578f336c54b1934c0088d118021b1b09e111523c84294a328c90bbd0085bbada11c41d30aa15c50434e5b2c6110d0aaa66534c7792ee2e8ca9508802ce1428476e11480a56566f342698b4d258d1702c52f94b3444554249c391a233b4833aada9889980a02a8921482d09da13026389964c353dc9dd3e35c4bbdcce00b24222e000f4c86e28811053245739704c66ce90524a20e0748af4c4b4298d8e06b128b14c3302492492c0400312ccccaa5286664af497018e2e6888802406a3052e8ca0ea76c1379730344f8e8b48d90625512f1573c11112b22d999b3acca033b9c4400a81b2090dbc10541cc85dc2b3a4bb5d2b3e11d48da2a54ca06444ac8ae666d2ae490b300e2ee02b01482c650e552c16876e30ad2f493459585372a2919752c15912222b9b2da2cdca2b303bb80a4030991cb3905234d1248c2d91b550dcdbac1e0abc454ca0a72c8954aa6e4cd4e2c908b602610e24652093768ad4054d668b0e392ae517303946d8d5201b9c51bb2a9b33443bdaa2220c8098128a1942a43302c04b3093cdd1e154be22c58d4bc54dca0000116c64468d4ab0782232cf270452348ea20cce4a18e9290774ac80764683412c3174b201222111342ad4b45b5928a844334b480918289a1bac250212dc5ccb38c54e396421d3c8b3d65be4e04626aab0ee44ed77470cc2d8f4b9329802480d08656c07380a54b34990e3744cb30ec73436f0712b4024aaaa5334888f124d10746602d02a02860c5048e6cb217290b762750e4d334c76cb8e82f758f5301a22442a9b3baa50bab00981393219402a3041a23acd0c31c8ac58bcd64b5d4bc41084446af3290ae74af02c20280cc6268416c52e09455834f306a8e4d3370b50eab170c2492492c0400312aaaa866845468930ce08304ccc2c0280450eb50ca61664d2096e287537172b147438e2d56f192f382aaa999a11131a22300d3a1bb8098150b34163a8419248244a35d3a98cbdbcd2d8ce3454c49044246ef0888ae752ad23490b10026092ca64f304d00981951826af4d6f72d8337626ca5573282499a222932cd29b502b053bb80a43b09195b3984a152055452c89b58dab1a5cc10abc4c64906ccd0e866aab4a8ea8828c2026044e2654a8d3606a0cb5094e72d314f716d22f09351251c1b0bad4a99b2aba3acc22220b00981412195823e051a3cad8e2b4c51459b62b4348d5e544c9062cc89266b2af122e9088d40260484a65208cb487380b2d6318f45530cf716ad4e276f51c12222ab499935ba5b8441aaaa0ca30090198bb9542a084a9383ddcd346634549565a48dd365e4cd050ee4450666d6f3320a328828ca2ac024074ac64e08f0d6472136a30d4f93498b974829790b3593828828aa1b971965cb16440c7a6296027306451584a8963a0ca6cc1b92537b7a41878bc3241395981d9c91120d5a8d9555a0405d0084dcc8161e610192eeea184ca6a1d64a94669528a10 []
private def s6 : State := ⟨[2180,2082,1344,800,2305,225,31],(readVec13 [0xa105042811404a0150065012409084822409202900c602221108882440a121088841414209104482140c20510246083021480a10,0x1a00c206083021808c0249024412088604282120a4051028212809204882420c80620305480]),(selectMasks 0x3f8be943fffd765f0b00 initialPairs)⟩
private def t6 := readTree 486 0x14100044a4c0800225281400112928240011294220008949211001c420009149290400112924889c849151968ccd52e9e2422140500c9ae26609810e8810f2b1945e6c695ca1a52ad71dc6ae632da80268884447a222654556701230631a59084042878527c13695a8b9a7163c4b25391a7b5ba900d65e911a20ccd6599d9404c81c8a8502ac10e0d1a6061965ca9ef245a955c6aced161ae240365a1444788333657856701320522a940ab043834bc81876952a7bc516a95b74c3618a799920c4ccc889d2615d24dd9859980608292a5940ec98c982d05e2a6d5d854e290a5d7216105e72a6603313332224449586ab255155501420974a56033025b574c18976ba83179a6bb9a82667814a9a69a0d9458cce1dd1295dd94121050068098a5d2618c0d2182add722c5e48691ad6b16ce485e5632ca6848aaaa6e46f4888e6736418222028110c56322a6a09520698d46f316504ed9753428b572e4ced1341c40a22355199bcb2b380990292934842021c1c24d60b3cad5de2c8b13bde1c0b53dd450b0ae48ecd51115165888d9598054c29c51a00a40e88b1a12a5505a1dc6d6a0e7066289d26ee9e603681444755336845670142062523901b0438954451876952a7ca816b96c7a38b37a9880895dc965150a1a9259dd25044440680c8cd4405ec261df2611a62b2d4c99526af32ae09aad9521a78488888894cd629110d556a199ad99144404c11e5e9805880d2ca14ea2d4e69f06271aede1b1246b22f25e9800000233256aa7b268372679123ab415a7180b3a9956094321657865b78486253a4780c84920c444595e560ccd1111a42a69c04c098a086ad4500ed810f1625e9ac9d5aa6f2254dede3255258494820008940000015482c6444870c6f95998f832a3576c92e42a1145219252d0a876e368c6ae30704ea8d19470f4413550b91132a2222bb04b48c80a01e192d4c5d012403dc0b1cabd632c0bd9a63418cd345e3ca107066444aaa8b2ea8ec4ae9802a40e76319206054e6572ad6f229514d12874ec882b2d156d2811111199aa2b2a43b4b9aba380a981240e3c8159ab91c02c8d5e32433a50cde0bb4b242d44ca04222244526c692776ea944886802500b13428e02e536a8c137946ad0f0c6ae934d944d0e758b3024a4100044a490000002c1aa391121b4334cae489d5b225490a83993064921c2a0d3e60d1bc2dc3b2918c5d5b3cd066666b0ce84448af2b002c04a88260c2734561945752e82b0cf48b30d8f470d2f6b31140000033ab24088a1b41bc90559a25389284a8c0648c41321d3ab42193add9b28b945d3c6062666444c8c8aece6ca2aa03040a8804af464a7316d43298f70ec3670a914e2530d3597320110911199a224abcc1bb8bb80a18432a53a8101ad11258c364d2cb8d943544d09db3a4b544906aaaa6670ec892eeea0f0d2026092424b234a069160e6f4d024f3774cb098d127456d496d2411111199aa33ada323a9baa380c984230e388151cc11a054b2c0bd5c5235abcb5414d5adc64a04333244470c888a774ec0a2aa02408e66ecb912048f0164d722d50a743076cf88f825574ad52c22222226ac484437776999959711168401350653b911024a4c247078ac3765b8491bac8ab635389bcab6a6115455648ddd1218cdeaaaa605c04c8218db2ae41651514c1ec4e31c98a186a57062d0aadc99e604666666424328f12548e8488822c23500d8a10b368e207519669214ac5128f7142c4eb9924d6ed438eb74c1888893b53219b3d2dd2d2aa22200b841a930a8240b9c8653e61532dcc44b3e515a4994aa59d94d0924908800c4a4662666caa970444aa8d500e8eee55402a04c8d8f54e660a520ab76298ed132308e630d72538831513748008888001ab39bab40839b3c90255a2453930cd8188c8c929bb55c3a95c563291821ab2c54904c2ae444c70888766aec10d4e02408a6b29590a6048e065036d94af2c633159362496f50d372c1a2222352913999a9163d95ad9b3300984c4c565830a051921213b2c65a8bb648bc29d4ad0bdbc4cf08000000444d9f329611e1454c9599a49aea0dd31519c246a0242628c9ed5158c929e186c9314ea06780000011145673c64c5641843820ba7a7256821091868909a9425763453cba6431b3a9457900884888ccd169d2962a24d51dd9998050c1d4869d98080df32e170516a26e051e5a6a2cf26ad2e2678400000062eca54d8d184445943728e750ceb2482a0c7380c126f04362c90556ae902834ae671730199099a244d2ab3352aa8a00c8393994528241a2b23360c4daa3490c3cd0941dbcd3b54610cf110c4c546696b332b32424ae02c066ac81225314072f716b8c9750e84f16a742e498a3369534250880022524220038840012292904001129555554888d290d20d9a2498d9d804c821d31a641540920a2e86ceb1a5e850def2606f1c5a6ae2de783133322274b95783566166017209420865a3926343ba17948b5761839549618487b5a5ab9000444400115ad5d6e581d0dc8c0aa12da9c8c6082865c655924ee29d5206da1424d5d93212480111100043636b6341074379205ab75a97241cb0811919854723ba2a364578628056c368c92044444889dddaa16d269c9110c0f081519ed180440a1c669e0e9ae571626ceb1a0d664d1ae9658000000111368cca53378153256666921ba7374c5469091c801098a327b5426758a8421b2a54ca789e0444444ccd52255522e68e88a5dd9c094c25150499c070d60ec2a2952e7199d232a6e099df1aae6a7821111679758224475a47448558601203342304a591102a549b8b7395a675ab628c7a697cb8a6b9a1444485152599a90e60ccce926c8091c14d45ce240595a44c2ac9295f20aa522df1a32cb29a1ee6850880022524220038840012292904001129109111199aa52323acc339babb80a1832de3c401501a41616352894bd8cdae34225489c4d2bcb5ce064ea288854a666d2caaa02680c44cb100f2086a8c7762550f9239524d708b626f22f19180999991123cacb9d2b0b3300b9052241b281c935d05bb0a9cc258ba454aacb894432b955c80022220006ad0d2f6320e6ce48c5506b58e4830410a16328a736ed4ea63176ca8e08cf3307241999991122b2b2c23b593a2b80a904230e38819d12c14854b240bd5c3aa535cb4a9cba5dc54a043554444712888a6ecae1830a02408a6d358f746048c0e92f22b516763072b8c4ad917702ed2c111109199aa225a32cd39a2b303bb80a403290e33bd101a49ada48ab545e44db53d44de18e2bc51cf0444424666a909690af3706ea8ecccc0286cca432e0d454680601382b12f57188af7350e9838b175340000000098badd413291111208bc4a31d43ab4920a841dc8484d18a3ac30b921d9ab5e535095c3cd0924924844006252481d9999e29c88891125a6c04464100514e0cec56318960b18112a5ce196eb05e6dcaea272a6d1e6ea8031797333a444858567045b0130262267b8a7a0348308c1a459751b967145b6359217a86c9000000044559925914de4551e09069d4f2dcc80a069c0622695acdd18916e582e6915a4da4e483866644487339a4756055501402522135976a0438705c6a82179b81a95b874b39b3689ab9008622088991550ea5dd90050c060154ddacdf208095e026e684ee118668dad52e8b2b1c51aa503555559924a3332224a2777732646013069481c70615593c052b84a67c6174ab9a8bc3bc482aa899e12222221ad9c91129aab3c81d3928880a813d346388b20593a02c4c1d5b3e4a98c54bd95641cb5b4cf002222444a86e8cccc6e84ee02c566b12a0f502c41064cd7319468a8738ea96f5934a9191c1111112a22c199a2cbcb008c9b33300d01cbbaa0b309021c105645aa3ce54560b2d45a49dbd44bc4f0a644448f14aa6eecd6c2c88891602a1326654c0824eeb404f6d0696b694d311522b982c715391342911193c3caab3b9d588b3da25280b82219900e209482dc13ddcbb1a643450e4acc35651c2e34cd08cc8b08ddd58e215d598804651111b2804c22d4c9c6924941e181552e865f106ea6d9f2a2b1a48e26e88000000b8b623658757511b942a17a23695314009370966b2415146587475823283a8a78c1248888286b46c444a6af9366ee50316c0340491340f30c896052eb0d8742f362a718ccea59426d0b93401141112a22b199a2bb484b98b00c01cb942a008d1521d83dcdaa3b543428cdb4a1d5c35bb490000001702844ec8f0ec22727744c2b484d2260164e13942eb0506c9428acef4870b8b1181911291b3d1cb42c38c32480b021a29900da09504b95e5abb4c525341de53ab4a8bbc54604222328ae964450e97100910466752f40240752cb90c6a2340501572e90b6d86ae992f88c4aed877534825048002252844001129211001c420009149482000894aaaaaa44468869070cd50462300026412ed82c02a92496a90f56722cf8f1873569358574cf1916f3c193109199d23b4c111aaba809a8423212c81481c92d0de3a434c0a33d4ddc09d38b2ddc5480000002228d76e24492286f062b4ec538e4817034e1310d4864af26c08b4a277464d28b2d2018ab32223a99c4a2bb00ac80a01491964d3b5021c385bb58c4ad15c2c8bb5425e59b2c65480622230d5086668f0ced94a8a0260448c42a0a31346a19398d08f753708f24b4f146f2c9977281491112daca199a3d6453b8b9b30b00c81ba42d383294a9e0162164a0c5d0d3b4665328b4254a45cf0888888952550ccd1511a01598d0440500ede2a5845882cf08129e16ada72f115e2a7246de25b21e700000022243a4c39bb642437502a63a16b7170821702b995436a185839b4616598589488c0d99999d5d0cd55ea21d6105106404c0890cac0521b24d9816c65c92af1d268e29d62569ef2a2e683111167575335755967594444a801502346210c481bb3c305aa67298bc82576a9b8a3c4976c969a124908800c49119112b34549ba222dd240a3b2a80983cc195202894833daa635c48ad3bd1a62dd34d8c651e4dce0424444888ca66cb4b152f271002ce06a8c553100408764ab2c2f14f52316752e2ed952b692400000021aa18889c3e64bc09ac95d0c3b210492a0528e34e3d21c35aa99343dc1ab3dd453490000000d0e646d0b769622928742c254af242800c721394ec470a650e2b0ce94af04d6f1800000053c5898c3b329893ca8d1193244ab12804a304e3a40dd19459ab8a41d0ba351b460a1100044a422003884001228888886b66a444a6af5202b44c6c026054d0f758c28810540ac32758f1730a638cf2f7570b38f3381090892c52a199a2acd02b9c300a01c3490d84c38a41d82e512a34dbd25bcb5d13b4ad63b49064a444f0f26d0b372ec28a02608a90656d42e54072158b2f174c832ace632f70c3936918249249249248440062524921111178c22332754758a556550962a3740950614ba391c9893ac2078bc715b4625ba02b46807489c0e95d4ce11111d581a19d8068094864da1500d2032d5a285ec898d69e906dcc5ee5a2e4a383252337747a6762234444013806511a4025034229a972896456b785389613ab57a987698e0e95d4ce991265dd5822206c04c09491a62d500d20c272572885daed609d8690c85e5aaae248822253564443b56730959901504a21769928084720b461853a6973629a8a983b75136cba900d598cd511229dd581151c05009c846de5a40d2182ea4a9605e5a28d708ede9622d9328a38297a2238553b67b67305356019047414b58a20258a0bc87a39168496a7321c7b26861539b92084460d0d888a51ea9e6a5248ccccc0501661e324d4580b00aab28e6d9051aad559cb2ed19d61ee27849111111cbd2222d3b529a1d8d82a80a186329558493ca2c95a535b8e544d4634638a28c33d9e344d10444a6b28886eac612aee02a08c424d6f24108f40e9230a74d2f52d1430716326a6d714333119c3a2bc4a44caba00b9821090b4d351841ad85acc38a1542d343cd22d2bb5a14406222ab306668888521130c0260eec42480a2ea68a0989512f84d6d12a772b456d1345518111112a2c199a2aab5ce62b49b8bbb80a81d38a5e3b1501c012958c2a534bc515b244d1b240cdcd5d0091088b914249b49c43c11999b222009283db4c1a00d1363ac04de44bad309dc152a65312d25e3dcd10524a6b48886aace14ac02608c424f6d44108f00b3430a72d4e6d525162c7226e8f710000028ce1110a9b5b392e3a1452c19c89203894863b5d328a1c4a28358db18952354c450a311128caa672d1666668888822202c0454e52697020a60a709962f0ac55172ed2b9752d78eb4f38233334bcd222aaa9d2888c1b999ba480a8114196098b5823022b2bd491dc650b2254e3dcbc565d45d008ccccef088aaaa6ca22a72e6734802e0492658262d408a0cad736f079456e2d129156f957131253812aaab36521133cc438442418889bab22b809019cb9540c2b031405ce58a4d3ab65d2653da125cd645cd540924908800c4a444444750e888b2d310cd0cac822028612a258c2056f49114094d0b26f6ed6a6f3894b6c38739134192a9994a24c2aa83133009822109bab5ac01a284538b155bcc3145a48bd1d0b14c6440e2e6c694c88aaad121091003404e4a65710eb40960b34f2826d056f0c3728c6c74337318111113229999a32c4044541bab80983b2890e43c1481c0359baa344cad2258ce5522dbcb4d4a00000116b84446eaeb7248ce222328542ec750a4280725812189706f4cac0a34e478ca7716f12c1aaaae1249999224a03333188c80984438abd30b2851a0215c5e154ba3db55cc151955b23cca066646f08aace494d2cc2293002e0a6c2654c32760a814f690c3350d6528e50b0e5528b492019199bba2a93b42334b08a5480b82d30992b0c9d82a0545d5b944a1c3514a3942c30ce5248042351372c444a92cccaa8aa6666709229100240694e40a7635004d0cf8992b6f5128b974cf86352f78d195424a8322d2d0b4a8cf1104444400000268d66b7828f504062e36b00ca078c92e349854b2c6f53124193514819991d3cb32aabbbb288a4b009042c219028c9d032badbb0d24c4c1dd134bd92510a45a470044454d532accd6f10b02882a02c6886e65309040c0e0cd62b53698f530aa2f1538b50e7724248aacb314849110cef00eee706666b922aa8024072c256e6eb8a08f4118734d7885752d34285624d516d73540911163c088ba1a43e22000015adbcae5059b1d4a0293148c0cc02ba345a1d13db08451abb09c4d0244450f8222e86967288000058f52a3408c671680a4e523752c0ae90d88d44eb47036eca6d7130249249cdccd51708891695a70166a498599a040500acc5f25a0e02ca4c1585d529a62ceb13296ca925f22e3290222225457333455567905683717701503a812498762b037a05b1754a6988ba679b364b198c9a98155556c920ccc9112301998d04600480e5c69f1859424d1411e6b0a2dd1d718a26e8ca9a2ea2585322289a553886641164494590180773432a1412b05a0b8b693154a6727ab59698634ac67921488ca21955aa0ed86a91110640601d4d0c9a9049415032b05e18ee6a59c9da256e4eaf2de4821116b9b522257488708a8233359a5012036474618381950280ac5b94a35139b5762aa94b787469c1108b3d1d59111a324484442aaabd8a00902a3499542c0b381485663d1da4b2545dc9a89b65bca3ce0cccacef2664eab03129202608c84a640282cc0712f530e4b569632d31446af0f15081088b25cd1111a3b44024412aabd4a00902a1b9b642c08b81405655c9e343a5d4cd3a135c9ad9b4e09247098952e6670ab6b10cccc4a2444832e8802604ae274c4c96807018ae2550b73934d8f7738cf975290af501888bb319ab2acbb3a22240809813a29904a48a81d542a453164bd8b3c5945b4d421dbd47026e4f10c622acd76e16a88494d2d4042088b262e090f350360cd58652aca78f15317964ae70b534111113aba222cb5d50344a089d643400a82498a93c8c1602a5051b53acd9c3b4dd48c45b1e3de1ce10ceee504666888f76a261744830aa034a08d32ce602e8b076696304d2f5914d84f586b925588534260400112940a0008949412000894a1100044a4908800e2100048a494820008911111133377758b5892222222006730842c2601173a9397b98c65a44596b8ca8a9cb5647ab5a549c0ccccc8891115d998b1ea2805c8161042accd0819b1245d72e28d629e6e5849e05d2695a24033333222544756b9a27587701520b84137a36420bb0491574c86861579cab329c961a5a6892084e20889cd155110246524048154d19e5a2c0950ab0e0669ade2ce85f1952d9ca9e0f2de40c40007c20007a04001c04007c02007c01007626d302666ca8888aec02604e54b2e128069167702c52af4d6b82f0430f6684374cb50c21161113338684874b2222220537053a09621825310389648bc9564a7469a7c9ac74ba475b8c7b9a310001f08001f02001f00801f00401d498888999d12a32a280d03214390c8081bc51d2dc4923b295b2422e1cbb3d4a924008961554888ccd1ded4cad999810640498118dd5a65409e2ace2852f25c6d22572b290b2ac4e0df270c40007c20007a04001c04007c01007526d142666ca8888aec02804e526eb614069092902c52af4d6b02f44f6b042b4d130410888c9113a4245cc119999b2333009284b9b89ab0d101c052c3a5cd34d23e42ddc624935aa64d4e1026222a8b334d364544488c8666078e1452204e827016b7396b4d2f0a648d8f4b16d08caf92d734292aaaa214333db999b1d0d228c00b4821c1398d2c2055842c935c638e4d93b54b6215d1e3e3a4d094911115549e5e2ea64cccccf3306521dd00718208c94c711d14242a189c6a6e9e0db1a6ae16984af2e26a031111a35656968444447557a016203743204851130b867b2958ca2564a7a9832b7b959ac9012844001129211001c420009148444444ccdddd62d624888889d9019cc2108c099c468c325f261ad69116a5a32e709552ea5e16a680435500043687354074379102ab2c819715cb094596548732aa43715686ab026a32868a310001f08001e81000701001f00401d49b440999b2a2222bb00981394b2d384201a41dc0b14abd4b2d0bd923dc948d32d410222222666eee92eb444444ed0610e0c8c4a82406206f94ed718a95314b36d34478b175329728000000088a1c1d16209111432b4a8dd3b4a1e12b0409384bda1ae455c1aa53b4390b25e53e4a082222c88eb4b0d46666aed2e02a40cf3056700229669724eb6d506b50934698e5152b52d20292aaaa2133b54bb99988a2c00b1821cb10188ada04d3ae1355bc45b513e4d425cb89cc2480a1100044a48440071080024521271112382b657b56c0525550440423a796385441903bca6b32875911ab786c97cab28894a69c9a08cc4c88919229156caa5a0049c14d8d421cd1c81690726299eed1a86722e24851af16630c40007c20007a04001c04007c020075270ee2666528888aaa0260cc4a4cea0e8068a7636512f9579242d5129506a32f15041b2a8a99994ca222a844420351009bd31438e459281a2acd8934be553db161e535a0c944a64a0022222000871290f84044454cf4ac0b4e659684b42a10233148cf277366ec9151880c6846f72c109999890bb3d4000002c495a2b254480b50249d9519c918ac3b58bda956340b92b383c648092492484400625111111221aac2ac560888881cc849b04323a8d491022bc29bce5c355b0cd1d45a39a1be5d33d4c188000f81000f80400f80200e84e065ccce2d111d5804c09498969026c0d226da6285d7218695dd710d85ca5a2a00000000111766a8bb122244749312a4795382540916b09a7b52834a627b63851a37586685900884888ccd559ea254d1101a20058c1d1486922080dedd6c5db226ac52a5aa4da5a972d66e48391999333a844475055508770132452a61c567903489c21a867cb721958b86a347b624bc900cc8ccd5599da204525a16805900914c80660d5421da285e56c9c69a62ca9e9dae52d2a305753338522653746418816015406423204a8398075219763abc81b2966b9a75ca8479c8c0e5dc5ccce29111d54105022202ed804d89ca89652e1ec0d171a245ec5b2a24e971a684a5b316e688c5888644679995b7331304aa55c570143052726839a8c049ba416c2ab83518ca7b14b126739269c120222220003771376c0111a49b24a405a18687315a22501c94938b75674c6936793b0638bc8b96109001c48088888001bd5e2be01ab3c102529c4a152a30884c4391d2a4b3159babab0314e5c9c40a666628accf6cc4509006a4092cae2650074b8cc552e9028f3050f48a33624c290425048002252844001124aeaaa4446ec74eb808888022300f26024912964a822b40538d5946cf73130e6cb5778266d570f73144214111224aacc51b188bc300a1841b2101d095a03ae53cac65b4ac0a38d4bb3cad1cdbc60a42aab0848cd0e666e28b202414e70c54788b20d812b24e30956a82f451728ec7730f518242555524427c68a6a3333011758b501490c7b4263115c540a7892c7b468a316b9a36b682979879a1455554cec9125e105d404d81188d8ae24168d22d5d84a7284a1ea5e5228c5e51e08508800224848888cd85d62de9805e2512a4b010c1545d8ec290b24d5eca05af26959e06ae50e2a6d1aa326032522233657a56441910138048635204192730671b67a58975493aab479abc68c821249249498c0d45ad5a89381111122222208999881a820b13d920984de3b62cd9b543cb510c62bc4d542cbb436530a2222a8d0b0ece66468c4c8b605060b536206c2a80d0f898d44f73946930f89655126f537242a92aa5399bb9c198a2242a809032338951a2a81b84d44a0de133454d95b90cc4b1c3dcc709223a21493330aaa82a9a81111022181bcc5c288b292205b2be19463d4d5e3c5398cb1c8b56455cd062626ab0ccf308c88aea3002c40690e6408a22a135144c96e872b8d2e5772f14d3571018999acb34252222cab880b102ba1194229ba8504d0b423b45ce18b4a943d4b543c2095d945b33cd254648222220099980d380929dbb092a1dd03563609bcc2e1259c42935cbc6492cd3ce0e64ee864b0d4cccc828f20240aa6c2640c8ee10d132750e8a92f452317282744b170c3b91ba2152c333330a24380902b9b0990323b82caccaa0c511e5345940cd1da4544c3092498cce15d6a59ac840888811110180d5d2d0846090d81d8a6a9d672e04ee6962d619668631e0658333332286446b60b555471201754450193c5230248baa6871bc99752682787196a69a8a0ccc8d4959212a01d618598048121d448ee18e41329c5965ea093161cda8509edb26e2055535366aa664441997501380746232840577a6a6a1497bb149539712532b8c68b840c8888ce21612999506105404dc12584c9da4acc302072951ee6e10ee99566299d1f220737775a839880141541501326540232806775b09c17a3962459ba438ca69a484b8841a0cce54ad899de92911005554c598cc06d0261c4b114d8159e2868a326d6ea49326f0a9dee29f267873c6c794746c4a0000122221333117645390578aba502c3125c980138b278640964971b496ba88aba01245266644b110b74c882880e2eec72c6c02a812ed6548e720514ae62b3974d8f2631649514a3976d53c1391119bc333224042a308a3baa8098324c09960093d1b25d3a8dcd162dc1d22ad4dc3a4dc9066662892c4ef93210a244a370a4c0a69582046941276c8f2f0b2cf8358d50d056b74304f972822222244661bb1cc3333054968408b70356121a302674bc6c79581ab35a448c97158a997a900199992495d5156204048dd4d058ca5618201aea4615ca961ca86529e510e5e849244c66724acab55088880e2ee772c6024812f1654807264b4af78ac325102f88752acc35917917301111133e01b3d00088adcae40d0ca2410094ca539abd01b25a9305b01b29a3c1c3c206ccc954668c282a82a026508a0465210d5660f831528e4aaed152f528b8e6d370042a2ac351110aa0314999cbbac83e01d9b08a501abcc154cd3d89c5b2ca3a12e30c2559548088d99888d69d70c22544445111820a4564108dc05918ab3228f2d65e1ac6add26de0e95d24031555443359161450132867023728a450039b9a475628648598647913b6a78091621edc8898cc0cc44456a1541080460d89e4c631408eab1d2da611e2ae655dad925b2640 []
private def s5 : State := ⟨[2180,2082,1344,800,2305,225,31],(readVec13 [0xa085022809402a00ca0248121090448124052018c044422111048814242111082828412208904281840a2048c106042901420a08,0x3401840c10604301180492048824110c08504241480a2050425012409104841900c4060a901420]),(selectMasks 0x3f8be943fffd765f0b00 initialPairs)⟩
private def t5 := readTree 140 0x400d249249249248440062524884464889521212a26a88cccccddc05d826d50d9c57080ec8c2aa152e59c521a6e62b1499e117226e802687222444494669243333012306751c39a8520663c04a5738bb1a879a691257849a597b900cccc88926161925e199185804815504b180cc0aeacdea62914659d691e0e1aadc52e265ea48276522244499b6a3233133012806534c38a7b20364b04a179b68551987b861c27917595c900c88a2056e4cd1125951152580901e2944d008820ee192b32d5a5e85ef184ee604d985e966a5000000332675a817c58111111a9b559473aa6248145073a990c09c61b5267058bb57238324b862869e2ca48b111554d625699dddc5c19995805500c84a9d98812e0d3255270c6a2ea6dace72a205659f22a80992229335ab46485a2676771703353019704514c783203cba2b6c26541ac8ba5269b89391586784aa0088888ccd65915256e0d5511019a1804dc11c46d21880ea728caea4532de1e5a0aa1a56cdd5a26ae7841162445a863b6b5333335565941016702782b39518403a4c0bc53a747a9b2648a2b9176598c299c1233332252c9c9c54598899aaaaaba00d10438948dab2202b2502b951e44dbb5a54c1966148dbdc3cf08444488ab0706f0e6c66b2aa028c0ec243472a480a8560ad0278f57679370f529512d0f5200000012139de309b08888bb939ac4a925439d30a904a40d8484a5129dc32b8315c1b5a530b9e454e0a222caaf27178f08ce4888895515232a4403040c7276954324a08a818537914274d6ed0f64ab706f2ec750249242200312624522662b0f0f517586888880aaaa046c12c8308ea452608b8f4c42f1678b357714f274d03979374055311199aaaa2a42bb1ca0a03ab80a98210b1523b901dbde4ab6244bda4963409d40acb3dc4cb110445066b6e8c92a4ec6cc2c0eae032608a2496d4e40774d95786a825532af8f27122b0cf0953011111199ac422a52dd1c2a2033300c1823890ca33101ce5bdc562a5c4bca5360d29cbab43d5cb0a6444aa6cd351316888902d3402ae106864092252a0c56ac2748f342e4e318b54f276d70d241c099aab4b443a3d220a42abc80c102a3195a3a9b2854b8350943cd9ca5bc8d1945a0b654c908866648896d218ed2a8c04ccd455512611c049db2d0a8e1671ca0140119d4ee72a6d721b28e21ec592eb2a005555337664486a99441685019324823204a15c30a58b68b746ca25cb978b71a19767868e126666644455538a739573933309445161017209212a3846174053cb59c2a83b76bc98aca7b981ba88c5a420c84954d9a256511d115844055c08d0ca92c085611aa184e5916dce4b27161ea4699aae380000023274aa877111118b65595b3a861247156053a809093c2847b6706bb4723a64c1a82921249308912222ab32e3cba999998223dab5080a18514149da0b0232c1e2e3ac4d6513cdd44db38cbe45de552104424b0cc94934d6828caccb2030e08e664092c55006e58c2a8d36e8b0a72315234567957241b199aa91313c3ba4a2aac5009202c099023a9d283b5912430d4c5349d8cbda30c4d3dcc7024ccc422ab55730b968888070ac72e062e0508256920d4c358f8a6568ad512c6f24352716eb90b381bb8b998a5d55c335ac335123c4aa810a81a48983513ba983346295e4242160bdb5448e25bdca4d024444222a8b30e8f000013685874c6ad4186eb00c844c32e21326a0914b96846972e2f5703193024924af0ccd1116897254b19ddc5c199958cc06900a0651d98cc12f0aeaaa5704a2e1e8eca553205659f26288332223445b36a952267817044540197035163a7642c4022cbb875a196c9583c984915867ba89608888a95518d0d522150cc19a1805280dc486cf18816e309e5d44eea72ce6a5a316dd1a2a2650000004273ab483b1118283749521a68706b1520749390c937b8126512a3564b52a473386900c4cce148996619e19155de4405501908c811dcc542e8eca6a04d91f1e59aa6316e29ee6a40a1686a584733457b607892222411401a02b9736c032614a3c09421c57858bab74385a8596759b9a11599991133bbdb1c4220a02b4c2da809202b09952449b813c1e4acb589c5534abc55d8b4d262d4d00accc68b47326cb35020284eea2684d314c080c13964a8270c50eb4f3036a6f7104322aa9111c2323c3bcccc8239a88a80a1049c34148828a933acdd59a6433d4d9dc3b12609d1bd4d09248844cc88969d9e5aa612511015d54f304c05d02560a92d470c8220af2595ead21a964de25b05daf2adaa983666633b547487a891455559801320451320a85673066c9c97b41a285b36784b12789ab4a92149555de6d8a62a051005c540490dd0cc9901d65d802af06e4a8d616e258a26dea1921aa3812222111748a5565c00009a673b579340a6b7842056237192159073685c485626410b3ac4818b9a124908800c49088c1114a2d2a23b4119982d48091831bbc09ac8a0163525324ad3dc20cab5c95bd2c4e434a052444888aa6d30aec8300ae032806a2c6550ee4086e56b1734ced505502922b0cf67514000001110ba8adbb5909c434a295339a8251a40490e0ccbd8a351e38dc35992b9c345450666670ed0b0eb762828202c05284a6500ac6f3561782d0b29098f6f2c2eb0c89530819999aabb4b3ad20a0a080a81231299385c1b2cc05e0c3b5d21323c43cd52bc24d4202444422268d698d980000f4f0a4c52a2154702780ae5303385936e74ac904874ceea80d6e8907342492492494b321dbe4e1db90c01111100888883b031ad4bc2d10b481c920140b9dd62338acd2e52419dbc22dc251000016a5422a86994d8d0824444f2b0285276ec406e3818f952a096ca4714129030a734d48d28000044329121b29bd5d508888bcb410a49a15083c158639b422b582881d2329cc14b52e22c908c8c68708b32d4aaaaa6626c9003204ce4258a6ce10a09352b6cf26d6e89163450e275774f28211129ca342b4ccc0c19999d3080a03c38b12c196021864bcd42e159c5a25ab560ab5d25d3ca082ccef08aab14aa2a6e66cc802e048d2658a6cc08a10b512e31970f56868352e53075745203d355cc4220e15409111100000b2988baa58531ad410538ba139244e18b255c82e0ca19b2c4dc9c4f02c32e30ca2a918d28aaaa6666684448804206f17420a64481598f310af6c2eac74c9738d91536f39403c2166342d2b444088888000132991139a582b1d54081394bc10a3328da4add2481ce11a34d5cae4f0e6756ad12cb91102222200004ca844e8760549950206e4ed02470ca3274ad47208592ca838b3513824ee2f5072b3762cd28accc66666844488a05941630420c6e4940d2d78a78ea6378f53908af02b351694411112233a9a4551a2d2bb33c0c380a4863099182b10ba05123ab5cc314b98d5a54c29dcc5c904aaa443632f10d6112e888a66a064088f4642c08a6a5360f8350b032d6f37024cc6f4f4d20255556c933126a2243138272884661449207c08b1425038564032b31a97ba5c639cc9a7481769caab9a22dee155d2d25ea480044448cc98d14460a6618060c9419599521e80f2811e6ca90c25f2a3849ca4b2d95c6da64c4444000009950888e11e2958d2a04098a1e4cac1ead4715829ecd055258ef2572808a2a827647b4aa759633335885501293691442703a8580a0cc17b69274b31b6592417a6b592262225e8ceaa0a81518529d5940580e51c8ca0061da4e82b26d2315684918725596dd2ca38 []
private def s4 : State := ⟨[2082,1344,800,2305,225,31],(readVec13 [0x90148063011108844412205090844421210505082441120850308144091900c106043011500a40508282140889044422110a0848,0x300924091048424110c08504241480a2050828212809204882420c80620308182a405082821408a02500a8032809204842411204,0x6803081820c08602]),(selectMasks 0x3f8fe943fffdfe5f0b00 initialPairs)⟩
private def t4 := readTree 4 0x42400142200622805803 []
private def s3 : State := ⟨[2116,2082,1344,800,2305,225,31],(readVec13 [0xa02500a8032809204842411204901480630111088444122050908444212105050824410a0610288123201820c085402841410890,0x3401840c10604301180492048824212088604282120a4051028414109404902420c80620308182a405082821408]),(selectMasks 0x3f8fc943fffd7a5f0b00 initialPairs)⟩
private def t3 := readTree 484 0x222000894a08002252a0000284000282000194a0600020500020480020500050a84100012a1100044a88100012a2100044a4929040011294a000049000048400048200048080048100048040039444444353365722265357b860130226509a8449032b753a8c61a7b967531a9817958bb1796828b9c2480002420002410002404002408002402001889a42113129ab2a9a4480a90213b5b825515ca82a48b39d4459d0a3b0b4e439d434d94dc71210001208001202001204001201000a5985990888a568cccead208c04c811d70e01a5e48e82d2e60571e2945ed186a5522deb22591e589010009020009008003289088e444ab06664af0ac0b402406e8374d488124752e4ad1842f727390c8f0d6b502b2d4773304804000922292333365854658c7ba83467401430261541b229034cac0b8965174a7a586b9c89a7b96587ca79e24020004c999991112b2b2a32c3a51223380b101c0aa5b9d9814d6502d60b4c5bc4b28ba53d5e24c2dbce44e0aaeaa84894526667298ed14150222028070e46362b212876ac9585122f6d744eac98d35916ed65599442222222957b9563333774a95a8a11111089037543ac1621030726b89a5c646458ba9cc4987b8b4c6a715a618444599891e5e4cdd29555540640da10854146d8c32e8c91f2a6229d2e48de6eb0a4a9e2e2504444564666750aa888ad56d2688a29119020346052ec990040e6985535832b16ecb0d5794ae2d62d6b396f35813b8c91111a2a199de323a859ac809043a0d65d2b8411bbe16309dd24c5a432cc28b4d24b5ad34d0929040011284444466c6b4a8888caf0ec7233321002860c6a52f1240a684996b962d512ec34b8f70f742d9032f5974c1999991113d2aa52b3459422c00a9023b8e4359c81241c85a50acb43cd63a1d2c0db4b55b63cb0666664444eb4a94a8cd10508b002a408ee390d07364107216942b2d0f72a82f4d49872d56d8f3018888a65b9351999ba331364a3480982a1410c828d4e1b04992e23cc55dbb25142bd425e3b2dc4d0a2040004c09088d522b59ac2551ac9a999b2333401503bc0e18348c5d430556392a59e49b124c4db92a125e4adce540e4244488874ca6eccca6a6aad11002c812e434b700508f28c1962734b8e742eb12d58771746f3938251080022484444da1a62c88a1956a565555111100481d8cc541245918ac2892b260d6dede1ab24e2df26b1509e8e980000008246541114687513412222934ab27c8619250a2160997ab347856356bacb43c58a8315c79c084444c88921e1121a64e520ddddc05140aa98655c05891cac2b2d2254d9661a8f2df2cda612cea708120001292492492466666644c52a8888b0d8b3311030920284184cb1520760e492768e32ad9572e34b14ce36a36d14e595482222211112a99ab2d3c3131c809903d40acd8220491ddbaa4651b0d32bcb3c8c598acb43e44a0888886666ac44aecb0f4c6a4e02460e9034f0088126576f2d6b2315834caf2d94442b2d13712c2222211113aa99ab33d391ac8099023d0c4b0258591ba4d9d0acb43ac30cdb2dc54d2c1be44a002a220000d8444507870ca0d06920970f4f7254242805099992d0e6b78ac2e6b134c66f72ad5301111092aa2c24999a221a09b4b3300a28143c01bb6132812558c4e53b5b4564aa50bcd0bcde64dce0aa2aaa448508667288911448660eece0284164a346cf0a0e471699316d4f922f6d29578ccf3951159442221222c44458333347588866763845014036a29160892a54380bbb7541c9ac175b6867c7a5b9cc9aa00c44464a5aaccccde111e261804c15c92885c146ea4f0272329ed1898a25eed961590a2924022122244943553335aa769aaa637577013406421cab702084368ac9135876b7815cbb56c9878b9469a21511109d644cd4e99e984d9845c66c10c220949180652ee4d82ad86d4dc5daa264e1f2ab1c85628a78411a113445585589397a22677774802560c431927701cb4575c546389caba8926ba237893ba6a6b9e2088849160e9e8de6d164d9955568404d815109da540a9a2ae32f04de11a61e714ee8c65c6dea712785082004254408010948c888866a72a4444ab130ceaee462602a050cc96e0729418650b832cf7543172f8ae3573438d71754011091132222a9999aad3c33300b81cc1229c03215a1aa8b3d4c558cc35d48be0bc655e4d4806288886666aa4a44aced06cc0f002720f448b2c41694864d8b034f8c2eb53032f9170d737512c308889523cbab1d3acc2aa2400b01a91b13a82488dd36661cc22942514acbdc1b43d25594809412000894a1100044a51080022524a4100044a43331322226594445767658a6818a014207a9c8b0833a024b25c4169a78bb95716ca7bc551683979ca202110d000019888890dd81e6ec64071ce992c6d08540a08e9e2517322694ded66de0d699169e58444442222563357587762537013207981b780440a237a796159a8bc46593aa61b3159689b8941111108889d54dd698de08d60054810e4421ad12a4822eace8565a1dc562ce5a985e6ad9b2650255512222433444c763675043101408738b6ab952082475c97a48b3969137a6bc6a19c1695a79808888495156124ccd290d04da599805140a5e00ddb0994092ac62729d961285ee5a2b285e6e326e70222292548456333b475687011738886014033645c1a8120943cb569754b6ac8c7a9bba1829ba7ca76a20888489151194cccd5331d9195e222600500dec84dc2288250eeb26c59671ea71529da05d5a2ea729a8832333321128556aa6cac2441181b8072405869c461033415c5aab927684378b5c19c7a8769b2a599e144200089811114356352225359ba7995b36013022484c90b911782a05a783c69a4a6534b87675cba762469a2844454ccd99225e191888dcc05c82ad1684a4c048eae59a16de52b3121c95e55a2cd1972404924ccd0c86666b244536b0b966a44ef2e02c610ec9642e0d408658b594b63129934eb703342f2975099401131112a222b19c1a288ba2b80a01bd1936084895a1e5532a4bc5ab58d44c2e45ad4b3c54807022286c670a44452ace86ee4a802a04c93036e0ce21264f99912acf4b66c9759152b0979492c10888c91113a243ba2ade119b2300918342bc89ab008193e2d5cba32d462455cb5a4c651c4d4b0c22224ca6f494f0f2b088ab002c6048c64e92a0236d59986f14a914852b12eb36f06d457203088893a23c9ab5bc2cbaa2400b81a91b158524888235664b3dc1a91cc12d454ddbb2529480a1100044a8840011288882870664b4444ad30b2eeee4a672024e10ec96f460980c65378384ad51742ad7193302ac3571734410888c11114a24cca2ac5119b230091831ac389ab008394d655c4a32d3d22db4355c3da1cc3cb0000000c64d62224f0774246928d4a70eca1526812e4373996c4906a56e3508c470af42f120284000282000114a0500044a5048002252508800225258400091080024524a4100044a111112222444594759623333330a420573c360114298474ba9c8756a879c56b5a6bc8987a6b6589c2064950509c5d5614ccc4c8c19d02041f0da669141d8a286f250c709e2969ae0ac8da5216e48678a2222444945857243333014305805c39a6a25740487691bcaa18637b71a9618b976952920888911055561a5a620cccccc1c50189460dc881214e56e6a1db05ee1b246a4f2d05d6a69ae506175222244483576323313301420a504c38a8a296804716cb5a95613789bb79a68913795b9230800170400168100070100170080170040158a8c43121199a31b2a4809902103d4bc41952d81942a0b4ba48d3ab40d4da2b59cbd64402444466a68d0ae84b6ee2eeecaccc03260a7096f8c407457930e2ac5282cf3955138973483707753c109112999d2322a295bbb8bbb32b300d182dc263cb101cd215d8d4c29e438ab14a33d44c50de1e5cf00000064aa64f0e2ed0222222e8f45286b50578c28412a0b21294704ed70a468d746f570cc34770d3c1290922232c499bd419989bc33bada80b20128161bb92a1d18440b4be5d22d4c5dcb0d3c8e45b255d002ea22888ceb34753066646d2cccb6a04e812803470c2a87161596d254f164f538a2a4d6e471789314008888992193b43bdb00000166612daca9a555cc30290aa0c80ca11d43b59b92dd235399343381bc5d009190911aaa9b53d15db22222234531140900d283b01e24314bada05589be42ccb625440cbe10cd1b42bdd3044644aaacc7314ec888836e2c026a0e8064a92e50a8c0c30f34796348f127531436d31319240888891993b6343580005c1224a29d594ab98210a1880cdb12bc1d03a134433dd2ab04345490ccccca4ab8567331506706662af4d2ae88802480f0056734cc8b181714e33678b8522f74e259535679891542494999b22222c4ad4154800001111109b28b9a65b0bd40111b8a12039dd4c362ce085ab45d2ca8d4e44b453064666aaacc8d728c2292f32ec024a08e064a33270a74ccf50992576428f150338f4d17699240888891a13b603830003ad39dca925544b4082b8ca0964aa131bdc39dc025395b1b029a41c9064666c4cd0f35714e888830eb32aa02c8050065492c72ac79034b738a523098e25570358f6eb7341199988889263be16000064d1acbcb2a0d045c108331a98b04a49643d992b824ca2953ba5c5c54d09412000894a1100044a10891999a3ab615bd2a2aabbb3bc8c480a18354162cb8c81b9ad0da5314640bb65a4dcab5c6521535d2046444cccaa9132862290f54ea030c08a06583344ad4d0ae7099374c762f3428f6f271928b241c8ccbd2911b531da222aaac0809202cc190232ccadbe140b9b4dd0dd339c60952456235bc904223516d24b3667468888ccca30aa0248150e64086c32ac66a3853714e990d72eb59136e58f593411bdbb33211a49c422aaa88c1991900ca831023d2c0bb5b434cd923d64121cd3de0d5ce58a4564d09249249249258080082522226233334855445b69b87717777085801430261b7a8220c3493a6c1845a67948ca2b95c1baa9658bcb9a8004cc00005da32d8dc808888a5016b05aa490e05422588e5cc6d1b291c4d6d591ea16c8ee1e5025552222333673a365bb231111012908948c16574a20b5b03b79c86a49ac567a874c6673a94498088888cd8ddd511196d9e6aaaa90cd4c05411a463280ca60d281c9ec596a5a32c92d605b06d65e1f26884888a48cccd21551171aa0d85ddc2160050c0984adea0824d1d31b0611659ea2e5f16c6a6a5962e6ea80456422223865356a82936a01320a41475a740923aca9b1835769487658691b71583bc88c094608888d9910d59dcc18c64048114e61f25e01891cb29ac4d5a2a6d5d146ae6132c4daa402222233336a554a5c78a348444b9569015308b11c4792b630c280c8a1597467a2869549769cba7ab7a212000001111276676c4452142444a989361a8527b4350a91659c098a234b7567380b36782a54c2c8b9e0ccce4889111509162092154049c15d984168eac820e6d1c60ad5aa5c728ecda451e31a2382111222284748b7b399266460125034679c651a02c9830a5b8a34791487ab378a5c9b653901045c911169a5a995e8e4ccd5556dc40520248c98e1472d00d3029d6a4d2e595ca9a5e2c5d8aa20ae803233327721995a8a45142444111a1b6906870524834613bb70c580aca264973139b69ba5898a21b75ca411ea29110555e5e62e8888895554ccc0d181e04408d68c90150a56b2de6185e6daa30c91a246ae1ae804422324448f14946d0e66666ee8ec2028a052d306ae22641656159694cb12af30977098ecc74b5313c011091b39b3a23e5521a252b00bc2ab190da45148254e05289bb45cbb4dc13cad8d9a44b4809249602002094923333322527a54495a876066516012044618a687330b24ca2bc765a94a98b3952178c15b67b98981105088898de1d61e0dc6004c8119d58a151009e8261a44eecd952a9ce256462e8f2962802120000465697bb25076173103ac655ca73243408b7291467a896174a582b819652b848e119108888e4d5d4da49545405c811450ed612a2882e00e5a855de50e9a45e1a9f259aa6300889000043522257543077571901c87a3497182160286ca56ba7483b52665394ba956342900000004445a14e96edf04cc8e61b249469d8952cd1c26057102718e2ea182e1689d18acd229f260000001111568b5bc48814424ba89251a742639438076198c09857243560a3b865aa24635c7396084464888919d91aa6608cccd9200494259d5f0d606e882682ad0f1e059162e5d2a3230d2a6e586662633385599984854444187a601b30724523410660395b95c8a472a736a71c8bb281ac79596199998ccdc9620925d21105d84054c29d148d041980e10a726e8b1ea2570966a06571eee9e483181a53366649b8874444559101320527328495166308b06c54ab7925acb189b7a7c467a69212492c0400412924895454888a0dce2ae9e610911050049814d22519d4d6c832c2b060e9da4d66d9e4632c6919ea726834240000356876753736279120ab364c07149407989573816245b2aa61852127435b858c10ccc888aa551558e5ca15a005481299c4e1cd28092602e2ad90e68f2d5c6198561e672a384333222258a4585936729569015204367189734ca20680bac5719b68a3cab87615879bca90129908888cd54d59ea08e1e004c8192186e0514248ea50e5e951b2ee5e9d586e26e0eb1e38311123335552486626453646701b70429851681a973066054a9b3278b1a2bca84927895aa92044444cccd5992312ea14d109195dc098c25c864121c5acc2ab1a951f21f26ee54a2a8ad15a2a6682222233336a554a5776a3484405690153086121a47b20b34987c891547a6a86b5c89697baccb99a00000044449daf321ac944c8cea9ea5306a08d524d2821865d8259ca0ef15c0add9216948dee16686562633358898a875a4444187160183072452341769b304c0865ac39a276179b5ab286a9a9b96221520446995a5a569dcccc88658090c20dd500c8a22c42adeef29a55d188e56b05926deaa465832212333675565a9b64444579110158039462a48921c304c09b765c98a7b82857a6b1a743ab9612492c0400412aaaaa222288ee94f2d062646660ccc048211248a74cae16346729064f935750ad796e8514d379931401999991413aaa222bc54acd321100a82430b8dc8118612549acbab4546339a50bdc4db4ae344b06670644448aaa94ad0e4c2ec0b32028406c2878d3261655970a2e8b2d15734f4e83170caf74f3000000088893462265ad8a1224c2c9c0d3a931da1d04b0a3d84c216353abb02c5c39529942bb4b06a444666af2cf53488e8832c202700ce8a409524d06138722b4e796e4b1430cb562f690d7243133319992aac54aca222208bb480d18412291a08b43982582b594e2c3d09b53c4de4d165c3cb064a446672eaced52890e8322c02b00c68a588324d66136142f0d74934e4b16b4f96e906d9242492667224444556885a772733313047945ca501830c612b3a425094878c5385bc9cb9a26a9712b91a6b36cba8000000889d732d599204448ddcf24c8691ea14059c244a510a4d159c5c208d62e9a8ed619a125832333555867a74496114989760185025632019937b504acaa27186b8392461a78746ab54b920d8ccd620899ea26691115558406101d84c81254ed2025e48959f129dacd66dc6b0616f28a48491222219b9d291132aabdb30b11a9cd00904348ba5b01a482192bac4b655d3615640bde0adc545cce04888866a76a444b2cd210c4660240eec328b512696804d3974a2f171442af7342d14ed11c19289319babbdcc4c0a4c500aa011b1a93a401301bc654b58aa394c2d3b50cda35cc44000000444e832d16d023346a72542e708e42b400842ab3468f6ce2c069314cd084d0f102035930000612224643706421771991a90a846853c2a73915027cb974c61b62453415b3896588cb9c0c9998ccd5566919051e4056008d194a92018c0d52d64a85e206589e45d1e6a2e9e10492492c04004129248cce0c88891552559a11c85e24005480e4592580ceaca72dec5d165a2b2e0dd6852161a9d32ae603555522224433367a421767013207613407859592074ab17c698a58bb981ac8694bacb68e11110888994d56229894e804c81e5a452a12dc0ae19daad64d1d32a14c6acc565a3262285555222244343477762a3701320756514785c0c2b797481a3b96c918a68a33149686b88c01e5c0001288e09d181a206404e09892605e8540e1629a9164acd71d1e6d518ad9ceea282956222295333aa4785095101b0374134ab862062388aa759b64c84a7565719bc1895b78e08888911d214ccd9559a8668d11500600de459ca810a310d81f161a6aee548562deb2546e2da6603ab22444458335a57864616099590154036172a69920243a3c8b85a172cc38bb79a815967c7898111111222a3a999abb63808b1a2a00a01d309438c2104a1d5d5d5bacb4652c4e2cdbc4b5bcb44b0022200004ca50d2ac404ce2094b190762e63340ecb33524d0966a2688c7254950510c488892b23b1bc3a9c319aaaabc00ca01234901d288dc855e62bc31d45a93b511c55bc23215ca0cccca4446e86e715231052642e02608922cb9004cee4940f63673914b2b70f05558772a94b284110922c1d39bcd2c9b32aaac0809b02a521034a93b40555dd89bc234b9298d1dcb8ca44e24a0925808008251111089ca14ccd565d806a8c9600480f285e5aac910208ead5e1ad69b2530661dae5459e31e584448452225633356bb09b3660190347182a50c647a23b57857169a49619861987cacb28c0d1110894a94ccd65e9958c8804c21a451c698090108ed6ac5966271ce15daade62a6e23061112653b749a45744a8701630247692b4a0110698cc3b52489a527b9558a73632886244459121e14dd58d5519c0500958a4cad42845d269f25e2d5af195e124c8ee1229a18494a32211493a999ad53ac3c41a912080b01c20cb6401220591d5d0cbae345dc63d2b5be0bcade54d088ec844446aa70acee4300b2026408c2c69714095246f4a2e6b2d156b88f9712c30f931830b3321a451abbbaaaa5080984cc13195a8534524bbe2c0a31dd42cd20993c12b95c3020444022106e6d7007109280b46f4eca46904922f7334a064d62c6410c34a9142f70c2492492c0400412924444465a528333526bc9717770201570a615879c430253c42b971586a2684b39a928bc6198a389a015dc0000c889191cc1998640730eea1185c8540a1d89ced890e6915d165e6294d168e285a6522224334367a829390132065871a91540924a69487a356cb53974a861b7b8acb78a1985a08890ce9e5cd510a8d405882151a325d9c2ca912528a144ef04e159c6e72d5ea4ee38222224444593337589706863454015036817196b420a43b27cc586aba985b2a6c9815a79b799608446488891a1961672c8ccc1dd5c048c1e92064d5c50c81f2eaf122a595a8e5d972a152e5a6a6022222544458333758bb618a344401503681972a0426c43b09c1957a86b586723761ab59ab98960cc8cd5559a19da52c4525a5e005940a90cac640e816116d969c611e0e4a8871e1dae9312a483222235366798587bb114656689013405a13201962a630b7b6c4a5879b85375914978ca4b4a960dd8ce95489d9e26251115545c06901c84c81214f31425a4a1a9c6cf1e4e29b1ad061526ca484eef2f10c48a667352cb174682c8ee8025016944b3420ee810758ac8437396724d8b6c2538acc773833b8bb1ad1224c52a24480918252b193a483c8323ce0d144a8951b3c58a8d32adc4209258080082485998948912212b1aa9cc4cc1d1c04a4210d498ddda024a2b12f0695a4d72da6cf26905d6a16600000022226787a8b3c5213aac9472a316804534906921cb9a68b3171355367714856b858e10c0000888b5911230338b2951c89d55be02429c81a09435d4b42823c93222cbbdac396460a2228cc68e4aaf05350802a60c684aec12430ec1958728f04cae331729471655001a9091b1aba23c43b8a45a809b012c9b13a401481a3e50aba1c392a350ca8c5d4d4dc40000002442eb8f6b06270c928e55026a0f269008c531725634cae6f74cd876a824d03102253332262587778b5aa441408639730124064925a470373827aa891586bcab1c5636b19918cca69c0c8888ccd55965a21c5060404d0211d94811a0ae8c229465da92f230e6966ee59de6e2049249249255457b833384499c916899222222515018036710c925573609321978b46a6b28a4486abcba47c5ac7a2148895d8ccd24a9586220dc5dc0640d1581321ca4e030985d6189255e908e69e2ea455a92e48522258633349274a1494371770180345605b47263909ac175862492875a389b1467c86cba9214888de91160d5e22060cccda5c068115c40ae0c990c211d0d6259672aca69856e865edb19e502777698548265a85485563333411016032510275371ba06ab48129576978398426cca9b84bca981559488d1d098e505110ccce2140481e1840a50d62242e89f0529a6da4e95ce9255885eae265062775ba44659398588433237a60250147101b837c49099c7a562b81ab37466a2b53358a498940a1c82ac69dc6e604444400009110888d9d4e5592a040908ed0eac25851e41721ae269d59ea2e56e7816792c652257997653555434448311388012049c8a205411829b783725ac64c5ba96ab73ab7c6369ca21a0a9b2e6326eeac4444400008d548890d9d25cd6a0429486d530e9a61f15e41a298e26ac08725ee7836a50bc6829b59811110000023332226573c1768b4a7103327b62c5840c189a5404b69a55a948b925a21253182f086f390534444400000026c822aceb728cb50402c284a4078d3174e8186f152768794e33573c29aaa1319442408b23a23a80904cb081940a2ab20443e211cd5d32bc91d5bbd09d34c411310b266cd3312c2e88280c2aa026e88ea4650e900a72002b74ed7950d3570426c5753452044443bc99b2aaaa0a820ab20a3009d84e391944843b1ab3a09c955e5e420d14da3653ae5480a4909ae6d25b29944ccc0069cb2208891006cddcd6164c0a0ae918069a70d61ac5f26b11ab1256dd6288662539772ab5394157456484601207453023b1968679ac4931b825c9a547abc3821aab88e125028005030005024004654208010966b6775a99495ca3aa244144233333275b622019807218a436b2079a9a03754cb65a3b6c194c856bc1588c7ae11998dcdd11d56255554cc4d90405c092244a94d91812c1e25af1689ce2ad85c8e6a16a66a25081200212924d56d110ea6ef8a6b2806666e8928ac2c02e058c285068cc150eb713906f8f65282b593723748b5854000002435191aa3255dd8888cd3c941ab48a2b9084db9883e2db53040c512a1b4a5411ab4706666c94eaead334b0a828f002c04b042652a86e0cf20d6a98f743068f2ad08357353114431b23a3aab9b31c8ca224080b82ac091950234042b33ddce53a65590b951cd1a4ae5450444576ca670775330e0f30a888b42aa0260912e246c0842b9672d96c8aa548e6350d2d96f51533440900109492496040018944444888accb2af75066660902a02860d1424e704c128d8993724e690b6c2b734f2ea3154cf281bb23ab999a2333283b0098112c09965ca4481b4a52d3dc4a0d3d38c920b5c2d44112666ca8a452aace90b104e2ce02a044c827390e7460580af166974d08a30f2d562997951c1999d5229114aac4d413332b00d83bc209a4c31b851484adc529a30c160db0dab2514bc606667128a4452aab20a4ccc2e02c0ef0827184c61504a937714e6943654a292cca9538f185dddce4b21553b9a8bc293aa00c01398a1b5845d04a3cd51cbac5aa2b48c120931ab9b461222ca8e6e6f0a866aaaa3202e410c84c406a23521116ee76c9314b3706934ec848d510188a4d519caa432c3b3a0a8098142139954388a81c04ddb5242cdbb2d44b132b9ce2440a10400848ddb1113888c332184cb02aa84384d92e5219d94ad88290b3d54c24538e39c2352439b236491222c8eea6eac6aa8d002804ac467240b423012cf516a88f4b0e94651726f6cf825aaa996c55599444c31140068436b8333c50157246282710a93b954a9061a7cb5cba86731886bc274bca615ee0ccc895589e21072a8d15510058292f2589c2a1500d624a18c9ec5ade25d066c65a70e48 []
private def s2 : State := ⟨[2116,2082,1344,800,2305,225,31],(readVec13 [0xa0150065012409084822409202900c602221108882440a121088842420a0a104882140c20510246403041810a805082821120888,0x6803081820c08602300924091048424110c08504241480a2050828212809204841900c40610305480a105042811404]),(selectMasks 0x3f8fc943fffd7a5f0b00 initialPairs)⟩
private def t2 := readTree 201 0x200694200004a4a060002050002048000ca841000129440800094924924a500002480002420002410002404002408002402001c9b30b32223aa999c22ab380990439314d032021c1cdacdbc0a953c25d1c60d348d2cbdadbc91240001210001208001202001204001201000c5514d488a12658d1d00588150c25c615490a9ac6a1eda4e91a15ce45e2a18c65d2ae1890800090400090100090200090080052462666444d488b30cc00024eab8ec81006744ac54a2c950f32308462953710f8328f37184820004808004810004804002137588333aa5447a5760401302762654b18a03488a9a8c4592317b4615297829b1657698c2404002408002402000c941899112baa22529bb05c009021c2b55cb9a81241e12cdc509bb3d120b4dbd38acb5a55c8120100024888891255a0d59d4d9a4d4cc055028e058de4b1d018a82e855a4e1d19c6722e8a055ed2ea2509008001244444710a98890aeb2cc68e0286047638d40501098537922714ecb48a2f0e2cb536d28b2f24088a09114c22c5d3dad4919999830902ca4e1b00c39618985344d5aa3ac3b15da43d0d3b24c2cc0644444b28b52666f2b4a222f0911100260d68e52210c506187494a32cf179286d936b4ec8af94f754010911126232a99c2cacd23dbbb834b3300de19a312b8339021ad2c2cb0bc55c4be20e544de4c0d59d25209242232224ee492888a45792664666900c4e0b70a26d0634e198414f44a77308c76d350a3718d352b73c4808004810004804001912202110675a655276144308ab6837a434251a4b52996528a790185b97090316268c8824020004911112222bd1b9cad4ba4a9809a033ab0e48c1420594853ca98d343d21b2c959ac3d543471201000248cccc889216916662ca51404980dd5c6a440cc9f3242a1928655e2d09952a2d92e2de230311112842a833346899967664013056278216951a0390937c824ab75a639587bc4b4825ab9212000000111367b9b67776222222b1634514a83ac72412041b897095c36978a3685b187569b5a32a8ca0088888ccd2155a4d224e526404c19c9146a4209cd682895ad2461eae0dd59d26c51a229e38311116456793334449a49688013028627218051043834c9a76859cbb796535c7ba2a659b901049c89a0cd91161a8d55554e0d8c4440502689c816ce484116ad0d85631f2a192659eae2e18e5df2a88411112a6a9c446858555565333338aa016074272158391a0430abc7ca68b92c98246967b58359b4b2a220500020480008a4924cc8ccc6e48f110f336952222a066666032a178a4e3062cc131913486e37549704d6f4492858f4b8a5440000000a243292ba35dd108888c9a52bc324e148982284c10b9c5b9a152ab13d61d345933c4a000000069188222cea6aced0e2646724356f16a92ea681922a12384d0758e2cc84f4750a4c9751340000001542b088bb22b3a9b89111498d5bc66233c9184d0a848d93c2542b18a32d951a342da44c0000001486e8222cb0eb2ed02664724d576f0a9922681743813864d0e94ea42cc846b070d50af301899d1b44a2cab3242aaa2220b80b0114b99528241cb5d035d8aa638c95c523ab3d49c5c3e4a0a444648d0caacc71702e8888b40261291464036924c0af6d829512f302b8f4cf673462b8f1284090000949249248446444ccd2155a1da5d0c88981210094c2861649d08440d6b2f2d923269e9c8ea25ed9d5a125aea78277172226544885760614012038632574a97a0248b853b6a159c96b481397ab46798b8a1c4444ccca91c921658a0a10068c1895dae240440dd8e2ea091e595a9256a72d251609d63822222256974333466aa1a5455501603874372a05925306cbc7418968a5b841b691974ba9b8940444444e18d511161f1a14a50cccc0ac121959c640c86e1282ae8d66f1e0f2964b1cb1d5a729a6022222256934a3345489731708a880136057495c78892053b24cb63a1897b5734168617a9b4ab980888889654d10cd1aaa15998ddc5c04d4195e12da9c0814d8a9244d2ea32d84ea4721c62e72266036686685483355749757414418013022673207b4a66034b5c14b73992a81895ab817b9a9ac9415554965a5ccd9c9e844dd11224058114d18a8410556ce81de2e589eb228e6a45258b22ece250391116575733775685764444190130246932c0a481143ab788259c6abca4897258ab573a6b9412442222e74b7444488892cccc466696024118f6eb2c06c220648971934ed306574b9130b4f3748f3410911122232999baac22bb3400b204549950b9b01021bde3c0cab53da5ac8c3cadb4dc46000000062d0f42cea2510928c74476ead2490a00653330c84e2a305162a82cb4e6f90c191899b32da23b3cbb8ac00b02392a194b82c1d323d65290dc4b94458ac9c35add4c309249249243444437538666bb88ba11111092a02370ba958129546076b4ba7c32485938a576912cc589a3b6c9e0c9858cce61109d558261c04c11188971d61ac0d14eec6e4a9e1aa1c54c65e289a532a28711113332a4724859a282a40173062556c89011037a3abb82459677a8694694b94582758e00000012d19c9549199e08444464d294a19268844c1142656d88dea0dd0ad6dd860dae9eea2502222228845a333475b90116399560140376547a1b912083a2bc9546cbba7c839a1784569a6789811110914222b999a42c4bb3331ba280a31c3290e353815a1804848aa5c563c61e0acd4ae3dc5d4c0000002226d448f26cf22656a034ec68ad6e8a1025617330748ce4d230b06f4472911101110912a229999a2ab3c43c1aa3300984c3490dc0339021be2e50aa35bcb9c5d250ae34d5cdd4c0a64444ee90aa6ec90c2c88895402a1330664ec08254ea8157486d8b30e2b9536d82c717791282911193c3caab41db08b44a25280c822b9995882512c2e046543c9db264dbd358b2518cbb64a08c44465de914d4d119a5d99888892b004c0aea0d458098501cd91272a2ca55e8f216f32a165e2e670532333858b452b4744168012065439520471a33097cc1879428b257618a69b187a686122441445335b2223568899992356aa10120776c48b90684a03249c7153b6c8b732a157165cbac8a9c0000000c5a0b1d6204919251468859cd64920c00f226699ca0e29d549a9054dd99ee1832225278793365961684901804375532b10492783aac8a765bc497b6b164a518a6b861242222226886eeee931144444095500c84124aa624d463208f18f9668d2b4d139694c76b174f2b300000004235b888bb3bd5509149b50942b2a054918490bcdd1bc12c3b1a0a2963245bac460000000c44662224ef0730a2472854306aec813468144392718c56f4b6f028cb0ea76b911c299199ac222a593a538b400a83121ca95b80d19c4be234d8c3c514ba8c1363d225b4309249249491114b4dbd3bab6359c199998088889122823982dc261889104b8bd4c35e2c0a3ad4b2d44b652345e5ae55000000444ea94d82b0222222d76f726e550a86982d6124d712134eca164b06d468f14c6ae2b093023333222da9cbadc998b9ac42c55b80a10412d101e4362043622c31bd5b8a48c9dbd3909cd4d5cd082ccc88aaaf0f346e666a2aac9002e4128c65670acc80b500af9305492378f527104e3573752c08888a131943839800005935ac34a9254231d60390ca481e0cab0b95a1ac3d3141dba85b3c54b09266566444a85c8a85a5333333911845b6017209b232c3116b940570a987678ac5465c9a7a781bc42ba0088888cce21514d690e1150199804dc125c486919880ee72626e9b0654e9d6a12dd5a2ea24052322556639898b44448169a01570873432049129506b56a172718c5a3a49a793b6b868c00000109cc8d846044462c95e54d2a11d4da45881d26c425c06d0d94aac8e299689ea1e3044e8ee444ab936b0b06a6626cccce9428e024609742506ccf6e41140a92d8f5718d588b3034b367319445088ba321329bc9999a30a00a8443992901dc888559be523c329454a3294d2db234bc40b2532aab984714ecd7637660eef22b08803680724c5568f328a0d6d8304e72ad4691843074f19475944249233333b55c26258cac048461a111172804b01a7843549137056c9acb5922a56b78294abb78926c679e08a08911194d516250d4c1a598052c0c9c4860e98810e31da5a8e865522d61e69d5a1eea383333355969774a1140564560198245613281003759097ba47659ab426c17682acb47b8a0dc4cd60899ea9991155545c04901cd24c81294c542a08ae1d299ce61e065aa695a7222822122444b6398a3981330166a758501840a26524b39627840acbc673a7c396ab3557819bc5b960488884450e9a122c00033151da25d642a10ec8e81d085c589e58d019216464d6299672ee0e504924888888e5cd1a1131b044444294e909416c424e9ee05a89d24331108e6da164c56ae19d9cea2e6327022222484b536857843a3057701a40345161c3772940bb5c2b57681839a5368996a78698c0d9998cd651e1ea60515556e404c820944c822959cc19a6d60d1e12ae5069c49e6d312a303116233956a6a5444565810134029473204a5193077bb89ba268a2c5867176598a2988044444aae81951d60088964e6a0c116518c1c8648ec5ed70501a582a2819d514a1d9220371223386944799cb018461667775501305a6253290b6275349bc64a7a764a982cbc891b3b4a980e221444690cd159049141d66de5c0b0416ad8da0a422e44e2f328d5e19285d09b25e892ae6504924c2244888aacd2eeaa66666096e8b34202c614650587683408cad4b356e5971298cf91232f91718b3c411092c33254d31a0a32b32c80e38243999024b154033e33c22a9c8dc2a5cc8d1d9455c6066c66aa44cf172828aab0202e81648264094a70a14d25536e6c30ed538d30f0a93651023aa2a333954492555071706250690137467218a4785ab0345bc928b3598c4bc16912a78c6894148ccd1609611205a2a405d8148c514806acce421f2090e4a159de69ad0671a9f8322a23339744b772041407708162013658a515394672b0347b789a62bc84a89cb1a5926abc940488884450f321ce00002e28998a54429810dce41ec9885a66551eae04d6de9914d5d2122a48 []
private def s1 : State := ⟨[2082,1344,800,2305,225,31],(readVec13 [0x900c602221108882440a121088842420a0a1048822410a0610288123201820c086022a01480a1050428111208884422141090844,0x248122090848221810a08482901440a1050425012409104841900c40610305480a105042811404a0150065012409084822409202,0xd006103041810c04601]),(selectMasks 0x3f8fe943fffdfe5f0b00 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1344,800,2305,225,31],(readVec13 [0x828412208904281840a20490226403081820c086023009500a405082821408a024482221108882428212108884241820a1048822,0x141094049024412106403101840c15202841410a0450128054019404902421208902480a40318088844222091028484222109082,0x6803081820c08602300924091048424110c08504242110a40510284]),(selectMasks 0x3f8fe9c3fffdfe7f8b00 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h12 : Valid 7 0 s12 := checked (dict := table) (targets := []) dictProof t12 s12 (by decide +kernel) (knownNil 7 0)
  have h11 : Valid 7 0 s11 := checked (dict := table) (targets := []) dictProof t11 s11 (by decide +kernel) (knownNil 7 0)
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := [s11,s12]) dictProof t10 s10 (by decide +kernel) (knownCons h11 (knownCons h12 (knownNil 7 0)))
  clear h11 h12
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := []) dictProof t9 s9 (by decide +kernel) (knownNil 7 0)
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 7 0))
  clear h9
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 7 0))
  clear h8
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 7 0)
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := [s6]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownNil 7 0))
  clear h6
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := [s5,s7]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownCons h7 (knownNil 7 0)))
  clear h5 h7
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 7 0)
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s4]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h4 (knownNil 7 0)))
  clear h2 h4
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s10]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h10 (knownNil 7 0)))
  clear h1 h10
  exact h0
end SupportCertW13_H222d1b

open SupportCertW13_H222d1b in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222d1b : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222d1b.solveLeaf _ initialCheck_H222d1b SupportCertW13_H222d1b.v0 L hsize hlin hL3 hhas
