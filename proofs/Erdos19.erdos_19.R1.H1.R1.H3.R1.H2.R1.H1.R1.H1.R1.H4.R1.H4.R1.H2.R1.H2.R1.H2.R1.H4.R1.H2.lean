import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2` (`n = 13`, 1x5+1x4+3hit4+tri+{0,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222d2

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

end E19MaskW13_H222d2

namespace SupportCertW13_H222d2
open E19MaskW13_H222d2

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 6145 then 38 else if m == 800 then 37 else if m == 1344 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6145 || decide (rank a < rank 6145)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 6145) :
    rank a < rank 6145 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6145 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6145) (hne : a ≠ 800) :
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6145 || a == 800 || a == 1344 || decide (rank a < rank 1344)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6145) (hne3 : a ≠ 800) (hne : a ≠ 1344) :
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
  (s.fixed == [1344, 800, 6145, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1344) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 6145 || a == 800 || a == 1344 ||
        (a &&& 255) == 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 6145 a) || !(compatible 800 a) || !(compatible 1344 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 6145 p) || !(compatible 800 p) || !(compatible 1344 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ b₄.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧ ((b₁ ∩ b₂) ∩ b₄).Nonempty ∧ Disjoint b₄ t₁ ∧ Disjoint b₄ t₂ ∧ (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, b₄, hb₄L, hb₁5, hb₂4, ht₁3, ht₂3, hb₄3, ht12ne, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, h124, hd4t1, hd4t2, hall_hit2, hother3⟩ := hhas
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

  obtain ⟨u, hu4⟩ := h124
  have hu : u ∈ b₁ ∩ b₂ := (mem_inter.mp hu4).1
  have hub4 : u ∈ b₄ := (mem_inter.mp hu4).2
  have hb14_eq : b₁ ∩ b₄ = {u} := inter_eq_singleton (mem_inter.mpr ⟨(mem_inter.mp hu).1, hub4⟩) (lin b₁ hb₁L b₄ hb₄L (fun h => by rw [h] at hb₁5; omega))
  have hb24_eq : b₂ ∩ b₄ = {u} := inter_eq_singleton (mem_inter.mpr ⟨(mem_inter.mp hu).2, hub4⟩) (lin b₂ hb₂L b₄ hb₄L (fun h => by rw [h] at hb₂4; omega))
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

  have hS8 : S 8 = b₄.erase u := by
    have hsub : b₄.erase u ⊆ S 8 := by
      intro x hx; obtain ⟨hxu, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => hxu (mem_singleton.mp (hb14_eq ▸ mem_inter.mpr ⟨h, hx4⟩))
      have hx2 : x ∉ b₂ := fun h => hxu (mem_singleton.mp (hb24_eq ▸ mem_inter.mpr ⟨h, hx4⟩))
      have hxv1 : x ≠ v1 := fun h => hx2 (h ▸ hv1_2)
      have hxv2 : x ≠ v2 := fun h => hx2 (h ▸ hv2_2)
      have hxt1 : x ∉ t₁ := fun h => disjoint_left.mp hd4t1 hx4 h
      have hxt2 : x ∉ t₂ := fun h => disjoint_left.mp hd4t2 hx4 h
      have hxw : x ≠ w := fun h => hxt1 (h ▸ hw_t1)
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hxu, hx1, hxv1, hxv2, hx2, hxw, hxt1, hxt2]⟩
    have hc_er : (b₄.erase u).card = 2 := by rw [card_erase_of_mem hub4, hb₄3]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hb4_S : b₄ = S 0 ∪ S 8 := by
    rw [hS0, hS8]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hub4; exact h⟩
  have hf0 : label g b₁ = 31 := hf_b1
  have hf1 : label g b₂ = 225 := hf_b2
  have hf2 : label g b₄ = 6145 := by change encode (b₄.map g.toEmbedding) = 6145; rw [hb4_S, map_union, hg 0, hg 8]; decide
  have hf3 : label g t₁ = 800 := hf_t1
  have hf4 : label g t₂ = 1344 := hf_t2
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 6145 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6145, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf2⟩, rfl⟩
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
  have hm2 : 6145 ∈ big := by
    have hr : rank 6145 ∈ big.image rank := by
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
        by_cases h2 : a = 6145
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
          by_cases h2 : a = 6145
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
        by_cases h2 : a = 6145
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
          by_cases h2 : a = 6145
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
        by_cases h2 : a = 6145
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
        by_cases h2 : a = 6145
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
              have hc2 : compatible 6145 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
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
    have hc2 : compatible 6145 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 1344 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 6145 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H222d2

namespace SupportCertW13_H222d2
open SupportCertW13_H222d2.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xbc9a875641230bc9a875641230bca9876543120bca9876543120bca9876532140bca9876514320bca9876524130bca9876531420bca9876542130bca9876541320cb9a875634120cb9a875634120bc9a875632410bc9a875624310bc9a875642310bc9a875642310cba9876534210cba9876534210bc9a875631240bc9a875614230bca9876541320bca9876542130bc9a875634210bc9a875634210bca9876521340bca9876512430bc9a875621430bc9a875621430bca9876521430bca9876521430cb9a875643120cb9a875643120,0xcb9a875642310cb9a875642310cb9a875643210cb9a875643210cba9876543120cba9876543120bc9a875631420bc9a875624130bc9a875641320bc9a875642130bc9a875643120bc9a875643120bca9876531420bca9876524130bc9a875624130bc9a875631420bc9a875642130bc9a875641320cba9876542310cba9876542310bc9a875621340bc9a875612430]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s7 : State := ⟨[2082,1344,800,6145,225,31],(readVec13 [0x90848224092028c044422111048814242111084841414209104482140c20510246403041810c045402901420a085022601220908,0x3081820c08602300924091048424110c08504241480a2050828212809204882420c80620308182a405082821408a02500a501240,0x680]),(selectMasks 0x1fcfe943fffdfe5f0380 initialPairs)⟩
private def t7 := readTree 649 0x90800e904022452504007502011229260400760201122940a001c09005914a09001a0880448a508800f0840224528840078820112292904007902011229222222233a3c85444465788695751750160477039223cb34902b4cb51678a9a185c69b8cb71a36961a589abac00888b31d5980001951d2d5a4d6a2d24c4808a8427026586158d2ddd0d6e2868dd31461c58aa1e681111568884347463953446777013206072b117c8a58784ba68c92529ba654395a632cbc93b4a5989e1222222344cac13bad11294ab5501b8831518262064b94a28c31cde51ac658b4c0933ade5bc1d08cb500066e600088a4444ca8e32b78c97302246204e008f74b2d198ed30b75350e68cb41064d51c1111138bbb424b32242ada3db4581a0829dc814b843b2a921209b4c55e65c398cd0a95b4d1c620d2b510a81001e8080448a222219b9c42911329ab3d9c0090120d8522184995d3c643e4b0add4d8ad363b0adc39cb644d3cce0136c2238e000a9486ce5222486871340a420ef740ecf4b08771368a6d4af2c26b9010d71c23222226454cb53333456caab51949801c0762a09723a4302c3c75641b8961b5c8a78951a76418a59b9b4a8088888cccd59191592a559004cc0a86460940e4b1c29e959226ee5905d62192a56dddae22de502222224544a563333ba8586c991893464501a03879041240743bc2a2a19c658b78b59167c568a9bb75ac6b79b01482003c810089122222233539754444653a7683a17a480160485a08123c934a02a2b1586b7c99a7516bcb753c89669b7c79aa088888cccdd655255eda28ed14060c11c6d80881cd218ecb128565a1e715c6e996528a21a72b16684a21001c4a23343357b5792229645649657691101b084361183a7a0290392c4c5ab6788576c4ba69452bcb518aa72a6198998ccd15d51ca15ea91405cc1886c699a60c28d2c2a091c566e6d49d1a0de12a662d624a504aaaa2a4446ce86e875557468cc02440b2f52c0a2c4f4b1416366938f08c71726f0c4908277312938000001111b2cd2dc41b9b89155a2b38980293b4ba04d318c4aa235d1c4ac0952498462460a41001c4c110915525aca9c32332999ab00a03b90984d115d4301b5640dbe2ca3caa59c32c8a5425cab644d064a44ce6d0a86ecd0b0c0260884e3210574f3004d50b2ce2946d52a642b670e396b74d18288400788201122a41001e4080448800000088aa1a4de4ae32dbaa1b3960d5c393384850a38c60494ac31dd5b24929c521945ab351a41a510cc4cc6672b2a8e46b4f28a02610843614cc507340c753168e2b44e2a5692cb48f70372af19281131112a22b5999a2c4c3c2c52500981a3080d394821d39495cd2a345be5b093acabc4b555ae4e24f088402a2550005548005681001d41005540805590005641001d81005580805530005621001d21005520805611001d110057ca111091a99d2ca22229ac3d100e033b85c4921c81a3929658d3cc6354298b4dacb654340d953d2ce088400825500011480011410011420011408011900011810011820011808011300011210011220011208011110011120013ca221a23acc9110888ac3b2b101880ab059624bd048b14a159c2e3d4e4d31ac3aa1bd45e655935c4e088800a85000a85000484400885900015820015808015810015500015480015420015408015410015300015220015208015210015120015108017c928aaa91112219b1bd24cbba00a4031cd602ad8291b91a20c33e4dd460d35accc30d65bcd241d94e0a05001e0480448a504800f044022452844007842011229442003c4100891582444eb7866708af250a88a88ccc2cc02607148d24f80698104d4af972470ea2c493236b0f597342af175545c108bbaa2225a9b999a9b3313012024039b489a0560bd14d8ac64e42958d43a9309cdd3ae4b544e1024450af6666a8ab450ccaceee2e02606928cec5606b60a55231748470ea2c4938f4d1757231898f40322221ad91112bcc234444391b1980c81302c18a1d14825265bcb52298d2be35cbadc8c350c1e55bd00626672b0972a4aac7574f6a82d0f0032088056d07176a06a794328cf64f4a2704cd1538f85234ece5443babbc4ac91cc342d4531d408891900a8210250d3909381c3db244dad19e4a55ab4dab41ba0db6164d1120800ec0802ac0402a98002b10800e90802a90402b08800e88802a88402b45c9889528cccd15099155444c0500da086449ec0e81229a9ec4a26a51619ed5b251ee615eaeb2606040046080046020044c0004484004488004482004444004448004442004a3354c4eae6666a90c4b288a8602e0750483754806e192f032ad564d2a824f164318b2ccf2965130214002a14001211002196080056020056040055400055200055080055020055040054c0005488005482005484005448005442005444005f268888ac44446aaa870c02404e062c298aa5208b0f0a628d352cf6718cf3195350d7934f1c2502800e252504800e252508800e252510800e2524a41001c4911112224a999bdcaaab53a53450280da030d0c11184a1d6129db3cdc2d64564db3abb4c2149e0bc3d65309289066b444accb16ec6ce402a60e22c09441465690d38e6b2915694b2e5712e6904a2d36f92c12522199c29112bcdca2babd0809033c9b8a453019281ca2cb428dd665d3cc233a1558b6545c1cd088886a6cae44a6ced100cca0260442210949346510176e57158eb2f2a62d508d38e72b695372c122221ad9a911131b333d52a9a88090448a52ba2b010535b3c1c8d5e45a9b64bcd5ba46589c3cc3cf044444aeca866668cef308130c6a8aa02e070232b24414e7240f9518a8f74ca8d91774d1854c369370b4819989ab2d2111122b34b22bba3955cd00b014c0bd39dc029501b1e58d244e34d22bb5c63cae589a44c2d3044444a930966668a896d4f1486cc2c0320742a0ce48e12718485146b836f2308b2d4f72550ad19774f483ba0bacc11115254243540b348a4b80928231d303b9dc942bd05d8c622c9a925e34d8e1be1c355e1d510808889199f10e55dde8d4cd4dc4466c051a2048c68809d82981ea619d6532d6722ce92d0d72a56d2f1e9022222567a43334566568886750130351418a82490380262c7ba195469a45b6c79273bc789b79610955526a50d8a32ee96e980446120071cd1c986560201b1582f0d68ade592e628dca70950c6daa2a6888220124c00024820024880024840024420024480024440028266c6696a944444a88d0ea0e8e43002a04c26f127361564e09742e8b4d308cf12ad679535382b11494026000ac42003a4200aa4100ac22003a2200aa2100ab9444444666a88a88eb2cf707350c0e202a60e2523048414696778b538e2d17168b2ed4cb316d3518f59442a000aa9000ad02003a8200aa176665438a22235546301a0221410b6b880726695c7983a5b437a81459a7939c37b49881300011210011220011208011110011120011108011ca223229ca991111a9e33c03d1940c00a8158a5c4a4a0549381e3d32d8e3c8b9ad34c362dd2339c455d108480022604802d5000054800054080054200054100053000052080052200052100051080051200051100050880050a0007c8111149c600001bb2b1adc5a0ad21bcd8a11021405864b38c9b542b2bc1d9b0a9430acbd543cb0a8000aa4000aa1000aa0400aa0800a98000a91000a90400a90800a89000a88400a88800a85000a850004844009e511111564dc88898d5dd8cd61d804e0145182930ac148c90cc661adf2a6dc69a3166aea6c61ca56704c0800ec040224540a003c09008914a09001e0880448a508800f08402245124111999b23bac54923aaacaae3cb34088809984828b10ac1b59605d433dca64ba2d13415bc264d260bdd55e59066e66b6f354524884c68888ed04202aa0e1690c755667681502b384ed3824ecb02cf739053914d49400000021921bc5ca3cd8888d9de1aab2d3540c0a902930304049ca2e395261d44b91bca0db925d1c38d1000000864864f1370f0222387146a8caed50322a40b6c0c1812648b34f772704e955852966ef6250994426000ac42003a4200aa4100ac22003a2200aa2100ab92722287b3545459a24c64646151018307076112b59bc2a05cb847a393975128639864aa3985ba699e1300011210011220011208011110011120011108011c88889a413a4931229aab32314ad80bc018432d88d542ca04c9233e1d2e5121db9c13b4d63e159d4cf0a4000aa1000aa0400aa0800a98000a91000a90400a90800a89000a88400a88800a85000a850004844009c5dd5d08888ce1a4d90e4844404c820185a9dc608d4a4d16631aea6e1916b1146adee8d6512e2584a05001c4a4a09001c4a4a11001c4a4a21001c4a3222aac911944239199b1c388c48092838418a55caba290538cd465b5cb1a5392e1db260c9353db50084446668eb0ce50accccea2e0266100a8c24d2705960f0e8a255235172b6d28654336a914f2812111a1ba4ab5294b333328a8809982c0a309301d13e4c55bcc2a644a3891d33d93dd64c2dbcb04844666e90ad2a4e6ccca2a202e6100a8c24d4704781336f18a95128e255774e8c432cf173282aaac93a1334b2bb88915234a00dc030198e2c892abb03c54db621920d5cd3da412449bd3194b124c4e87314ead0b0aa2a8828c2e026604144a85389116a10c3344e763378b4ed698ee6d573917340999bb2112111ca145b32340880ba8302adb18d394990144e09dd254323cae1ca43d53dc4c34b0980004904004910004908004884004890004888004e400004451649589504888d15ceaa19e70901c2065041ed50daa62158ca5a140864d52e9ac6484c001588400748401548201584400744401544201572c31244466eaf0d264ecf088803440c0a6e9368a524e0632d8b157302ad57958e991627286f2826000224200224400224100222200222400222100239721233375a6567250075444013344962042908357068157ab692ab561789b5823a1bca98a9214800054080054200054100053000052080052200052100051080051200051100050880050a00050900078a399a1122cb41aadc23009103809c09d3492be5adc22899323cc3563239c2b44d24d3c50a4000aa1000aa0400aa0800a98000a91000a90400a90800a89000a88400a88800a85000a850004844009c592c8d255195e9cad4cc5c054c182a5e2e85a6d2ea2d159ea484d158a1df208b0514ca62384c0800ec04022452814007812011229412003c11008914a11001e1080448a510800f104022452520800f2040224501999980003b2e2e44abb0111110a30d6110b9d80984141cd43b24ada3b5c2cd4d2a3db42a4b53c5651030b064444888cae682eae02440ae0ed1752499095632d06e634d8b7330b6f4c6d3426869124205426000054393b4cc507547231ac7871620680b79a9ca593468b2438a1653614b12a9538cb9601ddc0019490d50d9c640629a6cdd708415c508ca629159916e4ca16ad90c820d28a18540800f40402244a626488891154d94d1090055c1905ea70a248124119c72168ec5a28d64e16c59eae5cce9a482855222874345387012043713a5a96024804b7189653a847a13966b29a56c7596b8408ccccc88899162531a6968445c04a8254ea04c5c830192a6315ee31255aded951ea61c592e1eda704a41001c49111111999b2442aa43200323c8099aab080c90539ae6152cb5d423c520bb4da465bcdbd4a44bdce008a4a000086d306d8e1084246358f2d02a02a137752f0944d8a86b5164d086ea468ecf7120021aa800021b5bce318421c0915640b40abaa03c65cbb25a91d4d18a3129b4d23949abd0480a41001e408044890999991115243aa3c42000a4480b32a8503c991d13c5952d8e4b21b8a2de54e4c50a33b45ccdbce0086aa0000864f3368810862d234e44d02a150128372ac8f1674f674c50a64eb38d668f0720202222200043784974911118ba765645a87315a20cb01252996487a3b693b84caa76180c63b948c39e00444440010dcd6e6150e18980aa329d4a44c42e08661d0da56da4d51ee99d1601a90e1ee4006466684385774356b7222aa533b024913812aa63090ca607c187459b975b86c18c95b3a4b2c4c17a0130005621001d21005520805611001d110055108055ca331333222256b444468ab27777091014208567a033957248c48159c6bab3615ca9c87a9ba961bcc87a2180805681001d410054c8193380001934ccdb29020b253c1620bc03a04954891d3db29a90b43d9b58ac2c9dc29c60980008908008910008904008888008890008884008e40444440001952e16d1b0c0cccede189d0aa0f0ca8540842f065e9a611725d61a92dad15e629d24e32e905080055020055040054c0005488005482005484005448005442005444005428005428002422004d2922aaa4444668894ca6c4e3000324086d0c0a996e48ca6e331596b562ceb1316e27279572f571342814007812011229412003c11008914a11001e1080448a510800f1040224488889111b0e1add1155565c4dc80600d9015c8aa7142d2866e1b0c4daa6e1dae0c5ea70612a5d72782222244468337844555911901803640651212350b43b86c79aac6798b359ba7871a4b875a92044444d210d121dd0d30888815c08a01a484451c29d68dee1a6158e6eb31964eae2d64e99248223229558a9333441451651601307740247292b30855198b6ac1cba8496963c8a689a5bac4941dc8c566ad66222150999a4ec0a902f18619f1c21c26516eb0c4c9146af2cca5505ce89061a504c0015884007484015482015844007444015442015722222264ceaef074d068844a408e0eac12843622f512d67290b5904a734e6a856d5672d150b282600022420022440022410022220022240022210023911111457b75ba35c9222634602508890a261728b119374ca9564657b3caba78954332646a49414200154080154100153000152200152080152100151200151080151100150a00150a0009088013490999aa90aa5d64d430032c00cbcd01a19ae128b493da1ba40b5191230c3db22cc5b9450940a00389494120038949422003894944200389492904007126666644508aaab530c4a22e00304128c206628e4b18b5378c94f0d891734f72f8474e2d712eb3014431112a9a21bc282bb80c021b88bc15831244b2a65489b5a5cb9c1ad493dcd32e1b646070b106652a884f0a4132ae028086e2d90740c6905142b74cf8544b632cf8a696e324ad372012899112c2224299802880932203404e0d3921dbc34ae5c399d8bab54cdbe293d4b1d4c6000000444a88c3822229270e6452d50a2602e58e0ec6a9517356926cb162125506b748d692045442d91221999bba024bb09080981aa0a80c43511bd5a414d35ae633cdd164ac363cd232d94b044444666aa888b134c93080e2a026612c248048ce69974b396e314d1742d38f36718eb75190b3001a220001e111121b011b0c3bace2d8b5493a10a8142dbd49c3a0b35e489c526031c453e0dd4b06cc6c87548a68acaaa222732028e17044a2d23920d4146f6589306330a8d74ae70f8549157281b111199b2aa4bdd4c2c088a33009c03d89409313183d04a6354a95bcaa5c6539b25a4e52be2cc088eee8710874f2aaab2c2756030406a44a0f6c0d4af9077522e4d482d279683186f708d3792826000124100124400124200122100122400122200139502224666b311104caa00ac8880266840e408230f470b1558ad256eb36ec975926d2cf5784b72c41100928100111788822256354354620152036131987c8027604475b139a469a576ab428a8943c982130005621001d21005520805611001d110055108055ca520800e24ccccc88955d2a9da200065940689119c820cc164aa2d520729e59c652daa2470f1856de2e65050801550201522510c444ea6886f0a14028086e26350540c49116caf227496b2f0cb924f34cb66d708502003a8200a9126662227843543870a0150547328a66a062989b317b9485794a13b81c561b739c2841300011210011220011208011110011120011108011c92aaa9112241d5c3a20238b33300901d244032a8ca952625638dc49dc89e3d41c963ab3cdce34c0a04002a10002a08002980002904002910002908002884002890002888002844002850002848003a4955d488a4d110de1420400519224ce2948018921ed9e6c4e905b29e146e49ec5e54ea32385080055020055040054c0005488005482005484005448005442005444005428005428002422004d2a655cc88a1511114ea8055c05010c9882a6259c92b20e85b16dee1458de6df0e5f0614e0a406354222637474635012208714089a9324b7146b38957a316589859295c1634a8801302003894940a0038949412003894942200389494420038949482003894444c466668aea88b34d14e702b100032604314e58816694472ce2e8b2d154cb630f89658d372caf59174c142c21111199d59a4aa91888880ab024b8b450c3902901b5cd3a2e242de4b3dbc625651db4a614d066664444aaa8b6a8d0e4ac8c032408c2c27461452c6518af15829738f36916990e712b6f50eb301999911132aaa2c3a459233a00a901b0a099d48155d9382c4b28ba555bc3264e54c1bc2b4cde4c066666b154a448884b6eaee3114c02809024e107394806e652ea556d98d1432b7726d88c36af2d2f3c111111999b2daa52bcbb51a422032b00b98408a4b11059a651e16450acba332bc5ccdc313e3dad4d425209482003894444425552373967263a7591118a0135081616a448059c45b09c927b38a7b328ac67b942a69738c2a000444000115e56e2070210c8eca98d5e08429019ca6c659d24e16a15852dec724e115d926402333222275954576472b45017803631b8328920764a0c4a159687915ba4769ab465b9a9b9008444d15dd16c889d14daa666649de006820d924204421caaca5a9712acda0ed531a9c6d70c996f0eca90355354b36664378a4586222879aab023014112095a2ab6906856cb873491c927434c5738b7a685abca21288400712e44456e6ccca8c76cb46b42b272c02808e24a124ed2f180596d51662af3183748a7134992d6719514011111299ab4a221cac34d431a80a0238b8d031151a605c94e329c4bdab3dc5599240acb53c2cb00000022264f14f79916a65374a983504c8a920ea27820a12ec693055125476ece116ce470c52c00000192193dc338be30888e5bc1c4ab2541d0a90448a4e48604a61a93b51d13ac232b8315b0d9c50d10980004904004910004908004884004890004888004e4cc4cd5dd16a488915ae91e1620a6406c09d9a024ce421caead2a8551da2d06164c6728cb2e85159e2884c0015884007484015482015844007444015442015724444466668a8a88b94cf12682220b0c02e610242cc564166906f49350b8d6f12b8f4d7358d8f6b355294c260002242002244002241002222002224002221002392226233335474587546a738818075016302148a0228b93873a9cab5714961745968ac75a2b96bcb9ca2204802d3000052080052200052100051080051200051100050880050a0005090006c99899a3baa49112da34b2ba4414c80a81351c049d18439333ddd8a2bd4620b44d0ca5996538aa345d0098000a91000a90400a90800a89000a88400a88800a85000a85000484400944888891511d4ccd52d9ee00468da5980540e448598908290ef022ee326995e2d525eb2165deb062e5f2904a05001c4a4a09001c4a4a11001c488893bc4ae22d4153b3333042445d95c809985ba340d88633e353a952449e654a91da0c654949d2b929254048450b26ca908aaccceb2e90e026068204d256d6a04b52390694f6ea82c7144f78e2d5317532c0000361992192dad39540888dccbc9c2148b1084823863aba2c9dc5355e132c218d845a9d32b14d0f62a56866e888cb4d728d022202606e405302366e0c958ca4f0952f9744d2b894b07192ab392c26000124100124400124200122100122400122200139111256633348a82545443660180325024611473c6ab69c54ba78ab7849c87293a7895b29692130005621001d21005520805611001d110055108055cd9ca32d11129a9a2c40a8b39b0090118ba035e4d9282c63e351cc24c298a33d36154e5c3a43cb0980008908008910008904008888008890008884008e5ddc95110e51499555458d0c05c0d8609a1eac31416d24e9049a072ea5a0b2629cf252c9b2484c0001482001488001484001442001448001444001422001428001424001a24244ce666aaeec4c8b2010e02686ad04a056146cc4a094d02f36f433698f450632f09572b24260002a44002a41002a42002a24002a21002a22002a14002a14001211002516384b722263775369952711101602350891841a28097b38c6a754ca7354861b3ab596c4a4994124924924924988891115cd94e166a9e222041ddd40510184e1c8ac311aa8a2e9a94c66f32d49265ced88c561e6e5a8822224445936537565618988014407137682b840297099a531b68a65c42b82ac331569a7a392088895d14cccdd961982220dd8405425d05204882dcd881f2b166a1ad961268c66ca516f29a0e602114365362227b3475093698a880120845719813b9027a0bca5a37649b6a45469c287b3a5649b9a0888959164ce5d569d0221cd45840640cd04a04942d8e281725195f2a6eda5d0ab2ddee592322e6847224445536536522249760a7a0158061339a2a8c40224bc519c36b8ab619746b7a93157c89498199895260ce9d6551dde20668404c0c9049e1a99c0ec31d6d669ed12e689ae0958c696124a725845453a46634b663576111779459013025272175b1b086086a68c9b43a21854ca594398ca73bac9a008891158d629d9d5ed65c445aa40510ce60ac4a81901c09f1a2d698f24ef150b061e69ae15f22686662445835a89857a18777193014407132a763ba40765b09195a832b9865425829c6b9a372c961300019220019208019210019120019108019110019c90b92aab4199c23bbb0343cac809819321049256429b865b48dc522c15b4d40a498ba5b54d2cb0980004904004910004908004884004890004888004e5088958d5d11195c88da566005c052018c4e5caac25908b0ac615a5e8e722add6a132144e6ada604c001548801548401548201544801544401544201572ce44888b46ca74b444e9102132a03480c26f124d2168c4519458e634cb74b08f792662b0f336734260002242002244002241002222002224002221002395555822463447736770b1642201809c133c25520a247077b198ab36498a6b5a68b43a61979496130000d20800d22000d21000d10800d12000d11000d0880090a000d09000e880e0911500059bc2a195c84253499344bacb0bd8b104403d21dcbd21d290dc0209d2e09a22e4b098000290400291000290800288400289000288800284400285000284800345888a5115cd94e16689d22041dd40690184ca1c9ac2118aca33114c65aad6925f2e8cc561e6e4e684c0005488005482005484005448005442005444005428005428002422004a24666b48a444eab2ef610e4a2c20320d0827026861944f60b94caf92978d07292304e934d9705302504007502011229302003b0100891502800f024022452824007822011229422003c21008914a21001e2080448a520800f20402245198999acb4a912222133abbadb3800cc8313c459e04a251190bae35cd5a8b3d1c50b3ae459528c5a545204eeae64444888d16848222202b206f42c2f9240408730cb5977930c6b4d0b6792f1496ac7852c12aaa9111199a31d3191bbb80b38228bc02a495a9481c48d325e5e530c24d343e2d49de42414b0544446666e8f0ac8ac6aa8a02c604e2b205007166f4e4352d698f08a352d362d8950c93116b2c11111122223aca9dca9bba41c4052d080ba01c343561620123de1c8ad343c8a9e3db2cc5e50dcad3531d30a41001e4080448911111222a4ba9999b2a5258889c00c81c528840932181515d2c35be4e33ac4dd3daa644b34dbd3a500ca8c16936a8666738f2ea8427052a03504c5276d98f0eb22094c2972ea086f00c2f50149202510800e2554554e5e25d8889991925119c5c04808d8d29e5540815b1a866310ee31c4ead5f1260ae28726cd278111111333545455466a57634202b7086a979301351560582a4b9c6a48b7c42b38926a479895960444444dcd91116915dae0a5140a829659ec2604e805852099172dc99d6e0e4d5cb224ae30d258222222a57a9433374598111a66597b013037641061227302a8b9ca74b857a54c8b9b845a96c691cc85a4221001d21005520805611001d1100551080558a22222283635464544656cc5a741101630873c9102b0342624935ac87b8ba569c75681b97195abb74a0088888cccdd1155520d2180541491c6c1c880d4d2922c67299e69a05ef065aa2f1da68da3848400448800448200444400444800444200462444444ea72eac88892eb742b6907002e0870d610c5812858542af2d47674a32cf122cae759143996744244002a41002a42002a24002a21002a22002a14002a140012110024922222254553493334c47511106ac701350678186122053b24aab396c879a4c865bc6b1a9497b8a784a21281400712928240071292844007129288400712929040071252444aad0926668e88eee8c0a030c0a82eb4580a744970797234c42c8f517250b7352c2f907733441112222a9c29baa2b980c203930d0130245d4e2cdb98d341cc39313aca198acb45b1c5044444a8a69074872ae68e032a10ec2e0580ac55773566830ed0286d6b55304c327590e91c21112223aa9ba9ba49a80bb01930c815c2515c859d0acb43b4a98dd4539ca142e3542450444448ac906666c888112c6aaaa02806f22f6b040a640951348c2f16d4379392d4e42d57138eb342222232c9a911129aa845441288880981350a40ba381482e5d464bb59b4a9de53b464dcd61bbc2ce124444a934866668a8810a86cc2c03206a42f0ce41264099778b02f34308b2d4f58b0e4d750f4934292913c3b199a22253d2330c4a80981ca0953396018125a463d0cdad343c9cd952c2c0b5bdcd4c0626676b492444a8b31110a28e6d602404b0d30f4780406b487362ed58c2a94f7308e575228cecb381292ab132191bb3bd34b888c1a841008bc250a298181bde4535e4a14da352e3ad25949c14bcb4c0904004910004908004884004890004888004c4888894d9cd1110ccc221905dc04c115c561e0b02500eae71c696da8da2e4a569b2da862695a5888400748401548201584400744401544201562aaaaae4488666652812e3350c802606e8cb358a4046056902f7538cd432f17831659482d10ed30242002244002241002222002224002221002316111177735526358808354444096044a2284917076081aab35986293526cabba5137938bb729612080052200052100051080051200051100050880050a00050900064c1111242a1999aa220229b0b300c01d10c83493e4190238ba2cb542b50dbd62bc95abe4c4da4b091000a90400a90800a89000a88400a88800a85000a85000484400924ccccd161148889515429a09444405009a84ec5ce4309c15ea125daf1a552dea1b2632292e6616684c0800ec040224540a003c09008914a09001e0880448a508800f084022452884007882011220000004444eca8b1622222386747264550d226612e58812d8e914b708cf6b956eb470c8a8d96f0294020000001111547b8451333372a9251a8c383260719909245b768ab74a2856a7436b465ba78c3960ccccc8889211d94915405c80e118564c0b0e92d85f2a266e18529c6965edd2d5a16181111113333548659b222220654073309c2a2671830c189ab67485b8456a9c47ac59b678b49a29804444450c90dde680000b14d2595daa2ce01486581864e5215ee928f225c89d026ec95e922ca58111111432432a78000022b84c6536a8b49052176061957438a9b4c39578aa92bc83775028c296221001d21005520805611001d1100551080558d08888c1ca39baaaad391101b3015a360bc1030a8528b9d45ce23241cbde51c9535ca41bd2e44c0908008910008904008888008890008884008c400000088899515218444464d2a4c8aa2f144dc1a49824d195ea2e19531eead528e19dc5322c66048800548200548400544800544200544400542800542800242200492022222cccc8ae6ea044412880510ee2c65482d8ce32b9727508f2a7517851728b46b973949282502800e252504800e252508800e25c4449dde60f2a81999911124ac7004c0ca594105e1ea968a24e972eea314a4c6e189e5232d49527036686332b444455178a690135770912506c34b40ab2187c95ba3486725839a81629248a0444450c90d99c0000e69d29661618126c08595945ded0e68a11ce6e28804ea8a0dedaca382222277593040491114a7618867593b01237626b4a8309b5a490b853547a021593a7c8a120800922000921000910800912000911000988000011122b5250888dcdc39914b38c30b8229503d5a49b2c2298c49a2e0541adca36446110800e90802a90402b08800e88802a88402ac458444ccd11d650d25e40888098c1e28ae48440ee922d9d687325d69a2e1a45612f19712384840044880044820044440044480044420046244444a66b2888812ace62602808d0a300656e68534eac373038d0b56f924cf4f75314718241000a44000a42000a21000a24000a22000a11000a14000a12000c92222244453bb905671880140375613082274bb9a8519376a756899476a2c691a58ab8812200152080152100151200151080151100150a00150a000908801249111122a38cac5a38b019981cb02b8993192824655d3c8b2c430a5ad4d26354dc0bc3d460981001c4a502800e252504800e252508800e252510800e252904007129272222333354b4594a6ac14a01530721a682703739c2c1854967a9b4a15866b5829b864959b69610888d54e5d1114e404c194984209415092929e8c65962ae4c61da5cea0a61ee1d2102122444473765a551550144085305622472aa73c861ab987156293ba9682697bc3b838a088888cccd111d60e445d4068c1d05060b00f0a52319d66aee695db209daa159606e6da2382222444433353b343656017405861612b04724ac389ac15b7a79652952a78a937b88938c08888cccdd15151cea91405cc0a186a49a4c08e81e1452db26c52255db145e621295a563055555222237a439737266860041013844a696c05729527b0a914bc831736bc8a1b95cb138a9269a1554564888d110dd0e41ddc4088d8052196ea5e09409d426931a506a0e068f1ae721dac58f2af0a7092222333354545745636616084501a30921b6782037c3b257ba4189c1845967a9c4a2786cabc59a0d5858ccca6d1162622041466a8051d1408a281a8d0f2d824496dda9e6168f2c55d2de618b28a603222233386544468988110659a5b01474a0121702b3432bc0ac96157b5b68c7a956c37c9865ba39c0d4598ccca2d116626464146ea0051d0c08a5c1b0d0ead82e0945da9ee2698962d95d2a17328a6048200248800248400244200244800244400262000004aa24d0d182488483467270b572ee866194b8d21374428cae4c8702d05614a24ce8f632c442003a4200aa4100ac22003a2200aa2100ab182222333365654a5767771705460133082127a02ab3897c68bc5194a1c54b68997c49465abb949a12100112200112080111100111200111080118888889999aa2c2aa59a9110438121855b49450b01a9e0ae3d44b25bca5c5365cd20bb123bcacb090400291000290800288400289000288800284400285000284800324844688888e110da6c265421a004d5119de7204409082eed4da1f2a9a6e0d20d69a9724dde8a584880054820054840054480054420054440054280054280024220049244444a934a86668f2e282710b003206f0c42104cf26057956a8f8d2b4832cf103756d294b74b30249249333119ce4544d63a223a2a8aa8cd4111009985ba0a2b5118315840ce52dc3ce5c233db64ac53949a92520000117584648c4c4222d2af2907632b8420ee618e78c72490b5084d60b609428d502b718244003241003242003224003221003222003312222663554449507774650180465313762b06409959a17b82837baa819241359a89768a120800922000921000910800912000911000989111199a42ccb21b230c4400c983a0abb41651815045d238ab4dc3114d3daa8a35e3e2c6091002a90802a90402a89002a88802a88402ac588891115cd95e952644221405d01884ca609811a6f1eb2dc4d96e9650aae0cc565e224e384840044880044820044440044480044420046244447334a8aa8cf51008c02a610c2870058f2a53743368a6ed2c31444af5682e96d1314241001a44001a42001a21001a24001a22001a11001214001a12001c90000669122246364a11117899c4583b41007622b771543a986a4055123a0a836952518a12080052200052100051080051200051100050880050a0005090006491112222c9c4b42a2b083bb80c203289933960251a64cd2b09dc43b4dc1b9550cc5abdb47091000a90400a90800a89000a88400a88800a85000a8500048440092488892d50ce5d1021cd05840640cd944a04b02ce81256d1e69b2d95ca28625da696321230 []
private def s6 : State := ⟨[2082,1344,800,6145,225,31],(readVec13 [0x9014602221108882440a121088842420a0a1048822410a0610288123201820c086022a01480a1050428113009104842411120888,0x301180492048824212088604282120a40510284141094049024412106403101840c15202841410a0450128052809204842411204,0x3401840c10604]),(selectMasks 0x1fcfe943fffdfe5f0380 initialPairs)⟩
private def t6 := readTree 485 0x88800e884022450034a0800e2524c0800e252502800e252504800e252508800e2528840071292520800e2524950200389444044222283635337588667261032154b71948a12364289650879bacca3508977509ba09ab76a65a00044465d9600000dd96ce109691cacc905869c2c32522988de6161d4c5a6996ccd9662b202483336345547222254786a701602341ba935b802c30c277a4196589184ba6c79a54681799b8920ccccd11149c9489d6a99e005101846240c8290accab26254699edac965e295a26dece129965021222333374945a6a295515501330a17560245382c80b9874cab68715629469b4a8b869c7a95980cccccca489111555619095845c060819d06c0cc30968d51a6861f2eea5f18a2a26db25e052b196705555522223974968364832434401a208614105c7b2a852809b73ca496367c458739ba9a61378799c0d1111d6a8958c8d89de5a9884405c220d440532f28d01191a14a45eacd94aa6dee27271c9966167044144555572223328767a5a71a01250316a904b0853a359429a7236b8c41a9786867bc982943b89c088888ad526d50cccd9195c5dde6125404c0e159f2689c0c098a852e2b1e705526a1a9062f2d9466a1d2982222224444586333a7655c6435638881801a40787398b29043b2350ab6571ca918659c1697cbc1a96b7c3aa12904007124444446666b4a8a88cb6f0c6e3589002c0902ae1065746980564a2f6d5139374aed89912f4cc32f34748111111999bcaaa52cb341da280c1820b8db394d98411c86248ad343acdba152c23b4355d5a4a0444446666eb4a92b4cc8768a0306084e36ce55661047418922b4d0f22b168ed4e910d3736b28191999b3312c4baca3c462222408dbc80b30391248819a32dd1c056514bc29c2a0b5ac3d5cc8dd613d253094420038923343357b57922296456496576911101b0845361183aa0290392c4c5ab6788976c4ba942bcb578aa72a40444444cce1655255de5e9111d4808cc1d1a108ac60c2c59c2aa6149eda95932e60f2da56a1e9a68611184656252333529787b7b952013034541bcab1063206982ca7548b96852974aac83879a9469a0cccccd550991e09d26e624a528446dc05541d9a6040ced4a68f02ad09eb1a1e99320ae1269706ca1d9298822012442002448002444002428888888cccd6191132155ed8d1592446e4060c1e9d24408a54d2c942aad631da46196b319e26ec721a9e92a85400025200025080025040026400026080026040027252c44488a8eca6670a8af602a066c4340f44128798a8f136d456c2af16a9512c3136f18920422003a2200aa2100a994a21001c4a4a41001c4a44144455558229338268772523130185069a370c4c605373b42b1896c2a94168acb67bc7a81299a3a00c4ccc8889d2e15d0e95454048824525580dd4a0e82eade2531a1c558e5259e1a12e9ead6400111100004577647b519084323b2a645982517280ab0c196347859a75314c736ba3b948680940ccccc8889d69521519e8ad1406080d5c6da4ce6c828a83128565a1e85521e5a9a12131a5ee50222222333375a54895c784885a1013304567861b2a302c0c4915a687975a14b6a8b9cb769a9649a1500059480059420059410059900059820059810059c9115092a222b41999a4ab400a01b93084bc15821d5e1dc0aa3b54ab4bc5654c10b4c2bdac80a8002aa4002b40800ea0802ac8002b20800ec0802ae4888889151195ccce5515d80500cc5a241d88210d894aaad871e2469526de1e2ac6e6a2964044400444800444200432a21001c4a4a41001c4aaaaaa91111a1a4bcc1ba4611888800d9044a0b80aab194d15c9d34e5a43e521bc35c53de3350e431d10666664444f2aa94b2d14568a0304082e36c0672e5785218942b2d0eb2f0874b096d0cb54e9281999991113ad2a3ad32395a280b9022c8db419d59041506250acb43c0acda3b54a1c30bcdd4a0444444a750ad48888eb32b22710028086acf210c5908585672a34cf162cb874e3536799432f67342a00042900042840042820043200043040043020043922a122544456633334556901303726109862b043aa5469154768a8a97c2a178b98b597c490204802d1080051200051100050880050a0005090005ca22222244445633357bb56a745630aa1a9018409573aa6290b43c23b8b157869cc981a61698cac15b787c3aa1900005820005810005500005480005420005410005c99bc89a22a3291112da2cb00901499884351d0215bb2e5b63cc0bdacc5aa453c50bb1dc248089000a88400a88800a85000a850004844008c52884007129199999ab2ac2111122b3bb2008894a480a8130b8ccc1985292503635c253e4dba2e3455645e5d44bbdcd30666c688884aa44aeed0f64a02e80ca63700721484e86f9524a2d0f82b370d42d934725305242a8aaab3b9221999b92234cc39400981b0da4844ad3985a25133dc4e640935ad564b095be54314d0c8000ac1000ac0800aa8000aa4000aa1000aa0800ae544ce0d55559088891910e404808d9c41ea4d014a8d5126186cdeae99e266e29a1f26ef124064000ea0400760400e54000e52000e90400750400e72667066a8aac844448b0cec02405486212e2760a5526b750c96f9316952cf83134ed1752b202502800e252504800e25224b22759933c84b7a28666665551554b1942017034c065a294360678cb178a9c31854729aa8b72931c8baa65b004444d5d911095e4d9e626d995a29c05010940a5a0452c328f21d6ce4aa8dd49a2d9ed2ea5d4c8e678111116b25552773a696384444a308505a9027481154017c9bc62a39732c986ab82ab63437ba629a1108009120009110008c88888b8191a213b35bb55100000e1cabd4594a5028c8a584b65c29231bb01ad12dbc61c131bd2404f108800e88802a88402a658598d6ac9128954e60a0891ddd45840681108249e58551d94f2314a8ee58e866f22e31ee6b20dcee8044400444800444200432e8228a6b36566a68e71470cccca2202e04d2090d822b79672b50f36984546b0f397854e93470d153c221000a24000a22000a11000a14000a12000b1444349522227773ab5c57111114a8062024303716494270971cb68a3595891ba65a98b8a365bb5c9e11200151080151100150a00150a00090880118a22125acbc119c12d5c2b89888a13303500a384b8b2324e059d463512bdd92bc54e641d6491da9acd009249249249249233333849a4222b44748770666624015022916183b06527c049c7cb9185a365a98847ca5a95cb87a4a02088911154cd5d95c9915cc06101c586c0b0290eca5d96e61cca69492e9da6e0c565a2a4e4022a2248495333579a9575781013037264712c604390a925b8951a6c7c23987b46a16b58b8494065804469c8892b0dd06a4d649482a2d4c18144a1c732a1e500dad285ecdd808d9e52122e408222444755335776274a35017402161a02b094372376c3a1596879a5248856ab998b6b939008888a95914cccd911262591545404c0dd85e560900c0932e31daea50aa26da946de2da462b1d2689367399744222b846458055524111017022a86515306924a04b4b18c573a75968b637c97b8a3ac99e119999ae2ca1114c252252b333038b80a281409b3e183a9311a546548da43b44e4a562dc3c8d595bcf04444888eaa66aeece946a02e8042c435250086ec6e16742b2d0f52912b156d07732cb14111112a29a3999a2423c2b9a0555500b304288bd5904a9de1214c618cbb5de144aca433e34d5c29cf0aaaa770d64448ccce8f2ec316a8024046286f12aac0520ad4d4290e5826f5136f46971499346d3427222268468357466634aa8361117014055912a1827c07a026cb5b64c3899b73b8a53493b84a9c69c0a8888ccd15919551dd85965004cc2c6629a40a8da6d9414632adc9048dded32261d65e12405455183274224886677c2933365490980a4361037550827758bca924c6b14a1bc579269368a1b129e14554de5e48891111a91e985996404809860d1a56d0098152314dc7226a5cead6a62dcee9e18d268448006442006444006326676692d14452488954c0eee4c23070028046a2ae38700e854092ad0e3786d2af77512c556b8d394f4422100122400122200119365552226843334795cc777940111a3801620a4127085ba923c3c5bcb643589a6849c76a88497b6ab9a41120055110055108054ca227225445633334856c8085c316671701403a512a69270b43c0b891854a697b849a267ab9c5b87ba9a2088889556110ccd1a5e94cc11806d42a05c4c1ca254f0aa531a925ee099295e45ada6e1e0e484440044480044420043246666eb8ea4444888d14095042226a6038130ecf02a6609856092952f0ad797390b4cb53962c956e544221001a24001a22001a11001214001a12001b1488888a6c6444466a70ec0ee462230802a053514e2e8816a512076c3378f8d2f4ac6b371794ad130740409006aa0006a90006a84006a82006a933333796a222244445a0012027616841530482b304b87915a573a68ba89755a69c648811080051200051100050880050a00050900058d94912da2b9999a2cab5202b344240cbc80981da893431483d9d582e3c2a0b54bc6353c9620c5623d65d3089000a88400a88800a85000a850004844008c5222222c1a91111c3ab3182b9555530a00c013289bd4a60541358350bae5c9c244be5b3dccd8c1acdbd10a8001ca4001ca1001ca0801c848cccd5114888915566414050221865c05ce8d0a4815a29505dacd92e9eea1ea5ade0a284c0800e25281400712928240071293a1411999d24bae5c13aaa8aab30b3558ca100b981202db1521b1cd8358d3c4960b22e145c4e5d3cc53e264ad8045044ca6888732b0e88222ef4ea72030c142042ee53358520972c6b15958b66ed11966c6b8914973c19199b9329532bd39a22250889180c44b282a08993201d385d44e3b2b3929d44cd3c5e65895a34d088400489000488800465554958e09aa22d9ddc00445291660058d14a481d1616de81f2f1a268ca2858d2a2d1e4c9ab265ee7884400744401544201532909110c8cdc9d62e1d8444454dd08c26281441859d128ecc41f2e54a298e8a55e12b16262db095b2782182254445377568266613501440859276a3204a3c97a157984b871562938b3a96baba38e1110011120011108010c800001922193b1943388888e1c492cab2541dd8ab82ca00484d21b143da391db4543ad13350bc0e4f0884002890002888002844002850002848002c400000d148dec721ef04444899c10e5ad690a6858820172432570e91ee1505acd9ce12dca0e961067844800544200544400542800542800242200462800000c950c933231ec444488c81925ac6b0a6858820172416560d1a9ecd4991ee1ee05d216ce1ce7852000e90400750400e3246e448888a6cacc64c2602880f004ad30568f44caf6358731346a24ed4eb7032772d102492523338eb8f776e9264c6cc06aa842224444602f1558c8cb22560057207194e8cb58d3070e35288ae71904b542210012240012220011911142223663676328368c75a45019204805b8c11a2626094b3978a5894776354a57bc394ab941120055110055108054cb3dba2454ca2ad4800011109b20b4c13e1ac010b8a502ad1c34abe5b205b99814a5e4c1e55ca0888008890008884008645151dd5a21eaa19c06259915404c8d0408819151ed6a9a6c62890f1e0ee6e0e7156e5a71e4844200344800344400342200242800342400362aaea86752d054f2cc28882aaa0266082044c8ab078ea56c93747570ed335056e30ed3534524221000a24000a22000a11000a14000a12000b152224834856ab2ba6663884851701a3069012682759c926abc45123778b448a7c5c314ab7969611200151080151100150a00150a000908801189cb35d41c3dd91caa8a220bb50809a8240112a353d24ade309c15d3c3d9b4ce318bd4c12164a0981001c4a4a05001c4a4a09001c4a4a11001c4a510800e2524a41001c4a48848888ccce91dd521ee0005004cd544022889a8d72e696c5a5d0a1d26af1b1d25a1dad22671a602155522268333354701303419408520623965b97a18546ba8764c9a852196a7874b86086a1c889964cccd21404c0c85102e88188e69e65585d2287165a1ed6e1d91ad65d6a20333235552777a47111110655032101633951787bc896a4228a694cb69b8a492487547b8c08cc4c88891116da0cc029c4049d5582020e524a8ecd18696e1e6d85e695f2ea30651a252a48213332222a4685c49600148016755809073b3a284c2a5c1b3769714695a86b43a841679a29208cccc888991d15529c0191c05614e42420ecd89730aab1ac51d61d06ada45da12c59e25ca4800000022226574a6711111ca8b9322a849913c0c2140975643b8a365ab87487365b54bc7685198000000044451da156dd84888a61d24ec6a130c9582485594268d22dd959c922dd8f2e90ed69e28a70555555222234347764826666081b0142081376c053927ac538b1ac4979a4138bca8bc4996ba7969c04888884451da1ea180001952de568ea130c150a406484a6cd1961e99ec106195cedceb1ae00660811112773b5954854904546668a90133627024a6116780c708cb9253aa95bc4289a84b379a52cb9c0a1488911215e599e31844ccd8805c0d951440ca8d19c131aa2c6548a55f22ea6f2a1e865e692604420024480024440023292555555311136744468970822241360290446872b1550a14b8ca739c86bc6239ab73ca9c96a73a719e0888488cccd1dd5955999a05c04cc22515194080d6de46e31e9329ae24a072eaa5c6f32564011111133336465586993992544028085b36790410a359162a94b874c2baa7285cb26a7c573940848888cccde1511122cd998064050c2855d5ac0a98d26d0b1c6a2e661ad722a5f165f1b21a5084400744401544201532944200389480444440000ca1eecb16014c96a191b129c8dd52865042f06614dda4ada4b1d62a14f2d88e25e4270043550000437b7a3c608438172ac462181595208cb9694b537aab3714957a9627636908c0044444ccce12114a0888919c24cd992d4495828c82326d299d661172e9e71e9ea5611e8a402122223333955444659388801601430715978a02b834525ac91672b9b8ac667ca546b9a7989400444440000ca1dc8f3014caa591ad29d71e15285041f06668d5a0ada0acd66a0a718ed5e025044400444800444200432a21001c4a466266644450ca8888f165332e0c2028414cb136078b249669430caf9778c2714eeb35798e2d5133802192800021bccbc3204218938d64c4b40ad8984a54a925c51b121d3b5abaa5939db604600000002222a8ef6d46666f71242350868a6521234124caf69154a9650ed0e4cb6cae7087201091111999caaa223b49c4400b00d1830aa3c2012d9a492d948ab53e34c5d4bb565d3c65c24a0884002890002888002844002850002848002c4555555044518cce5adc1260c8894600980cd2dc1c945604eeb2f12a59e249b29259f22a291e5ae2a804480054420054440054280054280024220046294420038942222226667092b2cf08164408ec0466ce50a5282214737394d658eb0f88b516d57890ad294f4b341091111999b2a23a3bb8c3009984c2a2ba0101a5c1630d44dc8ac5b564bd355b0e454a460a1000aa0800a4504444c8889591118d495c0058811d4e2a3042492d2e69618eded9e8e66a1adda560e523090400750400e226666664444aa8888ec42e002840e2acb38071449669922d4f1756e30d3912aed1354f3182502800e252504800e253d21132c9b32d3d888888000012a311142546398c0814930c182a3dd1cb262d3c9dbca62d31cdad5e05212422b44c6668d748d090220260684c0570226e0b0f752a8588a4f4d132d4a8ef70b8b318221001224001222001193aaaa39b288824344440111077013582647241a7084608536b29ab9716c529c3796b35c5c994211001d110055108054c911111c324a1da9a1a240bc30b300c83bc602a413521148d1b4dc2b8c4e29d353dd8ad1cada4b08880088900088840086594d569e329de1888888000050c4e66d94520815c5c9450e9a15ecede1aa518ee522502c0aa5044200144800144400142200142800142400162eeeef346666d4a8a208a2e820270092c44c0ef2790683356c4b17348ab4508c318b7396520224002a21002a22002a14002a140012110023188888a9333366654105418541013704962260889367357a9b42c4192abc5ca7417bc59bc2921249249233a3366658955827844444071112295201660734241390b6573accab719858b4a63b8ac72592a8b7cba41c8848ccea115d1915122456804cc085a4900b00dd9db172a1d2e6acd6e2569eac6255ae6403663643aa4534565552223960247098a115269b90a80a37b1c49878b5432934a7b6818c19011d1dcd220e12955558451c062410d48945de5816c212c5a8e48e1ad2a6c9e9aac4e68a304480064420064440063266ccc644f06888cd20022b52ea70028486e0a414c6b048cd72f0369836f1371346af5712b39530221001224001222001194c62226a86acccc30e1070804560a052934704f042c174d837886ea352b5194b928f6924e6f573010911199a22aaac4800cab40099ac083120313a1add25e0cbc51254bc4bd5b3db4c5345089002a88802a88402a651999991343aa2abbb055a28914d980b02cd38c011e4c12bd3de40a54b1a45b2cb623a40b56494c044444666b08928cc10ae2602808eb02d2064f468d7158a316f256eb34f528cb152c71022200222400222100219481d9180032c888916015546a60464cea9d6196588580a1c6e5e990e12c15db260d2cd25cb2e502222233355448465056937014046951810329b347a5896a7b2b86977618a47ab58c388115888ccd5911119621611c40681dc8c5a404ac0d28eca15c5aa68a331a5d6aa2d66ce2844200344800344400342200242800342400362aaaaa66e88848d4e6820ccd2a20346130e450cab386158c3356d163912ee857583504e772928221000a24000a22000a11000a14000a12000b14ccccc2a6934887766e445142b12048e03570640cd00e9799269582ea432b722a70b5887172b2c284005a8200591333332229544447721700142079563570398247b41a96b58c81b28516ab89a6a768411200151080151100150a00150a000908801189a222199a94cabb282b48e620a4009813db0906225d1cb3c8c2953cb539c2dbc654354adc5e4b0924924924924924444c4666692aa92b4ccee7030b00e0326050316e441470f6798e2e8b2d1492b64ccb493758c32956944199991112aaa2cab3b92a3300c1020b0b39985143d13e2dc4b21da449d3d5a4c48ad5c4d249066664444888a968aee48cac03040a6c2d4741650e64f88e3390b756a33470caf229750f2924132a1111199bcbcab314c8a80b402a51cbb3e190321601d8d3e2c240ca2bd28c35c0dd259490488884444b266b678cd0cc346ae025015628cee98414981913462ceb734ea926b50f82c71372b34000000888b3ac41e61a5899994a3b4958d412a9a304e0c5a0e049b13dd43a305badd32511e2bc51cf044444888866aa66b92d48622210b6c02e8112242c059686f05947350b8cf752cf6af14ccf2b5734740114911999a2aaa52a3341b0b3542c00a18490bb3c1481d611d828c22cb3d6524495ca3d6435e5bacf06aa6b486ccc870f6aac2230f294026049244212b974ca0b0acf22694990f2770e8654f6d1974f34391114b9b3222b1db21c40c49cb5380a02cb0940493d3c58162b52c98a3ddcd38a5ac1dd361a6544f0accc8aaa4766550515902715442d2036e14629120cc0a758b6b62e597128e6529950f32e496692b3c2122a9ba13cc23bbaa8088bb54c0099b31490c52e0642da8204e1351a5c3dd162ce31c58a455bcd089000c88400c88800c64cd554c88a61cee26aaa4004461116dc06490e1c81916d70a2ac1b16705d32190d4de5b29eeb25a98e884420024480024440023291d199a22229112bd2b143a3bbc00a8b0092058c9be09cb5205a5e15b2d19448ac355ace444b5393465105444466a6eea89306acc0c3086a0320890364d6e41468c118eb4d9372b042a6ed350a32f9672c115111999a2aaa4ac3343b0b02c009983909234813d1ce25ca8c22cb3d5bc665424dc35d63acb089002a88802a88402a64acccd111159889a54d591566404420880591ec5ee404c8210a4b29b2ae60d9cc6963329e1e171aaa2e9044400444800444200432466664444f4a888b4d8a0ef108b2746024090e2d17266124901795592a2d176d8f282b578c2f2b8d744221001a24001a22001a11001214001a12001b1422226454753338a5627885839692a10170364148092c0a432b2ab517968a75b6365b9781a5b7c9c8a211080051200051100050880050a00050900058a511134555482227483875666999480a0176239a260911065283c0aa847b35c7cb6c84ab7b9847a3b5a2204803204802c891149222a3a999aa534a389c00c81940b283415021c9655dd3a8b4c415b8aa3b4cb45d3a48089000a88400a88800a85000a850004844008c488889511160cce2d5e581aa8d116c4ac0600dd466a50ac310e9c221ad645eb09f258f1a2f0561a6dd290492491a2252b9b31c3c4d4cc4c911112ba52a2d00b0341884123ab4864de65d18c232293d98dc65398be5a92dd4089000c88400c88800c655e55108ccdd1a099998c45ddc0500e14809855e4e9a15262859ec6614e09d26aa5096e9ae4844200244800244400232cccd110452666a90b28a0294d3002ee042a64a0d6c48c67129438af7758c8f74b34330e85072c22400aa2200aa2100a99759578a389394aa466601155b70136051422615508a6a48897324cb913752ab637398b4b29941110011120011108010cc3aac192221b9433333208bbb809823a90130abca34329d4c192e5d8cc2a4139cd4d0ddcd490884006890006888006844004850006848006c55555dcd9a69deaad25804562405d1a0c80a856159cec1da244d2c7254d0aae264ded0b20a484420014480014440014220014280014240016266668c444d28ed942e4aaa875202c04a8210ea7664a1733536c2f08ac862d14f73099758f128224002a21002a22002a14002a1400121100231a721a6532592b799946652a11104703364089671a8c019c38a54b72b62785531a48259bb1894124924924444496906aaf34706e06e6ca883955540300aa8c2c854128b0415397258ecf12764370d8f9262f156d4822a2d9a331a544ad3088bbbc980c012a1390bacc832a855b0b21a5c39d54c1d91c4dd355bc900444894ca6f36caf2b3110c2202886722e53042c810158f8734a57568aa366ed50d8eb74d2433312a4499bd2cadbbbc40a508098193a093c35401d863ada5cd134c12b1cd5a0d2c2494b490ccc4894aa7152af322eeec602880f02652ecd2814b9615512a84764ed02b46571226e571c224003221003222003191b8811167222ca6540aaa506609709232c8493a681071260a845b81b6957247b3c553974bc7a981108009120009110008c800019a8e088aa1db4bccc091139a395c552cb04901ba18d8ba8d2844a1635b5a546429a4b230cd089002a88802a88402a65d555dde60cd2119481998c51656005c0cc490985702dcd82ae261e94aad23269a520528a4a6e60444004448004442004324d2c444f4666a8e8e0ef002804a02706a349502ca0c46e17956a530cc36927388af772d0af32c221001a24001a22001a11001214001a12001b12a225885a66695bc4a03310444061015377214234260986c8096783a9547287a5bc919b5a3b899a11080051200051100050880050a0005090005894c9ab2a1115aa22182505bb882880cc3be309d3c904292605e362c9d44b9422b558da31c1d5cc089000a88400a88800a85000a850004844008c44002aad044518d8d1d18488b32f1e6a154a4cdc82c2284e31ca52982d50085a596da0e52b14660 []
private def s5 : State := ⟨[2180,2082,1344,800,6145,225,31],(readVec13 [0xa0850228094029404902421208902480a3011108844412205090844420a0a1048822410a0610288123041810a405082821220908,0x3401840c10604301180492048824110c08504241480a2050425012409104841900c4060a901420]),(selectMasks 0x1fcbe943fffd765f0380 initialPairs)⟩
private def t5 := readTree 570 0x248400712941001c4a4c0800e25281400712928240071294220038949442003894929040071292221222333454644579a6873aa5a0173085a68024b034824c94b175968c6a51297bc8913619a576cbaa20d9d55125e4ccd8aa955404c210881255d810d6569662ad85f086de258a986d0e06e1eb0a40212223337498574a276616601330a4965028b36a260b41789ab5761a2854b97538584179ab4960844450888ccd5a9d8ca1a22005e4190e17046a482080ea196de53269d1ad55ec9a9268ed521660365163338a444a577650787101a0262979863b034840a54c58b17921a46bc6c5a39217958b2c980d1111d6c958c8d899da6d884404c221144051302cda5db1a14a45eaded4aa0e6af0eb1ca566166888785222379494337a32a3440182045141b8c962039730aba347c655679bac879a12665b8564980444445526918ccd1e698908a216200a40ede882184acc07059f292d5a5690a59e0f252d71e9a562d6882222826445c933345a567075783b9bb0140365171b72a04396052c9b5486ca9a687bc9a483a81279bc5a60888889111d694dd4e65b2e64e602d58405100e1e59a88811eef24b0e4569a1ead4c71e2b11b20569ae0ea02c2c1245465a333548678076773aaa90150386279a724043ac084b8b6517921c5468b9ba952316978b9a61154916121ecd1e0a0df198e044666c05180949846d66281d5a032b21c8ed29f04e5eca90ece55aa6b2904452554838a43872873a366811159901460752611b59290bc980a5a397c6bbc87a3427c2834bc1a7aca420880484a49110911199ab4a223e2c2b1c2c424b4b80d983d1424815139a64d860e2bc5b5438cab34e59a65a8b5542530424444666cae88cb4b346af0132036688ac541304e06904b8b2c2f1556e3308f4c7630d74f38b34110911199ab4a25b2ae2b1dabc4c80b184510da481141a39a8650ab465bbc0cab4bc223d35e5624e04424446668a8c88af0d06d0c0ae028614a42cf724406917929034b6d2eca2f3756f27130ed94b34290001284001282001304001302001244001242001390000002176597518854394aa67b43620172a50c091756285638918513922189768b28812844007129442003894444444666eb6a94ad6d95109100ac2026608f50d9245006965738942b2d0f62ad92f5702cf22b594e948191111199bad2a4aa3c244288809b023c94308109e1586250acb43bdaa6534d421b5bacd4d3cb0444504c66b8e8886aace16b08f402608cac363525406920a58f6a70d52f2d174f6693024f958b3430888a3ab12c191a92a505bd9c900a81a4e45d4d88831d02b4d33e5a4121a94c33c529e3dca414d0a4002ca1002ca0802cc1002cc0802c91002c90802ce4000000849a2995e1da5186a94a150c8240e5e70246095298cd9c85610dd06158dee220520015a0400750401590400760401588400748401572444444aa6ee8c86eec02ea090a72d02446a12560e32690ed494276d12934d4e3314910443424199e152aabb4b4c84888ad31bd23d200e02b110b9dc3881ac8644d4e3935a25135e43dd4e22a0c5d91d810240168440028500028480028522212225445c333455568cbbb735466aaa01803a92b0672a204389c56c1547689ba19761c84737891cb9a5aa088488991160ccd15319c160d9d80500d9486ada08810e64131c56ada264561eae269cdf22e6d66860800160400152000150800150400148800148400172a66266b288a8c444c8028e0a704c5747310167248f8c2b22f2d48f62b0c33148f58510214002a14001211002194a11001c4a510800e251111112a52a199a3dcdb656209c42c00c81bc30843112bd1d8164e0aa3cb52d20cb3c3d8d5b4a62dd4520644444a94a86668f7328310b00260d6f45210c4b86058ec2a8f758b4832cf11626e3294b7512c2c91312a2da199a3a2148589c4400a0193b2844513529d90263e5c89354a0b3c5642e0b3cd3dd4d0aa2aaac44886665089524e26d2c02806d150e0d4a404698a8962d39450b630f359362f58f30ed34304002b02002a90002a84002a82002a44002a42002b952122295663544643601670345238ba24290a7946c7a8135b5c1938b68a1796b84c588281001d81003948003a41001d41003a21001d210039ca0a2222a9319193b4c009281b43cbd4a0a2852c5e3510bca598b15c4bd39e43151c34409249249249222222645a3334b856cb885b83616660140395186722a90370cbca185496a7798a24b78493a451b79a5a40444451e19aa99ed24ccc888900dd40a560c8c450072c272a1a6d5edcf2055a1e919d2d64a525822222654333356648b08883677401507641187822093ab06ca7456892a48c5ab1593954b7ac939a044444edd9111629f2e222200149c08cd2965a018428d2472b02c9d6b1a61ec5309e5a49d58d6627082272545b333455562209593616701a036714969250832205cb1854a6978c79a46ac3ba7148cb89c0cce4d1d1488955162029209c59c0640a184e1ecd540a2c16ac5d32ae59a924df150689e699a1e680666653b35898835aaa7777819013422412a7a60b7065086b53c74949836c192c35b4195c8ba980c90d08c9d4d62a29d49560458ce406819225145d0c42700e329ec9699232dcede8a5a459eca2d6703364435735776795559711146801320842291c481807a970c46a89c2b6ab534b76a531b3cb9c9819989a160cccd5e9dd51cdd20451a9914066410849c419b124dcd42d62c72ae0aa728ded170aa16eb0e90490000042459111a335a49e618888cb3caa50b9b518a8014b960495adc1b53a3c5842a3935d32a4141d0044444aeb08886ead010b092c02e08c62434d4440e94187730a2ec75670f72eb486b30d132024400124200111066665444577745a83110143223152a1960b70607645b8139ba47b829a593a8549c788148004942004941004a08804e088049220049210049c833332a22a3bbaa00a19291b18c8b05383039245d10a9cd5a3e5c4ad4e4245bbf092488888aeb24446eb11006a65522d7202e04c630750988c050189378a632cf2eb496d6e42eb5730c73c111112b2ca221aacd01aa3b80c82398b09bb11402382dcd5a8c49b159d4c3c2a34dc45347091002e90802e45588895a25d2dda21044058c250cca4409d5668b02219055d6c9a106a5691e0d9e12184880164840162248444868eee712cd0862202e0ab22cb22c5640ec1990508b56730684f427472916d711424400aa4200a91066663593588835a51701b4234132a7260c706088bc95173424c95a69a874b1589a8612245552248333bb799923a38187ba5b01660b4143805b202393bc9ac4176855c4a279871626a87793a02110025220025210024ca99113d52aa224344080a84a1b1940b92102b0235409ab3d49c393db0acbc54a53c2091001090801044888890d229ccd19dd1c4404c16545a1c608902580ee2712a2dd6ea4aa5ad0cd45db26284220024280034240033388928ab479274f2d1406614cc20f2e8802aa584246d68e80b8d014d1662f96470b334f97031356cf1748211000a14000a12000994888889915cccd2ed5b2e1621d8599c52c0680e544a1a0a49c0f032e85d529a629660de52b3116e9e7229052000150800150400148800148400152870268b4a8c444ad52028e106c65616624f50f2582ac91336a8d512a8b226d459508409006409005a90005a84005a82005a44005a42005b941633576442b2767016504323280934aa4ba5299871653ab97856a148b786c828010a00150a0009088010ca467466aea4448eecd101284b2a31942c02e0528268b67860e5160f130a8ed5758926cd53036cb5991744290002a84002a82002a44002a42002a9323335542426798446019502618761a32c50954baa742683b63c997bab79148b878414800394200394100392200392100394992222b11934425400aa81b89340824b29c3a45d4b10a1ba33d4c4d1abc9553dc00981001c4a502800e252504800e25284400712928840071292520800e2499555488a2211115e0332c700050d24eb1e5480092216284da56dcf2c59e6985e891eac58e62e68285152228a4447650b6610140363736952b0248a5b958a17b31a4657749a8281b95c76c8e0ccccc88a12995d268955d405882e10564e1c0af2cf2461ad29de855a6128c9919c6a6e164026917222654445760c651014037353c892b0248a94b16a9578865b17c3718a62b468a7c8e000000150d51ee9c4444509624b0eae2644a00186c269951ece1cd0a2958dd51a98f09d218650000000111476825671222293a6937ba841525a009127409ba436875374b6a8673516354ab8c1980044444001522a151ec0888a5a125b0e9cc94990424146c65e15928eced231d6a1d028f1ae1eca680000001114376ca64122229384956ba83252590071a8c09bc43768a8a354b76a74c616723812980c98889cd1a54d655154444da406201d2894449c9c2f026f124d5a8d9056dadea0ea2e592b125855266653a295963011134a8580177434021846817b0b6092a3b6745b29a368c9a235c195b8c9614910524e48e95572e9999854cce9269280602109c980d24c256f2d04a9f2e28e5a1deac716c609d9d96984a11001c4a510800e25540888999c2252b0aa001115a4b0161b3c0184d8d139d08a2dc264bb4b3e5ac5613ac2b4a55bc4d0000000a86a9114e44448292307564cb642800d212d4b6306e6a8314ed189546acf0e4b180088888001b45e649829943caa595392b22a48840608cbc1dcb15531bcdc53851231c3b4480424444666e96aab4e6acc03203660d28e8d404506acb850e3497342936f916c350f7330b2024400b24200b113252224375743477116901406657321b92820abb753a694b8851a939c14a8b574c8388221001d2100548a2292aa1bb921c1bb488809b042ba1658add50383a934c5d1d34c11da150c8dc9c62440a11001c4a510800e24444444ccd919d59e64d8888116680acc2921ca4044a8da71916b21ee63115ae9e62f0d54921e9670365515333224444550c8406a0137962871cb2500345529186b7ca97b6a8b4a8631928ac490111844c88966119e6209ddc218050818d655eac5c0b22b06d62a58cc65ad69224aedce8e9a4848800848400822a882886af34ca6e0e2c602a4c681040469791409542ed064ad37471230aed722f8f310211000a14000a1200099484888884451f331d2000030eae4d5a4dc296e601a8a48872064e922dd58d5d1811d9606cd1a9e14678508001504001488001484001428644448a6c8aca2202ee086ca434050536c98a783132e35074d28b0d146af71300284005a82005a44005a42005a101222216184626140567347893b9520b09a28751428631a3467a4c1965a817b98010a00150a0009088010ca508800e252884007128444444cd199629e2cc88aa51c0a01565ac81c4480e9b1a52b1d6e16e52a1f2090d90e6e1ece582122224446355577718601440983537502245b82c618a9b9138b6ac9764ab61c8a958800444440011e96da008a5ee48ce99d290964444161a5ed21a8d49f0ee189414edd3218230212222353b544487366018017308654564022a34bb72ab1987c9b58173a97a8a69c8948c1420015410015220015210015084911122543b130880cabba9b18da100a01152b64c3d9a40d2c9d4a42d9b4b4240120800ea0801d10800e90801c840488885861189864151ce5e18e694a0026821d450a18e854d19ed326ae945ec6004924924a5da65ed54d50f101110c444448888819405e0a9064a42d69e16b1ed8e25a1f10e71ace8e29530b22800323346a54b4887666252024195371186320056b0b26a75938b7a49a2547a798415ba8a088888c4d629540001c4df25255219f25804a8901509de8e6e185442ad58ea204e69dac23803233478454757566622b0241a637115632005630b8b79541a9837b4a82b499a856b98a014d56124c8899901998a204d664cc06dca15851a1640c09aa4ee8631669ed1cf2e886af11dd2268491891119aba239439a4a200c45b580bd04adb2a415a01a4164c50b13ac9d5e3b4d1d5a8bb462cb06ed0c67528aa8e14520f60264ae528c256c006b094b82ec97034e713468b90c57930c2440012420011103133477545475618014285362325b30c076978ac1549b58ab1926698a47ca77e1220049210048881899a3d22a2aaac080a1441b1192d98603b65b0bc5214cdab3d0cda4e0a353bf0923122233574452b73494017ba6aa015809ca684b2a303492c98a1627579b823765ac85176bc496122005d21005c8844421b329a9b50880b93aa311948c0583b4318d4aa2652c1ad8bdd4a195a43e091002c90802c44c88890da10d295546404dc11605096898a4202ded86528d6cea18e61e469aad600488015484015220310874c6a6aaa3202e4e68c464b70800ec18d1432649134a8ed833356b690f8044441acce3a9c303dba088b2aa9a00c921953138c28203b44da1651bb65cc1d561db20ce2d33cd08440048500068480066591110e1d996aa40440ccc115d1c05a0a8a5484d17021aa31e46cd5306de65e9b2deca55a9ce58422001428001424001326cc4c66a88aa8cc0236111013548e026f18534430d4a06acc92eb588563706af87737242e996534214002a14001211002194a0cccd191dde8ad5540510e222805942a6c4950e1021cde67105a8aeea494ddb131886e4a5e5050800550400548800548400542a4cac6a46a6c8802e806902a480d3738e742c54a6f1708d6e250e24d3134f028400728200724400724200721041443a35356013288462726940b0764a17b893258a457391a37b155c77412492492492489044866aaa8b50b90ceeeee20ccca402660922ecc44e07749738b2574387153704d75098502b2cf8eb4c24491199aaaa2e52c33bbd883328099821093d31281a42454abc654b532495dcb89c40acb3e5bcd050444888b946b12a6ceeee20ccca028807024ecc4e09567973952b02657734d672a9502b2cf2f13811111399ad42324adcb3b330819a80c38228a3499101c5154e5d62a0dc4dd2ce145b1c8ac33a51ce02222272c68888eaaab484440cec051612e664ac22148b28aa98c6f375032d90f713478c516f493400000213b1d443dd888895b43b4ad2543198a904024dc8c0493e0b5ab138559aba1213ad1c09cc00eeef27310a7134b0b2aacccc230026844824b4ce20c0e0f8f099316a756ca7584737635068973380000012139c4309b0888db93c44ab25439d0a9044a4898584bd141da32b8315a1adb530abc514c00892867374eeb5191414c220668f2e8802a4ac4243068e086ec771556c3938d172b2f56d97314b85874826231364624aa5a95999655510444c37a30198032725843a6c6094cb93c2a1b8745867a9b6c81527b7b4a612200492100488921112a9bd221b3330b2400aa843891b4c139a835486510a4c39bc4dcd18aa5d2343d4509091110889b4353e33c000004b992d9b4ae2539c202c95c90d3860cc21bab5d536219400d9a2c5b3d851091002c90802c4488888cd221515221c5d50060c15c4d9e408a8e60a262d85669d15e8ad92a9906e69d628488015484015220cccc6b1106b46aeee802a4868264f48c100ec16d1972a2655394ac852ea356f7130c1ab9b8a1ab5b1da45ba42a43115551b2015c82288c113d34883be063e2da449e32d9b9da630d4164d0d2084400485000684800665244b1104447266b72cca02220ccc1340268f48f02cd150046c417934a2e887314ab3846ee936b97593c000001113b64b2cba9198c3a1e250c5ab1a401210bd814c89c5b4be2885338a92cd3c54c710280069100069080066488888cd115161199459804cc15c5e2598924c18ae112146a5ca996a6cf285225edd62081200d48800d48400d3288a668cd48cacaa22c02a12864643706820ea10d924350f6cf472f4ac50f31514508211000a14000a1200099492422222666b0908ef39064441292ae05460ca425322e206d916f4d0a9374ec94b714c68a97518f8b383bb912222a9a9c2c3218833280ca0190b91db12825c524ad41cdb35d15cd0c640acb3d61c8066444688ac6d50a52cee2088a02ce06a346f08496812597312b424d76b06d12922b0cf53724511112aaa41a1aa412a1833300c481b8d09db12da81163b3d21e44dc9e5c8aa543a3465b480910002908002441999952211d6190669680608d4c4c85e982941982612ce5e8a1d1315ca5e6052ead62081200c81200b48800b48400b420cccc8b30912a8d22e03046862642eec14a0cc178a534290e50e8912e4b6b3546b08214002a14001211002194919999a2aa11134a463a89085d2349c80ba8350c0c81c9329659cd562345ab9924bdbe096425bd34550091002890802845508894d221a61e98e60050c1585c99ec96542b0a68d185e6a1d0c869144e1a525e21848800548400522464454e90686e8ce2306802ea0702ca2d256541395185286d6af0652ae335290ed6c9142440072420071102666342539853615a9014477513218b60a40660ac76295348852739b892a51b9788612492492333223dd2ccab3484ca903bbb81888980a145118cbb0e0253304c61c2de253de12ade25191acc5d5bd20cc6cb2e89306ee0f0aaa623202848c62450ac2aa80d614172d18726eb8f14492277954f12033332a22211bb998aaab3080a48298911ab35283bb1825a1cd44515ce0cd413c3a5bc2c60cccd54226b573620112e92486668e04b0b30f6204c60947860c3952904d72b39448ee962b062f3419c93ac5235c4cd52832a208c43422809ba21289009c05b85364e559ca940e1b545babdc931952ce084a51355737951422220004aa64448f2c16ae70204a848743894f62d30d73060e3866b0f2cd573419114dcd450e42b88888001222111a4db033ac0812191d3929bb8d44b3482d42c64bd248d8364c084400485000684800664888a12cc4550ccd230680001d66f29e4e199641040a45e04cb1dd4ae96c18498d2af2a4ed215b270422001428001424001330c4cab271284cc80226e6ee8aa86803014c42842ecae0b0cc0b752370ee73772907526575994534214002a14001211002195595872443322873116666225523301404897a716551304a053c819b759268a46ac8a9cb72b839a12492492492491111112da2b5199bd4ab48628889c244400d01dba8c4315859c10664a4a8d33c4b5623b54a59ba2cd33de5506666668aa92e504a892c8cccef02202a0512f4d42c60406873228b0d756319444f790b9748f318d3c199999a2aa4b9112a2cbb33331438d80a8144d4b5c31d01601a9c8a65b538a465e38a512558bcc53500444444ae8acc666f52ad92ca227091003406f0ae370c520780584c92a34cf18f5693536768b34d169441111112aa9a1a19a3333554c39b08880aa83c5253081029c91b61ce5a3b54424be5dbd62c8c5ce39d006a64aa69904709550802234ccc72028ec6a4434c2a7215614a0f8826cf196a90578f32f16857313812221a43c0a913bb99dd4550888b1203184e4c2d00b22390823b8e5c531ace49592c659cb1adc5abd00444444aa86f08686732d306222c802aa10cef223244a0744606d69152f978950c9156af4c336f138424221332bd39c3ad3d4b19998088a5c2480ab05961188ca423051de3c598e2bd2dc95cd2e452b94b611d409110911199ab4a22be2e4802cc535558888099a2329055010d9a4c63e35abc64d38c324db9c642b3ddc55310644450d4a88eb2a6eec2348030c12a264f6204b0964a14c27290b7394930c68ce75134f20411009c1100911222222574ba3438764431101b503915836102274a2a0b7a536b9889c66a8b4717469638c124a888888e9cd6111161a32e2e4514cc980681255dec0f08829249b2184d6a25e545a2f24505ed7299ce882222223334576445756354501701a3065169b91820348252a874ca69bc679a87a491b788959418844454d15258915014d208224ddc998422006ad806ed164b0d9d5268b2a248d6d269d6380000003136899726b82228acc45b4a7613725130949202096a385b716b8a857b51a3867c69208888899d0d0d0d1d8c4e11c06541a06946a0089e6c9c11f14e5ae9ad296304de69221aa3849111109199a2aaa22c5359aa333bdbd480c18348933b81651a5a602cd22c35e5cc63d0c521d8cac533d100000002224cf0a48a908284926f279750c4ca86e21234808137446d0eb0cb794f842a46f0c32c4220048922222233865554448a651101330469974710223542409a16b58867acbb59a37ba18c858c04444465968cc8da668888d2181281e1495c911c44228266e2d4d269a9af18eae1f08da1724842200242800342400332888888922568ccd599aa622c4d1111dd600640e145ac1289c30d8ad9dd172a2966df328624d45ee69a129881200d12444444e94a674c8ee234d002e066ca8a31224407005592d62eb74c9306b128f2ed16a918211000a14000a120009949248044445515acda0e66269488810d100a95f1ce0a1085ad4044265ed8f2692992f2ea14e4e2e9b1d2781111115aa2b44285822473333075098636870371a40183cb2a7569859b4b92a59625b4c6492088884915520ccd51122624d1c406c0c99daa41e0814f0a92c515da6a6e162864f186e1dd9250222212644573334995680513887014032516a9a8620438209cbc5476a98b7c7cb3715b96ba596188908a2de14d99551500459dd006c0d084e069e4941b081725a0ed32af2a2951da5c66a616501111113344446566985622350240775697a0291134b0164a98235258a387a9b5bac9863890204803204802c89111112d43a21999cc218880aa8230b3c98816521941bd5c3cab65cc3da542c8b54b4246085000a850004844008652222222549543334a868a611135455ac7601b0387691c5122603a02abca54b897849b7ca81c7964cb875a61058584d4dd11620e20d60899c1a40848e86f09c50120121dacd71ea6a6ca72ddd6ea4e2964811111133654459ba895027b02334952469a061134081b0c762b85a759a682c738a577868e124924a66e492930cce169955d5ddcd10510ae60880580ca285d1e6c80d42695aa1db24532d6272d88e29872e092a8336443575377675959711188013208462291c48807a970b6a35b445892ab76a531b93a9b90090d11a9a488a4de3021a208444de4e406814d2c520551cc0a02b2daadd5a5e2ae4d89669f159e0a788666681743337746707b9322254884502a03c925102b68583a076741968aa5b9b4ac51914b7ac919e0a66671e958a99695518cc1c611e1110054c08d848c326520951719d8a4e2e8721d6e921e86f2d32784191144755a38a999833305668a758064208152236c1b84093b15a8671497a2cbcb974a63cba739c10880090a000d09000cca355b5929633372965c476730111aaa401948576127185a403b5c0a756bc928abb692388269c4ca39e088888cd5119ce1cdd846005011d94495c64a011c09a68e564de29ad4ea51a06e15a184220014280014240013271110af26664cb2ce0cc6eee30b628803808a5224cf50a80714199254d1768ad72b8683524f65673c214002a140012110021923333b542225664660892651134938901a07c45170173c3b26b066458c9a84a7c9a912954ba8c829e12492492492222521112c38cab280a888819998301914dc3b099a6014d3a65ca8b3c5535e2c4be593453a2e5c0d002222226672956ace860445092c04e6d134164a8306a1820b9370f4d28f917446b4eca9315328088888999a2252dc1d3538141012303b59ad49081da60a4ab5643dc12bb4dbc9c2c264abcc90a88e88a790ea660222ccd100264ca8e0434c91381681182aed315646af7472e536757131c1b330b39ccaa9ada22a41154b011b842148a5134b84584d6141a8dda39bade18b0d5cac60c90a4accc6a5510a60222874b202ee868c04328d2f616c0b65146d314724991446b830b7391c1ac2aa999d433533c484c8b3b8a98a400d12593014bba9a9b0060d65bcdc5262e35d420924c3dce4f092daabad88b1b1a53b022225109028a811c4cc1032512a80d63b4e59d3c09a4d894d9d43e1b5c324e0a88e88a734eb26022cd0e0264ca8212436c9112080f2366d46d0af5246e5747190b0c292b331a955ca9808a1ac00d3a1a30390c234bd8302b94d1b450c245994ae50acc5c3090911110889b4339dc0000033454be24ada53d1c982d10c89914bc1ada652b43a5c030e25ac33e04e06aa46a86cc4868cd0e226a028e10b2d25422b76140c771248f590685626af4d253911022a12a9a3b91a1bb308a009b0229449308ac48383a5c56194ae4c51958c5bc9d65c2092a4999a2aa49111442c241088899c83d008b245c009982943564a3dd32bcb5d1c952a5be34b594d06864886d1446aaaaa22602cc06850e4b2288c1616b0e273152ec865912e352af750829332b1a965d29b008a1cc00aba1a08390c235bd8304b9529b4641a559c12c8b454944084400485000684800665599a19554c8c8dd8044489de4ec9805412522906dd8c14e630a45e328d2e5f0a56e2ea3189eca684220014280014240013290ccccd1119d695e505c40a6ce19a00b04204994640d8d16eaa2989f2e629865f1612c9ea71612688782386472556114a880150543293210c884570a9a74362bb19662a4753b1896a8210a00150a0009088010ca44444447086ad32d402232a660b4a0370ece808326440938d6b0692d4eeb7195436718f56ad473019331b2192a1a408aab5009b822cc490dab5d04263d15b249a89c460953c935cd2c20426666242ed0a0131281694d42e4e08a6c4c6333036ea474f12cad80aa113145002492492d1113cd22be5a000000888894399131d363c2818094932db28c2053ca54bdc3a1d4d9c5a4adc0ce086c668aea8a0ae2233202850c6e0440273501676ce6a910b2c554ed6a8368f34d045959119a4a3ae0c0344489aca234853b2e14009419249a00255e1b50bcdd4e38adbad0b641ca0d32b26770cccae00228670ab508e02c488420e4073486d939837315750f70ed8b04b2f55672814accc3d33152aa319838c23c22200a9811b209184ca412e33b149c5d0e3adae243d0db65d4a17110466a888b1274cc0e2e4aa44030c0557228c10a4693499470d72a2f59786252eb4d24924211001214001a12001992552492b6a9255111133336846408503972182135960c50771a67b894a86ba244a67bcc4b9210880050a0005090004cb1aa9b353b92903c08889999a2042ca5c88110099a33db54dc2d34c52bde3124653948a548085000a85000484400865d5ddda62d4aa24cd18469a1110054d18ca048c5f1242801a56c9de15a6ae85ae8a314b26404924916111199dac25c3acc1a248a333333a8d3bd00c184a90a3315b98492382adb6514e425d0c521e53ac5e54e560800000889d52d315154444465d52619e5b0ea0d04c588224a143025c32dd5ae2a915ecacd1a9e286782222274563335688883710144076512589726708890b539a943a76a35149169aa87861415111ab9aa224dcc8a088819cc2b583508411ab8b19284248e124195a52b64e54dc3b3de52cba4e068666c8c8aacd40232a802ce53024642f0772140d40ad2e868b70eb2945430b1590813bbb912cccc5c53ab331b21cbb8a2200a8211b09304bd815cbb44e5c52998c65ae2d20c51ae5614f024444222a870b164800000b89710d72e2d514a660f25162b240534a4c96e906d4876ea2ce0914738211001214001a12001995646655534919b1cc5222039384684802b70971212836a450cc5ba9367739ba864c985871b341a59e10880050a0005090004c9aaa2bbb9419b322db34311112d18cd80b84ca10a3012d039ae53649241d8cd41c3e5d0d245adc34f085000a85000484400866161e094a95a9added184500cd3211100564d8c84840e290a80272a595e0dd5a6a32c5225ef16c9a78 []
private def s4 : State := ⟨[2082,1344,800,6145,225,31],(readVec13 [0x8844412205090844421210505082441120850308144091900c106043011500a405082821408980488242120889044422110a0848,0x244121090443021410905202881420a084a024812209083201880c2060a901420a0850228094029404902421208902480a301110,0x1a00c206083021808c02490]),(selectMasks 0x1fcfe943fffdfe5f0380 initialPairs)⟩
private def t4 := readTree 4 0x42400742201122805803 []
private def s3 : State := ⟨[2116,2082,1344,800,6145,225,31],(readVec13 [0xa014a0248121090448124051808884422209102848422210908282841220850308144091900c106042a01420a084c02441210890,0x6803081820c08602300924091048424110c08504241480a2050828212809204841900c40610305480a105042811404]),(selectMasks 0x1fcfc943fffd7a5f0380 initialPairs)⟩
private def t3 := readTree 676 0x22200389490800e252504007129500001420001410000ca503000102800102400102800e8542080009508800e2544080009510800e2524a41001c4a5280001240001210001208001202001204000c51011121554ccc888969d998c40849a0658d11645498dd4e8215ee72f02a1d241e72ae2b00eda2670920000908000904000901000902000522690844c4a6acaa69120264084f3408b6a556a0a922ce7510e74292d4d316e370d26f791c484000482000480800481000219799952222333444856572b01920573ba094103245631b67ca9858c1a6b7a168bcc48b768539624040024080008808888000232c235cc8a283a39b1541539b8c05d033ad8c92a41cb52309464a9b25994ae242dcc0822268888a504a54b6667094aee024e06ecf202280c846719516b4cf93704b952d05372d8b167353c199999111232b2a3ac3a493a3380a901b0b8819e0515ce4dad5a32c3cc4b28ba54d65a44565cc34e04444448ac90b66666ecb222228e88a02606d182082456861452cb0f537918ad752f4d2af76eb3195094822222223353765444458668cb9891435301604877903922ba34c0a278ba5169c1689cac51a8ba1657bc73a80ccccc8889e5561159928ad1406080ddc6da4d66c828e83128565a1c65a2d296c51a31d29ee504a41001c4999989b2442a291114abd4bc4b248500ab0531cbd61905c151462b8b4de245c228ce38d263d8bad95a520666664444f2aa92b4d48568a030408ee36c066164f0d478942b2d0eb374712b028d0d3756b28111111999bacaa4abe3451da280c182138db012839a43616250acb43ce2b8dd34dd4434dd5a4b0a20400049aabaa999b4a53350cca908889115b839c054209102b589b628863e354c25b4e1d94dbd2a5c4a16520d200000017250722226d171094a64a93436ef94aa800c42a1230d487364e26c96572470cf074ce5302510800e25290400712882888aab4444664eccd4522d402aa07313156964ea0c8c046345178f942e9370ed0356f92a72f381b333199a14aa4caca2a280cb81b90a8db1b4184b48539250adc215bab549425c6523c1470cc4cc6668b2a8e46a8f48a02610e843614d2d072e16d5028f4b24f2a428d13956276af05201145113222bb999a2cb4388b2300981a1290830953a1d85c3d42a4b3ddc2cd35cd2c65c8c63a4c0a2aaaa44468c868c6d4c910c26024410ef31614a804916ca99262f4b742e76d38d17552252e73040900009492492221222b4445933334859759666600475013637a260092a28c43998cc1548b7a5a1b76b97158185cab7a4a808888895514d28ccd2dc445999c04d41962460248414caeadcd22b269851e6921ef125ee29f1a6032122244546533335557684a7058601340a421ac89250243b95bb67a89891a76b5c697c7698b8ac9e0444444cccd15911165e294c88155c090c1aa189c2046e4d3066a6d2a1b1d589ead71e6a5ed622e678355555922247333324467499734110120a9668b017530523754ccb42687a18a9bca79b4816ab68c9e100000022361888bb2c2b3c2123c9355bc298ca1848520c04e153a0c5931bd3992db542931ac0cc0000001306f0222a90ab0c4c4b572f74834c6008c2a12f64b0271284e7304768b0748e3180000005dba988893a9e345191a5ca0d095b2c49a048458904e26291d33993ae51b40d22b3c343cd08c8288cb866444a735132f0b02e0240588c72114886f85216770ca34e82a7714f42d6b72ad0f934320000b04000b02000aa0000a84000a82000a60000a44000a42000a24000a22000d91222221111769b06b75c7c4314aa90654a52284210c7907359873b6a8b683753069858c09012824006129422003894a21001c4a4444c4488886aa666b92ed70834212ae03080ce436e246414876d39786b2f1552b82d70d1538f6b153594c522321d1992a942bb4be19280b983120c88245021c65bdd4928b43b4295c9e632bba5cc49490444444a8aa6946668ce222d4ce026a0d3123002440a64956e750d92b893570ed62e92f714f09300888889c19baa2222bbdca84ca3a9013024559cdc488839a30bae13ac5b561544b6314d3162dd1bcf0c222268acc8a4444a8af397164b2802c04f34761342210c538b906994f6cf8a8c750f09937506eb3c22222232a999112a9b444dd41c8809014bb3d855a2a1a94029ce0c535bb40dc954e58e1bd33b1cd0a2b4aa66684484c8d0d085030b2026614acf6c16b2406518d8b28394f758482d6ef57312852f534320002b04002b02002aa0002a84002a82002a60002a44002a42002a24002a22002d9122222111137a90c7763785405a6ba654b82122510379493ab680a74098639730c48986c902500002420002410001900011810011820011300011210011220011110011120012c90888a3199b512911b223a00982c22c84c388dd01921d62b5cc53b95b42e4c4d3bd35a61480a10000a08000452814007129412003894942200389494420038944e4452f46a8a8b38497082822ccacc02e6118036c52b0d6540b4729196e72ea250d750e938734af96d48000002a39aa39ba08888c1ab249665328809303cc3cc3a299435dc229b6553925991a2d5b50cb0245046c668caaf656aee2eecacc026604948f2c5007259750e2ac5282cf0734b2371316a9568f34109415999aa2a2dc12bbb8bb32b00998144a3d31581d13dad65a0c1cc38ab14a4d364c5aa5363cd1024456666a8b0af450eee2eccac026610928ecc5606a556b237148650e2ac5295363194ed788f340b888c29a224dc33a211135331c4813a851809330c8cd658255c49b2bab99535ae43ca9c623d25ce0a6aae4c2473304f3888882234e540b2c0f806902b02d8c8156c52f4705470b2f73683424716f973808888992193b41bdb00004d66159cab25510402e094a0bc8cd21ac3b5a193dd432bd9b431a84104e08cc84d1112a0966d5d516546220c9988c06900ec1d5a0da0d164288672d95ca2ea5b0a85e6c5f289da6901222213317688c0800074549433aa751604922b398b9a6175b32c760a846a1855b708068e12844007126466ae522e51730aaa8884822eb26e076c124108c272352b81594f650ca70528cf6d157822956b1940121111c4aa2b2a22a9b08c500c98418213089394a502de1b453cba28c3544de3d3ab3c34702ab2a666c544e8ceee908a202661080c4f70b726f8193424a96c984e2d134d17344b1751c24929999aa332cb5d1c3c3088c42519a2980b8162c90841a883465cc92bd5b2320e53a515bc5bd49246351064666888aad770d2234cb0a02880f00643326f68756b64ed1935442ceb582cad15250e51c0c088999ce24543d52812928299b3930a5000d8984d612ca45bb4a4395abca5415e1dbcc70a10020a08020a10002a08002980002910002908002890002888003244d5cc8889112d60d0805080d814e628d85caf11c6255a59229e1668dc5ed19699e1050800850400850800b50400b4c0008488008484008448008444008926c82864446ab08aca402a40e608d15487124b6ae46a294c2d0f522f34d123716f3082504800e25284400712920448cce51d61c91a951559999c4404cc2100959846dcdab2a1d2a496e69e12cb2e562e5f28cae278000003255327b887611177594a1a7198c1460005b3892b3a48564825376a742663a28258e090888ccdd159d16c45d5d2404cc162588580a08eaaeae9d51a61d184e6455e629ad161e3825155333286ab467748845101330740627685b9379caa129546b4b8a1629b1259b83c7a8e142003d41003d42001541001530001522001521001512001511001649888a19111aaaa33c100c103b021d4b0cda952ab91c0a4b23d34c45abdb49c223e420a08008a1000920800ea0801c98000890800891000888800889000924de1108a08d5590dd4805481c810d84521a4af29e0d4525a915e4da22dea695ae6a1049249249249249111491999a42aa22db5441b0bbb84280a18130bd415b849a416360c22cb3d4c1525e2d0dcd4b2e5dbe52066664444aaa90ea8ece4ac8c02e4086c2d46760a50f358b032f4997683306f0d343936b12b2813aa1111199b4b2dcd14c8a80bc02a51cb3b1219055601de530ac240dbab628bc54263a59c90444446666888ad6a882aab30d202660f02eb32448618e09182b34d654d9716ec3354d790914930000000888b3addda2b39899994bc34958d43129a3004a8db3e04bb241d23c505d2c13a6151a2c1a4f044444666688aa88b8cf26822210acc02e6112242cc56186950f49350b8d6f50d38b50f76f8b3536940111111999b5aaa52bbcd1a422032b00c984588a3b11031a59656450aa3cb3db4c12cc3e4dad3d464f0444e467068aaa96accee6c2cc10b402e604628d304a1476e598a308b2cf5745291314296ed937313c408892b1d3b23abad4a2324cb8c400a9811b124c88a5c04e5863d2b249bda945b2152d5be1b153ce09c8888dd519a522599158446ed62a4050c24e8862ca8adc331819f1258d6245d6716128ee1d52b2e78822225834996463954747935016065a72170c22986709a98143957b1a535b13463ab4ab890099994888ccd0d0e66245e610c5a806dc17056621a8d8824ac0c6b12dd619d32aea49310e2dd6b27044644555273373868888719b1a310155064228ab44905789c0ca123c679673ab413629ab8759ab9c1244c6664444f2a890aaacc511038eb54f40320898270187440648b4d916d92e936ec6eb237562b30f57148008889d23331aab3ba31123c1812cac4e5093b880b02bde324959ac11a5d2461cdd1a3643491022250a6ccc8cc8b4ce8a32030e04866572a238f01560cb524974f6a49946b28d06e58d1c3333119a4ac2a4aca4ac1d880b03a10a1059b5d01c4ce4c6392d52b3c13c50a58d9ad1447092447066a888b8e444eb076f54b54422269202e0d06d14026821884757994b70cf235252f0b6cd6b8f32854c00000088893b5ab435928a124d3c9d8d41229a1d03450ca604b39465a2b815bb1c2d2b3dc13cb000000442ce948706d86636d0b2a4554e28e6ac137052d8138c6830e07768b142a30e850e3241b3109992a452d2dcdca922430353809438cba31aa185e0564ad438920cdc5a1b12d418c9490000002442e974798706276acb2a4555628e6b012925472134e26c850e0d6a8e30cc9630cf24249246672644448eaa92ad48e4c2cd6b0e032407628d506797040f4182e8b2d158eb4714ae2930d797913c199b19111252aa3ac4d12cabc00d039b0a0c84190593e1363a2b449d2465e0a5cbc32d5cb4904450466668aaa94ad0e6c2e0b2030604c284d32481674f76a2e8b2d15734f4e83190cb94f728111111999a222ca2bda1a08c280b984c3350a810c01d33da6532cbdc1545cbbe4ac0aa4de4910c4446e756e8acccb32e74202c088a305206545270d2b914cf669718e42f52902f6ab671c0088880013a5c639ba191a4b3ab62d411dd1aa0880814b84b495c1e53e00ca33c5b612455c90204440220d132d706606e528a294e170c68e52a432ed52500b7462ac10e50636b4c6f191c249252aaaa6726e884f6f116c6382110eb540326106c4360b48b4650d74ed82936e588b882f6c84f2d51594411111222232a99acb3c23283b80ca043098c1b910521e14cb8acb4532b995ad44e3b5d541c9084444888ab2752aa7622b0b2e028c12e2643404e408eb56b6f230d086f6d1274c759713912421291221b2b4b4c4288c44a00ab8521990bc1315a0455c4d30babb4d15a8d4d9ca2bcd1c70aa6aa91172c71092e2288b602c0c8a464208b7170d411945228ef6b2755264ece2734f91c40a001a60001244001242001224001222001310111100007674cb8684b0532a93b5aa734c5491701902bb98276a5718b86a34263825486c9220480353000252200252100251200251100258a223211113aa99ab44393a800c904309a41da520591c3d38acb433dd1a62d0cdcb2bdc1c70924924888a891251d54cd71a9e0066cdd6180680e584ae1cb082d0e92d44dd65a299726252df1ab060b25278a222244446553656111458601990a71321802304a4bcab9587367ab285369b736589b748e0a0889115214ccdd69d8244e9280540e585ca5e890210ef26ea1a5f1968a1505eac72196ae6502221233337544457a85066475a019048a6216b8220734837cb175ca89a79b59b6a91b52836940888891151d4ccd5da9c044e55005c0e984a062c88250eb26eadd65a31962d16ade25adea125082221564a637975b9635557902b4014681390228083acbc5a9c37735176a1b9ab79461c690000000d08e22531ddc44d0e6146ca92441854c142915c9e688d262d98ee22c5e0aae59d924082212456a6435b45a369591b0177034a423992b2b80a8ca16b594787c52c638751b6ac63901300005220005210005120005110005499999913942a222ad3b008a1400a823b09b8cd9c984125565c30ad35cc52943cc52e34db9491024019024016980010910010908010890010888010e419998888a8cd15cdd14954005ca22450d5298425881f322c5e4d2ada16ce291de6d66f2384924919999aa222b11122d55300c41522d8980b01558cc4b9da0421554e0e2a43b59b3ce13b2e65acb3d465104444466668cc88b4f5474e0ac02860ec302ea045306956b9562d2f084d168b2eb970b312d24409112b1bba3dbac9a22b8880b302c19924a90bd404d5be0d21c4512cdb255cdbc1b64dc70000004448f088f2d7822b52d8a2854d83062aa006e48a4d35690d2e6e900c636e7315716f24333311a22c9acc9daad220b00c83a18c1502331524484cbc2d09959c5ba95bd28dc561247098000c91000c90800c89000c88800ca40444400019ea9df0dac10a9e5156a098ed0e4604640ae25d9320b1c8d456dd989d14e0c2404c000548800548400544800544400552ee2e2666688a88acd3427040b204e61524c30d229610694c9438a4d734f2ab197856a313512826000224200224400222200222400229054110000672225146606827394baa165c8271933502633b965814ca724b149789857ba090124924921112787a5b49899b666660848875127013305b7468176069ac9752948a3bb8125a2a5c34c39ab2524a21064955cdd1e595a06155ed1004c0ca180a1492a242995ed05a2e9d08e44c99ea5d72f2e240981ac3c38292aa4444107527930186573b0640a9c3abcab76291b853849568b7231245674294285a29dcce5d951111955844404c0d5080916070dc1e1de2a49b2ee6958ec65a4ae12952e40651968233a7456464788511101303542024811c370babb96a245798a563725869a79c94b900aa4832c6a26ede044440009110888da54dd5920409048ed0c295d851f25421a29e6d5a6a2dec26848cee94d35736e888112a2222c66ad8069032a64402e60c098f916858f4b52a32d5784a7650d6b53800000a9c29d500911422a3a5344314c990839be583b20c2d1ca835a1ac8d2510b4dc30f044e76b036d6f6222200046aa44499334a6c90204b843688074f6cb30f31406d70f34d406a63341bc982abc52626408880001b999113ab0cb13c5b40819892a35012085cbc2c9d22bcd5ad4dc25954f08594b2c51455db2d2d00225c8888ccd8214e59ee8500880d2db0227055ee8e18a6dab15e14669e92784c00084880084840084480084440085286e6b284e876caa24c402e045034863271811778d2a826f0cf2b52a8cf0f4b7530432221d35531a19a8888044bbbd9112a480994412cb08238151d38455b4a29a5345ca8e5cbe5a995d5009281400a81800a81200a32a1040284a84400a12a2040284a88400a1289694889e4ccee916242ded02645004d8d5206e5480188e572332e91ca9ed58da45e291a85e21f27022226547533395888966150130367417862280309b7285b4aa69c2345169c9451a8a748c1888995294ccd565d01d5e2206404c0e19049e094298e6d5aa9d892e6dcd1461e66e85322ea50222244495638556594665777701840761336722ab40c9509b916422875a3153b981a8b7ba92000016068c8d51928a984446731e4e0d5a52c841ef1cc41d32549a00429a28914da52a0ad96506662448553895938b17776910144072132b766c84075b08a8254b379a6215a839a9b392a9020480284a44e4e6a4928859132b267760022f1086a02c6ce6a2560f00f5093341956f48384d92c4b49518cb937403331223aa9c4acc40bb9880a204109c943b1d3a04b5e45aa5b952b0cd41ad4b9d93430980004910004908004890004888004a5888995214cce5489d0164c6c0600dd9059e6caa4298ca6dee12164d1461e7294521e9a3081200a1292b5553c264446688890a7463115227501804a32190152c56b48c68b3a79c31a5a69bc772839b9769c19989524cde2151e655840600c9504c9e59a9c0e02e51ee896095a85d2ad4520aa610666244853895835a8711014405213625a61b74083b9b8256779a5987a3b1974a268413000052200052100051200051100054bbba329a9112c42182c10880b815b18a180bd2cd3144cb3dd50e3e2c5a1b42c9a253440932aabb35e2255dbdd1a08038aaa8999b80b1939941202a81cb25cd03e3124c5cbb554e40cdc5664250098000a91000a90800a89000a88800aa4120488ac002e119cca41a965095864cde546305481ef19e5086c19192a29e04d28ee204c000448400448800444400444800452622c48926672e530120a0288aa4f0cf4a2600c87376522e943364c6f14b84d0d5908250800050400050400732940c00040a00040900040a003a1508200025422003895102000254420038949482003894444442222353577653329161103017208631b0a44827c393ac759b8669518abc589bcabc6597a86a024040024080008911111999a222b4aa1a300a9833a0b481581b925248c2bd65d29433c0d4b2bd48dc3c3460444446666c8ceac8ac6aa8a02c60e502b3645460f20d14296f93628ad350e97534c29114b24111111999b22a2b249cca280b181448cd01101ae3db458a63ad38a5b54c52b0dbbac34524800444452a8d3486666e88142226ccca02906ea5230d84e076855952e970b6a318d092f56ad7592f4b401111112a53aa31999bad64ac89c24400b81da4348431061de132528cb3c50a2e5b38d5ace453cdca5006666664e4a2ecaa84ed0cc2222e5214a177028c032644a08639516ed2af44cb16f493928f5193193c222222248a75a3335483b118666b701a06479510612c430823b8751ca97b54a89c4a95b89a3bc749c088884915296cccd52a6a5d5004c0d1a60641e090c28adb295ee62c5529e1a269d8549d924081200012922262225585a433334cc0a9137457c5160180396b2977a2c053bc461a4798b46b8a9581a7c1b864ac94a4088848915528ccd65265d506c04c0dc99a241e0894c2ac6915eda06251ee854ed932a1da2402212225586433346998747b101a5085726937021533bab164ca87971846c4a69bb93ac84901220005210005120005110005091091132222a999ac28439b300a819bc1204b215d21da8b3ce450c2bb0c564dcba8dd54a4809412003894a11001c49111112a2a9a4999a63a88883563d4a009a834bc0c3091029da5559cb643cd26432db58d24bdc53c651064e4448890e666b11020a2e20268d2e0c5360c5486901630aed348f926b530a2b78f594b201111092a2b2199a2d4cba28d00981934c3483c11298558bb2645d50a2b5c3d4a3c0acbb448091000a90800a89000a88800a848a49c9511158cccd14160c440500ca19ca2c68a410f199d52e2696605ec596add6a5aade40484004488004444004448004424244448a88ca6666a802a70e028070ed2c14f259686ac56314f3942a931970cb4f43336f2024924924888888cccd1dd61d50d51556665a6a18405cc229056648acc3101e9915f22e2a58b1872e2459f2ae29690365163339c24489888105199a01474560228a069343b60198b53bc6574c2517aa79862ba2920c8888cce1a511262ee44196196805dd15804ae80b0d0f101b1e456a18d7166e1ea86259d6ae5835616333288448b0571951ba801374570220b96a3460c8b92817a64765c9ca3489bc62ac2920c5598cce28912624664056ae0051d0d808a6c1b0d0ed81f2269896e995d20945ede25728a485722233637865558301114987764a401534a30621c927435008471a9bba529ca6bc846b897c9a89c1242222268886d0b375694444ec66d7204a80ed05052622e81414d670ea92cb8371394b2b74d8f87341b28b199ce12244c40a8cd009ba2b0139450331a5a00cc2d1e0ab492dbd53cc315d14406ac2c66657089160a2a350026e92a04c4152d66809956502f2d78b515270f64d538b10000001321424c5b08899a329c2d54da138a984b5384d395a4c3400dda13439b0a389440444446666eab688a688820b4c54d1402e614ca329205906916ad0ea375254f36d42f3910d6ed2938256666378c78555a841110037837444601542376221b0684c56a083b194975a3b389abc7a892b9cb9e12200252100251200251100250911311999aaaa229c5bc80a9a4300a104c9539a02b8acb434154b8dd3c63b0cd434209224a11110e5ddee99599c044560d6a540519d480c984622d1f00158ee8a72c61aa570eccaae62b0a80488008484008448008444008424444488886ca6ea8220a602e80b3025037256c80d5946ad2f0e7954c6b6f2e34b130c2a30b22a8a43bbd581113cccad41b1aa201581ac49883cb51aba652e25340db40dbcd92640de534c3d109281400a81800a81200a32a1040284c1315c564c9e3d888888000043a1912a552be3218814942b5a8438cd5be059c249dbb1a315438e4e06ecc88ae67520af103332028846a042410d28660d574ca858a2ed14e30d712af2a70c40900509722275765333a908946511894864501303872b1201276735cca6c4861923958ab44b95a6a4b9620480284bc3baaad1915c84a32888bba332280981e2451100bbb292e345c9d20dcb4d4659a5cb546214a0eeef33347106410a8c232ea888cca0260974ca4402ee930d35270af90385667836ac47597452c24a80000a1000045250300010280010240006542080009494408000949249294000092000090800090400090100090200062892c88a666aec44506ab4f602a04482154e89206598a6e36a6d513136d496c2af0c3136f1872c4900004840004820004808004810002931884222235556a465015204377690888292c059a351476a163484a9b6717a3594ba8824200024100024040024080010b0b33211114ad19b9d229180b10218a9b8344d91e05a2c8dd3b52cc238d3ca45c53aca41c8120800120200120400064d8ccc89ca155111955d89405011e0c7024e428914de95a2e68dc5a26da885e62569aee0a409010009020002267066e444ad08884aeac54a02808e723616701448b8e74c2a56f12d148f0c33722b4d73452412aaa91111b323b21c559921a200b483d40a4daac29056403389a64b4489bdd3a5add309cc514c0444446666a90eaa8ce8c6ca8c02e605350c2045366ad94156ca82f122930d750368ef34b36b2c088888aa322c51999b3ad1151223a281181b42e10248ba1850dde2b544bb43d5ccb13de43adce4c250044444488890ca6678cab5886ca71031003480f70e730052c8764a1430cb382d4f978ae353632d94f67482444444467874aa8888b4ef47762e90a03409078d611252c694144b834b0ed230d72ef8330d2eb6c6b40111111999bd2aa4ab359da280c1823938db59501a41506250acb43d3a44ac0db434dcba470444446666eb2a92aecd4768a03060842e36c040e6914e58942b2d0f2b178d2b510d37569204a1999b4bc6291122b64532bc440a080db823d1d0c0192c95e305b424d14b2a5e22de530be2c4953500a204000491a199bc4bdc1114a3ddd2ac2d488a00d8322b9ae0c1930128565a53c8e430a14bc34a534be55d2c500000001144e782226d0d330c8648a342ce4f6c88a1642813395306ac4e6d62b44730b0756f12820000005bbc782332687625421111894ba3372c291508ab31099c3452b7a64a6857a84c65184b6759e045c4459994ecde8e664089110099a21d54ca508518329643294e62dc4def2af2912c9aa12488140008120002292445644488a8ea6666aab0ec02b14cccf4802607905212c849568784af4c370f8373516b92f4f122d750b4c20913922221a9b19aaabba1ad55480bc034590b4d0102a1be2dd0dcc341b4be5acb654394d61cc00000006718e222ce988ed0646cf25556d068a286a132638132e4d1754e30ce4a9770854ab032c0000005bd29088bb1e4231115ca0d0bd9c1b41204ac8904e15bab55233c292b0dd1a429c3c9000000176aec442cb07890662f2854436cad126816f65212d42d06f48b02eea294470b54e32440900009492492480000031889604445215ed3321c48a4ea86dc91d0980e6086c266ce921d95a16d60dab18d712add6783363384445b2257658964520164072531a90370a42bc7cb159a8461679b3989251687828e111910ce4c95609658acc9c054c18dd05c412428e2d9d6a4945a1edb262728ae11caae230222222554534a3334b711166670135065489180920532bab7348ac96179a487bc497b8a7c6940444444cd4dd5111159e581ad1e08094128f26aca2441cd2c5def1625a1aad968a6f2495a28de6022222254445b333349576811364501b03975791a612804370acac54b98669acb8cac7586b974980d54556088910ccce529ab21802440489f16293001d5508e8e92ea24589e51d9d866e2da62a0e60000000aa817212684486b3135b958a26b1476435099a240992163ab3867271538a54781c76940000002ee0cc48861121a8c4f16562886cd1da4d426ac9824f0945d2a0631d184a9d161b1ee50a11131666275298287827444ab035054a38108471c06a46893925a7bcc2b7b79285b36946994112000511000489b22221999c29112bacbd82b908dd500981142b2058e2542195cd5430cb8c53e2db3ccbac364d64e09249244444448888ac666af0ad2e8ac61323340308158ae732c541687251162af0d582d5973563182b6ecf87480888889a99c2a2222bbdc82d23c1015823514b53c48841a50bc64abdd1ad34d9345e592cc31bcc08000002c891f04444922e19e44c8d6e849d9158cd42a484c27229c92da6551ea29a61232e1ca58333337444522254578450160689372180730a4283abb154a78929b6165b9567a84840c88884ccd59112965566195a808c11f045ec1a0898d142aa570e125969e1eda2a272c45e248000000c2233111274437a83235795bab68246913501921809357a24c68471b763a8547ba68c960000001aed5c4885a30e10c4f252e889c59624d01eaca42548d851eae91a15c560ce1ae9d648824006448006444006324c42448a88ea66670b34e9326eb0034810e2c526e05016879598ecb376b0c95025434b6ed72730224002a2200291368444333359222265456351279b7b018a079164ab904b0a325cc7c5694b8987b71c8c1586a2b39c111001112001089aaa92d088a499998a4a23d398a440130354e5ab84bac0289a4265d094bb14a5d44356613b5d0cd0a10000252492492222227731983833a584444341b61a2b5906770b9104612927cc30abc983a5168c9a58345bca15687594a6104444ecd1555e6154a5d999b1c0a8c20d0065986cda2815d14b18a1eae52caa1dea571322650171118534449b867442226a6638902750a3201266199acb04ab89365773a6b5c879538c47a4b98089088ccdd5169e15c445959ad004cc26dc0859890e6301ed297225a56ad21246aa2d71e61a5000000254274648b61111b3ab489325ab731716b0950590945237a68a74826c4286a3821871940ccc8c4445d531e1cc00002e1a5f2e964846ad4910198e54624e41d5b2ad69b20921e9b09d0e201678344241111385b75c400000888c7b36ba9211ab3095068496187492c3b754a8637b5a2763254a6706a008cccc444495151d5000001520da2aea5b2ea2ca4819ce684c46590971e0ed521ea11949de81200678491a1998e08a3443a24822d58911c31c02c81455b38391b18a5c32ce5130a2d4942ce3de53aca450ce0444648cacad0d0622b08802ce092a0642ea5336ed58831574d0e728b4c7076351350c22400122200111222123441857c87200065934a680a391b1b06524a49c8437580935765837b71962874b8c11200251100248b91111999a23444b988c2d300c9843aa120b0135194a53b0c2bcc355e42dcd50baad245092a2221999ab6432450088d53b224ca628098142e4903d24e1bd9cc12e35cbd0b43b15c52db513c5ad008900028880024488848ccc5d31d9ec002d89e254ce8842450158a08ec269e1581a922915e1945d28e1063044800844400822666664444892ad0a4ab026d4032414c28e8b006764ae90e32d5974b314e37132d8ed491824908888919992bc2e36000013210adabca6053814c0310989b4e4aa1345b9a2d3c33da5522dc341bce0000004884e728f022514ca28b50e4c722a41680172d250f4694f270cc316682d0e70c22400322200311377332222545484524a516601820761937ab136027894568ab9453a61ba4b8495c6ab8a112001511001489a3a21cc91b2ca552890b50c00c902b3821ad325bcd530c1ab213e45d5bac4149e3c5e460888008890008466664c89c95115910851e25c05481c840d85aa6e492eded51a8e2114dd9d96204d68e22849249249111111999bbada642ca39a222a33334c60880b984628a4b10c51849283e512db50c5ce5abd24cb65bd45355000000664ea894e4f702223770ed92c47558e2a2d61327427212e0974ac850c90b6484f90b0a930408892b1bd323abad4a2324cb8c400a9811a3124c8c5c04e5860bda9452c4db2152d5be1b1534c06aa6b486ccc8750b2c222ef08803404a864420ea914ce156c790b2f31698523678f152d72d284110929b3d33a2dae22232ad5d80b98298b1248158424c6651bc2c94db9b40b53e48da3e4b4a09239999111442ba252b43140888332de3980c905ba0a0b31d851234d459cb9cbad662dd44bd2ce4642d1000000442c910ed668662b912a45546e28c6b2172549612c07748b0c3082f038ae4e6d1400000088ba9d2dc1a9116244a08d53a12b93184c0c9584b81db2bd1c51a42b2430c33c506c6664564aaa898af18488280ead554ccc03040e562698074d448b12b926f70ed3436f31970a39352948248cce4c88891d552571ec9985816326005c80e5051b2ccc20931e926d68e05d5a261729ee986e29a70000001117536857722224ac9411a85326326905918bb09701b85467ab3a476452a8368a218888dce69d15a996a5cec40501194c60830cac0e1a569a4a9e2db105ea12c5e556de28555523334447479a4117501a30732682180550346a94b7892a6a789b9176691a28486124915911222a3a999c2cc300889a322bbb80c01d31090ca1385a1cd4632e3cdb563e2cd45dc2e34d3a4f102224ac94c6f2eb52c6aaaf202880506d04720221075798f6a5528aed659356f08c54d180000019924455ba2089c4db0a2d1cb8838b18329b215ca95c5244a9420d294c53b91c4104424a8d4c86b6b26d4b5602ee0682c84734575013194e6a536a8d02c70ea36cf9291022400122200111344442252853335a76011325a8601909b651471a2480423a8c6b9386b9b59c7ac7568ab729211200251100248911111999aa22c4d35188832d400d983538920c0143c9c55d32e3b2d24c4a2db3be0dcba480924e6466e84cab5558b110e222088918d6602b2192ec43087816f5158b34865682acc5678f6ca52f31540222aab21b421bd2988b33c00a014989190db2bb84d05e4b22c54bc2c0b25bd41a544c4000000444c6d36b1222f0ace32550874862ee00a4ce572ad0860a351470d2a8a2d06910224000a220009149444337365222658760112358b9016027a41a41874c09328cc65a29657358b799b5a68ab39411200211100208924b211112aa99aca40443bcb080901cb389a453a28591cdab5e53a0ab45cd0a63b54645c809249253111999aaa2242c433bbb81c2d5580a3843c893e195029a44dab5e4920d41358b2ddca8b5449ce0644448c74a8a76cb22310d202ee106c284330574c10b99472c6b68f3122b4ed36974914409112b1bba3dbad1a22b8880b302c219924a90dc04d63c512cd8d9c34d24dbc1b653c50cccc48692a6b334b2288c0300e964264208cce912138b274516b470f4f0b16276490c2240032220031123633222285445959962740a5910167097813b7a03c832498b8374a59bc6165a145b6a9b292112001511001489199994912aa2229ab120839c880ac04b90b42301d5e121aacde3b54b53d4ac0c3db53d24808880088900084421c4400019088a1198154a4e0e514a05eae94e444d4098f21ad1c59206ea5ea2d25e982384924b222171a55a59ddd11110804469a54888804cca6a2c1062891c1e2da46315f26cea4d6f1969b0ede92884588bbb11146685666a097a4223440253073a291608241668b7ca49243757c598aa3cb591b79620e62aa9ce660a81555045199911004d5de0498946191c002a462f0f1951ecf0a60a4ead2a650777748244497aa553103188163601460385292507864aa7b9437ba3a926812b95c65cbc829226d15b21a8e8670444000030cc8b159ee5c8a131e0414c985c4c18d16a60d932d66992a166082602c7c5635b2999611100002735222654a91837ca4810c42396497b08350271368a5b5a76b936b9831a9832528e30584440000ccc889915ee5c92a15e0418c931c558122692e54d8ec0566ada109660 []
private def s2 : State := ⟨[2116,2082,1344,800,6145,225,31],(readVec13 [0x9404902421208902480a30111088444122050908444212105050824410a0610288123201820c0854028414109804882421120888,0xd006103041810c04601248122090848221810a08482901440a1050425012409083201880c2060a901420a085022809402]),(selectMasks 0x1fcfc943fffd7a5f0380 initialPairs)⟩
private def t2 := readTree 160 0x801a4a10000252503000102800102400065420800094a2040004a4888888965159cccde55a701d444621222004c0e91c621888410eeb2dd254699e31a52cdaad6726d5f1b2a2a8333333457425222c6b842aa11115097701486a91a32703b08954c8a7bb26c5ac589b65694c81459c08488892d1954ce16566915ddc1a59806dccd189c1b09410f29616585e28e2532c6ea2732606ae91a804444442223a659a58668c1a11193533076108a32193044b29c420a8735a6b9781bc6b785756ba98c3a208889c9110ed58cd65d9d222282544404d02594a0460a810e72596f0d45a9def0d2aa6e1f19e2f2968035135534c1936aaaa4022299468580277631512a9c58080b3aa06c2948c1b374594a76b7614cb8c9e00000026b1ecc8d625498ac444630d196925e1c8c583005142532298de4965d6e8cec9aa1606e1ca7881400081200022924884888921294ccda1561eeeecdddd5806901924acdc098810ea6f21c65592a070c56b226255f29a4e802122224a47533369556c4993a7501640a482193a02204378bc7819567936c576a8b658c7b83960444444e4ed51114d5e029914880a411e960ea098440d1c556ca69b1ecda125edb1aae25e16505155552228433344478089346601b0367951ca6255023424b819a76a872b394b8ac78b96a9941c88c89d6651255995a2445e805412dccc98068ac9d20266071ae92d5e28ec52a1a54ea0e40000000a21431648c78622156953a32b67497250b0b390944a6281a84571621873581ac749020480004a4924444444888ac70e76b7388a66ccc2d34030814eae72c044608f397142a6f71352282d0b5762b192f4d44198999aaaba24ba2bd8ad58023834946091b500419e2cd15b8b1265cc0b22a645433c8d652ca0544524a8a68e66888f4acc0822026a14b0e4ce2c420a7749116752e58386d29195772cf969281b088899b2a2d55d4ac11153045b824b18c3900a09ade54ab6419142a3aa565b55e4ba49480844c446a7488ae6f06ae234c0d202e830596304840920f56c6b4f1336750d62cb3146f4b201b31b321cc21c62a32a808d300c13a1299288d34803c205e5cc521b960d3c4b5652dce59c809444552694cc889cdad81dc98e105006c0920e95d9a871e009acf2629ee1e512a56f26cc72930e6860800150800148800132c670e6ac884488f2028a0cb04c72414796c48892a30f5562f43072ef85172cf824924444244a88b86668aacf9776e6a8cd554030074d2560ce544086f2b382a92d0e3908e742b0f12396d57481111113222b999a22b402b9c4c00a01cbab0d0c511021c9264dabe3545bb549d8ac42bb4dbca00000012e3844e86310c222f2ad54a90668562a0e1242138c2e765148c528d752c70f4705202932b34ac99a95e1b21808ac00ca3a9a39258c35803b30653c929c341dca9548c0e5245148104800c24000000a296c44552eedee448b0f18d69a0a521d098005886e4694dd24ed505e1e564d169f20a60468cc88a44b06664ad124a2110cd2c02ee0d4886330295804777196a434f2f45792b174b2f978734304002a84002a4400299441444683223266301250897635759a414809c28132a6571b84a7b39627b877c108888892213bbb9cc4c9918224b3033d0192ac1b240b0823cabde11ac54d44965d31da95d4da4c1208000c10008910008654c94cd5d2d518990059c090cd4aa604c69c1b31d1a6152c95d86ae1a6122c9f049249199999295e2a5baca494a4cc33333660d43b80a905140cb31e5b9049c86259d430d3ada5ae52440abda3c35600cccc6b310b706aeeef26902202a4946824f72c200ecd8115306a875724b8494b6316f94f2421111122275487b55bb00000938ab7c6c9352a87404063179926bb19715b25c86ac483a663a475840a01c88c9115595a595445a264051029cc4c86c0a491e25d71a4ae99d229a2d4e0c5668e20333332229a54a589b2445166673a177701920cb518466334720890ab95ca6c76ba5c948185ba478ca0109111088aa1adc22e000004bba21da4be354351a83b90cc0c9014d2bb15b241d8d9a42d35e1c504e0ac6668aeceae8ee2287002a049064c436871410f52e7568b14ceb25832b123536d082494d1111aba2a241c44088885b31c64a832384b9090b316504a455a1a62bd41cdcae5d1ab9b5e428ce084666a856950ae22ef132028c0ac626434e725210b76f8a8c549918a294d16e51350c04bbbaa4da533233442b880a11a918993443852834e5943a5cd3aa2e18a40b4dd5ac30848888446121d316c001cda55a24f0295d28841ac92245ca655d8230de90d6198d2ea1d4640814003488002220cccc68ee866820304a84a2a84334c160ec6e546d712678b093162f52ee811111199a2a4aab298883d33b300a983cc0920b414901cadd3c5b3a2d1b52a5bc460d4b2480924cccccf729744eaaa40622088806ee602b3064824348cf60f0ad9868d934ae2736795112b456569381110918ac4bac40032d93019d3daa0b8331209cb43ccabd092504c02a50a921bc4c2002ccc86b270ac7112e2a0288476a4c50f2c1480d8b96a2e7430f552ea65570975308244444262753395868051727829601b03675134a874c40238ac759ab972258169915bac96a9212200044832b32192994318c80a239b28b990c4b052035e12bcd94a52b91c540acd43c06ccac66b34ef35340f0828d09202a04c90446022cd686f558f2b791726b15784ab03898f2033be3cc4a9b52199ba0888042a332a23ca809c9452910d83b024b1c983ae5c541a565c0de2e539355c5209281800081400081200032a1040004a51020002522222228549a533cb556c07115136664601a03379516682b043a2579c8b7a48a74cb4519689ba7c8c98a404444456515a8ccde55d589e1222008c0ed1e69c21860c30711499e2da528f0ad66a514b1ae9a601111113336759854666b3622207477028309b4752a721038ac616b8495a7b3895ac64a45bc89c49c0888889110e558cd5d611a1981444404d022d69d9c64810e694ae0d9e72e5cd2a56b21c6e9aa1668333233798128845b4a44241a11896067705ab1546103978a350a842b81a2c9b2654369bc2759b9a110955522aa10e0b0e999804452404d9dd148984695026942e9f22cd62cb24e61ecc8f05a6e25881400081200022910911122242999b52cba4b49bbbc008880d21dc329483e10aa1858638c36455a1b2de4d452b3e5cc50000000150c28506464a2236b2b14896e26c462c0f286138f14c8c77502b04b04d6f6e5142a3a222de429d3c9b3008ac80c311aa0b9300da25c05861d4b2d3c194c139d0cdc4e545102400025248888889d9154ccda15ae0620d111669c06c0e9d61a31248a40ec2945daae6e132a471add147269d6785311115538469bc732274763029a043825127701856cab8394642966a47b9b9c3a86848c000000219c4c960ad1844625328d6c48d4a8581e4ec27291619d6328518a18929edc62061113125256657392544430ab084237617a481a06909b9258b3475c35ab78c3269248815555419315aa225ab1808cccc13b00d023428a18cc95281245e5b3c38c95ab931e42b9d1e5ca1022224aae8c6e8e87402aa10486d052c1222b1356ed454e474870f268cb848f82492aaa92a1923333442440888b1999c4bd84a0860b910c982e01b42c4524de3cb5a1553de3922d5bd1d004444448f4a67288e22cf1202606f4ca8a30c244070098f5290d4b12e736ced4376a91019b0889aaa31bc545a2913cc2622015283a0b1894480e02bddda154db539c4e133541ce3a44a0666c26a44b08884b12ee2054d8d202ae0cf4268f21078c496a90a595312a4d951634731565282111111333574776aab3220689802b306857452902119376baa5649887a4396c5a892b45c900000002645445ce1e0919269a0a95d4e0c9800862705e091ce45514ee909ee05f8 []
private def s1 : State := ⟨[2082,1344,800,6145,225,31],(readVec13 [0x882440a121088842420a0a1048822410a0610288123201820c086022a01480a10504281130091048424111208884422141090844,0x24212088604282120a40510284141094049024412106403101840c15202841410a04501280528092048424112049014602221108,0x3401840c106043011804920488]),(selectMasks 0x1fcfe943fffdfe5f0380 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1344,800,6145,225,31],(readVec13 [0x8144092044c806103041810c046012a01480a10504281140498048824212089024482221108882428212108884241820a1048822,0x12209083201880c2060a901420a0850228094029404902421208902480a301110884441220509084442121050508244112085030,0x3401840c106043011804920488242120886042821210885202881420a084a0248]),(selectMasks 0x1fcfe9c3fffdfe7f8380 initialPairs)⟩
private def t0 := readTree 457 0x241800041400041100041200041400741201141101872911001d108045104000ca484007482011481000329282003a81008a8080c19494800014200014100014040014080014c40800242000a21000a20800c20800222000c0c00040a000408800409000209000a08800a0c000a0a000aa0000799400009200009080009040009010009020005400015200015020015010015080015040014c0001482001481001f26666068888a4aa4a44eb150ece20a8312c27443684e4986eb20cf9175904a14d214f6d3196c1538715375028080028100011442001441001448001444001422001421001428001424001412001411001418001414001520000508000504000f2a40004a04004a02004a10004a08004a40002a04002a02002a10002a08002980002904002902002910002908003e456120888a8e91d4d951a0804c8019e62b1ca209c2e9206cd71ad8d4526056ce591d4519cea66ae70508000504000501000502000429214000a12000a09000a08800a0c000a0a000b15020015010015080015040014c0001482001481001488001484001442001441001448001444001422001421001f2940800940400942000941000909b20ca11112aaa9999cbb21380b102bd021e2811ca41ad2338c65c8e45bb55cc0d33a0bcdc2535d2d00c80004a04004a02004a10004a08004a6a1e4c88891111d58c04881005aaea4b21c118d45e2e6862e54da61d45a8d5e720da8d923842800142400141200141100141800141400162a04002a02002a10002a08002980002904002902002910002908002884002882002890002888002844002842003e5111115548cccdca598199d440c4c85951160ec69142259eb2e6f200a9c9e8326e1c226994ade26881100081200041200141100141800141400162a04002a02002a10002a08002980002904002902003102000908002884002882003082000888003030001028001e54a000048400048200048080048100029777727a98144413b5102960345a7c70ca4b4826b89351129586a3318925ba783241656ba9024200024100024040024080010aa194aa194e35045083b044ba5be12a1ae5c891aa590b3891d4324b0941d2a0b2c10981001d8080448a4830002828002453000052080052040052200052100051080051040051200051100050880050840050a0005090005048005044007ca90400390200b2292444445575bc2633326562780aa12013031a894540a538c0745c7cb216898916a2b76b2a9758b6c94398ba826dd461d29d199aea954540d4810d8162b02596629ae91e2cc8648de26d06e50dc4a1a9f085258640006640002640015640004426266444508f2ab086aca0244080ac72f658c6b814330d48f6f033674894f02b2d12cf676f12830800330800130800ab0800221888182222333954756632a0152063a78849a2062603196ab574c159a4b748b197a57913484b79819000158400158200158200098080114821a800021bb3435ba2d90d153890ab199043845e04ada34d1c3b1d0a4acbc2a5a35cad4484a0830002828002453000052080052040052200052100051080051040051200051100050880050840050a0005090005048005044007ca90400790201122eca28888ecb2cb1383554728806a0461490d77581538e84d8e702a316cb2e4e26b451312e36c2493c308002b04002b040013010022141453877275846301202803647552c09a46a9a57183287194a5318964b17a36996b8610600050500048a60000a41000a40800a44000a42000a21000a20800a24000a22000a11000a10800a14000a12000a09000a08800f9520800f20402245248088844456d06a6ace640f420a42e6e2979225868470c8170b2e77140cb340b12ed792950ad353412222111199aaabc3480901c28ca25aa01c8329b0c563cdd630c5bcdd4b8b6415233b2c6066664444888cb12a2f4024402810686e526a92b12e2d57722d4af0ed6b1934d5670ad0f1c19999911122232bb83d0a80a020b1299c05123843cc2d35e565b8ab4da8b64c5364c1a4c1490c1000ac10004c04008649554d11089e0dd61004900d85d669810a296c2069d8d24ee585e29e2d4c944a59ee722841800141400122980002904002902003102000908002884002882003082000888003030001028001022001024000824002822003e52904007130444666caaa8caf4e8446a38e1202c6028f254a1470447960a30cb2e95974ec913142d6e9712d93794448100009267222a35346535870880130481187a906248b092cb95a6137443c5877529a645b7399a69008ccc94995dd165da64a445c056005184cc8289268ef0252596de2a1d69ae484caedd610e312584a0800ea04022a020306520a000a9000028400028200028080028100031482001481001881000484001442001441001841000444001818000814000811000812000412001411001418001f2a41001e408046404060ca33333375552422424452975b7b19001a609b80b32c5443a3028175a6b9674218ca16a97b8c9c61ba78c84aa242000241000240400240800109111111999d3a32aac9a80b184228d1381a91050bc35a64c238d34e64a38d35d5b4a3ac4c2ca042228444466670d30d246eec032e06aeb6236414461068d314b97950d68b308d2b4f8350e8c94538284000282000280800281000214828002252080052040052200052100051080051040051200051100050880050840050a0005090005048005044005060007ca90400790201190101832a088888cccd11319620d9d858060c091ac0924e2c811e5586b230656de29685f2da69705d26ea5670111123897344443666017804606511a8b04a237564923897ba55893a2b79b7a35c22468c0ccccc88896111d94915dc05882105e4ec0b30c12455d2a1a9618526e3055a6e8da6d5ea164841400112904002902003102000908002884002882003082000888003030001028001022001024000824002822002830003e5482003c81008c8080c191111110000b496222228856283c9201480b713465ca97ab57643cb74a59639536a7b47309008cccc888a190955405240d5c54e2880c186611eea6e1c5a91e052a5ae5195cda8a104c0800ec040224520a00089482001481001488001484001442001441001448001444001422001421001428001424001412001411001418001f2a41001e4080448911111999c2a2522b259bb8d3c400a9838bb415e1811e01225cb0d2c0c2a4b3d34d3c2de4e15d35ca51042e8444466674b4a4631002f006d30af4841646126a8352d0ed94a37282c90eb92ae949652420a00089482001481001488001484001442001441001448001444001422001421001428001424001412001411001418001f2aaaaa495466694e12f0e6822202c0d846e2b614640952e514d79968d3145098e572ca292717273420a00089482001481001881000484001442001441001841000444001818000814000811000812000412001411001418001f2eec34cb0d2599748888881327206aa170692e2159055412d91664a362c712e448d02eea42d6429382504007502011229301008a8100c91442001441001448001444001422001421001428001424001412001411001418001414001540019520019604007f2a21000e20802c8a4a41001e4080448a528003324003340800f404023204033202032c4a884891511d59cccced16261c04c0c601d890290eca62d1f0aad65a05d51a32661849d696e5ab272a88920019a04007a02011902019901019526626644450a9294aeb060284020ed06d45247661633094acf6eb4912d362ae708b2c8f553728502003d01008c8100cc8080ca188618822223339547a5462b0172013b508c092c62a831679a5b49ac684574ba1978559a3464b39a24040644911111999bacc2a3ad5b259d2280b9808d3411401be31585e250acb43dcad423b2cbda14c35625cad00a81001e80804489311119a9bbaba22329c339b80a021084492d01a5939e1bda8b544945d28b64b0adcbd45cc24b9ce088886a6ed244506ecb0024042a20c881265148f67338f14d6af4c32a70b675294ec512f1c2520800f2040224549000cd02003d01008c8100cc8080ca9a11115222243446478343301420639809102a6237a4b7c6a958cb3485768567bca9a78b95b5798281001e8080464080664040650b333319111423d2aaaa8091021a28d33902b0539c48d5e5423e49d8dbc5264dc8c399dac71202032249c5d08888cccdaa5aa4e4405e01916541ccb0acc08ec69b2151906a5e16186de6a2552d2ca502661422223333a97a97398101280965a50632cc63043419a78b57b89145aba1745897b464b3961900015840015820015808015810015500015480015420015408015410016891115122a232b31999c22bbb00c019084b095021d93221b4a8c53e5dbae4b54542cdbad5c3cbca4e0a04032251080051040051200051100050880050840050a000509000504800504400506000505000548006581001d808047ca8840078820112284444ca5e156e1daa58d51111115da1404881c119446a72e10256689ed8f32e9a0c9e0dea572ce32e58ed2a8333334a95429624442727541111016502037113c98403bc942ab68bca896578596b2caa598768749e148005681001d410055408055480015420015408015410016090911222229cc529cc92009a0280bb41523925015d8ab9cc34c0ab139bc9ab53449dbd34480c0800ec04022a04032652442001441001448001444001422001421001428001424001412001411001418001414001c2a21001e2080448a4a41001e4080448a4a81001e8080448a18b9991112aaaa2223b19400b100ac501a281249da28c355be4bc8dd341d5bcc1b664b453dc2cd04332e444caa6666a90026062a811240c4734f2b28c2eb142f14c9976d50e4d56e90e9718138cc1113b29999aa3809818d205c90311cac12e4bb52c24ab0c23d0c5233e5e414c2dc6030b0644448888cac82eae03840680ed1324c50096a2f0734634d8b734eb23076d3578a7692450a3191114a3b2aaa33000a30091298404549c92b62d4db0bd21c38a65c49a38dd6534ba59dbcc04ea2844446667156a8c554a202f2146d4cf67240d204697302b8d82b508cf0836f94b0ea89853022221223c334444755666665791013308446702035b254a187c95b8bc91a37c2a1b879596bcab859c0ccccc88891111d95d5d8048815105e0f080c0d1585eea6206db2696e59461ea6e1aa1a30508005502005504005326666664444c888aaaa8e48d22002a412903007744b8780942d1692f39634ed16f2d94f8d1574ed38221000a20800a24000a22000a11000a10800a14000a12000a09000a08800a0c000a0a000e144847c6a55366a872222201111065404ab132b2149062831068c9a537576c83a9453879ba75ac9897ca411080051040051200051100050880050840050a00050900050480050440050600050500070a8840078820112292222221999c529432bbb928088809980bb38a205994dcb155e44ac64d132dd4935ac3ac4e355e3ce026f2a2222444a8606e8d24c41910d220c2515928774a0ea6f529617480e70b4e64a97144911112222329c9c2b088880cc51838409124a1541b3dcabb62cd59dd29b3c4e33c2d5a2c80a1000aa0400aa0800a641a519800008889501e1c4650c6b099d58580a0a8eea255320e69d1954d1ea256ce12dc2384c0800e252442001441001448001444001422001421001428001424001412001411001418001414001c294420038949482003894444446666a90e8aa8ecd0e6c34ce002a6082d2057366b984e4102ea92d154c923178964eb30ed5379154c20cd1a22211115c2b9d238bb380c300b93ad5ce2014821298dcbb4534c29e5e345299c2b5c9e24d08acc88885244b2af156eeee202860a24f0d2d880504e144736b914c7234cab4d67943277070f3011999111322da2a53ad14c4a80a401b0cb9d9815b3e4816450a4bab34250adbe2a4c1dc355394c04444466668c88b6d08c82aaaeeec02660e32b0e48604b40494c338b1718d63493744f3192d174f894044100589222723333455554456a67361660850173021a69b20a34c4382051845967ac86b97ca472897a8bcb95a2088888cccd151d51172d9cd04441969806201448598830d2a48ec11ee171aa6a572de1aa5f31e62ea5ce98442001441001448001444001422001421001428001424001412001411001418001414001c29442003899444536a2523834795511166666301202570164b3290434877b8914aca93875b286ca5b9cb87aba6a0048894cdd110de49e665d185804c10541658a1182e890edd8608d5a9e62f229c9a9e4d62e26501121353344457989776733532024045601731a460b98139cb5286a6257a98b85a4ca2b169839611080051040051200051100050880050840050a00050900050480050440050600050500070a510800e240444612200010d5532cd6ec08889de6a18e5ec85c4a03205f0f25296d9a14e52ad084c16695b131828800000b66311135442785512227849c6813520756120b76a9834b652459ab9a0c13b34a9c2619611111122a4329c25b2bb8bcc4200a81a0b13c95021d81665e4d0b299c8a3ab45e3cb55c4ae3c4b140800ec0801c45dd950910ca58c900490160dc65e25018d28186e60d495c5a8a2714aa29da965f8442001441001448001444001422001421001428001424001412001411001418001414001c2f0ccab377388f0b6c420444402222070e07548b2642d216ae4c16a366950d92f0b68ecf8314892759025954248400748201122941001d4080448a422001421001428001424001412001411001418001414001520019604007602011502019c2a11000e10802c8a510800f104022452222222333957aa45745cb963888480b1b501a30786b82c403a892c20c1597bc647c5419a64915a6876a953bb67b4155554888d19d1e10e65a0a444405080d86856940af14a6431ecd269a2250d9ee8def12299c61628e80222222a457956333957ab11518884801a0379108621c302c23b6ca95b477b95c46a4951a67836a4bc8b6a808886495115aa8ccd15a61c1dd9ceaaa40540d89f29c9010eac210ab056da12625945f2ec5a5e062548ef26b02222227456c56333857ab46a61159989401303871b9621a03c02c246c5789b4abac584674951a6789ab38b5ae1840015820015808015810015480015420015408015410015220015208015210016c9111112a9ba32321b9bb00ba8418d40959284b29904cb1a43dd24bd0b45da3d4c2dca53459ca0c0800ec04022a0403265211000a10800a14000a12000a09000a08800a0c000a0a000c1508800f08402245288400788201122929040079020112292a04007a0201123066626444a8cacb08e84a03040693407734508c60ae38d13758c8a2f302acf5792962c4ef2b2c1b4d419b3ba222b38098112a80e5581a43a4390b3cac545490b5ab59bc930d21ca4644076b30666cae888aec02a044e20d66806909368f2c34b0542a52ed050f22cb55927517140c2c1911222242b20bab80c101a03b41c9253024a8bc5b558d362c9e3acb51c14d0da9dbc8044c446668f32ace8e6a8aa02e61082b6455260f0052c28b173572ec2850b1758d42ec7750b28199b19112a453ab54a14aa480d10420cb9c3015e618434ab8d45b8a2dcd35e0b1a2bd3965c2cb084444450d18d9695c88888e5c22902498a24450042d8d6722add30edd5aa0e9d6f26d60d31d8a602222233344446577765013308441792730202491865acbba65197856178ba9b235a868a1290400712424444667490cab6d80028ce0266a8140ee4526b057959228ed05028d752ed1368aad02733493028aa9199a2223cb41a0c80a981213532b81ca5e02448bd32953dc128c5d33bcc09b154c6066666444e90ccae92492802e4108a36a620579461934ed098b0c2af37530f4d6c65350d1c290400790201122424444667490ceb511400290c0266a80e0ec4526b05794ac392e854292d78f930834cad0733693432e482a1aa193bd94b3aa0c1d0d201544b8b3cde0bc92c259842a61904b1c03d91ab05ac7140800ea0802aa0402aa1000aa0400aa0800a91000a90400a90800b2485dddc89599995d40048d100c225dac981e1d90d461e6aa6e054d066896c6ae608d2a2842200142100142800142400141200141100141800141400182a11001e1080448a510800f104022452520800f204022451c6220ccd1115d818664004cc8a6e561000d229c859e9626184a5d6ad72859cb29acd16f248901019127122a66688aec0cc028044ce4c2780690b6e3192b750b362f45148ceb28f46cb57082c3bb999aa33a3023200a8111c8a39e01ac63d3458bc940b54a5a940cab55d5a1d9544000000111086448e42222c3116f2ca42010c6126a9578e8526f4b756e4728b66a9134e518208888999a2243194c813c012182b3acc0c81a0d09532bc5cd92be3455c53cb35e11a54dc806eb332888666b0c02b80c500288454c62d2008712f794f2b0552a42ed71782ecb5168b79524502003a8200aa8100aa84002a81002a82002a44002a41002a42002c90888185454540143237623980b706a861a29534529b14675b6a4971c852ca77c1302003894844002842002850002848002824002822002830002828003052844007129288400712888888ccd52e11a5691a8d9859a2216c050c1459e0b0a4c2c9a832ead64531c611659e9e5690ae31ce69e2a84222249453333535a71778935901a6071276923404c80231853967ab4951a68cab82968a5b4b749c088888ccd15995950ee0d91dc2220055c1045e20980e6b0aac1a7116dda9d51a60a922f286d4e670e8022222393455864549683616608579014305126782b03cac2ab051845967a7a94183cb769a894b7ab5a2088888ccd51651916219cd985821d4068c14519f0880eeace0815f290626c611659ea6f1ca2699e2568884200b48200148800148400142648446ac8cc72aaeac222b2027409043205634d084ae0d4b728f91482ce78e4a7718e7531732c244002a41002a42002992222233485554548b6777165460133071879622a309b28065a8651b949b8456acac721b943ac789c10880050840050a00050900050480050440050600050500060a508800e252510800e24d9555110ce62a194186441ca1c00510885c5d4ec10e142b095a45eeaa6e1db0a7294dae3250eaf27800000b661135442585512227849c3873520176120b76a9834b65c25a94b3091a9146ab965920000016c8450d591ce4c48889e5232a454c801c84c2ddaf1525a2aa24d2d95a282116c721865022222333545488ab3789005401a3671417020639c2b8cb91548a686b47a959a2b785639c75941208005220005210004c808c1a2a534a2cd42aa80a3919315a8853833861b3cd5a194631da8d4ac26448a51dc45091000a90400a90800a641dddd5152221524459998050c8c60859c1981dc232ca6854d170e692caf15ab0a516ae23842200142100142800142400141200141100141800141400182a1080684a3332686877ba4c7ca4444408888216110135056148318290c7bc90ab26a975c546b93c83a2ba79b62524a8120800d22000d21000cc83332c4222aaa2c1a3bb80a9919091bb05b8334ad0424d09bdcd2410dbaa34a0c55d44c6091000a90400a90800a641ddd155516221162458d980548cc48a19c2981ec21d172e4c529aa6d50e99e506e4aaea2404a0800e25211000a10800a14000a12000a09000a08800a0c000a0a000a9000cb02003a8200cd94a11001c4a510800e251111112a4aa3e199bad4b653a888c4244400981ba8c4314d01d81615ba4a8d33c5d22be34e5d4a3364a59b5c5804444448b68aec666af52f4a231091002606eb2210c50605854f428af8d692a34cf0d956938d296736d481111112a5aa3b199bacdb4ca889c24400d81bab8c431501c016153a4a8d33c0a2e35b54da6635a51e54d30444444a8ea8cc666eb14d94ca2332930026070ae372c5407605858c92a34cf1748b18cf930e95956716950421005892222229348688433a36646a3111701950785a1102294a8c30287a48c65b6c714ac7a3b9b5946cb63a0121a20a1b9c1544c4abde49c091112d00bb02c34b1522b815a2865609c3d3255c48e1a9653a0b9e5adcd20c2001d40800ec0801ca4001d20800ea0801cc488888954d199190dcdd80554210c62a84942498dc19a4d21eaedc629a52de25e56a6ce306040075040192290880050840050a00050900050480050440050600050500060a508800e2528840071290a2223088cc1d5cac5091111299a824381c9139a230814865534de43abac4b565d9e3c362c5b0b50d0066666444e932caf524cf0c034410282d6660578b6132aec95710e2ad34994e90b8a46b0f20088888a223bb99ab1111142b3841a364101038a4d0d3c5ce51ab5b429d4e4d359aa1d2dcad94b0222222666cc8af2ae6c445091004e136c6a41020729634c93596eb08e551748b8f32ad48714730088888999cab52bc2c911115222022843649902081d5b89d65cb3ad4342bd4e5cb5c2ba15e3994d04eeeee448888b348cb311036024c0c687310f840ee0a836cb3587234b054a32d77464b8769282a8b3329d0e4adc181111a5335013ba2280942333e02c305e51c48a4d0de1bae11dd4c5e1dc8cc08440028420028500028480028240028220028300028280030528440071294420038944444446668f50a6a8aa0c22202e60c8b0a258072a56d229516f568ed9132f578d136e68d1328000000444192ad490888b0c43b94b210843303a29dd149dd12ca3ca2dd1d9a4c2db9c4062aaa4888666a02ee110c0268c42f04f0a08716b5632ea4cd34f19378d4494c736573141111112432aad4820b199980c01ba4aab99042e15c8a3dd34650a34dbd345bcd0a1cb3c60a4caccea8a86682231202e746416462d610ca14ae5092c834e70d134e988f24b36b0c2ab3332baa3219a0c0bc380a9818bc918b3b85304e153425c5094a5ad49a525ac14614509211000a10800a14000a12000a09000a08800a0c000a0a000c1492492444e446668aaaa8b34d06c2ccc10a02860e42d304e069056d80a308b4cf35792856f359131427756b4011112221abbaac33a442880ba0190b4491824d521903cd1a8b3de2c393545cd8c2b5354c7044446886eeeaac6f4cc6cc02e0b3028c05208b508e4af56702ec8b27056347792255112920211114a219a9a9a9d4440bca9c80a304389434920613859dd4a8e23d5cbb10a9b44b3d2da541cc044444666aaca8a8acc688820d3402a612e309144071654ce0ad48f73724cf52cb51782e870f733408888999c4aa2a2d551d111333430129844921330c9838bd0655a42e54bcdc0c2ba5b3a4a9dbdb4e0444446668cccb0a94d46a8aa0ef002c608e32b0e4077972c40d568a2d1392944e3512963470f2b381a1b229bbbb1c2c2b888c2ca180b012491084a663d03c543ad8b49a5429cdc2b211b5bd2cd5cb086888aa4504646514eee326428202aa0e6d0f728ca19490184838714d336e9704d942d52a74e53419a321abbbb1dc432b888aaaa4480b0121910e2a504b9845c3a4c5b6516542b258cacb55b9cbe4d084400284200285000284800282400282200283000282800304a28cc89e5e2956c4444400000d21cccd92b1a090040e4c9ac8c5932e165ea142a5d669ee1d16b0b2c690422001421001428001424001412001411001418001414001839845712f532f51542222200000b0ecaa86d468e48c2052a73462a4150e2596f216508ed14acb17280394c003 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := []) dictProof t7 s7 (by decide +kernel) (knownNil 7 0)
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
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 7 0))
  clear h1
  exact h0
end SupportCertW13_H222d2

open SupportCertW13_H222d2 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222d2 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222d2.solveLeaf _ initialCheck_H222d2 SupportCertW13_H222d2.v0 L hsize hlin hL3 hhas
