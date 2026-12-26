import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1` (`n = 13`, 1x5+1x4+3hit4+tri+noR+no0).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222d1a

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

end E19MaskW13_H222d1a

namespace SupportCertW13_H222d1a
open E19MaskW13_H222d1a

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 800 then 38 else if m == 1344 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 800 || a == 1344 || decide (rank a < rank 1344)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 800) (hne : a ≠ 1344) :
    rank a < rank 1344 := by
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
  (s.fixed == [1344, 800, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1344) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 800 || a == 1344 ||
        (a &&& 255) == 0 || (a &&& 6144) == 6144 || (a &&& 1) != 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 800 a) || !(compatible 1344 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 800 p) || !(compatible 1344 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ (t₁ ∩ t₂).Nonempty ∧ Disjoint (t₁ ∩ t₂) b₂ ∧ (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧ (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁.card = 3 → c₂.card = 3 → c₁ ≠ c₂ → Disjoint c₁ b₁ → (c₁ ∩ b₂).Nonempty → Disjoint c₂ b₁ → (c₂ ∩ b₂).Nonempty → (c₁ ∩ c₂).Nonempty → Disjoint (c₁ ∩ c₂) b₂ → ∀ b ∈ L, b.card = 3 → ¬ (univ \ (b₁ ∪ b₂ ∪ c₁ ∪ c₂) ⊆ b)) ∧ (∀ s ∈ L, s.card = 3 → Disjoint s (b₁ ∩ b₂)) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, hb₁5, hb₂4, ht₁3, ht₂3, ht12ne, hb12, hdt1, ht1_2, hdt2, ht2_2, ht12, hd12_2, hall_hit2, hno, hno0, hother3⟩ := hhas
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
  have hf0 : label g b₁ = 31 := hf_b1
  have hf1 : label g b₂ = 225 := hf_b2
  have hf2 : label g t₁ = 800 := hf_t1
  have hf3 : label g t₂ = 1344 := hf_t2
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 800 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t₁, mem_filter.mpr ⟨ht₁L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 1344 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨1344, mem_image.mpr ⟨t₂, mem_filter.mpr ⟨ht₂L, by omega⟩, hf3⟩, rfl⟩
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
  have hm3 : 1344 ∈ big := by
    have hr : rank 1344 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g (mem_univ _)) h3_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 800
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
        by_cases h2 : a = 800
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 1344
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

  have hno_255 : ∀ A ∈ L, A.card = 3 → (label e A &&& 255) ≠ 0 := by
    intro A hAL hA3 hz
    have hz31 : (label e A &&& 31) = 0 := and_sub_zero hz (by decide)
    have hz225 : (label e A &&& 225) = 0 := and_sub_zero hz (by decide)
    have hd1 : Disjoint A b₁ := disjoint_of_and_zero (e := e) (by rw [← hB0_is_b1, hB0_eq]; exact hz31)
    have hd2 : Disjoint A b₂ := disjoint_of_and_zero (e := e) (by rw [← hB1_is_b2, hB1_eq]; exact hz225)
    exact (not_disjoint_iff_nonempty_inter.mpr (hall_hit2 A hAL hA3 hd1)) hd2

  obtain ⟨B2, hB2J, hB2_eq⟩ := mem_image.mp hm2
  obtain ⟨B3, hB3J, hB3_eq⟩ := mem_image.mp hm3
  have hB2_3 : B2.card = 3 := by have hc : count 800 = 3 := (by decide); have := congrArg count hB2_eq; simpa [label, count_encode, hc] using this
  have hB3_3 : B3.card = 3 := by have hc : count 1344 = 3 := (by decide); have := congrArg count hB3_eq; simpa [label, count_encode, hc] using this
  have hB23_ne : B2 ≠ B3 := fun h => by rw [h] at hB2_eq; have := hB2_eq.symm.trans hB3_eq; omega
  have hB2_d1 : Disjoint B2 b₁ := disjoint_of_and_zero (e := e) (by rw [hB2_eq, ← hB0_is_b1, hB0_eq]; decide)
  have hB3_d1 : Disjoint B3 b₁ := disjoint_of_and_zero (e := e) (by rw [hB3_eq, ← hB0_is_b1, hB0_eq]; decide)
  have hB2_h2 : (B2 ∩ b₂).Nonempty := hall_hit2 B2 (mem_filter.mp hB2J).1 hB2_3 hB2_d1
  have hB3_h2 : (B3 ∩ b₂).Nonempty := hall_hit2 B3 (mem_filter.mp hB3J).1 hB3_3 hB3_d1
  have hB23_hit : (B2 ∩ B3).Nonempty := by
    have hnz : (label e B2 &&& label e B3) ≠ 0 := by rw [hB2_eq, hB3_eq]; decide
    have hm := (inter_nonzero_iff _ _).mp hnz
    rw [← map_inter] at hm
    obtain ⟨y, hy⟩ := hm; obtain ⟨x, hx, _⟩ := mem_map.mp hy; exact ⟨x, hx⟩
  have hB23_d2 : Disjoint (B2 ∩ B3) b₂ := by
    refine disjoint_left.mpr fun x hx23 hxb2 => ?_
    have h2 : (label e B2).testBit (e x).val = true := (testBit_encode _ _).mpr (mem_map.mpr ⟨x, (mem_inter.mp hx23).1, rfl⟩)
    have h3 : (label e B3).testBit (e x).val = true := (testBit_encode _ _).mpr (mem_map.mpr ⟨x, (mem_inter.mp hx23).2, rfl⟩)
    have hb : (label e b₂).testBit (e x).val = true := (testBit_encode _ _).mpr (mem_map.mpr ⟨x, hxb2, rfl⟩)
    rw [hB2_eq] at h2; rw [hB3_eq] at h3; rw [← hB1_is_b2, hB1_eq] at hb
    have hchk : ∀ n < 13, (800 : Nat).testBit n = true → (1344 : Nat).testBit n = true → (225 : Nat).testBit n = true → False := by decide
    exact hchk (e x).val (e x).isLt h2 h3 hb
  have hno_6144 : ∀ A ∈ L, A.card = 3 → (label e A &&& 6144) ≠ 6144 := by
    intro A hAL hA3 heq
    apply hno B2 (mem_filter.mp hB2J).1 B3 (mem_filter.mp hB3J).1 hB2_3 hB3_3 hB23_ne hB2_d1 hB2_h2 hB3_d1 hB3_h2 hB23_hit hB23_d2 A hAL hA3
    intro x hx
    have hxU : x ∉ b₁ ∪ b₂ ∪ B2 ∪ B3 := (mem_sdiff.mp hx).2
    have hx0 : e x ∉ b₁.map e.toEmbedding := fun h => hxU (mem_union_left _ (mem_union_left _ (mem_union_left _ (by simpa using h))))
    have hx1 : e x ∉ b₂.map e.toEmbedding := fun h => hxU (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simpa using h))))
    have hx2 : e x ∉ B2.map e.toEmbedding := fun h => hxU (mem_union_left _ (mem_union_right _ (by simpa using h)))
    have hx3 : e x ∉ B3.map e.toEmbedding := fun h => hxU (mem_union_right _ (by simpa using h))
    have ht0 : (31 : Nat).testBit (e x).val = false := by rw [← hB0_eq, hB0_is_b1]; exact Bool.eq_false_iff.mpr fun ht => hx0 ((testBit_encode _ _).mp ht)
    have ht1 : (225 : Nat).testBit (e x).val = false := by rw [← hB1_eq, hB1_is_b2]; exact Bool.eq_false_iff.mpr fun ht => hx1 ((testBit_encode _ _).mp ht)
    have ht2 : (800 : Nat).testBit (e x).val = false := by rw [← hB2_eq]; exact Bool.eq_false_iff.mpr fun ht => hx2 ((testBit_encode _ _).mp ht)
    have ht3 : (1344 : Nat).testBit (e x).val = false := by rw [← hB3_eq]; exact Bool.eq_false_iff.mpr fun ht => hx3 ((testBit_encode _ _).mp ht)
    have h11_or_12 : (e x).val = 11 ∨ (e x).val = 12 := by
      have hchk := hchk_11_12
      exact hchk (e x).val (e x).isLt ht0 ht1 ht2 ht3
    have hbit : (label e A).testBit (e x).val = true := by
      have htb := congrArg (fun m => m.testBit (e x).val) heq
      rw [Nat.testBit_and] at htb
      rcases h11_or_12 with h11 | h12
      · rw [h11] at htb ⊢; have ht6 : (6144 : Nat).testBit 11 = true := (by decide); rw [ht6, Bool.and_true] at htb; exact htb
      · rw [h12] at htb ⊢; have ht6 : (6144 : Nat).testBit 12 = true := (by decide); rw [ht6, Bool.and_true] at htb; exact htb
    have hex_mem : e x ∈ A.map e.toEmbedding := (testBit_encode _ _).mp hbit
    simpa using hex_mem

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
          by_cases h3 : a = 1344
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            refine Or.inr ?_
            obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
            have ha3 := hother_3 a ha h0 h1
            obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
            have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
            have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
            have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
            have hc2 : compatible 800 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
            have hc3 : compatible 1344 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
            have h := hcover (label e A) ha_lt
            simp only [ne_eq, strip_zero] at h
            rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
            · omega
            · exact (h (by omega)).elim
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
            · exact (hno_255 A (mem_filter.mp hAJ).1 hA3 h).elim
            · exact (hno_6144 A (mem_filter.mp hAJ).1 hA3 h).elim
            · exact (h (hno_bit0 A (mem_filter.mp hAJ).1 hA3)).elim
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
    have hc2 : compatible 800 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 1344 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 1344 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H222d1a

namespace SupportCertW13_H222d1a
open SupportCertW13_H222d1a.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xbca9876514320bca9876532140bca9876541320bca9876542130bc9a875634210bc9a875634210abc8967542310abc8967542310abc8976543210abc8976543210b9ca857643210ac9b865743210bca9876521340bca9876512430bc9a875621430bc9a875621430bca9876532140bca9876514320bc9a875632410bc9a875624310bca9876512430bca9876521340bca9876521430bca9876521430b8a9c576432108ca9b657432108b9ac765432108b9ac76543210cb9a875643120cb9a875643120bc9a875631240bc9a875614230,0x9cb8a57643210ba8c965743210acb9867521430bac9867521430ac9b865741320b9ca857642130ac9b865742310b9ca857642310acb9867541320bac9867542130ac9b865743210b9ca8576432109cab856732410b9ac8567243109cba857632410ba9c8657243109cba857642310ba9c865742310ac9b865732410b9ca857624310cab9867543210cab98675432109cba857643210ba9c865743210cb9a875634120cb9a875634120cab8967543210cab8967543210bc9a875642310bc9a875642310cba9876534210cba9876534210,0xbca9876531420bca9876524130bc9a875621340bc9a875612430bc9a875632140bc9a875614320bc9a875624130bc9a875631420bc9a875642130bc9a875641320abc9867543210abc9867543210cab8976543210cab8976543210cba9876542310cba9876542310acb8967521430bac8967521430acb8967541230bac8967541230acb8967542130bac8967541320acb8967541320bac8967542130acb8967543120bac8967543120bca9876543120bca9876543120bca9876524130bca9876531420bca9876542130bca9876541320,0xc9ab856743120c9ab856743120ac9b865742130b9ca857641320a8cb957643210a9c8b65743210c8a9b57643210c8a9b65743210b9c8a57643210ac8b9657432109b8ca765432109b8ca76543210bc9a875623140bc9a875613420ac8b975642310b9c8a75642310ac8b975621430b9c8a75621430ac8b975642130b9c8a75641320ac8b975631420b9c8a75624130ac8b975641320b9c8a75642130ac8b975643120b9c8a75643120bc9a875631420bc9a875624130bc9a875641320bc9a875642130bc9a875643120bc9a875643120,0xc89ab56743210c89ab56743210c98ba56743120c98ba56743120c89ab56743120c89ab56743120bc9a875641230bc9a8756412309cb8a57642130ba8c9657413209cb8a57643120ba8c965743120ca9b865742130c9ba857641320ca9b865743210c9ba857643210cab9867542130cab9867541320ca9b865743120c9ba857643120cab9867543120cab9867543120c9ba857642130ca9b865741320c9ba857643210ca9b865743210c9ba857643120ca9b865743120c9ab856742130c9ab856741320c9ab856743210c9ab856743210,0xc98ab67543210c89ba67543210abc8976543120abc89765431209c8ba76542130b98ca765413209c8ba76543120b98ca76543120cb9a875642310cb9a875642310c89ab76543210c89ab76543210cb9a875643210cb9a875643210c98ba76543210c98ba76543210cba9876543120cba98765431209c8ba56743120b98ca567431209c8ba56743210b98ca56743210ac8b965743210b9c8a57643210cab8976543120cab8976543120c98ba56742130c98ba56741320c98ba56743210c98ba56743210c89ab56742130c89ab56741320]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s11 : State := ⟨[2082,1344,800,225,31],(readVec13 [0x90848224092028c044422111048814242111084841414209104482140c20510246403041810c045402901420a085022601220908,0x3401840c10604301124091048424110c08504241480a2050828212809204882420c80620308182a405082821408a02500a501240]),(selectMasks 0x3fcfe943fffdfe5f0f80 initialPairs)⟩
private def t11 := readTree 754 0x24200824101411494100414080a08a498100418080a08a502400f024040452824000822028229422008421014114a2100422080a08a4a4100424080a08a495020085010141121114333378922228b5c54790b010651ba791230632940c3c9476b58a578ba496cb9587a464a1878253ca800446612d40001521dd94c86899a0cc8450ae417024312ad61d8de691a0d4626ad151ecea55d826844c22666d2e44452a90a900260a9900e364c06527505628d34af1172ae8d4b348d16f62f8e6b59341098a224b411129b380a0129b5040c0b821125e5dbcad3418ab1cc539dc4bab53ca1bd1470b2d24444868686f0ae8822220240a142e3387853046c92cb9516ef148b6c6b2d56f907708ce4916d402aaaaa2221111bd5c3b121088880a01b00b92a8ce2012c15349dc63e4349bdd1cc5633dbd64dc5a1c5520528244452aa666c8e912a0b54202069134eb8560c4736146b912ce8b6e368d1386c2f94c2f4b085179482a04010a0202822899d48889a551125eccccc804110680f22558090f08cf22da45d69585ee2a5c56ea5a299611ee8a70b8c83aa5b765c911110420631a9088702ab1719246a93575847693bb374562c548a652139001e488ae0001d6d519c648551628da80c481c92c71a6de14d1da54d2a0aa5a0cf2001d22e404a4100424080a0898888ba5d9231919a92a5553528084bc0d03c09e598529aa314dbc665a12b1c923564bc4e212b5943252042224444e7128f10eaaaa02c88062a0a2e6572405494f26d96f66994d2d02b58d2f50712d452c108891113c1c3a43d2aaa80b22018a828c594d9015233c1d4e4d43e1b5c39a5b54c8ae39b594b09482008094e222286ef46c444468b4cac0aa6a40204882b1123614e4d60cf98f4709374c68eb126cb391378714c537554222223ccc9114355435aabd28188319229823814d5cc930bacc5d4655ab0bab38c58c1963dc0ca4e0000044448ed776a78e7250870254b82f02810b4507258134c922ea78eac172ce874c7492f66ac1380000111121b9ba1b25ba9421c0955e0bc0a8035142c9584ae21cdbb521c8bb29ba4ad31e05b2d24e0a4100424080a08a4a8100428080a08908889999b4c211123b2ac39b8098230bac8095599659a8543b252c9264d433aacc323e5dc4d1325cd10422e888aa444526d4eca0280c26b50024068524952b96d26f1553670cf82d4b6f2f0a8f0b7280888911132a1832aa1c32a459518564038cc1090c0cba31a84d1b2cda03daa31cb83ab2491a34c088888d332c450f504f4aacb006214648a609017318b254ed2a43839476ed0e30ad596ec3784369382a8a9111199a43cc3a3594c0809021b64b02a8511dd1659b8c5d24b238c4b2d438e22d3cb29a53ce004444888772a779096b5306b0cccd758042ea330cce441080c0789574730a2ea37147399286ad8372f4f794960288401088202822a4100424080a08a54080214040504509999110cce06d55699e4c080516241cd916930c1944edca29b24b2861e6e85eca6322acdad672703681447833369755760120425790baa3043848c3b127695ba6a8917251746a915b38524c9010dddd1108899a1e694e254c4100ad595d209195dc864e9ee328e2f24418260c72ea49b2841a5836b833369c447555764690102321507283a0348b454c816795a2c89b176a9a468519bc765ac960c2941925a94ccd19dd51d9e1204084c82df2041aa4dcd5c629d9216e5429a50ac972292e6b250ace8044203012a80060a40061408020a08060a04060c80061208020c08060c04060980061108020908060904061088020888061e51c19d1110ce4888962595cc40498dd46add306509d208e4216db2ae832559d6982243260e98acea7844400612a8000ca4000ca0400ca1000ca0800cc8000cc0400cc1000cc0800c98000c90400c91000c90800c88400c89000de40889844472dc0001629951ce44d53229ccac0c841c68325d169ae29ae255d16de6131a58a0615327844400e42200042800842400642c8001cc1001cc0401cc0801ca8001ca4001ca1001ca0401ca0801c98001c91001c90401c90801c89001c88401de50888a2060d50d114d559e6808419d26c288954212a1d5684deda70670d1da8da2468de72c6e298e785028021024050452824010822028229422008421014114b08003310002e41004301007f00807f00407f0800aa2100422080a249d542e319111aaaa3455aa58080918c5b4d3dc960a2d493298243a3e01b4c18364c3a045d3b613a2d0184001988001720802180803f80203ea5666962c9998f22115501104048c4e51ee7219456298194a10dec9f00ea2ac1d08b29e6d5cd1a60c2000cc4000b904010c0401fc0201f52c2cc6b568550710a8706a8020440390ead6d90091394276eb2850a2c86e8f6526b534f766f353026001d50200824202b24102b620005c8200860200fe0080fc4200830202b30102b5911114863338749657010350287561413b0ca3a9248a65764875a293549b6a29746b79288e13000ea8100428080a120815710002e41004301007f00807e2100422080a1808156c908b3a4999acda32a00819814d438dd1b8422e0a414b2bbb24c29532cd923c5b0d192d6470a40061408020a08060a0406184001920802180803f80203f840055108020908060904061088020888060884061e4cccd05488899605d964289e461c04e50cace4ad429a05d1a815e106d51aa11a016a8a1ce40520006502006508006504006c2000c6020066080066040064c0006482006488006484006442006448006444006f2268d2a84644a6ae8ca020460eb75913504a8acf8d426f124ea628d0628f0d34d79285937202110002140042120031960800e60200e60400ec2000cc4000b50800e50200e50400e4c000e48800e48200e48400e44800e44200e44400ef286ab104444870f887121447224e02b2ca5779306a28ed56c14682ae8106ec8ce1030f6c320250280202525048020252508802025258040551080204525808019804017208020651423199bc91114a53a3cc05bd8082a0cd89c158319498646563cb25aac4a0bb5251ac3635d43b152e510b08a72c4444c96686880204a2f52f0ac10a490188c77234ed83348e6b0d712e662d2477532464a9114bbe63c232b345250188419855314c5903495b5a64bc0d28bad320c3a293aa1c8ab0924c050e8667564456ec912e0d4c8020aa276d30460c653014f62f56c938b58e30938a492834ed852b73811c2221b11132a29aa829b008390bd2cc6203212902a48c1b4bdd5bb0d1ce4d3423d8c9c1d594c088444cdad48889229695222208d0c041cd1ae0dc4640cac0aaa55ad32a5e561f106615b1d9652f1698a902193334a22284a7480a4010557179b3920632920b8a5a4167898c45766534ab6b893486a9012c0400cc0200b904010324230a8b344444872c6860d2d0020e86b6d58220ea4641276f528d179914728af6d5030f52c858b13c134199b21114a3c3a04b48082a898bc9c10319490255a5328c4bca53c15ab45d3b262a3d5c9050c6670c444e8890e150c020a8e6b943240c65360856350ec92b2ad6314f4ad236e4f0875242580801980401720802064c88971da8cccd15e1661e2200841452e0288981ce28e4ea5d92946c5316e59c9d92e660716118e702473334822258975409401065116b9a720632920b3aa941875648a5725834a7b9847853b9009d20ccdd088a56921425d00419444f2ae0818ca482a2561c69259a515e2ead5caf1d2d158e50022244c635b74cb9578596666a270213371b868220640909c4651c7a38b5b48a73a451991b785c4a96a4128840101204448886ea78cccca6f2752c22202910a4922e405280d80d6d16734af958f1276b6294b78f46e795744189144235999db332a334a228083ba90d82411841b5131dbd0de2c9264bad641a2cd5a4435394c0b00802e4100408bb93a221aa9d313329c1a80a01090a505bb82635ab344c1892d5bb2951c4cc23cd41e1b44c9010cee8b269134cb4a02e446462d4ac10e0c0f71922b14696930a6d22c8348af36490c222aa5c421c53e4e4ad1b00889ca00b11b95d092b83042ac0641acd63b5b55bc9a1265d1c8cc5c265d5210440569800109040109100109080108840108900108880110518889413c9999a4ad45a2aab0200904214a83898bb11e1d5cc5ba54b655b2c20cb5c5532ca3e1543d00a80010a40010a04010a08010852a1e666b111edd99580c81054dec1866b2518a4308e9606de8e1c85611a15cec59485230c0202a8840104840304820308440104440304420307289e1c88b2cccce62d1e542e998060058e055d869c80188e4b0eeaf26119531605ea5320b26e9524d16e90540030520030a040105040304206a2228e0006ca8cc5374b2a8ec24506420c8c0f2c86eb1594b26970e30712e02770114260003241003244003242003221003224003222003394950001948001940801942001b010032410019883b2088d28000419aa3394de35acc0d3811188381615a544ab1d3b4c25aa60b53ca1c309ad4a0a8000ca4000ca0400c640e44469c000e9195ca4496d16192280c841c6cb1e54e11a8ded8106a55ce58e0191f2285400065200065020065080064206d22226e0014ca8ce5224d48e3093406420eb64ad0752ae8b2ed08758c216a700691718212002098120205400045200045020045080045040044c0004482004488004484004442004448004444004428000428004f204459752000070ecd332b225426cc4a2846083412192f4f26d08aa70f750e476970c8eaf08b730602006601005a84007281007282007260007244007241007242007224007221007222007211000214004212003793000ba76a333345785845b8471021425041a0c961b35a39c8764ac299ba58267704b27869c385679e1302008301014115028021024050452824010822028229422008421014114b08002a2100422080a0c911150a8b44bb44e3ac199999a222281082049ba11530a5e1830c53e4add5c64bb2bb4c5a8d2dcb4540a51d600000a8e6a90eb6831644444d0a32074d88042c132f7852f308aec277668af034b04d62268b506ed454411491b5b242529daca8a8889b3981081a200e391532c4daa359d463cdd429ca6145ce3b53e40c8d435104454cf4c8a86f66e86d108932aa42420ea031724b0338ce78f2c07715748d8e606b9530556c8b41317482c10012a04010c04012c020124c000b904010902028482054884010882028a22ae2666ca94ce8a8c0240604d1322746f79408e8d12a5624ad092f4b6e2d13496a8e4791c608009502008602009260005c8200824202a31218133327545755401304021549a18373650a71246598ba7924862586796b9a83b6a88308002a2100412100c12080c21100411100c11080c1c80002a31aa4462cc3e1111121a880d35dc90d0300b6143ca52b9cb59ba32c4d244939c1aa53e1b95d0098000c90400c91000c90800c88400c89000c88800ce4888a1ddcd254ee54cc54505ce0084211886c0af29cde54dea15a72f250e145a166e9932b12e45a9e8042200042800842400633840025408021808025802024980016a1001ca0401ca0801d84001491001c90401c90801c89001c88401c88801de444448948cd25d6129c04190c950284480a8e08dea521ad62de55299960e5da2e5d65e9ae404a0500404a4a0900404a4a1100404a4b08002a2100408a4b08004b04004a81004301004b00404930002e410041caa9439423b4333b280819a0b80a951cb2833521418d3cde2543c94c2592c15caa52b4dc6184002582002581002580202485cd98d2215565e80408904a81cda1ae4156465294a0d60651d261cd98c529dcd5b210c20012c10012a04010c04012c0101252ee4b0528cacad5202066826c0e50f1700cb575228a50328ac745948c85432f24d0f0c61000960800950200860200921413224753936750120305618194a2572a072748135649a3b6853974689a845a678842d1da1e4ac4612f044448888158ce56a04804209005e4e9ad51e1914e49a9ef115e269a4a8e25811153923383346954644262201506071942138527430b68c947a2b538769aab68a87b9532a48982aa4888cdd4dd51d985905500481214e992a40aad9dcc6d19663231d4526e4d9ca326e88e2f2586283395a941476777554822202304011a752293763b0bbc9614a865987a34a586ca85619547b9820d195a088d88d29dc526464c600540c24ade7309a69082d4628ef10594d21c99e2a12e9d5969ee70a513394254b467777689411101305022a791193763c0c869a542bbc4526a834a5866b875487b981300021208021220021210021108021120021110021c800111232a352aa0888aa4381429cd58b803b12959bcb22dd1c2309dc92340d41d24b642c8ca1840015108020908060904061088020888060884060e49a89a10ce0e6cdc0c445554041491d305688680c0d8dd8ae269269a32c9c6b16e251da0e5da584c00064820064880064840064420064480064440067200044486b22ca962222b0ce050a72962c002e564f2e748b2d710876b52c429074d4734ca992821400221200211c20012c08012c010125200045020045080045040044c0004482004488004484004442004448004444004428000f22226668ae844ae80260a0454b222d0767692d08b452e90eb2d752f0cec509486ed90c21100021400421200319c20012a04010c04012c010124c000b50800e50200e50400ec2000a48800e48200e48400e44800e44200e44400ef2aa50e508ed0cceca0206682ac02b3472c40d4850634f378950f250568e568b50ad3710260401060202822940a008409014114a0900420880a08a5088021084050452c1000a884010882028329620014e08014d02008501014601014e00814a6000648200848101449122221111444376735940208346075221a0179b14785963ab3a985bc68b3a765c9ac486456ba9831000a70400a68100430100a70040a54a22291111bc33329998810a1814b23c0d931a2c501bacc5dae48453cdb3ad402cd39bd42481880053820053408021404051804052a511104444ccd5a15a2808414dc0992d0e442850d9e6896e22e89d96549ee629a32d28564e404b1000a70400a68100430100a70040a5300032410041c81999800032c2c2aa0d91950a49893981302da84d435a48bb52c8c3a5c0bb54233d4a2bd3491880053820053810053802052848664888a90cd20dd404199c54c164980a260ade6860d14529e620ed15ede914e521ae28c40029c10029a04010c04029424ccc44446e6a68a7202090ee3614ccc051264729142b7882f306b4a38912b4eca7365142c40029c10029a04010a02028c020294c000c90401090202882430904444cc86666a900206ae26e0d040c47324c96334b0f632ae9959496d0b358e908b5724620014e08014d02008602014a12188222237a43943701054715a09826029892b7531a486417a93653a67486b533846b8a128840101262666aaa3104e4cf088896d414a130388e07280a5047106374d8ec3596f24b284eced5962ac52338008888002c3b9d3a999c4959532a581930a401890cd5ac4bb23c63254bd9c04a542ba8b2049002222000a912d4ec667305654c6a8064e2a2150432c8b36f1556912caef16680ea7390c812428840108820282202222000ca90f28ea6667692425578d064a2214106412ead7893492b4cf714c92b70f072186ed138008888002a45c9c3999b490955baa099409a01c104b52a4de3daa4bd434c2b5d3e01b8352c90884060271000a70400a68100430100a70040a53000324100412100cd2080cf04002a2100412100c12080c21100411100c3ca222200001114bc3ab290980a9301b0a525883aa161c4bd5b4dd1e32c53dcc644d19613ab44a088800c271000a70400a54080194200194100193000324100424080a12100e130001920801922001921001910801912001bc84bbb00002c51999b2a38c89a42990db858901bbdc3ca5312a3454ae14ad1425b36143022e4a084400085001084800c671000a68100430100a70040a530003142003940803941003b04002922003920803921003912003910803911003bcd2d554cc9dc3b3b96640208119c92053ad84be33e42a510b23c358928b422d89cb42ab091c90a0500420480a08a50480210440504528440108420282382005340802140405180405380205298001920802180803f80403f80203f820015108021104051804079802079e4e5ced1d22325e64098456a480cc0626a01b20491d54a6dcd912dc95b0ddb2152cd69228c0403cc0103c230820a62880210280a50240a21880210280a102409f82005340802180805380205320802180803f80203f108021e6105658040d080a9dad0660168d66191ca0d92695d85d50c54c9da60a9dd0c0203c1228802028405102409c18802018405102409b82005340802140405180405320802180803f80403f108021104051e511058dc04088c0d9491d26012869a0d5e6065e994ea5d449a0595256299d8c10029a04010c04029c010294c000c904010c0401fc0101fc1000a884010484030482030844010444030442030f34e8958b1336f4f404c2387504086032ee0a4c3306896e4ad06d0658ad370af2f6a90c26000fa8100328400328200326000648200860200fe0100fa60003241003244003242003221003224003222003797bb75c8c954b778026413aa820739140706418b3955231a9644c8526139258956a18610a00210900188d02008602014e00814a60006284007281007282007608005244007241007242007224007221007222007211000793144b72222799304821903a904561296b458376198471a5368671a575638a23a5b8412814010129282401012928440101292c1000a8840102292c40029c10029a04010c04029c010294c000c904010725310444ec8688a70e02086e29430540c4910b670f2cb7536d426a8eb7264cb72f5646d91c620014e08014e04014e00814a1288222563443785010437118382a0624859a645913a756978475b932b7a6594296c8631000a70400a68100430100a70040a5493331112a21d39cc80c01a8b84b592b1049321cc20bd2c5d0a9cbd4190bd25c239cb44188005382005340802180805284a2088a590d14e1c0410d4449e26818922118de6996f2d2a44dd558a4dd71d9a0dee18432f2222d646664ec14d4110928aac53891340827063960d4658f16ea04b82f40f160c4426b72c620014e08014e04014992772225834438701044811659790624827b4a5163b93695a8352976ab73823a5800844488b150d114dc265a01e940590e6c72684018922c9ce31e95ad91724de224aa296df114eca68442aa4452e8688a70152e11002c91262950a00c4906579522eb6762f526c8d652ead8f4a50f52c620014e08014d02008602014a1288822254437435010735961438a0629882b715a9436574c1369b5271b7498a6282204450dda95924d554cdd85c0481248a14c471e02682e6de990a0dae925162da9e5ace2da9165840000444876d26d222230b074ea50c3284300e104e380eca967953486b6d306a156b492726c99300000088a19ac9a9115b3b0c294c20938558cb983ac25b1d4d21b5acc200d3515c82c1450503644e6888aaab0d0ce2c40208872780f74e048b72a36f26d58d4630f365970d59524854b92c620014e08014a8100428200426000624401b24201b24101b2600042410042440042420042210042240042220047928982226734443587010437134a182a062488b596a13b487965a75b96265b97a9236c8a11080c04e20014e08014d02008602014e00814a60006482008242019a41019e080054420082420182410184220082220187909970002643554376191aa8b605a98912057b8362c54b7746b23c52083437b622346c8a31000a70400a54080194200193000324100412080e12100e130001920801922001921001910801912001911001bc94441112b1a221bc280821b8b450c150312424ba2d31cd9adc8bd362dc93bdcaa91b6450850008848008471000a70200a70040a53000314080114200114100113000112080112200112100111080111200111100110a0003c98889223919992c380a043ab0c28d58321c4da4bd99329544adbb0ca114d33a9a34e44084400085001084800c671000a68100430100a70040a530003142003940803941003b04002922003920803921003912003910803911003bc84cb8001421aaa1bb0c8d545b02d4c48902bdc1b162a3dba3591ae1041a1bdb111a3645098100404a4a0500404a4a0900404a4a1100404a4b00802a2100408a4908018904017208020648458888a528ccdd611964222218040d50e1e85c8208e642cad6a5ed31ae532995c6b158d1a05eb19662986662222333438a4573277a7012045137866b9a2074290351b8a4c9948576a1986b89a135b657c9a1110888a4e4d8d95554a18e040851c0615326608554a1e582ce29f2f0d81e6a80f119dae90e95e684921003120802c8908891112331c32ab53a12a2a80c81a18abd0b0291a412db3625c54bdce4254d0b9c3c35cd641b94f0aaa444472eee908c646880240c702e94b6104ecc54a736a8f03294775032af23147768d2f2428a99112451d339a33b8b80901c4a2bb2d4590251486138b29c20c3d23350c9adc329a4dbc909242006241005c82008192651222273a344957385088310104689c89b62072486092c4a7c13b5713569aba634a17b5853ba79e1454c889222a198d11dc5c0480d18d5d9602ca9109a609c6d4e1069d96f24d6ae46322a5ee48211222287b43a64370a3701054715ba9120629820b6c358a64798a769345b5836a739348b921242006241005c8200819211722229463336594650aa4601035413a8b12072398092b5b9684c79a4576b8c6a5737a847658b9e1454c88922ae1a4e59dc5c0480d10e5d96280ae54a8309c594e1061d2da2858d6e61d965ea4800003423878ab678bb11112556cc954a637a152090941b319096c3b78422865cb87260a4273a8b46c1a41288401012800004455221ea1519f0cccda0a4869f12cc9824d44f042425d1609aeaa10add5a00ed5aa2d305ed280322333456546954a94501702821691283730a35b0a7946158bab59647869a38b64b47a28e000004455e1cedb2dd4ccd4a24869a919cc941306544f026a14add915ce12a0c2e12ca9ec1922600000111548763c5476333982921a6a45b32903513810c09645827baa842b657803b74a8716b498111550e29f10e6296540446ed8e500498dca04ad702e015d6940daa5f0a1a9e24f113298e646d292f22904c0008482008488008484008442008448008444008728c001a661910ccd5115e89088854408559b09e02c06e4ea6cd2a19651ecade1682b1ce1e25b125168e88c0203bc0203a60400860404c424ea4444ec669070ae02088c63003564c0491365936f0c74aeca334972ae734eaa713914601005442008242018241018422008222018221018394622264448d674c48d1508aaaaf24802e06a6cb302253841116194e84d79396c874f178f4f0ca93695934c60101de0101d502008302018a107900003b811785467292113548249b0320176b086937854a75b834a6a9645a831765c8c1300019208019220019210019108019120019110019ca48400c90401022b132a8aa4446c46cef34a422202806e982c130360a4e56e4c9077935568c70b875930ce2d52a7453c60101de0101d304003304006a107600002cb34b365719145a358137b021047780a645983a29ca6244b956396287682c8a20480813000112080112200112100111080111200111100110a00010a0011090012ca48400c48200b2288884444e6c676aeceb040602042a0d80c29296246e852ea7194d7374a13106b94952f70cf2b073832000230400230200219385333376468522220104475120ab93703623b276c58a9198746461598815a97652988a30080292200392080392100391200391080391100390880010a002109001a894c21999e411155e23cc00c083533009aa8a38d3490031949965ade53243ce458ba5362bda3d44e1badd30940a00809494120080949422008094889ee6269ce1e2f08c0ccc5111155458055920d096464ec94a8298de32db26ac21de2b25271d882816d29848400c48200b904010c0401fc0101f52ac30e8886ac6d2b72e202044e06b714849413759230aed4786e4330a918cc26ae88c7311c242006241005c8200860200fa11665b942a388458854a010225019876b3b80486c2851643741b27593a936743a75b379a8e145e026dea250208888000554d4da90e9c8056ca4ca12065692dd943091e24186d91e0664299e60b4628c333c49467a7a65548111010341023a5b19370b7bc7a2c84699c8456279a8386a259c652b9c2e849d0cdd1d19e6251614444040cc809e54464dc29e9a18ad5272f2909a1cd295a31a2d9166e60c0203a48804b48404b48204b48400cc0801fc0101f4c0008482008488008484008442008448008444008e2222acc6668e488c020684e468a234068130cf0a924d5750b2f52eb0730ed4b6a4d10c60101d50200824202524102524200648200860200fe0080fe0100544200824201824101842200822201822101879466538327455386401022107b986a5576356a285413671a3278948ca931a9484679b88130007e81004121007d20807d21003241004301007d30001920801922001921001910801912001911001b8a40a99995229b2400811483a4b0d3ad59ac1942a09b38d4133ca5baa4335cc1ad3e43090801890401781003f80203e980008904008910008908008884008890008888008850000850008848009c555512110e5dcd984e00408c40acd951551812d2484de29a1e68d9e60b16a0865f1daa63048400c48200b904010c0401fc0101fc0200a48800e48200e48400e44800e44200e44400e422000428008424006f26cca86446ae8eeaa2202046215628cd304e092e4ea628d0709752b938d13156aee55071824924924924b0080284a4921003120802c8924199d591121cc4a3833340082a2893539e03194e01be4bd20c5ade52b40d923cac0b3ca1cb5cd0424446666ceaa8a51020320ca899146ec046aa56062d4f16ec312572c94f42f12926b051c28a9912454349e4b3b8bb80901a31cbac3a014652d85940b29ba2592ac549b5d48b2314bdc9072466ae48ee50ae0ecc02c8502b4d2200c6912616f08a345665672b4956a5318ec6b7531c128999d5911624aa404ca0535009b2bc094d2803194b9a45cd5be21b52dbae12435a0bc4e23c5cd04a26673444548e8b009288110c026cb303490a00c652648578334e96d6eb8f44b9162d50ea6f973824aef0448c6aaccc76933220d402410271720eaec4b88ed8cb914264850f73574a63934866548d3028a991241a341c33b8b80901bb24abacd01259a585940b29ba5412c4ab5d40b4b14d3c506c466b0492a4ee14a02084e32294c60c68f012f670b424e8cb13470a4d2b0c4af0d0c123999a49112ccbaa042284b3009b2c08e2b3803194d94c4d4a0c3ad9e52a3bd925355c611e55cd1022a8d26ce6cea8666aaa2300240e84546a239300e96e170d472b277508f2cb5114d284c6f353023a1d2331a2b51aab088caca438081192960cbc0b8428235b24dad1c10d9b9d4dba3c5635d44db4e0cef09146ad5172a8aaa0222cf0024669658a2ee0e0d72a098c5152696714b8d42cf5370856c539383b8b2321aa441ac2c2b230888081391962b38b48540541dc5b249ad3da2c9523d9cc8d5da54e4c0980000910000904000908000890000884000888000e4d9264aa8cce122dd82220c44041549c9a0590e900f025eac5e15260adb1705cdac9259f22d6a604c00084820084880084840084420084480084440087250a444f26898a70ae0ee2214a02c90e6d2350400c490577896d8272a3924734b0996b2e709537346010052440182420182410182240182220182210183943804456a222eb46d0a552c33092490ce77480e20843057972b8e070d0b4c06b6e0c752b8a1079341b119ac124a93ab852808213890a5341831a384bd9c2d093a32d4c1c4ab4dc34abc344098000c90400c91000c90800c88400c89000c88800ce48c5554d88899d0d115ddca500542628f1d0609814911c2e44dae3286e4d629864b2319ecd29e604c0007488007484007482007448007444007442007428007424007422006a28d55d928ccd99a15652500040509ca09a414c2ad8d54d805e6a11c6ca722871cec6326b12dda58c0203b812007222866642286ca8e13968ceea701200462ec2651284ca854b0c3508eac30454ae700260002241002244002242002221002224002222002214000214002212002512a433398222b7979480974088401357516b78a2006329c378549b176cca5416b42aac168932b6c9c30080292200392080392100391200391080391100390880010a002109001a8988999a14d14aabb21a10333380c0322ae13089041d351e3c5215abcdc9ba14d5c3c2ca5cbb5e4d094100414080a08a4c08020c040504540a008409014114a0900420880a08a5088021084050452c20015c10015a04010c04015c02015c01015c20014c10014904010c04014c02014c01014884010882028e200000f6ef8b0a86ca871234c71448240b2ec192f2c26a85570ca876e56b063448830596614f73061000ae0800ad0200860200ae0080ae1000a60800a48200860200a60080a51666639857985444789b503206138b4a060a46ac7c13987c2bc2895b1a95b271213475452169430800570400568100430100570080570800530400524100430100530080528a0888a21a291931141ad80b83298c4d00ca11260559ac53b4ab91db4c341acd3a3dc5253494a180802b80202b82002920802180802980202910802090403a90803b2491004205012604812085004209011e08411451004205010604810049004209011208410a08810f040056810043c9111100d318338a8092d4a1190534a9c3a44ba09ab21c3caca3dac1d4313b180802b80402b82002920802180802980402910802091002c90802d249100409080a20481188500408480a20881145100405080a20480fc4900404880a208810a08410f040056810043c9999880901a1021531c381abca8bd2b4122d4c0b5bb0c23acd30aa3c5c9bb108802088806088802c6449004205011204810f0800570400568100430100570040570800524100430100530040522100412100c12080c3c90888911122229b380819a2b384d08813c5921bcab455c2b1d5bccd45b3d2a44b21462c6088400c89000c88800c644900404880a204810b08005704005681004301005700805708005241004301005300805120801922001921001bc9088891114a429a300819bc0b03c0a8131495254adc33caa1c5d31cc2353aada4da3d146084400085001084800c6708005681004301005700405708005304005241004301005300405122003920803921003912003910803911003bca0888a1a249a9111b4400b834ad3c48088211244b3d1c2d9259b542e1b5e53dad1bc9a962490940a00809494120080949422008094961000ae0800ad0200860200ae0080ae02006601005c8200860200a60100a60080a4420086111118ba624366438790a5570a402169b61b9b9536428a7782305643842c1837ba2247518e308005704005702005700405701003300802f020053008053004052480005c5131ab31ac3c8d22389328904db05c9cbc118a329b2c53a4196041bad1503a345184002b82002b40802180802b80202b8080198040172080218080298020294604451115cccd489940500d8870c245d0e908a9ad5e2a7169ef2619af2219649d1668a28c20015c10015a04010c04015c0400cc0200b904010c04014c02014920001154e486cc86f1234aae270c24134c17372a6e8514ce8462ad08f05809164406a91460800ae0400ae0080ae01005e0400a60100a60080a24401f24201f24101f514111336944423a601572052307816349404a8b69a5276934b81a2683a86975572b386304005681004301005700405700802e410043010053004052210041208075210076c800045d3121b21c3c8d2ab994a09034b05cc628b21451bc118ab2426018bc51523a844182002b40802180802b80401720802180802980402910802091002c90802d44c4451214ccc8a90059cc0886414550ce0902ae1e55b1ab22de5628595e922dd1a4a18c20015c10015c08015c01015c0400cc08014c02014c01014482008488008484008442008448008444008e282224c51288886660240c6a4260e2ea488693530d8f6b6cb506d2350f6f512b255091061000ae0800ad0200860200ae0080ae0200648200860200a60080a44200824201824101842200822201822200b79311144498323362801456024160518743ba3058962a7ba78296359187278a5993a7688308005704005681004301005701003241004301005300805120801922001921001910801912001911001b89888c24c39919b1480a2b0124b028dba1dd18124352bcac394b1d0cbdc2cc1541d3b4408500088480084708005702005700405701003300802f0200530080530040512080112200112100111080111200111100110a0003ca088a223919c933300a9981108438d321a5849d3942cb42dcbd3e0c2a2c4953ca353c4084400085001084800c6708005681004301005700405701003300802e41004301005300405122003920803921003912003910803911003bcb888a222c199ac13280a01b1389850aca1d26513ac55cb32c4bd15b0c5c32c93a44d945098100418080a08a814010812028229412008411014114a1100421080a08a584002b82002b40802180802b80402b80202b840029208021808029804029802029108021104051a4844448888ccd1920041114c5c244c09208dae965f211e5a2e9561ab25ee9618e6da1ca30c20015c10015a04010c04015c01015c20014904010c04014c0101492422224444666e8ce020886aa2e06204e4c697358ad112c8f74af50d732b6d074d1251061000ae0800ad0200860200ae0100ae1000a48200860200a60100a4921111222233344790154463317001824a9369a8c5b7576bac984a96875b59a6258a78805100420501060481030400568100430100570040564100430100530040522100412080752100774a0888a2231980a910192c4808a3ca055b449abb4593ad4bd325c1ad433da3c9bf028802028405102407f82002b40802180802b80402b20802180802980402910802091002c90802da4c4444ccdad00494c10861c064d8dc1099e16a5a6d5d0a160a99e52a51a9660df8c20015c10015a04010c04015c01015c20014904010c04014c01014884010484030482030844010444030444016f2422224444666a8ce0208870a2e123404e4697350acf14c936eb34cf16ca77346b1651061000ae0800ad0200860200ae0100ae1000a48200860200a60100a24100324400324200322100322400322200379211112222333447701644353a70011824936ba895c75869cb7a469b5a8c5a862783a8810a00210900188e1000ad0200860200ae0080ae1000a48200860200a60080a24400724100724200722400722100722200721100079311112322845367010754239a0411026647a89354656b8a9c279c58a86b973235a6861281401012928240101292844010128a562889d4d9981111044444a1c2006528f1065809a4dca28f15aead5e24f1f26d0962cdf2c591670c20015c10015a04010c04015c0400c904010c04014c02014824cce44508666602a6c0828412cc47074b703294e35316ea8f750c4f8b366b44fc60800ae0400ae0080ae0400a60100a60080a24401f24201f24101f493777336944401522061284076343701b6295a83981545a8793951a68a48937a30400568100430100570040564100430100530040522100412080752100768b888a1a5c29b00a3184293d008a3db01b5942cba544b9a959a4a964b3c24d13e182002b40802180802b20802180802980402910802091002c90802d24e85ccd89110055100948e1828d2c186ea4961de486196a6c5d8df18d1a60de8c20015c10015c08015c01015c0400cc08014c02014c01014482008488008484008442008448008444008e24f024456c666602b280ca914086c4640336ec8b14d02aef69052a330f52e744fc61000ae0800ad0200860200ae0080ae0200648200860200a60080a44200824201824101842200822201822200b7921112224453a60180594326701182ab43b97658a58637ba9b546486379a25947e308005704005681004301005701003241004301005300805120801922001921001910801912001911001b8930b9112c199980a1b02a21c83bb11900c2b4a3d2cd8d3b454b413e50ad9542bf0848008270800570200570040570100330200530080530040512080112200112100111080111200111100110a00010a0013c9888999a12aa00b02c3910b48981ad4ab254943d3c24b460ba1bc2134a1adbbe085001084800c47080056810043010057004057010032410043010053004051220039208039210039120039108039110039088003c90889112229b300832a3990848d4132a1b4c3ad5bd29c5cb20cc245cb9b43d13f098100404a502802025250480202525088020252584002b82002b40802180802b80402b80202a9080189040172080218080298020291080218484451111cd4895a14050098c661c6e1009282d6dda8e629ce166d9945f24d9629d16a4a38c20015c10015c08015c02015c0101548400c48200bc08014c0101492822288886ea4caeca0300526af152208449696ca6f751304c72e2a514d6cb4e66d3491461000ae0800ad0200860200ae0080aa42006241005c8200860200a60080a51411144443339286760102235167031048946432789bc5a5967a2b8a687b5a9738a9b48a308005704005681004301005700805521003120802e4100430100524a088a1a231cc14c3c80a91019d02b0ba12585d14b4529bcc1bdb2a0cbd3444dd2a3d345182002b81002b80402b80202a90401781002980202891007c90807c90407d44c44511165ccdd680508818a82205d0cd01ae6d4a99e0e561a85ed64d5aa5e116a4e18c10015a04010c04015c0101548200b904010c04014c0101488401048201d48401db26222666eb088904e02c840a420d42e6966076d4516b2f16a54ed30348b2f0d88f5251060800ad0200860200ae0100aa41005c8200860200a44200824400b24200b513111444729332550146306240591343b705b8b7295a67c2ab69819273aa874628758630800570400570200570080570040552100330200530040512080212200212100211080211200211100238988892ab124199a20083aa11448308829ca1dad144db3b23c4d24539b3b49455bd29c4184002b82002b40802180802b80202a90801920802180802980202910802090806090406108802088806088802de504451110ccd4a1dcc04088d945c246c1211d0ca629972e2d8ab25685e294de58d66d228c20015c10015a04010c04015c0201548400c904010c04014482006488006484006442006448006444006e262226466c528930c02a8804a20ae26c68617452d14b6f144d6f269234f1125730f4d1021400221200211c20015c08015c02015c0101548400c48200bc08014c01014482004488004484004442004448004444004428000f2422288886e44aeca02804c6b52a026e8448f6d672b158f0d4722f350d0caf26935051021100021400421200319c20015a04010c04015c0101548400c48200b904010c04014c0101448800e48200e48400e44800e44200e44400ef2422292ec90444666020aa684340c320e50478ac90f572972ecb50636ced35086f6a5102492b55bb68c48a49a342443011125a92333250167207a8415b3b803970268439ca5c476bac158996a8cb6492cac30800570400570200570040552100330200530100530040512200c12100c12080c11200c11100c111005b8b132a32994319980b811a89038cc52031cdb2290cbc2415ad1d632c54ba1bd22c0184002b82002b81002b80402a90801981002980802890400c91000c90800c88400c89000c88800da50d8954a1110d4041cd884a40596150292de88e2595a08d5ce2691aa45e925cdf84220061384002b80402b80202a90801890401780802980202891000e90800e90400e89000e88800e88400e85000e84800fe4845252a088ccc041dcd14a0d85410900f25a29d45e5a11e8648ee2596a5ad49f84280044240042384002b81002b80402b80202a908018904017810029802028904008910008908008884008890008888008850001e4c451da68ccc888041549210418625ccc0a96e61929dc6a4acd5a1da6a128c952004280084240062384002b81002b80202a90801890401781002980802980202891001c90401c90801c89001c88401c88801c844001e544515508e09e0058cc108a0245d94d6c24d90a1e945d692206e51e0a5ad5a91f8 []
private def s10 : State := ⟨[2308,2082,1344,800,225,31],(readVec13 [0xa105042811404a014a0248121090448124051808884422205090844421210505082441120850308144091900c106042a01480a10,0x3401840c10604301124091048424110c08504241480a2050828212809204882420c80620305480]),(selectMasks 0x3f8fe943fffd6e5f0f80 initialPairs)⟩
private def t10 := readTree 537 0x50401012926040101292814010129282401012928440101294420080949290401012924a810040490888913122b199a3b2a2ba9380c01c8bc5e0e5011a992854d23b645c22b53dca355e134a5c52b1c951042a28891244446d4ecb00280c268f202406853054b34b06ed370d4a8ed8af6774e70af2d17281088a222b911131ba9ab80a0189a5480904214d93b43cab41d5d5b9b2c4d326432d3cab4c5ca06222666b124844e8b50ee02c06882f1624ac60e65812d4af71296b0934c54cb70f4336f05272c1999a54c2132a3932bb088881882a010bc198d5cd3d344a5132bbb5cc2a12cd9465c153b25ab4cd088888d3336674f146e6aacaea2042ca72a0298373468870ecb259765580ed00ed05450178f465293c33bba33321119945153c34cc480a818a54a83e05b1b9a4391320dd2e609acc2c54e58d1245db9c94f042224644892e70ed12684f0ae02a06e92f9622ca41669409950ed2b6b16d4659356d4d18936d5253c3088911121d2a32a41d592a2a80904a18ac00b4393651485cd22c1bb3b1a4d5c5d449bb8db61cbacf0422237506e9044448ceecc8cceaaaa026b6802d2a02b4544e4190e95673068d6f387139752758916d90550248845048889968cccd711914266642005cd05ae62244188e4830e9f19612ae96de615d22f32da95d0f28a987111222234453856864255501206734158010b276b2a94531a78a659c78b639a798a4363a95960000088891a2ceae52189d0dc4a94ec61c5815cab189c26a52c614d194e2a102f0e1a5269702582175222288533369647081501033164cb48706239206a8971b54acba95c475a8496875359c2961290401012925408020255d9dc888ad250d569ae50c8c0482862ce041c2495dcad718eea5162951ace1d2720d8659252a16702851444762222369755014051634aa050342552c261978a63b86b7497b98a31798869b28e084451115888898dd4d40640c58d5c106010a90acaae569cda2618ed69dda1215e5da60a381111222273836454566360120437816501629275085873b49a4a3785699a47b59a38a24969208684488894d4d262988d0d005c10d5ad1c0414a2ca561a4f29ec72925962a25ed9af0de2d4a5821552222867333698450817010391643b4750623920c58951674baa68573a7984bab78c89a296154548888ccd1dd26618aa44048114db298140c9ea0a6cdc6522e99206ad971e6e22f19650de5802222444a6335b74cb3a75376666590218571b796822c4060ac4c51a7b398364c5b83a51991ba83a6b94a81288401012022228886b8a779096a7326b4cccc024f16432cce39880c0b898f4730a5764b1472f094d4572e7077494c246c222a8ad106670f32f10d400284e64a340162ca606b39084d02f5352e96574cb784d0928eb5301aa899995ca21332bb400822990ba054a81a42bb1b0932c245d313cdd454093cd93c4c500d0c666b128b54e8f2a0264544c31432cc60e814138ea42916918b2f6e688b0c6af711408888c9d23a2aa991159913a1a04029bb4d10240952e0090a4649dbb5633cc1d5dd4ac323aa338ce088a2a94e77686d319706ccd0eee35802410846c4e0ab2ed695817567230b983512649302a7536ed6b94d50411015a2100422400422200421492489c5d4888ada8ccce2d915c33254040d050f22a5c8188e42de856e192a5d86961a52316d5a1e60932e88558733872669a669961110104372491025a539bc7684a9b672cb18a438b2a55762b8b693592085a088891d0ccee5d501260040d4594f29d88188e42ad26e9e0d1c6165e6e16862591e8952e58711122224433576885425550120673415801b092762a847cb3a869a6b9573a5ba9834b63a9c960946888895eccce5d15c1150040cc5a3122e88188e432b05d6592a11c61666de15a69d0c992e580000088876c44355478564311121a296ac851120b85090c7a64b9534b3167947a3b3a8476b39609c1500021480021420021410021900021820021810021c9088b1a19d2411114ca4500982b9a0cd840a81951396655bab322c4bdad3643b20dc31be14910880208880608840606528840101292904010129208889222142999d392c2ba39380b01950bb4d89d821c22852c93d632354162dcae4dc4d3b6629c25004caa666d5044454f090a026082826e12a4c065250f6b0c2e953368ed19516f994a70b297201bca911122233b29a218a809018c015d5cd39423326418bacd0ac3b1d4e532bac4a5ce325c90422244448ec6eed070c4eaa02a06868cb0022124f4556f148ce7723316b4d6b13516c94a7252c14b49111532199aba4382d0808198b24ac5490311c82be63d0b2458a33ac54a5ac5d3c993c5cb0c26cc4444e6e88973969668aaa024b3700e80b0ca48414f663394d0c27930f7346a3570e6490e7382a0018a90018a84018a82018b20018b04018b02018b90000075b265c11114867893a1b526198320a921c090c83a427567584a2b764536487764509215000c14800c28100414100c19000c24100418100c1c8000013d942d8888aa423c9d0ba958b49904c10b048655c29a3b41d213b2dbd21c2d2d23049088400c89000c88800c654420030949482008094899184888b1e8ccce12d214156c040d059d625588188e430dc6721d2af2ad1a1652ade605e960a6ae80011125b87000054845831a3412476321063207095cab85947698a4256789a2b7688596b8e185989089ce2950d1edc60048104e5ad419689edc3121eace549c55920ea2d526a26f0a4e2480000111136765b4564c1837821a4369b82805a71b41709293a764556230b4759ba529cc643096086dc8889970cce112142694040d06d8e616c8188e431daa461d16c5d51a26b1e8de696092ae58211119244987323374aa5876460153b8201a66017439b305297ba84b384956c97ab52c976c4b829c1500045480045420045410045900045820045810045c800003915b2e0888a43bc49d0a2920cc1902c90c048641d213ab5ac353d1ba345b1d3b228491024040884008890008888008850000850008848008e524924000014c6d68444470cae97989923446ae52e280cb0c5219370d462e8a2b069768c75142b16e610f9402130a12aa442cc4db2408081b89be48532c2d81455aa194bb212bd35449d910dd3231be2480044440000d178290ec0ceb2474e8336e2c454a1721286ce30b506b6e87142cb0a8c63949012812a09999dc9114c42c2048808328a3dd41a18319490464d92a43ae544acdbd330d3a5c13b5ca062224666924eed345086b002a0ce482b402c126f4e757568d25068d370b2d713168a564f0728000011112433cb5a2a592389950332e38980c510e015ccda31ac3c9bc229c54a2b4dbd22c04a0422226d907244451472888cc6c020aecae280ca2984055734716af86cf1290e757351277851493383200023040023020022a00022900022840022820023900000a53acb111187656b92a1784218432079a1bc0993c84b5b5736a57634b625483a56409211200391080391100390880010a00210900198a510802025252080202523000064426a333345775784782102146908b190cb1435387c7264ac986ca5972b58ab52a896a3964a011092209ccd5a2194c44405c14500858d21228e60ef29659c9ea58972cae699e6cca5d6924055155222244333386427a901206a843a805c092345461798bca5cb1678967c91987abb2365941444514d5208a26599a150805c0d18c69c0642549aca622d295cf2a46dc8ee95c9aa131590a50211733338422268447808401057165ab931306329204c7586a4b99b4a67857b5aa289c269b941290401012a2e224444886aab0f93514c0240d06835208204a56c92f70c6b9750e2c72d6f4f92708a474f2c18889999a414b4442a80a9123020a838c1b1c854da16533b40bacbcade4dba511b5444062226666e90550eaaa02c4ae4082a1236746814c4f169534c8f257138cb02ece6d69103200073040073020072a000729000728400728200739511114553692222346649010247361a07a106529986b5963847a3948a789ab83ba754278392190008a81004181008950008948008a410041410089cb8888a1bba2a9111a31c98081429a0d844885395cb9b3122bcd5bb2a51c4d345cdb291c53490940a00809494120080949422008094b08003310002e41004301007f00807f00407f0800aa21004208888c5d992a9943a3b33261c852904bb020c5a88e4cdd2c1925ba3011bd293c5319d3b4228935cd184001988001781003f80403f80203ea4511161ccce096612c9488040cd586c99d00c902ea1e1465098ad5ea61e69ae6a195cd269e48c2000cc4000b904010c0401fc0201f522222b51046f046f2b452e0208840636ac2958192d446b0d34f0f256ac6f06d72cf6b8a68f240ad49b411122222c23c3b3335080812981dbb4561203a125618adc48b2bcd2c3cde0dcc51c961b4e1332f742c44d14ab70c4ac222246606088e092c27264219518506d4af6ad49790e384b4eb136e316d4011124dc29cab32322bac3088bc8081b281228b95d4013563d4ae341cc59d2639c4bd2520be1b414e0884010890010888010650888a1d1111199d43c34412aa9b0081322c842b8899441dcb4bc655a51b2a3bd4db665d3ca51624cf0a40056a10056a0805784001981003f80403ec5d85d6089110ce48c0410d8086e561dd214ead856a4a126194de0855e6a5ad08ede108440104440304420303291112e4c8888ccdd6095a84444dd810056422e85910ca88cb162e9e7199e6316e8dd871e62da4614a80520030a04010504030c2000c904010c0401f622ccc8e4a666444a80206b008254e8d264e4d27282ead102b7294e535714f2a770d082210032240032220031918115c33899222655b49604862c1017024735b0b1c29562ac4853a6791398ba4663ab58ac8479253a011080111200111100110a00010a00110900118a221cb11113bb99b32b388888caa02012c051c0b22493063dad6459b4d8ce2c5b5629e39d4493d28d0089001c88401c88801c84400085001084800cc5110ea08889ddccdb161c444469590100a600f1c592e89c15ed6f224daa4e29af14656d18f2289e546884924924924b0100a84a4960100660200591442ef244946666d08b0a80a2a020702d8b36e40e470e08774a2cf248914b25158d72d8b2956514d382b421b5111119a1a33808120b8d3cc584294c019dadb0d23c26434ab521abd2bb12cd9c604a26669244508eea81542020ca2ed154a40c65360677294ea4926b18f3708d22f094a5197240c80088c61115ba23b0a3a5ac993d1b1240282894402d29b3c82545b884e39b5dd24b1e2350cb0d0532488688af26aae8e403406c232e0d61728a68aa8c51827578e550cb04f052f8d4a7692413c999bc9112c5a2b843c808310a2641d1031949862db4b8c22d0c1abe54dc230dbcdbab549042230a7144444f308f92eee46668020cb28b0e6c3360580539670f588356eaccb09756690d54f8a540221113a7ba22224a696488856234301503741c83010b32472a9ca9b4c65785c65a69846798cbb5972a00858cce2c889e251c12100414864d5d11818ca4821b2560591ea959eae6316a1d2e1cca30488554ccd98888a592d1420602e804de8518e2a1418ca482d19f066116f1a94de6d1eb25e315eb0a702158333652229644509150107a1467b9380632930a26a51984b735284568cbb47587ab28e15548cd209e19e098d1004c1945c41a5650c2d4aaae29d848e49d1ad62a4a6312ce922285555cb8833347a268769011144019367228a1b54403805878914c6357b69a6ca9b29bca723a4629c11199b4a349112a3cbdbb2bc888a00842b09db8d1e401281c95a632cbd425162cbd5a5245e3425314f00888470c658a6ccc4aa6c22034e4a2920a368f00c48d1374c7052f06b8e793174eb747729242066634573574447359a5a41117601283122ca1966640cb040b7a58b3299ba53c7c988c79b5359a49e24444969891169e8991216004c0a8cded2005e52252829a2d648dc6d58a59ed6315895d92404245648837427a55576701114a016332925718bca0c58b0984c62739aa7b8423ca965159cb4a989c1120001108001110000ca580805425000053524111143ada44bc3888c9d159ab638a002bc9654908a1ade1c3a03543b22a1ab40d8630ce048ea4494666d0af013202066304af34e80c4721717282cae2c4f2b7508ac350864d3714412017094a8005ca4005ca1005ca0805d804018a485c4ccd5608a69929404c085098e02c5c0ca952d5e62d92acde5d922a9a615d1a94a2054002e52002e50402e32668644ae6a9292c0240682462f20c104b6b34ecae3314ec9746cb08ed48550afc2a0016a90016a82016e0100641101cc11016b12147333682222965540130415463a804063292b288617591984379b67a5758c579a2881108021120021110020c9a112aab5219e23315c2c443850d31c80a81a0964541303a9dab259db2613ccbd60d5ce3cbe0c5d94bd530890060888060884060652580805425231112b27a3333485a7455560401208542750613892363aba9c84ba6718c796b9c4a65947c29789a155548cd1ca1d9cad8e12004c0858842255650c3169a9e91a08e66d15e2ae85d1a6ce51e38395233b52448625706601042172156a99063480c3ba418325786a5395b98a6794387b8a1515488918ccda619d09dce040480e05195c414288dee6e5d2e16aa26c95aa7261ad2b08dd6502111422483633888a95557094017064361254b10823c9839c7496ab26b2a857ba7cb95856a296000028d2f04444de21a71c48a4a84c9516e09025d072a431dace2950dd1820d95ca2da859425044200644800644400632a4aa756d4688853664e0e2e82cd394020843076ed8b92c08e10b828c4a6f15364a65571937519072ed48224003a22003a21003a14003a12003a110033133553c9b3222c97b779668001115cc0142734296065c58c273ac051a6b4b98a53ab748948ba9672a8ba411080111200111100110a00010a00110900118a58080542510889ba45911123335d4aaaa91a180a81a4be2980883194493335423de4c1d2d5cbc642564bdad395004aa689364450866b0134020c4306c94ea40c852a0983530876e2eb5166f2c370f66f35182a00022900022840022820022125893335822224666540810107a14769a3b906329206b7548a9135858a794b17845436c290204808604808300803301002d4200814100818a888a19b522929dc4a30008112b9c0cbb0841ad286614b1ba52d8b235413a5cbb21c54c6089001c88401c88801c84400085001084800cc48446a4e8888a26911dd5548ccd2e468041a4d1d94dc6e3009c0aae6ea311d8655b221a56b120ef21d4a984c080202528140101292824010129284401012961000544200811468886aa4712b2f10f2222222452408c0a6082e48b4b8d8215727890ae6d134f6512ed56e5172784d4348610009608009502008602009601009291362322535458645012043075a76982562905391476a82835147614b9878ba3469a8880444520a51ca54d1d955095d9dc0600d024559c4e72b241d952cdca8a16ada08eda72909a2dcc9670111132863295323bb553258886014083071578198bc9309a4372c564529c76a6a24b76ba4b24a59c00000dc8da2055e544444ab0d99012acda0050819c53056694e0a6dc9adcea616988c9e165c566e700000432438873c7b811112b7a343505a7c190152036b54c69b649278a48376a92831ba2498682761a024844cce8999e9919e91da1204404c10808dee044dd6181adea550b1149e9a6272952d6e0f1a1667044200844800844400832aaa4c724d532f4eee002232ccb500268a48560ecb4b6ec0f886d3916535026872f5910553879516d40422008222018221018194000064ca6512af13222222cd12e68094c385428c008d362b36a64f134704b758f06f70ae56784f4b4011193a9cba9b3b434808a400ca40813a8b595491b301cba2c55c22b9b4d1ada50a2e1455c8088400c89000c88800c64544495e895ccce658cd1591da5040601280a0e5c6f2a58c2d14ab2dd8716ca1299f1167255a9e08e80442004448004444004428000428004424004630b4866c70ecb8ea502222444408c0832a77502440e07460ee930caf5696a522b58d12c931972387740224007221007222007211000214004212003314b08002a210040880002a39aa1caa4c60888b54a100d3259a8940013e3094d429bcde59a4b43d42b639a2d464b39cd1840025810025802024a4001ca1001ca0801cc45120cd8c8a5e592404151c8c7025528e50249d86ad21629d6d9ae2ae1a9c995cca10c20012a04010c040125200229040105040226224cc6466e48b34a80260ae0843490d26cd96f6c292a50f04a286cb351350e650f5082492492495ca1a9de30cbcbb0888891111024022d49c350904019180be263b4d2c4d3de1b44add2a3b645a918d0136790d2919716e2222444406caa695502400ce810e46d2a96f4d92a30b0f2c8625324f43203d1a9a24b4a23309aa8a4b809029811532d4c5c3c820dbad1e3421b8adbe439a0b15a4c5480d326671557708cecea8c8a220260840252e9226e6b6176f14a924f0cb142b8ca514cf468532810a19bc145d23b3ba1b1a08880a8118312d1889bca6063559422cdc92c245b542d4b3e44bd4a04226650b2f4c9090c8cc220260c40a56ec226e694168e4b4d1353084f34eb6930b8a6d73202240002210002220001955537697689398a011334577012436022b13575a95c6089713481c465c782ba46ba89948ab941108021120021110020caccb3b463c224c1111108881a82d0bb1a54108383485b41daba5649589a5439da9e45a48db14b089006088806088406065556a1ae4dd265e1d1844550e80480c408adc5696259c251eda28f0ed916328d25a1c9310e6e5844200644800644400633968aead50b6916222244406c06e52ac750240c0b412b474d092f6eb3028926ed083652514328224003a22003a21003a14003a12003a1100331683cbab6bab889111222206504176354a812060a830a219642579a3154b86975349789a5729411080111200111100110a00010a00110900118c221b1c3b2e3a9408889111023020ca9de54090381d182924c32bd59948adcb43b53c65c8ad5cc089001c88401c88801c84400085001084800cc4d98d10ca21d5c9045665d998c05014688ac659812d5a271cca152a871cedf268e1e8a60d6e6584c08020252502802025250480202525088020252c1000a8840102292c40029c10029a04010c04029c02029c01029c1003d90401082044440000cb0b4d962f26942af42724c52117612e8c26b150ca6348e70c836a990ec84f6124620014e08014e04014e01014e00814a926662222753345375010a41713806206289b65597a438b89674a93c45871b853a249b8a31000a70400a68100430100a70040a54908891113ac21aa1a808318bb5c8090314c2d442bdca1b242d39cdd3da3a652c611c5c51880053820053408021808053804052a4999888891cd4d14dc042a05c52418818a25971e46e14d215e90e6e8f1166d9d0c966e2821111322239444648925545093301706a561583107245b8a9b3c8a62398b7c746c9bc7ab98a26b39e1000000888aa422d54589999cdb490d3262c1948398d5a04dba94235652312c3943b2dbc61d0b184e18800538200534080218080528545548888ccea4d9004821585099d42caa0e8e5061dad5c626d29a9e266cd1651ce101111122248785764000034a6593ba632c905a12b290819ba4368754807524765ca53784b706c19a20888a18d19d52550d5155a99ddc084218c496589de02f02cf12e546a45aa12cdf166c668d2129f2784452543698c4978377723638602013481b7035ac67b05cc2918a56618923a492a5b1bc7446ab59a1108021120021110020ca58200142500888800023c4aa539c01999ddd96152c9a41958a9082b0cd6243cab53b61dbc62354b5243b22b84f18800538200538100538040528499988889d0cd50d5c042a05cc52018818a257255e90e2e46e151cf116659d18966e181811566668b29a75820333044046915b2163441036ac7ca829357b3489927b8a875a2c52ac396084444888a51de0d9d495551100418e14e45410428a722aae70de1992296d9e8e721ad1d0eca58844010444030442030329608005442008114022220000a9092f68ca066677185854d86ca6582e421663316ad28f550936caf0f572f50a88eca13c620014e08014d02008602014a126662222573435437010a9174159062062986c781b9435847a539b3c5886753248b86144444cccc9dd4955a418995d0042e8a260591c41cd68df2ca51aa16891a71a12e11e4a9a4d658000001111548b84578133362a921a63754932206a19c09845b67cab54a28678c4b753871630961108019120019110018cac1000a884010229620014e08014d02008602014e01014e0801ec8200839261672222a58333348501034156a40862062393b18ab74c9971a68455897ac7ca57294b8e31000a70400a70200a70080a50933311113999a29ba808520b98d283103144b1cabd21c5c4b3a2bc622c8dc2c124dc3188005382005340802180805284844488895210d50d40418c5d1ae804818a6261e16a50da1531ce6a5d6dee9548e2e1800000111148787578c13339a2921a54b45632209317609b74a2856a8643b875b6a63ba715409611080111200111100110a00010a00110900118a2c366232248777864401117555480105c39261a56c05274b98b4c96a3831ba6a849cb97ba8334ba2a031000a70200a70080a70400f54200814100818930b291114c9999a28081c0a23150430311cbc8e45ba2d38cc2b2dbc5622bc9abd143089001c88401c88801c84400085001084800cc52c1000a8840102303422666694b10cae84444128c02410c6b64f226127171758970ace2b498f2d3944ead29584cf538620014e04014e00814e0801ea84007282007312794522228633334701034187531069062392c9a8764b576184aa459a5b87645ba28631000a68100430100a70400f64100414100898940c41111329999a40081a0d3a9a0340311c930dd2ba4e4ba8b4254a2ddcbb42bd9430940a008092c74ac59885ca7111110000035463333549ab6b0921b7103638cb2856a2897445c69a279674c5a45728809a1b010900104e04014e01014e00814e1000660400fe0100fe0080fe0800560401e60081e2210022240022220022140002140027941445873778380160315228a047478691952a63b67153493a5285692ab37b847e10a00210900188d02008602014e00814e1000648200860200fe0080fe0800544200860201e60081e2240072210072220072110007916615422223740102615039741a6280a8a596347134857a99a575379482483b7e12492492492c1000a12925880053820053810053804053802053804018c6ede56aa12e1a265c0c09450e8066102a25e609d68f1859686dcd1d94ad8dc855849220c40029c10029c02029c01029424cc4454ea68ea8021102e6328d40c51247492ce6ad64b28af8692e3468b04b3700620014e08014e04014e01014e00814a9266622253347357010a41571386206289469795a438bb56293c47851b873a24968231000a70400a70200a70040a50944111321a21c28083b8a9b5d42031244c20d2bc9a33894b2db9c98cb2d124d5c0188005382005381005380405284998889d4d50d5c042105cc565a818a26cae24690d5d2c95a4d7126299cd8926e002111222647334892747666601503785317615023cb0996c74ac9187294bac8a849b5843a292112c09113c9a221a8555302d80b240c99255c031243e38de2c9c254ad9ce3b2cb0ba9c15bd49188005382005381005380405284a64889d4d50dc041205cc855a418a2652e10718d5ed619d6918e95ccca1a9e81000111366393421222764878594328ac2700a13c397593684ba4b125086954b5cb6b14a092008890e655294e55d99890085960c4715889e026c252add5aa3150cf1d0691eace21ae6a3872773335a45b46b564111a80130296123b17a83067099752b486a7386a852484b59ac4892920d98d0ea914d159554444e5805c122488145a72429e28decb122532d4d86d0e9e1acace28a48474734883a4355556114701903a522b51778605a08491623ba8ab9343b2796a814c49b68e1120001108001110000cca22308d4494ab43814119998248209b1028b91a2050cde5463ab1b1643cac3653d5acbc58bc54d0884010890010888010652c1000a12954445aae19d3cde62ccca0082303a2945ce43842d6518d3995b2a1b09338d5b248919b092c91880053820053810053802052849a088a64d10e140411c64d949da818920e46169ced04a569e1a46194d16de5f0c40029c10029c08029c02029424cc444ea6a86ae021082e682b2d40c51257123486af64ac6b89314ce6c4936f804a0911423bbba593a0aaa8093309ac1e3a83493a0424dd62e49d4a5459d0c65a591b2c6062226668850f24868aa0ce02a0528d702a034a73988cf396551028650f6d4f6cb3054718224018222018221018194d0aa46514cc6d36e0022c948a6a02486c0e5208ab144d796770f538b58287342697930f4e5379341aaa919db12221285400880ba10c3db240a831a42d3d5c9932164ad1b54c0dbc9acb545088400c89000c88800c652c1000a12515444572688870a0f660a2a02c8632b08eb520c49058cf714789825274736ed038eb44cf72810b31112c1999a284205280b9a0c3bb1a530311c944d0c228d922b4dabe564c2d94a54504302444f668886a14d40b002c9032664f5620c49196d4eb270952cb390ea738ea84af518224003a22003a21003a14003a12003a110033136463334555288a3110999444017056822a10646c3585947c19ac13b76b4a728782bac835b29611080111200111100110a00010a0011090011891113cb55a9aabdb0519a088a4c80844538931894a602dae42559be3329a65c4b23a5635d9ac94d089001c88401c88801c84400085001084800cc489dc8cd892169181120445cdd80414a4e16905dc2ce2b2cd5af25e268918c5b0aea59609272260 []
private def s9 : State := ⟨[2308,2082,1344,800,225,31],(readVec13 [0xa0850228094029404902421208902480a301110884440a121088842420a0a1048822410a0610288123201820c085402901420a08,0x6803081820c08602248122090848221810a08482901440a1050425012409104841900c4060a901420]),(selectMasks 0x3f8fe943fffd6e5f0f80 initialPairs)⟩
private def t9 := readTree 174 0x2006924924924925808014252492488c910d066722756b2b4ee0e40422814e509657074718862a14f2d794ca92ad6330d2a18f26af1381489a2359112d39ac00a0289acd5c103214b253e0c34b9ad45d294e3c198bb44a13b5c5050a666eca44532c90a02610282735040c65285334b6e2c958ed50a4cb6f08cea70a8f7183ab9111199b445299888880902ba058b3c49191c61ac4b655a4c2b3d52da4b354a5e3921b49006660000cf0e90e6c04444438348acb042682410c07336d50e8b4e6b16f128d56b934ec68412c14091414a21b5355d92b2a80b99e2a5ab848211ac05d20cb52de30cbc0c539338b4621b5494a0a2a844471130d48d0ee2ee024082690ecb61653464f304e2ca906b52c9786acd747134b36f2828aa1111c544322333b8bb809020c9dbb2c5014329386138b2a49a4559acd21db5bcc32cd1ca042224444f286772d6b446686eeae0300ae8d66ce31841544c130f28b6356b8ca993153178c986b454010889e111b4a22bb2d312aaa01c9980c03dd0e2c1884923c265d4b1be55936123cb456522b5cb13d9d1089554888a590ccef311411dec20405cec5195e214188e6830906a6e11b0da96626da1e869d30ea4a7851542223a9a869467717012041334a7659b20c52b0c281654738a96459386bc896587a8c0d54ed0d9990e2e1698445de51004094c8b041d522d9c12299e864d0f2165e26d28ade72996629a7044443773295198135a1191a2a326067053b8c16a44270ab480a2a36957b2154591bc8683b92715c8a000000d08de22ad9e2ec4444955b32552988de854826506cc6425b0ede10a1d582a1b2d09cea2d1b02800000233287787c1b61111b7a8c943aa255614209139bb0c0983274a5648062ba748656173375619c1120001108001110000c99aa991154b9dc532d600088ca22c380921cb960322c4a15aa836450dba5cb51a9bd3643db644d1461d20884010890010888010652c0400a12340e22236a84458ae8ea311105336d264168791320c0c2502d4ca774098eb4e4e8a75966f2a8859034428d0911122249a4d23b144183a00902cc32e43388512b95da5e4c1bc8d98dd1ab49a433d1bb24c0800004444a1ea213317050926a4c695895f10ec25063018261ca8d51a01acdd4ae98ec9855ca58c0403bc0403a82202c32ace666645084d48c02608508a2d52f006b27404eb8c29356ecb0eac36504e93100224018222018221018194960200509255522229873448a3570a9a30110164b1768ac152062490c58b498a37cc1b5347b8336a87942b9c9e144455549110dd0d22150c8180640d8a1c4dd84295e16e9260d8ae686d9e6b0b09165ed1a0a50266922227ba34489370b75011015481738a5c16062490b2b4978a35c1563ac89c3967a638a2961455488891dce219cd8a04c180480c5125624169ca2c9f1de0594e50ee9a172a59ad2adaa5250442006448006444006326cc64446af73876f2cc0022308eb54024886a56110d4b458cc0d88eb713866f971336e8b1436f8534f48224003a22003a21003a14003a12003a1100331502230d04c8e676d6f52aaa408c80202a705276a0822090770f74b388e4ed158528d94f854d2b46e5944409003890000222287b81b574524419932a46a5b8436079215029971b34638061ba7385167a8c05419211080111200111100110a00010a00110900118a580801425244aa26667564456ee8ea148210026d028b6930a40c65260f8f957092d18e4d7519322d4a984f37341bb9991d21254aba022808340a90bdcbc031c4985e2512bb0dba4a5129b2cd2151431c50a8a86669250d056e6240260c82ae150b0d261965562e8ca470d36f34a52502e886f2d1400008889c3b39c9989b929532c8253903120c1c0dcac1ba4b533da4c531a2c5059a0845042230ea70a444888874b448cc020cf072e340c218e491288b1366d82c46af35773186b896a52c409010c090101144a8a4445287327748a4e8002e06314caec0b0e52b25523747890c26c86974b1036f686c520011100002c22d1c02b8b0d233949c3890905404b52a1cc3a2dcd44aa1b5baa29c042089001c88401c88801c84400085001084800cc5258080142524accca8aa44704f446ceb09000280722ed0e0c538b0d6b44295786f268b51639675242e9847313000c400000b12a92302311c9ad0bdd41cc48982c03a30cd13aab5a41633915a3b0b9558460aa284448ec6eef160e20206a2864c10a934478a0f2692ed14eb12d56d1032d696ed05142a29199a5143413c98b0098320938342d25185acd50ba3291c4e4392cc33d8ca413cb45042224444886a7331724ae08802e0b4c6d93082084774528f570b82a74f0caf76f138d127452825111333647255677249420760130964815280197358b37cab4672957b52b9a236ab48c2a85941900039820038880009110c3c2b19ca152a51a882185494193ccc10a33ad43183b28b3d830a983f0622266668e452ed34a6840ee03004e8ad24c0370649478f188b356c34ad132d8912eb96b45282492492425a0c6864a994a3333300000258722171b46719302826313c685c749b8ab0456949a85b759ac2a2630a6244615d62599c248888000594f2ea891aa080588cd590c6e25d519d6006532016e251e441d2506662473344476858a4115901033820278169340546c59287cab341675ab952717a8b4952901120001108001110000cb33441199a2249223a988b328081bc101620b341a324c4db8ad50cba9b94d5aad4594d9cabca088401089001088801066a92da15962d10a0888844440d80e4694dea0841c1682d58dadd26324ac5231a5d8d231e454ae6044803044403044203032ccc570888673046e6a822ceca0208e2405062cd486a736f8512b75830f290f6ab53651672b52c2210032240032220031966659244433233358841169601048527208166a4363399a58c27bbc15a47a9bc217a9c3b5794112001d11001d10801d0a001d09001d0880198aaad39b34d3bbd424b008ac480a3419013d8ae2b39d83b0cd9a450da9a154c5c9bd21526414a0884008890008888008850000850008848008c488919911a60e64445dd5de4d80414e840ac5c9290808d965d8e2921f120e6f15aaf163126a25844800e44200e44400e4220004280084240066368f98ccd538952444000026ca2a5098a750402e2d483386eb69152d20f66084eaf136720c772c2492492492580801424924cce1488a2e552033170286a804d9055ef290818ca4c1dec62952662d0aa16df19865e150a9b2780004482622265456b339a1111798c539148310b74252b707630a620ca1965a8ba84963c0531961045121ccca58acf118d9ddddc05411a08719c54126ea5826f20d29db0a4ca960a2eb0e0d68a580005654611154642a7b61222798c259334720a75120b7518564a0b4031c96483a96b8c02319411d28d198d1a195d84455560c040a5094b055e982540dad8651d2a2dce6e0e88e2b1ede26da50000b61b222653a528a11119c79844395362107172a0c75c4698b0102a8954a6a63b58b03419420455258d8dd9d50ccd5544600481cd08a8d446601d2dc2e4eea11e596a1aa5629a50995e6a5066146a2537775855544467010941232a5417709a0673a1a652894b83682c3a98b35b5782901120001108001110000caa11222893754b995077560480b01233a6421781b082a90ca9376538145c5c478696b457c2b969806504455488b29d05da0ac24ca19cd66a2c01449c29d58611ae10c9270de915acc6a162844200844800844400832888710d2cc538b864aaa2d47529602e0742450b489210d89014f23670ca68738f6562ac4f8af713822401822201822101819544338b725569a96022201105430481a279a821470b35a0c6b56b2734a915c7bc138967b9163c9a1108019120019110018cb223d1ac36312c41011100882a02588b1cd410a3829b404b42955b9a3c8b29d2e5be394c95c1cc089000e88800e88400e85000e84800e84400cc5128a33429112242a1842d019b8100cba0d1b6518903b12d825e44d0c3249cadc63be459aa14b54d0522666cc444d68a80b0154026ea308ed2b520c652418cd0a6344936916eb82f08656b518221002224002222002214000214002212002314201918c222ca964d93624444eaf30669354d240e0b82518eead6818806270b56d6a92d48046330141a2231113499a85048a80a3c8ba93450c03214a04ddb41d3e52c1b2bde09c2b9cd145089001c88401c88801c84400085001084800cc5110ccd95566460648880cda1d281c8219c4648d102cd616a59eb192ee5462a2e899c6a6f0960e68 []
private def s8 : State := ⟨[2082,1344,800,225,31],(readVec13 [0x9014602221108882440a121088842420a0a1048822410a0610288123201820c086022a01480a1050428113009104842411120888,0x302180892048824212088604282120a40510284141094049024412106403101840c15202841410a0450128052809204842411204,0x1a00c20608]),(selectMasks 0x3fcfe943fffdfe5f0f80 initialPairs)⟩
private def t8 := readTree 4 0x44401044202822805803 []
private def s7 : State := ⟨[2180,2082,1344,800,225,31],(readVec13 [0xa105042811404a014a0248121090448124051808884422209102848422210505082441120850308144091820c085202841410910,0xd006103041810c0449024412088604282120a4051028212809204882420c80620305480]),(selectMasks 0x3fcbe943fffd765f0f80 initialPairs)⟩
private def t7 := readTree 592 0x9080202528200809498100404a50280202525048020252844010129242202a88401022929040101290900304a4a81004049888b22254d999c444ab4038081290bc2a09d021c3042613d5cae365cd3b294de239d310bcc1abdcf0712c8914666eeecace0240a4b2281356087068ef44d142b37168c52d626a824d2f106eb9201cc0a2ad4199da2b2338090213cb5049d029c41e2d8c55aa3b13c20b54adc9d8b4b92293e4906cea892f2666c554aaa0210844e092b4c086a6b4b3156c2f8562f12c54c38690370f275652422222354d913bb945aaaaaa8188309429822384be2391e354945e5d31c0ccbdb540c1d5e310c2cd074a26672f688caeeca111020204c52f0914760690817596b2c2f842e8d4ad6b52642f2b0a6c5934242224449a3a0c73639846665210068965b22474c51855a0c9a3178b18390c737a4376a89a31969a0e20cd9e515669919c040909c594624c0d6142ceae9a551c8a5e8592e6e15a9ce1d0b22843448872a29255592562366131040856164a818c592502473b69acbca0327979abc87ca6c95749a124909003049cbb9199b452224ddc3a82b290082390a28d33c81a43859d5c3493ae2c6314c609b249432d61dad4f06b170666a56888ea04b320208e42e922d120690064d0a24f52af8d351746a9744cb986d3524188899a2aac44a3ca9ac200b019390c300c01c4d2be2db8d42254b5934a51bca512b5b929c9000004448cee92c72ac50870374a62ad030014490e58133482aec6ec76b4e805672ec988a47280088d31d4e22c3d2432aa00b121190abc883b0402dc65b543a1944baa5ca52b1d89cd5c1cc9094820080948480182519111354354999a2bbacc25b2010820992384963e1dd1badc5b252cb8b52bcdc4c364ad340e28b24f06cf488d30666af32eca0240e4632b01540870c729642cb2f15512e2c4b029968b4ac4971c38888c99cd2b22b2285cd30081211c0dc58e01bc0162549db2be2d13a4b2ca43b54ada9a654a06cc2666b4e8936eeca12a20204c470f28ad40690c169770b22f44348cb8f49042f2b14705728000011121bd49a2aba1421c09559c8ac0b843145d8604bca5ad1b531c8ba2ba9531a3e12b04a09482008093000067967c333456654aaaa41610214270a819038b35ba63c2764bc89cb75649894a835589256279a20e068ccda65115e5d419940411484a31d8640d20c25e646149ee92d96a295cd92b1890caea48326233386744498b570986010452154b1723034830ac97b81659aa968275b7963ab67265ca9410111142b3322cc4da32421bbbbda8118c18e24bb110383024cb5ac56218bdc52e2e0c55d1dcae30d63d20a662b0b0888af11088cc0e202c4e6470c0046b92175129530e28b6374ecab4372538c988f712c251080202504cc8a351b931253bb151119a00ac21ab159c4882048654e60d13c35ba9a535c5be22b0b9cc3ad94f00222a6d0eaceeea74d002486846f4502200ceace1936d50a689513664af51336d58b6931c21a09aa3c46243dc2838c3300933191a81351a4845045c48be5aa54e3b12e0dbca548aa3daccb002622468734988f052e864a402ca4ad16f05222153418172c8ae4702e6950cb2f75509388d67304110158949242202a1244645110cc886c92d752f4b54022202a16a49422e4d0f018750d34a876f936634f692f0678c92b8d3054c2000001118763843545614439592ba5762b42760891860109483b7aa72453a653818347abc15a09a1c44558e59151a5282d00409494c86e8c5a41e02df1e595225a1d0a1255ccc6a1922a6285222224448766926aead44a8a060240d12e2aed428052c571752870acea696f4cb5390e74967513380088999ac5a2b522b1ca8099392390cb40841831d8554ab4239543cab5d4220cab23cd4600000022270f888a6ee628699912574b4c52850210a28c1213566a8f0cf047756eca62cf16e6b41382900042840042820043040043020042440042420043941111458b6456226501034352072891180a9a23c5864977b3682967a4569c75846ab28a1284401012921101544200811490900324100408a23333222444574576a94246603108619658033202b846a47195ca8bbc8791a5a97257cb49c71a59c00000959ec44552216e4e85589064c819dc864242ead94e1d228d0959e9d0632e95218230000022246854645362743712a5b51671a09782733b09a8491563468a0b834ab34698c258092000008890e2d0e21249d0dc4aacd6a1c5c041895cb026550628dae8e1925626e996431158e486111122243a34a3595a65456370120682b1577014924cb80ba9438567a357c8ac79c893a4829b69c084444888d2122d0dde89cd155405814ee05d9705248289c2aa0d1f1a59d0e632e294a6dab2964a7052003150803150403160803160403148803148403172a22228b4d08ac6e8c020446a546f3036214e1898f34ca9068c752b172f12e6c8cb65114290018502008282018482008302018442008242018390000087354434388b21a27956a962107375b09041ba4587384531a69c768184a35b608a142200309490880aa2100408a484801920802044c8944cce6311121d55541e61c04118895e9ac8e00d14313072619eaf061eda6aad458c65e2cda8a7836713338294468565098b010462257c5a73803450b491b86279a1296a7ab8153197863a2b920c604ccedd5156a119c26640409099c65a44e80d602ab0b2d951e12de05b096d0eae5d4d0b250111112332884445239b34240b607a065971470c13834c45c8a82b69c3a926b56a723958ba526919c18e199edc924d6508a971f32c04405c150e2b046d889c318991648ee9224ee195ea714ea4611d68e7852001150801150401160801160401148801148401172a22228b30c8af248e020686c56e51432216e1878ad2f4904b12d4f4c508b66508f4cb144090102140002140022120022149242202a129180005dbb5219a33c2c391110ca0810a328148d065d59c1acc3c324ad1be32494539dcb2c53e5922b5100000222b04ab7905182a8e634c8536e4e072c2ae031306b4c52946d1690ac14877258ac81240000191a453addc3a9a3c895022c538b005b1d4ce5c93a28c35c10a398c1b15362a592a1c808aaa9088a20ccd6151581e414405cd51921daf28808d88160719ee5c62d64ec658aa5061f0d66268711138495356a856050102326421b641a907630bc89635278a95475839441a785a9788155554d2cd88898dd9ea00dc984404092651684615810aa01b2e8e71d21e0c5ad9e89ee8e270a516784921200609351664445b333874965058010282a16892a64043830cb915876a2b179567c4359a97b437ba940e06a8ccc9d111540a40411499d4e5aea00d141ea4a05dadc4a628718e12e58a115ca2035183336a44966560a0104527126b7a890348306c8675a41592684a13589b725327a882d26d21d1969d6599a104c0565c8c2b06e0629ac99a4d15c209164c8095e0e1d1580922860800460400452000450800450400448800448400472a2222a96ea8745708020c4665513303620f4e198966b2cc55128ae5308c76e8a8b4c514211000214004212003194a1100404a4844055108020452904010129090030480000542b211121c31b3ae42c8d59a3b4b8a8105d14864a65b229bc50c1e32d9c0920b43d1c13a4e00222244554e90e8a572e025086a632b6218c40a149172cea70d8a68f6d564e7930d848d520000011123ba0cdbb6121c195358e540a80229233844b621cb8a9baca0349949d60ad92b0c80000044487526262864870c541639503000aa4f12472d28a356eec73682aed2ace6966a992012aaab5e1d911222233c1c1208808531bcac00bae04923122541cdb3e0db51c0c15de51bce239ace0a41004049b2b32223a999c4642b03a8480a15140a58cbb0021c1b44e5b8cad114ad3b5e561a613ab1c5d4c000004664f5284e22650a748e2cb502c00870210f32a48f46c4e8d20c4b6b722e682510304007302007290007284007282007244007242007395111145a64563b74601022342637981150ab80cc79a684534639a58b79a976845ab238a281004181008948008a41004141008a210041210089c800004cbb21a1c3c410d14b9b524108034ac604aa9d20db38a31bd2d8c25db9d3a9b4c50924924924921101509493a223bc5349b5c1dcd0dcb5aaa8210091a5ae23c0b8553d864d430d91c524e335418a929b449b10ad006d24891666c90aaa0b0a4020ee42f4b7388086a60a96330d4f64d046d826952542d167585242112242b9c2d43caa49b80b01908dc8142021c93d629cdad3b42d9323d59a33c0acd2b49c806ca88d0670eeeac16d002046422f69274087080eb84ad42f13368ac550b26958cb8ce571c206a96b6222244449a8888245501355371685b00742aa24029685b7c1893a91a67b3b97c6b43729a0045921d4dea0dd9cc0588c950ace442181c12e9ea1d4e46a0e496e259245165a916182111a24833359b466099970656401735461a96812023680bc8bca5872495ca35ca727b498a23ca49e124848019808016444446ea10888de15cd1a61e4288d42cb01045aca4726529a0c1d151d4ec4e289e95218dd5a250452349964932a59098010632141ab758706a50a296378453925b4a386682197c4783880c5d51264ce1a5d6020540409c98d2629d010e1c32e4ac619d6a94cad9169485a58eae6303754478338666570a70102321316a45904384065bb57916822a45798b949b758762a880daa9122cccd95155816142dae4049d8a4716de8010e28d4edc61a54a8851b1e450e3321e514b2a7006665a845999845949777781101324312b9726107066a90c8a17455c843648ab523b8a5ca53b99a15997166516a6dd268de804461d804c90c4ae84998022918164df2a116e6f19d2f20b21e6ce62f1678088863c225399a55759141a4601722413851b8c00250a9ba7935a6b44397866ba37c4c16239689a122322889b364694c9b7665011173330150a542c617238780c3a8b6931a4b6a952ac94879546b749a82a220900b92200b92100b8cc1c132d3a22d33bd3a8808219091c00c93532385dd659acc293a23d49acab0d4624b9c50a4005aa0805b04407304405a91005a90805ac519995e111d5558048d0848d684182011d95acde456a0e99d5e2924cae611e62e00492484405425c444d4e9d1961a2a81112088880426e49d508c45015e829ab28d5a2e50ed6da14dce19f129ae4a700772548a3336466406623990153721a1c698798036064b48c592bc795a4b83b21845739a2920044492288cd2609dc1554de0058c9589055e86180dc326eb2124acec612a5f2e6291b0dd6e50777784852225486615b92b313109a37a896c72012619c5b48539a0a9b43648b248564620592122002121002088393ab32249332b5408809a118994d0c38502305bb2648ad293c2593c2c1b4ad2b4d4450a40056a10056a08057044059044056910056908056e4199966551ddd5004c90858d6a6182dc181de48d2c5628a9212c60d62a5618f1e00492490880a848888ba152a92313e4849299998401bb438c9c8b2022d85655d1243cb23150ddc29ab154dd1638cd0aa82cd28f10ed3540030440264e46694040ad2d1518d230e744ec368a96b163388aa8f51200323114a2bbad4c503c88198091c1a925418b3b13c063de5ca8a3d54b1a5b2a8cdd259542c900000cb764664f0d130822329438e464b028015277521691446caece900b8ca2f0ad626af20244019242019117322739874b9934419010584632041528a0867c6993418a5b4927a675a19356738a28812200c52100c48a9111ab49ac339b5320880a01a0993d0d142c049605dcb439a2b52bcd8c4a3b5d2b3c9460910060908060441998e94d65e0d6225c0508d04caa04982dc1831a95ee44d091e15a56e9d2256d669e2048889222acd90da6e71d9580445d2a8054254ca185ca85e03128e95a4d2df2da254b2e4e1051aa6b20a8884400648800648400633105086eaa884f2ee2020a46c64812f1148ac08d6a762f4264f30b448d22d35713470c244008a420089162223a476455579847110130581326810252569750b9c4873baa469a79b46a41bb39768c10a001d09001d088018ca48a65ccd888996dd5981501aa840cc0521505f168e4c80c9881b2ea0552d71e621adf0851e62a5af2a803111598333894a47a73554010652468175613a03b0ca29582472917bab84539976297b2a9020500254800254200254100252200252100258a888aa52a511dc24808319411acc488d03c83e531d3c215ca259ac333d922ba131c2102400ea4000ea1000ea0800e91000e90800ec554c96152e8ca1004190848dd0626681e20330dec59168d1d9a0dd66c966d698a004280004280044240043292490880a84a1111662a322377778b029344440905c5418746161062ac07aba239785a3869c82b33894baa2b5c9c0c9510a0ce1d155409c0418c851a9e54d010d542e2dc869a25ca266d04daa1ca1669e205552446833377476a0823666010352141b069547436507986b9a2a582a84793921ba8c3782941033312c4919d55493283b9a200b9d2090aba430401b33d65e40c929da3c4e5ae24c29495ad4a0822892c6ad706ad0a02e0a469240b223080ce98d4f2d065764b350a6f5266c549041b3322c5999cd24a304483da00a921090d4bc30029c1b4dde40ba2d54b62e21c3d63db1b954a0a40008a10008a08008910008908008a50c9126d50eca9615c04188c4ca946625c1e8133164d21ac9662c85d19ea2552298e18812021812020c0400b5080205040204880204840207242452ca282ed0ea61463004ce80650528f572aa8c21450ecb934c28ef08a2d0b30421100021400421200319492490880a848888b521c11b3133d013a21a20482b29de1238c1064588325459cb3aac8bd14d644b91d5b0c2a4d0510ac924455932a80a126602c706282d46f000c50e538b34e87192b6f624b8b6e8c52e95201088a2c91144ca2384b03c180a9c1ba0933d0802945b4dadcc3253e329d596561cba624354904ccc8b2444e8928c12086602a6862e25074c00a4ed099792f08b4b72d51625953178af1520602005a84017a82017a44017a42017a9066654457777453013223152731860b706907b54b83982a4568c944a9158649a782301002d4200394100392200392100394a9111ab1aa2521b340083ba0995d0c12503c81223cb5c1ad4db2cd2c4c60b1a9db1431808016a10044a08044910044908044a41998e4d5dddcd500508d0549d2a582dc1981eeca604d6a2e94ca0a6a8610d971e084c08020252814010129282401012942200809496080054420081149620014e08014d02008602014e01014e00814a120064820084138561333b974445760102527940a63b0348b6c21b8956a869517a217b453712a6853a9c8e31000a70400a70200a70080a70040a549bbc199caca2a3380812130c5039d81ac5bcb0d92a543acb2120dd299340bca9a4e431880053820053408021808053802052a4c888ccd555915914041d0a06a4088c0de0d95c62a592edda452a2ae4e072959592f220c40029c10029a04010c04029c02029527022666ceea8e8c0204a4ce34027606b092e48d02f34d134a964b7346892d106a590c08888a21cd333cb59111152aa02843c19d902888255c8d464dbb51ca93b43b64da31a2ce623c14d0804444001522271d940cccd124aca9a8ed4c90408305c65a56de32aad26195e1a421ea5530594e68c40029c10029a04010c04029426d12666cb688aec0204e4a632e1340690c9702c52af54cb02f24349148d0468f70408888a19a333454c1111101ba03a84a93413a0881d4d0b1da3562c2a4bdc654d5bc1c65a59ac94d0222226470f352e000164b0708a94d0ec80a430280f832f476b2c53060566ed93524b74740d05301121119aa433c3b2b3088c9480985ad23b48948985c045a2b463d1422d3dc9d5a638c29d13cb4c092a221565c449b41b2033334088a12a80839949d308a2d82c26413d649adae38b13cde454d953e5a1d4521820052a10010a0801091006e90806e910010908010e40444552e99515c04a14dd0a9e4c44019c322e98d0aa254d5b109d8a4d2a10eea00c10029c08029c0202948803648403648802b48402b72022228af50ca8e0246a48c704d22200ce18b4f128473470a8914aed6ed0e73750025088020252c1000a8840102289a198889e5d1551a02ce6c04404d50ea1ec4588009615e94f252e12e61db2b2e8b2a45cd891ee68c40029c10029a04010c04029426c22666ceaa8e8c020484ec434027606b11290d22f452cf4a916b74712caa69190400000088abc41e338999c92c95d328e239930048a384d5a9343a439dad4398c22955d9b50c9000000222a91946ca2666f052574c82a9465200e390130ea84d757084b4cf0c62e77186ca324608014e04014e00814a4401a24201a244018a42018b901111549b6545701235374297a8101067ac6293a5846ba4536c87389642542b98030400a68100430100a64100412100ce2100412100c1c80888aa1b32a2a009529b213c5c88083b53349c5a922961c23cce3c3d9c1a154c00a1100404a582001510802045008888002a425623181999cb41595329a39948a810608cdcab423d46255b2bd43e303dc9e0b2bcd188005382005340802180805284c898cce5e115519c041509c85680a4c0d5cedc6629195286e1a5e2cd9a461a128a10317113338b6455470b8406a01254292174aa1003583b5b8694a78c764996b3759c67c328a920044440015211a91940cce224aca9a4d2d4ca04081c465b16e51eaad26195e3181e94dc594e50c1002950801150401148803848403848801148401172022228af16ca900246c68e56c522200ce18b4f12846f14d2b16eac9470a6b375002140002140022120021949258200142400000445a25a1ee0488996ecc8e9505e08ec008c595256da5ea129492e6a1e546529a1f01d0660000001118774ab61224bb323a58165723b00314909982764a582b99764518496a7a46518e004444001a25b1ee0088d6cc4a9491f048ec4100d5a56da9e61215a68a1d42531a1e99e12400000011158acb89122575373a268640235013142b99b578a64a42795a89b4176b9846108e30080a70040a5420011410011220011210011880888aa432b3a0091a9a194394880833b6345acbcd432dab3d425cd42123d9cbf1810053804052a10040a08040910040908040c4044455225515c048d09d4e6ae040419db09a0e951ccad921e6914de60915b25f8422000428008424006329422008094b04002a21004089b2aa999dc224abc0111040e0092213b294e29801a44dd0b44ae3de40b3d48dd1bd48b5a1bd5cc063422666d28aa8c0c412e024a850a268ee2006b1774ad2e850d34e99966d0592d5930d51c11091189b0a53dc1c082a829844b23653a9101d45b38c25e54918ca33dadb9ce38cd240c71810053802052a1001ca0801c91001c90801cc40444551a5515c04a14dd086ae06c019c32498e951da6914df1898a4d2950ee5f8a04010c040299040105040228840104840226202222a86ca8a80254a6c84f1722020ec78d2716a4f44c708f338eaf668a8552fc2492492491b33c42ca1e38b008888111101a815d1a8e509329041ccb49cad3a5e448db23dc21d23e352db22c4f02000228cb90a4c24454d54f270a6528e540002e570ed0936a74b828c0d6a3270d6862a95201c0d19cca2aa384bb84330092b94a0dbb5001ac25490dc32529e4b942e09c215b661b3d47004448d0a8c92ae6cc4b00426a6e2372c4400ad4168d6ea7872f08b1568f0f34828d51918229933542dbc0000088929a1cda900d38092a320b2611d2bcc5c02949d33c1cbc5d44bb548074c568f2f6000022248862b2c5714e02482680c684b52d6f0af4c532ed0b430e108a19182633938d2545b4000009110a22089e2cdc82d3011a389219d40e5ab4d033c45b60babcd4338c594e09656635d3aaab9401111008881b20248b1945390e35832d299a55bcc6210dca42dba49c5bc0ab64d1820052a10010a0801091006e90806e910010908010e404450d9515004a94d890860c42c1d9e50e616ac5615b1e125e0d099d6a5d8c10029c08029c0202948803648403648802b48402b7202228ea8a8a025286c4642d02160ed34b2e7094d42b68b8e51166aea734ec249a5991e32c71660044408880d900dcac90ea0499b012e568de256b19e2c5530c6516a1e646d6a60c10029c010294880354840354880324840326202228cca8a80254a6c4843262160ed0c8b50e6f22a6918f2cf0684ae772ec608014e04014e00814a4401a24201a244018a42018b9134211368a6304785209356094141a086273856a96a12759142b376715c27830400a70200a52200cd2100cd2200c12100c188088a32a2a2809521b12109c08583b54acb1c213b48ab9ae3c3d9abac54bb08cf14acf7770e40000244426aa22873633874c048a82b64846ecb153934ec110e6c353018e421538214003a12003a110031952965538849a40a8111122223306019734460122b358a731ca39b976b5ca9b5488b674a527c89810a00010a0011090010c8ab308abc4cc5d04d191112221b9830142da0b01320b8cdc64e2d341d9ae3d3e4899da3d2a943e4e084400085001084800c65523bdaa552c3c800091109aa08b1b64259d3813ad0b51349e24c5abcc3e204600a09cad40905cc1810052a10044a08044910044908044a4044519151404a94d89084e042c1da655d8e10a9a454dd71e1ecd1d22a5d04924924924960200509492120062420059100001115876a9b565c222222343a694a231041317c82c097c58b69a68950b57b86194a785b56209c098c88911126195812a84041d4c55aa1a10091882ed1e6e0ea6cd59df245484ea5e0e55ca4021122284534b53c82774701603798c76112a20b38a09948b536a54a67b59426a4895b53749208d0888dd15a11102c6d004154c5f2da5a80952820b060da5ee95cda6252dc9a860cd228a400000332786a688c561111197b7943aa724514701839b29809675a1268750ba6b235324865c35109c12484801890801644c444cce111125a1d4161580409c944d65c500d2102e92ea259d49daaf298de49aa5625acaa50311334295977553854014032516987187305b670a12a897962ba5834624a698c4627880c44cd0a5621c958e0900500c945a61c69cc26d882a90a6d5da691d4e2d52dda721a8a28325333a4b4294708880106527b168153036730a7c9ba2145645824b9a73928424785881242400c48400b224ccc445308a87670d154f02020aa6249412ce04f0c4678f5782a92b06d36970f63528f8c7092c18899a492b3942a9c1200a019432e438cb982cad050cc5338954a32b9dd213b45a3494506ca666d0e912eac0ed6020484e63172b40690812ae4ad42f13308b4436d552cb46857140000119943d52c44288888d4e64a1d2b1140a48039d498b04a192bc5b342285aba59530dbdd2b8ce00000a50e94ef0ce222259176f26b4d0892264160b22d6e12b064366f0c1588c6a4a50f4944c293403bbca4c42a44d2a2caab33308c009911895ad338830383e3c1e4c5aa55b2a26154dc0d4a1d21de4f000004a50959796c22224c566f26b4d0894264118af323812ca46950e704c16a96ed4f02b84c213424b6f2b1578e9392eee222224440ac60d44a6d4e2840d60a8e1098566390b136650f88b26d314930639442440172420171142224566646568561158019043132b18a27270b9b0659718ab3459c5487836a5747a368c12200b52100b48a22aa34442343a80db009921919483bac5b48502c2d0b3950a2bca5b0cbcc55e31d4c40924b0100284a266692234448b934672481107701509315c1b763202876c64859b1423a967a59b82bc3a54947a89c00008cc9da95e6d8e09a04ead0906a0415dcea22426cc946591ed6a59c8d5518315182283666333b25459a2650991088017842152b9a86303460a6c5b97c8748275c143a12957364ba9400000444e1e921aedb054c9e6548698c922d52401c5145425b0e0a9d20dadda6a8ade0f1d8d25800001221877b788542414ca3932a56157943c0882b90809a2173546864b37512a64a1b45609412200212100208a991a34442b4c4d408a20083b989928821b222c5cd44d30aa613abd92d34b4559594b9c6091005690805645c88d1195561a959446180501cc4cac6809c91e52a56a5a2d5cf1a092da26a4c571624e30492545567a6793246399031332984b60102481ac3b95ba40290c5c12645378678b52971b8a67cb738aca00d554cce6dd1a29142aa8200499085056a25400da0e8f09861d2e5ee5499ece0b1e5a51ea40488032484032226842a68f6716af4e2a02c049264d50a535216b8182906eb0e8a476e30836f0d66d4510244018a420189101115386653665368744012454852ca941100763606328b75a9b974c9a397c832b62ac8c12200c12100c0883bb9ac5d1cc1ab33200921a0a943153c8033bc05a5448992be429a55b48e5b1b4ad44092324377328583895ca75111666434017042528166441970ccb053a28b549a89b36ba9873b16ac39a2a000000444a1eef221485092564c69509dad0e80246d458255c8e2918e1d82de0a990ca195d24848800648400622a6c68aeeca948ee2320204864c54212677713170ed882b4b4c8728d4ae5230f6b0f510244008a42008910000121878b857441483932a56775943a06b29406092a185746801b37582a613ab25418c10a001d09001d088018ca19c2222caad533b38088abbb59c49c8081194950bb9d8822ba055db0e449ab543c4da2b4c3565e2512d3085000085000884800865249602005091111344379788598722220444506209531826413104ba97877c3659abac8269cb3aa8567bb25a49c08d8c88911516925c844265006014c69b05e4d20824ca92256add4d9ddad60ae931d95a1ca48000022248ab657758211b9cb932a64803715c01621940998b437a657651852153748ca2640940c4cdddda0585e2600a111100816d49458a50d01da0c1f32186e68e8f2ea2498522a5c6d5a48488004484004220ccca9108f2ec832eb40246a626562f4c14a0cc0f09672b450e8b92f491362848550b14242005c09010c09010244010242010290666458749554581012343132512a60b076605c7a8314959a5447b829bc9796a878410880010a0021090018ca4920555222473479a86b111136369805133782a1660509246012bc9478ab6b7ac49a94c79acb84c8b29e00002a92cc4499591e584c8de6308e516dc4c03284829ee5608d930e040986e9965221952a483116444593385b6505809901428273168a910043843bccb5876a229356ab5976a7cb472a9012200bd2100bc89a91b9ac9cb3ab20d380a01209900c514d38429dcb2c8e3a61a93533c45bb4a5ab4144091001c90801c44000122984c5951aa0889e60c4a514c5481c1cec2deeda85520d8b02586a615a91a092a30488022484022220ccc6b1065106c28aa028ea8265084ac16a0cc110f4252697384e756eb3523767351102495935ac9be3944c48888880000133319112aaa32a5d1c38833615a4ac8a05b89d6548463c993dc1be52c4054dd8064d4973092573222220004888446eb04ceb5020c8254727678f3502cd78a10b24f94e2092814d34214003a12003a1100319989a1a53138a581466647224333440260b75210629394b0576cc37699a2817a58b4987ac15513ba9e10a00010a0011090010c9c2bdcb5663cc58888000012aa111a8b324d540812991d419623a4b0c386234c3d122be5c4885d4e084400085001084800c65206a47c2244a64605528793711301524531ab596103026864c7ba85969b472b1c3c3a87b428c998122003921003889b32c19ad23abaa880811238994a0b3401b835641234d451a5c8bbd24ac52cc1c00910044908044441a960d190d611405c95084cb2c682dc19c131964e8aa114da5a14e4624d229f0 []
private def s6 : State := ⟨[2180,2082,1344,800,225,31],(readVec13 [0xa0850228094029404902421208902480a3011108844412205090844420a0a1048822410a0610288123041810a405082821220908,0x1a00c20608302180892048824110c08504241480a2050425012409104841900c4060a901420]),(selectMasks 0x3fcbe943fffd765f0f80 initialPairs)⟩
private def t6 := readTree 351 0x801a4924924924921101509492484801825240000106ea8844470ecc932b2356742f2428057058192c956a6ec99870b4e6cea5102c8ea8d4a1340088a2b5199ac212280b9a1091c4d0db81d30585d4b2c2394362ad2349c394ad22cb145000014c8b04446f0cf123446a264e28092c46172d30c26f48ab0f7490184e8d70b416ad1818c2a231299994db2a8083a10ca853c2021a9c6614530cb95bdcb2d0adb21b14513521c6022222ee534aad4b2666664100cc84946062e0f56234d7308b44b12d692b704f04e72b6a84328133891155222351ca819a08084318a91adbe0122b854d3e1b25dcb3ac426312d0cbc1b25c14a06222466888c8d084e6d2d002a12b4f6ce0220752a7349396d04e6b057950764508cf48d85728108891149aa49db9a513b9b80b023c44bb608b105a150551cdaa3429bce5a9c9641cd2dd2294b062226a68f6c8d30506c84c02a04ecf8d00234692b52196a8d44f24f4a71370847370909447282355514449bc333bab2508881077901466212487785043830b5cc9678acba6926a9347a1275cb32c9a00d958cce56d1209d82160041108486e1e580d1982ceea6171dd4a25905d4eaa1d654a8e304422224ab14e47166cf34ccccd0aa6020869042c0b220b1758d358f147368966f24f90b72f584e468b44000011993b554adbb1c13c09d5a14a540b829d43040489935ba2db8caa359d28b162a1047088444488a0e652251ce8910d1999805418e2451d8054a3288c26f224e95dcd2f2a2ad9c971ef11a8a80000023327676a79c43827813a45214681b0938bb85095921643aa79645670b5ca2c34208e155544ca4da5aa69b29110888e0c11c15c465208160af172828e51a098e6ae2db24c4c5aa1f19e0a784022230accc6b3132747066eeef6a028508e5472ec22e0c0732c991566a5708ab85156c994b7855734010888914a2a4a43cad3299980b01b4ba0b39e090192c05454a2e5ba5d14ad13c44d3591abc9028302928eae6eb0d066c604442205356c8b26054232600390b4a8f172cceb578f718944ce68796b3c2482222ca71748a866f52eeee60d116b60240a5042f318360c948737712f8758cb28b5698d86ed348c5474c4120170900000317858b2752722274b943a6a165824190b3690509b7852a82cb357481a14873c26a09220880b448000019c3b64329111108c89d5a2bb1908c849b90584b420d2d3c5b2432b9d29242925047092490880a84a4222224664eef0e7253688488060ca12a4ae8d742206f4338ed6469351291514d967504d7926b8f384888999aaaa329122d2bb0084213a1e5050881cd9912cb3dd2645c34a34bc364abda939c70c222866a4e8b128f10ae026084c8431403526ce76186eb1284c4eb36f2ad5634acb3451800000198bc32b3c63c11114a3ca1d2d8ab1920d051ce060493c28d4135c32298d8ba43632d84b044644a6af36c6c8f536ace802202a108c516c23240ad4b95674e9317930e94ec7294f67871653008888c4429d1a91c14811121a038223132c14a38842d840e5e29bcd33d61bd49adb154c8db44b000000a2f08f65090445076f26b4d42c8a463212b6c08130e58370e5568c6e3426f0b84d4124411016411015910000014187ca852522283934aa6c6752317094a80909a41835768b2537514b62b1415608e122433322259b75c459bb665667111934301a08472b611038927b3b0b39546a8ca958c4a8174795cac5862a8000000c4de26589f2088a29ed15299c4d90944c2d2480825e8e16d85f22a15ad468e1e49ac250000001417878762b222738934aa2145b2315094960c0984173a56a738658a5b6271675b09012490880a8482aaa911524a4d3c32308888999982919bd248b1882c1530405e453ca5b324de394b5d43d8e51463d00000002230ecd32508e44453186a7490cc8e46360632e081330ac56af09754d8ae2b457628e12c0000008893c22c229640a12352c9dd2d339e21b0848be0484d3922dc343a95d4130b194592e04c108800c24cccc9d15d55511255a4440422988c824464dc16551162e85d99e2ea631eac909a2d298e3872322446b5578aa56a118697014083132419602b47c2a0a9b68a573b35775b849c169568929410a001d09001d088018ca466aaa6cd3864596d374eef000222b30028568654e210acac566b80d4e30893791578d34709394f8574f4c40a00489723227599449b56656891170104731325601a2b74a0299b1c68a3b744b578aa86953c4a8292204801c4808889142b9a24a3452330091b249a8bdb50810310222ce53c5c29bd52cc5be5bd49342470850000850008848008652492110150949242400c128000028d59c888e15dd25b246ace051f08500ae49c32616d8e2930e1a8dd58ae05d15a8118e503155448933368425601704212786a054043835b99781256ab8791a4376296a5329a8600888800162216cc15d2492991466dc5c8a8158258d45ed298dece2c542128c5f20d8228386733326442595606a0104821514a9a730348702bb275698c7a865934b1926c235ba8a00000445226ecb120850dcc6990caa1c942d45d81f25a90e2495a29624424d14a3055823061114449835777374550140526328570110467947b6a98c3b22b58b89a36a896793a28a0444451e4a0ccdd1de5ed88888180d14a966c09861ce805caf2922552e4e252b31a2e544e95e58211114224738639969725504340150354681594a10287b79a76439a283cb57bc2986bcaa8672980e955511220cccb125429c304405dac86491e459410e0c322f28a55dae1a9b10ee865e14cad2587372375924655565685119a010443232b60193cb48075c89a1b61c9a42b987a8675275a839220480860480808a9989c2c4a2bc4423303880b1298a14b0011c5481b4655c3ca293e34ac8dd3dd3a63a59c7084400085001084800c65249211015094908888c3c219b21c425cc1190002933954a10028bd4360dc66321adcd29cb95dd23b2a1cd59cb8cd00000664d09570ee26e52a7496a2b2e2417072c8d730c4e1550c824b084c4e346068311400001a11c0cda58ca193b2d2290b5b8980423da85ccb1d20c145183241514348e4291c500000466518904ef264e2c3410c8d2e341026b20af2a850f72751284ad646b7496486114488889112249c29b2d02b221a00841ab138dd238814d502a61d35c429be4e31ccb465be2392cb04222294c8e4446d516b0a486802a14f8d22b28021456e5590c86f8b36ed1267258d077496e72c430889ab1924cda4ba812503a913240cbd838d04498cd1b55c231952dcd9d62a3db5aa18c8044c447274892d4ed70b422c60208cb12e8b8264409617550e72d4b62c49702672f59164eb328111110b099c1cb0a0ba1a30384248c2dcaa391045014d3409ba52b9d32ddb2e609dd1a2cc8092492492490880a84a388844ab3334c4665099920515501277215c95a8404388043b1ba698bac7266173aca2695b7369b9e0d5512a0ce6115826600408c858965d4c10e1c112c69165daa1ecaa05cd86996d1da62046a22894e6674a90a1776c133202c524309572e20870615196ceb94aec4ae95864d0eb6e92472c0331a44a9ca4202aa8093994898a2d3403b504b5e2951421dbbcc09a5422cb15ac104222f6ea444888906115048aaa020cd526f90ae2084b608783371954f0c76ad0537478ec92653013c41132999abd5b04cc8628880a1d228bdc8b4011b4061622d3cc533c259ad593a5ab31d494b086664a4c88cb117536b02224c020f35027922e6409207158c92ae4ad576d2a8ecb56e48b0472c111148ab9c241ad2aa0888b1a0303c259c380b114b8c8465d4b2920a519b54dba61d5ad8d2c4b01316a66447318ccd4a92a8202e4490276cb56204c0f906876f4ae92b759512d6e2a84b8c724441934dd22229b2bb2b2aa0889c41d808219489028bc41822c34e55e33dad61651b3a5c963d523c950091ce2d7291114db29999504464e64c0480c964a9842242d1d2a30d5b21c5e25e8d2d715ae9ed8a627832339684486566811750104471532a019359480a9678369272a548692a15a7b3a728601ddd9660a2ae29d40ccd156a62512c05910e8498d65e500b02dee30de68661b0a06d6ca855b168ca8052472eb46888aaad010d08e234f660208e462530373460900ab8f84d36d44f136752c8ac378970b383b93a1c2aa21424408bb0082c98b19600c3ddac822639d4491d4354933a8b1229549c4085000e84800e84400c652490880a8493331154199a2523284cb8228880b9ca0a9648c34011b3025e5bcdd2c3e1c515abe5d2c5124e4c06666896ead68e852e04b08300210c4a26cf514609756096a52c522cf0f8b32a42f588d27201b332243999bca5b043820880a9513894dd0c3021b3024ba42e44ad5abd41e2dbc1a5954706666ae89290b30b1402328024d0e2464b02c76150e6168ed8f14ac8b3749538a5892e7182191aab2233133acb08a0084219099548b9d82304b342bd42cd3da5952bbd0dbb529c4085000085000884800864110d60999aee0d101dc9554ee2e88805d94c8659d692c819102f230de6a855c4a269aa4c63312e56804220004280084240063294a334aa11129ac3384188888a49a050149ab9300db52494382e4d35e1c21e338e5c9d43aa295b8ce07044d26688892ac8230a020ef02a65602c5887320970e556d306a34cb4d2b70e54a71039123c49c1c22ac08a00b02b49993a88123cc494435d2b9559a360d3aca0d5a3294209249249249608005094811110ccd5a26967044444488810c89945c648120ead429a97226deda1f24e1ea6e6d9d628dec668c40029c10029c08029c04029c010295264446672eb08aca0210842c2f4046070e856b62e8d52cf28b0b5270d72af2694504620014e08014e04014e02014e01014a9366133374845460102521724906503586381978a45b84a7927b1346a968a359780108888a225533b2d1111139a0401b9c4ad1020ca3d80d3416599adb3cc363d2dcc52b313d0c9188005382005380805380405284c61cccd111550041548509a24200d51cd2469a1eac9da469e0d89e251da4de8311113335796854922222564501b08752312641a30980a7ab6849597c8b69a54c476bab3892961c4445dce615a6148888a124c0419d0ca8480c41e331a92a6d5a0d626ad1d7226cd6d2d528a505447453c875330111996b801265470231a94c9b07406c1a59a8c623b7a53682693a52b84900c9889cd1a94d6551544459980601d0e4ad44499c29c2a312ad4e5916e6df20ea2d270d670a5011111232868b80000ab747943aa569680451930c319a326485728ba7576428b7c02c052190109111088c3b26324000003c3bcddacd9d29b4b602390c8e114bc582543d29a532e20a1b45618a83cf09264688cc54b0c22b0802e0874c6562e06894d2c5230eaf0b257850af5582b50b650c246a6aae64f2cc6d13802228888a6ee024876c054308aeb8c16064f3917523492d1479175258c94f73c1111098bc353300043a24a1d5b84e28823921dc149b80b542529b42d8d0a931b12e3c40eeee688b4cd180234b320284e62064c30af29010156ac790558b28c515662c8e536b1024a65110846d60cd49599958c48a060100ce9a1d18092004eeb056f10a9ed69f262f0729e56e45daa7034111334576b7722654028064b9813285193050754723ac56a49a26349b78ab76a1860c910484a1e66d800220d15168e25e5e816104e41a4d0a9ed86182dc0a906da8881b222801111356b9353767448012434675297a4110670ca26c83953b952898ba8b96b82a58612b1112aab4999993a22218c0891490400e344d3a0094829dad45b654b8b4dd63e1ba2dc233d8bd1cf0a2cca8a3972a8c04468b004e68640e32506d6f60c0ae3348d1948716922b44d14b30314214003a12003a110031949199211c3c21b34d80c8aaaaa30082c91b960da932036452358cd3c4d25ca0b9e1bd45e52e414b0624e4666a8888a0a811002d1042a4f34d04068b78e3530ccb6f3428f47338d4697251021291222b3cb508d4aa80c0398b1920c012a3b3ce50cdaad9d5b53c231cd45c2b994309064688c4aac2372802e0864c6502e0688acb55032e4ed73514530eb3830d2b47042140002140022120021949211111222374bb47000096359c950a6a32480531292b819a73654b88760b7864254a738706c1960000004452196da0489e2e48698ca4d2895c24560261d2ad8d5d29a085d4ef11f058c228318883332a45540660190165921742a64c803583c8b2174959b725a93b77a6473b298810d88d114956846a52005c18c60c94640d1159e9d46691b1e6ca95a21e6e89922ca106266344295571194680105531732a1096845a0a682ac73b8b92b942a73146527838410880010a0021090018ca492c1000a120000044491154ce222326992634c8644e2a8012556b37486d0ead16b8eeca306a8f740ce5240000011143d354088bc2498d2d9e1280a48392cb4bc5a0b53c32a31ba59a343e0a904400000044470e70e222a8d2834f6b246028a1250d1350696eacd146f6f886d742e2a41102291121ac23988d3a80b022bc1930d014ce4259ad8b3d41b2ce0a3ab3d1cc5bc941064cc6864a868c22ab5002e08a7064036ad340cd8ec534870a29338250f45368516b0c008889a4a9a1b32c2009422cb990b5608033ce244ad193bac21d3db25d2b5194dc1092494d14c4d63c499800000888894ba911422da3db02d00949321c20db85631d2c3cbe1d342db465311e0d10ee4cf8332f866000022224ec84508b6eb909520250512662f416d868c4d274f68d734aa54032c03bbb14a2b2b902d42199a60a2200c1b1ac895a9be202bbcc93455d58b41265d0c5495b165d4b11776b944eb152000022224aa4496622ce875202ca491295134e0c738ad0e5507380c6cae4128214003a12003a1100319799863bb7638a0000111126422595164702a90196257a5bc8b33c46a88a23c748b937714a09410a00010a0011090010cb99ca343bd4a808ba221db4198081590b294821e1a3cae58d46352dc345bcac492b3d1dc249084400085001084800c6554cd5ed0ad2d91044459558d8240629d888104d580b22aa250dcee629a5e125e8af1c630e484924924925810014248444889ce5291edb15555501998c06018de71618440aa6170aade98d24d22aea5d0b0d2d5e5d194a8021112327394897b92555503933016046751c5831024562b8a7a4ca39b824978cb768c9ab34a29800000cca19e2d4595c44446e51a50ea9acb0c52428ee49f025e1942d1aa149c6154991ce055c26000002228768ab7c411111ac54353a4c9668132032a792b0978490b57864a46758259b1b0412961488952e716912900445e20d64058d4dc4ac620a5c21c1102e962a72d8db256dcdaad2312aca58000042783a778c71111968b67954a68133c1520b4199270957260a856b63b5424283aba46c09600001d9d8aa1ac8444731a224d2a2dd5244c822055464269d882cda2895c98d294c5ec91c248494898d5665de2e598aeeaf0125004404d292049ec108416257224d59286dcd95e6a30f1ac9d8a29e785323464b8569889981445a0107734132b90435658596c4672b6a57821baa189b2c6a728c10c8d1198955d9d8455e406010c84cac5e8e501a2c1a15e6256e9f09e91698651964e2048cd568ca9d8d9e9dc00445ad14ea40490d0649c211696d9d4230ea3195f252d9f0e64aae330a61a70000042783a62b61118757954aa731634159024a90b09708b8c12832546725863a26318a1dd4d10a21d6160456dc0501cc98c90680ed25662628a61cf0595e56899a85196c8e1846226ee69288685144aaaa1124224402e1126c6eb40224eb6a4c9579127128d7596a52d894e8514d3c1888a9d491c32b334080a01a39192b438cb834d060d1aa3a4c51294d45b42d322942091921bb9c12c1c5db3a88883322400b8211a958b32203cb4e1ad415b4c942a5455c9e58e563cd2cd004452954aaca91030a92026f26826550ce5321010156b2838af6d6a82ce8d56ca7251021aa3231aa4d2a808b4a00b949891928bb5cd0286403b1c251caa22d43940d3d24c344085000e84800e84400c6524b0200284ac4cb351992a3349bbbbab0888081122bc6380cd032c9cb18a5d4e412515d42e255e1c5c21b4b044426868aab99552e82b26c020cec30514e0c406b7258b294a68f16d56e78345296708b1c1ab32222d19c4d282c039380a141389cd44bb021aa0665d430a9344e5489d8d3ab23d9c600ef2a9108d50c8ccaab220246e6a2656d4ae0a0ce17050e98d288353975302850566f142191aa31242aa88ac3480b821909900cb1cd033d2e42295343cad956245c8b22bd9c3085000085000884800864888a2284c0190cee98284445f271a9e61594650c104a5e00cb1dd849016db2a0d1ae964d2e2cb14280422000428008424006329221112227433ca8ba25556664014015364793b506180239720a176b48a4c8b98ac549ba78936729a1dc95d590ce6525162204040c9144c9c260ae8e1825ad15e92d8b0699c551e6a4e18a2036635377347857415586010224313204b5660a796778c9536a4b59b1aa194b87582a8819ddd4ee0ea1151156004815184c81095e981de6f22e54d8628ca6605850f18ea5210 []
private def s5 : State := ⟨[2082,1344,800,225,31],(readVec13 [0x8844412205090844421210505082441120850308144091900c106043011500a405082821408980488242120889044422110a0848,0x244121090443021410905202881420a084a024812209083201880c2060a901420a0850228094029404902421208902480a301110,0xd006103041810c04490]),(selectMasks 0x3fcfe943fffdfe5f0f80 initialPairs)⟩
private def t5 := readTree 4 0x42401042202822805803 []
private def s4 : State := ⟨[2116,2082,1344,800,225,31],(readVec13 [0xa04501280528092048424112049014602221108882440a121088842420a0a104882140c20510246403041810a805082821300910,0xd006103041810c04490244121090443021410905202881420a084a024812106403101840c15202841410]),(selectMasks 0x3fcfc943fffd7a5f0f80 initialPairs)⟩
private def t4 := readTree 598 0x908020252504010129500005420005410004ca503000302800302400302802085420800895088020254408008951080202524a4100404a5280003240003210003208003202003204002c5098891110cdc444d5a1969c08044c826dc8d20105d294de2d71a6aae1895e59e62af28ee6059726789200019080019040019010019020015266664444cb080c0e9122540b6802e72724c527230d40a8f4cb02e08d03694e8cb1704eb920484000c82000c80800c81000a1439aa4444222111766864553011028565ab9a2415720738a9bc3b9c70a867b3899872bc1a06498240400640800489088c9312441bbb49da44c280a831a5ab80890513e3d1c642339950d35ab935ca651cc2a325c54d043424445798666b52912e0eef002068e86eb02560c472d739936ac9156334b08cc2a6b0d4f3448f940227712222a3534465366506a30104c39469872107246c68bb5ac93841b35c8a971a895875b52cba9c019c4451c000e15198a6e811259448a0c84182052258dd6eae9e4d196860ce5d5ce1422821111654365b22225947757733334010886917a3712032092bb965c8a4845a6b7cc485a9694acba3c64a6124a050458e22ca48c89515169dd9dc005810c55e830632e0a4962ea59cd231890dd526f168f26e9a4969e9090800190100190200132428224444ece66668ae5002068c2f40b224c04730d3156c8b968b1529350b6b6d4f06f91724480800c81000912811222267733396487270103451590a712602394b3716a4786895cab4a68989657aa354b9200000444519eeed4f1ce4610e08694309e090216860e702699249d4e59d0e9d5ad8e925ec55826027712222ba533396487066501033414869572062397a2ca1b954c8ba85649516878a75374cb9612904010126c00044e4c966666912b2c4acaa2e2042e498b2ea0030474735616c98b517490f2d90f4c93596b291674c138b11113c5199ac22c053a8081aa0a1dcdb10311cb515453ab25c8c52b9ca8bc3643ce3a4dcb0422a444528e66753290a13080207082c774e240c4725392b714e98d5896d0eaf4a6a8ecead173028810011204444948b766b6e966ae6a66cccd4043142326ed0440c8121897562f8730b88c6ef528b9136f8b86d574c0000065931b888abc3abc5999ca50ab530ac9900410c84cba542db9321b95895a62c241d63d31cd09442008094a410040480000088a1c1ab9c46622a1adc90d5e30a95484840be5c04c321dd2bbd1a95a31431a53928e1b23cf06ccc666852a932b28a8a02e06e432a36c6d0612d214e4942b70856ead52509719496af05200313199a2caa3952a35a2809c3a109dd4348598305b640a3d2c93ca90a344bc50d59d2bc949000000e55876222af0f13166672942ecad928640064321239570a8e4ca6f750f4850ad07642ad734008b8aa3c1399992b2a33322280c99c10e34a508301dde064bc162d5bd92c24d3dca5b539a5414d102400225249249245888866678e444530e930a02220e026d0ac833628400c6526f51792e94b4b02f78f571336d4b9450b948143c9999d3911354bc203b0082c220cb09c9e03194965bd12c32c353cd3db42ae50a3c122dca048e266668c4458d2f128082020ae8b137074780c652598ca962f502ed516c4b5432c90e52b72c2aa89111221c33c1bbb9488090499a2d382e502133de2344d09bd8b44d240dacd435ab91ca4a0822228888f66e526f30aac64c02a451202b2c0296949610ce72b946cf18b564ec6e737156b507342888cd2a1c211112223b1823941c008152b2e3b4388842965a41d5cbe5e54b9ca1c338ce59b515b25009388b09a221b139122cab301c3a80812990a44e58e0421352d339a52c4d59c4e345bde49d3c92d24e0430a6666d4444ceb087202610aa2952f304c06525962d4b0482cf1356e96aec94e69571830889199a5932bb9239a80982913262b808841b543e55a4c11b4c52a5dacbd4bb39cc5c608000020ac9ac44455e2310a8c5124e85195a0e50c025485c272de94e09ad1f1a9ec952162af05d8a78000022224859a89b5cb24732a54136071708862175b99a431586b394c689b06a41a25408e155544ccca119a204aa5d0889d41c1a91866c09d4f20da4209b290e6e904a5e26e861056f2864e27000000b28b61113857c6542225694a13b731972408052190965ab34768638bcaa721a45687b2c639c000001951d04451e189dd0888d64eac99ac63094242a448246add0d9610de16950de2ea1071c986706400046080046040045400045080045040044c0004488004484004448004444004b24903044448e6666eec8ac0206a8ca5214d1700e46cf6292f156b92950e34b295633872ca52425048000252844010129442008094884444d2a8d0888919de2e555548d0c0542d5f164c04481a89e29a60d1b2eadd1aa273252da1ce728de32a02941333374222a64897074010554689c8393c063292abb175648ca74618b917a5a279526cb94104445228da08888dea5558d98054a51c056d805d50a2c2618edd6a8e1d2e72a4d91ea0f09b226684c302268947644c48f2af006eca8020490434eab6381284f8f72e694ad0d0794b3877752d07059493c33309999a392abc93b9a80983210a4d9032851abb4a40abd954c3d215d0b4454ab9cc2460a4100404a6111134663224227375596320018054741980b12c762557b8639bac4a92374865a39ac89b37569a0088880001954e2af2c196452a14c5ee058824822e50d85d62a914e1add319de90c9ced63861114553472667428a540150832731b90160756994c85473269471826894a2a3562a8b8c100000223a9088943342e3a121c9d5dab50cb218184a0c04c645135bab9420e1b9643b295590abcd000001266ec2226f0af28685572b144c34840086381297926b0cf0ce62a4cf6b0d4e70a31c288401012a41004049328a91144a2233dab2c48009a11b1a5d042960122ad80dc34be550cbdb460cbc3e0cba9d44a00ccc889106af26caa0284a6e428730d80e81013134ae276456eca6356af7490d4530c000005453a8889bc2b921a1559ac5b38a2100350a04acd91c2b3cc39d59b4bcc10d4328c70c8001cc1001cc0801ca8001ca1001ca0801c98001c91001c90801c89001c88801d65455564e4da89110e09dd8041258c92c19d60c28d1ef1e18548d06b262e286c4a299d49e6e4894000190800190400164000d60400d60800d4c000d48400d48800d44400d44800db2a222268aac844c486734e02046e4c940f438210a557736c8a7150a86d34f2d17128e64f1724284000a82000914a0500404a504802025250880202525840015108020440001518d5210de61f044444599a9480a996cc4980049b305e62970e52e5d0d62e9226dcd4dd2a2d1e1a98444422229856958691a111737704206805417743b27210a359ab867b893a195ba638359abc26819c0000151cd521d50a2c44445a18a40e9af114498025ef25e6115d88eecd15e0aa05888d16a0dda867000004366438c8172511111c3549b6a57ab8127099602909364b875a5b384267a843527183605219c1dc9cccd10a6299d1044595996a004c15009c599e84e4e0116e25b0a8e86d5a4add6226892ec9532789a15333b889285476675447811101304302b6c411a37c208a2b9857c79ac64b54b9795826a3526b9e1688d91968925cccdc5de126056c058128099e60e9d8cf02c49521ef146a491a2c871671e570e2d2784908889111243bc32c3800003ad89a249e53623482d0a1094c94c5239b5a9c02e5ab9c5d59c3d2e0b10510e8a286708ccccea0a2b088026450064c130e946ccf671229429730b4c4f73634b2f29591202a3bb24b25ab3aa808ac4a00991201938c43b5d2d8649b2bdd4320d43dc8aa4d61b52994480e8eea8ca8ccd1100232a8a026508064c270f4f30ce138a487564836f2ad7345582b6b14d2025088020252c2000a88401022222244446f2b2e68c4a6aac8c0240860f8acc22b251615726af49090f5672d12f49706cb44913340c4311131ccaba2abb8baa009023491dbad44012e34c38ab2498dbd22e5209db1cc4925bc80000064cc6504a33088651096d4a6e2f483008ac08132c64a2f4d65472af1342e77180a25201391199a224c342208cabc00984383118b29559a4023ac4b6558bd49adcb45650abe4aa14805222666caa4e8ceee908a20261080c46f503726ea0b42c4a972972e2d056d15944b2517520249243224369469962aaa0111c55673430105b382917523170ac9abc4a6278431bc84678b9896c54a28b9a2300804b00404930002d22009d21009d42009d41009dc88909a9a23b2a2a009811829434a0c89a5d22dbb44bd414b0c13ab3e2c349a3cd41181002580202498001691004c90804ca1004ca0804ce58444ccdd551515804810c18852204ecde56e89d85225e925495ea1ca61a95a4f208c08012c020124c000b488025484025508025504025722222c6a44ed086e02a0c60850e94236cea446b2f097450d473388cb16728cf52504610009601009600809284002282002260002244002242002224002222002511111663244987434010532523409611b864448b29757a38b9587a3672869a967a28430800494200454100454200814100830800292200452100451200451100468a888a14419a9a2b98090293230cbd0c5042d994328a4bc91b53ae24bb5b9c9a545c209412008094a1100404a5840015108020440001518d5130a1cb0444628ca406986ed04980265b22669d50e188e1319d6a1d494c929f0dd6e6800004663486948591117c7202a5ba3461270026b8399746385a3857917815a3b694b451790000010d990d6e215c445e5c80a85294e049c009adae66d15a0deb0d916620c5dd2610d46640c08012c010124c000b4880244840245080245040247222226a6e906929002044ec65210a2266ed5548e4d30b486b2cb348f2914a8acf704502008602009260005c82008242011c42008282011b9677733359648465012032042618a73b3753c71268495859416bab19549a894a5c82308004b02004b00404942003941003b08002922003921003912003911003a898889bb11bab22b28090210298a2c8dcc52a5939a8a4333c54e4d3b3c599331e3c421840024a0801aa1001b208020a0804584001490801a91001a88801a89001b450d5444450dda499014298e0a440a95ecc5865951ce4a224d9491e271dca111dac610492492492492c0400a129248400b124aaa444510e689506b0e16ccd6002c92630d52a400c490b870963526f8e76b298f63343914ed452f9442c31111199aabb239955450090230cdd3b2e049299a31a8d343bdca2c2450bc8cbdc66121c4a048c4444906e734a8a61690a020ef0a3374cc40c4ea74594696312cf188d27734a39069893152c28a99112455c31b433b8bb80901a4a43b2dd5015b2b86138b29ca1c6252cd18c35bcc314d24a09242005894e2224444a68e6ed6b4c5273202410a8972d422124ed0cf78b3074270aecc90e78b56699850b3301110888b2c181a2baba490d1da05cb81130cc4d4ab439a1298359c2b20323c280c1b3c500002222aed4d7367630e704348e64b7040d2a31692132a8ec6cea814c877464ecb828e11c00880002bb3532bc843b40951aa1adc10824054c9d4bab1258ba996134bda20e3e31ba46091088911142b999d3a428542306280b1a2c09d4a880311ce592ce453a35e3a1a3cdc65b3d2c3d5a14f0a2a644491150cc688ee2e02406a8c70ecb2165488d304e36a709926b4ed7572318a52f11c28a99112454431dcbb8b80901a4b22bb2c501449d06138b29ca423acd18db5bb2c14ba4604e884444f16667508ae12f2c0ab002c6ae23934a800c472965772f508d9516b879314c314f268b854020000111128776c544521424489a931a582764390c8917bb509ab2384c638650b57632a64a2c15b09e1454c8892a2e1a4da5dc5c0480d510e5d96280ae6e8309c594e122858d61d1ae61d4a5ea380111573b874b88549666455518701322372b69511060a9980cab964538c5a4872a49a4b736c4a6b9e1244443a93556667b1ac1311222250806a317c122449b0620765b83951acb8429c8ba789375ba47539e0222198d265528ed4e51d8d805c8a8486dd5801daa22c26a50f15ef1962c90d4724d30ea5248099953347b6463b54646a37018228521961a00a3675c0c8c43b57a79637b1a45ab84b4823920d54d28d9990ee1171888a5e1ce80806d0470825689e9943159ea2e50c4f2e1d2ca0d1e3256ce69a7802223574b7a466b54646655372302813911b68527060c9a60c9c4ab3818b253937ba45a9c4c49769e12492c0400a1244ee488b7064cc8ef069554a02202a04a679522ec2168c74f6c3295970538c4779130a979328d153c408891114ca41b329a3ba982b00902c22093d00b4d9464d4e5bd29e51c2a5b9b41b4a3d9b544b048aa44448ce70cc6885102ee0320682ad314ea54a409816c962746cf72a718f62d5308f34b2800000888bc31c1b6320999d6490d23aadc194805489aa04b3945d241305935a42ab3c30a39ca0426244488ac91174a8ef302c02e06caa60f522292417748f2c79104ed66914ad718a850d53283088b29dcba3bc2ca2240d00902a1a94a5408b0354c8615a3c1bcda933d9c313d1d9bc2a48002220010e850ed6e44550e62756caa8246c301204b812f168d52e348d492f0ace4164a93202492580801425244aaa4444f54689306b0e10ec2002c86e279174a400c49193490f346d796a8c763396312f4a52f93812b911119aa1d3ab9818a0084418bb55cbc903123d11dd242cb5aa0ac34d2a589b4264d47002200008ed4f2cb66e10870254a864b904220d2117952ec94a526ec98d27726c8f76ea992002c000019111a932b81538ce5ab39a454c488a01b8b0e59ac123e5325bca2d31c129230470a2a244a552866928f4c51060e80240a50cb90ce221247757895316d28e636d3492690cf46f793013bc91112c19a2449ab853504280b25a898a562b803124d92dcb451e245ab9e44e0cc3b39dd14c00000222250e96584b8c28493072634b0caf6874092e37981314486aed01566ea4d4c508c0af13000001993c2d30c0bd888dbc24a1d53292c8a383641cbe04db891b400ddaa451194232d0312ca000006846f10d79036222aac72a554264f02aa12929572134476d0e8e03708ac84e6d160c2f28111121a29c33b4443c08c9cb00a0328baa0b811502545dc4dab1e539ac9351dbccc09d132e4a092496020050900001111287a8acbcc414244956931a5b27c43b087961ab409542c378638650b67852a6324a15709e155548889111e68e0cc8cdc040481e1a5acc455410acd312a4dee16861e69f2e5a291909a1e50000011112877bb84521424956931a52473b43a00961bc8095a27b4c68a0b67385a6c288152696091c4888962cccd1d14215810058d295c6da69c0188e60a245521da8f2d25ef22466970eaca5001110008748a2989222915313a57484b2361762059b0998206b17b65aa495866a47c0572900d8890cd26165d95a2c4590d0041d9464b04208eacea316de518962a6d0d22719e9c72896e650611134629795734755576101803624295a31150697b0c6827b3a489c436749ab5a8b48a2901249223223665b47779acca50111465643301073c8270962314b67c89c431b85ab2945b458a9c8a95b92ab6a4056408889984455dd4c9dc5b126d16cce61e900810861a9a6159c2b056016600eadd8ec0caa506266484559397aa7b1184575010382132b10c694549a0856271c5a647a8473957a2bc639b8940c8cd11215a9a22544621d40500914c8066cd8ed0229e9c98715e2e499469e5a95ed19e4a40323344878558869a1177840105426329107383745608bc921ba57293ab894a6a176a564b9020500253000212200212100211200211100218922491113d199c53cc20558380a9c48b21daba100311ce3d8c53ae5a9ab58c60cd323c94364a102400e98000c91000c90800c89000c88800cc491048889a8cce5d2241680054d15e18d66d080188e7306e59e85a920de98625c6d50a2b240492492c0400a128955cccce6c88b2d25d42444221804da1055c6a148018ca4eaeae7051d93209b261e91ee9670a12e78098000067237265606a1913a65348a1970140365abb36782454a8297845229782756b8a08444888910e94d225899c222005c0d5a9466204810aaee5268f1a1461cdb25ef1d69911cef2585022244446966eae95246a0cc0240d48f0372c260a50d2b54e778912c356878b8af72684f2b281b31199c292392b9c0082140a0ad04b1b01a394dca43d129bc2b2d4b8b453ad44c1022226666eed0ed72b044406b408410b22ce4c822166f926ea90d53974eb173490c974504b872c01112ba439cdaa9c31d52cb81308a3a0934d105b04e65e2c2539d929dbc49ab9ac2341d0a4900000684711298ccc2268730a2549220ec2a60a148ac4d34469316ee771162d05572f66ce9242919a22bc92954bd08a121c018813c2b00b219a0a04cd656392c5b5338c4b155c3dabadce490980008910008908008890008888008a4402c44461888999d0c5e89e56549e310ed5242041449eb26129ae6e01d8e52aad80d180e3250812021812020c0400a48801148401144801144401172422244446690ae8f2652a002c12869192c02257450746d15968eb0aeceb72d4eb586a931202492492c0400a12622266668a4f2d24c8868440aaa0300e48d850a2260a768ed51698e5534b2d172eb56d35192cf573c14089999c61115ca2c04a02b009b2c3b8dcd288031949664c5ba3429255da52d233c4993d5ca0884448888d52a2610cc8dc15405811ce06de144814a8d26a98f212dd5da5ad65a632ea691ee5012011112837308612954a746358a730992176099452370868470652853a2604a1820d5548ccddc912dc95c1981e8059268486da294018d24dde506ccb212e9633261eb2094a62e500545a436c4686588118654012772332c1895069a08b8b16a9347c5b4891b7436ac9a4273900000088920ea0d5d904599e1244a992cd485582464a98267290e1ed60c81c56e8dd216cd9025036235758c4468986149118017047532a4903520546b9c1b8639a2678a292abcb8a573ab4901300001220001210001120001110001480ab800045915db2b983514a4a11099bda4c8c00a013e66454b2b5d2c0ab5c53d89aab1c649180801491001c90801c89001c88801ca55554888910ed190da5ca201900480e05ce61a955028a26505e9b0ee5e1946eb2e505eb08dee58c0400a48400d48800d44400d44800d52a8aa466692552c48cc6300c0260f224950d6b36f060d18268ca4f0b2e84cf5175239856f52424924924915a2add72e8ee20c8ccc0444409981a5dca068c51901e20d409a6ce9626b2d05ed6a511a94a6cf08688c2000c48400bc0801fc0201f4302c444aab546f34ea20280ec6852e130cb315448319672d6a2e9262f570d7079464b100ad22119c3ab2243c32b0888081aa10154308d9b84e235c4a99cd2db392c34cd5923d9b264904b72d0667528ea8f08ceac22202064820568c4346e118cf134c96b52a730a4d55730ae6b8972c294aa519a533a3ba3c441110101b3880abc1151b85cd562a0b4d9a4ab45b41d8caa531c3dc90ca2d6466f48ad548f10a2220206e8404d512366e167978ce492a974ad0e4b0d2352b27099243bbc45a52c331332b2188c2c21998081ca101530bc09cb63c2d5ca1a8dbca4dd612a1452dd9cb3ce0d470b4aaa86ef1530f2a222c6886cc0240f9085723882c0f60a750d24963928f53707847571456eb402b314d5a22c3942224188ab2a99980819b9014a0b2a1a443cb63ad5c958e3d3454d96650cd2dbcce0596aeb0ecd6918cc8012844446670812630a342ec04406f90c090af674b28f72f9508936a34a474d4024904f29128e4ef622260aaa6ccc666034a84204e2a4d26ce18730e85578d8a757099318f734875713c61000660100fe0080fa6000224400224200222400222200241727553234444561016023188254073773445ca916b92a5b62897a189569435a7e308003302007f00807f0100292200452100451200451100460ac0aba1121acaaa0081229b11d230bc012cdc12a09bb55bb0bc4d1cd344d9ba3f0949aa56a959ae4511002608888ccddc210ed05c5900880ea5ec262d7186aa62f160df2319465485ea80c2000cc0801fc0400a48400d48800d44400d44800d72222844446f474860b00692ced060242254f34a872f0cb6c824ac70ea9325096fc24a05004e06004e04804cca84101312a11004c4a88101312b01002a21004c8a29433369222ba948707774066601358451c76820063293abc8ba57416b482a9c18554167992a7c9c09888a250d614dc1cdc0410e1c615d86418922aca194a4ea4ed5912468d571e6caa5a20345772a4332775520bb807666018632911cb65006735375aab4982c456941a8c48c92a249a3960924ccd5088ae551c21501dd804d9d6046e1e8018ca72cb0f2961a5492ad9061e6e61289d6e5000068ba32364c6a2a511119bb7983659443210b7b731077c962580b5a18a2463594a8262150960002ead48959058920446559e60c5258ec8415d5c841df25692012c208e28db1658aa8052e488120131292565775864459866a63994001165843013273212a90a80387467c097c5581b4ac6ba254b8c9ab4c79a00d4d8da90e19565841e1c04910c48ca4416020116eaa2de518e9e66c5d61aa4a95e5a2047357a7446a963560141015265213276034080498ba6ab79576381783a29a84a389b8813000212200212100211200211100214922199c4911354a3c05300c809abc28a39d4a1003194b5bd29c5a1648b3adb50c6293c64710240262595d151589a9ddcacc440291e2120ccd404e69848ac42200f119d7032866d2da8d16e89e71d6c98ea7290499dd99a691215d564d2280456ee0ccd804ca8c94a505ef0c19142c1a11e71f062a472ae2d64b312a5a88c0400a48800e48400e44800e44400e526ee884a6652af0a4120ca028c64310f72ce200c87179536e84a72c358a96b4504951314602005242006a44006a22006a24006a9311244733367298090a014592586749a130064399c56174217b283b7a5a2682368c861284000a82000a82008194a0600060500060480060500410a84100112a1100404a88100112a5000064800064200064100064040064080070800530400524100430100530080530040522100434988889999aa31112432008112b5402c88b99059bb5ac253ccba35ad4233cc56522dc924d1c9128000324000321000320200320400384002982002981002980402980202944c4444cccd158889599004089d90601e440ca58deb12de562169ee55a2529a92d609270e38c20015c10015a04010c04015c02015c20014c10014904010c04014c02014a262222666684a4c44a8802e0ce8a3132034644814f08b56d36a4d2f508b0d36f71264d511c00888bd439a199b259bb34cc4a450092abb1634cd00d18359a13e5ac545a4d3422e5cd45ba12a139d008c8ccc998a25262e6d0912c5461405814b1e51c40cd91ac2a18b2694d4624ae9ea61d6c69230d5ea78c10015a04010c04015c10014904010c0401462622228892a4666a52028c6e050210ec2866156c52b4f7134a56d0e54ad52a88af050c409000894924961000ae0400ae0100ae0080ae1000a60800a60400a60100a60080a49211114485782222333014064351a9701204263b8c76ba5986a79b38596a45987a923858c3080057008057004057080053040053008053004051c9088899c9ba1111222009829a328d338081912253cb45cad5c3c4ab3d4c33d5995c4c4184002b81002b80202b840029820029810029802028e4844450e4d248888d50041e1958c682246cc82b25d0daa152165ee5e29d529a48ed9220c20015c08015c02015c20014c10014c08014c02014724222289490c44446660280e86ac272e0208446d2b0d6f596f34d114af26b5128570b1060100ae0080ae0800a60100a60080a24400f24200f3981161454753334b5012382062309971443a0ca7456352b7981568747a5b6954ba6843020057004057040053020053004051220075210075c9c088a222d199b9280a311831283cd09a1a060cac133dc493ad5343c5ad3cba15ac2181002b80402b820029810029804028910038908038e504444de4e10924a004148da552ad9c44102a094e62d9e9c8e11e54a99a25ee08d210940013901013902013c20014c02014c01014488004484004448004444004a2e2222ca6696444e880260ca8e6324a02406498e950ca6b134c96cf13516b24d15370c2504802025284401012961000ad0200860200ae0080ae1000a60800a48200860200a60080a44200851411114344935222369018067954780b11a422c962a3b5878a36574b6a3b35978a932748c3080057020057004057080053040053020053004051c90888b199a291111a28083bb2530c8448a990523ab1dd44c2a3cddbac242d4d91d3444184002b40802180802b840029820029208021808028e5044450d108d4888d8c05c1619a46268041088eadc96a72168da1e5164e9ee28c9a1220c08015c01015c10014c08014c0101448801b48401b72622228890a66648a02f24e0c480d34228661952e4ad716a8712514b14b6eca76c50850200860200ae0800a48200860200a44200824200d3932111444253335860147320624a60715433c01825679a7a59268b9b85b694958a384308005702005700405708005302005300405122003921003912003911003a8988889a99a29113aa008113b31a504c0881964bd22cc35cab423c524ab253c12bd9c3128000321000320800384002920802180802890801a91001a88801a89001b44c4444cccc9208891805c1a155ca2428450c9299ca32ea66d1a9d61ed19662a8d94a184924924924961000ae0800ae0400ae0200ae0100ae0080ae1000a242005e0400a60100a60080a59311123332574485501044872180615034359aab278693451a68279a5676829ab59a388308005704005701005700805700405708005121002f0080530040524908891113aa31ab280c01bca2dc500d11a515c1b24b8abd9b324dc54b2a3c1acb942184002b82002b81002b80402b80202b8400289080178100298040298020294604460ccc9d5114d4041119c85425868d0a8ede88d5ae5ee1a55e8a2194a5d0ea5a10c20015c10015c08015c04015c01015c2001448400bc08014c01014926e2c66664b288b2a02088ce4b2154f06858722a536d14ca34f0304eeca5348716d0861000ae0800ae0400ae0200ae0100ae1000a242005e0400a60100a4931112333298448680154470261057193430ba5a268793891657289a5678a2436a28418598ecd11151d115d4e244440681ea08ad66584c0dc10c715a1aade261d4e4b210aae90ada5032223338894449a8611065a65b01745601291702b343c406ca9157bb35659b87a7ca968c358298204460a0c998d8d4c9652d05805c10a55e95ec5a0270292cdb16a448ed21a96f24ca9e0d0aa500000276276a5c71111232687934a8496ba132068159094723ba8587540b76b35a5721c1480941121123caa3d5356480889bbc2a1980c99a02958b3941cd030420be2e3d5b12d4635a2e344d3c594e182002b80802b80402b804028910032908032c4c564ccc89512805d0c8218901ae4cd028a9c6561685a5055a1e6e95dd6099e8272244445869587c40111365687a333014398612b1a627340b088c57b9a29cb3c659abab857c93ca2a21240666444492ea90a4a8aa22306c0642312ef4ac211655817968b4f2c728d50cf36954cb12516f3060800ae0200ae0100ae0100a24400c24200c314888444336337015225016289708343a406571495b869716297a197573a647a304005702005700805702005300805122005d21005dcbb13999a2232c3008293a0c9284a3d1c59a3d430c92d9c3894c2b0d35b45193e182002b81002b80802b810028910028908028c4c844ccd61910805d08c158901e854d00ec61499ea66059d1a26aa615ea589e8492199a2222cac4b48088bbbbc629d008142b11483b9c522a5d8d33e45ac9d3e4c5932b4d5e32451ce180802b80402a90801780402891002c90802cc400009d9d955e604aa89190d44e01a1426449ced89d68c1d9064d45d25d0c1e8c20015c02015c01015c20014c02014c01014488008484008448008444008a262226686c8c4d5002e4a6084a21122706c14eb5128c2f0e84cb28f1356c52a8fc61000ae0200ae0100ae1000a60100a244003242003224003222003499111524824333701635204847065116930a9572a63287599485c7827b237a47c124533444456b22860111999793b53c5010285612a07938c424a93258abc7b7a3b6798a5a6c7b638c4a030800570080570040570800530080530040512200112100111200111100128908891112a19aa80b99bc232138008c91b55ac354cabc2a4d34432ca51ac513e184002b81002b80402b84002981002980402891002290802289002288802344c4448ccc9d15e0059118094a8164460d029e4a15a8e62dd1d4a621e68e1a9df049999af31169e65d4c44401211dcccd004cb0d48986419cf26b01295f2e266ae191c62a12e8955229a80c20015c08015c01015c20014c08014c0101448800e48400e44800e44400ea2822288886a44aca02e450c6ce30002728554b66d4f30a352f2a74cb3064b308fc61000ae0400ae0200ae1000a60400a242006a44006a22006a24006c900002555283478915a468c32013607a5989572143b648263072146b37824a07c1250280270300270240266542080989508802625998cea6c888cc11204955569a04040a1145ed15980ca4df2a2d31b25e28a2df2686a51ecc9526683a2449a33392ba596157150146650782cb60843390c7ba5429ba31a8267512978427c38c0dd9115cceb015e24a4e80904d40486c09b10e01a6699520d49daa9ee186b15d1a15e2081201312444aeea9130f41346c823106cc68020cca8624e0250cf08f8b3672a344f497926774b92b318530409009898889994222976130041341346340152b3765287089692ac049ba83c8b514bac73a7c5652ba696255ce64eeec4c4440001d90889d92162f0a91a9440a4a2e291f0d0658c1e6c147129d58cc318a60 []
private def s3 : State := ⟨[2116,2082,1344,800,225,31],(readVec13 [0xa014a0248121090448124051808884422209102848422210908282841220850308144091900c106042a01420a084c02441210890,0x3401840c10604301124091048424110c08504241480a2050828212809204841900c40610305480a105042811404]),(selectMasks 0x3fcfc943fffd7a5f0f80 initialPairs)⟩
private def t3 := readTree 361 0x11100404a00692a0000a84000914940c000c0a000c0900099508200225251020022524924a5000064800064200064100064040064080058800001342bb40888a43dbac9d0a11ba492834d10e048e1b5245abdb4251541a3ac1b92b28db04c1240003210003208003202003204002a694548908ccd91d50c0481084321cd6609cf2cc66a2d59ded1a61866116a5d8e095aea28c04003c0400290800190400190100190200162044440000b0f4cd502f269428b2c26e58520ce1296a270ecf068370eb634690cb6a4d611c482000c80800c81000992441222296533389487050103471697854206239493539a458a685b71ba68c81b576c2a7b922404006408004880000888a43c1a33de48aa290d32013a9c83528a64284c9243db1c39ddb9935195c4be0b51ca04cd04444a6e6897706ca154620208d42a9572c40e48cd71990a326e8e750b2f137230ea7652f5342254122225463338b4570b5401033416cba79206239ac8c1b58649794b86a7618598a75327ab960ddc912a08ce249e0050090546241d8190e5e0ed2e84c994a2569a95e5ae0e4d5aa1040000068886f14d516ce44445822b2294a7136423204949812e8778b0c6ed6b4d0a2f74c770f0ca4140108891111bca424c2aaa80b221c818a828b923815361cbd5c23c1b5c4bd3640cac9351c60924a5000064800064100064040064080054989089999ac322225131100823a8b6582c0831a11d254ae4394c13de433d4dd4dc2b11bcac91240003208003202003204002859849dcc9110cdcd00414c84a9429181d90dd32e56a2e56309861cd449e118da2e610c04003c04002904001901001902001520444400010ec30ad6e6474308a8426e4720d612d028f4cf302aeca3492950eb00b6d10480800c810009121112222784335958428016036154c35010923aa9b84786baa739947b85765948679a28c144448a091214d20dad011cc042552188419c72896d6ed2ea25ce9cdb2605da0e5d1a4ae8e4821692222884533ba6928b5017067134ab306082396c9891b54a7ca495159864a573c478290124910b8891112b59999c3b2404ccc8081c20adcd2288311c961b63ac325d463ad235d3c624bb39c594e02222444470ec9090c6cc024086eae2cb2204c5411146d68b334876a8eb135314f44873181488891111aaa1bd5b919a200c021b2b5a38082955ca8c4a532bbd9cc5545cbb3643c1529c9042224444f28e750ab04aaa02c10c8682a602d25572a154e2a79530f66e87316d68f6b12520138c91113a3199dda405bb0082aa18c4dc548311c9d9650bab24c22bd2b0bc4d23b239b1480000022226ed978ec68a306f043480649704a14c30b2612d26568eaaed294ce76b2f782941243223a33352988ac42c64ac8c1112082013d49e4811a5130b84352e4db0badd1e21bac58da9e4d8c53510a204004480888a222cc9adba59ab9a99b33350094413159bb488d2048624c613d1cde21bbdc62d4d5be2e1b52510c2222ae8710a6d0f6a707288802044ac4e3209432ed018b16e712ad54f28d854769747477292c0111122b44dbb9adc21d55322a24c8130a3c0951a494d03d863ddb42e2189cdab6430d1ae43ce0bd2d110280030240024524910888911123c199bda42392aab3332000a9b451e2834888291e48524bb42ba5ce453e5a4dc24bd41b51530800000a0896c44461d16dcdc48a4e86151b2de48c118864272921d6e8de196da91590eea06942606111483377625a3493801058265b419091a73690b732a847c83249c854a1b624b73861044450d10c88948dcddd0c826640581d95605e27042509e8eaa6f1a18de2d2c94ea1aad7096126801111574a793977b53863555b701622a44216958106098c7cb82a53ac83974b38a3b74683ba998000002e29484461d15cd888ae4e862d1d159c8c24a458271ae096a8de1949a06e90dd4691425000000bb6752217683c48331794a21b565c8934077b29095a17835a468172614a3386ab2a509420480044a4924924925155523334a274a68a266317701302946c76905b0837658c871652349bc22a4cb848a19ba3bc79a11d108888cd8e5d8c4440481d6500c585150a08cea25b1ed5ed61ea1a6da14ea60969228402d020000a446664ac09352976c30af2743428070ad28e6518d2e5650ea24f92c8659611c14441112c9a221ac00823989a8954c4b01245d328b9ca353dbcdb2d314d229bd40020142222d64448eea82927264b56ea52f00c062506988d4e04b2d096d2b114e08d411631c2888a1aaa414454b1352a100b81a2b18d380c04ac5bdc5b25192c9cb948b149325661324c804222444488ea70af5452a02c10d26812f62308414f48c7596f0b0ac96a712ec773447291c20888a2223d9b949bcc2ab19300a9141c80acb00da52584339cae533e2d593b1b9cdc55ad424b04222244448666d0b2ab646e888802e0ce90c330802124796a9956f12b34d86d0b54f1366a6d4534246222266c68c5554570e80852e020ae84a6210ec32a751974d2856f51298ccb65650c9306f932c12409999d31112b2a1a809842348bd5bcc3019492e0d12c22643b5baa8b3a4a14d4430aaaa46669050ed04c6e0260a424820f52b2860cb49062d6534d16f0f4d2f88cf68b0c108889111231da59d52d12304cc80b81aa2c0bc4b08495d65553a1ac359e33db21bc4ae2192c34d00000177430646f0ab8f4222f72946ec4ad0522816367213868f162d0f4f048a694ad0474ac12c00000453c0919942abc2088e5ca51958ab4928a05e49a84e39c125d334538b91d22c3b1bdb04b0984444d2548d94adcd55d112404210c8cadc12846259c3321d4a4da92e968a2d5a9da596e5250361554448233327856860140362521b790a5043638ca18275b917892b7aac9445b938811200111100108a4434226666f044450e8f01080ae0026aa832d892b6240c653190f96954cb77134ed56ed1264c9934320002b04002aa0002a84002a12144733336522228648013049675128a054603298c861749b95a5b7897658b439a2861900011820011500011420011090ba39999b211115b2380982cb42894c053b0194e5bb0c24d5aa5a42bd634521ac9430924924422237364906664ed2c90aaaa68e88002a66af38ac802215669161508f2c5850d395944ecf3715655194c20000028224511118747b93612293a1854b5c9b2304621b09c748ab6a37865a68776435a817509820444cccd914a94a9cd404c151a09055e4580e2e9ca19525df0a6126d6ac5da4a992184000010444d622226b11674624529426d8ace724813442a1396b4690ec96ad4e8e76b0f702ec1303088a2a9a39333a152a00a841b1398dc8083ab4c264aa3c131bc14c4a5151ab1541c3000000a4e8a2230e90f14444b27570a8ed30c46035230122e904366af74c4c69468aec838a128261211445c7366324297a355420a0827481630581bb46909c79a3286b72c3ba3c954a7bc397196000002249544449e1de1090eae562d95c590c1085c2526e08e9b29c48d8a722ea81d46282111122247389357b566a357016026484068ab11720527a7a438b959758b339ca9c38b3542942090001120001110000ca111113339762555b34a60625430805a72ba92448110b3569c672b4586a7b9869a7b3894c1a73980444462259dd51552090cc0c14a9a19c40cdc42161d2e8ca5492a6e58aed2699e568862844800e44400e228844448ccd2499a2a1e90d1a6542004d5e489c58250602cda82ecd299f1671621ef16a250a95ef27064000e60800e54000e50800e424a2286666ae4444c88a02614ec8a2552102c064f78e2ad0952f317152ac931076e50c222006a2400691211112333472466ac79a34605508013554227b60591108369cb8c4ab736a74b98abc5984a938769c14200044a492492492c2000a1291110888a2555a59ec4444461ce010818d42c5e1124acb029e62e994ce5a29d96a5ed4e629e8984e78c20012c10012c08012c04012c020125262264c46aaa88ca0240846102903524ef40a4e6a290cd6912e74f2d0eb46b52d10408889999ba395c33911113b2c00982a48209338c9c1903c54dab325ad42c55b4d4c3a359aa14b000006ce46d0c67302222245128094b8566028408f8a6f36e6cb3150ceb370345452d0ec6b432c0888c249ba3b452b511111b1a80c82a512093188563e43e5c21acd4a43ab2cdc319d5959ab94b00000ea4d0ae91922222b24a56607492a28c26a00f278f24cf037314c844ac915650f4d0e9632c3b93999a214c533a2088b2b32d400982a08138b33d1c9e022dc4b615542b495bac44d125d92a64d000006c46f0cb2f02222e50e568094a462b228e00d098d2566caf150f52a50637652d466cb732c000013b1433b5da0888c9b51a482d2290c589d003cce3c9b1242bd2c352193421dadb0e3a10cb0444422230e90990a0000196f10ed0f3634ce86b20b84683325370c1954f0c6b68ad46e756a830c05402484445109214949da119898ded4d540500d282059f05652e824ca165ee958ddca5aaee8b21e94e0a70343349854a795601165470182281032a1653b937904519a64a7b6a24577896a4837ba8a0d0cd5255221698046165005c8a440ca8598e64eac1d14aaf192de606e929619f0de56281111276286b7840006267915a4529431038177b7a95a2438b780532634ab5c02b04ac8a12332315551827aa7b444449a18232035078106b46933857b0a2518ca7678a6291269cb9c4b527469c1ddc8ccd1125962504655a804c1485208c581dce6ad1ae256b0a98e2a56e18851b1d60a30224233377458a771159a0130574062316b2836a074985abc69a658b4c189174c8572881250910ab4e66484d8842220cb44a64402f2af4692201064a1047782d26d69192b5396d4f968ce4d713c1111a32b2ac2c188a22480b823281940ba134c52d5230bcbb451ccad59c18d3a9c4944089001088801044d0ce92152163258045a9d100409e8488e05acd1c0d6528631926d5a1d66e56ada14df2a3844800644400622ccc46664aa92b4a888e2b202608420476934d0c6a8b436f30f5319730374e50cf86ea518249119daac293a554c22888b3331191180a842e3a00b3195ad4561d924e3d48b1524dc3cde3a1b95434f07264888aaed12e234eb0a0280c8206523146c8778b16cf52592d0b436ea50f4686f65141111a22b2cb31b08b2a2c00b821881948bd9425534ad34d9bc543abaa34d18cc62c5145089000888800845dd5d088919995e0206119e4040d504ccac251e9895b1926ea2eb16145e5b06e6295e8923844801144401122222246664d6ef2a001748d082150a4ca4e0862286a92d44af1270f414c512ef39720b071c2491a99a2224ad64c550088c3c49bab9808142cb1603c1a1a55a53dc942d352e5b3d8b4ab4d93b145e4f04446a88ac910d02328ac02e08a606502f25493914f2a8d470ad6f532370742d650c9102240002220001111115222445757807659440103549632108914b27b43b86578753a6acb9c63a87a79428c1120039110038892113252b23d4e3808acc230081c2099950ba95c0134e5b3a4c5245ad0ae4ad33db945d47088801a89001a44444488898d169dc94e1e600481690d1ad5c04649d6a2590eaddceda6225966ad289196304924924924b0200284a4924000022230ec70f6c88a2aaab24348ec58a720f722e89813506c170e87744d570664cb50c28a130148911343999b32428081920aa403c90311ccb1d0b3a45dc53aa2b8b44c52bb1aa5c302220000b0e6c684cacc9221470a996c4312072d522aec56506f686eb684e9450a0e64d18008880003c33d53260111111a9d23ae5c118b8905454a3db48b44ba62b424dcab65c60a104904624444d286cc8ea0aca20210742a96af441251673590c696f34b7286cf0e2d2a9856f51c10891113a31bd34ad12baa80c19bb2a52808b21054d851bcc25da51c4b5ae44ba5b6144bc804224544ce8c6ceee0acea0213448a82a6341046f8e596c29066ecb53296d510b270d7251c22111222286473b7aa4233439958010556941a30910c2baca7a863c56784b843b5969c748b27639a1c4489c91118d8d494d40480c9d45256861082de81268d8e1a569b228e6d962a1a52182111226293645a773a255359999018048564157917c20bc7098a13476348ba6b52b8c6a3a24379a11088911139a39bd42ab233202a80b02b421db5288493a95c38c4d9d49d265bd9d44cc52512ca4c0ee2c4448866a73144aaa02c0ea24692b0e084b913482d30f6d473706f523168e73451051112d1b332a33b39b088999cbd80c03aa0900d995c504a6634ad1d43acdc623dcca351c29bd94d06242aab48466d2888ccce91423402a1146e58d28220a68b2147730588d0f6518f34f84d72516d3400001993b4432e2d8888ba3b44a1d5339558a38109ce4e04b3a285a35429458aa934599c2884b000004450e676cece22224c86928b44b151828416252d3812f06a16aec774870f4cce2746a212c2492c0800a12844448889165966a6e108cccd5141c81924e04dd072b080f02916c5d6daa1a5ea2ee25d1649a06683112232a8463687525550120324534157169b20890ba147786ab9a489769a578967388000004445da2911614c4cc9b324869588d1e4d301a0526425c16e1a9d520aea8a18dec15d2484000022230cf0cc96a8266735243490e6d0a6520f62c781300b74c508a4eb694b747608ed2019891913231b434292a8090398ab9a42c8d2105c035a41b24b953cac434a4953b41000006650e94c362ec2230f6b2a754c484922ae0b072f8130036e26d08b7446570c940c49200000198bb442bb11110a344a1d5128abd9248449d1604b835d32438c58a98b22de029346000004450e7166ed82228cf285550a2a7228c10e4b321300d74e906ce7694ace2440b4718249258100142400004445e19d5f11604ccca61a48695d8ae8d181e6c5f30255d182e10ea1a89510ae28f054c2600000111187635cb581332786921a576254c34609a178909860b73ba86a254a2b743b154090000004445a1d29d8dc510a6248695188d690e41ac6b3025d8d42e1529ee0e0991eec54c238000011117867c336413337a921a47356cb32408917b90927064b825aa6824553a8504678e00000cc9e12ad91d8445632e54ea99049245602e0ea6425c0ee1c5a9161c8c9159dc18863861115639b749a534447160120547352b4a7190698a0ca91526b8437ca882b63c328548a24444cd2d9551992214c640408de890ae00c660e6d9f06d9d51a16596a109ed63129ce28492000011118768a7844212222b43c7931a47656a2390cb917420978360b4785ba863ba55c82514609c0a6448889954ccd11415e81005cd1c5658de224188e70945a920ee91da2ea305a17252ca3800001118733875522224ab941a576236924a07a192b09830b87435ab38456678b135608c24444d0ee191599d5558c60040a55090ad40c6a8e5adf06e61d21a4e1a9d09e2d65a9ce30324233377497985711980160834542b1602a0375a376a84295896ba4b1591bac75828812492268933336b2225b555011105cac06013774812315c890632585c4b9ab6749a6bac7949ba8679a429e24504cd0e924a5a955d500d4c05c165218a9c8c418e56332c70969a1c8509aa1aad25e2ce402222358a95677759913336101044a392450732a036787c68aba165b9865718a9b576b428e00000cc9a21d6e6445a5a104e94df01485182d8d250a5c6a29a614a049ccae1f1e1682280000222738693b9113c68412a873a07914504524b2398136a798568369a5615bb25708a11200211100208a2588222246346655501104603017a396198b17a820a295bcbc83453b364b7a7964bc523c892205002449548911152199b2a94180b82b8a32a54300b811ab1b9cc54248a4d35de44c9ad941089000c88800c449c448889d0cce15542a822c1c058e1850d26954481c8d72da25d9e1255d2f2266adb0a25248492492c0800a1254f044449266778aa8176212f202c6e902b96b3040c46b1687952f148ecd2e31543968a84caf303088b321ba113cdd38229542808112a198b8450cdb16365bc22d4abda41d329db3c634a2c8048926666b04450a90022116026c922eca435680c6527192a495774af02f5538f0a86ed51c122a1999d2911552380883b009b3a0cc298c3a031949565d122b4dae52b43cd8c4a13c5470844488caf071753622cb34e020690c265620c50e90a194a931374eae752d2d4f6a870e51c1919a2242c433bd08b3ca80a0120a9958c81c02435354c139b154aa8e3ab3dd4a33c9c50a4e68914cab06e62288b40212842c650208ed48ae14cb4537050cf517873830ae77291422400222200211299b333386222c644406508a01c015775814295439b06324cc869a175a168a7bcba98673a429611200451100448933191112a52d431c10882b3480b8338a1a50c0363c9544542d59ccda2ca2d9c18ae59bc94909276667a728a44b5b6825111408859953501344a722c1986950748090a8c63bba5329bc1973ba2c63caba4112000111000088888914942bc2dd5da829b25340182229c90b8320c35145e54523cadbc349be61d4ab5c390ca089001c88801c449de8888a14ccd115c198042e0058e605525d905c8188e72ea2d1cd6e2866956921ecca6324844400d44800d22022200010f532ccf6044b4cc6474ca8e8f046a22621369370a9232f50cad64ea51992901202cc80763a86467c111110000025352222a874495b93ba74910c5291a142b0863c8b536735a4767a8cb461320ae2a26d6e24d552844400008cc88a119c59e2f10e9c428c9d24b21816ad16d8e40671926e9540b2268 []
private def s2 : State := ⟨[2116,2082,1344,800,225,31],(readVec13 [0x9404902421208902480a30111088444122050908444212105050824410a0610288123201820c0854028414109804882421120888,0x6803081820c08602248122090848221810a08482901440a1050425012409083201880c2060a901420a085022809402]),(selectMasks 0x3fcfc943fffd7a5f0f80 initialPairs)⟩
private def t2 := readTree 308 0x400d2508001129281800181400181200132a1040044a510200225249200000111387c9c67b768222222316454a63a524120c031cb4b099b36578ab879c187569b75a389a7681a6240400640800489cc4199b2d22acba3b03b808123134bd8c1d01ac2bc60c34aa512da1a558bc90d4b5d1a1649070e26670a488572aaa15082020ce84d752aef8068ab6792d042f568b906c57124334d1877452c122a9111d5b1a5b9a839bb80833420ab8baa481339546559a0c4acd5c1935cd1a45abd9cc14a0444450ad0ea666eaf497522222212068d4e7583042060e4e8b12d758d6b0870a9396b356d1842c93c488889ca1c29113343bb352b119998081522a0b01b898493bb4dc9e42bd425c942db56622cdc593d2d10924a50000648000642000640400640800549b28aa223bb999ca42b3809032918cd502a021c3da3c5b48a955a34960d345944bd29c3dc81240003210003202003204002859584ccc96210911404c11486611c198d0ec2944a26e9d525ae1caa584a15c8e69e10908001901001902001326aae2666d2e888eac140204ac470f712a806909454d82f3136982f52a52254cea68d714480800c81000913767333b56459b6750901024523169187a03484c7b9a4678598a86a97228b1565342b8a0d61d112664ce9a5d60195c04095c90658522810e0f224ad699e33194ecd4a9c85a70eae640375133388644965760a760102752321a485a03484b58b67915acc674861972b468c39ab8e120888a1a3d1c92cbd5422a92819980b012338ac9e09822c454d35bc9564593caa51963dc5e362b4250000004664ecf4924e8704f027480a2b303018c75168134c432e6a8f36d4c496a52f848c11c2881001120a8aa632952d6716eeee24444a0a2c63098e44e1006d53616d386e5686b4cd529714312e8691453829b9adaa4d22cbd254b00880b112991c300d98dc0205d324adbe4bc32be14a40d342a463c800000134d90646d12c4c5022236768b482f0f8462a16028c1298b4c7124e6ecb53305946b057456e34040a000c09000914924908888999c25ad233434911101ba83902c235931c88981de6353ca2c14c3d29d22bb4c3d24da0ac5cf06eb0888b066ccaec0300204ea45342c8e980870ed83752b06b7528d042f346d6a739714000005545bb1b42b88a111148d32da1cc0c90805304d92c5ba39ac53339a2c5238c1ab121c904222244468c70d309324aa086802a0ceaf02b0942404e959472d96a7364c877516f158728d6730200000447521118745298712293ab85b6348a2301941609123875aa6741526875742a6b6c50940e66111160cde95c18040994885519c66810e25b205d96e1690de09a68de1ced2608000004c437111768869a7144292ab65753c914300b4160932678a3a5621887243b285a64851961c88c9d6651255995a2445e80412dccc958068ac9d20266071ae92d5e28ec52a1a54f12a0e4800000187c3275817781114b94a316b65a291409063709b25781a475628b825a3482b35a6c9220480044a4924924622224664a8d08b0ad4648933202e0c4f1491202260778d9596490b46ca86eb56d2b3054f68e53381ba8a22391995c2aa83880833191b55ca2c3821aa5e4db90b544623954490d4bc2c54946070ac8890c6732aec10c0204ea46336294980870f384d0e2b74b9494d72e526d0a6e57140000053d1b21b2439b0911148d2a593cd2410805304cdb9a0c32dc1d2b1a3c40bda9e192b4900000086e86222f0d8b0ce284925570b7872b88601123812248ed4a50c2c6494f4ec4a7694a32c10888911231ba1d23312add9a00a81e2bc0ac580901433554d21de3c4b1933d4d3a64c631ca4b042222444867146acca4a7332802e0b6ed02b1202405494d574878cf12a64870b92f968e6d732c188889a341a2c44a2abbbcb00811329942bbd08d8340462329cbd63a5414da35cd21a1cdac90a2222448e6e772cd1146f6a0240712c990d402284ac5336e8738b4714eec6ab4f9692568f2408888a3b11a9b924c921a3c0402a312b6482408d5ac84e3ab19255c3b6595439d11dd09b5c90444451178c22308ceb696001291572740ea8ae4260c523902f3218b6c8f0628c79567490acd0ae53c24924924222224664e88f64b576648933300c6130ab48d202e2069038f8656b4f1124c754d38d0a4f564b493c00000889c3ca1dd989b929503a25cb92800c0b5944ac1bcd23341ac8b544aa1b51a0b45000001949066cc6af6764445234ca8ef317242018c1242ce68b50c6a36950a542e69186a8524000003ac1a088c3a9a3210999c955ba542cb099005c8984e31c3d5e23b0aab16512a4339d20cb0800001b0994444e15621d9048a52addaace6049001c860266ad8d15e1604b1c8d0d5ae94a9865871118445a3546356050102732642106918947a8bcba549372a6539875b169743ab840444451128cdd8d1a22c8800d0149dca9a60801446d1e0671f18d66e94d1a2568f218aa8e612580000086192285419a71116837a356b459241306082109ca187b2a95428b75a87496ab15629214995a565114af118d00456004dd50dca4e861ac01d98315e4a921b12e14ae860724e9a24a48824000128888844506cb4467722220473500e20a30cae2d7290804b39550ce77464ad32f978e6d5686b053424884446ac918ccd9155425cd902405ce5d0a15f28045808d6d2629b1cad948ee6a3212daac9612600000052a561112873a81294a12587350974306b2199c8a52476367214683386761b508a182003d42003d22003cca8888aa342a1c3200811219a904bbb0d084c66431cbac5ba5d33b1c2a4a2d11bf0c1001ca1001c91001c64000012c9848621e4e9452949a05d0c0264a2729484d19d9d22185ce09dc2959f8488c445124d4889a15940d41a804051d94dd0aeab062410963060dadea655cb2e269a6f231194e60170502227a11196044261a382360797b564a3013214bccb798054a621857698a502b458c2410005820035220034ca8888aa5caa193200839219a90434c0d883ce63d9ac224953295341dc23ad313f0924924924b0200284a4922003122002c8933311159ca9bc3398551c5008239a0cd2a315812c35e5be2b4c09bd12c4d0ba58c49aa93ce4b0690664ee8a4ece40f494020a7283374d11406ae778eb92c50270448c31436e84cc5357181889994dd93c3a90443500823122c8c389d81b42d25e48bb1133d49e32bdd4491b9aa6460684667084b488817082020aac42cf72e5406a93679512c4ea94e6c2530f5430f88d07140888999ba3aa34d21111103b2b84182a390d1338c01e31dcbd4adda32e544ad5b644da520ad14c022234452d2d0e76d06666a129208a0eb245671222e4163952d48b02cf56974ed0a8750d0cf673000001993b4535bad88888c2a2ca1d50b9358a284c1cdcd84d382b593241ac651193a34382894b06f4e666d9088d0ae12d340aaa024952562922ae00690f86a4d2b4f18c769742cf170c5865352c00001942a55bdbc08889145b3a4b1d3aa0ad0b10349c8ca04c1059abdc54233d1215ac1e13a84c08c66a8ece94eb4e222ab288c0204a8644038a68210f954e758ad16d93056312d1374f0d36728033322ccc2c4a2bbbbca5c088091a118933d5b0803b5484ae4231a1455a9c64ad0d5ae2d9bca0924b02002848000088c3b425e2c58911139d3c98d2bb12612383048a1484c3adab9a0d5329c241e5d358ab64c042224452a8cb0b4c84c8c66a02e07528f62ce62504090152356b465892ad130b8f74a771201b31199daca2c9329aac3b90083a290a0e403b401a54b65933da51e44dc15094ab49d4247000002230ed5178a824452a726348ec497446c10e31961300b6ae86350c694ab84d808e51c2919a33bba93cd388a22d008412989958821aa22bbb3e142e493545c8a4b455e43d31c50e44688aacad2caa22d15202810e626483605448ed36b8f0592d08f2d16a7462aeb1471424920000111786bb64581222278466931a5723ca24906971bc20957048b853a3685a443c786b05a2980199888955516596151c0c048d1cc486de4d82081ed96521a8f291ee126866d630a9e6282585222b99469540933080136453141b37a5002689297b9586cb2761874aac735247a8a004454e2dd69e0d99a522c0491490d4a9a5044019dc3229a6e18cde6152caa4e1daad62806665388938537774a10124574132872460b076bb86ca593159a9a849a813253b978601998d622164d5ddd2840490c904c95e6182c1da5a26e8d532a5528c564721f18ade1842444222a86f2b8b80000154852e96d0d4f2706a0d452042f98336a68e508ae368770b5017384e633c2b19a2bb3aba3b88caa808122993100e49ad044d9bc5321cd33c215a0c48bd23451c309245524a43a36b2535011b088880a4a301769721261c85a804655b89b8a73c9464a9c3bcb2173937a2a0025dd526d299919a215c4048d08c4cb1a21c2941a72ca1d2e69d7170c5205a6d1aad62044f2a524886ab54e02266c848602066ec8b1234ce96051549836d62a4536d9150b2f6e4d912440a004a44004110666457b5945801235731352682460b0769c9a427a989b31541b84b4a87761088891121a363a58001bc592ca8543d58a482b896194de4c338322c1dd1c2a33d1b60310c8102800d02400e91000c641999165d6114048cd08548d862582c1daf0a919e60551ea62d215168ddd04924a5b22aa93266e1dd844448888150144dd90ea048816c2a5de91ae63099c853160ecd61ad245d2a683656444bb39a956085072014258213168976004384bb9c35621a95a52769a973b378a8a00000ca121dada444a69a145699f04d005481d0ded5a608c1d062521a8a0a8e52c98c2283663537737957417586010225413204b56630a7b778c95369ba8a418a184b99682b86198594c91d5229520598041d490ccac2219a4de2ac9d52e6ae4565056a292cf1a48e1848000088a11aad2dac445e170d64c699e0c9ac55c2490a6f26015ded06920d954d1ea0058a24848800512000062f10a6cc2e8494ace470b248c00270d72eb40cb031262e3452740a2ef4244002090666542849964150137523173241986905069c2874ab25587a49ba14673257a14dc91120556b0e124422999e81901e4854ee581d969166b1e0ad4ecc53062cc89a048ea5e48488896cb30ee655526222013068cc669202af6a4c4e2008c26cf559492571930796f83710b5384a6571480911088a1e643198005dc43c292d03cd32102990da8b984ca131bb9c230c4823b4d50b264809281800181400181200132a1040044a51020022524924a50000648000642000641000640400640800589c2c0a2233c99992bbb00a02b10d953044021b261e3b5295d3ac9c0cdab948b9452a5c9c71240003210003208003202003204002a5105cccc94a1891404c114840da2908e52dc96a19e6559ce20651d85c99669a56208c08003c08002908001904001901001902001626aa24666ccc888ac0208b042cf414a606904d316e5496f3477224ae250ed2a6f3508482000c80800c810009931113337594598450001624721290601b837a4c3b465765973859a8427a8956a58b38824040064080048940c1115b9a221bab03300822b18abb54c1012453a64d9bad3cc1418bac8cd1b5992b54606ae2666b0489124aa08a82020ce842d0934ee068a79564b0f6d7134a657132250d5875652010889114a41a1d4d13ba380b01aba463b488a9054d04b51c5ada29b11c24b52bda511bac70904444910a565a54ad89958cccc05c0e16e059cc05252826895d92e891e2558ae9e2d6b308e1a606646222343585931110120543897a1716202303495ab78495765a8b798146625a384121111122389a555632b939773444070548632c7b471805c0a59b86a9c43cb6a94b3a6279b12c869a0d985112e5ccd5e15822040409588525e291810e0e9b2af1d4a5ecdcd68861da6cd4a6283111333465548b460a450102862732109a193767cba6485926b59859a4771a4c386588124000002230ecd10937644445026a74994af6462406308d61330ec96af2d028cb2f4b925829412c0000221c32cb124a3b2b89d5b5010cb8a842339b84c12d5b12c252c0c91a2ce19524304226445550a8d0681490020c8a722e58f4204cf38b4690aed6a52d1668f27156cb25101b3a999b412214aa843580d23d1090adc8381a29de45313e4a649b293c20ab439d43440a20400448000018c23d515db4111108c3aca9d3238a5128c849d13584c13d9a32c543ab58b8e241d93204c0a6e6b8a9348b2f4952c02202c44a74470c236610e8174936f92f0caf8529174d0a9197182a1222dcc429c161c3330088dc80b39aa113b60d2584c20541cc3d5ad161bcdbd190e2b631da4c1028003024002452466aaa6d30c7114d794888900222b260284724c56822eb2a11815578e8f0d6794c476ed36f5988f3140000005540a909433bcba1198ca511da8b2c4b1a05d1604de41ab8b2542289b943b0d11a84800000166c285064754222b72b4914e26c8522a0f092139714cac65682f056a4c6f04ec118000000d3ba141bddd088ac4ad2634131b948a84b2384b9c0d2d9b12251459ab8de0c3046102400225249248155548891a5119da9c4444d8cc144ceda0945cc802092e5aed2729e1d05da32a72ae5e10668a60011144439538a364350142562772c5891194060bba385966a84897a327983b3a658419c445d65d611a26cccd54940c089ad1064c14c71832d9e0866a4dc951ea1e2ea52052963811111355369774c362220c48082042a55312886105747ca6349b74b766ab9b93c6a9375190044444d94dd111d5e40dc888820108de11b268984192adee8e6d9714a95e2e6a2964508d640311113468345889455777960102265332b577a1106808c6597ac74a829b46b9a43489b58e0cdddcd254d14a904656600580d1490806245e981cf31a562de8a616c620a9519dae0e2801111498743ba835577680152345642b5a72116070c798b4323a96896b3ab8a537c948a1442142aabb999a364ab5988ba5200a82410c14b50843829dd3e4b50a1aa49655d5b14be29bb4b00000114ec630e942f254aa6e468d12248010732ceca2902cb42e904e63606acfc24923243483589737258aa666675111489010734252a6b164c407a05c3829a489ab371b6c9582bcb7a93a0044445d14e65a9c9a51c9e2821008d5d8ee582055e5869698a60cad1e14aa92cf17108c638000008a5633728146111b94a335727592b140b93109ca478653624a8a682186b817508a108888999ba32a1a5d11101a5450448293a32c933d0881ade3d5b1421acd4c3e5c264b60a91ca10480002400002219089a1244d68c8695d1a09c4c020a6459c65659c92d591605ec2909f0266672b248344a77625531108360153325ba475110680249c0c4a8978b29b9179a7c6bb6984960044450cd199e562ec8880ce298049e096551ca8d0460c2ee6d15a9f1a2a6e1d3165aa5ae8e50 []
private def s1 : State := ⟨[2082,1344,800,225,31],(readVec13 [0x882440a121088842420a0a1048822410a0610288123201820c086022a01480a10504281130091048424111208884422141090844,0x24212088604282120a40510284141094049024412106403101840c15202841410a04501280528092048424112049014602221108,0x1a00c206083021808920488]),(selectMasks 0x3fcfe943fffdfe5f0f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1344,800,225,31],(readVec13 [0x8144092044c806103041810c046012a01480a10504281140498048824212089024482221108882428212108884241820a1048822,0x12209083201880c2060a901420a0850228094029404902421208902480a301110884441220509084442121050508244112085030,0x1a00c206083021808920488242120886042821210885202881420a084a0248]),(selectMasks 0x3fcfe9c3fffdfe7f8f80 initialPairs)⟩
private def t0 := readTree 549 0x24180014140014110014120014140104120284110577291100411080a1104004ca48401048202848100132928200828101428082b99494800054200054100054040054080054a4100024200022080022400022100022200020880020c00020900020a0002108002140002110002120002a0000f95400005200005010005080005020005040006400006100006010006080006020006040004c0000481000488000f24a2226666b50c44449152c8a8026038ee03561064864c49112a82d6ecb70f3956c952af8b4d90f368736554282000a80800a8100099484000441000448000442000444000411000418000412000414000421000428000422000424000520001508001f3840024a40000a02000a10000a04000a08000a40008a04008a02008a10008a08008980000902000910000904001e48888cccdd9505d216c5e40ea5406ca190eccb0b26a1d9146c519421e9e94059218121e9470e28a7050800150400150100150200142924200022080022400022100022200020880020c00020900020a00021080021400021100021200069c40029c100295010005080005020005040004c000c5020045010045080045040044c0000481000488000482000f283080a43040a43100403080a030415d4a60014982008181014241014a40814922008121014221014a2081490a008109014209014a088148a20080a1014798af110666e8888aa02604562cd08a106a7008b2f4290c4f236d5943738ec4e7572b2858d1c24200022080022400022100022200020880020c00020900020a0002108002140002110002120006942103c4c001f5010005080005020005040004c000c5020045010045080045040044c0000481000488000482000f2608020604050904052902052428020424050824052822052288020284050184052182052188020184050844079e624100024200022080022400022100022200020880020c00020900020a000210800214000211000212000710c100144105a9400015010005080005020005040004c000c5020045010045080045040044c0000481000488000f2980052608020604050602002902052290002288002282002284002288020284050184052182052188020184051e62604010602028229211000212000114c0000481000488000482000484000441000448000442000444000411000418000412000414000421000428000f2920403120402e40801e4080810a5802077802075408001404050840444000195224e2cd52f1c84a9a08dc5458825d030324d5ae11ea914e6d9e5d29a14c60d66ee5d0280a5a9a8b4b7a459466650320318c069120876ca976ba4358921b7483c15247b8a47516965214962ae25c65d6511161d99940c80d1f02e4702918ada11865d60b2a88e1c6556a5ce06d6e85948526064000e61000e602000608008604006520660000a90ed50f70f2243588c42606280ae6b7812e4b08d34b29450ed50a6d70ed2874ed392c22080022400022100022200020880020c00020900020a000210800214000211000212000614c001fa0401048401f48201f48101f48100c48100b904010c0401fc0201f4c0000481000488000482000484000f22628a89064a6b08ca0204c03082f337408ac6956d270e450a628ce74e56d3172af14a54f92422080022400022100022200020880020c00020900020a00021080021400021100021200061c0103ba04010a0202888205888105848100c48100b904010902028c020584c0000481000488000482000484000f251108688444ea6a6f002802e8330540c851046b476f2b8cf74ac692cb362f586b72c570d5928211000212000114c0000481000488000482000484000441000448000442000444000411000418000412000414000421000428000f294a0000c90000c84000c82000c81000a40806240805c8200841a7c1114969847546665032035786c910b1a61cbc0bb23789a4a495382734729126578a5621496240800449c919dbc124392c382a80b2288c2cd0031a44d01e5a3b4091d4be292339ca9145bb4b955cc90aab2944446ecc6e50cd08c02812344cb78173906aca04e903479786902f53250e2eb4872e64d30250401050202850103f3290840010a00010880010900014800054200054100054040054080064e0200a60100a60080a24080024400024100024200022080022400022100022200020880020c00020900020a0007912201512101512401012202842103f42203f940001920001908001904001901001902001c20014c10014904010f2a4002a608020a0802a602002a0202a29000228800228200228400225000224800224200224400228802024802be6284000a82000a80800a81000a14904000908000882000890000884000888000822000830000824000828000842000850000844000848001c50440fd0480ff080057040056810043010057008057004057080052410043010053008053004051204001220003cb0801f98200828200aa8100aa8080a92200821200aa1100aa1080a90a00820a00aa0900aa0880a8a20080a101479882200083000082400082800084200085000084400084800106404006408007040032410043010053008053004051204001220001208001210001104001120001108001110003c98200828200a980800a8080a8a40008a20008a08008a10008a20080a101420881fa0901fca0000c84000c82000f95014632051650490ba91782a358937a642748192a338291756264356e124082fb0200830101419488000482000484000441000448000442000444000411000418000412000414000421000428000422000424000f224802024405084207f84002b82002b40802180802b80402b80202a902018902017208021808029804028902001e5840100c10040c080a18081009100410900550880550840548500410500550480550440545100405080a10440ffcc41100041800041200041400042100042800042200042400083208003204002902018902017208021808029804028902000910000904000908000882000890000884000888001e45200045100045080044a00044900044880045100410500fd0440fc4900410900fd0840fe500006480006420007caaa8098120db028bcc29bd0393a4b1d41c10a54b4b4259643b12a3192b9094100414080a08a4c04050a040b2451040011200011080011100010440010600010480010500010840010a0001088001090001500165480165810043ca88400088202022929040109020282294a002cc9002cd0200850101448102cc8082cb1427874444935a3133c58666602012560ba7c0943643c74aa192587b2c3591a81b58a79c8c65b136b94a424801668100428080a24081664041654b30b1121441c1a2caca0090084bac31d145363040a5d2b9ca9d264bdc38ab211a639cae14dbcb18020078020054080214040512040b32020b2c40cccc000195229a55da0486921485cec6c10ccc2649a95d2d214a59e9a924a15de2d5b299f026090105912a81004049b0aa66643929113452aad398a008154b99c3612e2d59b88433a4d250db044a144bb32cba02c5e14f04aa666ec84450d08b00260282712a4c0652a900559562c92f6cea70ed504b294f970b2f7202a04010a0202822422244450e8e666cb2e8a5202062952ae37004720546cea90d4f96d35708b8f092cb756d0b86d053c14b999caa11133a2a380980a8db55930194c1e01423c8c2b5542bb24dca53ab24139a545c80884444d172d158888a0e562616110d0041d186011c63080a4aae58e16b1e950f1ee5cd6a2db2d9668f2698ab026612222333385a859a9810170834ca50662a239023579814cb7185b9a4641b5c787b65b943298190003984003982003980803981003950003948003942003940803941003a880000451125b58888aa43be49d0b253c9904d90e60480d91c2dbb243d21b12e342dba9ba540a2b04f0a040b2251040011200011080011100010440010600010480010500010840010a00010880010900014801658100418080a3cac2000a8840108820283222224f316f3130ee756a6c66688888024120e74822b8966c096d052e6b524f6b50c4d2b1759518c4b0a86d586100096080095020086020096008092900072840072810072820074941443333529a8562940130605a679473843a04b215879b68915a472296ac81a2597358729018100418080a1408164ca488200089000088400088800082200083000082400082800084200085000084400084800185608005442008441014194b1000a70400a68100428080a30080a70040a70400f64100424080a24a888891113b21aa9aa2180903214d008b412a2e059e3c4db541b3dd64bca351c2a1cbd45ac53cc1880053820053408021808053802052a545548888ccce65d92004804d019d5ce882c960ed06159e85a2e931d6a61ae259e924928e40c40029c10029a04010a02028c0202952aa2a44446666f32ec80240a684ceb274416a106372d0e9568314ceb4d16298f50d2f294720620014e08014d02008602014e00814e0801ea840072810072820074951111222233b7545584012063318901702592683b467a8c997a6b485ab967447839a524a79210600010480010500010840010a0001088001090001ce00814e1000648200860200fe0100fe0080fe0800544200844101460101e2208002240002210002220002088007921401021202841202941102914401014202841104e41204e0c40100c202842203cc10029a04010a02028c02029f28888020426050286f280c8b6af124c750cae7252e2d4b70b2ed148c64ae820c00020900020a00021080021400021100021200039c01029c1000c904010902028c02058c01058c1000a884010882028c0205a441000448000442000444000411000f24880204840508840528820522880202840508840b08820b01880201840508840b5880053408021404051804053e565c6405084c218264e6142e849229d5896dd924dd284da0971891d18c95d84c08020252441000448000442000444000411000418000412000414000421000428000422000424000c29601005442008114a4100404a492c0203bc0203aa040103242b04444c8cc666eb30ca020628e1570480472c5906cb23490f6308aed52734b0f572e8b2aed73412a999bb411143522c00980a2448a903194995283558c324b9b3adcbdd429344ba5cad3dc8042b2667092444cb490a026028d156240c65264ee17530ce96a2e8ad1356b04b34e8c86f1524135199a2a911342aa400980a42cbd1031949d2b028c233acd4bd8b24658d413dba4a13cdc80828444546f30ae690cc2cc02402728ca8a04c54c1976f51872aec3728a74f0b687394f18514f302a0105e1252d044446666a90a8c4a2a02e12278af353640680468c370af4f18c295316d529750eacc6945301089113c1a1a29b80820abaa309301244c951c3d4ab5d3c4b1aa09d3c3449641cb5c30a2a8444715730d0946ee2ee02402874ecb016538858c184e34a8c6b0f57374c72b370c68a72f7342a8921151c5c5431a4bbb8b8090421abb2d05956213b0648d431da138b2a49dc0c9adb2cc1cdbcd110404024c00191119ddcccd219689c88851040865580a280710de6dcc5f1dae16a6ae2496e428e169a32e0964e904a410040499ab9a2212d59c15513da58888480a028938c03e324549d305adce33a1192b65bcd2c3c614b1d2359d10c8001cc2001cc1001cc0801c8559ccccc889109a91804c06145aa5e00d64cac1c9d45a92252e19d71d1a5289610e24a28640022610022a040106040224200086aa870f550f3242546c08e42104b5272b4122a86f90cc86316eb0e98ec16b0d291422080022400022100022200020880020c00020900020a0002108002140002110002120006122269488618759673000844444b5523201a95c0425b1390337471689acb1bca86792ac7616850bca67b4a811040011200011080011100010440010600010480010500010840010a00010880010900030a58200198200172080218080b18020b1804015108020e5138a9999911422a3a860e00830d25e4d98319490652cbb5245b28a43d4bc12cb24ac3e4151dcb0aef26ca64c9486c0204a282d0f40f2b1214e518c2874a549270c76eca564e6871370c608006608005e0402c60082c214626444355392822085a01074193ba760645240cc1a8bc79371286a6589379c835223ba590304003304002e410043010163004161498889211199a122b8322808432d09038c591b9824b4bc62d5e421534adcb1dacd3c51cb14808820008900008840008880008220008300008240008280008420008500008440008480018544102d89580401425258040778040752100b72080b72020b7804019808016e4a20ccd5a8889d9916004c0550e460818ca6299c2eac5d9256e9d4e11aa0a56a5ed189d2e40c0203bc0203a90405b90105b424a444d1266d0b0802062e9262a40c47280cf750ceb46a350e550c92ad34f0904e970c48082d895153224a864673987717012013684756a024c32b09b27165384a9455a4896987ba3b59a790144c892a261a8e19dc5c0480518f1d5028a6eca982c9c594e126de10e2a58d611654e5ea3825522266644396a55033108680174917a23850624550cc56cb9738b618297a89b441a37b938b29a0860ccd66088a5e91426e03199804d85508e98418ca70adc26f165d2285e14f32119229d6d61d2a70490802090405045282008281014114822000830000824000828000842000850000844000848000a400b2c08020c04050a040b38542200042101011490840aa2100422080a0ca5208021204050454a002cc9002cd0200850101448102cc8082ca10806390000078b465622265489c631a3542c130703b290298b658761ab49185b4a7a9148675ba84c26a972a028100428080a240816640416509b60c199a3a22a2c239a0092904d03e0e31a8459a38934c5d453cb212930dd3cc65c1bb2a4d5cc12020b224966c8896691121999581144040cdee1b2f1c091881989285625ecc6a4e15ed68613270495ce1e927844047987383aaa8673b36360b502119765b4c659a32934a312780cb98c067b41b0819276a8cba32c4a21290401012a5001664801668100424101664041650840318a18552221c2b9112b3332880918130be558a141cb523c01abb54cd401abdc5cbe2ae5ca122cc54d14080212080b32020b265555540011111e61ec104c058ca5cc550412956118a2a5f2e1e8ee58a9a09e6a6c81ec099648901059126b02666b3328950cea0ea02084254ece32069061371322b44f6c96caf4b50d8518c6a8865752c18b1199bb3ba224c52b83c3008210adc4b9181a4186123e50cb295c8b413dac5d32cd4b1a32dd4d0a4100424080a08a940059920059a04010a0202890205942100c6200000510e8ac222ca916d92742a97346412e43981202eb06d6958596a6ce8c6a8f456d164298e13850200850101448102c9931588333657c44457609010223769a98403480b3cc761a582a1529768257b169aba545846b940da68ccd971111e215d81d9404088c65ed6a80d21022cd2059e568899645ee9f119606da6920ae6861000e60800e60200e60400e52000e50800e50200e50400e48800e48200e48400eb2a2222a9530ca8cec5080206656e51222c17540c6988f477124d52e490ab18e972c4b6eb17532c30200830101428102c99482200083000082400082800084200085000084400084800105422008421014114b04002a2100422080a0ca588005382005340802140405180405380205284201920802120405124c6220ccdd65d1115d8040896981e0ec0d2250ded8669608856a5dad5e485ae86ad0da251b250c40029c10029a04010c04029c010295270ee666d488a8e8c02044c3120e7606b08e6849142f2cc352a904f72d4aa3747152a5918620014e08014d02008501014601014a93777333465458654601022413b07ab03875784691a85b2256914ab41a296859c63968b38e11a522199c4442d2ba0414c83380929409cbba001ac524c3610cbdd658d3212d5cb63ae59bb5a3654f188005382005340802180805284c888ccd15e161950041892056408c0e1cca71a85e56129d6c52585e596a29cd1ae8a20588005382005340802140405180405284201920802120405104d9620ccd95e51115d80408a8d841e100d22d0ee258695ca854a5da095ec5a6ab1255d26e40c40029c10029a04010c04029426d10666cb5488aec02044a632811406910e7542c52af16cb42f250e8d7232c8492f710608014d02008602014e00814a8400728100728200724400724100724200751551b2543332596401703620893bab708b54391a42678721954865c814912a95b476c38a10440010600010480010500010840010a00010880010900020a844010842028238800534080214040518040538020528420192080212040518040b18020b18200151080211040518040b58020b5e4c5629110ccd5d8048091e26e8ec10e151d886966186d65ca8961c5aa47191ce8da7220a04010c04029c0102950800e50200e50400e48800e48200e48400e9202222a8a8a802646ec5270202e0d748552ead0cb25686f18d4a8b17284e9750fc26040101290440010600010480010500010840010a00010880010900020a5088020252580401510802045242100c48200b90401032932aaa331c91a1914a1a8188808410b0bdae5033aa81229cc5e323d45cd39a6515c1bbe48b411d44cf07242890f066c4aaaa02804ec8b4250086ae7661183536ec512e42d56713536ae8cb590d1c1c422acd319b4a2338090108b3d41c829c42a2053d4b2a15925c8b63cb539c2db9a993e4706226671288eeb370cd0ac02404c92ce22746087521684b0ed2943396cb8b504f74af06e850b2c22242c31999b1b4ad399110810938615a41bc0d5240a9a831bcdd4c5302bdb025ace34a234adcc0d0cc4452b750f728924eeee2aaa26020670f8ac564338f2c361470c9736af509490a193496508c04b4424842018904017208020651111d9d4d54d4d5e99d4000408480e8205171e6e521055a48e2b2ef0d5d8a2a2da2de5a88e5926837833344449955a34790160218209589b30464a534a6791582b1a67867291a573bc72438e0984888cccd6565208e0405c1a152615aac80d8a82cdc69712e69065a1d5e91a460b1d0ca404842018904017208020651111ea9cccce6160e5621e218084401218520a9ae8e194d49ee8f26f015e4864915ee72e8e55f27036733365854897650568010221327147a0348c09a35956a17828b9647b84579ab644695b9021080812080112200112100110a2223b39999c2b1c18b0bc90902885093a624dd11c2c1c83d29db3428d4db3c254535c823a834c091001c90401c90801c65dc9d2508d9564e199844528d00414c4ac411e2a5581a25da8930e26dd08eeb20d1eb2ae4956618a784110004180004120004140004210004280004220004240008294220080949210806241005c8200860202c60082c6010054420083933663453455564571777017221057960c8c09a35c291b86743ba2148969b5424b8a93b48a394108403120802f02016300416109ac8a2219c43b282c4008113389c20d021c304648a93b55e4d3dabd1ac955ba1b1235cc608420189040172080218080b18020b0a4c445510cdd595822200408a1c56286810e0c2525ac915e8a695db2d9e89f18d158e52e3042100c48200b904010c04058426f0288866d38ace0f1202044ac8724360871619942f72ad0af122d44346f17746ad0a951c24402ea4202ea4102ea41005e0402c60082c2410022440022420024901114546754501a2326213810b7064099758634a24a78b3a915376c578457b3980281004121017120817120802e41004301016300416122003920803921003a8899254889932b024014b9ac021558b48b8b251cac124491bad3252bab0d9d1e2bc108220008300008240008280008420008500008440008480010542102d894944102d89580401424ddd116a0ce99995c195ac270b005089451b1cc010e2619eea25685ac8ae55f072dce6e0690e8e63280388449b9337965705550aa60142217195a8004388c53695a76b24b65982b973ab163477362a960a22c8e95114e59426c41959805d0c5cd05a28091a0264b2a6d45c8c8e56a2a2db16c9d1d5aa26027522495337995550313047401684162934a70235529c09b81796a48b17c2ac4867583a65bc3981220001208001210000c80040d292b228e46088bcc19ca2290853b90863bb510ab59cb5ac01c031232a4d15831947091001c90401c90801c6400214688c99694a704445e60da5114841c5cec2dcded8e4aa1161a5680431ae94a1281932484a080202520880020c00020900020a00021080021400021100021200029002cb0200828202cd94a1100404a48420551080204525208020254a002cc9002cd0200848202cc8102cc8082ca1080639432664b437571115888650201321a0976b04187684b7283576a9c9b2453635c79a59ba41648a39a300800f00800a810042410166408166404165898c4419992aaa222b808210ac3034181a41da2cb90b2c50dcd13e355934ba53cb192bcd4712040b32020b244c65cccd6add11955d4204041084961aa4c0d22c150f260589e952995e5ee1b0a9f24d99caea589010591264cc66654ae890aaae0a34020842f3174c6069040ac6a2e50cb5391424f372d688f7271699353025408020251111a20dccd4dd4ddaa14084048a96410c2272d2120c5f161a6a588d685d85eea6ddb1ce99258397338864556674701022114508960358346938cb12a4579b37822a769465ab765a9880e5cce9191559d9180414844942a4c0d62519cef2ea1d096a45c9a12dce5a6a11a0aa20211114b749a3222386990888824344010563618c4710b28709b2aa54379c64983a59765bc53ab27c8652a81290401012a500166480166810042410166408165084031898aaaa2245cd199943b2b80a0109a1354a821c61b2864b8932d40d5c13cb44bb595623b2bdccb18040078040054080212080b32040b2a4c6220ccc95551115c041084d5181a00d20ee165c8596286e689f1aac9a5e9d9095ee628902059126330666af2c88ceeea0e202084264957500690a0f86f302c4f4b38cb0912ac54d936ca57324330b5511991ac13d2c3bc580a02309cba830559b1d2d1a0c13adcd90bcc2314c5ce2c13a4d4a108404026edeeeb2964da0e626444455551c10814ca46172e30068641d9ca9924f115e9ad921ca50e99e0d8856884a2100404a52080202549002cd0200848202cc8082ca15111154a986542872740103362b72a9110b80a235c68a3b7945798a462875b86c54794b6292300800a810042410166404165080888aa3bbbab420091929a093588033bc03b254c2d9dc49d212e44b2c54b249dbb4312020b224199951e22151115204048cc48dc661801d9a91022c9ea164eea515ae5d5705ca650aea3055265372775387963744014045218410698c7c6b0373ab81629592783a6c938a25b629ab9018400398200398100394800394200394100398a0888aa4dc32a59b1a8081139b0b9c4883c281926234dd2c1c594bac34d5b54a3cad61c60c20045408020c08044a40045208020a08044c54444552a619519d89d0040cd4a05ca6042e4318d312e8de249aa5c9216312d895d5ee9a386040105040592290440010600010480010500010840010a00010880010900020a5088020252c1000a8840102292c40029c10029a04010c04029c02029c0102942100c904010826314c66650ec888ae020842aca0546069168772e42cb1435124ecb0f6c534cf278e93951c620014e08014e04014e01014e00814a93161333596445460102217258017035893caa65894b74956ab46978264ba38b87a38631000a70400a68100430100a70040a5498d3199a4a22a3a008290b93403181ac25424d0c13db0acd3213db4aabdcc1b994d431880053820053408021808053804052a4c888ccd1d556195004208505d80a80e1cc8d6285e559255ed92b12e59e28e595a68a2049620014e08014e04014e01014e00814a10806313116133325644445017021524a7910348b3057b9a6582a8b67956279884c36a63b848831000a70400a70080a70040a509c12999bb9222280b010b90a4d601a42983b5a29428c354b153c2ba29b541b4bc0188005382005381005380205284c598ccd61d1150040895c49a4180d620eade1465299229e49d925525cf126a0e00c40029c10029c08029c02029426444666a888eca8020c528a2f20406f06468d0b62934312d4f430aed46b08af4504211111333777494695222227540806c823120a1037acb375b8c49a68694c5ba9a6b454859645319a31000a70400a68100430100a5098b319992c3a22b808210a995d0301a4321ccb8d32c10c2c93d5c33e3c4d2a5bcc10682226684b34d2ccac4442602e0a9294d0430605607236952eb0c4b4798ad0f4f5069724f6b2c2a8b329d0e4acc181111a5335013a2280d942333e064304bd1c58a3d0cd9c2e11dd4d8a9a8dc4cd0822000830000824000828000842000850000844000848001052c40029a04010c04029c02029c0102942100c904010c04058c02058c01058c1000a884010c0405ac0105a844010f2630ee888666ae028042cb054e608708f2f42cb0435124eacb36c50d6b34766c5504604014e01014e00814e0402c60102c60082c60402d60082d41b86bb573450192215aa810b4036762681759479634537a4625478a39432a7828100430100a70040a641004301016300416221004301016b00416a4db45aa421aa93090a3983495c51aad1c833a0c084633a4bd1abac84222881bd0920880020c00020900020a000210800214000211000212000414924b0100284a492108060948e218cce489912ad5d40844041085d85660c0d21c160caf2689d952d96296ada5e9864d311caa603174482a336885701402155a6976043827830b791625a8129736a6474ab3958392a860e5d15599cce2211c04808504e1a5414e1162819f08692d4acde625e9892d9ce1a96620366633397a445480a171101052712318660378086a5a98247bb796454b958294bac3c42a3920d54ccde65122594246840408858ac61500d20c294e51e59622dd529aade09d24edb159ea404622666c4a88aa8a0ad0020e42c55123206f080ae6b6ed44930256b534d16692d75897071c041aa3bb9ab9a80b110a10bcc03203c03a43cb60a1a91d42b4dc1ad4a1a9b4d3f0ccd5446646b286b0e6eee02e094436eacc15670f520643298b718290ca8472b7124ca690524277b72224aaa8699c42cc8615513019c33ac557b21472991a048a650975868b6047634802460259a08cc88961d192a141e1c0418e4455b28c09e082cca5d6992e6114ea86115909f116e4e2842222667128ecad79274445088e0460904c24c83060f2b81958f0d734b36e2e8b56caf347766b433828aa1994cc24342330b009848943ab3ad98511d0549c0b2a3963aa55c123c15aa354bc509242100c1262a2667057488d4cea1312a020842e692d620690e0cc7759124f6a24cb084b4d2f50b98ae532c133311122422a2b020c880819b89458ab013c03123c51e2dcacdb519c522ddcbad33da4606a26668ea890eca08ea020442c653502069180f66952ecb02e8b24cb4f1372d508d731418c999add22453a838b808110b1adbc481a420531e548933c2c5a2c9533ca5ac1233cc50866ca8eeec916eae2230b2740204704562127974e0d098f3828b474cb30b36d454cf68ac919330291122b3bbbabcb23888b1a62e00819c09588192e45013523ce33da545b2ca54b59e454a2c2cd94e0866c8aeeec8b32cae2230b1268020462458210676f00d352f350b6d85758a9195688d74eac938f3820880020c00020900020a000210800214000211000212000414924908403304002f0201630081630041630100298b8889aa1a2aa9abc444009313b04c008b3c05c2a925649bb55a2c99cd215a64d1be195c4708420198200178040b18020b084c5dd110cd4954222004188594aa11c10e1c166c69e60e9d6c9649aac6e50d990a0e1842100cc1000bc08058c02058c0105852631088866ea8a02ee020442ca68f500870c090502ecb532f15356ca4b7346d66c490c210806608005e0402c60102c213188444337555701a70102216543a9804386058281765a95b3782b7269a9a36c76498810d195126594445555100428dca0ac54d0225c2599c61166d94e8ca9a2e25ac9e931ca280777954589a4938666611013238142736716070cbb5298b43ab675a1954cc8a95246a258e26893166addc0444000918d8e085829c4098e40d6d4ada9f12116a09dd6525215ea12c663841100041800041200041400042100042800042200042400082e664f16b716a4662222200000b0ecaa92d53848d22076af2662a4611634e8f8055094d196ca490f4083950003 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h11 : Valid 7 0 s11 := checked (dict := table) (targets := []) dictProof t11 s11 (by decide +kernel) (knownNil 7 0)
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 7 0)
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := [s10]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownNil 7 0))
  clear h10
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := [s9,s11]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownCons h11 (knownNil 7 0)))
  clear h9 h11
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := []) dictProof t7 s7 (by decide +kernel) (knownNil 7 0)
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := [s7]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownNil 7 0))
  clear h7
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := [s6,s8]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownCons h8 (knownNil 7 0)))
  clear h6 h8
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := []) dictProof t4 s4 (by decide +kernel) (knownNil 7 0)
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 7 0))
  clear h4
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s5]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h5 (knownNil 7 0)))
  clear h2 h5
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownNil 7 0))
  clear h1
  exact h0
end SupportCertW13_H222d1a

open SupportCertW13_H222d1a in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222d1a : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222d1a.solveLeaf _ initialCheck_H222d1a SupportCertW13_H222d1a.v0 L hsize hlin hL3 hhas
