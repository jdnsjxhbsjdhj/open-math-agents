import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2` (`n = 13`, 1x5+1x4+3disjU+{0,11,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H221b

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

end E19MaskW13_H221b

namespace SupportCertW13_H221b
open E19MaskW13_H221b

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 6145 then 38 else if m == 1792 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 6145 || a == 1792 || decide (rank a < rank 1792)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 6145) (hne : a ≠ 1792) :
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
  (s.fixed == [1792, 6145, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 1792) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 6145 || a == 1792 ||
        !(compatible 31 a) || !(compatible 225 a) || !(compatible 6145 a) || !(compatible 1792 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 6145 p) || !(compatible 1792 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t ∈ L, ∃ b₄ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t.card = 3 ∧ b₄.card = 3 ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t b₁ ∧ Disjoint t b₂ ∧ ((b₁ ∩ b₂) ∩ b₄).Nonempty ∧ Disjoint b₄ t ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t, htL, b₄, hb₄L, hb₁5, hb₂4, ht3, hb₄3, hb12, hdt1, hdt2, h124, hd4t, hother3⟩ := hhas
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
  let partOf : Fin 13 → Fin 5 := fun x =>
    if x = u then 0 else if x ∈ b₁ then 1 else if x ∈ b₂ then 2 else if x ∈ t then 3 else 4
  let S : Fin 5 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 5 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => univ.filter (fun j : Fin 13 => 1 ≤ j.val ∧ j.val < 5)
    | 2 => univ.filter (fun j : Fin 13 => 5 ≤ j.val ∧ j.val < 8)
    | 3 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 11)
    | _ => univ.filter (fun j : Fin 13 => 11 ≤ j.val)
  have hS_pw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint S := fun i _ j _ hne =>
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint T := by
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
  have hS2 : S 2 = b₂.erase u := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp [h0]
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁
      · simp only [if_pos h1, Fin.reduceEq, false_iff]; rintro ⟨hxu, hx2⟩; exact hxu (mem_singleton.mp (hb12_eq ▸ mem_inter.mpr ⟨h1, hx2⟩))
      · rw [if_neg h1]; by_cases h2 : x ∈ b₂; · simp [h0, h2]
        · rw [if_neg h2]; simp only [h2, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS3 : S 3 = t := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 hx h1
      · rw [if_neg h1]; by_cases h2 : x ∈ b₂; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt2 hx h2
        · rw [if_neg h2]; by_cases h3 : x ∈ t <;> simp [h3]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 4 := by rw [hS1, card_erase_of_mem hu1, hb₁5]
  have hc2 : (S 2).card = 3 := by rw [hS2, card_erase_of_mem hu2, hb₂4]
  have hc3 : (S 3).card = 3 := by rw [hS3, ht3]
  have hc4 : (S 4).card = 2 := by
    have hsum : ∑ i : Fin 5, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_five] at hsum; omega
  have hcard : ∀ i : Fin 5, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have mk_u : ∀ (X : Block) (i : Fin 5), u ∈ X → S i = X.erase u → X = S 0 ∪ S i := fun X i huX hSi => by
    rw [hS0, hSi]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact huX; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [mk_u b₁ 1 hu1 hS1, map_union, hg 0, hg 1]; decide
  have hf1 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [mk_u b₂ 2 hu2 hS2, map_union, hg 0, hg 2]; decide

  have hS4 : S 4 = b₄.erase u := by
    have hsub : b₄.erase u ⊆ S 4 := by
      intro x hx; obtain ⟨hxu, hx4⟩ := mem_erase.mp hx
      have hx1 : x ∉ b₁ := fun h => hxu (mem_singleton.mp (hb14_eq ▸ mem_inter.mpr ⟨h, hx4⟩))
      have hx2 : x ∉ b₂ := fun h => hxu (mem_singleton.mp (hb24_eq ▸ mem_inter.mpr ⟨h, hx4⟩))
      have hxt : x ∉ t := fun h => disjoint_left.mp hd4t hx4 h
      exact mem_filter.mpr ⟨mem_univ x, by simp [partOf, hxu, hx1, hx2, hxt]⟩
    have hc_er : (b₄.erase u).card = 2 := by rw [card_erase_of_mem hub4, hb₄3]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hf2_b4 : label g b₄ = 6145 := by change encode (b₄.map g.toEmbedding) = 6145; rw [mk_u b₄ 4 hub4 hS4, map_union, hg 0, hg 4]; decide
  have hf3 : label g t = 1792 := by change encode (t.map g.toEmbedding) = 1792; rw [← hS3, hg 3]; decide
  have hf2 : label g b₄ = 6145 := hf2_b4
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 6145 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨6145, mem_image.mpr ⟨b₄, mem_filter.mpr ⟨hb₄L, by omega⟩, hf2⟩, rfl⟩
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
        by_cases h2 : a = 6145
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
            have hc2 : compatible 6145 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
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
    have hc2 : compatible 6145 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 1792 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 6145 (encode (A.map e.toEmbedding)) = true at hc2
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

end SupportCertW13_H221b

namespace SupportCertW13_H221b
open SupportCertW13_H221b.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xbca8975643210bca8975643210bca9865741320bca9857642130bca9867541320bca9867542130cba8975634120cba8975634120bca9865742310bca9857642310cba8976534210cba8976534210cba9876534210cba9876534210cba8975643120cba8975643120bca9876514320bca9876532140bca9865743210bca9857643210bca9875634210bca9875634210cba8976543210cba8976543210cb9a876543210cb9a876543210cba9875643120cba9875643120cba9867542310cba9867542310cba9865742130cba9857641320,0xbca9876521430bca9876521430bca8976541320bca8976542130bca9867521340bca9867512430bca9867531240bca9867514230bca8967523140bca8967513420bca8967532140bca8967514320bca8965723410bca8957623410bca8965732410bca8957624310bca9867532140bca9867514320bca9867524130bca9867531420bca9867542130bca9867541320bca9865734210bca9857634210bca8965743210bca8957643210bca9875631240bca9875614230bca9876541320bca9876542130bca8975634210bca8975634210,0xbca8975643120bca8975643120bca9875642310bca9875642310bca9875632140bca9875614320bc8a975634120bc98a75634120bc8a975643120bc98a75643120cb98a76532410cb8a976524310bca9875643120bca9875643120cba8976542310cba8976542310cba9867543210cba9867543210cb9a876534210cb9a876534210cba9876542310cba9876542310cba9875634120cba9875634120bca9867521430bca9867521430bca8967542130bca8967541320bca8965742310bca8957642310bca8976521430bca8976521430,0xbc89a76541230bc89a76541230bc8a967541230bc98a67541230bc8a976541230bc98a76541230bc89a76542130bc89a76541320bc8a967542130bc98a67541320bc8a976542130bc98a76541320bca8976542130bca8976541320bc9a867542130bc9a867541320bc9a876542130bc9a876541320bc8a976541320bc98a76542130bc89a76543120bc89a76543120bc8a967543120bc98a67543120bc8a976543120bc98a76543120cb9a867543210cb9a867543210bca9875642130bca9875641320bca9875641320bca9875642130,0xbc9a865742310bc9a857642310bc98a65743210bc8a957643210bc8a975621430bc98a75621430bc89a75641230bc89a75641230bc8a975641230bc98a75641230bc89a75642130bc89a75641320bc8a975642130bc98a75641320bca8975641230bca8975641230bca8975642130bca8975641320bc8a975641320bc98a75642130bc89a75643120bc89a75643120bc8a975642310bc98a75642310bc89a75643210bc89a75643210bc8a975643210bc98a75643210bc8a967521430bc98a67521430bc8a976521430bc98a76521430,0xcba9876543120cba9876543120cba8967543210cba8967543210bca9875621430bca9875621430bca9876543120bca9876543120bc8a956743120bc98a56743120bc8a965743120bc98a57643120bc98a65741320bc8a957642130bca8965741320bca8957642130bca8965743120bca8957643120bc9a865741320bc9a857642130bc98a65743120bc8a957643120bc9a865743120bc9a857643120bca9865743120bca9857643120bc8a956743210bc98a56743210bc8a965743210bc98a57643210bc98a65742310bc8a957642310,0xbc8a976543210bc98a76543210bc98a75643120bc8a975643120bc98a75643210bc8a975643210cb9a875643210cb9a875643210bc9a876521430bc9a876521430cba8976543120cba8976543120cba9875643210cba9875643210cb9a876542310cb9a876542310cb98a76542130cb8a976541320]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s6 : State := ⟨[2308,2082,1792,6145,225,31],(readVec13 [0x940490244121090448124051808a044822211088814242111084841414209104482140c20510246403101820c085402901420a08,0x224111088443021410905202881420a084a0248122090846022811206403101820a805202841300945202881420a085022809402,0x4902441210904450]),(selectMasks 0x1e8ffd73fffd6e5f0380 initialPairs)⟩
private def t6 := readTree 803 0x1282004894a80006a40006a10006a08006a4004ea528140091292844009824027822027821027824009529442004894a28009c4a4a4100244a528000724000722000721000720800720400720200724004f0504a0048975854b4466934365222577249837014031329a6b05390c427267a1b75829ca9b1c4385ab869816bcac85a80cccdd5559151d0a0899d59240502048aee6288d30c14a824f29c6d5185aa26e51e1a9c71ae628e70910003908003904003902003901003532444e66e8a8c8cc4f06914d16a402806eb6d82144c6078c9530b237945230ec96b436b3195316986544484001c82001c81001c80801a1393352267772667539725b4446832015021484b7a036b082c4739a18625bbc91853aca94b516798abaca6240800e40400c8a2667355529cb4b3226788a3b65b649017031aba525c6b8405260975c421793621b3743c849a1794a88c9a82199c8d51e916ade089510d98050084c6722c190818ad2925a1ea54e9661ed728e61e8570ec9e6090100312a81002449999abacdb9111424da22ac365b1a900d840b4365481928129e6129bd60ca458cba345d23d4a0d3b4d3954088737754ce6ce4cf107284aa03208c24f580a93141709156a782cf7242f747304a6eca264a953025408012252a200271282500244a2a31abbc91419b232a553b14900a018ce559d921d403b1013c3e48dc1a8c2a4bd32c54de0a36592d004aab28946706ca64ec88ae02410224ce8614b09608508754c2f84b6f3076d16cf934d2f935281944abc2123332999954442a0098108a344b84a52b4051b5c8d3992adbca156145abce5b1dbe4c10d3886664d48aa72eaca844700260822a578e184a0c6a4f4cf79308694330cf77349054f72f173422b2294a911199b22549bc3d58090432898e383118491b9e2142a355e4d3acb5d2cc5bd8e53c24d06ad333544a84664d26acf74e80370622419312e800d274b408cb84e690e42d6b18f59378ca9453424a4100244a5280007220007210007208007204007202006c504a00489433349765a52222398a644758013071282b50a32906cc5431943a7b678a1659bab867991a485c7b9e28888e565996221e9d08d0c0681449f2c581ca2c21e18e62b114c94d29ad16e729c528d9e565091000390800390400390200390100352e5328a886664b0ecccf10a802a042c70d813069206c930356e4b964334ae570b943566cf8852c484001c82001c81001c80801a14444222233357536789a8b95401a0613298402456029347c169ab8196758ab67b98a8a17355c29a240800e40400c8a22d99bb6111192a22b3553ca4400a81c15c53ce21501a013250e2db4bb0abc48ac9bd3d8e434c1cf120200625110a6188cce1a5e8d561f2c90c600641a94a9d02d24c24f0d518872e1eac6189ea596ddc872916da8032553277344489aa6752c6c9b588280190634381b0754c07ac45a62371b591c28769bba196292a86c5a4125208012254a0001c90001c84001c82001c81001c80801c90013b95b5a322234426764578297833459012051687ab405630a28b4c1632894a7c19ab58397c6bbc17a963ca4242000e41000e40800e40400d091113d3321a425bb351cbaaa100a028c1ad90515b032a30e4c51bddc18ca53bc52ce50ca3c6294d120400720200644cccc8889111e12612a1996728c840502c5d6a4ac0f08188e91a306ade55e32ae59e257258615d6ce8090100312472eaaaacd68886546f510e4d383402e0468d916a129008b2cca324774f1794e265379146e337490b442364852523672524b685aa7b433823601504897b190c82aa02b378c731694b4a65178c1c346aa5b99c2a426aa6c9f10d5221ce999955405410ca46182eb1b01a156cc6520a9d0b0c5ee695d89e0cc9248492528000724000722000721000720400720200724004ee52aacb9111a313a231c34bcc1a500902b8dc2dd02a1ce132854960b95c21ca3b1c18c65b3c8e5d6535008d498c52d0aaaa6666891602a0534ef734068a48186a6a84c31342cf71234ce50d2370e64928488001c84001c81001c80801a122224777333a649558836a7501a04142587702933790352194ab867b9168a9a845661c5ba63c98242000e40800e40400cc999993a22aaa24d33b2c5cab9a00b831315c1a81a606231aa5590bc4e50c13c8d4bc5c4d0dab5d4e120400720200645554c888d111e11999cda9dd940005e484c4214815312899f12d4e9af22c5e62adea24e4f22958927890100312a67092eeccc4e86ac4ab464e6ec802a069025956068d50ec40d1322856a6e42af2973959123575794049ad122211ba145a9b333dd342c39280a0290cd8d304a643a2b03b21e15abd441b94d560c1cd1de364d209482004894a50000e48000e44000e42000e41000e40800e48009dca4ba12d2b3329111d9baa241cdbe00901a89dcd362142029b03216092d5cbd3c8e1dc58c3d4e3d443252122000721000720800720400684d8cd1a6d4889ddd8e091e164c04811855e2e24dd030c0b26451a89d6d5872a0e851662eb0aa6e68908003904003902003326666a4448e848f509398d6d52640340ca8b237606500659684f2ac391430e8cb52d42f31152ec6f3c4810018922326995444ba43283656a75829b60140a135a87c02490c924b46219635ba731b67873a8bc517879ca20d11155559988992da60dd327115a840600c48e9d7010ac255eada95f2c60d26686f1ce2249e5aa0b1a9082203144803144200e444006429282204712925280007220007210007204007202006a5119095e2665c88e98dd3160a59841814e06f212c50b11584a459420de4a88de96c329ad29ee0e696e8891000390800390200390100342f4c6444888cef12ab12686e0260c2a5717895004e808a432f46ad0432d8f0c77354a32712952c484001c81001c8080199822233349587776645352426201408153672709275036a569ab12874b9a83c8cb49aa19b64a599a150013548013640800e40400d08000220991ccde144121c9b22b8548d0b2bdc304ada0429c054394b19320e13e535b8a1d949e4c0c80090c40090c10091202006849110a21cd6155990ea9d651805408dc66acac116921b01e6304a14ed2049a4eda94f285e59ee6064004d5400488220473246882220018f98c50c2760ea04ec934744d832a9728083210032b44c906f06e4cb4e56a76d06af0b944310026a900244110239973334446852428375647599ab7751801402123caab0c3290436b9b891c5a65847bc95768a615bac2c8a4250000e44000e40800e40400d50017548017542012208811e0922213bc1aaa9aa1b23cb44980a810d3cd0c03a2b03b2dc4d1924db48b959959d429e55c4b124c108801288805288400c652884009129252080122529400039100039080039040039010035282500244a377714688891112224a4b68b405103239a76a20718812708416539bca7b95a364cb5a65cb94623c9e0c99a15d5cc95599110c804c084912ae241195c2da1d1872294e6e9d4608e7260dc7265ea40233355566444436735269801502127488b39034545780651a7392b8a91286ba79b91c6aa9494244000e42000e41000e40400d0b2bc9111d42b33d9324299ba009028a1da5663901318514cc18db2bbc8da2c644db0ca453e454c1210007208007202006644444000c9f32f12098cd9ee10565e98b1594241070cc055c6acdd8922e499ea126e0210adea0c27054004652004650804690100343090864e6aa532aecc4c72ce90030042874c960a92605132ad4f46284b772cf51974ea3596f78b342a0015a90015d02004a82015a141280122549550cd098dd096160da29a404c1c9da6296c15e30ca41a2c592dcea50495a62a850c52ade726045554324626293a8375601203474281590852a029656a674c135b1a9763b198ab787b88c24100259001199000acc912921b53ac443a1bb3359ae24cbcb00a09d104e513144302c0310bd2d9a628bdcd1a2ce5e5bc25463521208012c4008cc40056654a0001c84001c82001c80801a154f76444888d268d88eb14f12602a062e5197405738058a9036ad350f50c26f6b26ad228d14649341999bcaaa91113b244b200b830a12d129829948432cdc8d433a0dcc3a653643c20be59c612100072080072020066592d8cce91edeae161709e40540a90ca244db00da695d06ca165ad2455e1f258552de08d24094000391000390800390100354003052003050803060402b82eaaa44692c6884ccd11072a960280e4e3752a10a8c04d04d15528386b672f758374706493714f344a0001c88001c84001c82001aa0014a90014c82004a82014c1346635a25752558274a9748966018032419c61b065a6a790796a934b782c75234b8138b8b9cbc59c1110015120015108014ca884009129252080122529400039100039080039040039020035282500244a0a4009128eeb6648646466aa94ccc4a0290e2c2c17934e6016b500d25298ed155062853764918b536b2e7340888c52bd000043a999ba4821419598d4a288388663185394b1c2acbdb435392dcb2c610c8066673108848452cb0aace0240e284b6e701065204c66996c30eb342af4972caf57834d56924488001c84001c82001c81001a1a5982224575764837673349017061423cacb8702630732691b8a541458a67959c48ab15369b96242000e41000e40800cc911123b5199a2ac3c1b322ba900b8209b5ae54812b5cc11c2b50d9a38cc52a3da35bd48ce4614cd0a80088a40088a10089204006848ccd1d15549a259d892268d004c08546271c2ce9410eb16cda05eca699d24a0ad9e2691a19726064000f62000fa0400960400f4282500244c13929aa1c9ca3bb29b592009838b1535ae294d82bc84d40cc311d24518a35abd458c525e3ca04a44e8866866b308ea026090ce5374300472492607742f0c8b36f4cb02d4b034ec5710482004b200222a000799522000721000720800720400685a5d6288cdd08cd1991555ca00481866b2e2418cc9940d71e8527208528a25ed1ea2e5452d1ce60908003904003902003326c67044a8aeb0e868cf2e0260c2a852f206f6494a7750384d2308aec74f4d136365374b1c482004b1002229000799528000721000720800720400684ccde55a2118889169ddd92094050184e6ca0c28ca0269e1c6e931895a4712d6b1255adc6a72ce68908003904003902003328888444666cb14f0f12ca02c042e853074920486770a356ed236d350af4f0d2b4386b851c4a0001c88001c84001c81001aa0017290017284017282007c144443963252333276975568b0190a2517b48a0439c9a4029c6132a58b5a78b681c7658176cb39820480550a00550880390900190a00491100550a0015ca502404514004e452528000724000721000720400720200724004ec4a92629e2dc8ccd19995596d0b0c058085056f1e030ec0e18996b2ae5890dea256c9e9262a471d4de28890800390200390100332000042a6cc2a6b04244ec780925570768f2ac80a40a8c81265182eb52ed02f6474230d2e781730320010310010481001c80801a1333627725528cb4364a4655801307241a45709324c0235593a9876b18bca99148a6b6a1c8b7998288009d4800f54200f640400d0a5999112a32c13bbcab11a21809040ade3a4481c38513a565d5a09ab498d35cb5438cb512c1ccc0a40040c4007b024044640000904498488999d51c5d94265ca25aed04e6225140a0059902dcb1468f14e9d169cef29d65b0c0a8894000392000390200390100354001f52001f50801f50401f83144466730e8ccceeae4aaa4802406292b830604ca146e4d36b048d523715948b30f13596966d30222003a21003a11003212003a11003a11002b14a2100244a8a002712948200489528000724000721000720800720200724004ec504a0048946876ab2ae44ccc86e69254ed6026102b4d798126cb00a6d9473429058e2e5149732f045628f50b33c1199bb3c232a31911b9280b0142a4e549c01b385b945b22d989548d33cac20e24bd0cac54806450ceaa688884666aee52026042ed370ea0c48e80a7496346b72517034af5370d033578c928484001c82001c808019954557333243779356698b8255014071629867a0576538b8c1c73ab428941b2a5a489b1a4966b39a190007988007982007a40400d0ba221199ad1b313ba99424ab4809810c0dcdd28231041ba526653c3192ac4db3e4d5c8d5c2b63cd144004ea40067408012a0806686512d4a95c8948ccdd9969a1d240500c5631b09c108c254de2d2a245b2dc5c9a562aa6307290eae7090400952001e6200333200003422884266d0e8d042d460f966b232e84b87588a06e0368a116ed4478d2506356cf193690c5017484a0001c90001c84001c80801aa0003a90003a82003a84003c146666eaeac8ae884450ceac96028050a363354068406a5707317834a8d28f0d55973930ed4567302aaab2219199a13d14b180903cb0a38ab4829b02a1644d65c3b513c5e6514450da1cdac6128000724000721000720800724004ea400b9208012a0803d05d199e0cc920e091555996e88f0048205d2f2ac29a2d80d689a465f0d52e5d070caaa72c4a715da70508003504003229281400912928240091292844009129442004894924a4100244a492a0400912666ceaaae44a888ad04e51316c68402e0624958b006840b1452828eb72d979032f4cd3759122f4d77474c3223ac199192a24b53c91aa809810b0cde4821504251a2c538cb5e5bc1933acc55b563a9945cb0222f876c64ab0e20005076c93144f649228c2a0188608b8af046d5472f04ac315970d2e6a192c325b2411a9b99c32aaabcb9180982090d564861a843bcc524b0dd6115a343c9b5a152cb45bda4c08888911115561ea4d68d59d146200680c49a1c8090122552dec4da6a2da84f25ce6ddab1a561cd7278638638425a6577795542015031241aa0c70b57968286a35948431b9a268327596a478c8c08888d998d12a1e50ee1e95554c5540601c50965b0099018915ecc66a1ab06ce1e6eb1e6120ee69d728862b264aa34759382477299852c33b501406371c86a02c70a9972579651428c4b83a8b695c514c389baa4139b3a1554cc91ab211a2ab45014a100e09384045d4baa3d2acb00da54161b0da51c3b61d9e4b45abcd1084ea4cb548b2cc6ac7112802a042e47341714c8d114d230b6495978268b2f6f862f3791720254080122488895228ccd9de691151d8e14a4c0501a49646ac08d028dcec8696619f22d0565a9a32ad1c631a2e80544727362673a9283496450130215818b09478c7a76b59651428374c69a529a38a63b9c7900dea51954c9199a0960d90c04c0855cb29829172dc15a45e6a0c9261c4c92a2e9c725a26e40494820048944444888eaaa6f726d6c74f30a310e024082a91340538840a4f362790d579432e6c6d7538cf0b94691442aaa9111199a3b4534d31448b80e02399acb02e0129934c0d23da0d3b5c650cb245bc0d4a144b0aaaa44446673512e8e6d1462ce02a082c49500b0049864b14338f6d9356f12d490f6e32c68773022222aaa9113c93b4e5c32930c80a018d1c4c024829612a5630cd9c5b89d4633d34bd15b41dacc08488a4ab253166f4c710eab02500340628d30e0960b09357643074ce6c4292eaf4476cc4f46b33425644b692a6729998aab2f38c4ec2ef0ac2032048e6f1014593886b6c375085836934f0d5366d16a62d544b5411113a4c199cddb423d22a9aa280d83b293a88195d561948c3d24db54a0e3b2cc654c20b1b61cc0a4aac93466690d2b69673446e4e0320c46a2e214af7686af16d58852d89032f5538d17507904d342444446a926b74666992a8acf6d311026f60380e245156c046a13170f67592c94ca328f8a92f4c82d516ea754133611999239bac24bae5d3412c00d0b101cc58231cb9b04589365228cad43da542ba6152ccda4d06666aaaa44510d2ecf2494c6ac32024142709318070a0ac4b56c38e936c2f5388f4c916f652947382466668b6e8c4a888acecd35711030e87802c122451592068c1666559502ae5376b0f8cb934cf6e2b953695014431199922253439b3a181a1500c2a900ce083c54b1a5a602b109a3c64badb3dad3d1434d9d4c0aaaa6666444ce96e8c50f2a64ee030142492ed40b0766e046a29592d1770334cd2979036488b5342520801226ca2ad110ccda598a49326a1494d495d00601ecc55adc298c1190c96b2c5d26185e6b22e46a1f3214a54aa02222333344468758bc8677234160180612596703274b39c432a91cb685b86c5a7a85c991a45439a15554cccc88991e51a9ee6d4ca200582315061c095ce4ca88d6d2b059e5c652e9b1a11c4a692a2683662b227444759983c877b655551c43baa8a0170316258ba06a9027c4926a7483cbcb15363a7b98915c84924b01288400912923337a5b2a457527846a988255911cb640170613218a3035a058b9858a76b49249a76b2c4c63cb179469ca8228016e08816a81002541016909a2292ab131d4c3bac39ca280a018b10c4b025c02ddb4d558939c24b952b1c5a53d164bae490000650a2224c6aa0563182648ef0f2954462a08cee137322acd8690557084d94e701756a630cf6b3c502004c1202cc1102ac82004c1202c41102bb10002173214179333b724446653a718806544063c74435c218ba9a21b5798920a13529b80992209015942015941015609003942003941003989111aaab2224d43c5b4a2a80a01b918cd3012b42a0241509a4dbab41cd3d8b4e0d43dbd9c810440a9408012a080a90440a7208012a080a6c4ccd52a988a55920ddd5926004c14490a1dc0e5ee8c0aeaad8609506922d5a6ce5c5a1e6b2485108012252486ecb9044516a68a8d2f74c00cb72f20282e64413318f407978474ead1893742b6c6e836b2910cb55854c450029410828d02004a82028a1344368a222674365757450140632219ba04a80a772c95a3816948913576a798b59b4c528e0444c9a00030f20c9d9700c91d95e52298ee8515c86426407190e1ee95688d19eed8a16a12c1c0a70a0400982105082104e904009821021821013634ed478b5128e8acb6b26c802a0f04648300c8a18d6ac742f139350c2e683344e6b35046920410827a84027a82027410805a84005a82005b1333594a22247a8759638701804722471b03a50a3329a1a54b9685918b694568b861c6328e11200c5108039110018ca492488c892990e29112ae55dd67181d1581c06854e0964e03091e81e2ca5d295af04d6a5871ade6db260ec929889004d50804c50804a3200008e6424e2f68d2422f210a34c6046ca99603103056148ad2e82d274af34c926a49525724448025a84025a820251933335554446992865787253015061327a948039c5a048b1a7b9682b615a78269c1a74b243922088125420125410124c9a22333129492d341bba122a009018b98dc35024bb10154c28da1e3cd3412bc9ad46542ba5ca0c64c890a6b4b0a4f1344c0eee071202a286c48f360ca800aec39671524269734c5197391356758f3c411023893444756ba5322247935729495128c01b031a369cc0942782b78571a3c46ab85c7596b8a159862649e142012142011c8c42c4d4dbdd54baacb1a923532400a854118b6420455cb85a939b1265b8cb23d4ab190ba9d91a4d1044062a10062a080626508cd1a1c9a1ddcd1156ae40115805c5600c8265a8dd6de1d30590ea0ac4a9b2558a72a32e694e6884400944402944200632944200489492904009129111131b21a1bb2cdd9c63c24a92088809838928ce30593635425adc2d39e4d61bc24b3c4d4c2dd25215204288426000376b16f8066042d2d944d2a72a80927900876850eb434e2c508b04f4eca150e032c491122229ab3329b9c2c93950d80a83091a64302131a5ad3dd0c4e10d1cbc2dbdd445d4abb1a4c0a1008ca0808a448888d98d55ea5a14d69e9249404c1d8905e602ca95aa970a44dd22daa0d1e46f22d0c66292e5889002ba0400950402b328a884ec4666aeccc6454f0a880240e28a3536c08e4d206caf057479314328af78551712714d2c4b3c499a1212391acbe25120dc332b00c83b4118d30311e024de5c9c2bd38daca512dbc540a5ae52d008d99095c968c8891115d1a65a1609c40501b22ce2f241895e691e4ac4db04d6a1f2c661eb16d0e58a8064002fa0400950402b324444eac87308ad6e68e6b002e2ac484774d25001120a28c76f4307528b78b4ed6f313518284018282017912222568333475349666a872311860170592451b80a25663a3629854abc71a97b871cbb43c979a49c24100254100a489999bb22b5911142222de451aa89200d0489cb896401922105a1b650dcbc5c33cae5433e6532cab4f088800a89000a88400a65442004894929040091290d115a948895d61198da72ed084454058294dc6722c115ac809aeb161ca4e61928f1ceade262471e9290222243345664463a38695241a016071253a97082433b62b54187a98b17a9659bc578894b75c96224011142011141010cc91139c42a223329a19b4ab9009810ba0db404931c15243cc0d321add4ae33cdd29bcdc615491120085408012a0808464408841c40e1ad1ccdd90889652a008c59632894dd54d09f04261ae6c1c592a521925ee0ee4834443a82226579433978b5519348b0170a126256b049c4023bab3486971ca8657998c7567138ba59e08d128d88d9dd5d2aa2696d0445a58c06814a09c5d82d1ea926ad8a4e15150cae72218d5ee05b16f28050802e50400f224cccb368674aaa90466ce4650ac02e12868302c18ca791670b30b4f6c972e8555632e4f6515373421400aa1100721200321400922200aa14002b14924911115b1a41a2b365999ab42963e2b00d83a126498c013185bc5150be2a4b40bcab49c3d5aa0d4c54e511180083140080a1007ea10078848948d110ddd6610cd55d004c1449866a018aced15e09cd21a6c6a5e098d66aa1ae5ed1a388c003e8a003d50803d50403c4252448b0aeea712a886ce60260d2448350c04e80aef35436c6a90f2366d950b674312d651c40901dc0901d28401d28201d21000067225525371211b358495ab74289804605112b5143a17826c97638aab93863975c069020480884aa3a441419b33922bad3b2b0a400b830991b4d0230459e4612a3d4dd58e4ac12ba4c8dd165494c1024072248888ccd611154e6d18d4051419804dd869ca6d81c960f2c2b06552e12a25b21325ead468d18ae6850801f50401f220000a2e466ee26c4cc7810e4892742a183288b60ecd086c14b257042b1476f0345446f18d652c40901c40901ba8401ba8201bc0900aa8400aa8200ab90000126713b17169239b6452ab147845c6901407b380a713529662538a56978292a38078e111001d10801d08801909001d08801d0880158a51080122524a4100244911121b322d23ad49a4bbcb293088b80a838918cdc60139833dc14c2535ae531cda42d645a41cad3b5520a1006ca0806a448898d554d1e59d4d91d1649404c086185e6100a681512e66cdd61a9a9cee212ea84eda6d4a508c00348a0033a0400950403342a4aa846684f1526708ccd2a0260e4b0334ec0b4606cd6b62854f12924630f429730934ed7240819883a0866643a2aa9c30823dcb4e5521a932dd9b43a923510b82599c810bd448d14a03c642dce064aa90d2906489926ccaaa2228d2e030056a642ec12a8d974b749126f95912846ec2f592f51756f3c282003a84003912222444433a95689767382419301805a275a730c254c4934b691b7a58189b6a618bb971635c29824100254100788911131b3229a3ad31cc3d29338c00a83d91a64c0313cd342314e3d89ad0c1a653ac4e258acd634d0940a0048949422004c12019411019410819412004a94a2100244a51400642525208012254162199d4262aa942b52a22040d5300ab9084d31b985a301aa65c0954b8b94dc531625bc4b5ae1d94d114080132080652040652020648519121cdd5a0ccc889910058144c8a9410dd08e46ae59d622d85165ed5a62a46de2a6a23090203290103222d0cd496914eaaf2af268c0202a443666104168c134ad702ea84738ed098f3156ea33472d52448081909bbbb4356667358958943601901b221a7467c0b3b08076a81953242c958a43c2755a194c8ca9410e64ac9554d1de61ca0e64122004c55018a16d429480a186129f18dc6da68d1aacf1f212de6a602598444526633358966021ca6091bb018721433ab460604367b29a5c819528ab7c987a558c497ba2a00e924c888ccd114a72d6f06044ddddc0499a81405ecd31ec9170ea09a5ae0566b252da1526328ae4e808abb462b444333ac634707718096901b551232798404b902375c8ba2647a15c66ca958a17c639c89e0e514dda4ccc9551ae89d2aa10d444405c1218a6870d416ed97194e521ca2e52989cae9f245ea320e8044803144200e44400632aa2ca719998aa921514cf155da20dc0100645080c96029a59ef28c6ea51f0866e314e12e5def148d15a9050803150403122488266022204e68a286542b0d97246b6130e3294a6508e40c6a20ec994d5360ed44e08f1c422004a22014a21003194a2100244a4a8a4668a924ae64472ecd54f5210b202628ac05568c84a006ed83306f64f48b319779502c6f7195140222999bac191465c2b4b4303a980d0a3b012304a049930c53e5cac0bacd5e5c355a9c13921ca086d0f2f766a8b2d094f0e34d320284420a4613560cf6ac70f7294b0e2c469388d62718b50b28284018282017915695449a956b78b3a24a9360150314227b309b7a8469a7518432918a6b876a1956783248e24100254100a48a22199c34cd15abaca918c2200d03a19134a5c9a581dc3d8d2c34a8c353c93e5328e432e48088800a89000a88400a654420048948e291118e11555a96e488062a546e4051cc4089a4de031011485e6ad8e2da0f2a5f28addad171722780159a51046102624b7b6b210373a8809245b37077a2c85913a646310298b9548a6369b451921e1444552a151d9e6aee9a150c0dc2a1884b242066c5ecdd71aa29610dc9994e924c9250564850802e50400f226664455094ceaa52c4306602c0824ea9261447564f0f0372a8d4a30d3508cead87292f1821400aa1100721200321400922200aa14002b1444236233395ba8b69341116686a555019742052065c343466507a89b2c3c9b1788bc9a7b2a987a4ca2111001d10801d08801909001d08801d0880158a84aa8378584976922243b6468311a55501905162261508aba27cb3b1ac794ca496b73953c7cb943528a424100254100788b32b21bbbba1aac921b44380982b4110c283aa353b455894e1a5d48e211adc6549ddd3c609310013895024050252504405025414013c12013c11013c10813a1492524004f14005112005111005110805110205114004ee52a020281292a200271288884666b2a74e4cf0c6cc50b5402c042af936a094c1468a6b1592c2e65637851250d72f42f3175694412a3458088db92a800209351c8624354a39bb0818089ab4e45215b95cac5603a315bcac10c5cb0ccac488e6470cb128e8472b8028050274ec12c69408b2992e30b456536e742b24cf8f4317175305c211156502088b811a00040b48b1ba9815bb0d1b41082e38a4c12dc3cda54c029a54c2a3a9d4c0b14844724cc92e6a4f28aa6c02a09023774610ce0c52a4eb8ceb0248692d795887718f356d57301a213d4bc1ab42c229c394cb300a81890b4a05233b0544e4233da8d194dbac1d1e2cd955925be4d112005111005110805110205084d55666e8908d11da158d9a2d5d9dc4806c26851f2481519670096311ac4dea92e08e2da4f0c609ea2969888802888402888102832466648884cc94cb2b10ef2d16ae58b0c60320e428b46106cee08b4d0265788d392b71562f53950433778754442014440814114a48009c49141222232abde192b14b5459253d500e01b8ad4c0295a5822d4aa5c0cb9b1be4b43411ce0de4339d152044446c670894a8cf08ee6e92340260ac2a4f6c047746e0924f1528d2d50a7836b0f750292b933019999111233ca34542ada41934880a04b0bacc6019283941d12a4d36535bcc43d22dd8bd3229ccd11020502524a48009c4a5333264659442735566493a83292101c02715b886a32b7065a0968ab59c437ac8b14b89a4c719b7a2a225109dc958ec8d54d95919c0541084c611e909681d501629ac8c661ea3260eae59db2ee6240888322224449546794763641630120913b8670b8a20265428a51679b3975a9a753b73154a5ba98155168888dd0a8d2621d2cd4a50404c25869a602d6a1c096ecade88590de4e211f257061cd9ad668555522224447398784a4352481019061ab6870253970256a425b978a36c383a769bc1b4a834298155548888ccd0dd9e625a548c64058106522600969ec094f0c96ac5e5219aea1d929e860d92ca6066665444333492587497859bb647277a3aa9018052117bac06233a4b6036b2914c7585ca892ba958c87bc9c4b01120049120039120018ca489888446662165e598daa29dc8cccc5910411c16494e92c40acf04c8259ed2b206951a2f21d6ea1e6b1af16b0884028881028226666888a5174552b0cc4b062c280300c2e4e3681276c0987269432eb2570b56d4af0af34518c934440814093333747658558a647745900115790142261280b36935b3705a873864179ca9594a2cbba8c469ba9c20880b449999aaa9114a1454bbbcdd190caa80b820b244c2d81939ad10161ab4dd460a44d355a43b8b5a1ace089005288805288400c652492344435536628677a52c6489474611189901c0213219957048ba5790657b53a4268a2c98b7bac38ca6ba43aa22200b22100ac8922212a91baacc41c1a43a32000c0c9399534be201dab028453096254d89c5d33d4e45b3c9acb0088602204571245831792640c6aeead950c122cae496e24b44a882191473136f46e70366c1290853c4a221bba94119a2a31441cb33309a280c04a893b5c8521c03c5ab53ca091dd952c9c53e0d2e5b63a5008b10d64666846aea4e795106a4012034292c96e00d714e770187702ca92e2a5395458d24ea753893c2222199aaa93d35b192d2ca2b8c44400983c09351404a3981a3e29a5e3b0954cdc134e548d2b5c2dd004ccc5864a86aa88d26932ca085015402cef056323412ca818938900ea43870c7174eb52e6771578540222002a24002a21002994928c0028890028888028884028424888466510eb4f28d0d14a6a8e4ee0301242cec737895007081096b64e334752ad78356b2c2586b8f44448014444014442014190333011022cbc68742b36208695ca87041943239316bb279ab0538217854a656ba8452067149622200a22100a0880000910b2bdb4dc63ae4a80c2a21e5118bdca2540313102341289b3cd1c2cd3b2d8c49a8e3904d11080502400008884473058e4e4a1805d9115caa1ef0e151583084816c48291eda69e4e1a58e128c52a60668338a2556675224647562a96982b1101a0539349c1073260567b6c878b4c52a1b82c8a497a81c4399e10a005d0a00390a001912005d11005d0900158a4a48009e2800a22100a22040a228009d4911132332bc521acd2b29c3b134c880a818ba4c653814285349294dd0e49da31c61bd5ac40a5e39b25111080511020504400005108cca4da1ae05d821891686909f0e551580ec114c14c4921ee18649dae6068865edf026081201b128888444466f1530b194668432ccc0260cb6af4ec04879804867855122f6cb536312f512374aa493840900b89555533334448a78b847a6c53a760014179228a09635a20c37543019cb4ab8c769178b266b942539c111001d10801d08801909001d08801d0880158a494500138938842c2697377449b32c8556482111545a01c0216315596087b0724578a7a9b638cbc2a34bc9aa69c4ba27ac088950ccd18ed9eaa4dd160925622004c0a51da62028ad00c9a6a99054dec6add605722d58671f0a78466645552bc223395832b865a87370120ac449a97b06250653a25614ac8717892318a7c81b393649e10889155518ccc99ed58aa4950666240582129cea66c08dc0d5a1ae61d3054a9e2f206b305299cd6e8029942333265554669384538901150801a7712421b8c09560836a5906c2a374b768b5a8ba7a149c39a0140901409494110140949421014094924946001445001444801444401444201444081431328a458665225433997664aa7177701c0251b78207a69926693a591a837432cb45489cabbc514367ba222800a22400a22200a22100a22040a14932b2224aa41219c5caa80cc400ab93099c3035384821a8b94d5c36493d455e293dd20e2e5a4b1120051110051108051102050866cee5611115548a31af2d9987100540e6109a5c2d15414aab25c60eceb09d0618e9e1c5aa48d268888028884028881028328e6eb4b64468a6f4b4c52e22c24a027083200352ce156aeaf0e86d784956a4cd2875196c71258938442014440814115a53646244237237356b502224800171586992c605478a0069b1c284734ca581739bab87a36b529c22040a04a455a33822287b9478549576b13346018053a22b30952bac473466b4817599c6b98167a1abc89c5a9e09990dd4951d88e1a11cd0058490c16282594c92e5ec05ce6095ae2915ceae1daa669e284f149798aab12e89278b7492f2d967402a10ec4538168b372a6a8d46f024d631468f0c34642ed46494012221b19321a11bbad01d300a4130a8bd03a319184985c48a29362b4c5d5acc3d4c4ae4610f192926d56aaa90a866ccccf10600a8032442864d01700cf7152a6f832d762b44f972f482a699358f482c5547b3477799364b69268a8879ab55110160a82328b1058707c3b92a5c6b384496ba7154cc619422caa62155111d1eed56ae71a1206a5c0540c5898ae4150ead41160ee068a5869ecca4e1de258c9248357266b46597c3587b446111aaa4b9990170523421a90786c9b06c45c2b83678a752b394a5881a3b2ca41120049120039120018ca4434bac535a987677b39a16862144915502301265764510457c40c89ab2c63c8b91ab9a387a293867b8a62656909cd0a1d60e169940d581806064a9890d9ee481e4096c52dce871611a5e128e328ee72504480294440294420063292234457729a7a33237955444919980887001362810298a5b497750734ca1b92656ab3c8b5c6bca16384ca611d890e4ccdd155e696170e00100645d0809b01608e5cea560526a0ace9e5aa1ac6116dad8a50455377722294884397b07a105550186613232c5075284747806ca1b493896a9a6c91ba38b759609e662210d91d0c9d6a65599a01005c550808da56e601daa026c69148dc4e9f2eceb11b231625844400544800544200532922a77333c634495858acab4369900b540181427029074b73843c39bb16ca25718c562ac56b85a69b29a222200a22100a088088934011b3d582b0c0cd49a4e201ca93cc2389b3435ac1d08590512e1b43902bacc58d481108050244446030001e9ed1a0071dc14a608d5ad0dd49c41861a10525d5aa8e5142520ead65e18ea407747365296498553b8433427270190463251a70c763c7b6a96a14c5b89b828b9a35c1288b49410a005d0a00390a001912005d11005d0900158c4954ab5d24219a1aaaa032304cc9ac380d8c313934c02931d22e180c3ce5e4a39d22c5e38de3d11a952088800e88400e84400c84800e84400e84400ac524912b44ca222ad9939b51c22888a5bb00c0289210b484aa662d4d5bdd1c1361da3c31c33d3e1c164acf113046acceaaa650c6b422b4e02c882404036b0c6b4c0f2f6258869306eaf29704ed539132012aa3b919a42a14229808882280c330c9938d03a9ce3d81dd22934361c155c355c2d24cbdc904acd344668ae889646ce27300280a2c64b7210c694b996d5224cef50b6698f102f52514f202a3b9994d21ab91a4b3ab44440098243110d4583c981d9bacda8d1234a3c0e3535ae54c5bc909948b872a70a656d3148f0d7402a16e844736c0936118af158e624d230af2cc3482b0e649242814026812028229422013412013c11013c10813c12013411014314a2100984a528004d24004d22004d21004d20404d20204d24004f14005112005111005110805110205114004fa6526214c8908cd59a1cd09a1c0481145da72c24a82a0d94dac6e152529d8b1c6924ab204d6de66089002888802888402888102842a6c5325444468b28889360eeee403506ac2cf72e048138b4198750f2656b5036870d1942ca8e53444401444201444081419332992889553437666685746474530180912524b0a3566093b871c498ac1a75b7a6b4ca21c87ba39e22040a04a2a70004cb5422287b745020bb9516619c336a58b63025118025a1707c9b4846754a983c984a76602a022040a849122a9b32ad9bb214392b00b814c09a55d12b482b4034ac5d491cba559bc0bd5a1c164509108e0dd955489e59d92a0915568c8cc05810e0454e0115c2cca71eaee529a26f1a89e866189ef25168834492236763848864274a1310c5532009b2b418a728116425a6739634a57c5b8769c8b98e21100991100a5108018ca4445366ab94688682b5399461155557977018071322157304b698ca0689c1ba43bac85297caab6293724a8218a1d554cd11e15dac8d110c1c0545908ca12a6c8c2412ed4085f15a9a25e8da2a5e7165aa5044400544800544200532754cd24ca97158444a908eeaf35324c220300a6e86f23614852c54054d970ca6b08792838b1782f16734c222003a21003a11003212003a11003a11002b14a2100984a8a00271295589108888ce550cddd66810a80ec05621905e6c41d48d810dcf031a52160aa6db062aadd5a5e8a78444735622469333422564390120895171c8504230a38223b6a57499a18768ba65a69bc78e1112228cccd5490a9a5e564c440601459c92442d0d4214d22a249ad46ea5da5eee89a1c9ce48344789b5553334a2696606538701a1876224689045804735b031467b9c32589baba7c2952b940d11554e1a88ca549226d14c1dc064629189a1c3118a814a0172e0d5244ee59e71cdeae4ade50 []
private def s5 : State := ⟨[2082,1792,6145,225,31],(readVec13 [0x8814242111084841414209104482140c20510246403101820c086022a01480a105042811300940488242120889044422110a0848,0x11206403101840c105402901440a104c0250124a405102841410a0450128052809204882421208902480a3011408904442211104,0x4902441210904450224111088443021410905202881420a084a02481220908460228]),(selectMasks 0x1ecffd73fffdfe5f0380 initialPairs)⟩
private def t5 := readTree 365 0x85000284400084800284801284404aa5242004a41000914c40002a40006a10006c04002a04006a40002940008910008a040029040089400036540a004c09000914a0a00060880060900060840060900260880958a5108013104002452a20001920003910003908003a020019020039010039200018a00048900048880049020018820048810048a0001f282500242480048a415000814800814400814200813000822400212400815000214400214800214200214801214404ba48a00048880048900048840044a000c49000c48800c48400c46000c84800444800c4a0004488004490004484007cc0a100112e24e666cc4b4725530eeb6086023128d4e18e76e076ace629712a558a944312d459165528caa2d3822c59abd11119bb24aa2a340810190b559e64d8d589b4128bc514a65852a3b44a03cdc532e43ce2cf066462e8830f32245108cc8d4f20a8046d2a7799072c608541572a290f7956ac28f02e596cf82b5374548448002444002442002441002440802295280007220007210007208007204007202006c504a0048490129123224464778a1113237a6463780520315189a4021bc430742b59ac68198c253a6ab85796c6bc987ab4a428ccd5555a48888d224d121004c209e09d956cc9016c256458ee9f05f12a1aea505a2c659e9ea66891000390800390400390200390100352642c642a001736f986f720aa4917528ae8394c00b6c08b2470cf42264d17350a2652ce70438f2073c444002481000c41002440802215440003240007210007404003204007202007240002e531a1aaaabc41611225d1e333cdc39809821094c2a8195862a1c2d4b98b45b0de3d14e3a0d4db3cd64353a55066e6aaa84c5252e86f0cd480240a6516a316064a14b931528e2d178e2974c438e6912c957994f34484001c82001c81001c80801a16646ab99cc89a78b572252785c30150a4237190b6c2096c684ab197373b58a4962175438153b8c243a222040104a9040091294a0001c90001c88001c84001c82001c80801c90013b9412801225d6152d119a4d0d948895dc9260dc0500c4caa582d4e70109c99eac5d4aa326ac710e16ae1a605af2b216a0333379556454742228679a480140215baa162034a0352b8c3c87549a67c8b6994786a6197b82c39c244000e42000e41000e40400d09a2232b33aba94aa319d3c43cda0830128c8de5c22b23443b0855a11e4e4abd11d841c951d43e495251121000720800720200664d0cd4899ddc999d4e5c9610d194c80580852245f00da82cb11e66861896eb12d64e12a6e3159ee2aeb29890100312e6664888aaa92c6ee7090a58ace68ae02c042550a760730168f98b5322e7484d22f4d78d6551162ad3397542904009902001229510000c90001c88001c84001d01000c81001c90000b9412801212400245054000851000852000852004851012a95a8c7a82333222344436661031454089216c24c12462367089ab57c95a0c7b8ac87095b63b9b589c0cdcc9a3045088519d22228144090e9569c30cae409cc619db12606f2d25699d91ee6ac5a24ca6025554374263438a2225667930120314a991cb05370542b7c5c72a869b8b14ac366a7c98b7868b59c244000e42000e41000e40800d0a28225965a4375496bb3348276250140713c12a0b29305b94b5bca1874676852a9ca93c7468b86a7a9a21ddde4eeee50868c84c840015ae225428d9ed41d315c18648e2921184aa4cc928662c592c81e58908003a0200190200332674652450cef0ccaa6ae4a88704a640301228a98d606d20e4a8d556338ed0f52251972356a86f7591857502a040091290928d554c998da921dd4dc92d62114064104a1d5b2d1a58160819e2f0c562a684a70d2cc6de6a6e9ef2aa03c76a2769594882334452569a01205164ba8a0894039852b81ab634776159c2397a2b867bc5c79a18d58d58f132666ae221dd2954054218849e42e7230225d1ed4d1944aeb18d2884edd2546890ca6884400944402982100133280007220007210007208007202007180009120009110009108009102008980052940053108012908052904053e520a40090940290920290940094283040a448888da9e2d00005553d9992482113b0c5d2a0836050a41832d949c39bacc135cd63c344b2b992e4e0150008148008142008130008128008124008c488951d50dd504168998408dd0c4aea44aa1852d40de26191424ddcd162c1e2da6210092029128524b10ee6666ce84b0cea02a0c494712656046d90d40f6368514b334c2ae82b7319682f39533025355822472344a5765b6a340120362a69b580c54702a9b46718cb239891563477c19197a8bb8c9a08ccd19156dd4c8e09004c0959e69061580d661882e1d90c4aa45d6f1269225e85a1eae304440054480054420053328000722000721000720800720400718000912000911000910800910400898000a94000a90800a91000a90400be504a00284c00284900284a004849012a9446448974222c8c650ee90740a4062f0b963204d9490c02e4cb43167356a527907368b4ed348ed2f3c05400205200205100204c00204a002049002312225435439b6108a6251047723129b916b821635084a70543978a54360879786538408d99121e44450c88d88e19c150085295eec67186010981e1630e8a6e2a594df0e615eae7106a6684440074420074220064240074220074220056328000724000721000720800720200718000914000911000910800910200898000e94000e90800e90400e91000fe504a0048941420b82505200205100205080204c00204a002062004852013851013850813852004d11480031440031420031410031280031240031220031210031180031140030c80040c40040c20040c10040a8004f3028809c28409c89a212c53b9aa923ba3180a81914b0c324022b84dbbe2d12a59b49d0b4c0c5cb1a54896654490a8ab6446850d48e86ae7202604ed12384980a460a48cb4d1722f872c8f715834d1268356f6b2c2ca594112bbc3a2a9cb3323980b821931d58d1023b0312cbe40ace1a5260b4c4d45e3ad8c51e12ce0910008908008904008652a0001a84001a82001a81001a1502801302404a452824009822025229422004c21012914a2100262080948a49482004c8101291494a0001c90001c88001c84001c82001c81001c80801b9412801212404a4519b1c3ae13cbe11221a331bac00c029250d9c819402a64b2548adbc110be52cc3e318a55de44d35cb5110f0524466c84a8ca684a2040e2d49126371584d26380ca8f374a1248f5094cb26f778716eb284199aaaab511111a449a24a00a041394b39a819202ddd28db1d43cb8da44b64d20b460cb3d3d2cd1240007220007210007208007204007202006c504a0048490129175264444333875a665758801602398a4206804b436b5b98172ab912a578a1256b977c193ab3498119109d5ccda20e51d6005c15088644c1281e20eea0945da64992d6b2d95ce5a8e62e29a389100039080039040039020039010035244452cf666aaa6af0c8890f2a402a0869904d204a9606c579234d0e36d12f59135626ea63315895740484001c82001c81001c80801a14904a004849012916466533329834578b27345a103051617a28961a93cc7a028b354529b846a748295ab0b7c24a969a08889d25a20cccd51591640541089cea60208e6e5626dc592b2985ed5250729a056e9dae0e48b629333525576a48763444016125047c9a503043419a728b6a1827965c829b6a779ba3853c940c856edc000146a8c852a15a5587090201d9412ae84a124d72529e084ecde54610e6de0b0ee5090100312e44528aa6968690f0cae7924b0546740320ec35849004960b196d0a3384f74d09226ea8d94736352d9175542a04009a02025226866caeb110444948a6cf2b0f2c64402a086e5729806510a8107434d8f72b6e832d5923578aec2557317501aabd45a312349ab9993bab300a812094e5c02d383ccdbb240b4992e1d4095a09d22c364c65c4c09482004c81012914a48000e44000e42000e41000e40800e40400d8a09400909202522c8970f1022244448ad48ac6080e5126f0284714427760c8af35974ad2f018acf572d728a2433302aaaa1bc319b1991114200983a948cb8829db9012cd340ba5e41cbb52265d43345d24d62481220007210007208007204007202006a4c850c85c001dae0709a0e54aa924196412e5c09aa0c49ed14cb05aa11855ea0c5cd61a102489080039040039020039010034244448888666ed0cb2a6d12802e0a464d0804c08a6f8334cf16b43316f956e390d3146336b692c4808018949693333222782745668a8324101a0425987c09a035c238b9471ca57514c8ba164bc76a17285b39c0cccd111088a2a59de2ae56e89d8404c18916a500cb11c08dec5e295a671a86e162865b16e31e5722804a4100264080948a5280007240007210007208007204007202006c4cdcd4966a90948a10d258d15e0050158a2ec680ca41529d9c66d231e31854ae690f1ee067219da8e8092000390800390400390200390100352aaaa4444666e914ed12e96024086a71360a404a648c2f13756352f08c2ed149372e396c98d28484001c82001c81001c80801a15727688844433337655964201602734c3ab0238848816b2597a5129cb67b91c6a55b914cacb96240400c491111a99a2229cbb4ac31c211ca80a03138cc58395261a2140d2db3e5cab09d42bd45cd0cadc364cf04444aa6a886c72cf4ceae7344a326034125092d80856b8b485662cf134d74e2718f063728b0d56f0944252080122525280007240007220007210007208007202006c504a004894449676628336223588c577650180421ab9ab042806463ca5123b7a9231596785c7a9b79135b5b49e25d95331218e1215a99dce80540cad487243262a11929e9a144ec8d1c6e61a90e456e49cc925092000391000390800390400390100352e4aa96886664b2ecccf0ca802a046274c80b208f66c930356e4ae36b059391752f122d759052c488001c84001c82001c80801a1000032751117362c86b38b50945a3041649c1079991072635ba8ca72453688765a275218b8b298242000e41000e40400cc9999ad33a9112aa9222234c3c300a83189c4bd01ad8321438a9624de5d0bb44c5cbe510c54ba314e120200624cccd1559088910a1d6de55a0d49005c28c5b23280d1416248e205099e5506e69e5e9b2ed84a1ea52802222666643484937a8c5b5c9a294a301607481912702465670462c5a87b39b93c158ab793a58cab5b3a41482004c8101291494a0001c90001c88001c84001c82001c81001b123287444191a1713633427936bba0520615ba894021c043312b65ca8974ac9573689b57a68c8cb26b4a4248000e44000e42000e41000e40800d4990b990a0003dc03335c20b9ac8d4312b2983dd202032c49a0d391a14bc5d4b891a45c8b64604c12200072100072080072040068511119e60948ccce159496269004c1d04b2ae410d4c090ea586df21a06a49d5c65aa2f22596dda68908003904003902003320000642c6431272aaab0852d60d4eb500290857412b2cab85662ed92784e836cf22c4716f7892073c22224919b9311b2bd2994be45a1b0900b84a2ce5e4023381dd3260c4a9933d891cabc128d45c0dd5435210440af2080129080ae9040af04801d10801290401c90801d05490001c88001c84001c82001c80801a943788876664362252975a5534b0151802a28a69065382c6027159a4b31cb7439a39574b47c9bacb8a0244000e42000e41000e40400d0999c92bb2243c329a34bab80b8119250d401c5d821badc90a530c93b542b2cd645b8cab4594a104202720801290802690402704200c91000c90800c90400d05490001c88001c84001c82001c81001a95c567a7643337894c292466788014052818563053607cab289a61b48721c95ab4b93417ac2a939baa0244000e42000e41000e40800d09da33a29114432aad4b3c980a82111c4bd81c2a8129a5b0e54bd18a4dbb3d248b5c65c55124a110801290805290405308801288805288400cc5290400948402b48202b328a219111dde969cd60d88a64e1921c4c5006415d87306d022a5201e695acf0a62acd47098d492f0a5cdaaad6b854002b90800390400390100342ccc84486a7064b46f14ea88e02604cad356580c544e68ea3931570ea63792308f354826b0f3730488001c84001c82001c80801b20015c82004a42015a41015c126662554333493687585477016023459aab0635603568c2197a42918a4cb1892bacb718972896250000e42000e41000e40400d5000a64100254100a54080a609aba12a32c411139ca221b4d00b81c3155ab5839661b20d1429bcc4ad8b53a8d5cc620bd4ce24c090800a91000a90400a88800a89000a88400ac5290400948400f48200f3294a0001c88001c84001c82001c81001a9412801212404a4522a232d4111199323aa3cb408201948bc4d58a14d0e158bdc29e35052a3b44a84be45b5e2b9d5cd0444666888cf0cf0cea03012486cf86a1848726856f72c34b02d0f2b752350d78a34b691812a2119929b3b424521cc00a01abb0c2cd05a349c4bd339589ce10aa3d5c5948bd5614315c9122000721000720800720400685895a09d11218d56a9e20cd805a48150e86cc21cc114e704aae1ea4985ee06d68b25b2d26dd65864000f908003904003902003428c884446c6e6ab136f504a920280e7451397208b448683750cf8b8ad226f0d4e319722c56b5930488001c84001c82001c81001aa0007c82004a42007a41007c13222565747c549b63253a4601908247b1870295b072b643c189a3b958a641ac39486a1368a596250000e42000e41000e40800d5000154100154200154080160aa3529399994912323aac3b380a821c940e418593921a8dabcc535e250cb454b8db4665ad49a4c090800e90400e91000e88800e88400e84400c84800e84400e84400b25482004a4100f24200f193433855684626842a4735777a6371116401c05321a5180936775493b9287a5bcb8429ac64ba1c9ac82b6294ae248000e42000e41000e40400d5000364100254080354100360aaaaa1b4399a199113b4dc009812a148c502983152e54bb0c25db9cb254458d3c8c5a33963ca0a10006a08006a040066540a004c09012914a11002610809608817a08417a0900260880958a510801310404a4528c005e89005e90400990202588205e88105e629502004d010129158364494222375866678a97546aa0150362ab4206ac4892641a597b38391ab875789c135bb719c2cb3a40955ddd0e18a519662d90d4050480daf28170dee029c5aa24950865a128e0add16e25ab31ca50b8a22958377775436666543018120947cb20662796071cb8a435318b95a454928ab3ac35c6296224017a41002640809620817a2041794a4a8100268080948990b990a0002aaaa09959a04b55405ab294ca2b8248e1bb5411a10dc3d590c3a51e3b085c024b0f32aaa87254e86a86a02624104d4136b8e0d102f346c83704ec86f5690a96ed4657310393c14c21b3332a1aa1809893832d5ba034b3814c55a1ab894c1da0a4c1529e4c559545066664444888ad0ad290e320380e92472c640846c30f578b70f42b2d4a312cf6b4308ca8f20482004c81012c4102f44082f2148d1988a48d251511e096e9e08d2006814e5a1c418ac928a70ee159dd9146ea1464f29ef06a5e15927833422275444746a39666014023581820326249b5a7c1986bc51789a9147ba53857a69a8c21d648888ccd59d928e69d4406c11c88e982688e506165af215ec5259a5462d1f0694d92324888105e12a4100244a4950200489555533332224c789678769a5320160452487ac56034b25371abc869981674ba961ba8198ba24329c19dd554d09e18dd1160d40504a418a2b1ec16e02685d89268e9d4f186608d0eda29294a3095a22a48754446367b743013056251b9457024b86aca351984ac619b73178392a863c728e155548888cce9d998e2e8c6180481261169f14880c95ec52272a461f12aea45e1ada44dd0de5055552222333a4867b3865218801b0452478705932932691a74b891a4cb76c61a89a9b13643a960ed2cd65e291a1dad66306e60f00940d068b09ad4269e2f11cdae86629a54590de14594a1c50e60520801320404a452540801340404a44d0cd91de21488a10eaddade8de005008d46e988e29c82125645ee9b3050de55a61451aea6f20a56788792554398b6435a22695019123046aa5c205c807b35896a241b7896431b8475963ab278e15554cccc889d2659ee2949a4404c18a9225f14cc08eab186611dc6921af2e059d3262c9d09658222233334447a94897596231110140723a8190245364396abc875657a9c8bba8c759661b452b98192918888dcd0ce19e20b100819c051540aac20d2208e4e2d69a45d086ddb25686995d05ee668e6888400948402948202984400944402944200662a8ab48c6670a6996d716d540028d2f326a036513440f386b740a774f828d3050c8a24f892318f4c68f90cf58242002a44002a41002a22002a24002a21002b14a41002521003d20803ccaa04009a020254820433288886664450ed4ed2cf0aaa84032064aacf67890680528ed833715142f8d37572c2f915964a5534460021502004d01012a8102121548854639678967b6a5a025041331a78086bc9ab8524973264a578b4265b1972b9a1438c241002521003d20803cc990b9908003db8d90be0190aa43d1b06242aca3b024dc9c12d0d095ab4bcc0b1da93cc53184a140801340404a904086a0800aa1000aa0400ac51110ccc88a69a159a56100581c8d4e60411ce89295e45ae2c59f2616245a95ee8a2d6d23848400748200748800744400744200742200642400742200742200592a74c8688a70aaad4eeeec8082232732e038500842f2b00ec8b21664b1374d6c7505887439374d67850f550003 []
private def s4 : State := ⟨[2312,2116,2082,1792,6145,225,31],(readVec13 [0xa105042811404a014a0248122090848224092028c04502241110882440a121088842420a0a104882140c20510246403041500a10,0x490244121090445022411088604282120a40510284141094049024211808a04481900c206082a01420980492901440]),(selectMasks 0x1e8fdd73fedd7a5f0380 initialPairs)⟩
private def t4 := readTree 545 0x92a0001a84001914940c00140a00140900119508200425251020042528900021294808010949488001095280007420005220007210007208007402005202006e51991c4ac4b8888912b333c35b2820811a361b94818c609503b0a544abde5cc2bd2924d5ba5b62dd1d0071118534ce924e86f8c50602608d2a970b58114c1370559658e26b22c8a46e336ca2e46ec928508001488001c84001c82001d00801480801b106540220111496b7b915522381aa602375836bb293513298067a14a8b749058497640c179c696242000e41000e40800e40400d09a224c41139bc15351a93dc32400b8190add64b02428456120acdb9a452b39c9b8b4d60cd92b254e120800740200520200664ccc9555111ddd925599a1214d500600c84a5f1c10dda96cd92ae86271ee2698b2866144a2ad18ca78a01002901003224e8ec665290ca92e66d744aaed4c0260ce854a3120eb6a698178a3651274f35716942c683259116f40111124a199aa233cc42bc344be5d8b580d03289dc5a60121823911c5438d5ab4b4e5d2cd0bb63c4e296530a4040084a4a84000a44000e42000e41000e80400a40400e440009ca64a46372223b32452757878012039151b9a043034c4279a56189bc785ba66584abbc2687963960aecc44514ab10001e8d5a0649d005b161ac5041ac1a561e88d0d69ca4a8d60d1e55eca309080039040039020039010034206640220e8d2cc6966f2230af472104ca346d430d02840f2274ae924c08a4f7256a8f20920482001d00801480801996645335224832967aa85632016032471915062036b82a978a9455ab897c431b6b548a77c292280400a40400c882908208191da332abda221844dd51830c3642daa3439aa508149bdcb93493e5090c9a5b80ca06666aaa444d4ed0d2ae491450c20261496a94e40740a6584a7230d56e8ec291362ed3123169733424925280007240007210007208007204007202006c48ccd1996149114e55e58a5e2005c1094eb22980d2418e1726c5d89286269cadc6a18ad45ea6d2689200039080039040039020039010035244e46aa8890d0aeb30d6802a06424831404a0b0e8b8e63734d1526cece7152f374c8c471c484001c82001c81001c80801a1000027124312c4b9b66b49085ba6a173650a9086804b9327514a5723694352c1214b7996392241000e40800e40400cc999b2222c29213ab243bb51a00a819090bcc50193821b2b514c5bcc52bdb0a65cdb2d4c549ca120400720200644c889999214e109c94d92209900600d15c6de824a2e99e2196d084e6b1ce4e71a9646e916a4a58901003128666aceb1044468e728cd2e74b402c0856435901264d0d730d62a7098ee32a992af536a30e5473415aaa2213199a2bc34b3349ac1438098390a0c4d0429b32399cd58ae3cc6594d2dba4656155d5ace0a4040084a522000424889d192554cd8d621d1916e2916aa8c06008ddab06ac08d0922415cc66e16a4531adedb2631e456ccaa98904003902003901003326666888eae4484b0e8af20802acc43065361064b4806e142ad372b0ed4d4329031572f7252450080148080191333255544465a97858947354017032612981043a8b53aa48ba7b69217896a5cb78274966429412199154ccf1d61aaa568e1a8e1c05410ac4aa46c19eb16240e8992f1d66109b11e616c5e4c8d268492446665524a888a8716732cb8f06ca36280320ce2430e414692d3694b2f0a474d9774cf198956b1830af8750488001c84001c82001c81001a164446a5227338345552947401506318238a09432a992531b675a84c967b8619a8751b7bc692242000e41000e40800cc9199a2aa43ca249b39342d1a80b8310a154c029a3ca9c59b520e15ae45d348bacb50bc5355ca12080072040064488c9519d0d5dce599129e098005054a4e2a0268951da42c0a056da9c50e2e94eb2e6d3226ca58902003128aea8cd444c6644b2cf308ac480320eb42f67180a654c460530628b2cf531670348ed893116b30119992ac224b3a441b4aa451aa5480d8130b0e3d401bd82c1ba2d5291bca414b53dd92c8da4b164e0a2040084a89000212a4040084a5420005220007208007402005202007220004c5d916655daeace31110e2aa480540dd8869a6c12cd2628212455f0ecdc54aa1a9649c94618c92609040039020039010033266688ac4cb6ceeeec6b0e802a0842476f12072808f4d934306b44b0d2328f750344cb05720500801480801913335554b67736359486750601522412407b3837075a89607613a94b6288a19b51894a698b921191494ccd61a69ea5d9d15604405809208c64681224164e0e931ec5a6c9d699d8af16dea290a60766558b332554234989bac5444028701a1278364076465005ba391b42971a276cb289ca983bac9c3a00e21555109d119c8dd6ae2411982dd406058c88daae42114161290c05db2e24deeb0495ea6cb2669a80510200425289000212a4040084a5420005220007210007402005202007220004c51c23b93331ba2ccac11ad43200a039892cd5b843d63cb0315895ac9c26421c8e2dd190e25d314c0244328261360e8046e4d0a51260c8b74d2852f12ecf448e20a64d83460cb4207568f8318484001c81001c8080199000132174213908bb744383560a9718565c94015a3047078126a9394b2c4629812b73887c92280400a40400c899992aa232a439b4ba132baa00b012090bd5981acd2c3024abc5b155d49c8e3c344bd25e144a06aa6cc4888cb052d6f0a84ec86202a06424f71520b914d0809350c6368a4e78b82c731395756d342000122154b2b694332c9564214355578aa93160765c70b3c27b539218c46a890bb428168315a4902a00ccd518a29a14d9dd11d5d86806014848d31e40ed018e49de85a256e2925685a324aa2caa40944827aac222645648a8752a6600150183931346007642092abba82b9658354c77c19a5c158b7b96a0101204c8660920b30a9b49925605348c393d281ad34c5c54dcb4461a2380b2990aa5bd80931da12e550002206604564d3230705326408a34cf6ceb2812369468484731402a6cef034c116a5510ed202492492920003910003908003904003902003522ce29426604e08c156946e4d0b528596510206c5196cf274cce20a86420b28e8b74f9583387730488001c84001c82001c81001a1022076011b6b54947115783aa24352458912b88181467603249507695a6307a967ba9108e242000e41000e40800cc9221aa9bb3d3cb41423aca80b02109954ad823b02dbdd4518a14acb9d340b642c8c65421c812080072040064488d51d98d5e5a125a0de95805c14850c62880958158e592ae9261e932e630dd62dc6ea4b24890200312a486ee6c8aecc4ead3250ec20280a427033740536aed20d517468eb05749328e6d74297079281aab221913b2cc3d241523001c00b0a9b920512e285ba29495b589ba5340c1b4d5c4e4c55be1cc08a6cb0eee444666aca9174e2b290880260582c5948e064f060ea7123588d74ad731722d1572a8573402356229777a44a37a62386b88817560130851248acb0647027b72594ac36bac6539b19a839154b829e0ccd5109891d88e5e195d06005816048d62680d2410dca2dc5aa16659d4aada9286e5eca385a98a8622333252444845bba72411015036c69b11804320823c247b675ca8a5b7979ab85c91436a9e123423bdb2c9992a92229cbb9d35a400a843110d4dd041d03ac9da640a1329bcb0dc52be48e251344f0ee84aa46870d2ca6970a620300e644c82c20f0aeb3606b32a4d46914d168f35143924f1840a0014090011149249248cccdd551089652921d9a9e24da44498060188546b2d010c99950d1ca706e1ee61eb2a1672dca6ae2cd6989020039010032266654e8aaa8b26ee84d14ce0260c5284d90b606ae0e6cae7633915759112c2952830571572448080189344487256327bb683854c74070131ba625b94a6047890b450718a93517823962b382659ca9b960cd8d6091124ad9dde1d520dc6405018c8946e9830e5e9ed11cc6a2516e315aa58609486a70ea604aa7111554c15000c154b18660b9528c23767360982a621055a0a93846b8c934431c0ba759b4b719e11091999dcce8d64a52e5e15560e58405c14c8916b2c190e588d18656ade8662f1ae84a2e071eb20e8044467959822223356797b5aa9a246101b046153ac4980427023cb72a7869b796b8a1b58c618353a4a01221a342c49291199de39b523bb91b00c83a128bd3440213829c92558d44b540ae5dce29b64b55ba4f0022204466eae712a503224e8cb56e1061284862f14482629206c4aceb314cb64ad5316f1c40a00e89883664ca96322244a23742997a610201455393590ab0780ab627c481b9c45178bca61b787163428ba020500704ac2bbda4a31a31aad3ccb3a3008a80d114199300bddac82b84cab30a4514a34559d0bc51e3de424e102402e2540900dc0900d11524000720800720400664f18446e8dec001b0c08852090dd5e5406584ac1040a985a628d62de8c8d8a16615d9ea6389040039020032244688ac6eaf090c7480260e42a8d313604f08ed64c35366f46b31062d28a550f8b08482001c81001aa000caa000c21275969458334552689a0150721347ab9a02369586a61458a84276915749bc1383b28620480084a4924924925280007240007210007204007202006a5a260895dcd112194c9949252004818c66f328c1e115c9a9caea44d1a14eeb1a462e869e49525e689200039080039020039010034245246c8aa6af30eea68d802a06428d708404e0d52b191832d6758a7072349634f0a8e571c484001c81001c808019902226631704348a01128b62598904a315b276524165154a748302bc78008a63793687aabc92240800e40400c8aaac11121a4cd1bb333ba13900b02a1c0b8c2812cb492bdb15cd1c23525d1e45ba458d1d14ca120200624cccd99952568b32532c9698d9c054229c86a4e418e32db155da2de450aa2d5121ed06ac9c90e60444435536263879927866b5453801607232181b909457b576a94753a128b9c6acb35a62a8974c9a15556aaa4c91108e49d1e6a9cc944440519a0a01c06a551682d1f1b2ca0d244dda4f29aeca4e1e2d680448892ea6647269108e50eb0922accc02e124c4750d40a877706f91728254af75982b1356a34ecd8940000012b10addbbac8911e011a52d5c4b20ca139821300c04512b0c9a9c0d1cab3c3c9bb448088c90aa47244466cab06d08b3246220300e92cf34376084a0a646a837390434f78cf15759166ce954023bb2aaa551111a21ad43614ac1938880d03c4b24e0b02b95baa355945a1bd4e0c1ddae49b4e45161d108eceaaa9444446952b5172f2b064e220340722c9382c0ae50ea855190e86d57378706caf96356c56744393088d958dc80520491300ad04395d1c31aba4a2cc159bda98815d3c04b2e62d361300a543cb2260d106664f4d690e4aa86b650aef08a2272803412824d0a37206f40ea766f6ec8b855390c359094d65192d4440900b40900a91984955c426643a2853465a034075001a13279b3b79207630536c8a81925a46ac8b145bc72a876b99e112003912002c88888e239800054262a1bd40d503314394a5dab29d4b1c93882908010e42533e4c559bc2662c39a32e5109249249249294000392000390800390400390100352044438e300222c918e088556b22660d4964b0ae4296ac518af035206938e680d2f01314cf57930490001c84001c82001c80801a1055201103627b211b6b548ba93069461345151743452803976aa82697782a02583a9078c242000e41000e40400cc92c412b1a24cbb3233c49c00a0138a9cd5e5044b34235bc90aa5992c1d389558dacba3d148120800720200644000088550d72edc6e5d0c09a0eaa54521d9a9032d4ad188214c5e6504e9cd61dc6248e40a48901003126666aaa894b65953964f274e02a0d744352f0086d92a6890ac2f5305704ceca2e832f70487280088819814b48a1c11e0c20983aba5510314adad40c9d9ab11dc303a10e63c324a03db624464cc0ad6f0c46c46668aa5298e528ea222026092515223016604a672b7504ca8e8d50f78e28cf71354d33c222228558a33334c6995786487931701607915293ba4023954b23ab81657c7ac6b468a7c1648ac5b9e0cccd8891c91196149560d5c06019c4906e7028d14a90e56c5e89a25d5a2a2da71e26a4e383444558aa222273a9b7584999278a01507613692c409427b572a94cb134887b63c159816a358c6a9e122244ca959d19bbbb2dcc5218991080c8230bb1b942821b84ba6498a9365c545d362d614adc5322cf04ece688b372a75088f448402a0c50e6302814f2928cf258d2b0367586b6d8b174b14e5184dad4d13911233a1b2dbcc4c3089200b831c29c20aa0593053115ce320dc549a2b8c53de49ab9d64f07324ee748ec4aa90b0c54af08a227280340482c50a33212f00ea75176c68b44f96d235969674d0d8f44235726628a54838673697544481170160452324c19a07460687a6bb72a539c9835b7b2181bca9c49c248000e41000d50005142004d0bcd888bb25080023022c09139d1b054ab5d2a882298c3a11cba449318c043cb65bc2104802489001a89000c64808af0dc4045619558de09f04ed125680f2821aca51c85ad091868e616cdd40495c21a61ce872e7044400744400622912a9a3a4122242bb939cb2a88a1cb80c0118b10b4dd04aa3dc343e1d23294de531d0dc5bac1d4e24f1280007202006a8000ea1000e84d119d4a0c949119aa240500c85cd6ea1c250a951a192084de725d454ec5ade2668a18940003908003540011508011424c886a6e46668c8a4b1202604e8c4303301286f6d4eb2ea68c51594d122b4b7134f710222002a24002914804cc96dc048a21701570cea8a6d2552ac842a6ce118c94a1dd59c6e7018d9704c19e62185f2ae6890800390400354001054000f428a89126644e4a8c90c0280ac24e74e32084474713362af50d0a8d2f6eb0d573965084a0001c82001aa0002a84002a136342725522283447401203486519b7680327c8a54992b567b7369a81591a64a9384142000c4a4a06000a05000a048008ca8410021292881002129448001094a4040084a4a4400084aa010021292aaaa2499c3c5bcb423651152180a8218953e382b325ad9a94b0bdc651353c48c34a6448d19121ce14a4c4238a24856ad340070a6e85300c82960c2e6240d42f2af500a952f0ad2414d6f791831ca23acbbcc29429a9200c8190a145385c5a39b3c22d8c93451d3589b4bac60acd513460a4a66cc89304aee72f4480280642c2f6a0b2c7352d515722f084e5956b14ec69188b0771c19999112223d62cd3da919333080d032c1434a39b0125a1d8d4ac3e2b8dd4e458c948ad2429e4c12f2644488872b0a50c8c6c48cc60380eb294d161250539285462caf62f746af50366a62914acf342a0100212764469268cac578f8ac504ee602c0b4682f12a59139615716e722ca494528c6f3942e90cb152c1a21b1bac435133a39280b0a118294462505424bd00d1b92cb65b43c9b42dbcad94c304d4c466488aed128af14670682220340ad2642ed0d727940966f65508acb718f57524af22e8a9938262e219bb91111a1abc103a5c4048acc80932b0c1c4ce0194d3980d26432dada4c362dd3930d25bd3dd20c706564888b08658c56a8a43332c6ccc028ea632120ca78e414970e272cb5570f8571854f943169947482523aab9111a13a4ad949a9999b333300d02dbc09b3125829e416564db53c8a545bc52e4a38c495a9d1092496954ccc99920a54de128d0c891006811c9a50441614e1a19eda2e45d29eb26d6e6b08e0ae9ed668363322255547297882a51680120641549a703926c5a37a168bc43684a7b81a729b854358e0c888d10da6565d60909044406c15a60dc5e49c10aa9168dad20a996de224d6ae05ad51a3822223334449783568a32341101806574961902ca324b45217a58956ca987ab68381b75ab9008888ccd11251621ad4c8d0440601944de8654900d8a508d9ea722d59e2ede1a6a06915e64033332224445746aca5623241101a056927918534024384c2b7a8c956c6b87a71ab91685389224992529e1d5d991ec62650444498ccc95540dc0990604cd55c91e81da572cc6ae62972a130ae5aaf22e5aa851020042528900021274e70d292f2ce66b88acb012223568b6030448e043966e94136d260966eac548318f4b9718b152d793480a10000aa21de141e39480992aaab52518d8431c2b63834ae4d0a4193b91cda384c5158bc48acc0888ccc666e86eaaee74003350d0026451204a0b08f4c9686ac34f053039762d9359362a6f292c2262aab911221d45294e015d829c00d331c3c8dcaa502a3a1503609cc1398b5bd42b66494459cc09257a4468783a39666b77a4132331525710260c52843958c3143708642159c6ba97a18b7acb916b59b49a4115660d1dd51599a0e6c0605cd28058a0840942b171cd59d8dd2e2a4ae1268eae10e586af25e5865211100028b27410b1032966593aa5620743769191b5801936287ab584a75243ab43808c69401600440889c91db32f0480e255e4eea940590db24a04a649954c119eae95d1a22e850dedc06588140028120022292c5c2959a66ba35b9b6a981111444433330750c821214438cb092ca31a3784695c6b87659ab67852ab94a6111294d5a219dd625d8c045155224058a08688c5d6d01021e40ce855ad72529a62f1cee49a0ea603620004463b3c445c00114357671ca9a20281846747069470b3189596358a59165283ab92b9411d90895569592099a4046611a8054de1008c66ead64159580d06e1e1ea4edd9248e306e89e508120021292491d58ad89725d9aea956ddc4d5a0eeca270428250c5062e49ea2e56984c0aad323162b149e4c19d30e51aa073aa655784445c95622a97941b0150931263948ca505488a21875a9633987b1674cb76223494158d14d1999a1d2e661c0459526a806c94840c85d6a51c1a6a40d056a16a2e1acf1f0d2de20da60555396347b4a6b784b90115a956701c282102317865c50b8460493ab27c9c4aa195b693a483a98058c4884d4ce08959a1c842dd90e5272aa011601d918ac8d909de454e82271ea8c656d66de0066044800e44800b2330c6aa88f6caeef4d202312b1402c50628642f36a0eae0818b2274d15890cb36487744d46928249249243b143145ddb5259acaa89aae1bc14885839b0a2cc5165e0dcdc898132a3e3c54a1bac503161d523d10496a490672f2aa6f4a08a70602cc8a4042f4756611346a16550cf0832ed2919824ed79692029cb921299aaa3554a4c41a8880a043393b408e4d012dd315e29cb3a11d424dc0a3cdd339c90ca68c68d72f1088b0e02358cac0284a460642f9349416b300c8638f6c8f24a390c6f5310b7280a98910a5db2e64a62b1085a4abac3e55a181b0443aa515c261248ab10538c83104c9b8d349dcc0888aaa450f74f2b1520356d28c02a70c20640f2e8a8b644a0c6352f1714f66d2370c95305928224006a240031148863645948577a868117495016225403217b09873a8086a431597b629591bc564a37ac390111001d1100188933399aa43439443cb308a2c2280b8129c990c650341b5a3b25ac3954d8ad510a2bdcd249e4a088800a89000a4514c915158e21ee8861169f0c2580e104866acc231cc9a06b1165dadd71ae8e5ac9228496404940c00140a00140900140a0052150820042542200509510200425289000212a30002a44000a24002a22002a40400a2040298aa0100212a8100284aa10002126664aaa888ccd35310a8c84a60280642e30b2186ceeb66c9155370c44f3517742b2f054978c5934322129aaa9444b1993a3b00a8190a439c84229d2c25a8dbb4911cbdd58d44b3c8d1353dc70ca8d24b324eecc704aae802c064286eb2e0930126b04ce2d471394974a2979630c551571c431ca392bd2444b11932a200a0190a8d14283513cc2813256341bda1bd4ca8b9c254dde4c81220005120015110015202005102014a55554888cce2520e0aad088d998406819245da1415808db0e9626add11e2b2ee9c64a47212d2ce6888800a88200a88100a326666aab24924490cb0e854cace2d560240ed626d174064a0a752c9850f50e938428b2f13782914ed40480801440805110000551443b94b3bc55c8022222775876baa41632771c025953054079a8186b3a9a3c69861498c812a2124454666223963b7b48589746377325c0190823117c20746a5674c246ab8c398ab9c5b18c5793ba8a2a208888e58d10cdd9e1158a10c406c214c6561d808e02aca90af0de5166b1dc672d9a91d52a402222333444747c7bb6832341601706a1559680328ab3c2c429a179688a759b7c6391485349214408010953102292b4c30998aeac90e6a44478d46205006a4e85942116a63120b917394c972ed34ce76ec3788eb54c1082201989a4591441221883bbbab154e00e32bba91c4a294192cbd0340d5884d25030a1c49cb0666aaa888ad2d4b0f52c003306a0365042e480c686190b66e952c371451397522f6d4d2ee8b2c24cb4888e6789464c72af52062a20cee080350a432436e80d86086f66d58e56b12b50c515729922d04b748441005093302221109b81421b8215077765ba39058467743b2a2139168970bc59a8430251a407b83992088800044543055d109005520a61aaa558dcd6244822004885c19d2e6ad169cd926cd96a6c65081200212924924888d6ed26aab48ceeea8b080230a0d060385522642af2608ae175876152b058f97178d4510c372752d481994ad4a2215b3c3133b9c08aab80b029c0920da839db53253c2dd64bca5cb4515d4b9c161acb0aaa4d4466cc8664e92eb104c74e0360a850830ef20ac6146a794d4f23317522f65856c928b12c000011099e5e3c9092c88120999c2553e1b2b241ba84141059904b8d2db3cd2a5cd8aa34c8bcb0670cef6894f4aa6ab12c00228b20344e42c460b09274aceb48177585133969306cf4c3939692c233d554919b915329ca55442aa18880c81a3b3140a8821c0511cc6623aa8cc394db525e2bb1d94d0c86c86aaf4b290aef2c022ace8803245026642ec972e160aea0d4d305691954269078b531752c198088a04e2a5a8d8498901b43a412d639055943631c098a4239bb5ad4baa3485a52a904c8b4b108201889001644000294994cadd10c99541ec5286586560c9da0df2a4601516c041671caa5931928eed1d8a0f2e684a0900284a5088014252336377798a446ba579aa5144421552180270692834a5810349073ac74695bc198ac6b6cb725bc81b93a4220402848000110b2495b408b20120bbba9b514c261abbc2858d128302cd5bda1cb0995a48c3b246149000008aa3428966e6a960b344d65391032a6324c4e08aea042e10d469695630cf2d166d474f281100882b48dd9bb339809811424c25562933a9c14194330d9b18a2bd483864a4de48228d4ae4b08c8a70acaaef170cce023372e02c5648664356ae81120ed2810af7454d9270ec35034974724222003a22003112555a8c9333642445650480103a0197271862435306534abcb48bc52979c7a1298781a966ab9611100151200148881152d282ab88a23394a9d181cbc404930ce501b12a5a31892538c5c2b8123dd434dba32c90940c00140a00140900140a0052150820042542200509510200425289000212a30002a44000a24002a22002a40400a2040298aa01002130aaf29174eec92e4ccaaa44402e664820520caf8aed0e0a71729433186d4d6269634493451281a43c11bb32ad4aba9200c0190a310b03c51b3cc2928dd4b1cc123bd1a4dd2a42c9c31220005120015110015202005102014a4910ccc90a0d9ea90900a85806d559c60da49d0280dca0ad952a616d94526a32cc5e5e9a3888800a88200a88100a3288925508466ac672aa0c22240026ee4c2a832e40086a6d6c551344b0f6b4917917592d17524480801440805110475355431100105a41499220268582379c39276b60151506bac48359abb24a17a7340ba72940e411710d44400055acc5df08808a1d6090e6d1ca1698c5450268b02dad51a6a58dc6c1e6a98a60510200425531bbbd64119c1421d903ca4918d8300d2a28b5ac8b4c0313c3866559a29245245134d8e539e3cce0660442652d4074206420eeee8b1064e32ca8e5746832548e18cb37182ac6160d350d65181cc33123aa99c5244baaa80200c8a339011a83ab9aa5b1c8dc4d3a44d41255e44b15314607770f32b0466907456ccc2d088ae4ee0360a8c346c8ee9371412658b36702f24b544b91684398cb3c40900109527955935692c96c4c8022260cc60aaa666028ef124a42ca79607754b108cf36c30af7285930855851948420806224005910c195324200496b2bb111a2587c8451966341585a04610c7b0527b97a324903279a5638c1282400a129422005093b47b33722622b34907aa39c9206601b5351488a964320627c0917c53acb698491a6518b742a89a20e1955599260d5da1d0055500588904c0c9c2972619ed02f2509960dc6619244eea9ee303556765987747654410607015242310324b93405968a586793b1b68a2a58b981bc4a88111001d1100188c22b2b33a221b1ad200bcc00b11289c995043b203b3205c49629c2b8d5c2a09d4bcd44088800a89000a459184111e44cc120c98a4a114260dd469a490f1c0a521ac55cc6c12805da6296e9a10 []
private def s3 : State := ⟨[2116,2082,1792,6145,225,31],(readVec13 [0x910484241120490146022811208884422209102848422210908282841220850308144091900c106042a01420a084c02441210890,0x21810a08482901440a10504250124090846022811206403101840c1054029014209804a0249480a205082821408a02500a501240,0x12409104842411140890442]),(selectMasks 0x1ecfdd73fffd7a5f0380 initialPairs)⟩
private def t3 := readTree 412 0x4440091292100244a5400035080035040034c000448800448400462940c00140a00140900140a004a150820042542200489510200425442004895120004254a0001d08001488001c84001c82001d00801480801c6000248800144800244400244200248080144080271482600082500082480082500250a0c10021222234cb6d6000197794a865204867103564c20ae16236e0caf92906aed30695928f0b386cea8d93805400205200205080204c00204a00204900231111547543684208a1650273143a19291ba826475036896945083753487b97ba6c78402480084a43557776623225645847601609322b975a80527076876c1895b4a341ca39b18c94a81364ab9961c94921e8da0e5d091004814cc8d945e2408d0133291a5eae21c6594549a26e1c69a6d6304c94a504c8646a8ccef1374602406a46f56c38147604c718f72c3508a3484b316938f2308af72f340888ac1c00002a1d21b4bca1a925db00928833008b54d394229acc239d9563c1d43965461420005220007210007208007402005202007220005120009110009108009202005102009855250d995e1c9dce55092e2a5d805c0c8caa2f011d1a6c211aa17058e6d44a2b1f2456e86d4a2b192808880048840048820048810044294a0001c90001c84001c82001c81001c80801b1468cceab09044a4868c726f512c0280e4542f0a12c516a8d0c36f5278b34862f1796a952723794579402aaab1199a211c3c3b3b400b4922503e01d5aa01b29d8cdc13e545138b5cb8944b4c09a52c91240007210007208007204007202006a4850c00085c4a24ee222c51d94690c1d9431922421a195c90e866e849650c9ee42b0d5eea70a58908003904003902003901003428890ce6a44666cb304af6d48802c0ea659282188766856f03524ca36f34b0d370f58b038d34f134480801440802114a4400084a940003a10002910003908003a01002901003636670888b2a44846eb0e8eef2b0c02a2654419281464ec9616a0439672d5038eb13148d392d570aec744508001488001c84001d00801480801a9266533524467a65893948b701a0321481b606993c8049a78265a4b9a287559173865a27b73c96242000e40800e40400ccba2219ab33441b4ba95322a3a180b0190944de2824501cdb4dd38a162ad64bdc89bdc395432da1ce1402005202006440001104cc9ecf09d990dae0410d65a90c86541ea01515082cd96dd8aa259c629ca26c6066cde132784a4100244a4a50000e48000e44000e42000e41000e40800d8b3ba31a12c991c3caa22295c1c3300c01938e35ce039d85ad512348b542bddd2c891e2c0e54a44e562521240007220007210007208007204006a4c9dcd5509269a62225a115d40500c85605e81eed590121498e629ecec85e69b26cdaa89318ca60910003908003904003902003428888f38a666b0f2d2444d0b0e802604a24d4932090586073716e2c74ae36d0b358374cf14f658938484001c82001c81001994547a22363256988423b579484201605917cb3a08493328638b7a152c9916a457b51cb62847b9bc9e240800c4a451544aa4888aed1268cc66af06a0280cf24f224614ac0b07496e305348cb4371397863316f88d593c1199bac12aa2331221accc00983933a34d401aa04219cd5bc0962c0db290cd43dd8cd55bc80b2f0c48524eb08c6688aee0280642c763300e472c68056f90acf5516b92a351298a95585202a0400912a8400204a222392994919bc4ac12abb534a009039c560b5c821adaca01a53645893a8c9433d5de44d0b6361cf065128cc6ef2b048a4a86d520280642caf91412ea0d2656f562c691122b4569136f949156f2456313a9bbb42c5e24299a4300a812510c5384e3db4c1bae4cb10a565dcc12d18ab3a1da19490a2040084a542000522000721000740200520200722000512000911000920200510200912000566255a988ccca91e5561ddd20c99804c1151eef32424dc1a4e8d5a6a06f10885e2a47228ae1686c919688888004882004881004328684cb2e7444666a90d3058ac22260240c8b43578208520c6f290f94d64b2e3904e6d7919730eb0e7444808014408021168863b44233422257577856b34112801703459158920837c32a0456861b7aba718969abc2ab4c95c63a4123665558487587b32453b462aa5899b6014072219a6c5068905b6389aa1b7c3423718c4715b4cc3a92a7a6240800c4981a0a10820b931c9403dda12d0d434304ad9b9a95a3aa935d30cc390c81a384621b90cc624a06aa69048cd35544a90ee4b00e602a2644c993614b89214eec14306d36a42876cb50f30f3770730251080122529200039100039080039040039020038a0004890004888004884004882004a2904a004894347286262325965988697aa0140735ab7c320426c86a06b4ba9518738129534c1c897a14cb5ab9c2664d215c954d18a28dd40540c919866890256ea19c1f2194868d0dec610720da8ae569e2407772523852644432596660160533441982b07680246a67b9ac15831a82395b5b1acba79a792244000e42000e41000e40800e2400122200122100122080120ad35bcc1111992aa324a63b280901c398a54d829c4a8123b5590ce448d425bb5b0ae4e5921bd4c111000910800910400865490001c84001c82001c81001a148a86a7244c67090a94cf04e0280ec47503360874070454f52a2d7902a8f34d22eb16d692e532c088b29190004ac9b992a41209bd5838b020832311665d4c1bab54c3929c5bcab45658c5121000720800720400664ccd110955491da5491a1c0504c980ea2adcc243170649d96a2c5da0a69da692e61d72ce3888200412a5e599a1210e92214daf1cd71a0cc8806c1d544f0a6026981a0e62eb2850add494de912df0988526b269090200312674aaa4e8cb2ecaeecc48ae0320644298c2a070e6aec0f53635305564930d4a76937090772429040091290d8954a210f199965dceea6f16045805c10c906aac41a1f15a421da7096d20ec9e68d32716b061ec96909080039040032351731270acc6aab48e56e9202a0c8e258f3016ca12ac728430f596630e9254c64a83664872401100881988be14ac1c92b898231542bb2ca58990e20c1d1ca4303acd153044bb855ab15c1dcb10240042540900a89492494a0001c90001c84001c81001c80801c600024500024440024410024408025144aae66d104888b0d2e4c668f280340a4496799120a86070f134ec2a85593436d8d2e3562f530d96b4013ba333292aa1c4191cbd28098391244dd36503ad8343db2429894d20cd1dcd0b09e4a2e3c4a124000721000720400720200714000911000910400910200905c8d8446c16698000e88cd9920d09d42708550ed040c0c626d69cb28a1e5ad6a066a1e596b2e5888800488200488100432a50000e42000e40800e40400d0ba224ca9b11193542ac29d2480a83943955a5e02154c1ac8e3b245d18bb2d530e1dcae0b1c494c1210007204007202006648cd599512de29a25d9540540c88d2a46c0d9b12565c8c62eaa1525ec5a9e0560a91cb23088200488100422666b045724916cc75094b26468884e0300eaa282f360c65944d2d4596b3094e3096d314f9396ca758f48440802094888a4d15a11910db165d4de21c9465006c0a8db1e05280914170a2f06595e0eb11aae6df25e684ee8a69090800390100322a888670c4ad0cf45448ea8803006ca254e96608c47855322ce8b5043314f26f6f02b37787244808018966529823544976b73ba5586001b143295a7c68064b40753b02947a818a3cb52a6123c964829411199a2b2392223abb31329c9c1b2544400b82910d4c1a059a35b3cbb528a59954c0d63ace0c2ddcd6465d4024442062866e890d6d16f66462b2f54d8812b794846aa68e841122d604f0122d4f306c2f118530490001c81001c80801c50002441002440802260011a44011a42011c9876426b753542766449323580160253253bacb08540973b6581974a7a16b21738a946c198c8a98248000e42000e40400e28001222001220401130003922003921003a4bbb12aa19a2143cac4d319a3809812314d5365839c02b99e3de0cb2920dc14d628c430d5cc5acc128000720400720200718000910400910200898003e91003e90803f0820188900176505080f84901204900f9922224689466589a73333018045573bc24a072636329a665194814879aa17b8c17985bab590044451ec00012d88892ce40e19d564856310c408086ea61a9d2962590a9e29e596db1e284a0900244a50880122528840091294a0001c90001c84001c82001c80801c600024500024440024420024408025141280122542222d341133921c229b1adb88281931e0d6258a11ca988dd53425ce3c012bb54cbc503c4ab5c94e02222f4540001076c64c920864aad042348a20d6104e14cb726f92f4b046d34f1172e7971c14b1bac39221b33292aa200a811c9a53dc4d032282b25e1c3a894d5e48b90c558c4b9d65349124000721000720800720200714000911000910800910200905511e0e088d98d149d52a5a805411ccada68c10c20a49e06571a92dec56a0e6ac669c56da61e5888800488400488100432a50000e42000e41000e40400d0911121ba41aaad34bb1a222d00a89c4965a048392a2d0128e2431dbb8c3549dd5bb534dc3ce44c1210007208007202006651911494cdca59095dd9005008d60eeb0411d68ee6605e8ada9da1649246e0624e99d7230881004134888d673271108ef6a6f2950aaaa44402805262ae4ca1690f0cf52ace3570698658d743458d837271394c2904009128890aef244aaac72c6f34b0e46e6ca80320850278907608b40f71359942ce4b742c7738562d912d54e94c2999b91251443a59221a9a99280a04b38b641bc81c2014d25c4528993b0cabc50d4db2d25e34b124000721000720200714000911000910200898001a91001a90801b268cc8a521599ddd0d488e919804c161d058a6dc0d8809f22da6e8614d06ce9657066a6132dea6609200039080039040038a00048880048840044c0006488006484006928eb2e72c872d0cf086caaa4402a084650357740b8c06caca4272f095792f026957391433784f304a0001c84001c80801c60002444002440802260003a42003a44003a22003a22003594044575700222714a06664e292280ac18f6d12a8426264642f174a0d9512ceb2f512b0ed4d972c191122a1a223ae1bb1280901b29c348de2041236395948a651c33d4a8c4bbc50cabb5c5128000721000720800718000911000910800898000a90800a91000a88800a89000b65c9dee198ca0ea55509550d1c054258cb0d866281cd55cd95e086926f12e244b2a52e12e9ab1a6050800350400348800448400442940c00140a00140900140a004a1508200425422004895102004254420048951200042548080109520801225488001095280007420005220007210007208007402005202006e55250d995e1c9dce55090eea5d805c0ca0aa306d1d1a68211a856f18e4d44aeb1f2454ea6d4b2319280a10002910003908003904003a010029010036304f26aa8486892ed510aec02e2648a141972a91092163054c6a365526cf4f078cd3654ed9728484001c82001c81001c80801a14ab65a5782335322269b65ab5018143209063cb375208a1a7864c961a4579b42579ca69c8b3749a280400a40400c8aaaca2499c323d2cdc664d3d21b80a821915340e2b822e31dad8bd4314b8dc354c63a1448b1d91a4f095020048934945553722268347569247a45201706451ab9cb420582825a9c3b1a646a1398b739c86b8b7a6a39e0d1aac01e51b04450248cd6115cb0084dad886d81404e6e1d0e89a629d2a61d1b244de863821421300a9a64333640ba157882b31950754aa35960354127b869b612a948c10470686b2901252080122529400039200039080039040039020039010036314b24446868eeea6accce6c02c1084b97526ce04b06c390956f32a9034764372b572298ce572c490001c84001c82001c81001c80801a921740002158216407b5931a7408536b9a09b5043281a7675123864b7326a2416b58748a242000e41000e40800e40400d0a24a19b11132cc32a2c4a00b39b9016409a00212448b5bad0e5ab543ad18cc3b54c5ad9c712040072020064498c400094e42d55dd89d80920e9a710650959281455ec48e25aaa09ce70e140606ce9dd8248901003128888444666d12f12f0b4685220260ac4cb503886056869172e2cb4f2318b56f3456d30e6a4f2c22ccb3b511199c22a39514353c009042b18c65649034114dbd28a4e48ba42d320b5d3da399dacc0a4040084a5220004254a0001d08001488001c84001d00801480801b167a95332224442862355ca3601304751b89b8c4438c0257715a96b3a76b98ca1b3651289a47298284000a44000e42000e80400a40400d494bb99a9224443ab24bb00a8990120453d9c54a045314daa38cdb3ae51ac30a94d3361c61210007204007202006665110ccc89962099991e0dcc064149851e0c1214da48e866e151f15eea6d856b206689eb0a48a0100290100322cc8a66a448e65116cf2acc6402a0650292320c74712e5755172eb94ae9308394d6b484cf85282c441111b1d1b24badd9c9451ac80d822ba0d09141b16581dc632a0d43d34dbabcb5213ac9a434d0948200489494a0001c90001c88001c84001c82001c81001b154943665787277385424ab976014032812b9ab4776840846815ba63959123ab7c9153aa5c9c629a248000e44000e42000e41000e40800d4b93a9caa124442bb1a2bb00b89901205d3d4c5c20658d14b1a8a91a533ac4d1b2dcbb644712200072100072080072040068484d085c001ddc2612d24c91582aa605594f11dc1c214d085aa24ac59268e0d0ac6480e2de4890800390400390200332206a204206888927306ab2a54e950a40d0d72a945288a6e2116c43204d076e70392e2d72b728481001890625033011b3b1165853b7731049aa2616294947bb314814b57068a2306985ac2503758c78029815020048964aa353622932b5643257777320150948417170a2a389b2478a6bc9256b93145ac65886b7ba39809e49915595d10cdd5a1805408d0c86240d62915d4da6c86a1d1d8aa6305e5aa6ee2620510200425289000212a4040084a5420005220007210007402005202007220004c61232af0956b112e64dd65e180541208e5e18630a9241662c715d8eac5d589d29a4e984decc92609080039020039010033228400026979262a888d2010e35446a50ed6c140a8b0ea26572d862f72c98b4064e32d29920500801480801916953354243244677869b5340160324758192a39348047aa61879521ba619a5b8a5862b7b39212594ca0e1dd619195dca680124060550c8c282d9d8a5de1a4652b2d484d1a3324a96ee329ed26077725534345a23396527656693111017024328611b7a053737a8b45c2994618aba598c498cb68c49e1992d649e0d60d22525b2a24ccc19d806054a494c1a996a41ede4108eaf0550da929ef205209f3092805288b6a64e444c668aae8710a42268802e0d2ad23102840a6584b1572cf90756e293794c6f56f8d354022aa1c31b3bd3412ab94c03a00a8a10131dd5abc835bb060c251ca909e4baca54149c62548094420048949290400912a8950da895ddd0e1999554e6da209400645080e30152de9a15c1b06eb0a50ec4aa10e7166a2e49ededa90908003904003902003324280004293008882a50d614e352c6a70f8ed74092a0ca4e33713624b06c4838166c512a920481001896643552848346594997a652301403257191ab6b85690296a9351847b8327ac4783bac2b72c942ad6ae1ee670911d9554ccdb06c0542b08e30ee5701915254c5aa6109ca6e861d91d8a05a48d2604448775a633369422758708a9c65c01719202393ca4370402b1b8697a551a9c6b8b68a57b4652b49e12543d3b1129caa229b9cdb88891180a04b1350a90a483a413c54ae59b2dd1b3cc5e52c21c0ddb3ce042c00042b10b22d6b2c0429515240a87298c8e02cad424f72a6ca36472f02e064f0e071832aa553b995a11a93325ad43c4284a00d8a3c19404d2e352803b48e311d228e1dcc65a54993b5cc3d00b58b46ae4666444888d68cf332c48300261904eb234e860659648794a2d6f0cb50336f92d56d090b3444090010949249248db09d1cd51ed0a2198a5ad19e84515406c24d486144e5901e315a2b0e460ae9325ee32d29f2ce89a69e98901003128cc46668ab2ed1144ab2ec6802a0c864330516d206caa72e2956a5183694f4f174482f2f8d281b112221ac2a12b513b4aba3b80b0b9811bc4dd124203062629b4c158b2bdc8cd462de4d539cb046508d68ee888f5266b8a930a22202e14ac47822404974e71788eb51307632d53196cd12f854c5382ac4a331119b1a115342de33b982c00d0e1924b82de29831394835d3a40d3e5c0c3255dcc5229e34f0b50e6447046668aa4c91352ccc6a2203608ece4c23012744b76cb9264ea9589235116930f59738e7403b34154a21a113231adbd4b2ae001b80d0b9a9228044b14133a280cb9c65d0d21de5e3cd41d44dc950091004690804645121999e558d14d1a665e196004640509480c94c5e925d8242a22d071f056ea3298ee6e0d1eb2167048800e48400e2332d550e648a4664c96f19570622c02408b4ae9830d2a14726d96ce4a690e2971852353144ceae738490001c84001c81001c09011244010a42010c0900aa44005a42005c9393111a06210009b233a648352707564ac1344103034b589762a6928a582b6157896c7b8e122008121008122007d21007d12003912002d89ab9ac23b3334a2abbdd808b00c111a190d384d033484ab3a50c60ae45d23c6152c254dd9aca09412004894a1100244a510801225252080122511ed4a94e5554e3099dd325998994c0601e49185d2b11428dcea0696722caf0986a25c58e630ed26d690901003120ca402207333662ca712e20e954a42c529166f302ea62ea60914c40d3156a09684c1870a524082b08188199b5ac3dabb31884a2d514e14a3a5b1d1cc141c5883932b882155b2884463abe0cb10910b2ea44e446668f50cd3749420300d6664d54a104e6572f2a83794a32f08d838b23738a86c93821a412abd29111b32a124a288c99c80901bb338ccd02152b43a5c5b2e514c509ce640ddc653a5b9cf0a410024490a200010999c491234a5c2010aaabb554049c2a8e21d813182d3920b4dbd8b24d43de533c0ce14e046664884b10a728f5306840320ca8e2d0e5470092eb46b4432c68324f5036d34b70ceb18244006a420069166c884a5355396447a49b8a701150142820327117665580a04bc5a39b726391c5ba84bc639498c9c12200192100188c3ac9d439b23c3aab1e34a22008a80c121019230cbaa2d0582d55c1b6495d3c4b1e5e0c8dc66524e091003c90803c90800e91000e88800e88800cc5622299cd1112d4b31e16259005424ca8a6dc6c212a31318d9c856e1ce69945a5c5a9cd48d25090400948400f484005488005444005448005626c6c4b0aa4aa868e46d2622a03006c85232c2e06af158f34f09724c98b704755230958f78b28003 []
private def s2 : State := ⟨[2116,2082,1792,6145,225,31],(readVec13 [0x90848224092028c0450224111088444122050908444212105050824410a0610288123201820c0854028414109804882421120888,0x21410905202881420a084a024812108c04502240c806203081820a805202841300940492901440a105042811404a014a02481220,0x24812209084822281120884430]),(selectMasks 0x1ecfdd73fffd7a5f0380 initialPairs)⟩
private def t2 := readTree 198 0x400d284001a440021150240022540c00040a00040900040c00140a00140900131510200110200445289000213420001420005220007210007402001402005202007220001220005120009110009202001202005102009120001e50490008941300082240021240081300001280001240001300041280041240052486000085000084800086000885000884800846000c84800444800c46000045000044800046000845000844800bc80a8a191383382041c4ba4c2d18b22c93b25429d2cb390d192b194b6012801012401022400212400812800012400012800412400504d0dd4952155805058c8a2480d64d4029a281d45d22d94d261d2ada44a69d1ade003574428864769863395550151432206204785b0a48578591a6b37c1c369a6b4a32a97b9c89222200124080062080122040110aa992213db33c2a9d2245bb5d00888b000a4b1928c10852b4022b654d9452399bde4c3da164c1bdcd361d4120200120200510200865508000508001488001d00800500801480801c8800048800141775445332663972a78496a680151432206407a769842ab3a018cb951a75c9925b48653c8b9b398280800640800e40400ccbbbb229d4d2344aa9b93abb00a8a1921583b03d1d30150095cc19a4bdc64a2c30c34dae1c490a4080044a4a88000648000e44000e42000e80800640800e480005ca4422a999555133ac2cdcb4c580a8a191035839c52d2b839ad30a14bc6654a340925e349b5be1cd12200072100072080072040068448c51c0022c08451ce2edcd582926855970b0e55c2006dd84920e491da0d08deea580a12648908003a02001902003320440220871084786d7024242ae750920d0c2aa50722b0a28e0574d3480e6566f2d4f29536928501000c81001916662798889a58627544735698015143223a07646a0b9040823127ba917b9567495ca5c38348960dd4d98d11909e0a6211e959d92440681d488e604f1d22da2412596cc8592a0695f2b26d72e896e7081400081200081400281200242944100089544000324000740400320400720200724000314000920400310400910200914000366221554d8d4d10a55925a25dc05450c891c18c1c0d2d521a9c65dae98e6b2e6d4ab068a71ca2e6088400488200488100432666aaac4cb12646ad29106223402a0e848e3158206f6b2d714e24d1687592c4b93592490d48730440802094346a5a3a223336986975276882340190745518cb837428063cb94b179a24a67b23cb8a91b6525a9e11125e0cd5c8d9a5da4d2ad15541a6004c54a09d6a2f0115ac190d0066a2cc5e4b2b19e6ae08e8b168049412000094924a50000e48000e42000e41000e40400e3000122800122200122100122040128d19914a42b33bba1a911d23300982c23b614dbc1b1013d45b4dd0c29a0d9e2cae0cd0c25cbd4cc124000721000720800720200714000911000910800910200905556108cd28d965dd96a6405450c8829ac1d69c268de70610ada8522d5a711988e1edc8e38888004884004881004328eb0d30444468eaa8ccef514b202e08a66556d920e4d344af6d0629942c917231578a270e76b30442002440802112243635888672299a65547374520180743617a5b2928a0325c9b654c7ab1a468937ba41968bc39a22040104a4a50000e48000e42000e40400d08de0b30c8320558494c9ba42829219e241653e344353d432b08211bb894838d89a05591dc81240007210007202006641080440e4985204d2c95c6a0da9ed95e5060654d58e804a12e0091e32409acea4c218908003901003220220c407066844d27222ae54d4920aea31626ac8682d210e475243080d884f3510d7104808018966347255456267b982a6901514322439076a640b4055b31ba78976a889bc135982a8c8a126664c59b588493577346886a332201c027441382b906838a36968ba15274c5c7a9b21595cab7ab9c241000c4aaa92399b32baa3934caa00b0219418e54acab38243194c35213bc28d5ca5d0d43d9c4506c8f12aa6b44d26a88ccd2e02a0e6484362960d5192c8b0d50f2265713464f4a996b56f1c226c741946228bab6a715445523318039025167583c8324b04211b54c9a68b9a47c31c8ab7968a529e01c466986c000da909d8601d62d45d258d0ca01ee9440891ca8e12ea1e4d806ce689b24638824000124440c216224d640002f545742b410e70c6b4f2970a1086420b362f58f72ad804c2988ad530e8c9854024929400039080039010038c000488800488100462f4aea518930caed11346602a0864c87374f817319144e756388d2ac2b144282ad6648651c484001c80801c440024408022113314170450907343a863c2a9528a06153a89798a7610325453b7246b165074b2184220401049cd25231a2112aaacbbba00a81b111b3c55a04a2a9432b8a49bc5c0c8b9c450cb5935450154564c1662c3404672e5230b48f2208ae724d15650d4d12ca4260e8af742aed66813831c480801c408022440039938629031618aa060327534649b82c50b1887aa977a20983640c511593521043b2c84242000e220011220018cbb9b22321bc411921280a01adb4ac1148bba1b3c24550ad931c8d2bd64c58a54ab420925280007210007208007180009110009108008c60cca6111548d992d9d4d404c099dd186b0a00d5a4f2da45625d08ed0562aa2c9ec655ea38908003904003888004884004428eeca466d06b28d0f00262c84a4152e14ec1525370286b4ce2690b58473708b16508442002090003135111796933b0081489a257765243b640131045418372a686902a92867895b528a2eaca4cd0c915166630561d1c0c298485a32a6d6de5e0cd9c14929b0656a04d69892104a38904003884004488005333270c40742c34320c0ea0884d0c96e566b3166f352e20a54ca42086a159862439108281200112a06000205000204800206000a05000a0480098a88100088100222a2400022400088a901000901002229508000508001488001c84001d00800500801480801c8800048800149a4b393a226462a25554578330120468175b363c62532b02538ac9474917a6917a481b957868998242000e80800640800e40400d09a9a2134aca43b5db2d1b9a00d8219090c5481c5c23551d32cbc3c8c2db2a153a95b3cb9a49140200140200520200665568a5d99a2154c9e61a1ce5805510c85e01a8d600256ed81492b06ce129049ee49c4e5b24a5066a983224454633532559463211101a06278915170683b365c23a594ba748a9cb875b94a127b269c129020011264f089124aaa444e6f90d376d7768480320c742b6a900eb9884f2ed12756e26cb90428d43947134c54448080189353642845467552386a236a40180a32171a9bc3980659835b247994ca865c7bb184627a3901719659621262eb1a68f1ddd0c0940d04849ede312c26f231968e252958dcc856599e844d2485204002252ccc444565743282769a562843a33520190a62813b5c8c4b0425c5946a793b71a986b712a893672b3a0242000e80800640800ccaaaa2219932193bcc2caa00c83190940badaa3823b1a54134bb54dc2b954c5c89d359c5140400320400644d4c9dd9962154c9a61ce1805510c849e0180e1a9d425820a52904ea6c54ad1e469aa4e3055522233373653456a825231601a067494868105a692bac397b178647951c8acb2739842392205000204800205000a0480090a510400225450000894a4080044999ccad55a921a1ab35ada044408200cbb924146509819334a0544b5bd291dbb3da8ca58cd42a314f120200624dcd5499111a09d5908e4d5805014c8486a3200d15d6d11e6da26da4e29eea2469d8a4ea3855544432a6975849625a549201a073216398b78563049234a72abba16751284791b986c89021e26d8c8ccc8892250da3158c444048151adeb045c20cac8a5a5972691d4d5e26eadab11d162604444000282102924769844026cccae94d6738eb0cb240b0126860e29562f084d95147037936d2c33c2aa994a925423bd3a880c03190a318a383c9d2a3942b15449dc3550acc124cb5c30a6a90c46444666a8d370b5544622030eea82c956212a400864151914ef0b725668cf2330d2c73024a0900004a4919a2169ddde5126e65b18c4cc94554a0409c20c490e55a019e4611e8d59272c65edab322e8968ef2f12985596723723345529a9c8888351101a04967628118453a065bc95932b4a7a38b71c7ab692463962aaa09cd888916515ea64a44cd0c06821906d654de289c0a6da898d2e1dc562a720d5059ed92585593644835546bb984c01159786a014282a3321791a580b05840596a763bc72ac147639c48a79820900004a25353b331a12ac2d91a44308bbb80a8249091c18bb82342c5cad15cbd324e18d65cd1b295ca4c09555d9e488a0e2e66d4105905c50056928d8c831a5e14a59408151e2e6a6e1add3060eeb0f0a588849223348777a66601553241432c7a0883008a2796ac945b9681b75914532b7e0cd451911105956a98dedd08aa6c098254604dc88d40d2a61f14edaa45e12e5aa24995c62b1258 []
private def s1 : State := ⟨[2082,1792,6145,225,31],(readVec13 [0x8484222109082828412208904281840a2048c806203041810c045402901420a08502260128091048424111208884422141090844,0xc806203081820a8052028814209804a0249480a205082821408a02500a501240910484241120490146022811208884422209102,0x92048824212088a044822211088604282120a40510284141094049024412108c0450224]),(selectMasks 0x1ecffd73fffdfe5f0380 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[1792,6145,225,31],(readVec13 [0x6203081820c086023009500a405102841410a04501260128092048824212089024482221108882428212108884241820a1048822,0xa105042811404a014a0248122090848224092028c045022411108844412205090844421210505082441120850308144092044c80,0x222110886042821210885202881420a084a0248122090846022811208883201880c206082a01480a20508260128092048a901440,0x92048824212088a0448]),(selectMasks 0x1ecffdf3fffdfe7f8380 initialPairs)⟩
private def t0 := readTree 351 0x241800041100041400041200041800241400241100241200241400941200141105fb29210025204001204008ca5010024810044900004900024302400284400a84200ac20000c20004a20006a10006c02000c02004a02006a20000a20004920008910008a02001e624000928001521001620400220400920401606000204400205000204800206000a05000a04400a048009090017cd08000508001488001c84001d00800500801480801c8800048800144800244400248080048080144080244800079412200412400412800e12400212200ea444800046000845000844400844800826001044800424801024401026000024400025000024800026000825000bc90c00010880010a00010900010c00110a00110880110900108c00190900088900188880188c00008880008a00079882a00042880002900042900242880954c229cb29be2b13321221998098150c3a33823585ca532619538ac658ad93cb5592c8d3c2c9d6412c500cccc82904634246672e8e80a2024b36c7406c30f686c06e590b6f533054a8374b71290f4572f8d38244002281000a4100224080221484200ac40002a40006a10006c04002a04006a02006a40003052100162080052080152040160a0006088006090006084005050015060015048015044015090016048005088017ca90400990200148200f48100f8a0001529510000c90001c88001c84001d01000c81001c80801c90000c1415000214400214800214200214801214404a1420bee508a00488900088882f99333472825654a525444301502ba9640835c60245357217a6b98c718a9b6ab8217c97941863a9b39c1114c888e5959e15500500c862a5481229ac9602a064f19ece986de62d950669dd4d2f1eca4863995a26828225244437337380120464b899a092b3754083186ac79bb61753a961258cbaca7145c6aa2190003e44000e42000e41000e40800e40400d8a0a40090a20250a105f3244a550c688886674d2eaecb00280652f7812470189490b1436f2ce3134cb7142f2ac4d87436eb7854000002a1aa1b41a45d89335cbdd4b090abcd04304835e22b98950ba1a9542b1a15c0a1be294024c1440002c80035210007404003204007202006c509400089100089200089080089200486400d06200d06100d05400085100085200085080085200485101285082ff9333322224444014032a987603420a2344168c957a8571ba69916ba758571a698b568880888d651622111528d9d9404c108985ea0092422f2059661e8d6e4c59e9e904d5a656acd9e2e58940003910003908003904003902003901003540005520005504005508005502005501005c283100143080943040a4ccd1a4b3b4c3a91112aa9a22180c01215bb62a1303282a09cc3dd31cd0dbe430bd49c5cb89e45d649d00cc5304a68748ee86ccaaa40260ce778334ace12c06a4e29975184863316825571930944aef0530284001a82001a81001a80801a1484200a252100152200152080152040151100151200151080151040150500150600150480150440150900150a0015088017ca540801340404b40201090406b18001114001111001110801110201110401145508004094829002428809428417cc80002a192a191c4a3bbb9ada30ad400bde15033bcb033ca2891de19244ad5a0995cc541928a64c6050044a52ce88906666eacacea02c064874854046cb808a2b39714f62d58f13302d4ae4f703357133022c352dcc4a39999911123c30830091b8ddc948e161b8544aa3022b3e542cda5343c64bad32129ce0a6ab24c4464d0aee88892e7002c0488e3412a48a4ee7430cf37390b674d62d4719397522d0796b38450027d02004d01012a4081aa4101ac5000328400328200328100328080351333344442222666598757586401703226a3036049a245c8b1a79b17ac958c5918ba78915a76b5c49e14100154200154080154040150a540801340404a90206a90406a8400010c850c84a2cd555472cc199ee8195d52a421a6194dd0a06f050e4b2ae4c85d228a05d0f2602680640051a04009a0202548103548203552666688884444b0ecccae02c086495206c80522f19356ab8f0335722d56b0f6a2cf134a4720320002b02002b04002b01002b00802a92222335378b454375437013068921a602983b816bc547758ab46cc451a379b94617a59c29010840144a42002a44002a41002a40802a22002a24002a21002a20802a0a002a0c002a09002a08802a12002a14002a11002f9542001122006540801340404b402011202065180011140011110011108011102011104011140065a599d9514b089cd0cd26648e9440a064c581466d95d4e5c2ad0a32295ecd12dc2a31a02df290a6da7050400550800550200550100542c56704ae66648888aec5224226c02a070883606f4d28e4d52b914c4a313713794ceb947304af8f73c250400950200122942000d80800540800d4800054401894c14000c11000c12000c10800a0a002a0c002a09002a08802a12002c09000a11002a10802b10000a90001a88001f9510801310400245450000c48031114a4100264080048aa20001920003910003908003a020019020039010039200019100629282a00042880042900042900242880942481882500242480060a4244727711115755a96824603702351b40145ac4791501476392c8abac276b582a8639bcba36896c5a2148d508d198e111d54054048624d02951ac1169d194ae44e1e8f0a9ee2608db1e6f2a59eca48418801214804e1480126698cc88a11115909dddccc80481a45ead024d1cd09f1c10f06a6d5a216469af1aaf21560ae6960e706c2a6986bb555544433370150682719aa80453b35404b31268b7a948c79a3b9627281ac732496242000e80800640800e40400d099b9ad91232241363a4bc2ab2193e1900b80ac65c821d2e01399a3d4a894358c5954a35d0b63cc3565c4c9dd70c8003cc4003cc2003d408012c0403d202006c520940091228801224804e24204e24801212805e12405e22801214805e14405e18801214804e14404e1480121280c41240c5e51110cccc8888048046a50c0d09528d8a408d15db2ea61ec66a1596259e99ea6155da200920621328884aaa750a7506cecac80260224ed720e85160b098b48d52f6a47122774586d3650d4f372f300819881108313499a95c5c34a3b50e2aa39229b64511a1e323c0905b48905bc4d04d5d384ac409ce1440002c2001ec4001f408013404002c0401ec504a0048490009112800112200112400112400909400f09200f1140091120010a200f0a80010a20010a40010a40090a2025092062f28888666644440240a35286a684c806c410468c2f3714b16d42eb36c2b350f12ecb0f1011b311a229ac4432ba24d32809018940e382b425024db42a5d11e4b3cb190d2d9cd5e3cbc53d44d1208013204002a2003ca4001e85510000c90001c84001d01000c81001c80801c90000b9555564386777339c2a228a44486793013012b2577b5380582c074a961b478c61a924b18ab693c69cab3c65ac242000e41000e40800e40400d0911141bc31b31a222bac9b44b3a80b02a12dc04925045932be50c9a5c89bb5ac61cd8c3d18e3d4a51511280007240007220007210007208007202006a8000ea4000ea2000ea0800ea0400ea1000f8506200485201385200484a01484a004a9477725224833626639a472550120b46981b076a762980a3569c4315b7a4b2c35881a9cb1ac849cb3a01a114e8a9dd48ced1d50999a404c085246281e0f31a92681d970ca9ae097065e1168a5d66e0ef167050800360200150200332a0a00060880060900060840050500150600150480150440150900160480050880150840158800074a884009882001229450000894a4100264080048a920001129502004d0100091467464e44ca8aecf2ad1104a886d266402a025134e806ea185096b9343970ad90e325742d567928d6934f8755c5555324d961b121d8888002193a9c4d0b82b8530d0cb83da992434b5929ca4262995c3160a5804b4f0870222d6eed606488862001998b2f52a410d4516ab028017936ce4874952ce650d302e66e18c583740292a231c333bbc49ab1a1493aa0098410ba654ab9b8261062cd18bb45b6150dcc58b1a454ae5d4dd500844448ccc911209ecca51e2dd850a2c14c14661e99068c0c412dd89523296eb1c9a6c95da63325aea1932a0634a9a57598b52228534460150724189ca3720a30547c6189b3b19a5867894c1b76652823a94288009e2800ae2400ce8100254100ad4080ad8999991112a2ac2e25342ca3cb3300c0093b39031dd281319ab64d0dc238da4bad460ca452463dcc9e5114400031400851200d1408013404002a0406ac4444400010c9c99e324d0d91b2616ea885159e7040c943041d6e52309ea1ced1aa7109eea6260da0c2884a4100264080948a4a8100268080948911121a241b39a19bb2cb3dc54aa80a02912e5cc11b8248320dcd633c449a0e353d0c4dae338d45d61d20000858e62426750ea42b140d376e8730cec06a0d4aec26b304968a7122554e102458a9634092c2192aabbba193b33321c914809042b8dc5833d1ab03950c65a49a54d89c61a50c95c529264acb140801340404ac800cec800cc84cccc88891111d5a25a15d5805c048d1a00c90a41145af269e2246ad95f2a461dae9e16e54d25864002f62002fa0400950402b50202b52444488886666cad4f18b0f2c02802452f060490c86069163592af74c32af0b4cf7993750ab8730320007b10007d02004b02007b01007a9444455552222378a7696a78a01403521785042c954024816379abab9716389716a8b3ab86395981290400990200122a4800044a333ab8624864855577479629a43211101b0135176403570527c4a65c98b29482b6ac7c69824a8abc399a3aa10d8889ce155559251269a0c04c1c9466e02d4814922261cc51ab04ea5ed9ed84ea5232a55ee58a04009a020256200456200434244446726b48cec7088ad0a402c024696f40529465930356eca334aed171682a72ead70f31932c32000f31000f502004b0100f30200f293433522274772764388554b60130152198b03250a2377ac1b9846c647ba984ba96c4a968b6ac98288000588010a8100268080054080d54a1b195113d4ca14349aaab2380984293d886192a814dcd4b89a3445d60ba30d35bc1a2d65c54cc0a0800ea0400ea1000e65502004a8202a281027490013a13333222254a795794a786569b8329015042191c8c392b02390a378516a4b6b4a75c8987456a76b8c6baa619000a58800a68100258100a58080a54800010b310aae210daccc31d451489a1bb062834829b093a5ac160dba43549423d40cba3a84a088800a89000a88400a88200a82800a83000a82400a82200a84800a85000a84400a84200b85442004c410129151200ca252520801320404a452940065920065a04009a0202590206590106562d4cc5299144a8646686aaaece20a042f782f22a6c6a6af20495196590ec972168539509937146d13c490032d02004d01012c81032c80832a96686795457694443332220140132236064843042cb719a581a9785bca91b78655b839aac5922810026808096408196404195099c9c32ab2bb9294b9a221b80a831923c021b95e2a5bd0cb2c4c350ab90dce1c3510dd44a154b1408012a08056a0405664d8cd155565d91c8898e52a4d405004caa5ec0e083159685eae15922d84e51d86522f21eac9cae68a04009a02025502035326686ecb6ca8cf24450f088a70028026450d40704131369782d52ae30d72af4ed43686b2e9994734222229468333369468c8a768711127b4016540301b8232683827c91b45a5a48c697cba495769ca7b5bc3a6228004e81002581004d80804d0a99993913c21b3192b228090b8202b499535994a54bc29b0abc154a48c5aa3d5345dcd46066674f384444e88890f74c0cd2c063634028a3044c20c6526809195368eb923750aeb538cf16f14b396c754282003a81003a840039946666ec8e4445491690aeb60f630002d226558a0e65070c4e13962a9502ac972f56b8d2890cb734e540502004b02014b0101499622245a9648733267528016082345890273a0c7b91a2584ab7914655a187619ba43b398c130200489488800a89000a88400a88200a82800a83000a82400a82200a84800a85000a84400a84200ac4004ec20011c5288400912a30002224002228002222002221002220802228009e24018a0aa0100812a8100244aa20027a1000822904a004890c80080c40080c20080980080940080920080a80080a40080a20080c40090a40270a20270a4009094062092062f28888666644440240a334a6e0864086528650c2ed5730b0c334b6f70ecb54f70d2ac9100490310994442555338532836765740190312a746804270a584543b169ab52778136b268b9ab86a79bca98040cc40884149e4cd8b2222552a68559184310de1e08d0ed51804a56dca832d96626f29c25a22ca70358ca28695947723234452569a01201649b86a7940c67502b17a463b8c81a952338a297ac8b35bc7a01221c62bd51111a31c42aad213d80a048c92b04212b82c912d458b41d4db9b8b26459be360d9b23545006e48b270c88446aeaca90024032255470049216a50990b3062ec946f4ad2d6f57274ecd17242971ca34666361118375885a74b0210322846b0968863170c69137c85ab4945327ab51c49a7c45b59a018dd4d50d9528a61dd95d00500c448ae429d2201671ae9ca52ad9e298c85524e25b0ad64ea4888800888400888200832a48009c4a4a81002449b99a92ab25a42da1b3cb93321b9900b0092cd0821c3401349a3dc8e5123543ade1ca5e53c645cd165453154822310ab040009967604a8d28f0744c2c34410e20c06d97286a4f3970a2b72e84eb287614330399088a4429a80023dc20992b48d39304c58328bb082e4095bcc51a4d5ba192ce45565921ae04c0cc97779270e70e50e9348a7802e0ca4b5804d74817396754630f2b9084e2a722f094c26490d730111142342a2aa1cb1ba2bdcd1088880c834428b8596284162939cb5a656521cb3ddb1bd4a55c9b9d65111040102528820379200279100623244446888aecd4b06d0930d36a8648c2202602f03578854f208c404d38f0b96c698e2b5756b386b306f50555830803231002cc4101b99022201110645b8c454796c18213a5a0643836421792143c72a8095b6176085b049578b57c8992b9c190007e84003184007e80403181007d4911108888000234b435aa2ca9b9543b2a1e0901c00991d810b425d4aba54c4b2c653ab4da4884c0948200489524004f2200c4452a0400912888867264444cb4caf2b0f370ec86402c026b0e21884794685605094a2cf172f74b930d97352d74f8b9550332bb9a2144a449c4911d2dd80903ac8d3d8361e23db0625598cc6152c4a3ab4511b28a195b44c0690a8a6444a4c669516ad12e02a09262f8e125764a741854f026f38c936830b8d0cf7152ad6530502004b1002b3100271933332222448478a7b669856732016019459a04329c0243342ab1765891c6ba857cba8876a9b53b9c190001d88001d84001d81001d82001d4a2421999911134b433ad2bac80c00a30bd91a4d811d22011cdd0b2bcc2b453dcc5d2d5e43a91cc0c8001f420010c4001f408012c0801ea549dcd0cd89995a91cd1a552004c2a48646c1e0dd8eac2d8e232c8565e9cad59272a1624b2b1e60444005448005442005441005414005418005412005411005424005428005422005421005c29442004894a48009e28018e24018e41002621018e20818e28009dc9999a914923c5b44ab2aa5633b9b8e5880a810a0d404992b813191bcbac3525b4658a54db4c65242bce565d611200c72080131080c71040c685110c9956488ce16a1959ec9e046c804c05e5059c109a94c14a2c86a71e61aad5f32a62ceae0e5312288904009884063882063326792c4454b09294d16ad0f08cc896e6032062a486e064c14491824f596b316334aecb5396757138f1694c441031894674ecaaa988444f46a4c6f270310c4a02e182490ac068408a4797134316aced391757934e9566f2c9354c30400fb0200f913333227264989852446632016015471509372b0234c238b95a7a8965b91b87aa98465ab89012904009129490013896555438934822256774a3596761a0130612b792b5875082c078c84319a58716943aca644abc93ba2a008ae91910e55aa0d1d595d59c05009cc49e1895012c126a5460dd8c5a9661e6e8a4628ee2ea50396352222874862547666289101b0894358a037b0326967a5b124c4198a573bca71ac4b973c96181001d82001c8a2ca13b99b92b31d4a2a23009812440b1023d053acd33bdd40992b2a5c14b59d8d41cdcb481408012c0801e44d8cd48889e668c95218cc80640551d8680e140ca697261d6d89292986de0e51a225edd3240444005448005442005441005414005418005412005411005424005428005422005421005c2a2081844a544004f4200111200c11100c14020111040c118001112001114001111001110801110401114004f1200c5c5088d54d9a68c8a15e12219a96680641d0604994a62c149809b25e0ec531568ed1ce6b1ef2a0e51dae8888800888400888200832aa846e52c66688aef6d2ed10af7550803204c275040a6e16e914cf7842d530c5734b9236683128b79494c44200444100411544004f2400c32200c31080c11040c124004f2200c4e6565088d6898d1561a2a0cc9c048105c725c24a81894d26e1d5aad0eda520a95a27186cdea1d66088406088206022666452ea8cc494ae8704a640280ce230c126d560550693512a8eb6f0653568caf224b567924249194cd5e14a22b108d12999ee6465628441c0d48a58f1a06c4e98660f302c9521d1e6b2f2de8151c9aa62a0904060128886664446aea8b26c4e886402e10c2a2d00852086e54652eb194d77147292f712eb74cb572812211993ab3259aada39b430c4082c9500141e230b418ba48c34b9052a1c5e564abe55bcadbe4c04cf5084aa90aecc6a646934040282c46e7920f0ad94e012ac9025268ae3936550d3695717512c003 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 7 0)
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := [s6]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownNil 7 0))
  clear h6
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
end SupportCertW13_H221b

open SupportCertW13_H221b in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H221b : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H221b.solveLeaf _ initialCheck_H221b SupportCertW13_H221b.v0 L hsize hlin hL3 hhas
