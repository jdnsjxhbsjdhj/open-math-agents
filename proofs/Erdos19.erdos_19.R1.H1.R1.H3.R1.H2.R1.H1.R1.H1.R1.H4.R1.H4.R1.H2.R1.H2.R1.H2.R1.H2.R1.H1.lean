import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`n = 13`, 1x5+1x4+3hit4+disj+no0).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222b1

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

end E19MaskW13_H222b1

namespace SupportCertW13_H222b1
open E19MaskW13_H222b1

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
  let o := m &&& 4096
  let outU := digit t (o % 16) + digit t ((o >>> 4) % 16) + digit t ((o >>> 8) % 16) + digit t ((o >>> 12) % 16)
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 800 then 38 else if m == 3136 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 800 || a == 3136 || decide (rank a < rank 3136)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 800) (hne : a ≠ 3136) :
    rank a < rank 3136 := by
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
  (s.fixed == [3136, 800, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 3136) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 800 || a == 3136 ||
        (a &&& 255) == 0 || (a &&& 1) != 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 800 a) || !(compatible 3136 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 800 p) || !(compatible 3136 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ Disjoint t₁ t₂ ∧ (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧ (∀ s ∈ L, s.card = 3 → Disjoint s (b₁ ∩ b₂)) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, hb₁5, hb₂4, ht₁3, ht₂3, hb12, hdt1, ht1_2, hdt2, ht2_2, hdt12, hall_hit2, hno0, hother3⟩ := hhas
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
  have huv1 : u ≠ v1 := fun h => disjoint_left.mp hdt1 (h ▸ hv1_t1) hu1
  have huv2 : u ≠ v2 := fun h => disjoint_left.mp hdt2 (h ▸ hv2_t2) hu1
  have hv12 : v1 ≠ v2 := fun h => disjoint_left.mp hdt12 hv1_t1 (h ▸ hv2_t2)
  let partOf : Fin 13 → Fin 8 := fun x =>
    if x = u then 0 else if x ∈ b₁ then 1 else if x = v1 then 2 else if x = v2 then 3 else
    if x ∈ b₂ then 4 else if x ∈ t₁ then 5 else if x ∈ t₂ then 6 else 7
  let S : Fin 8 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 8 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => univ.filter (fun j : Fin 13 => 1 ≤ j.val ∧ j.val < 5)
    | 2 => {⟨5, by decide⟩}
    | 3 => {⟨6, by decide⟩}
    | 4 => {⟨7, by decide⟩}
    | 5 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 10)
    | 6 => univ.filter (fun j : Fin 13 => 10 ≤ j.val ∧ j.val < 12)
    | _ => {⟨12, by decide⟩}
  have hS_pw : ((univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint S := fun i _ j _ hne =>
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint T := by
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
  have hS5 : S 5 = t₁.erase v1 := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt1 hx h1
      · rw [if_neg h1]; by_cases h2 : x = v1; · simp [h2]
        · rw [if_neg h2]; by_cases h3 : x = v2; · simp only [if_pos h3, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt12 hx (h3 ▸ hv2_t2)
          · rw [if_neg h3]; by_cases h4 : x ∈ b₂
            · simp only [if_pos h4, Fin.reduceEq, false_iff]; rintro ⟨hxv1, hxt1⟩; exact hxv1 (mem_singleton.mp (ht1b2_eq ▸ mem_inter.mpr ⟨hxt1, h4⟩))
            · rw [if_neg h4]; by_cases h5 : x ∈ t₁; · simp [h2, h5]
              · rw [if_neg h5]; simp only [h5, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS6 : S 6 = t₂.erase v2 := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt2 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt2 hx h1
      · rw [if_neg h1]; by_cases h2 : x = v1; · simp only [if_pos h2, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt12 (h2 ▸ hv1_t1) hx
        · rw [if_neg h2]; by_cases h3 : x = v2; · simp [h3]
          · rw [if_neg h3]; by_cases h4 : x ∈ b₂
            · simp only [if_pos h4, Fin.reduceEq, false_iff]; rintro ⟨hxv2, hxt2⟩; exact hxv2 (mem_singleton.mp (ht2b2_eq ▸ mem_inter.mpr ⟨hxt2, h4⟩))
            · rw [if_neg h4]; by_cases h5 : x ∈ t₁; · simp only [if_pos h5, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt12 h5 hx
              · rw [if_neg h5]; by_cases h6 : x ∈ t₂ <;> simp [h3, h6]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 4 := by rw [hS1, card_erase_of_mem hu1, hb₁5]
  have hc2 : (S 2).card = 1 := by rw [hS2, card_singleton]
  have hc3 : (S 3).card = 1 := by rw [hS3, card_singleton]
  have hc4 : (S 4).card = 1 := by
    rw [hS4, card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, mem_erase.mpr ⟨huv2.symm, hv2_2⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨huv1.symm, hv1_2⟩), card_erase_of_mem hu2, hb₂4]
  have hc5 : (S 5).card = 2 := by rw [hS5, card_erase_of_mem hv1_t1, ht₁3]
  have hc6 : (S 6).card = 2 := by rw [hS6, card_erase_of_mem hv2_t2, ht₂3]
  have hc7 : (S 7).card = 1 := by
    have hsum : ∑ i : Fin 8, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_eight] at hsum; omega
  have hcard : ∀ i : Fin 8, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
    · exact hc5.trans (by decide)
    · exact hc6.trans (by decide)
    · exact hc7.trans (by decide)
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
  have ht1_S : t₁ = S 2 ∪ S 5 := by
    rw [hS2, hS5]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = v1; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hv1_t1; exact h⟩
  have ht2_S : t₂ = S 3 ∪ S 6 := by
    rw [hS3, hS6]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = v2; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hv2_t2; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, hg 0, hg 1]; decide
  have hf1 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, map_union, hg 0, hg 2, hg 3, hg 4]; decide
  have hf2 : label g t₁ = 800 := by change encode (t₁.map g.toEmbedding) = 800; rw [ht1_S, map_union, hg 2, hg 5]; decide
  have hf3 : label g t₂ = 3136 := by change encode (t₂.map g.toEmbedding) = 3136; rw [ht2_S, map_union, hg 3, hg 6]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 800 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t₁, mem_filter.mpr ⟨ht₁L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 3136 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨3136, mem_image.mpr ⟨t₂, mem_filter.mpr ⟨ht₂L, by omega⟩, hf3⟩, rfl⟩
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
  have hm3 : 3136 ∈ big := by
    have hr : rank 3136 ∈ big.image rank := by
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
          by_cases h3 : a = 3136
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
          by_cases h3 : a = 3136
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
            have hc3 : compatible 3136 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
            have h := hcover (label e A) ha_lt
            simp only [ne_eq, strip_zero] at h
            rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
            · omega
            · exact (h (by omega)).elim
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
            · exact (hno_255 A (mem_filter.mp hAJ).1 hA3 h).elim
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
    have hc3 : compatible 3136 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 3136 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H222b1

namespace SupportCertW13_H222b1
open SupportCertW13_H222b1.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0x8c9ba57642130b98ac657413208bac9567432109ba8c567432108c9ba57643210b98ac65743210cba8976542310cba8976542310cab9876534210cab9876534210cba9876542310cba9876542310cab8976543210cab89765432109bac8567413209bac8567421309bac8567421309bac856741320c98ba75634120c98ba756341208ba9c567134208ba9c56723140cba8976534210cba8976534210cab9876543210cab9876543210cba9876534210cba9876534210c98ba75643120c98ba75643120cba8976543210cba8976543210,0xcba8976532410cba8976524310c98ba75642310c98ba75642310cba9876543120cba9876543120a98cb6574213098cba57641320a98cb6573214098cba57614320a98cb6574321098cba57643210abc9867531240abc9867514230abc9867541230abc9867541230cab8976542310cab89765423109c8ba57642130b98ca657413209c8ba57643120b98ca657431209bac8567432109bac8567432109c8ba57643210b98ca65743210cab9876542310cab98765423108ba9c567431208ba9c567431208bac9567421309ba8c56741320,0xcab8976543120cab8976543120c98ba75642130c98ba75641320cba8976542130cba8976541320cab9876543120cab9876543120bc89a56743210bc89a56743210bca9867543210bca9867543210abc9867543120abc98675431208ba9c567432108ba9c56743210cba8976534120cba8976534120cba8976543120cba8976543120c98ba75643210c98ba75643210]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s16 : State := ⟨[4354,3136,800,225,31],(readVec13 [0x21810a08484221480a2050828212809204882420c806203081500a40513101820c086023009480a1050428114049404902421208,0x1500a1050428114049804882421208890444221110483041420910446803081820c086022c01440a105042481220908482]),(selectMasks 0x376fcdc3fffdfe3b8f80 initialPairs)⟩
private def t16 := readTree 594 0x12080052040144525408005404014452a40003a10003c04002a04003a020035282900082880288a0c40020c200a22909200109100511485100085080288a442800442401445224400224200a22422224c6c4445270e70866eeea02008a2c26ce052b04f59447351896b069738acf172b588f94d1728d9750188889aaa999a2223b2bd00801134d8aa881d21a42a1c5395cb63cdb5461544b5bbc634d61244cd08a10008a080288b9ba3c8889ca1aa2c948403188533c8ae4a94e50aba9a5b5392541631d921c3dab4514b958a4b0622226cc6664444a802008d0a3624c07126e4c47314ae996f388b7514f2ac9590a48ed51c24488004251420010926616a8912222444737c401003552467ab0269465274189375bac91853ab91b6837acb89b38ac9a0c4444d98ccca1c989804011154605980e69da60e9e2ca52965d2098a5e96c9d6ce690eca4031111377535344457601002326481771034bc24749ac568b239685ab5a97689b6a55289a902844458d18d24d1d1a5c04821494dc5987282d254218ed261ea52a1d4aca4e9e1ecda8a17248448800448401445142001141005114422224e8e4445092a6a802006cd0e2ae204ed330a535072d68b6935078eb58970c6b68e865953018888ab91991ab914b808023430a8e501d4259cba944a3553a4b294492b9b5245ba921b6480622226c4646704ecec0200e8aa342cc072b076934516f294a85134ea70e944d316cc86572008888912133bb24c919818032a4398d1083c55ac8d234dc2d3d2592cb42cb3c59a5912b3dc90922140021306f292c97422c2444af4e6aa04006242b052e18b1082e3348d3876b97074ec88d64a758ed312a8d7400889912199c22a3ca8a400803133928b9081c4c351d5c252b4ba4c3add21dacad4da14b59c4a02224666444a8ecb172acb60214c84032266e64104f9528ad52f70e8b7530cb02ce914a70d8493045503cb999c2230c309a380aaa11151d039b1c04a5820c34d265ae0dcb9340de34dbac3b4e14b0910a001109005119610222333968585501b6444013782a90452a63402c5452798b156a16bac897b86197acc34b3bc74a0088844450d50dcedcd5de49a8a802449062d5e5e422550c2a1ad8ee14128e1d1add8c51856e509963417333856578241a2220100543a939b7a0326b282c685147ca456718ab168cb594267bca99a1214400212922140021248aa4222444490f2f2ee90d06c88020066c30ae300494a4f944e97386ca90d75386af539738314d26ad750099989110888a3b1323b5b2c49c528001c9a1620c93948cda338542bc2a5b33d9ad345039428dd4e0444462226666aab0ec2af2e9002008a4c74422a0716c552b74e912d8f18d29751378f7358ca94653c188891111999aaaabcc3b0ba400802213190a9081c5d29cac53b5ce23c64b25d53dcb64d635a542cf030a6e74aa4490a48ccc908b34602002e7375646c0a84b0c4714a36f388f3596483315192d4e6ce99402488500084ac92b31111999c0cc8ca3d00803a30d9c934811c49a1b32a4563dad0e23dc43d65ac629122bdcc0628ea48886cd0c22a602006a4528d6ea2092d516c4712ead4e3570705526f568ab18951809a13ba2229cb41b09a80802a915258bbe021c1cbe45b493d2c9c50a930c5b4d32134a54702e0ce64452e6b40a3288802914c648d174c2e480a41472a370f96e730d8a26f2b1892b65924214400214200a22910a00110900511489100089080288931b1088911149c3ba3bc9ad008022ab0b38c014e313e513ca59c52c1dd2a4b1c54e2da389dca645d006aaa62226668888ed0c0200a44c82b632069508e86558f12d772d04f94712f4ce2d124b57241cc89c43599911223c26300800a92994c4481b3cd412b5a52e1bdd0be2a320de353ca1e3d594b0899188444888a11e1e15252c040194d471a06809a55cca0e51f2ad692ce5f192adf21f0e64caa268466641114443357575010062237416b1a049883a39a7c25b8c958b2a75839a754326ac8c1044488891111e55d629d5a55cc0400d89b08688411e62912a5d4e9ae166e1ab0dd672ce1a2e0d2f28050e42224448f2b0a8cad4886640200747522d62c04904ed66f9516b290eb38d749394a4a2f0a6e533c309b0c199a223baa92d5808022942cdd3c281a3bd1a130c4d5e50dc94328cb61bbb311a5c80e2222d0d4a447888aa46e9374ed486f0d640200856322b380b2eb75054ec71792b94ed069746d8e99650724914b6c20c400212909200109490a2001094910a00109491220010945080042484444998888a60dd4d515c040115460559c09a4c9b289e6ce1294e25eaf118e12adeae0da532ae703111135333322225455010048661215a03872c952385b476a9798a54a7964b87a9b6342b9920c4444d98ccd111159a404009496ac59840dd21190deb1662c8e62e9e61caade2ae570925e48366163223339a475481701004525c76b2a03963a2b6a915b7481a9478b5641378259cb83c9940c4444d90cce121d59a88040215164859840ea4dda0d27169eca91eca255ead0a5f0aaca25e501111123422223769883976bb94ba5000261841729088519a374c6b5b87653475c3a643a7835c2a9c10924909c08889c2ab99ad4aa82302393c011de48ac0150e59a3d344d432495bad49ade3b51b0d94e0622286446670c952c802002ea5470385006f2844ef0d4a936ac937194d3748ac72aed51824488004244444509cd112af0908a24c180195d72448841216d1c69dad24e161d58ea6cf1a9e20e48a6a32603111137733544456501004232697147103a859248a52b6c9a98635b8a6975c76327b98a0c4444d90cce12165e00400958969c51840e2668e12715e8ad924a16dee9a5f12208eea304a95b865523331113393775448017026216341b99570450347258a69c58a176ca2b899864ba87bc4a0124428004244448cc889521c2124181d246a950c0c860c58b25d6e49141e2ada91ed97006171d1a00e1af1e601113273332464866670100452582a1391037c793a92a4b587b7684a149868592b65b7a8c04448cc88951d9521d5950042991c826c4cc4c8214aa515a5eae1d16ae61861d22e4c9af26482221114354373876b77925a3ca00292114b5798619546308ba43b8a0566758846176c088e14443889b3aaa923b12191124b008034ad64c08a83941942d5ca651b3a5cb9b560e352194259259e4f08ac08a4448ac2220d2a8a024e26711796352c4a0400668d56f134a70e8d68d530f88b24f1242491119c8d94b4d3baa308a3c222219c8080352e54188a84a39a139cd633adc0dc1532c4db629543d9a5ce53063084cc6666b30b52b108aa02e0284566c94d106a04a184ae329979234e8f172d5592c8ed672c309c43b4aa92b8a512221c9980803a9953422c101a59229cdd323dbc8e30b3cc14d8d341e454cc1224ec44488a72ca22aab5046020092e96e7974204b04c850f526d794d16722b8e2d4f06b0859302b9289111999889b43aaba4c80803a3235150cb01299a9ca2bcde4558a44e63dc5346294211d4c090a2001094910a001092c712662222498b38793113333015047a3a619619230820b2548cb79a8957a4bcc84b565c677a649a009e94c44cccd1611e51951004009d8984ea4580d0a29e6521e94ad32166e16c5aa29f16cf26501333122111154776594545b93aa36400293829617285197546c0b8b4507a8648bc7cb2861c096099dd1a90d1196146697214d404c1ca08581d2b2114816f0986e5ceb16244d90e2e9a6e525f2e60456494b8237816318333246401007292a935a980b36857464185972137b5a416ca98b5c2c57a9811d11b9d92a333b440cac911008024aa4dc563c014b13b131b8dd229db48ac2289c6539d4212cb04422286a86e084c90f2114f66c2062522d6a52c53481670eaa6940f0c8eb5150d6eb102a2213c2c3b1d38888ccb22a929abb5900803410dc20dd0433ada6293cb61d5cb1e3c39e4d152159c9cc525614200078080054080074040068505200105100511418800418401445212400212200a2290a20010a100511222229473a7aa41113383555b6970300615a2395a58b1c21a84b9167c976cab48c387b469874c95764b2a80000cccd960888918d041060e41e9ac46008e648a564a2992e1c55d45ad22951c2da0d692cdd72a70000333365422227457417c13909acb11306309292652846785acb754ba8166415b78a8354a72c89c12088a49b222211111b5bc0ab559a80802cbc10e48a41253923529be5c59b2c3ce1b565cbdd341d294dd20664444a9022228a81880c5273516e00c624f224aa254a96ce10e80b6d1490c756e6982d05528214400214200a228d554c444cccc888a51d91e11c0401499b14468ee0ca48d2ae59f21e12a5af2a5e2f119f12a114b278466241114424892979b75010098535169154b63a6aa8c3b527297a83b5b26837c47a734c292069190d524a8ca15845151004014d8ad06dc720a5892960d9ee5e96498e20e6d5e5eae609ea5049092001092111145222333376bb8a562474901007368a1b4129532b326a87cb959564a8b749c5786485ca279c3a20000090a148cce109c2c2c69e51aa0c4454251e6c164ed09a0eb14a02d9dd950a1449da99f0ea60000032326324415377cccba87956a84121c09579b7904c53214a683265a84168076b371a278409a0985904888ccce221e56d125004018d566da288908dcd051e72ad546de5ab31c6a4a29e5158e26041111453434453a938539a6466c22acbab6017220869130142640ba6a59cb872738ba59437b59c9ca7585876cb2301000a81000e80800cca41480041440144506200106100511484900084880288a428800428401445224400224200a228a10008a08028890888933211114c23b1bab40080192a0b30814e435d554d9ba42cc53ade1ba2c4d1b3e4aa5c1a55cf04cccc422444488888762020064eb2c2204a908ec90e6b3578f596a73031526b318eb546d0928188889aaa199cc23c24bb0080119328ca881dcbe5d5cc13d23545a33c94a541dbd3242a12bd4b0c6c2d07227026a2a564a8a08004d294c52a10b6b0eb66294ed27596842f02f2d476f950246f930088aaaa94413331a2b1a4325838010c9b0aac0430ad4b211c3d5cbca5e19553958a53e5a1c24954e02220000666ca9084b284a8cb2275976522e02e71260d2ac90e5748a550d8f08ad74e50640ce19538108cb29b15912e542b3343941aaaa2200800a1be0b34012a495452bc61cdcd939d465d0a63cd5be19a4d5d508510008508028892a2908891114a43bbbbac6321b50080491b0ab8e015c2aa564c51a5b5a1b54c2a434de51b8d5c1cdbd20660000444a8f0c26c28ca72254b690346009246e1328acf1974e8374b0cce58a70f404d0b7282311119747a478232466ac5583332490100492b816610a533a5c74a29b8627c4896a5879b3285c7b65b73a810a2001090000332225478461461653912acb85130430923704945687cba741ab586572c6387a0268b5941984515ccae1ca514040118cca459c7022c9b0de289255ce55214aa612c56628d1e104188004252124002129214400212884444990888a51e110d121e54e80400c956451840a9a1eea2569ef0d90de7216df225a195e6d0ef2a883111135533398744a84601007322651c51039b87aa94287b6b87a6492479865463b925ba9000008cc88921d9a05d8170641692c506408dd88e48e5d16f2a05602988df22e985e14e9532250000233222548715491615490aa5b7b19023862392c9a518b74684576ab13802746813c67349400008cc88951e055245c57242a82d4c6408e18a50b25145f2e1a1159eac69d2e0e184958e2e504895ec84c888959e0d9990611110c0401c96652daa0090d9a2d66861f0594dea1ef24f2854e4d1e267833122111478667863547935aab702043129918029745cba8057436a3801678b42152a48c0cc4884451da19e58d71e4d6aad00824c4a10640a5d172ea019d0e2959e2ca01445491e3044b0e4a24444ac76630c8f28888660201055328ec360486c774a36f0d2ad318f7426b93194aec99474019891088aa438348282a49d51db29021893b0a494c285a3e3522b45b82c18bc510b13dc60e222375284a6ca8ca530b06ae96402006ec5142d62150f96cc528a6f88a79304771289856b2b95294020a40020a200a2283100083080288a424800424401445224400224200a82201882401814400214200a622222444b0ec48a70ccc60200967430438524eb30b296f4730b6f468ae6d0934d58b64c8f352814200109100c09081212200141080c41200c3118622344343ab40105120248c24988794917365a8c9a57b3663154768b3253769a840a10008a0802848809091000890802a0880618b4093922219d3a0080092924592651ac24b09ac53dbcd3192d0b39cdc1aa33544dc212f22870ed4554c428e4444666020aa6099346e46c517718a2ec8cf22916a2d14b38d68f485713342224b513bb9888dc92d12a19980840b013a09dd1b9a3c13acb5e2b14e45595ac5634e249a2e344d022231568726aa8af2ecc667308e020090a4c2ac2c7946456f308d8f53196492748ad24f1746f64b3c0a08bbb4c512a329c8c99991111a4a4008033aac0abe19415165c9d243548a5e32a45b56544bda49d395312800032400032100032080028520a4002129062001094909200109490640008620008610008540008520008510008a20013926466211122228487b5aa6c9010037516a16028b5298a8249c5ba73843c9756a349b57184c96347aa003200043080042a000429000428800548889921199c24abc2b88080321398c1601b29245d1ac3d4a5b42509e4b542bacdbd14b12dc90190002188002184002150002148002144002c4444c890cce611692255c0401849cc6cb00da496ae8d26996e1d6125ead920f161d24a18b2e500c80010c40010a80010a40010a200152222644466712c8cf0ce0200284e62a560730495944b0d5298ed2f0956ad2af1694a70a779243330b9bb91111aaacd505b2c4db3a26009220982b53e514a012cabb9dc0ace5d34c24dc1e509e5b41c13d55090640008620008610008540008520008510008a200139211123552222379834638a9010041865135c027982bca2734ba695376c9ba49746857a6b84ba69a03200043080042a00042900042880054889921199c24aac3bb808030a1398c9381a4155d1a42e4d5b2a309e4ab3ad44b94313dc60190002188002150002148002144002a444c888cce25911951c04018549e04ca00e54a72896126e99d25ade295a92d2dccd69f230483200043100043080042a0004290004288004510009c93331088911119999bac3a80803222db08d0149c4991b44be22dd3c2cda56544be2bdd41a1564c0190002184002150002148002144002a444d918ccd515681e4060861880c55a54c291654f22e9d249d070da90a6de51e89da6e280c80010c40010c20010a80010a40010a200162226448666b29130aca0200e2a4c6344a06f4517468b72d14f530f698c927908c4ae499182011117636574697b779a588844c6a801324328917b1b0a45800c827b693c564ca9b62597a96c5327a458a821d1844ccc926554615199d5804c188896a04664ec21c2590a1f2a6dd2acd6d91d6b1d22e8e5660932331785566cb94115373753849942560100426a8311b057935976a9854acb2b7328ac4ca79bc62a854672ae1249249044450d8d110de57325c2a261198806088d4187185d208282e5a4e96d9d21e4eeaadd6096de8f1216a6980a20011222264c6670888ac84eca60200b1052632c206928ee9750a84f6c367556ea52ed51244b51724051000890003252332487c72866789510ba4b94160350938171a8132687549247ab59c23729a568645a9602880044888993199ca222b242b2900800ba9540cb601a49bda1b12a43d4cbb5412e55945d431459bc9082226f44666eb50ceac24cc92969402005686d02f8206c92a7692f0a4d8b4513530ac50b4f38927974429111c4c339347550a64095678682201322357b514c18302b4058c49a756ba7684986a26cb79a6abc8a2028800448899119db3d22b243b29008030ac12d099401a49c54dcaa53e323b4c15ba9a5be1453dc609545526f11288888ada1dce1192cc0400c55e1172e8120989491a5ec70e1c5a0e5eb258da6ae8d64a800a2001122264c6752e90ac90ac8a4020034a65702e5006925886d2a96f948ed304cf17134c6b7951c20888a922492c292adca23543b19808013c9b48ab8825ba19ca2d133dc11d33ac36154564db51c5a500c222305291548a66734b0ec44ac9360200e846b427620f4c7994f712984cb136f8d92f68570b2479094820c400212909200109490a2001094885000849088891b11111cc3bc2c55aa2c808021cab0c308163d11e5151dcba32bcad41da4235bce5ab4235e5008e4888c44cccd199a4488804015e1710a8500da1cacdaae2595d1a1e9257269ec692228d664841222415144178720200386356b275a0439584a914a263519678a75a98c16731988403200043100048a08889c9a9a24359113a280801341d40948823b5bcaddc51a2b3a343acdd62d13d42994db490a226686cca94488a22ead320200e6452c29020cb28f1524b734f0ca94c77708e5157874e4772c26162812223333477359568560100426953678b02838273c1954a7cbb16594a874a1cb5964a879803200043100048888991199cc2433a3008028c11348a9481bd919d3cdc22d32433d4daa3bd23429a643042864242c42ab12a88aa16068d5620e0a86694cb2f66a184d0f63242f340d1350f1854ce4112c3330b9b91111aaacbb855ac4d33226009220c182b3be514a013ab49d40ae5e55cc24d1e09e5d41c15ad204aaa54844446c66706d73674f2886e0200e30d18b08a054ec6478d572298f4d2390f7379428b08e54748256666a5952443211194895a4223701004353ca61170562b364c7a9cb4822b57a8987b7ab89358b92a021d184ccc926554615199d5804c1890896a04664ec202590a1f2a6cd2add6d9eb1d21e8e564854080054040144506200140a002c08802852001412002c10802d08001e02001502001d01001d1484900084880288a54200465080045040154040464880044840144240464220464280044240154444469660ccdc88892a540400e1887284d8a4ad08e9611e5aee69d9215e2e51699d5ad2151cf260211023124444222286cc86e6a2ed6ef2514960124a24cf22ead2a8c75017068d6194f086b6e2146a6b14134111100002a1b2a1a0a920b5e448c56480b9284b6130294c2a3559baa0b9d4321b53c65c1ba039e5cf116ea2224aaa9488b326e906666a50c020048523922ea6cb268cd0b5857314568ed96d152ef83156e74d7502542004650800450401540404648800448401442404642204642800442401546604d984cccd1110a9c04021194e69b0d95d09206949e32f2054ae5d865e8a15ee6a890e64021102312648222264cc64ecae98ef29545000029228cf26ad2a64d1596846ac17150e6a4f162eb6212411100002a1b2a189a48aa5c3c8d53e2809118335c8144a28b9d43522b645ba9a45bb6411be044c018800502800b02200a14800504800b04200b80800540800740400725212400212200a22aaaa42224444888906e2b26ec6f40201084ca22854ab94995172ce6f072d97472f590d6f6d27927857482aa908891112222530acb29b2c00801a143288b965aa23c5649db44b1d3e5cbde51d43cb651a144e0aaa422244448888f308ed0e70a0200744cca2284b68a974e7390cf192c77593174ce6f730a74593806200140a002c08802852001412002c10802c90000c84000c82000c95854271126666a52cf6eb424aa970d2a020048cf4f026af0786b8392d456985728cf52b704e90334cb670d542929c521999d93b4ca8892aa45008012340ace09ab9cab9bde341525943d32620dc14b3cd44d9b4e0a81000a8080288a5480007420007808005408007404006a505200105100511418800418401445214400214200a22910a0011090051125455211122229487c7c9c476673b4010038615c16024659ca24973a8b6948ab37578b9ca437a196b235b8ac110888934c9111199bae39ac2b008021a3c8bc881541d91c32cd263dd62433aac365d2dd4c33215bcf142222c6cc712688c72e02410ea4a838c3941680946cb290e5166eb527314e4f26cc508b1c224400224200a22532f24cac444958662226eb602803650d22d944613006b498f076794cae908f156b928ace57315381b3331888999a2243c3808012292b308c81aa33a4bc5d62954b92c659c4dbd563c411d64709d1e212888ad9558625849950cdc0400c8e6df2080926e94c6d972a521065d699b1e92062ada50ead6888aa07973338b461861347015543221ba0736380b0b5869a42cc214978684ac69c759769b2921221400221200a232c204506672d0b0aa032c888026f405788a4cc68088a4f3162ad42d35916e51436f398716756eb381928888992193a23b2bbcac52358012a0dc23c80ca9b01545d91d28635439b13c0d1b60d4806660000444ca988d388308d2254d2a624600e65370128d8eb1756a834ed108d634af014eb072c59919c4235393bc0888b2a1c32cccba80802510b98c5034599bc9634da2d612bc9da5ae2345132e5acde3d5083100084a485100084a446466ce2c4ccf30a82c228b698884602012a49062360c8e6d476eb19344f38d4b0990f356b570f857351501088d94d11111999ac3b4c2b600800b1a450bbd8131a11a32d4c5bdd4263caae4d2e5ca31a162cd0244442662222a8f76b72ea8b124d57280045672e2614338ad0e81548ae0d70af9507078a6c2913438ba2324449999a229c9aac39580800b392d3a34842da1b949ae55c458d22d894b555e493193544e06f242264488a84c2af0aaa51260200ca6919422e04b2e972657518c6f0d97342b39358f064c917382749274222765561988165433301009263abca38027b8531765c9a47418a596c149abb24a38cb59a0ccc48844551d96319596c0c2ac51040cc8b08422a515a5eae1d16ea6199e2aca09591e6384a8884ccaed46502222b368eee86a02006f043483380f3194e4cb74791166d2ac655724934b6b0d89402252bd3133589dbc55428084cc1190821ab3021b5145e0b9ca90b5ba543ad9aba3d92a4614200078080054080074040068505200105100511418800418401445214400214200a22910a00110900511826664111238827a7454462706003c1b6419874597872a3659c435a298b5ab97c239c1ab5253b89c11555504451110889d85d80400e08d9705526890a69cee1b2a5ae0f1de0a5a9e06e594d2b2484552541114424782676a25010073836511c49685a27a8b3c9b8273a96a29b5c749cb2c34a9940685190d524a8ca16184515dc040150cac61c722609e56b19ed1e96c98e58e6d726ceb1b209aa60222111165400007457437631929ac1b33201290650846785acb754ba8366435b78a815407c68980000008485884cc5111ed99a221e526a98d54111e602cc1086b2cd486d4eb1e1cac69b09d60214da7841111432424432552a22b76499937b550100658a91281435a59c369ba87b24a769c36c87ba3cb7827569a8301000a81000e80800cca4148004144014450620010610051148510008508028892a2a908891114a43bbbb0dc5b21b6008021932b8d81642bd5cc51a63424e51b2bc34e521bd0cc5d1adcd404440000222a90e8c728a49172574d22a64005832e334a8f076d690cb4e690f874e716800d827301110000088b2a421aca1aa32c90d605d9938138c4b4ab2439dd229d4363c22b5d39c0980b8654c118f106f8ec4f33496952caab93408004622b09780cb313052c76348f16c546f44b6c8e2796c264b3c20c4002128562a849c444661acd5888e28cccd11008011c57289e404d1928a16dda4a31aa6d65af21ede56314d2f2982220110005478354c3535492aa2cb613201990679a53748b67456ba835748b18730061b890084444c888da5cd6155d8cd11004019ca160550408d164deb1ae0da6092a6d9f32ae25d6924a58414800414401445062001061005116656ab8745481111659483782229013224a06110826c4c75ba4395c97b3a8354c87963b957c69ca7a0045449090da5c9658da10c8c14015068466ce0de2099e6f2ad30a9da58ed61dd23098a69a248ba669598c798799666a7a422221b0501843076926a2cc598b31c4987a5b3114538b7453ba632149c24200064100048a4905200109483100084a485100084a4428004240888804440001521d9d9a5d6170c8ea050c984a80d25ae0195e522e9d162af266add59ed7104186f288214442133122218673844c90b0a7c15043343207564891658a72a769819ab65768b93a6529a9610c9540000c910ca062150d545daa42c05600e114705618ca9272f09a5ead25c98e9f2c89a6e26007310110630453448559c161272a61bb2741556284951803679ba0479369a34083c5a8b3809a9810821081881084394c3bba59b32cad618b2a41bc12d35c300964a41904d45e24a0138598d2363dcd064a000064865096a36ab22d472ce02b00568b2eb2462950cee563146908b4f4c48c6191838e1909199ba222b4432b291808039892d21401cda421b3ade24d48b42bd1464d2b4d35933cd4c08accd2288904444222ccac86514020106e74c39408a4524970cb2f959712ae31734ae75738472e93c24288004271489044ccd69d9ddc660a0a5180401cd5a09c680cb08acf166ad1a2ea196711ed3106561926e0e70666113574779496352620100351422681709b2a72489ab3c5946873c389a415986ba758c0444a94c9dd0d0d960e2404015890a052c419e6de508de16ea6a2d8c97215928f0e6d5e3049248222286c68886f2a0b341992e8cc403044c6a02ac2a805572d278f6d090f277556f184b14e7891793440889911a9b2222b24bb2d100802bc314899481a41a5532a5bc6658bd5ba9cbb4549145cd48004420e0220ac82ca8489730e6574c993064ae4e2874c6a02f0d720ad9512a0297530e3013528088995199b2222b24bb295008033c29289d481a41a5532a13dc4bb4514e5a93d89c945cbc8042222a444888891112c46aa6c020072ecec30a20529094b394656e6b5907374d4b6d8e476e92c0088890001231999a335a3cc41128ad5c945289b8e0295302135cc63b25d3ccb859a64b41c6304d083100084a485100084a465664112444958ab8b1a89835460170392576b1964a0c0a4598ab273857c23a6839bb5178243c26a010c954000c910ca059ad165c5669b08c0558169306d214d20a5ea48ea1d2e419dee081a1ea480731010630453c425789666279acb03527415a62b8567031489a34780c984131a95b18b6a922155aaa1b264d1cee5e1ceb058140085509d6ea41aae27121d944cac8f211c4e91a721d8490e5810621010510448c466449b3265ab403736226a5492435173ab0910b973589a87851a971b8920000008444958ccce15a246e955d329848e500dc1c59419e09692f269509866f20e10a68e3186604b546ae2a844e222910849476c4ee6476e020cd0a142308e752598b536c4f7278e4a969318d966b3051379542cbd9c1cb5a088a3322211129d53c00802b191388b254a5141cadbd654b9c65ae45b5c631bba2954f0905200109483100084a483200043100043080042a0004290004288004510009c92aaa908891114348a220080339a288a012c1a94c633d9d43c9d365b544a3cd23c191bdcc80190002184002150002148002144002a48cc00009959d2660c6194a68dc26d921c04a98dd1504c99dd146694426881166a080c80010c40010c20010a80010a40010a200162ccd022286b2e20a8026448604d436d00f4d6f30a87538ea870572af438ae8b316d08064000862000854000852000851000a921300002166453383a8602973903b6584042761a9551a479267594a15b12741b282149c8868d5a6845512cdcd600400da10886d419252f05aa4de25cf15a919ce65e2ad560ade4823144757560000c41a15b32228488a92c3400489121647936ba535b19a67b750635c790a76296124646607124b3711165263cb82457013aa04526115c06780b7c8923438ba97b9c57a98c3422c9b49c0d11085599c44552e8ccdc0401589dc904641a0f0e2ea56e6a14b16e6a28c92252da4e2861666a75742226354679354010057123262b807a9c8a614395987b549c4339a8cb34b878e1062001092b8a63b5333321174854449b72222010013647a19a03426cab9c87657cb859a6145867985a873529e1884890d5422214d1a6cd9005dd9440c8a315d41a6d1a44eb0ee8516b2126e930d20ae630 []
private def s15 : State := ⟨[4354,3136,800,225,31],(readVec13 [0x21410908442901440a1050425012409104841900c406102a01480a26203041810c046012901420a0850228092809204842411204,0x2a01420a085022809300910484241112088844222090608284122088d006103041810c045802881420a084902441210904430]),(selectMasks 0x376fcdc3fffdfe3b8f80 initialPairs)⟩
private def t15 := readTree 225 0x2006a8100084a54800074200078080054080068520a40021290a20010620108610108920010520108510108620013944220422510a001092455211122224879c76c3a6a3453010043615c1a023a7285ca284b796c57869b4a375c84b981b76539b8a819058cdcc88892295dd60556c048128e499cf2096414e82c522e6b1adc5926105da6a72e14d5a2e70311122223333555579876174801005426315210386b92385ba78496c78c964ba7b9ac69ac424abc9e03080842a008429008428808509254be111199abb334cad3d9222808040a59d364813c21931a63da0ad428963cc55b2ba8c9dd13459d1024800414804214404265214400212908d6a1127204461dce59996500c01189ed5eb0118565a85648e2dc73224c54aed21e6ae30858a96782222114354377686877915a31a0042312b579849295460b83a638a405b7b068b67765c08e25a5e59220e15a8dc888814020d056f22d82b1e8860aa4dc6f111e94d8659d915c4d8850e403525653744181644525501007632a398260845a4b459317a6b8152b9a37c7291a862b94890120a2021129248c2294f488864724467222532d0f0a02004ab682702092e671470f58d6b28c4f516f5964d8b6cf30b72d5033388c29a11128a442221ab38080299954b50c03a312411b25e2c8cabc52b54bd98cd43a5944cc0f262286710b0624a844472ce0200d0ec57223406508590d366ea8d43524b88f378f4b686d093304d188999ba42b0ab3aaa921180804a1165d40b81ac29b2954b5e243c30e3a44d365d9a51952a4c0190044184044466d4dde66950a149208589088cccc0401055b1ee1e8249cce48d506e2a05299e1a692d672dd8994e2800a202112884462489121961a05550dcccd004015c9cf062a4094e2490e6cb196a5da2e051aa72ad1d916e8e700c20221366e26ae8489022f0b0646680200c545334c22817088e863571672ac58f2b0cf9524a70d8b24051010894a199a8888d65d44461668ed111c0401491af184480960e9b126a2f11ce164dee5d69eb0e61d1a4e7045295233331337545401005664219417809739b34723816ba25ab898b27a6784627988086a6608cdcd05c955626e110040061cd95acf08095090e2e711ea9a4609ed169e5af0d295a5041880042521240021290a20010935183513333222264662778985c9a501004966b86a7038727232a15c4ba96c19a845b71b495bca7243c9a81e4aec948cccda0d859dd4890040145122ab2cc09e4c9cc9319ea256585d616f18626990924e2606629ba2233335731757b2a46010081545c6991023663734ba5c48724178b9c58bc9762b3482a981998c6ce0cdd5dc90491c888915a2680401628e8d86dc0c9f189dac51627286259152d6663292d0aae6901440020c402122d053048554eaaa6226c8666648440200296e6ec32c146aeb4a57158a92ec49357903193930c56b59402490888a4bcb5dd00005c3c348a91a4114d31a0801acc18b058ba59652b544abe2e3952a5e3b6538cd04644a16d22c22a0e8f06b4cf280246d072f0910ce6428eca017344388a53634a9921101abc191a2a24c8baab3c59300802c3210a3cd181ad9ca65c38d312c63995bd48d3413b5214903336222804e110a000932c487066588ecaf30c2620a0212d6b584e8917854caed68b5344e1282aac44a139b99a09b312441808018a1154abb584b52b3c240b4bd146249d1d5a8e2495ac3c914200078080054080066520a40021290a20010620108610108920010520108510108620013935553111333322226a19754ab80100492651153763825237896cab489ab74c67ba84ca8c967a4c28a003080842a00842900842880850809a0cb3211913bbc25525280b29c49383d035013d95209ac65c89b5a44a59d3a0cc32b4162cb024800414804214404264d92548ccd4aac446e5199dd640402a09058624e96d8f1a560ade92ca9315e28ca6f2591d1d70e683111356333344447998125bc626a88a010025477199136b34946b57a89c268ab256ba728ac85b7823c4a6106200109366137523334544a451139c7245a4501089706b6b7139a3c64c5c3ab298a594872b928a1756b24a682a4000016d224a9844512f188c995c60ca56e440541ce9c25f2d0a9a0cca1b2e8916256919b290e58c04002a0400322920a40021290a20010620108610108920010520108510108620013944820422495548444888911111d855e55cc0400e49950540a2ad4d1225ee9b0de31a4ee9e9b22e86259d0ef228031143769333a2949a5550100123281b750368574bba6924c8467ab98291ca6745366548a9003080842a00842900842880850800011888943b61912b664349dd3d0a2011810cab48cd91c2b3a1c5bad3a359034255a82b8c4b02480041480421440426510cc0b91119999aa2cb3e3d2008053942cabd81399b11c0cd23658d6232dc352a40e4a332459cc0cceea871670622a802a4820654d6e2e0c60c779084b52b07349656f0832ac534f1082414404225244d2e0a24444b26e6c220f28888602906a4d74236c48608182aed5136f356b0730f74f912ad08b853c11008800243b31cb1329c92d3a5db9900a082c84caa35c5399408391c3531c228b2b8d460440220008ed0c30d8a9122b5496666403321040f2e8b97506ae82d4c6f6a504804af09180640110610111125a2142232754a4886a544340100312739c81a024b66886b957a5c693475326a1975b4b978940288084480003088aa41ab632623aa8cb5d638919033048b9044a290bd3259c3c22d181c55a12b9a0c901440422400008444961155c8d18adb2e4c6952d28c1582453026688ef1e1895e1aa048108e19c5e2ae504188004252124002128964495c88895f20dd9d0611110cc0400e0a591ea0090d92f2d66863185da716aee9ce2c6569cd72e802201100054873693735492aa25b61320196048149853b47c6a4567b8382a17830061758c084490c888925d6daa6459510e0040194a1206ce4090dce9d1b16ae2a5c559cf2d69e24d1a26a601440020c40212252a4ec444489108d0822a6880201224a773782048f0c90ed86b74ed0b47374f2634ca873572822aa09b213b14388b1aa9a3cb008019221528e304ac2d948dbd1c633d49db651dcb3d43c152cb09052001094891000a08406208806209006051000831008430808449000829008428808431000acaaa88891111348aa240080339a288a392d2114c36559bc3cd1b65b449aa4d1c3e11dc3c601840421500421480421440428490a1e128cd5545d110c04198480895710d1eaf206a5addd22ce6a4d4986e1e4ce6992281240020a40210a202132e44ecf492c222aa8eec6c02066b004422aec55696e5149273568c71972ed156a92cb9291c29b40d2149088db522aa9192c2480801a439308da94b4d4c32ba59d249c315631bcbc525959bacd024ea8a94c8646ccd52aa84904ee602002cf13276ca867184b438f73682552b15186d8f744876a53824924920c80210c40210c20210a80210a40210a20216242224eea4444666668e6c2913512020094ac2ee2046b46d24771298d6b5530d68b18e8d13794ae851748062010861010854010852010851010a9466251444333237198546501003522a635904896a4934187c5a98bac71ba72625167847ab69403080842a0084290084288085088110180883b2aab093bb4c1d215d3ce42129918ba0ba53a100d359cc9b0b0562c2b4481845e2cd015004214804214404264844625c88ccd4ea8960b11d8c040195d286a44094e24ecf120b2dda6d15aa1ac9d66e1d091a1e68482900842880848a411146544442222236a139837757010038577126b04c5a29427983c6aab873951c9a6986bc5634a2a0064d98ccdd0905151595804005088a24da00d24da91a56861f169ee095ea26dd4d6a5ee300a40210a2021220222a0006ca46a62b8d12e5282956c4d0826e2e085174c126af713816b854724d12ae7174128052010851010910000811135525665590727c481a9b3c340682615904a5473b82997ba267c1028ab372613092120a202112622270c66664444c8c4a2b32b6e97880200950ee2d140736524658d2a96f94b34cd630a94eb970486f34c05101089749ab3334552788a45999653010641272098c383079b35964b35a1c68ba642721a5c678c259402880844b088bc19912929c32d25d5a31808024bc15096081ab16195e3b1d44a4d232e23dd43acaa4b9cb06aa248e84448ccc64ed52ae576667734d00200a8270b0f404a6c4c6d6e8563391739095394e2f5912d499358249444999626d999205110cde4e5ef09540400e0a859a52552e990c5628adf1d30e6246dcaadf214a4d49e98178ba5563512593554673667a4701001482282b95685b95469b138c74a32ac378637a94b34a969a1045de196d5990449108ccd5d20d8042549c0859c5164ea98e6892cd632e11629af0aa1f250ee627018897345271788c94396233555260100142a38798c356585a76b1a2437ab694c9b72694ab3b5649c12491b3305e592aa9ac80b1222b5919c5d100a3b8c4b4d8b2a18281e622c5149e5cba55344938de4511453ad3018404215004214804214404285eccd559080008c4449961ce610a6acc14d485c059cd8aea25010851a268255aae185142380a80210a40210a2021324266e171200134324e444870d52b8a6086962408286f22d50b0c0f2344e130ad6e2b6e51c1441cbbb11120d22a221cb2aacd1c00800b5a940ba8122ca5bbd1e35a4b1e50cdc1e1e53c31d93d4f0cccc8304888686e2c4e78b64a76e520200a3126c96c08f52998eb56250792ae6b165556f1244f3154024a1e909e48889555aa5dece0ceda81000e5046166809cd94b31c59262d6a06dd8f1522ea598c856680c80210c4021228e291288864e4644532802c026a4ea372748520936c2f0b95714e474d0a68cecb1571009114d2b0002c8a488b2a39442c9bd190595d388ba425348cab2059da834a41d20318c510e22c6aa8a826c84c468f2c020064e8842b560b30b656c2f2751926b6d4734cf16c514b1c2414801625308b4cb195c3bca388b995532c449d2a0080192a0a48833c5c6165d64c2b1e1a53945e1a2bb512cb2c5d54024801614804214404264e85ccdc98992e1ccd08880415605129a2d8c082cab0f1c6255e595226989905e24ae54e3859941553ba22112a82235c6868744401005346391c705284248ac57a9b3ba671b876976c3a2789b6a019dd8590e156045e9d0e6594a12a54804010d4a1c46819e25f296710d5ae2ac8d2ad0ada4cb1a4af280 []
private def s14 : State := ⟨[3136,800,225,31],(readVec13 [0xc105402901440a16203041810c046013005480a105042811404a014a0248121090448124051808a044422111048814242111084,0x41420910446803081820c086022c01440a10504281124091048424110c08504242110a4051028414109404902441210640310184,0x2a01420a08502280930091048424112048904442211104830]),(selectMasks 0x37efcdc3fffdfe7f8f80 initialPairs)⟩
private def t14 := readTree 338 0x42200142100542080099510800510401510203a65288400088200088100033280003240003210003208003202003204003180003140003110003108003102003104003180001140001110001e505200105100505080e99414200018800418401418203a843200043100043040043080042a00042900042840042880043200003100003080003040002a0000290000288003ca28400228200a281001328490004484004488004b00000a20000a10000a08000a040020a600002440002420002410002408001a00009840009820009808009810008a40008a20008a08008a1000894000f98244002510000508000504000502000a5410008a10025404004a04024c20004c10004c04004c080045200045100045040045080044a0004490004484007cc13444135511113798569804002647469501c5612aca183ba427537a9b86229387ab658c73ba27b89e02a00002900002880002840010a0a80010a40010a10010a200114400214200a628910008908028899112088999cac24b44cba28080139894c8d01e293b6512cbb4255b2a45d4ba42d63db420da9d35e1d10044a4cca895172f50e2028664292500d8c80ac456114e32b6671742f2b4a718ef2b88d8ed752c054000852000850800851000a166611154a739781726590100322a56b8120893946c49a74b582b783a4c573695b491c28cb3a598106200106100511424800424401445214400214200a22910a00110900511489100089080288a28400228200a22422224cc64445306ed4b3480200aa2e352c804d705994493876f0a716af34906f34a8ccf08774871944188889ab999991113b2b8080323148b8d01c211e291bab54da423dac34d5cc52b544daa42515cc0a4aab450c50e4666c8cb208e022862ac0d3741926a7144f6a712f1496c425308f50e5536c3727342a92ac3145139919bb5a25024838a18ab0425d0629d1ac3138ce5c945298b93da5348b4e438cc1ce019000218800218400265142001094422224c8c444508f28ca020066a26394d60512ed452f149378b08eca73494f8b12eb08d865713048888a2aa4c3999b5a80904a1b0b8b52dc82a01c2163ad4a565b143cc1db113ac53193d4480622226cc66650e4c4c020088aa282d0c06f52d0755164e92b6f304c52f4b6e46b73291652012200112100506200f191355513661111398667299890500242145656901ba73969835ba247ca8743b2a832c47b97c874a8ba012442800425e240444ccdcad9a041a5d11005148929644c718d020030c9dad626aca629d972de0e5dae962688ee800c80290c202922222644866708a8f2b40200c4ce4c26256071292753094ad6f730eb4a834730af6854d8b120064000862000861000991112222546546b0476580aa3310921b428c871158975690a43a430596767b95647b2b326992091000830807888889912199bba25432c00803913098dc9401bd12abc524b2e5e44d2da33a60b1d4b2229bdc9088895211b16f1c45e084cc5e15601001ccd2caa50c14ae98855ec669a0db1d228645e31a6e96a5a259729824400224200a0c401e324442222ca8ca8196472d01148620e256a27904f0c528c1356aeca8f356668ca12f52f46a97280a20010620108610109944220422510a001094482042251220010948a100084a2110032c002130400228402128202152680006a08004608006602006580006908004508006504006888004488006484006482006828004428006424007e61420109410109150400228402a28202a484002284003282003444002244003242003241003414002214003212003211003304002f2a0200644926ecf20b0cb08463308ad44a2c68e3508e762e8c50c74adc1410108931113553333222256010064461a129503582372348c6a7b9897a56ba716857894a249b78e0c444d98cccc8888915c040118562c64980d897288de9232e5523169ee65d21a5ea2cd2b1e48355531113334444616501007226b45a814039b5243a96827cb3879a6975c8aca8169729ba920dd44c888ccd111260444040158a4c8518840e9121155f26a2d9d6a25b2ea2dd672aced9f22500c80292410210c2029328aaa822288886666e26ca02004c4c84b1234087918a7738ec550714ed34eb7391432ece53792c12200106100f06200f19611122226664839359348101005425a21c92b0638786bb845a937739a85b43971a5ca74476bc98121240021290a200109412d05226672aa402c2316889966028ea484b02790c681460a7738eca55236d4f9197348ee5570d14b8f4c088889121aa1bb9c61dbbc92d25000a0b394dabcc864aa1d045b31a4582d1b96345413432d8cb06ed232b090c222cc8ae646020046552862e2c1707190652eb69956990eaae52970d56b2c57493021d3bab2344088b12a1939808021914b988bd85c1dac1da34c2954312ca55a53b2e30e4e4d42cc0244050241ea185112666004459cccc9d29404d648b25286c6190c0c2529cb1962d6dea320f2dd8a299d5cae5288485100084a488500084a1111224354387254354b790aab670681912c95b2cb9134507a86a34b0765280c473682568c39601d0488cdd265aa0404d5908a1246809d8c2ca405e5a1529506e5e19e8e2ae14dad6a204356313443769116570100528224a5171c0489b59836295743a786917ba963b7868ac48c04444cc88951f1811a1a2e40a952c40a44c4dcca562a6d5a81d215202e9d9e19d22cd195ea482222114354377545677918a3a6002123419b579959345a08b6a384605b871278b6c6b028e16511a96221cde9d5daec04098d0841a71522012ce2c95e858e5eea55a5c6928c54a8e60a4095256537a318164452550100734243ac88260845635c917a68b15239ab72a7891a47b96490284000f01000a81000e80800e80400e280006220006210006204006208006280002220002210002208002204003ca1440028110078140078120071240028210078240078220070a40020a10070a1008b2891000884401c85001c84801c850008848028844075ca212003211003a10007304002a01007a04007a02007284002281007281008a2680006a08004608006604006602006908004508006504006502006888004488006484006482006828004428007e6222001122001921001920801a0a00110a001909001908801d08003982001500803d02003e14444487301200114847a95a36b759a831972697a562836329587a26b3585263480112200112100391542000e60800540200f40800e508004504014c4d55544444cccc8880400918e5445cd5d48eca1e592eb1e992e7212729a2dea2e59f10a1640a10007304002a01007326aaaa2226666444020048cc2eb626b2b06650f95692c92ed159734308f504f6d6858b14111110888aa32a382a2c05d4498599609489430c4ab0239d3a2b0549d3a4ab2b39da218cbc9028800502200f02800f02400e24800504200f04800ee5224400224200a21201421101421400221200a62884400e84001cc1000a80401e81001e80801ca10008a0802a09a0001a82001182001981001980801a42001142001941001a22001122001921001920801a0a00110a001909001f9888800448800648400648200682800442800642400642200742000e60800540200f40400f8554d551010004c8951451a62ae5cce189ea45ce25885625cda98529cae9d95e821101412891000848888892942d51aca2213981003435c38a10d49a28cab3d5c49929cd3b44bc2619e295a525b4cb0a222248eaaa492e9002006c64d3436e2b390b5654f086ce8cb309052d452870f06b9514224400224200a224cc2d12244448886666eac0200870a52c756550c869502af3963396af15032ed6b96f8ae69453011111088aa32a3a420484d5c0983b128948c9941aa0343d2a5c03b1c3d2a3235d09b3d46111000110800110400110200085444000c42000c40800c41000a14a90000e84000f01000a81000e80800e80400d8a0c40020c200a0c101d328490008488028484074ca14400214200a14101d328850008848028844074ca24400224200a24101d32422224aa6a4445306f107108c89202010c2a30a804b2e9944934ec796f077952d26f94d6a6f7538c8498d758228400228200a22caccc22222b2e88890f01060c4522d028921880826ac4f537758f06a4ae725795516a6ee6b533048888b1b31bc1a223180b8412a880d364d82124d1bb5a12cbc192dd3c151b1d2cbc215c548089100089080288a28400228200a22906081318200118100519482800482401445222221b43c3538080118a1a2c485659b42ab09543cbd948a9b53b0acc134bd92c93c2450222eb00200464d0e33220eb8728ae8d67046a5148ec90b46d2e36c946c48f01a0013a82001182013981013960013a42001142013941013a22001122013921013d90100232a94561704538a63681427517283954719a63582674834756c0a594844448888ccc0402191ec644c094dac8dab1ee11699e2516d61e9a4d6925e50b163011111363822c2a4a58207001345b71a302342a4b65789c379865a46c72598ba89b6589162920c4444dc9cc8ce099898040111545c59c0eae1669a2ca529609d2a6cc9a721ea61948d22ae483b11122475263aa74933040012598c19530378a3a5b74916874c2b685276a394c86976815c941221400221200a232c40222a6672d710aa056d2888046e834608a32c6818b02f3164ad44d75912f36c54f196b8e68394f14808899112199c4a324338b20080292be4899081cc394dc32cd23c5263adb23453cb256419a955cc022246666444ca998ac96b16a06158820702e72240c452ad168f34cb72f49168b512cef14a8e4c338214400214200a22910a00110900511489100089080288931b10888911149c3bbbbc1a2c00803a28cb38c0132e65124d41de2c1a5cd2b1c652cda33cd1d925e35206aaa622226668888eced60200844c62b036068aa9514f84d7392d516e4f134c72eb90d449732c19114c3a8999a3a2088c230080129563908981a4b22cdd342be2bcd25b442dcb3e51e5ca33c54c0912200109482228aaaa888866670e70c0200e44c8a34a208735672f184d75536ec59070d6f235390d04b733018889b939919c132ca80802120a9b8ab81bd44d145cb252d1424b39b4c55ac34bda132c60a3286266628a2ee6ac0c012504cf5386a0b0e6e428756f314c82aa8e556314d2884371182b132b93a2aac92238c00801c190adb3be02cb3d14a509dc2149c563540ca1325ac1b654708910008908028895da88c2c0a1131b1a64991582b830d3c05e41491d0131e2a4bd4298b523ca2bcdc18dca30d3464e06aa86cc8c672f094e2e020050642d2b4ca06d4b56f84309350e329646970ac938ae49971c2488500084cba0c42a224b9d65191111998130540929da413a180645cbe0c328bb54ae5b1de2a4a8bb5234adce06286aaa6886ed0e222b20200ce4449238a2096eb4e7152a4992d5076f50934c653070c97200b833b19114a9ad028ca2200a413192340d30b920061cadd463dbe4c31aade209bcac4d195ca0442222286a86e6ce696ef24b4c94004e52316af232a861516d06d680b46eb611504c8c3012430888ccd2e1ae422122ac5b42499b1b21943d8080193e50ac885cb5cc1dac12563b65c2bd11533e1a5c23e352154bdd1420007808005408007404007402006a506200106100506080e99424800424401424203a650a20010a10050a080e99442800442401442203a6514200114100514080e99490800490401490203b10204a88800488401488203b04204a82800482401482203b02204a60800460401460203be6929a8cd84805ee8ce64a30d6211a5d680815d922658215d29a1d5004945009f048400248200a88202588102544400244200a82202582102541400241200a812025811025c2f50c66c028045946af707286f2c82a503152c4af0ceb2344cae802a0824ec488a8c1ba9bac9a2239980b04a13509c486582541aba515abce59343ab10dc4dd431a994254a0a6a8a2222270906c94f2a860f012c4e2b22b01840c871452d7758e84724878f70a736d48a42d53400019999bb291112a32b8c2a0c484d358898118493e11a3ac5d632b25bc0d3a8b524582462b9465250085100085080288a4428004424014451989044451092249e5e254c80401d9545a04d0e3290e26e9c94a6dd6a0d0b29966e1cb25a4eb2e70666455545a84a222718ab0190623310655aac052498713cbb8c137949427b5874b9673682921044515555111088a1da5d80402888da4694516d08df2269ae29ecf25ae58e1f2863194d30a50332222265811114640c34055939a6b7005312791215a64b57087506a48b348cb7483ba6172a8981212400212200a228510008508028880000199bb291112b89aa32a0c49cd0588c019949261023adc5632b23dc0d3a8d3245b2462b94633d0022252e884aab675102e732028ca064702a1080cb3256d4a6e526f6d956e8350f054969592d28000019299419222aac303b0bb3cacd3a098d82ae4d023e1c1230d1930dba4341058931c65c3da54e08444222888666772cf8ceac972e0300864ac042349446912f6b8d4f1936d4ab4cf31962f132a5873c4a0000c84000c82000c80800c81000a9418800418401418203a6509200109100509080e99419000218800218200218400228800428401428203ae51420011410051408009948c10008c08028c04074ca0888a333322221111100c812280bb0d2310311bcd2c5e44e2d9d3bc1de2cd4d29c3e5b1d43cb029000228800228200228400225000224800224200224400304888aa14ec0c004864cad029a5e11a0d2455e965da105c614d1a51b14a21d589f8111112948254526463234090051676139058764285ab67bac237482459ba8c984b732a837a196044445c889d95e266e8d5c0c01452a46881c921a5218eae55f214da920edd9528eca61892606580c80010c40010c100132222644486672b08f08ab2a20201044f6264a06ced492f8d156cb15296f909374eca943266d6b53420c80010c40010c10010c200114400214200a624a6a422224445270f0f6cb54740200e48d8a23404b095128f678c87738ecb506d39686f30d6a994d4006400086200086100099113224233358494966561010082527a13260389ac548ab9748b957a614ab7369714b36cb792109155e5a121e58d84446a916e590ca1ec0400e08694728225aee5ccad53326e15d8ad89d0f298df250ab262b888800188400188100188200142831000a05001604401606001684000f01000a81000e80800e80400e4a12400212200a12100532a840014a1000a8100168040168200149100088500148440148600148500088480288440770933350888944b9223a4bc00982029308b55e53229922c33ddc4e3995549b92dc63d42a1cb9e5ccd08cab08d102c4467250f2526ab40800a6358af124b78e70854e32d6c918e24936274d8d735864ed63402542000a50800540800b40200b41000a48800448401442404642204642800442401565108801982001181005195040023040033020032c0003484002284003282003281003444002244003242003241003414002214003212003f2028c60428740eeb2501144e2c8ac52b074eb26250ecea2c87290cad8160001a42001142001941001940801a22001122001921001920801a0a00110a001909001908801e9550140302125576432687912687434387196279a68516958a8a4396c084408c4992088889933193ab39243bca55340005a48c33c8ca19285431923285c5439a9139e5abae0dcb04ca2222248884eb353764c6a60c608f7122c83686014c590b4e96e550a724ad8f156a75270e333406200140a002c08802c0c002c84000c82000c80800c81000c1424800424401424203a65142001502002d00802d0400292200112100512080eb92555a111128972444ba634017050865119a4c9432b48576782a36b9a976238b973c6b2a2358b980a1000a810016804014c8888c1aa41aa1aa32b98080134138cc0d65321b2d3c49ad3cda1521934abaca39d49245c70a8a422224445290ef2d4e754876a0200b046ca2344b3472f7094ce872d90a916d8f272f88d74705740003 []
private def s13 : State := ⟨[4356,4226,3136,800,225,31],(readVec13 [0x2c01440a10502248122090843021410908442901440a104a024812209083201880a80520285820c086022841410a044902421208,0xa805082821408a024c02441210902448222110883041420910446803081820c08602]),(selectMasks 0x3767cdc3fffcee3d8f80 initialPairs)⟩
private def t13 := readTree 510 0xa4100084a540800425508001e0200150200199482900084a0c400212921240021290a2001094910a00109400000222286a870ef9798f08aef255506522182caf360b3920a906556cc764990b048ce2e6ca968c3014c111110888b2b2ba1831ccc05d1aa00c940ccbc10b641231a85bcb2b82559bd18a5b3ad39aa14b00000044446886ecaf70ac6ab3094f0233404468b3642013668ec394b06ed6f6d464d9028a6a19538224400212904444cccd152a219ec85500801c8db206ce505a90e062695f21ae8925d719f256c95a50e62ae603111137633376476a010024255191c93b7864c3a8796b425764a25988b654839b235a8a020cc521551266550dc0498c609c28d16501924164a054de9a29add2dd706adcb18af2a30489100084a284002124f0880f62444cd4c222002a66c5340823250c0944ed0e926b96b6f149274b8f71970a4b66928188889ac999aa3d2280802113b0c8e49b5453a1c42ca5b932a4134bc2cdd55b1b91b54502222286886a6eb36b00d54e4c1042e8331729030c612ae486e04b2a864d4ca0684753141a92a988899394b4c400804a1bb28ae0c1a2bd34513d34de25124bb1acc1343921a15d460f4c4e2284a6aa22913550644e40200e8b2b9423450c56b4a56f87294d06d6e96712cec92716716594028b97222648ba95551111983330500392c4135217ab86c2a3a89746bc7b8ca496574196a874612439e2144a8e48a0dad50591005c160cacc06a4490091531e2e698d44e559e299ea51add9e0b2384444468230d092b2a2306c50aaed5514020096753842250b26ea53468d7358f168ed8b88f2790f4d6af6d95422300002424558433b4cb777686a785115930036ca37057429815baa4b293920b84a921271b5960e544a154dd2104d240580dd08a9965c8d50224308e285da45e6da128d6c615196ea1842880042524428004250888800021aa1c3be263922bbc95d41815b0c842bd4b88c82a14559b51a13642c0b63b1aa5031ae4f08444146c88e70c22330e02aa62e574043488c124580cf278b16a6d30f7508d74e929271720190a1d0a199ac22bac3424808012b136412d41cd3d954cd8bb242a0e5b2c55ba1dcbb1bdce4a02222000086a86f648724878f259516e04322a0cb9721152684cf56aa6914f8d0ce74a968d00330222221111435438b04904c790aa8b7502923165cb9421934057a86a348576b8162763b5681c941e05da0d94c88985d4040084cd2a25c9af2a5e988e299d6510e45619e56d521532ca1852111158a7aa6200007769c54283690ab134b10874460a485692bc32c95876c3198237550a1798121440021292214002128444400010d50e1de191edadde4aaa0d4b00642d5ee586e45520cab190d8a32d60919c1cd3058316783114322233774786549010061525a917293a738273ba5864c989b64ca54b7681ba46c2a8e128450955110d8cddd8456004008d8ad145d4518de6a0daa6c9631e32e4da8a2d66e129f2265022220000435437b149145c7918a8cc012923065cb907a974163ab56345a78b876375263680b96000008ccc88951ed86259d1e246a991084e414f0ace48026959c52e2d1c62959e3158e15580ae608a55553326a41644324873770100613295b765238a47867a8196bc27c398bab492519b42ba58980924a6494ccce04d85a150888040115dae8eae59cea518c84a25ed521852d69f1ee07214a257260489088a1a652aaa84444a4d8959ded6004014d1e18846e6b095e69e909e0daef1624d5ae132e4db230d256a0462931066ab4aa2ef664ad086024082cd7508f166a0ae0a938428f4c651793590ec734564f34b3008a52a1114b432bbbb0081a09c10150cd430394139a0ab4b45a52ca2d5b2bc9abd1cc410aa268f26ccc48891845136ad008006e37952a96ce50a42cb67152c38546f13362a748f44c426b3824924922811159b55533344899941a444b20160327c7019ba54205393569b817cab62a8cacb687467c2847358a40c4444c90ccd61159561a52c040095c9aa45484ede2d0e5eda29255230a5aada11ea4ee1cf2e584899ddc844888e1118452500540d8caae5c45c9020a8114e9a5e2d2171a6e0d66a62d1d4eea48111114343537543780aa725260b61841928891853947a263704503b49650342576840cccd161154888618040085cd1d64e2495e8c98922c5a69ec669929a1516da19ece1011144762c39700051b681344508a362902510452ca16b547c10329874639837ba7b29864b9739804460a1149ddde9825916231804ccd1482d46a2581dc25e189ef12972c6a7215af1a68922892e601118284527777a6096458c86013335420b41a8960770978627bc4a529c85bb16ac65a248a29b98118889bc199b12a22dd24ca2263c1b0080135150c0de49a4aa4b42be0c5dcbab12963cd41d5aa1db39511570e8cc3522aa52c4466660a00ea3038926b14c5664274b2e97750f292e4d6c4930c42872024532c4e24a4714c835691088984aa02006c716eb363048f2930b4f836ca62a556f4796d3944848c6b404ab32ca5bbbd51995a4b3300c444e190820531d60393b2dbd249cd8aa10a2a958c9b1aba4802f2268b1107340cc8aeef4024448ac6170f92cc0eed0e632b4997382966b275708ab509720249248e64910884c6cd0310a552aa4020072ca394f1148acef0c8b442737846f752479695362e8ad373423ad210a221c1988b43a98080129b14d42893a1db239b3e4c2dd0de444d3930a529b594c7092ea842888746622d0ea6020046ac4c94a24e870d926f9530b6d156f3916f23928b72551c03d311c1113db040da1a2200aa98b214b155c49203825abd41b5cbe09ac33e4498dc264d480ed6648a68b022c88c6f6ee021530a64208e3680cee50ea7136c685152b2c6544a38d38b52053913221aaa89acb2d4e110080189a35c2e195a2bd3a93548c5b994e23d44db0bb44c215480d2eeec872aa22b46aa4448020042d0752842e68b0eca50d569926730f576c8e2934b0f4520256746185273221118766599c223401003854ab961175622b6297c53a8473c8a3a47cbbc8a94594a2a01111249a155405c69e59c922804cce1949d59042982e4150a1a6ea85e0a6e6b1ca606d2ad4a5041880042521240021290a2001094910a001094891000849088892a9114c3a41cc3d1b00801a4b0a8c2b153395dd1449a65bb3c64da51bde49aa2be49a544d0622226cc668888acd202e124a4b482cc2608c4090f58b31657314e70f572ae7746493118088889112a2a3b04ab4c0553a618140a93cb40de409aa035bcaa4b8531b92db59931e20c704622287288874ab128a2aa02c064e56e029228a41148b46d16e52b8f50d172c6ed590ce7712822440021200000444a8ea8d30ab6c322750a8426c0a40f738e4128b02d56f68f42c71086cd8f44696f240133318a1993d41880aaa13a1434b5a01831a0629540bcb538cc1dbad549c5cbd44208000008890d50de4d06d532246a9e0c84080c99726d1965915c6ae28d2de159c718ae14d9e025831141352337a4a964010041752b381c9837a926c276a58495a4926b845636ba876b860e0d9a9949211c691d511ccd80401ca0862cead550cd250e89e462d5aa71ee05ae6a6d591cb266074927424345581156b57822201006933a42611b2585bc52178a69433495c786ca6bbc97783ca981248c658d54d0e1e996ded8a19188c040085cae626d60d964d28ea0851f259f292f1d22d586b14ab2e70495942644437a317386530100215228ab9728436749c73c1a5b65196875c93ab843b4a98e005848e888a1d81e50d91100554c60ca6906298901c83161ecda6a1c6d65a6a1cef192ca6403807243999b115bb45377701a698352104812b056729357ac483a814632bac4bc6565974900448c8d0d1a12d59a149c8804018525de486c9a569728a8d3261d4d062dd8e2e3165168de404288004240a99161110a330056ce48ccd959005dc86a0e11ad490c1b0319c87262e9a16b1e6ee964524d670ee801891945333899086457677015232a42017c9936079b37518ab4628b645aac598b6447a3c90108888c3d4129000002bd5ddd921449d341234a18860dca8c815b4291bd2521c2bac253e1e3b28133d0042232918ab66b530664444802e0a94ccc30347646040a5590b28ed2e990718f36f2874d652460200150200191482900084a0c400212921240021290a200109489100084a450800425091104444a189d9ddaad9c2540c856118661c318d1dc924ee2ae729948d8ee8628b216d0d46a603111135833344445655010029326b15a378474b485b6792aa97658782ba689a6375249c8e084444960888cccd11240401d099a8528a14ce2ce169e6db162d9e729d65aa26c9251cf238011413555338848a87470126413275185030609b8c9ba47266b394a49b5a7276a392a5c89004444400019595d0a491da0ae9e44ca0481e5214062991d6ce6d658a90dd58114da690c2b24811100003438766538713b591ba7a022914084b9674983765a24381c5a7506326382b5452a694044400010d0e1cf0dc94ada46ea3008904c0965cc1a5d2da2b168d6119ca0529d16ad95a1ce504702204886664d76914c172caaa802ae4e64a034926a8099745702ed36c350f258d098cf074d59273c2a810ca21b3308a91a3280d393811c228cda282e351cb9345c8d1bc5c21625c1b9d64346085100084a448800424d554c444ccd11111ade189c040094e1b14460d52a512298a5f2de72c9aa1e6ca1eacd90aa725822221111565764959080ba7a23306211798418845906a739745ba64b14b50695367288108882cd911ce2044661c0554c51ca4086e91818a21e4f16994da61eeb2dae9d24a8e12301100003437866352445591ba71002251804456479a36728b467135a87a263a82535b4a8c121440021222220000444a8f12e68ce6ceb126558b6a70200c51284328aed1794e8774b0ce994c105620c359380880001a1bb42bb108b3c8dd29831120c80a34c3cb9c2955a33a51ab3842941a552d9c4615532d276651050888ad00ae0462c2e15729740911064a2cf6a506ce32b2488eb4c268518000002c3d2b241091136240a8c3a49d5b08591814e3cae4864298b215a32c509c3d324521aba8bb1500938888c444ca51ada911255b9ab1abb5808011ca350940cd3e2d9655b29ba39e45b2b624c5ba31e2644953081998d44ccd52640445a5915d1404a090dce9d8458dc2c26166e909e50a168b2a16eeb215ee62606108835699748611350132450452ac1a81067892649a3753c8b52b7347b9a6497284000000ee1d0b114d4a1e8d21ca46995ad4a841642e502731c610c91cda069e0c8e08698d71925841880042521240021290a200109400000422444a90f286ab28e912774d410700a2c522a2538a8e76d56906f4ad16ce82e3448c58134188889aa99cc23a3c23008023991348c289dc5ad44a15bd3545bb4a1251dbce2a9534c513100886acccce8ed026a02a492064350e960cec0c530346b6ae3907686b4f9564752c518000088a1a1c39c2313b3485d428991302082b4cbcda1d13c2a1c2bd59458d3ae31b60a46000002462224eb0ee592a8e84f12754af76a8c02602d123264b714c84e8d60a4788d07820d099300888911199ca354babcc2d34a303802a1e13e0b909cc58d5ce24532ca2d3b5c35e0c21932959cc0022226726f24046672cec851402aab08856e26c314019947256cf0c9712f2f48d6516c5592f2c49000f48400f114924924920c801e0c401e0a801e0a401e0a101e52000002222aecb0c9086b13945746964e0c32f135221500ca48770f24a8c6ce78a298a4f20638d3406200f05400f05200f05080f21616083844b35534054017232129a638547040a0566b913438957a1ab698749bc27a8568c03200783100782a007829007828407948000888ab2c321baa35c865428114828b3ca30c1c8a2c1bd5941a5b3a19525b11b8994547019003c15003c14803c14203c851980644cd65550c20c05c9184a2da854dc0c301589e129a6e62d50b260ece49e1ead52304868411a444226221169968b355201703573b08119462092824a5b87c9c356a63a8797cba4523a9ba0120c801e0c401e0a801e0a401e0a101e5262226aaa666888890ae84c02005024d62eac695294a86f3904d7558ecead7251536786538f2806200f05400f05200f05080f2111000076586476945212a83153241b0472907b80758169964367854a46953753c088603200782a007829007828407908a809319bdcb1402c809a140b2502c149b81bae52094ab43da2c4da931bd5a3c355c3062221728726a548b3204e8b1109002cc4264e0330e6b0119250ca59694f34ac9756f89974a6994e74024202240660440caccc70f2c6262c9294ed78922a6e4970438c26184b571314a0ea0f91513640e5593c06400f06200f05400f05200f05080f2944021133266711086019547332854116370640649287a6b59b7ac2a598ba572a9638603200782a007829007828407908891999122224243008038a91b20b9b14a1c9254bc62d5b533dc4c12bc8dac29cd42000000c6eea84a222294d18a8ea852756ca4426032ef319212a090cf56cb16284694d068570e14ac3400000023441a928888e465634129429ca55bd918a00cbc4b6484a82be125b1e40b91ad3b321955852b8d2092528eef91597876c509102c22b58d3208006844a2f10d832f3704ee728cb746ac2d664b558b632c264b44188a9ba999a2125cdb233ba91cc0080148c1450dba1bc523a1dd64b2cdab3526292b38cc1dc614d04222486444a8ab292ed1674d06020082b2f2c326e56b504b4ec95068718d718d34d784e6e58b3000000b30889a92aab115e4c03c1a325529c62082b10a1c85a831d93ccd5c13934e3c4398938d84d08222328844a4cc4b4d06f4c464a02006c8eb92392290f75056b07739470d6e552af4b0c84730934271111b558b4a3433224a983695c3576b4010023729a1251ba7c5b83cba9648c7c95646c98568479b42b86aa144446551cccc265dd159962a2804889610c0c6705ac26a8d91d6da299e6ea11f25d216de0f1a604920888b4b23d4dc1133342ad29b9113980801ba2640b30a49415313d4ab9dc639d64dc1cd2a2e5d49da9530000042a2442889762916e405706a7536cd26402b046c81484e2a9358d34f03700f8f8b02d2e130000005e29b398888aa6421ba1c9555a1ab0900dccbc04c982923c5b2150abd9ab621343c3284b0000010f5177622226f8aa448509274d048aca6023336a1236ad0656f49902e7094ec94e4e40c9342a0400212a84000f01000a81000cca41480042506200109485100084a488500084a111110000435438778bcc78457792aa830291c06579b9c9154832ab663b24c8582467073654b46051a2012620c888cd199986a51c05550489ee2880c1a81a211ae571d70651e2add0c70dee5a8f22484a1184255444363377761158010023529c175146379a36a9b25c87b68936b28a58a9b64874ca9810ad550685111ccccc5d9998d404008d8b115c592a5e14ede496329e86c96622ade6e32929a32668371112798343756526251354501007499b812933582a3cc7ab1684a5c6b4726ba9c884c22a7c69a204498c912155de6d5c568c8b18040260da9064950f12d4861f1a94dcc6612f09da9ed2b18a616e7078127614435559348838c3222201007926b6c92845a4852a71b5c63183a6b97ab741a4b363975c9c12511a1685542229969727283333010061243419855b3c723862cb7a459a678a8bc46b74a9597c839c26050550889199dd622a0054d240ca8ad81d809ca0d05aa46711da29d52c66ad4d5ece230661a14337374478725560100568232364588b34351b79a452791ab87a291c2976ac9548c124924039986506673328154e6852888c02aa428f579512680c138a2d04f970c36a56e50d486d74e6f1353c008c8a1c22254a82d511c9100bb1892c658d44a10305bd2d9c4b311bce32b9aba5e12ba4549062222648666b08ad2aed4920200508a4d62a42714e72f4d1692b5138cf6f8c8774ecaf8532403d3091c1113db0445a1a2200aa98a314b5444920385abd49b5e3e09acb3dc498e5bc2615490222910e8666b108a32aaf44e02c06ea455631128a006e8c3952d752e9254d96ac9579046f728354130929a29a8aa54a2591100b831929ce528c1200190b3cd465ba3428dbc344e5a52b9a64a0484b06e90374ab12d26682880400c56e32e4a72a747899174ce33484d03786d50e38a2d4692808888a4c9ba98000054463a4a1b143294abc08859cc3306215ac51d125baa1d3da5165cd62b84c083100084a42880042524428004240000084488951e158f31de1ad64ee91894e4305c9467242d590f22952ce29d9d2a2c605c858a027023111437444385589751550160324829b17a145200ca368b7295ba7838396a754ca76ab9900e044489094e2a993104cc541002165cadc518cc5a86b2296dda4921e56d9ee63248ce6ea24812222100111547845b69575b323a489713028021306a96594a7b8745ab9867b6a408c16c74940d916a1549d9dc611e5108cd40400c958ae922a552e1cc65cf1ac9a2c691865e2856e531a8e502524a694967865b28132414405306c471172ca8420074b967531c3615978aba323b982c98b94044445a65eeac00000e20f1a48d52098a69f1c401661414518cb2ade0e91b290edd925c8e2d8660c04002a04003229052001094188004252144002128444440000c90ca1df2319d4d1de56aa0805470251e6f250cad6a1a8a14f1922cd9c1d890ecd81067804988322233466661a94701554123278a20306a6a46b95785c19478abc371c37b96ab788e044400008ca1d994a1049ae46e9d8c1105c10e6266c9a9d60ca055a9d428918a0d1614f2a4011100003232878347232b691ba862055140249789c3864a75a23756b4810a75ac3636c0a9010ccc84515e221d985a52151c0400da08a4d84dadee2de72a094729526c656909295ed2b2de50243332112224689591183c83465a5b010074b25531172359aa4c9b867864acb8b769c986a2537ac6a010620010956855368383682acccc7a2296b11104002431175c923b1aa8654b9a7584b769328a769479b613259e0000008849ce230a08ee1d652a8de41594090465e508c62d961d6cc4d1689a192c59cc23090801e129249248808884044190150d73316115599a9e6a0c6dc8c4996b1a959006e24ca51cc211e2e44c1d16c225ae808415351843222356aa64940170386127a35a9602024938b75894a3649c75a1759b8462bc902698cc4d5511120450a8988dc040224d5de84e9651691c64a1ead85a620c99edb16ca58ad2250042101108033233576711859aa481b6543158c3b731a0789264972a06742b209678062b49014ccdad952488a6244515d56c0400d5d8a8e70e2b1109466e1aad25ea05ed219869e6e5f0a25000000141216355242363598bb6747a9b81a7024025b906b413a58699c5234961856183a58c3298004644a208c912522209ed9a8f2cd0c059545e7286200981c130deae56d68d8a4d32adaca4dcb1296804923622431133369547777a9894253010026b147271b365a8a3469c5b8298c7b41895489c5b38ca29a28dd8455228dc5426119980508c81ccb2d46581d41920d5ee9970e85165e26909a6e32281110984566668976224589701533401a2b1b92067c60578a34cbc3a93572874b5a72a6c8e0108404200cca214d8871d52e8e700995204e0968dd02dea58645d9d0609a90245a4de28511119547222099774565540133352842019c16b0b2547ab68a679b6847a97a8b4782c68e1200000125111243499734b925519ac686a7ab8c603501654045c2b4837a9a3b27378249812b27c199e10c888510d99aa869d2555c0400d5a109ca84d1ac9944d256296e4de2c5ea6722d14b1a303611129327844427146555430100245335a17ba968b7572168ab3ca268b27a949ba65897901261888bab7a52013309982bba77233601544196083b960738b5ac16824c425a995c2767abc52237a4a0080ccf15e59044442e681b08888e1e215a5044c567008d5e6c12b1adda91d6ea5c9298028d8a5810333bbaccc1222349a4a611192858746952032b38012c764059a3a476b99a5740567104b619612a10003a080032292483200303100302a00302900302840314a442401824444400008cca1db1f219d2d958e52a9d4924702cda6042724609d72ace1055adc92e01a0cb169418e881111000034437656c542c55928a873021190345a907149c38647ba72ab618265674b35a5b0696094e4060488961d2cc1e51100598d44aa26c6491c08281256b1da0e30d5edc4e26b29152d60a580c400c0a800c0a400c0a100c4222220d6e40ac0000744ce6b89510652b4820832480b9659192c6e06f6c2ec712ad456f2276f33005400605200605080619411159445622565684758aa47501303782b916c14c042602a258ba7397b568396cba4c987532ab9c105200605080611316139533382a54b294884446c7355010021724a19c834576892cc76b9891a65b67289a53cb743b5a6a4029003028403088888dcc9a3a00004c418aca1b143394d2c508024c302b20a93a59d1183a9d25dc91c51adb8ca082840304a49248000084c48861d990d26f19a0a4d6958411c10e49ad0a2e40c6ea1d4a16b1cf2051b09ee8145ea68000011134437656cb58b55924a83170270619459a03b9c34287ba86728b61637245451a09004444000d10dd95ad49d56492a0c180a46c2116685d66cda89d21cec609ad90dd691462e380a74286222a9701348444015531632b743692407420c5a1b86739a587b98a618b9236ca8e1e61119b29d6ec9d88a22201000c5146e66d1d8a20caa28d64984de5d2964d6899c58854e40179134588839a06645777a0122256430c7b96607804873195a4cbb359c1a63a48957a8cb901244da8ccd556098ca2c8892591005c14612ca856a0c900c1531865e9f1a65aa1ee2cf1892df16680c800c1264c64c6664aaaa22aeeb3316860200434910d234e6a90aeb4859734d036ece8d8c79752684f930050806094d332ac8666aa2230a8d2509002e06c585752226ca0f0078aed89552f70f48a4b174490566928008a2ab93a0333a2414400a9909b19358b63aa0383c65d22cc0b954b1a2d4e5a4e3944092491bcd1c42b4b94a111120ba22199980803a8b6351451a4592c21cb8b62d593cb5d4c5d3b0ce29daa1500b86732e2222668c4b4000090f770ca4028668d4042820f0d52b304ae6b92ec44f0c752032008841233956341b099b22200aaacbd119084081bc206263b55a1495634c55b1cb9db5e4a4803302ce222d4740f01560013662a508af0c764984f420a419426d2a8e97278b2f4c87790020c79341c41bb99992322b328ca2a94d1a0080120d94e433c1abb1aa5528de249549435b5cc09d3b5bcd4d04eee24466666222ed349088c8020114a4b24e2ce4746ce689157242d1752b0936d572ac8b072c08889cd992900003c43d549191a342394d2d28800cc20389531b9652db1883b1dcac5b49e12ccc1410006252454561a13647a8b06cc999437734ab78580122231505c196705690cb76a83c4a8bc4381ba59ba743649b87ac105080609442224ee44488a8a74b26d18ec8c020070e4ac2ae24e92908b26d91751946b5366d578c51269753406400609022011000387647b868644925aa26138429180439098367a5b4827b731a65b470350178c02840304a1988aa54bd83c34ac23d80a91b122161801b5c865ad0bc34d29bc5d490cb52c4c653c50a6cce22ee46852a4228869552a488c0200730cb4c226f4b0f52a76592d0924d6a50966f78f450f754024924190018188018150018148018142018a44444000190d50ca1121dd6041a9eeb248dc501da2680c69465d0ae12d9724c9ad40a54e186300a700c400c0a800c0a400c0a100c4222220086a864a4868ea330c17575004e2c06cb432cca3270e8eb25464109248f2705178320054006052006050806195223665477737a1945555a010028633a276996b582475b418a9c8921ba4363c174878294900ea18c44cce51d0264221916cd53198048895c5022460c15cf210e6a32f29a55ec529b1dad6916ae680053578b8638444086a155777437ca4012926133a5671650a4b04787c46bc2b91b892abca98372495a0146a95dd154a0c899c8c8ae5220d9180400c516329dcd4a26adcaa4710da069a6ce59d32d3149a26e80480cd1a62e5941988c512a6a16ac889005dce8548dacd900b282a7121af2e1e5466d63104b1612a25680122260b569000793a1b5114635728843967a20b2631707b34059a41b09a6854a539168c451940199a049d6511d8992620d22ce0054c9c55119c41d8202a3228e4964adea46e88eea70eaca650 []
private def s12 : State := ⟨[4226,3136,800,225,31],(readVec13 [0x2121088520288142094049024412106403101840a80520288142c106043011804a10504281140492048424112048a04442211104,0x5402841410a045012601220908482240912088844220c10508244111a00c206083021808b005102841410a044902441210860428]),(selectMasks 0x37e7cdc3fffdfe3d8f80 initialPairs)⟩
private def t12 := readTree 251 0x510800510401445508001e02001502001d01001c5000f50200150100544200f45000044400044200044100061482900082880288a0c200a1248800448401418803c42800442401414803c14203c190000188000184000150000148000144000142000188005e5228400228200a22884800c84400cb00000a20000a10000a08000a04001ca60000244000242000241000240800160001a42001142001941001940801a22001122001921001a0a00110a001f9851000050800050400050200085410008a10024a08024a04025210008a1000ca0800ca0400d11000891000c90800d05000885000c84800c84400fcb809011b403b3acd52b49a2d148c2320d1c293894c233aa28c9c1c3a53905020002505555066051059998dc1400c8861596526b1319d91854e9e0aeb1cc8629e60ee2adca64e0ae58545551111497466662820870392715251960c93a06184593b6abac84273473b8ac98c12634a29802a00002900002880002840010a2140020a201e0a401e0a101e1440025289100084800001113b3b2a130bbb0c48dd1a0ac03811c4914e64823b1ad5c3b0a52c1b2e51925ac3551a63ce044444222ccea92ec0d0174a860304a63122493904ec9214a68e0ad4cb6e628c6f73279452005400f10900605200f05080f2161869856a78443111501524323a014791066c09b0b68a25738a7b3427b98c83ba525497c9010508000620011142480042520a101e14400222910a00109489100084988889aaa199cc3a4964cb43300801130a8ccab1d461be51bcd942532465d3c943a35aa2d3c5d13a5d1004ccc82228856f2a350e0266644ad2d542080c8e169650b2f4cf48b310f62b5390f6a5137928111110888b2b2ba1863cac05d19a00a9410acbc42641233985acb2c82559cbb0a5cb3d39b0d4b019003c18803c444444488895d95912ce11a261e8c000946e8a5d271f06615e9810ee18e95194ec92015a98f086602440020c402022844444888951d51a500ed8242aa10804852495f26cd9e6d5a0e9f2901e194d630d8d5f2d0dec6603111137633376476a010024255b91c193978c53a8762b495764a25b8a8b648396234a8a02840784a42568638a8723636724473a5040021198a56b64a796817a58942b3c3bca2542375631bc7971b959c03200804b8883aaa23cb2c808c80a19b111258c528a382805cbd2c311bcb5a5451ab4d13c645b1c6014203c2444409e510a22cea00de154e900558e8971c6d2451424021288dade248ea5daf0725ae3189da8932780a101e0c800c0c400c3288480304911108889a21c3b5bc44b81dada48553a980c9420ca5b45e4931bae54214032d9bb060b1e5a2c2e0951019004018804044c998c854ccd1111c61e140400914a8e185860ed265d049e69a1726add972ea2715cd1dab2480a10001292414203c25237299a133a45b411158744201602258ba913c7340780b95a87b69294623765ac781c5463463b99a04444488d0dda5c0dd21a42a9cd482d056485225a0654dd82ad0e3121c099590ed60972da40427773544388511184501603922b9871158450730863b2a7c94a3c6551b6649b2a296a78e02840784a243bae34d4b8a0aa110081a3190832493d032d3e11da44ad35abc44b9add0c491c945ac7014203c245985d0cd4ca10a989dc0400914e169a19cd18eecde4496de284ae693165a4529612b1e2380a101e12401f22c262aa8ceeeeb0b06d2a764020068444e8312b4d2f70f636708cd2946b4633054d9728b196f2c230b44a54299ad0c13aa925a3c8080121939db52ce22cd31a0c165b9ccab54558b3dbc0ae2149b4e083100083080288a12400212200a2285100085080288a4428004424014451220011210051145080045040144529aaa88889cb9b3334ba484102390c2cc8acb0628835319625d2e543995a1bda4514c650ba1db4d022222ca8ca8ca8710ace054506134302f2eb8f028c073654ca48147268a150d66d7904937242088884322219999cbb0091122b880b18241cd2a182c4d3db64363dd4ab543dccd63caa5d490222224444a8a8ec928190174f260c42824b2d0919026a0f56d2a920d4e72ea974d6656654f2810988a49ba2241aad43ac8aa80b01c13200bdb8a2903dce14654b1bd1b413cdadcd432de2451a64e048800448401418803c64444448888d10d6691ce118c1801e8a2485d4852ea324658d2de560d5a272eae8db161d951d72e684f504e2284aa6a28312d1264e40200e6b2ad62830474598a54f27690d14e8d9376758c917346d84b3c12200106100f112221111656545925cb70aa9431031246177822779a650349845098a6354b08286b36898c10a2001094910a0010946e2e04c86664d18903013548802aa4656e0f109468c1498785342ad6ac43712e3178f32d747592f3c04309a1219c33bca48880aaa41949b8c82098315b8345d3ae12b4213cd0dd4e311c53dcc70862284aa8886d0ccc630a602004e4536a2d4b086f3896e6304b3475370c2cf953094b0f36d2820c8a14aa22399bb331989a808013993240b628a53b4a9d3ca9465bcc65a950dd4c5d21d6144b048800418403c18803c64444488894d5cdd19d19441801e0e5b2c4a48d522949ce1b2e6920de571292686e2945229e488b2632448555a45618c3227201008796a95ba4284352b5218c76953731984617bac941637b2a98121240021285100084a000003232325652333c65594b717a4591790384c7563b06b6321b849a2681b9425846a91a8580ca9e044444890d0ddd90c11ed416a4d881604dc855c9a464d2582ae28d0261d89e2d2a311b2a2406aa642387718217435620100635319ca829724b747a5619a783a8546b3c6b29b25c75b48901511185d48888844561d15aea004019ccea5d04ae14a310a8d96f1ea6c5a51d62e9b0f26224d926842880042566eea314e0ccdc9c450d89a8050194a1d6adcd854c300d8b22692d5209b1ea646dca8721271e60959794883a786322220600a1431642c7ba8b3818279a65cb437b645915759835214388281000a80802a21007a2200022100022080018aa10003c04002a04003a020034283100083080288a4248004244014450a20010a100511488500088480288a24400224200a22914200114100511491820011810051105886311a133357760014220ba189153706b9736542987a5c6ab492491c256b6b37483487c940c0400cb0000d210008a1000ca0800ca0400d11000891000c90800d05000885000c84800c84400f481a0091100c1ad0a03c33cb83649ba428db229cc3b4a9a4ab421a2c49b9058000690800450800650400650200688800448800648400682800442800642400642200786e6b158c0051e09966d461551d8ca529e269a00904e05d90809ce504c09d000000654365465437351819a70219a07898b8705642b39a4563ab7234561a2c314c5b62bc794284445cddce18d11114d4060090944055eb101ad1dcda6ae0a60c996e8d9e696632cd98a6d6500000085435435436b336812aac11470398bc688702574b96a6421a7595396724b652c3259094044444888899595d02e51260329ecc1a05c925208a069941ece656d829cd1d5a6d24d5a94ca866044880042444444888894d5cde6a0e51cc214105989c709d642c81ce2e91b26cd61aa522531ce8da16d506ea7051111574725594247860100833269a1771569bba29b483a6543b87482ab62a96457358c8e1122001121005114508004504014444444488c890d20e24c9581682051ec0609d1a410a2a70d5ed90cae29a4e95a6f1d5ece5871258111118435436436934750a2c820671598c97b178432a06b53486a0236ab4956b3420c18c04444550d550d0dcd1c201aaa0981484d4662e4619255caea4d281c94dc0925ae4d0adea3846f6463326468a8302a8cd4aa5040200ce956b632c4b0d28507388f4c6f1433962a791518546e4cf374415545bccc1dbabaa2223a83181088e30544a4485a29db9352cdbace1c13b151c232ba89a149085100084a488500084a448800424d550c4444cce61d1a19a49d2404009498655864d6a328de6e0929921f2ae4a1d2f1529f0eccb2da78411102666442b79a751801333a2256910614600b4b25a97867a549887cb5a9b7845289b7901084820e1d128edcc659980554c9c9928821918032069ced7260ec69e496e59f24611e6a124843114255544436866631875301002b229a5165843794c731825a93ba687169ca784973a67cba9800000888890d50dec50e450f1e46aa03004a4189572e724d05e29968d219d6d21d9cd6d195a0b268594981111248343a83a434c3601207b7569091148a5083a2c87b56243659875abc69bc62372b99a12c78688833929789444447a83050021614c3b584369a935a8267b192b7ac7512ab79a53661243980e505ddd10d569144e140580c948aac25dcd141d58eac5e605a6e12629ad061a909a262818239992234714588440160575326a2b7982400c8391576a146c25ba316784b335b9a8a10a20010a100511577a51611545b483391234844a3365250100698274711453b7c353ba928c6a48c62b9b82ac9679cba5cb6aac229dc9d8c951110d4444514988804020d5864b0dc4d6a909a1272e95c9aa72e16ea24d9ee6e61d2704909200109428800425111111b39b08888a199c443ca65040020aa9411bc50dc98ad1a64bdb5b6524abbc5324cb2d65b25b95106448422267308aaca928e02012646e304a34717255728f158c916d2f4ac9830ed8a98a54d240b38c3a11112a24b63cb1d808031a9a8dca4621121540cadbb64d322bbb1e543dc54ae1c514a08905a9ee9cccccd15c445ac88880425492202d8f042c98ca699162df1e9a55c565a2f1e2911628e704a11152242174465898601034826302ba71460a2869b7a5389a5794157bb6859357a238c10a20010908728795537aa01ab13544229c01463023b852a955406a2a816b7931739c68b4c951cb648247ca9c1059850cdcea4a128956404015cec88d971921a8d6d09d726065e2911c7066289a2ace630428800424852dd2490d14d58da045568888040188de32b1a449624c91e8626f2d24e9e18552e5ead60d9e6e70551114773761953465880102572430a2511960478386ba4c26b548993b76aa36bb97a88c301000a81000e80800cca0c40020c200a22909200109100511448800448401418803c288004284014a4c8ccc444449d4a162196661c9dc25010c5a8e45de031e20a9a6d4ee7149928952daa32af149950c6a882440020c201e22eea0888a6774ccc540d31004628ea240f6906e08c36d04b5375242cb152796eb53662709952822440020c201e0c401e144002426c4c22222646a4ab936f486c60c008a28f0d82674b2b70528f94c574f12852d16f50e57268a373406400f06200f1185041153377771104666013247542b061163707289a465b39b8a49a8b525a92386c3798c112200112100506200f0a20010a100529727511951285244448114627709303ab660711784c0442a86b5759cb263a2539ba86a9c5135a89a09100083080788889912119ac24a4b32b080802c1313d09931c4d62a455cba45cabd30a3da9cd0d9b62bc61022226cd44648ec86c5934ee868724020130ab6e2cc38f12ec7885573452696b84914f6b45790736af48003 []
private def s11 : State := ⟨[3136,800,225,31],(readVec13 [0xc046013005480a105042811404a014a0248121090448124051808a044422111048814242111084841414209104482140c2051024,0x2c01440a10504281124091048424110c08504242110a40510284141094049024412106403101840c105402901440a16203041810,0x2a01420a0850228093009104842411204890444221110483041420910446803081820c08602]),(selectMasks 0x37efcdc3fffdfe7f8f80 initialPairs)⟩
private def t11 := readTree 4 0x81800181400181100181200181400281200a81101d72805803 []
private def s10 : State := ⟨[4130,3136,800,225,31],(readVec13 [0x21410905202881420a084a024812209083201880c206082a01480a2050b101810c046012901410a0450125012409084822409180,0x5402841410a045012601220908482240912088844222090608284121a00c206083021808b005102841410a044902441210904430]),(selectMasks 0x37efccc3fffdfe3f0f80 initialPairs)⟩
private def t10 := readTree 612 0x5180001140001110001108001104000a55020015010051154800078080054080074040068520a40020a200a22906400006200006100006080005400005200005100005080006200106100551442800442401445224400224200a22914200114100511211112663622229838438850100459c1886102675267a23945ba8778b349a5b3c9a4567ab93c647aca20a040004988889b131919c13b130080222bc0b0b01c2cb4dd1cc593a5299522bc493d5ab4abc51624dd4b0422224e8e4445092a8a602006cc362b8e04ed24eb24b093586d4930778e958770cab490e75913031b33088889c49aaa53a1983c021128b4809e485b2d28b9a13544cc653a159bdca554392dc2362ce0905000885000c84800ca20000a10000a08000a10008a0802a09c28c0330b1998092194d2402b439b004dd30e4d3a92458aca5390aba434be52b13d9c50622226c4c64704e4e02006a8a2c2f4c071312f4d3164af4885370c6a4eb4d32984e87571c244880042511aaa9088891111c3ba3ac4808023350abb8c012c1952549e3525a9c5a4b63c3cde1c9e3542a15e4f0622226a4a6466e550a0200a8cc48322a06f506d734f71284ce58a9307144ed30f6928775203091119999a330cd21481002b8b9d96619033ab4c4c8b53a2c22c35d0c2a4d54a0c3c5a9d4904222e666664a55690c408004a32ea3967204d1463714c8af72c9504b2e8d4f30f68a30735240608000540000520000510000508002942880042522140021291220010911111243243248853746660700557c617ba606892b18142a58c9384327b5939bc463249a8159ac9c00a49844510e6204da405148c9d2c840659029cac24da296dce6a19561f119a8d5e22ad5e40222221116565449b47810a33008125216a98768825643a7b96539740a941b577a9443c759000a989e90ccdd80445991c04d54884d0872d98e021c269ed653226a0551da70d13261e8a2ad65822222111333657c754654b9010a7c30132721883065439a64975b8c568ab94981645ab98472b99a2215dd58d1306ec6098e61c042a9084122cdc9c161a524ac4e9b15a62d4d71e8c95270de4b1da600a80000a40000a20000a10004285100085080288a21400221200a2289100089080288832b33ab999d29011554e0809a3909a3143e31b81405b6548a2dc52c5b23ca90cdc624de1cc2bd4e044444222cacaf8ca8d01556e60484aa30330e27026ce094b32ace09674f36c88072c7365200115b3a4999ba0088b323809aa9109a10c4b31c03c855be52a44ca5ae3d455c0aa3561944bd4b0c96aab31298f522228ced0020746420b728a2e171858a72ed094448d4f126cf1296582b3446d30241420001880044509200109490a200109488500084a489100084a4508004248444495548888cccd91dcc0401118a45e94408e1ed4d61e9ad325eb122e59662eb226b18cd2f1a7031111358333322256520100464639151a037a22c2a85b674a959b876a7849b8279657498b921159dd05911108889444040154e131c484124a2ac98ead65da259ce962dae24ea6189cf2ae48211113334a2255578325010076489b1ca310258c9564a27b68926a7b839847a4b359a57a6994044445c8e48dc8d5d0dad420012a586c7326c1d51656a49e1acf08d1a2b1ce09aa0d589d0a865806266351533392715879014432286a65059730693c029b174a842ab187617895ab7a85a3c8940444448ccc88895dada25d53324d29a0008c584de0b025e6716e811a2a1d9511cd6e91629c1584ae7844a2aa4e2e444466c8cc73470a030088ed60acae6e4b204663589316d034f699271952359712856d3c033331a8a999913ab880a219414313182cb9832d10cbc5a65255a8c3cce0adcd463d5c460d18132a888d76b040344666b92046e2c276f88922c86181784cb78f14a550694330aea54f1314d374022221111435438bc306438786c025a7760212ba14958080813467ca5953c9876b495a63a9b46794b9e11104444889dcd960e9cda01000c9c590926c5c0a15c5e60f1aad565a2b0ee16ad72584caa650488500084bc48088999b93340834ba2200a2a912504898db1a041e193b2d44dd94c2bb53b652c5be24d15c4d044422226886ec70e50b2494ad4003052624e91323286cae17550eac76e60a2d608ca9751c4a38110999ca08835d2380c2ba1151838c9631c011ddcb53a42c25b2bcd0b5ae50b244a9c801900181880181820186510900609a118227723a89554cc548114444301602324a01c971ba47055b793b856ac69b388b2967865a9b6c735a410444a1a0d111595a55064d5405c0ce09ee85820611409b255ed0ca89ab1e56f26a4ad9d260ea600a100012e2223326b968c8aa48f5108e726e8d602004650342ad380b0eb69396ec8654f479308d6559950ace64d3154050800094248004252144002128ccccd5965c889a85565d91a9c06011084a4d41a6e580c88dd690632d69c6d2321f2ea62f19921ce78613114363679494481220120b75327a1404196208ba5bc98a376358b7a945c8c67238a56901ddd31acccd6b2dda15e0042688c840de952dc1210c8a1469b25a9c5512e1970865a54e1a40738765a434111225498b01002532b36811c20a7a44c879ba536738964b591b796a742a589012062ad110888d85da1555aa6cc04015ca5eca1f160114d09069ae5f0cee859e9a462e728d8c9527041880041840144509200109100511485100085080288a21400221200a2291220011210051145080045040144484444998c888a60d90e1940401214645b1940aadc9e88e516a2dde2cd26968f225159e68d91f2e70375763b1333344441510100792a8c7141039483b435bc962a89865a72b19865a6a25627a59204444548e48d48dcd4e1c180251189c4ee70162865c54a9225ed0d59eca0e89a161a9e126c650636661111398355872a7307901244906c51ac9b0815623b8456c3a7482cb7832ba947aa21569612244002122222248884a450a924ae6e12008cce2624a8e0499515175926caf2b4d718753706e6b164d0e330188889bba9a9a22a3008039193448a23881bd5c21562b44d9cb452d295a344d3293dcc506a4aa6222646e5112a0200688cce2b102406f75756f95284d2468b4d650d52f38a952d180889b93999a122a34ac0aa62d980803a13518b5b881bcc4a5952e345cc923c52b2c1e354e45a295d50088500088480288cb08111199cb442a80db222009ba2954822c1531a016293cc58ab50b5d644bdc30cbd6619de3a4d0a6e8ad08c8a6c87234a020096444f0e99120946d546ac24f1747722a4ea37527393718f1c24288004252214002124aee494244449166222734e666602c0b08780e363324700565096b8ed4d0b3497958ceb3296c8d14b44099989110888a392962e2da49c52ba000b19194d0bc84cba2dd4035c3a32c39b5d345212b05cb062c26aaa46668c97508c24880201452eeb8352ac068f092699744f10c24f378318d730a546b7300b11114a22bd9bd9889ad9a300c012cd1c831610b2585624498a3b2abc31cbde52b53e42452bcc0e6422244526cb06b66b328ee0200528cb82e5426052ef2e74b8d168c77094b90d596b0328d513038888cc5aadc52112933a54339a1bc32808021960c892cd82d395961db4563adc3b61a4b21acd3464b9cd25618080054080074040066520a40020a200a22906400006200006100006080005400005200005100005080006200106100551442800442401445228800028400028200028100028400228200a626aaaa622226666444032084c2b002c60a6e4472f8974d1156c938ef297194d0e54d368b4f241408000931111362632338272501004645715163983b5a998b274a5a284976327ab86978a528436b901182001181005113555531113333222019042760515137032823976b4ac88ac469b779a8cb468a69a45628c0d554c444cccc88805c1099185404c20c948e1f2d29a5ea62d3196699e225ea5158a1845255411114244823972880100356615c7184638acab823a96742a9b75c2789b39b76a2934b59803040002a00002900002880002840014a14400212aaaa4ee512422346ee8cb4d20f008266cae0eb40b823251528d6752c769050d685850336728575380888002c2a1a02a3a90c304d39d1158b303c8c5b0caa543994259ad218394429924abce0c80150000148000144000142000850a20010a100511322251813339868141659aaa01073024c21a13362a4ba7968c5b4b8c954678694b7c55b785a2b79c04440015150d255cc488986a8189c8c410065e198a95d24ee3126ce15d4e2d262d4e1f09640442222a6664caaed14acd6f1732506f4ae880208405282d462b287792cf75390b6c4af194f1876970f952b478d6405080009311112454624742446365932382010038579714183c3a87bb269c57a6472a9b5269ab8ba694ac599e106200106100511424800424401445214400214200a2288500088480288988889b311991cc1294caa380802342c0ce309bd4dd194ad5c23bc5924d299423dab3d62d2634cd0822228aaa888844d12ce0200a466d4332a28b08e514c7738e7350f6d8f054d2f97566985200d0a321aa4951a2c308cab808021a95b0a4b8e41395c2d1b3dcbd2c931c51bda34c652c15d4a0a86ea86a86a87852ccceee0541638d21190ed40d6ce8a625730a9443278469370a24a630f32818cc18aa99999112b2ca44dd5350080211233cad2c1d399640cdb263e50b243d8bd5cb43e5aa1964f0921e20a51108d84446aead1488dc0415418f2a0505d088ce18aaf165e26dd5ab1d8b2d28e5cee5a278381a643339498192a5a38260170248547ba906c303931b5827ac54a192768c6b57c662b53921602001094920a400212920c80000c40000c20000c10000a80000a40000a20000a10000c40029288500084a448800425228400212422224aaaa44446667092602008eca334a2047704f2652ed169951588f2d72c9571158ce668b5938140800093111132662333289570100429591c1603584367968247a65368ba47a487b578a5927432b900c4444d494c8cdca55200401099a870540dd50da26e5d0a9ae2caa1e54e9ee11a268950ee648211113333342277887240100656b318a310257298739abc246549a5b284697a59748a76ab9940c4444d5154ccdd1e9a5c0400c91a4631440de14a9d5232a49ae11add64a51aae2b09dc8d6e504899998844448889121e51d00401cd545a585009a0c915225d6af0d28e5e1ee2a722b2d4e4cab2605542581111427928201304563615c017c80b89a92a647b34a592276a48798263734b98a08cccc9555488845f00c009185ecd4d6c099d5045ab1d226ea4611e25ae9daa6050a2a280c20000c10000a80000a40000a20000a1000624aaaa222444687282ececf1680200d4706a322404b294a78f4c997304970ceec91732f9146ac7753c0608000540000520000510000508002942880042510a0010942222200086a8704ce6ae7324174d8c4a20208eb2530522690cb56e86f516cb0874e735090d7933400a08b2299b23bab880991192448dd2e3183c05823394ad45a428bb4be22d341acb55c50444442228a68eec8a8ef2394a7400250c336af3205348ac6116906ed6f68c69410cec4b120333088a2b994193922c3008020994db540904592b131bc4aa5d29bd24e23ad1bcac35ce24801500001480001440001420008521440021288500084a8aaa8b30cb89999132bda030038924a95b28561aba1c18d245e4e4bc520dbd4c124359c14e1cc0222224664cc506ccb012146488102c26aec076ad14528f0772f50a52f748aaf30a825518333088a291c98bba2b0080211954b0b0b85c3a963411d4a5aa9cd244c229bc5bc9bd22c60222ccca92f6e72f4b486020442647432ad0e0c1178912f64a756e6b299168eb18c8d5699202482880002840008a492491088891b311111bccccbaaaa3008021a2b0c8b2813453ad159e53a4353d9e44a43d2c53c9d92465cf06222264aa4664f32b002006488c8376a206ed252ce4730ad50f4b374cf169152ea8f1518330b2cdbbca491e1bac524008020915134b3d04c1abd99dd63a28bc23621d4295a8e1cc3624a06222244f24668caa8cb06aa0200f345042d92206b4c92b6ce91274b70ef970c9956684756e92c088ba39ac9a2b2244cd319808112b1048a0bcdc841ab1b20d3dbae454d1925c1dbab4243b5ca022264aa666888ac912aca602004ee4c8376a20748a68744b30f6c339114d2574cf3086e5152800019221199343db02b3de4c8a0d394289845a2c9880644c13a5359ab21564b982b54c1339ce4c0266424428a29092066eec412b556d00c68e466ae0410d82a53516291365348c2ee3688d8f12806400206100206080219133312221111658285435b9577030a96b40738823c102418756b98a459a629ba7544567a8271969c028800028400088000031888aa4119aacc5bdbc4930d4a421501bb018c904c5c28b3d6235abcbdd299ae5420be24ce01440001420004530b889219a93c12a9d5c1132233008054c3dc0a9e0819324c3613a545c8ba54dd611a59cab94e5acf0182008240445100018e1ddada522d2884a9ce154a05c105808e6145ace694d2ae651815a6a0d1c2e6480a20000a100022000004a422490cc448d0aad2826e7436d66e052a2a27211010483957388f71534e84cf3884d8a138241420001880044509200109490a200109442800425130b3138b9111199aa2a9d49c3008023aa9b2e398135234190ce2545ad0cbc5a655cc40cde5125e35000c4cc6a2a667256eaf20288624514c60b2e60cb76052e36950854a30ed90af53192ed951c188889144119a34aa4ab9aa80803b212c0cd4081ad34dcdb423c9d25b4bae3c2d5e1a11bd15cb02220e8e6cb28ca80c2c68ae026450a56c334ecf561218e92b047746836d0cf96a95126b15732c088800021aa1c5c99361c3c3610ad3a5b100cd00cac141401a35bd2ca9e243b5cd31d4da33ac24d0648000064a650aa3098eed22974a470328ae114ae203008774538c648d571320cef8c50c6eb2c2492255528182222333343547649b010048966a53b860297523c194ca6b7c1a78571a6a19cb7542839a0d1084444ccc9a322515f01028d89482906c560c1a6615e6ad89921e65d44ae1a9c54ede3834773a1133354221b26622010034565ba7c716032898c5481a7b92984296889b45a9635b901880000d490e105619dec85a694c9604191c1695c520892ce5d8e126a5d00a4dae21c2ea382400002332685875b699934159a72c7613408074391081625a4b8356ba84905682ab97cb3920582490ccd4a202195129805dcc694a818f1158d0116c862e5da9c98626255326e16c90e380a100012924311127a6a29623229418b7340500353bb9121790a14789b62c357488576a46a9cc6548928a769a044599148e5dcc515804010908e985dd842e0cb1a08e692d54e52a2615e2d5e5e9621871115537486b88817342556010036324a21885107a69c578c632469ab7b95427b94a59b349200000904449e264ae25cc268d506a50da0d81416145eae028992e1cc5f2a5c9908ead8986de500a10001284900084a42880042400000c8c94ca11de71a22c51d698c6c601c11b15292e014edb04a6c94ea70649a9e70e588625866611452393977456010041232a7696170b835c69238a4b553a94894578b17872a486044489525ad8dea5610c0400850c8d05d4a41e2631226da94ddd8ead316e23159a8a5e2825551122284779b46a63594010021833685ba120274595b8497a6374698a7ab6a81443c6592120c400212909200109490a20010925255a711a2a639341634c8444b5010072249533180a4758a3a67b1c892a956b37cb869c489c65c7b9a404454d14ddcd2110245a15405c88d8814521469ec102170e62d9e991f0e66892daa2e5db0ea5000043253243282421875556610caa3661502951745b8186c3978a4bb24378c990247cb926b8a980850c84c85485e0dd1327141028ca58250e0d2d41d95d44a1d68d9c5aea4a269a06e2d5872e50566649aa2447933511382bc346255010027b71a61ca20435643459b382a79bc586c8192b794a38a97a212144002124a4b2822c53291662c26546872a02004ec870a3634126eab8b49364d0f318ce967714cf750951393c08a9a29bb9a429844a23300b928b21030d12cd3a044339ae44d59a58ad4d3151cc233c5c7042642642a42f108cd218690b52360e0c90e6d6a948e6a4e6123842b520f730d5046d7391c38888c5332419193139c3d1aba3400802a195d09350834b95954c3a5d2e39ab4a644abdcc621adca50090920010948510008480000191921940c593daaaa58bd536430b8402cd228a2c011b63cda195b2464ca12b91dab1ce4c0ccc228ae6e66528a4c020082e644ec6c321346aed5052a996a77491904b702b34e9110088a229b331c9c2c9900802a312130bca08431d353c9dd29453cac1d9642bde45592c400ccca2666a96023108aa4c90026ee68450ac2030c6a176d4a4f69932978f552b053505356d2808889324a12ba9a2c5b91451c4030018bd1430aa1d82142be5941abd4bb52649ae2534d95cb8cc0920a400212920c80000c40000c20000c10000a80000a40000a20000a10000c4002922a4e9532944666644452e8cc0300a2c0e672538052a6d6902eb5894ea317248d66f08d758f6b5938061000060800054000052000051000050800311111674b8b0000684739251a22c936100515835bb98a32649748a7c634768048397670b929203040002a00002900002880002840014a2440028c001c8c001a2140020a201814400262000022286ceac7774f530a52620ec349804ae068b44d31472d0a84c96247096c8a3611446000dc6000d05100c85100c21777962a8413144015562032479a646708b03a1694b2187b394b6c138259538a78002a00002900002880002840010888895e29c8000334aa219345d411ba2884030c020ca5951bce2e5395ac9e32d1035c98a139cb08aaec2d51042228b0a88f3865294eaf202066c050a36d084f971734e87904f726d994372858f52a534d9502431a885bb92526411152457727743a3901002362b1678147bc8baa2543c965c73a9649ca859ac8b47896a802840004b933c2dab2888d25252192a10081c903b438d8cdae25bb451e4a952a11bb434c1a45d1cb514a090620010934557bb7aaa111549666293498347010843026511b46a5a7ac8723ab95c29487531962c8978c56b23a221245e88c8d94991d94cce12c04010554aa48ee60cb0ab1da0526e0d519ead19e1b05db2de25066657474221115957a59222333010034968761213a283a6a759cb485498a7bcba528b546384b98120a201212920c20121283200003100003080003040002a00002900002880002840020a37773588233b446664a9124430120a51076c8a93480697674b3152c8b5973c4cb6a99cb1522c8a69e01920c444ccda81e092c880565188f106871cc81a0c2d59e923265d168a16ddd62e58d6ae6480c40000c20000c10000a80000a40000a20000a10007222220f4eac00007098a24744930ce2040774840c2c272f08acb734e68b0f6f670b2295392006080005400005200005100005080029212295789b0000bbb798221465a41c3372006bba64261c2895147a31589c7b9705a3789403829802a00002900002880002840010a9d148a34c2888db419522a80801a3be10c0b031a94a4154c1aa33d414da539965dcb2ae3dd4b090520000510000508000610092121510664449326980b83336a22220147518501926b64320433a796a8b4c1567c579a8a8b97c9b573a00290000288000284000c90c4c99a590b5b42aac99110080353ba2c59ac01a911dbc248b5355c21b6294e20bd4d23949014800014400014200066095451d998445d14ea20c0401c8d4a54505c1da19daaa4c92ed1964b0e2692a6cd6e28e384905080009492337659a355b221116668c22453401007384a71c160524769c52ba598747b3ac92cb6a86b93549829e1d4c44da51269d2211dc940400c494b1ee8600de5cd19a523168a45a9169da94ae520dae388641134864406663579015231732ba4a1664078009587923bab185a2678b5a942983b8a0944ae4888e8e1d445d51664ccc040119e12db0ec4094d8aa60eb1dae29149165c5ea61960a52600c80170c40170c1017326eee72a4668c9028ccc4886e02004a2534f112c068ce8cf686a255974b15712b4373071259280508000981125957a36361134553884701003243291676109485ba5a7849ba78629c5b4592b7a637a4940284000480001abc51b0888c13d40121944ad2599632808c965ca04e031c15bd22c1bb3c0ab1a53a0db04c0142000248488de510000149e964514520e99c5418c826132e14a1258d46de4891eac71e5a8e5502d86504184024249c45624d55d09999044d1164888914cc0400e2de858a441509991331d6e0e69d6a3270ede9aae251aa72a0317755458322267674673334440100a16825723ab09a32489756198ac781c5bca63b594928649822800022200022100022080010ac04002a04003a02003a04002a0200a52905200105100511484900084880288a428800428400e4510a00110900511489100089080288909110aa28ba38c21a22a4d4b02801c33d122cb9e15bc928c3931d0c549de35a0ae533d5c348a1e35d10444442222ca8caee1180b2134766048502b222a502ace69174ca146f094ed0968d6f58e698d2c1a4123330999cd6088c4d00ab9815a4a0b19b3010354e3c2d9154c5a2bae5123cc0dbc3add64b080000088890dd90e1ef1d8e224969f04648308de24126551cc6ada8d2d8570e29159946ae1141a270222221111547546765919a7b30025211493642845683a7034b75806870a656a83a38b08c163355dde3c639ac3ca36199ca02801094d1b45e41b8c1dc14ad25b2ba49560a2b3cc20bacd30921cf12624442c6306acc686f3004008a94f654c46d330d0338b4e97068f742a6b2e258f0ac837124224400224200a21201421400221200a522220000ecaeca86c8ad7015430441230172298704ce8b35676ce6a8534ace472892eaa79632829a91bba22418b8b59a80a028110cc2bbe21a32c590d4be351c4b2959d5c34cd599326547028800504800f0440286513330a5191144a2a408bbbba2a2418080131bcdb0d3923a16350c2d9e4c21ce2dd0ae44d9dd2c49d964d3044442222a8aae929548ed07602a060c4c2e542ca730552e87516ca8f70d3890753718e846b93300a2001411003c120041944280044240144495144444888a521999ea2528f300400de1ac55860b249689268ee31e50eb2dd6a25cd2d9d1960d6ca882222111143554367c38366691aa2b800532113569769a47058cb438c70b568b473740a86b4296121240021282840204a14400212910a001094912200109466266428a2a90312c444c60400b0ee966446b532b1632d58f6942b1368cd4299290f4c26cf8b3018888ab9991ab94a430080241930b8e51d492c9d2ba35cc4bc122d3295b2545b39a2d4c6062243110666a8c8896c020048a4f0c29146a71734b724d8f6952c7242f0d4b6cf2b278f1c1908892b999b2a2220c3008012494530a3d9a9bd9c90c53ab3acdc3152a63d2cb45dcbd1c8070488cc26675922233002aec04569282d26c600654b1698eb9450f2952ceb036eaeb7471c4a888953b4cc9422121989401805aa2e3d0a51c8b8b4414adb53921c5bb195e53c635125b40cb0844cce514599a114888dc5140c01ca2ae18ca5995d6e29ef0d19651e3286c71268656110a6ae5822222111547547565919a7b43009128129326845673a80345a087657066483634b78611108d5dd49a4446664d9a1140400d2085e504e5d9aa92c8d5ab221a855ea48ed571ea08a2d9e60400064864a6512651108ceaa2034d2d420a0490a2912a472d496f6468ed3470f788f8050d6eb2c111088a1ba1aa3a5cb01052d1c0814918e3830c9a3ab4c541a52b4ba432b5920ac3cc4105002c142011048028655a5d9214d559090445f250d11d600400c8c86ea463152171619cea72dd284e58a31eac9e5a929ad6801440028220070a10083288dcda048889a55044572911120c0401cdd52e0c624918a8a9a2d5e71a4df16ae6daa146ae571e4a78222211143554306565398c07aa2b49104327125c0195468793b735498b698b6738a86b1c90109200109100511485100085080288a21400221200a2291220011210051127377111232263694959823010046551a791c278766a3984a5bc832b74a5ba354c898b1a246c99a0c8889554ccd111da9e0080051858d4a948e2511629c65b2ee61b285de268d9d316866ce38348246663339ac11189a01576032b49416b368003a987c5b22a5894c75ca247981b356a290000000c94c910c95d892d5565f29a04465019411656248dc52da1ca2ac4d2a0dd89f0a818eea581c18b6833444574a71576373010224520cb196a308343785629cb1b789a65591c78784665ba398112200112100510900a10a00110900529000222654654435415909a238119a06209272875647ba134513786ab45867317b638ba8c24d5c85111cc4618d4050140c89aae44651d32c9e194eea0d9c96a4d6299eade12ae1814400282400782201432aed34c8aa6b56882230f6886918a0200c4659352236a9096b750f8d270d86f34428d26f058e6556b402c0400212920a400212921240021292144002128850008490888a9aa911149babccbc32230080249b58ca8922aa15144bd59e339d645b2bb254c431d3d925c6500622224aaa466652af1329402008e4cd22ea268a7493458c70b770552f490d6ef70d44a87792808892159cdb23cc38c232a809810192b0c90e34bd52e1dd3a433a54b44db2a3dc22b9a412e4a022c4a8c6670b4b314e2888c40260e065383082688f74d714a4f934a52ed1770b8d952a44f6993008892a419992bad338a23400982011338ca09a1a5bc4932d3c5e2dd3b14dc4ab54e42ad1b64a105002d0440110480286488884444ccd1d5d90d28e1990804025d5e04a46cda8c9c9a53162e916a722a1a52d0d62e899ef270144002824007822014328850008480000888aa31aa4133da3a4c610cd358612008a3611841d2b41cdbca39b42dcabd1dac53c3ad64d0000068846cc4702eb109632d48e644300a90c8203046cf356b4f2b0720ae52756cca0971c0a2001411003c1200419310310221055108422c6387899425aa916483226584548901c7ba36c05b87139a760b703b36b9a9c1248c444659ccccd09089116c99a24954040151e2185284d94e90ee61d6b1a8a6df1a0ae69f26e0896b0e8801104403803788375514292a81b6a2518478234719037b4c6a3097493a6056951056b88c20a001e0a00220a0050ca088cab9a224d2ab30b9aaa10080414c1350b58a2c3e22cc31b9d14bdabd359959bcd24559ca105002b04800f04402864000058c514c520999512324cc99eaac64c90199170820d45eea325d2e29641ecd4625cdc25658828013822007824008324e917424444c66a230e6aa92020108cc6b303644ace734c8f072b89750f58ae962f92535672818888b44314ab1599213d5e52bd1999ca300804a313c0940ce19d5c533cadc259524bae63c2a5b62b954a9d60904445acd8a659cd48da5155e510d108c06008297245ac65512d70da49ef29890eb21cdca1aea31d62eb2a014400282400782201432470a6e2444468882232e8692a0200ead4f36a22448c68b0734ceb79750e72d9714d192557292c24144024252424402424c9986ae161dce8455892d2b0ce4c805014212d871a10ce1df246895b2ede4962a4d50ae709e8a5d62888280158240078220143288a4536146642660002442b18f0c722d68640050086b8c34b6f2f34d6982b548b2e24ec1724414009c11003c1200419689b75333172229667ab4c050021841392b63a674a3a1589764c7893b7524a65ba86214390114945d9aae104459e20e711091ca00400968cd94719a12e215ecab271ca568491e4e8e5ed926ce2784269785557b411135237736244b2330100468a9791ca57453b99732b84a6859b216ac8ca2b623b54a0115a685ddead0444a4d6cd9091149804015a0cde471dd5122dae8d4a2724a29d0596688aeb0a28d278 []
private def s9 : State := ⟨[4130,3136,800,225,31],(readVec13 [0x1440a1050425012409104841900c406103041500a40510285880c086023009480a08502280928092048424112048c04502221108,0x5022809300910484241120489044422111048304142090d006103041810c045802881420a08502248122090848221810a0848290,0x2a01420a08]),(selectMasks 0x37efccc3fffdfe3f0f80 initialPairs)⟩
private def t9 := readTree 358 0x1108005104014450038880008840008820003295020015010051154800078080054080074040068520c40020c200a22909200109100511485100085080288a21400221200a2291220011210051148a10008a080288a48c10008c080288a21400321200322680006a08004608006604006602006580006908004508006504006502006888004488006484006482006828005e6109001895040023040033020033010032c0003484002284003282003281003444002244003242003241003414002214003f2026e4002cb0ca8724092a4c906f046e2a8ce83304cb302eca75284d8180801960001a42001142001941001940801a22001122001921001920801a0a00110a001909001e9265108a29014390382671171567c2483052b637474592638a45668547720b0000d210008a1000ca0800ca0400d11000891000c90800c90400d05000885000c84800f0822200991009b4a0ba823c3500c1a934bd3c12cdb3b54491aab1a44ad23a022222aaaa6867052c6920ae0824cb638b261122514d2e970566c8f4f485718d6f30c46f1492808888921c919121bb993040028ab5c0cd013d32b8ba41dab4c9a145bb1c5ca54e33a192d264a08c10008c080288988889b4b9999a22300804c228a09481d362a1bb4c515ab56592bc13acdc3545391943ac70888004488006484006482006828004428006424006e484550de8041894502606dd00a0e290de5a894dcaa56106b19cd58d1a4dc9e0111119442495385232237507009147a512470986481ba37c25635698bca62ab833865ab269ba981142001141005110152531929333882679014430265a5c98730638041b675292a17b4c612a9587bb8c6873ba920c4444dc9cc8e098980400d95145c65c0e2969e62c95a928a1a50d49ade26520a10eae28489100084939bb88888919131c23349948380232ad63b0c815c20b5c9a52e441ba964d1d4c32465ad1920d5ce02222248c884474c64700a00e329356389004f2950a72ed964cb4e6cf4b076a586c702d71c110912a8a9b0b409ac901802a23bc592ab034c3d5459ca0b98d215c30cc3d59b54920d5c70910a0010986871153224c6b455749223360500981ac2851202373ba5c4ab967769ba8c4458c7341736a19bc69e08884444514d1e11d491de49a9628004ca44ad5e46691a140ed21cdad9cec20d02a19dad42489540951433396111022254801875323260b1127380cc49a6b5878597a4b6a8c44ca7699ab3696110a00110900511111000003336548b56c9518b5212a3472701309a326c90568974ba65b4ac78b45a896781b5874639e1d1c2aaa0cce6584184d1c05551c88a81e68d8e02a545ac92322c531c9872255232da5acd248485100084a4428004251b0b1c5551999ca3938b9234c91100a813a5d033d4c9940218ca542de2e58b3cc43ae35ae58a41944dd206a2a0c4cc66724ef42b0028946450c0b4d0e6c180536e295084a3712c2f34b7712eb472f201088839da11113b1b3048a19980ac41254d80b1e311b8323ad4c5e2e4323bd8d2cabda4d1d14c4d04444822228888eaad2f0d4ec6e02006464d884236086b14aed47370eb39570d51392f0b4d069793824480000046650f8ed050ec8eb2274d96a260921166d320e582946b5056c84e2a94af43048d715303882a93199b94d00bb22200a429b11a100d28b9a05dbce43153652093cac4e5b43c529dc70e813134666ec2c026c8e02ab090443209726c7018ae3448d74d90e8f78b4d36e56546f182442800424cc00000889521225055922e44aaad944a4dc19ca4e4215069b1d522c69d9215ecdf20818eb258314355534436b8111590100467222751c5104a8a83b4952739876aa6329876a39846b8a088444450d50ed02d5a601e29532880589c56d40a4d2d5e5a9cd26a2da60d9db0898c663042880042840144510a00110900511489100089080288a2111253552222837878a9694010047361518590256ba2387b64a9c3b4a76587a943b69c1a243c89c0c444dddccccc88899680601ca514406de4c9c08e2992d725a31652e92629ad71a0d1f1638372835255333444918170100246265b8957034a43c1a78b26721a96851bc637a4c83965b900444489249ddd526488d940c005ed229848841d615eea70d920d2e1a569254eea18e89a132481333122221111542b59b58b539c6ab3400193c2971420965ba4807845076ba487ca576832678a9a12b15b3b91122248a40c44ab19808029a1cb9463c012a218e4adbd3630d4c5bb5162c8dd321d3acd10422222848c46906c47100a0068ed2f63142e0912c5278af57248ad46f0b654a56c63351c2484900084a42880042522140021291220010931141222333954cc6c954b020063172a1c2b03785a149576ba88546a9b75482638a974c163b8980098a844510da204d98051480c9d2c8459901ec24ea2d71cda5d1561f1a6a4d5e226d4a300131163644837264710155402328a14696409b03872a5b993b6178257cb36a78279a848c000000d48d08ddc8ad19de56a902c4658095a11e466cd6105b2a0dd895cf118a1468c981224800000333222657c754654b9131a70c21320738821649a64975b8c568ab94483545ab96570b2960445c14e1c24002454dd99906088ca6e104104291b1b1e4a8e15432de9e696ce1cd5a65adf250c77561229a91114b97548801035734028711c6202983c4a5786cab96543b4a562b98a48632941244430ba224d19888b44999e42380a811915d340e5c2181a2c95b3d66540abcabd5b3ce532b92ca4f10c8890f4f562d4eb2c48020712586208c28ec134450d62af26f516ab28f06b964e50a71824288004248dcc66c88911114456295924c8040148e1af0c6e0092526056b1eda94de5b2c689f299e24e1ed2702781829466113247435901002754356871820b76a923ba654415b9813979456a33a8698c24e85e8d196120655c8880400d518b1aa70a421509ea04db2e4d145e18569def10acdda3042880042500001929921944b99608ab32248b504be0da83a8d234ca11e0c2b5611d5c2b9c125abc55bb0424d02666444222a8e8b0b2cb20414796c20506846820f32b950d6f68b350ecd048f294ad7831c334453d3ddcc2b399d240300489289dbb643849dd23c92de092a349d241ba8924290a1c6090920010910051142880042840144510a00110900511448800448401445142001141005111111125725725694b2b04807134561b9aca9036182746b53253c467a3725b8a98ca29367c920045c598888e6c14d8049100c60a859989c2f22cd66921de4d2e294edd6596b096a61228072116264472a386110145503234a16616409b027a395b8b29857367a58438bc2897ba8c104c448891121a18e186840801d0d54a860a411d66e619ee94e284d65d8e71da32c985d2e24857167b22674448111759990103594302a14b162024936b587acb7c6358a78a562a897496b29410a2001094885000848088bc4999b93034bb40a2200a2a8112518dce31a06193b52c4dd94ac3b53b0d2c5be1cd141cb022224884664ea86e2ab2994b34001042c96e6b326494e10d50eac4ce4314c76e2b901140113c24199cd0309b0a380aaa01210d611c4b1c062cb55a63c50da3cb3dd2be4b135c1c61424ee8a4cccc2228ae7202008a68564f4ce2130d904f7286b3069747934b03704c74b118214400214200a228850008848028881144b0999cb400cb42aa22009ba012d1d9322b1a0293cc0dab50b4e545b945d0bce652de23cb0842ea70888a66c2ce6a0200e84a4d52f90e087190ac42f5247036b2c3752c75272975143189891a42b0ba42ab9100801932a3cc5d0c012c1523b4c1dd98ca3d334e53ae5a5192c618080054080074040066520c40020c200a22909200109100511485100085080288a21400221200a222222244444e6eea72986ad06a0c00832c4384ef591426b48d13747730a8eb27749910ad367084f73c24888a3bbba1a3114328d480802311ad0e38a3c5964dc1ad34c2351e2de12cc5ca931c539dca022284464889107274ae372c80200ad04e83442951057538ac6f526af78d2698b4d6f0724b8d33031891521350b4aa111899a0b8180542bdc9911e5acb8b253cdc3d0c2a35b0cda452c34893c634c0904450c9550910ca26ed986291e0c0401a569f06d590ea1c8ea6e1d68915e630e705ae8ca1f1189f28011000004384356b343378291cab7542201903965884652ab7634b572aa821b671854603a9010a20010a1005113555311113333222789a46b786010059226a511b345238976acb47a8c496b48697bca7c86345b29c0440000152150f212046ec98669ecd2c8058065982551ce8a1520c9e690de94a170a1e4964000000637555c321111287466326327691ab8094140195589c0b6432a87a382c74b38a7524367ba2ac5ba61212400212200a2285100085080288a4a22538c931998890a4124100804b1aad208ce419b94a2d3c361433dad4313dd4adb61242d9cc0222e8ca86874690a2cae0204461254e36c2aa788f53178d28a64ed0b2f695690f712d5181a92888991b1324891e3d2a480c01a33bbd28899832cc3a155e5954b2c214e545d459425b2ca04888222444ccd506b0f50eea6020064936f8822c4cc5734eb079350a78f6b0e79752b8c77292c2c04002129241880042524248004252428800424949568c4460a98e51058d1de1112d40401d8ae54c5c291d69330ec4a26aa55acf23226cd9ab2248de6f2a0111534553973484408196a5501722632051451b9a0085c37b86a974ca36a6247b793b8c46b8c98110a001090001222211165876bc36c78b92aa70453c0229910499156783ab4a564b87387104b3568675189800010d548d08ded65dd9a56293084458115c11a5e54e2c690aa0d9c9ec188d6a04db0823010321022105108228333c9c5434a9716453223b54898501b75a86806ba9179a670b70b526789981249211108c438a222b32cc2b139aa81184d08d814c3422b83262d5a1bc3994d5d65cabe453b19cdb64e050e24a6a244446f330eecc0200a86a8d512ae04b714326cf5063952f928d0369470e84d7200888911112a2ab335cb3c9b03a858a40bd09144ab05b44e5b9a51a56539c4e449a5611aa6490c4000006a487062ccd71322cb568f0e20c60d2b03006850b4a6856f3748644a8f524f927200188111008834432bdb61b61a5a53c82d25991590a2c0a840bc99431e3cc98aab4d400bce44a00a2022206807064f92aa2852d54b6f042a62ee8a50300d29596c61169346c0ef3660d09520242880042510a00109442224a8aa444508eb598eeed4602007086d638ae04ad3459152768d297146cae31330ec9447297381a8a83133199c95bcba80a261891402cb539b05814bd8a542160ac5b642bd44bab9d5c50422246acc4a4472ccb34e96020090684f62cc2056732a68f5136cb098f58eb0b2f46491572408a9a2a9cb9a43a038cb32d00b1141e1028a28d4b04521bc15cab2461cd5a3bd9cc53b64d490204204420a210ef0d6911386eb4d2092906e496b0706a324d40940ad68252ed4e38a2c57524242880042510a001091000122221111548c7688b94bc323aa7583402286139080b57a64c984b65a979ba74679450615c9c0851084ccc488860ce1d220102ae45d4150ced88296105a5ecaa9e1a466e9d59a530d49b24011664663335497071179860132254420615618390a6957a24b874398b9b85a78bac37a8b90110a001092201111000548c5295bc58313a2469b30211770329085c49a67b45a89768c0a78645647a9005cc5554ccd11519d5c0401a050888ea16c0e511c565a8a11ee9a5a5ce5ca160db21071111a354b426933427938753576b8201003462ca14310487b9a8276a95b765c38b8c574592b6a28b96a61242480042521440021288500084c8889c3243cab11111198a2081804132d2092184a5313bc4e535acb2c5bd665ba18abde0dc3ccc005328e28666ec022cc8e026aa06450f222cc700d72f44a9709950aed7089712e4552b718333088a2b9b9b943a29500802309912b48c04dd3d5411aa5cb9e5a2e22c53c4a91db62460ccc222a84f753856b2900206682652ad424e0cf890586eb734f36a991704b172a54e8d1840b0caa199d2d2babc4332ba228080318911609a401b4522cbde2415ad0bce321b94d5e25cd34c090a2001096a7a5554449731b116ac3a76a050081524b2a159048694c86b732137a8b9c23b2793b661234960cc4451599a1a1d9149c0402104d489cec682258ade255328f1e612e65a895d68d2e183311154666787865472010032134296391608c6a827a45b9578b94a2b5cb574a35b8600444c90000ca2d921c650e51ed4569809a1705906816e010e4a1f2cc925e1aa68ddce89db0e660528669a955c3a43111b746b743328b7010053221a61950583c4973b2846c9a78c642cb1758ba7967c94a612418800424dddd6859625444650cd2e518ca94d12004089e019c44e56125e550f1da9618aae732ad94d2a1b2cef24aa011116524800000847755265276591ab602933105178975ca826b34a867420674a32354a853a4b9a044449a130000008e15558cc98ca1a46ac81e51041455e426d18ca9e298cae11ea16dd1a2e98e95e7811112782500000538846326326891ab30294410818790662435a7bca327b4546b5a7678573a569a120c2012129212201212a688b42eaaa5242229332886eb0444602c18550083932a841330c587516eaf6d94370ec6d74e7096d874c1b303e5919b88cbc0199088ad92204d260b2d834d9c18a00ddbae215453c3614aba5144ab9462b4e0d6c71326662eeaa5576f2ec69980a00430912cb3606f442790d7485324f0d4e2b748a8c2c42693422aa8b551c2088ababb2a22111100804d1bc328dc851211321dd4bac9b45438cb5b3c61dacc194d0a4ab35186662228b092f6c46648f20200864ed0a22a11274778c8534aec997048f715124ecb74cf3c22b4d8c43ba08893b51c212293400802a499bc8e3845243c559a934e6132da0b2d9915d39529c4d0b01000a81000e80800e81000a8080294a418800418401445212400212200a2288500088480288a4488004484014455494c4444cc8e1c991225cb30040115d855070d64e8ca1d92ae61ca6af18caada1d662ad8a52f227892953726633344481571401002542ac9b64386431ca87526721a96858b3ac7195c7a3867b9204445110d194d94ccd15a004822408ac4d062d69dda616af3169da4ad4d2a1da5e68ce719e481111000005463546548bc7888913a64c22015016898935b62a7ca4c7623bb8a57c3427b55730a9a1221400212a8a42222444528ef32af4ac876c0200690cc2b22a5734552e7096d88774f0b2f87510d578ea70593c1a9000001a211ba3b1643334ad523c08882c84234ce19228c5d431b9139dd412b8d99b582490a50222228488a4e8f2ca46660e60c953122ce3286144ad9517304a8ed566f6b15658aa763128221400221200a22912200112100511552311113323982647a827a010045896c511a354a32986cb47784b29a6a27396857b6c349ab961ca0d4954ccd111c606804009158a5a2d68dd0c6a5e2c99c86a5a16acda5c5320d952e28111222225345346473430600718316a192397a2456a8cb99345ab7854876a9b85375298c0c9400000c910c9196222d565ea99204465402116648dd06d96c8d9c712a1cd89cae81b2ca484242022250920010987861b6222434511154756ca32010052439881c72694a315b97c6ab9748536a2c796c3a9475b289c08d5111dd4a5a664444d9a1500400d90a05ce505da92c8d96b22a48ed61a855d729e08a2de6501881ba22566479b7567983340100246339c8ba22863817a94b51b945ac757126456cb73a58941212400212200a2390e2cae88931244b7022666eca02609204582542869342cf90b5750d2af790eb56d84736a768d9382b891129d2ca2349aa8b0c3401001bc21d90a1298cc32d59ce3a4338dd64d5b3a64928b3d44a0e2f030424828a52ae6b46a460e0125094d6e90c549032a74d96624cf298b473782ca287973282c040021290d564645ca48a0d9046ce2f319d51a24d10048114269446cb12b1da290d6e6cd5a1ca9a329edda6a0cec9dab80000214218217622774388b41859ca407b65024780575126a94b3c194a36b913a263c87261389811109998888cc48f052862c5a9e15d6701001cd9450990a31ce62472de95ad4e69e26af20d6ac495e6290 []
private def s8 : State := ⟨[4356,4130,3136,800,225,31],(readVec13 [0x284140892048824212088604282120a40510284141094049024412106403101820a80520285880c086022901410a044a02481210,0x2a01420a085022809300910484240912088844222090608284121a00c206083021808b00510]),(selectMasks 0x376fccc3fffcee3f0f80 initialPairs)⟩
private def t8 := readTree 522 0x1208004252540800425520001e0200150200199482900084a41880042524248004252428800425221400212922440021291420010921111255522223335465730100476ba15510239823c329748ba6c8ac647b998b4a68a76b9349ca9c0c4444d9ccc8da09d254040120946c6280edd1dae4e5a91609da2a514b254e9d725a0d18b2483111135733235727465010048261a1ca0397458c937549b82627a695482b563a8ba634826920c4444d998ccd511ea1d00400949f106d840da5a490e61ca92d4ed629e5a9e2e9612de0a72e506366611113983558745340700982412681a095b5195663597a24bac734827c4184a2c3329b6960ac544cd18ddea950e88810008566d871881ca1e2a856e11c65a124d5af15aa48f1e4ce1e6e50422222466644448f8f98b68c736d4b0002432772500a873348ea0d91708f4ce768b4c914e06a54338211112332a22089b3810021a8c4894310254b2d8ad61bc4dd3c89c4b62bc2bc1b9a5d4508222244448888eaed558c70c7602006e4c903442098ea5294aec753718a7730ed0b472b916d47257402531296f56d458478e2aab0d060a0032476b18ea0902578559662cf4899306ca94c2f4ec468c2487382b202d2199c108881122c00cbac118b030d139c0141dd2cbb25c4e0a955aa3a653b4a4d9e49110812f26674e2c026c8e02ab08445411326c7007518b42f698c2f949236ad6c98e4ed6652024428004244440000ccd960ada49189da46a9c50a244c270dd41ce4158a1ead296f1218a170d1962c8df02e68222111145347847547792ba52a00c12916b579850964b8503a48736b7143340a86763c88e044550ce495c951ac9c8d18200119c6b0860c816c4eb2e26950d9d4925f2db0a1ae69c5a4ea50111774784622256435a133357401903825201b71c93063227485c6a9bb496a5c8647b5aa8c473c8ba012471166ccc466693293828eee488974a020042ae6d18ce068ea932ca97345876345194a4d6ea3713539157504b25ab441d08ad13cb91166182805d18bc1655b84120e0e1d341222dcbb49ab23b2409cb10a1cc0a86a2266eac4344d3244509002e0690d3608633064058514b82c8f2ec94b74e799570ead0a57302b128c111199c5b33322d43c80801221b9e4dc30123b19c8ac3d4e5c0bcad350c3ad0e2aa155cc090a200109488500084a7bb611117475242858495223690a307618c0b812b79202c219c5a436834a9765cabc5346859197cba00d4542598cce5ddc6140510c48a1a941b1cd800de8a61e92d92a45630b2d62e5e148e2e301333122211115796536568c928a64000bc3227514931998567a0b4784ba578b345a078361bc960c444da20c94d9117312aa509005c086cde00722a4d2010b3194ade24d1a549ee96dea59566db2689649b68831a1aa257822236605004a31792cab808241c16c937564b3ac78254796b513762143981449460888ccd1d999a1565e80400918d8ee7218095d4cec5652a1f305ea6e11ea628711d0a2e60485100084a44280042524488004248d5484448888de5e105651404010d9aad44540add96289ce6292d61d26ce9a5b29220f249329e683257326633344418170100254294b786703946a43721a96851b583719ca268ac53a56b8c0c450c888ccddd195164040185c9688609c0ee8d9ce2b1926d5256ada3125620651daf223821113333252666478920400245196a1b35026817635bc497a88427b59a78c935a678a318e04ccc488844451c949d7159e6e295100058c8b0c5e40a65d16ea01aa1d915ec1a298eea1528e58476627884344755115a4b535019063221ca618b8450246c978ca6b3257b439ab895a9175963c9829c4445526dae440002199284de08a52ced70c42918c16e9ea24959219d325c40a1615e44309a6028318143325b642999a22353017046a57b09619832034b3c2ab5478184ca6b5c12968b72a73c980cd11d84e1724a8444951d91618eaa15480400dcaae5047015e916f209962ae51a4ee9c9b20edd0a2596e58eb88111199b352ac4452538477389438762b010074261a159c05789b52bcb37a6852a86b3c4c92a3646ca37a96ae1249249249249088889112221cac4b912c9838022b3c50912024b50a48dd639ac34ad5c1c31dcd1ac3e5135e0cc0622226a666708e4844020048ecc2a24a06f313726f169344d0934caead715508a650f51808888ac9aa1bba1b320400141132b8b4d02cb8db8dd2b21d41a34a5951a9bc25a994d0c6042222887444aaae884a0200ed07370288204b294ac744f6d304ec9126f74756b0cad12f1c088889123bbaaa9c91c018033b240a8e1403c2cd2ba51de34491ca544b152515cad32b8c70023026aa66644492a802ecc3049042aa0e60c1447348d90f74f72a90f69356728735851808888c13a4344d91112a2aa818054b32c30915042bd8c5be49a2dc9a539bd3243d9a4e154a8cb0422229326888aca914ad46aa02e06464f80312308a40d394ac966f0b0d2d66f536f90c4953793010888a4c9a222b2c452b51aa80b81d993a00c48c22902b612da31bd5364bdc1cd5be431354d94c16f08228884b2c345144448e60200ca675390a30084e4988e58cb42ad70ee62d127536ae6d653300b4941a9122312233badb149808028a9dc56243813223a19895cab5154bb5c3ce18cd45b3d2dcc0222952908ec40002d96e4754a10b665208a2143484a2c550e64d79330e86d7083386ed0472f730088a25a413b48000d353e1dda8428b94812885b590a9b55c3d14b59cc3a1b4c1e526203a1cbe4c09e0464e5d1c8d15491146156d6898cc0401c9dae7052601d4e95690c722c50a1a69a6f230ed8a8d9e9290764949cc8231163a665747010b98523105714a20677874931a53298b432654a5c266a84b90124676481344485a211527a22224bb30100363928c61b7042895ab984b53aca5c769c357195a78496aca22254cd2a51dc456a9eee4c8041a250c841204e8c2d5dcc92719d6d6f1a8a16515d898a1ee4074211222945514445783660100235936987b14027a4a6a95c86b3b41a9858b78a9653267901246c2268e6666854448903054d52ea0200c4cb67228b0074f7052e82d4b70b8f1374b6cf938e891753400c02ca222b44a824199a35009b909311d80acc321825d42a51bad4bc3415be4e0bab962348172d6f72d07866534444ed60a0122902904a6f40c50756b0f528c2e6c52acf4828a6c4287203321a4ac9ab88d2bd5524b008444919082b0a39855b9311a3ac65a29c3cbe25590b355a448042223926e886aaa872cccf04484c860200b4f0c302b960ec5929936ec547315966496b31269564b4e7482a21a4cac53d38888c13244a12bb1d8080129189d20e58433a5d4e4c3392ddbe451921dcb32e3b5d4a52083100084a424800425242880042522140021292244002128a1000849088892a91114c1bb23c1808024330a8bac811d594d11cdb2453bc21d4db1d5b22be42ca2e3cb0622226c6646d0504aa02008e48a2c2b40750a772f2c490f4a50ecb44d2906f7530879318188889b3199a222cc2808031212a50c3081a3c321bd294c659cbc52c3cb2d3d62c935d46022222886eef06c4945004008ac65922a820f146f0f74472d8ac76912b4d893356a2b2cf1c043cc991199c35d0b3a00aaa0c154dcb1039830161b45d3a64ab0ba44d5c22b90e1261cc70422827106666aeaf10b28aa02c08245360311306a40e784acf6994d7492af48d36d92eb476f2c13b3323c21a23aa888adca9a80d049910b030c5c22902a613d4e31c52bdc9e25c4bd41bbca634c02228cac46d44001463332790812eae5016820a229352b490c656b4e5380764a76d10ce6764d13028c128911199b3c9a2429c290080243230e54ca011d119952c364dbc8abdb453dab465b9a513cc0910a0010900023322254745cb9545b10aa2469176023032b18191a54b9678b4578a9676c8538356837920444c908cc98ca21925d68dc4002584922cc6626509cc196aa1d949969021f056d2a18222111435435408497026a593810672518a5b010934ca796b834957ba8364724631a8812491119c8894cb53aa308a3c2222180804b12a2c188e04a399e1dd4b3ae413c5d32d5c3945d33d94ace050f08226888aea832ae6aa02c072464d41183108a40f84ae966d2b752e36d514d2e937472018889a29999b392e12091100802bb5411a0b2881944de55caa3c34bdc3255a943ca34d3dc814c8ea9497750e4ca4449920a0103523364c6ec0850f72a69304714ae3516c862ea6c4287201c9189911a308b33c2d14900803ac32459388b012cd3149c563a29a3d5cd1bc4d2e32a45c80226868b08b1285024446d602004b30ef4632701258d576994eca68ac36f08d472cb04ead202428800424c544c94d0ce15c9c9e10549550d80400a592ae05ee00d65d719a130aa6dd4d85225f2ea6af0da6b28075211225646816969773430100253439a6b21602748634798abc57ac8248ba951a8b359790186d84d4d125cd1cdd688880400d6509e72a0900eac90859eea61584e6169e6e1b0521972404e2223154b18c84a44f28cf4668eca02008b246302498152e565790ed668ad94a736730ecad96f3147441c19ca2a91110889a411cc2380a8264348b518cdca90194ae1c3a5343ae25545bdd33933da4a18080054080064520a4002129062001094909200109490a200109411114555444422286bb367c650190382601b51450572247ac8369b9863abc775c93a9a2786439aba0044508c91114d5e19c55d08040218c9ec6485209257261ceaf194d31a68a25ee5a95cd1a96e501114222444333579578674010051327419284626334895bac76687a95cbab586a3c7b9528b940450e0a0ccd8995a1665528041cc4095c4e24d932dab2965d0aec91a9d6122d65ec519a4ab25041114233244428566a515473378010068927516354cb3ca7a28b9374b816595c7a9392a78b26b9a9e256460d208889d1d61c45da0d4cc04816912c272048c099e64e972e19922d5f29af0c5eada4e89a67848510008493ba90889111222318d2cc2b80801c22353d8c94391a3dcd361ac4c29b565a8cb5d565aa99624c0228a6a888464cae22c8a02010c6e4f432a290844930c6f794a752cf4b0e73256c4d095183a99ca34b11141888a3280801b112548e18b2bd93ae43d5ca249abc53451aa5c3c5cb146064acc28f08eb0422331268666494e02004ea552c22d67967868f24ad150ae8d71752a890f752735194400000432d4c358888dca1a993193438d391c262008dd3dc058345192ca2b194da61634d29b4a8212e5109044450e4d110dd5ce4ed522088af26e005889c29a04c050a102a28df2e552dd97256a58ee56f1d8e328aa00000029c54831222669314616872a714b53a3022c970880c461b8356c94ab18659365948b4509810620010951111849488849736665b5ca32553440102b207a716c185684689453a7623972ba5c7a9bc334a94b983a6004446ea28dcc999a66149e48dc0510a8e165459868028c22e49d1591e0ee895e26f1e6d96a0a6049249249249248844448d548888e5d64cd119168040125da84d44095e0af28a0ee5da9662cd19f12da22b1a5cd21aa8021151244422226338396460100815779134b02ab92476ba6853b738a938546a96a57b382ca9411322493d2911119988b442008024ba8c20d40149b13a1e35aba54de0ac365c1ad49bb1c155ca084ccc8222488510e0200864a6a2d62c08b2cf114530ec8746af36f905344ae693508088b2334b9a2ab4a8ca41b008111b9020d30e502b3da9d2642bc995d43b424d1cdd424c5abca0000426624430d30c0ad6ed669294f82a84126b448017107036f46c52e40d02eb4ad5302ae47730088992a999a222b2422a29808010b9340b2c01dd21da1d92bcb56453495cd2b54dbc61b9264a004420220a81088c732ee4272b551707248324ae626d04a103758d348c0e80d6a2eb840d8e5282488abb91aa933433ab4c1b32122200804989558abc82b25263245d09acd5c1e413cd5961c3d965c251089e1cad90888a8d4c604ee8ccd1d900641856b01c5aa08d0094de6916da3071e17225ad26e170e4b1e88021011054084553447911329a58048312514a5b36581902ba786926746790a7c69468a78e11088942c11112222b2a321dcb41c008018d4ba0ac2015d391a62cb5e1d3ac4b3db462d3e5cb3193d50008202206610ee8e688224c554b70a468c2706543302c0f712a734ce0ae172d3680b03918231a136bb233345448659a2553624017082199018ba735403c4c563c927a5a896276b8a9c71668b54a005cc608ccd1925151ac8c04015858a6ae2100f1ce90dc4a55a29d3149a9d60ae60968ee3034442a5a987b93111754853329862010038261741c70843b94ba578a32a81756956b7c5629ca46952a200999aea664ccc0445496cd6ca0c95540652125f2d8459a68014cdded4a11aa2ad1ee328ab108dc961f29871111a366422433269389a357482b01003542ba163106879b62a8a94cb579875ab4b293685c725794a21249108b0a53a2224d191c9abaaaddd111008030e15a09e4022931c1dc4b53e52c9b434e453c55bce12a39d2042ec06c444547276f812888cc666028aa3112803972c486050cf56b3878af34f196c314f67854b381088954111122223329aacd441a008028dcbb50b61812a39241bd5c652b1c3ce31c3e5cd3994a4d16223110ca84eb270ae2ce5146660200648a98e2b0216e735392f04c8b374c494d91756c4a73493410888ab91bb5332342dd19c11aa4808014b92450b2884d41de1a3ce2db2c4d625b2dc4e1baa139ce042c22e444a68ee6f16d32868aa02005026d342f640572eb188b590cc8eb069274cf497278b0930249249244caaa42244454686c30734666a0200ec8f34b032046ea56776ead0995930c8e33517498d2705893822984725522223331178a4010041645ab415b02937253798a64bc1857c687ba7963562c38e109999044910a21404012048dd4db05412a5a624921d8ea9cd5c56a54e1ccad9f81116638534858501974b60172243520b1561a97060a654c83b84b9589ca3396a4787a328e000084c48861955adda218cd0129e854d2414c1492cca0d866deb0a69b05e6d5aa246dca2648022101054087663587944329a520483b2615a53b63848021a79b9761715648a79016b4c8e008840415021154c89e444ca6ae0120d8944a94ec4e0642119eea459d2de419da95d929638255521a22224443a45c95a87a733010067136895ba60253424731c8b997686ac98b74198b4328b9c0a59484488891110d2b1a2a72cddc0400e54e22e505c0a9d492dab0ee15d86e1c5955b2269cca92700111024000028343489188867b69515a9b232581449c059a080a23bc74697643ca267716336bc79c159c9a5564e0cc44552de4d0eca804009e908658718160cecf211f16a1daee4931a6e95e128a0e684111136468b525764a3432425780100ab82593167106a26bbc7345cb98a97653784929832cba69a130888b12a31b15be1e53daaab321151bda00801c24d48e2883293945b3959d264e39cd43cd9a54155b4c2e560acc2d68b26667236e946f51104e4020092aa594d70c0a70647836f3894b4f30f42c97258ec5087382490cc3d2b52d9199dddb2abc91112222418080438a2c995a91924e24d30c62bad63c35e4534b538ce51c325402223128cca4aa6d26e470470e0201248e8c2aa395936d0b064ed492756a54f129674ec6568d2c0888e421d80005a1ab629111241bdc8d539c4b308109959484d23ac6322b81dac23b431a52a29384f024448f38c0000c579990826662e890a54a32f60a4076c6b5206d2428e719136c2f509528f0c114c34032b338ce4188893a2ca299999113b008512402bb08949e191b2ca43d65dacb23c2cdbd2654315a1cf09052005894831002c4a48ccc12e6ab749422076444d286892402b070a38c326ca4814096d5390af8426e9536e78f71538858ed482c4034aa9319b0828a224c19980a3ab9090434ac2a18499cdd13c635d4a3dc3550bd931a54c4b04c25104448b102b68aed7486802e06d2ea1710944a8053957472c54c26e8a62f712d96865352c0888dc6018000335be439112c21cb51229ba30848cad964804a2e18c545933a451da9c53825394d12a4a2e8ccc222ea947072864e02008a4654a22e0ed36f4d570ca8586953166490f518cd13672c155238bbae3108b9b3219ac11491aba28080495c4e508b0399425dd29da53e431b42ce2263d2c29cb6520831002c4aba3a8aaab114489d519ab912141a00804c21b33c8d829939652d424bdd9cc5313a35e40d5acb594f0222306a8000114ad964449072f450e6cb8a201092c552b2e97426f0054a70c868f6162c5202c04002a04003a0400232905200109483100084a484900084a44280042551548444888a51de0595e99ccd80400d25b144548e148e8a25ced299d2e2b255e6e9a21ab2d08d32688111123482422375b3796583010045926a1b812872aba73589b46346ac77c46399376a58542c960444488895155d10da526a0dc0540dc09ac58855da8a2a5d28e2d950dee9a2270e722ad08d6f260214366433a4277569211152225460100398ac7196132b2c78425c87b9b8459c563a4b4ab7655937aa00e98a5648ad0ddd520c4454ccd5180400924b1c62448e8e1e68d6dd921952b226edb2929add5609da80391287a37223767275111555542401009384b697a12545954239a86bc4726ba381ab986c86b7435ca015a50522508894444c8d9911160e00400dc96a2c709d92189244d6a1dada6b1e6cf2951f2ea54e9e2804222328a8f89800016a58e466648d71545266c20c2182c1868a47350f68a550f3708f2b12ea048af3c20a10a8b38be01b0285b05c144a549ddc2192439e3d09b55a84b0812a3985ab0e51060b3c8105001f04801c45844569d4d55926e2210650d10969ce80400d88a1c628552117171adce60a9324de68df2ca69dad6d932980c400282400d229092001097a6c31a3333b56411128622224970100845593c11c3276229cb47869a7a68b4c56598a74ab928b39a01eae1c49999cd4444d94d4cd11004028910a6304598e0d515ea70ae1cd6a6e9e2f26e55d908e6601612997a4233354b654788822201004b3a7891c93286232ab58c746ca4615b741955b9c5ca279812490000109109998c2e12b6463b9938dad2b04d5245b02101bb631c1a8e3d215cd3a8a295cc620ac5c8bc9dd402222b2a4468953508eca4a6e02004d066e3522594c88b2ad708474aed716f3478d6f0b049528414008414007111111276222233346493888ba967010094355814712892832c9ba67ab84965a67bc6c53a76472a9a20a003e090038880002090a990c1991bcc3bbd92c5a03552e09b01a02bdba4210b2cc65cbb619450c928c4b1be4d4e105001b04801a4664d89d088896ce2055cd552a95c0401c518ea61249609f0ac529cd96d69f20eb192586e4e2c9a68bb6111a5690917000b57a250ca333222848359264b910a837c2c2a56b17745c0904156367a49b02c37a415020010954800078080054080066520a400212906200109490a20010948850008492a2a908891114a3e3d631bccb99a00801a4b0ae0c811c2b5144b9e5233a455b62bd8cd442355b91adc530422224a704644af0954f2c916020068e4ca35020512f750a8734d726d58af8ac73378ca8487793420888911122223abb561b5c31e00801b91320c90821baa52bb1d4dc62dd4c3b45d1ce2c5b49ac64e09e4c45985122a598a2648de1440901ce156cd9a592032949f2e8d21086dce6b1c6f0856686d29e688840979333a716013647015584022298b9363808c5a1724b617cb64b957164a7276a3c8c163ab333222449d1c5aac59dd082803a0954ab32825c94a1c5638c9139dd4609bc31448d1b0921cd0ed422aa266ec63448884440900264b32e96a8c641456ea6d3154c32f179837152ecb0d9720289a08953338621150223444960147a1024ba1526340b2cc89765ab59abc786c5689713742b83a9a2110089ccce9984184d1c05552008869248d8e013269a2d31d586a5ee2dd65f298a6cf23052af3227044894ca222e8cccf06680200b04ad7227804c6c9142eb71252e546d4768b99508f67738540143cca2933088b322b9c808021b118950cb05c3b6513dc21abc1aa53ca294658aa9d4a4610e710b4444a92a22232c8aa6c686c0201484f91023204b8686cb6f8950f4c77319356d8ec52876f4544249246d82c6aa46669328eeee92248890ca02005124f6ceb4068af398915256634d9162a4d956319349076d480d301b2221cd8ba822999b3300c4108112cd3e232183b41dbad3cd0ae594c62b2dcbd2161d4a06904226446c8d6cb070a844e0200ac492f90c3404b924870b2f746c3096346f46f6930b34f28133a2b9a24cca2a93099124582801d4988bb2ab02144e4521598bde4538c5a13cc0b515d1cca1994f6f6950cd2f308c6674e40a006a2453872e80870d6574a2cf10af7234503682ac8c4287282470f1086665524ca3344446a880200cf4cab91290064846396c8f22af15282d797582ea4cf672c3c08ab3aca92c2219b008013a31198d2a483249c3d34a4a943d5b140c49d3b13dac209302aeccc222ca84e6020084e86473234c0f4d7084b5344e6b107492a38a6b70cf0823122253334698145522982776405003ca817b25530387c78b2196741694ba96ba41ac9628ac49816204d15998458d08a00400dd0d48a604701ed8a15a90e5ee95d2661531e496e8ca104188004252428800424c5844e5ccccc96c94956a058aad2500401c91a0c55040e9d5528a2e59f2de5b12a2de271b2ea16b26e906bb8183336aca8a455b69b380500421629cba850394a786b91742b437917856a9527162143940546e1c888cce50d54550e51c040149d21ac4ad80aa4dd22729eda9d145a62716a8db25228e5056129622293a787511a554340100532747617b102588489a5c3b6b68947a3a9b68ccb9423a94124900b332999abb80aad32223009940a394bb2a431a03c92b0cbc5561c4a55cc615d129c63d4806222286668ce52c448a02004eb0c7142ca2070f4c85134ea9364d38950f88b257470c18b310999a22aaa43380802a43113cb2ad81bda10c53b5c9d0cbc4bc29524b41e4c209122caeee222c8ac46020084ae647322360d4f914c873484d7107492b706ac4f6b080b188d0a383b80305cc152adc21a051bc13cc3ca0813ab1895b4a618350cb1da2b4204892eaccc22268a704020090ca4632832e0ecd94471698ab5126e654af316574a90860200150200191482900084a418800424c4444e69ccccd091d2d1619e6c9648040149aa05284c92d0ee5f15aa30a562dd9ae5d69f29a24d4a32900000021243254622267b3b7ac919a83b5b7021c978604261583a158463418a57375a642843096000000ce22108484ce527148518e2eca5d700cda181a85649eb128906e55e552dc6a1c51c146582211173524443684878154b7299985010026c32b18714989a534b96ac76c5ab82ac35a635b78c964a0184d9804d0d108ca72e61a1aa8a09540515641f21a40909480c629f1ac4db2a51dc6e0ea8deca516e8049249248cc4461620c8891196129c59dde0cd4048169e6c6a3189d4252c961866e9ece9b18d2d665b2d0ce8a5290111352233348486956762301005834271b210394c43a628579b87a569ac56b6978429a4b90010840440c82084519911dd64e925ae150459cd15e1700a628ee5c982882ae19e6c818eea4071111667534b86668a53774a8010059322a1661079a7b784b95ac5849384b5c22a8b3449c239609e461e8889150d851ad555a4ccc0401e1492e532c094cd205dae62b1698da85ee6b205a50df0a6821a5a142226464444788539370100296158a43b028c2693179abc5438657537abc96b34728696124940c88bb9c111235293b2c2aa11980802a50b58bbd8129cb1ca1653e4d59c565b449cb4239ad214d02220a4000906ae68939044c2d4b52064c2aa860cf0569314f22946e8b1247530e4f6111808ad92999a223a48c4a98080139b3140a5881ca21d493c294c2d3b62c2dc533a3d31c40280466240300448286ecb2b4547710a8462e4970c02ed472e0c341126e8f2c02c14f102c1a9122943bb888a1b1d33ab848029a130b18d4859bbd5c2ca165aa4b54159235d438c62c9042223244508aac92b0c666802004d148f6334204a68ef0d7352f0cb6a690f2778c8c5471c249599992a4911220d44462dee8d28954040149272d86601315a132ae548dc4dc8e9e62f0a1cea1da8e80042101032082335447911546ac8b02854314a35b81208a976b916726790a723916b978a088888d111619e0459d92a6540c01e10d44484e411e64a562d921a8594ef2a996e255ee8a406111153645b272aa99466354010047834291a810687c6a592b378b5a72b94537cb32a5c39012499985811ccccd1615650295de98a004c894066d91f24de815a12ac4b1f2092a46e7122a32d24dda7011132833344486429653010029375251a81034a43a69827b5b9652aac67764849b5788010480c0841c48911ce1965689cedad508d20969da805a5ece605828668e1230581e2200111166354677666a588499013224a372916b18079c074953a68a4597a23b584b55abc88e09959848891121c44ded1d68e00400e52959d84480b2126e5e8d72164ca14edea93248dad248388a14a97245112584435a6bc62227390106b62908148462ccaa15378b97b35a62bc753ac79343579ba4120a400b126a22ceec48b20ccc132a48f86646b140290472342cf2ec071606f62b90b5925738e49597148a9758544248ea85211109c918494c88924ccc040146e19e9a0c108d8a91d66a2e559e5632e6c69d895e26506841436847066534901523201732a71664070b43a582698789134a9a85458b97e29889d90da1444650ddd554040119c950884702a16ddace9a5ce28d2e5e628da26d0e20511154333377134253540109482674217a1a80632b859a6ba7825b4696ac33c89684095459d8d1e41ddc254d19888a96004e15186ad5f25d80a01b1054e1eea7126e0eb04a90eea4a60 []
private def s7 : State := ⟨[4356,4130,3136,800,225,31],(readVec13 [0x281124091048424110c08504241480a2050828212809204882420c806203041500a4050b101810c0452028214089404902421208,0x5402841410a045012601220908481224111088444120c10508243401840c106043011600a20508]),(selectMasks 0x376fccc3fffcee3f0f80 initialPairs)⟩
private def t7 := readTree 123 0x20069520001d0400191492483200303100303040302a003029003028403189c441b5b1199a4d2648a3bb92221b2808010ae4463381a3aa144ad89d492a5b145654db63ad0e4d9bdb5540188018182018150018148018142018a56c591a20e704aaa8f0889edc10016e45d2eaa02096b0b1f25a0c914dc5865194db1e4e1884d6600c100c0a800c0a400c0a100c428c706190ce0949a1728888ce5005c10655ec61920c80e894d631ad1e886daa7192ee965e0a5ece6855272466a181874335010026453b9527a08637963821b47a91c27a584389b4659b638802a0030290030284030ca2111632224785766715554933010029445b16c802533a2a3a679b8c43916878ac74bbc85692b59a0e04514d99848915de004015d0c8aa2c481e5a519ecd9692267214eb2152c68a28dd620482900302840308a71117367772435329451455a528633010072688b1961075395ac69a2b6438b4295ac84bb48a233975ca421cd98ccd25da54455158880400d14886a2d840d618e8a51a9f2e1d2a5e45a2d5e91c8d26400a400c0a100c2290888a4aa9bd0000543b9e49324595cb980881332b92b3624c2d1ba0841261ca51cdc1e2b8490aa64d088c82486ea02004e28a730ac620d4a48b506e534e76370d6914f26f345003cab3392218c1aaa80801941a10cca438343292d390cdd35ca1d5bc28b221d34c001480181420184444440ce24180000719ea9c895208926ea8c4306cd4815699e13241099ee1ce6992dcc6e58e504828403049219b08b32b442938c23a9a243dcc91230080242956188a832151e45963a59ad4d61acb5be5c563ccbb59d50142018250888cab4d858000543411291339c221c8e13883dd2c103d92c1b4d062354a342cd1b5ab60a84b0182018241985252e141de4ccd19004c89c54a0d59eae10c01532e94e619f245a866a16d9e092200a100c128e5a04ccd11109519a21b289480400c85e5ee504c0e1d2d32298af15d6689a96f26071949e9258a1711c916680700550aa28452b49b6386a839395b16a5104726304c7b172437005b628a12492491dc4a2c8898ee4d5a4c454ccd50040092169de70408d1cc8e2616eb11ad1a69e5b22e9a86d94aa67841112873444575a85913550160932b26c18818450249cb57a93247ba683b795a637594bc902995d1694eea1c99088a664100204e466da1d814a14ae50d6a0a291d868d19d45ecd8854e40139171561ca0780405609983b252ac4833774798a46c961053274b16502ac164a2610b9590058854889111dd99aa2e60c0400a0ed1d29e58095d490ec660eb1562a5ed856e6a318ca5240a739bb999956826528722224447b030071861c3a9ba092b4214a5836c67c15a8675ab4538621459c0ea8c5cccce1649dc92488892e9600401a0550969de40ca59f0e592c57215a922e71e90720ee1b270489922c888cd4c5c6159ae9ccc0401065528986e0098ce8ee1f164869d5195d22e7261d652ca5018a411164b0779000aab34585526b372318709510406a4c304682732493ab98a6972618c04a68446dac22540004c8d211165c9d828a299040c6cd9468c1960ae4c95e1e589ed4228492462a2486656a5292d64467002e082d4b94332d06405766e57908b4e292b08cf8cb0e70f492019ca2cbc08b22991008022b3990d18e303592593c98ad3e42c3ca5314c29d42940088e6a5103026acc802006ca4856490f212e8d0d0433674b586f88b236eaed46b000c099a22ac9421330080439a291542b181c2b234895635bd3c4a8ca154e33da4400ad126aa8ece22c694aa4ee02012688443103380a8eaeae8c27172c6c57134546c5572b180ccd888a9183bc0002b491a4225142bb01cbb0a081b9b35c5611a958854abc15b0bd28461410006252492aaa9888d19991118cbc4bad5c31a12008023394a88c1b2622934539e5b4a2dcd63d644dc4953d9b251530182018150018148018142018850445a0d11a5c889dd0e0d404154d80884a9d1de2e6e1a714e93050de255aa2ae58e6da92400a800c0a400c0a100c320000243062866470100acf25558c28aa06532e12e9643096caf00756c62568aed026cea9202088a4322221115c1893b3d3533b9008041acab89d0a539393b4e5c1c559cb2c35d4b2c965d1a14cf086a286c68886ee511352ac533578aa020042ce50b0d692ab4e96624ec912b144d747827956e758f1402aaa908d111199908cbb2d5bb1224008023499c288b9322a1abd414de3265435cd43de3dd49321acf09249129b2088aa25ac990c1aab4cb391125418080233d4358a82491ca153ae3c35cb455918d62c5e453993a4dd501820181500181480181420188400010c4461caed1ee019ed506a6188942514c616e02025ee98dcc6c98e5e8d29d88184a6400a800c0a400c0a100c320000862230645100460946ae3558ceca108a824a0910934566c60f1364ce772f3624c335202255a2bc2222446088066574ca333ba5019354717058b6620382b4c869b19a5839a17c6cba14987243a20290030284030880001888c192432cd839d22cd53393c28322e0a105c0ca9b1c934015c51bbe090b1e0450905080609452ce422444488911089729946aa60200c62b11302c056ae54994778ceaec6c392f4e77952e648b3806400606080611288035222274436013348b0199361575a863a8237004274b6acb8561b9a57a14b46cb28c028403049b2341112cc988ca3e3399c2008023291d5b08c8159cc4d2cb9e42353a42dc63dad1ba9248014201826a8450ccd1941e11ae4899004c8a145d6c6269cc08183132e15e2d195d1aa70e6cdd6ca30a886729aaaab431b986611575554b77020084233589280a15717c5b419c646938137bc6962c461435a219e18d24e8d049465a6e0ccd554a8a1d00401a49d5d2d64c8d5f2dae12a4f2a1906318aa0691ed0aa7290 []
private def s6 : State := ⟨[4130,3136,800,225,31],(readVec13 [0x12809204882420c806203081820a80520288142c406043011804a405042811404940490242120890246022811108844412121088,0x4882421208902448222110888241820a10486803081820c086022c01440a10504281124091048424110c08504241480a20508282,0x1500a105042811404980]),(selectMasks 0x37efccc3fffdfe3f0f80 initialPairs)⟩
private def t6 := readTree 4 0x84400284200a22805803 []
private def s5 : State := ⟨[4228,4130,3136,800,225,31],(readVec13 [0x282140892048824110c08504241480a2050425012409104841900c406082a01480a2050b021808a0850224812109044502221108,0x5402841410a045012601220908482240912088844120c10508243401840c106043011600a20508]),(selectMasks 0x37e7ccc3fffcf63f0f80 initialPairs)⟩
private def t5 := readTree 710 0x51080042545000044400044200019580800540800740800465241480042520c80000c40000c10000a80000a40000a20000a10000c400282910a00109489100084a48a10008498999d0b330c38aa83bbc58321510329be31d605bd82ca0d34a994c0e1255ca540e3c12ca0a2cbce05040005020004422118c558cce6d01c0489491da62814e01e32f0ea6dc55186d5a5d2468e186e11d294e63828100012622226c4c64704ea4a02008c8a2e2b0c73144d3473164e94a65098f6cf6732f4b7148d372008888929a921554ac1101b02ba44d09029284938d09de43b4a59b4c22bc9dd2431c50bd25c904444422222c8ceaa0f28d01556e61024ea29370705028d2af5672ed6a8b606d28c60b2c64992c1111108888b2b2a2b2c85c03d4b981412a8a4dc309c0a3384d599ab4823da59b4d3a5289e514b09088888000033a32c11143b2c9253d994809500bc648c9cc322b9dd24312e2b3e24259ad329855cd04444422222c8ead6c101354e860305682b3516e512eb68c6c0f6aac95268e60aca6439181111108888abaa5ad840553db18431390e4c318c422d83d49cb9aa5a029b4b24aa98ca46084955449998444a110d221e1881400dc5159525a0728c5d2289a56cdf2acdca526329eb2e488e6ea78222221111154547040909a786301425a129a7236835b7468a54068b737b3468b5638158c03040002a00002900002880002840014a4aeee24486870c488916a625340e00b0d2f6e824764a958d9476d02b27152258a7522902f2c54d933c0388abd299bc022208ab00b11211cc50a0509b8659c33d942cd1b4e2ddce32e44b3aa51dc80222646caaa6ca30aa8680200468492e2d4712eb4ca8d5630f6e704c5536f8ca8f13905732005400005200005100005080021428800425000004ccdd19099099c3ac3c3a2d6590a5281e4834a03a1239c1358e45389e5b42b5d0ab490bdc14f0000004448686ce9668cca4b4cf022a417240ac206d3486e33710693562f1572e5886d30f2021a088ac39bc0bcdab2300811219055a428cb04ab5b1c3d12dcb39c521dcd3ad0e43ce3248090510000508001149249249249044451cdd11248cc8d4c04014959e04e5c52a5ade90e6ca169a8a2f1cd96922268ad9171ae5051111698555333484601024243053141a576b3cc6792ba897a8629ba576862793749cb8c0444450d5111dcd8e9c20009589a1072e5259c65c4ea2d5a60ca94eea0915ee8f1c9146303111137733392562650100425461a1697378b3ca359b284a6b2849757988592a6749b68c2ad8d9556a29e25111098845cc0a4192168a6d32559e2e440ee1d428da06811cd540c5230066264551447b2945710133932286a640574064cc0b789a41b9758281a96ab517829ab88e01aa8d0889121dda6044405558cc85ca900850191dc260d9d6ae2c672e6190ea25ed672ea40026664188442a55115701334322b676108740659c0925817a68a9b575a4bc99ca7274a98e000000888910dd959316ed56462920cc40c0b0a5165cae5e069969c5ac99d0714f1daa1962825842222200006ea6cc466c8f0d24b4906043427210ed37612a65098f4d188ce94b6b6e54c08b632c010c0a2aaa2144a08809b211399da8a028a033dcb144dbd64db2c53c9b3d44c5163c3012cc6422244534142690c88802aee664964d402c480eb1992af0d673436b17948b27714d1893300a183b9aac440d384d4a229a80b311914c023abcaa024428d5e1a3598bc9548e59e5c353e12a4c022266e868ccc86d4444ec8b002006b2523026ce5174f65978930eb496af5196928ceb304b359300889111332223cb29b0bab93008049ba3c10ca10b2c5625acbc1e5d5c11d6535cac1d6332a55cc019000818200844c624d910ccd6eca994844488a50c05c1956ead058104c820ae5d719221d29b30e29ca616de8c9f26800a20000a10002223502c866aea8888b72446274b20c410eb1946280d264032a656ed94ce35365703528cb56e930e73c051000050800114862224b3451046444e82cec8680a006e7790a242b5229531884e6d17534af976958d2f2c84d71338332b1bd21d895114dba3534028049908e2a3143dd3cbdb11cadc0cd4238c2d4a41ba3109a490905080006200111424800425214400212910a00109489100084a1111122234438588b62287607409697a512025480b138139cb75a68569cab3a3cb347ac5269a19a2e4da55d68e9e211110988440c0a7252168ae52a159e00714e8d9ec6419d6521ed40c52301111122225457664507809aa7330cb1212898a2c8145960b736705b464a245376953b748e08444510d2894e2128940400958dee45a9049e11564e8a2da5d8d2d65ea329271e219ce63840000044446ca6f02470cf122b4d66838806052d1384d2a62ec9747142eaea50af6950e81952808888a1a21b9ab9dc84d3db31042098a2cb549411bd042a1b812c284132c1a90dbc2091220010911111222253573436a4378085047696281a021540b197983bca46a35679bcac9c786334b29940888884445515c15d60128dcc4c1a8a08665a2061140dea595e5929b115c2d84caea18096113424339688110155348a28921804130673ba96b75c256ba27947cc7a66a349862044cd10d888910c99884a6141001e696ac8505199e19cb17261c6e8de2e46d70e4ed6a2169a66081b781c64819555222298333050071a3342b55c27ab89a3a897461c918a647b9762569462143981248c5dc19a4ccca9106202b09112c055588cae41e1da8d18120d4ac61e706b2e1d1ae64a856cf1e5270066638823339707316714801a5424921a86308938067cc972b4a56ac57cb8b1527c34bc59008ccc00008895dd9d18f1a6c4c69b09004a0ddc0c855026d5aa61d15e6ea22d226ad5194224892b6125244488451594222010036373a75989b584a44216c8a78531967b152a67c92364c900c044456d9c1d4000269aad0e109e49a852554414901ee0deca699ae8e1432860dd64a05a400a1000129250ccc242a24944666689442220600a92ef16c6c692503943254f8b1648b3598eb03350cf56c8b3043c31ca220b8b221998080131292d1c089ccdda21c52b4bbe14d30c3ada2bd321634440222aa8e532ef228cac02066a46410c2e8a2c0eb6c4f2749712588cb350956e97054d102aaa8c1c2313088aa1b3bbc80801a191493a8d8ad34a93b25c9c5341a5dd44c253de43ca3490f2eed70a67882462688aab3402004685090ae5572a9766aec33905434c994d02750d2c4f8b28050800094248004250a20010944204466ef18a620672d2c448156f82a90a46468f486d841123974d34c170a2af12d93032af12c03c443299bc828ad8a300a132b91a44c28361b851e0bd9424d3c8d2b59560d5a15cb1c506d4ee8aaa22246846e0200868a42aec30f5304aaf4651296cd6631257314d677128d103199c0c312c8088a9b9b1b200d222b9101398c8ab05b2b543ce259451a4bcd45bc629dcab49083100084a424800425214400212910a00109400000222286a86ef8b98ec88ef251430656c19228af36032068c4b517470a596ce774cb048c8c26140088889222113331c91ac020011d32a6094a09438b35c51de2cbbc54ade1bc55ac9a54bab4800000044446886ef0c4ea6ef2c94b022336054408f360b2c690a374f14ca6ec2696d8744b7912c24488004244444488894d5cd194a19418021ce5ae84a48569209dce1af26910d61f26a8d165f2c50e6a483777531b633844510120744329a1760b930758c284c15963498656ba2a856627a5840d4954c444c9ca1c940400dd119a6d46054d289a91ee0a69a88dda26e2a4e7152a5e188997b4b67a4137b29a5223c60500831154297cba7289cac1835964774862916a5823b64621439822e5f06592069554888a60ccc1400868cd1ed5709eae0a8ea2451adf062991e65da12d598850e6049062009cd1109ccc5dc1998cce26405558a4a6c21d2990d80f254a06df285eb22cf2c692ca95d92628078011155327b10a7a445250146632324808151a5409c573c689a978627b6948b3972a95390186e8c64d156e961215c8880400d1e09d95b0ae215a94866deb0d24c51d868f19f2608d2640485100084a44280042522440021222224444e70a6b2cb728a20ce12870cf43604312184a46f4c973106a8d4f72775584a290752818c4013b99b330ba980a2123112b5404399b0034c958abc50dacd1d60ae3ca9cc5d43068480ccc671722330e02aac8705460822c86c0581718f2b44b7054f2934e6350ed25102129242c2221b9b318da98080293c9345934c621bb5561bd0adc9a8d4b3a5b0ce424d414700a8e5110444a90222d2a8f00266c692556582300500c12eb2d497928b58ed63778ea8d56f2445938b911b28a9b1a4be1100802341a4d962d3994abb12c60b521c0d5abd24adbb61a43e48044a8668a8ef0922c26d0ca0400714c224a56e62a732f8c9136eb552c917834a52ce914792008888b41e32a8000039532199293a4c55939a229884809ca84a9c3395d2a3143d6412635d3458be32d10924924190000188000182000150000148000144000142000e51c44083e3b999ca25d28cd4cd2100b3293d4c59bc9a38204200cd622d9612b4dd9a8e5160dc532c2151022222000008a6910a84f3104ed4b366402a602b18424b0c8e775392e8c74f50872956c8c1392c062000060800054000052000051000050800310000011183574419497489212aa756230101b8256737c453b9896ab4349a586368795860c49403040002a00002900002880002840014a11111225936474444736965302009528c6144213a718b4c86b379a5b53a73a968562ab73a89c980444000d5d150e3105880aa281588c5501e09a05c6d4e9e66d0d21e4d8d259d45a6ae200a80000a40000a20000a100042a66462228aec4ece32a92aca02008645366f437158f0cc6af2d085588f3504b4937702ad5927302414800014400014200064000005108444e1af051a5b19deded516a48e1580690056cc661d0f0a6a5ee989a0e72c929e0c1ca32880a40000a20000a10003290000008a9ac23b32c2bbc990d5348da120318933904c052a0c4c9b3a45ba99ac4d22bde0480c2a2aa668e646caa0200462e84f6ced054cb86b128d724e3314c8a752e9250970022988a249b42232900803a8919152c30a3cc5ca9a30d453a31bcd313541a41e2c0014800014400014200065044448d11c9d89ad2150cc0400c9d96245acc528d29e6a54a2ca2a55a9166e1af0994de240482880002840008a000001233111286c72288867641bcc535a9434510203815c929806273abc4962769ab714687ab87b4ca4000004888445a171b215e57006f10d29e4d9d04180a450a0a02194ea669c95cef04ed69a15ca32680a20000a1000220000064ead8c2222eca68c6f0552f44a8280304f17210c0b46f938ce268596a8c72b4774a1280510000508001100000365921121228958416173aaca32484020397b867179281b546c69564358bb69524051941241420002524920000021221541877233745772a36a98b9340302457ac2b80612589cb91367471c54685b11689b9a044444000114d209660d2209da966d70805680560b0623119cea6e51d8e9ccde52d8d82a6401115374543965691a675010223482071b6715099a98837b54a3286b659a468a735834c8c000084885061d445d1a2488c0e968218e4070914dd0a09856ae1e65451f11919ea6c5ae2640497611135497810a4366015234732b6018146070ac654a8937293b54879baabc5985c28c000004cc844561d4cf1de3005e90d2a49ac9040c0dc5159e029626da6e9d49e604ad96a158a6260480000848855061e6ec6619e48a8d2961170dc2e88166b060a44d61d1a4d81f1a504dadc1949e58786111543a7190834550142237932b6015186070c5436b79a2567ab889a34589b5a8611d8444d525e44210d980548d1cd8ae02885181c31952268dca6d61f06a9721a2ce6180a10001282223328a76e0d2d0a888f0602a446ec4162c922d413988a770f365506cf93150e6a8d074f28050800090000042778991111b29986232854a5c8736a401510795099334b2ca68c8b1b6726432ba13a679802840004888889cb31bd1c99aba34a110280494245b89b10b3d095151dcae422a4d9be345a62b1c533ca092492486222e44ceef10c46452b02c2e06016a95942424af6925118d62695934d792ad1268f2cb10b4f93853cb088aa1d3b184c22a80a111bd15881a8cb0385e2a1de34541acb3c3124c8e23452dc6000042442a30842288b32ec61344e0d66a03448b268707624d14af382a8b172cf6902d14f200110808838320b12b13b9c9d0ade21d10b8ab9412b3e024d5b44c2502a05cc54482c3dc60754210e8667128910126aa468802acc424f61514f26a8078e9056d456d0b286c336352eeb65930188883ca199c524cc483da211ab80b2a9092580cd4d9a381d1b4153ae594362642b3b55c26311cd00000246622250f986ac0d2c30e48695564f28207060284b90264d134b7356ecaf158b6d20ceb9343ddb5e4539e292223c4d91443020051898a2da4c53c1142ce1ad3951a32bcbb1508b4ab118acb0822230c48a6cceea897371486520200474eb302f702f2c9990cb75847264c8d924b566b0b45673424829002c4a419000018800018200015000014800014400014200018801704e606b31aaaeddd94888b26101401c4d325ef0aa4e0ae6d2295865c852195a1e8d9452cd8850e600c10000a80000a40000a20000a1000522222e920e0000248ef928c5566b046e20ca30ec2a0d2691536128ae477494a4930075131c054000052000051000050800211111769060000136794382a83742561087396815049741b35532a606524aba29403a798c044466d511f000025edaa90c88950e325aa21d4c184108528a6a40915e06da0df0d2c9558f2dc2b1ce88461129a88554593756778a444a2323a010026134c1989687425b5c5a196862b3c7ba73cb3a594728ca21062005892965318737821116748855a22333010069a4a791514382683c57acb9278b5648b627ab9542a3499c199c6551010ce9915d92965c060a484d0ed8d42ac28311ed4618aa62e59ee9720552249e3888800088400022b01000a81000e810008ca4188004252424800425214400212910a00109489100084a48a100084a888899999aaaba3921110840032295e091b28bc9b9cc62535952433de4d2cc35cbc5d20b4d14c082222846e888526f6c40200a50ac3438e8f2cb48e4772b5172704c70d68f12546c6b5191c03bbb9c4899991100d300aaa282349bc61903911d58a43648ce53245d61b0b4945123dd471030b0e336888646c4ea0200a48791318e8c79468e3450b2cd22eb46572ad0ed724756851c111111a199a3a529c22d3030844908bd119ab844d15a633d0ca32cbdac5d23cda32d1c4bdc902222346866c8c8a872eac0640f02456a26714135234c90eb37298cae50b2ec95196a8f57924240000022222ce8cb0ecb04452494f6065380224f138730c8ea774904cb8ad4e9096a74c261752c111112aaa1c1ca2a4383082b9188b594ae404e49b4523cd3b20a29c4d1a33d423955c4022222666469284d2ce0c012a2a4c8e2677314b108c4b72e5490f6512e86f6906a35310228a77211112226348994363440150a372bc179132408399678a5bc53ba67c8c69445bc6825acb9a0c4444d4954c9ca961c0400dd119b085544e25e6dcaa125a48d9eae2a58e12c9526ea2046eb0d1047672f16288888ef580a01042d87351096f3898a744c33752af64f36ac2ac2546c2487340888000021a3b2430bb428ad33a4912d8801ac544c23549399b8e1441db1a13dc834b9460910a00109111000004343854c73b338b212a56892101403527390a45698b793b75ac68cb45a76143698a960e6505dde10d5294625405810c889ac25de5142168d905ee46d4dab28612e8ed54b2ea2811100000434334b3b16b515a67492250170156869943ba27883426a978a9b7823360878c124921a2088889111abbb32ba4443b98410329dc10230c13c850c9a42d65e2d4b23dd614ce2d9ba348d4f062226cca466688cc9032eb40200a4844f742cc27530930b68f14b8f2a6f350490f6c7397524000008888a29a3d9a449a13e49552c63810c840b2e5ccd21ac3b59c5b3a129b1933d2232884a0200024444222aeecf8cb0d726474d492264a0e4a268136ad530e90e956118ea9370b82c117280d2c33c1aa221b20898c4d9100801b1295d3e340ac2212cbd1b49e35389cbc2d4a5be212c4ca1102222244c6c8ac906cf09040a01284c6f430a2c592c27492af78a70f572756e4b788c9255282428800425221400212912200109267711311242aaa531357228034097a8b6073122590ab4c76b8955391c4b6946c5ab86418ca9980d994c6454cd112109980800551c49e59058ea12aeb209e54e4b15e0ee566df219d46a2834240861133869119a3015534282a704113360c0b86795a25682a7949cb7ba7667b948a222218444699295da9ca08dc04c1892526c204499d40968da71ecdc966962dce6b115ed52a482111268b72226434643a8c333015084972a1014bc23804b679a58cc59687bac195b76a23ba4960c9d459cc9112a114e65988880400e09d6adae9e6591084f256e1dc4e2598714a06e9161d2a5045311116365776bb4bb24388012045738810461b320a8a6798c53254a97cb7a6995a2329b59410a200109488500084a44880042444448888990dd1dd0cde59a0254054da0804c999f01f32ad2614dd166eb226a312ce12d144aa6011113444433756232880400157568ba1448389796a295bc8957a23673b929a62325618a04444888890d0ddd0e2d8194061e55a4070a2ac24951d8e6ae8ed25d61d8d2ea28d688630356632111383744184257640100526239ab681534abc45912687789c544c793ab7a93abc8920400048888445511141962570c8e81d244c98109c4ec271661aaded16a61da32d5f2185adea507344444ba8cca98685837a2905003216194b7c48639cb58a26b91a527363985a7172a62143941256222246c5052aa6445152aae8e68602006cae99224630b6d4f4507728d129578b51936d6934e58ce9440888a64c45bb8000251bba8c9231c115bacb42880343b389da924d621e02c994249a5d2855b8cc0222296b32f58000083510a6646c9044a0f30c8206330cc66ea49597956b138f60b4796e212e53030889225194492bacb5a1199a00802bd2c5898aa651339c14dba361453ca4b54159d8ca2c49cb0921240021285100084a000009996b32132133876878745acb2014a6039469472013825abc85713ba6a65b81859237b829a01e221918cde41052c55805499008ea0e11b0dc2e45eca1668946919ef25d46b0d6e58e30915221673136659455880200436748c2a6296187819538a4b53ba1617b45952c394a738c1555459a0c925904515d8caddc040190c8aea145961a6ae450ede885324e25f22cf22d09e6b258c1cca6a19b884555379443726a050043127589c5a97488a7132869b297a6b31425636b8621349810a2001095434131539367677645612180400598a17ab47145b2983a6c78b223189c5a65a23b891239b940d44450dea5e0dd159804088d15882e9446182d9ce6d92955ceae29e0a5271a2926104924924900000109110a98c23934399a3b96532d4c05b18411abd65c0289244e5c8b239a6348b98e25a8bacdd00e6e2222288aa68b4eeab300e0053664d0e22e9478b351687956512c648cb12ad17424d53203b8a911118c2525daa09a3b081002c3d4d9b914b3ac430e22d1dca40bd0b62989e35224c55ca004420222100e72e4aea42c93944ad6682482b048ae2e1314c772c740a61530cd16e0a771201bbb988a11c9e422088441323caa00b2a949958388c182b84a63db545d4a12652b1b54945b55c64e0913d2108889114199bc41cb499a100a8323d360dc0c91841e2c23e35d4a2ba95364a2e5bd135cd4d02200001048e6e6848670ca2b534c296a02e090b2e06842f134c472516c46d6f04d70f1408109110c0b9b323cb9de24c553b09aa10313c023dc8ad01c14ab01e5c8ab4180293d45000002488622250ed8911117360752a8b4c58e2b018902acf00856f26d536d446e77264952e6c2413c12358209891123418884aab3491980bb9a14460588a9318293a4d5c2e34d2a59d634c4de3b522c4e000000a6ace986222288f0c86e8472b56560652a02a8d31380c90f5649142e6a4f0d1476ec824d938252555a947733331115264b5a23244010026378ba51a27b34389852c46b16a99a87bc4c96a84697b9e040440cc0821108862111da14e686882d94c48c49161640e9a2de710926dc19f2a61add238211113553437627458988b229345010097266b817514a2aaba389b56493acb7694c82c35738c649c0d556044592e42a9c1add5220cced1ad6a4048988e5c5686d80e2c20719652d29e327191cf1e252928e72a049504001894924924924924924622226ccc6668892b312e0204a5017432c2608e6c886f4a57138ed8b45350b6f09654e8b8f32c20888a1ba22491c1b100802942b0b89ba3c322dd21cd593964abb1db4d444951b4ad59460622226d066644acacc020084a8e322d4708e656470d6b348f2f1794b70d1344aec84f918188889c2999ba292d38080123a30c0e41c131b4bdd4aa15e32352942cbdc1d5baa91cd460026228aaa894710f0e6024cc624f8a30b680d0816094d072738b4f0f52485526f6529751c0888880003233abb15a2c1551bc99058c024ac200c0ab5b9d4a3a282b195ca2935b89e4bc80026228aaa890715086e024c8624e0a30ae80d1210b934c6e56738b6e56934d6f46559711c200000111176465812c8658924a8b332750115789c130968a2546b7a5c5426874c6a37430b79404444510d1d54dd024269e09882686d024d91860dc16c94dea10d51ec9960d4862a1042222200006ea6cce66c4b0d2494f0604382612ed372032a6f05895048acb4f96a9714c096b52c111110888abaa03a3c05d3b28985c13094a410b41ac8253b39da22c81d32d489e54c30914440933b9111d24b8a31a00a849892db43b9920415d651e4b3add2e31a5d4a240e2b24d1dca062822644466e8ca900200c8264b36345070c64f30f6c934a92b10f4d58b2e84cf8b0c18888992a9193c4380801ba2332c8c289ac43ccd11b3a2db954b2d131c259124dd4212c70aaae952d77058f4448680a00e6822b596b4e504f369158c6526ac30d24f026d0296c4287303d543dc1122208a4b1cb4a9100801a89b6150c19523a92143b4d59aabc34c35e38a5e3b21dc2cc031006ccaa73226a04b2884d4028ea62579306d2a80c1134e6434d314d8e564b6e989786590d73024945dc8889555a24e62cc444ccd88050311aa949e0854c25d60a6d1e1b245d2a71acd52ae1a60df2a7851112622355476a74143b801006732592b19245b6a85c5617347a8942bc83a7398ba8c4b902460e219089589444955e500400c910de145a0715dacaa59cea2a55a51e8d50a9a5eace2640172466234a593711159822010034568ba21b6125789a27483abc943765378a994b29865a90124633216846670e8830e0cce8895202aac505461316c68c08792b1432f84f8b69794e64f6314ec5593c011100888002bab3933b5e189d33aa01ce108c01a905cdab54c3a3dd145a323c54a9324e480861106ab332a20ca2e866a02e4468c4d40930ca8119262f94a836f16b44ec6316d2b5173201b8888c92b3b5000043a8ca1c593482825a50813a0ab4d4b1943ae0dd3e11c5c1bb2d10b480924887051944456331110b663339c8012ab275c4081164360833c65bac72962b59ab847957a8c32798a00e5999691cc6f08889de59014028c60720a718a9e5d2d91ea0e4ed624855d20d95058850e40761111797059b00008c665438a2692534149109c4050657832bcab271837567b3a87210690044d0cd1515a10955488ddc0400a18adc5458d649d229e521e9acd50ea61aae62458caea6404924844440000d10dd958ad61f156492ae19c830641d16a546450e189ee9ca2cc1ace9160f185500e600000222256564615c5817aa73931b20829948408095764ab3641b5245316976032ba880ddc4d548ccd1216a5a55c040148509931e964ee28dd2a5a12e949a604eda1c86dde3252384787032644432211094722015a8313bc50716442604b9b39ac856587226ba8c1c752b39890086202518889cd0580dd11005564c4caac21a5c91c0a315e84dae0e6d5e92ad9b2a12e24a40b91111c860457000066954378225942316b310a63050c8794a6c5148a9872648b7945a069028c9999096cc44e2210c88805c11455b18205a08c092cae9f250d656a0ed29e466dcde896404aaa357bb98951111697842656298201005243c3ba11948572c9b864c57829763568b3c7c3a6462a78a412aaaabca119550888b1a4b4ba19190084236405ca889d85392d643b5d249949ba44bc265b13d1e2b1510a4445108dd590d28d498e21404811ea2e05851325815d625cd58a28edf0a716acdaa4ade264821214255568947790143326573b10a608605a5792a534b69b2819874a8c4729b8012492418c229248890c61555470466776802ab242f4e63530860c0916d832a4d8512e68f6d96d04f88f37540308849aabb39ab833a241c00a1118a95c80ac52a0363c260cb1cbc54b5125d3d9b4aa5c64802860e6ab11034e150886aa02cc468453708ef0a80a10ad662f3526e5523967972d4f84b720088bc8311950000a0b41ca2842b9b14a128848be2c354cc3a31941a55da163b05d18e539c8095554a992aabc21c2c38899a11280b01925bb50d418a983c6160b24bc63522dc6495cd232dc964c1302236c00e4e0014f30a84c870f06a4c902216680123596b142e526cacf452b2760b1014088b30040a8004153a1ab493c3d22181888341883e2d15cd948c2c9323dac4d33a440a4444ccc8959d19cdd8491960e12404025d24a2ac5cc49a61720dae915cd6a2d316aca2950aa71e707c11145408140003b1b5276a36783892a741053202954109a3b9a108745b654168538811c44188a19d29108c93d9111aa200b04aa4d5c3c08b99041d6361aa3cb63da924d35bdab1355e4d0f5290e6e2caa4ec446660a0122a36d8854b346567674f31883054cf2904ad08c42871024903b334b9bc4a8888c29a22280911929a502308e5b035625bcc5345c9bd4c1bdaad5c423e349022308e6ecc728512020a86c6a414e2d62c114f0b2509676eb12a494476c54f29001999bd2ca58888a9491ab83003a52410c318bb2cb9d9ab1454a3d8e2c954152294228c50888832d0ca02232a5048ae0266e6af040d082332172a9654cb0c4f512f8d5572a96f45180888bc44ab80004bbdd1a1b1420da1ac9b28834c3b00194aa55951cdabc152a59450b8460925434487a885796711116bb2463452756301002352c89411b867c4bb5a736925c943bca6ac8ac8397629a4aa1054d2889aaa4b8288a3b9a22b3180941941b5cbd08baa03063322c49e5ce5b953da4155c231654d022c528a4eef21108accc02a68628c41503970c0e4eca4e7497356a79351226ad0499102a8aacc51b91b0b33cbc4d19911008025d1a364ab5ac11a93d09c53da48b62923e4bc0d59e5a14d0a48ab73071462222a94ad64649202008c46f8f0a233346b47756a508cf0c96f358e4c5306f0c934249249248264650a111170c2a2a8ca4cc05da08569d66a250c1808d31458a1ef22d688552f1af0dcdef2a6008313422448b696a3701557318298b3a204060cb45819376aa675926c1749c447b29880e4848d54ccd115451d95c04014860aadca158dd90ed1b26e91e6a1aecc65e1b12522b0a3832111358333745259717640100526289a715873b8a34b45129687ac95436b9ac9b486ca4900444448d0888dedeee55db251a94e0000a46d049824566cdd169a1d0d72a31c98ea1960aa40bb867566431a772352b6860500231919c4b77362876a6549a2b3a97481425898b546213490161cc44cd5250c632a14988040211509a6e8468e1ca649d712e5a919ce2cd95dd718c9da64084b211376467175b8352220130b46769a0c714250256258bac3494917a8b89a35ac356299004445508da73080002d9aae04e489521d9e4e68944018ec94716105e820d1a9ca4ea2e51e02f186704900001098910c3b30c4a25dc104a2d1ab39a3c831a15d484850abc1e1463d38954334260a9d84b00ab4650666ee1028488802cd242a468a6a312680e0f43124d9774b1896f4f70d36f51048824aaa1cac0332251d00bb9189b15480adb2a02b53a62cc4139c8a145e4532159c44050c226a550f41346accc0268a4852970c0232c0e18d44eb670956af156a72f87259110242222ae1554f7600012d8cf2c584a7089065254a2003524a36b8ec76913308ec47882c6f6116d5340cb1122bbbc5040a2c4b009991aa2963a0510b0383dc8c3525ad4b25b4d4e5ab413dc4036c886aeeecc1026b1320244a4726988e0c82c0e0f3230b8775750b89194d4ed374b10032b35c11c180888cb195e39da900a22a13ae3cb08c930061dc395cd452b9cde1543cc519d2c34d092492bbb3a8a1c2ae111088bc424b512519b008021d2de388c2c93b9d9564b425cb5a642634ab9dd631351c154072320f10666e48914144ab068802ad24c2f6137126a808686f9704c502f34b4c397458c78e493000000624439e0888c3d61c21c211cb5593aa153008bc4ae484abc0db12539ab11d2261b5a8903dce0ac336f0aae88eeeead0a9466700244c5227816e08a08a7886ed7152314d790b22d553088758d3018888b3b5932141a29455c43e199a49300802a4b2e38ab8dc1e1d264c3d13a2db454931d5924b92cb1d20622224b4c52cf668aaef4f106664910e020048d270e2aa25478b590c570e8f8972b6d3557092c684d3482000003473534cc1111976c3522254398aa748b6960120392b09c545c716564a7368372bb48c31275a01498c915661104466989d11d8c0400c9d60c6486a5612ae5f1d1a09aa6d2cd969daa52ce0a4854100062524924924908888800013a94331811322c349bd24161c89043b4d8c8b91d2642c02a5e35a2bd2bd9d3026454d0222220000c8ceaec568b05546f3864030092b0302ad6e7528e8a0ac65728a4d6e2720f180888880002b2b234d92c13d4ba29940802cc59c09abb124d349d382594b1ba3581a50c50630226a8e66708aaad110e80200a4284c62af06f5374eb38d11456d292f46d36c4950596d240888880001a11bcaa1db21be4ae524380288a84264dccd9b413a545313a151b11b2d39b138ca00f5545106444f203128a688802cca624495530a480e132e274d796f0b87896a37870ecb973284445ddde649cbb9c312a5321028039d0924c3dc653ccdabb618aa30d9b128a50a9a31310a1ca0848800004c61dd1ec915acc249a928f15649c092de642c5a2b10e05e9d0e054d686185a032488950715337a1104456016224302368b114370aca7b82569a9459ab55c796854a38840e98555450e5b1e2d25b1e9e814010c8661689586e3269cf2d09a11d58c5a61d09ce898850e5011111a299b5c00000b588a734362844539706106b9860c12b953a524ba78324797532ab83c71980a26662e0911c0444489dad60ec058c931d46646c880c031a2d69f2696da0f228d5da92cd531e6048c4605a65291ca14ad0945d556990cc0400c91e2e04a4514d8a71e9a6eb2de5a130e971eae1994e4a800c711166b8b115000a9a9435622873844601106738395a2c7c9a240759264a85709b848c01ddde551aa584446150cce10048909650cc1c4701b2cedaa172a6d1a2629ad62d69b1cea4049248aa2a484c889ad12f331059110cc05420dda54ab0d89021cf196c5e26e6196921ca686d5d31cea6829bb12672224a388a36433301508417925bb87423083a41967cba746598c19ab562c56a8e11140560e66844599150d6005c89cc249a9045a2424170e1d1d5ab2ea0d95228d92de4a30a88c91a633b7738454b462050073a1625987986b73aca4621b87649b251453192621438c044488999110c8a168dce580402d4d9d1c448a9a251a24ed729e255eeaae61704c8d1da302111664234334744193222550100763857a5149823532986ca54c79687ab961ab8925b9490080889e64e8c40444a209640d1a12dc26946885ce610dd94832ac594edeb258219c0af146404a8c4458da530dc892111c65e159ac8804020d58af051a69cac9a8c6e2715e250ea2d69f329d494f1280298611452987170894566601435236a3ca0712607b6928ab45391c52789b54a7c4ab5c8c0444469dad2c00001699e54d60a0cd1a52630402de16c495d1a8a4e952948dda49d83118640490088881110003a2dbdd8e4921036252c4c563992c0d948418b384b5d21a13e2d2e4a1b1b52a3831abd10900000099888b92b332e4abaa0d9c4c53258924031c8c16384e5993d1aa2db960a2cbd12b1a04b146ec22a946f301548cc02a4864c26581234c0f6d48b26e2950eb0925172ab277104000005c412991092ca529b0c35b8c9d25015ac4b183ad92a1d5ba509448c3994ba04304aaaa422444889232c8ce9547107602006d2918eb22a49149556e72cc62f7916e52d578ea65913420000015411172495993bc76ba42858aa6712c809501823769a6b432534b94b72313467061b996000001045c915c606ece52562a99e7088e015586c9c259049d298d04e2e4e270592c2204924190008182008150008144008142008a50a142599112728ca642104ccd99005de0944ee25a10d8100b1a72d68868a26e92cf1546b1edad72a800c10040a80040a20040a100443774acc6a8488222ee88c4ac020064b30f162ce68ec688c344f38d4e513476ab70534986532405400205100205080219346651335475598a36522250100346178c681a3625b9a25b487941798b739ba894c2927a8921051002050802114c6cc4224a4888830952f4ae764b20200a70ed38c832553698970792624aed450b6f6f59064ed6738060802096a263266477531781833422501003254ab1ba73863978729c5889a4c189452a5b467b6c490028801028401088888a545aa00004a38ad1a31419a94adbd8804b21835b60d043a4d2a511c3943ca4e28c6090508020925692b7222454888195a59a7324470100671338b687429462a47a5bc68537bca12c99a1c35436b89e028401048888d4c85900003c40ae191a3421bb4daad08194c20380b5c3ba9d1591b4d313da8c4a8470142008249d9e091654d5a1cef0891404011cc516a5e31c8e5b14a32da6a6d521ac58c6ac94d28a304a0e64adc88951544454e9154e19d8c0402cdaa04a46e8962571670c519d20de69daf10a9d19dac927818a14411176008a0b6000b3c45289547a673c1b24610520237b839a6784b50c5139a6594739421ddaf28648d4cd16619a22a4100144c8991dceeaa622c5961ce56886c926169851d8c85640 []
private def s4 : State := ⟨[4130,3136,800,225,31],(readVec13 [0x12106403101840c105402901440a16203021808c025202821408a024a024812109044812301140888442220909084442120a1048,0x481224111088444120c10508243401840c106043011600a20508282140892048824212088604282120a405102841410940490244,0xa805082821408a024c02441210904]),(selectMasks 0x37efccc3fffdfe3f0f80 initialPairs)⟩
private def t4 := readTree 4 0x82400282200a22805803 []
private def s3 : State := ⟨[4164,4130,3136,800,225,31],(readVec13 [0x24212088604282120a4051028414109404902420c806203081820a80520285880c086022901410a044a024212088c04442211090,0xa805082821408a024c02441210904481224111088444120c10508243401840c106043011600a205082821408920488]),(selectMasks 0x37ef8cc3fffcfa3f0f80 initialPairs)⟩
private def t3 := readTree 651 0x422001095108004254a0000c84000c82000c60000c44000c42000c6000044400044200049482900084a483200043100043040043080042a00042900042840043200003100003080003040002a000029000028400031000bca281001128a100084a1240011210012c000028800028400028200028100072980000910000908000904000902000680002610002608002602002604002290002288002282002284002250003e614400014200014100014080021504002284009501001281009308001304001301001302001148001144001141001142001128001124001121001f280200644ae286d00f5354924ca268f122c8a64730eca30eb2c8ca46dc1410001408001141111469344432227301004357821c1904672ab29a635897bb89a63ab6785328a59654bc900455548ccc508a21d88900c006deb0d4a0c0a99606253166de99ac5e9271e11a69ae10a6e92500c20000c10000a80000a40000a10005283040043080042a000429000428400548888891232bdc2d25b5a99a010033c9e48d89183451d60d5a429cba43929ab645a492a3c2d4bb4d0182002184002150002148002142002a558c58511e5a0611d404088cc82d162051901ee8e9e721465ab119c4960d669d962ae6280c10000a80000a40000a10004282a00042900042840045100090a4488004250888891c11b11aac9113b038021a38b09655832c20ad294d3db441a3b52ccc6341dacd1261ccb00000066caeca8765923544e4a2d00e074f272920ad62e8508a4c316e83870966648ad1401493088a21cc409b480a292193d59080cb20395849b452db9cd432c3e3359abc4522bc6002622c6a88c6eecce20284484700a2d4b8c81216a6ce52b5127162eb4f753590cf29171805400085200085080099117252a4a58666711540103323209b16a2176084b28a7395b4458b768b577a984559c468e02a0000290000284000ca41500021480021420022880048500000088a1aa1c3b61b2a9c610952cc90c0330ada93a8481a4d5c63b9e5a54341a3b53a09835cc4e00262244c88e6cd2f02028a466528a2e054c804f614e6d0b730632aed4d56b5908f179318054000852000850800996661114573b33129745010048322b76351c08a46c6972a84b5639b58b79452a1823985a8e02a0004290004284004c888b332a4bdb9cbc0ac00a112191d289835b83056044be12d9dbc54a62d8e444b2b5242c70920a10001292482840044a492491088892aa911139cb1b3b41808021a30a8b4ae01254451439a5cd339d4dacdbb6444db9e122e54d0022826d4a68644406b602f0868365036192740524cec870b534f2ad08ceb4e530ad394b1c0888891129aab9bbb118328123a3400d0952ba04389ce35c5249a96441cb5d55c9aa4e1c70c2222aaa6c4d50f704880200ac472f4362a80c8f94c56ed0890a752f5124785270e692b1200888891112a2c4222c4998480342bb960b511829c5409d624b5ba34922bb5d4c5bd209d12490622226ccc666a88ecae802004644f742c2c8073088730e5496ab3194f70b352b6f08557320088889222113c2b9a11a8200143334a8e0a28144d455d1ce2bb3ac251b9351ccdb9d18bc48019000c18200c18400c644444488894d54ddc925d0c24010d59ad47208415e1a9ea2e51dce8af251aea2a24f18514ea500c80010c10010c2001322222244448888eef6d06ad210006b44d582824608eb64f1396ac74f1394c7136b30f4c463492c050800897a508a5444696b260929333480231156127c7648964300643b5c7aa98b5ca291875a8b7c83c479a0284004488880001a21c3b33cd9baaba048ad35a11448b084d22b04839dd14621c0d39c5612b9c59031264d014200224444a160889111611cc51611600400e18dca85ae040a5f131a95cf2e54e269d6b0a52e9951aca6680a100112e2a06b444470af30022288992028ce6e68b834562c480105278ed0b5592cb6b172ed5785726513405080086400206100206080221311137773323694488641964424a5010026a2a3918b79034758a5bc186795c6b4bac23c6589b457b2a202840004a49050800896611675983444555a43122186072096ba273150534820c4bcb89218a67937ab9c53148ba1c9849a02840044a4b434a9198889122b3008022a1951ba08c105c59b4162cbc8dacbd625b49bac13d42c501420022444599508ce18c6952d80401508ca4a8621a821eced8b15d1e99163055dce6d20ee5d2280a100112c6702a8cf0222cca84402008486547262b6c130f84ed88b2cf30b50f528a3747054af1406100206080211996488733226211177522334801005964718391287032b2365a84758ac64a5cb49ca6b7a653960284000491a2208babb2b1188aa2a4ca45111180801c39ce3a090b03c94b5d5a1e42cdac356655952e435a43d4d201420002538888a362d12922922b9c323b19ba008022c118c8ad4e0543d95de3b21d4e2b15d31c5ce5d61944d2d1052d22c504a8ca22310cae646a80200eb46f7272243004f4a69956d2c65708d8937557050e98b30241880042509200109490a200109488500084a489100084a4508004252d4c5088d10d1e0d998984080145eb22dac94125c6b125cf2a144e1d66f28ec996660691aa62603111132623332896848010042955a9181603654797623b7a4c7829a6ab487572ab349ca8e0c4444dd0ccce121515404009209668545c0da29e0da7114ae9d209a6aea5d5aad0c9da6381111122247776643283603002a548751212a0768769ba39c54893a78545c69b984a451b99004444548e48d48de58a1c180249118d07324416295ea8ae61cd14dade6a28d960aac515ee401111122497776499223580300267487512a210786b6abac93548346a598b983ba53615b4c921251111548725554636443a730100a32295814c8105376bc74b6a2856a9b4769278bb8c923ca9960c4444dd5cd4d115180401cc8c9a24511c40dea10ab15a2e694ad1a5a1626d949ea6184555541114442269680100437326a751215043982b96a38c7982a767b986aab534cb880320004310004308004c88888911129aab9c32e3b2830013a235c8d51082cc3939c35e254c1aa4e5d49c551e58a139ca096a015dcccd59989c18c911224090456452c21f1cd8d031a495a45ea2b1612e4aae30aad5ef0ea680c80010c200122222a68a72e692810202e446c4c0ac334a315801086eb0d74e8770b3048e9576d4730c25112b9b28264447a6171456330100524378c1b3b1026a943964587ca687295aba9c7ca89432659a0320004310004308004cc441b2b1999488883a80a23c111851c08b5b18405a94dba6524952bdb0d534a93c2cc40910a0010945604992224561110633545012774531b081a936250c39346ab798c58b746a6a7c8bac5b2989608884444d10d9965d5d649294ee001048d84b12e6660dda812de28d9594229dc6961c2280c80010c400123092044e66714c20c2026aa904426095248c7019970cea953142b6f2cf34b724cf790c249244222593244454e86eb27110666602c0ace862033531247016578cea9358d62ae94b6f9096c4b9493c099989110888bb5a5c9a2a3ce4553b0000c9da9198934cb42bd243b52a325042ab901243dc9050f082226888aeb342af06aa02c065264c810362f08a4194b2846d6f752f750d3596eb2d872806400086200086100099255521112222733415470100473666295181702a35a374a96b8a38b458ba99b87549768c1118a2d8d9569944444a54ca0124054e9dd011aac71a816270ca18e092dea49cf256e085cd6509311221778642183332442590300a158557496623074849bc2746a8c659a1abc731b92bac794088cccddd5a2a9e449d1a555c0800d95046d48d0c81e6ad6186b12e661af069ee15121e721a5049248000026e85672c84ccd56259108e9df05c8140e0d5164a710e6072ada62d946e918611a2c5b1c2680c2001121288954666ee0c62c802ab4f0451248614ec7016eb6d228518374d3912a438e6d4e91008884bc0328003322d4a18c594214a09882cb039b9cb85095d3422bd215e2c3b2b612bc6022320f0ac0000cc8a93463164a8528262194c0e6e731285758aed0956142f0ecad84af1811131d9d41a3a0ac2cba8100233a089a9253104b4c663c98c2d4e3d0b1ac4b8ad3a5b44604343144448cc8e6e22aad646880200b366d9502e4e204a8d87172e88a535147790e718cd72a9303888b5c25115aa4423a929cd39380802491b2e58c0cb822b94d324e459be0add1a9355e311b544d084900084a4288004250c44499d9e5a48c88a945651100c029d22e144a49c1e52a51b28ec614d95f2a62adb15a2ca3246701119a486670005156544318b2542908310631b43764a9527c8b752ac0796a875692a408c20648585050c8a525d5980802168d1eae4989019d918624ee9d4c6296f26b1ed6d0c55e3044661243315712227981139347020041a58a63628270317b3c1a5b89675946a74b8859b59ba398301000a81000e2200062100062200022100018a4148004252124002129214400212910a00109211115455222294797999766643ab01003486151956256c2a2a97834b6743bac857c3ba88b4c7a238a9a60000004445154d1da0edcd199a456a12c8b042c655a482551e28b0ce119edce8a2cd7129e981e26848910008488888a22229aac1b9111ac0200499335a09252bca8d641d4b3dc1cb2dd3cdbc3c1b55a90c5ca0888864444ce6caaf0804210a0623388455514d26d0af234cb270eed3676e8b290d6b101111108889c29c29c180b829832350948dd3594c9c2b5ba3c1a2cb52d23bc4d4216544092a866a8ea4d422310506ed68a02e068043512271787456a874d2f8ec82b34ac4f0ad734451397384220888999babab2a34521123180904204cd8a28c191bb9d4265b14bab54c5e562db4bd5e293d9ce0aed0f828891322224a56666cae02609004539622487293550cb2f796eb14d84cf58b6796a7508d3821210081288aaceee8644d536222489566d44b08026086042f0a2e856f98b8c530b4ed522772d579175930c518cb4c3a088899b2aab1a49bd49349809023842cc5a08a192ad93b65d4c314d23b1cc5d53e11c2d34a090a200109488500084a2a4888891112b4bbbba2d2329c80903a83460a38a11c3d45ab54e41cb29c565cd635a1de4a3959cf02222000068886ee8aca36b72174a730440c320296e9346c904f8f146caea550cc6542b06f240888800021aaa1b5b9c9b33402d09dc91420801ab40c2a593ce551abc925cd23ba153b09d490c82242e90eab42a90e66748c02604e0a4730c22b078b88f597250d2947657314d6f2cb44ed285208889b1aaab1a1cba1121c80905982c428a30b995ad1525e3cc4b1bc5d63cd34c35215caca092492400000266444430e8e8a8eb176d072a54c38c8520872563720a2ec9506f03874eb14c8b156f90d861400000008891112ba31bdabc2bc995324b09958488120e4d2db1c3a2c55ba9d3423ac55836424a08000008cc99d49a2d4912660e6acb04459014c1e63214acdc5a9d8ead2595149daa411c6a40311112552332772301003246466581c5135b9b2a73956972485a6878974748a98004449d4dd4a6954e2608899900401ced1104855a0ca61a4ac54e269f2dd1a62970ea596de0e505551112226363463463467580900435217ac52192c86b9a3bc847635a947ab88697ab241a8942195cc51121a8455e18cce66405009808b10e44e10eae6a0addb161a9d72b15c5965e14af2a50b4a5113335467174ba658222013075082238c71a35962154b96a894167a98ab4c8c634795294195552d0d9a1dedc446658c88952251c04025d60868d44a589dd632c4db292e4ee10eb21ab2cca721e88414200e25ea92505c91cda0c4455994ccd51e00400969e6e1a8459ce22525709ace4917191cae6b2a2dd4ace787519944476a8186733359401302702623a4519743a4972b16a5869a7bb6588ca552b948c109200109490a200109488500084a48910008488888999cab4bad9c11123284001cbd40a891ac9d5bcdd64212b52b24dbe353c25a3b6215c8cb0444448668ac90a706ce0620e90a236c467520f4548cb6e32b092d6b30f6cc9352eb4514191112aa999a223b53c010009a30b4a95291c221c538cb65dcc3650bc4d33a62b8ad9c5070488ccc66759222333002aed406569282d26c007957048aeb9448f7130f6a4364ad4f18000001a211111bda463adadce1521cc089284a0158b4c1ba530ad43b1abac0d331d382b1dc900000086a4444879298eec8b0e54c902220a10ae4a27069734d8b668d34b92ec6e7732c54124231c0b2aa94b0889a91cc1a200b8518493b298892d4124d1a433e44ad35b4d5bc645a15bca4a0222444ee6aaa86a8d69308ce020050aecc2e2a56e44af729874d090c7537958267136695132808891149c31b1c1bc6232bc480a8650313930990d3234c4be522da9c4a3dd463daa2522dd1ca10eaac250650d45422330ea6ed2968980260e6084992a231149564d2f6b58d6986a4ed5312d971856b44249520001d04001914924924924924924422224aaa4444e73090ce66020086ec2a30a604b572d450f69538c73694b34c8f10f92d64987134188889ab9919a944a3a808022c130d8e501cb245c9cad2341395ba9d453b3c2cd31a3164706222270a6666888af440320f048c2035086ac08e90b38ed564ed12b6b256ed584d247751c2888dab99b2aba54312481003411cd38e1c82a41d50a3d34aa2c3399235bcdb960a1c5c8c80622224449466ccd3446ae0200a90936e2442070d94d195366ae8ea470b52f698cf304ac9724188889aaa999a2232cb20080399130e0aab81dc24a1c4b153e5bdc4b553db454a3121456480222224444cad2b104a6a0600c928e342c540d316d2f75906ea8a496f50a6f566f704938320241111423844445732221b6350200367aa49123b04381c5b5972635c69a878ac59865a79167b998006444e094cce8969005d8d464922c4e01cc18b28ada9525611ec9e921972e19ed261845777411934445a68b87753222012063a98107817542609cb95acb364238ba5b6989c13a5264a89c1200000211122224717bb8757869aa5433280b10b2418c386473a9b576a59196ca69453705c2b960c5088ddd8e4e906d500401504ca19cb1d40daa62eea0491a514da62d592e61c95eb2200181132953332ab5401763218249a1b90730638a52a9487687549bb4a556c46732b8604465a58cd09d5a1c86288891200400dd56e684d840c9c909232ce69dae2a5612db231e914a9672704b1a0a684888d19665222d110c05c16d8de8226a209011508716e59cec4a19c4d7072adccd58b2601110000222579573857c57312a64c40320160182b33b9a59b86748275a6984789a5564ca900444000114d1cd1d51de05a9506889806026d5e14a290e54af1ecc25cd8d0aa58d832e285bb1111a4950647a000088641937822492831b7105983353975492a6b0164ac6c7a75a468acb069c1199913313a08ca150a89b30a101805122dc61cb183b4348bbe25acd4294565cd3da2c638ad58e4d0ca8124e6672ac40aa8804628e2311208eeac681694536d4f02a530ce556b87127750d14249244a8a42224444f2903338b8c8e6802006e8cd58b238049137452ea771226f0c8750cb0d6f58476f53c1d8d9b4a9999a4145414a11300b8128a2b9e5c32499045c4563a3b2cd0e54a360cab3a15ad4a0622244446666eaf2aec9148e02008ea84c64364206ed3742f4cb11592a9350d2b916d29907281088939c11193aa53b0aa2380801ac993458d408124b5d53ce2c29c5bb1e244bb2d2125ad4902212ec88936f2a1454666c8c02704a2e46e032b4c86196d9236b1486af96514cb90f3056c9282118889994a30d414422d1398080294abbd9c08c01e35c9b513a422b5c3b4ad155a49a2b4d4a0e862226714ca2732f36a488e02006c4ad71286320649189956ce4e30b2caf571254a892c55282492489154844488891e731d969e8d500400e10dac5706809627289d0e61ad5c6a25e8d1a25add08e2da703545311133386496260100254777a15c180325a9368492ab7619546b78aa8b3325a9880e51cc444cccd561a8b164880401a5c920f244540ca2ad4a95adda52131a1e9ee932109ee648311138782533474c5c4aa924401602c1236801c8a93480bc3479526ba575b268b6a97549b7c96144449ddcd555192a51a4d100600d04ca6dc69d61500af0922d8e55b1e6b0e6e4a9a161db248964b96883a11a82757222cc30500b4a31792c8b70824c1c3a68245b769a7563645139621439425926da20c46aa895e0888d9814010a8c5e632ae0209305b24dd592d71e691e1ad44dd8850e502648654449b6a53822333915027041981a6024528430bbc71ab8569c16a659a7837c957b319412492296621a12222884371136883333015075443c0611892380b82a95764cb79b5ac4bca795a962b4a79e084448e1cc889550dd58611004020d149aac4e0409256d54ea6d2a19f2671daadef189262a484111287834445759854a13550160923326ba188a84502cc7592436ab7957cb963a617497cb94145c49998d5551d2a91e4d100600d048a55869a6150097092e5ce15e2d8e6cea686dde1b0e48910526444898560b98333b560137251a23a014686430c8c75ba3495c82726b97ab1758a274940cc4445111554a9898c9a485c0d020a59dd00d4615243145a8a1f2e62d1a5eae308d685b26a50a711115889446100005b97bc3682259426303110784374c496a25877b5ca0b86ac95a10a94941c4446194d512114951e5a90d9dcd2ca0040090cab245704169ed52de4f1aad8a2721dace5a62acd4a292a0711118a8559344525473a64768374629010023426c815a105a7b54bb876c34936298cb8cac396b7529aba8124e22236d6b45848a48ae70c8ec66e802008f047922b22150f4a5756ec87938c4a74c7192b158c493754414b48b1412a32888c432b991aa00803ad1bdc9c88c013d229a655b4995c323624dd55c133a614c0904448d11254e5a65a8e099dcc04009a54a06864a8121e25d69a1cef16da8c96f2192ccdd712588126458766611453330100478342b2936210985a3587ba4c97b526c951a723c95484123311473562877622197546333010045628ac91241067c3c3826ab9c58a457979b84a9b2b85a9604c70706640c081411a0eadc191488661d4a1d62614410d9c8105518deada92a5ae108187342275511346660100453532b26c5a1098226a87493cb1974a87c436b75a968412492491dddd04510d1960b0598968888a6500400f20c9edd8541095e7246af2194c5aea12a4eeea3255260da907893113332b516529a222346010074654ab271170328c5312c9b4a59886b97a459a68568349425c8c44cc919058d6d1564a20040149e1232a4c500d59521a885edaa4deda6b0a6ea18d5e0a5011143784462200011b3a67ac50853a6290451031b4257299874369a37cbbc04762ac81a8699421a4e44cc9d104459dd95894c040194912e4f045c0da1d2aa0965d96de264eaca16289e9096504923bba58a21a2cd908b14b11112ba00801b2c1945388c8212bcbcd1e32e5435a461d435d4aa35c9ce1502b22221756a0ce001332708649164ef46c24ca20772c18388cb516a4f0eb28c28415180885522234aca822999b44009b9489311d80d5232184c2e4bc3162ba8bddac33e3c124c61308ce889222aa4ce4450740a0052a34396e6b520850387318d766ed156c6ea8e6c4287182491a1a328b1b33ca908893b91111a008059c52d34a0db8313a122bdc49ce32bd2d5cc60c65142d1cd024442662222ec66f04889049528a0c0030466ce28110cf374acf53672aeca55668b371453b0b63d9d3d994c14933482800c2a48ca129b606154339d5d3c18a3ab0a1243db10a1c60f0644666b5022f304eacc80200f42929264c25206f58d178e4b5665098ad630caa9477185c0d5088da04b02400053894299b4ba3b9014d2288100c5d1a343b1aa2e5ccac323589c6091b999a91132430888a4ac1ada3300803a4dbd15988d014b4e1c3e2a322c5bd45d14a62c51db934d06222466528ef12950aa444ce0200772e950ca28d806af249516ca836ce73055912ceb6472041110a19cabb088cb391a1a380805a43ad35190dc81b461e4daa42a4bb53c630e21152d9c80950d11d5a899dc44462520d215c8c040294b0c6e506682a5ef15c9a2cd90f22de1aca60b18ef29270493c13339a41a8888994413b84a00955ad4b190e1dbc053a414d31cab25b55ca2da38ae1460aae86ccc22486b040200f268a6434ca35210ecb178650e952e550698c5368cf82aba1b3308921ba900801ca1aa10d328d484336413da4dabc39541a6414d9b3e1571472d24aec850e0a0096264c2b4f6b1206d371448e2f1284c8ea626c4268f824924922118126b2222a75375853413333460100c7a8326156902347c569a47c5b87c984bc18b694ab949ba5a2084445620d5551d2a251cd100580d28899406e06150833091ea4d95e0dae6dce6b25de596e484000244222a90a8b0084902720f44ac6c6e20a53230b3228a17148516e70874eced750d659240889a3199a2a480b480c132129385389b0a9b005422cb1ac23d4cad43cd21c5b3c10800084c48861cd855d8dac890128c6e5d20804c28916e4944e5e1aa30d9daa255ad719662a48711079333744901550152256426830199873503aa71426894a73b8a467a845b63820544a9c8892521dd19a12a0c80401944cee485dd80915908ea271ed54e9a26066b29250d6e25061135733359b4a92162224760100354a5287137b03282b7a54617989a86bc869c4a4c6a5b99412491d451990910e94e664c4548ce100481c962adb1e58610c26a24f1d6e12c8d96a2df32c58e5daa6812221331111769bc86677834aa45950017293221708897604263ba099675543b645ab8a160664446831640a0001c58e12c9db19ce80a649440f0e29ed1404a5216899d2191b05630581961119c059033000771284a34a5b72b032635102c769c84548539601ba74869b6178c2e9a152652e95ca5c888ccc1400ac5063124d62824984d526ddae1ab1e9f1461d98850e3049228b826422223553111368a333490170691a67c581458230954b3a9657ca948b7c86acb47392ab9a08445620d555191a124d1005c0d04a49ec0562615083091aacdd5a9e2cda69e19672ce28b849544436193265b2acb7050028172174ab3960428ac538ab46b781965378a56621438c04dc5c7247180d8081982560eac8130914661dca2595a18414c9d3269e966d28edc11ae30113434654659425622237701002a19377c51835092ca7649a78b36ba954c6b88132a688c0844464c8dd5915154d2a888d09a680402118a304c56ac0e9f1caada4d162a5ee4e1ed91db0a26d278492a221342bb19b0888ad4a2939a808042b9909ca0e4045359d932bd9ce5944b553e4ba15b4e524c06892caeee22248a46c020084ca6432e833014ecf90c47496a474b316cb31679509081088a9114a342c41b2d3a91c80801acb3a4630c288151c90d1c33a2bdd4325d3dca21cd148008cc86aa910022306898ca7002ee693644556c230ca8118e96ac7258cf72b954530b734720504001894912999a0b8d23a2c3230b662cdd111123d1c80803ad4649b0e211d9315aba4534c5bace3d0cda4ad5e4159c3570a22228c8aa85448e956b2e666510020668e056c2922a70b0d29450eca538d56cf3714f972591473829111193465346533353ba99422224b80172896057a13019280a94678bc584c7b35cba446ba7c38c62a208444514e94dcdd4d65a08892c04008e919e184d068b2e5d6ea10dd2559d66da26ae158a0e484920888a11922213bcc954325b19a9b008064abbb40c98a1cb39d123c5e2c5e3155315ac4ad412e5d4f0822284648884f1044e732a6ce020c6e210ab6253686af384f0d695590d0b46d794f256935241ab130a4caa40890a1cb999a380801342a93cb0e349dc1dad24324bd158b925d5c53a55c1c9003022cd2a7264ccceaaa4ee5002884e27316a0d40af66b2ce56951371874535790748f525244a0003094924924920c80060c10060c20060a80060a100652422224a6a44453068912ccc02008f26ca28a204a6f95452f708d18d6ae75092af3714648f592c0640030608030610030540030508032911154536834684a8066017227832091c56c9700aa5416b643a598ba2433859b44796b8a03040183080182a001828401908889911199ca42c3ac80802b8a135899581b3cb514b42d3a529c2d24b3c24d592e3d44019000c18400c15000c14200c84444c908cce5526585c04018e109e864840e196a8e596a1d6dd18916e2291d6d588e6200c80060c10060a80060a1006422220000ecb0ca6650242f46e8d04a26036e8447013746a8ca1512b08d348f2c072cb10226a903752222c67351106a4445933018835174409136624302c2195b65b97a7bac895acb762bc749e03200183040182a001828401908883aa999dc32a02300992490b1500cab31c0463dbad42ba54b245394d09aa1d4c10999841516888ae51dd005b31294cc048de8c97019d594b0c1ee1e629326a192606d452ea6122ea6700c80060c10060a80060a100642ec042266648c808c02aa64e30500e62cc70156e5308d494b2c952f153689256700145d138891492221bba332ca4599980a81e48cb0438b412181a63e532cdc0ad32dd449655ba99264f08c44452499a8a15149ea668dd0cdd00401095a1e056441a4e4eaedd648d2e991eaf2168b1e0f218a7881115734362555381596795401008764229a13b1036896bc753279a8459684a7a4b5a2b39015ca20525564ccc44591eacd0dcac040091d4b2a0464160eccf25e1a92e89219ae551b29e4e8996700000072755b8422123b873331548a6a957944a60225c5a380b0758921674b18431689169303c719c12492482840184a1111122243446365787b83556094053625791721c450bc6ca3783a284b98bca789a36b1546796030401830801889088891a911139bbba5300802439cab48ba88141a5d3ab44c521ca52b45d349aa13444014200c2400048844611ed9d1a4d9c9416991c0c94c2ca2455060a450e29a5da6a0cdd26e0986ae300a1006122220006650ed0cf6f2e68294aec4aa86201766905072ec0e212cb15244d27500b9451005080309111352333864547175a2010053469297145703a68a38a4765987248192b689c2793a8802840184888800191c13bc4c0cb1a0a5495ab5a30800c1a29c1c93813ad033c4d32b11a82dd144081104954888aaa42052250d1614c05dce858dae52965c901a8a2d73166e632cd9b06a2d0ecb2580a100612440002230ecf0f0d6a64752a48c94624010e2690336a0ed8acf1528a42e092cb002482840184930b12291111ca1c3b3d219a80803298c25d342d011ab4a9e4bd58a3623c8c544dba395cc8014200c24880440020dda5655e6051928a28dced148054410a0640da1d65e698d5a2e81484e100a1006130c0226668eca0ac8f202645082e85611430c6e09352b6f66acae494ad30b27750005080309113523338648777992010053469629a14570396a385476875a241a92a1827538800c444520919a4d155899ecccd2404288ea49c205545600e5b31e92dd0a166da11aa2dd1e08e5044222286694a848ab30f124448020046ecad302b6206e54a70f7590936c92d156f7308d4652422218cb1931a94a543bbaa80802118a944524ba04da93db3c310d5c9e58c52b2d1e34409188889b21999c923bbbcd4ccb422912280802b4163c8bb081c95c51ca2c53922d5b22dd6445d31ae31520422228686b1048ab2d30d2445080200874ed72c2ae20705506b0556c8b2e92f957572ead4652c00888b322b399b3352c41c9ac80a1159a394b8b58c039ae03155c4bd4a629ce545d2b5642c90a82000c4a49248d84522149110dadde9cda588ccd555004009c56705e190de09d6cc528b25af226ae8a5b322d668e926e989864585244437877731112333695010029652a41751437c3bc96ab284c98785b26a68ca9b7ba399c1214a5dca088ccc498c5216665c900401619ceea99e0a4ecdf106e569a0b11685172af2e989b2567067368b222474881917c54a36b45012089503c2689725b64371ac257c46a9813a76a95b4335ba49a10a5d8909c0b332aab1a3b9451a028023d14c8daa9d3e5b5a8b3c2191c2594e541c649309bcd24c0aca328894d52482c666e4802610ca04e76b4f08755851362d8ec42f1389164d2af6b89180888ae15e2d6000049939b3a1a340c41a94a3e0830dd300222c9d13b1ba2cd6195b4cab9025abcd082840144a535a2987322636111164695492246017057b03c8511629a6624bac783548a9948cbaa7b8c4643259e2a608508a119a1454d98cccd1100400a9da5ee4d5588e9906a32df06562a1c866d2a30dc92e5011115bac2350000462469946818743b9938a1061b860972635a324a57542a7b957224350900a4a1984ccce9555984b29ca89225666004c1adc110c99b0cadd6469165e2ee252b069231dc614b2e969046888422264446ae2cb06710b364f292ec0200cb74f282265098d4476b850b4ec72f8d5370b2f744c9194c3bb3aa8a9111c18c53a321aaa22c80902398134bc5391ca1adcc56340db548a365d652c2a49dcc0a90000c4a4920c80040c20040c10040a80040a10045293228eee8868cb44714576c44452e802006d0b6334f6084eb724ed35078a78d575902690c392a58ac748061002060802054002050802218838354346262111465227546010035749c88116042c9a6aa728956b323478a9b9a57c673529603040102a0010284010cb3c4089a22bc90ad4491121a3008031acb93c28c82135a2a5c31d6398c4d4b61651dabc55a14b0150008142008452266681222847518869559643010025743ba68c20257a49b86ab3ca1389479b14357cb63c959419845661dcc4895198c0400a150caa5844826151da1e54e8ee52cf2915321cca9da10a18754827661154333010046573239a6b106832c38295462784b97c451b5729a4684120a1004129248eee8c288694ac474c4aa44453280200730276ef52a084af053570ea26d96c996710d6334591353829ca9a29dda889331111998080248b3be410c30314a598d2452b12bda451cc55a93a4dc6176292222f812a07000172250d48ce78f044886a204002f6cad308a6b9752cb06e06e2b182412b920ce495199bb8a9203004109a2d5c4a9813d3ca32c0a134a9dd630bbb48a1c0dc6018400818200845d5256cd964d9484499888891100401cc59f32606d8249d2906ae196a55e6a2d228f1508ee2500a10041288d4448891111a22a564ddd9004014a5d4d8562300a52d1e8ee0d5aa2e6e986b19ccdca52400c10041207508892c60aa26670d0028e52a2c45894b16c8613058ae330c74f762d2f8ea507080508020992224338716563835554934760200597181a228ca0359c6b746a1964a88374acb7a3351b6921258685175355226211146744443533227010078a934b811905428c23c6b7a895736b6ab79cbca63a842a40a06908895515c5d9164cd90ce004021c595e4a9ce0094ed4f2909ae12a518662ae718df24a50211152227467677196985235801003574689c1751029bca27bca3846839563a98a5463492920d91ac444e8ce65069d4922d955e1d8a1a404016cca61a854d6e324de192b32c69091a4b1c91ea25172dea0 []
private def s2 : State := ⟨[4164,4130,3136,800,225,31],(readVec13 [0x24110c08504241480a2050828212809204841900c406103041500a4050b101810c04520282140894048424111808884422121088,0x1500a1050428114049804882421208902448222110888241820a10486803081820c086022c01440a105042811240910484]),(selectMasks 0x37ef8cc3fffcfa3f0f80 initialPairs)⟩
private def t2 := readTree 247 0x400d484000c44000c4400019492483200043040043080042a00042900042840043200003080003040002a00002900002840030a281001120000022222aeca909998490d24755705221802ee93913206b6d148e86acf70b446cc4eb6686375380888891192aab9bb993030011c234d89292d3ca8b8d49c35e21aa3cd45b524d49b8a455c70182002184002150002148002142002184000182000150000148000142001444444488954ccd111a69cc080125e58ac5308d60e14c55eca9a696da21d92eaa5e1acd1686480c10000a80000a40000a10004282a0004290004284004caccc89109a1b52a223c5189040028bb4314a211a0adbdcd1c35e2bb51ae0d641093cd31bdd64b01500021480021420026605a619261cd5444500508914c8ea4542841816c1a5f20e0f09d9eeb1a2dd0e165ee180a80000a40000a10003290540008520008508009977111224748542445433312030028653cb141239286aa69bac61585798cb4b57a9c937468a99602a0004290004284004cc50a4b29cb1a2088a80a911a193d5d2020830598363d2c49c3b534392d8dcbadcb443015000214800214200264999655ea610d444900800514c4e1d96945e65adda90a2f0e4e1e920ad92ade45a9218482900002840008a482900042840048a48444448891d5ae96251ca0cce00c01ea54ed86448de2af3072e8d0a951ed959e7124951a0a32da6806666455144787895710133b432226769a50406b741ba8598c47a2c19aa5217859ba88a0444464d0d9195124da00c8259d48ae0540de42b284d91e2d6698a128e15e1ad11f2c6280c10010c2001226ccac6eae6a6888444d3300400a6343156c44f2768ce8852f4b1966af430d303748c2789200520008508009111100004387635b7456580212a479c621a13b06427090389a748a656598a33b798505c4390029000428400488a983b9a244454b84ddaa980b3129914c02d53da284423598bce158a550a61be434b9622c80148002142002444440000d0e1d0d95da618084a90e6dc86c4e8250942418d162a1e9159da6295b06016e0e400a40000a1000228c444510ce5551212de48998d40481ca61a05850124c8295aaf15e49e28ee8de1aad6311d64e580a40010a1001228e8e2a4ec22248b00206a48c65214831480d170e552a6e4cb52ceb4372ed12770005200005080011482900042840048800001c3c3b4111091cb32a1d58d48e123013a02b2462c3e1d48c29bb448ad953ca84d39480148002142002459908966a4445e150054d9d18ca281844801a650c6de9ce562e2914d09e09e62a000a40010a10012290902a4cc22248b00206ae8c6520c834e80d4d0654eb304b72e37274f245726b002482840004a49050800894924a044458911e208d4ac8898e80401d9170644a1321699e514ad0de18dda168de6ea56cf0ae32658a55356b68aa87344442521170302985456a2c7b96387619a0789a35081b47366031488088888cd0d1e9520d1981842165c45d8a00d9c2268919d625728d0ee69e6d2944e254a280000022225456744515919a3583317204028967870b5631a786ba28164457ab6632b48a018644c910cd9e68e0440554e920a1c84c104c1af015ae89e51e72a5a1d4ade99ab1262800000211122276124694578948aa85633b9060152913c948576b72a1643a754c7b83150bc920320004304004308004c8888891112a2ba323d3499848032ba145e0a891ab1c5b9d624db434a3c655cc55e3a1892c801420022444400014d21cd1e451db08245a96df20a244cc255a9641906cca14a9d2a08cdec9191ac16480a100112cc266886b32e8eec5448a860200d14a4566cee8512d326b8962f516304f56a3950a6950b32405080089111000024287842b8258630916a4857731b19a054b9c9072854a63843a72a3656c122570c921238e04152224191c0c04bc999d53a80b2ab1215a03c654a1a81d0c32bdb5ce138dc4e158b3bce51cf0142002245c00016331d70444666d90e2899e49902451404a531a19cd6ad4c1ce8a14e1d46481a280a1000128444455266ed400000d22264c8d9298ad49e2904180661a6e4e89720de314cb29dd4d2e80ade2601111227753582436a657764502004394396171352a78a572ab132b88649ba9c6b58849c19002840004a4862224b104cc46445922c89060a006946f6ea242b50290c92586d74f2af751399348ce4f6d12c050800899359147751115543801624654328ab31015060702638b4cac8a95b72b9733a742821555c5cdd099844550d9dde404014d188a8a1466d61ac9d86e0d328e5a521d26b21e628e380a10001273322ac96a44a4aab6290666f8402016ec851352a6f870f6462b6508d5950f638d482ec654c93342492492490d1104444888d619dd5d924d8c1c805a21ec11e8649a4322b0d216a6d4aacda8d5ee672d49a07270036aa42224486734811101554637219ba4021406270586397ba679a8bcb8359b129a788c0d6888dddcccd1104459a55c0401609084dc86dd8e12a512d465a7294e32da56a1ef25aa0a4840000042224448d268cb6af126f42f70460a1322a502c5309674ecb148ac96758ed884a30124192aa98889193bc2900801a3ba330d2bc8a9a465415b251cc5b13d414b48921cd4101900021840024445ccca1104899e2490ccc10021d4466d8ca90caa1aed19661ca9dab225726eb12471d6e381123333478689781222415a70200468a653a18932715c8acb547169475ba75b4926b919b36940c8c44465d895f280002c9e550e104aa5ad90e9441ed042625d4b298a30d6e0dd708142865a5079b8c91647a15552222973330500281a334cb55c28ab2a3a79146b898674b17a649566214394122555211122233336713897a73a270100684b47b951a1823853c59ac6ba2697867a4b984c9245b69c22406055691044094d2096405d994d0c89c2c6c4d5012628a5b215a8af2da0e25e5e932304267663b592314231445370100432865a6c48b62b49c713b785937a5b2195a81a589ac8c123357422536411518221633c11449302a03459bb70728234190149ac8675b9ac659cb67c56818b479e0a905551222254c488ce51809c05198c4dc2b21490c21ada4855e9d2f26e8f161d6e126304ea422c6530b428aec8844026086b28d720f902e48184d350a797076ca32cf556e90551406400089a14775a433431a016073228529601487b43035a8216b965a4b957894273978121111153394a7434449622598a5062035887b161405a9209c528c3a4a97c2b38a6b7675c42b819820445aedd10c9555e09b2e5201400b0cc596ac5671dca13224ddae8a60e5e11a9259884d2401111a468bcb000067a821725348568729929310b36635b157246aab054725a99478a0c6190104446cc9d8d50c88aab171dcd0d40402119a705c48a28ad299d6f0d21e4e572115a2a965ce6196704924924924888a484444ccd625199a11c951018012165870985cd1e2ce8d72adc624e92e496e9dd61a68928727011111424455726882370800537668ab18415395b74ab924325436a6728a997a2139658a0444440000cc9d959d9492d5650ea8a1c12405804d66a2660995cf0ad59e92e0ad21cc562da501333315451117492243679970500674812ba3253198cb2a7a564b96a845c6a887492a1687b940000008444889dad2de2595a116a6cf0d0482c4094620e1d0e585a69f0a5a9cd9d29414a6e48a72333376817441255121666040051945b36243562896869a2318a7b2798abc41b9a72573b940dde2d7190eab21492648adac140210c465ede3258a1aaacea5e12d892454dc856990d8850e506463111339481397898772650100329425a8611837bc596ac58b24372ab89ba457b64624ac94124a265c88894d850d0d544445111824021aa4b0865485522d2986b1d0d9e14e329ede6cda8ede966021110493222894860a34440157753632ac016412470bc8b5aba869a876359b38a465928c0c598d548ccd114519a5600401508489ee59158d5d3121e9ae860dea2e4a69e2da4eea2893066355884510581743530172253462a609a68540c83bc79154a7b49ba31b96897b828c244109155a214414e51088c069d64c4cae826125501a09b1e695b2dc8c5daf1ae08ed22304919d90544d1249484548ce8889220c0400ed62b1a5844d0a1f262d30d5ca6d971e5aa2d6a5ca9eda7827544755888a432223971502603971516803442530a8c9a2467b19aa6b5798c6141b988c2ae11519a9c560aaa88918c14009cc4866f2dd298a1b1294dee5da6062550ce5e18850e3048da70c446ccd090a2149ad0888cd405c1a126d469a058c82290ef055e89e716dd72da6a51ca2916704860852ab687220c2688ee02b04c70e4f60d52ca8178f6a6c8534b06304f2278c9596f142aa4092251cac1b00b02993b993582c91a285652141b8c325c0bc8db23d14bd06ec88acc772aa52f4448d00a00f463031934a94c51768778f34ec538330e426a8c4287180333353abcc4218998c2a3bbc244e00a9129a10e3b1985b04b43cdc2d6509625e55a3c64d5b24d5cf0924c399953082f266666ab2e444c0a01162e4495874b14ce76432b694f136c92f028cac82c62492c088922c1224240acbc80b1ab23995900a00b02dd4c31a95945cd3a651bdcc1cd3ac21273270d6e640222ea6710a802c96ca244151210f6740f192c86569524af8954ca64b7931c088882ccb5b800051c43519922c16339349a28803cc2220d29dbb5d092995d3c4b9865b4c80222395116f4000086ef28c84a7042964d330c20a30eaeea7294d6c8730546572c15496e120249255773098598a69611117a7444c8352014256325cb07117046ccb0ac9b3768b29a8b238936ab745a3a004459550dea55dc2050d59804c929490b2405d4581ec19d610eeb262612cca2e98ee9a6304a2211c44e92494aa5c8d48891100580dd6256d862856881e50f2e884dd670dad2dea589a2d2504309355868510617435301722734862b80499654083ac7965ba1a54318a6957ba2842644459c02d540009c468d58c991e2a2242544188c055262ac9eeb09d1195e8a05210269924122278441115685573364301a058697bc209118254083bc68a7ab52467b3c39c745a8398104445898a5d15554a5f2cd10cc042a08dd280585721410df0a6ae1a2de6ce118a6df10d89650111118aa6cb00000396255323847a43987652151093a94805623b583b79872c6b7a92a5860941249249211111223777953a69228443504008965a41c122478acb97a643825937cb3586ba6b5928c719400c60d08912da1aa5cc0555d8c60a62ce88101b2d299d649b05d26064deb111eca61011111200222769bb395447938a486a603251b01290bc9845778a5426473a55738046278c01dd64a0c88a9420450d1100599e0c54ae89c624901f32ae164c52e95e8da670e1916ea303219235533344551476570100542182ab728563764c479a86bb31978c9ba6c4938ab28a1045889961265e40611599c04ce94e50ac8064a181f01b29e1062ad65eb12df2d52ad9630311245223a7455369434220100647176b891559238aa234756996843b71b88ab93672a8c16932f1a5ac61d89d888ccc14009e0604d32a72a48ee0da1525edca4505916e9d5884d23048cc364a706e4a467155244489280200ceb097432c774648ce98d3456f930b343162b0e52ea72c1121a4c39ba2bc899b4a810024b13408c19225c9bbe53289cba8c42b0d5a92b54c4219999103376666488854c4450eccec080030af22874a91564c6733162b4ce854d22eaeb14c426b3424111182629745555a876a344301008237b9ab6158157437c28ab969a7264c38b32964b923921111066555c044509591e1c04cc94de188219046a41d668a32dad262325d96e90ae9620 []
private def s1 : State := ⟨[4130,3136,800,225,31],(readVec13 [0xc806203081820a80520288142c406043011804a4050428114049404902421208902460228111088444121210888424142091044,0x448222110888241820a10486803081820c086022c01440a10504281124091048424110c08504241480a205082821280920488242,0x1500a1050428114049804882421208902]),(selectMasks 0x37efccc3fffdfe3f0f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[3136,800,225,31],(readVec13 [0xc02600a901420a0850228094029404902421208902480a30114088844222091028484222109082828412208904281840a2049022,0x2881420a08502248122090848221810a08484221480a2050828212809204882420c806203081820a80520288142c406083021808,0x5402841410a045012601220908482240912088844222090608284122088d006103041810c04580]),(selectMasks 0x37efcdc3fffdfe7f8f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h16 : Valid 7 0 s16 := checked (dict := table) (targets := []) dictProof t16 s16 (by decide +kernel) (knownNil 7 0)
  have h15 : Valid 7 0 s15 := checked (dict := table) (targets := [s16]) dictProof t15 s15 (by decide +kernel) (knownCons h16 (knownNil 7 0))
  clear h16
  have h14 : Valid 7 0 s14 := checked (dict := table) (targets := [s15]) dictProof t14 s14 (by decide +kernel) (knownCons h15 (knownNil 7 0))
  clear h15
  have h13 : Valid 7 0 s13 := checked (dict := table) (targets := []) dictProof t13 s13 (by decide +kernel) (knownNil 7 0)
  have h12 : Valid 7 0 s12 := checked (dict := table) (targets := [s13]) dictProof t12 s12 (by decide +kernel) (knownCons h13 (knownNil 7 0))
  clear h13
  have h11 : Valid 7 0 s11 := checked (dict := table) (targets := [s12,s14]) dictProof t11 s11 (by decide +kernel) (knownCons h12 (knownCons h14 (knownNil 7 0)))
  clear h12 h14
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 7 0)
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := [s10]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownNil 7 0))
  clear h10
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := []) dictProof t8 s8 (by decide +kernel) (knownNil 7 0)
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 7 0))
  clear h8
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := [s7,s9]) dictProof t6 s6 (by decide +kernel) (knownCons h7 (knownCons h9 (knownNil 7 0)))
  clear h7 h9
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := []) dictProof t5 s5 (by decide +kernel) (knownNil 7 0)
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := [s5,s6]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownCons h6 (knownNil 7 0)))
  clear h5 h6
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil 7 0)
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s4]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h4 (knownNil 7 0)))
  clear h2 h4
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s11]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h11 (knownNil 7 0)))
  clear h1 h11
  exact h0
end SupportCertW13_H222b1

open SupportCertW13_H222b1 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222b1 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222b1.solveLeaf _ initialCheck_H222b1 SupportCertW13_H222b1.v0 L hsize hlin hL3 hhas
