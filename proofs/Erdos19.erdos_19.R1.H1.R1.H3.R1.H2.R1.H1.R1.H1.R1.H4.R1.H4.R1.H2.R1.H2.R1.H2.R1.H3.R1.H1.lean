import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1` (`n = 13`, 1x5+1x4+3hit4+share5+no0).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222c1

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

end E19MaskW13_H222c1

namespace SupportCertW13_H222c1
open E19MaskW13_H222c1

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 800 then 38 else if m == 3104 then 37 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 800 || a == 3104 || decide (rank a < rank 3104)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 800) (hne : a ≠ 3104) :
    rank a < rank 3104 := by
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
  (s.fixed == [3104, 800, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 3104) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 800 || a == 3104 ||
        (a &&& 255) == 0 || (a &&& 1) != 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 800 a) || !(compatible 3104 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 800 p) || !(compatible 3104 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ v : Fin 13, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ Disjoint t₂ b₁ ∧ v ∈ b₂ ∧ v ∈ t₁ ∧ v ∈ t₂ ∧ (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → (s ∩ b₂).Nonempty) ∧ (∀ s ∈ L, s.card = 3 → Disjoint s (b₁ ∩ b₂)) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, v, hb₁5, hb₂4, ht₁3, ht₂3, ht12ne, hb12, hdt1, hdt2, hv2, hvt1, hvt2, hall_hit2, hno0, hother3⟩ := hhas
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
  have ht1b2_eq : t₁ ∩ b₂ = {v} := inter_eq_singleton (mem_inter.mpr ⟨hvt1, hv2⟩) (lin t₁ ht₁L b₂ hb₂L (fun h => by rw [h] at ht₁3; omega))
  have ht2b2_eq : t₂ ∩ b₂ = {v} := inter_eq_singleton (mem_inter.mpr ⟨hvt2, hv2⟩) (lin t₂ ht₂L b₂ hb₂L (fun h => by rw [h] at ht₂3; omega))
  have ht12_eq : t₁ ∩ t₂ = {v} := inter_eq_singleton (mem_inter.mpr ⟨hvt1, hvt2⟩) (lin t₁ ht₁L t₂ ht₂L ht12ne)
  have huv : u ≠ v := fun h => disjoint_left.mp hdt1 (h ▸ hvt1) hu1
  let partOf : Fin 13 → Fin 7 := fun x =>
    if x = u then 0 else if x ∈ b₁ then 1 else if x = v then 2 else if x ∈ b₂ then 3 else
    if x ∈ t₁ then 4 else if x ∈ t₂ then 5 else 6
  let S : Fin 7 → Block := fun i => univ.filter fun x => partOf x = i
  let T : Fin 7 → Block := fun i => match i.val with
    | 0 => {⟨0, by decide⟩}
    | 1 => univ.filter (fun j : Fin 13 => 1 ≤ j.val ∧ j.val < 5)
    | 2 => {⟨5, by decide⟩}
    | 3 => univ.filter (fun j : Fin 13 => 6 ≤ j.val ∧ j.val < 8)
    | 4 => univ.filter (fun j : Fin 13 => 8 ≤ j.val ∧ j.val < 10)
    | 5 => univ.filter (fun j : Fin 13 => 10 ≤ j.val ∧ j.val < 12)
    | _ => {⟨12, by decide⟩}
  have hS_pw : ((univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint S := fun i _ j _ hne =>
    disjoint_left.mpr fun x h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hT_pw : ((univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint T := by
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
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun hx => disjoint_left.mp hdt1 (hx ▸ hvt1) h1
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
  have hS4 : S 4 = t₁.erase v := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt1 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt1 hx h1
      · rw [if_neg h1]; by_cases h2 : x = v; · simp [h2]
        · rw [if_neg h2]; by_cases h3 : x ∈ b₂
          · simp only [if_pos h3, Fin.reduceEq, false_iff]; rintro ⟨hxv, hxt1⟩; exact hxv (mem_singleton.mp (ht1b2_eq ▸ mem_inter.mpr ⟨hxt1, h3⟩))
          · rw [if_neg h3]; by_cases h4 : x ∈ t₁; · simp [h2, h4]
            · rw [if_neg h4]; simp only [h4, and_false, iff_false]; (repeat (apply hne_if; rotate_left)) <;> decide
  have hS5 : S 5 = t₂.erase v := by
    ext x; simp only [S, partOf, mem_filter, mem_univ, true_and, mem_erase]
    by_cases h0 : x = u; · simp only [if_pos h0, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt2 hx (h0 ▸ hu1)
    · rw [if_neg h0]; by_cases h1 : x ∈ b₁; · simp only [if_pos h1, Fin.reduceEq, false_iff]; exact fun ⟨_, hx⟩ => disjoint_left.mp hdt2 hx h1
      · rw [if_neg h1]; by_cases h2 : x = v; · simp [h2]
        · rw [if_neg h2]; by_cases h3 : x ∈ b₂
          · simp only [if_pos h3, Fin.reduceEq, false_iff]; rintro ⟨hxv, hxt2⟩; exact hxv (mem_singleton.mp (ht2b2_eq ▸ mem_inter.mpr ⟨hxt2, h3⟩))
          · rw [if_neg h3]; by_cases h4 : x ∈ t₁
            · simp only [if_pos h4, Fin.reduceEq, false_iff]; rintro ⟨hxv, hxt2⟩; exact hxv (mem_singleton.mp (ht12_eq ▸ mem_inter.mpr ⟨h4, hxt2⟩))
            · rw [if_neg h4]; by_cases h5 : x ∈ t₂ <;> simp [h2, h5]
  have hc0 : (S 0).card = 1 := by rw [hS0, card_singleton]
  have hc1 : (S 1).card = 4 := by rw [hS1, card_erase_of_mem hu1, hb₁5]
  have hc2 : (S 2).card = 1 := by rw [hS2, card_singleton]
  have hc3 : (S 3).card = 2 := by rw [hS3, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv2⟩), card_erase_of_mem hu2, hb₂4]
  have hc4 : (S 4).card = 2 := by rw [hS4, card_erase_of_mem hvt1, ht₁3]
  have hc5 : (S 5).card = 2 := by rw [hS5, card_erase_of_mem hvt2, ht₂3]
  have hc6 : (S 6).card = 1 := by
    have hsum : ∑ i : Fin 7, (S i).card = 13 := by rw [← card_biUnion hS_pw, hS_cov, card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_seven] at hsum; omega
  have hcard : ∀ i : Fin 7, (S i).card = (T i).card := by
    intro i; fin_cases i
    · exact hc0.trans (by decide)
    · exact hc1.trans (by decide)
    · exact hc2.trans (by decide)
    · exact hc3.trans (by decide)
    · exact hc4.trans (by decide)
    · exact hc5.trans (by decide)
    · exact hc6.trans (by decide)
  obtain ⟨g, hg⟩ := perm_of_parts S T hS_pw hT_pw hS_cov hcard
  have hb1_S : b₁ = S 0 ∪ S 1 := by
    rw [hS0, hS1]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = u; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hu1; exact h⟩
  have hb2_S : b₂ = S 0 ∪ S 2 ∪ S 3 := by
    rw [hS0, hS2, hS3]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · intro h; by_cases h0 : x = u; exact Or.inl (Or.inl h0); by_cases h2 : x = v; exact Or.inl (Or.inr h2); exact Or.inr ⟨h2, h0, h⟩
    · rintro ((rfl | rfl) | ⟨_, _, h⟩); exact hu2; exact hv2; exact h
  have mk_v : ∀ (X : Block) (i : Fin 7), v ∈ X → S i = X.erase v → X = S 2 ∪ S i := fun X i hvX hSi => by
    rw [hS2, hSi]; ext x; simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun h => by by_cases hx : x = v; exact Or.inl hx; exact Or.inr ⟨hx, h⟩, by rintro (rfl | ⟨_, h⟩); exact hvX; exact h⟩
  have hf0 : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, hg 0, hg 1]; decide
  have hf1 : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, hg 0, hg 2, hg 3]; decide
  have hf2 : label g t₁ = 800 := by change encode (t₁.map g.toEmbedding) = 800; rw [mk_v t₁ 4 hvt1 hS4, map_union, hg 2, hg 4]; decide
  have hf3 : label g t₂ = 3104 := by change encode (t₂.map g.toEmbedding) = 3104; rw [mk_v t₂ 5 hvt2 hS5, map_union, hg 2, hg 5]; decide
  have h0_in : rank 31 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 800 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t₁, mem_filter.mpr ⟨ht₁L, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 3104 ∈ (J.image (label g)).image rank :=
    mem_image.mpr ⟨3104, mem_image.mpr ⟨t₂, mem_filter.mpr ⟨ht₂L, by omega⟩, hf3⟩, rfl⟩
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
  have hm3 : 3104 ∈ big := by
    have hr : rank 3104 ∈ big.image rank := by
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
          by_cases h3 : a = 3104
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
          by_cases h3 : a = 3104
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
            have hc3 : compatible 3104 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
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
    have hc3 : compatible 3104 (label e A) = true := M.bs _ hm3 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 3104 (encode (A.map e.toEmbedding)) = true at hc3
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

end SupportCertW13_H222c1

namespace SupportCertW13_H222c1
open SupportCertW13_H222c1.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xc98ba76542310c98ba76542310cab8967542310cab8967542310cab9867543210cab9867543210cba9867543210cba9867543210cba8976542310cba8976542310cba9876542310cba9876542310cab8976543210cab8976543210c98ba76534210c98ba76534210cab9876543210cab9876543210cba8976534210cba8976534210cba9876534210cba9876534210c98ba67542310c98ba67542310cba8967542310cba8967542310c98ba76543210c98ba76543210cba8976543210cba8976543210cba9867542310cba9867542310,0xc98ba76543120c98ba76543120cba8976534120cba8976534120cba8967543120cba8967543120c98ba76521430c98ba76521430cba8976543120cba8976543120cab9876534210cab9876534210c98ba76532410c98ba76524310cba8976532410cba8976524310c98ba67543120c98ba67543120cba8967534120cba8967534120cba9867543120cba9867543120cba9876543120cba9876543120cba8967543210cba8967543210c98ba67543210c98ba67543210cba9867534210cba9867534210]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s18 : State := ⟨[4354,3104,800,225,31],(readVec13 [0x22811208884421480a2050828212809204882420c806203081500a40513101840c086023009480a2050428114049404902421208,0x5082821408a024c02501220908482224111088444121410908444211a00c806103041810c045802a01440a105042481220908482,0x1500a40]),(selectMasks 0x376ffd03fffdfe3b8f80 initialPairs)⟩
private def t18 := readTree 568 0x24100164080008a92000012a8100168080008ac20000a20007c04005c02000a02007a200006282a00002880002900002900142880294a425000024400024800024200024800a244014c5222800022200022400022100022400522200a628a10014a080008a2a000012918200298100011484800a44800e44400e44200e640000a5480000c8001d410015408000c0801cc0401d280000a8001d210015208000a0801d0a0001088001090001084003cc22200722100722a0800a60800e60400e60200e58000e54000e90800a50800e50400e88800a48800e48400e48200e84800a44800fe4004d049d506418225c2168d9e8926096610dda0c5d8a968d950a49961c83010072c00072a0007484005284007282007444005244007242007241007424005224007222007221007e2aaaa024022eb0a86074d250f214d508e4726254ce912d094b28f0c684c6af0250000150003a42002a41000141003a14000211000212000210800212002912003911003910803e9333330150211a8369546709a20836782495ab97a124648597a6258747234a7a08c44469a5c8888e4cd9d9180541094705aa08ec2cc0a9a1ee531e560d3299ed216a6269d6cd2a7278321111a269333322224444a01704551c14a23b606280337698b5caa96587bc97b8a487a9568429c9e08840004a244005128aaaaa8cc6c88892746746a3002e04436ca6cb28d009418b12e43579873504f75032e6f9370c64975442a0888aa1442aa9223b500c819932d8e40a2863a5014123d4b1d49bab4d133a3c354de1cc5ca089100149080288a28400528200a22918200298100511421111427674644222301503982b1c71c4730720aa5a698bc346a7958b695ab83c58269346c9611a088ba3ab999c2200901bb30d0bda1d0492482cd2c315e5a93c354c48daa45ab391ad46048401a259059d0520054090c95a19eb2082ce82451e5a94a8548e591e55a6cdd0e5e1e8a41111436638973499780150852513196ca06420943cba678a83795b229b874a37cb47246b94154d554889c44465ed1080c4118d9e150806e706c2a5660edf18de49a128929a1e1e8ae859650450800a2489c888ccccd599ea12410411444eca0ca98266981d9e9216ca13255c6d629f1ace24a5d5a4834146635a933354510120127673a6ccb308659049a41b6875872a929b438b845829578a04840004a14400512911200289498444e210d58d952910d25ab30880541c88645230189e72d820d5f2ae5950e2e9e59d4612a2f0c926e8a9848745333187b66651944401022239634a34c0657608818b5729ab781a95c5164b79ac34acb99614d5511090444dddd154942440c9a2a55117041c5ac098dee4a2af2588ea1ece29a6b112861a5812221545311114745b777ccc93ca860069285721c49b921a4350b867836a4432a087b06a55617b9c04ccc4888844459611ad1cd1964f299c0314e48c86e246691d929422e15ade90291431a09d6dc422784844a9d69c899589621062994c0580d0e2dc72a30a8018ed15ca12e7196449c4db25656d1e091ea67022100013328aab46ee594a8ed502c02664164f38b22f691832c550e6968d06150ca90ac144a06851c089a9992222ad4b08bc00a0419139d8a98aa4802e5145d33ce3525bc494532b3d1a4e33c7085100145080288a22400522200a22912200292100511450800a5040144504448c8891110ccce9da50054049ec04c929261a4e00a1b29ed65a9e6d72165b21eae170cd4aea70411143624244333686017012584016a34a50637c9a628975b72ba8945b798a293b62593b9021e20c8884ee59106955405018cab022495cd4212e891c6e29a46cea59f171864e5d14d509e50450800a504014452aa50cccd111ddc5a24054048db2e9ce6101c1d28ca2c597264558ae3164a2f1a9510a8e24831113864333648480150126257a1b9b390083c386a4b27924987a564a6597746257a88122440051282228666688884470f2ae02402acd722673084148406f590ad3752ed6b18af517314ec4a96d2c491128aaacc18899812012a3bd010ac0cb54884351e3a45a344d19c53609b5baa4bdc40acaa40c54c526702f20268a846216b54ef210c6052d0496b490c334f678e28d6f0eb37183c322c5b333d48899999cac11100903aa0b498d9935002162a3cd2dc65c2e4bd254b8b414619e23550083100144a424800a252428800a2522240051292244005128a100144a232242981664633355555501604252125a7c630903698981ab74ca198cb74348ca77ab8c96b4739c10c4ccc61111088955960048158da6cd68131c9010c5ea5a2c62d9d6689c66a26a1eda149d250324434916636222555550160347a21459c640b026947198ca3b95a8b367ac2881b7a95b3729411444451a1110ccd5d9a404c14889005ac4d282ce96299ca562da2dd265cf216a26dc9e6e2a5033533a2225449b864667507103416293627b48059a04153486ca8bc75a19a7b28ba925c1826961554556186210ccd2521d404c2488ad951a8e1c1cd8152865f2ca854ada5c523259ee1224e92582222229591111564333464440310787316239a814b04602958a67bc5a8364b795a68c95aba427b9c1224400512e0262244c46ee88cd2c0e2028aa650842cd52e178c8017274f0b946330ae5970a93914675793301a0888b4c99dc23da8090239938d0e4c2983024cb42bd215c531ab92b5c25c3a9922dc50110d106e8666442f28024a34c521506f8e60c6490d94328b6ad6e913482a772a85516b183a3ba90aaa9332888bbb9b5ca400b021951038dbca986322bb14a545e18e452dcb4251dcd412c51cd0091120028911112332225472485c7c405936a40703b193c9261c92a165407a8b5408ab6728b47538b0761c59a1051084c4885b0ed2ce5e69d5801a114d10a60a68d45ca80daa1d946dc81842a14562c2305325111324324098875906a24810395018b49a79a85324076ba26735b417c28b6346b158e198d891c8c91549c46225595c8805418d04e985e1c94314826d1f0668d0ea25af2252e9eae60a326a80337651134558685112ba2462573880190432290711b75280cb78685a7c945ca643b964a263c9ab3acb8a6113229b2199bb21088d3d24223a910084a9181d288d31a15c5824b3c62d5da2bcc633c35cd3de11564c5212c08a44466220d0a8ad0024e2e8752102b8c4a0476712d88f576d0f4938824b950cf66b3202484a0000490000484000c99b99acc08b3311111122d588b82081abe34191200db4b0815cabe451a5cd42ba54e32c24bd0d1db50024800024200045dddd622251a185e58a14042e890c409d15ce0a9c1618a471166318928ed64c66d1a5a94e4012100012e2224aaa926688e644f06e020c6c8402a29150a4f580524f16c94d6a787357138d50e9572b28144ba11122a088baaabd32008343198e2e0d9012a105b9a3c534e22d4c14b9d45d4ba31c5aca180800b40800f40400e6520a40050a200a2283100143080288a424800a24401445214400514200a22912200292100511450800a504014452460800a604014452484800a844014449044449da5c888804c109646dc6ca4291828d9721e92259ed0d5a1294e6e8e195dce172383555311333017023261561983405405792a46b848a9627b95b873718964a472b801d31a5159220d8c6808ef2660a0dee32191e814491588425c5895e90140514104a082111162466498a292201a083559161ca0207264735b8979b432a848ab9753796345a327b90123411136667333344012043659161635a040972a985b7ca9c782b517b42882b7568245a8c115551a111004c0918869629916002d4d865ca2ae49c68d9e4d1cc65a20dc95f04114687444013014225018b945608c62637a859b965273a379a658a34837957c1242400542200a229222002a2100511555514444401201237054a637908a949a87623bb9187a63319658b76b75526438011c51c404c08d4962619a03130285d2e4c9504a95da1c5a951921e4dcadd08854b7a936034012698bcb8731352a75621941a258047897465217550421780d54c44ccc04814c49814620d24129d26a1c9aca2691ed85da54dda12509d9e8a6aa99594442601405329a98342b7427c678351ab8675193873160b589504317e04444458a509514991988d01d40d61e8666541ac05099eace6eb09ce1090f2daa21d2a498ea06602311112a5722223333444901804266c14a825033603958abc76a7b5968c597a4b8a97b5743bc9811420028938111137747333848665501902345a1571b37080b649c65a2bc42b86a79a265367c8947284a960904444a96088911121405c0c8d9b056a08111811d6e258eaa4dd61626dc9eae61a4d2b238450800a50401444cd4ccc8888859d6aa911810411d640c88edea6ac1a965e058d72e1d8645319626ef208a065a5823111123772223333540180426959177320b360a89b56a4c68c459abb6a754ab72743ca8e121159aaaa8bbd345c9aa2224c010813b6012aa2bd1d20418cbc5e35b1e4c0d0c139cd8d649a4dc34f0f2b46868c6ae8ee270f202402a85014cd2f94f60693630c4b4b86f0d24356717128c498b20224400524200a228a10014a080288cab499111199c35dac0800a389905ce153184583920b2dbc4cb43aa55be0d32a424a9ad11cca0822268c466684890c02e0264b002d4c6988a124d512af685370f4b4f30c52f06ea4771408889aaaa99393bc9a384900c23358aaba9838539564a435c91c5d232454d9c91a9a0bb47090a2002894895a252464888911116462219cc05c0c8dedb262890150186dd6b18d46a6cdf129b2d70619660ee8a80b9ba3434635a7471c4870120135280b4697c607a46951842a25a3786991b7ab89c3a26759028628d0d18e15d1d961e4048048d242ada6f1c1e95069a256ce315da69d46c92e58d88d16403312222111587429036472937a5b050831266179942754b0a68483a10348bc57260a4165a894044c8888cd15551ad1a5d94054060c9e468a40d6d40b25229ed929ae25f1905e2a0d90d89f250428800a28401445224400524200a22622248444666688894f0b4ec0320264e0284b476c09050d4b72f8d4f7912ab390cf5713888a587381c1c4a48cb9aa222ba880b0399135424dde042010bad9531c1538b2cad09bdac2525b4d4708222844448890f2d1466602a02864643646e81140d912ceb754eb136d9134f8cb6a8acf35240b19919cb4aaad20908ba28128233c380c98dca82cc1dd613c24b21455b955ba341e08a41b4a0921240051290a200289444444e888c2ec73486c88ab220a20506b2488b792156082c70f59756ed0272d34af0f790267054d3c0888889292ca919ba91983a043325c8d398541858d2dbc9433b42d4a5a44952e3491209e4810222ccc8af0506cc430a0320e8646a2cc4131016d6e74a93938e2a7053749748a64556e92030889112a31b343bc32b00a83a19500b90c5cb5031bc252cda9b5ca451654aa49dc4c11a48062220ac666a8e08ad22f0c9402e4864516200327155004b492ed0ad9568c8b366ed8b36f370730241115873335555ab896ab844010247230915a163045b3b8a6972cc7b269a819c4b87c69264c398199ddd52e0e0c4550040a00d4a85adc5c1b110ee10966960e690ad85e0e594a69d61000005431114385794c2c6389521a8b762a0552413b905347268a9c389a67b684c1370a40613998106200289484900144a6011117753333c5a447750b6488842601324328a17719306cb002cb89a65c569a24bb49c5aac5b7659ab8aa15156220cce5a844589d51804c04d09c1462e4d83209a49296ded9ea50b20aade6a1d12e5965041114a84424563388671362937701502432701881b4670b89576a8c253b9a7695a2469b5a33ca9b9e0c644d1ccccd96161d945526488804088e12ac61f00e4981e116adda59466932d2df2972ad962da67840000004ed85764288974d02442c6946d2eaa608816f456d0856312ac34f30552b0c230b94e118e33c355d42b32dca23b1661b82102098c1852434364bce2d9b948bcd2931243da8ad1b118ac6083100143080282880342900142880294a428800a28401424401a24201a24800a244014c4888499995ece5b2450ccca249805c0550c918d82ea026deb26115ee69172194861cd32d6a4ca1eea8012100d130892ca30b4a2224448ac8a6602e660e4c0324a6197170f4d2998ad314f6a2996d5370c48519530088cd55923da92b2444e4cc1200b99029d0a8448344c39261c5b5a6129b49bd35a6160ba233ce4d0a46aa928ec82222ccd54e648890716a0210f204ca22d498d0868a5738f0e472b7996f507972744558e74c6100064a000b602002c8200b21483100142900302880302900150a48910014890030884030890014310058308058510014490030488030484030490016ca284005128a800304a460800a252500061a000b24200298200b18080b222002a120062110062108062120028a200b0a080b0a100b190006714661660130132567528460979480a4a197325978165a2ba825789b734635247c1210014c10058c0405911001449005848405848805909001451005850405850805acaa8aab98090092352d5a3984c1849c0cb13a38cc2b154bc531a3b44da931a3d060202c85001884801884401884201829002c28802c28202c28402d2511111555404804866114dda825a25c12ea19cca4de0ae865acd4dd6299498d1f844400542400c42200c42100c42400514401614101614201682aa2aa88888024024714a8acf12126e108e32d5646722ec55150e6d2d56aa4c87001c08889ba39999c243151100a8424ab893d1b201c0134e55a92623cb5d45314adb2de3cc91e54c064222264cc66664444ccac0300e92b42cc46e81246147138a94f6cf90a952b70f156a93884f73009100609080611415002c14802c14402c19002c18402ca50ccd1dddd1110444989560d4c41a415cc9d7106820525029ae24b0668d88a2af1a2f1ea699e4a682280102210100c80160c20164222a4644aaa8890eee20280c6652a344e0a9708a142734ca94c30f0f2d56f16724ec5311809080609448800a14802c14402c44800a18802c18402c28800ae49d5c90444888911118c5dd9c0600e2581ec5e8a5009169d65ab2e0ed68e631a94d23055a50cb2e700a80160a20160c80160c40160c2016524422222b0ca8cc32600e4f48a06124820f1736e7026ad14936c84b912548c2a1474716d1c2448800a14802c14402c44800a18802c28800ac6dd68904449489111309999804c1e22428458c92c0926915ef260ead4ca29e726dd59966e8dd96680a80160a20160c80160c4016424422222b0ca8e7210a04944d140e423771274e0d08a6d0f36684b6d37486ac982278af1812200285200b05100b11200286200b29119936344472565842801705132a41538043cc540697b6258a329a67bcca64b76228a9b8e02880304a4924905100f09414402c251844451dcd110d99555d5a4ac04c20c8a455c6918301a292ce62891996de6289626e6adf096132e780c80160a20162268222270a666688aab402e04ec4d82b02872412810b4c8f34e9304b5370d316cf464d171c05100f09811176b3754448679195301403222a016b147909438686ba7573a58bc38659279568b94a59202880784909118a0998c304a114c1823d2dcd0192a131c05405920cc329dc3b1cb53a8b0a5bc8abe449014403c240000c948cca1c5649de331056292d904c195e4c06a10418a166acd525eca40d9ca9a6c98eea580a201e12424482a2682ee0caf8ee80b1456d2084aa708412e16ca28d3464273569274d0303466d0f72410889339111221bbc8a2559ab00a01b2c280bbcc12183a114b60b9e544db4d429dc5b54aa1add4d062236d70888aae8f0a844c9472603404265202f6b88460eb274c97318ed58b318f4af70d52846d13c3888a2b12222b322c533321b980818919058acd5231c4e0242a4d93e644d59343ad4dbca9d5e14d09504445cccd1120ce211ce6494c8041895582c61c68c1612e926eb1c989271e0a6daab19e6ce49d2780111b4345504566873018217322ab14b95460458036c9a728a579c6a394738569ba488106200289484900144a485100144a444800a248cc4cca14888991155456ea50dc050059ea4d56e09c1810a8de2af11a6dcc66a1ae31721a6e8a71ce880c4016126626664242aaa2d28596d2e14e2800a68516b934537262f4ad0550ec82f90cc5014908ac72412200286200f11450800a24e44444d90ccce12ca1c05421099706d864dd80e409e24ad16a916249da9e25e95188d2a385551553334446627014021738a95a97462046058c971ab2371b2986c3b896624358415145ddd19a0e1cdd6a154a6c0580c508ad5dea1941a241f118c64ad0e2f16a0e45272896728a60488900144a045934133348231a102254016758a26b911273089c300a46795b8c8a57469b32bc6742a98b940889804552dda125a4054e850ca1c806d81c32a0a6dd194e0de6a115a9d8651256ca180c40161262664242aa2c4ed6d2f34875000a644b2ac6528ce28114a750ce82e0c2e104291410c12200286200f11081632233384710760145135227c0b296308ab309875b46a5461a798a66957294ac860c85508485884c2196cd55110232989dc25412e99414d2d1c862a58e05d8ee4a50c626945f2a6602677269222233818ca7574a69940130134550789ca2590236746a18b7c617b348b6aa9c4b5842a59e12e08c241391199b1189321b62a80b832ca500cc0d91a811c1ba3654dc4b955a6335d25d62a4bc2ce04264242642ef0ab792660a1568e8c06ae8ae6112c642572d5094251296d23032f0ed751824922012226cba33330144288a69104a7b5754624620b8323b087ca1495ba967818963a9571635c819a214cddd1e2188884d059409019cd4640c8aaae6e1b0e146acd1906e69f1695d2445a2e630316614532355564a770170524329465b60a8b370671a8249b129a848953c168873b98818445ccd5120dc51699940424c94882461f28d19d02e285a55a28edee9d099d66172d223052223b5584893511a748603b6846211a2075051820c56ba934873cb49c7147369a9a2718e1444519550cce94dd64d005c04988a586aa215c02e4e916259c94d2e19d2a22e5109a4e30540800b40401445520003e02002d02003d01003a1414800a1440144506200286100511485100145080288a444800a44401445224400524200a228a10014a080288911112aaaa8888bcb4231c2a10188301c92abd8a50489123b5cc65451e5b23bb5c1cd6454bda0a63c5108688844442223712eaaaa0c20c06b08a56392162892c87518e792d6f1452f4b0e5075234e4b2c1aaaa9a088999a2223d8abb00c010132288aa9b021cd44b955b63d65b414cc55b9bc4e53194a64d10cb50644446a6c888222b52c0280204f9025486e086a50c92f78b4b672cf0b516d92f794672e51382448800a25044451555511124dd59d4ce40600809a85545d22829922719caeacdca5a30e26addece7194932e7083817543513973445b601902072688b5cc9404b473456a2b1a6793312ab571c658523a88e044444d5554c8d89a4d18248201d5c461598d01854ab251e2e48dead22e1a69268dcd095e40448800a484014450445155554889260ded98ed20048040994596608dc2da526e1da8ee28d25f1ce27292eb2d49f16a781111135555323626934a0920608775165143506b32ac9487b923b8647b8493a97a4142879012878251112793555621a479a6334401306044b8c1a523054879b657c3aa72b986c268c7991ab243a59ba419580d160889164460258ccc049c410ae9863188c0e8d52ea5e31d52da32646d661d6d0a94de58a4a0888833376661061347017540229aa98363806b31765249b2c1457a971c954b85652b3a941222400522200a232c2044506672d890aa0632c888028f805442a54c68086aaf3162b4c2d3970f538d50f64b7069786f4010a9a10a10990bb34dac24ae5418003ab25d9a4cb3294203d0909bad400c53b138d9a31454912e2066704452f10aa032e888024c8064b48a6ee4816a6d3162b4e2f9530d770634d938a556d9302428800a252444800a252244005128a10014492aaaa08911222223188900c0381b5a889492a23aa9c35cd63c561b3cd93d4c34c55b1a1cbd4b0622228e666888884f4032040d0a22cf07688a68d250b578f56ac5318e46d34f0b646b51818888a2a99a2221544b00b812c3b20c28c9824843c14b5d65d31c11bdd12cadd3b611a54700252466688f72cccc102028aea47084c72c81840123570ae59634af12336e86d15654e6d20192aab33199a243088c2a00a038110da8b1c1bb249cd4162bda5b8cc34d41bc24dd113cd2c9002910aac667696134d36444026e24873118b6c641600832f50d8a834cf30f4a588caf264b6f2c08888a99192193b11a443dac3d3580008aac2a5b48ca194d3b039184d231ba4514649934d24a06e48626a8888223110ea44d402a0e04d5962d13088528c6f378b4a278f26ed570530a6c53695300a390c3211129b323c2a9ca200a8481955bb5d4629231209cbb450a4d43d9ac8dd42e3b319464c083100144a485100144a2811169b22629b5356563c83333740140702c115ac823705a2b978146aab4985c7479ba84ba98c632c5a611d9989e10d11d544616d14d406804e4a59862e1140b129e48da32d5e50e8886a1cef2556b2da60597033884566111578654793014c982210713838506b6257ab6495a91c749a67323b4a57b2369819f0a85488dcc4c5dcd4e4b1005018162e3069e8980f0918a616f15ce851a066ce11669cd28a66051106326674b6e5702ca4a8802a0e648d5188c06b169054f22d976a4334f82f752992c4846d52c199891088b2ab61a34b601054d3a0811c11b882c8db22d4c3c2b3dd24aa6143419bd8c460951109e559e19c444562114d0d40600c24865072ae61e8ca9d5accb161af258cab1d90aad5ef252703b38756661112452830160104324931c7876633b82594ac2b845762a758ac7479b8588301001681001e80801cca0a40050a200a2283100143080288a428800a28401445222400522200a228aaaa842228888444546c2b0ec0320604ca22a8e049892f5906d71566f92cf2d15679136cf4a7857400888899991a92ab13499450428203248d9bad030893e4c255a91a4dbb3c35c95143c99a0bb4a0ccecc68222672748ab270d40240e0856c23470092d34b904e8b92ed51652696eb116b264f4b2c11108088b2c0000420c9b13a58c93d2d01994094a05cb233e1d2de2a5b3c1ba6532c0b59a0ba844e084440000150d50d8d524dd320a472aad888540661b24114d89ea0d1e9ae0a0d1d689a2dcd5c22e681116663283283222b78801401049551268a09a2983a7b45a39657bc62b3957a733465b8c1058d9c5d11088c9e1dd68e6d556280642c18a19de930950b06562d8c68e326d50f2e9a468e30d509a883111137233334649566c48a22baa6401809075a16713a04a35b92c68a825b496c29b4c75278cb483caa430100164100588a482900144a418800a252428800a252224005129122002899759924111252244444b2166660130708a91163274049a457bc983ab5328a796abc578a6bc523c85a00e1998d4444ccd1111c5580500820a5a8650e410d5962dda8a4dd6a2ec9d66a86e1d5c932248355553211133322224a5960170407865115532023a2b7489a6c98ba6c749684baab933429b94084ccc985984888615a12cd9a4dea2dc00e1a549a6e5090568c0ac5d6a120152854529c190b026027499231112222346a76449460150703589119b28a03c265b789aca468b5736ba784ac364b2369a055591918ccc91e29955551c8d804c0660a969940de1cc16c661d0b1ac671f2ca692192ac8a6dea7011189496488222234a777536a84a0120309551b9728c028c4643cb95aca47563b61b37a9b657326aa004188840841441108a1aef319d8e52b145cd88aed4e118d9c42552a1016a59c66dea0226c81d22a7046eaa48326668888cd54a2d046ad6030160e4cb53926968ae7512e2a5636792d82d504512ed855687404a89c0a21999132bbba580a030491bd342d241dc98cb955b2c28da48c5ad11543931be46090a20028901ca95553332c660182a6844498a014713528a25363406a007261b89aac8697b2b7439cb57824b57a01999c4515cdde4da59149880541004c899c61e6dcad8e26e91714eb11f224a8c56262f10a40106210101044935b7c4555264a681373622725c45a50169b837b0438a91957080b3478a9901246222272c6666888caccea4f6b85300280413102d2286f00946d4b784f0a49356d94a4ef1572b4a6f7440ab00b199a223ba42a298099280914c384c1a521a10adc354dab54c34dbc2bd4b1d5a3c6002222cac68ce8cd2b31089402a48466522d630169800a9874f714eb2d14f36f346acd4f7124008889000141ab644bdda231128a554939a8ab0a059420194b43d5b261c4cd831c3cb6439d04b083100144a485100144a444800a24d8598e04cccd11216aa5d8a20050081155aa258e1c10dc65d70aaec70995e6b2c9c6f254cae6a6812222134111136b5327cc978aa465002b495180291834576a078a63b7ca3637485251608e0951d08454888da64eaa11c0582405161246b09a00c9972dd0a16ace1da5f2cec4dd24a8e401857743a324547555492a60160201326837583909b5a14b862934a178c9a2567b844b8a99009aa1d49a4b12221112cc6a5c14408159eea212a7031d04aa5ecd9da6d4c48e11946cd8490e5045134345845788b9ab23630170504266a839a8b0933c41267a5b57912641b967c8272538901888894d929e2a2270d0555d70090281cc64a14a1ab31552b1d8c659ecd2ad64624518cc5ade58482900144a58116786284a466643114443335a997201b05023166149043948b957c2ab87c2a59c3a8b5a82b7c6957ca8252648a1eaa8a84d6851dd54e08805d91a00e40adca94144ea311eef0521a4d71084ed630ae55a689a9451bc8511143255372333440176968029110534b73753862acb79a84cba7522b468a23ac898084ce9f1d80002cf2e9d6848512660e10a5a00c14ed26e0129485b1cde8594ae5f05a55c684099270 []
private def s17 : State := ⟨[4354,3104,800,225,31],(readVec13 [0x22411108842901440a1050425012409104841900c406102a01480a26203081810c046012901440a0850228092809204842411204,0x50428114049804a02441210904448222110888242821210888423401900c206083021808b005402881420a084902441210904450,0x2a01480a10]),(selectMasks 0x376ffd03fffdfe3b8f80 initialPairs)⟩
private def t17 := readTree 232 0x400d50200289548000f44000f80800b40800f440018a5214400512400c12100c1240050c80150c20150c40050a400c0a200c0a4005a288840684a24400522400c22200c22100c2240055288d4548dc5c8888cccddd1dd56140581258d5dd70a826cca00869922f26066f192a32d29646a1ad52f2a983211132773333222266546018047152167a3890b230a98a5b649c69c45b8a6c4589a75b347c9980888030884030899999d2cd091112aab08a41bb090024b298d66135a12bb1dcbd40260c03aa0d1c83bdcc653a12dce091220028945555431114444333376586a019078261531c94b0543b02ba72869ca96c278b79a26581a3324ab9c10488905555110445cc80981cd5a28a166d141042c5ab1ce26e5ea0d24b299da44d4c6ea383554539111333748874501607926615a145320390ba27c8a96b847c5ba282c3a148423b89002880304a0a201a1282880544a492277779498cb611153644567555534102003974977c523b1385a46bc8296a8912b28a6c6ac098851aba20488885104445da5ce6dad651a9d540089d20c64086625a28dd6cd92a1ec20c990d682146ea50201772a62262449ba605548014318325c7aa0a24976400915b8376b915c86cb5b63859287c9961821e0849999910cd029ce1c065544c8ee10b11a2819003064a95ee5c570ade254eb2d0a5ad2587773113334653114b74443680180652229711b7340a530484c596b85a69b79862a2b98c39a4c980da8a45888dcc8a0ded4e11100501955f2aca6d08c00d24ed9c71628a0586629b162a6ddd1b2a600c801c0a201522ee3578448a6666d0e3110a4402408aa918e792c5014065476ed8a2c95729432ce2d2af0537073005100d0976111853368442322144655578601507932a812ba0347c4502493cb7659ba8816b7ac689ab327a49e106200289484900144a428800a252224005128d2208de94ccd111d6e6d044990058244b2a2ec40d1f21140d94b1e8e4a9a56df1a25c70a19524ea2805355541144433347a8601207152655913340a034689a87c62b29a86cb77b838c9442cb98e0d44549dccccd1519d2d51006004989b05dea0d008324e521ad6892ad65a45d6e71a2960ea65039c9428733338551159b5450160124263917a835020b75487c96abc58ab46216784b977ac839616e999912095d8d9444d5491005009cc8e299869143150196ce25caa72de0c6a49e462f125f2260674024883265ac561167693a013b98721075c1586046a06329ca4b52439b7caa2345487798b5980320054483b810b44422208a2baa212b180b1d29948388c3821cc259592d634c1e4bd5d65bdb4962a2d45cd028800a18803445112002893a136523334748841524440120a5969ca861034788734749cb253216b59acba67c75838b97941444998d55512528d10060048dc9ec59961500831951e68e092cde6a85e6618ce32a620492499d2a508cd1e5555544a518c048186a32295440e989d80dd2ce4a2904ef1a26d2521ef16df0e5839296133354441768015047622a9948353b00c828172a65964a137b8946b78375a98611d158e1e1686ddd954043260d0841256d41ca16d924c59cde2a4ac990858eade90ca203115523332956682220107174744a19c332003262856abc7469458aa1838c5656b8288185d1198cd4558cd5d1404c05148a49e23298c00ed9d1aa5569c592e9c89262acd669e280152668789353922364b016417472380a20a62b09b5b731845a4bc3c1588653a72a7858c1a4d199a1dc908cced140ac5e144498c02018dce26850a696de5d3196e92696111728e28c04005a0400722920a40051290a200286200d06100d09200285200d05100d062002b94482034251220028924555241112222444487615365019073265815c240b4a058ac739b6976b8a3c89c67a9a136843bcaa00d15dcd0444ccd111286dc060148d59c46d0ec10269d629b0a6698a0e59e16e0b269a0926a4889799341113b674555687901206424c9119a38040a3975a82645b637c8a63b7c8ac3772ab59403080682a0068290068288069083ddbb331114a228088c522b200a9a4918b8b5b93024002cc1ba65463953450a9bae545c9d4b14d024800a1480341440346521440051248b108224448888cc6d130ea02e06254d0c3924809608eb1567937526ceb8f665238af4a7525302223089a933330d3b280c0129a15208c85c3503c133d1caa639ad4941c59abcb3a4ac40ee3066a510c88c2ca40320ea6872f66214f0050d8854b3682d564aed564934a5718b102414403425246aaaa71346668964eeea36d2b040280426ceaf3986a4080b74330d87433084d74e5169512c854cf3c21a0088001bb30bb231948cd1ad951240a483ac8039b1422d8c29b9dc5130b942a285d4611080a2666f56220d08ea02648e64530236c6e18004ed6a934a9930d512a9772af0d4af1806400e86100e910592116222444615885975017363032706188254a4296a4bc15c894ab975691b378482ab9002880684800003088ac24199ac2c35d49cd520ba181b048c14d312b3d8a92355c29b90212db383d8949014403424000008444a16cd51deee211a4e68c8515015a1866268149cee9928c9f1a02c55909e21f04250418800a2521240051290a200289248932a12222444787745b3a490160812353775c24504046a38cb7931a9b6586c87c1a9657b6c99c10d0044000e19c55152ee4628d408891c55c25a69acd1aa14920dec1d8d18869d69602e305430110004386759bc8c518a790222511b40569a384963a7ba3874962743683b0b620a8c0a6884c888a58d4516d1110cc041dd8aa12b22c090d826a55c62d84db1d5624ee455a0f2926501440050c401a224aa48c44449062270c666602e0284acea3372470166c9178f5370f4c93834d152a8a69352028aaaa77bb7cc9997b5a638660420451313a96c0ba89072743b5818524b348c6167259623159402564d12542204d54c05d8c5188a2a3059142c164ad0de9d698d09e0c65e09ed1608485100144900344840344900142900682880683100142900342880342900168bbab915131cc1a123c8bc95b00b018aa3a13d98605bd8cc2d31b2948c1a4d42a6435e5115c524c014401a24888905e940000a4ab2cc444d2a261ae4618800ac56909ae4d29d54f1d2c55d80e5d8d683114e60418800a24d999e6a508444d212a5c888ccc041551809844f09b0cb2d21d6a6e61f295226cd1e62e8cad6a6011116934000044a723255868229850910b1a39503642ab75b367a47513a9674b103458a12c2000c129212800c12400c12100c0a801a0a401a0a201a0a800c0a400c0a200c9288840684a22800c22200c22100c3264aaa642226666444532c2aa8a0300e90ca22b864146574052f8c97154f2c992ed1971588d2a8779401110061108061177777541113332844615701203542b731983605a49076c8a498a69b5987a6ba1b25626a4892099998a4444888a252ad95a6005c125cd5845aca8c0a42d8e26d5e92a0d16d2295cdd7228c922600a401c0a201c0a401a0a201a0a400c0a200c62244442ea2222ca8a6aa44ccd3086f34149464ae502c076c26320f09737140aa0973096f318518d73c0510060941440342505100e0948aaa286c6888644ece2b336aa90c40301664f0aed328a1404d682685974d52c774390ee63134b394544082101811008c6588a323c21adad43131aa598e12d38c48a033dc91ca3a4c5030539c84493ca019003814403845999c44dddd520e29a209500641504c899c6a9e2c02321ced15b290a98a54e4c4928ee572400a201a1200000822345042440d6ace6632926d098f2048183076522076ad50cea4ecb476ae9714394a52c249058c0a13922212abb23d42abc619ba00acb109e0b384829d02e59d9424b3d4565c935e3994c55a51e5d201880382564551d154d21dc42999a94805889224d81deed5880214c52a4e2d7066acf1ce469d169232480c801a0c401a22ca244e4666889082e88602610e4a52d0e3669200928ca794f723530cb6d4556ac70b6d1800088b199dacba3a441a12b12009914d3a383e031c5c29b02dcc563144e220d2d32e4b9c2d4cb089844508d52151950e690dc91980641a089dc5686ce8021d9290dee7232e4e6d9570e288ee296602101122183b7b4459368aa56b57303427249980481567042942179a06185158a082124920c801a0c401a0c201a0a801a0a401a0a201a626b1063366666535448904448ac02c0ae2515710640e7208cf6a3391492ae48b8d538e28d66d9753806200d06100d05400d05200d05100d290798964440a16473397901351523221a464309a0047bc869b85671768298c67527b8458c03080682a0068290068288069085554b1aa811140b1a244c180ab98aa1514db2a045803d8b21ae639a14b4398e4bb594523c901500341480341440346505c69cd94199ad0d51dcd100548e04085aadd811e71a710a0d5dee628ee8d26294aca271a482aa9361333306660289477222b555017584104a6626302573357bc894b97c81ab9869c145a2b38a9e11888a3baa2215a2b4891151a99ba4280841b3c90db88211b04165ca42d3364d51dc62e2d3b4a164d5001440342584890d5426654d09d8d92005e21440c8a715d419e0b10868edab212e925dad28ce6e9a3049844524c91219111e1dcd4895a9e404294e41850c6d01a96d3262ac8db1c962d724ace609c9ee32700222166a011159a800654729b6843b421721670a7759360815389a4530594a83986308a004460d501561d991ecd2a60058948d8c85705d582e8321ee4c92e515f2266a130e2a5d23848290064491400611100611080605100d91080d05200d89400609200609080609200c85200d05100d0540060520060510067932663255333222555177760140974165578320b623803cba6927a89bc961a488b14a52489c9402880304a0a201a12482e726670a46768b28886cc444603002b0cf974a0684d28c0435738e2ca9152e56b8f15276f253805100d0982527b76a2377a83376558401049123329a1ca0388a0b5b498b5c678496261c4574c9658e106200c894cccc8e4890a68e70310644a4688021322a66cf6209134e048d96cb3518e5479564374eb094d05340a200c86200d11884a777565055664017384213289a0a763460405a9276b1695428c991b5367b2801aaa951de4a45a95088d972c05c150c4caa6582e999c82ad70d2232532148c6d22649e1238 []
private def s16 : State := ⟨[3104,800,225,31],(readVec13 [0xa16203081810c046013005480a205042811404a014a0248121090448124051808a0444221110488142421110848414142091044,0x3041810c045802a01440a10504281124091048424111408904442210a40510284141094049024412106403101840c10540290144,0x2a01480a1050428114049804a02441210904481224111088444121410908444211a00c80610]),(selectMasks 0x37effd03fffdfe7f8f80 initialPairs)⟩
private def t16 := readTree 253 0x414000411000412000410800412002c11005410809b9510800b10400110202665481000441000c40800c5000021c20000920002908002c02000902002901002a200008a0002888002a020008820028810029200008a0001888001f282840042a000028800029000028400029001428802828404e0914000111000112000110800054001052001051001050801094000091000092000090800054000852000851000f9450800a50400050202665210800094001092001091001090801190000150000944000981000141000940800950000615200004a00014880015020004820014810014a0000320002308002482000302002301002428000422000424000f30a20004a10004a08004a040050a12200212100222a0800a508012504012502012680004610004608004604004602004290004288004284004282004250004248005e51004c096410584ea241e6a04961eda6d8dd1608a29a5d529d1608d90d895e0308002304002302002301002148002144002142002141002128002124002122002121002c2aaaa2802c640144ae8b36d516308e6d252f6830746c3504e902b3468e84c6af82304005302000229280000c80008c20009208000c080090a00010880010900010840004a0008490008488008484008c800038aaaaaa80980ba8aa4a0413d534845b4c5399218bc9324151c323cc1349ba1b12c0061000460800460400429000428800428400428200425000424800424400424200564555548814d04021954ac5a81e60a99e10c6660c9d1845c91a4e0ea5d190e9e5f81480021440021420021410021280021240021220021210028266666aaaaa024082e6062b4912e4d7012c24f3691752d04e890d92712ad4ea4c870820c40050c200a2284900144880288a428800a2840144511200291100511489100149080288a28400528200a2228488824ea22a250a60666a80f0c602e86ce9433619360684ed714ab05538d76b194433158ac44753948119112488c2ca199b333300a8123109318dcd0601bcbcbad5c26264c3ad5c55bab2a0e1c559bb4d08a4caa8222888666eeceb0026044f22ae035092f8680b4590ad36570d2b4f758d08d03672927573822840052820042288688942226ac6ac114410ae4206c988333561920224690cf730b7464ececa519475136a4cf730511411199a44888bae030828a3b19601dd06209b94a42d3de2c52314bc4b2d1d35a0a94bc8048800a18803c18800865142002894c02ccca70a75548882ea032446f14d80b594096c8084722d0ea70e432b739084e36a6f0b2d6f302911111cb9aaa9ca1db40800924c15b552b2b3939a028d48cc1d82383d4219c3e4a58aca480444a44e68ee827328e0c20a2547054d8af120f20426c9570a96a75168d1472d6e2990a73202448800a45002a44402a44800a858d589d64d4844488a611901040dd1ed881d30862854194ee29a70d691a5e0a4f22a2a72d4632ae700c201b0c200422ccc6a222aa6e892c9002e04470a2d20308b4d34144e947316f3156468f6acc636e9856b32012200286200f06200219222211116546556920680ba33408729517b82a1982465a0973356047a997c664b1c5a3149921114001911001912001912002911005292222111176576516b92300804a9307826510c928b81c147503bac36b57a496597a43b24c5934a69c091001431007888090bb12b13a23b05080a19a94258bcae53c03200135c51aca9318cbc1dcc230d493cad5c8028800a18803418800665112002894482034251220028964446975661633719938a304021205349453a67bc6309291a857bb7c8a251814b967abc83186529c0a488cccd91a611e081441185d809e4cada00a0e966921c492ad5d8515e6216cea4c669a3839185215233445788801063240a49c758836964023215ab7cb1276a591a9b7498b5573a490030806c310058308010c999b2088a3a2283883400a919245a18b8c2a04930015d3b42cd3c4db1d4e33cb2dd4649d5c9090a200289200a09100a092002a1489100148900508880508900150999999cc088cc31111112b22883821a99165c8a5630a534abd405dc6033d48d3c5e02d4b439431ce0444028244444459961d28c19a249a8811c04858da2a24e7151d28314ef2d1426e966016521ce0edc64833933344615987222357770b106217653204896702a4319ba3c58bc96518a4bc585ab49a24879804880504a888922aa9c33bbc8cb11d200c03193260b822bab02dd5c14d5a1b548bc19464a2cd59921bc5d4d088238e96caeb2ce2d04f0c8aa020686509632b83360b8154cb06556e6ed50528358a52f8d0e57133c444000c42000c41000c40800a1511000510800510400510200485520003e02002d02003d01003d00803a9418800a1840141820266509200289100509080999428800a2840142820266511200291100511080999448800a484014482026651420029410051408099946422234d53066664444888ce802a00a522942e780447074d3790af0f6c8b93930f6d4970b4f2d8c95874c230400530200a301013334e44446cb06cb26caf00420082584d1740f70ec6a92e306c32f9488ae77134b277428d092b92c242002942003941003940803a22002922003921003920803a12002912003911003910803e1444440120031725486a0689a13786925895712363196a8579547a342635760c84446961ccccc888955d5405801186c56a0e4088e4e559f122aa312dda51ea25af166ade09230e78450800a50401444ccc8ce6096605509119d2c1c400b294ee4ee8110590a1e69af18a11c54c5669b20a1f2e94d96327094111163663783444a6801700255131c6c90447a423469b58a798b523682a9b7a58b9823ba94112200292100511455555466364444a933b39518a017002148536a64c05a6237b2198cc9812a7b7369c2b898ab73527c9a40ccccce099e093086909541c411854e0ea16f24041849d29a25d249aae2699d48ade552a614e58488900148880288a24400524200a228288c2cac32a30af50ac8458404e1264768cc59481140c82f076ca32b94e76ea2591670f3782a7731442b1a831cba231d3850c2c00a11118a42dcc32050601b3d62cdd1c8abc365b8a42be559bc34dcb0a64a2222264864e8cb070ab30f5600038b23128ad22846e814d744d06e80d145666f6944ac575343b4283228999b2288883bbc320099411d28388bb9c064a5b4a12d64a545b1292e54a5b35e39cde54f085100145080288a22400522200a2291220029210051143374962286441612a265555507100957832253490c1346b4a982ca68b714997b63ac81ac8b32c15aa214444d898d54d110e61c4050148a100598656812acaace1e70ca6dda29ee24d69d6d19a71ea5036663222245a4599475a8321070182a642ab3869330459b7a815cb09875a87401b67c441659961224400512cd0a524a4eeee88823506c02e00642f6c24d0e81485930566b4b17472d86b23689538b0c6b89301888992aa999a24b880c001313520aa8c98525c14b3add1d3b4614523cbcc5b22b9dcc50644403374666cce2aa02904a84a72414ae6c0c1632f89149342f196cf50b238c748d071827b91111359656a374677222430150284ac0b11789206b7574a839b45396a78389ba26453ba9286a9e1a25a6651cd9445488959405c0108c516064a8d62ca59e8d22ed58e9f11b2d5ea06d8ca6d248484900144880288a14400514200a22911200291100511448800a48401444c88890444cce96119d599ae10064009c84984d4e42b1db26d5e192563292dee1295e72106cd4daa32880212116554462b757987101430329a3185c640c457267b958a8a19b7364b68a957bc92b86a2960444444c94c90c9dcb3199de56292c00586d5a11e669d4e082ad0c952822ea0dd889d1582d8c0668448800a48401444888888445951950d01731a01ea2440a4a07320c66c559d0eea5964129ce91941cecdd910ee8a6002225276533a656981013404321a82b71630a724b6185c9b659a74835498679a5587c28c12444800a260889999521e04ccec6095009000c4dd88d8a26a1a6a685f152ede165285725ecd06f1586f296603133122171652b538928ab0400463925976977317268401854a65613ab25ba8184c078a18890c4554d905c611900541c8ca140846e965a890e269adce91e722da71250ed5adea1a38666611154973337295401500328217631c68aca3a974852b97b8245a5396474b128a6948e0c8cd2915e5a9a0910d58444e5e1810420946c0d11724619d9d4ca6b2caa5b1ee0f19ec96f246a629ee90428800a2840144511200291100511022896133396801968554440137024ba5264563405327981b5a6169ca87b982a17bc3cb54acb79a10499615111cdc5e5a9404c0094a6e89d519280d49e064db061a716acf1861decd12b21e38565b72259444111758880183042312704a162048435b967caabc6359757926b8ca5b86a99024200124080124100124040110a0c40050c200a0c101332849001448802848404cca0c80040c20040c40040c100414400514200a141013728a10014a08010a0404cca10888d354c222211114c33c80a801ad0cd0a0112613b5c64d1c3e31dacb4abdc1d5c51bab64995a5008422234d0e88884444d0cc02a00e6b62d480449254d3186af90af72750f672b58d356f126589300640020610020620020608022122223b3539691747335344a205106748023349078925b687a1cb6158ca915b6a847ac29b63a97c9c10640020610020620020a20028a100529b2b7941442993557a456822043001189b44290a532b26a7c893a86172c675cb8a1739c56a67859a0320010308010310010c9108888bb23b2a04839c02d15c9841309cc408aba5cd1b1b03d2a4a2bdd13a2b15b190a470909200289100511428800a28401445218a220c35531111442c41bca348090012bd2445d0121a489b63ad8de2bcb1ab4bd1de1c8dbb32d4a510444444222ca8ca896ce0d207567020e4a3323124ad08f7588b7014ed08c0ae76cf882654924109b09c51911142c424d1dbd80b8312a3db44551584c09aa34d89e54ba29abde3248e51aa3494c0000064865064aa6422392888c2d40d6e30048328d2846b2f5176506af587012a52ae286af751301b93888991b1345259a29a45280b0033cc6388c98362a4dc162d491d2a3c1522c4de0a119abdd4d180800b80400740400f40200f11000510800510400510200505064001861001862001860801862002861005060809b9445000644400644800644200644800a444014442026e514200294100514080999444800e44400e44200e5800065100065040065080065020070530000d22000d20800d21000d20400cb0001d210014a1001ca0801ca0401d0a000d08800d09000d08400d090017cc28800328200328400328100342222226c906c926c8f60a400e2a83114f963664b512d0ce7384848acf706d268a55664d37202221a46113b440888a92a8108301aba2940a0cc4c3d14d9adb44be51a531dcbe14badb0da32cb0c864c22222864a864f10c598ccd30b572002d032ac122ca86e595746a096e46496f4a05146e88f795442424800a24401445222400522200a2289100149080288a28400528200a2266a664442d02eee8c89604200e98468476af34a82ecb512334b0d675032d8b71564d86918f2810888b1b1c111121c300b84022a88b54912492339dd2c31d44aba1c53b4cbda9d3a4d94602222248a4848ae6844d60ce00a6ec225154f2706490d36ae98d71464b538892b71547123201c12a888a22199cb0baba80a040113d288da19d2943cb52dd92b544b9b3cdd35263c24c59c90c864c222864864e12486d6ca11562e20ad228ad2ac684f3516e760d344847410f851872f1752c38cbd919b3a2a340b0caa91100a80121d1cc609aa13abca5435e5b0c3cd2154b40ae5d1b43d1cc0f2b6cb644666f02502b0d288026008e54735844a68c372e98d16318d4af0a372cf4b188496d530003 []
private def s15 : State := ⟨[4356,4162,3104,800,225,31],(readVec13 [0x2c01500a20508281124091048424111408904441480a2050828212809204881900c406082a0148c406043011480a085022501210,0x5402901420a085022809300940488242120489044422111048504242110d006403081820c08602]),(selectMasks 0x376fbd03fffcee3e8f80 initialPairs)⟩
private def t15 := readTree 521 0x24100144a540800a25520003e02002d0200399414800a2520c400512909200289490a200289488900144a489100144a450800a252321111aa679333322247767701506453c17a17324028032865ab9c497b6854a8c965b9ab28ca498ca0044444598c94d49cdd0c9a0214151e068618165d02daeb0e10a5cd4a9a525b2e88ade68c926c6601111112444232273778245043085669b1c4a27087913986abc573a295b88b49a6a35769251ab98110d110a4884446661555541840d8d625148066b2441c919cea2f2ae1c9609cea6b1a2dc5d096603811113774333384679674012028551c17793b0683907b9c6a254642598ab6a45b9ab46328ab981144445989a1110ccd59991e004c0949c6859a8d02cd141a0b25d6ad2e31e7249e2a6de29728ee670111111222226365359a4b934508604877621b21a650590b1b8ca347993487ba59c62a835973427a9e0e9444488889d1eaa9d608c4c0501159a6c488e1cc29c268ef1465a1d2e1b166532e0e25d4b29a2701222221545311114745449b7cc893cac60029245ba1c099681346507a8483ab67385b038a76556172a2132b2b31bc889d19e2a09ba444220090229435360c61a05bc849658cad3bd49b15e243d5d3e4a992dd511022224666670d12d684e04a0e8a2b062c6f70e12152d5964a8e4d291578f92652c82875320249e9d412914ccd998c6442caed11005a084a5f1c52d8d018c20168af225cc55ea6ea57095a25ea0b10e8841115777355346759187601602423ab3157805694a0569824a8ba15927c863349ba7782ba92088885514c4451ecd099ed700e69a184244815d054a602cd2d59ea1e309cea6d0f12a149a1ee5853521111134237bb570655904a83820195b17b45996b263802a4c4730a5876124a67356c1894122240051291220028948a1001449888a99122aa199b23b4c80c01093c50b14829e1ad82dd24bb4624e3b455c52325e5399b12dcb022230ea6ac6ac8712e09518400ce31350e2e744a6a40d3784cb786832c6b3484248d7140888c3aa2a32a1da2b81d461000b0accc38bde1292c251b49a10354c1b50b4d9211c5c50222244444a8aed00118b207568e60e4205632cf19330ac9566ed0a096c3448acf50a6543202b2a8131522313850c3880a19a990dbacd63206204013543acdc48d9bd33b595e4ba4295c80a4a2684824624e0170eab21356a820cea09726b530c8248d0e765160cee742386f046c55924199989111088b2bb64a32bb5ca5d39a80449912909cc8c0ab3d24585ab238544125c053338854c0911200289489100144a99d12211308a4291392caaa818809a3c3191280dbac8515b0cc563e453dcb2535c3cd9e32ca434e0222244444acaed0850cd28f54a6002c244d122f19278ae8741690b46cc60f708b6047741202b2a81090a2315038c3b300a1a1993ad2c8b32055840433952cdcc60db9d643b5d4914a5ac908288462662442f76889872d156ce00469269047334aae2cb404630ceb6ea1502c2048ae5724299288888992193b2a612acbdd21d000cab095a2ccc5311a3843651423859c0b13db02b1844a092491ad51bb3b9999a230b09292a94300a030945850bac9c382549bacc355e60a55b5bcac1165c24949e5d10a22246484a8a66c8ae203012c46e4028434b2074a9752cf0986916cf394f050f4aad6731c343930088b339200cc3d61e00a2a9191b5408dcb6042003dacd1a4bad939e2b41549a34525e4b063300ccd06666a42c0f3244402a8e4915612cd2c64e0a6698e3735037590ef6ad0b8294a4749303b0111141b549500888d95c302ca3c1a09dbd10d1d84c204abb51a44abb6128b532c1ce15e0bcc02f7235644488c8f0708ae8c402406aa7140f970c4e08536e2d06b5286352d96f0c9390a4b34d30435b9889a5ab88b33333a2d900d0249951bc08b05bc3e0311dca52e2cc123b122c1e52c414ae4c090a200289444800a252448800a2504448c8891110ccd94e1196005c14498804ca251e80ed0e29b255ede1672daa6b15e6e9b11722e70526653211554331977701802642850631735a036c742a1b6899a745b98724b9a83a74b98e24444cccce5a55d21c8888054105948c06ccaa4822a5ee9321d595a612deacb1e9a2e118de483818072773335475895014631229a08b7373605088b217946a2451a89bbc57ca655a49b8e0a220e65a4cccd54695dd15405010589cc2265e0d482a1b158692c959f26ae1e46e89b0930ee58116a28a5334438703775a436014921520b718a783c64603623a9578a8159bcab2b46c954729b98111200289293413483877642212255506505731a902742b85078a43cb6149a19486abcba91639725ca89406010910ccc8418d1006968549e61e250d8d02e014a859e60b1a56d8a1df1592acde1849249249249200c589aab22199b83bbb80b110952c8baa021a9c039db514624a60c32dce52c4b1d45b3dd4cb0c44844e2667490a2aaa0260e84ca744ae070d604d48372b029526f0f752c331497124eb1c1a0888a3999a224454c00b0144930d8c381a12281bad3dcc1c5d32abcb514b62d2211ad4706822228c666888cc4cc02a14530e362cc06908e066b384f517146ea5158b2eb24884b571c088888911323ab4313c0481d5a3984a8b1094d3c4e0b402a59ae25135929ba2b84339a5b480444444222c8caf268d2b920f50862042503952af3572eca61096ca0983006a96d4e6a6f6524010bbb9332211144433a80a1a0992853c3532013d8160a9dbd4dc8ab55cb29c54c29c264c80222222ee4664cb30ec0e920956ca402a30f7469327129014ca4c774eae56904ac106699432421111114242332796c23744968a56500141643b34993b382b507ac78b4750a8262a78025871941109110c8c94941920169865c421d30d0e2a62d249419c4d58c549ae9de40884ede1042222226464ea4cd100f6d2094eb4812630636ed3350344ea09664c76af0476a4170d08aed242a992aa1a1b993c2c8653b089018aca2cc24b5121839340a9245b38523581c0b53c2012a6910a688802426ab2866602ec424cf79230a152860c92356e4d6f0b4a557186974f26509330430c1b4b219ac93ba20aaccc80a81411be043d24a29cd018b515c3e28da342b5949d8d321463cc0422e706ae844b555244668aa0280e2d16d234641864a1278af7128c93870ef188d2c2b4556cf303888c4425b9a9a2338b1c1bacb80a8219134e0a45d5981b813a0d64ae544b544b2b9354adc495a4e09c445091d5ccd122965520a5d24041a18c804c69169c24ef12ca561ab1631ea2d5ca49af0cacf1e701157673286753369270104424320a918638c9805357649a287a1237a56bbc1569b588813444114a34ad9088d3b5911d200a8209b9cdc093c3105d03b2dd621caba4b1642a4ae3399561a4d10c88ae70c22f8f8c660357304a8207828ea0c460c5192cf4a8d0f734864a426f2a47102424800a25214400512911200289489100144a284005128444445e8d1119d4ccc8cc09011a09684e85d281e240ef25c95a20d896ea6de256a6d58611a6580000006565465435855714a8392106058c73b977964218a34598a236419ab2361b52ba08e08c4444d8888ccd55154064191e146855a08c0c9c09e7116a2e5d92961eda6aa60cd1b0a3811111122256576877786940aa4300931721792789c1854a6b0368453b6358b245b65326790008884a1a1118cdcda024405151cca6e8a201900f1d4058ee569d6c5b1e6866e1eb18e914a48352555988333476111a54014036221c9518303b690b574a2c5694b719679a482a78b268b59204444454c8c90c952c91a215e691e802604946d2165a058d1c26c8c9ed82920dadf00c98eae50271ab78332223b63a41589980150492462ca38a035290b3174b6ac875136a1867549c865479c9824584e0e99665091189c949d8054292ddc6c50e42965830e6c8e115899e862f32a088e1d5232a6049dc5e222ccd110d51e466aa540580c949a29d22f0e811c106e4e8995d451a65462de8a6149a0e6055366748277311895b010c9824310257615a906364827593785b24b1623b46879a848816999965e0454dd10d405010488ca1a85a4252d41e54e2e9c8c5e2d72a18da61509ea20428800a261c45889e210d9998066a690c069550c822458aca28181d8dc572d21ea6d50f2dd4f091ea70e260746857a6611024552401a35133209641504a56872372b89a4814b97b768968b72a59881249249555555aa891121cd85998c5cccdd240500e0a4b15a96d0c1b1295885ee6306e269de4b2e85ef2090ea26a0111140a757680000bb6956a74293b258945104b07916a4710273c3286ab873596a628356b1739810000192119939ddd833a20e4acd328e0cb85a059a449a05160b3c1942a3c1350abc5091b155cb0a6a4222684601310af20d4c4902072a03169352e946c8eb64af6316c64946eaec42b100888d3d3dabb0000245b4ac52149c8ac2128855e5a0352053c11b5ab94b1c061bc3992b1c8bb4c130cc62266b4a6ab4c964e48602e0d048836ca2c065526058e91374d36f914b432e853667904b302373759a5835661117784442563014042321a071a795460bc539b1a6b2958a658b97c89623643ab9c1d8cce26d045909995c042a6149040dc4c8819d21961271d24e28add968d6c61ca56a20492470ee62366668aa2a44853202c0d0a52f4ea378720e86876d134f84d8290b4ce493516b5099284a8b2222c42c09809048b213d84d219c381ba92cc3d5b2528d9db63e3453121ac01110a62266c482a908880240cea653410230a694086992cea54cf36d370e6b45316ed3143a84b222530820999a009c13ac11c83b4d321853a2e241b895cc5092b30adbcc5aa14410e888d2312d0f066640a2124d4578072915261846b158ec3634a8a8eced6a24c42871011b93865109c8b04c8c1d252d82094c3bb35cc344210a983b065190d58bca813ae3244092464aa6b2e72d4c42222ecad0a802088c64274a38f60c9604b2d16e64f39514af137371584f1529341d19b2ba20088c2a3d80a12b91901c18b64db2035353ac4a44bab0dc9bc4d2594d5ac40cccc2b2f52222ca84602a0a4864748c30c137920f2e516904f4a746e9169830d706f100888ac5b580004c5339111ac14323cbd98801a1d1508962054abc35bace22ca53382630c70692e2aaa8622f2888a6602ad06c4454c03000a878a929166ef3951756f032f4c4b650918249ac444664cd209495560a91d8980500ec9f040568d4d191edda60d6eb11ea62e19f248a61896e9a702022a1b4410112247735968160835421a37b9473ab12056980845a79b025a742786488018cc5592404458cd15d0055d9d08aa24c71ad4c2f0106a62d58ade256128a2710caea23004554396401115344537016263822b8951c95640ac0a45b7398296c7317858ba447a8b8c301001681001c8a0a400512906200289484900144a485100144a444800a24954d549c4448889cde6a466122005810d5a16460825cac1e60e92db30d915eae6c5322b1ed8c91f2a8811511199993aa64b65721602405234891a96a05c80a4b157836623b75697ba33b28471786a940444444911108c89cec9d61c14c2e919704904825e004e32d5a698e171ea652de8e5a309a6ae586831a2242a3a57764a9333358801504672c08923a87860a9b4c16575419a63ba4921cb7583927b9c12224005126f88c7232ea8666ccccaa2a02404873418d2aac7500b6e431498f094253770ec8f7506c52af2c2088b81391baa243ac809b18811448d94e2230151ac34bda5ad44d1abad3db22ca54440ee2264448666ecd122e8020ab004746364e6c0944962d2b156d14a939890528ecd34b7182188921911bc1a2555558b092b80b842a2ce0d10d02584b39e4c312db9c34ae4395b1b4d212c364e0928c404a51090663553686caa8a030e8c0556d4530ae6a04f38374c82a986c2596f366e338b90753c2428800a24dddcd0444cccd109b1ca94a40601ad1545f05cc250c1e24a9af14a1ae967185caa25490cad326011542335554468921965017026432701839504a83986b237a8b51c6ab72674abca935b8c1dd8195a620cd0410615804c91cc96c1f1a228dc186520ad6b2865499325146e5c929ae30492422222240610e44411068cecf6ab2795164892306d345612260ed4a960b8f4d0a6d88e84b60ac3713c3cccc15b5ba3dade199d248288128bd504dc1e3d302632a140d9ac1231b495bc3253091a4802222400b04456769062eb927348a0c46c36032521030a7568ece8b14108f4d6ed4b4c4a9200000088c21aa11100243d2c945518b19481084d34d82c313a229bc0a28dbb1a33adb3da2c812222aad2ec6f4676f30c90a0204840650e26a3361746c748e5163588e918cad2b14f28ad92400001090c20ab08ca1c3bac9dd529321c80924d3480d8ab53c122d9bc405ba1c3ab03e14480909200289485100144a1011114445bc572032551b8a803a6b37296154bc4710c0c5a36892ab82596c89762434971ac879a08884895d64d1ed4552420c119c4e28954a42e414dd1a2c688e065a911d469a1c5a92e28111120058222734278565493ba861463912099270a2a5b387647453c184a0b57c504608190044448015088950c95192164ee984218e45c26494289d520eada92cd9e1631d1cb011869e40711103535734433971654901827602285130c7bab9923647a85451a634598ca68a439a6490144450c8d550891156298a405c245d8e0052956128118e4af1e309aa26ce6d19f2c898f2640492000000c85cc974921444797813332ba3a1662504b0c324820b8713a597a59819a75c619657836c84a01a161c5d9959044549124c040d580ca9e05d5a601a0c6a6d0add29562c91e4a90ed0a72a385111a28a55548645953630170647323018b1530ca2c45b2976872649638b8b492a59ca68e0444444e50c9cd9199ca4888cc18211422adc599f0828c616e491a551cde612e8f2a614a855258941111335536423335a92982401075b0748713a1590a4363529784428a6b698ac2cb689b65296250003e42003c8a49249249064007862007860807854007852007a92411119986722224446666642b70130358ac1691b2a0442b0278bac359c765abb387ca5c97844395aa2031003c30403c2a003c29003d09888b333242a19ac53040a80b911a1048d30dc981c05d2d64a442953caca3e323b2e1b3de54a019001e18801e18201e15001e14801ea40000444455915da104acd9a096b114c981c5822f1e24c4d6509eae4119872add0a9e4dcc2e6580c800f0c100f0a800f0a400f42222200000b08aec84c327744b508a6522e117034e9520ca506f73364c68c18296cf262780d28064007862007854007852007a11111000005865762881265243a87b7201805981b72b9135746ca9964a356453c043a653098940e44411258ccc95d19c0e8d54991100562484a805d0d8d5016f0dee865a72de09dae2a5b2a0ad3261e8849444560a22d55510ce1d2e50e8958c0580dc49805e1216a411ad3096a6de2b1cce2f24a4b29ac9f10e880c800f0c100f0a800f0a400f4222a4444aae88f060f4028cb02640c2a592a86920592f6d507530e76caf134d67055710064007862007854007852007a11135343847554a097b018246132051a3ba8505697ca7426b94ab678b9239c152637c881248883abbaa212b3ba821433321e00b198d1580bbc42318524ae28c95c5341e5965d392dd4a144d5d0019001e18801e15001e65dc29984ccca50212004d51c58a01e5a18dc24e89490662eb289162c9506958d196e1849242222224e800044598b38708f7706ad534d26838e24086560610c0a8f30b748b2ed188f7144305413c06080785400785200799511156494355869770102213230a16678a55089643c7a892874a84674a936557b4a86031003c2a003c29003ccc889b3322159a53240082b8919028d33b205a4d423ce1363cac19b43a950aa4c1d94300000aa42230690c06aaef2c85952d7148208b262b700204f83254ec66512f646cf50ac277241114d59a2252bbb3911d229a832043c88b513d95a505600ac259e62c10c31ac98cb2d93dc4ca00000aa4222906ac108c2f46434ed7326806b0a291007048b62d254ec8e5804d496a0cf97202492418201e15001e14801e65088888b1a2aab33111112d420183cb9cd30910d833b042a65d49a3c62514dd426241dd30c4ae4c0444444000a8acd08702f22d548a6020481392ed13656ad430e70280ea708e6ad6c657518060807854007852007996666211543224398875015054132ab63180b6240b273a694c7a99c157882974337b898a030403c2a003c29003cca888aba3a1a9bc9b332808110c19020cc33581bdd1d3e412a5d34a35c3a51cc2aca55c5015001e14801e444444000d0e1c924906249a2b0c15cac4c1852e0aad58d16a25e710de5a94194511701e300111442000837745138bb69c516a782a25a174140b5859096873b93073c9264248369379b0940000148c44491609ae1a31ce6ced5a6a1c529b0156c85edc0410a1ea4f24d08f260d93288e1042683311265399677769bc2224360140315858a175b49202906c619a54872a94ab3b86ca72a387941240422236ec6ca44533332116ad548802a906e52c3363816858600aed50698d730a7158aed86f574509441888a2a999a23cb98a4c3280c02b111520ba8d9a02184c3b4d5cb3c5d14d2c3b5619c2dd4806222b24666aaa5586ef4f4520300492c90e3926068aac0ad4e59708430cd53964f166696d5282088d1cb221caab422ba2980b82b111458b50ca385c01b9a45b6149ad342d44bcd2211ce48092491a08889c31999a244c42a23ba55100b84132b80c50a9bd02649a49635c14dbaad5e34b5ae49491b5d0014801e240001148d0a1e65461dc56e926da0582540106a0c494d0ae268d89dda8094e258d891e280a400f12c2cc1126668e7140c88028b0244540c70cc6809366a312ed6f8b52f750a522ae84ea7141430955111139d33abaaac99980ca30c22ae05500129b1d94d8c3b61a3bcb4558ba5cc1c95c4b0092e18c0001051032cc6444336b64f46743192a0c43003296ae77268ad490ed4ea68058c9242aaaaa8999a233b43a34643111c80813509385ab89c9812549c54e23c1dcbc0de34a55e4132a44d0000000ad77522aa6b34c222870f5168e46640aa0b7222d014d6e9988c546e4752a4922298d32c249249244626654f154c488aa2ab9326f80280e284b26af315816974778c2a705712ac56f3114c696530ed380911110a18888b02314ad824553c2981932160b834b8ac55cb3e1cb24ac19dacc3928dd47019001e18201e440444454d0ea88c08c620129a99c96145122e8415e410e8a5d97224ede08a4ed9c66d9e3066647115a43a995866387701302514297691667803708a8495b5ab2a2138445ba9732a8b9010518acca0a5084a511156ce805414618de98b1249425c09acc62b1e9231da8cee69e0d5a1e502022101064051153852744387a620b9342116a673543b5086a2799a548ba14589b0179b4900808840419012d9d4cca1a54d29d8224d4ac4ed969668901a1c8664dc51c6302109a1c7264049c445e18dd592d94850c899004c0e61488056129c9032592870d6f2491a95e1aa6e1d65e2a4811043463545a6559017271323296108aa059a90241c766a8457433496b84785b80044d0d1d55c0459900549c8d8c81864c66182a2a115ea5ead15e310e6e195a926004622272466668d4caaa5894500281036eae02d4b27900866d357058ed34512ec4f96924b0ed280930b81d09c92859c152318a022cc3b2c1dccc0209b103ae12bd60b3d58bdb2840092888881133344a55254ba394201302a1679b855c03a647046a3cb22457762b951498c63687294244459508d99852a8054148d0caa0599c2e6681a4ad1e22948d5d227204d1c8e200978861115564c2297690420738a83a0854cc129c112b7937b65b6a976a4b35623158600000844514e21207254869c08dd8d00d5a85660159248625d91d2cca290d859ee61049246866e70b2a88d42cce50e60240428a8d06d136b00994734e364d936ece795362b2ee56a72000a0bca1a01b3ac280a938a319540b4484d1c04ad8bca63c1a29b932e54135ca4000222e6ae90866d2b300324a426854e27196c010c10f28c64b88978b4d356e76f4b0801b899b1a3230bac00a93b192144bb4dad80450118a43ab35c22649ad0c254c3c010222e668b0662a8cc80212905245722782e61016acea9354d68ace944cf50654ad083208a2aaa19a89a31b00839b13914c0ad0ba83052d233cc591dca5a51c4d321449c20b01001681001e810014ca0a400512906200289484900144a444800a252448800a2512aaa9908899999115230d2abb00c83a035ad0a9c611c0145623dcb4c33d25e38e4b4495c322a49dd01022226ee8666708c64e8032050caa22ee701061669384d4b789744b2cd28f45568ee4cb52000000111112b22bb219323b4c0d1c58880114c83a4e3b2c1bd0da429d332b9da23453a91dd2cb02222200000ca8cae8b6a916d30746ae4422a1922e99214ce507688a6cf459014c8d1564c614530494cc9828a99995d9bab84880a3210165cbad1b59c028945ca35322d0be1420ad63e419d633cb07332244444a8aa669766274f002a0e8cb133646b006125969034ce294f66c58f15582d286ec51341cd88911114a441da451899baa80a84bb3290a11c281841c4be0d2d8dcc323d51623e525b235bcce0965d815994888cc5a0c04cdeaa0804916012e5f18caacc80d146a5da0715e6c5a51d6a2d324a2cea782668028a277741891993a40145530329b67897a640672195368416bc2ca59348abc2bc579011120028949247163066668cf0e4aa2a44402c1681592af0a64ec606c9437138f2902b94f8ca4d9492556733411108888aa32a1ab1ab9251c5800093894bbc32a29b0454b22c51c834d0c54b49a0dc406d08a28a48446a26d2b0e0240ce08534c2ac50781086ae371237512f56cb0f73464e9351c24952cddc4463213d626661998bd4d82880a811c5e41e554b03d28a3d9324b439b391a422bb493091a4f0054e48226ea88a316f32026c7284514422f6080c0c76b14f97472aef708a914d6538cb1841a0333bbaa89a842c4aa200b9188114ba5b53b2a022e421cb40cb9dc9d340ad4de15631c80e264cc886a45326224d0a602808a0ed56f2c290460c765538b031462d14f66f74a4528b1203452250ddcca9cc3c5325982880a813b944a45d4d84e0ab3994229db39b41521339b10a1c80909200289488900144a448800a244444588c8d48d91888aaa02142501dec4a694592c04c9a6d15e8d5e1b120ea5eeb20c91cc6504718846533444375536012021972b4855a3430858c176a59316b7829ab679bc36a8b98a0444440019595e631ec9a496a12cc08c60065ee705d94c92ae9589e10e28d91d814d022305882831744436617653014045022a8877b4335062169a57b1c39656127989ab33b4a88a108510c8485c85dddad10d96ae4c00091ce1d261d14841a6a186e6a14219459688566d2304985112336551133454737017042062a691183a59037254b968874ab5c768a48ba25b239902c6e545c5d87009cc242d820a10d299416c94de21e644b12a581840c951f2cc685d5ce9ae40492441445652333995558941124873a013067028c455134b9ab4b637a28ca76198b826c5a798c22cb69a026041454889199a1de22a10050d64cca8ad81ca19801146e586569f229ed1467292d9ed4a403895552a2437b2311733340140a7625158b51230c83837a9b464a6195ba89629847279c6900444471555a8000029ca9a54e126dd208c0c421546a146a51d898dd269c8ee5928ad8d4b182505262226748c844cee2aaa4640360a40f1922ea36b072d47192ec874c850950d7257470e8ad240509153901108b30c049b041a24ab143bb2c1210831ba8d22cbdd288cbd3a59ac0121001e2524924930b3212aaa9112199bd5e325352ca009810843b12b14c1a382d8d463cb54bde24ade43a0e59c241acd1062822e12ee44a466ab68692024c9002542af85166c0772914cf892d4b0b469136794574eb244ad212221999bc20aaaa9332009848bd35ce229b041924094d3e1343aaa5cd6538c59134c3ca0044220220c86082c8b96911138a514c7606e4c36d0ab2ea8042d94724e88f356268f5203075330449ba8bb9111ab33218a54a180901402a2633d94b29834c558e3a4d6431d3da9c0cad1d92d4a15475511044accd9188442f32eb808202814734d0456d2e0f88b16472f8b6e3706aae8d26c264b340000009211a888b6211e1c48aadc5b22d6455bb8321b00adc82161d43ccc511a3c96294d8b943884f098444591d14d18c25cc219954880549ee10804dc55980a9b12a61eceace630deb2527120a2f2660111535384374604794017286532201851ab7099234a876589a6b44a9896b34653b8410c889844d99911dddd11692161d00680d4249c9c4d9651b0a0c5b1215eeb2706a0eae721514ae270480000105058d448c90819a62cd15a9e6a1706dc09198288e8105d6272e5c90d1a245705ecce16ca7000000482411424886729b7536aab53c9604518015b0732c649a1229367848127917b908c0444448a0c80ce0d59e61ed15a9b10aa544d160413028a42d9e2540ce25ec9c0ac5ae8230 []
private def s14 : State := ⟨[4356,4162,3104,800,225,31],(readVec13 [0x2a01440a10502248122090848222811208882901440a1050425012409103201880c10540291880c086022901410a044a02421208,0xa805202841410a045012601280910484240912088844222090a08484221a00c806103041810c04580]),(selectMasks 0x376fbd03fffcee3e8f80 initialPairs)⟩
private def t14 := readTree 126 0x20069520003d04003914924190016188016182016150016148016a51110058949121005894919088992aa99999112aa2cc4380b024bb08aac6190211d01c4d23b65d30dcc3de53244dd3912645cf050201624c8444c9dccccc8892190054119c56851c8d4249e00e2719296da252269ef28a62da50eea4032111328533332224445017054866114a738b0230c2b8a6957c57196479568a9a283429b901cdddd15552190ccd2059cc0480858aa5c568f240d019506e324ade291a3166a714e99ed6a65046b6643111444373579868801202532ab6118940735a048c7b659a2a96758c49539ab76948b961dde5cd0444e8e111505a6004825d896df0690e01141a0a12a5ad68e249ec656998ed0c9ed650347723411133324491a76685701809252647116b379040b7896ca4ab987285c6a923a54b35cba9a05514c4888844451cadf30d31624e6b1d80256c8e860826184d1815ea1d612c232c8d1e994986ae700c400b0c100b0a800b0a400b42c54d24ee6724a4e8ea28cc5108880260630a96ceec07184810b3874d02556b372b4f93436845197340060805854005852005994a1a4cda9c95e9991c445555110ddc0480a14d18c45409219c2e6e8e71a1ee9214b2a6de2a6d8f26d2804880135344431107454333015626782ab812707c4360451ab89b95292a57b34b9673c89a9010591d899111614f0490cd80680a1d4ce455c422d0f012d7224a9aea0a59d5926dcd69eca400a800b0a400b22924462226ee444667493544a2b0ea02c0f0a8d834e465006900490b34d974336c8ad6f393787286f7381a92acc4199a33888b2a00a01bb110da8c181c3c8544a5132bdd8cab24d4154c313e52c60482886262442f266c9192d156ace002867665132b44e2a0c856e80b030f46c5408af651843bc322d4411b338baa19980c822899593b3385441d01be0d2a255ab10cda144e2d31da14808d6822704886c26ee8a46602a0ac45331822e068861098b2d56510b74d356e578e66f513202414801624331189dc888ae009e6c7204446a8000e54d2e185b09d1c840ee8c165ea1172501a25195da2e970a9442980a400b132b9990445773114c8666f4f2c08412e6c356b1080473780282af528e4cd4902ae2d6b4c642b2c0520058957777922264529c284438a5301409513686729702456a02cb9a86c8a7531c8349a1b543b629412492492341b3566555344651774842220120218379b764b526045063981ca7bac7483c96aca9b8542ba79a01c5dcd14ccc8955500498c520a2dcd41cc18aa4185e922e6855ee611ab1a50a62de1835757341333354486164501204817263784b7360aab59ca58b9ab4b7926a29c15628c698e150ccd49d5555044521d9100d81b2a4854c6cc152690124a9e1af32c85a1e6a49e2ca32c64086905544487451078333450132217623a9b5764308400b1693ac9587568a9a81b764bca2902c5e4586506e40e014190260ca8931d62dcd95e62ae6058410c95d4990f18006ad2409db2402524114445a8917b725383013045a66862117b450a80935b9a2767c9263b8979a2523478900de8e44cccdc854a5c8889910041255920b296280c91940c72e5d6e15dd866a05ef21918e6e500c800b0c100b226ee6b2466688228b04888602c0c254b14e36f269009878c76a51236eb92c53144b694d39203b0b8cabad51aaa9bb21c121b480c0231195d0ace62b05132c9c63a25cbc0ca5993d5c31e4da4c0a23205a965c9155144990cc92405c194d0d2615af29808ee2f06609d172ca699f2edc648e2a658044135580a87344a301567316222948c765408c051a693b272839178ab9c8b57482282001c4a4920c800b0c400b0c100b0a800b0a400b5284aaa842228888445342f06b0cb602c06f04ca2308145720930d476f8eb2795386d514f7924a699740062005860805854005852005a1301914886324440666239222017531545c168338420607bac8361ba799ba758a7492b6782a94030402c2a002c29002cca402243687a433368779194ab501a52410290789733b6c3a618b549ca74ac965813b5c65b2c796048c4809844555e2219990daa4e81610d4124591c6c8e69c322c9de68189ec5494426200a800b0a400b22222224061084452ee72828b8d527954c96aa2e7124520e2608b4d710a2ec081750aec640c517301a998b40b33322bbdd2aa4c452bb80811a10161bd2b438633558ca2c1dca53cd9560c54da2cb21ce000222cad28886748b0f2cc4448ab60264f4c65814c08506d2112e8b578e39178af1353196a516e93c24924190016188016182016150016148016a4a6564222048889110ea280b1ccd2ec0518d855e6a0a08dc12c140ee99f2b2559d4627285dad14ae70e900c400b0c100b0a800b0a400b42e4f524cc6684a4c8aa8ee5108802606312b6eace070c4810b82c82556b35792ec8337445077330060805854005852005990000025411122223cc894234856c6a5ab7760c50912a23181983ba4819034957b4b7938075419802a002c29002c881088b3359a91145d580babca200ba25a9948db0b042101e05e44ad43a1d4bcd2c1e34abd131cc090a0a12651119c9ccccac494a29ddc8c058120596e0e6e909c1e40eae4b228d946a56f146b1ac8d15e880a400b120000062226482c764d0f148b3550eacec06b922908e21246e76050c4cb52713824e163182491a43c1889999a14cccc3c42115300a82a0b34c48d39c1021845e4ad3ade238d59353b5a11b2d94d074c8228888e42a4e444c6602112ae670522340846c08992e572aced5396cb6f14cb6911806400586080591395311333348a6744401406912528981753406433a687b5692771a65ba2984257a840d999a4ce1e81044dd6108a6c05495e2892d844d8c081241f0e159e6a6d63271ea1092e9a400311166543388875b62a990152526443818b1c09230906bc7a8ac537ba46cca74a93478c184442eee96551558069899122e4db330d4049ca1e4c56c583211802a1d0d4a2694e72c9e90e69e172e92a0 []
private def s13 : State := ⟨[4162,3104,800,225,31],(readVec13 [0x1480a2050828212809204881900c406103041500a40513101810c046012901410a04501250121090448123011108844412121088,0x4c02501220908482240912088844222090a08484221a00c806103041810c045802a01440a1050428112409104842411140890444,0x1500a405082821408a02]),(selectMasks 0x37efbd03fffdfe3e8f80 initialPairs)⟩
private def t13 := readTree 192 0x84400584200a22a2100162080288a9400029080029040029020028c00028880028840028820028c0001888001884001882001c282900142880288a4184014243200083100083080083040082a00082900082880083200043100043080043040042a0004290004288004310017ca450800a504014450999998b332b0888c4aa523a41839021281a431b0dce48d00bc4ad165dd63a2944a933c5d3c65d29a35cd4051000250800250400250200285099999044451110888c05415a285b085924c08126960def0d5e72e2ade2a570e49eea1cd2e2582810011264222264eee6666444eea802c090a762e2f2654052185134b68d8d18936b4ed8b494d2b1789715382222a211111330b3b8bcc2b0288419952639035be3c8320cd429de5d0aa49c28b1cc55d953b425d4f0182002150002148002144002850608010540010520010510010a2002a9448800a25228400512954d5560444de4dd909e9dc8580009455e867252e2cb1d8e016a525da8e12d18728e8e11b0d325e7032224211133359457655018062372125018349a094597a68b59864b7a341cb68ba974c6ab5941c05845155d9cd110115004c88865e852141ee5181d5b20ae8e4dae16aea561eea24d920f1a5044444133377722235863012095462b43a387b02570319a86cb55a16b98c789c6a1a26457989408888884445919d62eda102416adcc250ad84a245e2707195d28e1602918d47291018d5c8deae600c10020a80020a40020a2002438784e310aa8ef0622ccc8402a06696ed8330c0a4f160943276e9032b4465572ac5948cead4e53005400085200085100099415000414800414400428800a284014a512200292100511450800a50401445255355511113963861926207404225a52b1709b1890c3634b58a97ac6342b96378abc78c114a869a0a8001d210014a1001ca0801d11001491001c90801d09001489001c88801e8a222200901189d3200a44b834ad28c11ab3ccbac591b391cb2c52a2533c3b0222222ca8ca8ca913336e0751240ec32318e712e86c84174a4a09746ca8c145706b45242b9282a9aaa915088b332221201880b1db42a4900dcb40392bd1dc4e1d4943da3a5164463cd48b24a0042422acaa88c550f2a0e20286864f562b2b8c81570010ce64b3590334e6c76d0f38d44529973005400105200105100119448800a25a844cccd55d1d91e24484054150a0c0628c5d69e582e69322c99909ee6292d5aa0b24ca6cde583446311153730710680152542384a4171b60309202ba76589978a6bba894669c3395bc8c120c40051284900144a485100144a224005129224400512914200289491b88889b231999ba132b00c012ade0b530b1c903d01a46295cd3a44dd6144a53b53a4adc91dbcc060200e58000e90800a50800e50200e88800a48800e48400e48200e84800a44800f64cccc0804549014ce9edda60219e095e4519a50495e25a8d66192aa0d05d02c0007484005284007281007444005244007242007241007424005224007a2666660402824d4a66ec08f2a10d3048f22ac552290eaf2b0c8b14630694ec383444320b25a91020cc80a9a194dd44c086393830b21cc2b9a50bcb5bda9522b65191545e4a0122c226b046672c0a6aa02484835382a0ac700f374a9946c4f10c8b8ef7912d0cf4926e573281c88889b21999c22292a80b831428c0adb39d2049854c392dd212354c3da55b4c3e12994dd4a06686664444ccd0a492eaa0e20282f6c7304aad40a4126348f317590d2855970b70f29492ca72c088888911129ab991d51c5843022a33e0d094dac839054c1de53229b243cd9d394dc3b1920ad4c00b0aaa62226670c732350028e8444b4b2036e60d6066d0854af76d18e945282f0d4d3112d6b2c06400786200786080799711117222544449b6221310340a65b8c1202154b099817ac638b56397c83c75a989356b264a8981cddd5864d72118445c9e11109805014ca8c1c6d9e15021b19ccaf2a5651468caea27322a5890a56a808863411196786555547a63387a01022320b135c165734b093a97b2c4646a78bc96514c849ab7a9c5a011120028922221111333651405940348b908aa7607925c1353929132b6475a8c650ba847846ab18cb4172c69c032003c31003c8aab2840b999c50832809a1a1113cad53cb1c05800c33924da340abc560b965ab2c9a5c50190016188016182016651c3b98889199a2a8a3cba15dd80b03294c5ba80ba1d8521bd34c5939ae544a150e342a49451db564f048401618803018203064c444e614ccce109c5c05820a558c072e5d4e60128a9d1a1e284925d2e9558b1250ad6a3049199999abab3a8c13912a2088bd454a0804024e191d25c8c0d4952b8315e3c65b2ab5a53bb2964091b5d20e32ea4b4a65091426644026128ed6caf00429478414eb4372c906934c2d364a8f1650b4d2009200b86080b91a99986575c8583169445010ba32410298487354a0287391c66c5b7357c1622376bc94a6590030402c4889144899c422238942c8c821832b3e1a92023b9c0564dc4b511a92d08db64bb8dcac435d14a084900144a428800a25112002895622224686b26a88868924d004a18c2c3428092f700f728478f6d152a46f94cb2f1474a4e714d93411111108b2b29a3583402d0a188439590bd4c41d22b0253c99ab04a3ddbcb22e3b190dc608c4ccc328886aaeeca602608a44f14ce028c94077736c54f90722f0a503872b314b57311c3a3baab59148c40bb64c808551918813c22db8294ac1a0dd343b43e25ad9324c9e249a5348088900144d088b32a13999b392a00a82a1948b8983635d5481513a42de5b9452649c5b634a21c5cc60c6ac4e886302a02808a644276d325408f60ac6350af314aec6f2d190e45098cfc01b43d9aab8088ab52229b80a4b1910dac086342a054513acc5233d98ce4b15bc23e199654ca180800b40800f40400f1100051080051040051100031080031040032505200285100511424800a24401445214400514200a2288900148880288a448800a48401445228400528200a228c844469aa24cccc889dddadc0541014e45e84c90a40cb192ae5621d5932e6a32dd5926309a992a32802411116a7922224447c637015030251917a248402869cb37a78b635c9b7a3895695a468438bc980d044451ddccccd111e54a4058082147065cd1d0c2a1a694b22e618ae971dacb16b21590caea66034111148753333444ac7c6019050261b1c834a48033a9b7652c8752a9b62596b87aa8644235c980444444888898d94d6698e520c214101df2c588589642c8e2e931e64d522e9e27298e8e1d6c509da78450800a5040144590d99904444e24d11565580482009685944e9d1825d8e2dd2a4a2e695cce5f22ca9ead2492166032111127773332227450160302851a177382a0426894ab5c49c5ba6876b495a954846c38e0911110444448c89cc55ee4a25e814c251a3190448a81e804ea56f2194de5a2e9e616f14ee19c9931e88422220000086a86ca444b08672d6aae5350304e02406e0cb8e6c907537986956d3092254ab6994cb196d4c32b321c389112c0bc1dca22009018195b4b43e125023c28d1b3c8c53dac9a62b0cdd3a94aa34b088900148880288a24400524200a22622244444b0cb4f28d02666608a100f964304704720274a9712ceb2ec99568cb936f494c23794f38111108888b2b2bc2342ddca055118048938dcbc649bb2a1d5c429b2603a42d1b213aa98d34906222724aa88866eb0c2ea02808044f4c32a296616b72f50ca524b0d4f66d6f13478c50995242428800a25112002892444111112223655866a8942875504309678b146142506a057a8c593b357b9a8ca93bc632a7b82719ca414689cddc8d5651051599e2806416cca0da91d968101c8e455da072e1912e28b0adc64e5b212586b20222aaa58351011176599439408707a263211c894b157c02b853b6a7398560b583966c217980d204444c88d22591511d5c980481e559ac1c4509e18114ca2b25a1164ee9ce6b22eb2cc94e9e60424800a252428800a251120028937211166633338455555519742a701409825cb15633a076a3a912b487749ca2b84b869ca78cb22cb95a40444446110999a11108e95540d425c9e8405119966e9ae25cc9a894e6e0dee2a4e8ae1d2618658a18a199735447574534664580160302269ba793c648082153879a7b1a6513b89454c78242a9b9804444888ccd9a11d91d92d95c08c10269f086084e58c06252f1d6961e6af10d49a99631d92b166075778934446981b9a5733365014040222ca713a43b803952c876b895b16a2b19658c7655a43b9811a2213bb2acb1888aa5ba1129c00b040190d3a0bc291dca5b2c93d41c20e4b5645bcdae5196354ce10e848c6ea22f2ac74e021730c84207229208b8c50f56c72a5146e8f56a58a26f44a710003 []
private def s12 : State := ⟨[4162,3104,800,225,31],(readVec13 [0x1440a1050425012409103201880c206082a01480a26203021808c025202821408a024a0242120890246022211088824242111084,0x4a02441210904481224111088444121410908443401900c206083021808b005402881420a0850224812209084822281120888290,0x2a01480a105042811404980]),(selectMasks 0x37efbd03fffdfe3e8f80 initialPairs)⟩
private def t12 := readTree 230 0x801a908002904002888002884002888001884001884005729052002890c80020c40020c10020a80020a40020a20020c80010c40010c10010a80010a40010a20010c40050a40140a2014f28a040504a2840051284a0008490008488008b00004a80004a20004a10004a08004a04004a800528a60000a50000a44000a42000a41000a408009a00011900011840011820011810011808010a40010a20010a080179851000250800250400250200286544444ccccca6095d804825518705a0e5e8140d0961ae9cab2dd1a1e52a1a09d711d20e640282001281001228a22228a4ee8884aaccc0320646d182c2e8e18b740924af47175370e548712d124cb4a6517282221a2411148c33bbaaaaa8508091da422a943c83d833b0cd59c66509a5cb4c351de3b11ab13cc01440282505100089414402a2520a20021282880584a491aaaaa9d1119c8c4221222b010818ba65aa0159c02c53390b653cc45c92333d4d9c8bc352b9ca4d0882888eef6d710aaaaa024054626f28a0f70130ce8d46285382c518ead6739506ca486d1c22220a199cccb3acc3480901328c6024b9c92839d20adc65339d3b5c5d0a42e3c1a921b470066626844488cc848d1204eaa622f526805080cc156970b34d4e4b038b6f316d2e232775201111110888b232885b2cbc0651ba18121450acac40c8db201d3cabd32c9b5223b05ab1e394901900101820104559998d444554d106619dc048148c9ced8405d592e82721e69126b1e1166a0cee12598b2a2480a2002132f540222672a626c116cab002a84884cf9466386a13400b714e70f22c4b704cf8c92f13056f2c05100109b9368785969388584444bb10510a12727cb8984ab0c604593a721634c83a56726925376124396028805828800832001830401908888800021ac402145ddc4492d53bb10c8a305ac5cc982a39d0a1a863435129b91a341b638ca014400225655d54b221898c4445dd98e1c8c04110d502694585e1aec2549aa1eecc9ea4a3269b2caa4de950e78483100144a1240051290a200289444800a25224400512a0444451091a269488ac884cc0d41d5ae4c4810e1e8710072965da2d96d0b25ce1d269a2f09db267032111137733322794590160724251a19873a7026096984b5ac48b596ca63c5a89434cb58e04444448889919c8dda2e542a0d0032c504a6629ca591a0d6c1ea158d15f0915adcc8c69e401111112222656525860490ca47a30c916521948792136570b8465804a374b328b75237a6900310058491111108889ba9e239ca03485d24628149398c3e54cb0d9a42b53b40521b0aa281b5c2a5894a0c8d4e2eeaa52f322cc8c70e8026068a50b8d32ecb612e0d6468359026950b850f502528574b1301ad402bda22d38888144999400a322b10d0409dca181e3bda9353cc1544bb5a95e4e289b4a5e4c019002a241115846599ac284508ce9114c05e28a08dad0404d90171522ea48df15e6e2ab18d6e25ca49f2a68492111111a46455222222396b7403508a67c50121298b954a49b34a678b3869a7c894a3c562917898004455d149ddd4611a4058cd50ca8a45c2c580322dd5a6d18a52966ce1d6a10922aca20011155472a68861469017335432a7418052600a582763948a629bc49bc2b186b859a8800889c5c551ddc9a11680a0cd50c68589c2c812981d1e259612e55a6ac4655af2630d62848232f2eae86ee430a68020c84c6460a2f14570818f6e74ad383169950722d6a4c5369140ab3b20b19aa00812992194822b0d185dd41328c3a4bc4ae3c23e4b31c3abc08510014490050490014ca2440052240142240053222222270aa4c888688c406a0a4f54322810cae0d30ce71578528e47375974d136e508a43202313bbc0a21a888d2809821a915bcb884222863131d163cda8e4b44b5a54c2c29d34300aab10cec02228a6a8602c468e442f0a2112f415144c8f4772d6a3266d30994eb3687142541000e2520a80140a201422921280141240141220143292228014224014222014328a040504999199b292ab33888ae646322201084c3a1d1e2a30a80b853294b9d45d144dacd25b3bb5c620c5ce50080ee2e86aa888466a0732030ca425174f2a98a0680e0d42730579054ca2f75096c727358d2411200a11100a11000000222227646582cb817915a8b331960c20789c974048165b652ab45431a74ba7362364a9608880504888888800001ba9b462e4315c493d3d9a1080a84bc4e4d2a51b9325ac5b031a1462d9a532a030cd02444442a8a62228ea6ab36f18d279596c00524ab638132d08a9060f4ce9156109426d4e910c2e53809200a09100a115115084888666ef3322aaaaa44e802614c2cb01128a6560f84963538ed6b499479165224cf656c8f3c33bb811111c9dc18c30b9280ca322ac8e138131c305b84e5a3c49d123559ac0e52d9ad25c80244028252492771744234888662489111310a502973a60784182606b94cb4a23599cb115c372ca9653157b896126442218912da2128c05d54e489d82622918301212d44daad4d86d5c8a44de88deae204111323334422789464901507513263c1a344082b0989c76a5b54a8679c89ba624752b8c104441c89d10d55e16404d90c48a6805cad183020a0d6e9da60d5d5226aee9956b25220511156663553469a4746601205213278019645680ab638497a9ba445b7833a789b423ca8e084441290c88a92181cd11005664d8c9ec0590491c1b0969e25ace316b2a196ace1d2d64a405a11111798893000007859438276962c1043109458a44a356b70b7159732a6ca2852b617901249143cb1b331111998b9c14c42ad80a82b8a5d361b412821901240dcd3e523cb42e518dcbe21a355ce0ae2460706aa48034ea8ee032ca8465370f46aae148015882d76630d5136458c9307516d1c10000888891129ba9db3449ba555cc2183008b11d049122dbd434c628be2822dbcc0b14c480a80e22708ea22acaaa6e8c03044c865216c22b140ed4b569306a6f73553688f472c79125201119a19b4ac1a5088b3acc81283a1308d81218b5044db62b9a455be21e13c52c3489dc3cc80f28442488ea24ad0ab246c026086f51160c84a9356c054e370c6aa5371439294f8cc74b72005100a094924aaa2aa714868e44662665724448802810cad380a70e6540e964390f356c313855378f52c2f66cb19401411808b1a480d513c912180a2aa1b2d63950c81561800dc140cb23cbe2c31b5e3c13db4480f0e60c2ab68a2a610e8934028446a658c0ead0a8172cf3034ed59069525962e72d093795203433a88ad24a8aabb3394180a03a191dce328b2b82181540db1d4495bbd954c1542a9a54c8155546ec2229892b10c97678e0a2104a4d8e1527037817526a90cf0528876e2d2a4ce6c426928211115cc876b000091b8cba2254822363907510c15c29b51a947863a478946206b34a78a36094045e11dcda166590c04094d89080646e25d6d81d158e2aa150e6dc55328ca69ce0049249248c848899a0ccd11545554b20a40501d28d4e495acc81d1a8adf066a16e5e31b1ee29186e5a6a16680000005454646977c3916a3728210b075193a7928546138a2648b533b458a744285088044444490c889ed112d95c122a0e54c05c5100ac2a49aa19e55e2958db248e559eed48c638111111333522a4244a2a5a0850574638cb1431260ca926b289574679a98a379c8b614b3790044440edade40000459d7290a520c962a544007151cd1c0b0da9a0de5609dad89e4c56da240811762234886666091349701a5a543208b162160782097a9453bcb756ca927c584329b3c9021c45954d1e19958044d25406c8d64882f0594581e24109e128ef2d4d29b2a4e9d21a728e40522213154543994a248875370280367c18c0291a583096543269745cba171b3a4697b16ba59414199bbb94420088842c9aa100a3134dae5b98b9405d0502dcb412509e153e2cad325a2e49c90e2c668aed00228ac0344a648641283662c0f78d0ed8a8534eb1912b1528f26b10032292ac331d9a0888babc299a20084924b10dba8e53018421e1b53dda9453be4143da4d2d149cc0909400a09200a113811114635c54c455927340120245687b91541320c383859cb67a276a98b8a7a6b469a7390049005048888d544800039421b49bca92430a0805b91ad4053b28cb1423daba14b292628c000aab0cec022286a8602c4682e45350a312f817004c8f47378b0677308d4eb4e8704241500281440284524190010182010150010144010250028248028244028e4ccccc961509ddc4451d16599980841228a6cd159c6805c20da26e92e1a5712d5e68aa4f1468f2e700c80080c10080a80080a2008124014122014620000222230c8caa272b044e4d4728084e12250b8ef003346ac25726a879508d1758a77532009100a09911133336272aa573592a5566014074c825017312590a9b6cb76458473b6825c6c3a8924ba896160600cd0c889dd0e416ed1e955405d90d84a420cec9141d60b2a5ad06ae3252316a585f16cb2a680a2014128000001a65a0e0844445ed64e688895d2b19520c5c06499cb1e94166c625aacd18eca29520ecac2068000001421113747803494a66525aa3726159074015688b09ba3342c9876a92983b4461398e12400000048a50b6e24444d74f8222ac94756710ce04964e2c32c18ae7731492eb4b22a8739052103380000099088c2dc4c2c3b21a5295b392085980a34c0c4d2bd93e5031e0941d5b8294b4412622224ccaaa64ab6ef2506402088790c80c2ae2cf2a06b94ed52570714e457075256c8b201290aa9953bb4ccd999342008265a89383ac9c52b38545c4a3289a45943e1c95b1351a460906400306080305400305100305400a05100a31666665755122249748544336b1777882312050413c6453279878a06c6ab49950acb8bc92aa9b1c82ba7ca802880182880508a0a2015129055551a3999c901b0d94b911200c2b28a2c551a499034a605e3b632c3d90bdc18dcba61b4154b024444260222ce728d6b287150d34a0824e643609284f84cca70e116e212ad4e0b0d510514088acd3a4a800438ca13e1b45b1a532082c2508281d0d9283c91c543a94b01b0ac4018200c252a97311119eee219dc900c4144e4a2eaad611d81b120e985648d09e55e4d8a1885522049ce9dc065a98aa00445132221dac8c05950dd56e5c611a2c080c06ce5ea8931a72a4a70a94d90f0a78111117996200000688a2423578c46c9933110059855a356480b74a268372a627b3049618e0444442dcdc00000958d8ca52630962e2444032e4d68990854ddd92a2d91d49d8c2ad4e30 []
private def s11 : State := ⟨[3104,800,225,31],(readVec13 [0xc046013005480a205042811404a014a0248121090448124051808a044422111048814242111084841414209104482140c2051024,0x2a01440a10504281124091048424111408904442210a40510284141094049024412106403101840c105402901440a16203081810,0x2a01480a1050428114049804a02441210904481224111088444121410908444211a00c806103041810c04580]),(selectMasks 0x37effd03fffdfe7f8f80 initialPairs)⟩
private def t11 := readTree 4 0x81400581200081101332805803 []
private def s10 : State := ⟨[4356,4130,3104,800,225,31],(readVec13 [0x281124091048424111408904442210a40510284141094049024412106403101820a80520285880c206043011480a205042811280,0xa805202841410a045012601280910484240912088844222090a08484222108d006403081820c086022c01500a20508]),(selectMasks 0x376ffc03fffcee3f0f80 initialPairs)⟩
private def t10 := readTree 523 0x92000c12a8100144aa40007a20007c04005a04007a2000c529062002852006050806052002a1490a2002892006091006090806092002a949122002912006111006110806112002a948a100144a2a000c129190888992aa999991112ad200c83a3100aa8e1bc5993384c653b25c3da34d64c5d62d4b425aa1e54f060200e58000e54000e90800a50800e50200e88800a48800e48400e48200e84800a44800e44400e44200fc48888040c8c5e5090a0299ea025455224d9da61c552aa5d05d590d5ace1d02c00072a0007484005284007281007444005244007242007241007424005224007222007221007d24444402604826ae4314ce13093403268ead0d092a6f4f4d0b2ac8734ca4ec118888d4ba9111199abaa3b80b04a130e0bd196484183cb2da542bda434d44d2b5ad59c2121c64d048222248ee44448888aaca60300a72c382af048e0e8415318cb6756b46cf356d19506d3646f373423211113266333322226654019064a510166237ab328708a9574bc79c458ab8bc9577854942b898111001491001c90801c90401d09001489001c88801c88401e09908abbba0083150a04c0bae51cb58141d2c93243a151c2cc149ab21a49babd044401844201846215a1c9044488a51112c49999c04c15d6f2a0858ca900902e16f29ce529a71f2455aa4de2e98e2568022100c12891001449332331408891113a43cbbd2d200984b9a8d338d613401405c3e4aa559a42b5ce48aa55e21aa195cd00222222a4a6b0f3044874e072108acd2430a39216e540716944cea6f094ed454e6c96284b9242448800a24999198a04448889d21554651805c20cd6b1946589cc0a02e5e2d328dd2e9a272706952a5510ca2a7839111137757333854584012059276ab1c7183a0390b289546ab4568c34b8267a469c237a900444444955548c9cdec91c28c2e595a144945c8209d00eb2d1a268de1ae522aca5e9050dae4812200c12100c229248c55cd8598cccd129b321556d49e405025c8a81f1960dd8310e584a62de862eb1566ea0a86092ce52b29061662324254533774666015041239236a26b580035b81c79a4b741893b9478289a75a8b79004888510d04445d990ddd73164f29e1402e8a51c861a4648e1da958c8121d02e9994e8211462e607b7260111366244066a8a73490145a33291c761ab64056405b89c37278b2c9c18b278b952ac599a04888550d444451e4eddddb120f292580228a55c8542060ad18c2a554cab25ed52825dadd852e60117a38b576222559999428a68701203634c1715b9b720026a83bc5748c1564893ba6a84c7293659c04840304a1440051291120028949122002894111232224444333365899659017051262b1329a4708c340786ca5b98759cba69ac3ac8b6735ba49e1615d088492dd8cc5955404c1190a4c170961242cdeaa2c5cda5f2865ae309dae6a1690a24067a8341113334445a966660120a73294061165340c48ab7c59a2825ba879cb4879bc5623b5940c444ddd1ccce1211e5a8054104956185df1cc22a240a531a96e50a2adb1ad1eac8f08e6e404e2e4c03446cc4880cd32e74030a6865238ed536d40ac80431566f918a6931784596f0ab69392c1c2c1a088999a21280c81d3c3ba0c58b31812a04d293de312a5cbb0a14b61591d44204e8e52222444509332e8c978026096a6b42f230c560e52070978ad588b4c6f0c34f4cb0e651530524bb4cc422bb88a91211aaca300c01899142e0c9042ddbc8251bb62db0a1d2dd31235e5449bb54e090a200289488900144a4c22286468acc8a7475492d90c6402a06e5038344d4c61378e08b8f712cb6530e99497904ea3653715442aac51888bca199d3b34300a03a913082c8b5d1841ab93d64c25a4c3935d40cb21de19236490cccc6868e734a8a2aed3002406305160d8f4b6812a6c583530e952a70f794f785036c492b2409110a1a208889ba224392b1c95d3aa805b1224e0b4c0cd51a83db41c533abe1d403190228b84c0e56ec022246cc880cd2f17272028a4665234ec370d20ac816590f4a6b71346f983711588f48a5343dd25509331a220bb44423b9b280982112acd3e54033cc2303124e59a8c95be58c62ce5099c5b2ce0844908a17165121d98d991e4dc0541048ce98709a1640116ed8e1d26971ea6e0eaf0ac62a5c92a68256a47a8668511533b54501803143298721a30659630b86a479c25497bcab419b24c7628e02840304a492492492492511111623999944433333210240a5774913680915c849062c8a7b52a564887ab6c362b851ba799a1090d11454d5488a1545805c0d90dd0114694a0249f066ada08e6daa2864eeada5e15b24a40324344916366222555550160b347a21459c640b02697198cab367ac2881b7a95a834b3729014c554a6651f0ccd9999c0501448992d5a60f0180d6a2c55da50dee1e6290a849e2ca2a4e4011111173748856b2222a403095985018127a286cac0773b964583a4263ab47b634a94275192154555605a120ccd12255c04c12488ad951a8e1c1cd82854ada5c523259ee2a865f2d64e924835111136833344457669014035222b016b143a064a5a672958b974c85a89b728b797938a90103bbb9a08a22131850a1c1980b2b92964c3e0c321838459dcd2e0cdd4130acd41b2594a5394cb0a822e2b12a66892e0260a2465504392d660808cd157249752ec4aed1390f46c975080911110998888abc342e3a3e5c9cd35b0049941910e028ca52bb0245aa1bd045323a2c5d230dd4d06822226aa666688b4aaf648e02c1650cf002aa346f00692d37584f12c856f136d595892846f3304441bb92ab2213888c42a4a1ba80a039b10b4c0bc52a062382d98cb14d59e6134d5929d35a55acce09113b58d999aaaa20b154d11200983a3ad45965a81944a9864d40bb58a5938d344c4b625163cb4c04a4c82288874b04ee44021366a6d142582e084c80f276b518c562994eac712b4ae9311420a21098910b12a231c3c50ba80041a11a493594528bc851db3d930a9c84bb2a2cb544092664a20888d108469d1d214c80580c54ea6e461c09a61081ad1728dd1a1ee971e056af189ee0e68676602133378810647013575422a34681b63709c0176524a9291a8b8934b98584ab78812000032423327813c60708964158ac56712903404391a8416275a8b975c2a4764b9295b306ba9981a598048ccdde081a51c08d51d0460eda0ad8dc25c0a59452e96caa071162a60c529d62805983513335411108465014756223a23b11073c980a9586a472b9a7684985ba6b42bc78c1249561a444888d11dc5e922a98d404814d8df2d5c610a8241163116d86e520e0699e5ae70c9a8b1e68314436733375677554660102514238ba47b50368960761a492195b8a8925b7b8a39ac28c299110624ce61dd598a681442c988dcc3211ea5810f256e04c6d0aa561d1a9d4858850e30763339bb541164266ca701089892410371322b6760a5941a742385a5b32456a877a95b8c11246155dd844d1d0cd540540d88c8a01065e94c119669059deda629e62e8b2a254c9aa3049244cb24c2444488e35511129260280cb26e413551852e108d4d626b8e2a96c71956278f6a86b17303bbaa309d1aa9319091100c8229c2658bb23c190584935462cc2a55dd4b2c18b3994dd4604222acc6aaa88b08e6880320626c4ec02ad70a840b928f447165530cf34e56f1291875183b191199c208ace32c1b8085cc512081b89491abb03ac18dba2b449525b2535c2bc92a46118898662c3270f0445260a216a4ed481749126410d62b30f7586eb12d4826ace8c4287183339baa54d88cd32ccc200814c11908230bb184db6211c3d2ca2a3c61d632d98abc5aa46088911604955a1cc444eaccccd08a005c23194d6d046d14c2430a631a9d14a5e2ade2ae5aa499eda528084566755891133436455010a212320954168a5096954829a7cb736ab8b74314b832b678c124250020244020242020652445002044402044202064444444e91d55c888888c0d015da2ea44b05a9401660d91ee921cee66192adda8e504ad66402220102210102222222264aaececc00f20b4e48d60282c714af2b26718564b506e96718c11484c8643101108080930111186334448469401752432271b188c530a6409a357b86729a9c86ba697532b9588119999a91d0cd4444d404c161488589869e51400f2e521e9e268c8aa5d2edc60d62d220122010121010224e6e246468822ab0ca4a8032068cf4d20e23544c968e3184b2771465930b4ad1724b7071c090808093663844358011178c754501425632203b61c994057a64ba8532987ab1cb7879a6487ba58e1a645ccd51196146eee89980500a148ee4255c50ed992870de19c922b288671d71a0e1ca640418800a25212400512921440051291120028946cc2cc6e26666894aaaaaad390480280f04556cab92680c086e2f053974c2556f13439725173472f15481c1998cb94cb3932222340082a09901c9a55c4ba65842bb165d4390b452db3d2c90a924dac909999898c4e0e21564ccdc4a405425892a2d8d1d62500d41f2e84a506722c8a871eed5e89da26585545556614334971301209478285b596373803a014a789252761a4961bc7ba6243586142434410d1111222aa8b4c4b80b83229a95c2d6613183a01bcd0db60cc31be5dcd2e50a41a15cc04444442aa262e6828c0a614f12ed6a42a502c02e0749396d0870ed357148d3648713102526671133385577715a6a254301307424a9067168350654bb2ac96852938abc2ab98b1893489b9a18598050dcd51161da1404c9d488e46d802d0e302a48691d96611a5d5e292d6a4e25ea28488900144c4344ca9d51bba2223d1b4082881c315e4c24ba50813d829b3d5890a9b144da2d314ae3091a4b082884262442ea6ee872d14e8b600328c6f0492724c24b410750eca2f140c6144b74110442c1b5999a288884c2a300a3a8911811c0de39855e0524db2b932c53a4e534dbb21532c7091120028900002332225472485c7c415936a041713b093c9260c92a65417a8b5418ab677538b18b260c5960ce21045510dd061d4c0580c948a99e046412291c25a91d6096e8d9f0d65aa6e0b26e205325111324324098875906a124810395018b49a79a5324076ba26735b48b637c46b158a0cda1444d155d9d444aa8908960ddc06412cc8b020469949c2ae21d532e58f259158ea5325ae96af1288485100144a2240051294d6645313cca225dd999b00a80a2935b8e5c1e4b209a4852c3964cbd2b0411e5bac3d3011a4a0822266688844aceac024063064d122e694812056f4b18d36b0d8f752a9356a4e7570c1aa2988999c2359280b8423123082d8ca9c04c1d49365ba1244abd33d32d0993d44204222acc6aaa88b08e6880320426c4ec02acf0a840b96934471876f12934e7590c916751841a5dd550b2ac34393c982886293cbd01aa40d38435a44e3189129ba56159ca5b310a1c60952553536b12e22cef0a02193086420af24292e6c046918acf4546d70a8c8a516e756d1824924981599aa888cccc145cd91308804a14515eb18e6c09218c8269971e2e1069e71ee568726cae50e68462666844433511165801302152253b61c9645003c98c26a7b79a845b73878a98a4978a211a0594e4dc44591589c0541890ca8e60470322cdc12da32564929da69161ecd60aade30103329648410228b4373129507a08b94322c17b5431a9805c67687594a60b64753ca648c0c459118ad5221e54c9100541058ae70861e6294150cd2eb1c996ea5cd8de60b05e1b0e300336a545890111834355470157874221a931bc65300c5ba8194489c6a9684a262b752ba39015c449654e510ce108a1d228041b158caea44d0414a10304a1e98e5b2d65dae92269ca96de484544536657711143554637010837922a29411a06578c0b54683a2576b399ca42ba84b98390301001681001c8a482900144a418800a252424800a252428800a252448800a252284005125222224ee8e444508d398ca920300c64b638e3452e12193166cb48e86d50b2d4a96f508b6686f573c210888a132a222111129ab00c059a4c00ab4a1659382ce1bc5d33d1c2d3db4e2c353991d4e4a090844450955111088895cc06014d25f05565098082a271da8edaacde3261add69a8dc8e26e4823155231822223333016085a486c59325a030c7164a859189b764a749ba7962439b86044460488895ddd0d99888d4150245e2b0488d9e818256f1a25290ddaae114ef328d520a46de58111111333326627752a2385408607967841331069a70cc9ba8542ba28549c5ba32954cb14c7b9804444458990dd1c8888d92240dc115d60049849e40aaee70e2914d196632a932da0eea056a3258772a13133155c96a59982223760260b4148c79329580c0b6b58934a79ba582c3761a4176834ab59c1338882392199b33354a8092a2009c54194a0d2331a0306138dcac62d64945bdbaa62c5b93ade54d0888c0e26244e6ed02d2024a700692e9632c40eb55670cb396634af0d4568d36450f891424a10a8b4099abae1d5491124381381a0ade254131c8281bc9c5a354ba8b45e165bc0e354ad5b64e09148885cd391112ab9bd500ab2222180a44993600d53312182ddcbe0c5309ae3db5c4e3be5c29ba4a95102264444686aaac94d48d6e02a0c3064e03254a760b774d0f29988330f06c92970f46c4f92011008888002bc20c9e1238c93d22d9a9c100b303cca3aa59d34122c5b38b451c15003455c8090a2002892b1124893222244445857a7736490160b123571587a240540961ba37c398cb65aacb5c9a38647b9ca008804444001219520cd14524a694ace8d8804e41e256116e99f120981dc6d1921ce81586e4011333235498a7438621777015064562b01438c47079a5c96b828a3b26c99ba3c91426a87901214400512622268510466688890b532c2eaee02e08a64e0351366e8099450d78a652b8d4f6c53179562ccb975401100888800243a8b19428bc94d2a59a1c100c4835caba2d9d34341603b8b451b65382a53c804402222000a908b28648ad24f49566272402500d32cea8d0756c8b674f10e06f0b60c31720249248454444dcd9991110cccc862a540902d5aca84cc5d9012431e94a2e625d972e631eaa0a57062dda70811166654828766312580190a743235166209880b9c7153829ca4ba453273b5492ab748c1844488914d999de5a5940540dd0caac5c842e182e4daa116d70a2524e2a25295c9e8d230811166645728837681850140724323b176909b80ba783549262c5a8b6953aca155a2c78c0c444194ccd1d415906699e1005ca90c8a2c40070ea2a15b2e519166cddb166d6125d8a6e8e5043335552229a7a75989b564460301a74120b3a538204b66987ab1c38c4a589c6791468162cb960088a1610cd7195dd4d1995140986e40468c9e09cd82e854e2d269726cd1ea1592729d2629e509111b5a433586577531856450102794220317b1a309c72586349a58ab366b87a4a64b879a69412424800a252144005128ccc4cdc991a09dd49448a0e640502152aa4ca61ee41e030ad4519c98c716ae1ab2e55da4f29ee682222223348a3b55111740150389637621124a0570a879b5465b6347c89a64ca48265898c1999884514a489c61d914040d500c9e9ac6602891661d6d0e8e5aa12c4d5e32269a8b223061112225463668778656015027432a017218b96a03784a59b536b948a93b4ca95682348c0c444158ccd5d0119645e192805c990c8a2c40064e2aa096925da15b2ad1db166d166de6e0e500000532111328c799747628b541a68ba6430554512c90237468a9a26bc37870938321061a99412088ac3999aaaad5c4b55c2200812a391848ad0b1822ddc534b9663d934d45c3e34ce13261ca0cceeea77090822a602047008a542d6e2e0d8697064b34b093465692ca2e534eb0024924921222221001111587c6333c784bc8939acb163723022190594857634ab04b8a585a70478546b460baa015514048ccdddc4440e595005e29890a414471cd81e92ce196e9e6092a166f2589221acd6402222011000476315867345919a45b37362118c09290743b6a5808257486a365a7b82504a901555e220ccda5c4459c919404c104d0a81062e4d8262d9ea50b20aade72295c9a96cae7164022220110005783719626c591ba6403435271920579ab563a8471486a57b1368825b76408900c4461dcc8e19522118699951dd0054091ccac061ea8d9c263066d15268ad8ad6a54dae70eae4a6849128c92c11112224433b8caa980982a135384c43d92a020acdd31e18dbd23643d0b59bb1d64ca0440220010cce64e28e6574b40a2a685231606d2d058e1082d2ee98ccf53082b60908110088002334e32b12189d4201429b908ac81bcda354c2b8c583952b4dd2392b8442044022000b0f68e4f7864748a0c326c4a30206936af5308ce970a2f2d10c4f0c215082088c43a1222b19c43509b2b1bb80a841ba1480c40d2338662d315cba9cd15b15ad4d5bc95a4e4d09154915d91a0ddc4446d62dd0d9804251490829445a581f19e0f2e8ed4aa0eae249ee24e9a924e6801117343b5995316467401624804226a199a5360c3bc87528b57957346a71587a8b388100088899ca9ab22999d3332221100b163cc5d401a013b25959d2ce3c2e5bcd2c5d64b3d21c6494d064224a66ce8eaae2cc88804c0397315202a86e629904f34ac651596ee5731572759031420c400512909200289490a2002892461362a822224448818845b3777017049237a6884b275040ca59137b3c91b65abc3a655ac9596bca00888804400121cc4658995e46e9500d0d8846081e66ad18ea15de096c1d62d8d932a16c1e40222201100054883c74565b916a42034352917c0b99aa568437bb453a86781b07c1a76208900888804400151d0c65150da45a822cd4e49c48822641952ade0dd0ed69a1d86e92311821e404822310f0884ac6710c826cac6e02a086f2520314368ce194a8c536eaf3746c56b5277445753930110088002bbcb3ab94989d4a01359c120aa81b4dabd4c233a4515bc8d42c093584420632268e6666cb0b0eca2a9324440204847095630f80724c108b56ed2ca334997956b6f94b16d33423c111182728658482596663334a016084375a718b10263c05894cab7967a235b279a9c5464a929a11d95e225e92c898d5d100a40d2604ca18ad821d2b1ec48d694e311f294645598728e20483100142900342840342900150a48510014490034488034484034490015481999e3badd260911104c2cddd83d3209941938589e0135caa50c64c232d0a53b2c8bb2c4ac24dce024401a24201a45731112adaae4e61999e22e815c2148442251a1a64315e88e05ceaf0990c9e5d4850d8850e4812100d12ccc86490f6728e0223899136030a725540c6838a00c91526ea4ae98567236c970ea5312c4f2851d129bc1c108bc2a45a19911008490b025d0bc193411a5cabe349a352bc33ae4a0e5ca5d44cb014201a258d98a51d5d04446a229e98d108e254042d4c209d846292de6e70d950a7169cd4a26dd0cb1a8aa55e80432449575651111666aa3752553884c0108c790264116a5b68872394cb3542c9b7cb93a2b7a82ac73a22480012500012420010ca482a0030290030284030ca4905400205200205080206400206200206080209400609200609100609080651491500020934111134757333344446757201805286c1771734609430ca8c5926b5ba9279ba856a926b832a9b9c09044449e9888891110cd4c0601cda5704e909e809025e1ad6b21d64ee716dd9aa72160cad2503211113255333322225557014098466b1557320b32890598a7ca679b879a64b8b7a46243c9940d04444d1d4cccd111154940641ca198055ecd180d29f1670a29ad6ea49a2f1e6aa0ad08eae500a80040a40040a10040c40040c100412400c12200c12100c82a222486446aaa88894cea2e03012c64e0344f8b281490a87634b572cf925906f0c75784d8f72c091006090806114150008148008142008190008188008182008c4844495554888a12565519d8c0682244dd855590a02c249ee2710e9da25131eacead0dd88ea32600a40040a10040c80040c40040c10045222a4644aaa888f5111002806c2652a2c500a76e8a14722cb4e8d04f536f592d64c9151409080609482a00102900102840103200103040114a0889191122221999c33bc300c838a9300993c252851a64bc52db653db4c4de1c3654a9a95a4b0148008142008190008182008844508d11554c89d999c054184d09e06518163289410c6de29a1e6e0a4e5ee8e0990e6200a80040a40040a10040c80040c10045222cb2668884aeace8e40300b42656e2a6e086d2a80651734d9974916a4f4c53055299142411177377342436697704b169a44550165b522081771c4950964aa3bc2689a398bc28abc39c8a483bca402a001028401032001031001109100000242a3b1c8c109351bac50a1385dc49d38ab21ac3cdcdd31a305aaa1641b02440148018142018452498844465e11111f09554d6b1dde1998c0500d88d6c564411da90ac2ae6309e9626ea0cb161a72ea0d1ca980a40040a400f0a100f3282226aa66688872e82a03006c4452a26a946a0e8c10d72e94cf1730f52a4f430851731419111b39999aabbbc540da5b33201284a1488813bd29cb01ae5a2d0c35e24de450d458a3341ce4d0083412a00016a53070aa30444736c84e39863334c0a47461096cf56b88d0e902b14c2e058e92c05dd8560000329230ca9ad1110cac523b9960b64b02908b01ca543549a462d41e3a59381e3b4b01420182524924828403c4a414200825230a3342ac2441112a8abb4a180905591c9b2ace43050145a558e1bb3c5ae54ba1da38ce29e53cd0a6aaab2229126669290e02c048244d4a82772e106a0e92514d71868e331590ed664d6b18064002050802113811113753333457a2660140984296c1b9153870380a75c26a69545ab625c2b477239a8c032003c284010891888892a911119b233d400c821ca2b50b28d91a811843e254db45e1d423cc3dd62a16347014201e2585054e1514d894ceaa1d95405c10490aa04e68d6c25942cc59e2ea0d1f2609e6e1897124a480a100f126444ab2e88f10a8aa7026676c04c16f482204aa508613186cf291562c74d363982f2d476f152c05080789202210105504435624b2911378a0576a3423148523941bb05976ac914b80c27b6a98168c992028403c490110808320228b61c213889c2d1303c9a130dd339da89a843c9524da8a2c5c842530bcd149086eac4f04441b0e249a910204cca55e255010ae4e9850c9caea1adf2721aa1d583059c0c57102600a100f1222e8e8c6aaea22b1203206c84650a2ee394a00b249712cd16a6491752d48e54c704188a13d11123a1b12b0abad9199808431a42e58cd08129cd3043b6255cad33de3a213e4494d45cd064893026af30ec22577444866cc02e0cb14b408237924c0578f124d48ab364e751378e686cb0934248904445c889111dddd6a632730d40600d6cd9a85dc40930930228e5495a9224edaa596a2dccad268000021113256334987829561a89247a470560b14805b18c09c37362a8b234a97371b88a144451554d024e9cd610c0619cc988a28400595d0296cd25e9ee0e729129ae610add6206111544433847153a66501096827220918b1a43643057a48b8a93a675925c9772b3488124924927511114a4222255538838596354012048766a1831b257025b03a9cb64796c83abc9a76cab9582479e0310010488888891a11111c4a4b63025d2c3d2830ca019303cc151da4abc4d2db1b9d331bc5a940c700b2286a8886b287410f8cc02c463244d814e0a97314c886316eb146f72e718a396c50af7202088b1319caa3b3333ca45ac00a83a099418b3481bd5a105163c22dd5c9bc4ad14d45959d64a0202280a08806658a6f86884b14c3732482aace8650654a126e2d72d50e1016ef1740c2f7200808a8302982194609a3aa935d1a5cd128c31ca894229084b3a5649d4381e4bdc4353824480622251444c4ea64ea2aca46660209490c92c394204a6e616f15726eb298ca54d0f8f30573072c2088a3322222ac1ddbc9444b1d300a839299480db3da43022d43c9d165d0c99b653c964a9c23dcd082228ac4888accee164cc866a03064ea65402f2328c616090b73458cd44f13750b138a6f1792c22311116444765236669a4b22233010853795c916a1640220b3b74a82658ba95978caba83895429a10445911155da5560dc0541848c8a606590115d161ceda528e6de2318caae15cea21049249545554488dee5199916610cc04c2d0899a55a1c0ade30c28562e5d2e92272e29cc728d28a6506111347355633185720150274462891321378057653a98497a342ba96a5896b94884084884504cd5ce24111612a6d99d8289d60901cd14c640ae9a60060a41ece9186421061112352664449659701706385424b148b97606a37295a38b9ab2a28579c12b396840044540020a3085e616ecc4ea611c90e84985422da0c95e5a2581495d299196adc25220322213665586a8471143348025037c9a1402912961b653ab4687c9849a4c8bab75175c38e104455511582261ddd0e4058e054c89e8402991ec190960eea729e126e149a70e095220 []
private def s9 : State := ⟨[4356,4130,3104,800,225,31],(readVec13 [0x244121090445022411108842901440a1050425012409104841900c406082a01480a16203081810c045202881410a044a02481210,0x2a01480a1050428114049804a02441210902448222110888242821210888423401900c206083021808b005402881420a04490]),(selectMasks 0x376ffc03fffcee3f0f80 initialPairs)⟩
private def t9 := readTree 227 0x90400512801aa0400512a90001f01001681001cca414800a2520c4005129214400512922240051292244005128955548c4448888ccce11e2956d80641d01856056c8f00caa2ad1e71a61eda931f05a6a69a12c924f2884111146624244a285625601a065037115634890a49b9c2753842a387c989bc7257ab2378b920d5554d0444ccd11124595d80601c809a944554d010e62b25ec98e1eea5e2e5aa58aa2e492b2585716632222a3944447b355550140b1028a6925435046a6a879b3c91bc687ac8939137c83b428980d5554d0444ccd1111ec55d80600c8099144554d810e625caadb1eb2da0a5e2729a2ade8a5325801111043440000376458b777443919a56c22918418046c95a3652b8c783a567ca2b36b283a3507b9e122440051282282aaaaa4485072cccc690e02406204ca2cb7046e16d714692f98717348f538b390f744f2b5341111130b233ab8889a1c02382c834c392b15b880d249de52c1a32bd2d40d5a41c918c5c6022222c4c6ce6a4450eae1120a8069042cc36e40567390b496c6f752a8b585470e292b918088a8911111999c4ad4c154b2d503382c02318910c9d2051dc4b22bd24b42bde2be58a3de40a61dcf089d260444a50d55645b33299ccd11004c24822d5e471a4c15220ae95cd8daadcb2069ad1b1ec9e89528811135545333646958784501604202281135873b06aa2c9748b64a135954a7878b63a6798e12444800a25224400512eee482224448888b5310a7002c06e06b8e2312480852d0b9747312d4796ad7455378ca86e552c08899a99b4355a3a89102a03b0124d8c190b860b9b53acc5ad3414d9c8c32cd22149d4504cc0e4906648eee2cd2026a8a08430cf0cc60f5744922b1648352eb157256b46f2719140a2118998910bb1acc3b3ca050a5c001219e1934cab8a54592ac3b55bdd133ad0432895c7086b3022286a86accd4a944440240960f2f94234d2410d2878b14ea69196f2c6af27966516f28098a393ba4229ab21b09a80a81c011538a3db2182e4db513c659d48ab164a3344d14c3d470988621a2189da94e120c8444ccc90806409016dc620690c0cb15ab1ee51891d66ad669edb1a9e254ee8811105435000437843c69bb3217a4869021185c702a92347c65a9a345968c73a4b5819650b921249050b0cab999acb3813ba9b32221180a410c1248bdb31a04985a8d43e4ae55a3364ad5bae545b959e500648450226670910c2e8e8e02a09404ae44226c73116b28d94f709586cd36f4f72ac6b74d2018a1140b199c2445433a580a842492b91451d1e04028a53b149a0e33cdb2bd35cbb2cbdc7026d10cae892d110422a8644402a0680659371030ec854b476f2c3536e78eb2cd7528b44e99280b43bb911999abc12cada912009830825565bbcb91995d8aa44b52b0cc5cb622a465d1a5134a032a8eeca68a83464aa8e444402c0620717994eb4528510c835672b316f8a68ed14d7291653282428800a252444800a2617221ddd1118a5aea6eccce8701442550a9e2dccd181a03168a246e096586ea719e88d1f1848d2703255566633348461118540140670221b51638376499a82c57b4b7198849ba29a83279a58e0000014c8c90c9d88d221ed61e8dac4440156152da410ca69d85c8c6691a3249d2289a69240054892563335480616a9222013721743b8962b6320c045ab789c549167a884a5b91c3a5289205a0c5488cccdd5599aeae1100481a01d1f2965948cd2a46dd2168562e5d8669ee26ca908f2501114839363553442225567980150360722114828a5594c9b3a4679378b6ca7cb4b86a4ca79941249244eef48d64844d8a6222275066669603208a0424e371246c18f6d314a98d18b5736914cad58f306b6f44188889a29999a3c1553b92a00c83b013458d28d1ac04ca12db452363dc3cda295244a91b54902224d2444888f2d03096c46c0280ae0a71433312480856d82f074f192a7570ced675886a55283c219249b2aab11433888b2181504480adac11439882e54b3da41954a625d3b25cbb1a0d1aca19329895550c2aa70f0cc73660a218a04f752a9134c0d67124e2962e91666548276c4ec428728288b4311121a3a4508ba4319009042029dc8e30a950211c3adcb53ca359bc561ae5bc952c9ca08884890ccd55611129da1cc5d6010c0580862c92570d954e6b1da1c672e9c66b2d1dae60d8ae260666154793111654226017045043223611b8a73297c4587c98529834abb69868a5284128888c1a24cc924da29112c19a80b861b53138a608212cc542e59bb5bb4c1b55be2d1c125e514c071028a6cccc328a4e402e08a0864550c38cf6c4e72b09563274a56f07832a750850820c40051292144005129112002894912200289211112352222387389337770160780465135192450a243b8965ac894ba637acb949ca82467a960c9554c58ce512199a00500dc08a9559a98dc12645ca296e3064de06528ad2249ce962036666311333454571970140850222468166390437bc59a829a72845b8a7371c539abc8a005ddce10ccc88a599d0049504d4a6dda29cc188145e6d29b2c55226b229526a098d26282888431133335759115745501602408293811b83520ba579246b567a947ab6c946a76a8399211d9989e10d11d544616d14d4068084e4a59862e1140b29e48da3315e50eaef24c6a1d2b2da50b7b4a4a99a1892586872793b051085026c4ba48b9708b1a986342253719327c646531621439414aa220d8d49c4449149490cc04c14419263061e8c81ced51a729d095e9ae6ea0aa6dc91a2e504889001449110088002a3bac5a2bac194d230561c90890831c9e2bb2545da2d3cb43c5a0ac02b624470cce8232886f02cea60260c40a44b2c23508c069314eb6474b2f0f926cb16e49710419280019219225b34b8acd01b2400e28835258c91c5d4e3c91d2bc5c3b13aa3103c2091cccc0a19b1313b8c19111a5a00b03a2cade4bbd419032509e5a42893561ad8bd462c3154dc4b02aa22c2ee14600c12b056935086802a704f30ea8204ea6d654d2076c358ec76f2b081224bab330889a29c100a81402118ca0cbdbb36511c5a2e2d44b99952cbc59dd3b42180800b40800e4520a400512906200289490a20028946aaaa6422266664444e834af0ce9603210804ca22c70046b30ed5788f49712d9378d0ef95692692594408888aaa9ab19341912a9383c85b04a38aac35050d413a64991d23db411c25d49d41a0b5c804442022290e00006312e4a762d24d46980aa5025261730874ecb6c794e902f74aed6b482c81130638b111133caa242559999ab3300a85481198a11b02355e448d2bab8d464dd6394bda2c25c93cc04442022287000006c38e858c37251486e0aa52252c172c8e6b51706d68f4b0296acf1462ca173029190b38a2239b333bbd54aa2934a80a051841593c522b2e0b9b5e4c31a55ad0cdc60e5c9914dc2cf090a20028922222011438000034712643858918a439b55271290087843a67b57345b6ac856a4b71b6260ca9808880452000021c71ae11114929a4c0d94944a4116922d9e4c8ee1e61e85ade46858c1e3022201143000064b73464c1525a42306152b17905aa46938b7b34a978689c371891680b8c000000848510c54cec719a491dddf2e9a684e96200c991e9c08615326f1aca4d45a0b0f216d2e5d02803111137733334646aaa6b8b22477a401904805521a71370479b62ac85c9b5246852cb9689b66a38ca024200104a492492492493c3441a0a1bb399111599caa8aa00902303ac1a2e395814554b28a65b54c1e650cdadce3d3156244f06aaaa64222666444548ad202e1080f0ca22aa6404713174d8e9314c9756c6e8d35668537201aaaa99088999911120ab00c81a03c3288da99011acc23b5d65344da3cc535cd3a4215d470244442ccc92222e6888d109004612e062a54c4c36e1529316aef2b50872b96c8ed46a30b7928124cb918889111231d33a4a3200a83381ac488cd94501e52345ab9b5d3c2561c2dbc4d2591b4b0204442c0cc022210ad0964cd24f5916e6650d2a2d372880b4463706a940a094e6eb500838728310800002909a10c9c329663333cdd21ada3b18232bc233c1ad60cd09c1104d5a8944dd140864c0d4732d22544aaaf1326502e6a88802a10e0d7693248460a962d194e738947582d04f662ac71459382111322223334444678867676a01406135271928034c4a0896b5a7c6cab978359a7895b452ab960444d0954ccd11159940641042089c4d5acd0132496ae1f26de989a4d69a1ca1d2a10155646643332784a6555547263013061982a5a650378730b198742ccb29a4864ab2b19c29b7a980c4446218cc9de556320e9c8d0d54805c2c9a51062040dd5cc172e68aeb18925322d9a92494e9ad6784908199901008832a335b38a9129cc3dc54b56239b109893b3e5822cc1e490aada64822e5d40c049ce0c4200042684266a4c89730ac9451806eec60f2a896a86435130e242152e2d35703195318088a221abb93c11b1c2c4980b84a821240da0d33bcd9544b1ade2d31561d9542b34e1d4600a4202040647108cb62eea9074f384eccb02d4966e820724b5922c043476b01720f3751800888abb1b22b2adb31844a4d1d2b80c931c3948b58e05aad013cd41da315421c63a15e1a3dd2e24f0900888823c44122ba2bab43335d59a20091dd449b0ad8b8322e02495d3a561b2adbc963d641495634d0002222400106591066f868856ca334f4a4c8c30a300a5086934f72e066d72e446d1532e0972400888b2b1b3a234b2cc422500a93a119948b58d83a606453acb5bc4d3cd1ab259d2d644c709249044450d4d110d9664d821955b1dc80688e62c8065c5d14829e8f1e2d1a7295a8f2e15af224a116e78033102011054129c5b44b187624ac9b03873625614c67201a739891527a804b985a1835a9009ee320aab0cd65110c5aa414409420991d61269c0ee89a1cc658ed2691d66d85d8490e300521010420233b5c459cb4689a53a27765318b4563680742a1b91302b895180b9071ca8c0844458889111a4d5e1c8dd9940500d42a0dc6586491909ab2d615ee64ea2de1d6ea48ee264851666a35598942228345753840270830141b6229a56c957a81b364c87387a9b14ab347b95921248c4444118cccd15ed510215ae588805c9941ca051868ec814ed15a1e6ae252b1daa6e2b260a6b0e701553163334446697545301407501228566963a043215978ab9a87b27b68a48b4283a88010480c0841c5cd5d119965a864ad3150cd4c929da8066e0ca605a80429e2e2418ae220011116635467469695884340152a42332916b180a4c0547ba36c879b79a3568b756ac878e0044448000a0dcd9ccee5120894668f149a985d45014a1288e1da6e5018daade123261c2d24849045e621daa562ab0d0455e1911088accc8040ad4e406a0608e40b0d52e59eaf19d2ddb20df25a94b2d6aa013327a76c0000b33a7ba1514429983847296803053b49b847a1652b97c169571aa521641026498265268556144450c954dc8ccd1005d926a00a46c14d15de8e309ac6d9f08ad1a29e9a08e71650 []
private def s8 : State := ⟨[4356,4130,3104,800,225,31],(readVec13 [0x24212088a044822211085202881420a084a024812209083201880c10540290142c406103021808a4051028214089404902421208,0x5402901420a0850228093009404882421204890444221110485042421110846803201840c106043011600a805102841408920488]),(selectMasks 0x376ffc03fffcee3f0f80 initialPairs)⟩
private def t8 := readTree 214 0x10034b08000e88001e82001e88000d0a482a000c29000c28400c32000c31000c30400c2a00302900302840324a444401625114001911001912001910801a13255532111333322227791755a5401609746c5715a3209328b08769ab4c9b86a7a1c49884abc62438ca4088800c89000c88400cc9a0889aaaa9999a222ac20b00c83c11358aaa49b811a382533c6450b4dbcd5b14e4355a91dd4b0442006249c444a96988889519621dc5d94050164cee8629f0942ca1c115ab0e6e6c611b191d92ce718ca62702416628888222294471a44655801504133596b8462570240bb9c1a367a679cb78ab53b9ca732899c029000c28400c29002c28402c2900302840318a46c2426f06a66888eaeaeccc97646a02818325742eed07618086cb53891834b045152ed056b525391744100b31439113a21c98323180a2c8b991d34cdc125832028be5358c4a9e452bdbad615642c80734e2c44466682276d4b288802a114e4d6542f68460069039063530ad0f2ad6b36d8e69851280508060941420162520a100312912caab3311914ba230b5a43a223999809848b9412b34d1202859d2cc0d5e3e29b3d64c58bde421d645d208ce14ea672d01028628886aa02a5526458e800d069972b482758cb4f0d174f8e336d05739128335ae5ca0e45a1d43c5b1222018829c13bcb52c625854200e193cac1b53d289594b0bb10aa4a019000614200645d4ca091dcacda44cdcd99910050206949ad461e5da00251f1691872caca6a0ceae570aa31a500c800b0a10032292317312333346555494266016097452a87584b369004361b8927aba729ca421ab86257ba8e1894e14cd910440500e9c8c852ae5d4e40119a04add67161ae109631c9cf19e879966c75702a483cc01321758705a29b6897ca1144b302859b0364924530608764841444998d55512928d100640c48dc9ec5996150083251ee0d4a85da61aae1e5224ee100a100b129050801894eeeef490cb34686422aaa84802a048c646ee77208b90a8123518d912f2550c74330d6a4d6f281a192bc41b88b2a13b00c050b21949d0960645c382a14d30da93529bb5aa495cabc20142006249d18881e4592044188d630ee6adc05ed561484d248f2463191da1281a9040caae42180a10031206ab28aca12234668e02f052c6442a734cf2600d96e950a5568970ca290ce7650908249131331d39199e2a299aab5ca23a1c394c80a03c094e32bc81a4b5640355b8c4aa9655b0bd5a140de15d42d5019000624d48d1cccce96e2c85488ad1d006811a6184ca1d70c8242f224515e9ae1315d2a6da85ca25f2580c4003128c44de8cccdd4994a0488891005022dda53056840ca24ad25eda16b1671a2da9d65e9188ed650815911109903800016286a3754376249534102b27801ba9948367b5647c8513b0a84129771789965823433215554448801504763238734a095895401b9a6881b7a2261abca2c62c7b69811ec511955461ca699a54040e6290c811e09ed015d5863104a60ee84e6c9aadca6d96200c4003132231328cea6e2aaa8802804ec644702eb552a00e8ac750e4307576d06936c9450d0824913108a155233a19998b222aa900a8635119c89c53d20032e420bdb4d494265cc395bc292c5bcb0ab4cd632f0f094b6c60820f484e504b19217593606c8f12246d4a86ed4ac2c426b08108bc4a111b361299980a0142adbdb8b189b5011c4c5d3922d433cada3d64b2a49420aa2e8a8d20e2c66688ac0285026a440b00f9286ce6956d30ad70f30f56d522e5952710231174337825582c236401608274599b15a103285b667ab843984235c6469c7327a9860444c58000c1e0a245cd65181895095e261c841d90d71182c4daad16a4dd0a0800712924920c800b0c400b0c100b0a800b0a400b0a100b62912100589111112222233336656a72465148073058937122643a5060bb9c7584aa17b845bc9a684bac91496c9e044445898d9cdc888a160501640dd1a604d86dc80829662f10e8dd6a195922ad5224509ee404702226aaaa666f0904b002c0e4874c2ab2a6e10172f6509594e2c528d5731368d0492f181333092aa1111cca22809828b91c435ab1054c0598a4bd45a633d2c5a20b39d34bc20188016182016150016148016142016a4c908a044ccd1a22aeadda1500643114c9ca85c0e1a02d90728d8ab252546ddaa5d9149720e500c100b0a800b0a400b0a100b428d4d49ac8d21999984454dd28c0a031ea445470ee181b00ae115ea5ecd28a520caae550e71d2587117332577479466250120a1634391a3608770b4b95a28ca1534b65c48952268b58402a002c29002c28402ccb5888a2211b4adba2a4d0d1a3a009823c12d0aa0835bd861cd64135ab91d364149abb4c2c6534c09052005850805913779831133334442116956422255501409ab32271190325b406c4a8b657a8cb896c7a68c7b457c89e029002c28402c8808889800421b39b12435db294523cdb530ba8082dcac1261cc081a194531955cb83ca0c7014801614201644044450001ce15d544c51a24a68d8ad5d4550240da528a1ed1c4e994d2e29e0a801b0e2304828402c4a49065529c41199da283bba8892aa100a36159d4d3c0b1a83e425e1b14a8cc1258cb42d34a12bc4dcd064602200050d69964c6522d4a6208a8722ae0733544d0e8a6f1450360c4950e4ae111019180880013438a9a9ddc8c531282221b8ab84b4d591b542a3b11b20d3ac13d9ac05c404324864444ab4d6aa2a66f480300cea4c712c8324740a3516cef3682991726f74906d8f3200640058608059127425422228487199145a3013057a2659bc59b2a8083147b6cac5786bc44168374369a8c028402c49d0d0b999c4213332c3c293a80c050a1ca48b3501c1402e4b91d8b1122bdcbade4a32dc948014201626a98450ccd221d94c5e6489940641d909d704ca00dca02905ae2556d89e952f252f16f20e404924222226664450f28eccd3428b328e0d008b464c2c62052f9410f5368b9368b0e91956718762a56f3819180880013b30bb1b1248cd012da521c09c83ac8393241adb95c5230ba42c29a85d4410450826310ab294c446ecc8a04e026d162e528570c14b358a6c372e696298f3346a8cb792025110a3535546b9766864442014261a02371705854b96ba9872433187599ac7b3ca28c6b8e084804449dee0dc950d285d416990c42e052a4c9e60195ce4a1996423096419f000000126c416122204741133959a74898a502733241431867bc105b736758ab356c0b842902ab2a70ee5599ee2d8b31dd960108150c4c62add82f1d824e92094515e066148e51a188c564849064005862005860805854005852005850805854006852006850806c975772a223986324471792b690160b31547427b30c0b652918349a854386bca21985a62b8a494029003828403829002c28402c2900342840358a3238c1999988a4c1a321808133c029208da151d8b3ac264abb5534dc2dd3c4a94ad1c5014201a25d99aa1f2c851145d5556c88ea50040e8e180992ad4a5d6486d20f1299e629f2c5e60ec9671a58632671bac5111443466732538490108354902611365cb887236a59acb9729a2b47479825b789616100018949054001852001850801864001862001860801854006052006050806494888800c89000c88400c88802d0992aa99088999991113b8b2aaa00c04ba432b8ad9903011d4d4da634d6433c0dca53db254124e54e0442006248d5448e664ac88cce2156d405829d0519626a48c120dc2ae1d92d8689e2b0df06d94d0a72483481834626323344499ab550170586127896bb350a3450a2579b23c87917b6a29a14254c992029000c28400c29002c28402c29003028403189aaaa9889999a3cd45a2aa112443500b85b48912d8ac19501cc0435ca3d35e3e0cd252143b231e4cf014201825050805894a8222af4aaa488876f2909514a666402c0e54c7037432a86188a0e59730d8e534ed1651378c86513400640058508019176521182a234383733640140381252b6b17523700398c94759ab7a196589a644c5a688028402c4a666661444a325853a99c72a3401905821527651a049b9a80bc43867a3b1a729c37826547392028400c49b88a99a204ab24280c134a099143c8539b0023d2b1adcbb2528ad3c5949b23e06aaaa6226646c8d5574aaa4d108ef370a02c1698e50b43926ce06d016509349356e543658728384e7134c24924190016188016182016150016148016142016c465a42221110c62102e50889f1026971d4ca622610842c0f095d86dc5a8da8d46e91d8d45daca600c400b0c100b0a800b0a400b0a100b53762ca8b0846ae6224446660300b68c4f6f22704074078a4b38cf4ea348c90d536f492518060805854005852005850805a1999218b5360110753a8b4501345482629117a064075bc67387a9bc8a5268b29343a9bc8c02a002c29002c28402ccbcbb88dc2b008839adc52200d244a919388be032012dc9d3ac5b1a1145ab1b51cb54c24608a20d6855714a969204d125649c98cc0641ec591e2aa01509a42f269ec8f13159c8db0c62ca5d32700a400b0a100b22c4430a6811112694acc8026e8ca20845172ea0d738f1314264d2b48f62d867456b082414201624e869199111492129c88950ccedc042725448ea1a8108e02e309e55da606dd96ade456130d96580a100b1202230aa60a8aec8d04872e02d29246c842b42eac117734af90654f6790f5664a97071005080589022277480111b97800546296458a3a321b265b0867541931c4083497a95701a43084004456af151408885c50e20000d689ae1a8e55d04ae61441a1b0e9e48df08126d529e0de44a90268 []
private def s7 : State := ⟨[4130,3104,800,225,31],(readVec13 [0xc406103041500a40510285880c206043011804a405102821408a024a024812109044812301140888442220909084442120a1048,0x42421110846803201840c106043011600a805102841410a04490244121090445022411108842901440a105042501240910484190,0xa805202841410a04501260128091048424112048904442211104850]),(selectMasks 0x37effc03fffdfe3f0f80 initialPairs)⟩
private def t7 := readTree 445 0x82800082200082400082400582200a52a2100162080008a8a000013840001240005210005804001204005440001140005110005404001104005240001140003110003204001104003e520a10010a80000a20000a40000a10000a40050a200a72450000444000448000442000150004148004144004142004250000244000248000242000150002148002144003e522840052820002290840004a0008490008488008484008c80000a80004a20004c08000a08004a04004a800030a90000250000a44000a81000241000a40800a500001900011840012410001810011808012140002110002120007985100025080025040025020028509100109080111504005284009282009281009340002308002304002302002301002148002144002142002141002128002124002f2440286411204aa2e0d306d4c84f4b12350c68ea922654acae2c694e912e81840011820011810011808010a40010a20010a10010a08010940010920010910010908016152221601342200942167b98a557a9836b6318a579a9367845167543385a4780a040044a304005126e22226cc8c6666e8ef6a030084b00362d26d4e6f4a150852b7968ed452ad29915592b04e4797341808010a40010a20010a10010a08010940010920010910010908014944444555501203317a0415b689793c702a76938b486ab76982a51958c2526347e1182002981000113211113266633332222660140685a01616237a032b598ac7b54979485bac485bc97a794c942c79a05200085100085080085040084a000849000848800848400a091112c2199808310a3989498459ac04d22dc4bd32253c34add0933aab21b493d4001420002505080086200291414200624800a4520a10021440052282840108900148a448800a2522840051291191214888c2a4999b333300a82131093409dcd0601bce3cda42d4e243ad5aa0e1bdad33c1d43dce058000e90800a50800e50200e88800a48800e48400e48200e84800a44800e44200f65958d80804c4aa059a2d42a5025d4915e4e29f18c85210a61d6de1a5cd15d8cb4444767aa5238b7599a16310209c849174a1ab472365890c3820675b75b68a28a539503249608c890a4456520ccd99998054109188498c6e68300de66ae1d53172de19d070e1e6ae162cdda5823224291185493336666601508246212631b9a0c0379975ab84c4c9875ab541c37ab75ab3769611455558599128ccd999e1004c088a0c159591d2010ea6460ad5e8669ed29e70e285e6e1896ea601111112222535737235634a0670357614180249508a729b83a6c4973c59ab82ac49b6a48549b19a032003c31003c284010ca4606646c222cc4e8890cc002ea4650626ca352d880c8157304af8f4a970843712f7314b92f572c1a1991a88aa92a233300c011c139a9b00cab825a5448db3a53b64892e42464dd3d325bc608422228cc888844cac0260ca6f1582c2ca8412056738b0f572f056a550e72b35087357180508010942250b85333c458887019244413023617175c284a96340b430ac16b79528c6a791ab5c57928639baca202840084a2440052240120a1004224005432b7042224448724b500ccc028eaa61637862cc40f1240e92b5166874f0b932c2587168e548d3300640078508021102117256276446701a0143235284b1795ca780640526319783b98461a976b8a35795ab8c028400832002c31002c28400d0a0a100412422253324444a668aa758c6660210e8f4522a338046cf6618f6950acc836b50cf5378d70947730b3c064002064008850802193363411174445018056019273248b431a15940586057a2b63a7b6826c7a5b98625c93b78e02840044a414200425000024800024200085222800022400022100033287330aa222c90446444880a2066c4af240a9831429616d270f45162af4d4f6910d8f728f4c53011200011080011501111675574466669014383222a716160058a6409b384738597a4a7b92792a35b94858c088400049111109a3bbaab42099328228330bcdb9202143b01ada5461c8dac498da9d4650c1c934d3c90142004248000242000669e58591189a12065c88900494d4cf2aea2041d082431a2e71d491e984da6e99c5160acd6a48121000128459e204cd661111c4a15c441141898c8e9d0131ce0232ad5e4c9a92e445af25e44a96d69ae6580a1002123032a688ca4ae64028046ce4c374d5380a8a9062530f750566f94aeb166c9726f0420c40050c200a2284900144880288a428800a2840144511200291100511489100149080288a28400528200a229230400530200a22464448a222aaa8667320300a504252c266b80e06b78e9570d3750f2c9892ed97148394ed4a92c180803960003a42002942003941003a22002922003921003920803a12002912003911003e133330102321402365890a6758741748956a865712a47a38951654ab394740b0001d210014a1001ca0801d11001491001c90801c90401d09001489001c88801ec9199980a0190a3c9a8b01451b4d00c13d32cd3a34ac1134ac3a52a5d1c3bb12822226ea6eb0689146f402406c8c2a3415920e970865936ad2ec7144a4b2f6d51196504ad92c1c88889b21999c24bbbb200c0312ad58b8b61c85049e2412cdd6425b392cbd1235be2299455cb0666667444490eaaa9124ce0421302c6a6404b9416ea8c2916d34e9152ec3753896cf94b036e7301c1998d33934cb3922220dc0082a190651a2d4c4ba4d84133c8ae50bb15e54395345ae0ab21de4d01880082512200289450800a24e44444d514ccce1111d1804815c9e6c501468d618e40a2b26d9d921e896529a1edaea608d6e583411117b73833446890120762361b1c47035698409b785ac62a785959a84b5a923245a8c1919998cc44d5d1061c0540c8c899db00512c2612a6849e16d60ea5ed66289e632a56da30488900144a222211114354371ccb205386904a16a0972cc15b529a9183406785b8340a6b7473bc28b37267589c18445088d1198d2961c406411499ce06c0865289902e68e15f2a315ce6d4e6e1ab3149da380c200412c2b002a86a6c888ced00264a446f410960c87352d64372f0b42b52e90838f358f672b911c06200209c76b41584447658821922010363349b2c8c8a0426509a76518b9369157ab1ab2b7a582c479211140019110019120019120029110052963332857252111292844640810237ba032c9412c041565879b6ac85b4697a6a8c7b95c17435a9814c944444c90cb115e1565da96ac00856505e1166e618ec0a921c8d201aea1cd89d8d8682400c400312ad172d32c4aad4822284f488890a66020646416f623350a8789814c52af1794b0e56c62d16ef394a9957502424800a25214400512911200289489100144b199c1d28aa0ac9111112484082b191d193d5865324b840aba4db0aca43d5b58c62244dcbb294c00d0eee22890cc6634c028a6464492e7620c800cf750c52eb716b538b56285314ae738b1811111108b2b2a0ab1a8386529c20149350b8cbdb8c232849d41ac2054db249e0c5c1dd14708c4ccc2e88866aaeeca602604a44a94ce0352860e7714c56f38782f1233188b0334d7309202774577812223501885754012654320b378a1782c06ba94518637c546ba931c94a3c929ab692154c954c8c8c9244405c0e51a0569721842592024c92e9d588e55e91ea09c491eea10457751524442111879422201065363839714a77b00426c5ba897361c958a35c8924b829a8b941e1dc44d591890c5e5d488805410d1ab25d085a32c18aacde32965924e962cec7260a166ae2504444998ab639ab5a6333ab7905108722c704839c1b3993426a7581b4568a757b68912566213498286055d1d95d591d84889aa954040e90c882453246d09602dd58e326cdea2e71872519ee12e30a6888800188400188200132a22000a21000a208008caa40007c04005a04007a0200742906200286100511484900144880288a428800a28401445222400522200a2291220029210051148a10014a080288a321111aa9863333222244644401507052914a1c370223887b645c9a9c7b658b85a796c69bc8a648c3a210844469e5911108888d8ccc054200946c4e8d00929e2d8f1671e62d5aaa55e1af1aa72dc8df1268321111a8753335222277587016040461b17ac390223498a5b46757b896ac79ab8556c3893429c9a0c84446961ccccc888955d54058141186c56a0e4088e6559f122b2292dda51ee25ab26addd0b0e68422222246c668d28d4a44454806a0c0ae7424638411572a8cf57130c876f945712e9308f4a30ed938210888a3aca2511113330098201c30d8b4ba0112e43d4de1a9acc55be2c5323d3ac91a2e4808a10014a080288a30400530200a226422226aaaa666444560320608c2a38a4460e477134f8c96f12978d48f0d573950cf28b5124212002912003911003910803a1444445377b3a80120302118947a7a05698537619282cb586394968a5b79562534820c84444d554ccc88895180680c21d85c7164c088d61e532ad9229a6df1661a92a51a90ada40489100144a2aaaaa0888a22249b9d3c2b3300c8181360a98b5a2845344d11bde49db9645545bcb3cc51629265d00d4222288888c4ca79847402a0e0cb1282e834c11524b186f74c704f2a46f313654706e96d240888889aaaa991b93a1a38290204b36289a8b9843d15234de4415cba35545b63cc518a13dc9089100149080288a2aaaaa0888a2223c99c53ab3300c8381360a98b42285d353cc19659cd143de49db964545d329263d002222226aaaa646e4e868e1240810cd7426a2a610ea549936d12550e96c7134972ed4284d7242488900144c91100c55199dc4b3bb380b14a22011a8a0bc613d131a04984de28c535c352b8c9e5baa34c5ae2a55e5208488222224664ecae906f6f313456000268a26c72922850d5660f144ad0ecb48cf014b4a56d2c4ad3a0888a12293c445d3119985182c3234e540d8a18485ad14be3393262dc9c293e594b11a8bcd0a64a2222264864e8cb070ab30f47600038b23128ad2246e814d744d06e80af694514568c5752c2444800a444014451220029210051148a10014a0802888898959915b452453313081a04baae58b10d4b8548259cc6128993ab241c5d4a2bbc35962454b082226c52666848952c02e0604b02a37487968754c530af724ec90b56f0d25302c4a8791820889bb1199a2121c3c80a81810c230cd49d5a29abdc4b515313c2cdb965a4354b92b564702222848884c4a7488466210a04c6b15228862c0720a4d172f4f70534b992f16d8e346f6d524299288888992193a32c1c2acc3d2d8000e2c8c4a2b4891ba0535d1341ba01c515b3da52315d4b0666624444222ca8919696a96f25356ec002a64466331230c940b6e8b0ec158c8f6b501198ec15342428800a25222400512918b0992441999aa524c2330b35100a81014dd0a4361903a9a654943daa430dcb8badca53dcae1de3d510222304c8850e4aa84c66608a0406a7903286d014a2a508f2d492e4d758f62d94d6f0356f32428889b11b2a9a221cc3880a01a914200b30dac0251559c3ce514dbb1c4bada35d4bb4e3d4802222444448886e6f48e768aee0d0134b2c20245768f80f92d46b16b06d4f15832668cb164b17334130b140bc1112d243aa25249c00c820191b5b2c2394032650b9cadc09e55b38be2d32d5e14da64d09228111112442394638992335085034a77c084196430915289ba6723ba548576b2a6b25796a1796044d10a0ccd6d944615405c09908a50069060d4315e29a4d5ee1a9a49e2da611de8d6628568881673456115222655017030423a489182b75acc56b39a41b456381c967a9485293b8e044d1090ccd5655855e005c141089e984d16cd294a2e59eb228658c4a31a5a2e4e71622842542caae4e2506a868846226e0ae0212d7148aa92e350e827930c46530d95647596d2568f8d71341989111088b2ab3bb4bb6010559ba08209914c082ccb5aa54652b5c4a3aa451b46339c5c7085100145080288a22400522200a2291220029210051148a10014a080288888892aaa921145d9d13182a0084d638aacc918558a455b39cb1b942651ca33c563c5b135c0cb082228c5284886670f00260a04b02c314e8616694c4f0b36854af36d2f4d052c344b739182088a3b12212199bacb00982810c1d0dd4a3859e13c2cb565b14c2bd39232c4dc9a2d4647062226a4aa666888f2d0202810044f4c2aa2a61286536ed15965350eac750ed2d96930975200888a4221429c2b9111bb012820b53480921bdc8622c5a534bc2b9ce535cac31bd159d0be490ee6e822230888a6a9046e645202c0f04d380e226684a14ca959172a6f16d34572b46d75285573340bac4441e31110b3a31a3dbcda8090481a265bc42433a92a9c8dd3656328ca18d1cbb5d611c9654e0921240051290a2002894888888b29162c5c44ccf0e2e61c5d941040c198a48ea72dc056a16d325a9232cc5d9e5162d2196a44e9caa0444444422286a86f6ea06c171211476e219452252b632d086f94ace6ca9156906ae094d02c98b30029aaa98b911c5a240809340211a3caa3ab105b89d342cb9c4d0bb5d4d9e0b2155c4c4022222264a64864ee8a8d0ef2b74494002c28b368f330a764d14064b500c90e596706ecec6032c61e390942ca224088b3322bc1400a0481951ae0935c4a4364b9aa5d38dca9b594d2bd5e2993653ce0911d0585694ccca846914d088804c101db2550454a0cca596a325ee291db2e6a63196dca0c9ae26881116665487372938580140502342b6126179a8b4a37b529378a549b839c56c7ab6598a12111122236455484a8413755966025070939261821b350568a4c679b46b7c838a274439bac17cb89c1d8459195544514d5d18c04289c88c2d5c46625d41a0b29cd16ad90daa258d22a68a26e307861175744113754436501406022398ba119ab44a2735689a3578695869b325a84326b8c12144005129112002890000333222547941b416478918a40521570932628393b5467a8c841ab76538c07b56ca260ca9610846555110e999c616404c080949ae859521280de44ad628e269d86cd2a5e0d91f21a2809998443337606161470175802421a593496380cb762845a261857ab3ac6bca542ba38a245504ce120948e4ac9d805c0820d9f2e954d0ee1c64919ee9522a6e5850532698caa2e3081212614143b36634357024038b657a082269644919375acb21ba78594581ac975319a8c10a200289458759b444563311187a333974016050221b971bc843064652b879aca7895b2a35c89ca16426a39c215999ce65464de96acac0412609d040ed99d8166ca0c51eb17084e116698ca94dea0a630484900144880288a14400514200a22911200291100511448800a48401444951192a588884444ccccce25010408161a90ede4840495e9721a6ef2a25d95592721e9f2e04edca78081211625336288575591013420427ab15596308b9c687a54b8214b7a64ba739a367396c8920444444c94c90c9dc95599de562992c006c555a11e6594e082ad0cb12822ea0dd89cc289928658448800a48401444185599d60889d6c0ccda840491c0c8f218e2d8a03129d85166055e692192e705e9668a95e650022252765337a56191013470432189266b630a8c7ab95485b14879c357a699c485a2881000019219192b395e2a84dc4438c52dd309c822283cb43a190b655b15d0a4e128861ce1a5432ccd0cccc222a72e888e52a602a06085042ec838d159552e70a572f7046b4a92c6f6294d2714021c2913b329c594934d1c9b222281389808dab0115631dca0ab243d4b9cae55c4e3a42c653a5461d0085100145080288a22400522200a2204512c26672d0032d0aa888026f004974a4c8ac680a6f3036b4c2d3950f730542f79965596f2c20932c2a2239b8bcb528098381294dd13aa3250193c0c9b60c34e2d59e30c4d9a5643c5102424c2828766cc686ae0480716caf41044d2c892326eb5964374f0b37512e2b8863351848400248100248200219483100143080288a424800a2440144520c80040c20040c40040c100414400514200a62914200294100211421111aa986444422227679801507035a17a140224387c63b5969acb583b8597c6a6b8c9a932b49c0c84446a1d4dccc888a1e2005810151a4628c088eea2de5196dd90e6b1e7216966ad9cd097250321111a587337322228878016080546918a3022357594b6aca8b79465b76c394a9ab7342bc940320010308010310010304011088889111131b39ab91d29bbc0430180a460c93b5395dc9c22d629a565b4b2e0cd55ac4a1233acc01900081840081880081820088685048888950d92631cdd05100542421ac85c93268b29a60d6f1518c69ef26ad8d6215ccdee62604443466266a2aa828cb2e445076d01281008ef84a64a1496330cf7952276d14ed153834338ec4d86b40064002061002060802191100000654657845266919a543322018069780765b3a24654728a3a471b2718b83b5a8a10640020610020620020a20028a10052958192212251536167239549076050647c922950b6848b73ac1815ac4391a4378bc3a8c241ba960320010308010310010c88999992aac3a4d240880a8383194c0b98ad52d414a3b5a3d5c4932a5b4c164a131a3c50921240051294888c9c6115258d9d9dc6a695171940501c0cae89f29019605ed8e2720672e90d0e2e9a30566d68a5a900c1004120000222a8a86c4ce26693184315360c64a02272d850ad4f728c8f2b516e7694b080e6eb732440889ca9a21b3219a0aa43ac00b0103115b89cd20344192dbcd1e0c52a3cd2dd5cae3a965bca02222444c6ce6e9749788cab1004c1612f3042650c0e2748b3790876eb4d22a4739468aa8f832c000010990c10a890a335c3b3c9cd102da25809b4bb49922c353d091aa45b29d3a403d0be454a0909200289100511428800a28401445111111088a1a31b352b18ab42a380a0504bbe1089203251cac55e3a9b3cd45dd41e2bcc65c92dc9cf0444444222c8ac8a7472ac0280a0e70624625214f4c8b316f094cb6728ad0f536f6517351c4088ba1b2421c3a1a528cabb80811b0492e0a3e583d1352d9ce4a29c39321c0dad35e3cdb14a0000042643042a2630ef76ced273500a8896026f34b2650acf594264ad08301564e58c4c9172800001909909909094443aad4bb2351032c29812445b289a64d3aa158bcd1d89a53ce4843cadcb180800b80400740400f110005108005104004c520c80030c20030c40030c10030c40050c200a6291140019110019120019108019120029110053148a10014a08028890888b31b341bc911122a21900c83d02c0a30c961631c4aa5bd59b43d4acbd5c29e559aa4123d5ce05020062484444d554cccc8888e6805c1241184614d488d5e32691ae1ee9a531659ea29ae31cd0b2e4019111332344448b586237024060557a1b3418846b9c217a5ca38267925876a9bca93169c792088400c4e3e6488888aa2abc445491999201a814831e6089a944153c234de59533a2ca51dbc5bca350b2dd4e0c864c00000864a864f10c598ccd30b4972220d012ac320a86e595746a296e46496f4a3146e4f7953c06080189484900144a48890014488888911321ba39d1c521b22bb84a85014448d10b3b95dd1ce2c21a34562da4db611a64db0ae3dce070aa4222888666c32aeae02810c044f6a230867450ad34f66cf71334990c4f34ca935671c3b2a4c0891152c999abb22200903a0191d218d9253dc0b2be4cabde3452d8b4b452d96454c90704aa2228886672c2eaea028070044f4a236867450f2d4b764ad512ed498f0cf36931671c1bbc431114a48dc0d2a2231180905831ae4be4292492d09bdb60dd4b9c25cd28c536192ba5ca0722928aab59876e22eccd28e02046a864151882ad8057278f511297446e2ca82f45172f0ad282424800a24401445222400522200a230b434ee2c4492884ac6d50736602804c0b794cf44e8506d2a51783379086b026f34ad836ea6937381c12a888a22199cb8b2b280a04c0113da889a51d1434dbad312bd44d9d34dbb4622ca5bc70c864c000864864aaa486ccd21356b0e220ca16ad2e68f44370e68317448476350f004f18d241d64b39d4088bc3aaaa4ce5b02881a0112d63cadc8dd9e342516514339a0c1bb5232c310a1ca0e2f030424828a92ae6b46a460e4061094d6e90c549832a74d79824cf30ab47378c2a24717328003 []
private def s6 : State := ⟨[4360,4164,4130,3104,800,225,31],(readVec13 [0x3081820c086022c01500a20504281124091048424111408904421480a2050828212809204841900c206082a0142c406042901410,0x5402901420a085022809300940488241120489044422111048504242108d00640]),(selectMasks 0x376fbc03fddcfa3f0f80 initialPairs)⟩
private def t6 := readTree 448 0x9520003d0400391492492492492492448222348f544444a88cccccd250026166acf82d430481285608f7518b374e7312b16e90738ae478ad44190888d14b199991144b4a00b84322a880cd499401561d4bb45a2c5d3ab3da13625ab921ae4a068222268cc66668884cace0300c4b2e382cd47040960f158a4f3735790508f52ab5788473728088888911111ab39bb4dab1a84381ca24390d90e3503b052c9c5d1c4da92d21bb52c5ca0a164cc0222222b34aacc4f306666c88e0840c57982026a90d272d41344b16f88ca77518f2528f50a70e334088888911113233a3b412b22829824bbc0d8e14d3043b502cdc261d2194db2a5452cd9c11d38cc0662666544c4aab4f44244a700280c82f78064512b174b20f92268d1294cf6d6f9528b30514cf300911110a21a0888bb2223cb3c43c9e5462800c9225b0904cac1c5d62b9b5581ad35bb3982d22e414f0919999da0888cb223d8d33444190290512a4481b0c3a10864362d25cbb33d0d2e4dbd9abe4893cd4e01555226a8aa66644b68e024d283050194aaee60c460d62e913988af314635708c4e6d31811111119999cc52b8c3a80a02a0b234d11996528384c4d8bb2d43d98c5abb5cb4125344602444442a86a22228e8a8936f991279498c005248b7438132d068ca0f50e70b60714ecb0756ac2e53c254aaa6282267095064574b594c88604c06d024f8a4352681460aa9136ee28d37390f7517258e2d2f740431418a08999a4ba43414d01482b50ab88438c61dad18121b5bb5b894ada54d21339ae53c80882846626424ec0f0c8672174b6ea212c8e70847324a2e4d48d615022b08c5140e4b8751c24924cccd30e32444e905102caaa80260f24eb80d12a854d05802e735968974a2e98754368a6c72b73000001111122bb2c0a42b489d3da398950493c483c64b42d25b5d020b2d42b20d9a9815c60c22266666aa8ccaf0a5202814424d1802e748aecb20d6551892e70b578e49136eb366d180000111112a2b3c22c38c0cd2e2398cb01100453c51d2a1bb4db6582328c9c8b211de2c60e23268a48666e914eeeca02c04a24553626af0760e14d0972ed8696d04932350ac788b31c5c08911213a39b2149899aaa80a85c3b56300b91d3a82dccc260d9b4921534bb64d421559c4a0a42a684284264e0170eab213456a820cea09726b530c248d0e76e742386f09160c6c5591c24924a5998d4954ccea66220418a8051e904830da1698c226c19466c9eb2d295cb0eda071d08915e658714135553337473890106461220a51c573067b38ba86942c4598a281439a5c324b786000008888995d9609219a51eae94c4418089a241e3252168d98c5ee116c15d0e848ee8630111100000565768648314945a3a632209170119b78c94536a728803b45c264278b53ba28e00000888895959e10a2ee11eae50c4418248ea01e2c4d5065e9994a7051e82558c8da96303333122221117586936c796ba4b500019352931289146847a57824a0643156a07824b7a8e10910000008cc9a16e09d165e68ad9844dd000a0e6e4d54a2c528e3281f0c5969c6015852404144231331221753b448396ca1b670098423442b99a571650823730a8561a08675257b88e124f4ea094a8666ccc63221657688802d064252f8e296c680c610b457912f752b84ad12f42af5058873c20889a2b2999a22bcd0ad80c0329114200ba8b9b4a184d33c23add34b5cd2149e399455c70a6a4000006846ee2b0ccab2294b0704280b20d68b32d6470e348d14c05634e6e6554c16f20088882a1a80023d9a0b3dae11cd0b430148092ba028cc11a5ab3d439d4da1e2542c62b43dc9092471106ee4e666688ce36aaaaa8e85202812c24a6102eb068c093995136cceb56455972e256d9453951441aaa9a0889999a24a2ab5130090213bc318aa0ac9e042044de5350c9344354bdbb55a93c5c90a80444518cf34e0222334b1009078d262280ac42ec4130ab12d7578e595286e8f66b47564f28430388b4d343089ac19a222a80a13a4991855889ad2062b94c63ac33d91acdb354945b23ad4a0b2646668891062aaaaa4cc6802804e2cf560b06b28c108503524ee6553723917578d46d34f2824924965a0d04ed54d5212911d45dc880482898de7192ded4821140e72859e32e92a2e7160c7259099ea70111133333b776485722094085124ab71932270647049a85b678356268ac659ab6513a8a04445110d2649acd20980d4094495ee45121a41ee42168cad9e1e9099ce27225d285ae283b4b72c4a33466211555222016037154589b1c5b3207202179a589c446a389678a9c493c892084455dddcd55511611a0d1004c10c58ab005dda150832c92d70e6225ca6289adaea56eb26487a02222cb4885601111854770683539436b0722171808754596abca21b594aca6b34929c179415b119199222a98c32309ac480a8123938e0451b4a402ce539da34655a9e15c30e4d39cba54902846266244368ef660e14256caa112846ec409126370b284e26ad3492ed08ac710422235133444159764676a85a02a046231710293694c05b431a58b7c9875a7895182c95634b92188d0c50e225119c6a941d40d88c4ae00911922826b1ae1c94566d1d6866f2468e621849248dd5ce22208ccd1504452a568910048109986c1c62a4d2011ef2daa48d5631e6a9671ae705558ede78756678111574584996450103423320716916678980c8542a37621ca4548a5b79b5acb28c0e668e1d10cccd49c4a6888805421c591ac2451a4ca02e0b2dd6961d29a9725ac729d48d2e486168541773b224c5498663990120c53329a76c76429054021598367ba748b4ca3a1b86c7ba94224dc444ccddc5ca2220888d0058119550ac2c4620c81ce655aaca26992d1e7169aadce94925075391113339429452652772301a0287686b17c1503749305a248bc641a559b6a48ab94283c940d0a4444c88d2ed1d112158a8058260d5dc422c528a0269d8f29649d1471a18eca9a2d164aa504924925573333111494f678d99884451760a2182a64e73905356172c08eb14cd0e28494aec6a28ce6c26493c111111199a22333bb0ac9b402a038d0a411939a825d303ace1a9dcc0bb4c6550acc5a0d41490000000848646ed666f8e8f233456ac42d40681276b3068e394b094c4ac28ece350a0b05720000000393991b2cc620bac8ad25b21083863dd1acc9c131c53ab95a41230c1c0d31a35047002708f2708880c8c6228a66602a54504ecf62ce2194860d2b750f52ac6936d10b936e770552820000a2a7b4761222504a45812897c63913502a00ba351b98764a7845932b74c439864567c921d4c6585114da614050251cc888e9da6012a82c55321cd66189868c615961ec9f802221a1597860111b8276cb30294a463839521120966b0587c6ab874593a83cb5c5731ba74941c4451095dccd22932a4891e6250041a158c804c55329ca4c2126d69e16d229af0ca6d5a8acf1e684d66648eacf78532b1024448cc03410ac6f3487251704188037914426a88e3758eca2925578b2c414cbaa5b88b332a1900a8229921d4840cb3b4590361bd48da913d421be0c11d32420f0e694244a928222cee888c74c02a06b065658e22f24808c15172e52b566c72d516b1388d5653024924924924222222d2b274cc8444444e0a610691634245594c0cf20f26b69146b0f5388ecf2cb6851683280330b34b9114ac841ca8092412189d5b4bb1384c203dd2e1a98c3b463ae5ad21ad1634504622226c444666aa8aa0320c48f0a362ad04606ce0f388b51712d74f5706f492685951400000011132bb2c1bbc34a0d1d2188cd83903c93c4e34229db1ad5ba2e12a534081933c60222222000acaed278b2c524f47086042c300d528f358ea655097166a8f80c8a4f6a76031c0000001112b2b3c21ac3423d34a188810293544bc0e1aca0bd5b3995aa158cd29a9db0460000000ee8444c86f176972b34f662224a10e0c52725490cb46cae902b944962d0606c851c000000212119934d93c2a2cb8d15bb089a05a041cd4a9a961c253435a3961b2bd0c02b45c808a4aab10268874c2228b0026108c44e74a30808ed6132764ead55136e5350c2f524d36b1c208aa129aa24b333588921b980985ad43b410b108622185cdd342994dbc3cd92e43d11c2d4ca06688c42aa6d53324a908c8ee04e071463220924aeaccf80ce917835076996c2385134974b328111118ac2399c1aac221bc8c82b842530b10128a65b9c502c1b5d3e20dce34d60ad930d324ca08223326444caaaf483507294a80240c4ec75962f220508a8096cb8ec79513172675172e6e4d13019a34431bbab0088da1b2aa19c00ac93891044a0c3d3a82d85923cb56654a5659b1c5249d9564c0a9e5e145a5a214445d1d15518c058114c88a2dc45c1968e82950ef24a591eeb0e26e6a190b2658496664a78114375534015035122328691690a5b40a438b972ca8636a4178b4527a84124924924662666a4a891332442444c72a0281082f8e064b349732d40c4634b0f750ceaf8d714c8b6550f9340888888002a2bb49aa4b6493d2c2181080c0654b3cd5bab19425c11b25ad39b12631bd8c70222222464aa8cca445060e80a6f2d57224424a0d0a0d8f476911469372f74e914372cb181a2a12c58999a338bba2c80b022b914b62bc1c1c86580dc4a3d28dc90d9234354993c52c702222224c48b0d244a4728c0680a90eef80244350d33412d7068b56ca472b56f9470350eb2020000004242332796c23744968a356511040643b34993b82b517ac751a8262a7818b25870901109110c8c94958120168d865c425d18e2a0e62d48e91c65481a9de40984856da00b777211432b2a1a8745223330130948655b27a140922307c69a87419a653c658ba8c53864994030c80464d1d61604c909cccc06590ae12028a05165c0da9b095e921ea48f2d5aae454eadda503666311472534511499832440170862529bc61190c63408745ba82373a95b87b4ac973ba869424889504e65556163098c55e51409c050e86280a049a471701d2e4d69d2db2daa1cda6cd5d0ee6048444618d556e18d19ca4a21d40d425ad0904050eb16261c22c8daa5271c5e6b2c895e8aae06508134358776681154280170456243930b6317a9780a425682c53879a421b5986a298405d8506c64098241c120a319f154e0e5c92529e619441098deea44ae8006900d59e1036665552227451116b7b5734433012038a8919061566253ca0c7b8943a8c794b97b4aca22b8a39a1249249555555aa91109e0d99984dc4cdce5005018e0a4b15a96d0c1b1286e271de4aaf05ef20885ee610ea2690441c66677848555744433367010252132309c564c7350ab6514968acba81b9c87a2b94b937942221cc68cced8d994854888d406411e110a6e1a9c0c9b0c296c5f2e89652856d95f224d20ae50111100a757ca0000416956784293c32b84a51001174c684829635873596b27aa623b509b759404445281d5e180002dae559e90a4c6c962514412c1e45a90ca1aae1cd65a98a0d409cdac5ce5048c448d10cccd91228a048895d00542d5eae8e469060c81b1f2e59e15a51e32e9a30a558a6df258b12442201461881107385a297607538964842133b074b598564c2a017a90516920841d41a5112984050ccdc04e149d608e81da5190c2a44ae62849598569e71e0e2d50a1038452512226931114aa4544533301073687202b411aa2039b85896ca95abc65c9b786bc84a6739a12489dc5dda0d2914cc4ced954a480500ae16a729cdac0d4b08061ae6a9c6da562592a0724ed18a58377564a350111743c701a284925205b71687a630638a9451c84b9c3574b3929b83841998c525dd444590d540608d08d481ed86daa01d422a5d16610eacee98712196a5e10553395649022213345540268c45871a9b32b186300c7c6914279a1ba5957a4617a838801514599a40445d0d15cc0588d20c89da546a5590230ae29e6550deb2adc5d628ee1220484444465a1a0c00000229f1d8ccc92965531485842ced88ce4a1d26ae1d669aa1271d1a2cc2dc668111168a5b0000a89522246948953787b410013a92b7a967852cb06a385732650c352880444522dac00026299c8895208230de5c544014d68ab2a51e1add258d24e99f0c8ed86284924924924842444cd0888e76aa2aaa4f040260ce28a924ad9084138d586e3570b66f53156d072f3785350b34088888999a322919259404a81ba32c0d0e1c12402983514e3dc13c334a5594bdd2bd30c6010362268e666b0eeee802ad4824450c2ee0e60d0738b3491656b88d38731368a758511411111109cd2d2408889a01a80abb4590108a354843d4e2c1ba32d324dcb1c5bba234b94602444442862222ee8ee52ad0091534ca60364e80624152cb1572ce92b066cb378d0784b78f240911110800888aaa2a9a5c349a3d044b018b12863898149daa4d43b465aa3d5b4bcc55315aca10b100f28886a8c3410a6668e0264e42c557314eac860680b7152caed1532396f4396a6d2e5280888819312cd00000bd3cab921ca146343b2881d500a5925cb94362d5a8149adb41ba86435ca1514e6226664b29324eea449002a1068cd625522e065190152916a4cac2f789744f588ac7732834c9188999321bd549242d9280a814b3a38dcd0a51c83182d13dc62228bc595e431c61ab454a092a222c1ab2ab438894924142980b01c0b94d020c4bac1851b0a5d633d6291b4d5b965c93de24b0cc742867222cee90a403012ca864e60c34f46c18431248b308f56b82656ea574b308532220c4bcc3bab3148288389311d986423d4b03e29dc0cd4ac1a353a91aa310a1c209246ece6a26666903768a84cf00240a50cb520f6296714178c838a5312d890ed2b454929872f24442c1889b11a2ca42238090233a99488448c51a5822e3b4d352c39ad14db0b955b4c30ce102888aa208a666e0264a4ed04700c308c8616e2b346d2cb42b52f0f531356850843a665551a9c345d9b828820a9315c83d243d584b91ac30a4894bb239a9cb310a1c208d42cf0c244ab0a88c04e6ca4862030855736812062d52f17138ad97062548af270828a1111755596425222c49678438501037493201b12bcc50897a3ca5b4687acb796a3846cb52b949c01999d4d60044550d1ce0050a520c8ae958655950324e1e96c59cde26ceaade0932da204924895495cd0a304cc4ccc919481e80615059d14e6ea30326e4c85d1a05a2692e989d72caa25a48242122665543366a37015045734239a269bb5804b1657a98bb1a67c9381c76a4828404446d14a400005295cda4de150a189042e042894e5c42925891e2a5d571a422d5e103433695aa01117357401524612420a73168896a092478b35cb483c9a78cb557b638408088454e040468a5dd02509814e1cd485a9308dd205431a6d64ea1a61d6d86ad8a1003368545901119343547015787a4221b931b96530c848a1b6958462a6c462b732ca68800dda0d5a0044551114e0052559cc888e9c6ea5502aee165a9c872d922cd8a1d3196620a0800712924924924a42665208e21ddd08882a0450d551005db0c6d4a4615d40901986acf216b20d6f09ae9124e99d2df268811111122222635673926460930a45758b122160c7803ac948b5384a6753a9b8978414a57900c4454d55525cccd55aa45908880482d1ce230554640c82659ee9122e9a699e08dea51a14ad2a604622284444888667978b512ae802c10a264e83852807416d3750af908cb4d06f6caf9534a52f2c00002aa1aa1ba31a08c8bd1bc5910b0428c8454aa39935c301a1aa5c138b50132d42000004244470c22308592ed6e59287506a36920a4d2030d366e90b4d04f578e182d748ea0a635300088b0231a2ca29b399d2a8b3300c9214013e09b2d38345523d91cc2ca5bd4a55c39c0d9c5ae4c0422248d3244448ab4d03116f08802e16c727002b3048a8408d82f157912ce7596aaed47846937342888921111aaa9a351abd1cca2380c8338c1480e12aa324829db3d464263b545c9d1bc5e1b95e4d0a222a64884aaa66d075522a899802e070ce5203094b806b984c916f2e55296c77345562c5193734248d044452dcc8911d9999a6ce4a0d5404824d5e32c5984952428972ace4a2f2a126e9deb0d21295f278555341187a431a89a57599401029826320b5819a940c19b4831b6a7a6b2335764b364c78e000004460c90999810eddd25a6ae1c54d94184a6964092068e16c0d0add48e291c1f2e23000001113284365303087a496ca3a41526b09109a5b924678b325b7123864584a707c128c1249228a88b91a2212bc1bc44d54cb180b029892cd0c45263c823929e35c35bc51625bdb11ce2564dcd0666622289050eb04ea4aec1280a91582f2702690e1772b8c54e4986d3434572ec4a2d51808889001c1114a193a3b664a451da8b2a38c83c9281c1a55bb2c1b053bc10358c1285d460e2220868e6a666b22e8d2a03052ec045082618f75726834caa93194d1486caf50534cb1800001090c189998cb2c3bd4add2539232c81934d24858a2d3c14059be1098c2b3835a1c60e22206a6ea688672e2aa9203048ec045162602ed4b24708f4d2953916d74aad50738a918249211111120308722246447988bcc593ba567244914389a290530b6c5748536a0702abc6378051869a1451405250d8dd99a68d220060909408ded58324e1e60689d52dae9d0eadd6866ce171a301111222664446729671756084029345a701221646305978cba38ab7595386a89b13b598c000004460c8d15560e1ca9256ea2c85996414626902420d1c8d06dd899e90dc8e8dac8230000021218314555948b37495ba87c2665905299a430a163478280b1381a46712a067838c144461915d4dd18d69e5526004091880ca68599d6c161ce128a6df2690d0e2f26c4eade6384a82222b2eaaaa690f110c792766548c02058e8056c3142a700b5516f28796ed3358c96f247564c93744088d889cc9d12a9aacd59111c03824a3c32030aacc91049c3d5e589ad31e3c353b45ab120c9074888864d66676aeceef966a2444d52a0810d3002ea8e4864a055566d230a336cb8d7158335905832f484a0004094924924920c80080c20080c10080a80080a10085248222248d544e44896ccccd3332026086af162d4345816914138d0b4f52650b6f0996718aec64af3c064004061004060804054004050804290000111116457658724b366825a9c45326011608bc78939046697ab142a79354b27a130c99203080203040202a00202840210888880000422bb2a3c8a34512d343a9900b845c0d3a54cd931a3060a1934da949bd89e35c8019001018201015001014201084444400002195d94a10499c90e9a16f080541e606dcaa65928d5821f250d856520ec4f1ea400c80080c20080a80080a1008428222ccc6d0a68a914c10a202e4a48641234c3728090170a54f2b26f8c6ecb895926cf795202483200203080203040202a00202840214b3c091111333352292a9b1980a0548a1a80a91bb5485434c5ae13a29c0d3e5dbe4c211cdac901840101820101500101420108445488894d51e91dae4060194c4ca0054ae561e982711d3254e9d1a5cd26a118a6a100c80080c10080a80080a100842226a8668f0aa920cce03048e42640a386d74a0b14938ce8d367362b152ec50c6f708064004061004054004050804211152224553744476770190653132871427058a960a84772698a39ab68451a2635c840c46815dd4cca995e5c20c999a111005926854ac05dcf0d902611ae630b2a54a62d72870acca2d6a789911b3b5b9222466486397566b333012037825c01cb7a26304b38a17c564759a598a4ba1c857ab49e1245666457b33498573111c96ab6a67843010232452ca611903b7503c9c478a9cb5748a5cb628976a8b3a410088991800421cb8c619b352cad43d1212e0c98081c428cb01ba58945b52233c95035a3c70184010142010459a045520a1cdd40542158490cc1a05de6a24324d2c94dec8d249258a99d1e03161a5733344474396aa675b01804615229014a383a54808a9367c9b252b97c71bc32b94901240422236ceca64453333210b94c89402a96a6e52c336301885460d9370716eb8d876eed5069945093c2088bb9a21b1bbd3433b443a80c83a2991460d38ca584a855c2b49d592e41992a653125d48062220a8666a814ad132cca0325462845362006e72d0d4b0f536f88ad4e896b18e54e97181888a2a999a225218acbb280c022b111548a28b9c82184b3c5d1452bcb5b9be5d1c35cc6092277677aab8224443561598a49b3330140867265b75a802434902891bc51a658bbc159a9ba34378c9e18c5c24599914266591ded69406098c84ca31e6d119c019e6acceea1146170ab2915e8ed6407111666753b469974537480130651222a01964976ab70c5843998542c8a374bc838ab58c2623199888aad5689c465da41040a0d20dc215af0866880de6c56e5a9f1691ced1984c96384924920a10081288ccc86a1e98a91155547265f0c05009c50964d5e62b02d1aae2558ade62298d2f2c54e0e61da600c20080c1008222222224004444d88a76a6b1490ce8076240324c07270d60f492b28f4ccb350e090f3100508040900001221114713bb8793742895a36b03c540b26218081a9143762c379a547469a5165248e02840204d55643c4ccb25b2999a040a80d02b93dcd5c194d0b489a34141a2b43a1229303b011a450142010244444000c8c9aed30925421228a5d959006c0a8e0600e69c08d6699c4d592695c55c9a280a1008128222aaacc688c7412314a030464e8640a2eb32c168c158eb2a7174756c8ee350d17251418889921999a324b2db43392100b82b454ab80c90c9b1046362c495a5422bca5c653929dd4909088999a221d4d9f1c8ccd91008061054c430a1aae0132e6a4595aa71e5ed6b1c9158d16240113347545705166401a257236320619359860a874b8578c439b84419a46a577c1000888ba1a1abd25334b433b9200c91bd592ca8538424bac5d1e29aa5e341e25b145493641ca10222e686b06628acc80212c9052457226e2e610174d68ace944cf4b8a92654ad0024a468a8f32a44222228706aeea0920eca50c3882e8130e4e0c74306d7599356474b7276d032400001088b6422b40e4990d2bc123aa1821ad89cc04bab3b201435d234908abd040130eec222aac984530d20840306f4e740ea99825382716cb6d530d4966b70c462b04249229991904133334a278670a44482220135a57128c97c963420b304a57c6a8b56c1a68976b5827c469e00000d04c85c87181d24561682a61ad481901cd69c52689ac4b1d0d86cde4a0c58a6e20411163248445375a65252c333010956418208173bb403654bc968c6a9b259a787abc2a8c79210445d65dd9d41e420cd519006899328c82c5e461c12ead4d8a2612572149aee6148db12382a111173448825455c7bb9c22740106732a6509159164b280ab723374a957c6a89c389b58349600000032edaa450911658444c9e29f2ce148941101ee4459f0d928a14aa514e45aa0c0ed8648 []
private def s5 : State := ⟨[4360,4164,4130,3104,800,225,31],(readVec13 [0x3041810c045802a01440a08502248122090848222811208842901440a1050425012409083201840c10540285880c085202821280,0xa805202841410a045012601280910482240912088844222090a08484211a00c80610]),(selectMasks 0x376fbc03fddcfa3f0f80 initialPairs)⟩
private def t5 := readTree 70 0x400d504003894924924920888aa2aa911122251d54b14331da480b841c8308d2b15d21403c9b465d3e2c31c3e5a4d4d9be21a965308aaaa68222666688244b52c9202c10c40ef8a43470a860935057436d0f172e98d2f794a47192c4a2c48d0889999a365ba322129039029430bd498a190501ca362c5d2d5a42dbcb343dd61948e4c02222244444a6aac66502708cc12806960ef8344aac2ca15277890e724f4b50f37912d4296cf2c28583411133334417688886527690190265427c8a1832043b964c57a91b7657c29496b7a582b3a9a1ca1804459c9905a1de0cc0515d480c8ea045d8d501272ac9e729a09af26ad4d1a926e2848664c4cc54f08b50486222a888602a1250ce3664c3481276e8d52b179264f179350f956a7792f343432a0a211129a09cd23380901b40293ab0a59419858a3cd42d36243cd5e5d3c94e1b45092b3248bca22219bc52a8aa941980983c1495333caa181a55ace09345c0d3a955be4c6359e5a44c0660244042202e50b324ee86f4034ca09668522eb28b14d36e530ca0d0744c7964b831141a00888891111bc3231a59abad025cb028a10b1284d51a3cc5b40d484c3d9b9c61b65146092c440abe4ccda91c9109b33aa199b80a03a0b11dc1634e29842dd4bb23d5b63ae51dd20dc11345ccf13302234b4f644c00030eb284e86d08c655242142ea9606314d80ab147790ca4f22760b18089b4ba9bb2a92988b231980c0192012448ac8d33183a454da93cc51a3543bd2da93cdc6093bbbb04341b2a618888ca3a2a9b1900a94c6010d38839ad994b424dd2e2344d5d659b4255e14dd1cf0e30c44f5068ccc02333268032a6b0865642c4212c0f8f748a714ec9916514b788d386b180bbc898d58b01138506305c15a01ac2290b91c5343cb08192a385a1b0e2b4dcd3a29cb4609262696a2528324a31111366454333014028907b7611684a350529a8cb7457acb5a9b3cc8b93728c9c1910860d8d9c444d98888cc05c0950166690498c9cc1f20515961ea69ee272e6a0d50a6301112226465534463b3253601502910787a142962560493b8c7a4c968b7a53a89b537248c044488911254ca50e8c94d805409e41a1ac64851e50168de2f194aa19e29ad4df28e11e304a5e6590890520e115605ddcd8cd129808c296006ca549d0e8d29b29e6058b1eea31ac605a56c566f280111114b679900000396388325492b6287a37100551985ab9426a436b7cb7343267a08a61900844464d1d09d15128888dd68058259c21684526e089e94e6e9d0d5a616a0deda0eceda4a404924217156728753855556411944437013076902a8156154a9b44298cb3a87c6ab7a9bc2c6b33b2a89c206414548891999dde2a210050dd64cca8ad81ca1981146e5a29ed1467292e56b19ed4a305253176a3348485142249701604597238a587532046b93a167cac8524c8b9b91c2cb9a8c044444a1dccd11112e4cc89d418c2a5ca15145185ccc81a69ee21966aca1ae95726c69e12402022257ab9910111625988034693a508734721c47298435c061ab653ab78b70b96091a52901248d49450e2051910cceedf266658d515a2080682c9405d6e25208d202db1ea4aa5b1e8def18571a9ce491ea000000142732111777755b4b9a29868abc61398074570182396b5a23b5a496143263a49452b096184445a5d11d89666662e8c94dd4050190e1cac664529a02b296cca19d4adcf2d96b2d54d0b258344936116662536126aa49b45753580170543082c461a69587c7bc3ac17529b2c3824ab892b3899c155d54cc4d9991264e620a129a0e00500dd4048964599713226e9d89eb08ee8cae72dc5122e9e60 []
private def s4 : State := ⟨[4360,4164,4130,3104,800,225,31],(readVec13 [0x3021808b005402881410a04490244121090445022411085202881420a084a024812106403081820a8050b101810a405042501210,0x1500a405082821408a024c02501220904481224111088444121410908423401900c20608]),(selectMasks 0x376fbc03fddcfa3f0f80 initialPairs)⟩
private def t4 := readTree 69 0x400d52000389492419000c18400c18200c15000c14200ca5233221b8889999d3429bbcaa3331151222890610448a38b319642a1bd5c863e40dcd5d064c44d5b81965d55068c4c68222664689234cef0ac0301904a4e8c22f66d208195730c50b8f3447568b2eb46b9752c061003060803054003050803217877266694988860111087643b2750135c3a42097168896c80a91b56325bc4ac9b42b725342cab49e03040182a0018284018ca406b827328894a413554eec666f20290a8244f6352ac86072c1596b0ca50f9763864cf9166c971341a088a2a999a242c0b380b821b111450c28a9a02583dd34c53acc134d2cb45391cdc301660c6e6d23545764e4662092ae508a38d7557300070ed18ea3298498c664a8c2652e318054003050803114ccc4ce32912eef402220cc947256a030b2a86590436ce14ae0863389450537872f74695790478eb3c0c4899bb08884483351800143a1bd222e2d11b01188193d45acb3c4a2d8c82e4b085b2c6090508030949246b050622666688ea2ee5124493402c18ca8f670e310641496b4d91942d2f28596ad356a44f929341a8889b21919aa242baa480903243c94d8c20e1a852dde323b491d3563cac563951b5c508888044001d81d4a14994245a9d6c4d10ca46280a642211d5c688d9d2f194ea1016e9e28815015335460676013a6594223288974a370b06b95416812b84757a8395ab7a26c8c5ccd15cc45555ca48c05019255a32244540e6d4c21e8aca9a1e988de8a12c991ea3086905544478451087333540132b217623a9b576430840c9587568a9a81b761c934b6a28c030801830401889bb9ca99992208a42a221180b0430952d5b8dbc9a40218e3ae4b14c512db55a949c34e46014200c251d088bb1b43aaaaaca22149900a01a341c658aa8bb204354bd95d3c9611cb3c95d62a43148018200c245988cc1c4e6888146170c9a81d161a4a90c85eed19e1d428c11162c302588df00a100612eee232a8a4c6aa6aec87108720300e8c465142b396ac0d1397284389476ed5047356745692424e666eb32a48ad14aab06e276c6894cf802814ec25786b232a740c818f714517852e8574d03138752514842c0ab91319bbb8bd2adc4c19a00b0230c92562bcd01299c05952e3254dba0dcc35d63a192ca02222206eb6e0000026d4ac447293864b116d620052b457264286acec915708ea8ed8150a72424920c80060c20060c10060a80060a10065304d0684223288644542b2ccccee802e0a7084f022c80a4f413178a6c7953756b2e4693570cb967380610030608030540030508032134111455333444858637622250120968a49718513042c06b53a9567b9cb724867acb32a9b9203040182a0018284018c9a32b208999a224c8c965143900b811ac243b4899e21034e5b2d5593c62b0a43dd2e312d4c9015000c14200c44d1555044ccd111da5ceaac8da40602e1c94995c68ed0c162e5d9645a0a9f2590aa064c92ae5045494611666253b226ac7338856bb0170948152c421460b87b79c3a139cb9ac3752c65a32b8a99a115051a059998d5ee9d54e62a15dc040950c80b11e95a1c31a12e4e9e6cab062a6cec64de58d260 []
private def s3 : State := ⟨[4164,4130,3104,800,225,31],(readVec13 [0x24212088a04482210a4051028414109404902420c806203081820a80520285880c086022901410a044a024212088c04442211090,0x5202841410a045012601280910484241120489044422111048504242108d006403081820c086022c01500a205082821408920488,0xa80]),(selectMasks 0x37efbc03fffcfa3f0f80 initialPairs)⟩
private def t3 := readTree 402 0x108800a254420028952800052100052080051800051100051080051800031100031080032520a400512920c80020c40020c20020c10020a80020a40020a10020c80010c40010c20010c10010a80010a40010a10010c4005f2922840051290a0801094001092001090801160000950000944000942000941000940800d14c00014a0001488001484001482001481001340002320002308002304002302002301002148002144002142002f30490008484008a80004a20004a10004a08004a04005c950004a820029420049410049408049900011840011820011810011808010a40010a20010a10010a08010940017930140322571356106a83099216845784923765948756a675844789a6e0a20004a10004a08004a040050a1333320888a222111180a81ab448b6108211b903d2dcc1e62bc1dd4cc3dd13dd42cb1a4d49050400250200244c84444c9998cccc8899a00541d1164058588de808ee2dd629271a715e22a5ecaad2614d09ee5828100112888688524442222d10aaaa0e20c46a908ae58372102132cf507976f868d536d0b92eb4634c57301bbabb9a0889999a22444c20090413338bc50a1ab02184ad14c635cadd39634625cace529955acd0184002182002150002148002142002a50610010608010540010520010508012949233333398b257769924444451810520167344c397129a0505798a628ac576b98a6c28a6cb34b679a0d044451dcccd111b32480601889546c701d0dd9280e59ea09e6d58e12596aa0ae5608ea64034111147835a944222220150739669b121783b047a0c9a8b4565b378a5c728593a64286a900000001d515194e250a2dc4e9308441c2e5e99e611a8d58a2e714e06d90e9a0a54c98970240222222111146756846580b903a7b730912c21bc9b789c58a64b3514a64065a86504834327a9403080083040082a00082900082840094d4c9bbb2c5955461322220b00b99ae50ce4ba25bd458b14c01825ba9429305183294a81a1490182002150002148002142002850608010540010520010508010a2002a9448800a252284005122a2222f0713492ee4444442068128a4d42410394e0f0b8738f56caa692d178c70e8a76d4372c5341a0888a4c19c2a21111100a839bb345890ca1c823d053a45b2e2d3dc15ae24549ab491b5480000000ea8a8ca9127708e254990220e16cf4cf306d70ac2655248b15726648b2a646594120011088aaab2215344ab80b80a192193d58acae32055c0640cd39b1db43ce353b39dacaca614a0182004150004148004142004858444888a5d591d0a0cc4d80541a50e96c4808c9d99c222711ed6922469eeb0f22a551cee5a500a80010a40010a10013290540010520010508010a2002a1489100144a450800a244444448889919d0c9964c982501d562f0484a819e1d8312714ea2d9225ced68de6e0d2e8946a268341111455333444552950160822771c1505436048b369c2a87b56ab92849b7aa37632a8990111999a4389114322a8a80b0139a29d1a83c134c58135d0aa4e20cc5bb54e52a3dd5d13cc7088800a48800e48400e84800a44800e44200ec4e8a610500418c88c425b1d2140e96d9460a51e8649d58e211d6e11e961d031133344449b1886a243370250c565a1b3a0434b8860b658c297b9271a6c729187b4936c989400c4c455955118e61d982440508d08dd6c5a96d903021e19ca56b263285caef21a696ca924e500a80020a40020a100233822264670b56eacd2a42e68028184c4d662c06ef076a12b58e52969302caa91572f351295712c05400105200105080119448800a24444488898dcde150e15c41580991e2a4480845a5e02ee572a10d4dd26ea16f12b0e5d1a8e4821112446527206507101834534289715a416020b93ba67589b735a668c2ab96294ab88124142002252490508010949249233333342227666a15552554021074756835023a6804a96b7196c841cb295ba79189ca8b1387459a04444451114955ddd30d81940c8e1aa07012d5c31e512acf09c96a520e5a9e6d8a294c49e4048422228aa888844aa6a02e07264d582a2a48d00480f187536d12f564f66b52d6f08712d1c140803924003922003921003920803914003910803b94066651013243241702685648a0067a95813471b95788b2536955a397720d04444d98cccd11989a405418a1dc7058190d4090ed670aa1ee691eca2a531d6268ca2a6401111112224974542542890830536386c12021b9055ba4a87962357a47468c94ab9671679a920d5455525da1d8891112c440428d8c81c953106b0d482c659ee2b14591ce0a6da6a2dd2d66a50111111292493c562222380450937574a120218c068a969b437585396aba8b64738b61b67a920cc4ccc894b2dd989c88d4150290466f0c809a3025a6945ecd225ee15b22995c521ec69262480c80080c20080c100832a222230666d108e444432c0680aca96742446e102b580ed17249366ed4af378f12c94254d928050801095198226244455222a8111556401403833a9b7252104585407bc9a6c17698639b7aca876923bca9a02840084a5c5a44443836942386b667770201513170b53846937a047a62cb58962548a92bc98a1cb3b965980308020304020891110888ba335e131c84d21bc200b12c0b5bc948ac501b5280a5bad43381ac11c2543014200426264c444492ae0504dd08955500d411599b2a46448315e2422d1cca989232ddea2698ee5c56caa680a1002129d5e024651116906a80960ccc04d90988ee5eb26190c31029485e2f04b2d621585e69ecd6e712600c80080c2008220cc34a28a668a80cc0272ea446430cb94cc6e1612af0848f153624931495707172f0c05080106400306100306080321402a472f2666640eae42224440290c8ad6722e122e640d58a9570f593096ecb1344958b04d675302a929898bb9a48aa00b01a9194bd2c80ac385232354490d1da4140a33dc4b945a3c2014200225088888bb44cd2800000623d54a2211b51bc12a12885809cd2549b5c3e25434babab659321462815c4d1018400c18200c450d6d8a1add1dd8cc895900c050544a4295e08dc091e8f2158ec625b252a2db2560aa61e380a100112924142004252111111345558622222239740350747626012841a54985acba437963986ba7b89c93a861ac72960110445d8cd25da20404d50c90a288615818c26de5c5a960ae925dae69f1629c8ee6180c100812e0eee4a35448894a280306ea6c4d26f40af74128038d30856c2b3378450a26c91965100508010900002235473831b1246914a3b5671790302985096254b3a0438b2685a2716a4826c578a0284008488889192132a1958302c9cd2da2e0450bb1d8a4cac19203b54140b39b0301543a2e58c501420042444448c90a11c8a45e194e28a5c180e8498d457211609c26993122e41ecda45011826a280c10061282230caaac6cb0286c688020e4e6454122ab130a681692374d64cf307568c914f27654f1c050800894920a100212921111188c23aab33b33249a80a842195109300dca182c55b23d44e64add3bcc659e09b9dd4b4b0062222ee886ced36c028ae8464550380e2c8060f36c54b18b072ed34a6d16a748b10c008888aa94520292cda02d393939cc18a828892034562434a45b49d4931c1b4a35d39c501420042599984550ca0cc68952005c1150ca5a98ec6822ca01cf165869ed49ca612b055cae51a280a10021266712c8b300222f08ae02a4e48640766239116d40cb2f4496d2346d8f4a9172acf297140508010967667145783111664530152a9232078614b6690c30278a945b3a94571ca38b9453ab88a044471962ac000056628888da4e251e1ecc40805164adc312acaa59e1595229d09944b16e40483100144a12400512921440051288900144a489100144a450800a25088888c11944442b999919812062335489810dc283bcc3de54a2b29a15b54cb3e52a3ac8d432cc02222227286a8a6d487680ea06a4ce2428130a0d50c6af15259506e49685752d0f36852c32003bbbb9889199d401c2d80b241295d0bd80b9b0451cae4c2131a452dcb2a54dc8921abe4c80aaa8a4cc92932222cecc050028e6f46ad2c13836321948e47170852b46f14ec4b70a718320220a223d1ad5db31899a48290390945d2183ccd83344e528a1bca9bc50abb60c132c0cd45c902222228e88f46b28848660ca0e64ac32280865610af10f6d9344b504d9378f310d468526324088b48a1a22b2bb261118881a8241495b89020e2843d235c6194d5329cbdc4b5bd6450d3c34a084444448ccc88894194e631a40de961900904c4f1ca4124ad5a629d1a2ad651d6ad9ef2258616603626663111233298620150347545716c812637090b269483a284a977a895bab943ab88105a8c658d8d10e4de2221512ac05419489c728d2624d0128085671dacd6e9f18adea631ee89a2e70444800a2522440051222220000caeca04882ed724b40e6650c294137229012ac64f4906ace51569782eb18279512419142088a219cb0c500b82a12bb101498d4a01addcc32d3e4524b5b9d94589baa53430ac6a026288c6122ecc0284e84470b4a122cc80f566cf34b1647630f2b516771728eb1021220888919930c225c031d2dbaa81ba010a21c04c415b2c9bd44b393cd4310d0abd4c5088900144a448800a244444000195196ed9c4c9649284e8ca006d827245e02558ca291d15a8a1cd1e16d9f1cd16e4877710361443a068990125724328497b569640b05b316a58c1a4893138b769a32ca78629c94048511c8205a4050c8d4ca2a541c6d9029331da0d66ac9465da2da9e7119ee21888880772333616016470145743229a0838796380cb261a549b1a9b56b652791c34b7a8a1248e1dcc4448ccd15505e5d0aeec0580994a62dd405d0ec290e9a62c9cd69b251524a2b2858ef2a26837773a14333321a25522201084a64953c7a8450326701c5a4279618a618b9cbc95624b98e21c04451119849dde5490050d48d4e8272e05dd08192d6a608ca5a2ada2965c6992609630a71033262a8510228759139465804b317b43202a1c97a860b45a675988670953c85c268c118d0e10d9c449554888c05c091a16e0084616a4828d92ae71e245add19cf2e724d526a304924921111112267b4a555552363a024063785ba150219ba0a898c37964a294367768b49392c187659608888884591950e6419c2298e4c4094a6c5ea5dd0518e81624563291182a162e0d58a200111115323a40525bc805a76727381315054928069ac48692968433b2648a97b4ba618a1a444450d8da1291258888048295d4c9e05010658826cee6b1e15a9d0db229d6ce11e16a3834331885778111664582017085432a303121676978a4ba593942b65879b422c6569b5a8c14615c924cca91da2cc8804c09d15aa6d5009a10cc815e866e31ac625f20525f28d966a302022391a6710112b5b87438410509b652149221c684a350c79b983675ab3687ca859718c0444715aa2c00005a6a0888d64da51e1ecc428051a4adc310aea1095b159229e55e04b1ae40492225546233713493211104702985a1cb590926310b58436a97548b1674b8aa6c73ca818a0444508c8d5e5a1410ea2de6880c85c5018d422a5a1d51ec49916259269d4629f87947653331145601504523428a19364106b3c7a698b2b96728a4918a5327687c24499148dc4514c0541950d88cae5dd841da2a08ead1f06a4b2e0c7216ae125f096982473151643017032634557062a85926b8193b487a61a231ab45cb4a9827c109200289485100144a22400512912200289353334117845506676649018254320323661aba5058a874cb92aa897c6b49b17419c76cb59201d1de198cd2d86e2404d514908829eddb18c2e9ad2455e0a7144e28e585e14e50a21802222168446a7368910145845323a928089640b0716b3758a5a16b7397c561a794b28811899985d110d55de14c04c0914896699c069d1832d8e0a69ecec5e2646160f262925a28056617a244081b659922012345383ca76c0146294203a856c7b175968b1978ba52974a8c0c40e5621dc840a8eadad1610e0424a54c92cda1dd92e6848c3296c1864995c6b03219e30037681356801115a44453801495632228a7101bb540a778596ab23ca79643b862874b65990301001681001e22000a21000a2200062100058a414800a25212400512921440051291120028949122002894914200289490844469a0e910d0889ddcdc0540d09f005e851a8a6029966e0f2e28e559ccaf25a619ed596f12682a0007484005284007282007281007444005244007242007241007424005224007221007c2606a602486402d286274ae0f0c24d4f0b2f24b086cf0c92b6a48b1734e4088888a2221919b13349da82103a83cd60a21c330144bae55d91d32cc3e5c53512dcc1a8c4ca12e2222e6c684b28f0c444402a0860963024726cf418c93914aea4772cae8d130b56ecf5165284a0888a1bb9c349a23911280c01b84a8e093ca3a30521c32d5bb41d5ace31d955ab144155e4a0000000ca86a86ea8cce4690394852220a070ed0d0f6cb24f746e962552a6a958d34466592128088888800002a32bb266625c2cc1521b914d0980c83a4e42dbb511ac31d5a32c5bb3c29d8985d4d08444444888898d9cdd8e558dc1600e412070689d89d82ee4d16a314e252e996e9ead6611909c660321111266633322264501706302851a166382a047894ab5c49c5ba78a9547b49247c38a0444444888894d58d95e0d519822415025eb0489959942ce31d2e6a4e2dd2b26ce29e90dc906b2684000000868486c4c6e8ac6f028923744b842120a92c9134cc784f571502ae64cf178e274b06b781382a9a92a1a121b11bb832c0651341084dac22ca44d21dbb50ad30cb99180da3b0598a53c6080000010c910c99cc90865de11286e89f1440c191dd2a6198f0962e608c65719a562ce306516dc2705235552111137822845a01902403267c51158620793b84a6737a489b69ab3a764546b38c13ab34a8cc2e52a518889bb93a221980a02c0113630cbda39835ac4d3164a50db6155b9d4dc1e21ac651082228aa4a666890ec2f2802608a044d722aa2688144f50d378f4712c4ed713358c719731c2444800a255914c7044a9c8d45c4d9251154c10819c2262d845294e818c9f2a62cb251dae2f14dcea2e460a6e783111385524443357619570140640227ac18514b30b28596a7b86b739a3c727a9853946a8e0c444e4955110cdd6185d4050210089e9865452cc2ca5ea196ec961a5ea8f19adcce132a38488900144a448800a2604448888e5d21cd8ccd9524405c114098a44c86a2182ee5e959321e952e5926eb20ef28d712260111100000545768428c7c925a4b1732591007978c98564ab37a8624b4236a8613a03ba48e2c44510d115d5da0d048880d40482a66dc510a2e006168e5b1d9d64eea299edb22509f1a384111067775b9448a6a18a0153634222b01771b0460958c63725c386995b2c489b57a4938e12b2ca20a21391a8d0c1daa00b82b81954930a31260561bdc2cd409d4bb14dc2b1de1c62148062226a4aae464508e02c04e08c6cb430a326132f648d146552ea97174957692b1042499199e9e1c8ccf15444599a49d250e004c250086a185d8d170eec9d2a25566c72225d6894ab2e0af2529075111112224448555569a3260820794366c0a815214203978aba89b747a43b6569a3b23b179422104444c8d10960a6559d49404c08c191d2e0464dd2a164a9daf288ee11af1695dae59726a5043222226a6584a11111887560350b40791263a2168869a9c43b573ab64cc7b859734a5b91794121440051288900144a489100144a171122222689b552494333304508a064131423b72589bca78619689c4a7b9b8657a513236a79610444dd891090ccd9cc0540d80861244e916cead5eda6a0a989e256ca291e6589663220466438111949331344740150350227a963149836ab8512a7c4b798a29b768ab65258ab8c088880000151951d8859244e89ae0c624941241e4915e860d8d1855ea22e91ade94c12230962488381634551116747015042032ab89187c756a963a2b4c63924a784ab953b1375cb8e1460a8d8a8d5d518696de1980642150ca4f22aad581008e05659ddac690b121cf11c9ae5f248846766184955114293263544015042032b87a16295548386b7a9c139a78439c7aca1b5276b940d244444c88d0a688ccd5609805826115dec2044c966818cae25d311e6e9a1b14aa3189529e5049249330b335cb94155ba98aa9554223a180a04a192b5b2cd12061d3dc8ae430c5bc99bc0de3c16529264b5102222224448888ce6506c6ea0481460b2e9830428ecc0b27578f0d14527572caeb6f0278b1243339a28c2c4ca88a9914b21a80c03203915d30a1434d00e1b42adca192c3cd18a1d3d9d3cdca0800004885145cc8661e59994c9286019ced808a15a4e9c532e964a301055e6de62ad1182d648464472733385151460130650622937497a37b0185694a24ab521b86718b5258a4821ddd64e11125a2e455e8ccd58050250088b0dc4e90f202256c5a8a8659629ed54b21d96d29a5047779b1333243111948564280160360525ab711c3743046589b2a2869a4b4a285c8a77ab5394115505d8c88998446114d99562100640e40ca09d44609a3292a70d72dea51d0eeb196e9e166f0a68468884eecb2ac6222b68e448a7002c13006434e82f0a47736cb24f5194d16f36b587883451953304d3c40e2babb3254a103084882991e34c432dd923d2d8c1954b9a21cab213a90a1c2084900144a485100144a22400512644245114666ec8aaa2aae52859802814ec6a724b167819143296f4d98842b36d52c316ed16574f940228a2ad34121119b3b28acc00901b0213d4ab50949e021a8bdc48b45bac5b9d24c5e15a54c9097991116662f0ed1472889460a21640c54b2911668f80774e4c322c6b28b2ce3524aec4269282a8ac0a10930c1d33dda2b2403904101cbe5ad4592b400ca1bd65a093b1ce20d1d365b1ca2ca12aed0f48890e82224b66674a0260840c42f523448668130cb8f576eb12d8590d6af78653692824b0aa22eccc48ee22472e888a60280e60c556ca226c969530a65596b79134f35704712452d8b2c3b4c89a2b88939b22900c01a821914d58c99b645b922c560d3b210e5235caa452dc2088c252ab022e6e48ca02a0460846f4c824ea91972b8c5470272ed7314d950876f108003 []
private def s2 : State := ⟨[4164,4130,3104,800,225,31],(readVec13 [0x24111408904421480a2050828212809204841900c406103041500a4050b101810c04520282140894048424111808884422121088,0x5082821408a024c02501220908482240912088844222090a08484211a00c806103041810c045802a01440a105042811240910484,0x1500a40]),(selectMasks 0x37efbc03fffcfa3f0f80 initialPairs)⟩
private def t2 := readTree 151 0x801a90800288800288800132922280002240002210000a80020a40020a10021280001240001210000a80010a40010a10010a80000a40000a1000f24a4aaa8888885112ee666666b0acd80c21242698a748b12e0f0176c30f5399725502f539744d962b748750052001850801852000850800852000050800314148008142008148004142004846084466d98ea5dd119111e1c8c08168d8406c5119e4171ea1499cd2e28e72b256e32cca15d272a702240032210030a40020a100242222200008eae08a42f2504d486c8657830a132310142d80ae95268af758e526ac06d791805080009482840044a0a100312905080109414200825298aa933334cc99c044411a88a00a3e259034ac3b0c9d01831628d23da4e355be11dd143a9c65cce00000004444acad37628b22d468f4625017241290f24ca8e347090650b6ece2b7006d4f180640020508021111111144445557a3b692606702385865c140415a09727a932b273482ba79968b3a13c588e02840084888880001aa3ddb10ab1421c9651ab539480da02a8cc840a1de346181b23c5b95423433a9c901420042511400191080191111100006767022b1996825a3a43328612b09918809763ca54b57a045717642a50347c8c088400c4ab2a830c19c8882c009a11a3913b528c8a9b8500b422bd9cc65d34d3c32294a5c0014200814200419000614200684444400010d61c109c60dde4969d618ca58428055ee66ed1b2a1f28ce10b1a0c91a81962e400a10011273312caced4c6a22228e94aa668020484a6416f2302ee076a874d8f1930ea9750cd45730c91533405080089722773869926851111c244756320140732951bc710b3948a505876cab3c6a549b2623ab845a979a12492492422222348674ca8e44444510af006134a8c02c2446f40f3950e8c7792b172aed6958d0a697058a33800000011112b2a1332b8c8cd1339988403510ca43c91ab8a545a59ad443da322da1c504602222220000c8ca0e84ac5247410e86594302132b0e128d6eb470ac975884cf6b16a63951c0640020911111144245552a989377209502388661b190475a0374a829732536a4986a2ba4c643b71900308010488e0889111aaab2239309a301a8614265d309010ab04d44e59d3b424bb44b9da3c5d0cad4490cc700222aa88aa620d0e89500284c4664f36caa2ca809811752e731456f4e76d1032e996f528141099a21bc5ba4a0e08a93982281ac334b612520b906380c6592cb5cd39e55c12c0c9351cca0222288668b5086882444f0aa06a02f4c4d20298656204b378e7134d0cf396b6d512f45390f2806400189722233335764955392119496402804b8511702563179b09cc527a646ca7ba86c496a3138ba496030800c4a5111536655538933a9aa948620170c73244201316a58c0a58392476a71c22cb8499ba65876b961d40445d4e0655de58c04d1d4c90a882c605c26d82dd6190c8af1672995a626299210325555b884673211114abb8833220109a4697107512ba4b308296ca347493ac876c92c6823a5469c121111112957294444446b927533060393aa86c214541703058b29a65788b63c2ba95c25b1a87c98004455d491d5dc61a520058d14cd0a8a45c2c426d8215a69dd6a10a70e0ae31a290a1801115572456a5616948b0173653342a891505109b602763984abc849ba2274a482ca88120a40000a100022921280001240001210003292228000224000221000328888496c652eeec2c666c66aaab404217530a8e866af016d38143396a2d58f05708d324b4303196f40112000110800111111110000074656877482b5926a78b432151709789c9b7805b5632484b23a564a53c630c194088400048888b09999ba224ba9d9d094381206432a5cd0998a5285064e3c35294395b4bab9434a8c34dcb0682222cccd4666e8aab4e6f280240ca4850382ace7210960ed159726f71457529152b66b0d92c09200009080011cba655553cac77929966663bbba80310a14248c0b956cb7078997851238a9a4872c456312621549c04840004a492111100000323785442917325894ba7ab834091403357991676ca2067c12b658c82a46515c0a9626454d18da8d11e96200480c904ca25a69a2c1d1428de19486dc52e559631d5d92a1025227011377340419949850186754b329362b19780a405a64b752a496b33a1c56a8c728c144a0c1ccd495005e9122c06591588ca4f21cd1412902e4618df148ae9a63185de96e2284500112498581545523344016782733269ba005938847cb95ba92487b695c12a64369a8c308ccccd99d0e44444565d0090159c9626808cc5ac2a271451e209a971e6e5e290c5a9630033468a88b6677061135555833445401724b21257931856309740b8659aab8c699a427c1cba3c9a4a002840004a492490088889cae59c40199993334c50253e52a130b89cb1d00c2b64a93b264c1423daaa15bc955c64c0666666222cc88a444a90aa04e0cf34c24626432ca175118e8f4833749188f71528ad27181a08889aa999a2aabc24200b02359393c80aa89c5026355e4bc995523c9444d319345c5102e2c448710cccc03286f2034af4a8641162c42c0f0416ead9524f8b087528a76536791808888033e5c800008c32d42149bb192c25a8800d25cba3b1cd2c13b161d34152982cb3c612228a8ae8c4b4aac2c448802412750e76e02aace412907752cb076882d30e5156552e71818b0834a224924a80a91129980bc33ac656500a11a1185b3e31d3d930cd42cae5bc12dc248094088a1a41c294a2140911180a81cd35b3ad8a20c104ad55cb9a33991c5633ce3aa133d46088cb4cce2266868a021050a246412c834ec10f76ac92d0654eb36296e864b2f84a00babb08b332a100c1ab9a2994052083524b5493ac55bb10cd23d9431429be09ccddc9a64da104444d55d188c0541d4ca505b1c6ae562d011daa2f0a9226c98ca2e916a5e4875551a6401115354301423647322098511a607b8a693488cb697abc59823b687e124920222221b5c57cb0111116669aa7504a35834362721861a02956c95876b847a95439b74c971ab8c9c198e0045552554c421d12a0050988d4c9e6d945950328132ce6289eedce9a2065d2ade630a7493c3691a8885767443305103415228bc4837b40a301a7692c2b67959869568621348c0d5522d260e88848ccd1d0416811885d9e2d488e280e4191e62ec65a9d1f146454f1a2630c6cc373111449258864443aa0510392527b70c93814a04b8a92a3671b52b6789586621349012481866655534633287222640150683142250836752403b96ab7c7c8919bca4a1974ba738e1981dce11459995d00508d5048cae0185d81e640d6291f296064e96e60a8de1f0540115a6190778340162824353275041179806a54a7b98c2aa39865b663b747c0444444da9ec00000219d54d4c922a4ea6d8b0984106915d5228da48e09ed9725cae1c40dd650 []
private def s1 : State := ⟨[4130,3104,800,225,31],(readVec13 [0xc206082a01480a2050b101840c086023009480a2050428114049404902421208902460228111088444121210888424142091044,0x4222108d006403081820c086022c01500a20508282140892048824212088a044822211085202881420a084a02481220908320188,0x1500a405082821408a024c02501220908482240912088844222090a0848]),(selectMasks 0x37effc03fffdfe3f0f80 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[3104,800,225,31],(readVec13 [0xc02600a901440a0850228094029404902421208902480a30114088844222091028484222109082828412208904281840a2049022,0x2881420a08502248122090848222811208884421480a2050828212809204882420c806203081820a80520288142c406103021808,0x5402901420a0850228093009404882421208902448222110888242821210888423401900c206083021808b00540]),(selectMasks 0x37effd03fffdfe7f8f80 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h18 : Valid 7 0 s18 := checked (dict := table) (targets := []) dictProof t18 s18 (by decide +kernel) (knownNil 7 0)
  have h17 : Valid 7 0 s17 := checked (dict := table) (targets := [s18]) dictProof t17 s17 (by decide +kernel) (knownCons h18 (knownNil 7 0))
  clear h18
  have h16 : Valid 7 0 s16 := checked (dict := table) (targets := [s17]) dictProof t16 s16 (by decide +kernel) (knownCons h17 (knownNil 7 0))
  clear h17
  have h15 : Valid 7 0 s15 := checked (dict := table) (targets := []) dictProof t15 s15 (by decide +kernel) (knownNil 7 0)
  have h14 : Valid 7 0 s14 := checked (dict := table) (targets := [s15]) dictProof t14 s14 (by decide +kernel) (knownCons h15 (knownNil 7 0))
  clear h15
  have h13 : Valid 7 0 s13 := checked (dict := table) (targets := [s14]) dictProof t13 s13 (by decide +kernel) (knownCons h14 (knownNil 7 0))
  clear h14
  have h12 : Valid 7 0 s12 := checked (dict := table) (targets := [s13]) dictProof t12 s12 (by decide +kernel) (knownCons h13 (knownNil 7 0))
  clear h13
  have h11 : Valid 7 0 s11 := checked (dict := table) (targets := [s12,s16]) dictProof t11 s11 (by decide +kernel) (knownCons h12 (knownCons h16 (knownNil 7 0)))
  clear h12 h16
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := []) dictProof t10 s10 (by decide +kernel) (knownNil 7 0)
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := [s10]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownNil 7 0))
  clear h10
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 7 0))
  clear h9
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 7 0))
  clear h8
  have h6 : Valid 7 0 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil 7 0)
  have h5 : Valid 7 0 s5 := checked (dict := table) (targets := [s6]) dictProof t5 s5 (by decide +kernel) (knownCons h6 (knownNil 7 0))
  clear h6
  have h4 : Valid 7 0 s4 := checked (dict := table) (targets := [s5]) dictProof t4 s4 (by decide +kernel) (knownCons h5 (knownNil 7 0))
  clear h5
  have h3 : Valid 7 0 s3 := checked (dict := table) (targets := [s4]) dictProof t3 s3 (by decide +kernel) (knownCons h4 (knownNil 7 0))
  clear h4
  have h2 : Valid 7 0 s2 := checked (dict := table) (targets := [s3]) dictProof t2 s2 (by decide +kernel) (knownCons h3 (knownNil 7 0))
  clear h3
  have h1 : Valid 7 0 s1 := checked (dict := table) (targets := [s2,s7]) dictProof t1 s1 (by decide +kernel) (knownCons h2 (knownCons h7 (knownNil 7 0)))
  clear h2 h7
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s11]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h11 (knownNil 7 0)))
  clear h1 h11
  exact h0
end SupportCertW13_H222c1

open SupportCertW13_H222c1 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222c1 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222c1.solveLeaf _ initialCheck_H222c1 SupportCertW13_H222c1.v0 L hsize hlin hL3 hhas
