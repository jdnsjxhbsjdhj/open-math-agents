import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3` (`n = 13`, 1x5+1x4+3hit4+share5+{0,8,12}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222c3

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

end E19MaskW13_H222c3

namespace SupportCertW13_H222c3
open E19MaskW13_H222c3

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 4353 then 38 else if m == 800 then 37 else if m == 3104 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 4353 || decide (rank a < rank 4353)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 4353) :
    rank a < rank 4353 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 4353 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 4353) (hne : a ≠ 800) :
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 4353 || a == 800 || a == 3104 || decide (rank a < rank 3104)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 4353) (hne3 : a ≠ 800) (hne : a ≠ 3104) :
    rank a < rank 3104 := by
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
  (s.fixed == [3104, 800, 4353, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 3104) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 4353 || a == 800 || a == 3104 ||
        (a &&& 255) == 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 4353 a) || !(compatible 800 a) || !(compatible 3104 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 4353 p) || !(compatible 800 p) || !(compatible 3104 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ s ∈ L, ∃ v : Fin 13, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ s.card = 3 ∧ t₁ ≠ t₂ ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ Disjoint t₂ b₁ ∧ v ∈ b₂ ∧ v ∈ t₁ ∧ v ∈ t₂ ∧ ((b₁ ∩ b₂) ∩ s).Nonempty ∧ (s ∩ t₁).Nonempty ∧ Disjoint s t₂ ∧ (∀ q ∈ L, q.card = 3 → Disjoint q b₁ → (q ∩ b₂).Nonempty) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, s₀, hsL, v, hb₁5, hb₂4, ht₁3, ht₂3, hs3, ht12ne, hb12, hdt1, hdt2, hv2, hvt1, hvt2, hs12, hst1, hdst2, hall_hit2, hother3⟩ := hhas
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
  have hf_b₁ : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, hg 0, hg 1]; decide
  have hf_b₂ : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, hg 0, hg 2, hg 3]; decide
  have hf_t₁ : label g t₁ = 800 := by change encode (t₁.map g.toEmbedding) = 800; rw [mk_v t₁ 4 hvt1 hS4, map_union, hg 2, hg 4]; decide
  have hf_t₂ : label g t₂ = 3104 := by change encode (t₂.map g.toEmbedding) = 3104; rw [mk_v t₂ 5 hvt2 hS5, map_union, hg 2, hg 5]; decide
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
  have hq_extra : ((256 * (label g s₀ / 256) + 1) &&& 800) ≠ 0 ∧ compatible 800 (256 * (label g s₀ / 256) + 1) = true ∧ ((256 * (label g s₀ / 256) + 1) &&& 3104) = 0 := by
    rw [← hs_eq256]
    have hne_st1 : s₀ ≠ t₁ := fun h => disjoint_left.mp hdt1 (h ▸ hus) hu1
    refine ⟨bit_hit_of_nonempty hf_t₁ (by rw [inter_comm]; exact hst1), ?_, ?_⟩
    · rw [← hf_t₁]; exact fit_label g (lin t₁ ht₁L s₀ hsL hne_st1.symm)
    · rw [← hf_t₂]; by_contra hne
      have hne_i := (inter_nonzero_iff _ _).mp hne
      rw [← map_inter] at hne_i
      obtain ⟨x, hx⟩ := hne_i; obtain ⟨y, hy, _⟩ := mem_map.mp hx
      exact disjoint_left.mp hdst2 (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have hq_chk : ∀ q < 32, count (256 * q + 1) = 3 → (((256 * q + 1) &&& 800) ≠ 0 ∧ compatible 800 (256 * q + 1) = true ∧ ((256 * q + 1) &&& 3104) = 0) →
      q = 17 ∨ q = 18 := by decide

  have hq_cases : (label g s₀ / 256) = 17 ∨ (label g s₀ / 256) = 18 := by
    exact hq_chk (label g s₀ / 256) hq_lt hs_cnt hq_extra
  have hg'_ex : ∃ g' : Equiv.Perm (Fin 13), label g' b₁ = 31 ∧ label g' b₂ = 225 ∧ label g' s₀ = 4353 ∧ label g' t₁ = 800 ∧ label g' t₂ = 3104 := by
    rcases hq_cases with hq | hq
    · have hsm : label g s₀ = 4353 := by rw [hs_eq256, hq]
      refine ⟨g.trans (id13), ?_⟩
      exact ⟨label_comp_eq g (id13) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (id13) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (id13) s₀ 4353 4353 hsm (by decide) (by decide), label_comp_eq g (id13) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (id13) t₂ 3104 3104 hf_t₂ (by decide) (by decide)⟩
    · have hsm : label g s₀ = 4609 := by rw [hs_eq256, hq]
      refine ⟨g.trans (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩), ?_⟩
      exact ⟨label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) s₀ 4609 4353 hsm (by decide) (by decide), label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) t₂ 3104 3104 hf_t₂ (by decide) (by decide)⟩
  obtain ⟨g', hf0, hf1, hf2, hf3, hf4⟩ := hg'_ex
  have h0_in : rank 31 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 4353 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨4353, mem_image.mpr ⟨s₀, mem_filter.mpr ⟨hsL, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 800 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t₁, mem_filter.mpr ⟨ht₁L, by omega⟩, hf3⟩, rfl⟩
  have h4_in : rank 3104 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨3104, mem_image.mpr ⟨t₂, mem_filter.mpr ⟨ht₂L, by omega⟩, hf4⟩, rfl⟩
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
  have hm2 : 4353 ∈ big := by
    have hr : rank 4353 ∈ big.image rank := by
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
        by_cases h2 : a = 4353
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
          by_cases h2 : a = 4353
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
        by_cases h2 : a = 4353
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 800
          · exact h3 ▸ ha
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 h3; omega
  have hm4 : 3104 ∈ big := by
    have hr : rank 3104 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g' (mem_univ _)) h4_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 4353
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
        by_cases h2 : a = 4353
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 800
          · subst h3; exfalso; revert har; decide
          ·
            by_cases h4 : a = 3104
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
        by_cases h2 : a = 4353
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          by_cases h3 : a = 800
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            by_cases h4 : a = 3104
            · exact Or.inl (by rw [hfix]; simp [h4])
            ·
              refine Or.inr ?_
              obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
              have ha3 := hother_3 a ha h0 h1
              obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
              have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
              have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
              have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
              have hc2 : compatible 4353 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
              have hc3 : compatible 800 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
              have hc4 : compatible 3104 (label e A) = true := M.bb _ hm4 _ ha (Ne.symm h4)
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
    have hc2 : compatible 4353 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 3104 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 4353 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc3
    change compatible 3104 (encode (A.map e.toEmbedding)) = true at hc4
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

end SupportCertW13_H222c3

namespace SupportCertW13_H222c3
open SupportCertW13_H222c3.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0xcab9867543120cab9867543120cab9876543120cab9876543120cba9867543120cba9867543120cba9876543120cba9876543120cba9867534210cba9867534210cab9867542310cab9867542310cab9876542310cab9876542310cab9867543210cab9867543210cba9867543210cba9867543210cba9876542310cba9876542310cab9876534210cab9876534210cba9876534210cba9876534210cab9876543210cab9876543210cba9867542310cba9867542310]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s18 : State := ⟨[3104,800,4353,225,31],(readVec13 [0x22411108842901440a1050425012409104841900c406103041500a40510285880c206043011804c015202881410a045012805280,0x4c02501220908482240912088844222090a08484222108d006403081820c086023009600a805102841410a044902441210904450,0x2a01480a105042811404a01]),(selectMasks 0x376ffd03fffdfe7f8700 initialPairs)⟩
private def t18 := readTree 633 0x49000009540800540400140201465610000510000d04000e01000501000d00800d10000394150000144000148000142000148004144008142014e5094000091000092000090800092001091002090805394450000444000448000442000448004444008442014e514200114100014080519454000025230400230200030100a3290900010840008a0004890004888004884004c80001ca90000190000984000a81000181000980800980400a50000150000944000a41000141000940800a1400021100079845000244800244400244200284c20004c10004c08004c04004c02004b00004a80004a20004a10004a08004a04004920004910004908004904007ca809190020d0b3ac48524c1c8c233ab44baa152b9b5144cb3941aa1aa390601002940000540002510002904000504002502002850000844000848000842000450002448002444002442003e555548048c064c1611d1a41a8a1e1065da0ca9e184a506dc94d195a6adcd51e84a00002a0001288001482000282001281001428000422000424000421000228001224001222001221001e266666602680430e6cf2b40545300ad562b08f728c2eb0902b2ce44eb308d48f82460800460400860201465999998d55514888a9d25006080c595a96c9d00a8252245cf2e9f2462cdd22ea570e45eea10cb268288001284001282001281001248001244001242001241001228001224001222001221001c2888886a024046330c940b44ea148f19226ca2f70d24662af0d354c90f268af4144000942000941000940800924000922000921000920800914000912000911000910800e144444420541032567420a89ba1081693578a38a6712927158693b958637237a123040023020002290a00010880010900010840008a0004890004888004884004c800024a222221aaaaa8090108ab25a83453c8394245639cb5bcd0b1dc1c34d953d3c59a9a2c404900024880024840024820024500024480024440024420030599998d111100481448591900adea019eea24d5f2a5e14ec960c5e6acdea150d160824800124400124200124100122800122400122200122100182888886b222c0240462e0c83214eb12e56956b30c6f74d0e6b26c91563144ca68b04214000211000212000210800114000912000911000910800c135577522222013401265152a3908798a0b91b87643483965ba8ba654392ab76848211220011210021145555524666364444a933936381a80157021785368645a04a0c937b9128cc9a127b823c6b97aa8b9c324caa044444451111094ca0e1889a41a0c15d9304906560022e84e59f28ad4e2a6df2ea570a891f21cd67042880042840084511200111100211489100089080108a450800450400845099998b332b0888c4ab2bb3183ca011401b31a8dd61c880a412bcd5dd3e4122bacc125d53a5c1a55d0022222ac6c4a6aa88884aec04920631202ccca940a8375850f2746b0f6d8526f7194e51528f5730109113abbba2222aaa8b280b20199dc12bca50402a139548db41d4c309de0dbe34ab14dc43ccb06a2aa694306666cccd113082c400af68b08a68d90c6e6142f257922540eb630f36054530c557302222231b3332aa999dbb20ba00928110ad24321a84b1c824d658c394138de54dbcc2d3c9d5c431ce00222a08888930d30cd708ed2a030644663228928157940e052cf8b70d1964eb4ecb14472ae2cb593c2771776031326a62440a6698ccb3015453287b763c460c9640019a28b5c2138ba799c5a8ba21756b49a214989525e64d112844e5c809a0115ad28a64a5005c40d6ac5e0e61a8d5ef071e8d88ec632e484891000889002c88802c8900090ddd0888889ac4b4b20911111021839b94e588958532c838ba32c1d6431a4ae5265ac1d42a4b5414e0444016244cc8848885905620ed9ce429699d0248e0aed8e4e631854129c9e28145145aa0501e0dc9248555664766933226665171845012304231a056617350529639874cab98417bca4ca5cb28a7a989810620010610021142480042440084521440021420042288900088880108a4488004484008455555549998d1d121ccdb333325c440610085297184124f329814e285cae49e26ad0d8c9ee269e6e29896ea84511112496a444333577778b015302273017a184906345a296a8cb5c698b5a24b678998cb362ac9c0cccc8cd65c9554445111162ce8804185a9cd2b216514668ca58231ef1ca2d82649d8c2e122d517278122222215461111544c5442c786893b8aa0039246971802196245c30a76a4657b8058b3c463b75c71aa41222400212222224666444cae4e11728c281926f940a072306a25357248cac8f71408a14d70e4e31894986cb16d4428aaa9bbb999a20b9c2c2c809203113202d3c39c81a4cdca8d3410c34d5ad30d9c15ba559c4a0444442a8c222a96ec850772c11214e620a24ec58214734e8b730ec6c9306b78516906ca92e993022240022220042289100089080108b1999a08ba23b33243a22c6280c811905a9a0a9a034354d3d4594e294bd642de3c8dd14328a4364e022222a86a8686ea6f6cd24f9570012436acd230eb22a906174e864f140b5084c66420c81202222228ac1999338ba34b400918392b9da3aa49c0054241328d4dd310cbde0cb4592dd365cca090a200109444800425244880042522840021288288aaa644450e66267002e40cb24c86b5458100f2630cf735996832c7086e36cb570f2cb32c18999bbbaaaaa220c480a283113281cbdab203a514518c95b0dbc4d1cd8d4513c4a463460442447026686aab2d1002a80c64f4051566b410ae63172ec94428d314ec9309236eac6f1c2a8aac3ccbc219b335080a1812132cab4dd40301be43a154e5bd8ab21560da8a4b9c11c47022422c64a64c64a667420b0e08c8e4027392d4030e686b1572ca4c831534b637512e49372028d88a91c11a91a215d0843b024b3400a4e0ad053aa2949dbb511bc548adc18a11d3ca16480244442ac82222ab28a516cec094752c602e4ac162c0450c8b35076f936f0a68f724a69950f913053bb33342aa20b318bb9a1aa80aa01191903b33ca98322d390d4c5e58cc51c4a5590dc654e544c0889000849998911088b2a30abb2a31812451bd8149892b8980c81d322bcc5dab54c23c24d632bc0c5e4a0aaa622266850cef6ea02480a648c20ac3746a11468550d396f152c528550d6f3126f102428800424801624401624800485224400222400b22200b224002426c686c6eb0b02b4444456a92084206d27064f210f57500ea293578d4ac902e6982f3025572b6b938111005895115555224731b96a2a54029304186cb5a2707985c048956a4371a46b92b376873b26181c9204444444d2d54d910d108a258099421d48685288d5801a5d4e1a6deae1cd26b1321a5eca8e69e6012200b1222222810d16e0000142ecf5246912a4b0468200350e60722a945936d358ec56e4d90d28b7596f34242880042511200109111115422254505557306b93a2a086093156172b91925650a748bb4683a7027414387c68c494145c9c595492a511d980480d50ca02dd1a1d5a981685e4e1092e24e86558c8725eada20115686467775213324013405732a60178b943874746289ba5531a9612982986abba5881998d0e0d214c46948805681da4a98060865d22c89ceae7150d15ee2a515cc72564d220a08001a04001a02001a010014290520010510020508051941880041840081820146509200109100209080519428800428400828201465122001121002120805194508004504008502014652460800460400860201465242400242200442100a329110009108011104028ca222221aaaaaa8090100b24a9d059435ba4d340b9dc4d3b1963c60d3499b8d5cc31a2c5066666888802a4044286c90c6a101470f22d4b74cb036f32a36f0d4e9472b34efc19999babb2c408410a1009abd644d8b19b290253c14da032d2b03c95239c5a2a34c204444448aaaaa8888d15402e608a204a4493580b4d2f0778d03394f66f62d931738c306e6c9282484800484400844888889111110444414c404d9090ac6025d825ce615aae972dce1a29659ecd6e2a4a11e3041134677444012503225b17a947800b4765a8392a896325b1479686915833697e10444d1a1d110049425896c60610e402d1d96a48e1a6c8dd68dca295a4728cd1e0048480048440088420146522200122100222080519222222333333142010346237ba5195813506a479898a5b067764958ab89b4a675784104451664048c0d4a00645a5e9281d14a5a1ea9921d4ad5e8a0d905dad60de041114687444012504625918c843200b7a67395c869273a5b3758a962b8a16337e1230400230200430100a329090009088011084028ca91111119999aaaa824082923931829d0494b5a3d0c540ca63b0ba455b4b4e558c389dc6068288c2e666024a0684b8930e616122caf5304830d652ece2534b10d46a92f0fc510889923b3a434941100c2839c2c8be5015811a535bcc344a5129a32bcd9d548aa319647144222248ece92d4524403060ca8b22f7404e05490d6e727391448aec6b9148917926ac71c2460800460400844ccccccd55554888911110050809860d568ad0101cf29c661aee6185f29e06ada715ee6a1a5e5855555248188444466660130342106588409667957198a32b19b372ac2a57b997ab382548e10d11110aa9a8888c1c814b00d63a12c09b850629c5cba3531a2c4dbdcb1a53c6342a1a4604e6e22224440e4802f68d8e2a470007272d568b0e692b4d6914b2d670324af42284002282004228cd8cccc88888851ea6a12a0190405548ec8eb0229c25d932454e11e9ae559f21652f225ed2c966892111172476749622220185043a5b1712980209a7453ba686ab4358c3687cb59986ab438e12304002129242400212aaaa2a528d32d5402606c8e14b7394e4914e4c271728904c26f6a330642f964c4a90c1a20a1b0998093819292823421c865d0b514bac38ad324bc53130da39cbd3c0688286ec266024a06c84ac95087201962f254ad10c2f24b536e6e316852b8f419899a30a22009381b292a1cc422805d0b514bac48c3193ab3d4c13dd1ca43d046222846aaa444666602d004e92f82aa4167606958f30d62ce91512b4ed30d4848751012ab2a91888911219980aa01231b8a8b1051c01d24bc1db245b4abd655bcc45cbb14c4089100089080108a444442711112227735a87c9a690135023604119724b760459ab86c3ba38659c8357cab695b4828c2a00ccccd08889112a9945a9005941c8c64d08d202830a2545daf3219c566d5b2a6e1e9519ca248444443612113397656178240195032580471443b6c072986a7bc57a12689ab8723659ca8ab39610a20010a100211489100089080108a4508004504008451aaaa9a08889999b54244b5a0b101038ad8d29a642298343d94d5d64833c543b605cc4abd311d4d06666682222ab0a8890ec802ca0644e26832a08114d712f84574f0d39652cf0b493874d4b3244344a920889111a22253a00b182943e420c9583a01431d4abddd63ab1c9c8d33a1b562a95c9066627764d04888aaab0e3202a8084720736e8ca0b46259134cf4d6e31245142f26cd58ae4d2819999b208b8dd2a2234454980928391451c0985a3201a933d44e652dcbb14b8c2b32a5cbcde4b08a10008a08010888888aaa929b134149a9281b500b4ba0aaa5b04502d459cba149343d5a1cd15a3c118ba3cc9066666aaaaa44488832a02480648c2c6ab441281912394f6cf1922d5774f12b2f06cf114199891111088b2bb80cb862bb1c82355c284989290a4c98ab3a4655ba85d3241bc60a321dd3c154e090920010910021142880042840084512200112100211450800450400844cccd0cc8889d544444961088214419224c88c14685c091e55aeb32e19e529e6921acee9f159b2e705455552411397344489799015302266a5910ac8407473a684bc8937b6a2971b8a381c6724b94044c44460c94c8e161515468259c091de4567218228050da06acac91a95ccd72d1b2a49ad0ee583331366265472778666199570157043280366969a7a032a18b594a27584bc1b348591b452c299800000190d44450de5d15e08a10e658a46aea08c198984e6403120ad68e0d29ed729431d11d6c620728042880042840084400001950c88950d9f316045ce58726ae884c1586099240115c62e8e50e9d62e8d22e5d55c120ae7033361115462647497856012503392a0341b7b6604872a95bcb278a4595c847368129a68c10620010610021142480042440084521440021420042288cccccc8444888a191595454de2522805900955cd46f08e4280e61da92d51a2b1e6ed2a259f22472d9f2ea84508004504008448848889061d110cce1d5004d8254d6cb28a1240c1c85a31e96a05ed5a45ed65a291aa26924822212224814443337880136047355a28ab49030218b796a571952a6b67b89a864996c8a118510e664cce9d585cd11116a405d4098a250e52cf0300c695a1ef15e849a2d9604deae5e08ae270333331222111654c4063745c4092c9ab08023623719a911467b85a0a547b68c640a5b7837248159c0c5d5485e089099b13332aa69d598ccc04d8210a81732a498c18b052d5e611c6256e960ed2466ea1eca69848490008480000002234db96210b336454510a1a951d8bd283201cd26180be15b44b940ae35c8ac5242cbd943cd1086444c3288d0ceecf1044c6c0334086aab84e300850e42d46936ad86f527033495722f14b728255c42dd4955bb8bbc0b2922200901a3190343ae4482638d464b195589bac32bd218ca9535ccb08310008308010288018284018290008288010284029ca14400214200412200612100612400212200412100a728910008908010904028ca28400228200428100a32888884f30e266666cc2cc40260a0d68ce5668714912f578a43152ae56b522d178430f8b3448b301909112c4b1999aaaaa809a0120d12a9d8183abc24dd3644b893558b5bd424dd34c3bb4470888884aaaa2d30c222b0ec026060e4c82b968c7499512476e52f16d95714ed258a352f048b2821440021420042285d9e22e20c8cc4c8e651e7188049415101ce25a80d8d96c6b1caad2054a46499ee92f28ddaa26682222433134447634761035050712a29385b422c978a16b186b9a7c96a318574ac6b4c8a1d6a05445d25051cccded94058080cca6904ed32295e9a60b21584a51d262958996e92e6240418800418400845092001091002118b1488556ba663333397816456222201202074c83596233531ba978c46a418b979614a5785cb7a99caa415a21dcd64d11d158619554ccc04808110a611e14eace15866eb3245aca286acdd285ee5b26a5855155594988341444858593332220120260767543ab38231986cab797514ca6ac793bb6982abca9c16020016010001158400002520a80000a20000a40000a10000a40020a2004629094000091000092000090800092001091002314450000444000448000448004444008a5142001141000114540000252304002302000228c800004a4850000844000848000842000848004844008c5111110d55555404808c61256ad81e6818ad1e469a0f262d84de99e04ea6eadca18d1628421000129110008499999a22200a90110b9a235ac051bb04b3c8c12d43548bdaa0d1cb42bb4dcdc3f088822026c0464b08232e80a0c488cf0652b4272f0b2af4c4cb06f30f4e424440024420042266666888802a40842c728f6b0146c8125034ceb70e4a2d34ed63054ae72d350fc222088093009928218bc4b8322c23b541a949bc12b4d4a8a39cd214353909c44449111110dddda9804c158c105065c2d9da294de0aa70ab1a616ee2a54b0e6ad4a091648441443917333016204325049aa35807b916b7825a816a4795271956a86c938258012444442566a775555680130321b647805a9250b7947198b3a21863a729a948c6ca16382459010840144b20b1ba0ba4009280b92cb3c64505b4d01c216349bb8994aa3251c4c192a1a5bf04ea8512244402a60506d6f2c854c0f219030b886d26ae3508d236ea92eb4874fc24850000844000848000842000848004844008c5554554ccc4cc048084e594e82ae528211d6190a5ee905ad630ede6a18921d8a6d21042100012c82ce82e90025002a4a6cf3914168d20ec8f74a652284a6ed06ed2b3464a86f85135448c92200922a1985d481a4bc3c033093a9da44b140e2bc5b0ba91cab13bf09182001181002116666663554592222847a401620731a65592b402a0838a917cb5497a8bc4718ba9391835432b96208444e1259d219ca988069418dd7066e3241c808d22ad65929588ede184925d3294ccae3807277612333111128860365480153737190818b0b238a49729ba465cab59c2466475a2a8e1114111121888a32219b99a4200ba84b58920e239841d8512ce41533d32bcc659e52bc5345ae2d4ce046222246aaa4444666602ce1357002a64e8046ad34f4d093788f13758cb38c90d516e891c2244002130cf33324822224a448891648ccc02a618761222c8530048d4f4f7926b06ae51578d956e94af70c7494450b8888999999bc521111882920234b60a988d3051049cbe145a53adb462c4b95dc2e3b4b9ca0242000250a2001095b955266166444433338882a9a57639b0134012c6586a9430283407ab91c75229bc1675b857aca7b8c97caac1554d84444ccd19ad9565549e0c069c10924d44540de2db0099e2e4929c8ee622e91a6a0a5ee1a67042880042840084511200111100211448800448400845142001141002114aa6a9491dddc888d1111a050058c1485e91eac9c261300b24dae2965ae054f0e24572d8e1914ae6833333411115655444876401650322813419507450429b8a76c52a7869bba9678c2b9467c9920ccc4d9d9dd595511121c500494188e24d1dd48301104aa2e71ab15c626cee46298a92ce6da5033133aa67a25554444716014503229039a75840645ba56b7128927a136981b8976c8b48c6921111118c45c6e94ccda1d2a404940c8a291c502cdb0ec1149a6a1f2e9625d8a5c61596e5e72e581111145325532443282449b68c9780a16009145b548b9b9146327a04572356c8ba837627ca365a9c130b13b8bb911222459332b32bd1809a04a9c3b63b5120021d909ac4e55a8dcd3c65c8e12d459a954f0888acaaac66644f314e2ec024608a462090b70740e58ad0e337594f922d17728d51256ad2005080009418800425212400212921440021288900084a6835888211139224446222128ca5a01540337b821c0286b94702a3b7956889a57cb36c9145ba6759a49a60ccc4ccd245d11088915920c0588054970d2b251c289c0de56e29b20658d6dd1aa1e2da562a6582774744291135223a6666854801730342654615028ba9a04b3a19482a58bc6cb1a95c9675889c9a084889851c4d85141d4c88b11981eaeae60248dc9590214289061ce6d5d0570c4d5ae25228c62727046888529259a697477768a8682014031320a872ab567c70429681c3ab392514bc6154a3bc56b9c9c11120010900000254622254817b923336bc19b8a4751602637201a81309587a6b454ba98678394a5902375c9c119110c620ccd55a21066804941d88a4d22118e82142d0a5861eaac5d585d66cb24d28de384555587812444667166a4527743c301203c3209568a547368604a741b2983ab596198bca189b72b9aa21214400212889000848888892a311112a2db64999baac353d201810c31d92844c08b285cbd262355cb839e254c8e2b94ce0909486222666a451324ec402ca0886ae2922f464120c6a5516d2852d4f194370d90a566f200bb48a299a924aabb9a245009400b194032cbd1a03951a8c4d365da31abcb955e2dc155a4802ab0250ccce54f672746b002e0828640cb70d8c0b2eaa4351296764e95319078d36e54532024aa2222b64908cccc84889533504c6402c0ea6e6e2922092d6c1291744b8e734770451956a47159397148090800099111546333422244b269290183055a6b71461438002c964ba7598173228ab67c897a4a7590144455292190cd9111de1d4cc04c245889e052aed80e431091da6a158d6add4a9e2f164eca65041880041840084509200109100211485100085080108a2240022220042289100089080108a28400228200422a222222a6446aaa688cc472e2050808f382c434b01208b62a745692cce7157927592cf171586d6f3c11111091c41a19aa52cb1c80aa0138bc14c59d281d4030adb53e4d239dcb2a4bc5e58b43254a02222222c69268468e49291610ea074b0c29232d416e402a6cf192449276eac9584c65168b572c09111110a1a8888a19b4195bb24ad4d2c00211adb8c810cd11a32843e59a43d30643b59bde230e4e082888a552aaa666a2ea8908d173402e604c4d28b286ac107209516252f9950e364c2f578b90f366d4022240022220042289100089080108b42c251ac9111ab4ccbca0a080b102c1be44d0c94013585a1b5be52c298e33d1cd3dae20b2154c02222286486464e8d70ab2cf9436e004308ab230e92766ec11488475180f506ca4c0a4118220a22c0a99a913aacca35009184311b822dca1e06154ac0bd35e58d4a3c30d33c14a35c48092599a05c5091156dc6d5929c95d0cc0480e0c831ac6a514e19412e5e1ab0a9d06ca60ef259e972726a907152a28a2433666517955584013402623685689795003854a17cb92b14a78c9143b67b8ca994121240021290a2001094561555aa424323386888195574401420a678958ac0453c34052c16b978729136bc192ba6b7837baa01455562110ccd051169666005cc0c988a5522811d8e0229946f1c95d86d066deb2e25a89a40461b871394442639988a522201450b3672ab9780948420613a6bc597153ab6c351c78a2c789418c59921555290c5d9a6614d0069408c8a419f19d651ae13128c6dc8631e8ce94659e628ae250452caa2c8668c4e2e6acb6a4403281050756ae260744f92589734d0a8ca2f3502f9378ed0952830bb52ab1a4abc3b24009810aa11850acdc2b598293240d49a54495be341ba33d5c20905200105100211483100083080108a42480042440084521440021420042288900088880108a244002242004224aaaa6422224444ef2ceeb554802d00682ae3544b8041256f126d89916ce8732c9567192990ce79740008888ac444555a9940cba91d253b30c288d025a82a149dbb001b934a594be51da11cb304c904aaaa6422224444cc8d2766e02ae14902ac3364a11605307894f673896ed0ed3486f0d868655303099a42224daa20a1cc4c99aaa80ba831149a24c2982831dcbb465165d0933c0bdd1b638d44d144e0c33510b30eb28888864444666b2c038e026414904d669380578ac2f534b02d8f6f2cb751895664e74024288004250611145e6888881e2551111999e804c8c40ed32920981499245d62af32ea1ce5566f1e31ae55da6a80876519958a55532262347601740143207592ca3b803b87a169c836a575b4c76cb89a229690261946156a1d554c8cd91108805d0050c81954e5d00ac9a63069eee1c65ab209aae4f19ee6a50428800428400845a1c61a66a51598f0ccc95614889d9005d004c820e5698a426c9adf0528d1eea15b2052e9f270e14a9690693061884447570ba5a3395b0194217a20378a643083a569128cb2a591768356c47b753c48941998498e21695151456add0e9e90de26480502580a99632141ea59c5ee0e708a9ec4d30d206d70a6cd2cb2a8484900084880108a14400214200422032ccd0aa8880a450492c26672d00346f6448c4a8c860b800f1236b4c36d390f539142f654e687974049411a89bd09d4da4b214100c382a1281554d3b1301398cdc2a0aa1b4c530be1c3439de2480a9776cec5240000a64822264f0a90313552560cac42ae0168752f189250f8c6e096746c242c7302554d309adca3aaad3cc39b3cc42200a010811b52b5558262a92b8dc21e44909b3bcc59b15623de4f0906200109484900084a485100084bc0c44531b29d51348b345a1215200ba8194dc3344d1386036254da9ba9a0933c0db9e24a0da962d5000222804a0697688222ab6714f3152cd028a248b06e2c1274e48a4168e06f564e4720cc4b200811188208199999115ab0c22dc54bb411a139ac35100a3d5acd83a4d0b0ac83ab480b04c80222ec510a8d32b14eea666ca0326086856330f0c6160544c96b18f2ad4856b4512f62eaf59280c3c404de12220a2a054119d0888489b39b10425c2a1886234d5b92e654ab8d3acc165135aadb4d16e38d2f32e8b64952862c706aa444030a0e4861892d56640b96e318d526943718e3172ad458878d3c18aaaadbb331913112abab1c1a2200b0208193a93c2301d2165a8cd3c1cb5e3dd3cc61564c5c4e4e0909200109310555229992210226655a7c103461a49807652264953b42ab71c8303ac08b17b687a1c8a37399a084ccd419980000ca668c4915a51685e10c02e1a498094c6ade06dc8ea5e16ae580605e3077177816524a88657a92a94440120314632978c580b40538ab96c2619375baa9c52bb4a6c9210620010610021142480042440084521440021420042288900088880108a244002242004224aaaa642224444ccc8cd535602b00e862ac350580eb454e7729199308c6f6716e9394d968653300313431c8b999bbbbc080a2a3291533b839831e014a8c255c95a0c350d9d2445abd64c5002222284a54d0c0648311360474f536cc2850ac209019526ce8a8b6526f978af066f896b3241b2289c89c9088881110021abda3c4d34028893902b90d9a5434aac9b5a451dad0225d0034ca08755887286c444440222000a86e2af136d1824424e14e0068b7134d068d6b348c6b3718a40d3302428800424da6ecc444cccc9928955488ad0051c209a16e8564c821cf1eda52a1a1269f2dea6d9105494f26082b71776597532223476026401453102572a930a7987a16b553689a8a4951c683b89881e9adc49e25554d998cd08806900560c8196d9a4c0891e0672ead1e86325c931630ce62303214448baaa00000062b9c3c213216581a58797540c4ca93c6098623b416b71243c2918a307626a9a0105080609418800414800a14400a14200a148004a509080609428800424800a24400a24200a248004a522440022240052220052240024291420010922222243555444333349a4478019606102457543b0a3c5827819a6bcb7a81c69572a9391b87a6bc9e088888914d4d10ddd6115406180c4689571241d1f20094d1e5aa1a0ee55a4aace46e1a99ee482222223569933a5455311501740412921963970b5308286cab4975486ab7cc8a5781a6386b9408880144888888918199110302913309c3ad45ca1891b41482135c0d03ad9ca02b3d4e38da9ba4ad0254cc0466666508aa4448d10d10722ae02ce0824070b924b4770a04e8d739514ce837393487236cf4f5938091002890802912466277b7222437377a6661caab2301380455b677662a04c390214c395ba718b93291b849158ab85aa212144002129de1e8062d73111315124055e4a4cc070da8ca5d2de3242990c0097186e28616989e6c4996250d4a2e8818c7259c9222351a920774309ab68b4c50297625100582c3a814651c9643a83684a3714b792259545562252954d9998cc92c049005cc81955a60ea29c0d26ac5c968e251e4612c89da6f1e5079a55515496287553666633ba40124013328a556063a7890592b184ca492b17acc947c782b869802880142840148a542666833888bc33233365a646582555444014091728633c0865760743cb5219a7914acba19b8cc7ba92ab9ae0c9884952a555155545d8e0ccd11004dc09d88096c629ceb211326d8e052a2e7269ac94625da26a70483100084a42480042524288004252aa8aa93d3913b1910914b2a999a200c203a1ca95ab1184862510bb5e544e4c0d5b3dc0e4b43251d3d104cc6d25024448a8288eee6c02ca0ae640c82f2474118e569230b5947912cb7698759097132413a38504b110000109a8909a45a344dba9b802bc9441250318dd22e509dca38c9b53250ab4ca06e267110b524488287532674ea02ea048c526912d261056078b4e372cace29596d6b1908f70d3052d51114b23908112082882081c29bc48b1dd112bca4639c1018ad5a32e024b58bb5d485a034cc06e34b0b0cd08aaa8222488cc672032c064e402aa34c860a8d0904f5792f30795316f5979254f734234b4459b2b578881549172446633018603aa2048c765430486717ba92c5cb19275ac39817c26a59c21e0e4d4d684561ca1999c805810c90cae0461c1aa682315ea52c91cb1662e6f159ed52303203331aa5511011127c936305602247ca85698431472a46b532171206c890967cbb509ac78b0ba9a01214400212400d12200d12400242caacab906c6488727322b4a470026e0e2c50b322076949008d9568e504ea3193594e779054c53009100689737788955a651657445330134024622b768785400a356b531972169ab3198618a928a8a22062245499dd1a5da149b112c0480c510c962721c2921c2725aad4c9870d4aaedaad96df248 []
private def s17 : State := ⟨[3104,800,4353,225,31],(readVec13 [0x1440a1050425012409104841900c406103041500a40510285880c206043011804c015202881410a0450128052809204842411204,0x482240912088844222090a08484222108d006403081820c086023009600a805102841410a0449024412109044502241110884290,0x2a01480a105042811404a014c02501220908]),(selectMasks 0x376ffd03fffdfe7f8700 initialPairs)⟩
private def t17 := readTree 283 0x90400290200090100a32801aa04002a02004a0100a32a9000068200068100068080068040054a0a40020a20040a100a328310008308010304028ca14400214200414100a328890008888010884028ca24400224200424100a328a10008a08010a04028ca49182001181002180805194482002450002448002444002442002a4d00004c20004c10004c08004c04004c02004b00004a80004a20004a10004a08004a04004920004910004908007cc22800122400122200122100142610002608002604002602002601002580002540002510002508002504002502002490002488002484002482003e4048c0099c56210299256459ce08625194dcdd60649108de5960d15b03008012c00012a0001288001284001282001281001248001244001242001241001228001224001222001221001f34c4a024600227508d24e092ae8d12ea54a4f6c8712ad026e54f30c86a8e8160000950000944000942000941000940800924000922000921000920800914000912000911000910800f14596a104211375a06847b138593527864a094c326526089573689073242760888848ea1c51110cccdd694c071021950968d00c808671d61ade05ae6b19e2a72d6866c9f198e67048c10008c08010c04028ca288001284001282001281001248001244001242001241001228001224001222001221001c2444444668020650a492c712f448b20c30f2c2f140b48eca0302f508b2c2caf4144000942000941000940800924000922000921000920800914000912000911000910800e111113401262470011a9489567b9538a7638b5248597326b385296a7345740a20004a10004a08004a040049200049100049080049040048a0004890004888004884007091111a809022b0b3948454a81c39b0a4d0d4c39a2a0c39b54cda3991aa3a0510002508002504002502002490002488002484002482002450002448002444002442003858612c0048c81156729e6180e0c589d255a29c495050e5961d2c694c99dd022212255551333344466875501930047a255b364043226a18c9b719b768acc12a8796569a788cb9c1715554c88885d8dd110cc4d6a5c059000a2d4ca90e0119495d3226d85a1e6eb26859f22dee44e270a88448800448400845998d8955555511125ce86330ecdc059000855b14ed2a4261f22c49e8e9e604af08deea1a4e9e7209169032252236616633844416657018400327426696370422ba81597ca1c8759b3b5a87189b459ba96122240022220042289100089080108cb4108888899c22222b5091111102a1803e4108931a023c8dcae4533bd4b2dc62c5d3c9b4a9b543e5d11282a444424c8e82670528e8106c00eb1744492c0f92e334718b6a8f163464374c8c62b72ad92c22221b3333199aaabc1a0c23c009280110aa1b251b02b9cd3d8e413940d4de5bd4ac44d59bc4b4d0a3724ea4ee646ad0ef8e826c888037000c5516ee6e6819298b44336ca37590d23138cb44694b2a73c2144002142004229112001111002114488004484008451420011410021149088888a22211931b2a39283a98043d8c233124b090e49bdd42c1934ad59d62bdcc12cd5a455cb06010025400025100025080025040024900024880024840024500024480024440024420038510d004c088981506269d5c112a245cd944d25a15e245d58e9d60daa1c02a0001288001284001282001248001244001242001228001224001222001221001b266666026800450a632f35046ad2e2b0c944c82eb302af2c904950cea8e400000032a32a32a1128b223894d398098246394482329d5c132c0dd1a2a5b0cd1c14d5a9e5ca0222222cc6a6b07254688c0eb00124f228c8b75238370e68552c6a4f17514ec866516ac8d324091888a91c1191aaac4d88884338223b98dc8d302d00c162dcb249a452d914364d5d34b9a154b0222222c64c64864ab066696ab30af56000226d328ad228c65096e0e561148c7054ea4ae956ed53403188a4b4a91131b8656388da2200e14299530e48b9205804b1dd2c3c1ad3b659bdcac532642a4bcf0a22208445508989186611a1590e805d400c8ca24621ecab25a90e55ed65ae90dd19ed4eb05e52f2a78111366265472aa6a88156014900324821a68a97a57c794b5323265749a5b31846c753b88e106200106100211485100085080108a2240022220042291220011210021122222255543333a64417bbba1980163007132b5a83490a224718b69cc67a9b84946c875aa956c88c5a20d49554d8a0ccd111d99aa40ad00044495a158e810d619f2a6c5ca2e56b0ea5daea6e11dd06504508004504008448884891e05110cce15d004d8014d6c9289d240ea05e62d5aaa05659ec859f22551ade72a403313334814442227840126007255334a7450298b81796a561a8395717986a46a996b8812244002122222224444aaa6cd0f4d30740ec804a8ea2c436b018c3138e69749156f2799472d126595692b3019291118b3199a2333480aa0042949933531b82138dc4ae50d2d9ba58bcc538ca2c25450444444a6aa62e62a6e88092200ed7044ea8cf214b662b512ce326d91432914668d0d1518221b988863342566a662b71b224901540035a3b681732054612b7a9c5419a76bc26c973c758499839e05851615618e195d5518511005cc0088ca0556ee50292a0a59ef0d85f2a485e598e631ee924844480044440084684508888e1699eded50698d10060c015ae46c85e103089ab21cd155a9f24ecddb25628661114a685431654354354cc6ba911087200c7298ac8bc610714579a263245b9a3653819432451368e12144002129112001093313332868a2842512227344407b40051c832975a49b9392c5a61828316baca4b7651768c95a69a0444444d8d08d5eeed21de5942892800451a6d1e6610d960289e0c96cd499d1896a0dce23811111162477b222522334660374009573112639768a25ca784b98295cb4aa9684583ab8b9920d8cc6d15dda462199148c8055c010c89ce319a2dc8e865612f12ce61618695066ad4ab1240737426aa23bb166b8b455501909843210766a5a705632b918642341897b482a9c75c34359028200068100068080068040050a0a40020a20040a100a328310008308010304028ca14400214200414100a328890008888010884028ca28400228200428100a328cccd4c88888922184445ae90815040068c88e1c0624a51a16de9672de992dd69a531d5321a8ede678111111528492545264694325096700817199560614278bc35984ba3722463ca58cab237843a598044444555495898e0a4c8dcc1e100119c4d5a82470720a5ee8d4a62b1aeeb1ce1088d66e115a589252291111113347684477182602430053b2718360871764a9cb56ca52b9434986a5b97c586a1b9c10c1a290a9acc991112baac434451a00d48013342ac48125a98d5a3b60d63b21dc98d3de323de49a495104444ccc6c30a9068314c892030a0046ee4cc96144870a2f375670f4b2c28752eb0a365369242144002142004224444440222eca0000a862e4a8ca87123595366642332010408eb174c78c96f14aea74c970a98cf700f4842aa8088a24399618ba9424ccc80b4b20194ae0d204ac1c153ab593c1db5629da63b90b5a53dcc0831000830801089439112b35aadad3a40addbcbd12999e00c20031995b3a9821158e41254a38d4c5e65ab0cc50ca63b61cd40aaaaaa2266684850376f2f464ce0246008d0eb62a7286ad4e5971365092d4f2c3974318f452d5342c04002c0200422920a40020a200422906200106100211485100085080108a2240022220042289100089080108a284002282004224ccccc48222244e48892b12b6cc02a60090c22d254808f45750f386a6b92f7154e7970533506ae657441111112cd8b9999a233baaa80b1800a412ad9ba021913db0e454c8e4535bab54c5bb452a544cb06d511068222266a88e8eee53002ca006970234e7208c490d6534b852b5196caf9664b6e5525893413bbaa1330b311111dacc54aa8ab00b9801a43cb5e13d85d109e4254dacb50a464d641aa8cc3a21350084154884088410419c88ad511261568f26905cd4891532dd688058de6e1c0f1a2465823166cda021da88544487121133392771844675015306223a4b14039870b8975a6b292a165874c9569ba58b8a9411120011110021144443711113332985ac7b4498255501650032b41148350567472a896bc29c687abac792b866ac7ab3a211110dc4444cce2d5ddd25968049400c8990451cec31d3216e5a894aa5a2f2e9a25d691a60e5082212257a6436555696666881493bcc7501340a72926b8b890520217ac943b8ab7134c41c37865ca93c5baa10a20010a10021144480044440084408a9492584cce5aec06db16155110068de24b0b1158d02c801e606d6985aaf21e4a9a45f2150ea0de8832281276473336494474895501b500322a247a8356c3216b987ac64179a8b4b8196915456a94041dc8408404114889954e225ed8ea2b0114dc8949a16d92c50df2424052e9f1d0e6866a0a32660483100084a485100084a224002122444442a8c2222a9099288590eee0d6f54b2048c062e050228b6d5072c9270b7986cb713674e8e71402c888a133319111c293138c400c1801aa50933b14284129d48a3de5c4d3a3cb5d63a4d2a5d4a0aaaa6222666889026acb090e02e8004454a22ac6809272516cf596cf271174d2f2f156d07328082a9882081883a2193de633124b540ab92a25d1e13b280adbc49b844d2989b4c4d4358401ca02066420c20420eccc4eab193668d695230a86ccb448ef66030f478440713742ea1739264105530410911231ac2553333341ac3bca00ad8009949334dc56511524389ac98bada23dcac61ba4ada54d14eee2e6a4458b06b11174c6694c940284012cecf07704750e7588a2d302b49936d8832b762492573c20c40020c20042290a20010a1002114448004444008448c4ccca9688889921645a4e2de0dc059001264e6ae88d432885a1f116e130559e561d866f1e2d6caa884441442a7a622237525598863016300154545a8b2980c2c372b69597b613ac3b1c7697a88a996041dc840841841112d4cce5c8994d1aa4620dd08ed96948a0431e6ad822a5ec411ade6490232e6044480044440084658500888cce5a215540659110060dc0d09514ad8d03089e62c56985a6b21ee62859ef2d6b1e584444555533322b75417890193003a2614a52b3402467cb189aa67189cb298b7c85a568a0d455564588911e5da21d5d7168ccc070800592d620e8a4d290a5eadb21c55aa26cdef09b12de8ae78482900082880108a4188004184008452144002142004228f0aa62f46cf7266666a4a8b28c444032c0024a66b38165076ce83194ce9374b190c34e93259749915484c55120a24c2bb5a293bbaa99980b1800995223a8399214b0c565cc558b215ac534b2cc5e5cbcc146352d332ea8aad12642306c644402ae00e49532260a5468eb6d31990c68f7549038ad7966568538535ddabb2c12222aaa988a2199d3c80a4001195aa8a4a1cadc4d3b614b43e59544b0be09d433e394f0851000850801089d3664c4ca23dc888a129ab9c11100d382b12608ac82101e439db54bd1c32e5dbc3651a5942aa5ce020aa420420686f4accd64aab0f730c1268ae4d68b098286e14420569526e63560e582d3520348bcb4535a99989acc2baa5525d91100a011301c9d4aa1281db250c3e0dd2c3e33a60b41be4c265c51102510eb48acaa2ab0f30451466cc8cf880366009250b4c4c16642952e796eb2395098d6428f38f6a7954c20a100c1282900084a0c100c1283100084a14100c1285100084a444800425961548c48d899112ee6ad54554f300590009d6cd65b1c1229729c84e60624de9adaa108ec661ea532881222213033111063933c6672895b87b942336a150862130794b5a05a76c04a2157594a04169408cccca11548891a16a15dc660065801048d55f08d020cad1ab2561da2c6a51eace46d9e9ef2582aa310339926b3332102277498109857645a3321974b913524b06ac08a764806a597458c2cb69812416eded55aa885d40000085084e1f2a2248c16c2d5228e51f090e984dc64992dd865705300dae7058aaa96973cbb987613b4aa333555045200211a99c67a5b3a34cb8621994578646782b348c612139e12144002126d59812e6688800000642a4284270e970b36d800b46908700e24d374b9424eb2ce352c4af624d3384d1b13242ab334b8c2299980a2839099533485d2981acb89245438dd2425293e4231de46042aa00042426f329762d4aaa8e6d145306b2160986a8824cf53078270f4c42560e122c172020c100c124b352c3486cb40cccc13286b785844802a6e83052c32ec0501806b6f891557186b436ae950f277857442b4aaa21a590a220abb34191100b18048bd2a12c1b15991a0b4bc2ac54de63c4d5e4123dd49090620010948a06ed98d8de0d0e8cd05ed1116a48806140194ace6f1d081252e15c672a4e85d5a21b29cb260e8b280cacc176ba59411103240032587598892b3c1146b080504935726a3a2769457a16504136290264aa9b1ccc4110840c40841625d61a450e528edca0d4d405ed098902d9685ea5ac2c958a40202223973a101114b9a27203584a9583406218cbc85621634019575a74b0b35a96167ab679228446618dded911110acd4a5cc9805d40208e45206dd6add2709e8d58da4ae2b1a30d1b096a658 []
private def s16 : State := ⟨[3104,800,4353,225,31],(readVec13 [0xc406103041500a40510285880c206043011804c015202881410a045012805280920484241120490142421110848414142091044,0x4222108d006403081820c086023009600a805102841410a04490244121090445022411108842901440a105042501240910484190,0x2a01480a105042811404a014c02501220908482240912088844222090a0848]),(selectMasks 0x376ffd03fffdfe7f8700 initialPairs)⟩
private def t16 := readTree 435 0x1050001044001048001042001048005044009042014e5003540800540400045610000510000d04000e01000501000d1000031482a00002880002900002840002900082880118a1280001220001240001240021220045291140001110001120001108001120011110023148a10008a080008a2a0000129182001181000113323339929782666244486076109133a9bb680454c6047254ca13ca27518b2715acb88735a254b9c0c02004b00004a80004a20004a10004a08004a040049200049100049080049040048a0004890004888004884007c911100918288993d5234034b82ca44bb29d3d4309a2c2a4d1314bc21aa3a0940000540002510002904000504002502002850000844000848000842000450002448002444002442003c4ccccc04d00496cc5689e019e8262691e1948a619d529e05590a58ca6151d82222123871a3333444487a5301940665223a73480a4031897b65ac7a95b8681b52a9791c5726cb9c10d1111488895554ce4c965941a041cda9148d44830d01d45e25aaf2631a9c6ca62e9eaf26105ea7022222245816444433338476580173012a928534a09634a0258c7a69b89b6157ab615c7897bc5b399e08840004a24400212444444e8ceee22228892f08aa6407020ac6248ea03378e94058ce7351775906cb331968b25516cb4d4424a2212bbc3baaacc48ad100981b3384a63952c314d5a6358d11c0c5cab409e495409a5922ca089100089080108a2840022820042291111112aaa289999ca5224080b982bb4922941d301d0610cb653c5d22c365bdbe0c4b20cdb41ccd02644426aaaa222266604d0128f064a4a321426a16f58c91728f15378d5368ed18d66e9181111091c38d2222199acaa80ca01bb2912d52021c03e40bdcb50bcb2c55b0c513ce4e2931dca0444444ace34666688ceaaa03260309644b546e0a692098e2d715303358cf6f912b5248b069281911293340b3199c223332c809a00b94a1335c1c82a0515c0baa4d38d44ade55ab9c515abc54b085100084a4448004252448800424a48d111111c9545999690cccccc208421ee6510c15b255ac0d84961eb1f229466c631a8a85eca4dee884555431111444333935955016708222451155460038b9b69a287c79b864387a9676ca92ab39411849154555111a62e14888804c0dcd82ab148925d242e45a6f29e145e18f2ade0a066e98916584913888167444555b853333012026290aac83347595044196ba27cb17896ca561ba77ca33459605154488888444518999616ddf24d268e0025589605c8065c950c22eb2a1cd92cd1a81ae915dc6a706a17902199a666440899763b737018455323c79962670564009a182b53b132a87c184bc2bc47cab9e29d99999a5116e219484444d4c90804d014c865d98410e9ec8092a31e56e0d2696caa1e61ef26b2e6800a10001283100084a1240021290a200109488900084a46d03546aaa6666888ab18aacd8d240308044e94aad66414086c7443172f8c396f13436f28d342f1796f4c089188a91c11a91b542d888843382233c8c48d2c85b500992365acc192da3b1561c1d3c923dcb0864484ce2cea8666ccccd50036a0245464cd1160606f648e3152b6e3752a9990b347890f28f2c101191b0bbb333223c3b0449a1809228994d933cc31c8320060c55abca65ad42d0e25c655a95d2ce0c123104434c6cc88ef4ee16d66802a8b664f10e4d8c8a0c800336790b4439506f33639454f279253c253992acb222455277788186a342014601347b97c8523005282ca635b4938917a61abc5bc796465a9e19d981c88ccde20a81991c084d510464dac998dc2a0009e169245ea54d144a62ae1592b2384c34682f28e8cec9292b8ab9078802404e6417532b280cad510638b156e2ed97126ca290756586f73c290a990a10990ba1b3345ca45d33d004aba329dcdcc3a1285418989203d28b6042e1389c70ad862da69aeed15dddc84448c8915405500cc8a21e86ac9401dae5aea310da4f21d06b25725d158f26889a3728444788431115552201606743210b451945350223789ab6cb2a9788c7589b6a3ab59012212220caaa9db32b33351399c4c14900a980bc3a234d52980342b48e15b9a1dcbe1140ce56125d3d5c530543126444866e88e2aaaf0660240ccc8ab7896204a7410628f52d710e52e33714794f291532820c40020c20042284900084880108a1440021420042288900088880108a448800448400845142001141002114444444b502aaa86666acf10026802cd251454a760e6a05922cf096914f6d3962952f8c9726f93341111093b0a222199b2cb300da01a9ac1353a001a59338acd458b5cc2bd48bc15d2c133cd3c90444444622666728f26932028e10cac4522070b594606f3690cb4a8d56f182ec970a3650f7244442291ca29a1ba39d198880bb04913441d0a9b853c85a4b565a9122dc4b39a8de20bb29264a08a10008a08010891110923c0a22199a42ba009b04a9ae12513a5041d82338c5cd28c52cb3d90cbe2b4314b5c90646266902888444f2ee024c0864aac6f4e8a1248117032f4ca63152cb62f1374cf357141a932a99341199a2254da88aaa80a3845139adc0d1aa04a02d935649c1364dc3d350cba0bb14c64e0911200109333312221115471605847367b926ca80409322831b9b91a4a567408b5470ba681735c06c5385b9a15554c844cce118e5e528061005889d54c658e826c0a8859d22519ea2cd215da6d5eb263053251324111327990556380486a47a10259455180a9019347b682b238a76c38956c237b19010a2001094448004252448800424de88c444cccdd1999889c8055005958e98490e02426df1d262e9651e314aee329d96688aae5045554211644331673018903522755613a480034292a176844ba697689a75a8969b78600451dd9e5a2599d21404c8d50c8a85dc72c29f001261ad6b2d96250a86b122cd9652207842956156956115777013036432a981c7097870b8b569a32456a42b89218b46b52458a18624860999991152add66404c0c94c96250ac1a5e9825c56a610862d0dd285f15f2d2db24057619a56649663788343750154012323276a886300b5695781a42491b63724c95897aca990121240021285100084a444800425048dcc8b222115023aa23d1980e1c14118ca2cb218015e250bc5ab4cdd2b43e3d631ae33d3954c022222244a8a8648cd681018b54ce6022c50531704ec6a812d4ea8e6153686b384e2d37182312aa88a2219bbbbb2d00a180a9139ab8c325001b1493562c5d5c39cc50ca34dc3c4dc602a64aa64222650090ab767282f560c212b08ae37312ca86e1054c64c940f05140c6a4e59202aaab33a44ca1bbd0d2a2300c864119082bb43029ca539418e3dcad0db9a135e41ca35934808950428b2ccc22a686c46e802ce06b0571422952c00d52a4736f14eb358646f68b8568eb1242bc3d412ac9a189a893bad220090352195839d4c2ba30528cab59644c0de31926438dc9a64ca141000340800340400265241480041440084520c40020c20042284900084880108a1440021420042291220011210021148a10008a080108a48c10008c080108c434391aaaaa999ca222280b20190c2aba1de02052bb0c955c6548db3943b5094dce43b511dcb088884b022e2aaaad11002606ca208370a1250f2e4cf156739526ce572e8d6525874848b1c4920bb120b324c4911100c501bb2bb6649019581324e2dc1a09c5bb28c22cd1dd0baa41c7030222264646ccad2eb26ad204a8042f63246c1300cf507788b4e4b29708b4d138788314e96f2c1b33311aaaa9999ba4cd08d00b203990b0aa9b4848644ba6415d624c3dd1252bc5c58a1312dcb044444472222666728ea8ec8a02900264c482e73412185950eb6c8a8d2f1572f96cb14ad6f0a73054bd511aaaaa99b3a44dc288880b201920d628a984cb0423cdc1634a343e593c0d9cb3945591acd08a10008a080108a3456663411113334444a7b0152083276116a3c04094658ab7c9ca97852b285ba97c97532499404e1a04c8888444cccc0a241062de0968418f00d6b1ee51a59e91631a516b1ed5d8522032333342551444222218401690a3677345245020b89ac1876b168bac97b869a513549278e11110dc4444ccdd95da9e4aa52294059420c8904650ec1c3296618b2af1aa6de09d722ce9518a61ce804288004244000488888444595c95c814ccd51ae4da69060c088f0668250a994de2d2d5f2129811add5e2ac3232e905536111133366696475549840128073429511553806aa849c7a2b47bc936a2b792a9b85863941212400212851000849111112088999a22253a8a42932c80d9831bb908921d024012d63c34dc32dce3d545cab2cd45bca6500cccd02228ae71102e4cd0a02a8068644c22c137160d4f0a492707374af752a558ea5386f200088a92280013b3b1218c62dd49bcd603418ba8884d4d259329c23b22d962b91d835c209425cb0b0aa4d226669244232ae84cc4803660e70d8a2c946c040928b18f5652e9571837455632b0f13302124002122004228510008508010884115124b0999cb4400cb642aa2200d1ba1159622b1a042803cc0dad30b5ce43d4d358be1651aa9bd008888c222a6c4cd1524eeac02a60e6854922e16cc1452f904b75654b27191896b3238b16d201a22330b919c2c33b44d4932bb009280a2152434c9a8401ad8b99563ad48c5933e45261bb4dd4c09062001094248004251a22221bbb9999dac1313c248a51553100d280996243a39d044d210cb62dc450cde2b2b63dcc5b4e112dd40a86a022200086c444c69189923934f6564a22c612b200a86d4f16c69174ea2e08cb05470f52832b309110988abcd95cbbaa4c4a3815401b18a3593a8cb850e29d3244c1d25adce1423add2340e4e0aa76aad444488906d3036eee686c026402512eb15604e88090c27974b56acf0c3539718ad2728f38212400212626222c4711698c4ccc86aaa6e8058a10f22a2cc930a19483724f519446f78924f4967366d513341aaa8a19934223cd423123809300a9a952ca641b061bb540cd95cc3d2a58b9441a3bdd46083100083080108a1240021220042285100085080108a448800448400845142001141002112221223718333344445555901460835525a9a3b40402b719c86a916a27b818a7b69c62c4973960888889605554d1111a14050c04d9dc96a1650100a605adeb287225adf26ae18ca91a9e30666862311133375457786015409322a671973a0c06275b849ab54869a2c43785b1579a28e0444584d0ce5e6de8888918412541cca8848e1a42f246af0d15a15e51b2292ad8615e0d5e2485435011100043767b43443cc9178a10222591460c59a45436b782b327a8653756b068a38b09410a200109376b355523334647854a1124440169013b2cb5518340744b1a7c283768a29cb9ab867965289c9811404440011dcd2d11e5485caa421ac94452809a6191e960e4dda5414e2a5d94d20c220454515c847722666616aba354379a014092832056c7b7082a613a759b8c8b9134a3641c5b5c4a2b9e120c40020c20040a20060a10060a40020a20046285100085080104880184900084880114e4b5008888a9d60a328800003bbc924c11c5c888391e390645a3529a1d32c4db51aa65ca4bab53e05014c2864890cf98e80222391112e1530a477748831200a0916a6c4ead4e493752ce64f2cb86247300508030922222ba1980000002b6287a411143395648591c72012715050a684b397bac3698434a6b973c4ab397a2106200106100211424800424400845596159e9a6cd0510d454cccc88804a42e11151d4c8080c5a5ee2b1a46a2f1245e2b2db0994db268493411477167998958aa2201502830259719a267764517b834586b3ac28b3c46c4534a8c1555564662cc890a1a1a8cd9d005c1c410c94a970c9cf24591eae85a72e118e52e1a94b2e248580800425610002894906200105200285100285080285200129485100084900144880144900090a448800444800a44200a448004852284002128a800144999999b2b33311112aaaaa45b00c103c89b31813acb29202d38c5e4a255c8c3e40ba55cd25c1a654f04442446e3506666888912a603280c2ca474e690068050f92b56d42ea53172f6cb1058af2d572c1a38bbd24c29999a2422aaa8099041333ad49c585a183a0ce3595428cb95450a32a8e34b9264b044444492358888866a6e8ca802a60264c499692e1074125236d0af8f42b70d370ecb5156af13301108028945355547111134423777778aa5012908326511ab4c08a7b049342b5687a639b8c6a9229564396a9c1122001092664632811112222847a5bc67601a9074356116829a02805639754bacc48b359778c3baab4532c9c110510a55556dea5db055804c0d9ca21295824ca422969e452ce099c6e6a61b0add509163812200512841dc48888844441932098e1a7325ecd7129964dc898870c05acde4116e9d9141e2e6e9201255ea206a9066521111553422566666779a01340843276116057b52902b4387a982acbab79833a94b59579410a200109488900084a448800424a04c91455488891111ad0ce4cc06dc2629e114d8a82091413285a5ece872d95e272d99eb22cc96708588422122444336645780163091727842a34b003952a561798b5ca146b965a385679b28e111118c4445d94ccda5921c04941cc8a5046ed8c00e91a9f2e25494a69e2f16b1e259296240213325155412221454497b859780a76800345b325692939513b78a2b8a6417ab441c06362c940d85a6e45e0cccd132eb19589c04d0091655b25a8de0012db286d49e2c6a49631f2ca2914a1e588672777755524287361339b65b0154012329677365a0026c3c39814aba4598c1a89a48c96bc99802880142840148a492232666a9a524449885555587b33346201340122b65a76430808c35c9186b4a719ac8c719b356b7a27a9a60c19901481080c911065ccd9854eea2e245914590f24d84b00965ea01f0e4aa1c095ead201e5022223111333555b71c9426584801750a36442119235005b369847c6abb7a8c9a8726827949c698199988444c889520616d955d290051c14cca5a06ec96801e498ea271e06712ae5162da9d0f08e6066663111332345971297b799455b0154086239611bc390a07832b7a854948acb52c87ac6452c329c15556d6e8ccd919cdd9c912a188c804d0055e315e4a8d001b0d906e688a05ae6c8651de2b254a62700a10051283100084a1240021290a20010948890008491c24412ce2911199babbbc0dc252009b00b23c3cc6124841a814a8e5315a8e25d345d1bd4e5bab15d108acaaa422e88886e6f2754a6029002d252b23508604158a46ed6b12794d2f64e6f0ad65197280911110a1a8888a1db25bbb9c4ad451e30014abb09048cb92a1b5d4059aa045342a1b96230e4b020ee40440c8022444628af2c8c6b2d561106e4434c76e2c62810b4f72ca992f28248af341175303de449154ccab34b295998d45d4081a821ba08449194db6303b0dd363ac5642ba589950c2938924e0caec43304644b0894a2ee86b3690036602c848d52f44b0015850b362e6cb70c74f96b1752c9853382a92aa8b2221bbb33232ac1d55939200a180944e2b52da1803d4ab8e15c1c9c0a614be334955c5bc500906200109484900084a42880042511200109243133257a26224447571748983b01c60863937a952b04045b2158cba69a6c17328b91c75ca9482aa00d0da8c86208889115492560069c0594d4ca130a018130ac7225da91a6eb2e8e5d5eace5ee4855553111333444963575646801640122285315734034905b26879aca689b39b8a767a89ab79411120010987843121333955371366259a01750944268316839005ba2a957842bba1627c4c963bac648b9419110c844ccdd461d96406941cd08a1205d0e801ada486995e16e619d6612a60a6ce184566211123225a77758965584401430136276719825400b42b589a63c63b7a4a8b9758ab792a9810a200109a677a111633359894827422234019305662c78157320b05c2a6b97438894bc5a6b8c441972ac981560444da112d9494d09c05d00658c896c56e28011d69cb24e19a60eada9ca924eda220000000272332115c1c24489c168845713a9ba950270c3856198072416a3b2437b69a864267b186b9e11d1dde050995554cccf11e55990a63005580488cdceea194015b12a0671ecac6610ab269232e8ea2e8849052001094906200109484900084a42880042555555de25cdaa88d8cc96854889110059005c94dd72882d240ec69b0e26985e26f2e2530b24e1ad22a9068b4144465744436166335550125017328446053a5704b69a1827c9a783239ba6a2879bb89940c8d62d5511154966665d8cdaa808501a1c4d56690c280ccb19e2c696c499e3269185ca2e59226047774611c3444299276772224535015801396791774250ba2a81b6345b5a389acb926b5963a28a9c10a20010977175388834c925552666722249a0194061237586ac205805b34918caca31b497ba629a7b536b89c2d425989111a410454cd914060dc48e0ae98590c128161b25caa6a31d46d6495e25965230111113024760000017146ccb2324489685928510c1ba83c4a1a372b45639a67205976a2b4630b379e1212400212aa710868acc0444582350870b6a802ace32050482ec617584d30f747946b708f2388654f92b4d33803bbb42a220553b0b999dca80a190c1913d2bb21820010de32c4ac0cbb532a5cd4364ac47068a72b84ac0222864800064b70f30d05363462e8e410e00c877390a6a5348d604cb74274d92827877711359b42222b785378984465015063102721cab04b642ba789534c98a635b2936a549c7cab9e11dde584a8c04450c800c99a126160a6de906504c21c1148daae30d8a7296f0549584014e402a76651914555299996884667a2325847701a034102691885027cb53a75b46cc7b134983a4bbac93285ca8120c4002138aeef0437199088888aed46676d8c4cb0038602472e974106cb809442af378b2d025569750d28e4b5134c2bc2951cacb5b310ba22aa9abd00aa009a31431bbca02db650bc195d8cd1bdcc53565c16414a0e44450906a8a8aa3686eee86f3002ec0314644a980ace404d032b567837126d57529348ad372c2638c369995466994b9011ca3c62224ba540187215023991763206a3b7c4a586c8ab34751cb834a8b9b75a819dddc88d14155552a6ae68d22200a2448c0c5d49dda03212f2690c5866af118eb1162d5ed86584828801c4a0a80050a40050a20050a100542848801c4a12800512400512200532a22460d8d98ddd116899ed084459108c05d40d4a2d871d2825082d2e5b215e8df269ac64b0f22ad4aa5298122221303311106c7c92663c8b5486b942a368150216873407ba39513ba527594a05c794099404900144880148a5c2aaa8a24b332a923911c1a200b18389942a9521b00324a454be358d43cdd43994d0dc2964cc0d54aa2aacd0e9392a4c2cd6447068e02e60286552ad8c4e00e744a578293116958b306f6f30958b14005200285100285080299022221113bc750111172277764000338ab89954921122870405831a3c654a5c96bb4a67cab0c43637a202840144a56797742315532ab4ca6ec6446ed1088660280842a56a36144939206f78f4b08cc30f52d386f18d6a52f4c10911342538000052b24111988ca9c9c3aa390358c49b49082542e352435b8350ba821d58bca10670436eaa72ccccd2e44a90906e030a0374464d6f2a401356783294eb02e84d58986950c9933020c20071290910038966666711253444a7779568938a245301480128267160794ab4a05cb83529a1c3b52c9b5739b34acba00a659e1598ca195045110d888048c05ed526e061902432929e32d4d99e8e14728aa5e116a403616655799321229c68533444014045783262b99703b08463ab175c76a5b581ba22648ca99208c4ce9addc00002ecf32584851629a1245490c2ade30ade14118870e5690658c1b0add4655e58 []
private def s15 : State := ⟨[4162,3104,800,4353,225,31],(readVec13 [0x2841410a04490244121090445022411105202881420a084a024812206403101840c10540290144c406043011804a405042811404,0x1500a405082821408a02500a601280910484241120489044422111048504242110d006403081820c086023009600a80510]),(selectMasks 0x376fbd03fffdfe3e8700 initialPairs)⟩
private def t15 := readTree 599 0x15020015010021154800034100034080034040028505200105100211483100083080108a1240021220042290a20010a10021144480044440084522440022420042291420011410021122222226666661811589a433837540391073162362015ac940b2459c7ba8c8b9a715a78534cbacb894467aa0cccd0cddddc844466a9554954090418d5e0d5c06eb28420ca71aa12e6e095b132126d4aa6d1da5e7848c10008c08010891111092caa29999ca3a280b9841354962d9a0349a810d5be4322a340bd4a38d44db0b52c4dcb0490002488002484002482002450002448002444002e51111115554c04808c5452115829e681a16a6cde09a60c589e9cd2e618b1dda5f824800124400124200124100122800122400122200172444244a8e3402460ac8c7454eb520901902eb166d3224d08ea902b2c6f2f086fc24508004250888888a2222129939bd412104298334580920bac83d648e49c5d1349bdb62d152c5e12a3dcb4bce0222222268888646c4ca6d008c40af2e36288072ac10518b56f3246f0d4a73571944cf16b51281919989a12a8a22111232a00b484bd3961a2aa40118598ce33d45c33cae255c630c29b144d4a066666268aaaa8884448d1202c410e6eb472a48a048126338cf7512c3194f69562d22ecb05928228400228200422844444451111094d5cdd6098821cc19e12449049425d680724e1aca94e5e9af0eada32489165aae7022221224871a444333555401c3043658025a74903b29817b6ca17b69a8c619a287b9856674940888488995c69118ccdd55406cc10d22589715240dc1485dae6a31c6e8a1a6ae1e56b21a61250489100084a2aaaa92331b32222399c3e6288880d48410a32e30ba29850629bd414de11b3c5cd4c0dd3cdd39194dd2022a22226e5066932ee6462c04a808b4d342662f216f203056b88d250d26b96f4d18e4cb54912c088888b39caaab93c9199a40289023552809aa43cd9d0314dab645493a435e65c51a43e1a134b0911200109733332444b419a187222226355557b805c10645483245028673c09a1798cb618b679ac2bca93c1b9a769aaa1911d0d8621cccd9620d0526940494108a5ad2211cd41830d4aa471ef286e5855e8e5eea58af0e68489100084888889111112a1aa02b90cb24029d33185c0912640bcdc122c85d3b1a3284d38be21bcd5ab624c022222cc6ca4646e00cf121595684a06e20d23172a90a764f5084f0146ca2e4870ea98d1808888b3192b191911b00403dd5cba00a8b30540ca41a1d953ab3149a2d392e0b84922d46088900088880108a2440022420042291420011410021177773629ccc65422255a6633015406212875c396702c0b7c91ba8434ba185963ab91485847938c9c19998d4955612488966280590208c481a9729809164d20669cee51e2ceb1646de1ec58f1e4022222479a34447534581a01560b328792ca24b0740841935b86a3587169b6391c5a7156ab920444448888895151e0d4a1ac64f02a98025c488465de324a158d2add91d4e030e12994f15192a608a484366261333a215388589501a07324bc94368430c07b57a21495b12567a9825b97aca1496c9a121440021288900084a489100084a33333a417115555444714466b660125072639341685c0a4504c9b782a6a82179cbbc83792a89bcb96a2261a48d4444cd0d56a9d4059010c9cc6686ce01d7020a12e59f31a5eca2951a30ab158ad6406867b4311115548333357a901620242a19631c34083507b84c796a49ab7582ba737659a8c8b9604444c88889e666d510925a8c1c5411ad96450a62412840b2de194e8d69eda31d205e08e9a30e60489934661664445516599790120242308a9c69547b508378a132bcb176c83a1ab5c77ba534596108888a29a929a121aa624b8c2ac835d53101c8a28da2c4ce091b03d5c3c5031a10563b61c393d94e022c246666673308e6440c2804a28b002664f340f26d58f168b4d0a4e912d8372f04b71443ae54d53c33c5b331a88889a192809202190bd2b50831e5a81ac15cd3e61c34bc125cabd4c2924e501034cccccd244884f2a62622ae84602480ea76c152c304a091478650f374a2f915372e97919524b6d402424800425214400212911200109489100084a33333335799b18515646576788802610742383698ca9054b054712ab9cb1c5276a16a9c882ab544bca20888888a15151950e291510058c1dc44a492b26023281295dace6210d6699d4d86e5b2d5e6e504222222286886c6e5369772f204d50a40ae3683730f35628604f4cad014a664c98ec6a0e4b072c1999919c22a32293aa2009304b908981a554dc63843228cc5122c5b3a934d9b52a3c645022a2222c52472ccc4a4446260ae8090f0d22446460d50038f6a2934b28f95716934e766ad50d301a22a92d450999a4b8bbbaa2b009b02913cd2bd221d864059428cd33c35bca0cc61d0b15c4dd4cd0888888890444ccd1116265e1960054c1ecd86ca4480e91024a2571daae561a9ef11c562e9b12b1e7043424443111723255564017806573591451aa803b0427ca698b328946a786c29725a268c1288888414732aa929115293394201a606575808143c3aa2303bc9416751b6852297cb424a7b965b9c0444458d88c8d5999a41610216a9e4811c598452252d88d4269e0e28654ea089cc2e5eca38331336666548878611154014505322230366187b8a06ba74259c7c9a4391b49a8742bc98e1333331088aa111224a25c3b2cc180ad0499188320db3d11a815d41cabe544dba62bce0d45b21e13cf142226cc4ca8e50cd0e2b4028a066491202ccef3556144f094b26a4736918d8e563286591c24b4446266aa75556626413a15547302570381980466a6a5c540a7b13298c2839b4b379a1128b79c9aa204561a219d25dd4c84490cc05d01548c9805e061ef0c26d8a2a514ed2699261a8aa6dce96404e2eee8852aaa8686866ae23084f32802c0d06560ae7034a520b8642f570d987304d56356b38d569957483a55d8daabc330943d4391022818b2904c535d1a8414923c498d6523d8e1cbca0b2a3909c8084900084880108a1440021420042288900088880108a244002242004228a10008a080108a22222229543543543974344401860a71b524a2c8909c7023561cb899438ba67738a16b561b375c9c09488489ac4ccdd15119d1005cc0d4a2e89300ea14115866ade06d5a1d24861d25aaa6da4f25000000008545465478395c781b6a9311040c9a6b883a272549a76b645172b33729c426b53279404444444888991d1e0dd120d80dd41a560b05084189e0286e4eb2151525daae0e9926ceac96e66036216668748333744414496550135052297b64866350ca0c17829ab624b1a7984b719aa3875a99a1333334088aa439cbc0c4bd32d4900a28299160340b34dc4e055d3992a61bd5e214c1a5d3d8a161d4f08c288eeef3364a2ab5088024612c46ad08af212980a8774c3905450366ca348c64f10f31c21440021288900084a44880042400000888995194aeeec204e459691dc5e02492e48e02495a0728d0d590629c10eb18d5a1f2a5855a55321174331738880174046228b059183c83506a641279b9a657854c9a39a72b638a0444448889515016ec5d602529d98c08c6ca224a06951581ea4e91641cd85ee4e68991e306656607593534487a119401432522310b6ab183400662758c94a951874796ab5a7c88b98e15de95ad6d599990446aadc060224c9040dd88582a9d1c96e5f20d5a70c90d65d908564ea40483100084a12400212921440021288900084a464424451110e72768aaa2aaa5552e402e80c6a724b154640d9144368d8f2788c2b6f293718d52e296d97500888888911129ab191ab29bb8432022cbc48a9082bd3100dc1d623cd1a45b4e155b4d3459a5e4c02222222a47246a46e6a675612d00a88f1627234ac0ce0324c9516a472b6f0990536d44e69952c24222222266648884ef0666ec8a0d1212a4c28267748f60e077390cb44f4b93051358e48d50ab4534088888891112a2b259230429823acbc50910b2b8300cd24659b9a3454942a4bdb1d1d4c600e4ee8e6222666ac26e028b06485370e620e60cb61452ce9165730acad4308952f4b91424000004666444ce436d6a2ad06d228f4b18212166b64732466ec35708a4e814ccae9588d14f718b3843aaa9888999a0b1bbc2200b203912d10298ba9a0454a5bcb11a4ab4430cd395b44d4d5c708c228ad72c72caaaa83488803060e4475202b6f8a811686c4e31342f8ac712f72d156457524222400212912200109111112894a765522222133a04650373b70122356105891cab4896787469bac4c62457a89398961ddc5c0d8510e8199a600689490ca125d99d90281404eea5630ed166148586ae1ce4e2281111154354343530c90702ba68a201816577917524b48396a553046892324189a36bc8a2664a41dc4ccda18c0991c095150c46a4261ed8dc230c589692f0b2a15a129c9ac626cde38444800426dedac0949111d5209541a64ccc090c4c465f2d4a590c31002dda316a454a9e1b0a319eaae10ea670676640222333782806947021355411930682b6370bc8b76a54914a9857a1258989744ab8e1251777588a65559226663711243352019404233807681753909c5c15a76b32b46a714acb829ba8ccb8a221995dc55548694cda0d2c80490124caa41a9d9d6c2dcee06698b0652e295318e1c64b16e40777911159646153677343201240653238075177930a29b46a859c524b864619a289a3ba8901249249c6c444491dd6a111110904c6009d41a58e70508c1eea94056c5a24f0a2a5ceb18e2e5c9161b22680511112763375666668015343242879166163050b0278ab549ba378249587ab49529c8a1555555444cd9105e9e110050c0d8889a15c568d02a565daa11d24618632e49a2ade64ca38518d9398cf106caaaa488ec08a21265094f8ae831215704ce756326a8f96d34443506c2652002208893b19a344080a9a992394038c34b1864a4b8b52c1155c5ca53b5ac391e4011266762a910e2eeecca864024a0a864f586f6c1530406386f289236cf056cb2315284d8920101110d8b3b88088cd5b99a29c64b04d2290a511db9a0b0c8164544ab558291b41ab8433c80c6ccc228a70ee2eecc8a4402500a865468ce2c173840d670b8934f0374a2552a6f7293952008888e2d43d800000d4c39111a949ca340598860a5495b0a923d83a12d454ab43ad243b363ca093199a13b330bb888a4b912281b02c28901c98955b04530d0a2c65cac5a24e5d3bcd5a624649112d0f076b6e82cca0321506a84206cee880d64a50a34f26e52cc90ea324698750038a3b193c440899300902c2a5ad81cc30b03d33abe151a48c51a0dd13621924b40084900084a428800425112001094222222264cccaa664666709280540e92b2ac27620d4ea103790472e90492f75855890b0d5296b34110811139ccc42883311238d20329b61931944a44a92bd8851b3ad0630dce3853c0dc4c608a4a2aa70888670310ea6028c0d44556eb10f086172a26c52b947962f24f22d12946d591c1011140bb4c880889292331ab4d43841ca10da8b9cb1bac1055a0d0ba010322cc2db2243c80620672544cc420447510f48b91902128ca6568750ce817262b8042540f7264b6ceac312f2025315588777b631665944a53013404622629568b8740bc71253c9a6ca91b554a1c29783c879225a516ad046f29cd4060224c89040e457168c19891619ecd1e85a5ca5591e8c9600a08001a04001a020013282900082880108a41880041840084509200109100211485100085080108a2240022220042291420011410021146666666aaaaaa2222d3492e55605420f04a76a6217428068d304f75738ed5092ec5099715892c8ad4008888889a2221919b1341acd024102b3ce0a21b830093dc4e52d11b2cc5bc12dd4e54db43ae54c02222222688886466c4c726e612c40a8af82686a0d4182513758eb24d4f17952970f44f0d6b71300888888a22222929b93b51c4841904bac20ca2863b280dc95431e2961bd5b155c34e19bda325cc04444444862222888867316950a02ce0e6ca248248a061856d934f0b4f0d36b9947731174ac72f938128aac94ce4d9b911330b32d2ade2400a18192352b4ab81403a8d9bd46241a0b653bd4e5b25c0d143cd2066666aaab0b2e8444d14aace222956024810642e6aa3604c12ad302f4968f53718d29790cf5526ed9748242880042511200109a75b81111114aaa6976912222205430384205112a206b71b45793a873468b9c5c3679bc95648ac9c111111ccdc5d5948de5d860049418c96811dd160269c60a9a72e18e6c92e8718a4628f2da4015563123366644a4955558a60147097238059356c4c03213b987ca26b8919ba4871482aa269411118e0598a94cc659de5dd6404942108dc1199f00e90e894625ad68a05ed854ee126e8ae1e50484900084a42880042522240021284444445109148d89a5d488a614218c1d1e00490559a68072ade24ca48d2b2d8e6b150da2e95f2e702222222854549543a33490137078611623a908ca024561b798b4589a6ca345b96b3479c8e1c25e1dcc446718cd98d9e405515208885d84328c182a509ed61a960e66c61e98f25492ae4022222223111444335698a6b014706384512812403b0279c5a68b876a9b5c96358b9573a7c9204444480019c88add59b0c71eee4ea690210c858124a4146d9e0d693145a1dd16981e0ec960b2606385b11113837944444885322205720a169c0b4184926045397acb6385a9b7c8571c32347a6c98110510c954998ce58cd21061568059c25e4a010d51acd40c4a2695db26ace086da91ca862eb2260000003213215211b2207445b99784b8a936a45023489680062147b5321b35a7617925c6a7196c9a1092001091002114288004284008444444444800195088acd1aee551961a4f1e9020e46c0648b0246194eadd1d532ea1ad1a0de95c9421ea904351322229544496999a13853b01570624a70392894a804ba16c758153b687a36b9c5172384c98111050d49d8994cdae5044618d405a029e4a0125c5a8d014960eae5e4996f1e8e572106dca8b260483100084a124002122aa4aab34f346668e6e4eef6b96c222204c8151180af226208c6255706d388f24b7916c959318c497753503088a11192b3329aaab0cb1cc00c381ba1480a90b4054122b1dd3c29a55cd414e1bd5ca625d4b046666662e8aa90b0222d14f24e4aa02a80c64d206374a552af691234ec9195654d6f30e9731984d3c0888888d13bba5b91a3bdb2a91a1183184d04aab0bd0bd02c0e35944a1a131e45d16525a9c49462cf0b0100084a482900084a483100084a424800425242880042511200109489100084a450800425233333336566662222555a489c50192087163563c2a0752403a7b8149c4a19c87b814ba99cba54467a0044444449918dd1cc8895154819e810e61849adc09e006a71214ee518eeb1ea562d0e9f0a162e602222212555513a3344449b85014305a68725563740402c619a87b1acb793676cb891289c493a9808884889555551110cccdd8d404d0184a6c8d612818d1c0a9f18662d4632a62ade5aa272dda566036666623555533339478a188016402471c6855360993a037ab1c48294271abc7982ca85b925b9804444444ccccc954999a1cce5e41d941491c04cc6d581a2b0725c922eaa26cb2b2252c992b2116e70450800424444444589918dd1c88a8d8a40e9c19620049849d409ea46e70d6a10d1a2f166b2252cd30952660323333372177444222a5701540412660377946029a3271b59a86a51879a9856b98a584b8e122222222a9aaa91111c1dc2bb8b80c103cb0b22aa611c8506229e5d34c1bd4c5c0b55bcd40d9b13cf04244444a2aaa6ccc22ea80f2c0a722f84aa48c602165758e9072308f6737149871488d51c1011108808883a02b3898cbaa644bbd1b5d45b1a908a53c933e5090422e4b02945ccc1aa0231e5ac04d2088900084a444443611113336253b79caaba8b701250762814c1a9340630c3c9ba7582527896bc5497a298c6756a200000110c910c8c9a08d2446462ea81d4641106e41b22558c95e2d108d969e2294dc5895aa484444437111133385777469a5012506322a041147380537858b96ac2b9a867ba942589ba6cb941112001096666455255533329a75bb649a68a01830322106b56938ba4705425a9cb7c9a174828917c471c843ca0111111549554ccca215e520058c0c8984115510e9eac21485a6dea9c624a1c5a6dae9e4ea40482ccc4e2eee4644aaaf2eb9798cb0c880346162520cef8e4a80a92462d17952874d7175127947290b057502aa9908889a19143aac2ac3400b204a1938288ad9c815615344dba64214b3cdbd3441d355bca090a200109444800425224400212914200109333336466665555444819cb3019508721a3c6305b4c4602b9a8127cc821a79ba89379b2a4256980c4cce0a221555488848805d428d11a4ca11642c940ae984de705e31a6e69a6dc59121a30331339a6aa2959444716014506322b039a798404b7a96a712582c5186375cb678a48c68c04458510c912a69dd0a84c4099415cdac0690629c1e244b250d5a0d64a9262d98a1ce616e40444447311117653368a42901650572320411bb7903c43c95628baa68b927c5ac4a7828a390111c516a9ea88888ceda8e59cc06081c551a52aa688c170114e2c5db0de325a2d8ed852164b2587158486812223448897999a632013205163a0b8897260427967a4cb35865ab795c41cab435b998111200109111000000435432406c29b668245aa36728100bb56887105423a9b7734c9a5b97146139759941111999858d4c8591624048c11d48e2519a80e5281688615f2c569e086691ee2671e184924c4c2ccd4f54888e44aaa2aac5656730032810e6b4cb500950580c62e579274d1228b26b9719722e468f4c2309123aa99ba22aac2c88a21480d9831b3c812a8a9a24d0253e3459494509be1435bc54e534cc0662664ccc8a444b132b1490a02e8082654072d4d6e4ac04af16293502d8f72f6b51072b855281888a44311992b444418ab31ac80d382121380c40d9b2d184acbde232dd4935cd3c154ab9a4b4c0e222367764c4aa8870d4c8b48ee068a1242500316d652ea202e74d31967569930c948a79512f534255999468122234478b897a4432501520813673981992404c04a671b8396a2c578c75c5ba63b6a9a004501541c0d54c445a5c959eac25a0a455445c9208d01aa0e6e0dd2824d0592a60ee20484900084a4288004251120010948910008480000000888aa1aa3db1938c192c13cd6231400880c65bc358329a64d39a12d3cdcd189aba5334e4f044444442222868cd0ee306d2e814b6a0064e24336d136508ac741750ae68e942694d18a3924222222229aa9c9111c31bc080d1032b10ba1aa45013c8259c0cad31cd30bc5c65bbd59b4ac90688aa4b33226668ee2eea8b4026c0ac4516af292741700858a2f0d42d508ef8703056d3573281011108088202b3ac8c111b4c439ca5502d1c108913db43db0829d364daa3484e20a4d9c2c634c06206642042020ac444c666ef30c92f5630a9064464cead5874208b730a172950336e4e9410b93010889babd9113223bb928d4331a200a30449ad00bb8b93221015b452e1c9cdc526452dd4e29c61ce08a3670af0456aeef2ee83290aa668940240cd464106f09840927692a38d1576f234d918b65592756d442424800425214400212889000849198999a3ad9112222aa8a2c5451809303b4cd1adc2118215818bd465b4db48abd6538c4ae5a143cd008ccc4cd46228887062670a028a0ac44f4c63168e1521047236af876f31504f367290eb572028aaac44122199a0a24acab380b98143134aa448219b85253a8dcb10d5a62938d5b5d43c934a044444cae6af55466666d29370a094022f028c466441740ec78b296d0f2e9038ad792534b7193300888891112223bc4950cbb3c9c02981a2d3038d12120438db5c49ab6554bc58d5b61cad93b624c0442ef1090466a8882894d4ca724a02a604f2d34e9156700b80838d36e74c9224af16345570ac57382492488890887222c666ab6633330f0d7464e402ca0e8454923187640a60772e38d14358eacf152d78ad74565954320a2292a9999345443bcbb280b1819213aa42cd1a03584590d44ab60b4d94b8c55c65251dca062b6a51108444c72f0ad48aa6660268082e4e0b10d24a61564b3968743390cd52f9774e2d384d341088a83c1b2223123c38231aaa11100954b8c9d80bbb4a2906525325e1c29d5e4342b91c4dd62e34f02222222ce8886a6c8ccd0aae66690046a12573002cc2c8a6af42b7486d452f19314f96f651955933c2484444444c91119a51e625ecb15ca80d1824d614064c5d169a90629d64af09f0ee26c90ae299e1b2707111426352766668135401750823429b16680a97a06524ab397487952c358b1934b88815d55444de111a5a1cc8910048c0c558a6958602091291ad50de1ec668ade19e72aeb2230488444d5c91156d556e5ce908069008619e6055cad0c191596e8de61e9a70a26e9a60ce323812213131777208634064a518769032750248747913025a6a652933689a18957c0488544c414e619a515928c8299c20956e519d1d4640caa28de6064da08204df033113134688655562666baa9254240150781799716a808a550aa64b2379c2c39b4642cb824b3bc89e120c40021284900084a485100084a2240021291220010922222125551484433356aaa79c201340786692a52b47303502c7169a8b18c7b649abc51bc8939489e04444444a092269548888d011d40d599a84887282d5e4660d31e991ce62a5ccae6115ce1a4008b2888371733399367381014546922a1837073069b402b5684acb2c718566c575a93ca99004888888514c4445156d4a71b01ee29518c309540c580a68611ce6af2619ed1e60ce1e91985258515553279333243163a5aa449901640728289537a5340b90ab27156a8148b63679b9c6182ab89811120010943422244448aaec4b70422882e14e066cb20824496b91218334a6c8f14cf727196590f4d312d2c000002192191920e5bb48c2d3053a890424d483a49a990bb42211d342bb441892db430a4a2a64824624732aab0c0f01464c820eb28b661538a2475308d50cf24e22f16c8c9714188199081083083ddd9a4c99be2a63530c4229d94db1aabcb80c624d140323d10c9383851c154c08d599884449089661dd58d5a558cc06500c5c9c19c4e8a4c2f0ad5a29d2552a31ab2d652ae320ae7066531113432786766597012404153270681683909a3b249a58c5428a7ab7283955ba8812484444444c911199509265edd5d080d1820ea55c64c41169b00669c962f29e2c9662c8a8ed9e1b2681011127379920222b9b6c34538ab16098512492349744625018a775368bb27635a06878c0cc4cd991489e5d68522c05e01490caacdd842d8ac0c5ea6d2160711a6695a0e5315a20414448839a55168a977455015303262260487b8a755c413a4657b418697c82961bcc398c0e4ccc4911148858dca8c9e00714261a51a8c45152816cdf0e61aac615e9ec89e2f19e5a3842480042521440021244444446708f092c97769132f40720226ad4e5664a13520c4d08356eb890ae34cf188b86ecb93028aaacca239a0a212c3500b9811c3134aa4a8245c852b90d1b5c1b8d2533945bc964440ccc2ce486e4a6b32228f0a029014c6a4aed38211730064f47296b04f746936838854591831b0b2c2222a98bb344c1a80d20311914833e33a4ade58ac1cd391c50dabce4520995c4609052001094906200109484900084a485100084a2240021242accc49088444802b1161772c7202a746e12d09788e40ec546c38b0e2e6b148d3750b993424b6594004a4ca1e090999b198243280baba0c15a18853c983052b0a13c2dc561955a2b32945d54e480b77774333238f2882f50ef0b0c08a0664c55692e1612b4f230ec64a38c9709074e30ac43442730033131d0bb99984b9bc140c6219100aa2a34d433bc58190300a4ad63dd5a60ac4e4a9118db5455ce16ca89622230722f10aaa8a68440c6408c520902a6f6420350ed37892e8ad4772750eb950753930552d19199c31989b2aa0cb32a4580c3821390519a3584be18dcb124648c5d2e44ab228cd1425e4d116ec6933506662664cc2c444ab28e02ea128a58c72c4106a0430f2957956298cf0378790f5685353c24c4ccccab12a66a22aaa8d8662888820566114e20cb4e68696093964d0f457314f12578224f356915405099cbac3caacaa08c4c2220090129b1959aa88202524bc5311d8a3a8bdd345cb43d6344702222060f7600000348f35046c930c474b2a20032d70c091446eb2f24874842aa86f164af2024248004252b8bbbcc4c935a220a21d3daaa939980a9044d303a4da9d9a820c54e5931338a455a462e350919c3501070cc4454f0e142ecc3288c602a8a840652ce528e616783470b37722aed9596b1714c979202989c44135320a19aad331ac00b38213a101a42b45b82db52894e0a5c9d54ab148d59cc5481030f753746ccd26a4ee512aa88802808c2a6550cce080b0e74562f38470337958a52b946e792c50d88bb4aab432aaa2a910bb141911a500d01cd8230aa8e13055924b9c5659db23cc5649c3a154324bd208c0ccceed628440444f316e48088814e1d8a9ed3118c6f2c8e89c68541922425a2959462416902612269020222291cb110111329606404736a495a8532197b77652183042a503a69b1408b66c8058992120c4002128acc4d0e74e2666468ca8cb8ca222288042131412ec709634208734ca4f964eb5937190686e578b7134841440c19d2199189c42cda12213009282b3cd5419c4a558464a90b3a0e3b24abd9b50be15e4cb06d554b372886444b0f4f6ec286204802b20c714451488074f36c2b8876e2b30d0f66f9318cb2c20a200712920c200712909100389490a1003898418b857caa559442525554666624439201b30213985a6654a04a074ac31978b978bc26c23b998b1c7276aa2b1688e5a489cc84ccc000005504a27121a6dc28e42096cca1451c5a8ed5e459291b00515eac1ae707166424445577434465311363501780623256441956075024c8319ba679ba82cba89398c5a9c980d454a66649898d9995dedd5508ccc04c21451255a5dc80e80b0b2e9a0edc6629892e9eb0612de627861664acaa445b3144428c98a2255337013509672064a8c4230b57429a1c867986bca8b933b715c279a210910038953111266a5586636662519b9554443014042872916a1c504053b5b87a49b83a9ccb73a2b97c839a2a0089485a4eac04444cc80115ae24121a515e8864c4c205609ed0c19e6d8a81906895ecddb240747777618ac66622222757456b59389444019033152b72874069604c2c153ba899138ab9ab5c45ab6b8ca81091003894444444c70686cd02f114a532b4cca0f281862205105692cd520486a395718f708736ea34f66aa953c233328d4cc2aaab9b1b32200a0118b91432d3dc8204ab289c5230cc51e1dbc2da3c1c4c6040442772c6202228b310ec068ad1504ef2a43739308298626a054ecc7560580c2a6c116f202418400e25145455dce6668cccf0d52155512d10a007009c59a44de0255282490adeb212c631e9aca0cef09aa19e9026566687792888135966955227401404371239688a806290b6c3b5a957b4c3c4a2a91cb5b3a960910110e6608cc4cd212484042982acb195d50f18e68aa5d2dc1a0504b2ccc0560856015e648492675a77824888244c414a77b3a9665266501630a21997447c8a60c60542c513b9825b3cba743b1c92958a60549c8d5c11146700aee0889c444e469a96010c826d9084f0cb15e501a2b1c6da1de2d942922583444145669000000694b3c2316275ca882b1854076a67393701a56b21234a9089b5912b32a99612731333a8558a4515457724992740196028443c35270567b9036a31b284ca679bc26b91a5ca89611a19d4c89545604dd110048c0e8658a595e009d29116590e8ade2de15462a5b26a10613334299276145373731660460852a152734bab9060c3c7314862b658a72798c1c958a0aaaa5591189044566a6e6c888d00500c99d5e2846a9008312f1a4ee1d6d8d6271ce2e2521d658 []
private def s14 : State := ⟨[4162,3104,800,4353,225,31],(readVec13 [0x248122090848222811208882901440a1050425012409103201880c206082a01480a26203021808c025202821408a024a02421208,0x5202841410a0450128053009404882421208902448222110888242821210886803201840c106043011804b005402881420a08502,0xa80]),(selectMasks 0x376fbd03fffdfe3e8700 initialPairs)⟩
private def t14 := readTree 149 0x241000a4080108a006a82000681000680800681000a8080114a0a40020a20042290620010610021142480042440084511200111100211489100089080108a4508004504008452466706644444422228ed2ca940a821014474462f16320ce90cb3952eb8c950b08f34c6b96ec936538160000950000944000942000941000940800924000922000921000920800914000912000911000e9713110132020458181279697046a2543871953684a7c685439436758b7211985892245ccccd11166d55406cc081969964d0e025e0654aac6b2ca1d5849f2a61e32a5092a601111113444432336269356a046205079c14431868127895cba8237b5a67825ab9cab69785ab960444444d1110c8cd898e4dcc25881515e04d0c41a8304a26eb1d64995e2eae69e1289e1ad52258111111626467473222546360897040a8216671b29501c98435ab34798ab5ba3859c43b265b296000000088888950d51cf1f08dae261469ac44030a641ce70a95219ece115e9870e15298e11e958aa78450800450400845444445d4c888d1cd56c98e8409901c16606c85e9660054c9f1920d1da62b3290e25ada6ce32a60222222859154473337158017304034a22854237a06b961a5878195ba6c176b95b9686a48e10888889111112a29b23b2c8a32c3039c0401b90c9528db580dce3a451ca31be2d35264d9ae4d2459500644844a6aa8aec866cea3002d20e046384ab50474048f2c35174d6f1298690f6b43692972022240021294c310888889a19bbac5d9111112c832182d258e5891b839c9652cb5c21a342cd5b2d3c6323c64960d000000444444a86a8c324f989032b4d660300447310e006ac82f52e8a34d26aec872e956d7524222231b33341299d5520c48092840118b2532559d8264138cadd928c3ce1abca44db93e1c80a5046022226666a946532a444030f760d12c423264ce04ea99714cb528f988f4b1950a92d872c242480042522240021292a88902c2e670b032e2c3444489005260e0a58822469156094f738c6a2af0d5377864cf50d7396b544191989b130928922aaae41dc824d5438831ab42ccba9892301dc3c05211205408da1b3b95c90882888acb04e46b0776322a94024e0e0654c96c249920926f16b5902752ec4378b14b8c738d2c0e3bc8a20dd8b0212385304c83c12d99c1ad5ba245cc3ca308192a3810d360e2cb52953600634c16222f26e444886c8e22a94a94a07410d0c4a02ee216996597472f0ae6ad1934792348b936c533021240021220042288900088880108a244002242004222222224444c8ce8ed2a644d2b606f01215022448ceed405953670a868af936c93876b14708ab593800000011112a2a3c65da41ac9b8d51308c85904bc4e022bb1d5c4231ae0b9c5232993a322c90642666c42c42a42cecc877128b157200046cd2b12ae6e560870282ae6d403094e4834af97243bbbb088cc2a1ac8c82d43332180da1299103bc8c63303c64ac1d259455e21aa2dcb9d8d35634c090620010942480042511200109354555218122223429188854ab4333013707669c58152303202a749cb86b4a187591b7c9a6ba9c4a6ba404444448888cccd916485191dc160c11a61cc5484dc1805652f21eae9d658a2b2d1661aad2ca58177751a25552499958878a6664014035b320279a8569606c1a367423b17c418ca4b2b4c3a9569829069e925198e2488c8845569d1a405941608cae8b0594d01311daa6e1e187286e0de669e2cd72e7042480042511200109210222bab96883103332ca7a5019598743b23acca84527b2103644970321606941878614679414d495445108d862255404901018c9a96065169d70eda9e08e25da9c8c6625e99d2e1871778525246885676ab401203533420178a72b607b86a194545ab8961947a92b6b5988160200109482900084a483100084a42480042511200109422222200000064ca650c88802d96731490f4f8482816c350d520c6a5937064f2b18d268eb6a70572e0b4c0000002219221941933a19c88c8d354592881a0c8363c831a1452ba142bb55c0abd9bd592b44b0a6aa4a8e222268846e8f7154ac025208064ca2348d0ec0b26a96f0d91476f30d56458eb27537302aaa918888921119c31abc3bc4d400b2048213a88b94a9d815345cba62a65b1cbd5b445361dd11ce088900084c2b29a20a1c4c99155552aa8ab2580b104391d2d22cd813d25c18cb63e3c58a31e452b4a3965e4ce06ee4ca2aaa89086b50626b602e81008c54f0a68ed60ac6b224f078312d13452d45785371c10d3bb94e64b291103233044513a999809a9a40bdbb6401101b02cd0a5be4c252b35d244adc89d24e510909200109652555611133362434bbb59a87a67501370901285b183c653042a7498cb72ac498649a376ac42928a015554e046910cc4cd6159dd9005d020248ad4c551cec14a50629acdaa6e1dab099ee6b0a2408b887cb92226776421111ba5ba0450331865a89c10c702295b7436a4ba6389541954a761239412124002124444442223072a6ac7132c70eacc08ae10094c522522ad40590768f34e7092b79596ce696a2f43382aaa9888a2219c09ab2c3c00ba0301114298aa49a01c943b55e533c9c54c33db8d4cd3460a642ca68a68a68ccd55256ee124e08183152d14f6ce030a69842ca635304896c44b86317202325555411124443388188a6a6b34a6590137070229581a4b83594c26ab5496a71c38697ba69bc327c4a4105d1dc69554d019999d10cd0051496848c1db2151b018866de0eb22a6ce899e266f12d6240483100084a1240021288900084888888800021a92182a218ab3e4dc325d2c1530a042e0c048da291d3cd1b394dacb3813d4d9b9e4e0a6aa4a822268846889352b602500e06c4ca83298f12926ed4b7912e6d4e3044d4b675171c0ac2913922521b524b08a99b00d183812132a10a1c9da48b5c2d3dcc3b2d3c4c54adb5be480aaaaaa746cc8842232f6e84c4602c80e07052a22ac88d4546ed39716f07356f525715271532810811129d1bc41881993934c882284dbc535e11a3d244a09a90e05b29b00e513a89cab0343ca0828801c4a4830801c4a89111be3bc4464c19a1cd4ac92a142b2b00c031b8a11bcc01842d15610db23ad9534cd2659d260dadbcd415434eb29286a1133202225586868c0344c4af07536218a0ce09251966b58ce9783088b70c656f3410111308ae5b88088e1515a4819c51c1acb22108e45dc1b0d29039a352834962283cd3b04abcb0100b4332222192252110001420658d0a8c6e84f533020c94c14770a4a3672f6744b8ae5894e773423632399984479175134a6333496b5502b80a0211319643559c3c8462b7a7ba684ca75b5271ca849c18599a668d494899910d4d404d1d00489d881a9202d9e686e0d6e44de2dd4d62a526220 []
private def s13 : State := ⟨[4162,3104,800,4353,225,31],(readVec13 [0x24111408904441480a2050828212809204881900c406103041500a40513101810c046012901410a0450125012109044812121088,0x50228094029804a02441210904481224111088444121410908443401900c206083021808c025802a01440a105042811240910484,0x5402901420a08]),(selectMasks 0x376fbd03fffdfe3e8700 initialPairs)⟩
private def t13 := readTree 315 0x211000a1080108a006a8100084aa40001a08001a04001329052001094906200109424800425214400212911200109491220010948646668a4aaa8888222acd0cc74726050212ec26ca768b802814744f3718a4f30d579378d15054e37597501111112a8aaa2221999b2ba809a038c4112a8249b9a302b0d465cbdc8bb5463d945354b1b654b1293336482222450688b4f6accc03260506d9222d44c08a10e9914ea76ae56d0b396f508f58b457381b33309aaaaa999c253dcddb945013200c312b5ad49a853861bc651248d20cc65bc89dba14c609e4f0991e664d04444e8d1121cec88805940c92f24449cd8120292b19e6d62294df1ae26d5d96a08aae6838111237747333846a657016902441581c7730a83a03a9b62c54b425869762b5ab562978e123757773252223333596a9b71112019806441c7b218376090b2752ac486561a9c856ba7a8945b4329e044445d110d11665a24e0880854159e8906108e6c202669ae614de288d92df070e99e1d5240412223416665444117682027909531842662a4b010c639c785ab17ab85a9378c58a335c8e1224400212ccccc4aaaaaa8889077222a670602c8126428c2a609793418a51522f79871564f32f0cf905564eb3c191291330b349d1a23333a809a040993a13354985a48158cc3ad655ac39d13ac8baa545d480110c906444486678b2c722036ae6285210650e60d8e04a334e8d68b4c313978b0974d4a52024945559999d8888ccca265692ab154c048c11921d65aa4940c823286311e6d66c5c9c662d2b1ece11aa8855553666613334463555978012407122845365638040b5b9784a3a179827a98b16b9a27a89211d91549544ccca155525e5110058c1c48e6915640d232417085ee9a12f1a19e68861aaf28a258444436666633355799414875012507822134964a36050969a7b1c82b9a7387a942b185a8c3941222400212a206c30873111099659702a96a8cc0611d0ca8a332990c1640c04ada55f24569e18a459ee0e2d6d1e80828809151144259071733380124645327b87136409067092ac65b8c519b7a2bac3a58734a9214554d85998ccd118ddddd6404900e089d14d9d8e0102a686da560865e1288566f22ad6b26480644701211333627179969a5018383524a0471943b70956c6284ab5921a6587ba625cb493b941247174555516484335b5526b6c6b3a34401830962a7755604392340412b896acb917c8bac87918ca72c9aa81562665a61f28998d444450cd540490120c85d5a45a0c296cece319f2d2948a99f270adea125e601b66a66633389634571114485501202a47250b661c34905339871ab2cbca85998b7ca79c44359812408cccc95326ab48413325302c268910c6038af6250ad322ca8090e005578e6a8e396744d71878546f17515422d520889b9221c441babb511980cb02914c0d40b83b21841d1e2da14b5c8bacd2c35e5d1323cc12c6d6342444948e8f1110cc846802840c26b0ace3004d3640e7972f568352b46b6e8f478b2b313423666a7a95224478446131577833018505142c964a102734602a78b25c931a683b69c9bac83b299a095807090985a4264506a02e8dc150ea15b2661daa19085c18d4649c6cd14ad485f2620424800425214400212911200109489100084a2222223111444333345633856014706195b231284a038402985ac67b7968ab5c6ca4a79b5879b9a0888889460ccd2114d55404d01c5da489558d012cc22c61e69b1205ae69eea4aa2d59e630074818726133477666608801b3525429386286307a900147a95bc46c539b18219ba74a42900444444c98d551a54ccdca4095021a12b04cc4d425d405f1a0a5289a1e6eb1eaceca962e6403445257911333477777a856013605122a9571b83607a042918a56b68b4976385bc2849c499211b4ad52208c99a2bba3bb33110099010ac44d38b31903b02648dc51adad23c4e61dae4a415c4b010c710ac6a44c6f350203248ea8462114b8c4128106d6f0b5286d22f6b47634ceb70c4891223319a4cb0c3991c9411b00c5051aa2a13b481dcb605cc10bd2b0d2db96543bc58e25e2cc095d9aeeeea0889610a9a5da5a41140ce4c431a2e8b2c81605299f1466a2505f1505e25c9848e5852154214212184c000669063a8b57305594093696b242187ba531248a7b846ba17ca880cd22dc44d99c9c5daa8e088910d005080e557161c6a1882d01adf05a615e4f2d0ad8d6126aea5a704248004250a20010948890008491c0c41dbd591199bab8bbc12432300cb0122b5c3d419301ad838d9564a2aca0bc352c8e3de549a1e5106c2ccd690e6668e8288ccaa026a0a4452ec96cc6a1941169432f042af128f03537470e57324000000319319219339912ab34aa5d3ad0880132da34ca4311bd0c5a4121b8d640392c09bdc4a0f73316238b10ced035345372a406a0826e4193034d9700f90f72c628486ad6ea490d346ac42930419423222aa9bc8ccc11121b0c2013a8650b4ac4a15a983c01c18bb2548de4bc659b48d3920d5cd092492491b09b33d2d39bba22a8aaab19c93300da01914c32d1e3b0423d3ac10e5cb0de3d42d0cc595c4a6624d100f0eee62226670c6c26f0028a8a44534e620e60d568170d4e924ca3314d30b8f79264b71c12891130b31999aa3434d5aa200c1853a1219333e1a04adb28d6420bae5440d5c94dc2be564cb05110f082c26888ab2d32b506aa02e60632537123508a41808cae84778562cf4d92af156c54973044c403ab99992bab504c89111b8099248b25c453cb19013802e1c5320acbc2e5c2550b22db5e4c08aef2b305248863328368eac66026c0a45158f38964a086090a374ed2274a3174f96d9074c553013c123889a22aa20c94441112380ab0499add108c42102d820bb5e1d4b42d3e4bd365d1d934e4c04a8a4788444506ceca362a8ab66603012c2f378ad8204a6d0048f470d231496d72e868f753145938004cc4d3aaab321291108a232bbc500ab1a199100160d2a3b4d4bda8c230d5e453c4d93b449d2464f0924cacecc36466a88688883314e660264042d958c96a0752a609251836f50e56b30c8f9314eb375300099d3aa54333308aa1b80a292d119481b58bb583a5b51c5b98cbac464a3c5ca565444010eecd0692622c5448660268a4aaf232e2c0169260d70552a8e84e790c47571934c5105008929495381b8d0a8cc04c63621a190bab3cc44dd21083b1a83192bda28bd0125ac406acce266744354f244468802608aecb16cd45006498043368cb4a330f464c3378f10b918244aaaab4d6668c466c66eaf32f0403280437196a74a07253006d6f23890902d44d8494e34ece9134585893121638530c8a0ac02c1b1a1ac15b34bcc63cca1083b1a855b3a8250ad210e1440cacc28eee8888910666aa03460e2c4472c82f0e6116a92cb56542b308536ad751258f14241880042509200109485100084a224002128c88488d958ccce51554554ae6608806901da2cc95a64c81d1a88661ed32b22855addf29692072f1e68808c28837173335576738101454312295877073065ca0acb6849262a9184bb956649aa3b8e0488888514c444519b10a71d5c32e2a25cc049940c5c0a697122e694d21da6d9608ed6919d0e5827973a1933342381328662224a014505674b7731683202c021c5ba64935ab87895a91ac746bc98322b09ddc88a10858905a155ccc04e41914d6f09e00952cc1e606f1a9051aae27065ce7289a966044e2ead10caaac4acc62326866a40248150e66eed036a64090a8cb35196d2974f752c3378e5579342a92111c45112b2c1abb02180aa0988529145c055c90a33c9d4365bcd4bb1b25bbe3440927112113435538494a3a2246695402560a871611ab205678904c3b5a867725b43ac914738b998c9a14044a4a895c18c64545e016b1b10d0c84da1e155e210841d8d411a68aae4de806d0a203848165552251586222330129096a47c785180523b33bac364129b6a94784a16877ba8a1461d215608c489e5d11ccc06c1958c90c1ca96550c31209c51aa46e8e6e8a2686df226304248004250a200109111111323995a444344626556802950367871144ab950ac9a8362ba57468327bc8bc1b976c78980848a14cda9555644890c050c219d925c95440cacc169a461d2caa2e592d6329d1da220338866347965661a24253017404135228866c9720a75a95718cb31a8475ba6c392b9a8a28200068100048a414800425241880042509200109485100084b99999a92aaaa3b39132c362bc0d544b80b2021189aad38493d02ba44e55b54230dce359c64ce0d94515d4020004244448ec22246e40710ed38a78948d74a04512a2b003487370ce072cf6e94172cf9231037382233342111144422247ac365336b01780a6255311340240938967ab5c98ba5c7679ba8568c2ac99a0cccd989985524904592900654150c9dcc592c2822a0a69d6dad1629e4a4e2c62ce09a2822775816882655446a6777723923019406145a76875b04cb751b8c93a268ac3b93a2691a23b35c9c15556d686accad11088465a0cc999988c049025d259468f191830ec72a0de721ceea6d4a32d61e89ea690424800425084888c655110cce654e5dddead2d4c051822b098a69d00d300944ae1ab066d721a9e16d44eea619e88000021221731488695cb77a49547aa1283508299b4703b1523a64074a6160b2315b468369010920010911111123043072225554596716388694aca73b5515479228091c367b8a0403a86cb701ab562438cba0110518d5cd5cd955646d1e98068090e08811626b183148de45a2854ee51e92d605a0e71e3849dc9ddd844495a4ce644d9d56a220d5004c11900ade455a3032d709d6d29a54728e8a6e1e2cea4b1aa8800000026979ca21333aa77154186c855989b3034a958720b26153c4a14672a0316b4127b979408888884d1d2210d11249e8e0c0681a45558090e1220189864ee9d6e865cec9e6b16de271648483100084a12400212466666a2d8acab08aea2b312d644403480ec6526b92a40940570ce29942d12f578f92748370d6513c2a0a9118a3332555444b1c00a301cba942d1434055d0a35b9caa98d4a39d40a3cd9496460644244b2af2b0ccccc3536668802808ea06544ccf8616856a2f913530634ae4d12b1497713280000000939d4419099b3cc9090a35423cc2cd8195e2c4a018a933dd2b38e1d5d0592d30ce3ca092492492490981998901110088832949312ba9ac440cba4c5525b9912e0c3b34db8b025618ccaa54629d5e32635c8406560cd2c11103066754b7501668c446a0358e8e284d10cc64156040b672e584af283290ad342eb6987383dba99440c199da218c9a9664adcb400d202b394b9c641a825015958d3a34e349d58bc2b4e5d12a4500c888aaaa4a666cc5372c82cd14e802e610a44292ac8780c814d937430e503378e550f72e7694b13808000911110888ba1214b6663cc84231a2d539cb011460cb038b0c2bdd04dd42a201ac59aa3dc45d50092274425611122223531c8a7a77433401390ba56848177230b520297416538bc83cb4986a9c8659659e111118c44454888edddda262805481a0d51d04670ac18c12d61aa4b2d1e29cda30ee964aa405542111164432a8577595a6601630872429511704b82604534b986c7583a9bc7a6932a89901940862a0ccd8a28145591214050ddc490ad6a198d008e415a245e8b2d66a5e2d92f1671e402799193b64222333066669997328437701285b515096696204387038a2b4cbac856cb17a44c173a84ca412666166a538438caa5333341447752b4501c09926276354b079a08738c1a942bb154386cb58c7ba22aba400c4c8884001d1912eeede24c9842695c9218d0acc195cdac55ce92702106a254669c8e16e4891186654733b55455a9172223a4601b3097c82215610329ba04ac349785a758cb464b67a886a981244c4ccd4aa84e74f4aa2ab0d0c6884802e6130582cab013494816978c3306ef437916e4a96e475193400819881103808a2a9998b4a14bd395ab21a919bc0ca42c014d0b5cc352833d1a858c6546068892222666aacae74a8a6d003610c244408e35260ca6870f6c8b530f9772e84b0f52d9520000020a98910a25dab93a2483d31db5290c4305abc923a05050c192ce485a39d89e0cd442cca1044424c8cc70a94ed2ecd3106b32e8aa02b41062524cd1518152a05894e276d68f278e56b883787897482444b44682a5555922868739c333a22236601b5061477488905326950281b69ab31ac72a48bca19c7b37aa81955555e51d1c9a9ddee1698d00680d848ca15e4412582916460ae9ce2a58ad961eb212d2648492492aaaaadbd095c5bb193114cac999a200b2040b99a954a5986324ad38b4165cc514293dca538b66455008c2c0000a4264a448ee72caa8eb3526030ec40f6a948a094764c3366450d35626f0cb035201819881100882cc28d9e2c62bbb14b542123b9891d0b5b3c8d841520ac9a841d4a2d3c8425ca060aa2022084058ce6564b3966d93548310cac256874682521148ae324e056d2aee0a90f7200cbc05338888b15302241113a20489d9dadaa431238920608454e339cc133a9c53c54ab29e4a00000018d554762222388a9444492c52eb06f0202a195253488e4ca770d636a2640c876f090f2c2a8aaa9411dba210912bd39c2221809b033cd4d294281d23c026130dc1ce431265acbd0d9b5ccc04a4aaa284672926732e48a704e6026c042d74eb22566a131495790e8cb4f04972cf50286d572c24922444443111533359233a748a84932220195086527411cb3420a602c589b67a9c67b88ba76ab79cb78a209454918c8889906a665e191005e02d8d4e16ae54a10288851f2959c6e25ecd0d4699e72e404aa2a684c6666844275144d304032e048aad4a65506d612e769122f4d1892f784d837296912403981982a81a4130b9c328d0c82511321ca2c5429b01a90ba5bc90bd8235acdbc000000006a68924266474f5022a8d690cf2a24206a0c8e330c56e8b4268f05356a114572792f2823bba38c1b22aa9111539aab1a4500ab018a2113944bb282b6448d461da5d49cdc150cbde645cc0000000c2f55104626689122428ad50af2c5280620b50512a46482cf5788e7726f6174c336f28259371794e633986e6eea44aa6d44c644aa8968402c0874216e6b44980b0593034f6ced31464d728ed70392b2960408bbd49d2319aaa208a331b9111a59809014d4028ac8b13a042dd4e42b3dcd32be591e559c235a4f0646676eb32022232926b700004a6f8c950cf242062b2a0d30c0b6e487588af163944716859418f38241480062524188006250920018944888846acc544a77703692894aea4466030e0eac296c984a6064125156d92b231592f9517039526e6d483cb222122abbaa232b3539a980b9830919322302bcbac040d4594dc8c5341954a0cd2d45c80aab3030c44466230f5548cee5266026416ca88a31544e12f80e4f6cb1836772a878c939155713043c44008d2bb811114b43b22b419d2809a1a30c9410ddd01bca8030abd464db14621ab3dd2ca564e12a828d4310ccd0ccc4e4eaf1252aa02a06862488d44115210b6c9707598f2476f7242b476f739341225cc0b2aa4333331214549111a00d28289be5b3382d14485a65241d8c4bd3659a3cd0b91accc0a1dddd0461964aa4a52de2d8aa8cc95180540cd0489e45ea00d0295ac71da2f25654da0b21a552b2e8012222586700000c3c3811134519a987b6b2004a421714463798295835326a03561c978a19999906911cce5ce6330a0d094de255c04c2d46a09a6b0122a4c3111d8a8e6056c95adc852de316e80 []
private def s12 : State := ⟨[4162,3104,800,4353,225,31],(readVec13 [0x22811208882901440a1050425012409103201880c206082a01480a26203021808c025202821408a024a024212089024242111084,0x50128053009404882421208902448222110888242821210886803201840c106043011804b005402881420a085022481220908482,0xa805202841410a04]),(selectMasks 0x376fbd03fffdfe3e8700 initialPairs)⟩
private def t12 := readTree 280 0x1003520800425504000d02000d02001194831000829002c28802c2900090a428800424801624401624800485224400222400b22200b224002428a0402c4a284002128a8002c4a46020162511111128ccccd66089cd5d805482486ad20d2b0c09418d95e46e2b245adea1e462da2f1d958aa683008012c00012a0001288001284001282001281001248001244001241001228001224001222001d2d535402460a8226f4e8d20b0c4130af3448cc85026ea50ac6f70e46a8e4160000950000944000942000941000940800924000922000920800914000912000911000e1333333013404226a93175809267051846275987156492a91586958a6747404444444cc8cd899c9615ca4c255011da0705cda281c0ca6d692324a9a2cd550a69aa6dd4930e6011111115555543273778933309720464815135470c7b803bac93826236ba59248ca26b9a765a9804444445111114c9cddf208b0208c259606c4915e81d829328e2e499ce5b2d6a6962f0931d9266022200b128444444488888911662956166d101a00cdde898548502a4114726cda29d5af0e21a4ee961eae5f0a7833332135555216172b5b308067a9a120743b5898b8a43176ab926097424936116504249c9011220a22144c3411119aa8aad4a55a00b983192c5a2c513861d010d5b4c3e53a0ab5cb45ae1b8cddb4d108864888aa64aa6464eb08802d410f2c35298a9016ec06462f356b646af34cc305562f251200910058948c4ccde666499de9145556222231110c05902c8a1e4d661d02b0c0f288559ec558ef12dc5a8a9b262e6298519396b27b3253481664544788018a05a23c2796b458064043291576817a9b384c53bc192acb9814c044444666ab2f00000021e490e61959cae853042516a500e15daf08da15c94e24ed89e806a60485100084a224002129122001093333324111122244487449b8abb0160557201a341b20694c32978b5c6ab675a89ca3c496c7a88299e0888884444454d5cd065d5650ee99e803148456619ca4515ce2c1aa190d51880e1029dac240222221111115454471207590bca678309a2115968729135640ba754706a383b4285a4683901c8855e4e651dd1ae4cd6209580ad8169061c08e61d6f28071924c6e93228d6f04d184a1d6b2581c1220222793327311011188a94698403506b41321b85394157290caba5c68786709763a5a5b980d948888891e45e294c60cd15e019e416106c81688dd40728d8dec52565a310eea9ac625932ca600a200b129249255155559298244733212222bb7a333401340966c50529b43a074b2a29158c61a87c9b78c3a8a617b6c9a61222220a2aa891119c19acbd34809902bb1324a1ae14d8504598c3b4d0bdd62cb418d3a4342e4b06642666a4aa424cb8721174ec82812878af2f5123440c716a624b6cf008c0249750808c889999453cc1aaa88893ba4033a01a292b00a98c383c60cda452931d4dcdbb1554b15c255cc08ee2ed1230c448d178aaab32d00240746640eaf94ad38409230c69578ca2931578c256e91753302a2444636638a5363334112456029504a711784361940a8065362b7982859b1c9b85772a3ba7961dd510e220cc8621c551804ac19508ea41221cd02e52c85aa71464959f2988564da8e2011111c44ac8320000076b9789a225428576390151046c7252cb3b20a1a946877a3b89394ab66379c122222241114445631a467257667301ab08539790211246805c26a738cb9c8b5a768c33a759c94c9a20618888d25a9c0460d1804e55d50c8272288581ec8925ad4e9c6b19ee90616d0f1d2207196228347888011134901a454536202b1821607ac3679a53bc7ba542c79886b79b388111110115bd5358888808944c3531a2bb524a1809a90e152b2d2154bc31844be5de00c33c1a581dccf022222c6e6b2688e2b126440c404eb2973942916124a03146c4ecf4b06c2e86d0b568f918241880042509200109485100084a224002126442444d71066688aaa2aab9254e4802680d4eb124b14780c874436ed3194f442b72d370788e336ed74822b2aaba088a2219b5c59bbad00a90493158d2d8ba18456241e34add1c4d3b4a0b9545b1e4bcb0949515a184cddd9998eec951440902668c421d59acf1dc21b210aa454e8a5231e4455321ee8e580000043523239333078964596aab112147035046a948239a786138b065272158797b88a11120010900000111143431323b0728965234aa8672c9031550a9155647ab98c4328967b74c168c08b694119110d844cd84ce221004814d5c881a50c60c2a611d905668a1d65a8a6a29d1a29e1852e4449106a92a688882cd64e3260d2a116e34a0490c82619442b2f457876e592d14276d94e3913408bb1914a4b33050892380a4ab2c51de00b10b0383944d5992a1c4aa35591e45bb9ac409279b11113565aa7555545141418203202796b03a1539607ab91cb1278494c86274a8b5438a686c9a1dc5dd5508a1a221851940480cd50c81ede145809660618ed2a58692de4a9af1d2a5620111117458a000001b579234c925a26893410388730c067105b2a9578b465462b9a6a78a080888662304044491dcc0d50e2c2dda565084561d698590c0a6e89e0ce98250ee99b1e3042880042480162480046512200111200591200119111111133575796759997503a0226489b319310a48061457892a687426b9aa3c56ca448b90114955544510cdddde1404d8219089d055c690c2e564e0ad5aaea25ce06c9a6925b21833717983a956616275543013407256258a7687a50c361928b74ab691434b98ba122cb8a12482a002c29002c28802cca484a002c49002c48802cca4450016444016451408058933333334522221441555444c46660291087162342345085ab035178bc9a96ca788b9ac6a9c7b578aa0044444464ce59ddce208888815d010d94a84a5e8221e4056e6291b114ae8d51dae70d8a8da4822200b124666666482222444888e8872c02ea12d0aa268325406900494d0f2d34b6f04f758f74d913972c122222212aaaa9111ca8c2a4c3400b9834990da2aa1385d38151d8cb43cb0d5c45363c4d1db564d02480162440164555554904444c891129da222e25e805cc258ca014460a50117150f16da71a9e1ea24c99eeb1289a7012200b1280000088488858c520a70940dde21a55e52ae84dd4089da2d5420904deb1a67101246f0cd29a462da8011100000072436c0b12bb9775674a843236915027955710b489a19a1836a8922476a380b901241555261666222336876555498a840183043129056652b403ca2a18cb976ba7c94a4c58379ab7299e0688d15554cd1191265a44a1805e0090cde005164e011716ddb28a264a999ecaae459ca9640100221222171622999986b3456a0a4853902297036372815406a79ba851574041898c78c029002c28802c88aaaaaab9111bb2223a39bac5a34208b501184cdd0812b963a8d205a3194e45b4c61e45318c59a33d0c53014401625249249222223a28b09999412aaaa94d2300c18338bcd228a1902c5ca593c4b565b42b50e1cd43dc961dcd0000000086487065697722c30f5346a42416812d6d14166832ae512e84b0286eb50ae714088888891981112b359cbc5a3d251c2b0210b189204ce0b43ad4bc1da94bd005d42b31ac708888828aaa24446706b2e8d202640ae2c4c086a853415894790ed36f36b2d0634f70d0b7202aaaad08d221ca20a4ac4b3d00b984193134aa0ca301b82542a5cdc3d4c3953398de115b4808d178aaab32d08ee2ed1230c440240746a64138eb52d8e08e2d0695782913578c436e9156b28129111c2099aa188cad2a93180bb04324a56108a9b839814ad5c1325c52a43dd4cd91b4d4800000026642228828b20f056354c68d5386b0c408602d52f816a54e92f04832e4a5670af0b72818a2298910998b1554443ca9933023484d8abb825141cb031c28d9256354394a51c3e5a8ae5cb02222222c7334aee6e4b9117684700ce088744a0c2ec3215970254c72f09865928b4f0476b72b302492448888286ccca66b646662691509244032a10ca4f486d468416c062b0f953790334f0f353836e556d4008088901103834c5e0b30b9a49d5b2429b8c12b8d31c9283924d5cd5c282da3a038c134608222a8ec4884d4ed5232aa66027008c4a50034f28a6136f34636cd350ea68e450d6f4b97203088a31199332c1caca22bd31c00c38228d1480c9a35402db5131dbcc564a4159bae4d92654a0442444534b48c862ccd1348866026a0b0eed604d38b2894652e4316d03974772950f6790b528088088899dcdc1981918bd428103238535349292899a4d222b0bd88364963c1bdc2ab95c0564cc06626666e4935444444468c2e2e0b6809032cc065953954d04af0269724eb78d6ea2b72f12d282418800614801614401614800685214400312400b12200b124003428044444ccd22caa808cccc5f162a9c30a9ad91604cc6e8269c8031ae107159e6255d208a5215dee6784844346777165a773694895015204312294774690aa80ab1c835c532989ab61c3857ba68e048802c4932904d551bc880000911108aa4c561c32ca3c105118a04ac0bd349de2b05a338e39aa5c8b5cb05228711106720ccc088890e6444036eb4a2f708d08604c06417430b32b48ecd524338af74472c05100589122222459bb80000002b57c891111544671a6a94337200bb2148165c58a92c8507a45b3973c84a39a009545565eacdc8ccd8d5595a488911664050121c58a54ea2c0a42d0a6c629de0f1aa2854d9ed331ea805410002252415001614801614401665212800b12200b229222800b22400b22200b328a0402c49a1199b21333088a222ab2aad1998140854ba89ab18a0523c81e15b4bc2cc2de541538dbce5c2565d0068222468eae666888ab4aa030c0e524c22ae68e090166b0d53784ae2c5137147959084772011200591100591677722555555444a338a537810164082921425574360c0953b1c98ab286338ba4696a17b89c96088802c48000001109110b20ab933339c2bc9e253d0a1c831033cdcd3120929e4345282e1c5ba5e2c0b8c4d048c8884b2aa244466aaaaeef08cc02c614625128aae4c167205722d8915569193714c26f136f9538091005899849751111624533777349899333440126065a2c19719a3075403465cb72b8c7986ba3242cb85ba5a01256863414b42287974c4365666a775b317202410a9644627537b83015b9ac898c0a5b1a78ca09bc29a021d555561aa5954c84444cd0805901d24cb2055468de480e8d2e191ea2f0a71e1b26cae9e402233333344577388128812590674029615b427384b079a3a8196c5b125ab86ab2a69193890029002c28802c8a4914447b85c723935777761116865a33013208564ac47b176309504b12a9534a8298abc635bc92a698a415621a52959a41a581544e8d15006dc94848c221a9582e2d0d0729e668f1e12f19e4852cdf2500a200b129249d45ddd22209114cd0488aae56ccd1004d81964af1ca290e01500a8ac719cd9f171aa4ee96c672632807b62aaa91475a334268b22680351016845c7b3ab1207a0948639239b558972445697821490226c8cd8d1d2199da2c44a14c05501e4c946a58c5e02141a12c5cb2971a6cdda8a9260a6a4048a2a1246888452320a964448034f0a70c76eb32a84c158038d0f4f4a64942f676390cc77202a0888cc54880003249ac3123db951d2088421d182cc2338290acc13233ac3d8400951561dc62229e684cac8cce5009819c490cc145c80deb216ea51587256c4ae5051b26ef224827803126213b0c5171802a93504644a733b87958762150374a263b4711562c698004444458ece60000002d6aa6094d1aa1dd649f044116e92914208da683205ace608d8b26d49e58492639363595b95692252555377123344260124074168935b773b0a40a596ac8b32b8ac618c7418ac2ca7a4122223aa93444aaaab8a0999a00c98390b15b22a8c1839d2d35c4a4a5d610c3cd4b15e614480cf1071328cae2428e403480c62a6450eb032e1932f48ca4846d0a36ceb5276710023a21a10aab313911924554a1a80ab01309bcda1642d034bb9d0adc125cc1dac48b1cda464ca088808885e65304404449a211c11592281e64d4c84566171cc98c82e91dae063181d92acee5e50665641779444461335501530621782a764267309b4b48a95b532398a8251a9ca7821094005893636661738555225558644230134047192a9657684b5705b187c6a923a9bcba8291a34b990111114999d555448cd005cc0c85a0a1916c58c2a5255d2a1d0a61461e66d88ea2004905400585200585100599232222531811554333ac58892999776ca6b70164058147281957a03c0239b7c8686cba2657b4a4b6a3ca39ac029002c28802c8a4666b671c744b53077970a4a6c5b8901b52423120677a40833ba69cab189657c4189a8c9653a329c2cccc956088a5599cc45d4d24064110c61880d94496ea80869164d1ae1a6de29f26dca2300a200b124aaaaa6352c668852232b4cf9044e7002e8152c658a22a78409010cf91730f4af674c52d168f6953c224451576712224366666c8a4438845b0143053a12b567c248087026c5a97958b36a9b41b7a9cc299e08888886155d10d1125e64c05d4160598e892c95c120cc6529e2269ac8d5e6459daa220 []
private def s11 : State := ⟨[3104,800,4353,225,31],(readVec13 [0xa40510285880c206043011804c015202881410a04501280528092048424112049014242111084841414209104482140c2051024,0x3081820c086023009600a805102841410a04490244121090445022411108842901440a1050425012409104841900c40610304150,0x2a01480a105042811404a014c02501220908482240912088844222090a08484222108d00640]),(selectMasks 0x376ffd03fffdfe7f8700 initialPairs)⟩
private def t11 := readTree 4 0x81400281200081100a32805803 []
private def s10 : State := ⟨[4130,3104,800,4353,225,31],(readVec13 [0x24111408904442210a40510284141094049024412106403101840c105402901440a16203081810c046012901440a085022809280,0x50128053009404882421208902448222110888242821210888423401900c206083021808c025802a01440a105042811240910484,0xa805202841410a04]),(selectMasks 0x376ffc03fffdfe3f0700 initialPairs)⟩
private def t10 := readTree 924 0x49000009540800540400045610000510000d04000e01000501000d1000031482a00002880002900002840002900082880118a4250000244000248000242000248004244008c52228000222000224000221000224002222004629142001141000114540000252460800460400045212000210800114000912000911000910800990000395200003200013080015020003020013010013008014a00002a0001288001482000282001281001428000422000f308a00048900048880048840050984000982000981000980800980400960000950000944000942000941000940800924000922000921000920800f9401202330869147405395653178246486179251692587475a968a786e08840044980800980400960000950000944000942000941000940800924000922000921000920800914000912000911000f94a350120231096a1484a23760854c6387251985763457ab96b57694839740c02005280000a80004a20005208000a08004a040050a00010880010900010840008a0004890004888004884007ca5b9a809011884b5b1c22953c04aabc609a320b1c3928abd4b1a4a5b5243b0940000540002510002904000504002502002850000844000848000842000450002448002444002442003c4cccccc04d00886d4c9a9e4141a269e9066095a56051e92059c9655ea1911e0444444365866222258a956c8550142033179456c2ab02a0851679bab8ca9765579813cb9b1a87327a00888888a95a6844455555525ef00dc424cc98b2a05430559011a26deb3269e12da9e27122cd19d06a8048c10008c0800089999999a1088a22211111300b382cc189a082295213403d5cc32e4b52dbe454e5ac3b3e5d2bd4c04900024880024840024820024500024480024440024420030511110d55554048094c41d916681dae70a0dda462ac5a62cde921ecd86898d15f842800042200042400042100022800122400122200122100182444244a8e34024610c8cb654eb140093182e7368ca624d12e8902b2c6f2e6a6fc1108000944880042522840021292460800424ccccc4d4955451110888805d00e192cd54e50a0288246b262d9e245daaf09eada465a9d61b258221001122aaa482cc6c42223260530088ee6cad4a2d403418536690f506a96d518f264b3670837181108008955555264488876664b0130342109658786032ab891789ab6229a7143cc1ab97a5c72548c08840044a09111243c4c222208810983b2b5d1414238520c84bd5b1ac1acbdb562cc60d50b2c99c6044424447035288a8666eaa602a80e8cc564b54812700314f72ad03344ed78b2e7122d914f072c11110912aa8a9999a2224c280a18333b9512ac9da01a040c4bd35e5d344aa8d93a48c5d3b1e4b04444424aaa8a666729488a802e608c4d3848b67520741913962cf428eb316d4f17922cf10752c08888889111112aaba3b49248329821bb438a90cad05b851c6325cd5245ace4a3c5d4db1c1d14c089100089080108a2aaaa923331b22225499c9b1c0d400ab8590bc29b4322d825061bdc894664d093dc11e35cbd454e1265302222222888884c65071248ec0f0608b4e38288d6c1350c07592ea56a6557138d2eb645158a773009080009428800425222400212922440021292284002130f54b083622e4708888c2cd2e03460e4c414c2f91280a94c6f16b52524636d0a86b96d3784a6b933c44342921091999a22238d80b182943e045951ca0421a8d2bcb5e134ad3a0d5bb4b0d5ba95490eece46a6668888aaab302a02c81064274ea728c100a8e5172358ced513658b58f38344c4f7284434292088911922254d500b18293b90c50a1584c2281d34abde631bc2cdc9a5634db1ac24902c3426a4444894aaaf16222204c8066d2403642a986eb218c6f31568f317516b4ed490f2d14b30152d3888888c9a33342cd911102a183a3c30d58961300354ace43d9a49a2c53d95b461caa438e4d15314268444466a8896c8222204ca0670f594442260f0920b2f70d5930ad578e8b972ccf2a269302a8bab24b331111224c3b1888c2180b9049a9e02b30d91c8125d4c5e3b1c0a563add42645bad651650084444514c954c910c965322ded561a42adc0098656f116a1205cd8a831288d1ee70d8724a4d9df2e785a454771211a25337175601380a243b204715496083b6a8c4b9292a168575ca4639c89b8e13c49b3b343d45ac333190888aaa9200aa01190b84b30b529d61023c564d99aa54c414de3c55ca3a5e510ccc6a22226864af530d2ea02480a648e20d432c6a14b684eb1537726cf108556d52f11792021440021420042288900088880108a448800448400845228400228200422908888b9199b3babd4591111032a011cbc0918d39840960355ce22c2432d5ce65c34aa3b25ca4bcd0666668222350ca888cf1202ca0644482723940e860b38d0f6530af56d94d18f2b6b528f692421111134444323372779350472016164c1a4537080728c96a5ba23859b68925b6aca89b56b920a20004a10004a08004a040049200049100049080049040048a0004890004888006ca3b0980901292183c51ca02c349bc60b2a0b2db91c20b4abc1c0b52b7110d0468eee666a888832e02ca086426118ee694128d054a32d794d7224b0b378ecb15254f2408888b1199b3332c49111103aa0118d4c0919b50409303dc4e22d6422bcd5a4dbd2e43da1b4a0ad154844424c8e66632eaaaa02c612856654e4b08a007154c8336f03192f4d699632aed07379300088a8222224c34c335c23b4a80c1929198c8a24a055e50394b3e2dc346593ad3b2c511cb8ad64d0e42eec0431046cc898ccd2f6f0780268a465214ed0f6d812c80251394b7034b66f29974a762a9491402444800425455190520888d99a29dddd5daec04c8190dca5691e0ac01a6c4daf262b0522694ee8549e0e9671e78555621111366246a5855440194023277b05115864052ba36b879c4983ab643a87a97b827900888550d544450f2cca00b152419e8e184244ad4a8564a6951820def0de8219122c9931dcd2500a10001283100084a42480042524288004252224002129224400212aaaaaa4cc6c8890e706d99999302202a8044294b8c20927994c06f036534c6514f73136f47152f684f74c088888894ccd2b3bb911112a025185b1c300948b9482bcd655a2c1b12345a9abc5c9d2a345c3cc022222224444c6d07046cac6f20b0806d0f802c434d217054b27788f486f0b7384b8f56b2e894f34088888891d9224b2d111115481b83aa40230910da3e4e0461d4c2b59de54b2c44a9d35233c32cc08925999886e0888911571559de24050c254d4a996ddca418120c626adb22865145d32a206f0e8e9e787525555818837344644101630723295b5487430b04882a615792b146a169ca8ca96a898c08988888e85cd0ce5144dcd4a55540590161ae008eb1cd6c0d711ac4a25e926059ec729e59e6ea12a8040000064884664ce698d82a0ceec66294f450a330188006e36e62c492b156ed17388a572d0d536b36544290aa992210993199c5db34230514d000c29a449b2d43a13cd00ae32b98a8925bcb0bbcdc80911200109489100084a000002222548547148320771356a4871690227b801271b85b439ac3458a69b0392935ba66ca960ccdcd55611888965a004900d884528e142cf24942e3269d1a118669ed669d9e629ee2022622011145b6a0594560138344327b1241a6075b708c57943696abc52817ac965898b8c04444550d50d0dd4dcda609c28ea400484d62a06dd6150a9ae5d0ede581589065099b2e30444445551333821534969601a807327980435bc34058a2b91c76a1a62b947a5265189627901112514554ce499c5d1a5a0048c11c8e2c11d51ce814a245962eb29c8661ac6b165ab2d6a40400000864a64864e2aaa933216ef6c2b6f470c3180ab208e34e32e764d588858750d64c779324090954420b8a2c34aa9c333aad50a2200b98311195d0add42a02e01c1363cdcb438dd161cc33ca564ca092491a3d398889999a112cd493bb91100a302ac318bc8bb9904065e242dcb55ca52e540e325e54a12b5cf0aaa2b0f32f0688ccc2202680a464d72ad23500c08b0e65735894eb64272e91634c49114091110aa28888b4cba15c33385c9d23a980b14a828b011454c3239a5d4141add633d41cbe24a0702aa6ccc666e8cecd030a88028050a47374acd006938c0502f4a92358f6ae35658e855739280bb2aaa11249aaab3ccb3411009903421d205aacc9302c90e53b45c0d39b89cd22438d9b5c4a110a6222646884d7050af2a4a028e04c68c2116314721094b2556f8ce494ca6f914ad36ea73282aa9c08999a208cbb3ade2128092034b149da88ba9d00243c1535e4a16542d3a43152d9b49ca090a20010944480042524488004259a45888a0d5551128ea931a00641cccb2d5a8941521d9020f1c656c658ee9e0866f12862ecb26055155879974833666a1014302242659569ba8060378742a9cb7b1564149738ac1b2388a044444ce4d9916d0da084211419895ee064c498282ea9612e5c9688e5d30f1d231d09da30111113233575883533260654017249781331a50808b6ba72c49479562ab2ac698694898c0444448889110dddaade055dc19241570d8a06c8691c2c1f2618d6ae695a1ce26b08d2a570a50787626644425666331b355840154027323707661945065c12a59b8c894ab7b891a31b87a299408cd04451229a15ccc88d6e540a1815d05d00dc4a92c0e86ca615b1e59729e2c968e1a7272a50490940000920000908001949114000112000110800191151111736664443333323180264095a24a133986b00469b71529a859768c7ac84bba2857857980890000884000891111110c3352d08888a81d3023a249010c1e3438ac38cdac31bd4d9a4add559acb3b24604420002631b27319e20d895554911d8114418ca129f15d062402ac99ceac64d51f2da68886a0e44ca48120222267434691076729a104a865b35b3277224a11b47690358b0948a383c674c508a5990049000048400088434c0b999938088bcd1111b00992a2a265d408cb1900162dc33d3d1acb4b25c3bd4c2b23e4a02420002518dc4ac2bc2c18aaabcb332218090119a120362b4cbb1b8252b8d94c2d5b0dc254c538de4e54b030a30cce94ec52aa48026064a864116b552ecace122496718258a936d02f9496d3082434449266688822264a555493023014711507422aa058b8c1943c7ab67953aca39b8b789cb69605984d11561161a18dc05c095088c269b0ead0214c861e69ace051e45eda9ade56e1041880041840084509200109100211485100085080108a2240022220042291220011210021145080045040084521111111322233339485355790264085712152b436800ac3c9468a7b948ba76c587ac9b6629b5ac9c0b00004a20004a10004a080049200049100049080049040048a0004890004888006c999999809a029113018ad3cc042d4cd23c2b10cc3513dbc0acb25338a23a04444244ec28888666cb2ccc036806a6a4e4d40918680ce2b35162d730af543164f2b0f533472c11111091bc9d99a222d550c00aa03c356495481a2d32180bcb645ac5b98b2e5abe4c610cb5c4b022222224444cc6aab3952c6e0f0a04c8ea632434c160b64938e715770f49386d51278708a84d300888888911131b39b94b194aa021b8133c0a8912cb5003d5e54a5ac1a1c355ce5ce1a42d242de4d0912200109450800424888888961e9554d111a1d50064c158c6c0968a15241d30e05ade699e606af124719ce9edb2a582212222518555433388501340564772028a85930c3b41ba2796196a8ba87963419b6a58c044444448c89951ec888c0d501d91e2e8488654201e51aa0ed64ed6619a5eea314d2a1a309268993555544422685110124036321409551847052bb7a6839c9ac8367b6c17a2ba37c8e1222400212222224444666aaa49044a8c290a0d2610eed40244226a18a72f08d93569314d96e7570929374f8b3c292aa9bbb999a2139c2c2c810a04308b202d3c39c81a4dca953409434d5ad31598dba59c48044444286a22286f72650cb72192146e820824ea4c21572b88ad0752a774cf08516cd390e7128222400222200422ef4ce6aac46694c71110e2224ce02521169962f0a206f0b060d7394486f4858d372d968a542b34b3c2a8aaa13322219b4228aba80c182b913d02a30b21821ccd6313c590c5cd638cbd5c45dcd48090a20010944480042524488004249918c9d048889d1c5dddad98061428e54c19e9b0aa01a0a5f06d14c516e4ea10632de5314e6a604555542116443313675013902622780561554a0b3992a176484b78a668ba73a38994b8a044444c8cd5d624d4cc98195009c91ae04cc6942026b225cad291e158af06e56b1a51e63044144222586533658141016308a2772a48213a0903958697bca91a54687b538c49bbc78c012eecc444cccd0244c95488805229659cb2ac4558c81c15d2e6a31a6099521d2e71a1d24d6505553881333441885255ba62301640276294358857360043a7219bc6167a9b81ab97ac9429794199945e555611c54a8a2890cc04d00988e9a1ae61d50020d0a9c6e72d069e3244f2d9f26d6650484900084a42880042522240021291220010945080042444444448d661110ccc8ccc09501d9d8684ca1258011e66e9f161a1d48eeb0b2616a116aada502222222133344453651501340856762c2519340043b59c6b78a158b69ba8793719a89a8c04444445c96199888888c0d811d51c2e04884a1a581e9ce6d520e926154e2ae6d8e669630111111122545432469b4070a3a96830151b27297b728354096a884065a9b4359c28a68c8e144555548918c6098889528244c191decdd48a01b20b022a5950dd26ac62606d90ea6ded240111111122935737352385477027b034696c91321ba7007aa9bc845643589c6a284556284a6940d1d544518ccd99859e5cc94804e00914a63158641a9cc8151eb2e25215a9c5d2e6a8c60ae6504244437373758b5b34245681025a049611794b820accb80a34218653756b9a12597136a93c94248889105de9595119ca0a0e5641060158c5acc911c1e2497268d706da2c968eb25e04c6ae2ae60485100084a12221baaab399199a4088a40162834b0c38218dd28c9b2ce211bd413c355e4a549dd3c4b44a022ad0c8ceeea426648026804ae654c02f172870e88c51374aa6352c253130d574b08222400212888f0b0cc2f026a602404ca864694916ce132c10e334b66306f344aa34f5738b000aa8b431b1ba80a021a9a1110c29d4bc03048ab3a19533c4dacd33ddc4ba141000340800340400265241480041440084520c40020c200422909200109100211485100085080108a448800448400845228400228200422919999d99111110888c2a2ad43a03a0818c91a11d8a84ab03c54ab5a655c3a4b2a4bb455bb5c563165000e6eea3044442222710a04b49210c4e570320f038e6b8c930946d2b79579286caaf66c93200888888931b239ba11115b9b1033c81a54289313815054da2c1e31abdcc56549c5aa23462bac64d08d999984d5554cccdd266089c099020c4a58954da024305d3226ead269c631216e9eadc90456e60425155427174444222201560343a6c572459020a1893ba6c71689b35a978cba1b86938a12304002302004226666666aaaaa44448888802840a4c2e6ab4568080f92e350d7712c2f950e356d395730d5124292a29c1088c23c111100ab849a335a89460594824bd1b65ba5434a9c3cd22d09b19645084a2aa84e2e8888444402b00e874d8ae48a0c5603193566d42cf270b122774d94d12714088888891111131b39abdbc11a2843b05b5450910cb60386651dc2a4a9e3a5cd1aa4dbcc1aa524acf02222222444444a6ac6cd486550e0eca08b2f024434ac0c12734f891726c917597586f09316789733c2777341a1111222985a86887b33954035207196078138276ac0395abc4698a6c4b545c82a3954b6421a2111110d84844ce5d5985e09006d41cc96011c510f1b00a61a9ef15e849a2596de8ee24aa4e484488004484008444444488888a0e54d5124c8515a81a5c0615804897246d701e12cea710e5a1eaeeb0d91e11eadee2784444436121133976561782401950632580471443b6c029b687ac57a12689ab872359abac39212144002129128aa93c3bc9111224b30b32c555c9809a0391b52b3d61382a009cbc55e4e18b5ac2da6434dc0a5564d2022222444444c6ce6e6ca46940ace0634f0824480d12e19472b690a72d15792a2936b4909172819999b20888aaaa224354b9809283a91461889a283203143cd5e55b4bc614ba55b4dc3652490444022222000aec6e0a6aaec59268d4b71472422a211324ea774c904e9816c856f8ce917500b3011100888880032c2184c1aba32c9a352dbd1c100b900cc96322c3d5ba9dd324322dc141603e0cc085100085080108a448800448400845228400228200422923040023020042244444caccc28888aaaa03080486e050c528ae0b47562f1383396750f903526f62d786ed1c1111298888aaaa19980b20192bb890d52984982534c5e3c4e53b25db144d245bc21c3112ad0644430ac266605480a8e6e544e716126032b788cecb2375190c38af5224d890c19999a0888aac2a2243b200b282191389a0ca820535c4be115d3c34e594b3c2d4e1d52cc7090304666268288c2d6b340b0c128e4e118648d60d3722b4e58c2729144b47362b1744f51c11109551b41aaaa222438c80a2832994814d5ab202589e44bb5535b8c499c50bc95de39b480a2224accccca6a888f15302026804a64e034c28ac095506f3659271654eb152f67296e4d924434cc9111111a39a525a908880a18433ce04d10abc05cb9a3452cd21dbb429d42b5e20aab94a0444022222000a8ee610c708ea926b34570c7440312037250ae8d956e8774ad08e580ac8f5183302484900084a42880042428a2aa90444cce611809ae65db1110054d48c9c6a45d8d01303268ae15ae1969ca6706de1b1e16ee12903313362664527776686111750157024328b366109a70aa275948b3b94c591ba54a84b59c29940ccc4d989951c9de19986655c055c0d0ca00d9a5a71e80a862d65049d612ea46d20ae9170a65071114969523268555666b185a857012304742a0169b62a7c03648c9a75317c6982ab5589ab3b349c121440021200000a86a22286ccb86c44ea91255349762500ca5832f20e8b4c716a69714ec6e0ac64f1502930199b088a29333a23c4b280928419c9509a0c85b30493c522dae4239a4093955ae4d3440626d034a8ccd30c8eeb00240480684f6738ec14d7502e8a592314a876336b472b6cb101bb330228999a2c2a8ccb552e42a009c123915034cd3185860a5bb54e12e0ba5cac1e538c5bda54e0909200109100211428800428400845122001121002112222222411133344444c653496b0137098551241203a940aa6cb97587a68cb9569b58c7a713687a9e0ccc8ccd0445c909121dd26405d825a1544dc4ea412409e295b2cca96d2322b0add86d60924866666811154873833137265801590743220631269b850ca94752b978ba4c5836ba4c1a9ba7940000018c94444ca260d61d11cca6592468ee9d08199184a6430dd2d689c8ea2d7294322616c5c727042880042840084408a092584cce5a00659a155110068de08955099158d02c1e606d6985ae721ea62ac5f0ab30de60444611153626373278560159024452a1431b0b660879a25bc927ba3857c8394918a688120c400212909200109490a200109491220010948a10008491111112c3d2a9aa222088bc200e1832b0c90d13aa50201c635cd3c3de4b1d21cadc49b8c5b544d04444444a8eaa6a90e8c88803060cac2324938b50140696d4f3090ed72e72b74f03726c752011111112ba2a9aba42232200c1822b08c924e2d405033c0dc9d1a5b53cc39cd5ac3b5b1ac802222222a4924aa48cf294c6137004af0ec35226b60c104e6c94b28546c9138c75686f064b24088888899c9ac2bb31111524023283993150918ca83b4c25365bcacb9a455a5c1e4a455d2bca02222222a65264a64c4667160f4c07288f627230b40c0864b1356a4e96d1250cf7550ea8b3241111100888002bb18dbe345b2dc8acd201a1b108a38494d5ab1d423d39458622c5335ab9c4384c0444440222000a8d878c48b086f22f3496706a42258135214a8f6d06c874b6f02e04cf70b50c930230a21ccc999d3ab0b9a2222d480ba8313144a1ca59e0600d2b43de2bd09345d5cbc12c0995c4c06eaaa42224844cd902995156acce666028c106e540b83524c60d6f138a94b1268f9237099692f56554418baa90bc11123362666554d3ab3199809b02c21502e6549318360a5abcc238c4add0cdd43c1da594d10920000000449b52c74155258c8aa142362a31b17a6054039a4c372816c5b4168a98697b27c29588799e04444488ccd99c892861da19009cc14d1562448a6cdc19245aa312e25e9d71a6a12e5d6ae40499a5b682aba717771962544b01203c453206976c9804c5b1c763217a4a18326a9b4585b89224444609111554e161ee944d409500d0d9ac0609e10654a28e6f1a8c9e6e5d8b22af1da6a404849000848000000222cdb96210aaae454510a1b151cd8bd302a01cd2418be15acc3940b62dc34bd963420bccf08222244888ccc6c56f0e2c6c04920726ab4e24510820cb2e79751674d2e50b596e990b712008888912222b1c3d544c4a99b01228409ba490d130229d62c4dd3b2b4bd645bc65b4993de49083100083080108a1240021220042290a20010a100211233333321112222846565515378948ca016408255c351372a90a09876a4b5a48bc6974698bc7a917b7baa8088888044400151d8c6e596195e45f2900d0e0846681ca6b159d0e2ed14ea19d5ca2c1b16e102602222201110006547438674574391a9a0b3c35211c806290467b85ac7546ba83643a5b788270898118baa90bc11213362666554d3ab319809b03c21502e6549318360a5abcc238c4add0c1da2cdd4594d004440222000ca8d6aeca8c462914a04f262462ae04732c8af5176ad5308ec9157302f21182424800425214400212666266644cef7684a2444e6888038814d0b2064570e9374394aed30b062d5936990ecb2d750f3000000121193b311130344a54d318a88c012381c4aa9321bc0938459a30dd3aa3d429c40e222c44a8eef06970cac02ea12486460364350ef495136a6d72c748b0b928c578d591020888912223349914bdb8b1b013403a1aad58915420832c39e5d4e1dcd31be5424ae32c3c809162195e6495ddc5de05949100480d518c82e1ee624130560e9ac99c6b14edead06b09b264044477538261621530135074643260467b9b82182a95b3ba1983562178c99a77c120c40020c20040a20060a10060a40020a20046290a20010a100209100309080309200109100231489100089080108a222213d60c19999b0b331111100982b835a33959a1c30d3cac5e44d0e3ab28c3ce55c4d5ae122ce0022222706664998648f2d75654a14f102e62c980ec52700a928c58b0e96a125368a4cc13202222212aaa8b4c3088ac3b00981a839320ae5a31d654491db94bc5b655c53b4960d4b922c8024200c2655ed918d916919111444455d54cc0480a420b051854e71dd1a6b2e2d5ea0a710e2d9e8df2e2e627049523475c49b33333222225444888079013061b23c248b387456a1c9196a7c5bc5971ab68769a8c9e02840184a0c400212aa2b2b78f795866666b0af0b8c888845002404a80d6a69588665570c2f39196334ed302f754d2e50d354c28aab2cb51e1a222248ab299991400901483bc52a25a9e16540cdb3b1d5ce0db4d430bd1443e4c083100083080108a12400212200423162910aad74cc666672f02c8ac444402404a0e9906b2c466a3752f188d483172f2c294af196f5395402b443b9ac9a23a2b0c32ab99980901282214c23c29d5c2b0cdd6648b59450d59ca0bde64d490620666cf656420444a797420c20a8f74991330865878d6a4ca20750cf602a52152ec2af150d3302c0400212b0800144a483100082900142880142840142900094a485100084900144880144840144900094a448800444800a44200a448004852284002128a800144a1111111545552333344444526702730586c155193a40a430bb9c2678a286a9c7b79ab6c27b869a98a0048cccc495554444488880d9c292a00d4c861404966deb19262e5ed21ab26e9da19e26d12401111111333325552878286499067a082563193058c9b80a9c6b74297428baca7649b2754a343b9a08888a09cc5dd1110ccccd565c05500a19b095e528c2cd021c6ea5b229461e69b2e5606695a71e68222222234111333744a443894018503566b241a3bc094307c98ab65778c9a5b6a7986471985769a08840144a111111122222255537737a5276506980a34641221857b0570ab9ca64837ac39b86ba943594cb4839e0444444589915915c88ae6021e810d6a005d86dc8188ed660d1c91a70d5325daad60e4ca6404488004251420010944442444aaa2aa666688892aa02860f4d2c4aa40708e68158e32d51643750cf30f972d5172c773011109112a8a9b0b1c0cb9983b2040b43d11a832dc861c5bcd20a8a314d6543a1d9cd5a2dc80662e666aa2aa444488893602840e2c71478b64e80481462b2d0f58ead312cf5175172c5720109111128aaa9b31888c2b83dc829a4ba12a90b0510b04d643a1de41b524ba45d1d45a0e48024400a24200a452cada930b3322221999c441552cb1bdc809a0509632c354a18141a014de0b3adc2bd4d3dc615c8e3abe5540ccce42222aee8450ecccd1512a02a80686512c22c0e794520e9750b6a534f4a737131568a6f7300908028942880042522240021291220010933333b41a11c555444471842666601750c32693416a520b84505ca789b22791a8cb9c642b897a8c6a01111118c5c46d68ccddad2a404941cc8a312c502cda8e0149e2a5b25c61596dd295a62e72a4844444631111a953336664970125063228b41140c3673805ac798b2c2b8795a5a74798ab5a9209ed6c998d98888a111e590450c05601ee9672d9860901c902a31ee4d5304da4654d6268ee88e6000000453255324432524b8965587a1a2361180b50945a808b63729c4bc2476b937c1093766c99819991dc5dc910ccee5d9ada8a6d14060c08496d19dd9d2000f26a6f14a12450a9eb0d6246ad54ea70485100084adcaa9330b322221999c44154d2bb1cd809a0589632c354a18141a055c8e3a914de0b3ad3dc64c2bd3e5540310b82aaa466888ea8cf4c486602460e24cc112ad4681087922f504ad6f1539396f4557316a9305bda18999a242d2c4c290929cb3900bb0622111bc1ad26002dccb3d09e10d4e45b2e543c35bcd2ce014400a14200a4524924924955555498d991110e5cda9ede246006902488715d96d20c125818e69caf0eb225a06de8dc6f2a092680331333341794442224757380162079525037a88490b2a4a1683b9516b476b58a915ca68ba92044444455549919dc95156021cc1499e28554658281e6ee71208e8d29ecaa2cd249928d8a4012222221554111184888827590736a549309285061b02185b7a84973c45b97ba6346379a61b9619999199c445c91ccce1dcd64c06480d909459c6a1ce81cc0a92166f2886d61262d5e56f22f2580000064723624521499003556617aba4b98130970965185612475b37342a69a84322873ba82598040445418c14c10ca21d0519154a72e9ee30a46184558990a8c251eaf01cc64ea1c0c1a6f21d66091156a335245995a8a2a9c1b334401840b527701a39ca30394ca2c86b75946b878b625127686739c145554e220ccd110c60d656525c05d00c889a54e16cd0212815e469ac86b21da5c69aedb1cada60355553111333266418a55b662bb44014603772a05a1593640563b89c74241ba8b928ac7b8a299c79e12888b2a4922a9219dd453334ccba99809b86241400d4b52c9849a923dd462b3965a50e19425bd364d002ec62a866a48932eeed0b402500a2c6500d32e8700e5522a94d178e5568b924877356b1800888812a800013e31164ce3e2b4524b255c51a3892ca82408b8512b41dbe1dcbacd9d3130b941acf092128009122009121009322222222a6906cc6c88a490ccee0ace087245028a370c00cf8b57306e8a745348e56705734f37300910048908049100000721326247553b69a47c9ab858346057393b406915023127a692b5a12c1a6881b8a048402448000051c59c991989ac53d92294a360b43a01e04dd1035893acc52cb43d3881a8c390b3c708222ad04886d11102ccf26026e0a48a4ec311748c014b2694e5647394c72f172356b3718050802894188004252124002129214400212911200109489100084a4508004240000000951c888951b0b1d14c5f1a95ac6031c10a04e9849d6e69a0cd1ee16724e9212a6cce5668222222253548443893511b01a403867172150493cca50536897ba986b4579ab9ca86764b900888888954d11224e0d446c06502a19c5c854124ef2940e72a19ed4da29ee5e68e1b1192e404221222495b447333556518017304362892558c40a037aa9c7168bb61c47a8957a6b59c4b920444444491108c9cd4ac895c124c092a2284904096edd80eb2d5a254dda272a71d55da58e2481222222134411113594352776394a8a68600b294751602197c3b408a538657b7ca053abc8615981111251168694954dcc555e65a804c81918a2916a4168dd7008c5eda3306da09ce6e1ee325a3260103332022075011526241c738957465ba0b89483221a7842154c09763b576ca389a125769ba80c9c1222400212444446ec36d72c2666665568aea09010f2a28c466416b9780f8e29512c2ceb3519442d0934b933420a2228ac1a9912baca4d3009182c311bd22dca1e049058d323c48d4bc14a40bd35b5c46088288b02a66a44eab328d402460d0c46e08b728781451702f4cb9234c8f712952f0d751819b99a0912220baa5551b99bac4a014283930b49d11d258652028b94b458bab5c4e45c8ab55c8e4e08d5998846491c964dc5d6ea995590cc04d030a0a819c6a094c1ed115a2f2a6d31a4de696605ece26a806663111343259487b6587601250314327a691b638005a4278a5bc5429768792a6c89348c121440021224444260822226198ed11138e768b3974c0f0a84a904260a2c4e772c94120e74c993566f25502d38333188899a922acc5524bb0092030a9938328d41c84d35164c23daa1bc4c3d1295bcdc4602084206204212456f8c66938af2b430918a6846f44776ca032d5048818f0d5320e0c90352024924aac2b2a668884f510d050aa2f29606c8026250eb06a08f58e81442cf730a386d397254530d7759382aa8ac422199a20a2ccbc480b982993114aa4282531b82530e48cc3d93c5b310dbd65b46096444226688aeeeceb30847402900e2d4b344e320690980d6b39054ac6336e514d78b567203ab2a8899a111c444b9499809905232a5cac0d31d811bbd4e5923630dd260bc463acb546082ccd4a64b0a8266d2d352880280e506e40ec7456408d9426d70871628b2b94b3034f6b3203d9111a088c22a2abd943d23983404b9ad083129dd88396555ba4942a2b1344a261b44d0cc90c62cc90aaa94862e5372ca68034a0706e520cf044b6996ce946313894a30cf38592d45912024188004252124002129214400212889000849198999942a91112222aa8aa9c1b9d80ba044b351aad2158482158dbb454e63b0dc54e40b3d4a3e564d20244444426aa22227111104eb60e8d4a7281250a0c360430b6788eb534e71372f74c88d46c372c28aaa9ccc999b2318c1d5b2cbb80ba0311144a9cd01cc53382128de450a32e1d38a5c3a45de34c0882887110666aaa6e306d5352b44024a0c8e4f2871906c16a41854e36d34d228f9757276b1936d3810811288308288266661223bad9b51d28ba1c163262b94a1d58834c291032c4d8cbdd4044bc4cc08ee4e36cc302366cd6c729266a888050a0c4e320ecc8e2680875972654b0b0f973914b375058a333c2371768218b55a44958bb9a76296733013402452c07b8a75930b431265cb89917862ab9bc3a1c46caa0055604a1999ca9ece4e8d6005c11450c8196e1b18165d486a252cec9d2a6326dc8f28a6303311113a95b5446452666b99ba244255014082387071691c59494058ab2367cb2a9c3ba28677cbac78a4121240021290a2001094341444a7a223335651668459c2401920b7568c46b33290032b1a89cb76564178ac589a9ca7ca79c145555dccd110c58e56522005901c8a0a254dd40d291c14a46b1ac5a8ee6de4e71aaae23099199a47434b728523262701760918532498a3076ab70562c1834b491ca528a6354c5b8c18c59961111654ddd9a64a0d40650210dc9c19f1a9255ae0968c6df062eb0e468a8648b224022117c8233a454544126593225801b3028546901481c39b7ac5cb97638642a97bcb5678a5a796124148004252418800425242480042524288004252224002129122001092555532111122226664667797b01580a341561792c0a5b0879c3ba4c8a4639b6948c7987b4332a9c01999a0c4484ccce664120055d4850b1a441cc18ea6e9c92170e6ea131095e1e9612eda238066668311213333999084015753142c691073063a9b7a2845c2a7548cbc425899ba7b688e199998d6dd448949051260eb0058814916d91e1cb0260325c6e8d062b0e6a52dcc4dea24ed6503111114444b53332626138520725087644164aa3b0190b738952a598a76cbab685227b989c9404d8d11125e250510e2208ce55405d42188a4d122a0c14195e469ac869ecdadc56a6698add6e26019b945a885a7444443222233396501b7091320948286349c0a5816c7b7a651b8cc9b3b56c7a2739c15554c4444ccf224d56096c91e805d80d890144570ee72c25a1f290ad0a699e1c9226a2ada4ea6046ee2f45650b7546caaeecee884d26602680c2840ea4f348612b6ad23158b75387318d6b963046d154043b28cacc52aa991131a3b00ba040a1903ac9651dc05c3d0b4e2da63b65c4d11b5294b46090a2001096718869a995664333332585522264701740613208395a62909b47ba856c814ba7c9c385b7c14a2a5a026c48110e6a111444446c22a49261d4d80cad105e80896a61c2cd8159ea71946268d9c55a40693061884447570ba5a3395b01942317a20378a643083569128cb2a591768b75656c4c4890119b334d8aa9a4caaaab32531113c9b80b904192032ab549385e0de5243b58cc521e60c5d2389e544d0130ca30ab50eaaa6466c8884402e80428640caa72e8056d31834f770e32d5878cf6d58535202b2a8ad3dce59913912aa9b44b1c4222200c0218814a93aa6044a65d430cbe643d5b15b51cdb0cbd1d6530921240021290a2001094044b44d6c8880d0c2d90a2667120346e486564cd8c8604818312eb74372eb1592aed8352eb179340133333cd999848cb0a380a9ab9a11434e331c05058d13a2c148aa3c555ba5a42c5bc415474910aac24c62f504664024a0e92c814d0e6b06e0d8328f6424b34c36a6c47528f31180ab30bc0ba3a232b3141c0829c83c921d324305658630bc291a0bc294d19db8a0d4cd1460b7696ecd2440000a486222470ea903173553960cac42ae09246f0d4e096786c208752f02c528254d509b5caa2abad4c39b3cc3a2400a0118811b52b5558262e44909b3bcc59b15622b8dc23de4d0e32ee55048d0266eeceaaa8d08028a1246640e76f8cb160c4833586f4d229058ca91596b352827644145a38883233137464b46c65722201909450284337c807c287546b9ac1a65cb97c91ab6ba1328aa4266268599e3119194dcd156d14050094408f259a9b02d6210c85eb0e1c668acded522e166a4849249118989bbbca2aa9242221b3519ab93100c2810b138a3b5a99060622c0d4dd45b4bdca64363d4c5d4dd112d722222aaaaec3749535808a0704045530378a118b694ec704312cf548ec72e86c427183333b28acc44122aaa3b22236198094050a19032abbc218429c8d35d164be4d5b93b0c95d9d4b08a222850c88934b512e2e244306660a6068d724e350e084761242b4cf0af6d194b82d17935893343bbb3aca8944422aaa33a2231c98094028a1903aabb421844130cd65e515cb3655b91c8e59d4b06aaa2ad6eee64e444acaeb06688802e0902064ca4d08e074872f78d74d3185593176a334d139302a1111367a576444448b2335b266780150927024914c18a0658b687329cc8ab572c357b5a9cbc39a084ccd419980000ca6a4c4915a505685e10c02e1a49894c62dea5e16ae580adc8e05e205115136ba956888837745526549a0140261023718ca8a065bb674923c374c95b98c6349a78b398120c400212909200109490a2001094aa2aaa7374e67046626652b444568030812c4f6a76b8640d742f0d29954c83930e914518e36d8f33c008888a129533401920c44d811d3dd4db30a142b08246549b3aa22d949be1be2e2bc5acc7026c68892f4a8288654466aae02ea10c505268857460a14f02d37831566d6f852ec2b5931201d2561ca1b211111008880021ab8abc1cdb46091093853841a35acd231acdc62822dc4d034ca0780026c2684222204440086cf68f0734b1602258e12e506956d2ab672c9144942ad412ad20333335550a44411a291ba1111a4cc83cc018928832d3dc14832a1bd8c622cb65de193a50ad9c5cd055314782266660ae60b55308ae4440308ca212d94634c604f898a3730f6af2d09970b4f6488573418a2125c555000000134d9e60990b12c0d2cc3cbaa0626549e335b8921e148c5183b0c311da354ce064288917554000000c57387842642cb034a70f2ea818995278d30c47682d6e248780ec52314d533824188004252124002129214400212a2eeef335274904833324b044488028c0a6474f32ef04a080d8a366f195062cb69196c4d5796d93809b9a2222aaa0ba1b319d280ba82131151a234298585950cbc60cac1bdc0b3cc4b5544c611222c6cae948aaae222444900a840ec52602ac334409767318ed46912f956b02986d16f5200811188208199999115b28c235c154bac11a139b42d00a3d5b4d83a4d0abb2c80b4a84c60eeceeb22a51108aaa8ce888c67202500c28640eaaf90861104c33596a722d4d956e545736752c5b8e34bccba5a9254a18b1c1aa91100c28339218624b559902db8c63549a50dc63d16245ca9e34d062aaab2eccc644c44aaeac67088802c0922064ea4f08c074992a356f074d36e5573196f15137302424800424c415548a66488408999569f040d18692e601d94899254ed2adc720c1eb00ec632285a1e9ce658213335066600002283a7124569485a17843002b68263571b9ca9b1a379601795a8b7880d11126a694c88a55c4455cccc08c19ea1ac550851004c3255e1aae69db22d48f2e15e26384828801c4a0a80050a40050a20050a100542909100389425000a24800a24400a24200a852445000a44800a44200a652444444486aaa888666694928f0032c0ec2048aea8761478b16f5038d2ae55272370f50334d6d793411111121aaa221999a2ce00cb0430bd962ba18429a386452b4c294d9c8dd43bdc8b53544704444448e6b26886af08a2a030c06c2524b2097156e94086f62d30f388a78f131436acc7920111111229a9a21bbcd22200c302988b922da483a3e5051b44adbba9541c8dc3541b4b2dc7044800a44200a44d55548d9990cce111999dc405600a449d599d8d503242d1ea62ee688d604a9d12306688ee48221005124666664a8aa4448eeab4a6c2e02f012824c6aa7451216e150996cf34f367236d1917428cd292c4bccc91aaaa9a1ba2d2ab894380b20398b44aa911b85cb9863250c15db4d41a6435140d614dcb024800a24400a24200a64e22151e44cc91111d14ea2a664cc04981458b2132a8e41610c11dae30861d6ad659c89ec71aae670121005128c470dda60ccc949dddca9aa3089265405501851805e6a4ca021e6e8b2595216c58f2f1c96ea1328f2886a412333558229b84444476a55036501271204334a5618250c61987abc9689ab48ba79cb87940c66559999d572195989c8a52115cccc06100c5082598b150c2e1ce45629f2e2c66949ee932a72ecea880a40050a20050a100532951989a0ce2232ccccc8d1b1192155549100542685ca18ce82115d815245eb2d866e331eea4af0865eae6a034449519995355547724466330160831232845177903a406ba26c791b8ac572b866b857a99202840144a492492492b0b2aa54d221cc2221a333191100c1030bae2a5b4a14011b82d48bde42ce1c545e1c9d0bd953cd0044424666f4f2062652a440a34d88af0e466b2e41012d56a8c329634f5167142c968f31811999992a1114a3a3398ca400b403a8b949ba9d942854843a50b5e5d61b0ca25b4d2c564700424450ef07720266456520e34c68ab0e46f6d120814d73426a98e8d82471436b228b3181989cad4cb92a8a9c4419a4a00ba02923149ad4549843a00ab659cb8b515c23b38de1453480626e711152a448288733466eb402ea0c48c5269120c690580b4c378e8b96730f4b4e37370d2821d508b3ba208088a029021019429dc64dbe3508ad3a4421cae01cb513954b028812b1d933ca0548e12078440000428824267086b0f36ed08008a65144728a352ed6e2d2b4c7402b56ed72020bd2ac33441aaa98889993324a00cb01a13900aa8e31a029b3dc254cc5bd665c9413d5cd3e4b08612d0298000ec61c0a510888e845644d6325d89019180854329ea62d0dae1c0aa2ede70c5db260767929538415417344660168052153207597834098635192cab9b626a7443a7a84840dc6961619a11555044491198ce406581cc9c805546990c1519209eaf2662deb2f24a60f29ee58341666a5a9a321222656bcc53334440130794882762b9c50360c459a1366579ba297ba581b7c8a9c124250010248010242010652502310c49332264484446eca090a0c2ad53044e12af4f00f7486cb167235864995626d371c228acac1a2219bcbd280a3038b39112bc542180559e0abca641dc311c48ab1354002606473688956204a67122194f16a4ecc6b2669223885500d6b9050ecb7440aec930c2a0a224c2aa99bbbca009b048b391123d2c29801e5140ca35d5a9e431450bdb4c0024801024201045545661da21105198e55405cc108d08a5525ad8c029612c5d6a19edea21c6a4ca1a10121008128882911764e614334944e8ae02a6aed852d097187619210534a2cf8654f12682c4ad251819bbc09b342a8ab3a2319c809a029229133a8bd3200498c354bd90dbb5449dcd4146440830801c4a424400e252428400e248ccc4d5b1955a4955454de5ccd20806101d90a8d6a654c82e70059e6e12a1c6e9ae329ca2851eda78711342a6567444447773a58a0185071932a14a7c49027b0b689235aa81bc2b693826536b901e199052a5d5110d5a155a00480904cc959126c15e9c2669a04ef206d89e6ea14f1ecea303444915999535554aa442633601608712328451a09437409367b5c618b79572a86a2687b9920999a945220c844525d9d54d8888048c269d14186a5a14822f2d5e610e9a32e506f0b2dce612582555551736423111954478222333012407699a051155b42ca7346c82987c6ba7a894b3b688a99808c0ccc512a84404449ccd7240881159f2a0116258c59ed0c8a995c4816326d02a71e2c655f2ea670 []
private def s9 : State := ⟨[4130,3104,800,4353,225,31],(readVec13 [0x22211085202881420a084a024812209083201880c206082a01480a2050b101840c086023009480a2050428114049404902421208,0x4a02441210904481224111088444121410908444211a00c806103041810c046012c01500a20508282140892048824212088a0448,0x5402901420a085022809402980]),(selectMasks 0x376ffc03fffdfe3f0700 initialPairs)⟩
private def t9 := readTree 385 0x90400290200022801aa04002a0200422a9000068200068100068080050a41480041440084520c40020c20042290a20010a100211488900088880108a448800448400845228400228200422921111113a2222333384954464402450a0611229b3870a31c8ba657994567ab859a8bc6757986c7c39e0b00004a80004a20004a10004a08004a040049200049100049080049040048a000489000488800488400789b2cd009a01013c50b49bc014aa32e49398aa3c31cac8d9233c18baa23906cc2c49122e666688892f108026a136ca4d12860860317344f9942e50b6c2b58f24f596a45893022661632891722224444a97a501b40306586a9c24b04781953ba1ac7385b6138c5797b5a9832c980a20004a10004a08004a040049200049100049080049040048a0004890004888004884007080a22000a11b1b2a824403b491340ba2cd59389ca8d4c1adbb8ca944b806ccc25550e266668888f937802680404b0d94c68e0876f03524b62f52b059730af42b6d304cb301b30b11a4489999a22224bc480b281052db4cc99202360c2d3d96650b942db8e45b4d3dac11e4c0222222444444c6ca6ab526a350e0f2c0908e42a514c0aa21934e7096a72996d4d59727166f348c53c3acdcc888888b13a1226256199982a1038450ce09db9824c12bc4b5d412a3d35ad9534e41b2d430cf0885555498d998ac88ea5866cd6a296406d00c120959aa896029d0f065ed86e5e0cb25e87225ef1210f29032225236616633844416657018403032742669637042ba81597ca1c8759b189b45b5a89ba9211220011210021145080045040084521111114442436266829925503a6080b711547569a0a1b823975a42378b6939abc872345c5489604cccc49555444448880d900821604d4d45c80ad2b25eda25aae11f1e5a2b12dea59220111111263647374222364206790a57a8112697020b93a58c44396b5873a548b9c48c258b90088888956854cccd11dd554060c10191889568dd010ae859e2730662da9c5ee616066e4ea4011111144424462672584256087305037811246b6a07129c853ab3247b59ac59a62ab8939592124448004252212088888c9929a933a8d231143503a9850444a0895cd02a59d35be4131dbe2cc239cd312cc233655104ccc0e47108846eee2ecd2c0348a606430cf0cc80f5964722b14462b2f713496a574a9371240a221189998910b29b13c465b4c34d0da802211c194bca50982a13ac3dd31308522b4503bad4b0e6e8222222444a6ad502a6a86a80f2406124d8f42f0560b4926d1578e736d890b1894916d282b3422221b8888999cdabbba4322d00928401130a38a49d843e4adc3512954b45e3a9d34e34bd49cb09112001111002114488004484008455a08444445d8d111169c4888888150c1826e4844a9d0121e24d5b2acdaad625d4de26dab2e0e9b278849122222237559a7a21111043067658b5c321106507c84793ba94ba873c49b5c1ac481929204454d99998cce51e2695d4514065020c889869840f2282a521ed4ad2709e2921ee55cead6da58245211111133394569a124224570637020838c2a129350aca9465b7874896abc65bc97846a71b9a1214400212922240021291220010948a1000848888d0a1111baa222232933081298083358b10d46223cb9c5d4ae4b9ac5b51c93c2d4c3a9dd4cc022222246eaaac4cc4444406ad08093422412a0e4a36693950e690cf4f66b53946f132c91c1111114b2999b2a3c3b4c809a050388a91d31c54962338dac4cadb4253c2559abacdc264702a22226466cc9154664623004c8120a96a26626d14d344eb729050cf8a938f6d9650eaf5324088888911131a9aabb198bc83b2848243a899553128c1c3de4a541a34ade5c9453521b25cc90000000c4c84664a8c86cd0af7306f45622200cd386f320c4950a62b054968a714c962b4ee4b2c088888911141ca1a1652d1caba302c201cd4308d11dc90202c65b3d4b9cb625c12bb52c5b3bd9cd064484502226671090ec34e8e802ca1004ae4542727711794f72ac8b28d94f749826cd358b392c1bbba3329c1a24aa8b4119a2144082d48580913bab1cd2245e1943dd0a8ce3d1e55b140d2b4db24e06310a72e6468aa8eef62c2aa504402540808d950ee304aa5766938ed068c335163597277314c6b38214400214200422911200111100211448800448400844444444888a0e54d508e58cc51ec1a680a15944c9ee481442a1319e6d0e562af0eb1ad1e121e9e927811111122226353557833176079402a847c1325062510387bc94a43a865b9b9638cab96425920c88609d91cccd92511d10655406140c08a9891e64d5b0eda245eb052df2a196c6a126a154ea581111112222835835254883436b70456027a9611823c920a0985ac6b783497bc545cb976a437ac9a24c4e24b1520a219999c44551dcdc05140acc9a8db042e61c0e4b2952d4a2ad271e8d9506d29f2270483100084a485100084a4448004251933431bd39999a223d2d0d5b5db1600c201015cb53dd1e38218cb1642de5128cbc28c5a3e0c4ab2a4d20222222a65264a64c464516114c04088ea25232b40cec72b0f4904696d2a714f7350ea8d3201cc4aca08aa222329508a15991100c383053d4c88b2a11811b455be29644b55bae41ae59cc5a34d084c44454a5d5556266609506d1008c1a1d8d0065c6951a01a30c9ee8a6e30e9e728aced2b29d66006a1193747333625551101828635425a15707306226bc948a9a6b48c74b73c8a593488149112219a444db9da591132aac401c284808ab95995428646489bb55a5d4ab1d633a0a535bb4bcd042aa64884264c926eeeb7092d454a000cb08f06b50642813962c566a8373812e2cf8714244480042488880444001519d6f1996dd50c50e940a4e0845b00aa4e95d32e26d16a61d85c11a61d2a31a5814442133122153b2847869359a86ba0094b3442809b135a720a87651165251076a7288a18444cca95559d221dc85811941c048e2860de5441c99322ae7124c9aaced5aa5226de2851310f8224ee6aa242ea95086a8c02c60404d7302370ea0ace48b946c926559166d9528912f4e9344b249d8b999933b8bb412a300a2830491accbbd41b0609455aa653140a2c920dbc46559c709248e044449ccd611d1291284c5d4409142da9aa450b20dc26de06e6959509ce4ada721cca171a32601111112244466736963837502940305647b1621847a65938acb7a528c82b9aa89b573a58e025ca5198cce1c0599851c05cd69508ace59a98e030a06952de1e6cd06ac9e07215322286333b1547671898665432201570a04322738c668b724b3985861a5419ab5219584bac48c04d4d1d1d2de1e1148cd9841628100c48a4e18aa0f19d30564ad6de60866d9e9658691a303833914598a7177664522301250404327a37166b9a2198ab45c58196782b659c3876c48c12ac14464abbb4a30888b1aa221aba980ba0184154408de3a4b5161bd45cdcae31952dc95323d6195d004245126976a8288a4c4c4602c61008eb4e492b2997030cf87346c4350ea596cb2c6f511820c40020c20042290a20010a100211444800444400845224400224200422444444aa8a666749282f8ab233002e6120c2c4ab307481448c336f1988f156ad53970ce8f75906d3c099088b192993192aaaa8884bc01022450ac8ab503dc99263c3193dd43232bdd1d44da1b48022d62264670b0eae644488208ca0611692246850e0ed94a64d722b0cf356b788352d932f1240911110a1a8888a1c9e6313b9dc4adc51bd00214abb0c014c21ae53029dd0243545b6232a3b8b4d09e1dcac44a08d544c69d0dd4e50806140c192b1c45ec98149a532d4e120da69ec9aea2522e728a68111104350004357931865792692abc740241b51302a974568ba3537a68b418b7698c7308e111200111100211131622224445357a92531635601a4020b89c12217450586a378c9b83ab796cb869ca73746b596145551859110cdd915d5d4060c1024888d51b19200c61e4aeb285a2e5c9e6e8e1c6a7228485100084a4448004244444448a0dd4d58eecacdd9580a540de11846c9ee5815120eaf25e0e5196b0aa31a5ca692a25842a52211444387661685301430705229a261b8437cb389c57a3ba7651845a9618979b8a04444448a4d58d1da0e951100a24196da5c86086e9018e6deb2164d59e2ad22cd709d0ea3836331b457769188664523201570604322738c698a72a19584bc1b3954461b859ba5ac48c1c44958cd625299a690928c050c181e169c59864ca6c551e58a162a6df10ad70dd20b2230a08001a04001a0200132905200105100211483100083080108a42880042840084522240022220042291420011410021166666234111133394444c89a32016503078611234046abac7985225b87c9aa759b28c9ab8572439c044444558e24d514d9194d14251c0c1a9c5656818864dcb229aa0e6c9d091ad62ad09e0a2e481111116263673742222463a0895060c781a672021a3948c5ba53864a794a3c895b49b3527920444444ccc8cd8959c9e0ca9254219c2a5da068c5831c2eb21254948da692c952ae654a12d2d6601111113332336256725832a5660894056748193160c70bac85492a23579bc45278ba99cba4ab98110d044444618d554da2c698889a2a40a142811c9044a01693298ae5cdda24eb2da4f2d0ef1d65d6a80488900088880108b9ba088888a9ab1b11640aa51d039302834c3e0d2834a9ca145d621bacc59651c592495bc20d4c0aaa48ccc3688926e369110026e040a650a8d080eb53824f6626f72558e314d34d6852d1811113331b0c2a41a0c5322480c282011bb933258511c28bcdd59c3d2cb0a1d4bac0dcda47095455551858ccdd112665e5496ca8e108068c0819e56594f10e45c932ae1c69a0b2ecb21aa85ee6212e90222201115400004519c35c758c6146a5307a6211b9062957438abb457a398a38b49728b8909410a20010a10021133333321117452222566163879479a0154070266361cac2a3a7458b69b478a95c4597b8ca819b9b2a008888044550000114670d71d721851a94c29d8846e418a55d0e2aed169ce628ca2d1e2d2242504831000849391412b532d2aa220adc5cbb92d19b400c201821d95b3a98235390cde4352c8e458ce33d0d414de1d52022222244888a6a72552f8e906ee0548160ad0e32428cb6d4e73790468b4c72514ad947310d72c1911110b2aac2420b533cbca99b80ac01811a39335a9c2c8ba5365da48e4538cc5ba5d4b51e4b0831000830801089439112b35aadad3a40addbcbd12999e00c203831995b3a982158e41254a38d4c5e65ab0cc54a6561cd2022222244888a6a74848f4f126d2046a140ad10284298b2d4e73791274d6f184d6f46e5132d72c2c040021292414800425241880042524288004252224002129122001094466666482222444488890d510678a03520c0ea6227648e084d158d6b2f3158acf6d712b536af58f29441111112cd8b9999a23b3aaa80b18280a412ad9ba02193db0e454c8e4535bbb452a354c544c90b0aaea64424476ec888372aaa02c8100654b24b26c09157142e8d2f263757518eced73478852c433c441a088899aa22254d91100b28101b4c08939a0245433d4e2dd3acc5b6295cbb51bc925cb02044442a0aa802221098988cce512f134b606648ad224b52540ae7630cf18810d6748966f0cc353812222212aaaa91111b52b8da4d3500b18481c0a5aa4162853d1be4b5c3b50c5ce448be33b59c944e10c8a4244446663222f2574976908700f060c0a2f045746c0275948ed2b6938ad0d53968912eb8a374024448004250910444444c8d899af1450c8d5d1425d8082621044f0d01aad64af1e2a8a1e596de90e9662dd58e780222150554011074751bc8659879a0b2433215c916b925047a21348a67b73a14538a660c90040cc94415440841d4b2620ee61d286c1910f1614ae64c84d6de80c1ca9195f08e1da986a40488900084a222190888999b4c2cb5a143a4b00b2840295a08a39e0451634d45b915343acde3cd5b29d63d9cd088886c2222666ccb068f50024a06ea450823606c8c16512eb592ed175572f04b3492751832522aa8aa9999114baa20cd0091820311ba2aa41d0136348bdc52c638b5ccd43a5dce45c808c554950598ccd11091a111dd6964d59c04e420049d519f0e9d0ed449b226e6ae19e722e8896ea7232a90b68731114533325198884a7a01a40506239c1188ab3a57b25946c467ab882759a2c64739901214400212420888620620420ca666c68456b988914ed343810e866484b4c9522f18d61002eb72d3646b6cf3112b48031308088101a1098ab964435cabcc52601a3b08e0ac25a903ca531c193504dc091bd34c254a020aa4204202066444866b8f72a8d4f578112ca44648e768e30d2b4020d1752b34e2ead1027282428800424c855551858ccc911191999f1f2564c04e42e049d599d0e811424b12a2dc86696f226e1e8aa1ce0b2806666211145232281a68748550145070332a6a178b9256578394ab63ba9497b548c14b82990088884455125d6566ec8e565a100dd0302a058ac4891e52ee960f19d5e4e9a2d5b08c5aa32a50492244444311163335552318a47865878222012506096b4114c35205ba873c69b87cb9aa6b7c8987ab2ca9a61d554c444ccdad204d5551da405d018088a54c56cdc3268a1e51ad2069a6e5a1e92a0eada4081222264583aa46666685378947017b05013292669b8aca23175c447b958c3549748713bb4a9610088889200013a1411144c3dc324a9dbd429d330928082cb8b9459a4b21bb65ce01259cd34254c0cccc226aee8910546a4c02ea06026854d034d2eecb04927748522af9304970b78708411109231ac2553333341ac3bca00ad81809949334dc5651524389aca3dcac61ba4a8badda54b0906200109490a20010948890008490999992d5111122328b4c9dbc1bc00b202824d9cd5d11a8254c60ab3d44bb0dae3c63343e25e154f08828884f54444ce6aa4b3106c02c60e02a8a8b516530192f4c27787638eb2f4c7856d30f32422220a153d31111ba92acc43180b18400aa2a2d4594c0661b95b4acbdb09d64bd358e3c54c900c4c20220a40647868ef8d376a8eb7512510ec62f6a9497410a4c33860d4522604ae72d03528231a377162468554288a4295334601b5040139c387a82305ba846c59b9127846ab26ca9b297c9604110840c40840d89112ee0e6e81c5955520d28ae21840ea49482595e85ca69d99ca181055210210410377b64449522c6793ab418865724a46b32310ac9588039a5b192307c598bc941044448d9110ddd56221d94e5295e405282c094a8624712dde60ddae8b16d0da6318d6a58f0b2e683515559162244a9a688757575b33301c2060464b5883a2934b197ab6287156a89bc7b9a1c37249a120c40021270898842d4e444aca64ecc9728a84e667202ea1002728c3384860b14e516d936ce30b5957912d953779550410911231c2a553333341ac3ba480ad82009949334dc5651524389ac98badc61ba4abdcada54b090a20010922022255a194bb31044b28889235097685143245cb683b974b16a0c91207c64c6709a50867941999844d5d1d110a8d4a4055c2004d089906ae59e6a0964ef1d2e18f214a9c56e0e10104410101066667744852382a69145754637b246231059a8ba038b95193708b79a841241480042524188004252428800425e1514de8c5f258ccccd491551a48880658280494cd67030a19d26e962e1869d264b2e919d062ee2a808a9a214448579b6452777553330163020132a44750732c8ab1946b58a696598cb9618abb979415907170cd6ad08888404450d4001e69e18e48048c5d9c0a1526e98ee4d92296e04916a6e01a260a87724144985669452777553330163050132744750532ca618b92289b1a46bc96a868abca59419d45f19618d5111051de2d4888ccc06481e98a9d2dd430815ae072684e6e15651ee26861928f2681111102a39c9900000645ca9b47732465b98a827810061697152437abc4c52a93bb5a05c43b24379e046c48ea696510dea281d5130a0ccc07118d84086a810d2ce15e6db0ae5719ca32e15e5e16a24a682a5aa799256999396c5888a3b7b16620430178201a9948b6b012c475a343b7c25c837a4315268769e04a22169d6d145556261ca08ce9919ad1c058c2c124a16a49818dd706ea106d8b11e4df152a44f32ea884f3328a62c6c622293352ab7064672c030056ae092234a6ec14b6f90488704d6f970494b18d54c93840cccd0ba111b19cb2aaca111009283059c249d3a9150bcc635a48b39c25351bd8a3ac5c709051003894906100389490a1003894d335286222a88647082f04c4cc56e8aa02ea16071302d296c06b756990aed834724f794514e5391947486559011144363aa108088bb44202cc4d89a1da9084321c02b5bca54b391e32d58aa51cb893ca0920ca56eccaaa2e6a000002862450f950312640b616c90a52f4285276ec2b538680e729562d73034918819bbc44199908114c55d0b4c283b22d1990bc2450ab4a059658352bcda8215a3c93e4a082224d3288ea6aaaea43134444ccc03940a07062b28492ce4cd79308276e9956f0a596f1464d1342355570293c64b0000031541221339485ba87c9175005a328438461b297c746ba9a620c4196b7629c268d899215599a5e0514ccc051421c84ca99a42e94c165c4922a12949f2119c6e8ef22031bb597983222419998386b3b744401420365a5b99803642709731b8a5b7625c6a17c8ca8452c9a2a86a921da4adcd1d90c44cce55614911005a420094a920724d42e45a32de9f218b069cd9d5acb0f2e88491b91123422232d8db210ce1134429d4180da85038995c4ca11864630bd2cd9d3e235644db4e3acd2501224448a6e8828ab2c8764c8c602714e10d444a134a12e49962a78e306b6ce88d56710f71c20888911a3ac2c12c251aa5e1a281184a3b5488c15438300ce25b9ab5932dd61c64b59b3e49040444b2e2620223993456e0690a12d50694c4319790836ca40f286a654c16ce26ea148f1c20c2007128662a84c84472c15d540ec002a08ccd261909195e94adc40d306dea4c9a21e5886e2941da6e00b270388a86749661666754335330134070215286b78793934517a6b2958a691a4528a4cab8a0c889e9916292968c85dcec4cc09202818454aa8a19ce3314d245eedb2516e6866151e6e38 []
private def s8 : State := ⟨[4612,4130,3104,800,4353,225,31],(readVec13 [0x282140892048824212088a0448222110852028814109404902420c806203081820a80520288142c406103021808a405102821408,0x1500a405082821404a014c02501220908482240912088844222090a08484222108d006403081820c046012c01500a20508]),(selectMasks 0x336ffc03fffcde3f0700 initialPairs)⟩
private def t8 := readTree 478 0x150200109548000344000341000340800344000aa52418800414800a14400a14200a148004a52144002124005121005124002429224400222400522200522100522400252922840021246222966cecc44446666cd2d0c88024a14f022cc9846152658175930ea88f572b192a3156af1936975481a38bbd24ac1999a2222aaca809902c333bad61a301218654960c5b58d4bc2d3dce40cd93145cc04444448a3128888666708caf002c60a24f250a6940f66941036d4af3502b72ced73158f2d1673345545291a0889999a23a49cb480ab84a130d4891d830241cdc3e529364ab43d93d5e2c28c3125cc044400a44200a44d99098444444ccca20a9e45908d01e601155ed844b0da80e02ca51d6eb192f20ab1e5188e6971632802210051289100084b333312aaaaaa22239d3c4dc1d4880b203990ab429c23d0250663d094d991ce3dc54c63465894922d006448446aa8aa666e8d4f6c202f012d042656b346a18e169142d738a9346d44e8c8e3152b9242448800425a9998955555511128e1c65cee2805901cc8559d6ad0c252ac09ec7224f0e24a9ee31c9a66070916783133334166654441117a23027801565243a639460310cca97285b87ba4998bc7a52978149008c89499a45a1110cdd9996804d01848e90999d52420c2ee45d62b247229d6dc916172ae2a481210051292492492aaad1888cc2221999b8992e600ba053115a98e6210541a84c53b5a11bb5cc5cc3d2e40cb3b244d06667311032b328888f0802ea04246d26911241608d9942e4cb66b694ef94c350cf64ad181999b24b32aaaa2223200d283090b99a34ad01422814db3c5620b9e451439cc3dc94c450aaaac622228cc666f2aaae024813044e6a22b6c6006d892d50ec912e74972e44f714915320450d11113cc44a2aa8c999980aa03133da54919c0552c03e2d8b2489dabb65cd490c23b59c908f068aa2aa888ed156a6ccc02404624f4138ad08d480778e350736e318b2d389136e5468b240888999199bb3a22498908812a04b2ad38998a3d002449dd494329323dc2dc4d64133cb3c80434e5332b04444893334ee306602c80b06a77532e84614480e2c7902c96b4ad97531962ece4b3030d3c80cc933352204c4b9db1bb80c22ca991e3ccb13382b205899543e0c25e15e21d0c15ae55cd028aa24444422228d0c52688f3707974e6e00aa4484330030b48c06f2b6794c0d6eb5334c8e33302bb33330a22542b3191b99aad21100aa038991cbb31da280514e5a43ad10bc4cdd3c62d40cde44ce085100084a444800425244880042524744661611555533337132449017504628b4314a520853c0c2a7b9862a91c7b898ab72b63cc589a2a188d4444ccd155565d40590144e1ee9460c81c16aea1a4ad1c991ea62e709932588ee30222264aa8555544447640135041327b24aa53065480cb971863831697bc8a79261b9588c1a19d08848912cccc5d5554058c1e50951a894d1400e2ae071e5aa2ac6531a29eece626ca401113c9644467a95922233330415087682412433c0bb910c6a4857b67b8a95cb2a1a57286392045c510d1129e95490a44c440c9404d96686506ea001625b2d0c9e21cb1a6aef2189e1d9ea48134412222211113626648b47779539ab5800946248172019743508baca875636ba340536a71a9804000488888444552518a10e11d64d7282dc0f008a086680659950deea292d8de16299196f1c6268a7661666444589663297773352420154081323a7667043a7b20ba98175c981b439b8ca525c9c899c02880142840148a4924924925555526366444738736bb8b911101840272145b610493cca60632a789c3971a68a52b3789ab425c9e11444492659110ccd61e86c054c0988a0c6a6e501c0d152ae19e9da0e6c721d5a5e960b26401111114442772982423761903850467a351849970b094bca62385b26988b1ca22c3a5657a9210c9089859d51cccd9999a2806d41048aa499a22c0c0dedc6ea553160e69f1225c62a5651e483515557176333444686685013408922245679b3a0a4306182a579187b4aa15682b7699ac900488888511044459661a24d949a52aea31c010a10dc642066ae170d98ed1719d4a0159c28dc4e6022222231113333447c1734965480178054ab6a27129340c04587ca956bc51b6795a2a896bc8369a08088cd85dd999911e1d8224dcc0491604ca5099e698e41903062ad5e56072eaf2a14aad53296604764555299988255554171444333019307162a645513940c8304c9a7621a78bb276ac286cab3b89c19061de5cccd1996e6d1a219132a4070095cc80e2de24d2e181451a9632594526854ac670aae9ce706666851128a7795118636644435501940b2234761165840a750c539a2b83ba79539ba8c9274c8a9c1140e333594912223332c3baaaa9ca00a186493ade333b92a002509c4d21c0d4bd18c65dc8d1c392cf032d110ccceaee62224668a028a0c4468712f034c600ed6854f2a37129752a9952ea58d1824e2ee83684444ca74aad4cc72668e03240e87144ea8d646100c90352eb78316d28af793122b4717380bb1b12322cb32888a9aa200ca032b9943bb18d2280525acc3510c549c9d413955bd944602468668b08b504aee4446c032c0a912ee2346f92401470996acf24d66b236d10974507182b9bb3867555aaa46566611444572739015a0c23213b64165400a797c5146a287c969c8b3723b988aca224455a9da918d918450cd564066011cc8a085b055cc02d4d22de5892b15a5228a9d6ce96380a10051283100084a4248004252144002129112001094912200109222222a1164caab36355555999701c403188225195ab3079a0ab6834c74c87b63a5c726197847469e19c44851111999dd6ccacdc0d9421056446d21d8241d3170eaca268e09aeea0aa49c56326403233334111444222a65a4697012805132633a1b047542808a69cb577895acb6549cb78674c9404444450a8ad115cd1090cc09d410d9728508590200e262e5f2959698ae5e25f05a26a2da40122222134411113555359668b394a8a74700225466190219bc34708ab38a5766cb053cba871698048888850d444450d4d549dcef21aa28ee4024955e0700861d90e6e9410ed826b191ca6991c5260ac135555c446675715379633344801840a622b2a559043bc6401c7ba89278c13b9a752816973b99c11670aa849c9510845d0d59150c880660159cee3069a89031081d4ef1a24dd66e1b0ea6e24699ea704662eacd068ab90cacc42344844a660268130e44e2cc20a572d5698b5712eb31887734d0794e8f933c0c3b3bb5d323b19889a22a80aa044919190b38e5a004aa33dc4d632d4c15429a4d595c46085100084a2240021274f66ccc46668e94ac9822488802b004253936cc30680e096e395246b4ea57318b0cf0f4b279300a220ab10d08ac9319d3aa81438352189a2331d8ac804cab95b54152cc5c5e194523e5c616ca4aa6884eab022270c8802e8102c65256aa369000e944f9270cd1275794e54d72d7118249248c44d4d94a20516aa0888cd511c1a102a485d8c98c2130e5c129624af152de26f1c5459e7326e6004543451222530a668144401297516326346a8724009bc59ab6739c868c5a3b718ab5c8c118955445110cddddd94c050c185489e95c62d0c00da49ab162e2866d26d8ae1e626e20643318586b68898775432901650274329138c707ba6204139c8546a79ac53891a452ab8c25e65c514e0d844e211589805941210caea44a029dcd809e72916d6092d9b1486e6b0ea30666655448393525623334470234019711786559a4300c4b26897237a89a156b27a891a88e1340bcab334aaa8abc1111c200b0249a19153ae38314b865c9c0a560db3d4c2ac0d3d9dd471090c6a4ccc226a8802ae0626925458d220f0e4930eb6758c34572a8d94a966f830a8c1a3342c1441559ab32013484520b908c5bcb580533c11aa4d22ce1bc9b89e52ba5c7090620010942480042521440021291120010946d03546aaa6666888ab0eaacced25403081244f94aac86416086d443192f6c2f75931342f196991973481b1989a113a22333243d8cd00a82a119061d953a4b43024d0c62bd8c4bde2d39c5ce0acb5490a82cab3332444548635068c666034408eea72b72904616092d4e2b97038d0876c350b194ce51301131111b089999b22daddc9522a00aa053bc41958cd9a506504b60942bb25463cdcdb128ce3b1cd05910822268924a8c324b1044488e02ce0a66b790c3108414480f974a7312e74d6af2d74d42f537382c2963a8733325538a32111c2247019502467b6c3418320a54072c8a59bc97a84b679b68a1b65b9a14854c85084c84cce595125e0291aa00094d2f0d24e6c49e98216c61d698a1d45c5b122848d664c4494ccd1d222266549190d4051c0858a2a6066cd28012dd4da8b2d5b2e289619d286dedf2701877765659466311143355015408723232a67195300c5498a6362498a698a42179bba88c148dcd2291505d6624954cc06e80e0a5b1884e661402cd16adc9b0aa06d12d9e88519ce30489091d294a2199954555625110ddc9c06d824c8f0916a5a10019e96e05e4f066e329706ac859ecea68081886677754366611332549012704534238866167300b7a9c85b719a522a9b48a2b9cb48e15d08cd995eae1991088e1654120064484c2898d318ada815e26e870a316e7215d0e9e5f240424800425214400212911200109466266652e8f0984424446caa02e812ab1706526cea018f2916252d428cf9570d3454916b4d282222223b9a9111ab4d08099040ab14a24be3d80141b0d2c1cdda8b4c51c5ba53b3c430466eee2248472a9750aa024c062864b2f62f04a019157098ed2d52a912ca5038cc751008890899a152943a5a10b4401b281523cb98a18dd400464a53932c296354bde0b59adacc708312aac64e4a2ab5088666028604ed25528aa406964610d436f38cf03496d0b8f1536d1820a212b2b4c99d1a0a3a9100b3822d195421908465c903b20c4ad1ad35bc65b3c1cbdc4608c44ce66ad1031034ed6488802812c664b8a50f54608e092c34ae5036d125192a36eb47320504000d02000914920a400212920c400212909200109485100084a489100084a2333332411112222444489a88396301a5067253113b27404088a96b5c7985a6c7b6bc9a89cb7a574ca22a1ea88d5554cd8dd2232e54059030c9c6b16cd0221811e2e8a5a11a45f0984a69e456c8d64811111122222255564664724130765093567122805a960bb8497c3a84ba939c18a4ab73483989604444448888898d9cd5ede08d1421d82d1a6048869b01c3328ee15254f1d2e696ac660d529296601a111155535273783a2353684069705b7b613512740a0cc8926a4b435689b292481328a94ac9611110d84444cce954a66509121ed405d4298ca104524f0141969f0a2dae5a9cdee6a0ad5e18b28e7044443611113332a559994824457b017508632b411493c0506a25786cb5a7c28b67b9a8296a78a39c040004888884444dd197091621ed125e1970eae46d830a0851825a8d5e6e10d42b1dcee831261cea09290428800424950ca45044888951a2061ddded8d1005580e49dea05f0902a42d5b0e69192860ed5972ce226d4f2e8044351111333555954744296801680473629411453805a869c7a2ba7bc932ab689a297853901202212297a63567996bbbbb81395a44a01454930282ba370c498b179683ac516c37b215466a7c85c79a200445090c00098f0d11554cb1b255a6a1eea14511441da4308ea11ec1c498ae04cd89eea02e50b11455562369787757b1123820128076443a17519b80c089ba32643765298973a26a954c992121240021290a2001090a28aa411133398460269c7674440193521327ac17634047059a2c8b6b865a729cb5769b85cb849c111118444d4999aa26de194054c084d0ad246c2999430a9e4e16311ea649e1e2e96631a30444461115362668a9877560123051342b49170a6670c78b95a282a5b39c9257c4a88b68c0d11185d8cc962199e2a659499c049430510a921a64d4201d6a462c99f22930ddac5ccaa6ea506766a4513334585518699547540170243022968a9b079c31467ba98251b847a8a651bc8b3a9412124002132444c482277469468aa6d5378b10a802c0ea20505438e11290e772f18d59566a92c654ca982d6a974002aaa422199b3b83cc08b22aa00b99209915ad20b1a838133e4254c55cbb63544d8cb44c5c90eeeb83046668c4448d50e4aa4802860a26d16ec2f26a181895370ac4c2915365937493752b28249122a2210bb11112bb53d1d4ccca2aab31a80ac05091ca55cd92b05040e3d259bc0de4bb2465b59e3c1c4d402342666684448f2b772510f2d2f00ae803862cc3671452191084acf5295870ce2ad34a957345301aadaac3913a221934350acc9994009a010bcb62b408149a044e151a0abc5352d9bbdc653524cc09000ba109aaadb1c34c93d99db4200d2d31aa1404c8629c5d20bb44e1138dd6363a1da6396214b068896e646acaeb022c4aea02ac04270854916326c18f0934ac32e46b8f0d52f17375101aaa88991b4223cd421323809b020aa294ac8c41b05db5414be350b91c1c93e4d25d440aa6aaa2e444888c68ccb6ef2686e02840630d18acf544e092d0a63973342970d6734b38e565130241880042521240021290a2001092313332596222249b515553aa63834017409628c355aa230bbab471c968498716cb79c5ac86478b9a0111d0c844ccd5605cd191a31406141189ca52c528f0142ea049e71da68e2ea4a15e6eb0e6408541654254354226baa9a888098301c717a9b7ab680804532c16734169ca234252cb315a9011b331d8a1999a9110cbbbc13229009283d1b2434e3d9a0548ad45ce228b4e43e4120dc2955bcb0684424aaaccf0c8c6f3206ea08cb0430704c0b34d72f8903463568ee365472e8530821440021268e4622266669332d2e54e488802900426cb0f22ec681754856b0ed730d4a58b78ed9344b5282a9888999ba242a2aa3480b3820993152c0ab9b059325cc3d4a3d41c5d29544c91c208aa28b06ee84c4cc2cd746b46934e03212a50840ad8f6e1054309367948d826f6b8674e3374573424248004251e44de1a48adad18488de955100e5412a1055ca0c0952c326989d44d9c6e26b2d9ce62ab2e5007665133388079968455401732513422c6956635082b17a4c94189769b874ab7ac58600444c8000c8d0cda5ae0a9522e85c05d944d17005664d928a1d0ae269d9a24a31ca620483100084a1240021290a2001092488882a17222244471777859c3684014605323987aca285040c651b379b39a165c5b796ab49ccaba00c8cc04440009d985a4d6cdde45e29941110d86481da6ac8dea150dc96c1acaa0d606e1024043240111000326555cc3243291a9a47b5654117908b90234a678b62384a7c6285a38076b90095548c4c8889a1ee2165551df12405d80c490e560d6c9c22a186e51e906b1a21aea51f2a50f260553a551922244443696aa77734370142031868c569a02744056c319b89a572b8b36c5b19a728981092001095713726365563aa166257373a4a01ab42904287609c530c846518b271374c89aac53b8c99b2960d55450cc9a111e6a11891c04981054d4a965320d831daa066cae61e960d1ec5c9eea204906200105200305100305080305200129485100084900184840184900090ad3d558da58e3412220b3364ad5482281e4b8525b51432d18ac3dc90cc391e2a5e09bc4b1b9109ce024200c256651d0d94d91111444459554c04809d820851054e6ea55b1ea2eb261ccdf2e518e2cb2a1e48a614324486794740111168829c0a985623bba44189005c865372b567c24937a65c992731b39402880182840188d98ba2aac5b41c423888b3bc9291ba00c81232810c28b925d6431d5cb9e54ab4e41a534b9d655a4e014200c2656664c461b0c50cde559d5d888a11f200500a3028a4c65cb32d9468d22dd952e28eea5119ead5e1a80aa6aa77983332555628a61663134654402304c8701a57a6343b1824c59b9286b1cacb9751b9781c9a012c200051292415000a14800a14400a14200a852425000a24800a24200a652445000a44400a44200a65191999a10888a2221111423add53500c483b4a988d5a14061201d433ae4db53ac649e3ac562dcb3de510ccc2c46aa2a6666888966f802c8130a4ed8a8716009271942f7250352f652ce5570b4e49324111002910802916778723535513666444c3b2210164021a697b52765c0840aba5948897b23c7893ab9318c24a9608840144a1111113333325552772823376a068504794613310578c5790b9c2648a864ab2a9b125ba9c4ba98108444d095555110889d5805e40da60e0554490290b02e6a191a0deadee4aadda24cae2822222235554533339a456ba126501670894712852b350aca30796a148b7198b64c876a64b983b9a049001448401488b030911110888a986412bacae4e5b3a61d4aa4bb11290e380adb9a0345cdd1c01ca35401a5d340d50024200a25248dd986455544cd1e4896208cd8c89016e8311c61a14e8ca4026f25e96192f120af19e04a6dd2a87278100012222211115485297565978ba640a330229214801967864a573b45b7603457a38613900000094555048885311c98cd164e26986d80c214e4b2daa5f05169ca20285f21105ed618aa482444235111222a3391945484018605735264917c26b003aa7b158699c748a95cba8b3bc39012a80000020a10988325c9412ab389d413c4b2804aa4361aa195c50ca9909bd5a390d5cc62490aa86222288c652aab002ce046ec490a22b486007092d6f14566512f4cd152e490022166231aaa22223333aa6665698c94401470391586aa6a230bc320719bc48548957b7458b69b8757ca2248cc4cce2229a98c88889929e4050159c51424ccae29f282151ac71cda6cae59171ed64a2a500a40050a20050a1005324aaa4b38d46664888873329028ace7104d6026e182450b323669014860e3758ced9536d16ae54d6af175954051002850802914924a5555550445d110cccb0b315adc969a1c060c09c4ad706cd16400d2a9d93226da2dca69a321da6ae8ee905555466144433346459515788801730213228546ab4706380479ca59768a2b97cbc61a92b8940411080cc08804732f1c524521519e55a820ad5d30df08e8c55e404e189245932e956ea61a00a60105520220430112226173594446794a5b08865221a46b31467083a5b997123759a073c98ba9419d98aa04c88a151255dc4d52ea1006cc2059091a69e896001716e18e5ead62f25926ac5cf0966035553788233394488516125536240149021727b5881835400a3a7b6c2941b9646a7bccab669a981488888c5de26650112ca8a155d4e0c061d944d18090f2de56a541e862cee7230ae9905cea312da700a1005129249128aaa98ccb999a2211b44ab5b659b9100c2013895accaa1e104a1828b5d3c4e53c35c54ab5c653d26520a2aa6312666888730aeea8c602c80ae2444b10f66a12861025374d96d52e548d0d530f7520232b108899113aa3badd2acca200a18589b14b38de128383c39b4525d4c62d65bacc531c14ca0aeaaa6666eec5c818e4191a85d200e095d0854eb26f2c21e4215184c9f32906295890d459a5e58556111366447958875760134058423225918965004ac376ab92978a7143a39682a8419ccc45545999e6d10c9cccd96009a42085050d15c18ef0e5adc9626b2e2931e95c4a6ea2b25044aaaaa2d466e9246234eb8d84466026814d0518a22ee6a008c76e93454f2d79172ed9169373530044438999aa81bc2a9a009ab2092114c3bcb1a802d3a0d35db526495c38c33d24c108eee8e304c8aaaa6666992b4cc4919202ac0e24466e76f0ca00ad963308559349196e70339575173c249222222288d2aaa93112c661c2419c4d1118093050bbca60a5a990015ab3c1cd65b5e4d1d35bcc40cb1d3d40022204c80000497396eee8652310ac6b53516ee36ce20b120a3652d487923468d07847885005300000006298ba311099985a3b9108cadcd0c2c3481e051c961389242d5b2545bada09b5a33c33cc02e2e6e442ac9554d5556f2a92636cc04d20a82270f44f8c80158c69316eb96509870b62657130b383333310c2d2a22419c44921d3cd9a80b2018b91cb44282a5da5050cbe145e4dd295b3ab8d61d94d0924924933b9bcdaaaa4e4922a2138be1114cb2b1a80b4050993a2bdc93048545d28a1b0d2461659d42431e3dd44d412d6d0310732f74e884c2cc444ab07402ea122684c90d92540b3156e2788a8cef348777186ae591381b3318bd4999994c920a21112b2280ac058c13b4d23992865d45e0a2ba5bcd12be434e54b59d4c0eee4e894b32888492c2678eac4664026a0836d0e883526126043934d8c4b130d96e5504f8b751344444c0b9dae211115b4c1aa34c1a3bb80a285b0d1413e4e385b82db509a4a5e194d29a4c09b2b564f095959a91cd610a121470d1554d508806c2485c09a1f26c1d499286e4df12a1a4f18d06e4e28ab2685158166453622b5943576501430591224826ba780c0315a7489cb8932a764b9a39a78815d60a98e5659998945d11554d5e6806101c4d0a1b26e5016c32a1c4cada6df20f1ea086e8ee8a68276a65911555429999688664a73228577401a03c4102691885027bcb7c134983a4bbac932a75b4685ba41c6b1d222d1110d261154454cdb2088a556580480a99c0dd206100b31705a5eacdaad56ea49e632d9ceaea04938bd3e24c9e6511b19ab3aaa321114aa80d043209439cb8629582c0b4a1bd5c1b5235495260c5acdd00aeae4c2b06cccc5088aaa731402a81226864eccef080b71433873156e5734a3156659451c330b35c1aaa2aa2d0bba111a4d380c84d9303132be5284150dd4a1c660a2a459d0bc4991dc9020666ecf44240456886e0208b0c31212b75264d670830acf404a634817244d868ec2b8f1c249aad99c5dd155491d10e20ccd688a5cc06941c5a0991e314c82c2695c51ae6d20e8a9ae530668e62783441488665826223456333990167085174242899680b93a6b85cab7522314a9b7159ac8c048ccd431900000132c88f0449254a6ae15d9cc004e48611950a2cdeda81b0e8511d6219e40545771185862222774553564801403519032721ab8065bab74639c28ba649b76a19468a8e12418800614800a14400a14200a148006a521440031240051210051240034355534a822a50ae8ce4a2ac5536e6e44402e614c974a3724e0d0858109592cf196b387316ac33086797480908028989526679444337317288885554ba301340269128768a45025340c3ab96a5c37b19ca9a1b6756a9a12a95555598e221561da5e08d9110050c19c6ca955e9a1002129b05e49eca4f04a6f2a6accada600a20050a1005230f1108232caee5545498b36c5912664ac80260692245142b416696e0d82ceb1298b516c859374a76f9480508028941880062555555e8d9df0c9dc9e14620ad8cc911007012da4495e841e0d2b01169a6c886da1e6accf2269a0e68036a1a977693222275665753344801404651832a2b89063c604791ba5c7b32a89951a4859b92119998ccd615dd0cccc859c895512609ea006541c60918cd8149331d42605ed84aae7272e292af26e9e90 []
private def s7 : State := ⟨[4130,3104,800,4353,225,31],(readVec13 [0x12809204882420c806203081820a80520288142c406103021808c025202881410a045012501240908482240909084442120a1048,0x444221110485042421110846803201840c106043011804b005402881420a08502248122090848222811208884421480a20508282,0x1500a405082821408a02500a6012809104842411204890]),(selectMasks 0x376ffc03fffdfe3f0700 initialPairs)⟩
private def t7 := readTree 4 0x82800082200082400082400282200452805803 []
private def s6 : State := ⟨[4164,4130,3104,800,4353,225,31],(readVec13 [0x2c01500a20508282140892048824212088a04482210a4051028414109404902420c806203081820a80520285880c086022901410,0x2a01480a105042811404a014c02501220908482240912088844222090a08484211a00c806103041810c04601]),(selectMasks 0x376fbc03fffcfa3f0700 initialPairs)⟩
private def t6 := readTree 473 0xa0400212a900006820006810004ca41480042524188004252124002129214400212911200109491220010949142001094908888889aaaaa9999c24b99115013204515c8928a9b3849862465bcb53a4b455e3c64a332515bd2c500580002540002510002508002504002502002490002488002484002482002450002448002442003a4cc4ccc04d0090a698d85e2540942544e9ca18552099e5da6296a1d5191d0111111153855444478b22222203940c66210125749b4a0a398b5763875abc9937c8a6837a9a569a1999858955064ccce12911d150058c1149ced9170e602806325eac8921eae545aade245609cab268111111133332555287245273b0976054861a17385c40850cc9a2476b279ba3a9cb622389ab46b9a1236666623555533337495a87016407211c0655a36c793a0b74892ca9427a8bc89b5ab124829b960a040049200049100049080049040048a00048900048840060a20a321a8a8090143a1cad2283b498544b0bac11a0c493d31b5c2db29543bc0502002490002488002484002482002450002448002442003055549144444091804c86169465a1c1e428a9ae0d1d890dea1526e25e0d18de046ccccc26aaaa6667291344f204c80e224b0d2a86c0f2741948516e3490f6392f785150b5639730124000922000921000920800914000912000910800b9333333a4a1a0132052646a93a78905456015278b944185967a918746712827a044444448888896255eead14a5dd410c0dd9a864489f01eec2a516cdaa255e132a3128d515a24da328042a222226e6470888eee646662d204a8128f5602662c920f0b99744cb31059536cb316d0ad596c8f3c11109112aa8aa22199a4aa80a182b1b49012aba549d20638cd345d0db143cd43a43dcb3dc802222222444444cad0b356932ca9009606c6e04e32434d19214c9166b2f50a8d278f518f6a8a76f8540249233333a35555752222444158561014203a7926355302b46408b8179a6c81ba967c9b84a98c7b6ac9c0884a08954554cccd111eac050c19d8a4d4b16ce501028855daa246a61d21b15c6ae25a2e402222122555513337444755014305768836255a3c40409b917a68c1a879412a68979b369b90206c4464ccc8cdd9d11c8d54145020986a704cd51e01025ad5e08d68af191e2a72c9a6a61a481151111963233924642221703540625673a1237890a6904bc5178a9238b7a7c5498b5a8469204444444cccccd915de1ad1821482514a1cc6cc7182de40a7212ad592a5ed59ea7296188d248489100084a333333355455522224945ab581101720a861393551b2840a0cc4976ab849a8b67c7b6a94819762c9e0888608955454cccd1129ec050c21d8a4d4b140e53102b1c6ae258855e5a2a1a92a5eda2e40111111144444265277824530867049698a31441c60b75029c853ab5a68325723a62a973b99204444445110d118d9ce90d6015881e49e0544d201a69d82e7294a0c8d91eea562daae60a5e484924900000088888a9c2a3c1932cc665d11a52e3938828e54483c4d42a1bdb4ca03599d92b3cb5921b0e4f066666accccaab094af2e03080c4423406eceac758a190825536a86f70f39715308e56d1848889ba232213cb413d518c480902b5230658d2443dc8119d42b92b0d5b93b629c5e49a9a2ca0d822288488710cad0848222614ca0846d52e2882300d01378b44e730b4f6537077846aef73280000011111129aa3b1a935dcc09a52dba0840115cc03b642289bd4b3262d01ca8b3c8d1b3cca088288466626424ca6c72900ed214b43702052867064f324ef156acad694e2a0c84ace150f972c5c244110911199d5ccbcc0b22aa822983431c90449451a85aca5610bb58abc3da30d63d248b50cd0888886e4444666ead328c90b4042a0ec2304092492760e7992d74b026af72c34f197512cc752c24448004252244002126686724e222a8c444c2eee6c8674030a18854406e26f9124d612e348b0cc8b97531178ed3156b79340000001111112323b43194582c9e0d45288cb811004bbc64aa3b1c0e1c252b1e32329a55aa54a000000444444a8a8f06a508b9076f4b2c22180453500f142eac6938268a2cf727741286ccf3282a5223b938b999928dba2d42d80984921306423bd318229cc928b5438d65c2418ab5cc655934b0888892d2432670a42b290b0ca0260eae461589331660990c4ac36f5824acf53156270f596552c24448004252244002126f866cd56c4888aaa84448732f12042a16e314064d2a878a3606f6d5182d8f173462b31744c91395400000011111121a3b4089463848a2d65ba89c809584b3c64c231d5abb4209d9a33d4301d2954a12d54688828844d304318eed20240acae6169588f05520472d436b8662d0b968f705139468b283223a1b0c3c199b2c41a0ca52809281a114b5a44241a830629548e3de50dbb3e54b12dd4db9cb0d2af2234222444ca314268eca6614a40c885139222ce460c1074b698f14af16d28f9530a7896734249249248e2244d49554cd8d11d5c9c4444099004da9021d454e2c132b2e94a5d89e632daf252a589ea04ea706711164aa8656644422902750b53391012aa68404b1cb579183456291287487ac393a98c2a9a48d4444d0cd555d540590208c9cc69464e02d682e11e4b19519f09a6e1ea7190ae23076787431111549383335a97016205242a1c731c3408350469b7a75ba63b659a884a79628b92014555111051998a612d0215c04c8e9cca25811155a6ac184a1e6eb2df1472ae2646dce29b2504444463222215633bab48470215086137204b24967039ac1568a79356b87a89191a7b58c392155554d0444658d121915ea405880c8c9c7160710c21142c8e9e5b15ae9e2d9e692a6de12e48211182077776223499974148b4301a65253290b197172b0c403645a86ac954c6a38bba583687c9a11c4441aaaab1199a23daa088920094853b48b643a8c1a03d84a65591b5bd4494d953260b2d1acc022222888688c6af08a210ce04b66f15224838c16e07390a55686d34b464cad1248b0c54bab0888aaab43331bbbbba19a90092062191883b0bb29cb5045ae49c9254354e459214dd4642ce0a5c8444444e1199604888888e69c158c2691ad01c449e2819e325690ee0e99e6d725322d50caf2685554241443332185655690173023427640584583b02cca61879bb12a967ab8869a93a8a1559088888abbd239b911111222401a04bb2c628938903a3063cd5e1ac359b44d59cad4354a40b4d0ed6544754488e8290cc26f002f21670a52a1694cc900b82f74a7304346eac2572f891271c24288004251120010949122001094768886e2e2266672ace2ee4844402ca09659008e2546d21068b35708d92b63518cd952b14b6e5313c11111354c3b332a223d4c00a2834188901454b1a02311cb8dc2d2c5d1bce3ace51ad9e3470aaaaa86222328c670c6af3402c40a484e38b03868106a16494f2d89536ed6cf346d74f077240888891111129ab1dc48ba083c2834a33918c10da8532854e5ba41a9a3b4d5c51a51cc24949128f32444444af4674d6a222208610ad063253843002c60f68f50b2d4e8d36b9566b8f68c4b282a66762212223933c49928165440b43095138b06928734a0492cab15781957c47c861ab75652c98044448cd8d0d5558ccca81054289e5ad404cea16422e5ad09ea1299cad1e26da61e0a20a77669636ac855666521111355240184029321707661b85052b4a3897cb3b4a78c8b34a4a792959c206999999a089109d94c4c455d08c049021d4ce82d986494122ee0a5f28d45f22a6d6689d26e6ea7049249249242a22222eec74d4f32666664633405080c964f42674b50122a1793048cb90ad4ed6f931684af08d33c00000003aa2a3293ca333140d5d24988818345b44ba4312d8cbd1b92d5ca1b952ca919b94800664726c22288ccceecee11402a8a6464f626e30c80c8a1174f3884391558d6f33504b713728088888891113339bb55ddb42829b824a1c390d908343b05e4d2c5a1a994d32a54561acc24e4a02a222236e6488f16444442d0072810caf480245049362a16e70d52a712d566b596f2748d4f281a2a922d40c199ca3bb8ba2b2809b012913cdabc251d85400b54a3a4c61d0b15c4e28bcb5d4cb01434b548eac444ec0d11922288803046e6656a95082c4819614ec330b630e8b536ecd678b32f93408888889111199ba122cd242384b9822b33640a9081b938554a5e2c3125e1bd4b45e43ad29d4b04cccce23266e8eaaaaacc9244674024609109960ca2ca64e6412b1965482f376934f91833754f13828718826664522269646a8a4853b01750943231a866a097230cc789b45a51bc94bc93a43157c2b9a14d555844510da061dd405240e0c88a41605dd199018d68b26ea105ca8d51da2669e184e4eee222288a72872d346446ca804960b0b0c34f22408f88153064d4ae4719636cb38736ed583344b8a9dbac3a3d333308aa00a01311918458b40cb05cb1bd212c4ad3e242cc521e49dd4509dcdde16328891954555dc659a50d00498114cae31d55c0991a806ad30d84a124c66adf26ae0e72e78455999672486165312445501470978231805692ac4a50673a5824793a218b63ba6839a8c1248ee2ed1224450c8d16caaab319360240706640f4ed4aa588c1831269758ca293196d4372f4974b382d2b4cb453b30b143899ac809823a2195842b4c281bc909add316528bdd4150a2dc15bc6022c450aea4aaeac63270cc02e08688654502b02d600d76e6953183364758aaf7314d93180aac0d50c8e015483b8182c11b2032ba58c2d53bcc42ca881932391dc815a189359b64c609041aabb392224181113ab4c199aa811a0b88b4a5a93c32185a85460b3cdc1d4a654e5c315d2e3d4e024532734b6eccd02228a5002ea04a486c744d221539011648ce8f42726f369116ca991181334888a294b8b9b33229980a401b921d90338b33cc984945d22e450ada45a9653a9e4c60909200109485100084a44480042522440021285444446220e51a528ccccc8c5a40950259f1e84e2a1ac28541259caad4915a71e8b22dd08d72e267800000007545465472c666681a3a4391107068b62878a695742abc5431b79224b5953235990018999994960cc9e2555d404405cd08d086a195458c1f2424a119ee92c66a2af1e1ee9524ea5011111112222637376573b6590534069748201b21a627680b95ac84343879bac5c32ac8b4a9940d859899d220ccd1d05111a96804d41948aae59219ce01ec091c6562871ee524e1d6886e6e6a58462166687384447333133965501450352297b63868450ca0178296ba23b1a798a487b7195a9961e1d1ca99214b08d999a1c6114ccc05641d0c8c81d9a1ae48ec061f2916e306e906d4928716672a70466626cc4ca8e5514ccd0222b890034a0f2650486cc212f50198f572a84a592e9743789668b92f34230a23bbbccd928aad4220091824b11ab422bc84a6029dd30e415140d9b2993c5643cc509191b9e564c44d4a92aa9b3422219810a03258abc9ae354203185d093e2c95d2b98e43cc390da4b4e0908cccceea6c2c8462aa8802ae0530475008cc4ceb880e356b03274976ea663137453518254b3332c238b318a2921a80938244919c853343413983a0c62cd0da53a93a98add4d5c6085100084ad42ace08999b410a0daaaac913200c184d23de0288ab993498264d1433b424bde513e324353d5ce044a2263290671149546cf6052e068b22e40503512d180b46c98f6c764a8d3428b0ea2918242480042521440021291120010923312339659672444555155577c7a3301240768c8b359747304ba01629bac895c1ab82a481cbb962867a60d1145572a48ccd19c9ddd516408d811445dad5f120ec2e00694a19e4a69d2ca46ea1a30e2a65811111114222333444564476956b0253047836a2142103c740a8a5c79b69768ba5c89acb55998b9a24cc4ecae114a6599999c44515cdc0550210c98a8dac43265c324a2e9171e8da1629e5486d69f2270486a6644452a8892d3330276c6a602940acf02e07256528916174ce38b10a62d4f6f4a6c59518534333331110a9cc0bcc3b2b80a9a12211b8434933056051c8a42bd0c3d49ad8de2dad15c509e59988445dd208a62229a8c8899cc07100e555441a06a1cb0ac2a1a6cd16cd21a70edd2a9c72d6a781159699684a7b58218243301340867232901798584b30b628594a731ab57ab2ab65c658c138dbba214aaaa1a1a19ab88c213cca00d834c19062b9c8d2849ad10bd345e3dcc136551365a65c565004462a22a8a90ab51322ce604c80b06cef624a321433408b1572e748d6f078d855046931824924924923212222888c393744551555569992601740a6358925894360a4bacba152761978bca471cbc36b786cba401e5dddcc8a0cce58d9899e00915260446e9d881cc1b14d6685d2e0aa522d6e4d8b2152f2248321225266a63734461666880174035328492668b3094baac71259b1758a9a97b4cb51793b920488888854d4444592d1d2221a6415a6ae9cc0949140c640a61e292da11af0cd5adf19cf291c72681191181322233364462669185550245019635b01629a3540c779ac184b8a2b79b7a8c4687b7c39a1155548888ccd1089e091585121601a0c1c5c64c148994d0126da964eec69a6231eea5a246e9eea7056905668aa667446b3324c22448c0b4e0c9032f972a3064186028cb2f504d46f718d451568e38d3408888c49cc3439a20912b81ba85aa132400a494c0864e5d1b2ba0adb33c1d493d254b45094c721ddd88995599a5968662cd0050822cd2b0319d648c15e86d0ea32552c71e460da5ee8a0ae686766402223337828069470213545411930682b6370bcb76a5491a125898976a9854ab8a10000010998910bdd98da4b03bbca1be5462aa2b059b01253c218c94352d31c48a8d5c4c903464cd0222220a6c000af366290d365125428e804a02ec2e055354ad08772c92b8676d0af16e791c28a9ab121b321994b333888bbbba91100cc0245a3d82b10d3390529cd2de28a4c1a1d64d9c5d64c63d1023110ae682aab2e6eeb10d04444828807240e34d9410e916a48048d386f56a7632d86d59375238d6b4424924222222244666893532af50e90e6052614cacb64324206969811478eaf04d9730a94ecf16b2ec9340888888a22b311321139c0229849b4ac5b8920d31815a3d34292a4dbcbad45d4139cd45044244ac66e8aa2aa565268028610d3099404aaea72e70378d48550b2434f6d6e3490d3181110108bcdd88880a23aca9a2c9d0304312108a0e5dd1bd4b42ca42b82e134a8413c33c611266636a910e2eeecca846024a08a864f586f6c153040d2374e256cb031528586f2d891848888c32aa3431c4229112b4a01e03cbc8900a8c455a94d821e29d5b3a621dd332b9a514d490a2224e8666c888890d444aaa02a615252f62c288ce6414a4d706f90f34cf158d792312652024924222222264d12aa664666711493404e0f48ca02c2791700eb9187448d36568b93572c4c972e8b5342b3133350a2a998bbbaa1809a04a4113b5338ac2981c9540ca5b8cd9354559e45bdce4508e828b532ccaaa2b24886602e60a50c50d28b92128c608b634e258e6c6f1350256f74d18408892499a52aaaa93133b00b9821e525c00ac8a9e54c5214c5bb0ad13a34633dc13194604044502ed32202224a48cc6ad3450e10728422b4e72c6b04142960c8b30b6c96e8090f18111111a33522bb331422443a81b80dd288a82131dc822ce43955a8c53e4e1ca241cd3dcc4808cd55888e22490889151990c15c1cd8c442a148a261aac0652d9ea1065eea8e511671872380112a2a204416171809791643394521486867583210547603a57b52a205b367c12484c0ccce26f32a84808888dce1e64050295e194ad8ca32b206a572cc109d9529e6e5d2d819201da67820222c767991011125297a4539370608a4521b514c974b620a38121b07938a658638678c1da5244595dcccc4c9914ac05e00950c8e2a4c58225ec25896922c49f15af24e851b2ae3011111c5a87b000001a98722245294893680b410c13a92b65237b0a956875a387632576c79012a111958738422444632556201a703724521b14536a504b8b6397cac398b68a6b926798c8e115659da8889514d410c0544a8c42194a5c9c2a72d50618d0ed98e125c9a29df00662425204217151809832536a38a16947798c6321054760a47511b097cb257c120c40021284900084a485100084a22400212922440021284444444c888ccce514dd5d5ee240990215dcb054864da028c1262d69b2925b1e2e326919a8b152a7822222225875554333576aa0134057611202aa659303b5c847ba96b761984a98b34c9768b901085488999a911ccd8599a2c05cc2950a0e49996d024de8b286165d2d4626a5ee31f20e52e481111111222264674258cb570546026398a31b210678720b95ac38454387a9b54a3a4cb369920ccc4ccd904924904889094ec16a40a5c559cc98ee422b2c5259721d05d729a0922dc629e3250119111132223533946626917444024508563ba01629634804cc95b178a9678548ca7b97b2aa839a0888898ccd11961a5cec849e5d5980d6024505e90acc8116ad82166871ef212e569d661870ee632704448004264888b0e18e95dcd4ccde61d110195026c450408edcb101ca58e56ae332ada2545a88d59e07226041444357733351534447a018062362209743746309a8a571289b186a59b8159a5b2b98a099d9b0444dee14d0cec91948891804e009e56a458c55b080a82cd29e6151da6e16ae32925065ee704c9110662e6ccc8ee2ab2d12e888c4402804ea475790a320c84b8028d3516a4b1972f8374767593574040c1999b22523191392aac80a281bb13908419942282e5e4a0b53b4dbd40b5c4d5c3d4c609130b3335b93d59aa8aaaad6199a212200c184d14ab032a55d1a624e5c8ab4389943d3e58c145be4bd510222220b4f5600000352f04448a538f26d10c82016692568a42f67464af0b470ed2ad0c6f20233696a8385a0111144222537045c7893121346004652bc8ca58697b74958a5b73b69a2ba900050a49880886468601a8c50dd95e2d0a125a96cc84151d829485cc2d71af1df042480042521440021288900084c911191323542e08888889c3aa01d284a3909010a65d24ab5431a5bcd1e43cadb3d9c45365cc4c02646666cd54a8848886700c4a02f5232ac68ce15628118642eb297304f0d44b2f0f5114101110db4bb88088a22bac9a2c984304512108a1cdbd1cb28415d0dc902ae33a42bc33c60620672544cc420447510f48b918102128ca6568f50ce97262b8042540e736eac2b712f1829c341492216391131b9e22a83280b9d08845414dda62d80939b4a4161bd2d2ca34dc3d24814100034080024520a400212920c400212909200109490a200109488900084a48a10008488888889aaa291999ca49a112b3815d0244be09289c04983956243b5aa43cb5e35ce2392db654534f0222222288884eeaf304f0c880ce61966ac4288f412e18b590c476917344a4d30e55316a72b280888888a2222292ab132c1ca04a9039b3cd0e228432b813dc4e51c11b53dac5d2514d9c1d24a02222222688886466c4c6e746134408acb30268680d019904f2b56e52ad570f4d179530ea97281111111218888a22219c5ca42d00b38439b28920925018653c34dae4d2db9c59ab4b64d2dcbe4c02222222444444c6ace774650a6114c16ce9182442c12f21359708a686d4b78ea709932af492f302423331111112792449995177782330546076a88031179343b0b26c54a825b9ca74a8b2a25b686c79e0ccccd58444555511a29ce404901a9089f0c44d4101a09a5eaf26169eee1e58aae1e69630333335558557492226a58561117ab401240b832173551b0260947a9b8c694bc867aa9379817a46cba0111211088888aa2ca4e34e0bb1411b852983b5c4010892ccba82535e39c1a2cd345bc559a1d25b23cf066666ccc4c30a904314c892030a08a64ee06cc9754815042f378250f6b2c9752e4272b71c2457554222223686aee8cc2444450720ca6188eac14c24840f527692d50b592f166af1933708a70393c222318b342a919c0b3bbbbc28092835a11b82333ad9c860c5cd310d9a44c952150c4ad5bc8022a464c450d269714ee2a2f2031216c846e0344340737316c8b58ac7969308ae68d4aa4f20242880042489088444445cdd60d6a4490a49b011cc2961e40a849f0232b28d52da58dd166e2e5a2b16f1986270111000000368325b0763447795b8a781645219049a479438562aba235166ba273821b7039011118e0598a94cc599de5dd6404940e108dc1199f00e92894625ad6a605eca4ad16ea2cde404928885558222244a17766666635331b43705b40c921605623497ca0ab537c1943a2b8c8ba71a918b497ca4150a2044cd98555d0445c888dd80958052126ea04c995c265f12d4e0ca722a56e9f32a1aace50313334662552448488b3a1654601570a979280386b5a4601938b4b1253c7a4c82259167a9b9409998c44448891165e4a2ce8d51c1928214661f1a45881082e615f28c95062d30de8dd6e4f06584414432552663396334814855a01670397928043546a3c01289a5762156a472b18c9abcab894121240021290a20010946466666422328e4456b37166d88b4032e0c84aa276394046c152a8d0f6e9536d0ac344e915730f93c11911211888bc219b28aa380b403d1a92d928dd01b843d324ada43cd35e3489a54dcc6460444e42222aa888b0928ed446f210a617432d204824a8ea0f470d79247516b1962f3586cd6328220a246442a999ab8aad15a33300b982943134a2c229b050d13e5cc2158ce3d49c3bc8dde34a08828864ea4cc6ad6728222d0a602d0054f250092e2d468124cb78f472b90836e6b07573459282220a1a93b13299b5ca088c31a80b401d3c94024b8b51a012c1d5cbc932de3d0db94ae45164a09092001094aa6aaab8302894518cd92cd4a6e474620f2806904c4ac2e8195614f66b250f078c3355316c528e3635483999cb8aa8955bc20c435b193101d105a2a3401c299392830da43d2bdd0e44a63c8b4d0a64ca08882864aa4cc6726c690830ab402ce052f250086a8d66a025134aed935670e5431636d55912800000190990a108daa843325ccc3b5bd049ad32029b3cab8290b45a190d9a542a61540c944e4b09945555730d198e610c622215d8f11108dd6c06408d80ae9631992029ca2c56a5c6a71ecde46e930aa6dd2eb0233333317455485811168a792725501540263269031ba52a95b4891a7646b79874b98c8cabc269a120c40021284900084a446666674334b2aa88ae2234d04d04402a80526ee06344a4096b50ce3793730d8f4ad9168f692d93540318c9a90aa22133bbbbc4d2a80b202a1993e1bad20328490d435e10e44dd1c33cc95c522c8000000842842c428d904666892b1748f6c6a20e872069384acf142438b4f0cc30b4500e5520220a21118ab332b4ad322319980ab815bc1402292318518ab44dbd498dd4094d42be5ccc549046666662e8aa90b0222d14f244eaa02a810c64d206374a552b691234ec919564e97318d6f384d3421240021288840889596ed60c41554a6e4411a2b07280e589592d12cc148721cce2405e89da02a1e4de65033333175424941554829012069735620b357cc80a814695275481ba629a84b7ab78410c91162dad4c9dd290d40ad82184dc5c11e26d720950c61e4da8a52ac845a6a56210 []
private def s5 : State := ⟨[4164,4130,3104,800,4353,225,31],(readVec13 [0x2a01440a10504281124091048424111408904421480a2050828212809204841900c406103041500a4050b101810c045202821408,0x5402901420a0850228094029804a02441210904481224111088444121410908423401900c206083021808c02580]),(selectMasks 0x376fbc03fffcfa3f0700 initialPairs)⟩
private def t5 := readTree 291 0x100349249249249249248d111090444444ccc9989e566450ea022d80d49c124628d1e58f022694adf22972deb2dd88ae31695869011111114444455526629586608570932374164059ac650bb9c8237a83a79ba7c8b22b6a342940444444488888915591a590a58c21142cd5de8488714c1a42e26e94d21daa699e2d2290e5cef2601111111222222646747654269b05430a937871221069a760cca5b9834487ba65a8b9b453838c980cc8cccd549514a109a605520e4069821c9864d166e1c2603109c4f295a9e6d1316e8aac51ef26048ccccccd555550888a1122d5c5c060815e5858d54f092428311ea62e05aade6a06d132e9a589e6021222226164567471158305970436418b2862a73010c59a8b149a87356b8ab53983748a044444458d9159d14cd9a021e410950a2c59869cc0c2ce60b150aa59d5d22ce9f148d62848888888aa6aaa444470718aee2e030406f2c348aa984721418a7714d3902d56f34c370f730c4f340888888a221a231ac19ab83b10192343c0aa0e305d484c59b92d1b455acd2b2bd494a45022222000000c648a4d8e62c48972cd4f735930ae026094d22ad1428518736e864784b6c4ae717009402444143b8bbb333c5537813626965ca201a50c6422943b6b3c052071c5789ab6c83a981727a14899b6a2111110dc4444cce15ddd1a6940494258c8aad0451ce0141d62e5ab0a6ad09626eaea19b0e404447455155936732268554617c9466012308c32b94557064b26a05328197acba897ab847c19ab8aca0119199a4088892213ace6634b131aa00bd0135bca188b42184486513adca43b2e54d2c15bac1db55cf088288aaa2aa66644f148d130024608ca471294a8076e417942ed316394cf0e5735938d8b2024954554b33060cccd1121e0a565d119c050c31449a963264d0090c21d5aa6e6a19c69adca5ee1aaaf2805553211134436aa195258766640164097332b0591584606422cb9787a859ab8c2a187bc8c7941554c844450cc8a1d55561a2005902690c9c144570d80a7210a69e6e9da20ed9a29ed29e6406663711114337577666a655801540342329061167350782b498a7a598bc8bca9254b92389012492488828ee4eeeab6a666e6274d7330030a16a84d286f38b0146c0256f8d35873145036d1828552ad3822222118888c2d99ccca3c00b28139934c208a56011d05b153c2e2d4a55c9dab43e3d9c6022222666666c8caae462840f50048b30ec266c0cb2a21738e85148f43054b73496c537181b899acd48c9111225452332380c102b8a9b49d4b51202e0253e4b43b18ad9c4a645bd59349022222444444aaab0f904ed08e0d206862920a244b0a139037386c8f5566ed14972ec7495724511209888a222ac6611113d9a5034285ca98ba1409024d2a051b4c3c5b955bb29b1cbc548dca022a6550674884534eaaab6cc9402c80ae465202e6b88c05137472f09902ecc390f51738b972845c220a222aab1d52110911e5a80a98544bb1045213ac032ca6190cdbd3595b0be4cbc1ba4ca08c59989c5ddc8891555e9d72f31a158cc06500ec4a819df1c94c14e905a2f26ae62932528e1525ae0ae901553616663342276585957a7012408513270566563a02b84178ab969a784b839742b9a49901225555156679333444236616babac77222301240a988c0566b735247301b9a2ca71bc97a8c4b9c1568849a80e32200444cca581dddee6e08cd4804d964a911c61c6d8c140dd646e8ac9e29b261192b09532660912226646953776666a8a5344a0137029125ac266a8970720514b38b3548a48a1538b93c98941249248286b2a9d558ccddd821a21ce68511006109c9490ea14d8d01ed42858a632e250e6b2dd986f166f1e8034552459919333747717a56501360254228b579a9360b8016a8477c381824b9c51786ab990044444448889555908d88d0e8259410ede1e4488416a182aa4ef11e1294a2592de9e58d5240666667111543778333869954820124054132a0631969b78b07365a9c5922a7c588cab42b79941999988445148892251e19e161c0540d0c4ca5d905982882b29e0e516ed65f2d1632696e8ae50202221011030443bb73c89143356b4a29078612b15c52435a40192a78968138a640769b87c9410088899918003a33948de65bc29b152d3c9a4320c980831b8b12dbc8cd0413dc2a2414d2c264b0ccc6222846aab3312cf402481082a46e0ca3334c740a96f070f644730f4a4cf2910820da9c3c29593abcbbba4a0aac19a52009034b519641bc2012a01ddbc8d3644a595649a8e34555b4f104452d4ca91146cd4d9224626a8a04860d30e2204cd3506b781956f08a2768ae35788a8532f930249249111111134320bbab2999999bc5b5025084c0a9811c95bd4abd038ca435d529e4c623b25b640dac4e06cc4ccd42286670888290a026a04ac44f4c83166e152096f31504f369270e9236aeb57180880888b033022044b330bc9a1503dd1150b32b244ca5983c0daa4399529a2c39c2a85c60aaa2b10508866688292b4ecc02e60a50c4d2a90a08e6c128f63924f734d670f24359758d2008a2231992a8b35531b2a425a381cb85108940231abacb3d833a45e494d425e2c11cc5e5164a02022240660e0448644822cae872f5916b68c24622ec4934e07172a52b14c0d356b0cf019200000021a1088b910e080391cd1ab65d254442c80a03892ba8d9b4a3cd359935a193b51cc23ca0c222864ea4cc6aaae6f332b0d0a602d0054885362ef38d4076104d56e994327058ab0756e993300000018998910b9b88b334c11b22ca53d2bca6009b5949ba040bdad164d5b40b5a928544614a092491a09999a52b9112222a8aaa99c4a1900c90533b401ae4594d265865b0d43aab5e4c3d48a5c93c35c500ccccc4222a864550353308ee02ea08a66540d43336c4e8106ad952e8b70f0748583310572025353a0c11b22244c44189aa1100b281abb94dd41181e2105465c8abb2c34b264d3db0cbd1ca0666264ccc8a444b132b1490a02e80c82654072d516c4ac0af1629352f6b51072a2f97855201888a3bb119932bbbb98ab31ac80d4032121400bb8d9b2d182cc5e235cd43954ac1add4a4b4a044444066f688d41266912f2d10b0076c32a4230e467548101042d2a978f8af1378ed54b68a95302111114464333554798129657640275016a832018439354510b97a26c862b78989cab77bacb9411108444d48966960d404d821190ca69046c29ca81ed624daa1f164f21d5c9a6e00492491119210c5e4cccd648c4465a19555dc8806940990b01045acd4815ce2e9f1a9ae31de2b26e7212acae69844414361633395367688497301750961222a4668b390a30875cab98a57212b94a5a488b99008445520d910d9aad112666961c888049c16194e405226d288288dee31ac5c8f1ad699f2a2d4e668315b528882224639785a6554333013405417270588692530aba19c866a97cbba71699cb4c269611455155aa129ddcc4cce6d56e1d0a580600a4910ce94f25815dc2ee3064ee699aa1f2ead84a25b278331311364868555666263aa95424201507681799716a808a550a2b49c36427b82cb4432cb9cb89a0955555458e4d108c446a5118888cc04902a1de30144554d0918e6b22da1aa6f1a5f2adee4ae2a684924924924212222488944b43c5515552bc9260173084365a258c9420ac8963b157ac78c5ba7169a7693b64b9e044458450d10a59e11090c40d94096096c051072a022ae9db0ca625ed188e1e725d95ea3044441445515222233b659493901320a5867604b5cb2380ac19a86379a51a74c6316b78825921111051154548888ce696251a004c821459d9d15528a0c282ce61db29ee5472adce5aae0b24855555411a444379989557633480183026122945915a4303b07649a8b67982a7bca816972a7941d48966666d9ae18cccd05d51171409a81c48c4e48e631901d82ac609f1b129f2e145532a126e605bb92a1431a91873775855264b03c602912870b745ba605bc618372456478cab19c134829a94080888404414c1045059d14a24d9cee8972a5a0845696190d90255ca0e4d04d1e6c1c22e2ea5035835211642236691a57756654b930194025c32a05a17826b0cb3b8a4597a6839bca64187972c9a044444159d1111566aa2205c964ecc1ad0e1d8c8806823114ea8296589f2e62c9af2495f06611e68556a222272ccd72444444ef6ad4906a0eac9087020e244f8c156212eca75892473156b3468b91933800000120889cb3338498a52918d3a13442d8322b0cab8d1a15cca39941bd5b049c5bc4092111111134555664525357a7a7a240390984626271531b5040c8ac72b8948ac7b8927a349bab69814555664cd10c4cc9619805d00c92189a54e680dd1815e04b2ae9a4a25ead45cae210551358644466137559886301a407423229057c5b496bc18ab7379c8ab156831a9248880c8ccd1045619918e254ca01041cd8adc41cd922c4222970caa5eda696850af0966d620481884444cd5559020a22050585511c0d95ec8dca2860f256c1971e84ae272e68b11e9a524ea6ae68444148839a55618a9774550153073262260487b8a755c13a46597c82961bcb418c3988184ccd0a64a98514dcdcc59812420d485481cd12ee41ab314c5a1cae2949e630725e962849249246666666a2f84caa888acced174510a03240842d186d876b0808a1433164f8d2f50b3428f74f73795402aaaa9888999a49bdd2abbc180c203b21110ad0ac9c05185234c5cc35bd43cd2130dd393480902886f2c666aacc2ee889310c030a0ce644408f896700b474e5033793708d834a557396b52820a221bbb99c4c9899d44a2c00a833b1110421bcc9ad483d140b22dd28b5c2e21c5b65bcc802022260840640d078622d324a92b4276f4ac268386b6c5100e94d79250f4058ed1708e17201b08a9554a11131bcbab422a999809a0320b9600bd5c9298452bb0a1b463cace5435dce4295cb04a2aa8d52c888c482cd8ef98724440241190b660ead4f2984b806d28315770e534276ae7147733400000005a443149220a22ccc10931ba9539db09d282203c491438adb5489da4e1a8b513545e1ccd0926661666592445a533333817598250140b526733a63c2b4080491574a2b9a1c2917ba88cb97ac981c445888d5dd1211a0d5805cc10c950aac50ac21de4225968ef3261522a55ac5ab2105557511387449668732244012308315629a561808244a6b54372b79679cab7b19ac8880ccccd2967118888ad4646d9201e04145d89480ca96f05a0e92de5722cda11e6dd2286a63833131134686855562666baa92452401507281799716a808a550a64b2379c642cb824b3c39bbc89a1249249249495c5651211a651090516aaa9554cca005cc32d8e551296824c305b0ae61f20adea25c58ae059caada90677823133344963bb2222237890140565104c7b32784067ba39158cb596a2ca678415a92ca9416eeee866645f25105ea1de16181140c4c98aad25c2c256a461d8c9520e9da15886b192c84e50a5aa3333268319365415666588401870342720a33468097c1c8a951b956451cb29b942c84b6961a618cce52acc4ccc98598889552e006d425d14818cd89c31622851f26df1a2632ad05e12aca6a68aa5a3233386331365514966548b01870542720a3346b097c1b96248cc89564519a2818ba4bc960d555572e6d1120c45ed51d1e5ca18ccc0480a2d829146d72100d9da722c4a269dd2a4da9e458a2ae804924a4ae2accc933288482911116aa66403260e4c6f4a8d0b326143564b8e9916572e3589424d90ed344431b115143b80d3d8cb221b00aa2da10194b514a3e05e48abb1d65ac5c518b1c2ca3e46004667553516202226aa8d5240850e6f0a32c634b9640690c4e7368ad3348d04296ad6f1820aa4414533099a2aa33524280b38599399021c2b45b809dca554ab148d5a352894cc54602222086550000016998eef76486ad50a847632c2012eae2b34c4907980708d52d4653124f242989c41435320a19aad331ac00b381a13a101a42b45b85b52894e54ab148d9d25d4cc5460e2cd6d42728f26666670cace8aa8844402805562050c670e8e05522caf49115738ab3892b790d9534022aaaa9b0b1b99a088d2dbdbdc11992200c015d484b288ae198266459524be4133d5bca46543b4b5500aa2aca71372666666a2372b4888844c4a028056ce0f2a66329480434d17362d18b18f65534d8f0f154424918bb93ab2c42a8a929d45999a20c4c8816203db5483aab9c842194e0d3b5a459b45120e590b55cb4f0731224348828ca66ccca750030e0924a8412826d40cef4a725716ce682a574f1539571444389c1255111091334aa2a21b1809a84bc34bd41634a5200c9b65abd1150c59a298c5dbcc9022222265506848892acd304664e0ae0f2760d0c2862c740f8b248f708b24d9358b4571351244138c421d5199099b32cda12213009285bc34bd41e3525581a290c63abe19c8c594a32dbcc908aaaab24e6c684454acd19302666289480460294e16ca44ca6980997032e74d19536f9237152ed17544241480062524188006252124003129214400312922333332455522244aaa4aa3989174017609861c3a59b27034250c985b291b87a74ba6c8b71c66589e00000004444548cda8e88162cd209ee5c428421668da086dcd59c9926890d5a5965125e3023333325554222945b15387aa019605741283553b2a9090a7b838a176b6cb849491768764921566554d99a0c8d10ecd2a91005c810d44a14daa8d1c1025dae6172861edc6d4a2c61a9b24025556867673296661654594222740123073844a56659c202b08c9a87b1b597981a4ba1c39a3798046848088a21ec890840445da1016625e8d0ec48842190e182d59e4de56b1195ed528e6f29e5077a75251596c396a53277733640164098142b755779303902619852c38ba66ba14584abb8c94198592aab1152cd1050a26308a954dcc04d40a59c8192a3108c2d5e61af2a2e4cedc5726872189e67877770551566844655476274246333013836912207557c643040c6195a7c9ab82b2c1a4a9b898a9a15d45d5992d29d8884896b25a2554ccd11c04c0da5e0a949b02d8e8122a45ef32ce0905e15262eb26f290521535ab466b44244346118969aa322201707a3592854a1b60a062cc7385bb19783cb964935c78a6a008c446a126e5a0911111c4d8d5c888ccc04942ea1e8051052d8a1cc2a6e1719f166a4e1b1f25896ea80492491a2222191199b14cc8cb240b309891045a83ad0bb249221b103602be51dc5cb3dd460c8c52dabe4e0b22e9048d48889434ea65203260af06c5528556860b204c2b0f96e516a8ce3714ed1101b0b2423a9a2221b4319ca80ba8430911532234b981d04b8d45cdc18bcc2952cbd944412cc6c442eef082aa872c888d306030e1264aa40ca46ce9208f156d75874312b70c6357957241b8bb5c3331b2a93cb9123199809a05c0a2903ac3cb1184db4d2e455c1648dbd2d0a145471044244f4ab548ae8ef828710c86aa02a0c8d266564f38ea1010b58928d6ee43127432c779752c442c140ccb199899ac2bab3312100b022c93ba541dc64830522c955c1add60b90d953b54dc90688288eab20000013297544624acf94426f630c800b4ac6d4b84690b5120f0256926f703324264416498a95682553334c6444522265a3301b7059172843ac094233b0a9186b8a57c6b8165cc7ba29ca40901110e6608c4ccd1224408429a2ac4b195d50f18e68aa5d0432ccc056085601c1a15e638 []
private def s4 : State := ⟨[4164,4130,3104,800,4353,225,31],(readVec13 [0x2841410a04490244121090445022411085202881420a084a024812106403101840c10540290142c406043011480a085022501210,0x1500a405082821408a02500a601280910484241120489044422111048504242108d006403081820c086023009600a80510]),(selectMasks 0x376fbc03fffcfa3f0700 initialPairs)⟩
private def t4 := readTree 150 0x12080042500354100034080034080046520a400212920c400212909200109488900084a489100084a7149225718563393177555ca52222206430530b7255231c74b0a196b48718649bac98ca71cba689a38a40444444d1110c8cd898dcecc260811596444d0d01a030a1d66eb28a61d6d9cadaa2a61d592480000001111114364763cc8137b598a6a45b2200c1990739c846a75233854ab3428a765827b5149a16122e04444468e5555e51848888114c1e895a2044a415c252b25ecda4e921dacb1a6cd9321eea680000001111115435473c741368b9872a36b220011990739ca5c867b45487a62b3b45a7854a65a9a13132b3208888922214243a33311983c182d0ace320b218405b95d4ae413cd45acc3d953d94998e4e0646266aa4a2a4c24ecb619012f42d0280676b127134a4ec14864c96f232a964e0d6855181121111888889999c23c299212a3502c30238ccd91891d04052d23de34d2344bde32ce5c2d3c38dcf126c6ab2b0f35772caaaa46222248446602c8135042e6aa364187692d74f1974986c9390ced14f8854f482224002128688222222444526af0268b388b26610e412a0cc4822847536174b90ce7072ec94af1396d156ead5401c0c32b30b22211cb31d1e29a80a101d0213dc33622c2809cbd5e4652bcd8c5cba90dd4bd49092491149115288999b2518d3b51abb22200c20628139150e1a51d85358abcc0a44e1c3e5b4db44abe4acf02222228888aaa4d0470464612ae0460cef43082a8ca0d3516765294b04d3574736f06d71c20a2222ac3391299dc5c88a52809384b8195325b092648409d4bb10de2c52e319bc5ad4e3490424044c20c20a28aaaa656d2693436f00724ac4b730a028c654ec834e00e94d106e8f171c2cccc088999c20a3b2aaac111b80b98430215cc88a994502644b5131acbba455e53db621354a095655c444da5de9ee128d2996405808c908f01445015e56128acdb063128de5a26da32ae3248777702256853566119301834650742177621a3064658a93b3b828b94ca51949a282071de45106ec581091c1a82641e096cf0e0d6add122e61e5840c951c3165854a9b00869831a50484900084a44480042522440021302234e8c88d74570c84cccaaa2032604604b02c8b930f814c68f052d653074f36a94378b274f30440c392aaa9ba221d2b298880ba0190313442a8da1c859bd14b64d0c3b4a63bdb4c514dc700000002222a8a8f08d7306b074f4b22c440122b0f058cae8736568c64f526369348cd8b1c199998b22b22c2512cac4d3811d00c308921ab449d05aa613d4b4abe5a3b5cc4a13a8dc470420444c20c20a20cecc857128b1437266604cd2b12aee3668500802e4d468b4f094ef971c11b1aaacc3c2212aa9dc3da519813200c008dc9aac4621838d9534e13a61b533ccbb155e0c4a0e452d030e348755560524ccc860548a6b0621855054cc0f2e276a98e32b887170c38eb337928242480042522240021291220010942222224444a6ac6cb0e776b1410680a84eec3642b2ca13731588e7068f4d73478d6f053498d2c2888892d3a222a9a3cc400a182b813308c522ada0643b49959b94c5b54d411d5c91e4400000002222868ed17897065248b5962ea5216212f13908f478ad504c686ce550c874a2d1c199989aa2aa411123b4448d00b904c299319c28d1204da3cc3528c5b54ba3db50ae34e54706ea4aa6222888671236acae02e812a04506a22c8e7404eb1572d74d306593074c98f3571c220a222b2c1391ac1dd8c8aa5009382b8195325b09264849bc5ad6409d4bb1452e31de4e34902f8f22883762c0488e14c1320f04b662706b56e891730f2c2064a8e0434d8a54d818b2c18d28518b2aaac44225ca450b23b23b0090121a99380c2886254353dc96189b4bd5e5a3e4b4ab1e4a09249241111279b8333348387777464429a9013502562c11774390430a928657b45cab66a9b8c85bac6ab2a00264a619c9d988d1d85c10624c06694950cab25dd1a41006cd6a2c63150adb1cf0560da2ae48111111222243446528a17876605690a3049741a234616cb975ac835327a8a8b59756b88b39225288c444cccd6d20c9ddc888a006141a411b064c5cc99e92d6a255ac5e2192d6aa32514a5e50a47ac2112c862512234443133504760269a858a214c3039125b97c83914578a75b967bab63942869d2a519920e48c888456951e58059425608cae8b0594d01e187286e0dd269e2cd1dab2d72e6049545556a8a1d24cc488a5a518d805d032008dad4a94b269c525a2f1ce10566de58da05ef22a50177758522488a57a799401243650362a1780b2960457938716b4592ca8a31b4b568400444a89a882a50585dc6025ec5a0d54c86a199d2148410dd8254ad1e4ca8c1151a10a4a71a49466389232221155a746901650758232ba2c165340c476a9b81b83749a78b3861c5cb98120c40021284900084a224002126a94aa2504222268325110a9568666046e08ecd38b04a2606214e93970d69450eb2d7538b8f736d94020a022109809010ccc9245999ac4ad013382e249c11a49a0b5d3e1543b4883c5d230d5b964902eee0344aa4a915772ccd2f328028a74a66578f60cb30c04318f49634f968435691048d2ad282aaaaa9493b2218888cc5c221b1900e201c039d9288aba2353143d65cd4394de5b4d136449d4cc084900084988199c4113db1081113de5b4ca2b4a03c082999451664a55b8a983635818d3d2b0bb2ccc3ca002225454c413462c2ee3012f64d06aa68350cce90a42086ec344086f2492a96a6d08249244888e8a4c222c6664538391888f48e4470b4b2a030616e138982864a56a14ce336710d794f6b350d30f94d4d76423555553111462333a618a56b796822017406904885a1ba33520a46b97c869cb7a7c12287a9492c9c15954c445110ce04d5961e005d00d8088a94c5524d024a1daaf1a615e9c6a21e5a6ae20422222264664884ee94e6691176892c112a16a04cc266296e96184b4e72d516ad32cf5851394b853801899010828824422bb99ab45351c95dbb1c13a9a298815ca564d4388082a5140ba4c40aaa48a62226646e96332754ceed0d728a02f00460850b2346f3316d58368f590d64b968c8ceb94c47442464aaaa822248886755155332ed8e96f2a036c04c0252b4329946b9848ead17566ee50774cf39170694408088892bb9c4181918b8b4c8122dcd83c53020993ba44a2b081dd64a91d2b12b151de43c80448288e2f544a10eef0d0d0a5402b26c8626588e1548d614f168b396d8a2cb725134b259202325555411124443388818a6a63b4a65901370670229581a4b8359c26ab5498697ba69bc32a71c7c4a00c4cccdc9ca51088888cd245c16501e005854caaee129edcc62a58a15ae5966a51721da304829000c4abb7bb3333194926437c364661222449a558a017203805ab33692a64a0895bc7268c745b194c8ac175c98a801999828624d1e22218cee9914dc06494c905d5a04e0019e2c50966a6dcf26adf10a712caa48222924446569a7a5a9233111684b287036102704852a43619164732bc538c7bc68599857ab7bc9a1a48595d50a25d2112c45a4e9d5928060c15008c991462eae9f2e5a0a55d0d8a631ec4eb297258 []
private def s3 : State := ⟨[4164,4130,3104,800,4353,225,31],(readVec13 [0x281124091048424111408904421480a2050828212809204841900c406103041500a4050b101810c0452028214089404842411090,0x5402901420a0850228094029804a02441210904481224111088444121410908423401900c206083021808c025802a01440a10504]),(selectMasks 0x376fbc03fffcfa3f0700 initialPairs)⟩
private def t3 := readTree 312 0x21100084a0069520000d04000914924924924924924323334525554444111666c663733a02810a97613653548901407b25a9c87896bac7cba16928b7cab5a40888889555551110cccdd8d404d015862088d412628d1c2e85a5e31e8b25a7286dc65a996e481111112222223556369c42966308570b487711226056a690ba9b4533514acac38b98a43974ba9810848898c5999d10ccf19ef111e806541ea094cb192d240e423061896eab1d21cef2646ea16d6a6811a1117622297576665525414402303ba76091524c748609b4ac31b895ba3c18bc49825a34769805d0444ccccc99a5d5d898d051021940ca16dc58d11a81f02570906ea565c86a6ae1f224ae8f26042222226cc8ca66668b74c8e2452a055008eb04628c4c760f4616e534a92396d2b5896acf71319338088888aaa922b1213910b844b021aa1c3092d6305bc814e1bd140cd1a4c3d2d5c31aa4509227222255555544443768915373301640a832142b5304a6870cc3789ba69ac769a17b8c1b96a5c9a0444445554d14d19dd615e022680c918a04555f182de42a4dad0c5c90db2a6a2ca5091e30075477322242333591831b01a965364219732073069b8451a78cbbc584c57ac8b468528c0c88949985a68ecd11999d404d01a04c9e899ae4c21242c661d6b2c9d645d52a971e12a30426066624044402220c44c5978cef2b134f6a886645922e9530ec0b96628c07750ace90114ace3738088888a221a229ab1d43883a9034213398c2082cd3285c6539499ab5d449dad3cc12345110d0a4aaeb52c94cf4ea84222288866e02c610b24370aa392808604f713954d0f64758f6cd97473929482492a1a90c28584442cc415809999930147628327ba8896430c4035271a86bb2657a5ab335617b9cb9a00000444445191d94e0549124a1a8ed1c0a40452a4dd72592cc961e28d4d821a09ee95ea386266072717442880554969018b34a1325765796408b04b218c736a635921857b9a59a48c15454d99984ccd124d5dd6d4049018e089d14d9e4d8103065e128866e962ae466e9e2a1a3804647721113332617706995a0183823524ac4719430b905921a6587ca695bc46ac48bb299014555185999110cd91eaa560060c251c888d51a8115ce42c5a0a5f24562c9ee562aceb2e3886aa08215144468845140c266633359c019375272baa41664308c07165927a8c9a5b251cb899b4338ba42852a733070888ad59598eaa968e0cd1dd005c8258e22e9b2b08c26c805a6d51d1a2545651e14522dcf2ea048dc5cd55455a0cd116d549b099ac910cc06102a58addd5580d2690c04ae31aa68661ec6b2dca61f326a90aa666396444786652111153542017402593218a661a45072b354a98873ba623897bba89c959408ee444449519958e22308ccd50056824ade21cc461acc1aa709652add51e709e70f099299250492488d8598dc5c888cd5d1de5edae18cc804a811956719dee08c0c902a06e72d926a06a2516a272d5172801111113338998456656322440264038257b116327940490a298b7a1c56b57ac8a79b5783901550554185ccdd1819995524050ca8a08e7158158e82268521ed586d1e46ea251ca629ee389aac433875442374755512436301a20b716868a735052439021b589769ba8bac4846192c9b941e08a5a6569ddd9998c44550cc805d419508cec5a442a1cc10626ad1aad60b1ee10ecb293265056664442555114b4bc63822468840357097a12816b4965201c0435676bc989a138c283a7ba799831a22aaab06e5dd9c626cd1122140d41470c89021eaeb124211e69851e45948c95866cde0852584924924922222225111846357545555868019304617a72518bc905a40c367489a92b6439ba76b8a37bc6961d06c89198ccd111ce22004d41c988650a180d9d0c22c4a9e57325ce96e71225596b22011111100003576587778239254acb07429170169b789ca8263565a13652a85b63844038c1045110d4f16c6254cce9181e48059c4aad0cd0ec2294215dae4a9a50de6171a1ea486a3007411872b633477666609801a358254294162163073b0147a958babc2ba98746c598c28c0d14915c464ccdd1ddde299404d809448ae55c620ec1e81a2d25d8e1298ad2646295b1263801111143240003654424c976835206a87c10511449405a985236789ab8428bac362973b7b39410cc955e445110dddddea15805181d448ae55c6212c1e80a46295ad920e98ace62ce70e6389822141185665967683334788803750b2321a126130cb689054297a7ca185ba4757a694ba49411999b13322bbbcb464888a2c900ab8142190d9e308453c855132c25e612b59a2cc55aa53dc90a6cca222886b2ecca02480a82644e6d42c090a1106b2f74448cf1727314f58efc23b3a088932222c2a9c3b1219b00cd0290a99dba8b84621e032c4d95654c1325e49cb13dd14a1990e88886ab313332444470f4f740d0a0268224cf2840a853812cae7174a5436d0f0ec756367302550d46666aeb2882230444c895004ea14b22e4742640a8690173508d8f8ec6f6d39032d16b928334c9c22d5440088a2b980a511939218d3448c0350335bac261ab1cada3c5babe14204700224a4c32e0442c2f018d46a068f2870250ad0f2c42a086f8ac36692f95297308249249121bbba1ad1113222aaab2bbb8a1809402c0b4dbad3b950264851c5e234a9dcd30961d8b4c1c4d4e00e4eeea4ca884d12ca802203147286642eeaa2c810138a4d12f56d0eb65396d4287749181b3333208c199a2220a354a809a83d9114c320b31c825022c4bd563c2db9cc450dac95bc706ccc4d09106668e8e88822b202ea0c624536c90306c1720490f2b574ce8350ef2556aa7520230b331c44222199899cb2b00a281a9113d31c4da401d03158d2be2b5bcd4a43db8cd3cc7050d0a22a8c4ea622e6cd044676024806d2eb95022c164461372950e8b70f47964d7512952f2839193c224abbbb3335099a28c101ac842510dc9321835bd061c8dc22d0c5ac91e28d135e3a4a0c2d0aaa4eed54aaab1422646c8c02c610e884730aa34e6150029590d6d2479362448f7398f32c5251824c32aa4844431111998b3015abb188b95544142985b02a0cbb55cdd3c262148ce21ae4b0920466664a99355a240992998161344868301c57ab12856991654048702abc735426b8c3c2a3781cb3ba8a613dc435e4915b33b4955422c2c02281b9a188644cd315b038c5ab3ce0d463caaa1320a9091c9086cc8222aa692f0d48c024a08b0644f6c2340a8812c712f5644d72e7078d354af042898c233a2ab1d355291119c0ab011c83240b938d4162985280a4d5ab25b8d3c36499d94ce24b066cc44226884a42ab4ef1644927203280470af4cca2ee841740b362d094b26d9791374f06f953024927313835558aa4268655655311133634476016409722ba3551ca370940418c96697bc842b98a87ac2bcb9a80a6c914d511222a1d4a444888d806980945cf10a146108228186e54d8e5ee8dee1a69ad1d52503979081133338287809ab222294401354751762c981b63240b3bc1a5689674a6a7c98a54856b980d04cce19559d1c88888452ad55de5006541da0c88ccac4151e942c5ab2271ce26d2b1ae6a3321a70111111c7b67c8000000bb33a28223452946786851100b46329249a75b8c519a02c637935a83679a00262669d5559908894845119d5e280558dd0ccb000a86951da6986af209e26f1da24ead4612326849249249249999984c888ccedd1666a6545dc0990144a32da49e0d5c28c29f2c51625a856a272ee0e852106604252226681444336666890143075172ba2665940a3b98a5c49c38291783a198b5a7ca8a04444448889555988d208d1c219410e699e84886d68194224ef1d290611a71eae1ce4e5e3811111148448ba6982243303650873265b12432b07ca84897b56a719439a2976ca52548a104458554d5310894d559c0d082d9e06245568902cb2b2e0da5ea5184ca1ea69a51ee6281222221303111156bc649855743b5a08a7042263491502945876b963820b39a6589a767189204888884c104444f1330a210dd66969d21c144a5218540a2a4d1ee9818ec82da5ce4da1dae48222245934465ab54b228195964036a051371872b92b490a60453b981c82b568a73471687a894188914d54de0db14e9248511144099c2d26045cb14aa101ac20d6e5a85dad6628e84f25d2a250722483953883785356662a44a8027a035b11192596c84078083a94bc76759ac3b715b2441694124177251844468585526693333401430256723b75a694302b4157ba89c8518ac7981b96aca99419828e488a6ac18a0445021c56d914dc4dacc94843121da9261d8ee52a6960dd30a109602884443140217333701535427652b8648a6430cb176289195291ab76379aac88414593ad51b2aadc2b30cdc888a298142031cb08b9354da8c04d25a99343e139a5e3cc1a6539d4b0cae4eed54d24826688a206d01246a828eb2e7748130a62e51750d2395282b656550824923222a21133344878688a2442301340751966b281aa340437c519ba85b29c687ba2b596795920488888184455ddd96e4d04e9ed5e00d09d9484c2241469a50a802529a26115e1a08335362448c4484723396028a01521519a34b7043c9061c78b75686b34589276a1684260cc6d5225c5dd99508c049411590c9e8ded82a6482606d9cad4c62a50b0de9b121061113566a8557722353654026809724134117c2c6309b524679b13a9b84a6b548b8a8822a2124958cda5888cce1410c1e1d1846d61a4818dcc0a92e14b24506695b296c6ca18492490888889122233121d3d1a9902a401933b3e0d10d210324ac9de453ac58c4aa55bacc1b64700c84cc2266b469112026af2e248514d02cc618064b294f0d36a843474f096b2fc1b33330c99ca220a432809a83a939145320dd9b0254d3a45acd239c4cc0d2993cc10accccd232aa6626708c02a81284e4514c6316ac074f28374a49386eb154e704f304088882da9200000c4baa1c23d33c3134e080181c929d38dca59084322ac14ba35ac20eeef092a48c724748acc072024a82420ef314d618d6326b685550ac790896b0c55083ba34a510a5e16192209081c02b8cbb2db3e49a825c01540e315409cc1211a8b33d430e8ef5710c664ac48466480a700492e222eeb69506070b448d362a368536794ad2d50c2911410b9abb323ba3bc49b22a9a4c00ab0498a16113d4d2b032da0c4d9e54e593dd642d8c52564e0924924921111112000222236926bbb96536c95a8a0734411b05b29079025367ba846c14a754a38687537849c0209a20c5dcccd55ddcc60051518c48a561dc1cc1972e89a4612eea1189aa632516ace2865111244446665547a481901503423320b1449c687509a98723bca1b97285acb77b26c8c04888884cc04445a4e210949d90ef2a61dc104a0d5464125322da958a61400da9ed6e99f16482887884161344455c96c5a835501730231929b8c1884520c065a423796c9579ab6cb167a4b94269982161110d516200584ccd18050ca485cadda20590c25031eacd558a29e96e5d86f1725e50888241113449564132589222470167052935ac81158420b607c4ba3965786a37a946bc723a9416a28dde08cd65cedd6444954d005180d88906a9dc60d41702d0c64a3252daa22f29c9a2da6504d6d8531264454ab0ae2826eee8802c60862a4e4cb2384e1558a9566ca912d76c9914331796f2c1a548bc8b898e111646501a82bcb2296043d120635d0cb1da0a5c3cbd9c28b490a4208c94a49c4ce169dde1dd25555911005580ac4c9289c6c0d52b00d5ae11ca2e7326299d8662cea6019472911120843a80009225845b97637ba2730a51025c036129b34798a643874661c8811313332893c19aa8aaabc499a512200a185144b4b32ab841a1e065a0d4c325390c55bce13dd5ccd03776522220152654000244b008ae986ec6d66d6a2041930e4874324f5126c912d88f102a92aa8b199a331b333493a244149009a0148bc3aab54d9a05c1d0e15ba2b12e53e5b9c0cd4d44d1410002252492492331333541444555522256a85773a7bb94901920a672835475062bc031648ca99c3a867a9b8c618cb9a4ba804000848888d944449188121a1725d30e80d6e9c08a25c5e028d26e1598e82e55b2461255a06e602333747167222a4411b555a23856018905b74a931752034c0186c9313b86a678a54a962b85b498111dd4088891554e9a151d110ed200ae85d8c061c8916cc322b1da44d6ada5e2e6068e6b199666034888842662a54447777788b1c32336201350b516978768b34c0a21ab6323c796a49bc2c9a15295ca00ccc4cd9de16b19920a2a2c4c66d2d989c07142d51c88e1c699ac2a97092e62570c4f250b29e252da68833313367795c9664229698c11288862701250c5474b3971c0687015c8ba94253ba9a3129b6a2484aa014d1554c4451dcccf32469592d96220ac061c3118ca97051c0d6c2d18a69d60b26acae698da0665ea80944494aa58c222375111299387339567401c06a6702141a92360855cb6873415cb5a87bc83cb47b2aa2100000019c91dcbc419199bdacc908921e32a4263cb0d01b058e44b28e13a55ad404c2dd112a53de0bd10664666232aa8950d5072e44caa024817028cf47038a084b966552ed9706f2d7450338caf202255455316413331b63666858a222237504207a71099566832a028419376abc458b94cab91817bab9a008888884d11e210d11249e8e0c06818e45558090e122019864ee9d6c9e6b16de2865e7163849249249246aab0a6882886664f248d708acaeb532cc0324150e2ca88b673818c14f3916c251529562ed85916e767550111100888880032985a8b39ca35ac43a5c535211b908c88313403cd5829e54925b2c19ad24e464ce06a2a000000842642ec0a8244aa92ed3950b570ea00468ae68f524d502503366c7682c8773197302aa91d0888999ba343bac2da924180ca039354c288a819354603de44924bd5e4a55e33611931cc092ae293353422221998d513b8bc1b4d809a0143290ad33ca1811a05cd1d4ac65c8de3d65cc32be44e0d2050b02666450a0747288d002e8ea824e572b06c6804d78cb2b75139438c30d2f4987184c8331332222bdb020ba19ac8129c50b9409cb3232183d5dd3890cc2b5593ae64c18e246020002444442222c84852f99132c108e68b414c72e0451832e0c2f3750a8806b166a8d70ad75175383c088946322b9c4233233589dac64e24aa80ad0411b948b65dbc044a8559b590aba31a4d2a64b9d156520901110933c0ba9b33441c404cadd3a35009aa1238951464e05a35603dd49c4e59c1b5ab8bd21adb4cf000008a6422284b16632c4a1754f36f46a490ce10a2c2b48f52064c06264936c572c91063203911342cba1b333338ba1aac80a1829c49251363dbd032840d2da0e4badc8a44959dc5460cf10d182a332d4a6aeaaa95070888ce4036618c24490a32f26188e148d96aad57056348704f5259340411109353a41ab3331b1b44452c9a3a1809c83d289493545c503658622cb9b959ca25b8ae0a52dbe5009244a4443791333625236338bcb58799222801250c7146b437b93820290a7b8854ca6916cab178a65ca9a40cccccd28505edc888955a261df1016041e951888cb1406dde41628a0c51066da1a12a6e69a5033333324769ab2222238b8780051471060456583229c61017579a2a30b95c487487a9b5a69200000031aaaacc444471150a889258a5ed60de0405426aca6921b06d44c8190ede0994d21e484919b899a3e2a222caca0a23434cb51113400c8163a9959a64024950633d5c4ad5e1b289dd2d40bdc3dd108ee8ef02c86aaa4444f4aa6c875002ac12628844e512eca0ad975273705432f78351877917280000000b3d1c411989bc2490a0ab24293cb14e01dd2d4144a8a1bdca05995b0b20b9d4e3c800000004a66736264668c8e228b055148d2a33006e166c330a48cf5696a0a8574e2ed6d2f20277577741a144265a3444497855563238b901560b31228741704539c6058ba97ac38b2b89c2a91a63aba420884898d9158e9d292e560e9c05d4229850a492af224321d8e2e50c8515c5acdcf16f26384a6599b3284e5ecd5d5e09a21a6994cca5511108054126a0419f228d1c1096ade1a9a6cc8a6c570f05cae2f2b033a99bb1342686648a553c222354430150787410296ba5248055c689a697ba819631cb7342b7982e6a70e104a1c8e06ac446948d5ddc108160d181a623059ec1c54f208a96e4eac9259d0e9a4658 []
private def s2 : State := ⟨[4164,4130,3104,800,4353,225,31],(readVec13 [0x248122090848222811208842901440a1050425012409083201880c206082a01480a16203021808a4050428112809084822121088,0x5202841410a0450128053009404882421208902448222110888242821210846803201840c106043011804b005402881420a08502,0xa80]),(selectMasks 0x376fbc03fffcfa3f0700 initialPairs)⟩
private def t2 := readTree 226 0x801a54100022524150000148000142000652425000024800024200065244500004480004420006522820001291500000942222222666664cc4e850d251012ce06af0283076c940ec1975928b0484b16d2f95684b7394b4734250000150000944000a41000141000940800a14000212000210800114000912000910800e133333101340254289a361758028071569824aa759689462a713756947004444444cc8cd959c9e48de142290165da0705cda42deee4aa1170a8d71951b28aae249131650111111144244555626a5472408560936371814459a0650b28b7942837a5967a2bab28373c9940888488919859110ccd529558064c2159dcac9592420e10062e95e707249d2a0da45eb2d4da50111111157767555962756727038906a243141775ca0950cca36284b6a83b5892b6423984bc94089000088400088000000088888b9b23433bbab164925d42e194883883c4acd3b41522a329c399245b321e55a8e4d0442000249051110a6666c888dd4555592292005cc218c966d16689c18e82b1056e19a316a1c72dcdae722e678491888888a22212299b41113109b83c2814b2ba58924988565053439adcc5cb9d5361425c34cd24c04444244aaaaa666888f2a028612ecc50764aa6812940338ed516e334702d09502ed19141999099aaa90a8bb15e6184032514d0903a9e2c4c5c53a304d89359a28ab021bcd324bc606642666aa42aa4e42eb601014d42f6820d076a1291156852e74ca26af24d296e12c85918092000090800114444c42222228890716eaec8cd4466a8136610d54a204e2c870188f8f2b651792af75318b2ac4e75834442b5b9111114241cab10888dd82a180c3a3e503910c5c80cad1be31a2c34a632d3dd31cc0c902420002524921111100000024628755257b4bbb79368a4ca4390150b67b991582463cab5812463287832a5770a9c119111ddc49ea0ce29d112404c149588c32d1dd2a54c205a16ca706e8c859e06a6da4b23055555341111934486457a9016203243271c581c308450b23a796c6ba5b679a4a9b784b8c154954c04460c8d2206116dea806a58958ca4316054e8110129dae2e49c8dadd206de59f12480000034241421324b5b87094485a6a267315380b4034988b92617ac362c115a9b797567c29224448888825ccdc8c44444222e51a61300d42e904c85e14e51d6da2619c25d8e959482eab2e50ab43683337766358221222453501a90c487617048327c06abb23a14959654cb78b514985929412537352d9995914d6aacc6c888888223206a210c449812d88c2a0b0e772e514a6f16345670f2f476249443c088a21a123bac5a560890b340132862d31cb80e20bb5864942a1cd5b143dd4961ac39d49ca08c244444466ab524222222a8660ca61092f14e0c4426a0a72d3694e8d4f179370f568d4f03280c4b38b532a0bb2b11111118ca841a02b49b9204b312183ce60d5c2a39ac5d0d429e0cd5b94a0148000142000452492494888849998e2a930ccccc4c9655300610096de5c08d9689432e4611a5529f226e6071ce06dd9daa7888a68889699a327555524414501360364ac8594b1c79b2a8976673829307a2b54200328c00888889717046a80cc4ca126241069d5ced66d88d48641ce21295b2dd85a1272e904eda1a65031111117244a672224221839904a5027565b60124179308945b7a32a483663ab8cc89b97692185a9889c8cd108ca8a4c4654dc06102e9d631818884e411ec66c84e5a16e15d3216b1a551e504347401115599515750a9344a301686273228c945195409b0a316792ab76cb843a37b68c2a941628608888cd55ddd1d460554cc068c11a119c821c84d414e46e8a591aa6f0612de66de1a6e501511123942224c489466667775a8309570a34127b014a627c0858536ab31c59a8b544938bc62b9a04444712920f0800001ee5a25e88950a14dd8e4054411b1c94b2a51a1de8ee24e52adac8298de600a1000129249248c848889b22cccd1154555564a6491c04d031a9d6e49724e0190e9e8856e5a5a0e11eb2ee985e1f2e8001111116bb5366a04324199ac058a8342367b614b96104a7a3529495862a378c4c2578c799204444444888911198c9e98d4d8165018ea25f0068851a41b164ef21e96c8ea1d6e6169cd224881ab422223595225928111443a0150686947703b2210489c84c36b51b6335a7b95a936747c94044444331aa2ac000005465c8e514a11d8de66944184090a1229c958e57189ecc2e4ea30d9e5011111035ca239000006b6a7c82452940a3787151006ac4924c372b9868562593827ba16637941189bbc2aac1b22adc293bd26519809a0143b150e3aabc60159b4a6598cd415b0cd2545b4e34cb0cccaaaae68a2a842c88c02701250e654e0caa5681303136ec472862f3562d49949082738776a44666b5461622134554301c9073952580764265c0ba1a437895c78391a8b213ba29b960621859965d994c9dcd080650151d4c8c42199e4c2ea84a615ed268aa2cc92a315e105482222ad6ef36c4c44448a8aeb268032069586456e2582e140e8735197136cc9316b6a750cb193408888b84a90000020c2d91a44b133d3421a8818cc195cc522be132ba12d5db82d4bc309094000090800115455515a377a6333331385842501420ac276860533b74a6241a86cb949a86b9782519c8c799404840004aaa8aa1333a220a4a99a80b98219341434aa14b185d2a40bd1bc4d13b3a8d4c4db42066e2f30752caa2a4ecc86026812e4ca4d14eb174c18992502f5695276624af885370c2492492490848889de25118e15455554aaa48058c25cd152c95e9082f1aa0f0566da2dc652cda6a19e32a2670000000042342623c95cb817196a46a531730c4097b748b29185a335419282a562a856b8c044444448889e5995554a110114c0a0ddaa405485601ae6d22b1ce629e72e4daaded0dca383555555611133644771758944014208623273b571534a0b0a86794489ba3298abc9a17a6c9208ccccce1221ef1044444d996a41a940951c861cc61b0c8282d1649e29a866f1269d51a65e2506638601115544553150687449801942623327ab65165404c08b95a3c8a279973a688197ab794216218888a505c964885044d8e8168c052e5ce0208851832ade4d52059e515b2b1a2deb1ac6507ba224b33457743444a1112529039802865117c24314a07905b2368a98ba2c59c675a68c659420d4cc1296549911110cc88d9e6202a5854c449e00d2881e330191625da5ed616e9da4aa6ef06604c64442888222aef34f05064aa46c08ca0712e2e804e902ac18d8a47752d578567358f14972313040c31111a4b53808c1a3009cab3aa1904e4510b03d924b5a9d3bdd20c2da1d663a4202222222ef09740000000a957104a86cf1586b24602c20f30cad09564f2a4a77486859532f08a733824844444469e26ec88888891225d8c12015e54d9058489029ec2329ce6159da728f0d61ad24f2a5842444365aa3233381885025073179b10b6433a90ac79b8245616182598956c416984044446a8adc00000565acd15a4dce09e0310428490d2d59c26dd48e59698a615a09e183233374b6774445321132704b082895a15063442b170ca7328569ab63c6919a8619588124150000148000142000652425000024800024200065222400022100022888688922a2ab252c2d10b0ec668660b4402ed71290a72216d341438e4668af70556d9364f158f8d401108000911110112333032028633439c8c94a7a0b6504913312b899258647ab7cb202a6516458a756b9408ccc4cc95545489a516554daac0650299c4a00d558a28e9c25a12dd326e085e2acdade5d32501240001210002288829272d32b0a6670626eee44cd34030a0ea485728724ac14720f786cb197556e31994297058d380908000954555b1111b3334817114aaa24482807830c295660511a3420c354b6a982c749b7c8679a268a699c11dc9855689444ee956d5df1dd8d1100acc1b248601d55c5902d2725a0ea8631aca6e296610dab2700a40000a10002292464c4948858a2233355b55691c66a43301320a8b2770458926303a6a859c71426517a9c1c9b74b8aa015545520a1124d10516955a5c05cc120c989a55215180ec1e26ae9c4988c6de71e6aa1a303222216a51157991127739bb39846940a3c8054621b714327c9a7b6a81a6bc055b0389857920000004c8c4451152e5e03085dd8d1ab2acd65c410c059e5866291169e08b0e1654aa22ca400a10001288ccce8d9845929549ddd9ce114e4889218069431a049c0dc62cc8167311e6a2685116e72a91ade22e690222222217a738111111ab55698048309734696a21b2ac635015c89697b846c5734ab8597901223331334669444552747763b83592298401a5086712b0376b432059ac87ab98a41c2981cbaa5967c6a210888088bbcce41981198adc492a33a525853901309bacb2b4a6429d881c11d145e543a2e4c9082226f324a8aa62cce880281074a51440c2ae2408b7906d53692ce704cf37747001110911342ab2218b3314aa21980a281d3439c8135d2ba229b38d4dc10cdbbdca54c59e5480920a80000a40000a10003290920000908001149114000112000110800194686466c8ca4c223092b4caaae6eee050208d52f86ace330094070568b4a2d97049738730f5795793c08888899999aa2b33353c184b281a92238891ab05b55854c390c2bca52449534e43959c6044800044200044000000444445c98d972305518e520a9d6d89243041d6726de28c0de9214a0daadad0e2945e50221000122660662444042028e48a97796652b13496ec2b26856254930c80e75116a00ce702f0b4c0cf92c1c28aa9a3b8b999c233332d455b80c904292131ab3d1b82a6015b64ad0dc1c8a4dc64d625e3cb0242000252c5da222524b1391a3a1b0d8899bc32881044d3062da20b1ac3b2cc60558cd9d143de13d4e19d4ce02accccc77572c6eae2e908a80240566a8e4142ccf4132b171479383671388e9078486b18388ad554553cbb1b332920914999a2200b1825ac1638b5139d832390de2c9d4c65cc62a3dce425acf01480001420004524955555506865a09ccccccd1dd888a1906082a4040ed4c5e49d1e93168ca26f19862af218272ee5a70b228033744b704578885339502a961456119b2038430ba352781946c7ac2575ab688178c14895c45d10eddd9cd0ca4e200a601294d85849c49302e022684ea531a5ad61f16a6ad2307333511155467955244a222a6401908c8317220351452780c93a4ab65b9ac676a8b49c6b901ddcc445955528998e610e0d500a9424da1c49dd8514e8296c65124ae0e62f129b0ae2ce380a1000129ccd8cd12a51a4a4911090dc5ccc9560ad0049411d45a24d2ddce03140ae3298629d866aca5af2a16b2902333331a1a89b111113436a955279608640085731b4cb28241359a478954c79a65709658902222209eddda590cd55548c444ccd2d2a55006182d89c86615c58f02ac2e25528da6b126af10b1c6970a98 []
private def s1 : State := ⟨[4130,3104,800,4353,225,31],(readVec13 [0x12409104841900c406103041500a40510285880c206043011804a405102821408a024a0248121090448121210888424142091044,0x44222090a08484222108d006403081820c086023009600a805102841410a04490244121090445022411108842901440a10504250,0x2a01480a105042811404a014c025012209084822409120888]),(selectMasks 0x376ffc03fffdfe3f0700 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[3104,800,4353,225,31],(readVec13 [0xa2050b101840c086023009802a405102821408a02500a50124090848224092028484222109082828412208904281840a2049022,0x3041810c046012c01500a20508282140892048824212088a044822211085202881420a084a024812209083201880c206082a0148,0x5402901420a0850228094029804a02441210904481224111088444121410908444211a00c80610]),(selectMasks 0x376ffd03fffdfe7f8700 initialPairs)⟩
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
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := []) dictProof t8 s8 (by decide +kernel) (knownNil 7 0)
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8,s9]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownCons h9 (knownNil 7 0)))
  clear h8 h9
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
end SupportCertW13_H222c3

open SupportCertW13_H222c3 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222c3 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222c3.solveLeaf _ initialCheck_H222c3 SupportCertW13_H222c3.v0 L hsize hlin hL3 hhas
