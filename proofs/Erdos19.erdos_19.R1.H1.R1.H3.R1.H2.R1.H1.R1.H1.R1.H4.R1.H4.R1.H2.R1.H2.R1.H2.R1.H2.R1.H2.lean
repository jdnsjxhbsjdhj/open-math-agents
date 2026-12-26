import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Colex

/-!
Step proof for `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` (`n = 13`, 1x5+1x4+3hit4+disj+{0,8,10}).

Uses colex-maximal `S_13` relabeling and a verified postfix support certificate
(adapted from the merged `SupportCertificate` / `E19Mask` framework, Apache-2.0)
with vacuous cardinality pruning and common conflict-graph 13-colorings.
-/

open Finset
namespace E19MaskW13_H222b2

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

end E19MaskW13_H222b2

namespace SupportCertW13_H222b2
open E19MaskW13_H222b2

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
  let tier := if m == 31 then 40 else if m == 225 then 39 else if m == 1281 then 38 else if m == 800 then 37 else if m == 3136 then 36 else if c == 5 then 25 else if c == 4 then 14 + outU else if c == 3 then 4 + outU else c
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 1281 || decide (rank a < rank 1281)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank2_bool : maxRank2OK = true := by decide +kernel

private theorem maxRank_2 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne : a ≠ 1281) :
    rank a < rank 1281 := by
  have h := maxRank2_bool
  simp only [maxRank2OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h' := h a ha

  rcases h' with ((h0 | h1) | h2) | hlt

  · exact (hne0 h0).elim

  · exact (hne1 h1).elim

  · exact (hne h2).elim

  · exact hlt

private def maxRank3OK : Bool :=
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 1281 || a == 800 || decide (rank a < rank 800)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank3_bool : maxRank3OK = true := by decide +kernel

private theorem maxRank_3 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 1281) (hne : a ≠ 800) :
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
  (List.range 8192).all fun a => a == 31 || a == 225 || a == 1281 || a == 800 || a == 3136 || decide (rank a < rank 3136)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem maxRank4_bool : maxRank4OK = true := by decide +kernel

private theorem maxRank_4 (a : Nat) (ha : a < 8192) (hne0 : a ≠ 31) (hne1 : a ≠ 225) (hne2 : a ≠ 1281) (hne3 : a ≠ 800) (hne : a ≠ 3136) :
    rank a < rank 3136 := by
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
  (s.fixed == [3136, 800, 1281, 225, 31]) && ordered s.options && s.options.all (fun a => rank a ≤ rank 3136) &&
    (List.range 8192).all (fun a =>
      strip 2 a == 0 || strip 3 a != 0 || a == 31 || a == 225 || a == 1281 || a == 800 || a == 3136 ||
        (a &&& 255) == 0 || !(compatible 31 a) || !(compatible 225 a) || !(compatible 1281 a) || !(compatible 800 a) || !(compatible 3136 a) || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      let p := (1 <<< i) ||| (1 <<< j)
      !(compatible 31 p) || !(compatible 225 p) || !(compatible 1281 p) || !(compatible 800 p) || !(compatible 3136 p) || edges.testBit p))
set_option maxHeartbeats 1600000 in
private theorem solveLeaf
    (s : State) (start : startOK s = true) (valid : Valid 7 0 s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hL3 : 7 ≤ (L.filter fun A => 3 ≤ A.card).card)
    (hhas : ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ t₁ ∈ L, ∃ t₂ ∈ L, ∃ s ∈ L, b₁.card = 5 ∧ b₂.card = 4 ∧ t₁.card = 3 ∧ t₂.card = 3 ∧ s.card = 3 ∧ (b₁ ∩ b₂).Nonempty ∧ Disjoint t₁ b₁ ∧ (t₁ ∩ b₂).Nonempty ∧ Disjoint t₂ b₁ ∧ (t₂ ∩ b₂).Nonempty ∧ Disjoint t₁ t₂ ∧ ((b₁ ∩ b₂) ∩ s).Nonempty ∧ (s ∩ t₁).Nonempty ∧ (s ∩ t₂).Nonempty ∧ (∀ q ∈ L, q.card = 3 → Disjoint q b₁ → (q ∩ b₂).Nonempty) ∧ ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨b₁, hb₁L, b₂, hb₂L, t₁, ht₁L, t₂, ht₂L, s₀, hsL, hb₁5, hb₂4, ht₁3, ht₂3, hs3, hb12, hdt1, ht1_2, hdt2, ht2_2, hdt12, hs12, hst1, hst2, hall_hit2, hother3⟩ := hhas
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
  have hf_b₁ : label g b₁ = 31 := by change encode (b₁.map g.toEmbedding) = 31; rw [hb1_S, map_union, hg 0, hg 1]; decide
  have hf_b₂ : label g b₂ = 225 := by change encode (b₂.map g.toEmbedding) = 225; rw [hb2_S, map_union, map_union, map_union, hg 0, hg 2, hg 3, hg 4]; decide
  have hf_t₁ : label g t₁ = 800 := by change encode (t₁.map g.toEmbedding) = 800; rw [ht1_S, map_union, hg 2, hg 5]; decide
  have hf_t₂ : label g t₂ = 3136 := by change encode (t₂.map g.toEmbedding) = 3136; rw [ht2_S, map_union, hg 3, hg 6]; decide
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
  have hq_extra : ((256 * (label g s₀ / 256) + 1) &&& 800) ≠ 0 ∧ ((256 * (label g s₀ / 256) + 1) &&& 3136) ≠ 0 := by
    rw [← hs_eq256]
    exact ⟨bit_hit_of_nonempty hf_t₁ (by rw [inter_comm]; exact hst1), bit_hit_of_nonempty hf_t₂ (by rw [inter_comm]; exact hst2)⟩
  have hq_chk : ∀ q < 32, count (256 * q + 1) = 3 → (((256 * q + 1) &&& 800) ≠ 0 ∧ ((256 * q + 1) &&& 3136) ≠ 0) →
      q = 5 ∨ q = 9 ∨ q = 6 ∨ q = 10 := by decide

  have hq_cases : (label g s₀ / 256) = 5 ∨ (label g s₀ / 256) = 9 ∨ (label g s₀ / 256) = 6 ∨ (label g s₀ / 256) = 10 := by
    exact hq_chk (label g s₀ / 256) hq_lt hs_cnt hq_extra
  have hg'_ex : ∃ g' : Equiv.Perm (Fin 13), label g' b₁ = 31 ∧ label g' b₂ = 225 ∧ label g' s₀ = 1281 ∧ label g' t₁ = 800 ∧ label g' t₂ = 3136 := by
    rcases hq_cases with hq | hq | hq | hq
    · have hsm : label g s₀ = 1281 := by rw [hs_eq256, hq]
      refine ⟨g.trans (id13), ?_⟩
      exact ⟨label_comp_eq g (id13) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (id13) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (id13) s₀ 1281 1281 hsm (by decide) (by decide), label_comp_eq g (id13) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (id13) t₂ 3136 3136 hf_t₂ (by decide) (by decide)⟩
    · have hsm : label g s₀ = 2305 := by rw [hs_eq256, hq]
      refine ⟨g.trans (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩), ?_⟩
      exact ⟨label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩) s₀ 2305 1281 hsm (by decide) (by decide), label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩) t₂ 3136 3136 hf_t₂ (by decide) (by decide)⟩
    · have hsm : label g s₀ = 1537 := by rw [hs_eq256, hq]
      refine ⟨g.trans (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩), ?_⟩
      exact ⟨label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) s₀ 1537 1281 hsm (by decide) (by decide), label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g (swap13 ⟨8, by decide⟩ ⟨9, by decide⟩) t₂ 3136 3136 hf_t₂ (by decide) (by decide)⟩
    · have hsm : label g s₀ = 2561 := by rw [hs_eq256, hq]
      refine ⟨g.trans ((swap13 ⟨8, by decide⟩ ⟨9, by decide⟩).trans (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩)), ?_⟩
      exact ⟨label_comp_eq g ((swap13 ⟨8, by decide⟩ ⟨9, by decide⟩).trans (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩)) b₁ 31 31 hf_b₁ (by decide) (by decide), label_comp_eq g ((swap13 ⟨8, by decide⟩ ⟨9, by decide⟩).trans (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩)) b₂ 225 225 hf_b₂ (by decide) (by decide), label_comp_eq g ((swap13 ⟨8, by decide⟩ ⟨9, by decide⟩).trans (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩)) s₀ 2561 1281 hsm (by decide) (by decide), label_comp_eq g ((swap13 ⟨8, by decide⟩ ⟨9, by decide⟩).trans (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩)) t₁ 800 800 hf_t₁ (by decide) (by decide), label_comp_eq g ((swap13 ⟨8, by decide⟩ ⟨9, by decide⟩).trans (swap13 ⟨10, by decide⟩ ⟨11, by decide⟩)) t₂ 3136 3136 hf_t₂ (by decide) (by decide)⟩
  obtain ⟨g', hf0, hf1, hf2, hf3, hf4⟩ := hg'_ex
  have h0_in : rank 31 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨31, mem_image.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L, by omega⟩, hf0⟩, rfl⟩
  have h1_in : rank 225 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨225, mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂L, by omega⟩, hf1⟩, rfl⟩
  have h2_in : rank 1281 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨1281, mem_image.mpr ⟨s₀, mem_filter.mpr ⟨hsL, by omega⟩, hf2⟩, rfl⟩
  have h3_in : rank 800 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨800, mem_image.mpr ⟨t₁, mem_filter.mpr ⟨ht₁L, by omega⟩, hf3⟩, rfl⟩
  have h4_in : rank 3136 ∈ (J.image (label g')).image rank :=
    mem_image.mpr ⟨3136, mem_image.mpr ⟨t₂, mem_filter.mpr ⟨ht₂L, by omega⟩, hf4⟩, rfl⟩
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
  have hm2 : 1281 ∈ big := by
    have hr : rank 1281 ∈ big.image rank := by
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
        by_cases h2 : a = 1281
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
          by_cases h2 : a = 1281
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
        by_cases h2 : a = 1281
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 800
          · exact h3 ▸ ha
          · have := maxRank_3 a (hbig_bnd a ha).1 h0 h1 h2 h3; omega
  have hm4 : 3136 ∈ big := by
    have hr : rank 3136 ∈ big.image rank := by
      by_contra habs
      obtain ⟨r', hr', hr'not, hle⟩ := Finset.Colex.toColex_le_toColex.mp (best g' (mem_univ _)) h4_in habs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr'
      by_cases h0 : a = 31
      · exact hr'not (h0 ▸ h0_in)
      ·
        by_cases h1 : a = 225
        · exact hr'not (h1 ▸ h1_in)
        ·
          by_cases h2 : a = 1281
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
        by_cases h2 : a = 1281
        · subst h2; exfalso; revert har; decide
        ·
          by_cases h3 : a = 800
          · subst h3; exfalso; revert har; decide
          ·
            by_cases h4 : a = 3136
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
        by_cases h2 : a = 1281
        · exact Or.inl (by rw [hfix]; simp [h2])
        ·
          by_cases h3 : a = 800
          · exact Or.inl (by rw [hfix]; simp [h3])
          ·
            by_cases h4 : a = 3136
            · exact Or.inl (by rw [hfix]; simp [h4])
            ·
              refine Or.inr ?_
              obtain ⟨ha_lt, _, _⟩ := hbig_bnd a ha
              have ha3 := hother_3 a ha h0 h1
              obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
              have hA3 : A.card = 3 := by simpa [label, count_encode] using ha3
              have hc0 : compatible 31 (label e A) = true := M.bb _ hm0 _ ha (Ne.symm h0)
              have hc1 : compatible 225 (label e A) = true := M.bb _ hm1 _ ha (Ne.symm h1)
              have hc2 : compatible 1281 (label e A) = true := M.bb _ hm2 _ ha (Ne.symm h2)
              have hc3 : compatible 800 (label e A) = true := M.bb _ hm3 _ ha (Ne.symm h3)
              have hc4 : compatible 3136 (label e A) = true := M.bb _ hm4 _ ha (Ne.symm h4)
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
    have hc2 : compatible 1281 (label e A) = true := M.bs _ hm2 _ ha
    have hc3 : compatible 800 (label e A) = true := M.bs _ hm3 _ ha
    have hc4 : compatible 3136 (label e A) = true := M.bs _ hm4 _ ha
    have hp := hpairs j.val j.isLt i.val hij
    change compatible 31 (encode (A.map e.toEmbedding)) = true at hc0
    change compatible 225 (encode (A.map e.toEmbedding)) = true at hc1
    change compatible 1281 (encode (A.map e.toEmbedding)) = true at hc2
    change compatible 800 (encode (A.map e.toEmbedding)) = true at hc3
    change compatible 3136 (encode (A.map e.toEmbedding)) = true at hc4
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

end SupportCertW13_H222b2

namespace SupportCertW13_H222b2
open SupportCertW13_H222b2.Tree
private def initialPairs : List Nat := readVec13 [0x40210104081040420110048014006400900440210104081040420110048014006800a0048022010808204082021008802400a003,0xc04101080440120050018102041010804401200500182020810208084022009002800c2010808204082021008802400a0031004,0x300140060048014006008802400a003008402200900280]
private def table : Array Nat := #[0x89cab57643120a89bc657431209ab8c567421308abc9567413209ab8c567431208abc9567431209ab8c567432108abc9567432109c8ba57642130b98ca657413209c8ba57643120b98ca657431209bac8567432109bac8567432109c8ba57643210b98ca6574321089cab57642130a89bc657413208ab9c567432108ab9c5674321089cab57643210a89bc65743210cba9876542310cba98765423109bac8567413209bac856742130c98ba75634120c98ba75634120cba9876534210cba9876534210c98ba75643120c98ba75643120,0xabc8967542130abc8967541320abc8967543210abc8967543210b89ac657432108c9ab57643210c98ba75642130c98ba75641320c98ba75643210c98ba75643210c98ba75642310c98ba75642310c98ba75632410c98ba75624310cba9876543120cba9876543120]
set_option maxHeartbeats 4000000 in
private theorem dictProof : DictSpec table := validDict table (by decide +kernel)

private def s17 : State := ⟨[3136,800,1281,225,31],(readVec13 [0xc406103041500a40510285880c106043011804c016006901420a0850228094029404902421208902480a4031808a04442211104,0x482240912088844222090608284122088d006103041810c04490244121090443021410908442901440a105042501240910484190,0xa805082821408a02500a601220908]),(selectMasks 0x37cfcdc3fffdfe7f8d00 initialPairs)⟩
private def t17 := readTree 899 0x2210006208012204040ca49482000c81002480808194a5000024800024200024100024040024080024020023000022800022200022100022040022080034a0a40010a20040a1010328310004308010304040ca1240011220041210103283200003100003040003080002a0000290000284000288000510004508010504042c8911110b1a30988c1a4aa41c0338038b145300ac913c6511c4a2d5bc9b5e228aa61cc55a4d65b9ac2d520190000188000182000150000148000142000144000e4d11088888e5cd555e1820c0045492a48252e94514a0de515aaeb21d8c4dc5a2ae5a2691ddae5841900001880001820001840001500001480001420001440002880022840094488888c4444ccd5e611199805400d85c98840e91aa0ecade16a53325ed2169226adf1652dd5a2a6700c80000c40000c20000a80000a40000a10000a200072b2622222b30444494e8500c08e2f962556f46c420a694d1312d486a06d0b3530a186a771c261111338a2233adc0c30943952a199bab3809802cdd10e40249a391da2b165d448bd2cb5e40bb55cab1e4d43d5db083100043080108a1240011220042290a20008a1002114885000484801089111111b2a1999b2a45c8ada23a00c0038b2159501a54e19c92b4be45d528c5b4bc2628bb5cc532e5be5301900001880001840006508888904451190ccce1640580152084b0c411cc9294ed619ea719e96272e99e54de8661b26e582440012420040c401132222222a666a8ab0910f24068010ccb626260b50c4b3094ed738509724f4af24956d86f454592c2aaaa088a22411b198cbc4d2300900194aa29b8825ab3d9e644b5d13c13dcb6555a342938cc31d44f04444ca86a8622226e91727998ce114540324d924d62a2c24ea61712868eb41130696f20a8ea15193c13899930c9111224a63b49b1dc355aaa80a803a2a51e1e011aa43a1658bb4d448b453d9b4d5c28c5cd6155d60909200089485100044999999bbc24911110888b53b5ca80a00428c3989b86392b211dab54c26625ab54c534c5bb5e24a954d10aaaa5088466622d112af402800ec4e70a2b4090c686f452e796c30b296536951624d352d5242aaac1221919b08bc3c22809802310ca28ad02539d1a143b0dd499453cdb4395ce34addb3c90688883066650c50f02e8cf32aac02601244a5290940699465362ead314d16b582d94770f42caf373c11999ab911222258dd343cc2d32c8090031b89a1dcd01266122dac8c353b3c28d4e44e32c54bdbb450124000121000120800120200120400120100114000111000110800110200110400165052000851002050808194188002184008182020650920008910020908081944280024240084220206512200092100212080819355551111138693444967202a800245b5195c146941638974a5a86c9b3786372a9bbac237863719c18998515111625628dca008c00c5e9a5926ed26698551caa3162c85a9cad631cc60e9d6d05650785aa44441222278519b333012300467acb4235428295761a89b18596b7a958b7ac63169758349a12214001212004222226aaaaac94ed04f0ec6666024800582332b476a676b4d70e492494ed371728d18e4cf831486b385439a0888b3331112c5b98090012228e4c0b1a3b31255abc49d5bc1cae1bdca95ce2d3c9b490f0a6888824444f2b436ac6024c0128d119684748a522eb53076b4c2f7874af712d9826ee692826156341548522228988767563ca4401200237b68ca87648824341a9bc551697a3b153c69ba49a75c93ba610c990c90c84446001e5ec92d405685a41581e15e2e46f11a0288d0c9ea5a2c92a60d89ce8e6e60418800218400845092000891002114f2d5442224444e90912c2aab8746028a0066543224b0a56868f194d7396f2c715516ce9390b96ecd8748330912438a222199dc2913809801ab2a12e5a135211bc0dd64a8bd44ade30bc9465453cdcd4a0222690b289284444ccc74eb30ea02400468c22d9496cf448b12f67586b92f57172e3072eb19686b3c532224b12b99998888b234392bc2809801950da0a42b4ab1c2d65c93a13245cd3bdce3143d4dad615012100012080012020012040012010011800011400011100011080011020011040016524148002144008142020650620008610020608081942880022840082820206510a00090900210880819448800248400848202065182000981002180808194882884accf9333274f402600714932c1254a8d50462f50b6b7824f082eb16d44f96c264a84b2c4cb39aa2aaa433911100b80290a4ca84614149a0c355add6209bb3b18c5a553b59cc211d48088884ad1306666cef602600622c8f00752a50e84caf5173758c252ab2516d95368ea484b20230400130200422920a000a09002110662663111133301485328b61017306b6409a8475c2a975248b426a5897579a432b78809cdd4444488188004d195f1c40a610a22518d6ae4da2915cc6d5e2a11895169f8433334111444012002328431310475a56b75896ca96a5827b65ca78b919647968022114e4888a51c444409002da58a148246860552b1acd5dd0e99624de2d9255cd284f228277674211112222333c5896ab01300a452718102bc7673b865a94c69a8b4c54679c85aca395894b9e1545525865110cccda5da15a9d004801088d6ea4114d54f05daa2f0ad865e0ab05e2e9a5a131ede8e80428800228400844cccccd2a1999e8554ac99555e25810401c8b0c9641964cd62d287225e692dc70a86521ef071a2adaea906666111543332471584769012003328a6b610785b397948b52a2b79a4c55c649842157c9ac94106200086100211485100045080108a4428002424008448ccccc99508889951ec5845216c05c016064c7280a28ce4a99225ef1d59066ad929ed6611f25a8a32882333332546222254791994560170068813399a02ba3297518b49684c715ba465c7a57a46ba8b9808ccccc9950888995145951a405c012604cd6280adcca5586311ea95a6e31d92b0662edeb262e605155481344422329369867846012004926a53ba0457524189a63b791875b6a731c593768ab89b9a1555504451121c8ce1a69a5d900480114ac54e04114d4d29a71eca0a62da8dcc99e62e9eaf1b266848a2aaac2c44667752d70eb4ec4888026004f0f8b1720548a682cf2571502cf4b729456d8d827373194428aab8a21991b3bcac2a20098022b1312bc502539a5b8b14d448ad5c130961c4e4dd544c708290004288010284040ca0c40010c20040c1010328510004508010504040ca21400121200421101033071102222d4a4cacccb146024e12830d0341660c96ea552879506ae526ae92596b73886e4d35303993bd290b1ca088a22009802c1338a524bdd49b2c496591c52b4bd93b451ae0db1a4a6471531569024d0e2228ee6666024a0c65142f8e060e6a4cf691373588a4c50a92d75432ca88a728333332c39c1a20888a223ad2cba80900191db0a0a6331ac2b954e5e41d4bd94bd2dc163d4dc22cc4f083100043080108a78299555a8cb41111444433337c20120036759141453943ca879b62a89b6c27bc728a962b6a85736a021998524aa5d245154e0cc04941cd899a6314008d4521da6c6acd1ca0a5c6a2d12e9e56a3811111b4cac900000a9b473732465286983751014160c77b439a82b38259ca4235ab25c4b9307981052000851002050808194188002184008182020650640000620000608000610000540000520000508000510000a20008a10020a0808594111136668a27994aa76012002511a960934bccb2597834379845b268b75a437a863c5b4359403200003100003040002a0000290000284000288001c9999b0890a222a880a0022939a98821b2c64b543d954133ce5b150cac3c3cd1a153c31244464b4eccc82222888f16b0ea02600c84443820c928c6af13758b58f67312f6b158716a6f2f153c20c40010c20042290a20008a100211547a5a84c948953111133336487012009265a1130836798462ac5b6c475b2a798cb2454b78ac36b9e1dddda2054d04454d199980480168ca1c52019e58ae4e9712e7114e88c6dd224aa115b263877776888543111543666601200694287118067a6cba435922a9354cba2c593b431b54c88e11cacb48b9c1b90c4222532cba8098052295cc3601a3e28d14365c90abc1b3d2a318b4dd115e4b14e952eae222a8cccc02406b1064f42392c0c53068b6f4570a9276952e4632896d04480400460000450000444000442000440800315808003804008452482900042880108a418800218400845092000891002114288002284008452d089abba3d2aa94a324c321ba29b809001450e0b82a5e2bb592b50c9c5e249c5b151a3b495465c49b3d9d504444472c2a67072c8ac2eaaa0280084e6516a06b35964a832d50e972d62e950d0e6373578cf159382caa088d2221399b1b1bb2aa8090009342a5882529c4a1ad1339cdc149db453e44ba553c594bdd4e08cc6a2f744f104f728f06666aaaa8802400258cd30a1068ca672b654e33184e319734f793495698ec86b50244b1c3da25d3911088baa9c4314aca80a00398c98d6022912b294341e4bdd1bd49365a35d3cdb0c1a42dd5084900044880108a14400114200422aa868a058ce5d11219ec88954c064015f2a90d40ca10c89145f1a126e05e71ae9e4ed9722c6198b2782331368122244455785960120064354389a02ca34b2486197bac18b7596a71ab369572a9c9205544a510c8cdda19591004c02149a55d2812892dcd284ada25449a9e4e16461a9eea6e2640989561a33362774174445ab58601300322499171034a64875a628b7c9527c86ba1a695bb89425b9c120c40011284900044948c194ab91114aa22b8a99a9b33422280a0031e11d55811a3259a32cdb8c655ac8c3d60d644bbc652dbb6560ec26ecb308ee4a44a886746f34caa030010654568980e6a4e64c2cf35178cb62932358d12378a8a7544444344891121b1c8cc9bbd5c29abb80b0021a5944c3813e2bb9e34d0a9da0add315325ac0ad3449d15104e504ca6668b18a2230d45332acae802600648284372070ab2f934c4f93690b68ed94d158f74f0d3754820c40010c20042284900044880108919e1940d111143225b3ca21d63cd2aa80a8009ac1da58122b3a1a15c0b4bd650bc64db354e39c5bd4294d5604cea4ce244446692922accd7510880260148704b32204c90ec702d794b0eae317395758ae92e6a9974402aaab9b1b119150d54ddc63aa11c5809323d4402d4ba85915d92d5c8e21c09b423ce1cbe3209e4a54d20905200085100211483100043080108a124001122004230c634eb56ea8aaa79982d1110d406804e172b3595789159076f0252c4f4c68328b264ec282d2a4a25443b3c350c14aa08a2221999cc0090011ab38ca252b9a29d42cd9632b4dbc510cbd35dc0bb5461cc12ccd228f510a2f4aaa668c884e4024006470d4c8a884ab0753836d0f952e31642a97396d8f52e713c0889b4c222223ab3ab1c34bac91100900411d0a0d5ca92624cb1d5c62b4c63d1d9c35ae53b8b1229d01252a8d48c709030c888ae734556466602400ceb731149468791428b6ed84ac25314e438f67922af676b4c20c40010c2004228829316d06e6662f310d288444aaa02a04c07686f50488a4a832f1974d512e2d973782d4e6f4b8793440889b42222242bc349b3dc2911009003129d0a0d4db9425db1e4bd29c32be5cacbd3638d1229cc09052000851002114aeeef3433650d890c289692cb4ab71446660240126ef892188a6a4f43530c59762d591254ca3169966aed0c8764228aacc34db230b999c2dd22431100900192caba1859a293e54c3095be528c3cb0b5c6524bd42364d0051752f182766642228acd72f0444ec8ae02600a935224c06c4f079316f48acf72d8a8774e90a317344cb95420c40010c200422aaeab690c973662226666e90d1530e40240084aaa238166ce772c8f14537908f34caf504d2982d950794c091111cdaa0000329b25d88a1abc8c54b9511020423883da9b265c554c1dab2344a89b1e01e34c0920a400112ad2c890e84550e636e6666a9990aa52e8ccc02400832c356046acb86c78f4a5917391722f490f3484f4b316795681291b4451323cc08c9999a32aa92333a58090038ae18cc031c5c31da955ae3ca23b5cd3cd2144d0e212e555050d0f2d48ab2d478326666a8f0444f48ee0240082ad12760a64f0e46f537828cb6c3513895719518c56f8b5824188002240001a6da1a904444562ad51808890d5e4e0a4e9c04311a89c5c9c2e9524e32ae4d619195302c72ce15a980788993966011144485a75679301342255268181a3400bb653987a5627ab943c3768ab98794a98154d5f1d25c888445928d6e08e0dc064011961d44702688a30a29da6f10ee14e91a6de5072d8e9a708c00008a000088800088400088100088200062b010007008013004040ca48290004288010284040ca0c40010c20040c1010328490004488010484040ca144001142004141010328850004848010844040c9222a1308d91113399bd528e32480980345a5208163a91c4990b44b9ad9bb44de2bca2d45e2dc8e534553054c30466724444888b522aaa02e0086a5190604a6c769282ed573918d72314f79034f2d52ea8d738088c5b952223199bb29b5392c80a00192c0d8d821c321e1c933d2ce453b44ad9492e33c5bd0e2a4cf085100045080108acbbacd40aaa2911118e09999ba4c00930421ab8b8ca99011815e4d5a3438d365c4a5b4d4262b5c63d6530230e5548886c72cac664af0028006e4b632d40871868754ed12b652cb44f1716e298522b7192c24248002244008450a20008a1002113333317957622244961944475550130052b2394a084c325825a17bc586176a8b9c7918b6ca6487abca2044599950ccca5d95d1e20048014c9cc585826e0d18e0a2a5d6d26de290953055ea8b1166a4866641113335274b8774a95a9385016c032281679173b063073b92874a542a9b5c85b94c6a4c15ba9e10d4dea1291888a04448d966ac9d8050029665cc47010e108cb21d72ca9aea559e1162ae5b1d86e2e8041880021840084509200089100211485100045080108a44280024240084491150a9c4888a9ccdc4545991804c01962d0518099e48e4c8ea62d5f31ea60ed685172259e62b2ee801111125472222543bbb54390710a966021bb9520683218c587349a6478a359473ca873549b696044444950c888950ccd90ed2271e958020486709ea2e0a116429b2cd1582de9cd26c15a5ed5a58111a27a44426335a7537568801940362841a1ab4307b038925836a75729b8c66b1549257c9ac9804452495112098ed5cd4e166405800dc9d0687010ed928e566da9ca24960da9ed49e2b1a2c52a60442ee4ad85244674683508890e4aaca026016870cf5580498e486b2ae36d518c4a3316f5316c37135894808c132a249319a9a9bac4400a0033a13d8d4e023c1a1c412c9b53ab13dd6492b0cd0d4ddc80a04445d50e0958acc8d519aa65edd59c060010ca444db021aca4ca55e9a5322949d0e2ddb2952e9d672e98211147222533368693a75a2434901b005c57911624027c36327a8b639587a49b5c4bc8a6498b89a105200085100205080819428202014202c24800224400824202018202c18800218400818202126280058c10004c08010c04042204058910004908010904042084058850004848010844042044058510004508013c8c2b8999891101a80121c53995d46329248b9945354b258ab8ac34ba533dca28c3420000076999982222371124a6864864ac190d2ae002d30d8e234646e957129646b52e6ea49357054b6834820c40010c20042284900044880108b330e5c54cad1998be3946594c2881a82603cb19dbd3413cb1645a48d29638c52545a12e0b190a2bd0114002c60800310802d10202c48800304802d04402d04202c42800302802d02402d02202c28800218802e18402de655d94654dc04900c8ca232596818299246e0d4854d9e521ce45315d05ad1e011112324a70000088854c332432561a8695971104c860760b7253ba49b37259a42b958aa724b389c1052000851002050808194188002184008182020650920008910020908081942880022840082820206555551a1f1a5e58c4444cccdd92004802495444c24e10ed6521dae8b21d8ab12dad1f0a29d22a6f16a8811102a5544465a333b52801477832110956430043b7296c58a2b59a8c6bc2a8769a68194992086ad1e1588888c598cccd5d2656004801cd2adb1808e508ed1e06da9461ea56f2553061e97269e2680484900044880108a1440011420042266466f0caaa82222888ce4a02600a85063220a8c729252d0f578d0e557876c4f9314f6b4d152c23a540ac40d2a333300901b4993a5a653004b30d41cab9140baa5198cba2c152dbdc312f2e4c2526022200064ad928329057168e202e80ac6f046d74b34c46b6f126aed46ad440124124bb0899990b42aaba4191100c801aa2dde1081a9319d238b44dc4a35be523c5635c8c5154a083100043080108a124001122004228909121a958a60c4444cccd521dc9c048014e5905c420dd13265962f0aa1d26ad5a961b26c8b1e96ee88111a24a943432000432651908b5371158a2b050673948267a643a7829472963b8906b68c09e94850c8888e46155519a98ccc05c01a250b2d4c094d8d9065ea2f1d06a272c5aade6ae151e66845773a6a6241111397ca65444222012006885b717102343269ac5b86756a839cb4b89a3ac537999c120a40010a200422906200086100211484900044880108a42880022840084545caa54a912b4ac3b0b9999e220090050ddb9e011c211b39a2d620cc364ab43dd4a893b544e5d213d0046a6422c44528cf0a2c7202800ce567462058ea4931492d0f56b286b50d6ad23094f39671243b529c299140ac2221ab980900189324e505a32dba11c28bdcb539ab0c4dd43a1cc54b934c90e6f16728ac444c226a6c94e024a12256e2d6f06049804eb8d429314690ead313568cb9350752c42ba2d3114ad340bd199aa22233c0090020959d4a011c5be1da428cbb562d4b8e3453644bb59ac9650082229578848eab510c6666e978a4c025206ce230a728740900b99536ca4f5698e52c536d8f50a3051443c39ad4ba11288889aaa34b93d121d809004b2440d884ab65ba953ad931d21d32644dd649ac3d4e41dd20a222f0cb06f169090d2864aaaa87734c0340052423168152ef8a76a8e578c755192764d84f4c6936d0995024188002252124001138aae93151730e4222244448888c7980260086aaa2281658f304c8f30d7478d13786f50ed526f2cb565480cd8a5088e6604db000052a512b9c943d13219e02a0839e0852a44b95b452db3bc25a90b4c2db4d193108cb2e72e6422244448888ad80260082e6b0254085910c49930ecb566f36ad9526d56af35173808889ad4a3800002cbd99511a13ac30c4492620805c54a1b885e1b13ad4d21b4aab11dbd2b38e64e04cccb4956a72422228aaf15924468602600b0eccc2820ea5277384b73094ef50939679750692ea594020c40010c20042284900044880108a428800228400845088892a1911000235634d621d63a8dc1ce10b03b92030bc03e2dc54a1da52cc1b51acc5b20118b4e04a2a502e444888f4d2666028006ca4aaf860476c4908f03572d942d12b6e2f73518d8931c38c3d321aaab3321bc14400a80211948b0d843cd2b2c5b89924d4514a1dbbb5621dd2a4c70222a864864000692eee6d24a3751138ca202f6ae00ae04487934d14685136c6536d14836d2425aa597945527637173333546b46012809142aa739853605039625b148cb781c29448ca76bc9ab9a25915a159c88a9e0cd111004800c654966ecc28d0a0919685e2ce99e067166069d99ee285355a9a6294211114796768322387013006768551210692a9b468ab374523978bc4a9ba72384b589e1290400190200390100332a2800022200022100022040022080014a58080038040098020206521440018120038110038140031240018220038210038240030a40010a20030a1003b2a84000cc1000680800e80400e81000c91000484800c84400c85000c85000484801084404308888889c2c1bab9a2205100214b0ac3c4ba0c20d1a13dab5d61b14a9ab44e13acde5319633ca0444444ca906666ca94230a9002600ee366434752d64534d296af10acf2957290c36b490b8d2af9380a2000c09001c08801c0a001892000c11001c10801b94a84000cc1000680800e80400e81000c910004908010848024844024850004848012ca3313325a7444458701306280893ab40b74384a59718265a216739175896bab916524258c0d1051d84ccc04c0090951d260d94eadd9c6268945a895e62449aa15296e6271f821100912444444a8c6666a9143028c026010ee2a643274ed250eb6d491329162cb48cb7357528ad4f92811111132a1999b2a30c32a5809803cb8d19351dd4594e30cc2a5b2cc5a3d2a638cd4242e4ba4b0851000604800e04400e05000c49000608800e08400e09000c290004288010284042ca21400121200421101032b5086930c4aaaa44446eeee0c200628e844af258ab16d52839512c83672d039674d9477128af734208889ad43911123b54c2809003498c0d595a5119acbe5345d434ba2bb2dc1ca2bca6421ac90288003024007022007028006248003044007042006e54440c13561d9bb230b211123c00a984aa55c3519033d93253e2c9a4a8de3a640dd4b0b9cad3c94d04222270ca44448eb750c0240068e63037258853314f6a8d4d0b8f72eb388c70d752a6d1824288003024007022007028006248003044007042007048006148002144009451998e9e61e695504444ccea61ec0480149a18470d1c98d6ee95f21271e292e4aa5ee0b12a4d9710d688144001812003811003814003124001822003824003724af11696446868222286c98aae024c10cf75022480a606a570b2f59892f46d09358d6f66b04753380a2000c09001c08801c0a001892000c11001c10801b946663a79879a55411113336987c01200523b8611c346235cca5748b9978acb42a97b82c4a96b4359e10a2000c09001c08801c0a001892000c11001c10801c1200185200085100205080859442800242400842202065508001982000d01001d00801d02001922000921002120808414111159764444333301400321815942a93c43675a9b862c8b6275a679b852c5682ab7978e0c1000680800e80400cca0888acbb222199980a001910a8dca3a1e41abab4d5c15c63152bb3cd4295cb45ba64402222266664504e8ea8e48cc06200eb4783264cb0c42ed29578b1490f378b7184b4928d192f72c0a2000c09001c08801c0a001892000c11001c10801b9482222cea88886666a4d99370f2d0028006443239096b46874ed2574b8aed15924cb1524f712f6caf4000000218911121899ad1a4b281434d395853958a3032a0bcc5d09ac5a3ce0ca2b9c1ace6481140019140001110001108001102001104000c5602000e01002600808194851000604800e04400e05000c29000428800c28400dcaa10003304001a02003a01003a04003244001212003211003214003214001212004211010c2828884eb0e66672b160260cc6148ee6152f2854a291782b3164ed302d4ea517922a5484b20119999b2a3911132a3a8d2a3009001c40c9d515be14d32a0cbdbaa0dc355a64c32babb4d2245cc0288003024007022007028006852a10003304001a02003a01003a04003244001242004212009211009214001212004b34222246ec72d06888030a0124a228f59648ec74f28b172a7450c6c516af5506cf285914108804892333335462222548a81165012003677143192a9289587164aa45b87c9564a89ba954687c9009984ce1c488891111e94ce404801a1196cf2c8d093205e56e85e296e728654dda1ea6126e484288003024007022007028006148002144008142020e491511269d88888c4444cccd92e40480118e10448dcd5e5a2d6b2e9d627129f255a2d5a6f21ea62a781440018120038110038140034332c2b2f0266664888e4244a31208c60b6547296641358b0ec37302c4eb4c315378e28eb0cf593024288003024007022007028006148002144008c5095125649609e8c4444cccd119004a02a59d0470c0c0d209699f2c9672da1d619f2caa2de694eda78144001812003811003814003426711162725688c2a22cacc4a70028e114ab70232c009336e995058ca46f74f472595848704f7300a2000c09001c08801c0a001a12ba7b5812a2539531336555724a019603842bb38250037158946ac9a21746b6147a8b9ac782649a22040322800022200022100022040014ac04001c0200422921440018120038110031240018220038210030a40010a20048246666ca8e44442223280b611680ed2b97430066b2572d85224ac8f58116a0d08f589140d6eec74985034c0a2000c09001c08801892000c11001a9448888aaa444466674c32f154f0a024006ecd886a54a9046830ed93574f032d7903396b36298cb573c114114889999ab23320b2a80b9802b1399609aca3d28cc525e3944a655b4250bcdc24b55c80288003024007022006248003044007042006c49191059c8888ccce60455dad5d9004800dd629068ae50c8d1856269ed59ea12e65d96f2a2722b16e804851000604800e04400c49000608800e08400c290004288012092ad2c0bd911133d89c4ca22200900241d2dc94b122a0c3cb1d5c8e1d433b38d1adc32db9d3a64d0288003024007022006248003044006a49a11a5448888c444cccd25580480114da18688dca5de52e16b2d6a1d9269d52605ae1ea6ea5014400181200381100312400182200382100362b08b0e8d28a6422244448b0c02601124af0372556f2ae978d4668ad2f148d07572e2c76d592824851000604800e04400c49000608800e08400c290005c99b1bb4aaa912220ca3bb419980928010d1ccabc2b9d91e3c50cdb2358c564ae21352355c3b45cd1030007024007022007050007042006a5e54d8596196104451110cccc04800d89d4c46d1eea50dda26c96a164aada2b25e1d67092ae501440018120038110031240018220035266c6ed2aaa44888328eed0666024a004294732af06f8476f14338c8d639512b8548d174eb172c0a2000c09001c08801892000c11001c10801b1344406777222210210551044369b849aa34257532772469180ab5b605891a76180916b80ba9422800022200022100022040022080014ac04001c02004c010103290a2000c09001c08801c0a001892000c11001c10801c12001852000851001850801d954200066080034040074020074080064880024240064220064280064280024240084220218604445259d219c88880600099444a632d1e8c95d0e6d61b29914ede99cf25521d14e9a4e381111154372222543983843597c2a6500218929a8b1183570a4c67436805bb367054aa74b83696051000604800e04400e05000c49000608800e08400dc9a22a4b2999991295b0dd32c2b3a4809002438e25d1ac99511acb65bd45b38c54e4ac38932344d65bd10851000604800e04400e05000c49000608800e08400e09000c290004288010284042cabbd388c49b5b2a48c11112534009802313be0b12d13b29a5b6449a54dc2e4c0d639a8cc1ad25e4e0288003024007022007028006248003044007042006e5e46ab04a0e15d89990a52c96004c01a12729b211eb28e455e8ad44920dd8496d24f0ae0d5da584851000604800e04400e05000c49000608800e08400e09000c290004288012894cbac095129da9899b2acd12500bb01d25c9e12814205d0ac25b63b510c239e0a3d434cd93ac34e0288003024007022007028006248003044007048006e66e569e9e19d5044451110cccc04a000c996444d1a7118e29ee54b19e0b2d69d668ad9d7225258144001812003811003814003124001822003821003726223374694eb0a8caa4444866602e4118c822b2640560a77890ad4ee8d37914952ed79114f2530252080032040092020206544400044200044080044100021492c04001c02004c0101032920c40010c20040c1010328490004488010484040ca144001142004141010328850004848010844040c9111111d2a41999b2a4208d0c24a00b0010e290d01a5b99c9232ce45bc2dbcb5632540cadcc3b5ae553e540222222527084644c6cb0468aa10c0032af225204b58c4d9516a86ec748f39751876f2868f4ca8f93c1999aa43c22aa11115b13b2cb2850801089c9d402c1ab92b213d4c5a565b38cc3b24de0d4a5b1ab450152e264d6384444888b92ec66c750d6aaa02a0069085598046a8e842d5316f9962f52d142d12f66cb6f132775c11111133ca2231ac18888bb43dad1b1c2ba00a00128e510b8249da412b3c5e54c65ad349dcc3e532b5d21e1d4d908310004308010304040ca124001122004121010328510004508010504040ca22220bac99999b08acc3ad43a80900192420ce1a5e1d28b3c495cbc15d2b5abe53448c2d35b93b4d00eccd22b2e450b02888666602480c64e0d32806a462eb70c558314eb370b436f929174ad299283d1d24b0a4b64888b23c91112aa809c029240508ca85294a33d5c19ca35c63a339e54db42b9e3d94f022224ec8ec90ec8ef316aaab295895602600a64302f58b852b4ec71256ec49707589752d073156d88a54c20c40010c20040c1010328490004488010484040ca144001142004141010328aaa8b6cf14d308622226666f08c0240064aea221674b930cf285788f0d9356d08538f538d14e4b4774832b304a90a2208899994c280a3bc190230d321802bc9462d592d5b464d144dbae58b1ca2c1ca04d14a5708244446222aaa94d3066602e00a6f72a2204a6c5174d8f2890d7538f8f3490d6d3068a58944123b2adb899990c30aa3ac3d91124b18098014b55a8e01a11db5aa44e50bc4ad5b28bb4c52244d393d6530906200086100211484900044880108a428800228400846569551da1da1da0c4444cccd111004800c95144424c91f2d21e5aeb09da2b16e5a1ee70a9a2ae564f29066608794355578743a9866015324120567b70a60b563891a4b22784139a891c37b925849ab940444550c90c8002ddf1a490c95c320641605de946d6c09d2cea25b0d0a5aa188d226ea98c49a66027774a8b69958531b9333344446b2012003186475c09324754ca8196b2a8cb15262ba67c79586a53aa210a20008a1002114482e84b14444a74a6270aab12802ec09305487784a06072eb122d9778c3094e348f36d958e46d738091110a18088a1804c9aa63cb6414d95293bb8e040b022b59d431dc5202c01a4b2d2d1ad480aaa8eee890462c66b2c9402401226508aee0870a7450374d9392d03744d48b16ad2e6d31c2234669c559a821111468437b22234501500273a8611058255a7b9437c869c6487b3489ac2c94a6b3b7a42dd955c48910e858a16a55dccc04c00a111254a40a8e91d5e45a2aec55a9e604ef21b1589aa258222226c76594a43111175876b2333945701900284462110ba3a3425679acb87a64b589a9b5786cc735b38aa1062000861002060808194248002244008242020650a20008a10020a080819442800242400842202064c4444e2114cccd9d1489a0b162405c0188644a00e92f324d591eb26d1eda5689d2149aea966f1d22a8800000747152222431c9a534b65028b97280c7a2b166065419c37a13ab84c9715439a84539817980599e1ddc88911106ad6a4e248051408cda1b1d0941011de0c65aeb16a46ce06a6ce17164aa18a68428800228400844e2255a8715555111cb05c888b25a004c020992e170148e55186f299e4f2a45d8ece6dc632a5ead2128815465a84443533835358247019003262647ba0457b3a76812ab985391672194c56a81b97a92109155ea6121ea598444566b088d90ca1ec060014cae9444215ae2ca5d08eeb1aa631cd7269ecd9119f24e6b04b010007008013004040ca41880021840081820206509200089100209080819428800228400828202064ccccce5d916a9148889065d569c04ac0d840f26882308e1ed0725a5a071ed1d2562da915daa32562a8844443915b33327775a1589301260742ac47c3030731258976a26a915b885b1a6295b689438b96095554844448888d29a618e1ed0d80680115e2d44491cab19e6a32cdd20dab266d1b20de9ace54e72804222128674443333679a5cb465967cb01300482532aa45c732b81697a5a6c71b9817b95a86614b59c98a6106200086100206080819414444bba7c837619384767555522220150042574ab8592739416a7cbac91368a7638cb91cb8369a826a60890889d65d68460549ecccd921c04c0090d948468e9a1d5926e99692e24859e26d5262dcf1ee66822222569455463474bca8523633748887770130029152c95378b7a4617b8c9a38416bc64b1ca9569ab5278aae1062000861002060808194248002244008242020650a20008a10020a08081944280024240084220206400001d0d99dec50c8471cd5ae200a58259e95714211864cac4f2ca528ca9c532504caa25d25022222555536663111793072609145524560b101b9c784a3379a48bca8b379c46381a4b8c0446565d9110ccce5aa589405002dc88c6250d10f2166e989d619cb2ad9eea164a5945e1640873a8499c48884321111ba59c5a07300a25497198c186c3486295bb342756a427ab635716539b9a121240011220042223622444888cac67534e33070e048002cea43449088d752a7196e6a36f2d9712a6f95264cf19300328b2d32b9999cbd1142c400da20191158544c398230cbd2dd2b38de48bc4a640ae3b1c70000086486422224486f3552eca0d037306a04ec203508b734e746f0b38865294f708b859204a000048400048200048080048100048040031418800218400818202065092000891002090808194190000188000182000184000288002284008282020e5182000981002180808194680000610000608000602000604000290000288000282000284000250000248000242000244001a48888880c68090408d9a68421cd59d22a66158dd0629d6506dce12d659525e0308000304000301000302000148000144000141000142000128000124000121000122000c230d0680240068a4f0819052d462af302b34ec85162d26eb4ed224a6a68e80a40000a20000a08000a1000094000092000090800091000414444351a8601200361924b029a5975138c7698a57962318a673527648a54357c0320000310000304000c93c0a139ca222a9ab4a81400289b5c64823b22c11b548b93d48c1b4992d8bd3d263418d4704aece47136444469372223270a86802800e5038e300528d8c76b4f9128d5876b734cb06e76e2acb574419b199cc2112cc2520888c4aa22bd14809001b30c18e014a5ddcd3ac36641b5bd2ca5952c3a53ca92be53111000110800110200110400085258080038040098020206520c40010c20040c1010328490004488010484040ca2140012120042110103246266e4e2d322c502c8c886510092006a9868f3151314c56f0639742c858a42f4b6c62cb3784eeb740111112329ca21a32989a2b480c0013b8d15ca16524430cda9d5a9c533ca9a33cc59d28c333e4b036b6530ac4e44666704caed508c80260166f536525484688318ead4d8350eb22ac9512f0d632aa934022212267194435337c59782a62683501340205ab29648b9365918bc4a17c39ba58125a697c84a7b4b6a210c990c90c84446001e5caced40569c5a4158255e06d90a028e68d9e249248eae1189d28e2e5041880021840081820206444445ccd610b300001998c968d50c9c126c619c40305df2d217268b2952ca61164cae2a60ca9590a5a90673996815551131444a9658734012005243891c544736a897bcab9786237163a892b25a686a598269ed044515228a7184ccced19561d1962004800c9a2c450e15cd321e698aeeb21d5a5499ee6b2925ed530eb00c40010c2004822005821005428490004488010484040ca2140012120042110103200002e8e42222a8655898724ac1710cf2018e2d838c28b45279708ea72554648b17264b7492e7340888a13ac1222132bc92ab038804c19a0dc229a0b3143dc9a13c9d5e43ad16344dcab513480d1282e2288886726c2eaaab565002600a6448a228b2e71378c50f58f71452d52f70c65752cf893448400048200048080048100048040029418800218400818202064ccd0c8444488896191aa5d2d4d965c06000e09cc44ad8a6551adeb1a297251d1965eb2ed0dd72296ae90222421113337684576144457690130048225211343a6795ac8ba687c5b9c8b679a574ab93b9a982220002210002204000ca49602000e01002114920c40010c20042284900044880108a14400114200422910a0009090021123533261712222647a6a51739801400948b3a10296583a216798c456435ba7957c1a468983b5c2b7a00cc60ca8598888911599d9600500150decc980a25e89268562f1e069cd6586e251d66e8f1a6e58222223654a33336549816549017002421c23a03978a3996a8b54765b1947a74651ab87c6558b981555044691109ccd8da15a69404800c4a1d504122e10ea899e4ee2dcf1a8a55add32561dadae66046635ba99ba528acc478333355654401200c127a699053463c52bc719a89a187cb2b164872b8764435a40d5554458ccc908a51a2d95d8e9090a804800c5df16040d66948daad2325e118a69ed246db1a922e661e983333315b45785b2221826a97a3269545014003786538c04b95c23b19a7c68951426871bac67249ca62aba80444da11da11dd1db1e24cccf1ea499555404800e08456a696d64dd926f229a28a532e521b2dc9ec593114eb0483100043080108a124001122004224d14a5708244446222aaa94d3066602e00ae7782204a6c85174d8f2890d7538f8f3490d730694a4b344131338cccc13a1bb9999d22c2900900309a4b3c839ad458d4a4612d0c635a15ac63232d93a2d4c0acccd2e2770822288850aaaaf2602600a484cc22108b4b524f87179712f44715268f956ed2e51342bbb20d4c14a9089a1d23cada91b00b002d1bc38e011acdd8d124634d25c31a94bb5d245cc13a44e0ad2c890e84550e636e6666a9990aa52e8ccc024006832c36046ad8c78f4a5917391722f490f3484f4b316b95602418800218400844c445e62ad0c9d999aaa9d249725e20e2d7004c8191446af1da0301aca72d51cde2572c92e9e508d7205669ab84849000449088c229d13a35ad2c22a1111b280b0013cb88c2812325616454d9abb239cd5c234e1ad98c34dcd0666d74caa529282c8884eb0e0260084e5147300a8f92b6c2b314476e34d036ce950f6c7520308c4432193bbdc94a1cb2aaa80b803229188e4035ac3ae14b9d5a5d314a61cdc54d0995c490849000448801088000219088a192bb31921d5cde4e3b00c594c2833d0be23ad9a142dcd61a2d494211db2d4b09854e0c23110c864eef1252872caaaa02e00c6a4823900d0b0eb852e947774c5298653627575095242580800380400845111113babba2221a9cb3ab3c145ac9ac34e00a00109d153a5e221da8b4dc654a89d3465b628cd4411d34b5e57130ec2b0ed4aaab476c38e88959644420680125092b4a858470d58e374e276d122d3674f86e3690a43440000118a91118a2a135dc8d0bb15cb3c2d6421e482290c592051abda4b289b4d63b931853083d48bcd112846d42348ccd6470d153332aaad144704028eb220f382ca40a13082d8e7684f16795665518e906b6997504804000958080038040084524188002184008449c888dd468d4cdd61118d69ddd1120d40600104989ac0dd26d15ee0ab26944da26ec6571aa272ac98f26a0222221463335478445346946759017003125a23c0398b995871a6b7415968a47b9a66a27485ba9a088889950ccd952105e25a112d69404c02d89c49e40d50ea9b0625ef16e85a26522eb19e288d1e6705455217826782691658c6223434544013009a4357ac243b12a8cb7976941583c781b96a8b672529ba0151de4444c892a1660699dd594aecda2404801e8d9e4409d66f2128acd9e6a3118d506a24a2d53192ce908880008840008810008820004292c04001c02004c0101032920c40010c20040c1010328490004488010484040ca144001142004141010328850004848010844040c9222a1308b91113499b5528e3a48098023c5a50816351e190b44a9db9cbc62b5b5a2cc3d53c8c5e2d51022222527084644a6a9646e881220190cf42b2048cae2a7596ce90c70556af3078f4d6a93706d30088bb94ba224131cab9a9c2b580a00419288d3821db21e3614ad5c492c1b5394bdd42b6558a4dcd04ad04ad8244446c6f9992908d4b6ae7202e00748851960487586a2b572ed0ed029752d4338af72270cf35024248002244008450a20008a1002114885000484801088000032a11132a1c38aa4e5c095d04b8983ca94316405b498a2d22b0d1bcb22d1dcbd1a6313cb0644ca22266688912e2ac02600a844f45820691728d0b2f59774cf930b0d52e86b62cf3180888891b12211c9cd11ab830b825d2430c34a18284d14a2de411ad4c3d9d6143dabab13c70222ccca866652ecae8f10024010a64e62cc1366c705152eb6936f1484a982af54588b351c138dc8a1111b1aa39d2aadb4ca2009003a9c545d6012a11c8cdbd436589cc3d3620db522e313c4d08f08c4a666d2b64222ac48948ac40260095263283407167296d8f0b24a5718d4f8b536ed056f993820c40010c20040c1010328490004488010484040cbb3894e2d559d2aa8b5b146494c18829825e03bae353935619458ce20cdb241b95ca41d0c290b239c510aab72e50c64444597830c635100a801128eaa5990cf5236ec749073634f8d6f4832c6c42a683300000121d39e08888dc44924a192192b05430cab800cc33b0c992a65c55a11ad4bb9a15cd2941ade5d008310004308010304040ca124001122004121010328510004508010504040caaa32543e4abb5188889999b2a4009001c93a08851c264a435593e43a934d5ab23e5c534c5ae139cf0222054aa888cb46676a50028ef3064220ac86096e52d8b1456b3518d78550ed34d026931c2144001142004228ccca2aaae5146b0266668888024009464cd2a14696842b94f12390f25759036f34536f0d932c288341ca2228999cb4400923a9931055e32184534a8c13cc30d3dab9a5cd0cd3addc308e4eb70d30c82222a74d3128490466024008c6eee2213887256d06b58b065578f8d12b565156ac994024188002184008454bacc3e54243d9d0888aa15333319d992a009804e15c888451b345b23c95ae55642923ca9bdd126642bda356082229370848eab310c6666e978a4c02540a6ce2307487200b85356cb8ef499652d316d8f44a31393c0000164abbd88888cabd1e6192193ac30420cd5400e645a383e2151b4dadb194ad229934db29b810d00a22290cb06f189090d28654b6a87734c02e00a524230c152f879748578c6f9152764ce4b566938ce9748602000e0100260080844080aa148310004308010304040ca124001122004121010326222354b24666488856d992f0f0ce80280192b0394697468e4d36f0b96a4d19355304cf6ac54a7316f481088924b391111999ce3cb2532380c001d2ac0dc91e599624b543abd642a5b4b23dd4623d0cc2cd0a444454c94c94c9cca2a6665dd0ca005d92542186aa5c2c2496cf1a930d492ae0cb22d1a91dad7227831119a7333252289974638750150034246819c3b92359a8b64765b2a784b46a75c87b1a69010620008610020608081900000bc35ac6ba22225c3b11116543726810947022b1770b456938a86a539b4c93458a66a83459b8a00c4445aa5a115154ad8ccce11d806000c9d4856a0e4e58a1ee918ad3255e259ed0a91e5ae2e5058080038040098020206520c40010c20040c1010328490004488010484040ca144001142004141010328910004908010904040c8888899424919993232a13584080649b8b481abb1b293a54b5a4153dac924c5d3ac565aa13acb06ccc275042666884912e02800a464ecf4074c899230ea5631936f4b44b72918c2b86eb181389938c118928ab333c38328051a234b401bcdac10add49db95240c909c62a50d4b13a470466650ae244450a930222f526e8a02800744d66340530d2d0b92e94eb53690d08d6eb5883786ed3810888ba29114a29d2533adca19a2b480c001e1340d38149cd5c9a52c3325acbe422e35c53a9bc15b50022232b0729952b28f90784444ac8e94cc0240186ce33784d05134ae967690cb46f3869174a956e6b30d4c2418800218400845621cb29d0a4e8d444450e5d1554a48806000e89a04409d588df2ad51a729a6cd1e1ed926b30e62d2e88000014a7b63321446bb213216584088b952504189b3764b623a97a491c7321376a9a56c0159400001594928da450c966184450c99d722c6420c15711c5dd8e52cab15a0cae68e5892a2e9804660 []
private def s16 : State := ⟨[4354,3136,800,1281,225,31],(readVec13 [0x21210885202881420a084a024812209083201880c20540290144c406083021808c026006901420a0850228092809204842411204,0xa805082821408a02500a601220908482224111088444120c10508244111a00c2060830218089204882421208860428]),(selectMasks 0x374fcdc3fffdfe3b8d00 initialPairs)⟩
private def t16 := readTree 621 0x29040019020042292a04001a020042292580800380400845241480021440084506200086100211484900044880108a4288002284008452214001212004224444446ea86666ea8c82eaa890802c0103784b406952864724ce318b354b2f6d90e98c3156d52f78b174c1111111aa31999aa450cca2b00c003b89d94d01d3cb1914ca8c5a53425b0abd232e44c6232dabe4e04444446ca86666ca962348ca030012e2704340772ea6452ec8b91354b296cf0c94e2b170d488f9382c2aa088a224b99198c2bc2a3009001955a298824b4bae1d3b45e514942b4dd3ae23b590cbc335d4f04444ca86a862222ea91739786ce114580324d34c42c38a386ae17128e8a741130694f2a0e6149173c1b8a21d0a999991612bb4a325435d2ae00e0039415a4a81a291a491e58bd4b450b44bda0e5b43b565c2acd561522e650364444888b92ce6c674d16aaa02a00e8c85598046a8a72843152d78f42d12f67962f52d0b719077582484900044b3b2b348a55261190988c2bb2dd91100a0029c4d30c854114b3e59a53de2b20a9bdc4b162a51ba4e465c54068888226664ccaeee328d370aac026010453568e20690688d6c52b7914b1934e3714a6e42d2a5533c00888aa0002a31a91122acb863cb411dd3e1934094502ba00b41aa535e4e25cd1b3ab881e234d04e50066666c4848a4ab4317314ecd92a028006e42b8774094aca8a64ce31357450e369330499538d10ed3c20c40011290920008948e51110d84cccd55c945c45195522648804801e30e10680d4a52d966d92721ea871eda609e9af22eb1896f2b0118546644423333968568546012001527b41a6047337a34528379ab2a598bc7691c86ba2985c98199552c5110c9ce0c60d95594048018ca69d53011d5650d46e31e8a604ea6dc89d86622528eae6044d32a4d0e444869462e2ab0a52d866034006a969923804a724a992c556f90312ec742cf175708cecb748298baa2a1aa1954108bbbb844800b1342bcdd038dce33a2b54118b261d491a44d11a598a48046d6642c4444ab894f82c746d7108880280186b0526320468a86b142cf71922d790f34ceb738936eb514c2511113a2229b19888895315cc19cb3280a005428bc10c82319321e63955c4acc5e255b2bd4dc2ce39e5d4082900042880108a0c40010c2004229092000891002111111376876844476745cc333a4aa801200321b17aca979c59367825bac869c452b9865b7424b865a453a60ccce544951d044688e6a32511005c1880ad4c6cd220cd31e6a196c9949eae626145aea5b15d3267089885c4274a511148b5373342201260837c081c5202b9a3756ba49256a9384764ba97c5196b4b39c08888a9cf16d04445ee8da650d24dd805400e1894846d328a925aa26dd4e5d8e1531171ee2e9b21dda29011113646487c5579b6663333ca4c2b997012008251615a6c33859376b2984a948b7ac2b8a74c7495ab453aa10520008510021141880021840084521240011220042290a20008a10021153b484567255552227286664ab403100315c42a0569b2644938167ac87abc419a23791c8c98ab769aa20d5e519451104454da665804800e092a45811e552e70ea1d4aed61a8dc986e0d099e255eae483797a3b635900011154362092881426706b21a71574358769a354ab869a93547b8063b54b92091a641184cccc84455551a26c88804e9e1600e4458d482cae919ee2731a2de6912a71cb29519ca32802799957847a55311133335487226012001346a91c05329239975864bac845ba76748ba6c2678b4bca011494d66262904444cd4a6e10920a4c05c0099b1d44428d166eaa4a32d9d224a9f14dee93318d5e22da904188002265cccce6d9655484444d19cd260888916c0540109ed8c44170a0d2a6cdf2a1a1916af1e9261aea2ddb1e2aa85aa39a7584211112663555277b4901400a62378a1105675c5473bc9682b948798a3b428943b3c69c120a40011290620008949092000894800068b2848b36aeaaa66674890e5020422ce160b4287169466c84acf1395536ce519380d6571344eb0750333043a1aaabc3a1b4c5500a9920902b3dc034b8332d1448d21dcbc509a15c92c248db9d249132aaf42e656d102228704aeee8cc02c006854ea340f0d70b8ced6b90864a36875864b53134568597402428800224488885504440015ea4ed51ec91a40e1e6c50999854083300ad5f28d2212ea5cd72284d26168de2703241351100059477433a6527849180a46631706b10323458a79751942ba2c2a9b388708c199821d0d554610e5e19805508c5ca95829c259a415a61c6d0c89e284d26c94e72292ce30588859255462721773333498826201a306195087b8532027a78b941c7a6429a16cb6b495cab45734a009555510d22884445ee1e5a8888de1004c01e59194440d48ab171a91ce25ace25ecb22ad4da1326a1e69022222c75769a431111b8cb567333497501a009842621105c33a2c367cb46a894759b86a97c24756b85b8a80955d66a6518d984444d99229d6c88ae60d40480321e4d44425895709adea2d0cb2f2920de6e8d1d612a52eab8418800225212400112995555ea62528ccc4444ca91dddcc980580208d6d4441e9adf24ddaa50a2f1262b09af21532e5288ede90666087435559174379878015324162b560b8069a8058389a1472971423ba7b549a362ac8e1d555d850c9a6604450d62aa9d19804800e109ad4701e1a656689a4e11ed0714e2e54ade8b11eb2704444563535232618b7666984a722012004173594b90562a262ab63187a9738a1b95458c8c9737c9c044444d9eec800002add63089109d64da9214544c4271a50266f1cd4b2a10b21e9ada1e8d5d890227841480021440084506200086100211484900044880108a428800228400845221400121200422622226b286666ae8d11450e84a02c00e428312079347799072aec5694cf7508a4a84f6d12d38a56b400888893ba911121861acde2328dc1cbb2093b95031348b2a598454d182a4dc02d41a04c23d3cb02222248e04444860068b352ca37152e502ce6520c8522ca9670e140748b17360ae6950b36752c1aac0c8c4a113938b29b2223009001b1422d8845395229265b9d2b4bc8c31dd53cac1d34a3c64c0000a8648642223248ccd2f54a039012e6c0ae2ad642ca35692750e586e53490e5691386d8691302428800224e1e521c511921555444549a2651c04c0188aea444114e517164e3189eae1eb2c98ded31aa9ee0c928077498a3542822163564446012003632747bb04a726524b91853ca189c539a81571658a9990225a25d0d955d4450e18a1805400c8ca5686c19e9b1159e2ac924e24990dea9e056c6d252404288002284008440000950c88884445d2d73326ad8dd47202688c1dd0a46059c421692d8e552da8e62cd6269198ed0a8011789a4376662a843977790125065321416a87b07b06728a9345bb98c432a9b514329547900844465312cd1cc90d996a56e248890d5c05c0298c645a4228b2988edf1521aea130d5e592a149d65ee322a8418800225212400112921440011290444515d1110cccf1e3318a95a2404c0188868720114ece50e6d59ea6095e1a4aea1a95ee6ca29ee80311113583333444475a228016004229181a90324b3654b579a6c868c579ab978b566275c900446e6a552208d998e11d6640480158c84c5b02e1a12e24a5d50ee92945da8add51ea108e648b880ca7613331a93763a9b2051447282c680ca0893c03b95ab27184a9156271956135462792215ce44ccd15d9985516888c05c016d0a521880d618f18866af1c91d62452ae1c69a68de324826a921c222244774b115555a63834401700a3689761502548254281cb937a1c6379c83a9bb8963c5a0184451e10951ee4ccd10c9dd9a18c9805400a8d46052011da990d95ea6e308ee5f0a96e629732e6ae804111138963227228882a599ab244533014002c671718a0b3493829a3c5b846456abc397bc57596ab6a212c04001c020042290520008510021141880021840084510911128a32ab29a19c5ab15cd21a249a8098043cd1452a5a6129e5894e533e259cc3b0b4abe5438b4dd343d70442448c26c868ca6b2d4854eaea02a00506f64d48b8b72af4c3316e863712f442748f2d139569193c1111113ac2d1acb08889dc621a29bc80c801bb0b10a626511324bd2dc31c2b1d4a3a4c3dd52cdc62dc52083100044a226222599567583331117629b34443501304806a921954b2ac35b863ca747685acb257ab891b79ca4b8a60884891c51110ccd5a268a6d554054009e0e6892914d50eedc5a632b061dae485a6e9d7258e32605555552333244411116a78a2243601300a486985113254345b26ac8797823ba6a79bcbc67982679c1052000851002114144448bc38839139647b85555232266701500a2584a2856624c3a41bc799c731ba213b97a867869b3b67aa084e4cd1dd1511519a269c888952194048004d8dcd9d0a0a2e86165acee05295a56ea5f29ee71532a8044e525548a8a68cc3924eb6e6668b490d16a026104036594a7069939786ce336508e32cb494f64ad538f09715c191313a3a2ca2b0dc43cd51999aa233809802909514659c321c5420acb53e2b58d44a4e5b63cd925651082900042880108a0c40010c200422909200089100211485100045080108a0888cabc2223199992ccc2bc00b0021960cca463d9d1a4ad15be343ab514ddc3d12b635bd291cd1342911088866672d0448402ea0c6440f10808650658a336d4ef58c2b722c92b62b6f3491c00032a1aa18888a1aa1ad3016405cc300b388dc90b3aa1451caa1d3c9441acd12393ad3c704222509044446866ce94eaac7402600d0b362904726e46a938caf7528eb96d0ec3498f395171302088a2bb22221999b1534babaa80c000994d8e4a2e29a1acab45bd163c9535c433d14e5c5951cc00a2ef319846664a3276d18b66444602494af6d0f33800592614d6a290e90c2f2b429156a4870d8d3c20c40011280000210b2a56ec5c851171a484cc861028c5d9541230eee02e25288d9d50b05e98e859e49ed96a66804111457444433337982c5a6280160013225c1994ab473485b7a69257cb82a6a658798a9b3920000009aa2ded0488b32185145964828c6d5ccc0b25f242e689c619151e9a058552a119628e2584b0100070080108a41480021440084506200086100211484900044880108a428800228400844888888dd50cccdd519446055d540580208688680d5254ca65d1b22e916a6dda1d2605aadade930e2e8833134728444525567a87901500342653aa04b67495a716b829827915b6183ca712896b29b920cc4d1c8511149559e61cc05400d0994e6812da13169c5ae0a449e25699c4aa0dae2a5ca6e482111427692222783538784aa633301500425b918a02a3873c574ab9c6c897654b6319b456b79a346a00911108dc48888d999545d64e96200600108e312e809219ad84daa5f20df0566aec5e70d6a6ad5d5a80021222765557694c6166a27933448a01953804a706b65c3240917a9c8b39681a27b3cb85a47ab9c48ba41062000892444443959833a57a21111685c222273501700b46c641103a242aa5937c68b7593a8b6a7b8596c57983b9aa111211048894e1cde645998ccdc9404802111659258098cf3286df2255ce8a18616dea8566dd6ea7041480021440084488489a21add69645f18b0cccd1111d6c04c029258aa30d0d08eda145e6869a715ed5c866eb16de1a5d22a000000b5c37213255a7b4111132728956a83964405b01909c54a37268a37258b42ab637247ca67189e113999a3522a4ac10a5cc3b31114ae2a9b9b400a80118b1dd02311a2c663c0b5d4daa60bcb644d3a454e5bbdd58083100044a242211ca911cb98888ab54a99994300c00293252088151b995c1bdd2cb3ca45b2d63c2bdb4d45d4d00444450af08686ee2ccc8886aa02a012424704ec12c88a971262b4f9712d5750a742f1674d2420a40010a20042283100043080108a424800224400845122a603ac9999bc4c48888aa44911009db2051a08b1c9038144bdd42e35ad3b24e64bb545ad963ad4510223370ea86ccccf34e9402a603044039972c096cd36694b05512a486eae50873756a8d180d5809ca8888d22bc2aaa1bb11144d3120b2182c28c103de5d4b9a305485b9e202e13dbdcb51e4d0217829742222f7845332a86e444d30cca2694132c2e400510f668b958b4e69009410e76a5906b3414b4bc31a2435290a889bd11121a380c801a5ad488823942162c3651db8b29dc54bd65b12c3b4dc4f083100044a9a2ac954ccd954310888a32419111a480a8024bb428884a139533151de429d3a432de45bd1d9cc3e3520000009252b0ec24c8af502224ea68146f36ca60d8d34212394e4970a518e36af6858d0b94512c4a000049000048400048200048040029482900044a41880022488888918e511114d54c6ee6ab1e0d4d9d63005401da24ae8128ed2889529b0625ef0dd4625a631ee86318e4dd2d022222291557636341118a8793443975015008364621b05a4ca223c7983cb4a5879b4a7198b7b5c699c8a61121191e0cd5e08884461e5928896a4cc04c011586d0700e4b0c8cae5f2962daa126dd96b226e995f0a5ea0229a6281833334557451167a8b954445b66901300522bc21803a4c4335b9185a67469c87aab79c6796b828c7b01062000892222224984a4475553547669ac9333354601b00a873127c046352a452c9a518b7ba14879cb9c6196bc8568ac088888912a2564d4446e1dd8d54d1006801ced8588701e5610a5d52ce31aad72a619e90da62ad2e278540800340400845258080038040084520a40010a20042283100043080108a1111244498bc735336646925798bb794013005361164b56ba8a3b2897ba5cc589a23789a47c62ac8724425ac0da20ad84c888dd6485d565b291004c01d16ae1ec961a4a504e0a9d32186530dcd66c6b1b1ae152a7822252164443a337741586584263850139070bb927c4a4c263b815ba96c16835cba5948a7815692c7aa21d1ddc8468888da60a04555671910a4d1c04d4281b1dc449612c8d1ab0a522cd226de9a26f0e964db216daa84148002144008459a19a44451665e684cccd52a1e5161580480108ed8464e194da495e92f29d26d6096291db2eb2dca1ecea0a8a4a7b62222151733334569987570120016348a1923752acb498567915864ab756b984978bc4c39e108adc4a496493c4431999a2a5964aadd3a0091808338c461d9d343a5cd162bb492ba3650cd3de532a45a9a5606286aacb48eeecb54c66691924b0b2024002e496751479306f912255788830ad364f70c9384cab7340062000861002411002852000851002409002b11111465b44436573c765bb65a92432ab0130078211794b24bcb8456c3879a3582ac69c76ab952359a8c4a80ccccc844488896125ea4529add161262a69612805581c0a8c448f0caa6561ed1b1a2925f2ed326195daf162b1eed8920000908000904000900800429052000893133385162222444985c63ca3795a657801920401a3b6248243c47bc89567a9135a7867ab9c59c6ab85b7aa000000c5c4cc85588ed671ce21c72152d92a5889015cd021c1a284ca257056e69e2ad464871ce8e62804144455193a3222865764ba47c598701930203664253b84bb2c176cb93a9145a786c8a9819ca55baa01502000d0100211492c04001c0200422920a40010a20042283100043080108a4288002284008452214001212004224666664ea84444ea8d8982e90b602c011234794057478724ae912d788b0c2f56e9236ad0ceb294517440911110aa38888aa1dbacc2e039855c301124b085960c1abb5424ba2d349da39c529e4a352b64c04666664ca84444ca8a2ca8d202e01290266b4056e7052ac3188f58ad3714ee95832d6f58ad17302c2aa088a224b99198c2bc2a3009001a155a98824b2e1d3b45e514942b4dd3ae23b590cbc335bcd12aaa822288864e74c74d0ace802400e84c2a62096a726853570ecb44cf27717518d24f12b4771342376664715b572222151128ab49c3301300ba4966110523252c47b896cacb75a8943a9c588a974324ba214555c510cc8e18e9a55140480126099d4e812ce8d49c61aae6c5aa5ca0491e9a719ce1238418800225242880022505111145955548888e0f298d991ee80480214ce53241589d895c522e6b31866a2dc62dea5eaf24ee9a905555411444238633179874960120034729a531045b53482769acb6ab58c189b6a7198267b89421d950451109ccccc5555a92404801d14a614c4114d4d2ada31e489eae5b2069ed86a0a4f265066554b1444327383183655650120067329a54c04754351b8a7c29b1398ac2276198894a3ab9412a24a20aaa91919b088b2433d49980a8031393e20e02c1a13d0b3de4c4c5d32c354a5d15be49dc4e0aaca488466634ceae8a802600a8ec4e4a3609366864f3156c314e5322ad7130d4d511020a40010a2004228310004308010888889c264a33bb323199c4ad53ba4809001a908b51bb3c5d54612da4ca2c5d163e5a4ac33c4e59229d10d42291304aeaab6aef888c8c7002406c40942b2f2b2e8702d6535950636c4ead719731946a8f304b4334d393a90888aaaa344dd5911980ba1c285d308a919b85cb514264a45d3e12449b565ba4a95e50082900042880108a0c40010c2004239132d3516f14ea622226666a90f849802400946d222147927250aed694f68b850d6f08ad844ecb36a974c49119153b3320888a2244abbac009804b2111088324ab2d5be1cc1bcac565c5a9a52bc5d1bc54c083100044a2647983a43333211115554986a222017008c59391103526b469ba78c648ac9b7ab6784ca54622839e261e9a614d04454d1999804801188ca686c19e98e62dd692a3114c9e1e95246d4d70e20aa6266955841111364278a374015007533296110567b4928b376847ba9ac8294ba982527c92120a4001129062000894777748c844a6231111333348755b9601200a256711043973c39b8459c6a9c8b52a67c6a4b9586b23baa60848896ad11000002665cca850e1521b24de0801a250812895c4eb2d645a8c95b1c5d4ec5871e60a76a5712224433161187987a533a0120062944c1802933b4aa789bc568176a5b9b8623c4b7535b9c13adce3333bc54908889111222229c1b009802a1c36088391a5923c4ae559e52dcb3c4e32cc35d612551044444c666ee94355428e2b32b2e0c600a6231054c06964f392294b70d1738a4c868d0f968b92c20c4001129214400112512d2f06444a6c6eeeecaaa908802401683332e804a6eea871562d93470388d77504c39274d4b3433303c9a2aac4c9d243bb80a99100a1334db8534a853c209c91c8c3265ab458a1d253c506a66d31309245034a68cccc02400ac26527960cf464d53082a4ef02a873568f5297094f1c333043a1aaa8c3a1bcc3300aa11a8c9030dc05352b3c4d1259a3c489d139adcda3955c51232f22ca8710510e6664ad2c8802800c64a553140a68e79224b0ce89836cad8f516f452b752820a40010a20042283100043080108a428800228400845221400121200422622226b2e66668888aceaac5360280108422b2077596a86ead35057718ec4b58f16534cd44f93138188889aa49999aa353c23aa80b003a9108cc81ad461c32bd94a54a5c5313d3b5a4362154e4902222248e04444860068b352ca371592ec24e6520d22ca9670e140748b17360ae6950b167524088c44429a493bbcc29b2224009001a3150dc0533cdba14bd5ab1b94b51dacd8a9b242c951ca02231112a86e4ef350a86cccc024008ac5639018ece6ec55276b89254e696b5308a6576271728441c3aa1112a34a8888a2a9d11a1b00b005953bc08812e1c59e2cdd233b259c4bd1b65294c3b264cf083100044a485100044a4111145844443333579b5628569801300682211b904a3b734b567ac92589672ba968a757c29abc9c0c4444d60cccd1111d688a005801188a446a40c92cd2d5e69b22a315e6da5e2d7189d623011162965427779993a45566018a05633221998670075c2b473a8ab148cb8ac54ac842358e044550d0c8000292a59cd0cd44ae182721469ed429c0c931e26da0d0a59e91848ae5d20e38a734114445655b8c982337301500958b6a34104234537a6bc982b782a5966971a8214a98e149d4ae1518ccd84444d9160a656c05c014f10a884421ad0eded670e999e316a24a9f2a6119d2604b0100070080108a4148002144008450620008610021146888886c2e666644a430232f54b0402400ac9283075886550d2b4f7962b12d4f8ac4f73178f30cf534422222cc1aaa91110b0c1ba8090021498a0d2bdb1254dbe31c5c1b0d3cc1bcb5e53ab59b2c809245450288906a67022ceccaaa02a00ec47642c8a886c30724f9543912d6f0a8f535370586f93020c400112844444525d11115554aaf1a8dcd9c0a000d25887251d4552288ef1dadea098f320eea59e62ad8d6707444571555332316846750120045332648859935a79168242169a7b812ba679a6b7a38a108a0885112558cc445dd9d554054019c88ec85d1515e860f1ae6311a68e2a5d8e6e2b26b2482187a82999222215753ab9434463657801406b904859246c28bc157a31cab7346a3b7158ca9c837256a4321c4b29ab2d1121d872e4d5555e5ecec05002108e69715ee9166b204c985adce28a589322cc5a5d48e9041480021440084506200086100211211112848222234336c4a679b734a0135069851c820c70324967ab5ca47396b87694b5ca75894bb9e0000015150844448d11d6e6e5d8f1a0e866011da41042168a6d1ed14ca9e1ced648a61d6864841111a6244447258887536ca93335b01400c623818643a49ca7b95c23529a7bc695726b85b79ac9c12c04001c020042290520008510021141880021840084521440011420042222222246664844e914d24a70cc60a800d03236604d56348f92b16ca84f1357714af892a68f384d93c220a1b94199a92ab54c3b80a802299324d01bb4ad38b5c14c9540adb0c261b895d34149c7088286e42666a4aacf30e802a008a64c974068d8b4e2d705224f12b4ce25314d7146e5271c08888891199a2b44aa1153b42301180218ab89101cc0d4a2bb565b2ba45d4d34621c5d32bacdcc0c2726654a44456b288e8ee68aac8cc6e02c00254906f404ad6e831926b78b36f50d723506971358f8b4820a40010a20042351162ec98656f28722222a8657521040a6d4112c2f83914caf6484788b52ea56692ed704c8a923380c54424a4bb10bcdaa2a91111980b298a404401291bb250bc4de4bb5a2d1dcd3635e3d1929ca0b15107968aa573222228d2e8444666af40240086ad0220b24705394ca96f9714ed296f5099276ed54f94c20a40010a20042283100043080108a000001432111143253366634493a576bc88709066c14270764589b2ab32a58c932c9a5b85a493b19e04466e1d50d9999e69d28054c056088732e5819b2cd29608e26c929e5ca10ed6acd1a20221223355571743a8834734630850075261283059b47c8ba941641762ab9a96c35419c6a79210620008948000008c48888c552d999ad4eea5d93215c26419b0ac5dd0c562b24c56692e05690ed24e068a581a18ba54322626665430120043875216b089629c74358a5a18749316b49a537b98206862e950c889999950c048004e1d085ac2258ab1d0d626685d52cd66a0ddad51608511714355882899a723663440180098463219405648cab67325395a46a21789bc27a3b8c2420002410002402000ca3497b4261122726555816a5b97c9333354a849201300754a4a10283a9352967185ab89c64b7a7cb62889bc646c2b6120a400113555154e230a8e40eeea851786664a8c0272d68214e30e06c15970c4b28d36b890519524a7224ac59744221444461865638a6c4835bc22224012977510340c96820b815ab493ca96578357ba9cb3863b798026666459501ddc952eb095005a0d58488e5f1da02606ce8950e2b15ae916b0520d1ee2841880022488888904511125daa2655a8d4cc04c02e05e4904124d89a71ea2d68d962df172ada85d6122e58b949a9c8bb654277a9353204b0067122198c0b76c46a538b183945753a613298537188150200089492c04001129241480022520c400112909200089449488426e4444c6b66ecc6866f394aa02a0123848ce046ac7290b942f1936d663508f33750c9718eb4d17542aaa08c2221399b1b42b4ad0090028933aa08243cc1a1d5133c9dc5b9e3514c2d4b5c8a61d4cb0ec26ecb0e8ee4a44b1077572cc8aa02400685397140f6b2d6e4c2d3887570ae2950394a6294d38a7344134a930b9111199a443abddd3b4a200a00289c1cc5015a1a591e630dcabd30be452dbb64c2a4b43ad5104aaaacc4446668c8cd6b0e4b2868e602701634f4acd8500b640731388374e8252f74a9318826f9451548111110d999aa2e2d88b4bdc9532c23c00c0049a5210881e2951b29e45a534bc5cbe532495c3543ae2bcd308ce0ccae988892125c991dddc8d6555291806001471ecda809d64ae90e2ca85a712066af14ee186921a5972b04ac66724452888a2227706d50aaa802400c54e2e638048a68a95926d156f2f916d72b950f396913380088a00021aae1b2e4bc08d3930153c59a1589c08139828b22ce543c9b2a43a04b4c524dc8083100044a1149232a2221ad532d33bbb1e15a9b2dc80cc0609ba15352385938514d8ad461c2e589b4e44b0dc9439c6560444442caa866e6aa91112ccc66f0802e012249044b40b0672a6d432f8d68f3719594f6e2975896d3c2414800224c8ce1c612ad44455555d2a58928a18cc0481a9c2cc4550ce9714e61ef19099e0aea527122eae61f19326a087218a57656a5c3b9b3118656a4cc02400134679cab6ccba51983a217b8725ac6978542847395319e20621908e9514652911ce18c8aedd940480059cee251094ad32249698f1f2685e18eb2e559f2acef280482900044a56266c7c1799831113633457a525827a401200943b61c093546a592748ba9c7a5236b8186bc7ba7842549aa0a19d60511085865cd5d56888d9c0500192ae144c10c96e56e269d8ca45da960e689b2de2a4ae66845253314e850a0eee8666b15084b1480246cc20b32f4f061279166b0284c962d52f56d28374a84b974022aaac43b208893b1444a22198098039192aa8d84da21c5c13e54b4e531d8e3214c35d354c9083100044c344291c9493a088a9d54b45a2251100b8029a2640d8152341139cb42d65cb3d1e28c5bbdce31952d010222c86aa8aa86c851346952e02e0104e6422b80ad0b776855270c75129972e854f2c692d242a2ab0cbb32459b651999caab94133d3a22dc8090040922e083192639d1ada4363ac8cd45b45cd1663d4a59d5d90905200089483100044d2bbe2e0ca2211911888992b45cb19524480a001b4538e023d5923a163ac634dd2b5c49518cc29bdb4c62dd60b0ef02b66444c4222ed12a9744c6802600b2894e220b04594e5971358ec6d2a71568ecb156872d73c33334ac9a4add0088a9a3bbba9dd4d80b411a395308e403853b03dcc1629a42dca1e15e31e4da2d650092488444968888a11a55aa11554dccd0c0640124d885a8094e1ed70ee31d526a11ea6ec71d19ee1aa727855b8984972731a3456666012004363295cb0a76765762814a3b912a7489815241b5388a08465548889d299e65159ccce14c04802d0dd8465409e254ace9f2125a2ad52ac5a31a28d1725881135633935444666222a98774501400932a21166032874a43759a84bcc7b958a5198bbca679614445d148d0cde61ed9c8a94dd1004c0289a61061c158cd24c9ea715952da9e0526ea56c9a2a58511182536666b4442835755953980160027434c14b07b65c865b8a9c273a9728bc129a983bca981062000892b6ac75c222458a416157773393544b68012009c34b917027482378384ab65921586b9ac1936ac865b7a611551ea11ed89c44655a62a8d1aa00500248ccad470295ded6ea1e5acc91a6290c72188e1972660222624577444453338568b2c35b3576a8bab358901390217b2a74c047b034a58316976815a9cba9c8621c6b8ac94b812c0400112920a40011290e4cd1ac512918a954445cf1955aa49cc066029d30c4650940ed5c9aeb1e260aa6cdb2b0a10d6099ed632a856144612723339592b46855b8230130057a9b49c028563431678a4bc916287a4a1529cba7628a9a10cccc868948a159de899dce1111598c0640145224f2809d2cadb22945a6d944a6b15cd25eda2b1ee288418800224c8889055151195e1d519dee4ccd53004c01c49a8a2411cc8eb2469722da14529a6dee8e1ae7292e68022222974458636445796368750130071225a24904934acb518c76a68b7396a87185a935b99221c861ea1d95555ae2ceb1a91a664cd4090004e5256af272cd5a32885d2dc91a069855e309d8e6d4c68824446585635a79681789322265574b33201a00932141806924453b85b617a987ca96a52b747ca3b859ba611aa9d08ba5d1b43ccd35a3aaa11bb3a155c8098040962d885ace53accb455a119c3b49623e341d90e3254550831000449088931911131c23bce3b2dbc9a2280a004312c8e3812c51a4cb1d5e42b9c4ab5d40a5a529b3dcd08aa826c850c514226aa68eec02801052f44a3612b0ae482d52716d19668cf7956cf2731848040a0949244e66642284444ac8ad2c76d14e8ad2b74f8c02a0122907820568e5466a58f1346d6cb73189518f343708ed316018991a0d2224bc312c22aab9d333421100b001b92a9dd022b134a61d8cc651bc53cb0cc659624bd45e520467064d25244caaf4acf67186888af0f002801424686d605490d96b98d0a2f532f8d755368270b2eb934c3c093d32aaadd644b993535d3261e5dc00a00118a4e52de62dca9b3c5094a434993b144bd0b239c299520958599d124c8891e0d1156cd54a68dda2c048006da19d00915d29572c4a8e2466e32a6b19cf2e24dceb298016770164653aa84b3796228b584901532241877ab70b2c0c0317b846565a934a95296834a6c99a106228de9cadd4ddcccd1a5511999632e100480049661cc28d18d92ad06ad4b30625c9da6d6172caa51a6a0 []
private def s15 : State := ⟨[4354,3136,800,1281,225,31],(readVec13 [0x2110a40510284141094049024412106403101840a80520289880c106043011804c00d202841410a0450125012409084822409201,0x1500a105042811404a014c02441210904448222110888241820a10488223401840c10604301124091048424110c0850424]),(selectMasks 0x374fcdc3fffdfe3b8d00 initialPairs)⟩
private def t15 := readTree 185 0x801aa04001a020042292c04001c0200422920a40010a20042283100043080108a424800224400845214400114200422910a000909002114488a854c244454c66c22a2ee802600af1682e04ed2468864d531678a6d530b79428b90f33156cf73c188889b23199c24394200a80153288c301bc4351c4a4e13d5ae23cda933d25ce293a9d14704b54c4aee444c869230e68602c0026b0558e04735968e92b436f0ca29136c6d68712d6eb4532c0888892a191112a1e3aa1ab438b5510040e4d91cc1c58c32cb8525ba29e03529a53b04bda2b4b022285108884c66a74a72ac9002f20c854435109206d606924b06d4f726eb58cae3934b78e51730088a492a224131dab9a9c2cc80b000993a0d6021db23d1cacdb5394492c1b53da93c5635e2a54c0c22252f044648e952f32e8716d70a8c0340a90402337440d86c496d2f46b198ed6a946b182735076eb94c21440011420042246664ca8444422232e8cf8b908b12617474a04632c530239230acf949616a8114cf08acf614f60d14008c944a239319a9a9bab4400a000b21510cc82561d21c412d1b4bcc1bad932e0b3d2dbcdc8102222d6d484a6aaacc4a7388f4a712f4403000685222ce1530d4b6b90d728e64568f8712a6f69094596d95420c400112909200089490a2000894894554a448888cccd1911e165ed404c01219a95240a4eca9cc86b19e12ec56631db1c6ea21f1ae5278216112752222339496a4440180037454213b024596b8358b976ca9516a78bba8397a856c900a1ddc9848889111466955405c0210cd49f28094e5d992cc619ea4c6271ae86daa326d172402226575431111bbb79803356b18a4700062b9162a31213a509378497425a84c59735a879892088995150c4445164001d6e1884e9f02008a64582d0685a14d2a6ded16a1ce4def0e2e952248798261322444516a3552677014003294b9916025845a475c27b3a88163a7cb18ab635829a922444496888895111daa9dd5ccce114c0500249e1c468c09e60e90a16db12a56b05aee27159a2cd72e80317a356373344a9b18822c2735565b014007c2486286032ba32459571b6a8a73519cb1ac9469a8cba00c4446a94dad9111a29264ccc914e5ac06c02090a4469c225cf158f29e56ca12d59e5cb21690ad95f28841480021440084506200086100211355579ba948211114b7356732222346601a0048695114255622a6b7c36985a9843b7c3c79b8a4837a9b2a804446d090cc0000222c9ea4c90c95184e18a55c44321b1c00e91d4eea48d1c966ae2516f2a52e142784188002250d164a49d884446d16af0f08c89cd406000da19d0450b0a51f326dd5a2ac98de696ae614da95d22a80111133ba70000088842a923425461c8629597110486076027342b9a5a9358b4273ba754a39896105200085100211418800218400845212400112200423912eb516f154c422224444a90f869802600944d2221458aec5270b6d294b6878f0d8f0936a66ead3694848889a359199a2aa92231c5493b00b8011ac58aa01a4c52d3c1e495b4b45d3e1358e2bbcd325d4d04b124e3244446ce28888d71266602a01087558280486c4642ecb7134b4f032d6d3174f8ad2af734091112e2e3000001d31a2e088a1b2b90c59c84910223d0e383b29a5c4d2e21b5c4c1ab0dc4ab5654f0831000448088c5d1d5da19b33193bcc55992c25600a3aad9400b1cdb83365c54a163b23c5614a9e54aa48c211b520acca546af022228c846ca6b0f4402e00692854c220e91145752f86b0a8772e50d3578a52d572c24148002254baacdc4c261550888a9d2333315913dc1a9809003a1da8884d131362935643daa1e43dd1ca6423acd4e21c3580b10af2c6ae4482222870ad9086b56d203400c4857022152ef8a6598eb46c52b2d78694ed1771386994424eeef0a730844a22226aaa8cf2696c52c0240098c70e2210b78e4a552b74c70952d096f3449172d5875480888d5c9a800002cce213919baa435c454a4a1883c54983d80a9531cbb212992b38d2b2593e4b08687128ac44c22224ca8712e90f9002ea085727462392c076056b08f654d0e75791255530acf9345baab4c4c24c550888a95233331999bc929009803a125a8885d1b1b29b64c3dad1543ce15a643dd492466550b0100070080108a4148002144008450620008610021191131a6539b396532522b888a464456ab019748c0712a942980408a635b72c35c64b79637a15cb26bc3a8aa2044455151c88890d1626e9999ce94058022c8d852a1a68909e961e6f0d524dea31e6f195f16528e78418116364444322923668777239b23b5a014052a08b1664c7c742773a295685813ca9b3ab59c9cb8a57a610520008510021100000b56924934325ab6b11114326ccb75081297c05721b07ab85a436b95a836492a96248c3396a848a4084445e1d9d0d5154da5c8889d219c048010e14c565094a2aa0deda532d92a561ea5af0de69af2685666877999232a1cb4875355b82943465ab0190017246c795864b926b14a538cc381a42b79263aa3b7c5baa1602000e0100211482900042880108a0c40010c2004228c444495e4909ade5a59525e220cccd95006c0108f06540a0eae0e2adda32525c9592b1a6932dd5b1d4aaaa80111054300005436c999435746c2162a15032198802b99793587c46a743ab65863b8a54767ab79a00000114b092a8c4c952a60444c991d5a2ee40dc16509c71c29528f2e58da49722ca31864e11ab067841880022484454920888922cd25a64de20d11229405402ac8dc6580a12532552e1cda8e1aade55b29d6cc559f2a902511b55335a7c6368648a2223440120017967616403a2a4a85139476b85923578ab4c7b958996044459d0e62a94d566a9c8889cda1ad296406000d09455e8b2e0b20d1da6af258ee151ef190e62ae5d18aa0482900044a418800224a120e54cce5688444519948889d0e406001acde0440d89e14ad66eb11da9652e31eb124e29e56d1a8071115a4a6456852959357689201b00647221a30b97abc98a46537256c83b19764343285c89209a1d850d5a16a9686dd8888d6e406402d0a61e840eca24ac5a0d51e5a1d6a7112d8d4c592aa585666294a23a8511114793455328746018005a67361102756cb389b2a4574a298ba8b9428c7394b9c15de0ae9288ce1444451a1d156ca591804c016ad9dc4409d64f0e2e4b115928a61af30e0a2acd926785808002252482900044a418800225242480022544445e1a4888a0e4d1d21919728d1640480158ec5e80995d08c8eea14f2e51da6ae1726d29d92a26df29844d54526644452f0b0eeb06888a802c01063294e60508e49585936c2b07634acf1792acb226d77343c1b8c19991120a32a98090029ca134d501bd96511c38db254b8dcb44322bda44b2c3043104a744444c7728376888d4aec603200d4ea917404936491652a630f4c278ceb3583092a758ef3c132b122d1111219b99c9a32d29bb80b801d0a434d815bc163193a640cd5dad0b246564adc0c33cce0022230cac708ceeccca73328914b7002864a50522d780e8d201937194ea64694b96d734eaf7069554038888b43614c24a999acc5932a3c34d00a002939d09d86439dbe1d235c6513dc4b522924e29655a32d108c444596999895110caa51572990ccdd71005c02da0a4668194e11cd3296c8d2631ea26f2e5d4a1b0a9eea0898887c2246660271675879333aa401a53c649b082792038a269bc891654517b4a5c23a1457bb9a106200089484900044a21111284222234334756b5495a739013005a8771680243a286324ac76b59c45b96a869cb9ac8b759e0445149110ce0d959495005c0050d89c648120c8d8d295a25ecb196a25ee5ea2ad5ee20011103600003552b252c3987ab84614aac6234159104b50b5053278ab9268791897a2368977960995891488890cdcce4d19694edc05c00e86121a6c091e498ca52e069f1d685af22b164619e658462aa42666c8c489492b2eaeef14026010c284ea9406cf786cea331945729747137184b36d512c30a309999212c2c2531cab80b80318a113b4501dcce11c0b2ca3d2a65b3cd3c2cd5c440584422a70f48888b4eb12cccd0b4b678e740240d06324820d80a84f746b136f9794e653172b149462f72954241480022591511a23199cc046150deea888ab2e151c048e45d81062180a4ac2a49ead4f0d6f291e4671d62f20d96aa0611c17aa777352558a394b264624789016002315315a07a6ba976b92485cb948c28459634b738a29e0a64a6199609004454d22ae8c9a9614c0491ead82e459e01a67253229d4c8ae970d1c5f0cee1096a7848c44699a14e49089a0925ea8994e9a6e130c0540090ec6182adf1f0e32b25eae1145a508ca5d62d32e559ea82aa82912225743b1167782933334686401a00b7565a11027342c3b2198b7645498ac689b74985a63a01d555d8dd1aa60444d51ddc988918cd404802258a54441e0a9e969e9a530ee2d9160e32d268d32ee78 []
private def s14 : State := ⟨[3136,800,1281,225,31],(readVec13 [0xa40510285880c106043011804c016006901420a0850228094029404902421208902480a4031808a044422111048814242111084,0x44222090608284122088d006103041810c04490244121090443021410908442901440a1050425012409104841900c40610304150,0xa805082821408a02500a6012209084822409120888]),(selectMasks 0x37cfcdc3fffdfe7f8d00 initialPairs)⟩
private def t14 := readTree 4 0x84400184200484100032805803 []
private def s13 : State := ⟨[4226,3136,800,1281,225,31],(readVec13 [0x1480a2050825012409104841900c406102a01480a2050b041810c046013003420a08502280924090848224092018a04442211104,0x1500a105042811404a014c02441210904481224111088441820a10488223401840c10604301124091048421810a0848422]),(selectMasks 0x37c7cdc3fffdfe3d8d00 initialPairs)⟩
private def t13 := readTree 689 0x1442000c410021149482000c810021152400238080038040092080232010231400234080034040091080232520a40010a20042283100043080108a42480022440084512200092100206200890a0009090020520088508088a20008a100249434444911113873555277892156002a147819c2b452754b36a458038bc06a967803a9ba3976896b9e09100043200448500042a00442900442840458aac291111348888ba3820b029a402b9955810ab89531ca465b4d25b9c5bac34c354d9c9948089100043200443100448500042a00442900442840445100060911111888c19ab3a433a880a0021c9d15909d33ace595b3cd422c3aa34dd3245acc48ab1bd44b0184022188022144022150022148022142022c444915555d1da4d1004c009ce29851d515a4966cdca2e72ada461069a2c8de69a1096204488002484008188022428002424008148022142022288002284009250444955594e98e59d21a404c024e31c64568922ad6e98ee29e48e5d8ad209969f211c531096582440010c80112140010a80110a40110a101162444acc8caa729028026014a624e530cac496d4b2742e9167368314ea914590f256ed1022225a3c619b44910888c3aaaa454d19809802b0db20d29c939a19293d4dc634c3513de44e395625cb3e52d6083100044a42480022520a101114400122910a000891444441776111222275677398062005331847471b2a2a72468c593baba63598ca98bc56a981395c9e03200483100488a088892aab3d439b244d0098011148b8d5ae324a9c5b3dc21d49d33da51bcc2b2dc3a212c80488002188026450444495555ea9cd921a804c00c9645c6a1689254eac9ee29926ce5921c9a26d9ef211096400a101112c666a222aae84e8286e74c02400c854ae6862b718b2f84c735971714c690522ed31564a97128050808891111632732324477245996b708a81903417c961b951492346a085628a4530756c72056a583940c4448da24ccd21521e21592648d64068009d2c586124da6e5d261adc97296305ee94ad19ce95b0f0a8841115267827263933323ab8c575444014006b7b18133a2849423576c95a8b9762cba8c9765a8914ac5a4104444e5511c8954a220f1e72554adc051808dec6860210c25e0a5a6cb229cdaad51eb25ad5b290d70e90418800218400845092000891002114288002284008452214001212004224444446a90666a90ca2282eaa02c008e36e42546b52a67252b0d8e95895370cf51282d96c7190f73c111111229ca1a29b41aa4480b002bb8d4925ca43d25943a9b0dd4b18ac4e21d0e32b5e543d4a04880024840081880226444444590a50990a1e10824c021d5da46c659d6b0ea09262f18cc92a2d592b094edcf2d5a40498457115572331356a644401200762a9645415b83b534276139a889a3bc72b6795a8ca9cb79610a200089222225437435111195c50cb7c34961aa70402625c959181917a463b0c843806a758732b0648b3879e05550599108c8da0d5a65005c0188ca89160d92e55ca6459e0e972e95206169edc692326384aaaa2a4646468886eef335158886402c014b10b2ae8ed2974e9585662f0cc62557903258d638d255144189290c19a22223332d4b963c8098013b434593249aa29a150cb94658c54ae5bcb8aadd43d64b18080038040092080232010231400234080034040091080230524148002144008450620008610021142880022840084522140012120042214a95442222444cb2e16f8c66602a7084635942460c00e4ac972f90caf291751348ead772d078f91401911091abcc199aa22cb0c400a00123d614dc1c2b11a0adbe2532bd30ce5b5c4d2b18d3cbe54b0891000490801089111112328aa22199aa8a809803223912d2a51c1298b4c63dd4530cde3d8c33cd644d9cdbc90886848cc6c4e6222ac14200ae71128c8ce32ac3758b04734650f68a73564e53424b7100889d22d41122b43332b9ccc80900192488b3512e4bb4e25cbc51daa41be52bc09dc53da121acc000000086e2286ab67776b844e5590c3346a45017702ae00a58874d2f6e72cb8952c826eec95229254020c400112905955486e0888cde8de649d4d962d1005001adb2965608d248ee45e2ad586d59e2b11c6b22b08dd0e729811136444a5222266675738801200325481169469b6245a7938cb79c8a5b3a7b9ba7c954359221dddde995288998444567124d50048008d4c6dc72e1d9cb12a0a55ae3126958e6921ab120d66e684188002184008450a20008a1002114885000484801089111111b22999b22bc88b0aac00b8022c0e10949acd1d15b2463d4ca53db643ab20c4db9d6341cd04444448a72868a6d06b71202c00a8ee34577290f450ea6c3752c62b13687438cac9350f5201199999322911322c0ac22d00b8032410c9c5496399d2b0ce23c422b5cd3bade0d34bd945490b0aa8222884e6ec62cad2880240068c4ceb50296eae924ce757170794a53950ae7383557324228aaac0b919d354b443a92a22200980193b60ac2d95241a3414d3e5d8ab4c53bd59ce365ca4bcd090520008510021141880021840084512200092100206200890a0009090020520088508088a20008a10024911111135255343523a202680647912053509118946b7ca5273a46b26ba7894a874393898e09100043200448500042a00442900442840458c331922223cc938208018aac324a3b12d141cb0d5d4d91c38b0e391d2bc4939d4006426668d5320000110cf4242a850ad36e660b530a14e8c437468ce27564508c32f2964220f2820c400112a6da664eaa2d4c0444615e4dac88049d1142ea4468c09b1ae4d2316d8e255d30991e22e94c8df2680a1011126d36e690ea2228686c02400ce4a4b6230f133268ad4510c748b2e82d52e946a7510852a4220b5131888a21abbb3009002bca9c20a5d233d89ac3c913acc319544db4951c31dc7083100043080108db2dddc32cb2a18888999c23b111009004b952d889c1964a344bd2db2a45bcd463d4a32bb219d64e12664676ecc822228930aaea024004c88666302c92ab72f90556f0b35853144ed4d0eeb51c480408c50008d02000c44008a15808002252482900044a41880022521240011270424eacee666a988cce28b053132a0260049564d2e6936d486922a51596f0d4e2b979054ad783074b3750211120888a1a2aaab44d911a3cc00ad039bc09348a1282902bb5643dc9d1a34dcd465b34d9a423e4f0ccc6a34f644495109706676eab3202400e252cc878472b7050b496e30b8b430978ef9348d72c686b40000000bb0a89a2443bc34ccdc1b29399518a1283dc294ca0024b8a52d9b518b42b8535c35ac8d24dd00444442e28ca666a68d2af4546a69203000e35384c62931744c754ae6d7190e296d9364d11738a894f441c1c43095b1b3b938133562cdc4a19523809aa10c4bc3503283b383cd8d16229ad5ce2144de528d59e265d50831000449aa8a9b2099992113a3bdccc56321215009002b2b9abd31cc65d492e50a3dcc0a514365c6538b5cc1a4e5404444462a86eceec6cb13252a8880280062ad344c5090ec88d2e6374b18b67591853437194b1533424188002248888924d90d14d558d11daa26add4e00540245e0893291b216d16da44edea28e60571da8ae707298de69877777112643335511584a2253201360a4949b71016808a7326a9b82345ba268c7a9b5568b289980888885d194ccd4d1a55e8a8d4d006001c56a6c98f1260a98ea95cc6da21c525b2ec9e6325129e68490520008948ccc6830f4888aaab06d0f2944f312602400e254caae965276d9970e34477033874f936cb52915968a74c23331c0ca22abacd1d459413d009003891b32dd24c2cb254093e59e0d3ad9cbc22cdd246229cb004444c832f7602232658af8006a8ac3715126ec420d640a4d8af26951750a8722f580928a7608af3c035b328d8a1a83bba1b4ccca1952d18094410be2b380ab03b4cc659521ae58d31a11542562a599ce50054eab22228685132c6d6af44508a7202800e6c42b3028c536993570eb874eb786d16f50a5142858d40055d3408c32bb80c4a222c5313b3599dbe2d00921a993d480b201a32cbe6458b94ac2cbe5e55cc1235d11b4e58114002340800340400910802285602000e0100211490520008510021141880021840084521240011220042285100045080108a8888aa4bcb2a94119ba43999da4d0093014d08b84a9842e1b95462d234db4215bd65be452349b5e22dd30cc96a622a6510e2b0886a66024012654cd38368eb70906ea35318426af585378e92cf08d5732c214400112715062222a66888452b84446b0e028c096eed02426411340979672ead50cb52f78b356d04f8a7393c43988889a914daca229998092011933438b89a02d011d42e5bcb4a545bdcbb2d5b4aa45470426c4e6e8444a71154ead92ce8488a03160f9342d4ae58804c10516c3278ac6f156b2796a3348879534825223291b548838aba1a6477775949801500372a22a8c78c68748719b436cac13964b553c1a6b9645c6a42256315894cccd9c5d9a20949004c01f269261e1e98c918e072e689529450ae5d46ad899056e5841880022521240011290a200089000006547543222217573888459367cba9211607096812c6820354cab9174593abc43bac973485a8a00889d1950c444624d54118dcb2a9900004a2e5d45c545e5018eb2cd909728da6e14ee12624011168a2543332b6954a688013503a42921b1b6707303868a47529ba6894575c1b297c647900000051d844514d6eeed5319b05689c0aa05649c2f24498ec15a90de1724de2d298f1261a4e906270326732683332555aaa8b224793548015007b494c7a1a3259265382417b6c9614bc87a1986b86ca99e129e856d6089890ccc5c9e56511ad406000c9da6a8f0e092150a6d5d867215f22e859672ed869332784188002184008450920008910021142880022840084400001950d50c88884dd64444ed2d9c22a2c4481b258689080add4d2f224d21ea5724d15ef29e716280111452944333765967254401800546283191947327934a56879b2c65a289b7b1a567a38a900000050dc4450d56558721088af2e58228e88c9c27246094054a10d59ee94d92af1d9d2e8185ee2702111183224344b38b96a582734347014608525711ba82a09a04cb95376ca6384975b3a276959c769e120a40010a20042283100043080108a951859bb4a3970466685785ac222438013724c01565b90269a0bac84136971538ac4b4a8c753a9b27c6a6299e618d459e9044510e14d8888048016c8de452e90a2724da16729d9d60e6ea14f1ed905aad260111116739a00000b87592323275461847905a1043984170225736b8a6732ba958296b38659abb9a10620008911111c75b6ac000006b937ac2224378528839264101ba924071573496abc4735b96b3a574956a2c0a0104446625d0ccd4a0a619121d405c00c949844d0ee92e59e4a2d5aa0a5e925e1b2ead611da4841880021840084484444ddd24cd4d1566a2ca1c908d18058019d484569ce8ae2731ace2552609172daf2191ea69e0ee8045355989841111758239436380160062742b5151b7498a3986ca2b482375a6a63974297ca92124148002241ddc27324c891044450da29ed0f2a4a2e1404994ae01c4701b1721e4ad6628edb1aea60d15c92acda568d2ab8422796b845553111137a96b4346a9785012002533821c19a656b754b69a784c9c687ab94c28bc7a83aa418c8de66559111045054d2ddb1591cab0c04a00a4568c525e028f01262adf158971cace29ae4e329ad6e9848447712b30cc82322a6d4f36888d14e6024004a29042d74c8ef48d7314d8b6772f146b92eb064f86b9482088cd4c4dda29aa9413d521b1c00b003119388aa52da54add44935d39c939e42a642364bc3cb09502000d01002442008c82000c810022949602000e0100211483100043080108a4248002244008450a20008a1002114885000484801089111111aa45199aa432a0a4c2a80b002109c1251ad39e494ad35c63d20bcb45b45e0cbd33ce29abdd004444448a72c868a6d4222d603000a4e326432974e9710a6f6d52e6ad5308d4a306c918f48f32c1110911abb4199a222bb0c4400a00311ce21531c2d43a0adbe4d32bcb0de55590cbae64c2451cc0c8cc6f74ae657242b08a6a66024012c42f8d346906846ae35379056a834ed12c8aeb0f8947173012aaa940cb11119da40b5bcc3d2922009801a1be52db1422c9adc38e54b40b63cdd0da4b6213d64154d2085100045080108a0889ae3c5abc491323b4999c42c0090049950c0cda9a359434d3e15a2bdb4d26642d25b3b609a1ad002268a8d2a8a4d4cc726f7602400c68514e2d370f3564a7314e964b1538eac8318e39086b20111149344baa19998888cadd311ac23a00b803120a510e3c1a41e635c2cd24c565ab3dd33acc95d629db54083100043080108a0888925433a4a2aaaabb41642199cd3c009801298b0ac251ddcc514e3b5bcdd13264dc3b6153a449b229550822224ed088aaaaad0c493306e6602600ea642c2b49746f4ed378516c4f27591299751568d28a538241880022512aaada4c21a3310888b3acba99111a180d004abdb288d4159931c2653b5cd4ba61c5ac364d4239561e4d40822750f24f0aa8d30a6ae6ee888024010ac42e3374a8d4af714c65924e75970d903265369886b34088889ad3438000044292392932a49b55b012098864c3ce04a1a95d3b2c1355d2bd8a29a143ba44e08b4c8b2467724422230e888844f46602600a8ed728227246788cb4f913712d56f8ab05458d16e5174020c40010c2004229092000891002115366651b785559222221112794a8b24a013003245861c5cb697266143a879cba49783b78a493cabc8457a8084468de14c891111696995ca0e6540500209985c6a0992ad330ca2e55e5e0daf2aa4c5d566f0db27842880022840084484466ade48898dd54da5555111004800d5231c6e49530a12720e9eda8ddae2721ea4db2d45aaa681461555643433535322690140073262897a56ba532415b98a7143879baa96b488129c8a148888a55912199b1a31445ad39a1a400c8029438b8b3144d61d4a59e52b33aa55e4a2e4496395b42d012302f48b4e666844e88caaa7002600f044d2a248a9286b4f07378d74318cf38cf6917425524602000e01002482008c80408a14188002184008452124001122004228910004908010310044510004508011488888899919a1231333519483c202d0ce0b9a305c313dd4c2e4129b524bc612cdd524b941adcb048800219002244444408e4d91ddde4a009195440e9c64c05c1d08d61aadae895260a5ad072e2990e2a2092a2246111444335781647685501300352387241485a3b6c187a99b6a72c86592ba75c9864cb98088848da068ccd111325a5d61d680500188cd50a68e32505aa2df1722d9d6a5c4a96db1c70a26e685226223a855344491111874343670140065221821b5a9b4936478abca736b893756c8837c9579a9c28100062200448a4b0100044a483100044a151140d3b25229bb39bbb112cccb29ac00a00190cd93e214c5e1cb8c1cb52c50ade323d1de43642a52de550e4444316886c6aaa86a50e4ead2602c00c4273849896f486f634d38f0ac331504f4b372748a75138111110b8a32999a9a34abd151a9a480c00390d4e130a4c531d52b9b5c6438a5b64d93445ce2a1d3cf0b0e8934e34466a2224cc9390aa74649202600ea4d48346cb277309784cf6f3509842f7095912c4b16d4804443d909b494813324a53db9a955bab809a2900a44363203cb4bad8931e54e42d195cc1e0e5d22cd3d209062000894acab4835317484644262484eceed2c602a00648f2a39652f164ea94c717382c708f471792b374c9174414c14988b992222a88ab31919ad00a30263b5cc08930402194c65bb529953dce5d2e44abd41cb082233508b275010f30acc8c86f6026a4604e42216d95980d5306f6a4a74e97562ac913694ed2c1888dc529bbbb82532ca4dc29cd30099113c22088033e583d9da4b2c5644d2da34e29d4349abcc1201022256020008922222a54713335479ba5a4784785366601300521682aa3b9669751894bcb495c7a872b89a1c384b46ca41899906651215ccdd0d60d49d1d68048009864daa5226eeea2c85d5b1e16515b28c9c50e292a260a04001a02004884011329602000e0100211483100043080108a4248002244008450a20008a1002115c19954a7a555222337b87333a4c50126023a8997a5308202514acb689c14b9768b61874ac3641cbba20445d5dd910a8d8d5d94962005000c98a2c5dd2a126e1d4ea5a0b2560eda90c6e71a6e9532483111328553339bb4877769452c38501b6a2942c107534807b0a25b46c9689ac54286c17a439a6879e10a20008a1002112167286a92223333558b574974201300849a5a7cc263bb3271948ac6c67819b51a4b5c68917c49a044888899911121654d598050021aa4dec4899e89196b21e6cce16e71e866ad6144dce28511119a7549a3707778a4666b5c3ca8013423062b117c609a506c9a38b422a9c54b8435b9c7c265b8a2106200086100211484900044880108a14bb80cd62aa9b0e0999bd9522200a2c1359ab8e29a00050b15c4bc4dd13e30d16435cdcc1aa34e07444caf22cc910ac2a82aec6604600f49024512d27752a3458e82eb6951278f0962d388772433bbd4adc11104440000d2a2a1b4391bb48093c51030a248e1ad598d5aa4e0dcd21e2c581a4a00e8ef2ab2802222ae4e96a8cccc02c70604c52e23740d892716b4564f5187306972b57285192c05dbd0cbd192222088a1b453ca1e49542c280932902c5d8e5302d1a030c49be164d141babe249dbcc5b63550b0100070080108a0c40010c2004229092000891002114288002284008444444510d09cde0e0a1a4eca1419c0271058651e2ad62e71a88d5cd0972aca8f196e4a9e13165875704a1933488884156013624890267ac37008148b2569ba457692519b439135bab86184450c8cd11163261cd0955980e40299449c60d15af2d49f262a628c9f2e2adc5a5915cae48428800228400845a084cc84d88548555cce9241e0022ad91e4cda96d4a05d326e4ae9506144b1e592b1a523833554257474299266037002a85716345869a479a8b2174251a9832864b913617e199984cc9571e48263066ca1e2c40dd51c1192db0d682c0726ac9e0aae3065d648e848c5952258429b82a7442370111136755579333880146520a86b11405830c2b7936a7329a6bc9cb7247a8549c9e1290400112950200089496020008949052000894188002252424800225214400112666666eceed2a444442823516e8cc02b209026c62f2418f0404cacf69591948a30d6b2f69519572a4994c42222888aab993989a3a5b50090031952ba18ac4dca43e15a46534a35ba9948bc34d5c12ce2cb08288ae30aa4464c6ad0d12e02400684d52874a964f8a522ed47316e316d89462b916b2cf7312c188891b44999a3aa43c42b24c91ac80d0013a50b0c41a4d9ada4e35b92d42bb0e5295d3659d4bb261510662668c3288844a50ec8f10e738aa02a00c6505269490a5588522cf51937826d72f4a34d356eb16f94424b6334b6c47422855111896347755012002591a731c4953486279b3c786ac648a73b8c26a9ab1589aa2044d15255149a598e4dddc04829850a01c5ac21cdad9c94e629d14ae0e72b116246b10d6384888848a214d1d9dd98516264a55ce004c019526e89a0e1ca5a1e4528f15eceb22d588652ad3054d32e880000026242333152469788431539a8a7610b058413306389278b64a452a9c7b9064752b29c9418cdcc64891511544565a0e15804800d50a920c609da4dd22c5a9e32596e5c9cee62a69af2d2584444445592aaa8c706222312cf55466ec8a02a0090e254432b67588b1538ed71496c91386cf972f8ac767735825555559824434311119a876234240140068a7a575112a392b4236bac82896b7364c79bc893ac799c144ccedd49911051888d6621405c00e298a6dcd31ca969210b05cc59626ea5af1ee870a264041880022521240011290a2000894822224b0eaab766c8ed55305304026006d7230354b698e6b79912e4c944f0d3589856f06cb2e84b3c1111111aa199aa358bc23a80b0033c98d19451dcc2514c2c8da33ca3b0d2c3622dd3e5c2c814888a22aa46c46269094d602400c6e52ae862af58b059749192ce974d06f2304d172b58d2024c22b8aab91989ab43222009003c3154b238ad225a9a13b0c9d45ce1d43935ad42d49de480c2ccc4f0888eaa662691464444a602a00e36f364c9490a4a8a58ec2775271934d8f53167315173380110964c5c1b31b0198abbd4942a00b3a129b3dc91e5b85403124d40abe0c4d5a629e4a2c0d9d5ce08888892ae54744222312f8d94466a02600744d890822f04e7758d2f56b84516f2a6cb3716ad2ad33c241480022506200089254555387c8362111149a45c8222343301600749385113a25532b684abc97b754a9c6679b8ca869b22b7a80c51111cb2c00002a8c5d8585d964aea1c4154901e50f241ed4c5b122185ef2c9a0d4994eacea2685853556746a641111344567999c222301200752b8a511649842ab758c3a43a6728973c8b49ba639b6a22565d55098d1050888d59d6e84450e8e80a401d446194b1186f2f269d08e1ad94eb1e1eea24eea10e32904924000010d8f4ca6222238b5904e4664ecb28756ce5280390a739223210d84ae76ce961084d50a68a54ea31501111154dbda0888dcc452a2199980b003c3292908c1a61949c263cd35bcd292d34dbd2c6321a54d068888aea4a4e62222cf17766644a40240134c8908234e764d936eb956d30ae7452b18cf4d9067133c4888a2baad9b99991b335222c49293500c8024120b89b2b4e1d3424dd439428d3e1b95e4bdb142ad251048888d70a6e7042222b10e8d24446a6a02600f53970822d04886552d7952b0e8f566cb2f914c56ab934829aaacdcc93a10888a45ad549911a45400b003a311ca88ca152d4256429db393a1c4dbe45b1d4b6163d2090520008941880022524248002252144001129458454da15551112222099e58e405000dc8706216d092a550ee59ceb0a5b2c5caaa4f1add4aaf2678000002435222431b56934375c88a6927c0a72319270068415a6b953461c9a1948ab53b12900001cd50c844455592a4e65c0ae15a641c05da8452605ecf0a129914c0a8ace3111a28caa4033478145766641815428770130035226c31a7ab76c967a8b79542b18924a59c8349562aa9008e180c44888d2910619556ee6d100495cdd66b2c0495009012e4c6b219db0e9e2a618f271a149e7000001325111324479529cb96a144754c8a09331057174846740539ba628b2c893a66b2a526b91a9c12098a3dd22239aab4acc55c61232809801b113c0cd2534a2daa2bc5e11d09e293b4c5d63948c33ce0228b0e886666f6ea544402600c24b4862d091714a654af0d396f3964ad4d28ee3289100000041bbda9288888d5a4131293aa49ad643523980cbcb0c84882c2165359343de21adc11b2153c500913b3613a9113a45d8888aad1a1921da280c00321dbc30892dc952d9dbb2544e6549ba462d3ca961c54d20c2225106453492a936aaa46666cc02ce092a84203104ac07127964946ed74f319956f08f82b53020888d22bbbb831b342a1d4a4c4d80d91121a98a8b03383603e4da452dc9d43454a9dd4de243cc083100044a424800225214400112a666cb02aaa8888e3022d64d58a026006c4528632b6e8b6e9970c558f38350f2c4e53516cb5193400031a99088891acb921ab054c424950300bb488e50b299245d392a01e11dbac22bdc450890f22a6cccc2e2a64f120280086444ca836f4d276d2f2550b8702f2a77550a9178ad142989acc2aab333220c21b91caa380b0011a215d1c12d35ac328c95e453bc18cdd48bc23e4d64b0422246864468cab2b30b44eeeca02c016b1863432e50f258cee7694ca4c87719533490a91592c00000253a2b408888c43e311213a49855d962b21808cc2848acaa195d33d163c59aa3d3453144c0960200089482900044a0c4001126c444499508a8cb36622224d0666a8aa02a00ec83043496726a576cf585318b296d0f34f1791926d52f75011110933263a9ca9bd0c31a9a2200a0038954315325aaa4ddbc1acd61acbc31b4e3c4e09954d44d08ccccce89a1d4a571056a5999111c9c05c0084f2e0e99d9291e54b0662ea8496e16ca61f22569251a80111111255843a66346aa345450250086187c216b5a995749ba387423b6384c792973ba368920a8988928515295acc50461a8ccd516d805c01e0b32c84d28e4d6daa24adf296505a1dadf0a6560d232904444492a23278513236aa55598276934501700b841643a3a59abcb7281369ac8b7467b2c6969715825aa6120a40011283100044a484442131486f319930f2354a86d0e024ac4276053414d75898d37078ae918ec736eb7068a82f6d53c2088a1142222aaa9c51dcbc480ab810a19009923282d2bcdc351e33d61cc5b3e1c634a55c810222a4c4a8b56f74cb464471003000c692e4324a50eb7774ed8690ed8b2946f6938c628b72418888a4a3a52a9b3324d19911100b803415ab8b3141d162aa4d5e3c255c49bd4da646249baca08844450e8dd4e6e09998e69488910c05c01a1315c599e0909214e6af21ce6a2f2f255eaace70966811111238436225555b822333053004719466155a72a34b79a288367b96498ba2a896748c159d98a9d088cce54444519d5649251804c20d4aef184481600cdea6f10a21e925b2f2e5e927216a78920012908012900812329232282237663934555411162679544576aaa015007931b216384a268a5b8765cb94b719c88ac2b7c9ab434a9ae0cccccd05510a1c968445e9a5159491d8048025d66b0c712962dced8a32dea485a1ca12da56e2b111a6902222224b5a4436765111868b4555433a017007839162154953235629b846a73c7ba7c96ab84acb9498a4121131123ba521aaa9888b133d299ac3480a803d218d90ba41e4b92de1b2dcd4540de4c4b15bcd621dcd208aaaaa446506e8222f12d48866402600d24962ea352a946b0d0594cf738ce8705597750e8d32c2a040011292c0400112920a4001130444c4e2ae6668a88aa222b8cf170a9148026005278842e7316548562f3158ceb96c95356ecb974d926b35582482ca2ed068d114a1410444d559998c049dca56daac711418159c7120ea4ca722a2e9c8ea24f1125a78768541144233331867545401200584529b511463734a73c98b21ca869a72bac87963b98c155550451098e0c4de1d91004801950ca6d4c516a8d209e9a6f09c661ae9a625f0ace9a3000000071143249793b9c88819a5625a2984350038154748a6712cb3627a246a7b71b63919c941062000895111124764437639c33732c285446c501b0079458113a42582b45796cab8b6a8297537ab6c96ba329a2128cccd911a4a544584dcd21154064018494ae8c611d565258eb22de16dda8a1a6adca3132e5044b77165527444022230ce47366c6897002ae8ad215622406818f44b718d8e752d0b928eb07718484d9482b93bbb1c33318888a19abc322aa58090014b52db88b1abb44ad1a15a4395cd6245d615cc19e4cd09045550388031d8c1e18d0b5381111b3ac4a13c4a2d188092d12bd4a439db53db009de234d83126065d10a4cccf34e9171022226c8acaa6a860240051468ec22f0b730b7344c788d92572e8555738e699734294443cba333308889b22bcb9aa9c0090015a1ac408bb2d633d4a921dc5d449254ba195d49ae5cd0905200089418800225868471e21e51d49555ddd4d199994d004800960f05e321a9a95a5e88ef11246accb0ae50e2e7128ee88000005a88297121222994454146308653947a02c8962014c3715ab21b3589754b1aa8397b79412a81116b3b74c79352229354666635017002a658c12268ac8c67b18539437a49b9b743539b45ac9a1ea25ed14cce044515998804c00e9590a686e5d90d89ea612d5ca2d646e1e0995e921800000b88a74c111119937b34362c8652915780138966504925ba32a4b7453a7bb42a8978e106200089485100044b3c939d89a15a4528c08aaa919980a00431a93b889ab4cd1a595464b1244d3b614a53c635ae4b1102ecec84a44aae7488c802460a2874530af3000498c35672ed5730a95366c2ed170c43c053a1b333088a1b93b80b22ac3119040d844cb39d4d9262d394a9a40dc9cd659c308ef0f2892674a2222aa48c8d002600744aa56e228b8e6912476d592d158a530f6d593171c258080022520a4001124acaaa4f46444888922f10cb2674d002800e2850b065270a94f638d3122ed4b796758cf95724c739401a2aaa988999a1343908d43414ba80d802142a3a889c3ad32493e55d134dbb25d64c653119cb4c042222648a4448ad34a8ae710c94ee03200a704ce2b0514f568794d318ac97346d7388f38f6877340888884dd249e30229c4c91129e0a35943bd48a8b30492e15cc03d1a6209c01daa03dd1a12843cd00cccc6b56544952e022232af0ae66af80285091278c224c060ee938b1565588eb71356e7964738b540484009480409114363334177444928c7711769b475a836aaa0120529b8031740a3a7a351a2b86965cb928bc625c495864b8aa123535561216638248828695895cc432994ca8b87901370251b45a16b0c69808c3792a4cb25973a41ba76a76b43a9cb813b3332aaa922199db8a894413a2c13233d0098018cb630aa43cd9d1bd65c1248d3593cdad615a43cd145540848ac534cc8471067526ee690ccaa974030e0462aeb52ce0b2d71643094f26990542592b77922697404804088933333411144452222147a3842a65689ab7201500568973114629362b285bc8a763b7ca9b7a5ca4c789489aa1502000894b0100044a482900044a0c400112921240011290a2000894aa24b122f1046646e9474d38cb0024008b8d6b5518e671747032c9944e42ac92f64736c8e36d9293c0249a13c09113c1c088aa4009ab1a112820894033d855e3cd5ac3343cd21e1d33ace3cd548022284728846aa768acf4c8030006ea4c23728b750b6b5246d516e8722d905587348ec50f20088a142a2119ad4a2bb4b20098018c1310dca2e2b5b9b4951bc65dc4ab39554262a3d4c3c80af30a628aaa6ccd4c3506648f68803200f1844af48a68c6f2c4270d739542997123654f16652b5384b889c321b1912a2a9c2a3b1b32a0090010b1548de1bcdad413240bcd65db1d2a43ad4624639cdce08c444d5d0ccc89a12a09111e54d9405800a25e844b0d2e4c908f26e95a1d9e62972d971e693062e707657613522921a44636501240635324789b5402c026a71b935816ba8793984a15a7a88124445a99589490cce089e9dd12559405400e0a72c4cdc91d4a49d58672ae1a29f1165b2ae9a2d32e804c22228f0688b2aaa444e6b095146ad52e02c0046998224492d4b56b50e9726d8d370e751396f18f66d74c10888b1119999a3d2c4b44dbb45480900245a2a88a311b1cd1b4d643934c3d2bcd5aa45ad13a4c083100044a000001321113245425c244c87c173378960ba871463029143529059c367ab58b2586ac74c62ba7ba18a425c45219190894d55214dd91994c048008594ae46e91e6d2898e05e6b2d5929ce616a24e31f258111115795444545557966634347308102a7292c01580b65714635a4b7c983c9bab839a26387a98120a40011202222ecd356a0eeee872b13886b1375860344450c822ed0c0ef81934b18877971286b4736a8d374ac794c12aaa3de39c90888a5d63d19311c2200a8029bc13288bd945c9cdc1d23621bb64b544ba64a35154e083100044b3c40d49cd299a20995ab4d1933cd00b8020a93442655b41de34ab9625e1b4d92bacd391dd0c24d086aab33082222af06506870c02c00c64e852a236e8b109346ea4d4c72e904d53656f3518207770c9b426631111364879a398692b55ca0124523a8b71106850b75609b86ca4279bca3a9c42b9a583c3aa14586ae8d1908a9249de316c950e11a404dc206c8986a29d41701332e0d59e461258d950e49ee6a67858080022500888a3bba1a652c4b24cd1da9c32552b5c80c1111b830cba3836504ce535ac1c56249adade43b42de1a5d500222252c4448ca80eeeea8ca90d7328036707852ae2f44c0e189078d2b56ad570878a73095655193c0088b3bc22d4db5cd9be1aa344c1ade500a11143818dbc3832c05cad359a60d4ae2564a39cae51b65009271211989457382644696537a7444388856a6012002751a169784c48bbc7c8b3a5292a6bc369c35a4cb395bac105045da190995561d994aad1509e69680640cd2c4805b1c22965d709a9cd5220ef18a6e8a0ed326a80321aa8417486327b991cc3338555aa6b30250012465abc893aa59a7412658b19b7c4b476187863499a200000946ee9244e8e66d4845949909026a0de214e59c0d6e44b1ec68115a82cc9325d299c56490699a88 []
private def s12 : State := ⟨[3136,800,1281,225,31],(readVec13 [0xc016006901420a0850228094029404902421208902480a4031808a044422111048814242111084841414209104482140c2051024,0x3041810c04490244121090443021410908442901440a1050425012409104841900c406103041500a40510285880c106043011804,0xa805082821408a02500a601220908482240912088844222090608284122088d00610]),(selectMasks 0x37cfcdc3fffdfe7f8d00 initialPairs)⟩
private def t12 := readTree 4 0x81800081400081100081200081400181200481101072805803 []
private def s11 : State := ⟨[4130,3136,800,1281,225,31],(readVec13 [0x21810a08482901440a1050425012409104841900c406103041500a40510285880c086023009801a4050428114049404902421208,0x2a01420a0850228094029804882421208902448222110888241820a10486803081820c086022481220908482]),(selectMasks 0x37cfccc3fffdfe3f0d00 initialPairs)⟩
private def t11 := readTree 601 0x24100064080108a4a8100068080108a4b0100070080108a482900042880108a41880021840084521240011220042290a20008a1002114428002424008452244001242004229182000981002114222222e70d06ece68810980a42e24112ea14c829286d136a57586a52c6d0b784f26c4954b32808889222223cb53c980a8011acb88a05622b1a1b934c5d54dc391b433d15cac349abb1247022222e70d06ece6aa10a008450a2300f7386e8a326c96a4f7586492ced343726d44ac951c2414001412004228a1214444448880c80099aae14409ea2051c52a4ddad5d224d5a8e55d92acea5457218331376101200642578338067b25a4317869542a619547891524367c349a761d04d905922005e01089659c1b21408ea4c52256d9dc514e89a072a526cd48edf822122244143613918734076005978a2424068a4b992bac7851361395c24185b363167b835c9404444454cccd5561a1e080d00099d4c728c15265460725d8ad291a61caada8a6df112a1e0ae5011111155392444473392387302400658a712150476b94c72a9c683b536a8cb9b987a62b5a9736b9c11210c4444ccc9d5955a1da4c048010984d15c40ed16614e899d66e2de69a0b2252dea1ee69a6b2703333848581114652225a67b8021001493732280193516a86478b5a9c7b59a46a54976bc2ca34b69c120889ab4adb4ac113a3b49999dd422009003150c0c9d841a3dd162b5bc564bcd365c2cbc0e262d213a1ad412e8a2222a6a4450a88f526024008c4d7562e20a90524c73516d8f0f2ac7573068f9586aa872821440011420042282226b2eab0e572e48ccc66734b00240064c302d4a1668d678ab38f70944f751928e51295974e3286b4834ac0c43999a2230baac1480980321121ad2c01aa3ca648c35392dc90b5638d4da9bd94c5bca044444568ca9929262222d2ed566668af203800b024c432618e794530f6c94b19092af6d494ae77092d566f15c11111135232a34a18888d2cbe6199ca2b80d802c09310c983d1e51462344ae5bbcb252c5c24abdb55a399e4570906200089484900044a452caaa4e26444489702d116f54ae66602800cd84eb0b00547274995362ed0b22ed4b7036789272978f157544a421888999caaab2a423d180900121309a2c081a2aba9e4bd359439634c5d4bdb44dbb55d64b022248b08accb46889736c4e0260104734c28280d74f14f8b12e46c70af7384a79512e2ca84b2c4b2aac89d111121a1b88ab423dc1998090033245128a60131baa64b3d8ac509dc62dbc654d4c5a39dd520885d1086a4888954ed9e59221930cc04c01dd58a92e300a0d4d7245a11ee86d1ea5a14c66ae69b2e3288695818233344461755829013006542a485ab803543499186a72579216acb17c32b792b78e1288889e51114d8c4444a58a24ccda5405001e16ea0848411ccf1625caae1b18ee5d15a5eae5972eb22e9822222254597848311116a4b7533345701900968186213a09432a32c5b4769ab475ca86a759bc6c734b8a6106200086100211424800224400845219b99a50c222253290c08cc1cbb1b1100a8043e24989d82496152dad3b15c650c2cbdb5c1bb564955ab4e560888870ea666444302b4ed0e0240068428a837407724c52f0d38b56cf16352b2af4d179390c72c00888821b800021b4db1da225b8bb3ca9455311028ce4c02388b6325d29e159ab56439bc5d0a9e13c2520888888a4af065262223372ed44664b003000aecd8e83220f2694696ae594d104cb573852b07504d87534c241480021440084520c40010c200422909200089100211485100045080108b0b31bd5a3acaa8aa9c99a3500904103c329e1db312ab09254c65dd48c239e4d3d92425c8bd29a4e0ccc6e222e4888870eaaa024006a4c2c903292ec8a4e352770e513567951678d350ae486b2033318b8891122241bc4a809001a930b248d21431654c39e2dc38d29dcdc2ce39d25c3a1ac8150f1236eaa462826666e92444024c108b4102b86404652d374918f6c922f583790d4ed74a8e79343b8bdcb49431d309999ca4c1100928522383dc4990119c8dad24315e230ad42b40d3e5ae3b1d4cd0222224a6d7000000b14e8686c86af24d58b2f64208a2c3201264e90b4d4e8790d6c86b7064f750151442434446956b5211118593aa2229370170097346411cb22a82ab639a8578b53964c35c7b968865b5a8a004444ca9de4000261cb0d0c996e102c64544182989dda1490e6ea4b0d629328c91e2614f1e4822222864cbc000005cac7481111437b74963a1395252010c1209c963548ba7ab43678547a63856748b7a8aa106200086100211434448a68562111156c8a9c2222738013003754541b18242a29c8b7956a8563ab47a6c8739b976a6b9a408888a28d91044456295e50d24dc04c021d5994850610ab0aa165ed8ed5cea518d25e2a6daa6e26849052000894906200089490920008944aaaa6e94666c8582628e88d464440300042b2a2d80684a685174f90336d094d6f387730cb72f4d09354c33bab4c2a3120c199a2a80918489583c3c42981ad1293248bc554b0e25c4da313d3da21d480c288b672aaa4662b07667288cd0024e0d05408a992a6c06c48f723095826d4f0f2359759124eaf53c18aaa90db9112225322b45bb119980980533c92a640141d1a2140d5cab38d34dbe462c9b8c35ca4e5000d061576000b0533286ab7404443308e4942a3336c0a4204b9156c698f914ea68c16cf072cf0e473c1921132cacc18888bc23aa999c23380d003391290988531e55e2a4bc35ad544a1de34c122dbc24c5cd1000000a64cd90622222eee98464864ed2ad576900a02f32ce9922244a87975106a574994e0d46c5902f14c1111142ca9aa08b0ce453c21a29b48098020b2b90920562655b131d2c4bdc2b9d5a4c34b963dcc4dc51048707230aaaec4d222688915044448b54d202a0074f6e62580a8530af122c947782d5316f66d931956ec9795c2418800224911121ee54e5cc8444559ded908888d4c04c015aa9d048421c910ea61ee996724d96f1e322d261b2aef26a832422767679311115985623338470140048527521310a932a969758a46ba5b43826ba6a7b896b99c08888ad254d104585e1ea250d14e405401449adc84e015d1298a3296e58d920e6df25aadce626a270526666a8aeb2850aeeed114c584844a96ea03200a30786e5613058f51708ca2f353428d7859746d2c83498d58111112d2cbb218888c36421199a2b80c802c3253109884e1955962c23dcb5d3ae3422b9cbdcd21c4f0905200085100211483100043080108a424800224400845214400114200422885000484801089ccd4a0b88a32242ac28942b1500980194dcc408251e264abe42bd5b153a09345bd95349e65b2b925008c888a5965ccccd1225995c08c01446e898a40ea10d311da4616ae172c5e6921ed95d32861650233332666522211740310094562a383602571691b97c4a5857c489ab789b1451a2b862a280b331d44aeecc9d49aa00c511e5806adb2826142ae8c9a55e0518e1d4a48e2454494d19e5886139a1322255547a486433012002455c8b830267325536943ba7c1687a94b719a4bc871689961214400112910a0008910a02c443222287b8699437859155163b209a45281046b23867941a870ab3c609a87c3c476ab98041c0aeecc888a9466cdd465a11a0c314086d0a040b15ea594e10e5e9941aa5f0ee915d23837a9478116444552128625013003257bca85104a394b58741269a189b673c6bc89c6a5249022416aedd84ccc8dd8ea1408511f294066cee8261b0ea54a19c6caa25d9095d844d8915e3816716442225687944633301200235354a8940247838361a7b89516b9857ab9ca67b156b8e10a20008a100211442800242400844d859dc5d4cccd11256e9589804c01c9121ae9c0da50d920654b22ad45f0aa27206a4ad5722de60100723bbb22223a1a9437598551630b402ab5271007883a614b77a9863143974684698b8e2058c5dcca55119d1d14cc04800a8d626191c251ae90c4e4ae9d545ea0a59aea4a3056123844552ba94a87a67111169529343786b2014004328a516108575bc729ba8563c2a96837b763c489b23ca9a8121240011220042285100045080108a10889c61cb1caa129a8bc5bc0130563d050acc580a0baadc1e13aa314bb5e1a2641934d5cc34cd0222ccca930eeeeb3548030a6c46428212ce0c0cef473788b04b12649971682a745093140000193088992251a4ccd305dbadcc0cc12b8083b0cd98a3e1d2a134211c2d634365182934e4b0a223174a86cccc44528730ea8602a00644f9624380f4c8cd6f1347788b712e87534f0876b23930241880022521240011292144001128444448c108888c14f0ccde9d725906e1e65884f1e09c1855880ed166a1411e2ae51422e9166b02a781111124302222430543679851c8796ab81257427081960465a379c3469ab0357b093bc4a9014da2a86122dc86a4d1599804900e64a01b169a1c29f192c570ca45ecd61ca8d1466dd5224000042152142131b16b6499a53c87907a40167046a1930b275983451b283462658523b9c69000014c98c84c849ad129555db2202524f01e9dd50055158c866f2ac9a860e4864eb186c92404573056744444ca862228ccb4f666030006eb58d032204c6e4c5174b88f226e92b536f09528cb79382ab4d09c24c10d9aa3330090023c19432e1d033dadb148a39dd0c4a2bc95ba18d2b4440c2ca5886504548ee2536b766ac8e603001935156d2d6056f254cf862a8d268a431362f8a7068f553c2a2214c4ac49d38888d3211d9abb5900a8033994d20e085d3a5e5dc9339c2ab4639956433c21562cd00c222334f4a66488a6e91153684d0b602c00b0e6342e56190c76777350ae4cd52a858e8b8724858d34020c40010c20042284900044880108a42880022840084510a0009090021142222248604444860f2a6728cf639112d9626ae64e1024c4092d6a74c76b481281512d8aa09553020888a2b1a21ab199900b802112b5098c82461bc54ac35953c34ad3d939a1432cbdcc406aaa26ed0666689253314e02800a44c6cb37206e8b1482f6550d2ed50378490f852396d920000210b10a109990ddda2cbb064449ae381ab823d251a89534c2a309241cd134d882b0cc480000a642642642436cccb2a8e0d0137294078f0ac8a88a264f1734e42b587262f73450d5120241116b8a3456222b5bb7a72869340130037561a1b2b067894296c85439a58697a3c8ac154947229c19d2445110ccc6549a22004d4189c8d022ac611c0ce1e45896ad6e5d8b2a56e99eb1220811119795597c422524376ba4387650180043321a126405782b2b5967ba8397c6a3487ba59c69cb9a012c04001c0200422905200085100211483100043080108a42480022440084510888893bab91112222b3d41cab183a00289e0bd3924248a135429cde4c635d29dac9b6454d4659935d20c2c6aab0af7045122e8ca02400e6490d54b6cca84c2e9275173502e98650ae33753786a692410b3240c44911119abac34b52d00900219bdb454153139b40a3ace58d62a3dccad5a3c8e1daaa4ce08444490c2a888866722caf12aa02600c475055908ae846838b36cf56ce33158f36c3590b956af7381111113ab3ab1aa2bd0b5ca2229b180a003c18c955cd22191953b28dcc32dbd4c62a633cb0dc651c65100000012a74f4488864b7828648650cb14c723020a934c11680a36990e56b464e338624f7316f3458f442493912088a22529db28db4d1a99cae3b4809c02113010e0a181e1bc2b4dbd13c4ad35e2de3c5545acb4e556083100043080108920a22118b91111aace1c5d32b9c2b180a803a4c5a4e393b532931dad63c18d625c48d31c4de30c514d5304444446acae7482222ec8868a6e03400b2d02c4296c8534566eb95130ac6f69872af49074ef9134222722646645c47b4ba69c3333546a788852201308501c2b96b38392328461c75aa714b5c956a97c97a1cb4a8b015ddde4862ac8c6445ae0d5550acd1c0540249219c706164d0dd49b2ce6a2a49932cee9da2d29a9a280482900042880108a41880021840084521240011220042290a20008a1002114428002424008444444554d498d89cde908c205815d205015830569e6e72a10c98d65e8ace0ad272898e6d1e488161155554868433a4201790532601c85870453367ba29c41684ba27793a2b4926b7b8a044621d95114ccea1ac94050010c8a45f2129cece5a7289d6d5ca25b2a19451d5ace49630717221225156163a432407500584627b62599536218394abc316a7489b94ca318318488c1c445d4a65c9194912e1a58ccc06801d4c986c65ce2720f1492e62a09d5a926904ef1a29316658428800228400845044665d951110ccde55ca8050020c8986c652290cdae1e89b169ca615ae5a16c9e9471ce40695644455533717925013006423258a14598735769128a4a97c86b2376a9818b7484000001cd5316088851195c858855e4eea865a0c1126db240815d8852e20d459d2e85d5b14dcaa227000000bc2ac97883215c4b3213218659a628344056b96b808014c38a9795423b71c2a15743179a79c13332b20d0bd2239a98d5cc31111223e280b815041cb510a15b21a5ba9e454bd40cae58ab44e4dbc1ae52022222e6a6ac6c48765310ef0d208200f444ca3730ae38d86e509357068ca5729307748b2752820c40010c20042200001178caaae224642d0f664286432c149934aa0c32a90122af7065948d8e497068d6274e4750ef401bb08bb2222aac1254bc999c12009803292960d24a19dac8bdc635153095c4bc53239c64baca09602000894920a400112920c400112908a088d68454ccd6990599e29ed3110d5406432081c9ac64c1091598e95c618e46a2531ee61eeb1d6f2a4eeac053ab328166222244491673376555015005849239b6023543a42c87196ba716ac89bb73ac9ca7b478a0088888869955510ee1466a32510d5cc05001d8e28ad6815d10c90ac631e5a8671618dee325a86324dda904aaaaab034c448666302cef7072648e02401348f6a27004e6b8c6b8964ed34c30973596f0588d5169354800888a1b00021addac66491abb0450a12160dd3c80b80abb2452994c1b2ca594b1831dd1c14a0828888d30c64c70a255108eaaa646602600acf8e956a050b269494d6392e426e534d712375972d04f1482131392408a2221ca9e63b41542999adbb3c80a803495c16188211da54a398ac34d2b40d3add3b655be4c564d80906200089484900044a46626668c2e8888aaa518d52d564402a010e44a6994092506ea62d51396f43786f0d3578e336b4917404a421888999b92ab2a34bb0090021a130a2c081cac9addcc53213a933cc5d645d43e33d5c8094e86a326664442ad0ce0240068c51286f6072856576ac30f52d4ea3128f0b53588ad9180088881aa00001ab2a2dba90b52ca3455191938ce4c05d08b029c2533922bd90c5e3a6139b03e4d08d8888c55cccce16e584a649d1006011169428aca6cc11a30e609855e99462eb1ef1d9eb20e9e606a4318233355561444820150063652784749034ac5aa186b7299a2186b7b429782c388000000105ee88d4c51189ac4cc5d651ea1e8a24811916a4c2702c9855ce04d5ead5ac4496f18da2702227223135a386653689774445390140052874826c90ab47b67b315a8696193b5a871cbca943ba9c120c400112622228650a746650a4aef158c6a444acc03201689942e2e0704c4d2d256b48f8b0737588b78f14d912769542aaaaaa0939219a088d4dc1a21b9009003b435c289881522d1aca39e435d4c3a13955ce51b4a34ce08288886d2446b0a26f11094a6e464024012cb770928c050b4588e783536c2b46f937158f56ec6ed3c2482900044a424445730f8b4630c4f24e666689295402a0108ca546927588596f642d0b22af1396d1396d4f8c2b526f4c111113b2bca2088ad42d222199980980339ca908c5a219214bac535e44d3b62d8b542c55bcdd4cd0424453152aa8a2f0504888670602c0086eac558988a6476330b6cf57042f52d5032ced2f517330329c1b0c5cb90889b3d3111124daaa80a001c21b98d1492955acb6239c55cb2c63c8de243dcd32d6500291114f2cec428f0d5164444666ab6026009268b0ec4c4a46cb970348f22f69135994e734c36aeb34009999cccbb510c51ab1a911122253c00a0043a2a9d14d961a14e398b545db2c0bd62b5c655b3cb44d009246674690ac8a90a4310d936e4444a8d6f6ee03400683270580984f0e64f51632cb869752cac31534b6d38af95c194a940b4433a2088a2252999ac4b911009801b52e10a60421914214bd35e65cbb28cbd65b42d4badd52066746f0ac8a90a4310d936e4444ad6eee034006829870560984f0e4f51632cb8734cac31534b6d38b294c2253336a657654216a344b6222247a38017097815b312aa0429084c95b4c36867b839c97a85a1bc4bca20cccce1590a0a21e9add1095405002945c98e0e01691150e684b1edae5b0dc85a1e6d8a6a4059699211322485711366bc3558226347018003475b91a10265992425cb7638a9ab43c86c7a9ba482aca412414800225241880022485045dade98f318d56519555dc8888d21c048010e6c585c314a0b161e1a4f12af0c52e5a9612ae6a1cee6ab000000c1844756b21338b841221756937aa1625403b994b2c90b07381c6258647b2153c877568a489e100000210ccb999990a5ae3a90990bc2053155b2824c44e18419c32392dd0a128bd5b2bcdd4b0baccf0ce6f24530b27684868a22c804c00f28322f70414ec6982b2516749674af18d74ca306b91c00888cbb2a44bb1bcbab64199b52c00d212a1958b8e3831cd05814e342a563c92a5c32dc3955c1e4f09622208c691f14d98c4451daad0ccc9e50806401d6d720604160c8c9b24ead931526e9cb1ee6928a7191aa00000024aa927831248869123168540a51ac365048b7a83088c42617b936192c746197b3792796120c4001129444448de50888de0e1a10cea5155498054011eee4606808d58ca098eaf11d69e59232f2a59af25e9e88267826a12222545311485b633301900873b4b81410283725296bac4875b67a9c4c96a9a355941c444611a520c8cd88e254d5d2c805c019158a858681a1cecaca252e95dcd72126169288ee66580000014ab9c78321488b921321854ca61a37650484758308c041b23a9667912ba386922793796120c400112428233076c73506ab28cab0ee44446900240126eb62c3612a4e58ae91278d57062956d990c8f550f95481435ac0a19bb39088a34c9111a48098022d3ae289081b944bcb459d2629b521465a4354c533cb080000052a5b2ecc852d6d9484c861029c68d5d4108722cc22e1318a68dd9144e6895a4ca5da658722259437586c11143b9743502800321419a216907ac889756834abcb76a3546aab56b8c1502000d01002114b0100070080108a41480021440084520c40010c20042222224b0f88b6b5066cc8cf251537308e0260046c22d38aed9566b71525868b730e859136944cf58e90a84b58088893aa5aa199b23343c53cca4380980119488b34346559aabd4e59242924d35bd4c2e25bd49a12d0000000ae6cc6a862222e4ae58864d02d17528200374cb0c0986ae85952ae479536874536ec46ea52b40241880022444458a1148888d1de21295a8d596a4064020ce6c6068a9d0acb21d6d18dd169b2e55dae695272dc9b2903333288a7a5671111984b686870134020251531a8ac3a9ac596724b7428966789bcb479654259800000299d8c908444716996cc9a05e60e1484806e8d018815f0d2e5a9948e5d1a6d29d65d12d660418800218400844cccc9565d6a2199c4447125cae61d804d0280ad4c4661d8e9a1d2a2f248aade11731e5a89171a6d09690333328787485611116a69527680134070251b316b963aa92847ac5b87a69245a67892489b425981286bb584a22a771111639748aa629555c3401200243bb1612958577c984a36cbac8643b9a7b826a53c7959cac0d511cc69e28c85846cccd5a21ed11804801c9951062dcd0f2630ea26d96499461e9ea52a6d9497268094648a8282958115333347672a569012308074a41ba2393cb6c987156495c26ab7bac452156753b9e029000428801240203e4020150a4188002184008444445111195ca15c9e1a4cccea98b154048c100d46c520f216a6b15ca6da09e315a6ec9aa25f1b25ead29811116492b2333498a49655b768501720405521c192335a358647ba9cc496872a97b8468ab36c39a04445659718e58888a62d21d961c04c014c9044b2de924a9dd51a26cda615f2ae5162acf219f12684b0100044a482900044b2aaadb4dd9211199888aa3446124aa4500903e1c8288d9042c19c235e3ad4be514a358d63a341bd34b55d5028888432c4a4466704e8b4d2ace8ec02600a6318857254e5878e31348acd734af4cb97116ed270f74018999940a911122253c2b354dac39c80a003a0b3195d13614a1cc55bae340cb9d2dbe42ae44da2cb50062666502e44448892d0aef6cf74c7202801282aa65744f854879172caf502d6752aeb30d8d516d39400bbbb344351e5c1b2cac1911132221be580928480aba5412a214e3bcc09dd21dbc355ce52b1b50e59a653014800320100f20101f20100a859556da6ec9088ccc44551a23092552280481f0e69446c82020ce11af1d6a5f28a51ac6b1d1a0de9a6e905408003404008452580800380400845241480021440084520c40010c20042290a20008a10021144280024240084504444d6ee9d555488a9da20e6e80480249b0606c1692189624dd1b29e258f290eaf25d19d2f08d0d68811111133332444277726359706400498611373047a817bac265892865a9bca9b5c22a89b535c9815614c4444ccc9d1929a1da4c048014c9ad45c40d69526899d26e09e11af2b24e1ae1ea5092a66016663158422275887944433301200235ac6ab40243693518b96a79517a8cb18b9c75ab6787c4980d4555606988911dc9b21d6496cccc04c0191329716809cc92c60aada71c55a62e8dc65a2d21e70a6e887535556482226487111195635343601b0072aca513102875b2869bc47a64539b8cb8ca764994834a9a2120c400112a06a210c5f0e8cd954a666513118dc898054008ee6a26300d0a56ec61e971868f1eda109db2ac559e992ea06444a619333222551476978013004352524589034a2b169b78cac178b9a6971a688ac66b792044444488ccd5551c895ee1cd99100a8028e250449480e114e29f11ae59f2291e5aaf1a56f1ee2670011111540005436222243b98b8cc6207a039a271268106861c54a37b9a435b97883b45a759449b9c1062000861002114549288703266674ca43022f092ec844402a0056f8682d007258b6b4f896d3230f4b8cf28d751974ad0e7500889b422c11422b332abc9d009003152488b63012dbcd45b9e215a44bd619aa44bdd5e21ac906a2aab02c4488ee4d30eae4b666602600c98994b85404e69630556d38e2ad31746e3251691313738241480021440084520c40010c2004232ec8836c26acaa2aaf32c888444402604f4108a43248aa966f314d8d62f90742d50e7974c7370b17402b8aacb54b221989a2252ac3c809004311ba9a425a9a8cd45b13db438d495248bdd313cd9dd4b02222708d28cccc8d53066eee8024010a4782c350ef6771458a934930b9646ce9364aeb348a72c3bbab8e4dc21e4d89999acd1111222009033202c3db999213d0ae434d8e4d32dc4a534648ad3c1d45016e55426d12cd2c306c678aaac5088802408860b752e67890a578a2ed4334f17850c25752f8f12ca9402482900044abc53a258a2acb18c349999ad6113123cc009003a15bcd58299499e44a8b5658b543e4a3b2dd40a56431e5d60922688846a4546939a7133338442222012507417b873b8432034568917acc96a5b5c896aac196567b9e044446d6498000015a4f048ce10a29651ea0400de2cc32c8d964d90968565adedd1a49b1e400000049a762121222996b5b13384388793650021b87932b65714ac3c154baa609945a612c794189111dd5cd8444516108998c04c0196609d05042a5b0a1d0a6cd6ce9d670d612a2e5cae240286987a69455a63b4ba3333598222247701200471568b3b053273c9a51c467a69418cb7c9891a86bbc5a6120c4001124ad8a5024448922c88eb72ea4666602601152b8a8d6052686570e3952ce2ad31750f56d8f56c5513c1921a5a9db50888a223aaab18098014c29320a083a5629db94ab43b461c93d359d5c4acdc8082224a6888a727332578d086ca02e0054cd0a3232098ce92a474f0ce77854b0365514ea65128241480021440084520c40010c20042290a20008a10021144280024240084444444951dc888950e9d70e950d9ee621a48705f0a81b185141ce26dd16024e94e6e12800d2ad4a703333a411118788972687a22013003924137810825426496c7a52b758694a65b9c7b9a56c4922a280b331d44aeecc9d49aa00c511c6582adb28262ae8c9a55e0518e1d4a48e25d4494d19e485697514422256817a4463330120072338bc9402473836591c8bab67815a9195ab67cab65492000000c90444c94a910c9caa465a2d16e1d6698101ec4a45810eb195e289da0f24971cc50e271867041111a96543a96967265a9332b480140045228161b079c3c39acb7548b9a78625a62853b78ba739c120c40011289e6289304888916d4446d51560d8d0c05c01d8e4a8570094e15ad31da6a218e6d1e92ea1f066cd93288755ba86a342221ba534666012007397285c5c0b79264a173598a8b413c9b1a843694568c10a08868d19ddea4445616cd8d1c05001194c9c872c1969ca86e58d2260f296e5962ab1e26ee5840000092362a66462892ed2ec450991432566008c8a304776d26f58a92e2b6d54ecb858ae4d281bb98a31c40a8a1cab00900232a29438bd033c591cc322bd0aa49d90cb51549d40083100043080108a42880022840084510a00090900211411614828434acb7925226319027305a968120874905ba3cb7a6594258c376b5c69137a4b8c960d5544dda0cccd121a989d005401508a4d5ae40d23121c668b2e5a885ee063119c6de6e30000421621421312133b549760c88793560157043a37a2c498b5b12a8954169b205a6b38c1dd5aa4690c88a06d50d99804801520ca5f1f019e0986a26d70ee44d522a86d50de2e9a304133329a95b96412223883a544402b87108a163232c084b09a31568779c56b1aa659b4596779612c04001c0200422905200085100211483100043080108a0911125453a2621b189ce3b233ab00a802c149665231c9ddab894648c51dbab3e24b2dc3c58c99dd510845244cae8886a62222ed0af0028012c6424356998656cf50b390b672f4cf4b368f506cab172c24111140b2224398988b3caaa80a002311c90ada2bad1c5d13cb58c1cb53d1cbb45e52dc3e4cb06444446e366666caa3222d6f8950acc028008a53243166eca74f18b68ce373499168ed594b192e717442931592888aa9ac324be09daa21a34180a004c11510e0aa4bd3c1cdb561b5bd449324639dae35bacd51175696a222a6b12ca2f9544450e7328d1602400c68f7342a5385570d48f39930ac6e9630ca686f704ad94c222999311112c5548bb5486572648333354801200c39791615639a3846b57a9b85a4c722bc48a676a87b2caa104446594d10d194ef30dc9e189a1ec050025d48870651ae1cda6f216ad625e8ca0d968a51e8f2a704b0100044a4905200089490620008944a2aaa522d4444488870d90b30a66602e00696eb8a605269684331596ed22ad0f5712d58f62f4d05974825421a8889999110ab3b2809001b213a1c881ca4145ab0bc54c32d5bca44d2dbcd322dbc700222224e80004ad79768b1330a6e075484c6372e20642c364f2a8d0eb35013174a88cf0a4b0d302251555917222446976a859853301300342485a5a029324b1987cb6ab15687a93b7671cb686b898199984454c889d14de804800d45091a184230c9aa5ce16d21ed14e6b25d6a5d1eea1082221274a538646797753b8964016003a129275a08ac86247b9153ab48693c5c5349714b57b398110999990c211112aae44dd55423ca61b00a80328bb9b5401561a920c3e5b4e324c5d25b4ba3dcac14d520cc2cc6924448aaab34ae66b0802401242c6ed4b204f0a7491632f982935749166f16e88792411888a12b361112bd2c5e34b949d2aa22009801b23c8c530132a513ad18e4dabcdc51e5cc343e4dd123d3087466682f68889244ad32e6ed6aab706c024010e2aa739608eb24952c43178d502e797194d2ed5649914c50acd33a233c34332264a91159999ac4d009019208535a211e45635c0bacd3a8c4de2bcd35ce5d2bad9d30986665b15f1909546215526dddee888912c04c030a8e6260195c909ef2468e1b2865ad52e30e98dd152f2a057822366333a4479944483555628901a0073215294603459c5ca8712b93c782681b7a4b1a659b9a12414800225108d8bc3441111249c3bba9b65d1a4a9a0090052ce0bdc01343d1d9a654adb44d631a2d58a33aa4e59b5300000064c22264b8acb492ef250c310277360a0d0292aa0c7568e53846d4b6ee52748854e92440888b3bb111159aab32a3acd241aa1b009003944a8b0b813c52e2dcd621c61d4da55c9a321e44d3d0080444424e10d8a69a4ddee08d12665cc05895631d05c7282e5ec1a4d690a0a91962f1a95e2b2c8ee7895155263a42ab2717324432605a0038977157460489c412ba9368ba518739b6c186b248c1925100446c88ad57224551e2998e950c049cf01a9932c609d8141ee0a568cdee6132b2e8de606a5680 []
private def s10 : State := ⟨[4130,3136,800,1281,225,31],(readVec13 [0x21410905202881420a084a024812209083201880c206082a01480a2050b101810c046013003480a0850228092809204842411204,0x5402841410a045012805300910484241120489044422111048304142090d006103041810c044902441210904430]),(selectMasks 0x37cfccc3fffdfe3f0d00 initialPairs)⟩
private def t10 := readTree 100 0x801aa040011292c040011292414800225241880022521240011290a20008946663511abc2a5977479a333385601200218b6ac1053466237c59874cbaa2598bc4a6985bb18794435a41554c4444ccd111d1e118e004800989d545040e564d92a09f26adaa4e15ea1ec9612699cda250166315842227598944733301200245a56cc8024332993918ba657159a78cbc167ba46b77b3941198d4472c9555e2121ccccd6d9100480084a69a4c414d1d6232c9626b1deadb131925eac5ea250d680466351a792a752a847833335554401200712c669890534b5385b2a71c892a18c97b7b469cbc68435a00911105c4888d4d95b251e2ad615cc0480184e0d1a840920a50e9ea56f1a2545ec9edaa2670d5e95aa880000032511132685527329406aa49b8561a7344105b8918a870602374a6c9c2397b647b1a52b9c3a9ca4091112158888d4dd59ed925a9654e80480084dcd1e600926e10e9a8572de615ac68ddb1e26c629967288342826416333b49771119444568775c822201300365cb2176034722a72845cb96aa96b8c581a9bba89574a9ae120c4001124444492228c892b0ea8ceef2758a66a9003001624e44cc208e767519922b50c717498d2a774d530b8e99354000004ac332190888ade230111aa3c945548a0c00b61b3903bb5c29cd3261ca95905aa9a5e425b4e04aaab08444686e2eed7135086930024004cb228af5004a67078f4298d730952378cf156c77573538241880022509200089238332156222245c5666535543874401700b18723646025493bc991b7c8a4c538ba97983b4aa19c5baa41198d446c9555e2121ccccd6d92804800850a69a4c414d19632c962a71daae5d2d9f2a705e10d6680000027111246b42279b888a8673513a754630029821388168b24a5769a4579179042a569c49c9a19d555d0888d0d8462ea6e950d90c04c01eae209446809d964d71ed19625928e71e2718852252ca7038a34816b89511155b5a46229c674333495b01200247c31a1523375939b7c468ab8467a9c26c8a7c8a69b65bb014a2ab238b3425c88b3a222c194cdbb19d1c62809003c15a8cb83249a1e52d23e415cc3dad359ad496530c131d590a754f0ceef0486f08888caaac46f26602400632b550980e8a6d68b70c632542f4d1852d1563784b73442482900044a4831000449888b414be599a5a22aacbbc5651223c5009804b508ae281ba32da255e4bc11b1db4154e4d8a943955c34d500aa42cc68933214d46ab7046f0d20328e63048b54cc8a0b81398370e64cf70c9545706e4330f77382088c54a1ab33311149ad3ba1dacd00a001c115890d83b5b53b3bc529ce5a564a9dc609a4c3b2a64f088aa34c86c44cf222a6b31486ccc0280064e4ca33612ae8ca578334716f7518e728d51679196f1381a14320b199da4bb888ca222b43bae4111009801b2ad90bb01a391539422e5cb554b5c6640d4ddd44abcd410222ae788492e6c668864eeb3264d8f76aa02c004b442289808f0b3572ceb93715674f04d8d7513174c7354274449c61777526861113248aaa32698320150095377414a07469acba6cb98352c698b2358c1b2358baaa62044654950d4dd1dcaa9a648e51804c0095a1b05c6422b0e8e6ea11c95916d88f21c491166ee584b0100044a4829000449111159a38aa2a9a45ab4a9399a4b35dd80d0038c315aba9d9a156618d33c4d22cc63b41cd610a364d24c550444454292eaaa7114ce6c4890a6ccc02a00832ec5454a8d0717830b6f2778d27484778f22f9147794000000210990a190b391249c34a9ae6653add40d828153a5632b01933cc0a38c9c322c62998a34d94e510aad6a68c486668d069972a44468eee0300ee20b2b54464e530588c63314ac2971534b2d78391478f401d331888d99a450c21caabccc1222332d00b816103b5c89aa24b2b1de5413a18e45944ab63cac5bd2e25316aaa622234953890f9174cf70c54666690ae0240048aea2c356787307192e84d729590c4e4cb972c90f353582492488de4e86aa4888915a159e21255115e9aecc04801c4ecd9280a12cab22e46959e115e25b1a5f10e4714ed72eb8373339599222285a46a5b7634489566801200418363a7902746a2c9916758591a7ba34b87b15c8654ba414e2209c5d0888d9944521a9d558a50cc0640150eb2061c0a14d898a4eb192e26dd05d672eae7190ade903393364ca22224554a67b58874459866501920c1338360c92b062b58b4a517c91978ab7ca6a18b574bca6004444099400009d4a7199505c8ad632e8dea9a2e4c711a8188412014a6e1f11d4d2254ee48520d4a5a90735411117269c5479438886b53556344401208b2604181985964a3a74c3b25237ab96b97a8ca562739aa60264ec5af08a18211dd315952cb0cce11114049e8c596626e89c0c312272e9a4b0855e997262dc69619d0ea84a59d9044449d50dee2ac9611a8ce8ac9951e004c00926186c4260d98b3114f29ca61d62d2ada94e69ee7172b0611187774b39253788475b9426a9342501300456a618170b7687cca32ba945659a24831a99c3b52ba00c4455154cccd1e321e5ad488ae19e1804c02528885c540f0a0ea171261ead9da532e4699c9916e678 []
private def s9 : State := ⟨[4130,3136,800,1281,225,31],(readVec13 [0x2120a40510284141094049024412106403101840c105402901440a16203021808c026006901410a0450125012409084822409201,0xa805082821408a02500a601220908482240912088844222090608284121a00c2060830218089204882421208860428]),(selectMasks 0x37cfccc3fffdfe3f0d00 initialPairs)⟩
private def t9 := readTree 202 0x801aa04001a02004229602000e01002114905200085100211483100043080108a42480022440084521440011420042288500048480108a211112776722223334a549b6701300475114c7028352893269ca8b458a6549bc967bac58896ba349e0444451090d89a0a1d081c5810d5e46c12182456e28ab1d6e4d499228e6e4b1ce94e28963811111229224444778627387061409b56419025480a13c78ac6539ba9256cb338cb9737a8b5596264515494d1229eda08891a404c00d16ea5e5410a14a9d4632d8dd2298c5f2db048e4629da5a58647c147382255561847b33301200735a5ba6c02494255398c61a728419b7a617b8a69439869961214400112511086a624444cb2b792a6aa950024e068ced180704a0851342c9752f92ae2c6975638f03356d953c0a9cc929c1ba25233329c80c301399308da4a9b04d21c3d65a12dd3e2c5163c4aa48bc5c710eace32a8a4452a6668ce02460ac85438a930a6056579136cf496ec309352314ce758d71c10c412a4c911132398e619a9b4abd200b80432d5c61c811cd96614aa0c3d32a4d0b3d8badd231dd361d2092113948da1b2aad0c88bdabdc21c34809801a95310be032d162295cbb461d60dcb1c223c5d35a454bc52054eb730445488022290d2a4672034c668b196a236e4060404b538e8d0ceb73159238f0f28d6d30142b4a89111aa250bb329cca2009003499bdc3c0813223248cd65ba99a8dbc562de3146422d4b090920008910021147844a29339a25211115a244756201300397c6414103ac8a554ba97852652b8c679a97368cb68b9ba0004450dc0010d50d10e619e1e8842e831588452a18249094a10d65edacd61ab1cde06e5ae4e65842880022840084444454cd1115e5de48e54e18085004ed4905c0f1281da6194ef22695e689b2ee989d63231a48712163384456565270130068732597446038294a1259a468716a5982a97853a1b82120c40011290920008944ceac4934504492a822226ccae4e6880300072636c2d404c8e558ea9596731524eb1970b97357318a874c088b21ba192191bb80045e338854d2a820bdc8b04132b2a1954dc41ac9525994a5d3960448042aa477124446cc8332886d75106c02a00948f84b3340490ecd6a782d3447758b22f16790f82c693c24288002252e1924449110dd8c6048ccd26405402a5cb1ac4c410de10e5e51689b15ea2db089ae9615da6a605568b14367721b4356660120034472a85c5b067a676281394ba1c935472b9381ac59880459ca90d9496a50dd99805400d8d0a606c6c19e55589e8e12e5ca550e29305e8b1622081111594442365665235794a3587a2018005432a1166504789a6ccb97a382834b5727a9b89b2ca6ca00c444661a1a52cd1555ca9ca0ccd1a0058018891c455681b0ce56225d32d6aa09ae5d12e5eb0ae2b2804188002184008450920008910021148510004508010890988a49a91114b2abcccaa9aa22009401a33b0c8549282155a44dbe31d09d63c5b52c359e3c65be500222d0f486caab30e86f30c02a0446640235750c128ab6d13648e72f0c8774f6c3098e8b320088b21921921963e00045cb388555ac810e648b041a2b3a29dd1441b952cda11abdc4ba44800222086e000086d117078a85846552e2b56c484031922092d0c4a8cf6794879744b06eb162af9513c2000003434b39c21111ccc59b222437608a495928011771c207c7b354689aa463b58936452b836a59e118d0b5999b4441112a33bbaa009802bd134d890b81b4113a354c2de358d622c9ae224dbe48042424242761276eeac9354660900aa0f169246e850d4e210254c7292c30ed2f8241480021440084520c40010c200422f068347733338222690c68eaaab5048024c1164ae3392a0f4b2e827916c58c914e76c70499756c8f52b4c000011d14a88888c54b261929923382c59ca3000b9bae388e2931a44d34215d2c929a55d1364c34e0222312e52c888892f04ecaaad06e02601046ca282b0b92958f12d5964d2f165473966f44d74ea93821111b7538a44444838865b5276526990120973031148c87948a52365ba7cc7a263b856b9c22c65ba4a204445e5d0d14d549dc9a50d18dc060020949845529d2a72cdc9ae62ae58f21531a628ca9d2e504188002184008449154dd8f18c444525d22088ccc9200542e9827145050e0e261ce8af194b251d96ed8a71e9219eea7855559868441111a286294443330130732026551418463c9b2a79c867826c9aba4b8c7ac97b941241480022524188002252424800224a130992888a10c444519969c8cccc0600195ef04c4098dc9a4ca62ad917211e9672f26e116e5e96268857758aa435866aa1232255546601490381277a2a95260562568b3149c46c73b8b37c4b91c849982a18d2594889da605cccd911215c04802104b0e4e408e9173119d6072ea986dd626a2d56de992e6829627a3222953187444468a33301500741a2b7c302436344aa9b178569a8617b5c58962c9b58980cd0a24da16044469509d8d61ea4804c00d9ca505441b212aeaee29d258a15ece5a69612509ed6e70769264a5556841111436727437ab52015004832a91910567cb7b7269ab83c782c436ab549a823b9ca01d9de614d2a066215ad25c908d2ac04801946a9e0e00ec9eb2b22459d4d0b250596df1258c8ee6e7046888599044cb22242ad2e764a66754ca803001182e88278052757538506f6b2d3570ca56c90f74d2eaf4c0888b2cb5000002cb5e611a12b438c19cba51082865c2032623591ad4b539c9529348923de4a0aef1a909eccd08844459510e1c9489d2594064014e0eb07040d0a8a27250de1969ca12d699ea6dae5e316a0067763426a311114265553b3944017883c9a507121706354b5b6a9c4728a9b326cc284cba2596204465e5251d4cd998c95e6a0c96292da5405000dc8845b0c11e29b1aede6a194a1692c8f22c55d2b26eea058080038040084520a40010a2004229589991c4451251c8c5d2e2915d565ea28e0064024db1b14516125ad6dcc4ab220a9ced59e52af08eae308e2b800000cc4b8877732149b6321321754a8519762045c85c607061932b8a46b21a933461b9a2987b39c098e9d04450d114d62c5729c888a115d6004825b00e2aec50a49150db229ee5cea5972271c5adcd722ae9841880021840084509200089100211411114532442453282aa6643533017008b9661a1a43837962589c7baa3c2b59752b69c8475cb89a18445891c9198915ead8ccea406601d168a45cdd8c214e8a16f11893295daee90624cae62409191136444367736685b222534014029b07551618426a75a397b6588613c7ba3cb482ba83a94112131888a11a39a8ab4dc94d1c442b3d12100e0013c2b2c89cadc155d239c5e31bcda35650be31ca65d3c55042235116752e8aab2e644448d0e8c02400c70862b3144a50b956c8f8b3674d892e722cf596f2d342c040011292414800225241880022523111124699428246bb28655a78393324013005a471b19025373c5b9947286bab684a973a5c862c67ba85a808444991988888d0da5a1711e94cc04c01685205b18090e0a4c92a72d61e529d72e1ea6e6e1eb16704422246cca4444688d4ad0f308a02800d266e342c04d745885876f08b3530ae7795172eaa32f1300899129199a4a32b223280b80398c930c2101a495214db3c2e554adb3c63ab1c50dd440000004e642248d39298ce37162e4ea76b50c74a1230e2b68e0c124e2c9144826d6f490526492d933c22111a8394225363795a66a83936440140048257171802633426bb5a6c4925389a7bccb87a15987b9e00444c98000c9658d8e110adc6e2a5491105e9dc324c152cd8a562a08ed6a5a6981946223841111538949276336938a53457622012003846a19180985c242b65a7cb849356a2b76b7a3cc7a5b9e16221cc85d171499884451dacd2c88ea50cc064011972e06841608e0db1caf151a4a4edeb2ae51dea61aeaa84aecf0533285446c6a22286f1698aa5468602c0092582e352052b0b478d904a9750d78e68b56d31476ed750000001e3321d5990a53cb90990b42dc414b54a820bc351835039c92e209e3895ca4aa58ab994b0906200089484900044a4222228472468846eecc52af492a0c201290ac2d9408f7038f66550f28a46956af126d4590658b340889915199a4232c3223280b8011ca928c2101a4b221dbb542ce542cb3e5d09bb53dcc50426a43042a4296a92f81061528494077506a0eb28c24ed286ae30ad2472f6c34c2f0c10c094cda9111bc3bbab412222009b02c8d1a0be4d142013a319542e5c558b642bcb534d9e4a022228472468846eec8d2af512b60c201346a4c2d7408f702f4a570f26847098af72d430478b2c000001390891b35ddbe28b9b0a9258253c49ca058c28a30630d118b3c291c2b53d2994294c4cb000000942637584628d34d244462ce970a7312a4082f62e40f80a8c791569522c70b2c42d4b9130243354d2eb12ec6cc6b26a4450aeb09488c60240848214d8b2494a7973062cf7512b974e8f7192c6f03797503454a9cd9918889b5ba9c2a913a22009023248350c0d2a291652bb64c5d9ac3b54e5ba4c3d11bcd022228d37524a8a73270444508e8ca02e0086d062a2525852b1367094cf8768ceb52f0b58f4d7934249214056ac7222431ba6073b51111cc7606589288a3490aba823162c13c64b93057524730c795a6596740ba60c445d50dd56161164914d99980580109e086268329cda1895e70d0aae8650ca522ae4ed6e4857a69185557441116873a4434926237015002893aa141058495bb3b72c68a9627542b386cb687329e06c10a6a888acc6a902cd484445d50115a5e303214c1869c8c5989892d4e41f2e610d712dde52d6228003152992223a0ba51334200006451548967812c731a0962308bca25346a17c94c5164975675b4ab9e094965acc919dc584dd26ce0a2990d5404800ae05d46ac25e1571d5da6a0c92d928f3105a4eb252278 []
private def s8 : State := ⟨[4130,3136,800,1281,225,31],(readVec13 [0x1480a2050828212809204882420c806203081820a80520288142c406043011804c00d202821408a024a024812109044812403180,0x1500a105042811404a014c02441210904481224111088444120c10508243401840c10604301124091048424110c0850424]),(selectMasks 0x37cfccc3fffdfe3f0d00 initialPairs)⟩
private def t8 := readTree 263 0x10034a4100064080108a5408003404008452c04001c0200422905200085100211484900044880108a42880022840084510a0009090021122222276453333764688964596013009817c2893cab32a267a1b4c54617a59ba4951b685b4c7858ba0088888991d4cccd91c5e11d804c01e1448ca24ed670a9586e91e6d25869619d32616a6d9122a58116478a23337555978978260130045291815b3a63c56a78b6429b89a46727a49832761b524c96111121d64ccc889ac5961a60048015084e11e8e88f091e1a6f1699ee856269605a5ee70d25965814400182400a82200932822270ace44c50ac8cccf0aae720240166522e2d64a8d952b0f536698b5290e70d6358f9152886b3c0a20008a10024120019941113b55c927982746665838a9301200562ac8165984796b38a7b54cb27a4c3927398ab4c13b4359e1212400112828400c4a1440011288ccccd95c888995204446216a5c050020e05acc64a24b2895b129ee656db129e915f2de96d91e2a78222222857333344a51957401300594612429a3a8634a85b167985b1679ac97b786b4a76c9011911ee4ccd55462da1591004c00908a1cd2acd69552dc86b2606a59ce4619ea6dc6994a64044448593332226156956850123040627b84aa342b27a869175b65917ba891578a93b736c9020a002c28400e090024c93bbb8c891121c29a8cc199a220093013c535a3889181c251b2e45c8cbdae4ad635dcc2a32d5cc0288003048010142006650444e16a14ae1491998ccce6e80481dd90a4205b00d0da9625eeb109729e62ec965f2866d0d660424800224400845214400114200422885000484801089111114c29999a2248c88acc5009802ba0a190d1da132144b3dae554628b5bdabd344e3d464b5cd0444444a8e6666a882b4eb802600ed0c2505747892728b032ed548ac32f0af3708d35770f2020a230c199b2aac3cd3ca18090042493b1a441d15298b4abc5d60a4db394d0e2393b2acdc808888c4a666c4a222aad50e02600708438a8346ae7292c596f14c574f3904ad1356f134ed200a2000c1200541100499776778bb2222333851b58886470130056949ac7bb28a23248591ba67a1659c4159ac71c3484298124148002252422223867573889771658894243445301a00521b627b7844c7a2839516aba843956cca59b6631ca939ba6051000609002a088024c8911121a888803559ca223ae318cc55ca821330a00d011a4d42dbe1adbd4c6138a9c063abe4a02880030480110480066448890d4444000d0dd165d298ee620a5c588d8541281951ee2a730d29e16ea06c0948241d64811111678856b00000bcb57c82333276943aa2945151008b30939c6724a35a2647b27c618746b586c8a20ccccdea5199c944446a25ea0d5554908050010a2f1cc45a54c9599ea6132e4a12adf09b0e6eb1e16e290534552a7782a2111146445873222349013003967c85117422ab7a2938b655a84b6c9b95a8c9a684c7a2120a40010a200422909200089100211485100045080108a2140012120042200000aee24444a879957734a6ce8510d24816e522ac0c06a2f1694294a717386b129422f34787341888db4539c29a232cb53d00a1028118d0b51d24b9a5b62c9439c14abd334c5aa3c58c964802230cea66a888b28f2cb300260068443035076c728592ac4f74ad2f50572f02acac974f720000190b1909908e5d4b3bba582c044baa063aa3ca23b1895d2cd91c548b50d9cb143161b480288003048015044012640000c9944444c91d0e49ae5555eb2e19248041dc6d54506cd2a49a288f21924da82316628eda601440011420048240033262232a8e6666ca8aacb6928f44026012c44362b268e77148d71458f8ad250f6e93518c4f0349302211113ac348b3a92433357a7b6c2229450190046571713cb72387ca3548c6b9a65b4c8b9a68568a592ba6051000609002209000cc800021b1111218c9de1ca4b332bd145acca0302b94892b0a1bc55ca1bd8c6518a55c3086449084900044880108a42880022840084510a0009090021111111222444475785832673902140856747182490167b39c586ba957b6ac3a839bc5632abc940444450d488890eeeedd29944a1da6408c59ca4051a90d61c260d6411e915ea0c2a0ea28617894333294558444a7a016306052234a5b3479ca1896c7b2b921a68784b1357185b8a0000c84c84c844d9dde56a01221da56ca80dd5ee5250c56e8984ad2a595458a50e981e2814400182400a8220093282230ec88690ecaeccaaab4480260065724342d88b08a9314f6c790e475396ed6272516f32425808002252911110bd8a1d9a4b41b3544bdac2a9a4bc5600a80412651309d2acb315a39cb460cda3e52d89be5563a4d9c5d908888886a2e5646aca222ed178a6aa46402400f355908224ca8548c7750f936b26f518cf973126d071348242262836539538988a77624444337385701400a251b28a97443bb275198ac6ba5c693196786c51b237ca60889894d4e54d0e21de6891110d5c05801e144a4a1e9d1312d968c6e2496b258c659e186a4e2e6048000012205dda70acc8523325484cc855ece91aaa15cd8121f0f20300564922cd09466cdad71a446dca5a6a8497423950645172e8464eb4d88888a6032006d0b6e2584e8593936ca27157426ead0ed2ad52b6f1380a2000c12004412001993111856333344456262b690130074822491793b534a586ba79265287ab97a956c18c880c4446124995a12666649d2948ccd22804d80821d5466d90cf32b2191caced3229c9668959eade2e785408003404008452c04001c0200422905200085100211485100045080108808888aa1b80002a1cbbb9cca1de4138154e4128bc8130b09ab25465b262c59d51a5b2cc39e5d22455102aca250c66684948f110d2c02600a864e4af27188d2356b84f6428f4d230b6e6d79528d51240889c22cc11422b332abc9b809003192388b492b5ce423d5995a44bd61cabc5e25558aa1ac90828400c4a1440011289111125608888cce5854f2d5da8048014e19d10e8b24eae5a8615d9605ef26455ea21f2da69ae68233313761222244557598a01200736465435a2b44179a86cbb61758a9a8971c89a389b8c15955ea0ccd11045196a1d404c0090c886546ce92edcaa5b21a9d60e2559ea11c659ca23086449553332228156754450130064362724a539241968ab578671bca991578aab145b98c111c9998cc111124aac088b32339d2aa0090041b23c98b132ae58bc64d2249bd465e455ba4b55e3add510642c6426426420018ceaab208f5912b606c12b28a2774c85084314cf742496e6cf050b182ba8bb95422465311113333444a8569680127020479b112363c4b65a9c78a57869cb6285a9489a7553ca4089998d4910d4c4445cde52908d54048009922ad8451d5d30d626ad9d6a6e0b1ab2ce6e1e4e6e6048510004508012280036280030290004288011890888d4c3ab2ad2219999db4e3ac809001229889bae11a4352465cbc4abdb563e4b4515dd4b4224e028800314001d14001b1400188506845d54d111eb1c8888ddd946009240c559a84891c2d71eda0e526870e2dae60d7226e99e2581440011420048a000d8a000c422222286044448618e9986867772ad450ea73642ae460a388ed30140692d4f160d50e92c11372c499999abc091112224bb63aa3c42d4d4b5b3b009002990b1dc124a21cab8d465dbc362cd5d362c8d65b3c52570a8100044a58080022524148002251911123389999a2d34a33b964a92a5aa009c0380c51361bd9b955b24add464b0a545ad93ce30c52e4a4e5402880030480104494d14d8488894daa1ce56d110048025059da728a68b21314e25eaecc5e196996f0dc6de0d2e5832a226b13333455656678284b254b59019007a178326b38bb85c961587a42abc497249681a95c44c7a212124001124746637056448aaeaeed332876a9802400c635306f85388cb8e34b2d085674c990d70f03694aaf13c414005c12004914713761555526248867ab39a012007364285a8b5c4929173b96a4a6187b9a8c1b9a2343590051000609002088192993800019208b2241bdacb04552b8a0e28c824824c19535ab995b53c0b452b9d9145c80849000448088899380001935dadc41c3a0e3b4a8455092230dc84304b4a9965233992d33da39ad40ae193c24f105001704801245198ee9ca8a265d21cd554d9804800984c969a70951e5b2ce05d14e862d1ed26a071e10d64022234974874691c155358c79996443abc012003651a2198599456bb4863c7ac7ab82a4132776b8ac453a608a229a448dd297184698d992608e55d710ec04800952de059da596320e92f225f16dd0ea654e8ac729d2f2b055444679a5222333983aa68b599263485568012007315847b2a99a534b61247c9761b8a9bc476163a8bacbac1502000d010021158080038040084520a40010a200422909200089100211485100045080108a21400121200422422234c704444ec686e8c6a8a024008f4a23944b24b9312e716c8a6d4e99178736b0d516d346934152a2b0a3111119c8b0ba500c0021bac128b15cae11cd3c2e25d8a34c538a5bb1be1dd44c802230eca666888d08caecb20260448a402314612769350d792af6eb254d90d42e6ae93153200002193a19219193c2cb358b80d065d0a03cb0b2c2b121cac5d399452a4a95a349c3e594480288003048015044012649c5e851088a0d94ed698ccd11c0480095a2e1ed08d10d526872194e85671ed8725a9e32ae5a660144001142004824003320222a86e0000a8696b08708eee4385536c6422b204ea0c06b374d91887512d68712cb74ec3513024248002250508018901a11379222234605a44537759b6301c28c475521472700b69a3568947b41a63c83cb98a968ba3b9e1845c94cce0a596d11215c04d00c1e09246b0d18ede9c5a54a2c9629e5964ada97052a2882800b0a10038240093246cc62e444a73102228888f4a024804132a8cc36490f2b0736ad4e634cf7516e78e750b75240a2000c1200405080199111122293847376382566648902150107396a12296bb798ac3b564438a975b58b4ca478a592109200089100211485100045080108800002a191112a1c63a29c24088b38155b48890649408330bacdc1a51a5bd2e4a9a53dcc3a9cc4d02224aa66e528a92b16b4c026006ce851832a76a72d24ad094e4ce97195482f30e5155140002192192191922aabb3c80dd53aa88c844b2b4ab921b5458a19545bb195a350c384450288003048015044012644444ccd554a1a19e212598a440d401625090c60d5a8606e71e91889a51f2eb2ae5d0a8ede48490520008924558937738921111c6cc36422224876017007536b5117c2c92b598a46b534968ba3c97a8b438649aaa400002ea65b1444446ad59ca48ccc9d613222de518c0466cc5f016dc928da9c93165894289169a4e700000633589bb1111158b92c3324432576a84ac92000137b417b7862345a96ac2589436a5c6529819e0c91db1555a8c444509121f2cccc914054009da269c4550cd6a71a0aa5ce71d209aee49ab2da2a6705808002252414800225208889b1d29153b421192dc5621a231b80c801bab48919425c14643d362cdd359c4a2dbae54d3cdb2e52028800304801104800664840c4218408841631aedca50d52a26c550da0921894804e695d8825ce87269d82d82dde38421112885355a36885689279444439901b00b673791585c449a412739b6c239ba86ac7b27a632cc9e120888acba95bab521194444da1a23980d001b2b94094dc24c65dae39d34d329e123d34c3b4de29ce028800304801104800664a194e448888da90450d15404801d6590d146491ca968e61db2e1b2acdd2f22461a5e20211116b52b223853b65444a98333b6401270b0a8891542433c8a76cb98532b96a57c54c796a79679e1dde686d2218cc4450cca1196a0888d258054010b195c6a0d6c9f2658a310d619269cec726ade5a94a88 []
private def s7 : State := ⟨[4130,3136,800,1281,225,31],(readVec13 [0x141094049024412106403101840c105402901440a16203021808c026006901410a04501250124090848224092018c04502221108,0x5082821408a02500a601220908482240912088844222090608284121a00c20608302180892048824212088604282120a40510284,0xa80]),(selectMasks 0x37cfccc3fffdfe3f0d00 initialPairs)⟩
private def t7 := readTree 255 0x88400188200422801a5208003204008452a04001a020042292c04001c0200422920c40010c200422909200089100211485100045080108a214001212004224888884ed1444446676b6d752d002600b8290974050e8664ce2b35174d82b2f0f0d36b592f826c4b5441111111b24a9999b24c4324c80b804128d194481cac5d5b0bd22caa650db3a38e342b25bd3464c08d086e222666e4a2aac8ed26024008a53068a206952b44ec32b514d3970e4f468d70f4d24d6f300b3318ac21113ac43ca2219980900132d623520121949a8c5cb53ca8bd4658c5ce3ad5b39be1cc0666668d3508888c4aa30356cd9072aa0240126429463408cae584d4eb317930c36f4eb39070f9654ae94c1b8aa93b461111222430cb2dc32b999809801da4a52960141a260bb5d62c4328cbd5e45c8d33dd2c956530444444f6c8aceb2622228eed94666a8f2032008510ac42214e74652ecb49174b8972d1936e74d12b9679154241111338a2233a988b0cc3cc2999bab380a0021ae1590d0259b9e2b4c615d53c2cb65c8bb5d42dd64b4d550906200086100211484900044880108a428800228400844458608c89668cca4dca15090185c2251944ca032e52adf1a615cc92296eea5945cdd692f0b226033331587444611785693014022302a4319b69499165b7a865872acb183a75758c4656a8c1998c5c448891120de25404801d94ac5905920b2a61cf16e1c694ee4e1e72e952a0d0d6308974aaa13555515746ab462220130285039695a82b5b13784c69bc4163874b67921c79a4264960d9126944dd544462dd591888804c0898226d045491d90e1e696d691a0f2715eae4e2e9d9e2658222229685a3311117895b63334444014007245a5211c34326978cba5cab76859b769c8c968ab3ba9e0888899672e4c4446996994ccd111005c20c822548450d10a1aa6dd71d5a2a72da55f2ea1eda50ea78490620008948d9554d0acccd08844455aea27090899005c0195ce54440d8a2eb2d21a569e0a52b1eee1a4d651eea0a2aa0496664ac8234a5511163694442350120026178a61c04657b47ab95238b5a89327cb8387c39a37b9c005c429ac00298a628c556e2c88925d504e30106ad81490af2a5a0d5d5a1e468f0c5d80d8a096e6832422686865311114ca78833384670150043722521109c3aa89678a45ba564b3b645298a7cb96b99e08888a9d965ad0c444561da08ccd15e4064014a129884426ce8ca6d92961ede1729931ce59261ecf228822222a454943117186986a3334579015005317b82180593a327984ab6cc4659a87a76c2b649b4769e120c40010c200422909200089100211485100045080108a21400121200422222224a8ee4444a860eea92732cf731032c42ef4520ccc38b506816a876113486b517800874b7938088889c2391999332db9a2a8388026295409c01acb233ce5aa154a3955c633e5d29354c5b49111014d76ea2445684ea4d5208266e58c13177411205472c34f8b6c8f8b22292af024a86d524088d343cb2191144b2a1c4b0092039a9080e545b8515cb43e2a1b449aa3e23b2d9c54d0adc9088444a0e5c88890d21a2561d5b28e00500219546c664096b10aa18ee71dcf115aa4dac5e9cf292de781122222333666a85874870130039454b216203966279cab584578b4ac9187abc517678a10a20008a100211442800242400844c444e1d64cccd1124a29599c050021894506e40da710de09ad6695f228ae6569ca32d9c53250111122322444463582355071401853949122a4506679c8a3b5637b98ac37a5b6867968a229a1dc50d9554450de49805400e890a1645c19e56da26cd09e68990ee06db0d06894e2844552a9b477a9681111b3522643876b20170045329a51107c8bc2cab73685b9a6c348784c36b526a99a414d156ddaaa89d8844451ad14cc88d258068028a67214442a0a895ad0e1d66de50da3118e72de21dade904b0100070080108a41880021840084521240011220042294888895244556d4d8c6221d958d004c01309e8a057224ea11c6daa4650e9eda6951edb325da8d62e802221445c648b399948566023008913a629c7a796735a86b1c5a4b8173b7815a462744158e104ac51899a511156a9a5060cdc09c0cc417206590d5609f2ae612485aa1edeacf26c9e06923260992a24161144443338162799550130552038c2414573a6b875ac2b67198ac7ac682b97ba64cb9808888895d95d950d04465a8ccd15e404c01ca10588668dd0a95d06da6dd96a7214eae3196632922a784000000398f4e2c4642b9086426432ad576129080b8ed320a34650982d04b4e6ca8277046f0c48f38000002192192191e0c642aab0ab5583c10c04cb2a8121b8dcd2195bd449958d4a3ba4c24704e444cc8ca92e82b916d266668ad10f1402614a403258d8716734e432a9708ca2f348cb6e56f15389154c241880021840084548888b2d96331319a2142d3b24caa1180c80141d38c634d19e4bd22de465b92452a9353e5a45a9bcb5102222a4ce652f254e666cb28880620832184c26728b18e55370ac54aed916ae5156d36e8cb2418888a33a1ba3291214bbb1cbd24009801ac115894d4e43d24bdb1e236542cdcab25d3ac55b2cc000000e87570e266428d1864264312974b612caa0996d3210ec635646904cf42874250ea4f0cf302222222435a14744356394687a9b833354cb66b943501c007218a26a04a36562b39178acc5b4879a9cb578c5b1986b7bc1241880022484446d21590cd92565d0d555c8a889920c06802099d46700d4af28a91d8e26ee71229d9625ef1acdf2aea0000003714b46c5213387841221746935aab06265039a4929c07381b5261847b2547b811768c589a100000210c43999990a5b63b10990bca05291d5ab024cc61c9caa3935d0a130bd5ab3c5d428bb44d062224b0ee84b26d1248d0660340072f8c482b00f273764d58b08cb1285755678c2e8f14000006162d5890990a464310990ac4a5d3e05433024bd49c8823413ad1d930a61aa2c5b39ac5bcd0a8100068080108a58080038040084520c40010c200422222248f2a8f308f34cc8c4a45179308e02600a47822d704d4d96f1394a8f3714a6534e8b6c672f19684b5000000352a22b498888d1b2ce192a38a4590490b80e203bae311cd45ac1955b4b1c2d22b21c49934e000000534cc6b262223058b58864ce2d16412a28034ceee16508752ab2469715072568ac86d470b3814334a8a9a2140b8899114ab239c9b4380a00192bd30aa14d5cb14259e3cc2b8b5d31e42a65cd3c455d2086c45a25d50d1209dda608c895a9ea4d8d805002496847250990ace15ea6f1eda84e131ea6e14f20d5d8aa0000054a54859311112682c343267098b4196300171a7973524bc9654632b8aba426853256a59612c0400112888888c4444cccd11162a5aa616d92194051c1481e0844cb250e9a561f2e562e99f25ad629eb26d1a8e9022162851454333547696854880130046322727a4b83a18659a7bb51479a81ab7956c9359b921998de9e15e0ac5dd58e19291265cc0480158a459e92e5250ca06d71da9314ee168f22a44c90d6681111664b622228474a85a83a459b5333017009276312629338ca9b4c573c4a59b86798ca558ba4c6a015020008949602000894920c4001128ce0cd1c4652911c88990555566cca89900600209f28c44114994ac5e5aa2f261d0eb1acf2629b2e5e9166a84777485112444356311233348926016007385c5711043976c93ab8264258a96cbb7a529ab2849c9c0888894c5111624cd1cd65908dae5406000c85da89cc12db271d4626ad96124ea95a1c8656b211ea7840000064a22264c64a6eed6805764d2a2f500289807322f70d2a764d09464ad1588f060ac958e5153c18aa8b39492221b3b4dad41980a003192a462bb8159a138b5d44a8b5414de5431e0c555cc804888822c4446a70a70ed2f48aca76024004826f89020535668d4eb17390b46ed92d6b8f122ec7133c11112a0b4a18088b4c232900021ae4ddb89c5614bd908405bcb9db22e454229d4b59e0a81422b1c863520a644d174cccf683508888ad32aa750444e0260068e245940c8a4c8d4e27136af527917390b59702f2b375025452a6711659a67b311933335a875748922201400436872110a372b32c6548ba9b7a8946cbc5978c69b85aac111546990d8899e4454d66290e9ac05000d49cb146c255ecad8668e31eea19ce51aa2cf21b1226042222779714944533a76849a5c379658856601300741262674c883c95bac6388917a5b4a92b56159b3aa8bac11c889044551112e0ce04965b0ccd56e9a211e405c0289ae4844114e14d31da28a6e271a9eb26dcb26d5d8daac05408003404008452c04001c0200422920c40010c200422909200089100211485100045080108a214001212004222222252a684464ca6d7046accc122014cb0825204c914ce7596eb098b134e76e739749086f96af3808888999992221333391acb038a0544c3a0d1da30663653c5ac92c613cd594ab55959ac22c904450ce82cb0cf466688902406a00a4826c4681098f576ceb52314e312ad8f646b232d6f53240b4bd3241112b20c52233998090012a19ccde0123929b5389c4ddb438ad48a52db3c42ca5c9122224a6ee4444a94accc8aaa7068e6034012c51822ce04b30c50b39694f49166f389582d71748797402199a62c0922232c488895a9a3b93280b0049d3bc18e021cbd3aca5d14312dc4b56345612cd8e5c5d000000166cb4f87822222b6e52864864eb0d9116132340371568f80d2468b4ee6c4b892648d6ac6a4f294824248002244008450a20008a10021125315731222738787763a54b90120025a46c5790239b8b9748abc613a48695419c653aa16749604449a4cc99151d5166004c00d6609e85e40d8d2e09592a5c99229ee6e85da14a922180111327000325b259273678a84104a0b356411b9604c5c732a8956a275683927813a6972892104448a4d569e5d5ade494e0d2805002d6189846c815d2a131660eda9e5ae30de728c9922ae50552578697ab41111845789564269728a333012034530b511c63ac627894ab3ca978b627652c94b9a8b7c4aa124188002240445162d211a00d118ddded6cc95a6e98069c8820c452ed1c26f2f1624a9da617188eb285626a58f15e983342893685811119a42723587a920130034672b41106c8aa2c857a964856b37a9b586942c75b981999e52e61650044450d5ddd0de965c05a09808ca9847202f01ee62950f253168ecae596e5cd52a70000026952711111957a3c324325786084519aa801bc8b471c62a359b4463295a76537093269c981602000e0100211482222ecef08888c46e7570545044f2d26b60280ae581236e8593734d0f276b78c6b144a74d731918b4c755430b3314a9999220b9532c2c12416009801b5a3e3549c9a43930c2a4953c0e5a8ac965d3c5e2bcc0e222ed248e4724d9668e8d334c74910602a00d714a374f3158ef124c8a6728d8a5586368450a78f7402c040011292418800225242480022523666839511333345227182224b54016007295c67103248b2319acb58485b179acbac748a9846579c0444c8968ccd2519659119405c0090c49c6c80d2710f2daa165ee5619eb16ce1a5ea16230111765b94372225846760120054632815b079c32bb67934a87568a394c485699a17a88086840d9a48888d21259556691100495dd204d441a49501328e5e1b2f2e05eaadcd624dae2b2582111a6b9722223434475435b64350120095b1681ab0298a3ca6b9c785c467839a94b778c36459808524850cc8889515e0d171a9cdc064025d45a2a0c095ed4b05ae924d928e26de71a921ed61a5801111768365746a666a5894449c7b0143220532916b80a4cc0b7c2539874b85967a98587b953a9a1242480022644444e2d510e18d1ce18ec958c0680292e49c53012261ac8f29965ce09d5aa6b0d2d4a5d8a508111576433579535965284501400436722213c0368b2b597a4865719a89a436a987ba8a00444c90000c99ca0c9ad2693160169daf06544e4c15d864c9a29d289a1d0e6012f2a49e380111326000325858bbb64a69107a8bc243418930b25973548a26a23657c48b60671578a099994e46888d12444695e10e10e140480099cdf184409a691e0ed32896a60ed5f1e16e6a116ee6811114cc78632545336ca2222746849b6018004237515c32b8296bc74a9886a4975b9658a37b9a63aa0015541aea5cdae059a14de91110f29c88880524a14a455a98210b102984f26deadd60ee8ddb32dc4e6290 []
private def s6 : State := ⟨[4130,3136,800,1281,225,31],(readVec13 [0x12209083201880c206082a01480a2050b101810c046013003480a0850228092809204842411204900c6022811108844412121088,0x5012805300910484241120489044422111048304142090d006103041810c04490244121090443021410905202881420a084a0248,0x5402841410a04]),(selectMasks 0x37cfccc3fffdfe3f0d00 initialPairs)⟩
private def t6 := readTree 438 0x21100061080108a006948200089495020008949602000894905200089483100044a484900044a485100044a442800224884888dd60cccdd515455619d805002c670c9580d92d64a8d1e1aa6f1d48672a12a1da625f291aea8022222236753333647a18776014007851292390374a3b2ab6a51948476c894b1569598b6a58c960444444950c88895153219626c1a9e0c0487264941d2460d5d2d82992de8e01ee98e2b11558e586474311133355291946573601200452a83491035995753264c8ab779a4682617897ba6826b89611990dc44ccdc9455da5da4c0480118a62d1440d294e14c9d8656a1ca69232ee9321e56c8ea2584444385933322271a6957980120036214543a036428b2cc8791a5b85917b6a7ab5989bc476c9609555498e888898d1c465d9e616a8cc05001e1072d46809cd4ee4918ea6f224d9e152db26a2705189e290333334628424452591417986a4c755015007321b631a0495b575326ab97c8c2481ab69c8b82ac6947ca4118ba248cc91112aa9b3cb2443261980a901dac10254a9418242dd0b423dc8d23b5e4364d1bd8be365d10d2b0304666888c2eab05202600ca85490b5006a87293230d4e4af242d596f8c656f256f1c3911314b3a329d18888c492bb199a52d80a0023a8dc10d83919e15654c265b2b1bd4c232cc5b55c63ac4d409208889a5555a4d06c449d8ae9110cdc0540120dcd484417108d0e2d8a3269c66da9e3319ee6ae695aa698233334122245561615679ba84701200263573a31a025c4858b4987ac681b4c9a78497ba9c56b9812222222b7954445a8311116978bbb3333457014006a812921c0483b3a3b85647a9cca56978c57699a75cb568ae00000017294dcc444471cd618889d5a50aaf2cd8a4c04624c824c1229c955e132d1d6a19519ee85a28044444448aac92682223312d4e6886a02a00b0ce24c4360b29347968c794f1926f154ead9717286f13c11989c1112a2aa2bcd3b5ba43009001231db1c9ac01532ae5d0a64bb0a5c648bd5c1bc3ce49083100044a4248002250e4ccd0611111954a04460e658dc89880540209a91cc70124ace96ec6165f19a0e5f2eaddaa31ead64b2a0268952b3b222434311176aa2953330180067541ba51a02a34342cb7695a853916785b96c947827c9e0d5594e44ccce5088605d965ee8888050015a12b1d4440d4a8c8d25eae31a52e1dab2eb21e590a2678222222864957431111ba89c633349501400a76515621b06732a32c894ab7547c938465a8b987c3a8a0120a40011222226d378908eaef06c73748a884b3159602400a642c2f268f948f36d04b479496b18ed152d6559172c8a75811999d544da88889aaca53922214b1c809002b3c65188aa61dc34b2139ae14dbb55bcc516435cbda45104288910eca00000ab4d858426642c8f30347652a8a810a7612122f64c94756426e8cb0d4e34f0c78f44249119d1a332a22b94208bb31ca5914945ad3c00a80410d318b02314659e5dacc0ba523d649c64d2bc9d65ba5e570666664ea5282a22ed5174884ca4c032008c306e6280ac92c6d965138f4b6af30714568f654e55138119e1a32a22d90a3c3331cd591512aacd80a80390c631c3823161ac552c8ba259cbe4bd465b1e0dca54d30846cd3192b30a8222270d478e488846aee0240054ed30c2212c8e9578b064978cb314ae797396a75074f5029aaac94cc1210888a33a54619111a45b009801d3bdca8884a161532b151c5abc22b4dde43b254b4263d30905200089483100044a448666a2d0acab2d2f4222690f570444e8a0240048f926360a6535872ac348f7190d2b48f750d96f0d79531581888a12b24a492b9b24312ab5499980b8020c15c8a60229c29bcd132cbdc32d3d9465659dc6353d4f08444d70268aceef2c231564c6869202a01072ef44360d12e84f838ca8752d077358b570ac8255993c22aa155c24533b88889aa9459a3b5c100a00249935288842bade4ddd4b39a13b4649bd431e5e11cd4d10c48cd2754ae6f0222272b648490486602c00a56f8ec221531074e49364a6d0c6e916b9894b731538b442492442222092ccc68ea52758ab4b37444402ed04794363928ca40a0a149318f672e871774f2914c906eb40088d33b2a319cb31c23bb80ac1214a1080b03d04a99bc34a59d2e5c52945aa4d3d0b3c5055324224444a8ca2308aaa6ec66603201686ce4d22204a70aa737949109752f158f6d908ed573058b4a8cab9ac3993b1911142a22200e0033a1ad459d0292311218cbde340bab4498cd4de453d4c04c924c24444c8a62228ccaeee66603001086b64f42204c6ed8f8d6b291549913775318af26b930388889baa4141aa953323cb99cb1300c002cb510c0ad83b19b43d4e5a1d94a465592e21d4ba464d0e22232d68644a8a6d0b0f564ae876024008b0c6342d80d0e585972e944a677519356692cb36f33420c400112909200089490a200089488500044a1111124322224309c4c3a79650b8759a621c782906166104a58379a35497080b743a538ba9210444515910d58e09804c011c894645a411edaa28d5e29a4a988e255cd14a25f2e083555136733334448997660150051242375990364a624961827ab47689b8ba27c1ab8c8a04444490c88890ce5d4d0e14621c2668a859e08c1849952e69d818c1d52a56e4c152b22811187a34875255734766601200436621a15a08a95356279843ba7b81432b947897b548a0605d990dca155590d9ddc048010660a9c5581e6d515cca2692f2e0690ca6ad8ed8d6e28000532321321299a46555b7068049ac18097b5a93545732418696237c4181c362a6718a2c445de9d15a6a299d490a58dcccc0600098d08606882c8f170ea591632deb05161e5691ad6726061114b93244888644b327ba5932601870235a51014c8476048c7ba923c6b95a6273a9cb7b85c98109489cd21ee5c444659620cd1d96005001158cae8844299caf0b1e5a8d14ef165a6a31ce172e6684b0100044a4148002253134c12888ab2a9a4d2d433da199a2bbbd0098052138950a9d9bce5c9e243db5a4a9543c8e4315a43492d5d60424444cacaeca626cc494868a6aa0320123714e4d9288a5186c43592ecb0774e8752f168f56b713822216225375555344ba69772b33346490140061829725b53c3447a31b69c8b1a86982679a7c98ab5aca2088488955994ccc55e0a8d10d5c058110426298a6d90a8f2560d1ed960869de96e266dd8f22506262825115655349451b87a43334577a0130064227a2c153b37cab39467a894758ab29618cbab895b9a40cce0d5991551d66469a089895111dea0e405008c805ce5949d9326ed2946631a8e2d5f2daa21c6ea56b2a0482900044a41880022484446526d26a954cd196e308888d2540680115da05ae88f2894a52cf219cde11b2ea326dcf255da1e8800000c5835467122258c1461547923ab167ab302296c90402c51786b4685a31a43875478a38961444449252ad2209a2964c95092805c0c8c199c63256116316e8cb1da514a1d8ea5af1dd2a66582a68a3b1433356811149ac22223944601277ba0955a1b32620037583c469c6ab848695bc154978c9e04888929d5110ded21e245464450de1808c1aa4216ca2906c70c5f25216d95ecda6b2e9ce16719d67849249244a944231852223673111586bc53332897501700564cb4110293a3246273bc9568a8c7597c98a48a7b6c2b6ae2888a89595114dcc645a4aa4ccd215c06002055ed887012ccf08d315d2da6861ade56299b1e4ad26e80251555474834632377a9ac22234440180021b6a65770852542bcc463b789613c9539ab68918a3c99e109ca89219111154ce0459de68ce4f15688054022c9e5886011cf0d55286e1a5f06ad8ea61b2f298a532ea022a872451544456631567997a33334576a0180027b29c2630493c3b64a5719648ca89825bca1c7ba84b9a808885892a29111614e46a22118ccce55dd80540249ef20a8c120f0dd6eeb245d92165b2a586eb1c995ad2a0111134b64a8457789a665444222277a983012009532617bc4772376c4859ba3a986c589a3bc6b8ca5453a808f0cd9595196c9dc6e668c8a095154dda26c050010986cde81248cd6672a62f19505ea30ea1ade072ad61ab04acef0a223698b678733250e886946c44448f1402c00c6a42f220b072e5929974d04ae774931834d6b5916e9960250ccac683066685482224d78c48886ea03400b12e56c2206a92956748e6a5724f75914cb92f318f33c00888b3229b41b3352bb9c9ac480ca111a3e150b55841845841e2a535abd4c5125acdbae48110b028e66cc44754ed9225246880b0010b72c2d14806c448c994a76e32b9064336f838e97242a0400112960200089482900044a418800224ccccb32592d1a1d444466aaadd9da6004d009c054c712a0e8a99a09ea56e2f1a551d624af19215f1096981111287b44333466657a5974789013002532611684acab387b24c96a8a9754978c2b5b97834259a000001a594d10c4445d71da4c91a04a2e96505005e2a18102d9cf0a54e58a95ece52e888dd5a96687833341944442226111555293869b3201a506b075c3194533224a79618cb98ba636897aca7b8252b4a20e0ccd0591112889a4454d55ae1e6c8c05d426821d0c6d148c8aec59e632862a58d5e62ddb30a989528883735662248959a1388374442a7955438012002761b3962359bcb4c875194ac2b73696ab5cc17a484aca6120a400112906200089111137453333846499647762a5a82c018007a52119737937b93c84a6b9264b8c25a6c284556b2ac3a02249615d960cc4445111555909c04c009cd09a446916e4d6609a9ceeadd219a0aea565da32a50723674749555111126293442890150026583761192a9b5ab794a83694628a73a43b87b8a5b9420a001e0900188800012259134628888aa49b25922b8c4d5641b380896003b84c29559b2ca1d62da4c1b12d9cb4c018800304800a4656518958d9a2204445095d094e8804dc0d02a1a445a325a25f10ca96ed4aa4d19d4af291ee6260111137944757b658466a39c3479886b33393012007528a1647966936bb9c48a5257acb9c3a428258cba435ac15020008949602000894905200089483100044ab1ab84317837336552999944c4637226015002439ab9c0342925bb187a5c6173a68bc276ca8815ba664ca819110d860ccc8895451da5e00480114ca691600d3108c5a5ee32b05e2a5adc69a62add5966484cc2cccb0688ef2a42454af0d66a02800b50452c5609526ec2b0927787582a936f1870762f2f95343aaacb4a4410d4aa33300901a8b1903ade4502c3148ba2d1c8d21394c23d343a259c3002222286000864445646e7317128ca0f41274ac250206c2c348b178f286f2b79056a914e99253538248899998eac94cd1210444655e8ec895006002568b198440e51931e8e32d9626cd5e0a5eeae9d2149ee8832165373213218740009995710a6ab490265945064973682a1b1237b81b482c7c8038a8c1088888e23515b1000023d64e1142b4422cd5b888640191654ab219dcaa3b3a49d2d9bd101bca02888ca64446f0ac73002400e2a6852895814c590276ecd02eb2f1274ad6a876d0025a3225919aaac0c8893b9b214300d003c192caa0b81bc2a359bc92458b4d65634d945d3162cb083100044a24944431933336552811184796472220150026b8a34170392c5b9187a5c6c946ba7887ab9cba567c3a20c8594c8c84c84111dde259405eaa152009926d5d9158c26906048f029a46ea499f0e2e303159551222474374947586a533301200972cbcb54602834c5178a9b617a632b59a68a1b638a960666a6118f1d05f1d0d11954af21ce55180480084d665e10a69d68d855e6db22d0ca8ab1ae2ad5a312da9849621a11d8955edc4444d8ce5509ddd111404800a926204414dd0cd59e6ac9730e1aead32499aaf224ea69828555261222443111a5686b29333354017008a79845130263942c8b965a7c4757968bcbac1492ab9e0d1654c4ccd1c9844552118ec88895805c0152ae254480d0a5f211ac55e4de9961af226b2a5caa270482900044a418800225208111389a32338650636642449aa5201547b7a4116b8340606a289715bc59b3c2475cb982a89275ca0264622050d6c999990d5ddc048010d5cae5a02a5931c6eb1508e8852cf15b2a060dd662307556999a342221b95346660120041382a5c9067b526ba17354871b483cab98473c87668c10a08868d19ddea4445616cd8d1c050010d949c86c19695ca86e58d22e0f2565962eab1e24ee58400000ac362998462892ed2ec450b91425267609283041814b26f8c8ace35686ecb4764af6d281bb98a31c40a8a1cad00900324aa9438d033b4539cb422958ad49924b1b95a444009d85dca6a08891125a252eeac8e8d4ce005401448d9de6c0acd10ea719e14a46295d6af21a8531a72804286214447aaa91113723685550140047b926521c04a5ac6139b8a7c3687b6832c95b73c90106200089490a20008911111366333355554966498749206b008732511660375a5398472cba479a82cb9cb8424a2b89604459e8d19e0955cd1d998048010d960ac5681a26189e610ee9ec550caa51ee5cd521818176643728555643677701200417982a156079b573289a4bcb81a4329ab43b63548600014c8c84c849e6919556dc1a010e6b0425ed6a515cc9061a589eb10607218a98c618000002b9527621222775cba133840831b9c76802aa8736b42619b533745191a49c5496579012c0400112822224f18e6667553314cea48888c54d34026010a78c34e69694850f2cb96f6b1852d24f178b6d52484b5000000366442a58a29904891154caba31dc550cb983641300e5c909d2a023dc2dcaa63bc1a28a13ce082222846c868847264a6d170596aab75202e00f0d2a26c98b92984d370f567054e98f4ac77197345544249144a22145d111142ab0d5b33249999aa2ca0098038ac1a3d8131ab295420cbe5e4a53b3cd45e0e5d4c1365505563764f844447320ccd30b6f266688026a89503216cee406924a77433918f0cb4ae3179158a4c93c00888a239d618220bd3381198cca9b42645dd4ab0a241c92b39c828d1511db813b284b9285304bce082d250098000dc6a8c889304445514ea25e16a49b1286008568c25cd812f091d5f14dae6cd9d029a783444437733526696458772252490120096a31546803a2957cba483781b6a2915b8a17856c922044459dd888896d15994dd69cd214d1ae6004800d4a2459c0ae32af116a6cf20ea51591f28e692e25de9849249224b4421a3c222555796674a72383358b5698015009416c46a027392c75bbc29168a83c46778ba9c315b8a39ab01244b4431133a362221165555a492a2360180084799341103527252bb6ac8784b6acb73a897c6a9b659a209c8898ccd511044619c8a51916404c021ced6ac8700e10a109969e70719e26d96ad659e926a5822222a8335547353996a88465801400671659223a03973858b7a48c6b2c471c5694b1a75c9940ce0cd1451291ac9446495568dc999d249c060020e9b18c54115a552d25b1eca29ce309e2ae46e69c8a6ea04866664aea444b92e4ace6ee4729092ac030010834d46ce04e9657896a522d1507348d42b0d23792b7548000002c3cdd90888c5623c9199232dc1d64ba0800b34d1db5b3aa14c51e38092a3c4a12d953cb02666ac94eec3546aaa930cd7124712ec802400c284e74aad36b4e93562e71992d0777189251968e4b2f4c1aaa943199c5b408a2a23adb33c959112bb0098054a0928d01a311ca64bc5d29c28cbb3d1465ce5b3c32555092597968a12444ba7311a23335592ca46a26b014006583c91804356763c5ab6472c3a7c9b27bc82918ab75baa12285a21a292243741113665a2a3445601800837699811026472bba547c363249857b58c9ac6b5399c14446150d999888a10de655261c054015cc8c844b01da671a6e5ea12b122ea114e2dd0dae40000015b951a1111a36b26224587088359264c0138b32154b4573a9147c0276493a697268e1246a6ad124c6c8888cc84f087724696e02a00562e74ad80cf3498999076252f56b032f04b234f711382c4288929aa5ba5512222b29180980510b43c45082a349dada3e3149d33938d9b4cde44c7122234b0ceb08aa8e69332694ce02c006e486422b40cf316e587748cb94914c65650f36b1200000522ab118888a55b66111a343844234d89900bc2d1030e3d49da2b11b01ba5cd4ab92c80959a1484d5549e48444d11162cc891cc06400ea6db18441509d5119caae0e55e2d8aa6de0f29e26a78622211651484899844573b7ba7026006513832297064b9c9a418ac9354c578b7a13513c5900dd050dd85cccc9a5aac91d56daad329089e0066156e421300d7300ace9c5924c99161ea5e8a3062e9a4e8ab041183aa95444479256628c3b5592a26276874601400a379616a04c5bb28c37b63c89a125627a89b5187932b3b01502000894b0100044a482900044a4188002252424800225201111389c323386506366424493a520154727a4116c834063c06ab89725ac593ba2475c892ba89b75ba40446a1d90d9555a5d0dda600540884c82872e28251716ee1a8d25d9e508e2b218d9e114e64000064374324322549b86661701a0c6c17029a61598256b4c3a95823578b4924983a73b6890085988ea08888d55066510d6e1e0d405801069e71a700921c9149cec56698ea25b11ece29eb214ee78448f8482a44448d06330aaa8f366602c0072b57991404a6e4705483712ce832f916c76d8b4d68f33810a10b90a10999b33a244a83552a0404a9c9a35161a092e45b860955843b0bc3d98c440886189e0c888922946a555559cccc0500245d2cb254094d8f2ae9d86e611a1ea52f1b2e1cce29e67011672a436525984379860150031742921bb067c595a8796342b628543a7c634a18588812484e443668caab2c2234eb70e690c0280086a5444380d5378ab8e36d0692cf17472f570d670eb3138191bb321c942a888a32bbba1a809801a4130cb8b04b5bac3a95d421cde522c4d15d9654254906ccce8670aaaa2228ca4f08a0260072e4434c3806d2acb16e51499292f67556e853490f72000889b8001a96149b1db846520aa54b593208943825103051b2dc4b9acc3d11bcac3d8acc8092124001130222252866f2ee6eae944d048d003600692aa22e40750f46f956c7092b73058ca984b2d4d3655341a8baa199c23224423293924809801bd9114bc501ad6341328e5bd4c238b2b50ca5cdb2e48182a2ca666d089092a8c44ee80260162c445437406b869248d0f3578ea3572d08ecaf26b7200088a180021919a1da343cbe42892d53b4da889c102e18304a5953b441a4b513935424be4c90924c22224b6445708eaf1058ab276c8c6ce02800b3466230a04ad05715738ec946e973594d868f7254f194818889a2999ba3494cc911142aaa400d0018b43920ce01944adad2363adc633da555b4ae533a44c0710268a66668f295344444d6aa88030410cf4c471572648094a28d6eb38ae32d62f9172b82ed301d534c199dab00888c3a991224ac480e3a229310dd0c318206014d9abc3acdc63543dc934dad3cd062223118f28c6aa8a532570666c9002e00f8449422aa0f267336904d74f9194ec8d096b44d1573420c400112909200089490a2000893111135433338492977422228c5016006caa21175032583c934ca9b76884cb965aa5648b7489b9a20459dcd1a14955cd1d998048010da0a6c55c1a696958a0524ee872924ca251ee9cd6e2818176643728555643677701200314429a156079857c7b283a4c9281b93a45b36a695b8a000190d0c90c8d12465af28086a6f1605c1255a691d5890d62c5d8e09c66c959ce1c22282a782c32222447416135559a634401800315a99ba15025472428c9b637561a38b76c938b7866980a9e8944888952171851554d8d0cc05c0252f24cab2c094e160c566192de119c66af2da9a05e660425229a46978811115b56a334875901400456321921c0a582a72b967834cc3a58b8b976367b9b9a120a40011222238b9752000010994c8a444486cb2b4e3704692c221864f8e00eb708734d1486b7386ad91292ad5714c0888a12628000032a55c9119993accc0e4435cbb0881a9c8381aa59531b954a5e29324d5ba95234e022228484e8488947358704eae4cad002e16d4606228b4ec8d50e985370aa47391566cb38f2b18d3824c6aae328ef16462224444eb2ccd06e94a66a0280091358a220e4c6d650d7946a92eaf7319739487374d185581c329a5999a490888935b39a92224b2ac80c0045393a40881b249de2e23cb2d5cd41cdb3c13d2de155114222ccd28aa68c6c4e6f7144a74930ca0320068e4422c616f58b8b93169446f122b48f512c48b719402c0400112905200089535542111322236969167848988297a4770150053ba8561287678a293c2b45746b9ac3891c6b443a9bc7a80c4446d58e0cdd1115626588889a5d5005c0962c0e456cca5310e9d19722de2e9b31a5ee9a1f12aa7841880022484446a51e0d9d0d15569a088891d807002dce4f0566894a14a1e91ad7290dee258e192a59e72e6800000594453612224991351437208aa19796202b4507793581296483b451653a8b136888e085865dd4ce1ae9e10d4888a5515650e180480244d905dcca496b16a2e714d06ade0da5232aa3192ee884923111177c9733342b2277266a52444568a759301800829ba17c03645cb4436895bc3a26a879b58a9c5ca9b26ae0c444622caaa9550d215e65eccccd21a10068021c98a45582a4d4e572c9d2729b1ee52e194ac9b11de884c2222c4a8c6c4ae4754aab0c8444ef2802e0130a8743580ca524f6d652748d0b17586f72699196f340000001b5324d9099ccdd30910b239e4460caca101bbb4903c841d0da926350d3242d8a2dac9099a0ac6e72104455dca95125deca08d280580d16a4186dd0b1e9ece8b215270c6e162ada4d60b0d928011115a34632556467a23332685b0180082497415a63c3847acb25893867b526a947b2c79992184459e98d5e42eedcd5aa8b160a1d1226f0048d1166086c2d8310226db285cd5cae572690d8aa5e172298 []
private def s5 : State := ⟨[4228,4130,3136,800,1281,225,31],(readVec13 [0x24812209044302141090520288141094049024412106403101820a80520288142c086023003410a044902421208900c502221108,0x1500a105042811404a014c02441210904481224111088241820a10486803081820c08602]),(selectMasks 0x37c7ccc3fffcf63f0d00 initialPairs)⟩
private def t5 := readTree 463 0x51080022525208002252a04001129602000894905200089483100044a484900044a42880022504444d61e315548991aaa1ce5cd4048028a45c6ae16d29498b0e9d932e59cee6311964d2ee6318d0d6903333511115544475494635012002627183a915833644ba2978cb6593a87a5972884b67946c940444e5a525698a1d9d210d404801ccae605c66add96a0c992614e91e1972c916aca704d14d25041113b8cc52b579749683773a544012002826c7191cb749a77a583a62cb391468a563945b8ac3435a01113331bd42919a222088dac1bd1280900139cb5b08c1da324a5561c3cb2c53ce2958e5b2cba451dd5002268a92ca8a52cc726ee024154c8500e2c2c10ea76e4a7314e864b153792370e99086b182a0a2130bb911199cd343a5bb12a80a80231d1924db95a9aa190b3d464dc0b3ca5d58c652ce543c5d008000000ecde59988488aed65c505d60da9069480c0a0e2dae01a329465c91065eaecd465d691e5972688000002672324515928c7778163ba845416701083ca9157a25648392493ba6b298370a959c9200000005e26b1e0c84ce22d6c848561926985d4c100daea1ae032d45c9268f1144ace6297248925c95e9049248955554da1d8cd12085aa9e20dac880500092694d6b2ce095ed2659c6ae0ec59eb22e48ddf10659a62889673897a54222111543a601200433218531bc8762c2b693a458776a84576b548a9159b48e0000005d904454d59057256e1d9c90ca98d64828072449a85611ec229ce52f19ee325162dcd632682a6a42911222365519b4448925550130073788aca74124565526981b7c316938a7ca4c6b8932b49c000000519c4450d6e306311b056ca4caa1d4c9581c244ae85425216cdd90f259d8522e9e712e2a680555651626823b1191886663b222012445497907518105ba2a638cab9b273ac3a9b8763ca976789c098888a514e4d10444690add90ccc06141a29ecdc84056808eb1249af1e14da26d26d95e16525ea70483100044a222222495746785c31111c957ba333540160048332621c1493b9acaa8759cb67584a6cbb4797598a65a8a800000050dc4450d4e220d0c9ed6e596aa30909a404244ee0566931ad5c94d09ab1dadc5c308e326811111133885675253577a9426276036002a5498415738791a7165a29b4c3a978624384b6ac95b89c0888888d614d190444629e550d4dc058021d244d884b2e92a50a4dd6a1aed64dda31b296adf11e270418800225223a221932d199341088b2aae21d111b80c803b465aa08a9a93a4c64139dd34cb23d465c9de150d3495c540895654a1d888911205a9e6df08cc04c02155cd316858a0d0916e1c72a5a8719e62eca4e6d19aae6811345495452966393770120aa6342807161b08756725398a743258a9cb91c8744358611111126ac8e214444624ead4c888048015a1c52106d8a564a19ee2a718cd69ae6adcd731cea9e670492334249a7a395571111c5429835768b285b01300326ba411a9a7b7b4564b268c979825a478c63a842c655c9ac0cd091e2cdd6184446a132dcd59ec96404800c99269046de1a57271d6a2dadf14ca1ecdab14a9222a68882488677a659b01711475866333246490125342189a81076039bc06c982b45a79a2ba439cab6c573cba40cd09226ce255c44469122d8d5da0a95804800c98d69070611d92deee61929c8e1d6715b2aa4af15f269033522465346561791b55b2a3664448801300321748219a4568a48256ba279cc7ba395a916798bc67ca21241480022520c400112921240011290a20008948850004490888b32331112a2c1bbacd5809003a18d8bab15c3b49ab43a1d4e5e25342dcce5591c2e49a24c02222246666450ccc8449206200ea907224c656ce2b0d129578eb6af348f519290b692d91c0888891411222352d131aa848983b2a42090122850c235ce529bc1c4db3e53e499b4dc53c80e23252d28870cf0caa754028a046a56031128a0e9515452e2d069626cec52ea94c76f951c32b188889a911253a32198090034a165b0a89b411b11d4a43de2c2d623cdc2bda53c4acc706eee6a310864b73022374474684028c08b4b20e2f06f0119678b7248d04352cf2d9484cb5647734208881435199942a3492aadcd222009bbb1498a88231aa002ad51634bc5bc4d5b165c0a515e44c4e15034f0d3288904aae2eaaa646c602800c465394eb28b2e96a6316c5952ed0347258c83177471734000001e2322c410911453e30a8ba349ad58b958181364c2e4844d2b89b1228a3d65320ada1b3d444f0000002f1358f064267116b64242b0c934c2e6a0806d750d70196a2e4934788a2567314b924492ef3c24a4485158c6ad332e2223748acc6aec960240064e734436316f3172d94ac86f097914f868eb4d18a933480000039c52b388888e3ae112ba349855c362a21808cc4a84895933d2bb515a39a645a3b1d144b0e222312ad09213110ad5466728c02e44a46a8343016e070c159092caf72996cf26956d5786b2c2418800225c44464ea5a94f211154d231e6d09e18c058018d086855e561ed6cac8de15a6aea5909f22b12c8e312690000007cbb7652122267cb514175930aa18245430269b94098c57813624a4b78613653758a6896150911e5d6a6204444d0908d58a80580158cc9e506c6ea12e8a1e594f2ea50a31ce171daea1e5841880022521240011290a200089000006c49266b5313244975976140a828a3b6041c6a1b071c4b935268947283a59652b3758c9980dce1a5d9591206d149e404d420c90980e32a282692558a451e865ed8dc5896c6f152203354115448757815562a01300432829b31714565c9ba879cb26678a9cb254627a6c488104452995110a5565a95560d0cc05c0188ca05c4a5914e11f2ea2719caacc5e5518e6a2ea6e500000132611132552a26339414597a0c862953b1024713580575394a6b8c2a89b6461b04cb9696000001c59932c84888ecd58545925c2a8608d1cc0995a5426615cc628928d5a3059316e11ee2584924922222214c443111aaa888b4e12bc91d1b38098059d64208c142d29a2a39d94b450de3b4b955cb53b2ce15e560444245108b4a6686352c4686aaa02a0090ed2c5570f294a4762ac7568ed23578842ed370f279134198999ac3d2aa911244cd3c32215293300900241ccb1ce42d233a928b43de0d5ce3b8e25b5590bc2a5d2091509112a1c22aa319cccc512999aa200b03bb210594d5a81c9a4a8a153c2db0bc18be4545b0d62e4500848a442686ccb42630ee8d06c02c0084a4af6432371552c47291750f26b6709272d4eb1592411110924aba44a3bbad32a1c400980118ab5493bdbc25c4542498ab5e349cb5d229d8ca354908955554c445ccd1988c5a2e28888d19e40500251caa16544d49ae9a9920ede7212a72ef04f2da29ca5e90222222535973641116a53435701700978481621ab9b42972b5a39684351a6b65a8437a3a892129130929cd2aa9a21ccc33d2a19a53300a3831095814e42b982e2139d20b45cd5c3e3ab51c0dc49e5d10464445308eab0acca8a528a774026e0c6e8d424c18f0058b5124748f637071342a963128d32819a91252b1a3abb0d6615b1d2225444393b809801928c10cd263c5a3c2135acd3d94b62c4e1b34d0daa4e550924022220c4cc90ae54c4854b3386792ee972030a684f30242c0c6e0f580af58697053708d5698a77952b175018b089bc9199c24955db239912343aa80c02b38d228de5981284464e3d32a33c4d49e35114bd264cf0955d54f0448cd1910e5a22b0910e98805c01dae9456504e1262d16704d89e99e8a32ac8ec9ab26270011114948427074468a73252012633256758141b8b0027c948736a5c9329a586ba9b8a8c000000950d49d66049129eec4448d720d90298a56c5811d0a858246d160a71ce4ee29e0df2a54de22807181144264753233244659763328a4901a0062197b143c78394a3c7b9256c828ba5467c895ab9559e1502000894b0100044a482900044a418800224f2a86832124ccca111a605556a7111004d5d8816ea2a4d50088272985e2c624adb1d31d94ec85e291ae9855155564733684421264495a76013002932a7525934a88cc69718ab4b51674a8b73786ab96299804444456ea1a6e88888a1910cdc1641e259100485429c88726cde29aad60da728d591cf26cb12600111110273000246693328cc8b0676ab5345aa2465713c80561613289a4b784ba7970b98c328b9709ca4120c4001124a2aaa4c2f444886f0c88eb36a4666026010d3578a8b04e68843370d458e2ad3174636ef5972c595402a8aaab3b3b19a14b5223ab9980980453c115acaa4219b8b4155e4a0ac354e3138d5c9355c902222224466aab50844cf0f2c80460070a8af82424752a33518ed68d2e91758d27516ed4972420c4001124acaaa503444488722d78eb8ea4666026010c8d94b6ae52688570e3952ce2ad317470f5932956571402099110d22b1b5bbbbca944240098021cb14613ae3d5b45895449a89b624d22ce5c8c2bdb490a92969a220da6604444e1d9508acd116dc04800965ea8461a092e6ed19d4f295b268c90ddb166e9ccef2980869907100a618aaa2229cc11c3548623174bb59aa102144c6a98735b0785636b5920573602b981241480022520c400112422224e8ee44468729132af4d04a6602600a8ec2332e4e7186512c94b798916ad52b8d715178d49540208889c4a2b334919142c1d2280a0021b116090dbb4d35b9c52de4c51bae455ba2cbc329e490000006f3103926426732ed442a970b6f24c006b512a18f8c8477428ec255673482c490e2d2426222644a347655a1799981134383640250075416b292b71a953c9a718b6a843cba6c7813258bab9c0000013221e848488a67190514ee16de49da00832254419cc52ac84d92e990ea2669c5a306191168887c5bca4477743566643a7350120032844c171868aba69ba2c7355c19a3b239582bc956ba00084466669554ecc199990df0a50e10c055e10a588458255c18e61f0852e9d0aa0f2ead71232ae327844866664332e4448b176f14d45790689116e802ac12b42c6e125209187894a272eb94ed7083785590eca57358201111066663457898a7739abc48375898014224265b171606878c097acb3458b94a39c5a3ba93c5b9a20044440990000951d6931a42caf2604e21d4ee5450581ee9428a55cd19ca528d29acb0ca5b25049249206666312923337aa0239455c6347ac94c017584215a62b235063a0a697cb14584bc87993c84bc19a7bcb8aa18d98a545de5611112a4ae0cde404c00d44a9991f1e622ad1ee54e29896db12871e8a2c65509660000001652111365c475885b212b86aac439a8937460cc8182a017053b46a690752578b2125643919aa20d8d8d6221155c88844521e694895291c0580119ce6cc46160a8a4b29e72d14c6a5a9531ef0ee5e96e29076555bb182443333111563589234b2aa014006896a7513b467a583ac65492a7185c72c9a482b79c29ca410000010ba8910b2c34dbad96499e14c21d53b0b180464129cc13628b623d93a051daca589a0ae14bd00ae8ae226b1080d10772f46ad202a44642e808f122d611719952d668b8e769526ad2394d752431b310ddd54a2290a222bc4be1b91142b4809801ac3b3155d2591624c2cc1d58bae5b649bb228be44a4554090330bc19dc2391519c09a34bd9cbb952ad3009229954e3401bb02c3b100c4ad5a663ca5c55e0cadd0e495d50ccccb282aaae6690a86e9132695271002c414430f6ca14ae10b2728e35265764958d956858e36793c2088b43c1322aaabb514c3e1921b1180a0033c4ad8d0c34a9d62e65b9c92538d59251b5c91c4e5ce0919999a0888a222c9141511a393c544291480b00432cb98d8a54c1a1522bd5e34dbe319644abb3d62d945d40150d06242666e4e06cab348e528c02ea884311906026a0c78f34528ac5950f6b536d962ceb3730033338888baa15485cace39a4441c24b5580929993d430e0bb04240145e49aa563295ca5d63e495a3d520a8100044ac0400112920a40011290620008948c4444321a4ccca1118a29556e711118804d5d8a5446298d500c11020adb1e6b224ada9eb2dd4e69ca2eea03671027b13332799629444b885550134562ba4c805b3450089882b6c79a17a296bcc16317ca82a9c08666c522c88990cd1dd615ae8cc04941d2a1725cec94c09ce6052e5e9852daa1722b1aca8719e68411117b525233436669b85a343222012009758a116676948293cc2834ab64957cb8a9b545783bac9e1000000b9441b499099dce251090a2b8428b4a54019944a8353620b935c9e3a0dd195d2644e33da4e0000064c2264a986f670d3528e174102ac8a195029528a2e76b2c516470f2acce4272e531c249089c985ecd19556a4445dd5b18d2a7004801cace9085719ea1955b06250eae271ae9ef2a0ece255228862776a916352444111435896430120032958ba714a67a874cc28539b7689c3a96bc351b75c940a1622a489ddc044459e6accd9980490d51e1472058080c19e0ee690a5295b2964caf12e5e9a5800000678821a212229b4631314657a85b699430025789526c67641ba32a473b1a34189987ab96120c400112909200089485100044800002993192992233195a258acb6453c508c8304aa4ba5a011c3a0ad193add40b9e2b10d61c4c0222f4648f06a6f0aa4cc0280086b04d22e34eb6530d6846d38ee62a94b49250d347310088b424a991123429db4009281a4993d0a0e3381595b449bae54233d1acdc53c8da5440000024e82224ab978acc5062e7280d4f0264720b922d2a0a2a4974f908e7140ce9485166d12800000993888992e36141c238da4b04503d21a4865c8c4a8a8a9b3d162411ab25bb5953ae544a000001774d528424450d978262c8ea106373284e04d6f060f367482b24d02ad4714a8b294d192c0000033c409e19099ccab51090b23dc2134caa8018bc4a43653b295598e5b0952993adcc3d54b083100044a112934c4a3354648888bda9db21cc3a80e0021318c10bcb2cd4d61651c5bb2d45ba9a49b2a5bbd5c5d2122a2246484b14ee4f98c686c7040f0014a922e22ec7395971764c690b24a7099524ec88ad6d2c2332546663abc646b126275736947b884452a0130935a102c76029468287cba4185957cb3ac8b9a4a15b7c7ac0c949a5a6a60c584522129ccce1955c0480149052c861aa0ece629a52295ed5b1ec91d4eb2e5f1e704924929aaa108889911cbc44c23b15dd934d200a802b3e428d893de1945149d63a2b4b1d3a3dcd2421d34e352000000486424c882458eb79432ab060f52d66aa05503280b6d084c338eaf2429663946f4d6932c20888c444cb2ba1ac9151a1b2c00b001b13ad0c8c4c24c3be2b11d3da5b1d12e5292495bd1ca08000005908444d9094cd9b06edd1b0e1426af05dd40ea0588c21e08f1529ab250925ac8491d6a667051711a94a42253639765574901400a321276135cb258a28b49867a7683996485b8b9638c184444cde4d9509e48ce562dd1ca2ce005001895d604c6da5e0ecab1209ae97128dda2a6e728952a784c2222a924ac692f2533671148f4b0b002c00a46e703236d6f09990c854f9272b8964eb6c49146d53c20888ac912c9a1aacb31a1b400c0024139330a8e1522c5b52c9dba4431add1dbe394d54600000024c82224c84aeea563496c98ef061354c26aa0f90250e18f084ac7536c9724a927562697933c1cc4950dd62a99132bc529ba2222911b3c00a001b50bc94da499123adc61acb55b4638d465ce30c3ab5209482000895408002252c04001129062000894909200089485100044a08889acc342aac93a3553c1cc1a80900315d0c8d42da613e1cc323e5611dbb4a62c31ddcb9d221ad006666a2222aa888ea952d6a024004c64f02682a69499654f390cb36ce74b2e5112d4f68d1201110a2aadb339c2225c0d30118028b9d13122a2cc4b1b8d45ce59cb8c6543cd1dde10a0ac80c22228f54ae88536c666a25110ac07600f22469027494d0518f28cb74b2e62d78e4a8a5537051338241113569586a82274769333a8b44012006932b18195c3472c56a7cb897986bac57b1385a4274359c044d15259514a598e4dec0480298d0a05c59ae1f2c94e629d2c962a71e6861d2d50d620b5655281772224439168759752330130084549a2587293a42b871c6a9715698ba3cab96ab6c6c79c1000000199bc333109115dac38a0bac9b520d5a901811cdb4b46528c392209bd5dba8c62d23c32e44f0000002ce2428b10c3092ef06c475120b66b40d246eaec32a94e4296514c29056e1489131c1111111ba429d520888d4bdb21a9cb80a80239309b10a44a55161badd34c359baa65b4e42cc3dce45006684976f6712ee222348916c6aed1654ac02400a46d9482308f3736eb0c9585318ae6ed90b5464d93193502418800225222a9453b52444bb38888e1a95421bc3580d802129cd288c63cde55c941b3ae3a311cdb46251db1629cd30e424e82b28ed62b4cccaa6e8f140500142c692a4d2eb570f8832715702965386b67512c58792c00000630b9a2310911351e60a0b9b4aa55bc015ca8144b24a05d18e3941ac3d0b39aa59ab0d444d062222b36e8494684894b0ac66c4ea02e00648cc302931475576b0d8f2588a5570f6cf07392b7334248444e4862229286ac634ed712a66ad8cd9402a004f09725428478d59462b2cf0b0f356d3966996f5127175428a2239bb911cb111c4a5aaabdc1c2580a805193b4a13932d5e58bcc5218b24c4d40ab449e5b45d4f0884446eb19088a15d915db0ca60d214d5c0640190a8ec5d89a6f24b22d295cd631d91e14e6930e2aea8800000c15a822b4124b3c131328968a7170542604c9b592086317a451368b45623a83a857900d844a19ddcccd2d15d6e5aca8de9f266215440500188d16055cdaa3132d85ea60ae870968e2da72e4915e4ab854080022560200089483100044a4849000449888885c55199942234c12aad4da22009abb123a88851aa062665d34bc15c4d6313cdc329e15bc4b5006422054d26664f14d548892e6aa0308ac46f29621868a119452c2f17142acec76e8b25970f72c2088a2bdd9a233b51111b3a2c9b28108018d4395895a3d4363aa649c5e3ad9b4c4495544b2e4cc064446cb286662a23190a228c6a8056e10c32d445106280277894caf2ead951372f7894924ef2c00000235c9a0e1091151ade0a0b9ac33c45384aaa015cd23903228e59198db54b49d263b289cd4d09999984448d0d10d1c49165c90d60058009529ded84662e132694f0ae20e54a9eedf0caa2a71660654354354543aa17b26669c08900a1627b958aa6bc7685492371743182593c7b422818a0844568d2e5cc91554cde2988891e19a2006402d08d845714ca21f32e1299669c7250da5e8a5d928e288491888d5ddcd12233b1c4413cd149a4bb100a0292c5b00c5a01b635d64ab921bc9c12cd3e1a50b2bdc500e222286b10932c6c952a4686b08030006ac4e542d714f32b2986f64ccb5065156e568b2f92420888c1bccaaba1ac9151a1b2b80b001b493ad0ce4c242e5b11c3d21b155c3d2a1495ba5c8006aa14d068eccc2d487966f090eaa803725659502ad4156b0e064f9296832c4ce275912e4873302492491111112643aa22b318888dc33d2199a3cae5300c804ba993108a59d6513252ba64b44d3c5e52cc1dbe2db425c5904444448b6e88b4c622230d31686668eb5802e00eb0678c422927455256b092ed94aed37092d74ad909915024444445c65a523921519666a8b72235801700731a8c641656292b94bca38792385a7c7b82c513985baa40888889261951044466a15d10ccc04c00da1d4494870e924db2de292699e6d51e256a2db12e658464a448ac88ea74233772d906ce8c8f105202e014462904349671896e4d458b32ad518b19346d2e2a6b17501921138bbb3188b8d4214a99b42a480b0051229dc90dbd1abd32944db254ac5e0ba449c2361cdcd090894aa71a11a5f1c4444ed5198d1da16ce9dc04800c96e2884631ea6dddb251ace94e62f2b2950e19722526b821111398933454239758648cc22234b701b0095a661815836272b4cb9835ac6594b87a762937ac4aa00911110a298888d4d60469ef15ae8dce5e555c04c02a059e5060a9510d4c86a72dd6e1b26b1ec99a6f1e0a72b849249128aaa939d9112221d34bd2a529199b00c0033d24e2c9921caa58bd4635c8ab5c3c158b650bdc493651022222244eeaaab64ca8464c9210e01868f6c22a4f522b31396c947046d754d128e71444992412b2c291c91122198b3bc2d42d999d80a003244b512bc951e25dbc0cd0ab3d49ce5414620da9dd4e0938888922b22229cb9b52d92dc21cb80c80133a1c08d5a13c524ad9953b1c34ae4e5bb2c5649964d1456424c88a66aece3052d2aa02800ec46a7344f890a722b70c96d2f591894c63250af9182b091122aa399c8e5124b41980a802b124bdb9542919c0a4b5c3d3a0cc3563dcdc19e5c60aad4aa52e44488683690d32f4a666c02600d6b2984a8e52709553836d0e36cf906b425370f4905384acca834112218b08a19acc433a3c9a80953b2881da8811c5e202e4a315cb543b411d5c522bda55cf09244323658ea444c8c0b1108ecb84666803346eac91630e407001938af6950832eb7458772b562d2d380000010c423c909114ca358a29bc50b9cdb281644a8286318953a3b258d0d9a349c3a346042222466444e91154f13306c4a71802a00a972c8234652b9050f78c6986eacaed573296d4e92c1d29298b19b0e1255d893933c2224582c801893222adb99244c38b52ce5c3cd0e11bd30c55be4c0844a4f74e8ecd4c222274a8ee68c60240104ae696422f2d0cf5691278b19356750ac732b7952c03bbbba0b41111d30088b2c4432a22ad280994c9da52b8893820641ce435d21b62b164da465d2995d51092466666a954b0a8528aa531274c88f044c02e010f22d66b4b296b278699054e34f0c52d0296e258d656d482222212b141199a911cd4b53a9bc1b80c004348a55a1594ab949a3b5a8d3c35abc0d4b09d629cb4e04a4446826668af155510e4c692f35802a010a430d65527094874c92eca4a2f792f8c6292cf6717383224a30ab1b142a888a1bcb32a94200c3821499e5208b3a8355b14da2e4611bd2dc549d14c2bdcd014aad632c690ee0cccb0937269376af5900264544838ead6d00ed60f3194ae95726b8351887239086f48249245452996984873671111bc5b8834769a235012004278195198c7a5a8c8a7b6c3423a96b563b479a62b53baa1251111573525424b6a2b774633394a801800a64c2811b9579a38439a638b25ac687c2b9539764c69c0000059c444c933185cca2068d581682e88ad641a456105218d29e4ad0e5d85ce29ca262385339362247951b1b646825564601300531287873162c5a6b29467ba74a9c89a457c1982a9012454539869498a781111265b6924879301300237621451c958a8aa9c8a7426b269b537cb4673bc4b9e2cacace126a80ccc64916dc69040de19d8a657288c22402aac6519f0551f19e144c859156400000068851a212229956b131364708c36a9954802789406247631ba25173b563b5a9a78b901188889c3199a22313445b23a993395d80cd05a926388c41a381da635592e4bcae53c31cbd1152cacf00000095124822223306b868a64ed5174ad3242e02af280f210c8b464a74968c471864d192019c94351a3ab440c4ca1e551b22a12ad9e0090049238acc344b2c24ad9d5bb13e2dd36509bc5390a65d2092000002541222534bb6cbc121bc34959a8738a936a780672819c206053c46a397541459b12145a6b9a0111599e050de9600460d5dd0e2a61406888c91d8ed871ec18301eae71668dae326d5052256e65831a118556334a2999654bb2228466401207871b3301953028254bc876a9ac754628c5ba694c998000000950889452eeed11c9e05331a8c6aa1648ddc2609058318152dc6454e19d218e48d966658 []
private def s4 : State := ⟨[4130,3136,800,1281,225,31],(readVec13 [0xc406103041500a40510285880c086023009801a40504281140494049024212089024806301140888442220909084442120a1048,0x4882421208902448222110888241820a10486803081820c08602248122090848221810a08482901440a105042501240910484190,0x2a01420a085022809402980]),(selectMasks 0x37cfccc3fffdfe3f0d00 initialPairs)⟩
private def t4 := readTree 4 0x82400182200422805803 []
private def s3 : State := ⟨[4164,4130,3136,800,1281,225,31],(readVec13 [0x21810a08482901440a1050425012409083201880c206082a01480a16203021808c00d20282140894048424112018c04442211090,0x2a01420a0850228094029804882421208902448222110888241820a10486803081820c086022481220908482]),(selectMasks 0x37cf8cc3fffcfa3f0d00 initialPairs)⟩
private def t3 := readTree 561 0x1088002254420008949482000895280001210001208001201001180001110001108000e520a400112920c400112909200089490640000620000608000610000540000520000508000a2000c14666634111144442229759901200735c1696104628b92489b7ca539a357bc878ab5c8ac5324389a03200003040003080002a000029000028400189989ab230aaac21254009001a13b29c4302b9bd52940a4d5b8a1e2b15d3c48cb5a154dc60190000188000184000150000148000142000c4444488c890d1cdcc9c21001455a246ac810691de6a30d66d90ca19d6a5a129ee58c95a300c80000c40000c10000a80000a40000a1000624442954ac8ea66709204600e2704c55340836f86cb2f02d796ea912c2b72f08d84882b1820889ab63e32ad94424b41999abda220090036148b8c9e029a4246432d5e395d38ca3db514dd44baa1ad3090444d62b32e9948891da4cccea1510048019ca46064f014d1d0b1629daf26ea1a715d96ae11ec650d6900c80000c40000c20000a80000a40000a100062284aaaaa6674ce280260050ed34712ea071494ad6e312482d684f30e5278c2884b08253391389a444862668816397776552401400362c2738570495a32718a2cb959654ba93b1acab16788bca60d46159dcccd9090861112555e004c02249a9ad491c0d257145a9e2f2711c60cae05aa7294aea604226223193753864751169679c44495301800b72a28215c0764348c1379b8a531956cba63b49ac7584baa812124001128646672ea88904aa2222e6d074ab602800845930626208caf4d572558ed1446cf136b9712f578ab73441b2aab4091124218c42db3cb19809001ba25a12c2b8161d24d30dcac38c59ba8b4dd6653934d4c0463068f04448f16e290cd272aaa02400466d4b276d804caab3894e316d0e6329570996f5388d53424924920a10001284444448d908888d595110f32141d2e2a4c009c50668941f1c54e5aae0215a4eda2d6690eb1ada0a780c80000c10000c20003244442486c288886c6cf202a00e750a4859920946f1426d50af2ceb2c2f70a3724cb3171805080009447431113335251896853601200425297549a103543536a479882617968b9a77a68bc38a9002840004a4c2188899992bb2ab24b1809002121558a2c081ba9b9a933cc5d328cda4b5444d3db1b5c80142000259210c444ccc9d545519e18048010d4aa5d16040deec8ed925eb209d8626e9162e9a4964e400a10001289286222670444a26ac8b002e006ea544c8682079365316b58f2d2f42d0a92d14d708b912013b419234111122aa0889b1cbb422200a801b9a89498e5011a5abb250e4d4b3c5b45cd644e3ab25d5008d8664c304444aeb362e66c790c88802800936b45062700468ab02d752f18ceb9522cf51734f6b65402454525ab4a637771111595629437a01400a2321b8515c0657a78736c8468a9b2a9683bb3298439b9e0c88991ce4e165e4462d8d0dd4094029d8504a084d00e1ecda2a55e572e926ea159d8b129a484b22227944456a311112a62983386501400348517a212704635a88b26a9c5b657a93c979b8c7a58ca00dd6155c4989d10c45861e9498ccd2806400de12d0945440a8f10b1d51a26a99e6f31a2d666e89aae80483100044a124001129218999a633a2222acab0aab1c4b3c11009001345249a9b82495d2e0e344bdd4358d1cb9458d4dd3e2c65308d486e30666e4a2aec8ed260240096a53068ad006952564ec32b50ed363194b4874f12b792422221bac199911308b3ab3c809001b210c2a0dd01a4995d3b58c4acabd365c44be2d4d3b4490919d850a4d1110a620dcc6260559540e801c5494a98f2c1215b12486e1f28e6c69625cc9ab26d07278113b46546722566583774012096234280716cba0892794b8a5c336a1c9539874a14358a095555610888cd210445a2dca90cd2804c0219e455d44a00a0e8f329d05ae51c9a2d272de9ae6aa6e804444442857923321111a7a89b32235015005276b37414105a2a34c2839b676895b7caab8c9c68869a024200024100024020022200022100014a4148002252111134494459587ba646637ba9888473901200532c116845a6a568b798a32cab54c763ab97c22c7b89435aa000000850850855c846221310d319d5aa4accd80421a26d404ade54e9c492a54de6a10d5eb1262682551523723643aab8a5b96623960140054788c5a676565a69213bc7413b9a427b38192174b29c9a08888d5595d111e584444f3321699ea2c04900d40e24845532ab171e1a4d2eade1a5ae5e2a99ee610d69022223956946945a7111135a5c8669879012409503c721a1457ab6b596837c3689cb4a748ba38b7c435a42402002300002220000ca4924924923331ad3cad44e53ca3d49999aaaa20090043896351a861a3145acd43895e3b5c4a48c6590dca3d21ad20886af030acaf24cd28e6b002400c625748d300a96ed384e315366ca74565122f5568a86b202331a8d8caa92bbc23c1999b52a200900148955b498829a343e46324ddd643212bd5c48c3d5a1ace04ccc522e244456aa62266668d4a802a01314e64c2c2047306aef8912b568d6f30f37895168c95938133d48bd9112aa8088bc2d4a19b500941bca205c8adb101e02d1c63390cb3c1ba5d436354aa422ce04aaaae224447096350cf06b28668c02400f734c8b6a204e6e78b5228ed07185693518d70c9347593c122220a8911199caccc233a52b2980940290bbe2480d918521d34c2d65baa3544c0db559e339b3ce00222496c6ac90c8c8d0a855528b8026eea465202d1941134114e84b4779782a92d70ae753868573824389341114444b5221772232a96555c83015003966ac372104259b748ba17cc978352b8a3698cb6a46aa614455690890cd0d88a6662d58dc05c0259162f048a40a4dcea9d1ae2ac5e19162e9d868ce2650490898a05611110e965619e664f214cd59805000ac4f28ae60124c9e7205d69a4e8add629f19c5aeb0ef29872252668449936465b22178374805a00b7131a92626042789c581473cac7a638a4135c9a3b9960cac8858ccd1d5d5dd889221916804c00e4516289c980ca3321c6569a11ee5ac5329672992a65887844279122823553926477748253356a60150094186a493902736c5b8745bca3b84a3612bc9aa16b2caa81e0cc6c526e55e2d55552b0919e4ccdab1004819c840cee4550e5669b11e8ae2e61f0ab21ed88711a116aa08833c1ca5867441114494ab5722993336885012008b62c314c0b4239873a5b76c1b95a245a796a7b56c59cac2300002220002210000cac0400112920a400112920c400112909200089490a200089211114a4742222555567a5639948401200734611554029b8c954ca69378ba9c763b87a8bc68b3ca63a205a8c518c99d515e65120ccc04800a0d656a68c1d26f14f05e2ca5851a09da89ef2c5161a2483139919782c544678474533012002845a93cc90c43b4437816ba25517a8296ba6778956a69205a5c59108895a2a1d11a8cc04800950f2e7210091cb20d86ace1d45a62d69ec5e9b29658e4821552ba48c222337419944362b88360150046a79759c40248793c5c21b9a61ab65978b13a8ac36b6a012144001126d2c7622266668aa4356444491202ce0cea846c203264104b956f92b096f528d919714930b8f53408992ba9999222b2322bb00cc0512393089dac9a0223c12cb3d5e4c531c353acd90c54502244444888aab70d0a70e162c028b46c429058920ab4f3974d066f1374d94f930a6e71400888bb41b2ba33b3bbd4ac442225cd00a1911a94d8b8dc052406063b129dcb264ad34e55ac1d4ab5510800000c94444c98c8e4dddad04b2c9a141ea4c51300ee205ea05a14ec9a52a895a72d1e545592ade68081112a6433299835a9726764601400829577115360398996a2c374854a7286cbcba3521ab92121240011290a200089111112223334444b95479569502100b73662144203a8a84389cba7565897bc6aa569b878235960445998d5ea52ae550cc0600960d09007259c198f0e9d148ee069d52e69ed4a2e5ee181116665397a74b5a343019025834240181670663c3a97c8542974523b8a15b8b97b86004449d00009511092609e1a9cc42e823158c452a1824cd4ec961ab1c9e06e50965d9ae4a6480111325000325553953c7775a24104a03cb84b16189047767632ba8c9523a96b858962a71994124924a4444650ae4ccd2288a9689111994805cc26d15446819cd02329a10ee95f3225ec896319de1af0b27811155253334446776a865501400265327113c50389845a869b72c86c72bc8a9a946bc98c15119f064e60a06a10d599804801d0d4ae5321825ea6189c54d2e84a9ce72e4c61ad4aa300005367325324993b675581901a62a441409b9051854583b62ac732c76a63ba7872c088c0dce0866088c99114445555d8c98e40500158aeb22c4d40966931c6f11a9e5a0e4b1ee22919cea6826452691222264531114665777333018003495a8271b102637a756bca498a4c89b5ab98cb94539a1c44455a910cc9595894e11e94de88064016510ac458e0121e8f1e52d60a9e6d96a1cc9acaa4f2684844e43668caab2c2234eb506690c02800e8a654442d80d736b9034ce7897314ece7936b159313021091aa2240c4bccab3399ad015804ac609b094a1823641e4bb528db89542d25b2c13bc60895565188890dd04444da25acd118048008ddd47146280a11a1691ef0e264da2e9ee9a732a52e60654353543543cbc1222a9977708400642619988c7a062779356bc91a543ab13518ab2718e120c40011284900044a485100044a219b128662222874379b83333550140067a552163602357c35b8a7c64987c914ba41b98ca849c9a044444952088895312e4e15ec5aa10c00085ee24941c9d95228f2552ea618e54d8da51a30111758636354465548927701300624429a151b03973477526948a381c59689ab32b7aa8c00014c9cc94c930f11a15565c1aa8d0445c272415ad5158c6e90a208dd2ac5ca01aca2230543754354354311298b77702600b478a9c812a07b1b67a546c9385439b86a3a29612518c0044409d400009962e2310970cccaa5c52ad18d4c06324416598d4b2e8da09d22c559eca91f2a2688555123444276636a177784a32839059003b461a55673047876b6283ba1927498cca2891921bb9a000000d0d2ce708444733166c8890dd82290a56560045dc709f1ecd51a26a918ed625916e0da8a687466c111b98815ac48b465722a2749c3335a801203a23096141423b6278b67c953b95476ac8ba9545c9b78aae124961224c459e4d0c46dd8ccd6659554b1d11c04802ea4a2070424d5096a5cd6ada72b1a2dd32e1cb11e89aea872223437840188869ba9344513b0276556a112209087b4c88cb3a15697932a7b439a5194ba696011dae2522ea004445e64d9ad149a996a8050d5ce08a9c4072e42ae994e25f329d6122f189649b0d328829398717c8a6425a7136665c7222248355014003ac59b9a27086256691c54a3b88b7c47319ba18b4cba425ddef212d198c444498da9d494e2d096c05000a70ce1c58411a5d9ad72ae4a0dd294a096a311662aa884a220002210002410004ca58080022520a400112909200089490a20008948222270af844450ae8cccd512e6602401706c322d65884d46b16f3498eb149792f374a92b18e686b400000002a4191112a5b6249abc14d323888106414db83dab0d261c21a8b4d49b51c25a89b54902c88f054666aa42aad3088802600f0853468b876eaa96ec3345030f6c652c2f5452d16571240000193b19299261e223dadcb0d542e408104caa25a5d1c32893b11bc50abb00b10a399c2c908888eb12666444a22aecb0c02400ea842708347478574eac31736af4d9310cf735286d2d72418caa8b3591112521b3bb45634a9998090045aa6212bb141ba5c8b455ab8d49be40ce52de54a31bdd01670678ceb844488f4222d294c70aaa0240192682e463254b08b58d370e5718ed346f0d496b62e95940249224144457a5333597231557798a4c201600624b8b745c37289c15a396c85641c27968aba891b73ba9e05911ca4ccd548695ad661004c01a518a1cd2b0edd729c8619246a0c91961e5605c8ae6308184b923337655564472a8013004b572a9785c3435b6b291ac721ab869843216a7584a8c25111694ccc8885611e59d8048c12c189cd9214ea89aac6711e245d62aa5c7162dcd5ae3034474886333359251114862786555013004a9721b84183255a6a714c2986abb69c72697ab85ca9a0d55d72470889110c445a561ad4ccc04800d9292b25444a0d1e3189eae5dae27255e2eae95ee1a68322222641333354941971c65ac874944a50130068297bc21c3645b296cab87514897bca176a598ab74a8a81244444572caab486ea22ccd2e5666669760341114820c4380c7646596e83134b914f29712f8c94f386f34820ca8b39c9c3413445650abba222328149849815a38c61d255bb4293e1b0dc535e128b8ad362d5ce04444572c8894a6e822ccd2e966666b60341114a240c4260c778596ea313499533718eacb4f386f33c08888dab453b8000033c590e1a121b4a9d235e114a8804da4be5591a3640b43d5ad13419abd0644e090520008921111a3c8b348a362343357aa5cb222264701900486519137ba2a26c7a564c98a384b7599b5c4786759b8aa0845c4decd290e6150ccd5d559d888a51804800a6156e84d9149a19ce532e2b25e1adc6d2b2e26b1f28842480022524288002252214001122222286a444486b97899726ace05100d36462ce4a14c2e96b1472a72f5080ae9274152912018888b3a9ba9a232b311100a102981518c8b49955a5b52c4be33c6212cbdc543a5e4302222286c444486f9346e8ac250e6b3205034c4e0ab486cf01366d21490e912166970c088b42999a222b243513b009802ba111098a49d4a3cb12bc55b448a9ab5d4c3dc63c30c2f128666528ab08894f402c60ce0a44694b669394312d8f6572434d0e962ae30b70c28c30c999b53acb22211380c182902391d4591a2515b0ad3c4b8ce2b5c4d35abde3c30e2c32664889776e7864237530eae06c80520b449426682f70d351848af92b0d58c4af0b2d7284440000938333a1174444292515172563ba75a826355501400c7965831142a4b2bba98c7639c38a5ba98c67625b926bae22200022100008ac0400112905200089484900044a71711389627223493b24455558a663301750b7095114a253c248a3b6c49768c219ba96ab8cc986a3ba2150d50c950d50c88a2632840ac02105da5a0a9e27184d52a6c5d51c624e8d6daa48dd46304242006254445ee60a8d52a60ddd9990d54804980a0291a45ed5a15155cf28a6ce871e26ad0f22e4d1b258a9816822245511674333012002836457b318295535a679cb4918a7694b6a7ba43c840488aa1d844452162664cccd195960084c2981d0c8a584e26f329ed5a12e1a9171deb2d166c9f2684910888d3c91112341b3d262aacbc999809281b042288a1929de4dd6343aa533cc5bdd6244c65b3dce00004ce428426650f768d0b20b404688ca20528b66944630ed722cf14d1234ef34310c2333199912948ab9bbdc0da2142481c80453128bab3995a526433d4c89d43a95c0e6528ca5ca0222246651284eed444ccad690f6a063203608b0d82472d6f665350e8b3087955188ac8f74b28212400112900e0893c999992482ca4a93bad53100d9c6123ab18cd1b8525512b44a3ab8e315c4a5e435b452cd000042e428427645671688ae0b544c872ae0528ac682566950d22cf4770e300d23110c00010b10a109b98d9cb342b8250164c32a02ca5d9b093c1d24b899544db0d3cc3944306aaaed066664c8c2230b371888cc026012e508434a2e6ad6f751388c48d82f505572996f532814cca2dd111c18888ab23155d999ba2c1500bb023043cc88931b9c66515a2c1d2144aadd623dc2d3e3520924924924924924904444d69ed55548891999ade8ee404801e0d8645ac16118b0972ade24d2269d31f2e68e4e10a90d6803522223111333354471629901500758863b2c103946a294527986a4a17b6794a8b6a549a892119d0c444ccd494655914d9c04801094aa0d2440d269d4de691a0985e25af2a1e15daa5ae2484444311133355587597563701200264271b4a103463553a26879bc9b8aa79cb88569a736c92191d0c444ccd496061195d8c04801194a24d2040d615d6ca51aeb1c985e268d21eada49ee648444435893332221b68568b60120045621c34aa03947b23a5817b697b958a86c1a797c3765920a5d548ea08888d10d985e269e14ccc05001a1d2f295a00acf15084deda46256ea95c66f28651c9a280b67b3ac1ac2225454a71338399644401520c375820bca923404591ca6872b4b6816798a918657439a00a2ed499f0888911cc58562229a4ccc05000d9526eac700a0e4d0b229d966c5a5eb1e729169c588d68033333369474582511116a846a5556260170074a2b383110495632495b78c862b796a987b92ac8b2a4a21c8898859d1968cd0446e49a60ccd16c05c011ad65608441c8f08e295926e312561eaea5db2e2a4e2a88322622165457463411186289233345501a003787ac921b0563527561849cba47bac962849b8ba6497a2113911124b222239ae08c0e4e65cb1a99ad38098045d109210c8261c35233acd59cab3e2d40bb33d2dcac5d50895555588890d0dc445aadaa0d0d0048009e61e1194440a4e914699f24e9219da26af2720cdee602313382224555574a79b768640120027463a63b35802a65c14b8c9179b83a14b967859c8e1249149999a48a2222ab108c09cc49bb13100a8014db52618b824965adb49d45be63b5140c2d3b453abda51088886b066644422ed0b30e02400b4c8427283406926576b50ed92f0b7350f62ad38ed51815ae291b11311a21b0b3abbc5119980c802c3da564ab40139a2409dad30d42e4b10d4dca6413d4d04288862c66c6b0a4c748f1092644402a00d256b5708d207054b38297134f18f6c38f74f52a76f341111114a2229a9c8b8c3c233a99ca80a804b53b41210c8241d2d38a49c1dace353c0e5b65d1bb4d09222222214445356b1113758743601a00635b88242110496a547abc6398378bc97c9a957a96594111508cc9d444569a0c05c011d4d086590640f2e8e8962de59ea58a14aa62c98e00344146333627aa6147988558013004317228274ab0398785649ba27956ba5695b1669b8c115554511099a22065da5d0d804c00dd608a2ad6041169918a5f0eae5ee0ee69c858ab23042222690c8f08ad3308996c6b554444eef202400ac642e33494e5935490b2c76ed72b9078b64d916688a75008889a524d22bbbc1cdc1b2a22293c8090029c130b0bdda3d3e52429b4931955cd342cdc54e229ce08a1111dd8dda549dc5e5265998a08a9555f1004c028c85651e80e49566da292f0e6a12f1706ea1acc721f1ab0644448a7ab2a21111555269736623a490130082b95a541108564bc4832c7629a783a78c9b3c7b659a012492492492422222ec66eeaf9124444488b207600c8a50e2460e8d502837946d12b0736d52d58af58912ab2c08888b99b23abc411114ac018804a293b389183d35c1455cc22d1a4b5cdd62b321d45ac6022222468044446816f2b8d0e390a0d347024e84a10cace7693580a7288eb4720936c75181aaa89b409999a22394dc400a802a3931c2cc01c2535a0b5b94c5489355bd490d5a396460b0e176e666cacc2c888f12034644e324188d6c68008cf026b28b12f574304b2eb5317718088bb3c1ba3492c29b23bc00918518a9600adc5303acb934d21c5e522944d2a45b4a12460a6d350329345033068accc024e072ae540d98d2e08d6c542b66e8526919166a3168a55183bbd4489a29110889a2b33009002c1b15238e053b33934c5d29e25cc22e4e1a2d0c59ac60315628b2222251852ea666774e4441386c96e782c0a9026404412f74cb152a8caf5099316cf493410889aa34999aba11b3a2b21d311100c804a8d2640db01a1413d329d3cc5dc29234d3c43ae55e4d0c888f56246eeab6c22254a8ef24ca0270158527608390e8c08aed5972507152779734ca430b2f3422a2955a3344d38888d1aa1121bdb100b001a2b965288832bdc4131ce3a4d341dd5c49bdc124d4ce08a8a50709354ee22226ca84868ed040340106ec574a2212af7348512d86f7650ca6f18c784d4933800000263cc5da88888bcc61a1a11ac530513d90ad300e655a40de4229b3c931acbc2a11c49b4a3ce092488444498c888921921a215555ce4d10068028de6c5460c09522549a9f0d20da6adaeb1e6f1e592e70111a8b54833868964367701542542772b01809a0cc37896b5a6a54b989a632b1363860e15cd588cce11504449995ddd11006000a32a88e5c6c0d91e5d62d88c6611728a6dab256ee50911136b33354769555222248a794017009748936215b0329823cab67478a6bc6a8c4bc1a5b94118888a3b242954bb291123d999a0098033c4b2890d58611c162ba4dc2ba34d55b1a42bcd5c90aaee2a8c6666223086e4aa802c008ca484570e360c747352ed1705294d4b70350f90c30888d3a13a5aa1a22c454b2b11d8090012b9b18d0a604c35c4cbd459a59d12d33c95abe44ca09249254c22264e66f052a4ce66a444888030014ca9836276065492a9254c2b0f2f8d50f715391296b2c088d5421ab9433321c2aa80900211b39528b505c34bac60ca194ba4543d21ccd9aa43000062a266244a8a493468ea0d1029254ce0ae06f124783472496c218a914d2963250c088bb49a3b14aab1a33bb80900231ad10b8ad83dc2539354a1dc14d245cc09c31ac430eef11068b56422268accc02400e86ca530e3012ec78c556b278971484a5934a63490c208d12b19114bcacc49aaaa3422200b801d5c41138ca812a4cdb6509a3b1c653459be58d334a098888c6599686204ccd11529d9c40a0015c9197288f01904e2646a15ef2de4e59296dee62e48776a836422251374586012307345592b071b9670298a5613b4185a86a94b9a47e11488991a1dddc44455568e50dd5806001924ccae8844215edca2d96528daf21a628ee532a65031b114555477aa25a8446233337901b00b61a82941a605439732467c8b982b6ac9c5827698940888889046311115a92585f20cccd1566da6aec04c0271d6e0a850d948cab1d26195b26a2de196ea2c71e925ec09400029008022291199c9b62b1111442a388ac2cd22222bc3bb009003c8b5d18a012a3d9c18ae4d5d63db4ad35c64dc51e23e560895555484488890d19a5da12e0d8cd1dc04c01ae059e9704094e510aa2e4ec6a5da271ea69ed20a2e8000000023aa9822313797422148568a5b79ab4450318a92890c631674c182416b376921b79010c4e0ca6489cb15658a4e15e111115ad805000f205e9cca40953296f16ae18698e5de2c5a9b228af28849242222690f128e84448cccb6a79528f34e6024016724c22d08ad4a50f78952c794f70b531788af386486b4c000000a10888a9a11125daa64c2c66311bd59d34b88140d80b022e1bd1bac24a2cdd412429bacd4e04888864e46664aa22c28ed314c715002a00e52ac3682e6998a6c50774b2c50f754d2317135672f381c298431135c3330a2521ba953e19ab80924920cbd9b012182d0415659dbd2c60ae5bcb0acc3aa5cf0c222450e5666c927250aab068e8e84953202ca04c60a23306b493376c742f9158f64994568ef178cb9484804010966616244422223834b54884a835956ba01300b91a756242867a36a8c9b584973c71b5ca19573c29ca012491b999e2d5225a2b128c8913b19caaab943b00a003c4b0d18d0212e5191ae44dd35bd645ca0be4c65b1145d506a6aa4904465328e84ceeeeb4b06c8d360260070c3552a4e04f0b72ad09834987697432d02d7525734413a22150911119a9c9b2a1aba541b2cb80c0044b09d924d012d629bc5a4b6623c55ad58bb48b59b6500a4aa2ccf7282228888c6b4f316a66ae0240055270ea228c7088cf2b8516744d84af17351792e8793c249e645560549d28e22eee0991dd68cd955804c025309aa6ec1e0e59f1ea52cd8c68a1217298871492928800002a36529a11114a5cbb2245870883659c9201b83425c1b271b057a4639a9375446726901271152652a923843288633352a7776a014006294b7c18c023789873165a26b4c9ab65459a14bc98000026a991104446e1ae6888d1d5208db2440c005d29c9d30ef0564e2da294a5529a1a284455764692771115998344369016006852332c5110697b93a85b2b687a72ab348a9488a0911294488895e66a1666e4c598daa1c1080214c5af11440a5a9dcd5321aa06972e6e1cd8df06e6800000222143416352b8cc196a25b6c0997834a23a15808247c5770695b0a36291b51b8691439a649ca2124924924c44442ae63222a94af1116ab462c8c6ce0520173430450e02ad159878b6ec91283726f49966c7528eb74c1088932cb1392256534199992cabc00a18313dc988b5d11a8625e31544dbc2de54a2bc4bc522e4d0622264ce666650a5333644488acf003000cf4a88632e065139298574ad0f0d6eb9758c8b436b93427111158366435532338456ba745a20190029462b113a0687a34c596b783b2a595a8b47879cb429a0c445e0dd149e599a552220d404c018d508aac5a41a61b22569d0c9eeb11ca91660692e3045452939478868111136522734879201400937621a51c0758a882c9b7a364a69b5367ba3c26a4b9c130888d119ca2aa2c1c3923933322b80c801c212d88c501db51ae4a3ae415e13d5c931bcd3d4a44d052f52c444a6ca2226ca8886ea0250046b8977082344c0ea8f36d871474f136cf57399311c24924868445d19dd5ea10ac888cccd65d01a002e14c49848c1ce31f0729524a29ad2532695e515ab2e60000365133122c17582998470aa6912264304903543297168b37b506817a557982188600011d885084ec8ee251115c16a0aa4595c0a4114d0d0cae29859e0e5c6018c4a6e218111967536486669834777015025328a20b16c790b7a79483528a435969584b7134b860e9dcd48ccce2d448a044452595100ac02a125d99dc880c5204ee52962e9e55aea731625ad250011104700003244443553598787bc126aa835b26c149905ca507368292b976843a5b77186894138888919cab2232c215a149b3a280d0043213ad08c601e3cdcca935635ac1521d3939b4d44900222e0006493372d70ceef6a20b57138846a225140a88e46d0f448c790c740f03930c10888ba1329bac4ab55ae59212d300a004a3191c08ce0353e2e3c9c231dd42a395d4c53b45ca0924925088ab4a92ab14a5a931999bac2200d0023399408b5829a439b935d0cc612c34d4c123dbce564d1022ecc68f04aaac68ceee02400906f25362ac0f314ae502947725128d594274c6b70c00021310a109b33c63a4bab02d591a41a8834822dc9a4918bc5d0d9524b3d0cc39443082344ac6445312b2f26aaa8ce88803000756ce4e432a04a93371942690c6f94cf6719430d7280088812000012a42bbacda19dd14338b554c62a310bc88341a8212dbd44be48a59d141a4e44a08a44568ed1110222334b66c870ae02e00e8ac64784220f51505536b8946f2d96d386ac96b928000001c2d99608888a4e5dd919923b04521e4ad0a80bbdc9be3d1a1344a9322c5342cc93624a12f68ccd2466354866e70aa4d64ac8890b402400e430acf4c649874b7302f4b856d3090f7386329715948228817b74b3656756584637992222c395a3401200471b9c8570c829c8597a456b6b34acb14ca31a963baa600445a8f10a819899cc9e22d4ca6e960051d55ae24c459a91c230a2ac5491e68d32ad270e326ee685111156663255a2927b958b344926938a7a40140073bc641765488ca88bc293752a6c539ba27c839ab47a81249000000aa18888a925daa5b264159134453993d5cb09b84c60b9540302b645c961ca522e5b41a54ae4d1002222d0c6ace88ccd4b1092913402e644e8a6522d701498180ceb712f8476a93751752a752430888c39999512123c22cab249500d0022c9b158be01c35195c4a2e3a293dd3cc5d329db4c90908888da349a595211111b3dcaaaaa2042801d3b21a89605e2d25093cb45c9b6249c33b544be3cc0c22228c6b44f12736a888f4e402e0070ca46523360d08589572a56e6b0f46c8d50b711430888b9111d1a1a3c22cab21d00d0022c9321d8bc014351de4aba29bdd3cc5d3295b4c508c4444d48cccd10a6e64969d9a21095c0500151aa21c6640ea1d50d4adaa69eca7099e96db12e2680111166356749666958849bca017322548392916bc0a4cc065a7897b23a54c7a84b5a8a1956065c9250445996a125ed888ccd5c0480d9231c146d90cb32059624928e6de71e8ae26d16aa68 []
private def s2 : State := ⟨[4164,4130,3136,800,1281,225,31],(readVec13 [0x21410905202881420a084a024812106403101840c10540290142c406043011801a40504281128090848224031808884422121088,0x5402841410a045012805300910484241120489044422111048304142090d006103041810c044902441210904430]),(selectMasks 0x37cf8cc3fffcfa3f0d00 initialPairs)⟩
private def t2 := readTree 135 0x200692908000900800888000329249249208889ad2dad34d3923455199cdaa20090036140c8d1ab1a3933e2d4b65bc65c249dabcc14bdc6221ad20190000182000150000148000142000a44444d1110cd899cd410800c95a1a45050c5ea5a2e5cab2148e19e5ed626aa545d6e1825555211112223347686c9a529330130087446b156512738b359ac6b78297ca498a6b74bca929a9c10b0889913c199acba21124bc0b22812805659a1c09091cae55e3adb4d0c4d30bb55c243ca32b53ce0190000182000150000148000142000a444929e9950ce61804c008d90e05c65692a6cde5520add9c85655a0adaf15095f846f1106223466684a4f32444874a02ac0ec89903120264105674d6f2b084d4eb8b968f5436c5393406400006100005400005200005080029333485284411128027003866579431184a3b14b92c67a5587a4923c6a5915697e0c4444a298cd112595a625ee1e716004c014989eac586cd29253225f28e2d5ccaa1d6e58a131d14a78000000218b82742122274c681514693ba51ba66030271975907982314ba536458ba8748a63472c89e084444992555a0d0d91a50a2cd0ee405d4119e28605831642e8f3188ee91d170ca26dcb29ea54eea784924905200005080011000000265422236555595c6647b38a9c311240509261727083b69468ac4259ba41413ba858c9602900002840008b899a30b222a94ad33c009004b9995231cc3232dac0ce33dc51209acc140d5baada430148000142000444ccd1e0911555919e6005401d20c9854dae925a56244a9ede9258a0f18ae0568a5e180a40000a100022ac66822288ac4290ca602e008c64519268a2931746eb62d0c4f4b24b134ef4705350c1d2ba10cc9114429888cc23bbd1980a8332299014b8c4901bc3e5cd320d21ae35c565c5229a5cc04aaaa4222444868d76f4ed04e66026014c8e9182b6a24c708b2c395065350d4f1738f38a5352c142caab899a331088a3d4ca915200980392345b1a8ae1b93b4d465aa3dd141cae50c24b5c534b112244428a86e90cccb6e5350688026010a4ecc8e4d34af08f827734433566a94713762b35972c2484e4c494a288866a6a22d6e5754a66ad403300f2c508042788461874336af90cf128af6d1838d734b754c12aaaa89a1a4c91b334cd5b911a00c0041565da0ab2d32924e62518bc345b963c198d3e59bccb0a4222266aad30c4cec3428e885406a00ad0e4f262c26b6998956250f2d27750f374491565512c22555552378222344311b179c82b43346601400a78916951b82a35a45c38467b9726a3cabc1966c7b298a61444448d9d4d2111cdd22d6915ac0640194d0a8605dd9da6e324ed96a091720a728de4aa12ca5890080012920998932128333a770a625b593b47b2646017544521689ac235063073a9b87c5cb186cb6a4881297a3bca6018998e220cce6e80445e558d916a528049d11ca14718420e01ae9a69cacea71564ad31ee694970e78959693212333a5a0b2b7659324468650147887219ca9b02304830349b7565ca4128c6b716a5c3bc9e004444150800150b15d665202d88c6b1ce6aa2d19c457202484dad5acca10a1e409da94cd2e026a7088800012924924923682806429333642411115558b94401357762a5081c1354008abb689a72c46c7532a7b89c2b964b9e1dd9624651489a850cd610048c1c9948e5c6e54c31cac62a592d6a2d0f19205e6da9322821112334322255457a56358283501900654b4711783268bc589ab1c78296ba4a673994ca7869624606490d18e55cee95584a6511dc21c02a558b0c54526de9565ca9218edf2c4d2184ae0f09aa60377736111333a8581992224365401520986a62779b132807bcc64195bac3b4285bca464a879960000019669c72c8884a6d1dc51cd61b220c964d0009c9e51c31e851a55a8c5254c52ae596ac4e60000006138345b21222b9cc3141357648a14a95c00229874707c34516b29183b95b36a365a98298000001c5a20e48c8c4e65a90849195c2144da511c0d72255a66f1d8ae84c690a31906acaa1eee6048c44442ea51109a8daac9556664ccd0805161d8a5d445f2d14c018289b22de90d62ae09f270a1ab278511119b5433707663848ab5ab9015225a244309161c60ac3cba87969ab7547b89b396478900000031e212c88884a668d8c5195ee170da45280088e255acdda8ed31d2604905e9a61e86404918888b14a12b4429d11455db4a199a280a8393239808944b01e5c629525bcb5cb52a6543a42bcd54f0000018b2d558444255576826c8ea1062512297804c4f46f4ea30d268cb388272cb296d1120000002e4355510911655a1898a3ab448b5c9a140106439bb821d8ac930a3659acb2a4d424812accd4f4f5068a222c8d336866026048a648a0ec2c321667234ca512f16e4f51857714e920248488885d10444e2dd1d9d5a4c590e100a8011eacd489d90662f2f26a11d58e0572e71a60d5aeb267000001274111254479b494318a52670ca928153650639142651c27a8b9372b0495a383b8c8920044461d9511c1dd1d261491598058e994c90ac45c25a419324eeb221668adca2ea48ed72406111124262454998454a77743a01600928553311979657b57c2a38b4642ab63ab8c832a79012481c880eae9198c44458d1ea64e69d95404914d0962c85841a562581eb2cca69ced6a6e1f2e19d33278000094893222129904b4143657a85a26913702568956020347ba6943b817614a3b871c8c155564c5910c4dc886e2b118ccda1dc09402e8509254a252cdee31e594d1ab1c5b2e25860aa5e602444365339625111687b3a2225698901400875312941c7362989bc5a437837c6a9b85c765aba9800001e4eaa704cc8e52699444551adcc22119648b00c52a45dc5e97182e592848d0ae156db1a58492488888890659110d56064461e192eccd65c04c02699e09086920d54950dae7286a70de71a1ed96af1d5f2982222224837649411119b65744839013003467512521c784a2b7398a5645397a9c685a98b68a7980888888e6121e8c444692e58cd11005400e15d871884edcd09ca2965ada62eb299e515629d3266049555554e28ccca5184445e60aad8991005001d925c561458e5ad10edeb20a68d9eca2b2b24a2cb1e78222222693444511115a689543401300567a581482173a6b4286397ba89359a76749b89b7901999989155e10c44460cb290d2405940c9e4c852186d602df0c932ae16a525e2ea9e5564a404252226884b6777711115356b943785301400342b9189218657ac723689ac9a5c34b9653aacb85caa0111549dddd2e6aad844460d67250d9ec8e9a004800d0961e944661ab1aa5adf0c8f2d262ea30db10ad626a048c94899698e991ddc4446216664d1eea51804c028c9e258846e1e709c92af15952a18eadb116326d5329026111375a334472335a796bb52226446018008a5972b4135392484ba1675c8c9a75bc86ca4b6799c0c948a960d19dddc4446116cccd1ea5004801149a0ee484695ef1ce6ea1155a72e231a529aae7268 []
private def s1 : State := ⟨[4130,3136,800,1281,225,31],(readVec13 [0xc206082a01480a2050b101810c046013003480a0850228092809204842411204900c60228111088444121210888424142091044,0x484241120489044422111048304142090d006103041810c04490244121090443021410905202881420a084a02481220908320188,0x5402841410a045012805300910]),(selectMasks 0x37cfccc3fffdfe3f0d00 initialPairs)⟩
private def t1 := readTree 3 0x805803 []
private def s0 : State := ⟨[3136,800,1281,225,31],(readVec13 [0xc00d202841410a0450128052809204842411204901480630114088844222091028484222109082828412208904281840a2049022,0x3021808920488242120886042821210885202881420a084a024812209083201880c206082a01480a2050b101820c086023009802,0x1500a105042811404a014c02441210904481224111088444120c10508244111a00c20608]),(selectMasks 0x37cfcdc3fffdfe7f8d00 initialPairs)⟩
private def t0 := readTree 3 0x805803 []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem v0 : Valid 7 0 s0 := by
  have h17 : Valid 7 0 s17 := checked (dict := table) (targets := []) dictProof t17 s17 (by decide +kernel) (knownNil 7 0)
  have h16 : Valid 7 0 s16 := checked (dict := table) (targets := []) dictProof t16 s16 (by decide +kernel) (knownNil 7 0)
  have h15 : Valid 7 0 s15 := checked (dict := table) (targets := [s16]) dictProof t15 s15 (by decide +kernel) (knownCons h16 (knownNil 7 0))
  clear h16
  have h14 : Valid 7 0 s14 := checked (dict := table) (targets := [s15,s17]) dictProof t14 s14 (by decide +kernel) (knownCons h15 (knownCons h17 (knownNil 7 0)))
  clear h15 h17
  have h13 : Valid 7 0 s13 := checked (dict := table) (targets := []) dictProof t13 s13 (by decide +kernel) (knownNil 7 0)
  have h12 : Valid 7 0 s12 := checked (dict := table) (targets := [s13,s14]) dictProof t12 s12 (by decide +kernel) (knownCons h13 (knownCons h14 (knownNil 7 0)))
  clear h13 h14
  have h11 : Valid 7 0 s11 := checked (dict := table) (targets := []) dictProof t11 s11 (by decide +kernel) (knownNil 7 0)
  have h10 : Valid 7 0 s10 := checked (dict := table) (targets := [s11]) dictProof t10 s10 (by decide +kernel) (knownCons h11 (knownNil 7 0))
  clear h11
  have h9 : Valid 7 0 s9 := checked (dict := table) (targets := [s10]) dictProof t9 s9 (by decide +kernel) (knownCons h10 (knownNil 7 0))
  clear h10
  have h8 : Valid 7 0 s8 := checked (dict := table) (targets := [s9]) dictProof t8 s8 (by decide +kernel) (knownCons h9 (knownNil 7 0))
  clear h9
  have h7 : Valid 7 0 s7 := checked (dict := table) (targets := [s8]) dictProof t7 s7 (by decide +kernel) (knownCons h8 (knownNil 7 0))
  clear h8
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
  have h0 : Valid 7 0 s0 := checked (dict := table) (targets := [s1,s12]) dictProof t0 s0 (by decide +kernel) (knownCons h1 (knownCons h12 (knownNil 7 0)))
  clear h1 h12
  exact h0
end SupportCertW13_H222b2

open SupportCertW13_H222b2 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem initialCheck_H222b2 : startOK s0 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro L _ hsize hlin _ hL3 _ _ _ hhas
  exact SupportCertW13_H222b2.solveLeaf _ initialCheck_H222b2 SupportCertW13_H222b2.v0 L hsize hlin hL3 hhas
