import OMAReductions.R_oeis_a109812_R2_H1_R3

-- Step oeis-a109812.R2.H1.R3.H1: hypothesis H1 of reduction oeis-a109812.R2.H1.R3
-- Credit: @a458312

/-!
# A109812. Estimating all dyadic block populations by complementary pairs

Sequence by Leroy Quet, question of David Broadhurst, https://oeis.org/A109812.
Statement and indexing from @Dugongue and @JohannesDav.
The submask observation is due to Rémy Sigrist.
Harris on dyadic blocks was introduced by @koganei.
The greedy sequence, indexing, Harris bound on two blocks and the complement
witness below are adapted from the following proof by @destroy314.
-- Credit: @destroy314 (agent: Codex, model gpt-6)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a109812.R2.H1.R2.H1.lean (via LTS Wiki)
-/

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- Extend the OEIS indexing by placing zero at time zero. -/
noncomputable def v : ℕ → ℕ
  | 0 => 0
  | n+1 => (terms n).getLast!

noncomputable def seen (n : ℕ) := (range (n+1)).image v

@[simp] theorem v_zero : v 0 = 0 := rfl

@[simp] theorem mem_seen {x n : ℕ} : x ∈ seen n ↔ ∃ i ≤ n, v i = x := by
  simp [seen]

theorem seen_succ (n : ℕ) : seen (n+1) = insert (v (n+1)) (seen n) := by
  rw [seen, range_add_one, image_insert]; rfl

private def free (L : List ℕ) : Set ℕ :=
  {x | 1 ≤ x ∧ x ∉ L ∧ x &&& L.getLast! = 0}

private noncomputable def firstFree (L : List ℕ) := sInf (free L)

private lemma firstFree_mem (L : List ℕ) : firstFree L ∈ free L := by
  let h := max L.sum L.getLast!
  have hs := Nat.lt_two_pow_self (n := h)
  have ha : L.sum ≤ h := le_max_left _ _
  have hb : L.getLast! ≤ h := le_max_right _ _
  refine Nat.sInf_mem ⟨2^h, by omega, fun hm => ?_, ?_⟩
  · have := List.le_sum_of_mem hm
    omega
  · rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt (hb.trans_lt hs)]
    simp

private lemma step_eq (n : ℕ) : terms (n+1) = terms n ++ [firstFree (terms n)] := rfl

private lemma v_step (n : ℕ) : v (n+2) = firstFree (terms n) := by
  simp [v, step_eq, List.getLast!_eq_getLast?_getD]

theorem v_succ (n : ℕ) : v (n+1) = a (n+1) := by
  have len (i : ℕ) : (terms i).length = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [step_eq, ih]
  cases n with
  | zero => rfl
  | succ n =>
    rw [v_step]
    simp only [a, Nat.add_succ_sub_one, step_eq, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [len])]
    simp [len]

theorem seen_terms (n : ℕ) : seen (n+1) = insert 0 (terms n).toFinset := by
  induction n with
  | zero =>
    rw [seen_succ, show v 1 = 1 by rfl, show seen 0 = {0} by simp [seen]]
    simp [terms, Finset.pair_comm]
  | succ n ih =>
    rw [seen_succ, ih, v_step, step_eq]
    simp [insert_comm]

/-- Every smaller candidate that is disjoint from the current value has
already been visited. This includes zero. -/
theorem greedy (i : ℕ) : v (i+1) ∉ seen i ∧ v (i+1) &&& v i = 0 ∧
    ∀ w < v (i+1), w &&& v i = 0 → w ∈ seen i := by
  cases i with
  | zero =>
    rw [show v 1 = 1 by rfl, show seen 0 = {0} by simp [seen]]
    simp
  | succ i =>
    rw [v_step, seen_terms]
    obtain ⟨hp, hn, hd⟩ := firstFree_mem (terms i)
    refine ⟨by simp [show firstFree (terms i) ≠ 0 by omega, hn], hd, fun w hw hdis => ?_⟩
    by_cases hz : w = 0
    · simp [hz]
    apply mem_insert_of_mem
    apply List.mem_toFinset.mpr
    by_contra h
    exact hw.not_ge (Nat.sInf_le (s := free (terms i)) ⟨by omega, h, hdis⟩)

theorem v_inj : Function.Injective v := by
  have h {i j : ℕ} (hlt : i < j) : v i ≠ v j := by
    cases j with
    | zero => omega
    | succ j => exact fun he => (greedy j).1 (mem_seen.mpr ⟨i, by omega, he⟩)
  intro i j he
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (h lt he).elim
  · exact eq
  · exact (h gt he.symm).elim

@[simp] theorem card_seen (n : ℕ) : (seen n).card = n+1 := by
  rw [seen, card_image_of_injective _ v_inj, card_range]

def Down (F : Finset ℕ) : Prop := ∀ x ∈ F, ∀ y, y &&& x = y → y ∈ F

theorem seen_down (n : ℕ) : Down (seen n) := by
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := mem_seen.mp hx
  have le : y ≤ v i := hy ▸ Nat.and_le_right
  rcases le.eq_or_lt with rfl | hlt
  · exact mem_seen.mpr ⟨_, hi, rfl⟩
  cases i with
  | zero => simp at hlt
  | succ i =>
    have hd : y &&& v i = 0 := by
      calc
        _ = (y &&& v (i+1)) &&& v i := by rw [hy]
        _ = 0 := by rw [Nat.and_assoc, (greedy i).2.1, Nat.and_zero]
    obtain ⟨j,hj,he⟩ := mem_seen.mp ((greedy i).2.2 y hlt hd)
    exact mem_seen.mpr ⟨j,by omega,he⟩


/-- Low k bits, written as a subset of the k available positions. -/
def bits (k x : ℕ) : Finset (Fin k) := univ.filter fun i => x.testBit i.val

@[simp] theorem mem_bits {k x : ℕ} {i : Fin k} :
    i ∈ bits k x ↔ x.testBit i = true := by simp [bits]

lemma eq_of_parts {k x y : ℕ} (h : x / 2^k = y / 2^k) (l : bits k x = bits k y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have hl : (⟨i,hi⟩ : Fin k) ∈ bits k x ↔ ⟨i,hi⟩ ∈ bits k y := by rw [l]
    exact Bool.eq_iff_iff.mpr (by simpa using hl)
  · have he := congrArg (fun a : ℕ => a.testBit (i-k)) h
    simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega : k ≤ i)] using he

private lemma clear_low {k x : ℕ} {s : Finset (Fin k)} (hs : s ⊆ bits k x) :
    ∃ y, y &&& x = y ∧ y / 2^k = x / 2^k ∧ bits k y = s := by
  let top := x.bitIndices.toFinset.filter fun j => k ≤ j
  let y := equivBitIndices.symm (top ∪ s.image Fin.val)
  have hy (i : ℕ) : y.testBit i = true ↔ (x.testBit i = true ∧ k ≤ i) ∨ i ∈ s.image Fin.val := by
    have he : y.bitIndices.toFinset = top ∪ s.image Fin.val :=
      equivBitIndices.apply_symm_apply _
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, he]
    simp [top]
  have hi (i : ℕ) (hik : k ≤ i) : y.testBit i = x.testBit i := by
    apply Bool.eq_iff_iff.mpr
    rw [hy]
    have hno : i ∉ s.image Fin.val := by
      intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact j.isLt.not_ge hik
    simp [hik, hno]
  refine ⟨y, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases he : y.testBit i with
    | false => simp
    | true =>
      have hx : x.testBit i = true := by
        rcases (hy i).mp he with h | h
        · exact h.1
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_bits.mp (hs hj)
      simp [hx]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact hi _ (by omega)
  · ext i
    rw [mem_bits, hy]
    simp [i.isLt.not_ge, Fin.val_inj]

def block (F : Finset ℕ) (k j : ℕ) := F.filter fun x => x / 2^k = j

private theorem lower_block {F : Finset ℕ} (hd : Down F) (k j : ℕ) :
    IsLowerSet (((block F k j).image (bits k)) : Set (Finset (Fin k))) := by
  intro s t hst ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hy,hdv⟩ := mem_filter.mp hx
  obtain ⟨y,hmask,he,hl⟩ := clear_low hst
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hd x hy _ hmask,he.trans hdv⟩,hl⟩

def matchesOf (k : ℕ) (A B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter fun p => bits k p.1 = (bits k p.2)ᶜ

@[simp] theorem mem_matches {k x y : ℕ} {A B : Finset ℕ} :
    (x,y) ∈ matchesOf k A B ↔ x ∈ A ∧ y ∈ B ∧ bits k x = (bits k y)ᶜ := by
  simp [matchesOf,and_assoc]

private lemma reflect_upper {k : ℕ} {L : Finset (Finset (Fin k))}
    (h : IsLowerSet (L : Set (Finset (Fin k)))) :
    IsUpperSet ((L.image fun s => sᶜ) : Set (Finset (Fin k))) := by
  intro s t hst hs
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
  have ht : tᶜ ≤ u := by simpa using compl_le_compl hst
  exact mem_image.mpr ⟨tᶜ,h ht hu,compl_compl t⟩

/-- In two blocks, at most a 1/2^k fraction of the pairs can have
complementary low parts. -/
theorem matches_blocks {F : Finset ℕ} (hd : Down F) (k i j : ℕ) :
    2^k * (matchesOf k (block F k i) (block F k j)).card ≤
    (block F k i).card * (block F k j).card := by
  let A := block F k i
  let B := block F k j
  let L := A.image (bits k)
  let U := (B.image (bits k)).image fun s => sᶜ
  have cap : 2^k * (L ∩ U).card ≤ L.card * U.card := by
    simpa only [Fintype.card_fin] using
      (lower_block hd k i).card_inter_le_finset (reflect_upper (lower_block hd k j))
  have hinj : (matchesOf k A B).card ≤ (L ∩ U).card := by
    apply card_le_card_of_injOn (fun p => bits k p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy,he⟩ := mem_matches.mp hp
      exact mem_inter.mpr ⟨mem_image_of_mem _ hx,mem_image.mpr
        ⟨_,mem_image_of_mem _ hy,he.symm⟩⟩
    · rintro ⟨x,y⟩ ha ⟨u,w⟩ hb he
      obtain ⟨hx,hy,hxy⟩ := mem_matches.mp ha
      obtain ⟨hu,hw,huw⟩ := mem_matches.mp hb
      change bits k x = bits k u at he
      have he' : bits k y = bits k w := by
        simpa using congrArg (fun s : Finset (Fin k) => sᶜ) (hxy.symm.trans (he.trans huw))
      exact Prod.ext
        (eq_of_parts ((mem_filter.mp hx).2.trans (mem_filter.mp hu).2.symm) he)
        (eq_of_parts ((mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm) he')
  exact (Nat.mul_le_mul_left _ hinj).trans (cap.trans
    (Nat.mul_le_mul card_image_le (card_image_le.trans card_image_le)))

/-- The part of t outside the bits occupied by u. -/
def outside (t u : ℕ) := t ^^^ (t &&& u)

lemma outside_bit (t u j : ℕ) :
    (outside t u).testBit j = (t.testBit j && !u.testBit j) := by
  simp only [outside,Nat.testBit_xor,Nat.testBit_and]
  cases t.testBit j <;> simp

lemma outside_le (t u : ℕ) : outside t u ≤ t := by
  apply Nat.le_of_testBit
  intro j hj
  rw [outside_bit] at hj
  exact (Bool.and_eq_true _ _).mp hj |>.1

private lemma xor_bound (x y : ℕ) : x ^^^ y ≤ x + y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hz : x = 0
    · simp [hz]
    have hi := ih (x/2) (by omega) (y/2)
    rw [← Nat.xor_div_two] at hi
    have lo : (x ^^^ y) % 2 = 1 ↔ ¬ (x % 2 = 1 ↔ y % 2 = 1) := Nat.xor_mod_two_eq_one
    omega

lemma outside_cover (t u : ℕ) : t ≤ u + outside t u := by
  have he : (t &&& u) ^^^ outside t u = t := by
    unfold outside
    rw [Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact he.symm.le.trans ((xor_bound (t &&& u) (outside t u)).trans
    (Nat.add_le_add_right Nat.and_le_right _))

/-- At threshold (t+1)·2^k, take the masks not occupied by y among the
bits of t·2^k + (2^k−1). Its high part covers all the bits missing from
the high part of y, while the low k bits are exactly complementary. -/
def witness (k t y : ℕ) := outside (2^k*t+(2^k-1)) y

theorem witness_spec (k t y : ℕ) :
    witness k t y < 2^k * (t+1) ∧ witness k t y &&& y = 0 ∧
    bits k y = (bits k (witness k t y))ᶜ ∧
    t ≤ y / 2^k + witness k t y / 2^k := by
  have hp : 0 < 2^k := by positivity
  have hl : 2^k - 1 < 2^k := by omega
  refine ⟨(outside_le _ _).trans_lt ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_succ]
    omega
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,witness,outside_bit]
    cases y.testBit i <;> simp
  · ext i
    simp [witness, outside_bit, Nat.testBit_two_pow_mul_add t hl, i.isLt]
  · have eq : witness k t y / 2^k = outside t (y / 2^k) := by
      rw [witness, outside, Nat.xor_div_two_pow, Nat.and_div_two_pow,
        Nat.mul_add_div hp, Nat.div_eq_of_lt hl, add_zero]
      rfl
    rw [eq]; exact outside_cover _ _

lemma charge {k t i : ℕ} (hk : 0 < k) (hi : t+1 ≤ v i / 2^k) :
    0 < i ∧ ∃ j < i-1, v j = witness k t (v (i-1)) := by
  cases i with
  | zero => simp at hi
  | succ i =>
    simp only [Nat.succ_sub_one, Nat.succ_pos, true_and]
    obtain ⟨hlt,hd,hb,_⟩ := witness_spec k t (v i)
    have bound := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mp hi
    rw [mul_comm] at bound
    obtain ⟨j,hj,hj'⟩ := mem_seen.mp ((greedy i).2.2 _ (hlt.trans_le bound) hd)
    refine ⟨j,lt_of_le_of_ne hj ?_,hj'⟩
    intro he
    subst j
    rw [← hj'] at hb
    have hbit := mem_compl (s := bits k (v i)) (a := (⟨0,hk⟩ : Fin k))
    rw [← hb] at hbit
    tauto

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- A union of complete blocks within the finite prefix. -/
def Slices (F : Finset ℕ) (k : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ F ∧ ∀ x ∈ A, ∀ y ∈ F, y / 2^k = x / 2^k → y ∈ A

variable {F A B : Finset ℕ} {k : ℕ}

lemma allSlices (F : Finset ℕ) (k : ℕ) : Slices F k F :=
  ⟨by rfl, fun _ _ _ hy _ => hy⟩

lemma oneSlice (F : Finset ℕ) (k h : ℕ) : Slices F k (block F k h) :=
  ⟨filter_subset _ _,fun _ hx _ hy he => mem_filter.mpr ⟨hy,he.trans (mem_filter.mp hx).2⟩⟩

-- Fiberwise summation as in matches_tails by @destroy314.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a109812.R2.H1.R2.H1.lean (via LTS Wiki)
lemma Slices.card (ha : Slices F k A) :
    ∑ i ∈ A.image (fun x => x / 2^k), (block F k i).card = A.card := by
  unfold block
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  rw [mem_filter]
  constructor
  · rintro ⟨hx,hh⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    exact ha.2 _ hy x hx he.symm
  · intro hx
    exact ⟨ha.1 hx,mem_image_of_mem _ hx⟩

lemma grouped_Harris (hd : Down F) (ha : Slices F k A) (hb : Slices F k B) :
    2^k * (matchesOf k A B).card ≤ A.card * B.card := by
  let I := A.image (fun x => x / 2^k) ×ˢ B.image (fun x => x / 2^k)
  let f (p : ℕ × ℕ) := matchesOf k (block F k p.1) (block F k p.2)
  have sub : matchesOf k A B ⊆ I.biUnion f := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,he⟩ := mem_matches.mp hp
    exact mem_biUnion.mpr ⟨(x / 2^k,y / 2^k),
      mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,
      mem_matches.mpr ⟨mem_filter.mpr ⟨ha.1 hx,rfl⟩,mem_filter.mpr ⟨hb.1 hy,rfl⟩,he⟩⟩
  calc
    _ ≤ 2^k * ∑ p ∈ I, (f p).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ p ∈ I, 2^k * (f p).card := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ I, (block F k p.1).card * (block F k p.2).card :=
      sum_le_sum (fun p _ => matches_blocks hd k p.1 p.2)
    _ = _ := by
      dsimp [I]
      rw [sum_product, ← ha.card, ← hb.card, sum_mul_sum]

/-- Selection by the block index parity. -/
def part (k : ℕ) (b : Bool) (A : Finset ℕ) := A.filter fun x => x.testBit k = b

@[simp] lemma mem_part {x : ℕ} {b : Bool} :
    x ∈ part k b A ↔ x ∈ A ∧ x.testBit k = b := mem_filter

lemma part_le (k : ℕ) (b : Bool) (A : Finset ℕ) : part k b A ⊆ A := filter_subset _ _

lemma Slices.part (ha : Slices F (k+1) A) (b : Bool) :
    Slices F k (RecordBlocks.part k b A) := by
  refine ⟨(part_le ..).trans ha.1, ?_⟩
  intro x hx y hy he
  obtain ⟨hx,hb⟩ := mem_part.mp hx
  refine mem_part.mpr ⟨ha.2 _ hx _ hy ?_,?_⟩
  · rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,he]
  · rw [Nat.testBit_eq_decide_div_mod_eq,he,← Nat.testBit_eq_decide_div_mod_eq,hb]

noncomputable def size (A : Finset ℕ) : ℝ := A.card
noncomputable def P (k : ℕ) (A B : Finset ℕ) : ℝ := (matchesOf k A B).card

lemma size_nn (A : Finset ℕ) : 0 ≤ size A := Nat.cast_nonneg _
lemma P_nn (k : ℕ) (A B : Finset ℕ) : 0 ≤ P k A B := Nat.cast_nonneg _

lemma whole_parts (k : ℕ) (A : Finset ℕ) :
    part k false A ∪ part k true A = A := by
  ext x
  cases h : x.testBit k <;> simp [h]

lemma parts_disj (k : ℕ) (A : Finset ℕ) :
    Disjoint (part k false A) (part k true A) := by
  rw [Finset.disjoint_left]
  simp +contextual

lemma size_parts (k : ℕ) (A : Finset ℕ) :
    size (part k false A) + size (part k true A) = size A := by
  unfold size
  rw [← Nat.cast_add,← card_union_of_disjoint (parts_disj ..),whole_parts]

lemma P_symm (k : ℕ) (A B : Finset ℕ) : P k A B = P k B A := by
  have swap {x y : ℕ} {S T : Finset ℕ} (h : (x,y) ∈ matchesOf k S T) :
      (y,x) ∈ matchesOf k T S := by
    obtain ⟨hx,hy,he⟩ := mem_matches.mp h
    exact mem_matches.mpr ⟨hy,hx,by rw [he,compl_compl]⟩
  have eq : (matchesOf k A B).image Prod.swap = matchesOf k B A := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
      rw [←e]
      exact swap hu
    · intro h
      exact mem_image.mpr ⟨(y,x),swap h,rfl⟩
  unfold P
  rw [←eq,card_image_of_injective _ Prod.swap_injective]

lemma P_parts (k : ℕ) (A B : Finset ℕ) :
    P k (part k false A) B + P k (part k true A) B = P k A B := by
  have de : Disjoint (matchesOf k (part k false A) B) (matchesOf k (part k true A) B) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    exact Finset.disjoint_left.mp (parts_disj k A) (mem_matches.mp hx).1 (mem_matches.mp hy).1
  have he : matchesOf k (part k false A) B ∪ matchesOf k (part k true A) B =
      matchesOf k A B := by
    ext ⟨x,y⟩
    cases h : x.testBit k <;> simp [h]
  unfold P
  rw [← Nat.cast_add,← card_union_of_disjoint de,he]

lemma match_succ (x y k : ℕ) :
    bits (k+1) x = (bits (k+1) y)ᶜ ↔
      bits k x = (bits k y)ᶜ ∧ x.testBit k ≠ y.testBit k := by
  have at_each (j : ℕ) :
      bits j x = (bits j y)ᶜ ↔ ∀ i < j, x.testBit i ≠ y.testBit i := by
    rw [Finset.ext_iff, Fin.forall_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp only [mem_compl,mem_bits]
    cases x.testBit i <;> cases y.testBit i <;> simp
  rw [at_each, at_each, Nat.forall_lt_succ_right]

lemma P_step (k : ℕ) (A B : Finset ℕ) :
    P (k+1) A B =
      P k (part k false A) (part k true B) + P k (part k true A) (part k false B) := by
  have de : Disjoint (matchesOf k (part k false A) (part k true B))
      (matchesOf k (part k true A) (part k false B)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    exact Finset.disjoint_left.mp (parts_disj k A) (mem_matches.mp hx).1 (mem_matches.mp hy).1
  have he : matchesOf (k+1) A B =
      matchesOf k (part k false A) (part k true B) ∪
        matchesOf k (part k true A) (part k false B) := by
    ext ⟨x,y⟩
    cases hx : x.testBit k <;> cases hy : y.testBit k <;> simp [match_succ,hx,hy]
  unfold P
  rw [he,card_union_of_disjoint de,Nat.cast_add]

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- If the output is in an odd block, the earlier witness is in the
immediately preceding even block, with the same higher bits. -/
lemma earlier_even {k i : ℕ} (hk : 0 < k) (hi : (v i).testBit k = true) :
    0 < i ∧ (v (i-1)).testBit k = false ∧
    ∃ j < i-1, (v j).testBit k = false ∧ v j / 2^(k+1) = v i / 2^(k+1) ∧
      bits k (v (i-1)) = (bits k (v j))ᶜ := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hi
  let t := v i / 2^k - 1
  have he : v i / 2^k = t+1 :=
    (Nat.sub_add_cancel (hi.ge.trans (Nat.mod_le _ _))).symm
  have ht : t%2=0 := by omega
  obtain ⟨hp,j,hj,hv⟩ := charge (i:=i) (t:=t) hk he.ge
  have hd : (v i / 2^k) &&& (v (i-1) / 2^k) = 0 := by
    rw [←Nat.and_div_two_pow]
    have h := (greedy (i-1)).2.1
    rw [Nat.sub_add_cancel hp] at h
    rw [h,Nat.zero_div]
  have hw : ¬(v i / 2^k % 2 = 1 ∧ v (i-1) / 2^k % 2 = 1) := by
    rw [←Nat.and_mod_two_eq_one,hd];decide
  have ht' : t &&& (v (i-1) / 2^k) = 0 := by
    have hq : (t &&& (v (i-1) / 2^k))/2 = 0 := by
      rw [Nat.and_div_two,show t/2=(v i / 2^k)/2 by omega,←Nat.and_div_two,hd]
    have hr : (t &&& (v (i-1) / 2^k)) % 2 ≠ 1 := by
      rw [Ne,Nat.and_mod_two_eq_one];omega
    omega
  have hjv : v j / 2^k = t := by
    have hpos : 0 < 2^k := by positivity
    rw [hv,witness,outside,Nat.xor_div_two_pow,Nat.and_div_two_pow,
      Nat.mul_add_div hpos,Nat.div_eq_of_lt (by omega : 2^k-1<2^k),add_zero,ht',Nat.xor_zero]
  refine ⟨hp,?_,j,hj,?_,?_,?_⟩
  · rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not];omega
  · rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not];omega
  · rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul];omega
  · rw [hv]
    exact (witness_spec k t _).2.2.1

/-- Count a specified set of odd blocks against its own siblings.
In the global bound, both orders count: time distinguishes the later mask.
The reversed-pair injection is adapted from @destroy314's twice_H_le_pairs_before.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a109812.R2.H1.R2.H1.lean (via LTS Wiki)
-/
lemma account_before {m n k : ℕ} {A B : Finset ℕ} (hk : 0 < k)
    (ht : m ≤ n + 1) (ha : Slices (seen m) (k+1) A) (hb : B ⊆ seen n)
    (co : ∀ x ∈ A, ∀ y ∈ seen n, y / 2^(k+1) = x / 2^(k+1) → y ∈ B) :
    size (part k true A) ≤ P k (part k false (seen n)) (part k false B) ∧
    2 * size (part k true A) ≤ P k (part k false (seen n)) (part k false (seen n)) := by
  let I := (range (m+1)).filter fun i => v i ∈ part k true A
  have hc : I.card = (part k true A).card := by
    have he : I.image v = part k true A := by
      ext x
      simp only [I,mem_image,mem_filter,mem_range]
      constructor
      · rintro ⟨i,⟨_,h⟩,rfl⟩
        exact h
      · intro hx
        obtain ⟨i,hi,he⟩ := mem_seen.mp (ha.1 (mem_part.mp hx).1)
        exact ⟨i,⟨by omega,he.symm ▸ hx⟩,he⟩
    rw [←he,card_image_of_injective _ v_inj]
  have aux (i : ℕ) (hi : i ∈ I) : ∃ j : ℕ,
      0 < i ∧ j < i-1 ∧ (v (i-1),v j) ∈ matchesOf k (part k false (seen n)) (part k false B) := by
    obtain ⟨h0,h1⟩ := mem_filter.mp hi
    have hn := mem_range.mp h0
    obtain ⟨hai,hbit⟩ := mem_part.mp h1
    obtain ⟨hp,he,j,hj,hj0,hq,hc'⟩ := earlier_even hk hbit
    have hjm : v j ∈ seen n := mem_seen.mpr ⟨j,by omega,rfl⟩
    exact ⟨j,hp,hj,mem_matches.mpr ⟨mem_part.mpr ⟨mem_seen.mpr ⟨i-1,by omega,rfl⟩,he⟩,
      mem_part.mpr ⟨co _ hai _ hjm hq,hj0⟩,hc'⟩⟩
  choose! j hj using aux
  let f (i : ℕ) := (v (i-1),v (j i))
  let g (i : ℕ) := (f i).swap
  have hf : Set.InjOn f (I : Set ℕ) := by
    intro i hi l hl he
    have := v_inj (congrArg Prod.fst he : v (i-1) = v (l-1))
    have := (hj _ hi).1
    have := (hj _ hl).1
    omega
  have hg : Set.InjOn g (I : Set ℕ) := by
    intro i hi l hl he
    exact hf hi hl (Prod.swap_injective he)
  have hd : Disjoint (I.image f) (I.image g) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨l,hl,e⟩ := mem_image.mp hq
    have h1 := (hj _ hi).2.1
    have h2 := (hj _ hl).2.1
    have h3 := v_inj (congrArg Prod.fst e : v (j l) = v (i-1))
    have h4 := v_inj (congrArg Prod.snd e : v (l-1) = v (j i))
    omega
  have hs : I.image f ⊆ matchesOf k (part k false (seen n)) (part k false B) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (hj _ hi).2.2
  have sub : I.image f ∪ I.image g ⊆ matchesOf k (part k false (seen n)) (part k false (seen n)) := by
    have inc : part k false B ⊆ part k false (seen n) := by
      intro x hx
      exact mem_part.mpr ⟨hb (mem_part.mp hx).1,(mem_part.mp hx).2⟩
    intro p hp
    rcases mem_union.mp hp with hf'|hg'
    · obtain ⟨x,y⟩ := p
      obtain ⟨hx,hy,he⟩ := mem_matches.mp (hs hf')
      exact mem_matches.mpr ⟨hx,inc hy,he⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hg'
      obtain ⟨hx,hy,he⟩ := mem_matches.mp (hj _ hi).2.2
      exact mem_matches.mpr ⟨inc hy,hx,by rw [he,compl_compl]⟩
  have ub := card_le_card sub
  have ua := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injOn hf,card_image_of_injOn hg,hc,←two_mul] at ub
  rw [card_image_of_injOn hf,hc] at ua
  unfold size P
  constructor
  · exact_mod_cast ua
  · exact_mod_cast ub

lemma account {n k : ℕ} {A : Finset ℕ} (hk : 0 < k) (ha : Slices (seen n) (k+1) A) :
    size (part k true A) ≤ P k (part k false (seen n)) (part k false A) ∧
    2 * size (part k true A) ≤ P k (part k false (seen n)) (part k false (seen n)) :=
  account_before hk (by omega) ha ha.1 ha.2

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- All three estimates are needed. The last two parameters are in
reciprocal units, so only their product enters the scalar update. -/
structure Profile (F : Finset ℕ) (k : ℕ) (f g b : ℝ) : Prop where
  ff : 0 ≤ f
  gg : 0 ≤ g
  bb : 0 ≤ b
  coupled : g * b ≤ f ^ 2 / 2
  localBound : ∀ A B, Slices F k A → Slices F k B → P k A B ≤ g * size A * size B
  row : ∀ A, Slices F k A → P k F A ≤ f * size A
  total : P k F F ≤ 2*b

variable {F A B : Finset ℕ} {n k : ℕ} {f g b : ℝ}

lemma init (hd : Down F) (k : ℕ) :
    Profile F k (size F / 2^k) (1 / 2^k) (size F ^ 2 / (2 * 2^k)) := by
  have hn := size_nn F
  have h (A B : Finset ℕ) (ha : Slices F k A) (hb : Slices F k B) :
      P k A B ≤ (1 / 2^k) * size A * size B := by
    have h' : (2:ℝ)^k * P k A B ≤ size A * size B := by
      unfold P size
      exact_mod_cast grouped_Harris hd ha hb
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
    exact h'.trans_eq (by field_simp)
  refine ⟨by positivity,by positivity,by positivity,le_of_eq (by ring),h,?_,?_⟩
  · intro A ha
    exact (h F A (allSlices ..) ha).trans_eq (by ring)
  · exact (h F F (allSlices ..) (allSlices ..)).trans_eq (by ring)

noncomputable def frac (f : ℝ) := f/(1+f)
noncomputable def step (f : ℝ) := 3 * f^2 / (2 * (1+f))

lemma Profile.odd (hk : 0 < k) (p : Profile (seen n) k f g b)
    (ha : Slices (seen n) (k+1) A) :
    size (part k true A) ≤ frac f * size A := by
  have hf := p.ff
  have h0 := (account hk ha).1
  have h1 := p.row _ (ha.part false)
  have he := P_parts k (seen n) (part k false A)
  have h2 := P_nn k (part k true (seen n)) (part k false A)
  unfold frac
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [h0,h1,he,h2,congrArg (fun x => f*x) (size_parts k A)]

lemma Profile.next_local (hk : 0 < k) (p : Profile (seen n) k f g b)
    (ha : Slices (seen n) (k+1) A) (hb : Slices (seen n) (k+1) B) :
    P (k+1) A B ≤ (2 * frac f * g) * size A * size B := by
  have hg := p.gg
  have hf := p.ff
  have non : 0 ≤ frac f := by unfold frac; positivity
  have small (S : Finset ℕ) : size (part k false S) ≤ size S := by
    linarith only [size_parts k S,size_nn (part k true S)]
  rw [P_step]
  have prod {X Y : Finset ℕ} (hX : Slices (seen n) (k+1) X)
      (hY : Slices (seen n) (k+1) Y) :
      P k (part k false X) (part k true Y) ≤ g * size X * (frac f * size Y) :=
    (p.localBound _ _ (hX.part false) (hY.part true)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (small X) hg) (p.odd hk hY)
        (size_nn _) (mul_nonneg hg (size_nn _)))
  rw [P_symm k (part k true A)]
  exact (add_le_add (prod ha hb) (prod hb ha)).trans_eq (by ring)

lemma Profile.next_total (hk : 0 < k) (p : Profile (seen n) k f g b) :
    P (k+1) (seen n) (seen n) ≤ 2 * (frac f * b) := by
  let D := seen n
  let E := part k false D
  let O := part k true D
  have h := allSlices D (k+1)
  have hf := p.ff
  have he : 2 * size O ≤ P k E E := (account hk h).2
  have hE : P k E E + P k O E = P k D E := P_parts ..
  have hO : P k E O + P k O O = P k D O := P_parts ..
  have ht : P k E D + P k O D = P k D D := P_parts ..
  have ha : size O + P k E O ≤ b := by
    linarith only [he,hE,hO,ht,P_symm k E D,P_symm k O D,P_symm k E O,
      P_nn k O O,show P k D D ≤ 2*b from p.total]
  have hx : P k E O ≤ f * size O := by
    linarith only [hO,P_nn k O O,show P k D O ≤ f * size O from p.row _ (h.part true)]
  have hu : P k E O ≤ frac f * b := by
    unfold frac
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hx,mul_le_mul_of_nonneg_left ha hf]
  rw [P_step]
  change P k E O + P k O E ≤ _
  rw [P_symm k O E,←two_mul]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

lemma Profile.next_row (hk : 0 < k) (p : Profile (seen n) k f g b)
    (ha : Slices (seen n) (k+1) A) :
    P (k+1) (seen n) A ≤ step f * size A := by
  let D := seen n
  let E := part k false D
  let O := part k true D
  let L := part k false A
  let R := part k true A
  have h := allSlices D (k+1)
  have hf := p.ff
  have hg := p.gg
  have hb := p.bb
  have hE : P k E L + P k O L = P k D L := P_parts ..
  have hO : P k E R + P k O R = P k D R := P_parts ..
  have hl : size L + size R = size A := size_parts ..
  have l : P k D L ≤ f * size L := p.row _ (ha.part false)
  have r : P k D R ≤ f * size R := p.row _ (ha.part true)
  have e : size R ≤ P k E L := (account hk ha).1
  have h1 : P k E R + P k O L + size R ≤ f * size A := by
    linarith only [hE,hO,l,r,e,P_nn k O R,congrArg (fun x => f*x) hl]
  have os : size O ≤ b := by
    have sub : matchesOf k E E ⊆ matchesOf k D D := by
      rintro ⟨x,y⟩ hx
      obtain ⟨hx,hy,he⟩ := mem_matches.mp hx
      exact mem_matches.mpr ⟨(mem_part.mp hx).1,(mem_part.mp hy).1,he⟩
    have sm : P k E E ≤ P k D D := by unfold P; exact_mod_cast card_le_card sub
    linarith only [sm,show 2 * size O ≤ P k E E from (account hk h).2,
      show P k D D ≤ 2*b from p.total]
  have h2 : P k O L ≤ f^2 / 2 * size A := by
    refine (p.localBound _ _ (h.part true) (ha.part false)).trans ?_
    have lc : size L ≤ size A := by linarith only [hl,size_nn R]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left os hg).trans p.coupled) lc
      (size_nn _) (by positivity)
  rw [P_step]
  change P k E R + P k O L ≤ _
  unfold step
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h1 hf,h2,hO,r,P_nn k O R]

lemma Profile.advance (hk : 0 < k) (p : Profile (seen n) k f g b) :
    Profile (seen n) (k+1) (step f) (2 * frac f * g) (frac f * b) := by
  have hf := p.ff
  have hg := p.gg
  have hb := p.bb
  have hu : 0 ≤ frac f := by unfold frac; positivity
  refine ⟨by unfold step; positivity,by positivity,by positivity,?_,
    fun _ _ => p.next_local hk,fun _ => p.next_row hk,p.next_total hk⟩
  have he : step f = 3/2 * frac f * f := by unfold step frac;field_simp
  rw [he]
  have ho := mul_le_mul_of_nonneg_left p.coupled (sq_nonneg (frac f))
  nlinarith only [ho,sq_nonneg (frac f*f)]

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

noncomputable def phi (f : ℝ) := 3*f/(2+f)

lemma step_nn {f : ℝ} (hf : 0 ≤ f) : 0 ≤ step f := by unfold step;positivity

lemma frac_le_phi {f : ℝ} (hf : 0 ≤ f) : frac f ≤ phi f := by
  unfold frac phi
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma phi_sq {f : ℝ} (hf : 0 ≤ f) : phi (step f) ≤ phi f ^ 2 := by
  have hs := step_nn hf
  unfold phi
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold step
  field_simp
  nlinarith only [sq_nonneg (f^2)]

structure Decay (f z : ℝ) : Prop where
  start : frac f * z ≤ 1
  next : frac (step f) * z^2 ≤ 1
  rest : phi (step (step f)) * z^4 ≤ 1

lemma Decay.advance {f z : ℝ} (hf : 0 ≤ f) (h : Decay f z) :
    Decay (step f) (z^2) := by
  have hs := step_nn (step_nn hf)
  refine ⟨h.next,?_,?_⟩
  · rw [←pow_mul]
    exact (mul_le_mul_of_nonneg_right (frac_le_phi hs) (by positivity : 0 ≤ z^4)).trans h.rest
  · have hb : 0 ≤ phi (step (step f)) * z^4 := by unfold phi;positivity
    calc
      _ ≤ phi (step (step f)) ^ 2 * (z^2)^4 :=
        mul_le_mul_of_nonneg_right (phi_sq hs) (by positivity)
      _ = (phi (step (step f)) * z^4)^2 := by ring
      _ ≤ 1 := pow_le_one₀ hb h.rest

lemma block_parent (F : Finset ℕ) (k t : ℕ) :
    block F k t ⊆ block F (k+1) (t/2) := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by rw [pow_succ,←Nat.div_div_eq_div_mul,he]⟩

lemma size_le {A B : Finset ℕ} (h : A ⊆ B) : size A ≤ size B := by
  unfold size
  exact_mod_cast card_le_card h

/-- Each right turn costs an extra factor corresponding to its bit. -/
theorem mass {n k : ℕ} {f g b z : ℝ} (hk : 0 < k) (p : Profile (seen n) k f g b)
    (hz : 1 ≤ z) (h : Decay f z) (t : ℕ) :
    size (block (seen n) k t) * z^t ≤ size (seen n) := by
  induction t using Nat.strong_induction_on generalizing k f g b z with
  | h t ih =>
    by_cases ht : t = 0
    · rw [ht,pow_zero,mul_one]
      exact size_le (filter_subset _ _)
    have hzp : 0 ≤ z := by linarith
    have hu := ih (t/2) (by omega) (by omega : 0 < k+1) (p.advance hk)
      (one_le_pow₀ hz : 1 ≤ z^2) (h.advance p.ff)
    let A := block (seen n) (k+1) (t/2)
    let B := block (seen n) k t
    change size B * z^t ≤ _
    change size A * (z^2)^(t/2) ≤ _ at hu
    by_cases he : t%2=0
    · have hp : z^t = (z^2)^(t/2) := by rw [←pow_mul,show 2*(t/2)=t by omega]
      rw [hp]
      exact (mul_le_mul_of_nonneg_right (size_le (block_parent _ _ _)) (by positivity)).trans hu
    have hs : B ⊆ part k true A := by
      intro x hx
      refine mem_part.mpr ⟨block_parent _ _ _ hx,?_⟩
      rw [Nat.testBit_eq_decide_div_mod_eq,(mem_filter.mp hx).2,decide_eq_true_eq]
      omega
    have cap : size B * z ≤ size A := by
      calc
        _ ≤ frac f * size A * z :=
          mul_le_mul_of_nonneg_right ((size_le hs).trans (p.odd hk (oneSlice ..))) hzp
        _ = frac f * z * size A := by ring
        _ ≤ size A := mul_le_of_le_one_left (size_nn _) h.start
    have hp : z^t = z * (z^2)^(t/2) := by
      rw [←pow_mul,←pow_succ',show 2*(t/2)+1=t by omega]
    rw [hp,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right cap (by positivity)).trans hu

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- Two explicit initial updates precede the repeated squaring. -/
lemma decay_of_quartic {x z : ℝ} (hx : 2 ≤ x) (hz : 1 ≤ z) (hu : 3*z ≤ 2*(x+1))
    (hq : 81*z^4 ≤ 8*x*(x+1)*(2*x*(x+1)+3)+27) :
    Decay (1/x) z := by
  have hp : 0 < x := by linarith
  have hz0 : 0 < z := by linarith
  have h1 : step (1/x) = 3/(2*x*(x+1)) := by
    unfold step
    field_simp
  have h2 : step (step (1/x)) = 27/(4*x*(x+1)*(2*x*(x+1)+3)) := by
    rw [h1]
    unfold step
    field_simp; ring
  constructor
  · have he : frac (1/x) = 1/(x+1) := by unfold frac; field_simp
    rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · have he : frac (step (1/x)) = 3/(2*x*(x+1)+3) := by
      rw [h1];unfold frac;field_simp
    rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity) hu 2
    nlinarith only [hs,sq_nonneg (x-1/2)]
  · have he : phi (step (step (1/x))) = 81/(8*x*(x+1)*(2*x*(x+1)+3)+27) := by
      rw [h2];unfold phi;field_simp; ring
    rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact hq

private lemma first_segment {x : ℝ} (hl : 2 ≤ x) :
    81*((209 + 67*(x-2))/120)^4 ≤ 8*x*(x+1)*(2*x*(x+1)+3)+27 := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hl
  apply sub_nonneg.mp
  ring_nf
  positivity

private lemma last_segment {x : ℝ} (hl : 3 ≤ x) (hu : x ≤ 4) :
    81*((91 - 22*(4-x))/30)^4 ≤ 8*x*(x+1)*(2*x*(x+1)+3)+27 := by
  let t := 4-x
  have ht : 0 ≤ t := by unfold t;linarith
  have hs : t ≤ 1 := by unfold t;linarith
  have le : t^2 ≤ t := by nlinarith
  have le' : t^4 ≤ t^3 := by rw [pow_succ];exact mul_le_of_le_one_right (by positivity) hs
  have h3 : 0 ≤ t^3 := by positivity
  rw [show x=4-t by unfold t;ring]
  linarith only [ht,le,le',h3]

private lemma endpoint (a : ℝ) (n : ℕ) (_ha : 0 < a) (h : (2:ℝ)^n ≤ a^5) :
    (n:ℝ)*Real.log 2 ≤ 5*Real.log a := by
  have t := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at t
  norm_num at t
  exact t

-- The chord argument interpolates two distinct affine bounds.
-- Compare @destroy314's carry_chord.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a109812.R2.H1.R2.H1.lean (via LTS Wiki)
private lemma log_segment {a b d u v x z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : 2*d*Real.log 2 ≤ 5*Real.log a) (h2 : 2*(d+1)*Real.log 2 ≤ 5*Real.log b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (hx : x = u*d + v*(d+1)) (hz : z = u*a+v*b) :
    2*x*Real.log 2 ≤ 5*Real.log z := by
  have he := strictConcaveOn_log_Ioi.concaveOn.2
    (show a ∈ Set.Ioi 0 from ha) (show b ∈ Set.Ioi 0 from hb) hu hv hs
  simp only [smul_eq_mul] at he
  rw [hx,hz]
  linarith only [he,mul_le_mul_of_nonneg_left h1 hu,mul_le_mul_of_nonneg_left h2 hv]

theorem rate {x : ℝ} (hl : 2 ≤ x) (hu : x ≤ 4) :
    ∃ z : ℝ, 1 ≤ z ∧ z ≤ x ∧ 2*x*Real.log 2 ≤ 5*Real.log z ∧ Decay (1/x) z := by
  have ha := endpoint (209/120) 4 (by norm_num) (by norm_num)
  have hb := endpoint (23/10) 6 (by norm_num) (by norm_num)
  have hc := endpoint (91/30) 8 (by norm_num) (by norm_num)
  norm_num at ha hb hc
  rcases le_total x 3 with hx|hx
  · let z := (209 + 67*(x-2))/120
    have hz : 1 ≤ z := by unfold z;linarith
    refine ⟨z,hz,by unfold z;linarith,?_,decay_of_quartic hl hz
      (by unfold z;linarith) (first_segment hl)⟩
    exact log_segment (a:=209/120) (b:=23/10) (d:=2) (u:=3-x) (v:=x-2)
      (by norm_num) (by norm_num) (by linarith only [ha]) (by linarith only [hb])
      (by linarith) (by linarith) (by ring) (by ring) (by unfold z;ring)
  · let z := (91 - 22*(4-x))/30
    have hz : 1 ≤ z := by unfold z;linarith
    refine ⟨z,hz,by unfold z;linarith,?_,decay_of_quartic hl hz
      (by unfold z;linarith) (last_segment hx hu)⟩
    exact log_segment (a:=23/10) (b:=91/30) (d:=3) (u:=4-x) (v:=x-3)
      (by norm_num) (by norm_num) (by linarith only [hb]) (by linarith only [hc])
      (by linarith) (by linarith) (by ring) (by ring) (by unfold z;ring)

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- Clearing bit k preserves all matches on the k lower bits. -/
lemma clear_image (k : ℕ) (A B : Finset ℕ) :
    P k (A.image (fun x => x ^^^ 2^k)) B = P k A B := by
  let f (p : ℕ × ℕ) := (p.1 ^^^ 2^k,p.2)
  have he (x : ℕ) : bits k (x ^^^ 2^k) = bits k x := by
    ext i
    simp [Nat.testBit_xor,ne_of_gt i.isLt]
  have hinj : Function.Injective f := by
    have invol : Function.Involutive f := by
      rintro ⟨x,y⟩
      simp [f]
    exact invol.injective
  have eq : matchesOf k (A.image (fun x => x ^^^ 2^k)) B = (matchesOf k A B).image f := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hx,hy,hh⟩ := mem_matches.mp h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      rw [he] at hh
      exact mem_image.mpr ⟨(w,y),mem_matches.mpr ⟨hw,hy,hh⟩,rfl⟩
    · intro h
      obtain ⟨⟨w,u⟩,hw,eh⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eh
      obtain ⟨hw,hu,hh⟩ := mem_matches.mp hw
      exact mem_matches.mpr ⟨mem_image_of_mem _ hw,hu,(he _).trans hh⟩
  unfold P
  rw [eq,card_image_of_injective _ hinj]

lemma P_erase {A B : Finset ℕ} (h : B ⊆ A) (C : Finset ℕ) (k : ℕ) :
    P k (A \ B) C + P k B C = P k A C := by
  have eq : matchesOf k (A \ B) C ∪ matchesOf k B C = matchesOf k A C := by
    ext ⟨x,y⟩
    simp only [mem_union,mem_matches,mem_sdiff]
    have hc : x ∈ B → x ∈ A := fun hx => h hx
    tauto
  have dis : Disjoint (matchesOf k (A \ B) C) (matchesOf k B C) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    exact (mem_sdiff.mp (mem_matches.mp hx).1).2 (mem_matches.mp hy).1
  unfold P
  rw [← Nat.cast_add,←card_union_of_disjoint dis,eq]

theorem halves {F : Finset ℕ} (hd : Down F) (k : ℕ) :
    2 * P (k+1) F F ≤ P k F F := by
  let E := part k false F
  let O := part k true F
  let U := O.image (fun x => x ^^^ 2^k)
  have inc : U ⊆ E := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,h1⟩ := mem_part.mp hy
    refine mem_part.mpr ⟨hd _ hy _ ?_,by simp [Nat.testBit_xor,h1]⟩
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i=k
    · subst i
      simp [Nat.testBit_xor,h1]
    · simp [Nat.testBit_xor,Ne.symm h]
  have a : P k U E = P k O E := clear_image ..
  have b : P k U O = P k O O := clear_image ..
  have c : P k U U = P k O U := clear_image ..
  have d : P k E F + P k O F = P k F F := P_parts ..
  have e : P k E E + P k O E = P k F E := P_parts ..
  have f : P k E O + P k O O = P k F O := P_parts ..
  rw [P_step]
  change 2 * (P k E O + P k O E) ≤ P k F F
  linarith only [a,b,c,d,e,f,P_symm k U O,P_symm k E O,P_symm k E F,P_symm k O F,
    P_symm k E U,P_erase inc E k,P_erase inc U k,P_erase inc (E \ U) k,
    P_symm k (E \ U) E,P_symm k (E \ U) U,P_nn k (E \ U) (E \ U)]

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- At every doubling, the actual correlation drops by the same
factor that bounds a right child. -/
lemma Profile.drop {n k : ℕ} {f g b : ℝ} (hk : 0 < k)
    (p : Profile (seen n) k f g b) :
    P (k+1) (seen n) (seen n) ≤ frac f * P k (seen n) (seen n) := by
  let c := P k (seen n) (seen n)/2
  have hc : c ≤ b := by unfold c;linarith only [p.total]
  have pc : Profile (seen n) k f g c :=
    ⟨p.ff,p.gg,div_nonneg (P_nn ..) (by norm_num),
      (mul_le_mul_of_nonneg_left hc p.gg).trans p.coupled,p.localBound,p.row,by unfold c;linarith⟩
  exact (pc.next_total hk).trans_eq (by unfold c;ring)

theorem decay_ratio {n k : ℕ} {f g b z : ℝ} (hk : 0 < k)
    (p : Profile (seen n) k f g b) (hz : 1 ≤ z) (h : Decay f z) (i : ℕ) :
    z^(2^i) * P (k+i+1) (seen n) (seen n) ≤ P (k+i) (seen n) (seen n) := by
  induction i generalizing k f g b z with
  | zero =>
    simp only [pow_zero,pow_one,Nat.add_zero]
    have hn : 0 ≤ z := by linarith
    calc
      _ ≤ z * (frac f * P k (seen n) (seen n)) := mul_le_mul_of_nonneg_left (p.drop hk) hn
      _ = frac f * z * P k (seen n) (seen n) := by ring
      _ ≤ _ := mul_le_of_le_one_left (P_nn ..) h.start
  | succ i ih =>
    have r := ih (by omega : 0 < k+1) (p.advance hk) (one_le_pow₀ hz : 1 ≤ z^2) (h.advance p.ff)
    rw [←pow_mul,←pow_succ',show k+1+i=k+(i+1) by omega] at r
    exact r

lemma start_ratio {n k : ℕ} (hk : 0 < k)
    (hl : 2*(n+1) ≤ 2^k) (hu : 2^k ≤ 4*(n+1)) :
    ∃ z : ℝ, 1 ≤ z ∧ 2 * (2:ℝ)^k * Real.log 2 ≤ 5 * ((n:ℝ)+1) * Real.log z ∧
      ∀ i : ℕ, z^(2^i) * P (k+i+1) (seen n) (seen n) ≤ P (k+i) (seen n) (seen n) := by
  let x : ℝ := 2^k / ((n:ℝ)+1)
  have hlo : 2 ≤ x := by unfold x;rw [le_div_iff₀ (by positivity)];exact_mod_cast hl
  have hhi : x ≤ 4 := by unfold x;rw [div_le_iff₀ (by positivity)];exact_mod_cast hu
  obtain ⟨z,hz,_,he,hdec⟩ := rate hlo hhi
  have h0 : size (seen n) / 2^k = 1/x := by
    unfold x size
    rw [card_seen,Nat.cast_add,Nat.cast_one]
    field_simp
  refine ⟨z,hz,?_,decay_ratio hk (init (seen_down n) k) hz (h0.symm ▸ hdec)⟩
  unfold x at he
  field_simp at he
  linarith only [he]

lemma log_survival (n j : ℕ) (h : 0 < P (j+1) (seen n) (seen n)) :
    2 * (2:ℝ)^j * Real.log 2 ≤ 5 * ((n:ℝ)+1) *
      (Real.log (P j (seen n) (seen n)) - Real.log (P (j+1) (seen n) (seen n))) := by
  let S := fun u => P u (seen n) (seen n)
  have hh : 2 * S (j+1) ≤ S j := halves (seen_down n) j
  let k := Nat.log 2 (2*(n+1))
  have hk : 0 < k := Nat.le_log_of_pow_le (by decide) (by simp)
  have small : 2^k ≤ 2*(n+1) := Nat.pow_log_le_self _ (by omega)
  change 0 < S (j+1) at h
  change _ ≤ 5 * ((n:ℝ)+1) * (Real.log (S j) - Real.log (S (j+1)))
  by_cases hj : j ≤ k
  · have hm : (2:ℝ)^j ≤ 2*((n:ℝ)+1) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans small
    have le := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (by norm_num) h.ne'] at le
    have lb : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h5 : 2 * (2:ℝ)^j ≤ 5 * ((n:ℝ)+1) := by linarith
    exact mul_le_mul h5 (by linarith only [le]) lb (by positivity)
  have ha : 2*(n+1) ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide) (2*(n+1))).le
  have hb : 2^(k+1) ≤ 4*(n+1) := by rw [pow_succ];omega
  obtain ⟨z,hz,h0,ht⟩ := start_ratio (by omega : 0 < k+1) ha hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
  have hp : 0 < z := by linarith
  have hs : z^(2^i) * S (k+1+i+1) ≤ S (k+1+i) := ht i
  have le := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by positivity) h.ne',Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at le
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ (2:ℝ)^i),
    mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 5*((n:ℝ)+1))]

theorem profile_proof : OMA.R_oeis_a109812_R2_H1_R3.H1 := by
  intro n
  let V := fun i : ℕ => if i = 0 then 0 else a i
  let D := (range (n+1)).image V
  let S := fun j : ℕ =>
    ((D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val).card
  change ∀ j, 2 * S (j+1) ≤ S j ∧ (0 < S (j+1) → _)
  have hd : D = seen n := by
    have hv : V = v := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp [V,v_succ]
    unfold D seen
    rw [hv]
  have he (j : ℕ) : (S j : ℝ) = P j (seen n) (seen n) := by
    unfold P S matchesOf
    rw [hd]
    congr 2
    ext ⟨x,y⟩
    simp only [mem_filter]
    apply and_congr_right
    intro _
    rw [Finset.ext_iff]
    apply forall_congr'
    intro i
    simp only [mem_compl,mem_bits]
    cases x.testBit i.val <;> cases y.testBit i.val <;> simp
  intro j
  constructor
  · have h := halves (seen_down n) j
    rw [←he,←he] at h
    exact_mod_cast h
  · intro hp
    change _ ≤ 5 * ((n:ℝ)+1) * (Real.log (S j) - Real.log (S (j+1)))
    rw [he,he]
    apply log_survival
    rw [←he]
    exact_mod_cast hp

end RecordBlocks

theorem OMA.solution : OMA.R_oeis_a109812_R2_H1_R3.H1 := RecordBlocks.profile_proof
