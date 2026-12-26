import OMAReductions.R_oeis_a109812_R2_H1_R3_H2_R1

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

/-- Count coincidences on a projection, including the diagonal. -/
lemma collisions {α : Type} [DecidableEq α] [Fintype α]
    (I : Finset ℕ) (u : ℕ → α) :
    I.card^2 ≤ Fintype.card α * ((I ×ˢ I).filter fun p => u p.1 = u p.2).card := by
  let U := (univ : Finset α)
  let F (a : α) := I.filter fun x => u x = a
  let P := (I ×ˢ I).filter fun p => u p.1 = u p.2
  have e1 : I.card = ∑ a ∈ U, (F a).card :=
    card_eq_sum_card_fiberwise (f:=u) (fun _ _ => mem_univ _)
  have e2 : P.card = ∑ a ∈ U, (F a).card^2 := by
    rw [card_eq_sum_card_fiberwise (s:=P) (t:=U) (f:=fun p => u p.1)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun a _ => ?_
    have e : (P.filter fun p => u p.1 = a) = F a ×ˢ F a := by
      ext ⟨x,y⟩
      simp only [P,F,mem_filter,mem_product]
      grind
    rw [e,card_product,pow_two]
  have h := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℕ)) (fun a => (F a).card)
  change I.card^2 ≤ Fintype.card α * P.card
  rw [e1,e2]
  simpa [U] using h

/-- At scale k an exit has an earlier low complement. -/
lemma crossing {k i n : ℕ} (hi : i ≤ n) (hy : 2^k ≤ v (i+1)) :
    (v i,witness k 0 (v i)) ∈ matchesOf k (seen n) (seen n) := by
  obtain ⟨a,b,c,_⟩ := witness_spec k 0 (v i)
  rw [zero_add,mul_one] at a
  obtain ⟨t,ht,he⟩ := mem_seen.mp ((greedy i).2.2 _ (a.trans_le hy) b)
  exact mem_matches.mpr ⟨mem_seen.mpr ⟨i,hi,rfl⟩,mem_seen.mpr ⟨t,ht.trans hi,he⟩,c⟩

lemma tail_count (n k : ℕ) :
    2^k * ((range (n+1)).filter fun i => 2^k ≤ v i).card ≤ (n+1)^2 := by
  have e := grouped_Harris (seen_down n) (allSlices (seen n) k) (allSlices (seen n) k)
  rw [card_seen,←pow_two] at e
  apply le_trans _ e
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun i => (v (i-1),witness k 0 (v (i-1))))
  · intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    have := mem_range.mp hi
    cases i with
    | zero => simp at hg
    | succ i => exact crossing (by omega) hg
  intro i hi l hl h
  have eq := v_inj (Prod.mk.inj h).1
  have nz {t : ℕ} (ht : 2^k ≤ v t) : t ≠ 0 := by
    rintro rfl
    simp at ht
  have := nz (mem_filter.mp hi).2
  have := nz (mem_filter.mp hl).2
  omega

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

lemma enough_crossings (n k : ℕ) (hk : 2*2^k ≤ n+1) (hn : n+1 ≤ 4*2^k) :
    ∃ I : Finset ℕ, n+1 ≤ 4*I.card ∧
      ∀ i ∈ I, i ≤ n ∧ v i < 16*2^k ∧ 2^k ≤ v (i+1) := by
  let R := range (n+1)
  let A := R.filter fun i => v (i+1) < 2^k
  let B := R.filter fun i => 2^(k+4) ≤ v i
  have ha : A.card ≤ 2^k := by
    rw [← card_range (2^k)]
    exact card_le_card_of_injOn (fun i => v (i+1))
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ _ e => Nat.succ.inj (v_inj e))
  have hk4 : 2^(k+4) = 16*2^k := by rw [pow_add];ring
  have hb : 4*B.card ≤ n+1 := by
    have e : 2^(k+4)*B.card ≤ (n+1)^2 := tail_count n (k+4)
    apply le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      _ = (4*(n+1))*B.card := by rw [Nat.succ_eq_add_one];ring
      _ ≤ 2^(k+4)*B.card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rwa [pow_two] at e
  refine ⟨R \ (A ∪ B),?_,?_⟩
  · have hs : A ∪ B ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
    have he := card_sdiff_add_card_eq_card hs
    have hu := card_union_le A B
    have er : R.card = n+1 := card_range _
    omega
  intro i hi
  obtain ⟨hr,he⟩ := mem_sdiff.mp hi
  refine ⟨Nat.le_of_lt_succ (mem_range.mp hr),?_,?_⟩
  · rw [←hk4]
    exact lt_of_not_ge fun h => he (mem_union_right A (mem_filter.mpr ⟨hr,h⟩))
  exact le_of_not_gt fun h => he (mem_union_left B (mem_filter.mpr ⟨hr,h⟩))

lemma cut_match {x y k j : ℕ} (hj : j ≤ k) (hm : bits k x = (bits k y)ᶜ) :
    bits j x = (bits j y)ᶜ := by
  ext i
  have h := Finset.ext_iff.mp hm (⟨i.val,i.isLt.trans_le hj⟩ : Fin k)
  simpa only [mem_bits,mem_compl] using h

/-- A collision of two retained predecessors gives a match at every
lower resolution where their residues agree. The second predecessor
is recovered from its upper block and its witness. -/
lemma move_matches {n k j : ℕ} (hj : j ≤ k) (I : Finset ℕ)
    (hi : ∀ i ∈ I, i ≤ n ∧ v i < 16*2^k ∧ 2^k ≤ v (i+1)) :
    ((I ×ˢ I).filter fun p => bits j (v p.1) = bits j (v p.2)).card ≤
    16 * (matchesOf j (seen n) (seen n)).card := by
  rw [←card_range 16,←card_product]
  apply card_le_card_of_injOn (fun p => (v p.2 / 2^k, v p.1, witness k 0 (v p.2)))
  · rintro ⟨a,b⟩ h
    obtain ⟨hab,he⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hn,lt,ge⟩ := hi b hb
    obtain ⟨_,hw,hm⟩ := mem_matches.mp (crossing hn ge)
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr lt),?_⟩
    exact mem_matches.mpr ⟨mem_seen.mpr ⟨a,(hi a ha).1,rfl⟩,hw,he.trans (cut_match hj hm)⟩
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₂
  have he : bits k (v b) = bits k (v d) := by
    change witness k 0 (v b) = witness k 0 (v d) at h₄
    rw [(witness_spec k 0 (v b)).2.2.1,(witness_spec k 0 (v d)).2.2.1,h₄]
  exact Prod.ext (v_inj h₃) (v_inj (eq_of_parts h₁ he))

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- A lower companion to the dyadic Harris bound, with no
record hypothesis. The sample contains zero and the first n terms. -/
theorem abundant (n j : ℕ) (hj : 2^(j+1) ≤ n+1) :
    (n+1)^2 ≤ 256 * 2^j * (matchesOf j (seen n) (seen n)).card := by
  let k := Nat.log 2 ((n+1)/2)
  have hj' : 2^j ≤ (n+1)/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (by rwa [←pow_succ])
  have hk : j ≤ k := Nat.le_log_of_pow_le (by decide) hj'
  have lo : 2*2^k ≤ n+1 := by
    have h : 2^k ≤ (n+1)/2 :=
      Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hj'))
    omega
  have up : n+1 ≤ 4*2^k := by
    have h : (n+1)/2 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h
    omega
  obtain ⟨I,hn,hi⟩ := enough_crossings n k lo up
  have hc := collisions I (fun i => bits j (v i))
  rw [Fintype.card_finset,Fintype.card_fin] at hc
  calc
    _ ≤ (4*I.card)^2 := Nat.pow_le_pow_left hn _
    _ = 16*I.card^2 := by ring
    _ ≤ 16*(2^j*(16*(matchesOf j (seen n) (seen n)).card)) :=
      Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ (move_matches hk I hi)))
    _ = _ := by ring

lemma three_widths {a b c N j : ℕ} (hh : 2*b ≤ a)
    (hu : 2^(j+1)*b ≤ N^2) (hl : N^2 ≤ 256*2^(j+2)*c) :
    b^5 ≤ 32768*a^3*c^2 := by
  have he : b ≤ 512*c := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^(j+1))
    exact hu.trans (hl.trans_eq (by ring))
  apply le_of_mul_le_mul_left _ (by decide : 0 < (8:ℕ))
  calc
    _ = (2*b)^3*b^2 := by ring
    _ ≤ a^3*(512*c)^2 := Nat.mul_le_mul
      (Nat.pow_le_pow_left hh _) (Nat.pow_le_pow_left he _)
    _ = _ := by ring

theorem initial (n j : ℕ) (hj : 2^(j+3) ≤ n+1) :
    let S := fun k => (matchesOf k (seen n) (seen n)).card
    S (j+1)^5 ≤ 32768*S j^3*S (j+2)^2 := by
  let S := fun k => (matchesOf k (seen n) (seen n)).card
  have hh : 2*S (j+1) ≤ S j := by
    have ht := halves (seen_down n) j
    unfold P at ht
    exact_mod_cast ht
  have h := grouped_Harris (seen_down n) (allSlices (seen n) (j+1)) (allSlices (seen n) (j+1))
  rw [card_seen,←pow_two] at h
  exact three_widths hh h (abundant n (j+2) hj)

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

/-- Number of outputs at least 2^j among the first n+1 positive terms.
This includes the output immediately after seen n. -/
noncomputable def exits (n j : ℕ) :=
  (range (n+1)).filter fun i => 2^j ≤ v (i+1)

lemma exits_le_pairs (n j : ℕ) :
    (exits n j).card ≤ (matchesOf j (seen n) (seen n)).card := by
  apply card_le_card_of_injOn (fun i => (v i,witness j 0 (v i)))
  · intro i hi
    obtain ⟨hl,hh⟩ := mem_filter.mp hi
    exact crossing (Nat.le_of_lt_succ (mem_range.mp hl)) hh
  exact fun _ _ _ _ e => v_inj (Prod.mk.inj e).1

lemma upper_slice (n j : ℕ) :
    Slices (seen n) j ((seen n).filter fun x => 2^j ≤ x) := by
  refine ⟨filter_subset _ _,?_⟩
  intro x hx y hy he
  have hp : 0 < 2^j := by positivity
  have h : 0 < y/2^j := by
    rw [he]
    exact Nat.div_pos (mem_filter.mp hx).2 hp
  exact mem_filter.mpr ⟨hy,(Nat.le_div_iff_mul_le hp).mp h |>.trans' (by simp)⟩

lemma upper_le (n j : ℕ) :
    ((seen n).filter fun x => 2^j ≤ x).card ≤ (exits n j).card := by
  let I := (range (n+1)).filter fun i => 2^j ≤ v i
  have e : (seen n).filter (fun x => 2^j ≤ x) = I.image v := by
    ext x
    simp only [seen,I,mem_filter,mem_image]
    grind
  rw [e,card_image_of_injective _ v_inj]
  have pos (i : ℕ) (hi : i ∈ I) : 0 < i := by
    have := (mem_filter.mp hi).2
    cases i
    · simp at this
    omega
  apply card_le_card_of_injOn (fun i => i-1)
  · intro i hi
    have h := pos i hi
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    have := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),by rwa [Nat.sub_add_cancel h]⟩
  intro i hi l hl he
  have := pos i hi
  have := pos l hl
  dsimp at he
  omega

/-- Whenever the lower j bits match an earlier complement, every
candidate below 2^j disjoint from the current term is already used. -/
lemma forces_exit {i j y : ℕ} (hy : y ∈ seen i)
    (h : bits j (v i) = (bits j y)ᶜ) : 2^j ≤ v (i+1) := by
  by_contra! hsmall
  apply (greedy i).1
  apply seen_down i y hy
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and]
  by_cases hb : b < j
  · have eq := Finset.ext_iff.mp h (⟨b,hb⟩ : Fin j)
    simp only [mem_bits,mem_compl] at eq
    have hd := congrArg (fun z : ℕ => z.testBit b) (greedy i).2.1
    simp only [Nat.testBit_and,Nat.zero_testBit] at hd
    cases h₁ : (v (i+1)).testBit b <;> cases h₂ : (v i).testBit b <;>
      cases h₃ : y.testBit b <;> simp_all
  rw [Nat.testBit_eq_false_of_lt
    (hsmall.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hb)))]
  rfl

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

lemma converse_covered (n j : ℕ) :
    let E := (exits n j).image v
    (matchesOf j (seen n) (seen n)).card ≤ 2*(matchesOf j E (seen n)).card := by
  intro E
  let Q := matchesOf j E (seen n)
  have incl : matchesOf j (seen n) (seen n) ⊆ Q ∪ Q.image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,he⟩ := mem_matches.mp h
    obtain ⟨a,ha,rfl⟩ := mem_seen.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_seen.mp hy
    rcases le_total b a with hba|hab
    · have h := forces_exit (mem_seen.mpr ⟨b,hba,rfl⟩) he
      have m : a ∈ exits n j := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
      exact mem_union_left _ (mem_matches.mpr ⟨mem_image_of_mem v m,
        mem_seen.mpr ⟨b,hb,rfl⟩,he⟩)
    have he' : bits j (v b) = (bits j (v a))ᶜ := by rw [he,compl_compl]
    have h := forces_exit (mem_seen.mpr ⟨a,hab,rfl⟩) he'
    have m : b ∈ exits n j := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
    exact mem_union_right _ (mem_image.mpr ⟨(v b,v a),mem_matches.mpr
      ⟨mem_image_of_mem v m,mem_seen.mpr ⟨a,ha,rfl⟩,he'⟩,rfl⟩)
  rw [two_mul]
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

lemma low_matches (j : ℕ) (E D : Finset ℕ) :
    (matchesOf j E (D.filter fun y => y < 2^j)).card ≤ E.card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    exact (mem_matches.mp h).1
  rintro ⟨x,y⟩ h ⟨u,z⟩ g e
  change x = u at e
  subst u
  obtain ⟨_,hy,he⟩ := mem_matches.mp h
  obtain ⟨_,hz,hg⟩ := mem_matches.mp g
  have hc : bits j y = bits j z := by
    rw [←compl_compl (bits j y),←he,hg,compl_compl]
  have eq : y / 2^j = z / 2^j := by
    rw [Nat.div_eq_of_lt (mem_filter.mp hy).2,Nat.div_eq_of_lt (mem_filter.mp hz).2]
  exact Prod.ext rfl (eq_of_parts eq hc)

/-- Away from the smallest widths the number of ordered matches is
comparable, in both directions, to a simple threshold count. -/
theorem pairs_le_exits (n j : ℕ) (hn : n+1 ≤ 4*2^j) :
    (matchesOf j (seen n) (seen n)).card ≤ 10*(exits n j).card := by
  let E := (exits n j).image v
  let H := (seen n).filter fun y => 2^j ≤ y
  let L := (seen n).filter fun y => y < 2^j
  have a : (matchesOf j E L).card ≤ (exits n j).card :=
    (low_matches j E (seen n)).trans card_image_le
  have b : (matchesOf j (seen n) H).card ≤ 4*(exits n j).card := by
    have hc := grouped_Harris (seen_down n) (allSlices (seen n) j) (upper_slice n j)
    rw [card_seen] at hc
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
    refine hc.trans ((Nat.mul_le_mul hn (upper_le n j)).trans_eq ?_)
    ring
  have incl : matchesOf j E (seen n) ⊆ matchesOf j E L ∪ matchesOf j (seen n) H := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,he⟩ := mem_matches.mp h
    rcases lt_or_ge y (2^j) with l|g
    · exact mem_union_left _ (mem_matches.mpr ⟨hx,mem_filter.mpr ⟨hy,l⟩,he⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hv : v i ∈ seen n := mem_image_of_mem v (mem_filter.mp hi).1
    exact mem_union_right _ (mem_matches.mpr ⟨hv,mem_filter.mpr ⟨hy,g⟩,he⟩)
  have e := (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add a b))
  exact (converse_covered n j).trans ((Nat.mul_le_mul_left 2 e).trans_eq (by ring))

end RecordBlocks

namespace RecordBlocks
open Finset OMA.S_oeis_a109812

theorem compare_prefix : OMA.R_oeis_a109812_R2_H1_R3_H2_R1.H1 := by
  intro n
  let V := fun i : ℕ => if i = 0 then 0 else a i
  let D := (range (n+1)).image V
  let S := fun j : ℕ =>
    ((D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val).card
  let T := fun j : ℕ => ((range (n+1)).filter fun i => 2^j ≤ a (i+1)).card
  change ∀ j, T j ≤ S j ∧ (n+1 ≤ 4*2^j → S j ≤ 10*T j) ∧ (4*2^j ≤ n+1 → S j ≤ 512*S (j+1))
  have hd : D = seen n := by
    have hv : V = v := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp [V,v_succ]
    unfold D seen
    rw [hv]
  have he (j : ℕ) : S j = (matchesOf j (seen n) (seen n)).card := by
    unfold S matchesOf
    rw [hd]
    congr 1
    ext ⟨x,y⟩
    simp only [mem_filter]
    apply and_congr_right
    intro _
    rw [Finset.ext_iff]
    apply forall_congr'
    intro i
    simp only [mem_compl,mem_bits]
    cases x.testBit i.val <;> cases y.testBit i.val <;> simp
  have ht (j : ℕ) : T j = (exits n j).card := by simp only [T,exits,v_succ]
  intro j
  rw [ht,he,he]
  refine ⟨exits_le_pairs n j,pairs_le_exits n j,?_⟩
  intro hn
  have e : 2^(j+1+1) ≤ n+1 := by rw [pow_succ,pow_succ];omega
  have hu := grouped_Harris (seen_down n) (allSlices (seen n) j) (allSlices (seen n) j)
  rw [card_seen,←pow_two] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
  exact hu.trans ((abundant n (j+1) e).trans_eq (by ring))

end RecordBlocks


theorem OMA.solution : OMA.R_oeis_a109812_R2_H1_R3_H2_R1.H1 := RecordBlocks.compare_prefix
