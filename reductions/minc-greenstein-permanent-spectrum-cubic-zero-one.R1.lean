import OMAStatements.S_minc_greenstein_permanent_spectrum_cubic_zero_one
import Mathlib

-- Credit: @Ethant35
/-!
# A checked lower inclusion and two exclusion problems

All 335 claimed values are attained, without either hypothesis.
The proof below checks one word for each value, with three column
indices per row, and derives the permanent from a single coefficient.

H1 asks only for upper inclusions for orders 3 through 10. The lists
at orders 9 and 10 agree with McKone, OEIS A185179, accompanying file
a185179_1.txt. All smaller lists were also checked experimentally.
A disconnected graph on 13+13 vertices splits off a block of size
3 to 6, so only products of complementary smaller orders are needed.

H2 asks about the remaining connected representatives. Its cut
condition rules out closed balanced subsets on 3 to 6 rows. Each
representative must maximize the binary word under independent row
and column permutations, and under swapping the two parts. Its
numerical test involves one digit of a product, not a sum over 13!
permutations. The two exclusions remain to be proved.
-/

namespace OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1
open OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one
open Finset
open scoped Classical

def H1 : Prop :=
  let values := fun n : ℕ =>
    if n = 3 then [6] else
    if n = 4 then [9] else
    if n = 5 then [12,13] else
    if n = 6 then [17,18,20,36] else
    if n = 7 then [24,25,26,27,30,31,32,54] else
    if n = 8 then [33,34,35,36,37,38,39,40,41,42,44,45,48,49,52,72,78,81] else
    if n = 9 then [42,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62,63,64,66,68,70,72,78,84,102,108,117,120,216] else
    ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,92,93,94,96,97,98,100,101,102,104,105,106,108,110,112,114,117,125,126,136,144,150,153,156,162,169,180,186,192,324] : List ℕ)
  ∀ n : ℕ, 3 ≤ n → n ≤ 10 → ∀ A : Fin n → Fin n → ℕ,
    (∀ i j, A i j ≤ 1) → (∀ i, ∑ j,A i j = 3) → (∀ j, ∑ i,A i j = 3) →
    (∑ σ : Equiv.Perm (Fin n), ∏ i,A i (σ i)) ∈ values n

def H2 : Prop :=
  let word := fun A : Fin 13 → Fin 13 → ℕ =>
    ∑ i, ∑ j,A i j * 2^(13*i.val+j.val)
  ∀ A : Fin 13 → Fin 13 → ℕ,
    (∀ i j, A i j ≤ 1) → (∀ i, ∑ j,A i j = 3) → (∀ j, ∑ i,A i j = 3) →
    (∀ s t : Finset (Fin 13), 3 ≤ s.card → s.card ≤ 6 → s.card = t.card →
       ∃ i ∈ s, ∃ j ∉ t, A i j = 1) →
    (∀ ρ τ : Equiv.Perm (Fin 13),
       word (fun i j => A (ρ i) (τ j)) ≤ word A ∧
       word (fun i j => A (ρ j) (τ i)) ≤ word A) →
    (((((∏ i, ∑ j, A i j * (2^21)^(2^j.val)) >>> (21*8191)) % (2^21) : ℕ) : ℤ) ∈ spectrum13)

/-- Thirteen powers of two add to the thirteen-bit all-ones word
only by using each exponent exactly once. Merge any repetition first:
the resulting expression would use too few summands. -/
lemma no_carry {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (small : s.card ≤ 13) (eq : (∑ i ∈ s, 2^(f i)) = 8191) :
    s.card = 13 ∧ Set.InjOn f s := by
  by_cases hi : Set.InjOn f s
  · have bounded : s.image f ⊆ range 13 := by
      intro j hj
      obtain ⟨i,mem,rfl⟩ := mem_image.mp hj
      have le : 2^(f i) ≤ ∑ u ∈ s,2^(f u) := single_le_sum (f:=fun u => (2 : ℕ)^(f u)) (fun _ _ => Nat.zero_le _) mem
      rw [eq] at le
      exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (show 2^(f i) < 2^13 by omega))
    have full : s.image f = range 13 := by
      by_contra h
      obtain ⟨j,hj,out⟩ := (ssubset_iff_of_subset bounded).mp (lt_of_le_of_ne bounded h)
      have sub : s.image f ⊆ (range 13).erase j := by
        intro u hu
        exact mem_erase.mpr ⟨fun e => out (e ▸ hu),bounded hu⟩
      have le := sum_le_sum_of_subset (f:=fun u : ℕ => 2^u) sub
      rw [sum_image hi,eq] at le
      have e := sum_erase_add (range 13) (fun u => 2^u) hj
      rw [show (∑ u ∈ range 13, 2^u) = 8191 by decide] at e
      have : 0 < 2^j := by positivity
      omega
    have size := congrArg Finset.card full
    rw [card_image_of_injOn hi,card_range] at size
    exact ⟨size,hi⟩
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨i,hi,j,hj,same,ne⟩ := hi
  let g := Function.update f i (f i + 1)
  have mem : i ∈ s.erase j := mem_erase.mpr ⟨ne,hi⟩
  have dec := card_erase_add_one (show j ∈ s from hj)
  have smaller : (∑ u ∈ s.erase j, 2^(g u)) = 8191 := by
    have e₁ := sum_erase_add s (fun u => 2^(f u)) (show j ∈ s from hj)
    have e₂ := sum_erase_add (s.erase j) (fun u => 2^(f u)) mem
    have e₃ := sum_erase_add (s.erase j) (fun u => 2^(g u)) mem
    have rest : (∑ u ∈ (s.erase j).erase i, 2^(g u)) =
        ∑ u ∈ (s.erase j).erase i, 2^(f u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [show g u = f u from Function.update_of_ne (mem_erase.mp hu).1 _ _]
    rw [rest,show g i = f i + 1 by simp [g],pow_succ] at e₃
    rw [← same] at e₁
    omega
  have impossible := (no_carry (s.erase j) g (by omega) smaller).1
  omega
termination_by s.card
decreasing_by omega

/-- Read one coefficient after radix substitution. The total
coefficient mass, not the number of formal monomials, bounds carries. -/
lemma digit_of_sum {α : Type} (s : Finset α) (w f : α → ℕ) (b k : ℕ)
    (mass : (∑ x ∈ s,w x) < b) :
    ((∑ x ∈ s, w x * b^(f x)) / b^(k+1)) % b =
      ∑ x ∈ s.filter (fun x => f x = k+1),w x := by
  have bp : 0 < b := by omega
  let low := s.filter fun x => f x < k+1
  let mid := s.filter fun x => f x = k+1
  let high := s.filter fun x => k+1 < f x
  let g := fun x => w x*b^(f x)
  have split : (∑ x ∈ s, g x) =
      (∑ x ∈ low, g x) + (∑ x ∈ mid, g x) + ∑ x ∈ high, g x := by
    unfold low mid high
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> omega
  have left : (∑ x ∈ low, g x) < b^(k+1) := by
    calc
      _ ≤ ∑ x ∈ low,w x*b^k := sum_le_sum (fun x hx =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (Nat.le_of_lt_succ (mem_filter.mp hx).2)))
      _ = (∑ x ∈ low, w x)*b^k := (sum_mul _ _ _).symm
      _ < b*b^k := Nat.mul_lt_mul_of_pos_right
        (lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) mass) (by positivity)
      _ = _ := (pow_succ' b k).symm
  have middle : (∑ x ∈ mid, g x) = (∑ x ∈ mid,w x)*b^(k+1) := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by dsimp [g];rw [(mem_filter.mp hx).2]
  have bound : (∑ x ∈ mid,w x) < b :=
    lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) mass
  have right : b^(k+1+1) ∣ ∑ x ∈ high, g x := by
    refine dvd_sum fun x hx => ?_
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow b (mem_filter.mp hx).2) _
  obtain ⟨t,he⟩ := right
  have highEq : (∑ x ∈ high, g x) = t*b*b^(k+1) := by rw [he,pow_succ];ring
  change ((∑ x ∈ s,g x) / b^(k+1)) % b = ∑ x ∈ mid,w x
  rw [split,middle,highEq, Nat.add_mul_div_right _ _ (by positivity),
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt left,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bound]

/-- The coefficient is indexed precisely by the permutations. -/
lemma coefficient (w : (Fin 13 → Fin 13) → ℕ) :
    (∑ f ∈ univ.filter (fun f : Fin 13 → Fin 13 => (∑ i, 2^(f i).val) = 8191), w f)
      = ∑ σ : Equiv.Perm (Fin 13), w σ := by
  symm
  refine sum_bij (fun σ _ => (σ : Fin 13 → Fin 13)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Equiv.sum_comp σ (fun j : Fin 13 => (2 : ℕ)^j.val),
      Fin.sum_univ_eq_sum_range (fun j => (2 : ℕ)^j)]
    decide
  · intro σ _ τ _ eq
    exact Equiv.ext fun i => congrFun eq i
  · intro f hf
    have eq := (mem_filter.mp hf).2
    have hj := (no_carry univ (fun i => (f i).val) (by simp) eq).2
    have inj : Function.Injective f :=
      fun {a b} h => hj (mem_univ a) (mem_univ b) (congrArg Fin.val h)
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩
    exact ⟨Equiv.ofBijective f bij,mem_univ _,rfl⟩

/-- Kronecker substitution at radix 2^21 suffices since 3^13 < 2^21.
A row contributes three one-digit monomials. Extract only digit 8191.
No subset table or external oracle is used in the kernel calculation. -/
lemma read_permanent (A : Fin 13 → Fin 13 → ℕ)
    (row : ∀ i, (∑ j,A i j) = 3) :
    ((∏ i, ∑ j, A i j * (2^21)^(2^j.val)) >>> (21*8191)) % (2^21) =
      ∑ σ : Equiv.Perm (Fin 13), ∏ i,A i (σ i) := by
  let b : ℕ := 2^21
  let w := fun f : Fin 13 → Fin 13 => ∏ i,A i (f i)
  let score := fun f : Fin 13 → Fin 13 => ∑ i,(2:ℕ)^(f i).val
  have mass : (∑ f, w f) < b := by
    have total := Fintype.prod_sum (fun i j : Fin 13 => A i j)
    rw [show (∑ f,w f) = _ from total.symm]
    simp only [row,prod_const,card_univ,Fintype.card_fin]
    decide
  have pack : (∏ i, ∑ j, A i j*b^(2^j.val)) =
      ∑ f : Fin 13 → Fin 13, w f*b^(score f) := by
    rw [Fintype.prod_sum (fun i j : Fin 13 => A i j*b^(2^j.val))]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  have shift (u r : ℕ) : u >>> (21*r) = u / b^r := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rw [shift]
  change ((∏ i, ∑ j, A i j*b^(2^j.val)) / b^8191) % b = ∑ σ : Equiv.Perm (Fin 13),w σ
  have move (u v r : ℕ) (e : u = v) : u / b^r % b = v / b^r % b := by rw [e]
  refine (move _ _ (8190+1) pack).trans ?_
  refine (digit_of_sum univ w score b 8190 mass).trans ?_
  exact coefficient w
/- A kernel computation for the products 3+10, 4+9, 5+8, 6+7.
The tested lists are explicit, so this computation requires no search
over matrices or permutations. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma factor_values (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 6) :
  let values := fun n : ℕ =>
    if n = 3 then [6] else
    if n = 4 then [9] else
    if n = 5 then [12,13] else
    if n = 6 then [17,18,20,36] else
    if n = 7 then [24,25,26,27,30,31,32,54] else
    if n = 8 then [33,34,35,36,37,38,39,40,41,42,44,45,48,49,52,72,78,81] else
    if n = 9 then [42,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62,63,64,66,68,70,72,78,84,102,108,117,120,216] else
    ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,92,93,94,96,97,98,100,101,102,104,105,106,108,110,112,114,117,125,126,136,144,150,153,156,162,169,180,186,192,324] : List ℕ)
  ∀ x ∈ values n, ∀ y ∈ values (13-n), ((x*y : ℕ) : ℤ) ∈ spectrum13 := by
  intro values x hx y hy
  let wanted : List ℤ := ((List.range' 153 184).map (fun u : ℕ => (u : ℤ)) ++
      [338, 339, 340, 342, 343, 344, 345, 346, 348, 349, 350, 351,
       352, 354, 355, 356, 357, 358, 360, 362, 363, 364, 366, 367,
       368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 380, 381,
       382, 384, 386, 387, 388, 390, 391, 392, 396, 398, 399, 400,
       402, 403, 404, 405, 406, 408, 411, 414, 415, 416, 418, 420,
       423, 424, 425, 426, 429, 430, 432, 434, 438, 440, 441, 442,
       444, 447, 450, 452, 455, 456, 459, 460, 462, 464, 466, 468,
       472, 474, 477, 480, 481, 482, 486, 492, 494, 495, 498, 500,
       504, 507, 510, 513, 516, 520, 522, 523, 527, 528, 531, 533,
       534, 540, 544, 546, 552, 558, 564, 567, 572, 576, 582, 585,
       588, 594, 600, 606, 612, 620, 624, 630, 636, 637, 640, 648,
       660, 672, 676, 684, 702, 750, 756, 816, 864, 900, 918, 936,
       972, 1014, 1053, 1080, 1116, 1152, 1944])
  have table : (List.range' 3 4).all (fun j => (values j).all
      (fun u => (values (13-j)).all fun v => wanted.contains ((u*v : ℕ) : ℤ))) = true := by
    unfold values wanted
    decide +kernel
  have mem : n ∈ List.range' 3 4 := by
    rw [List.mem_range']
    exact ⟨n-3,by omega,by omega⟩
  have good := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table n mem) x hx) y hy
  have hit := List.contains_iff_mem.mp good
  unfold wanted at hit
  rw [List.mem_append] at hit
  rw [spectrum13,Set.mem_union]
  rcases hit with interval | extra
  · left
    rw [List.mem_map] at interval
    obtain ⟨u,hu,eq⟩ := interval
    rw [List.mem_range'] at hu
    obtain ⟨i,hi,he⟩ := hu
    rw [Set.mem_Icc]
    omega
  · right
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,List.mem_cons,List.not_mem_nil,
        or_false] using extra

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/reductions/Green26.green_26.variants.open.R1.H2.R1.lean#L28-L33 (via LTS Wiki)
-- Use separate row and column equivalences in the row-indexed convention.
lemma relabel {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : α → α → ℕ) (ρ τ : β ≃ α) :
    (∑ σ : Equiv.Perm β, ∏ i, A (ρ i) (τ (σ i))) =
      ∑ σ : Equiv.Perm α, ∏ i, A i (σ i) := by
  refine Fintype.sum_equiv (Equiv.equivCongr ρ τ) _ _ fun σ => ?_
  refine Fintype.prod_equiv ρ _ _ fun i => ?_
  change A (ρ i) (τ (σ i)) = A (ρ i) (τ (σ (ρ.symm (ρ i))))
  rw [Equiv.symm_apply_apply]

lemma turn {α : Type} [Fintype α] [DecidableEq α] (A : α → α → ℕ) :
    (∑ σ : Equiv.Perm α, ∏ i, A (σ i) i) = ∑ σ : Equiv.Perm α, ∏ i, A i (σ i) := by
  simpa only [Matrix.permanent,Matrix.transpose_apply,Matrix.of_apply] using
    (Matrix.permanent_transpose (Matrix.of A)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/proofs/wp-dittert-conjecture.lean#L3282-L3297 (via LTS Wiki)
-- The permutation embedding used for the block inequality yields equality
-- here: every permutation outside its range has a zero factor.
lemma block_product {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : (α ⊕ β) → (α ⊕ β) → ℕ)
    (cut : ∀ i j, A (.inl i) (.inr j) = 0) :
    (∑ σ : Equiv.Perm (α ⊕ β), ∏ i,A i (σ i)) =
      (∑ σ : Equiv.Perm α, ∏ i,A (.inl i) (.inl (σ i))) *
      ∑ τ : Equiv.Perm β, ∏ j,A (.inr j) (.inr (τ j)) := by
  symm
  rw [sum_mul_sum]
  let w := fun p : Equiv.Perm α × Equiv.Perm β =>
    (∏ i,A (.inl i) (.inl (p.1 i))) * ∏ j,A (.inr j) (.inr (p.2 j))
  rw [show (∑ σ : Equiv.Perm α, ∑ τ : Equiv.Perm β, w (σ,τ)) = ∑ p,w p from
    (Fintype.sum_prod_type w).symm]
  refine Fintype.sum_of_injective (Equiv.Perm.sumCongrHom α β)
    Equiv.Perm.sumCongrHom_injective _ _ ?_ ?_
  · intro σ outside
    by_contra nz
    apply outside
    apply Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    rintro _ ⟨i,rfl⟩
    cases h : σ (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      apply False.elim
      apply nz
      exact prod_eq_zero (mem_univ (.inl i)) (by rw [h,cut])
  · intro p
    rw [Fintype.prod_sum_type]
    rfl

lemma split_indices {n : ℕ} (s : Finset (Fin 13)) (size : s.card = n) :
    ∃ e : (Fin n ⊕ Fin (13-n)) ≃ Fin 13,
      (∀ i, e (.inl i) ∈ s) ∧ ∀ j, e (.inr j) ∉ s := by
  let P := fun i => i ∈ s
  have ok : Fintype.card {i // P i} = n := by
    change Fintype.card ↥s = n
    rw [Fintype.card_coe,size]
  have rest : Fintype.card {i // ¬P i} = 13-n := by
    rw [Fintype.card_subtype_compl,ok,Fintype.card_fin]
  let a := (Fintype.equivFinOfCardEq ok).symm
  let b := (Fintype.equivFinOfCardEq rest).symm
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl P),
    fun i => (a i).property,fun j => (b j).property⟩

/-- In a regular square matrix, no edges in the upper-right rectangle
force no edges in the lower-left rectangle. The two diagonal blocks
inherit the line sums. -/
lemma inherit_lines {α β : Type} [Fintype α] [Fintype β]
    (A : (α ⊕ β) → (α ⊕ β) → ℕ)
    (row : ∀ i, ∑ j,A i j = 3)
    (col : ∀ j, ∑ i,A i j = 3)
    (cut : ∀ i j, A (.inl i) (.inr j) = 0) :
    (∀ i, ∑ j,A (.inl i) (.inl j) = 3) ∧ (∀ j, ∑ i,A (.inl i) (.inl j) = 3) ∧
    (∀ i, ∑ j,A (.inr i) (.inr j) = 3) ∧ (∀ j, ∑ i,A (.inr i) (.inr j) = 3) := by
  have left (i : α) : ∑ j,A (.inl i) (.inl j) = 3 := by
    simpa only [Fintype.sum_sum_type,cut,sum_const_zero,add_zero] using row (.inl i)
  have right (j : β) : ∑ i,A (.inr i) (.inr j) = 3 := by
    simpa only [Fintype.sum_sum_type,cut,sum_const_zero,zero_add] using col (.inr j)
  have total : (∑ j : α, ∑ i : β,A (.inr i) (.inl j)) = 0 := by
    have eq : (∑ j : α, ∑ i : α ⊕ β,A i (.inl j)) = ∑ _j : α, (3:ℕ) :=
      sum_congr rfl fun j _ => col (.inl j)
    simp only [Fintype.sum_sum_type] at eq
    rw [sum_add_distrib,sum_comm (s:=univ) (t:=univ) (f:=fun j i : α =>
        A (.inl i) (.inl j))] at eq
    simp only [left] at eq
    omega
  have zero (j : α) : ∑ i : β,A (.inr i) (.inl j) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp total j (mem_univ _)
  have empty (i : β) (j : α) : A (.inr i) (.inl j) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (zero j) i (mem_univ _)
  refine ⟨left,?_,?_,right⟩
  · intro j
    simpa only [Fintype.sum_sum_type,zero,add_zero] using col (.inl j)
  · intro i
    simpa only [Fintype.sum_sum_type,empty,sum_const_zero,zero_add] using row (.inr i)

lemma split_exclusion (small : H1) (A : Fin 13 → Fin 13 → ℕ)
    (bit : ∀ i j, A i j ≤ 1) (row : ∀ i, ∑ j,A i j = 3)
    (col : ∀ j, ∑ i,A i j = 3) (s t : Finset (Fin 13))
    (lo : 3 ≤ s.card) (hi : s.card ≤ 6) (size : s.card = t.card)
    (zero : ∀ i ∈ s, ∀ j ∉ t,A i j ≠ 1) :
    ((∑ σ : Equiv.Perm (Fin 13),∏ i,A i (σ i) : ℕ) : ℤ) ∈ spectrum13 := by
  let n := s.card
  obtain ⟨ρ,rs,_⟩ := split_indices (n:=n) s rfl
  obtain ⟨τ,_,tc⟩ := split_indices (n:=n) t size.symm
  let M := fun i j => A (ρ i) (τ j)
  have rows (i) : ∑ j,M i j = 3 := (Equiv.sum_comp τ (A (ρ i))).trans (row _)
  have cols (j) : ∑ i,M i j = 3 :=
    (Equiv.sum_comp ρ (fun k => A k (τ j))).trans (col _)
  have cut (i : Fin n) (j : Fin (13-n)) : M (.inl i) (.inr j) = 0 := by
    have z := zero _ (rs i) _ (tc j)
    have v := bit (ρ (.inl i)) (τ (.inr j))
    dsimp only [M]
    omega
  obtain ⟨r₁,c₁,r₂,c₂⟩ := inherit_lines M rows cols cut
  have low := small n lo (by dsimp [n];omega) (fun i j => M (.inl i) (.inl j))
    (fun i j => bit _ _) r₁ c₁
  have high := small (13-n) (by dsimp [n];omega) (by dsimp [n];omega)
    (fun i j => M (.inr i) (.inr j)) (fun i j => bit _ _) r₂ c₂
  have eq := (relabel A ρ τ).symm.trans (block_product M cut)
  rw [eq]
  exact factor_values n lo hi _ low _ high

/-- Select one representative simultaneously maximal with respect
to relabeling and transposition. Choosing it in a finite set of
binary matrices avoids a choice of a canonical-labeling algorithm. -/
lemma canonical (A : Fin 13 → Fin 13 → ℕ)
    (bit : ∀ i j,A i j ≤ 1) (row : ∀ i, ∑ j,A i j = 3)
    (col : ∀ j, ∑ i,A i j = 3) :
    let word := fun B : Fin 13 → Fin 13 → ℕ =>
      ∑ i, ∑ j,B i j * 2^(13*i.val+j.val)
    ∃ B : Fin 13 → Fin 13 → ℕ,
      (∀ i j, B i j ≤ 1) ∧ (∀ i, ∑ j,B i j = 3) ∧ (∀ j, ∑ i,B i j = 3) ∧
      (∑ σ : Equiv.Perm (Fin 13),∏ i,B i (σ i)) = (∑ σ : Equiv.Perm (Fin 13),∏ i,A i (σ i)) ∧
      ∀ ρ τ : Equiv.Perm (Fin 13),
        word (fun i j => B (ρ i) (τ j)) ≤ word B ∧
        word (fun i j => B (ρ j) (τ i)) ≤ word B := by
  intro word
  obtain ⟨cube,contains⟩ : ∃ S : Finset (Fin 13 → Fin 13 → ℕ),
      ∀ B, B ∈ S ↔ ∀ i j, B i j ≤ 1 := by
    let unpack := fun M : Fin 13 → Fin 13 → Fin 2 => fun i j => (M i j).val
    refine ⟨univ.image unpack,?_⟩
    intro B
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨M,rfl⟩ i j
      exact Nat.le_of_lt_succ (M i j).isLt
    intro b
    let B' : Fin 13 → Fin 13 → Fin 2 := fun i j => ⟨B i j, Nat.lt_succ_of_le (b i j)⟩
    refine ⟨B',?_⟩
    rfl
  let per := fun B : Fin 13 → Fin 13 → ℕ => ∑ σ : Equiv.Perm (Fin 13),∏ i,B i (σ i)
  let pool := cube.filter fun B => (∀ i, ∑ j,B i j = 3) ∧ (∀ j, ∑ i,B i j = 3) ∧ per B = per A
  have put (B : Fin 13 → Fin 13 → ℕ) (b : ∀ i j,B i j ≤ 1)
      (r : ∀ i, ∑ j,B i j = 3) (c : ∀ j, ∑ i,B i j = 3) (p : per B = per A) :
      B ∈ pool := by
    exact mem_filter.mpr ⟨(contains B).mpr b,r,c,p⟩
  obtain ⟨B,hB,best⟩ := pool.exists_max_image word ⟨A,put A bit row col rfl⟩
  obtain ⟨binary,rb,cb,eq⟩ := mem_filter.mp hB
  have bits := (contains B).mp binary
  refine ⟨B,bits,rb,cb,eq,?_⟩
  intro ρ τ
  let M := fun i j => B (ρ i) (τ j)
  have r (i) : ∑ j,M i j = 3 := (Equiv.sum_comp τ (B (ρ i))).trans (rb _)
  have c (j) : ∑ i,M i j = 3 := (Equiv.sum_comp ρ (fun v => B v (τ j))).trans (cb _)
  have same : per M = per A := (relabel B ρ τ).trans eq
  exact ⟨best M (put M (fun i j => bits _ _) r c same),
    best _ (put (fun i j => M j i) (fun i j => bits _ _) c r ((turn M).trans same))⟩

lemma upper (small : H1) (connected : H2) : P13 ⊆ spectrum13 := by
  rintro v ⟨A,binary,row,col,eq⟩
  let M := fun i j => (A i j).toNat
  have cast (i j) : (M i j : ℤ) = A i j := by
    dsimp [M]
    rcases binary i j with h | h <;> simp [h]
  have bits (i j) : M i j ≤ 1 := by
    have := binary i j
    dsimp [M]
    omega
  have rows (i) : ∑ j,M i j = 3 := by
    have h : ((∑ j,M i j : ℕ) : ℤ) = 3 := by simp only [Nat.cast_sum,cast,row]
    exact_mod_cast h
  have cols (j) : ∑ i,M i j = 3 := by
    have h : ((∑ i,M i j : ℕ) : ℤ) = 3 := by simp only [Nat.cast_sum,cast,col]
    exact_mod_cast h
  obtain ⟨B,b,r,c,hp,maximal⟩ := canonical M bits rows cols
  have value : v = ((∑ σ : Equiv.Perm (Fin 13), ∏ i,B i (σ i) : ℕ) : ℤ) := by
    rw [hp,eq]
    simp only [Nat.cast_sum,Nat.cast_prod,cast]
  rw [value]
  by_cases dense : ∀ s t : Finset (Fin 13), 3 ≤ s.card → s.card ≤ 6 → s.card = t.card →
      ∃ i ∈ s, ∃ j ∉ t, B i j = 1
  · rw [← read_permanent B r]
    exact connected B b r c dense maximal
  push Not at dense
  obtain ⟨s,t,lo,hi,size,cut⟩ := dense
  exact split_exclusion small B b r c s t lo hi size cut

lemma fold_rows (g : ℕ → ℕ) (r : ℕ) :
    (List.range r).foldl (fun p i =>
      (p <<< (21*2^(g (3*i)))) +
      (p <<< (21*2^(g (3*i+1)))) +
      (p <<< (21*2^(g (3*i+2))))) (1 : ℕ) =
      ∏ i ∈ range r, ((2^21)^(2^(g (3*i))) + (2^21)^(2^(g (3*i+1))) +
        (2^21)^(2^(g (3*i+2)))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ,List.foldl_append,ih,prod_range_succ]
    simp only [List.foldl_cons,List.foldl_nil,Nat.shiftLeft_eq,pow_mul,mul_add]

lemma one_term (t : ℕ) (ht : t < 13) (w : Fin 13 → ℕ) :
    (∑ j : Fin 13,(if j.val = t then 1 else 0)*w j) = w ⟨t,ht⟩ := by
  have eq (j : Fin 13) : j.val = t ↔ j = ⟨t,ht⟩ := by rw [Fin.ext_iff]
  simp only [eq,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]

lemma three_terms (a b c : ℕ) (ha : a < b) (hb : b < c) (hc : c < 13)
    (w : Fin 13 → ℕ) :
    (∑ j : Fin 13, ((if j.val = a then 1 else 0) + (if j.val = b then 1 else 0) +
      (if j.val = c then 1 else 0))*w j) =
      w ⟨a,by omega⟩ + w ⟨b,by omega⟩ + w ⟨c,hc⟩ := by
  simp only [add_mul,sum_add_distrib,one_term a (by omega),one_term b (by omega),one_term c hc]

lemma column_total (e : ℕ → ℕ) :
    (∑ i : Fin 13, e i.val) = ((List.range 13).map e).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := List.sum_toFinset e (List.nodup_range (n:=13))
  simpa only [List.toFinset_range] using h

/-- One certificate entry consists of a permanent and a 39-nibble word.
Reading the nibbles from the right gives three column indices per row. -/
lemma check_witness (v A : ℕ) :
    let g := fun i : ℕ => (A >>> (4*i)) % 16
    let elem := fun i j : ℕ =>
      (if j = g (3*i) then 1 else 0) + (if j = g (3*i+1) then 1 else 0) +
      (if j = g (3*i+2) then 1 else 0)
    let rowOk := (List.range 13).all fun i =>
      decide (g (3*i) < g (3*i+1) ∧ g (3*i+1) < g (3*i+2) ∧ g (3*i+2) < 13)
    let colOk := (List.range 13).all fun j =>
      ((List.range 13).map (fun i => elem i j)).sum == 3
    let value := (List.range 13).foldl (fun p i =>
      (p <<< (21*2^(g (3*i)))) +
      (p <<< (21*2^(g (3*i+1)))) +
      (p <<< (21*2^(g (3*i+2))))) (1 : ℕ)
    (rowOk && colOk && ((value >>> (21*8191)) % (2^21) == v)) = true →
      (v : ℤ) ∈ P13 := by
  intro g elem rowOk colOk value valid
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  obtain ⟨⟨hr,hc⟩,hv⟩ := valid
  have hrow (i : Fin 13) : g (3*i.val) < g (3*i.val+1) ∧
      g (3*i.val+1) < g (3*i.val+2) ∧ g (3*i.val+2) < 13 :=
    of_decide_eq_true (List.all_eq_true.mp hr i.val (List.mem_range.mpr i.isLt))
  let M := fun i j : Fin 13 => elem i.val j.val
  have bin (i j : Fin 13) : M i j = 0 ∨ M i j = 1 := by
    have := hrow i
    dsimp [M,elem]
    split_ifs <;> omega
  have weights (i : Fin 13) (w : Fin 13 → ℕ) :
      (∑ j, M i j*w j) = w ⟨g (3*i.val),by have := hrow i;omega⟩ +
        w ⟨g (3*i.val+1),by have := hrow i;omega⟩ +
        w ⟨g (3*i.val+2),(hrow i).2.2⟩ :=
    three_terms _ _ _ (hrow i).1 (hrow i).2.1 (hrow i).2.2 w
  have rows (i : Fin 13) : ∑ j, M i j = 3 := by
    simpa only [mul_one] using weights i (fun _ => 1)
  have cols (j : Fin 13) : ∑ i, M i j = 3 := by
    rw [show (∑ i, M i j) = _ from column_total (fun i => elem i j.val)]
    exact beq_iff_eq.mp (List.all_eq_true.mp hc j.val (List.mem_range.mpr j.isLt))
  have pv : value = ∏ i, ∑ j, M i j * (2^21)^(2^j.val) := by
    unfold value
    rw [fold_rows,Finset.prod_range]
    exact prod_congr rfl fun i _ => (weights i (fun j => (2^21)^(2^j.val))).symm
  have target : v = ∑ σ : Equiv.Perm (Fin 13), ∏ i,M i (σ i) := by
    rw [← hv,pv]
    exact read_permanent M rows
  refine ⟨Matrix.of (fun i j => (M i j : ℤ)),?_,?_,?_,?_⟩
  · intro i j
    simp only [Matrix.of_apply]
    exact_mod_cast bin i j
  · intro i
    simp only [Matrix.of_apply,← Nat.cast_sum,rows,Nat.cast_ofNat]
  · intro j
    simp only [Matrix.of_apply,← Nat.cast_sum,cols,Nat.cast_ofNat]
  · simp only [Matrix.of_apply,← Nat.cast_prod,← Nat.cast_sum,target]
/- One explicit cubic graph per value. Representatives were found
with genbg 2.9.3 from nauty (B. McKay and A. Piperno, Practical
Graph Isomorphism II, doi:10.1016/j.jsc.2013.09.003), using the
statement author's enumeration as a guide. No correctness or
completeness assumption about genbg enters the proof. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
lemma attained : spectrum13 ⊆ P13 := by
  let valid := fun (v A : ℕ) =>
    let g := fun i : ℕ => (A >>> (4*i)) % 16
    let elem := fun i j : ℕ =>
      (if j = g (3*i) then 1 else 0) + (if j = g (3*i+1) then 1 else 0) +
      (if j = g (3*i+2) then 1 else 0)
    let rowOk := (List.range 13).all fun i =>
      decide (g (3*i) < g (3*i+1) ∧ g (3*i+1) < g (3*i+2) ∧ g (3*i+2) < 13)
    let colOk := (List.range 13).all fun j =>
      ((List.range 13).map (fun i => elem i j)).sum == 3
    let value := (List.range 13).foldl (fun p i =>
      (p <<< (21*2^(g (3*i)))) +
      (p <<< (21*2^(g (3*i+1)))) +
      (p <<< (21*2^(g (3*i+2))))) (1 : ℕ)
    (rowOk && colOk && ((value >>> (21*8191)) % (2^21) == v))
  let wanted : List ℤ := ((List.range' 153 184).map (fun u : ℕ => (u : ℤ)) ++
      [338, 339, 340, 342, 343, 344, 345, 346, 348, 349, 350, 351,
       352, 354, 355, 356, 357, 358, 360, 362, 363, 364, 366, 367,
       368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 380, 381,
       382, 384, 386, 387, 388, 390, 391, 392, 396, 398, 399, 400,
       402, 403, 404, 405, 406, 408, 411, 414, 415, 416, 418, 420,
       423, 424, 425, 426, 429, 430, 432, 434, 438, 440, 441, 442,
       444, 447, 450, 452, 455, 456, 459, 460, 462, 464, 466, 468,
       472, 474, 477, 480, 481, 482, 486, 492, 494, 495, 498, 500,
       504, 507, 510, 513, 516, 520, 522, 523, 527, 528, 531, 533,
       534, 540, 544, 546, 552, 558, 564, 567, 572, 576, 582, 585,
       588, 594, 600, 606, 612, 620, 624, 630, 636, 637, 640, 648,
       660, 672, 676, 684, 702, 750, 756, 816, 864, 900, 918, 936,
       972, 1014, 1053, 1080, 1116, 1152, 1944])
  have cert : ∃ data : List (ℕ × ℕ),
      data.all (fun p => valid p.1 p.2) = true ∧
      data.map (fun p => (p.1 : ℤ)) = wanted := by
    unfold valid wanted
    refine ⟨[
      (153,30031566934448653721247222916992485815839031824),
      (154,41853722028850889273796060537706326865056301584),
      (155,47161130906557833036411541434529903708773483024),
      (156,69638996885281428494902955787977160010254975504),
      (157,53934813903162799984441942068866565090079605264),
      (158,60474403563837270513777909041217575947426923024),
      (159,72285354113379991698830546704122418283516461584),
      (160,72286916690003051314559713501618045474974007824),
      (161,58216736294220063085842629120749985095299957264),
      (162,52513233552127253565943588647133782349379076624),
      (163,58953951236516668254946115597707213827898147344),
      (164,70706362243081844327320219358551783421231825424),
      (165,54275422199513264544744507477724830575986016784),
      (166,60363084928854691962299977634589096543518786064),
      (167,47559402898435264374115113699340702204921184784),
      (168,59672028670542301346814697331988136523926143504),
      (169,59737171648991146392382784644367512940026331664),
      (170,59359715198600199871219544876612709458342117904),
      (171,53628684255129547720880787208326339703262478864),
      (172,72487726096954855685841577460415322968975016464),
      (173,58579199581498526354604966897891028338197201424),
      (174,58956913347733906974860497059015518216860533264),
      (175,72625619442250961871152707894539594868525695504),
      (176,36143251079022000863588319205103013497132876304),
      (177,65781898593042017013633486368284518780769468944),
      (178,36143251079000301458298099917001205712295100944),
      (179,72625619442167905404444573208068769183312183824),
      (180,42209140902583662690991774281233573306527973904),
      (181,42164457700380160856745944721858061088247054864),
      (182,42165938270466625821587975843635917610821943824),
      (183,72247900208833357848454879535003197210713195024),
      (184,58976339479477859324276745303489350011883422224),
      (185,59288555356774509904622664223698726643737625104),
      (186,70397021116503568765190341320433167374577893904),
      (187,71775502150809385370254162376799806671337619984),
      (188,41850935188153070604185458201472728776247935504),
      (189,47873361408266262590950968797272475742655021584),
      (190,53249142239472240418579106230417449224650162704),
      (191,42186840157385132067830895751000293857542865424),
      (192,36122431198726369418520141032794097669667619344),
      (193,58976334034959664149935833977033185609567502864),
      (194,71802055194905755294148950938210263321343492624),
      (195,65403053086189862043983321749673377000907145744),
      (196,53249141856748038975976961731434564797836886544),
      (197,53270043742331842243531265669341940258884878864),
      (198,70371933162219034499439499916635269293460750864),
      (199,66429065589465259165226068593800270586844348944),
      (200,53249142174340092710479632794489531708274180624),
      (201,72223072845786626597121823770862729704133165584),
      (202,70374720734095990315524756083831372279541989904),
      (203,65729109632152632122484003127625536463914992144),
      (204,70371932779494833056837355417652384866647474704),
      (205,72624219500488900250116434526403896792879006224),
      (206,41831595530571868166517443344360082015466357264),
      (207,65403053086189864722576081753414946813887185424),
      (208,65046497761091889298946377980570965226920411664),
      (209,65749842358862847052755731361514753358063272464),
      (210,64667123759847058955237958188425432256605127184),
      (211,65727627981841536356166063595210280410236912144),
      (212,66064932855461506573905260821504914569969074704),
      (213,36122343036444753499241979237046922430764876304),
      (214,64667122669973932852667903527711402511795552784),
      (215,71088344575131086143360185554666775043286041104),
      (216,64689685839244279909651095770971757143276978704),
      (217,41473325069790540375141455458515264234853564944),
      (218,41828547262878044056000421941335833238296396304),
      (219,71891348899501908660479869005616650998015656464),
      (220,47562800661639344196802521673387117114975912464),
      (221,65372209896441479159390326544855333699547365904),
      (222,47537450921416600698637911020159202376118501904),
      (223,70775872082400058883438274850747347201158087184),
      (224,71913384225769514649268683714779480622985445904),
      (225,65380747600882154783073387659260835020349178384),
      (226,48319632155291558372842780195576845165658178064),
      (227,47918217634565201008810470420233957562484064784),
      (228,72621257322562334947886421337633365155360342544),
      (229,60050869050312544713432915847928447653416862224),
      (230,72624225964363682538715925295480867476901790224),
      (231,72267586818484515442973541054754503133060203024),
      (232,71423208564846597793851177547959780443779301904),
      (233,47895917955334502369190188321704174260621214224),
      (234,58579036292307872666858029026715119484236005904),
      (235,47897223915288635528069277692942118402774860304),
      (236,47161054701744214099795256472799859278893613584),
      (237,72267586818583144997924298443337954125954482704),
      (238,72620044638441901844552849247687484802575958544),
      (239,66420437114691461123796446741354647198194795024),
      (240,63931583916080181221452869405564787838072979984),
      (241,66441252553860188252245013040369674944234193424),
      (242,48317715726228545741290402693773496613139972624),
      (243,59734657170989068078258652178256722082864890384),
      (244,71534706799803592619239400288778624294893715984),
      (245,46802843944302351072761440744831893660442362384),
      (246,54376549437443234895013654235814103071001215504),
      (247,30031284274038114564758266767388185474781741584),
      (248,64645095237882960133398855162413898236847784464),
      (249,71891173950503059067083034012330280172047630864),
      (250,72642165700251090643632174752150929765616910864),
      (251,47180567852641532298904246551446200120786354704),
      (252,70352778262436742325030805012586882930216862224),
      (253,35741853992345517161701028440066987312362357264),
      (254,72600443970183230648010131756014843518223712784),
      (255,66495788769903106160419310641505001831174046224),
      (256,63931584301540074071395551211329677518344094224),
      (257,47849492635264069354386633712752083125859844624),
      (258,70374893166962670477566072204433002928055321104),
      (259,71088169586342732468373123110386326542404878864),
      (260,47161043884642466648118553410037549405432775184),
      (261,35380593927140393290887057960516104667555496464),
      (262,72270020560585828117570751657896248469367095824),
      (263,65749836915850738291454705854869564859303920144),
      (264,72663159415572399901452328020266823672135746064),
      (265,53976437248914807984733971265811582599210009104),
      (266,64640472799769564888485912338114111106218787344),
      (267,65445041738377109332160697869403064573283598864),
      (268,72288139941336446581555371241702031851708809744),
      (269,72625802768063138601243216973559660369637605904),
      (270,66195944371380915818339668044244447059677086224),
      (271,65818137601732181453808311465380639164559589904),
      (272,71869058341508684611812953315905056708881351184),
      (273,71884033125033223173427255096193324516130226704),
      (274,72620038068244781297028262227050217105092837904),
      (275,72596170366778207517872343760008005008212689424),
      (276,47161032995273855796579643884590903721155691024),
      (277,72617077316730732196551715752714479189114290704),
      (278,72625623757838576443183675581655649640167571984),
      (279,72578230635200060703176944938856565896805155344),
      (280,35765835965046409058125553160225550161328275984),
      (281,66442744321011882754611713896073406872032444944),
      (282,46804699780262900027593320755287356280835998224),
      (283,42186404557323568792614955725994518831552332304),
      (284,41452525651469045890637040929133928760591057424),
      (285,23962704942296516737682832242813365017447039504),
      (286,57834656747320769533713188026044134564267360784),
      (287,72288134472892471922430808206187700142646297104),
      (288,72663159394309944349931980437112848068473061904),
      (289,35386712750581659499756332089444469835106943504),
      (290,59348042115061831286062079903731546734744109584),
      (291,30033042869255538176113097860416643715170370064),
      (292,60475038122999075531140085010355598332830745104),
      (293,71891533309939140443147364486375439626461577744),
      (294,71527215823628938164297362896370562917539578384),
      (295,29653919295982003522185231078987363598157808144),
      (296,36098854644628851914170041515054153412179460624),
      (297,65804736556192678888948332687103510733678248464),
      (298,63925721958072380640478221615650059922859688464),
      (299,58579188671017621585669155338720531067337507344),
      (300,66584985330775217853354515591390341771821122064),
      (301,54007377606569579534155328568263326233877611024),
      (302,60446353703210208795444391832663369301465563664),
      (303,72578230635200060471063187572847764353219363344),
      (304,72663164475954087530558595853435559393833845264),
      (305,66513548897771921943025301212486601083063566864),
      (306,66175037425066891930619134653888003488633389584),
      (307,41828568566416452177619450624862389447766901264),
      (308,57837629447593340144186068249248905547198038544),
      (309,46781942098225113514675024771685813147449491984),
      (310,71846664676627432127453698382349903084671533584),
      (311,48296629091291606144355278820210801904289120784),
      (312,48254248171644410679321086891376252668912665104),
      (313,35721137155214756314279380208881634979849896464),
      (314,72579351186197752076919042990680017209110102544),
      (315,47159563315732097818997578036727639702833791504),
      (316,65823620889195196188176463819171861320916075024),
      (317,69638719216215476512186024425494052542669193744),
      (318,63552378327850463603696359478843567948882313744),
      (319,72648012317576627841187519859391638855163642384),
      (320,66584899304456811035752318652513357537654931984),
      (321,71512420280019620622924415101064237190957040144),
      (322,47159563248117683613864644120606907019663835664),
      (323,58601581995875800230947533071618734854596919824),
      (324,48231946021618042016277171255603297926481248784),
      (325,60117776731727947392158426981656640808906142224),
      (326,54028652718180355917310147175172609286099501584),
      (327,30006196002062574133727602531369616172221792784),
      (328,36098856409843630286498931965525623731377996304),
      (329,41095714069725988481425864441537813302314336784),
      (330,47941912938883899373296960600912490077555327504),
      (331,23968735995489188035607110741967079255336616464),
      (332,57837629447842484367046814349187328084918993424),
      (333,36071731914687237611831649783081783978229826064),
      (334,71913389668958154630987745747684830132929888784),
      (335,57843567248546345452524968937162398624849658384),
      (336,72667340765087025673962694727804970394777092624),
      (338,47160956772024639062005460555745072793659703824),
      (339,35364422189667792559173076901915621613020185104),
      (340,66584899300469191841212086574914102849359118864),
      (342,48285478715977183289841054825580379322491929104),
      (343,72668908401090591299443588096484548138456252944),
      (344,48276075699541719600723563426695754318662926864),
      (345,72642339899239556011518621472455241321528099344),
      (346,53645067572472296839714403217219147529689563664),
      (348,72270286618861464426331872083917434183137427984),
      (349,53265867791636753429909212216142866706186121744),
      (350,23967256470343658241239960034073691635114377744),
      (351,72637891050410399297890477363351913253510906384),
      (352,47896609137593694796483542893628719012281123344),
      (354,53995863309861512343992817400932691277344997904),
      (355,46782034635453956615127386442825147739720974864),
      (356,63546620197398675958721304260524395665964466704),
      (357,30049392784338646730666963969931083730570510864),
      (358,30052272957771616975708518525019349985772241424),
      (360,48230440064447004077501641453636566168601952784),
      (362,47559953002022241598581789605630817591052272144),
      (363,66170676325217904581787713667468141791317918224),
      (364,54397276610555178893100624539040937899248910864),
      (366,72637891050410399297890477363351913253778293264),
      (367,66562967676141956322292456219227291662381285904),
      (368,35737215271105465664795112364851684162739962384),
      (369,47942042141334629749164480199509934541577978384),
      (370,46782012878458655656153248852181167179505402384),
      (371,60118242532860875961634584095121202276422844944),
      (372,63546620069819074366215713026628353516718064144),
      (374,35380593928640837328410111287452938599995212304),
      (375,17877574096958289879180941130072908353529512464),
      (376,72661585566846402970989375516968129519346057744),
      (377,72663066091731869702378154603637120692330234384),
      (378,53995863312353814836089534662627329515370643984),
      (380,54397276720771415272112093756404217167562736144),
      (381,71131747905450772896038123878142685463429841424),
      (382,72556098647375265798403505623800146676537164304),
      (384,65816831710975097431952269962325724194018492944),
      (386,35737400407216508137148061002485607928414929424),
      (387,72258778019245378446564542555933842252082774544),
      (388,72181362780488504469451305104597592559541355024),
      (390,70772039499281444851961148704292685947302117904),
      (391,29676241796378197155411362688542298172669833744),
      (392,41095622193486921095690120632803593592425742864),
      (396,42210447230113232017547149432830219655326007824),
      (398,66127468669788386831982061094395325203129369104),
      (399,66562957536447787016858457918589343849130295824),
      (400,30056752318313702132135821459577711481706316304),
      (402,66518377756508267729399906171758654523813462544),
      (403,72603671462043386028672892842964456950787670544),
      (404,64683936432099599381663481148070127854073164304),
      (405,72535211073667805176056547276217483623320846864),
      (406,46418150310122629238971715185496963291817456144),
      (408,70727438040947119596086293780936745666226487824),
      (411,66562966974315414534943964266911364561696260624),
      (414,57837536898593235308748193710310236933041750544),
      (415,72581017547785142957078952610882630534871187984),
      (416,66578035145150806303880967076101399857526276624),
      (418,59979524475089382581757084673171887418043990544),
      (420,72603589136479769065827893474475650896615244304),
      (423,65403415336715335925078320423957676423826702864),
      (424,47918245961731961386369351954334884613461180944),
      (425,66552750833485043295265271094263256555931632144),
      (426,35737400405799012520874978316654859114328949264),
      (429,41085299863900841033444956439539039030586966544),
      (430,66135831321631935469212298436015079965683102224),
      (432,48319670136735693679063257221577371134931829264),
      (434,66562956788446928085006348825782070123277910544),
      (438,47561443097249457690555306437866318855767392784),
      (440,36100254226015353238879644576341176069117772304),
      (441,59360011388980484626745873666850596195186835984),
      (442,72594776635329629887349255588740751434632462864),
      (444,66429077498994031478285072964319984211591234064),
      (447,72660191410045038408036196413628830275804922384),
      (450,72248176091516489311435887510349162779209957904),
      (452,66578035147803745480038605567553700325737169424),
      (455,71133329752589810266129302127018249761707852304),
      (456,41473341403338314167412020981135307882595680784),
      (459,72667523746956890705269744897219079268167909904),
      (460,71534743528511362103730426656874539389272785424),
      (462,69260068604256676189307663866083815724485247504),
      (464,30056844901509949559987907418701386467188474384),
      (466,29655431418844125298082505239865563431719469584),
      (468,70018293917169599196855036839030184528482206224),
      (472,72594684081998473539412991151706340627891552784),
      (474,48297367327261337994059005566897435214563312144),
      (477,64284956673086592988838330684841539006863835664),
      (480,48221548853570588644609343700629846115363127824),
      (481,65425732778340878905842504231612309738770989584),
      (482,72240932204354974878119070834909754083796648464),
      (486,66549788971183749315149317599339939782485672464),
      (492,54030144538695208457226155805455435294415323664),
      (494,72669108464271085184163087169341509470035051024),
      (495,47842436547746634700443676037515081167263564304),
      (498,48297366669294453635897761285103304951409607184),
      (500,69639083975712024360429119342947257124876517904),
      (504,72548688772866803079925892248076119740498641424),
      (507,71155630497621885715347497483040035515838693904),
      (510,69616880527605228653218353765602848791619240464),
      (513,47852838118270877269695247364664881618537742864),
      (516,70329857199437148500290931296699682464543605264),
      (520,66451443284730722206753874894642737044169753104),
      (522,71857366011895744109174178578616517250184708624),
      (523,70370636981368334675319212738466870026210390544),
      (527,72603692941926133840722091896293044642261303824),
      (528,47561444798667458127611847021622668390265061904),
      (531,46773487131497244863941499506698711328867025424),
      (533,36121995342202881942486839272378943994158187024),
      (534,72645300266940944032913224777010199680091488784),
      (540,64310594091334306637954614486661341798832603664),
      (544,72663153975767858332770508631672313643076223504),
      (546,72572475892789210491110438292621221780131086864),
      (552,30056360334312973427759823519854273846894985744),
      (558,72270554510696867087748639226459138835700843024),
      (564,69612235989924250765955874325132179045755191824),
      (567,47906366076585776192583079461220555630727725584),
      (572,57843557358088656165484182015593715639074882064),
      (576,66473763993615208636114334915485980842535223824),
      (582,70397406520832050466229138563453274159385215504),
      (585,41853937297424412661208558106139407774399922704),
      (588,69255597931098905024214489327135263684252860944),
      (594,72643829205188971412186816454651273849397641744),
      (600,70392578413414279070934813095377127461234999824),
      (606,65425178095325627227327764940199039578782499344),
      (612,66585002749527328663848242553622328769338475024),
      (620,70364609923955912980844231570290537636664979984),
      (624,48297369412809678767124724026637275531019616784),
      (630,35007610332692352281708909390341405858980889104),
      (636,71132776588511238129633099121836085506723742224),
      (637,72292685387646648234670714245050008279279927824),
      (640,70397406611774818989121205688701343048683237904),
      (648,66183920366345069169792122373333418628045931024),
      (660,70397406605300335780043729597751321160863461904),
      (672,46424106884661053926039797279220606781682364944),
      (676,72669108464271085659524808700009847256250515984),
      (684,46424106839643502080031050793696722838627824144),
      (702,72637891050400339227968968488670667582823531024),
      (750,71132775069574563654305833714279185247516164624),
      (756,72281079104819713016665644866905052288453247504),
      (816,71534743528511239146980163751154630711359635984),
      (864,29676245880015976394813043338727840853875819024),
      (900,69639180184171561009426786477581663686450283024),
      (918,30011966829012548930996791867963793479864222224),
      (936,70352805121466026710223200703958018214314705424),
      (972,71506404087695243250313228354779294973260005904),
      (1014,72594776639306584595238497732983608734078140944),
      (1053,48321153404643832626833654993543213246846140944),
      (1080,48298022551073438521746032062480867954135413264),
      (1116,70364609925202064226892590201137856755677803024),
      (1152,70397406611774818989139339575995562486303830544),
      (1944,69260068606826930775357100409249588463921279504)
    ],?_⟩
    decide +kernel
  obtain ⟨data,checked,exactList⟩ := cert
  intro z listed
  have occurs : z ∈ wanted := by
    rw [spectrum13,Set.mem_union] at listed
    unfold wanted
    rw [List.mem_append]
    rcases listed with interval | extra
    · left
      obtain ⟨lo,hi⟩ := interval
      have hz : z.toNat ∈ List.range' 153 184 := by
        rw [List.mem_range']
        exact ⟨z.toNat-153,by omega,by omega⟩
      rw [List.mem_map]
      exact ⟨z.toNat,hz,by omega⟩
    · right
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,List.mem_cons,List.not_mem_nil,
        or_false] using extra
  rw [← exactList] at occurs
  obtain ⟨⟨v,A⟩,mem,rfl⟩ := List.mem_map.mp occurs
  exact check_witness v A (List.all_eq_true.mp checked (v,A) mem)

theorem main : H1 → H2 → type_of% @OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one.main := by
  intro small connected
  exact Set.Subset.antisymm (upper small connected) attained

end OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1
