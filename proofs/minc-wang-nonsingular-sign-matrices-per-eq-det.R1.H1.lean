import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1

-- Step minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H1
-- Credit: @lania980
-- uses note #3079984
-- uses note #3083418

/-!
# Factorial rook recursions and a certificate for the permanent
@lania980 with OpenAI Codex (GPT-6)

The recursion, in the spirit of @Harry-Jing's Left to Solve notes 3079984 and
3083418, treats the auxiliary columns as a formal integer parameter.
-/

namespace WangH1

open Finset
variable {α : Type} [DecidableEq α]

abbrev Board (α : Type) := α → α → ℤ

def sign (B : Board α) (i j : α) : ℤ := 1 - 2 * B i j

/-- At a nonnegative integer x, the sum over injections of the rows into the
available columns together with x extra all-ones columns. -/
def rook (B : Board α) : List α → Finset α → ℤ → ℤ
  | [], _, _ => 1
  | i :: L, S, x =>
    x * rook B L S (x-1) + ∑ j ∈ S, B i j * rook B L (S.erase j) x

def ways (B : Board α) : List α → Finset α → ℤ
  | [], _ => 1
  | i :: L, S => ∑ j ∈ S, B i j * ways B L (S.erase j)

theorem rook_zero (B : Board α) (L : List α) (S : Finset α) :
    rook B L S 0 = ways B L S := by
  induction L generalizing S with
  | nil => rfl
  | cons i L ih => simp [rook, ways, ih]


/-- Polynomial functions with integer coefficients preserve every congruence.
This weaker property alone suffices for our uniqueness argument. -/
def Stable (f : ℤ → ℤ) : Prop :=
  ∀ {m x y : ℤ}, x ≡ y [ZMOD m] → f x ≡ f y [ZMOD m]

omit [DecidableEq α] in
theorem stable_sum (S : Finset α) {f : α → ℤ → ℤ} (h : ∀ i ∈ S, Stable (f i)) :
    Stable fun x => ∑ i ∈ S, f i x := by
  intro m x y e
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => Int.modEq_iff_dvd.mp (h i hi e)

theorem rook_stable (B : Board α) (L : List α) (S : Finset α) : Stable (rook B L S) := by
  induction L generalizing S with
  | nil => intro m x y _; simp [rook]
  | cons i L ih =>
    intro m x y e
    rw [rook, rook]
    refine (e.mul (ih S (e.sub (Int.ModEq.refl 1)))).add ?_
    exact stable_sum (f := fun j z => B i j * rook B L (S.erase j) z) S
      (fun j _ _ _ _ he => (Int.ModEq.refl _).mul (ih _ he)) e

/-- A congruence-preserving integer function alternating in sign is zero. -/
theorem stable_alternating {f : ℤ → ℤ} (hs : Stable f)
    (ha : ∀ x, f (x+1) = -f x) : f 0 = 0 := by
  have h : ∀ m : ℕ, f (2 * (m : ℤ)) = f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * ((m.succ : ℕ) : ℤ) = 2 * (m : ℤ) + 1 + 1 by omega, ha, ha, ih, neg_neg]
  let m := (f 0).natAbs
  have hm : (0 : ℤ) ≡ 2*(m : ℤ)+1 [ZMOD 2*(m : ℤ)+1] := by
    rw [Int.modEq_iff_dvd, sub_zero]
  have e := Int.modEq_iff_dvd.mp (hs hm)
  rw [ha, h] at e
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by dsimp [m]; omega)
  omega

private theorem sum_erase_swap (S : Finset α) (f : α → Finset α → ℤ) :
    (∑ j ∈ S, ∑ k ∈ S.erase j, f k ((S.erase j).erase k)) =
      ∑ k ∈ S, ∑ j ∈ S.erase k, f k ((S.erase k).erase j) := by
  have h : ∀ (i : α) (g : α → ℤ), (∑ j ∈ S.erase i, g j) =
      ∑ j ∈ S, if j ≠ i then g j else 0 := by
    intro i g
    rw [← sum_filter, filter_ne']
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [erase_right_comm]
  simp only [ne_comm (a := k) (b := j)]

/-- Removing a free ordinary column is equivalent to weighting by the
number of free ordinary columns. The last term corrects for extra columns. -/
theorem rook_erase (B : Board α) (L : List α) (S : Finset α) (x : ℤ) :
    (∑ j ∈ S, rook B L (S.erase j) x) =
      (S.card - (L.length : ℤ) + x) * rook B L S x - x * rook B L S (x-1) := by
  induction L generalizing S x with
  | nil => simp [rook]
  | cons i L ih =>
    simp only [rook, List.length_cons, Int.natCast_add, Int.natCast_one]
    rw [sum_add_distrib, ← mul_sum, ih, sum_erase_swap S (fun k T => B i k * rook B L T x)]
    have h : (∑ k ∈ S, ∑ j ∈ S.erase k, B i k * rook B L ((S.erase k).erase j) x) =
        (S.card - (L.length : ℤ) - 1 + x) * (∑ k ∈ S, B i k * rook B L (S.erase k) x) -
          x * (∑ k ∈ S, B i k * rook B L (S.erase k) (x-1)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [← mul_sum, ih]
      have hcard : ((S.erase k).card : ℤ) = (S.card : ℤ) - 1 := by
        have := card_erase_add_one hk
        omega
      rw [hcard]
      ring
    rw [h]
    ring


/-- The auxiliary term accounts for the alternating-shift relation and
vanishes at zero, leaving just the permanent. -/
theorem rook_cert (B : Board α) (L : List α) (S : Finset α) (h : S.card = L.length) :
    ∃ H : ℤ → ℤ, Stable H ∧ H 0 = 0 ∧
      ∀ x, (-2 : ℤ)^L.length * rook B L S x =
        ways (sign B) L S + H x + H (x+1) := by
  induction L generalizing S with
  | nil => exact ⟨fun _ => 0, fun _ => Int.ModEq.refl _, rfl, by simp [rook, ways]⟩
  | cons i L ih =>
    have ex : ∀ j ∈ S, ∃ H : ℤ → ℤ, Stable H ∧ H 0 = 0 ∧
        ∀ x, (-2 : ℤ)^L.length * rook B L (S.erase j) x =
          ways (sign B) L (S.erase j) + H x + H (x+1) := by
      intro j hj
      apply ih
      have := card_erase_add_one hj
      simp only [List.length_cons] at h
      omega
    choose! H hs h0 he using ex
    let g (j : α) (x : ℤ) := sign B i j * H j x
    let F (x : ℤ) := (∑ j ∈ S, g j x) - (-2 : ℤ)^L.length * x * rook B L S (x-1)
    refine ⟨F, ?_, ?_, ?_⟩
    · intro m x y hxy
      refine (stable_sum (f := g) S ?_ hxy).sub
        (((Int.ModEq.refl _).mul hxy).mul (rook_stable B L S (hxy.sub (Int.ModEq.refl _))))
      intro j hj m' x' y' he'
      exact (Int.ModEq.refl _).mul (hs j hj he')
    · have hg : ∀ j ∈ S, g j 0 = 0 := by
        intro j hj
        simp [g, h0 j hj]
      simp [F, sum_eq_zero hg]
    · intro x
      have a : (∑ j ∈ S, sign B i j * ways (sign B) L (S.erase j)) +
          (∑ j ∈ S, g j x) + (∑ j ∈ S, g j (x+1)) =
          (-2 : ℤ)^L.length * (∑ j ∈ S, sign B i j * rook B L (S.erase j) x) := by
        rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        dsimp only [g]
        rw [mul_left_comm ((-2 : ℤ)^L.length), he j hj]
        ring
      have b : (∑ j ∈ S, sign B i j * rook B L (S.erase j) x) =
          (1+x) * rook B L S x - x * rook B L S (x-1) -
          2 * (∑ j ∈ S, B i j * rook B L (S.erase j) x) := by
        simp only [sign, sub_mul, one_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
        rw [rook_erase, h, List.length_cons]
        push_cast
        ring
      rw [b] at a
      dsimp only [F]
      rw [ways, rook, List.length_cons, pow_succ, add_sub_cancel_right]
      linarith only [a]


/-- Shift-sum evaluation, without divisions or a characteristic-zero field.
The scalar c can be used to clear denominators in the shift-sum formula. -/
theorem rook_eval (B : Board α) (L : List α) (S : Finset α) (h : S.card = L.length)
    (c : ℤ) (G : ℤ → ℤ) (hs : Stable G)
    (he : ∀ x, c * rook B L S x = G x + G (x+1)) :
    c * ways (sign B) L S = 2 * (-2 : ℤ)^L.length * G 0 := by
  obtain ⟨H, hh, h0, hH⟩ := rook_cert B L S h
  let F := fun x => 2 * (-2 : ℤ)^L.length * G x - 2*c * H x - c * ways (sign B) L S
  have hf : Stable F := by
    intro m x y e
    exact (((Int.ModEq.refl _).mul (hs e)).sub
      ((Int.ModEq.refl _).mul (hh e))).sub (Int.ModEq.refl _)
  have ha : ∀ x, F (x+1) = -F x := by
    intro x
    dsimp only [F]
    have a := congrArg (fun z => c * z) (hH x)
    have b := congrArg (fun z => (-2 : ℤ)^L.length * z) (he x)
    linarith only [a,b]
  have e := stable_alternating hf ha
  dsimp only [F] at e
  rw [h0] at e
  linarith

/-- Specialization to an even factorial rook polynomial. -/
theorem rook_even (B : Board α) (L : List α) (S : Finset α) (h : S.card = L.length)
    (he : ∀ x, rook B L S (-x) = rook B L S x) :
    ways (sign B) L S = (-2 : ℤ)^L.length * rook B L S 0 := by
  obtain ⟨H, hh, h0, hH⟩ := rook_cert B L S h
  have hf : Stable (fun x => H x - H (1-x)) := by
    intro m x y e
    exact (hh e).sub (hh ((Int.ModEq.refl _).sub e))
  have ha : ∀ x, H (x+1) - H (1-(x+1)) = -(H x - H (1-x)) := by
    intro x
    have e := hH (-x)
    rw [he, neg_add_eq_sub] at e
    rw [show (1:ℤ)-(x+1) = -x by ring]
    linarith only [hH x,e]
  have e := stable_alternating hf ha
  simp [h0] at e
  simpa [h0,e] using (hH 0).symm

end WangH1

/-!
# The row recursion agrees with the permanent

@lania980 with OpenAI Codex (GPT-6)
-/

namespace WangH1

open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- Complete the unspecified rows of a partial permutation. The other
rows agree with a fixed permutation. -/
def extensions (L : List α) (φ : Equiv.Perm α) : Finset (Equiv.Perm α) := by
  classical
  exact univ.filter fun σ => ∀ i ∉ L, σ i = φ i

private theorem in_extensions (L : List α) (φ σ : Equiv.Perm α) :
    σ ∈ extensions L φ ↔ ∀ i ∉ L, σ i = φ i := by
  classical
  simp [extensions]

private theorem perm_choices (L : List α) (φ σ : Equiv.Perm α)
    (h : σ ∈ extensions L φ) :
    L.toFinset.image σ = L.toFinset.image φ := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨φ.symm (σ i), ?_, φ.apply_symm_apply _⟩
    rw [List.mem_toFinset]
    by_contra e
    have hi' := (in_extensions _ _ _).mp h _ e
    rw [φ.apply_symm_apply] at hi'
    rw [σ.injective hi'] at e
    exact e (List.mem_toFinset.mp hi)
  · rw [card_image_of_injective _ φ.injective, card_image_of_injective _ σ.injective]

private theorem extensions_filter (i : α) (L : List α) (hi : i ∉ L)
    (φ : Equiv.Perm α) (j : α) (hj : j ∈ (i :: L).toFinset.image φ) :
    (extensions (i::L) φ).filter (fun σ => σ i = j) =
      extensions L (φ.trans (Equiv.swap (φ i) j)) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  have hswap : ∀ a ∉ i :: L, (Equiv.swap (φ i) (φ k)) (φ a) = φ a := by
    intro a ha
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun e => ha (by simp [φ.injective e])
    · exact fun e => ha (by rw [φ.injective e]; exact List.mem_toFinset.mp hk)
  ext σ
  rw [mem_filter, in_extensions, in_extensions]
  constructor
  · rintro ⟨h,e⟩ a ha
    by_cases eq : a = i
    · simpa [eq]
    · have e' : a ∉ i :: L := by simp [eq,ha]
      rw [h a e', Equiv.trans_apply, hswap _ e']
  · intro h
    constructor
    · intro a ha
      have e : a ∉ L := fun h' => ha (List.mem_cons_of_mem _ h')
      rw [h a e, Equiv.trans_apply, hswap _ ha]
    · simpa using h i hi

theorem ways_perm (B : Board α) (L : List α) (hn : L.Nodup)
    (φ : Equiv.Perm α) :
    ways B L (L.toFinset.image φ) =
      ∑ σ ∈ extensions L φ, ∏ i ∈ L.toFinset, B i (σ i) := by
  classical
  induction L generalizing φ with
  | nil =>
    have he : extensions [] φ = {φ} := by
      ext σ
      simp [in_extensions, Equiv.ext_iff]
    simp [ways,he]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    have ha : ∀ σ ∈ extensions (i::L) φ, σ i ∈ (i :: L).toFinset.image φ := by
      intro σ hσ
      rw [← perm_choices _ _ _ hσ]
      exact mem_image_of_mem σ (by simp)
    rw [ways, ← sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm α => σ i) ha]
    refine sum_congr rfl fun j hj => ?_
    let ψ := φ.trans (Equiv.swap (φ i) j)
    have he : ψ ∈ extensions (i::L) φ := by
      have h : ψ ∈ extensions L ψ := (in_extensions _ _ _).mpr (by simp)
      rw [← extensions_filter i L hi φ j hj] at h
      exact (mem_filter.mp h).1
    have hj' : ψ i = j := by simp [ψ]
    have hIm : ((i::L).toFinset.image φ).erase j = L.toFinset.image ψ := by
      rw [← perm_choices _ _ _ he, ← hj', ← image_erase ψ.injective]
      simp [hi]
    rw [hIm, ih hL ψ, mul_sum, extensions_filter i L hi φ j hj]
    refine sum_congr rfl fun σ hσ => ?_
    have e : σ i = j := ((in_extensions _ _ _).mp hσ i hi).trans hj'
    rw [List.toFinset_cons, prod_insert (by simpa using hi), e]

theorem ways_permanent (B : Board α) (L : List α) (hn : L.Nodup)
    (ha : ∀ i, i ∈ L) :
    ways B L univ = (Matrix.of B).permanent := by
  classical
  have hL : L.toFinset = univ := by ext i; simp [ha]
  have he : extensions L (Equiv.refl α) = univ := by
    ext σ
    simp [in_extensions,ha]
  have h := ways_perm B L hn (Equiv.refl α)
  rw [hL,he] at h
  rw [← Matrix.permanent_transpose]
  simpa [Matrix.permanent] using h

end WangH1

/-!
# Block products
@lania980 with OpenAI Codex (GPT-6)
-/

namespace WangH1
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def join (A : Board α) (B : Board β) : Board (α ⊕ β)
  | .inl i, .inl j => A i j
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 1
  | .inr i, .inr j => B i j

def cat (L : List α) (R : List β) : List (α ⊕ β) := L.map Sum.inl ++ R.map Sum.inr

omit [DecidableEq α] [DecidableEq β] in
theorem cat_nodup {L : List α} {R : List β} (hL : L.Nodup) (hR : R.Nodup) :
    (cat L R).Nodup := by
  rw [cat, List.nodup_append]
  refine ⟨hL.map Sum.inl_injective, hR.map Sum.inr_injective, ?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  simp

omit [DecidableEq α] [DecidableEq β] in
theorem cat_full {L : List α} {R : List β} (hL : ∀ i, i ∈ L) (hR : ∀ i, i ∈ R) :
    ∀ i, i ∈ cat L R := by
  rintro (i | i) <;> simp [cat, hL, hR]

theorem del_inl (S : Finset α) (T : Finset β) (i : α) :
    (S.disjSum T).erase (.inl i) = (S.erase i).disjSum T := by
  ext (j | j) <;> simp

theorem del_inr (S : Finset α) (T : Finset β) (i : β) :
    (S.disjSum T).erase (.inr i) = S.disjSum (T.erase i) := by
  ext (j | j) <;> simp

theorem shifted_card {S : Finset α} {i : α} (hi : i ∈ S) :
    ((S.erase i).card : ℤ) = (S.card : ℤ) - 1 := by
  have := card_erase_add_one hi
  omega

variable (A : Board α) (B : Board β)

private theorem merge_left (S : Finset α) (f : ℤ → ℤ) (x : ℤ) :
    x * f (x - 1 + S.card) + (∑ i ∈ S, f (x + (S.erase i).card)) =
      (x + S.card) * f (x + S.card - 1) := by
  have h : (∑ i ∈ S, f (x + (S.erase i).card)) =
      ∑ _ ∈ S, f (x + S.card - 1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [shifted_card hi, ← add_sub_assoc]
  rw [h, sum_const, nsmul_eq_mul, show x - 1 + S.card = x + S.card - 1 by ring]
  ring

theorem rook_right (R : List β) (S : Finset α) (T : Finset β) (x : ℤ) :
    rook (join A B) (R.map Sum.inr) (S.disjSum T) x = rook B R T (x + S.card) := by
  induction R generalizing S T x with
  | nil => rfl
  | cons i R ih =>
    simp only [List.map_cons, rook, sum_disjSum, join, del_inl, del_inr, one_mul, ih]
    rw [← add_assoc, merge_left]

theorem rook_join (L : List α) (R : List β) (S : Finset α) (T : Finset β) (x : ℤ) :
    rook (join A B) (cat L R) (S.disjSum T) x =
      rook A L S x * rook B R T (x + S.card - L.length) := by
  induction L generalizing S x with
  | nil => simp [cat, rook, rook_right]
  | cons i L ih =>
    change rook (join A B) (.inl i :: cat L R) _ _ = _
    simp only [rook, sum_disjSum, join, del_inl, zero_mul, sum_const_zero, add_zero, ih]
    let y := x + S.card - ((i :: L).length : ℤ)
    have h : (∑ j ∈ S, A i j * (rook A L (S.erase j) x *
        rook B R T (x + (S.erase j).card - L.length))) =
        (∑ j ∈ S, A i j * rook A L (S.erase j) x) * rook B R T y := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [shifted_card hj, mul_assoc]
      dsimp only [y]
      rw [show x + ((S.card : ℤ) - 1) - L.length = x + S.card - ((i::L).length : ℤ) by simp; omega]
    rw [h, show x - 1 + S.card - L.length = y by dsimp [y]; omega]
    dsimp only [y]
    ring

end WangH1

/-!
# Exact certificates for triangular factorial rook polynomials

@lania980 with OpenAI Codex (GPT-6)

In the first row an all-ones column profile contributes a linear factor.
Each missing cell costs one deletion of a column and that row. The column
indexed by the removed row is blank on the remaining rows and can be dropped.
-/

namespace WangH1
open Finset
variable {α : Type} [DecidableEq α]

theorem drop_blank (B : Board α) (L : List α) (S : Finset α) (x : ℤ) (i : α)
    (hi : ∀ j ∈ L, B j i = 0) :
    rook B L S x = rook B L (S.erase i) x := by
  induction L generalizing S x with
  | nil => rfl
  | cons j L ih =>
    have h := ih S (x-1) fun k hk => hi k (List.mem_cons_of_mem _ hk)
    rw [rook, rook, h]
    congr 1
    have he : (∑ k ∈ S, B j k * rook B L (S.erase k) x) =
        ∑ k ∈ S.erase i, B j k * rook B L (S.erase k) x := by
      by_cases hn : i ∈ S
      · rw [sum_erase_eq_sub hn, hi j (by simp), zero_mul, sub_zero]
      · rw [erase_eq_of_notMem hn]
    rw [he]
    refine sum_congr rfl fun k _ => ?_
    rw [ih _ _ (fun l hl => hi l (List.mem_cons_of_mem _ hl)), erase_right_comm]

theorem rook_row (B : Board α) (L : List α) (S : Finset α) (x : ℤ) (i : α)
    (h : ∀ j, B i j = 0 ∨ B i j = 1) :
    rook B (i::L) S x = (x + S.card - L.length) * rook B L S x -
       ∑ j ∈ S, if B i j = 0 then rook B L (S.erase j) x else 0 := by
  have hm : (∑ j ∈ S, B i j * rook B L (S.erase j) x) =
      ∑ j ∈ S, (rook B L (S.erase j) x -
         if B i j = 0 then rook B L (S.erase j) x else 0) := by
    refine sum_congr rfl fun j _ => ?_
    rcases h j with e | e <;> simp [e]
  rw [rook,hm,sum_sub_distrib,rook_erase]
  ring

namespace Coeff

def value (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: p => c + x * value x p

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b) :: plus p q

def times (c : ℤ) (p : List ℤ) := p.map (fun a => c*a)
def linear (c : ℤ) (p : List ℤ) := plus (0::p) (times c p)
def total (v : List (List ℤ)) := v.foldr plus []

theorem value_plus (x : ℤ) (p q : List ℤ) :
    value x (plus p q) = value x p + value x q := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a p ih =>
    cases q <;> simp [plus,value,ih]
    ring

theorem value_times (x c : ℤ) (p : List ℤ) : value x (times c p) = c * value x p := by
  unfold times
  induction p with
  | nil => simp [value]
  | cons a p ih => simp [value,ih]; ring

theorem value_linear (x c : ℤ) (p : List ℤ) :
    value x (linear c p) = (x+c) * value x p := by
  rw [linear,value_plus,value_times,value]
  ring

theorem value_total (x : ℤ) (v : List (List ℤ)) :
    value x (total v) = (v.map (value x)).sum := by
  unfold total
  induction v with
  | nil => rfl
  | cons a v ih => simp [value_plus,ih]

end Coeff

open Coeff

def except (S : List α) (i : α) := S.filter (fun j => decide (j ≠ i))

theorem except_fin (S : List α) (i : α) :
    (except S i).toFinset = S.toFinset.erase i := by ext j; simp [except,and_comm]

theorem except_distinct {S : List α} (h : S.Nodup) (i : α) :
    (except S i).Nodup := h.filter _

def triangularPoly (B : Board α) : List α → List α → List ℤ
  | [], _ => [1]
  | i :: L, S => plus
    (linear ((S.length : ℤ) - L.length) (triangularPoly B L (except S i)))
    (times (-1) (total (S.map (fun j => if B i j = 0 then
      triangularPoly B L (except (except S i) j) else []))))

theorem triangularPoly_spec (B : Board α) (L S : List α) (x : ℤ)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (ht : L.Pairwise (fun i j => B j i = 0)) (hs : S.Nodup) :
    rook B L S.toFinset x = value x (triangularPoly B L S) := by
  induction L generalizing S with
  | nil => simp [rook, triangularPoly, value]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.pairwise_cons.mp ht
    rw [rook_row _ _ _ _ _ (hb i), drop_blank _ _ _ _ i hi, List.toFinset_card_of_nodup hs,
      ← except_fin, ih _ hL (except_distinct hs _), triangularPoly, value_plus, value_linear,
      value_times,value_total,List.map_map,neg_one_mul,← sub_eq_add_neg,add_sub_assoc]
    congr 1
    rw [List.sum_toFinset _ hs]
    apply congrArg List.sum
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    by_cases e : B i j = 0
    · rw [if_pos e,if_pos e,drop_blank _ _ _ _ i hi,erase_right_comm,← except_fin,
        ← except_fin,ih _ hL (except_distinct (except_distinct hs _) _)]
    · simp [e,value]

theorem triangular_table {n : ℕ} (B : Board (Fin n)) (x : ℤ)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (ht : ∀ i j, i < j → B j i = 0) :
    rook B (List.finRange n) univ x = value x (triangularPoly B (List.finRange n) (List.finRange n)) := by
  have h : (List.finRange n).toFinset = univ := by ext; simp
  rw [← h]
  exact triangularPoly_spec _ _ _ _ hb
    ((List.pairwise_lt_finRange n).imp (fun hij => ht _ _ hij)) (List.nodup_finRange n)

end WangH1

/-!
# Finite triangular boards for even orders

@lania980 with OpenAI Codex (GPT-6)

The ten-row board is the U10 of @Harry-Jing in Left to Solve note 3083418.
The eight-row board has the same polynomial and determinant data as U8 there.
The three six-row boards were obtained by an additional triangular search.
Each row is encoded with its first column as the least significant bit.
-/

namespace WangH1.Examples

def tab {n : ℕ} (rows : List ℕ) (i j : Fin n) : ℤ :=
  if ((rows[i.val]?).getD 0).testBit j.val then 1 else 0

def six : Board (Fin 6) := tab [23,14,52,56,16,32]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem six_table : triangularPoly six (List.finRange 6) (List.finRange 6) =
    [1,1,14,0,11,0,1] := by decide +kernel

def eight : Board (Fin 8) := tab [235,186,188,56,240,160,192,128]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem eight_table : triangularPoly eight (List.finRange 8) (List.finRange 8) =
    [1,0,31,0,46,0,14,0,1] := by decide +kernel

def ten : Board (Fin 10) := tab [983,1014,748,1016,240,736,960,640,256,512]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem ten_table : triangularPoly ten (List.finRange 10) (List.finRange 10) =
    [1,0,58,0,187,0,119,0,21,0,1] := by decide +kernel

def left : Board (Fin 6) := tab [15,54,12,24,48,32]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem left_table : triangularPoly left (List.finRange 6) (List.finRange 6) =
    [1,1,19,1,12,0,1] := by decide +kernel

def right : Board (Fin 6) := tab [23,22,44,40,48,32]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem right_table : triangularPoly right (List.finRange 6) (List.finRange 6) =
    [1,-1,19,-1,12,0,1] := by decide +kernel

end WangH1.Examples

/-!
# Composing the unbordered boards

@lania980 with OpenAI Codex (GPT-6)

The product rule and the even-polynomial criterion follow @Harry-Jing,
Left to Solve notes 3079984 and 3083418.
-/

namespace WangH1
open Finset
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

theorem full_length (L : List α) (hn : L.Nodup) (ha : ∀ i, i ∈ L) :
    (univ : Finset α).card = L.length := by
  have h : L.toFinset = univ := by ext i; simp [ha]
  rw [← h,List.toFinset_card_of_nodup hn]

theorem permanent_reindex {α β : Type} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (e : α ≃ β) (A : Matrix α α ℤ) :
    (Matrix.reindex e e A).permanent = A.permanent := by
  symm
  unfold Matrix.permanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply]

structure Core (α : Type) [DecidableEq α] [Fintype α] (t : ℤ) (f : ℤ → ℤ) where
  B : Board α
  L : List α
  p : α → ℤ
  nodup : L.Nodup
  full : ∀ i, i ∈ L
  board : ∀ i j, B i j = 0 ∨ B i j = 1
  unit : (Matrix.of B).det = 1
  row : ∀ j, ∑ i, p i * B i j = 1
  mass : ∑ i, p i = 1 - t
  poly : ∀ x, rook B L univ x = f x

variable {s t : ℤ} {f g : ℤ → ℤ}

theorem Core.len (a : Core α s f) : (univ : Finset α).card = a.L.length :=
  full_length _ a.nodup a.full

def Core.product (a : Core α s f) (b : Core β t g) :
    Core (α ⊕ β) (s*t) (fun x => f x * g x) where
  B := join a.B b.B
  L := cat a.L b.L
  p := Sum.elim (fun i => t * a.p i) b.p
  nodup := cat_nodup a.nodup b.nodup
  full := cat_full a.full b.full
  board := by
    rintro (i|i) (j|j)
    · exact a.board i j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact b.board i j
  unit := by
    have e : Matrix.of (join a.B b.B) =
        Matrix.fromBlocks (Matrix.of a.B) 0 (Matrix.of fun _ _ => (1 : ℤ)) (Matrix.of b.B) := by
      ext (i|i) (j|j) <;> rfl
    rw [e, Matrix.det_fromBlocks_zero₁₂, a.unit, b.unit, one_mul]
  row := by
    rintro (j|j)
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, join, mul_one,
        mul_assoc, ← mul_sum, a.row, b.mass]
      ring
    · simp [Fintype.sum_sum_type, join, b.row]
  mass := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum, a.mass, b.mass]
    ring
  poly := by
    intro x
    rw [← univ_disjSum_univ, rook_join, a.len, add_sub_cancel_right, a.poly, b.poly]

namespace Core

def signs (a : Core α t f) := Matrix.of (sign a.B)

theorem is_sign (a : Core α t f) : ∀ i j, a.signs i j = 1 ∨ a.signs i j = -1 := by
  intro i j
  rcases a.board i j with e | e <;> simp [signs,sign,e]

private def U (a : Core α t f) := Matrix.replicateCol Unit (fun _ : α => (1 : ℤ)) *
  Matrix.replicateRow Unit a.p

private theorem factor (a : Core α t f) :
    a.signs.det = (a.U - (2 : ℤ) • (1 : Matrix α α ℤ)).det := by
  have e : a.signs = (a.U - (2 : ℤ) • 1) * Matrix.of a.B := by
    rw [sub_mul, Matrix.smul_mul, one_mul]
    ext i j
    simp [signs, sign, U, Matrix.mul_apply, a.row]
  rw [e, Matrix.det_mul, a.unit, mul_one]

/-- Multiply by an auxiliary rank-one perturbation of determinant 2.
This clears the factor of 2 without extending scalars to the rationals. -/
theorem det (a : Core α t f) (i₀ : α) :
    2 * a.signs.det = (-2 : ℤ)^Fintype.card α * (1+t) := by
  let V := Matrix.replicateCol Unit (fun _ : α => (1 : ℤ))
  let q : α → ℤ := fun i => if i = i₀ then 1 else 0
  let E := V * Matrix.replicateRow Unit q
  have h : (1 + E).det = 2 := by
    unfold E
    rw [Matrix.det_one_add_mul_comm, Matrix.det_unique]
    simp [Matrix.mul_apply, V,q]
  have hu : E * a.U = a.U := by
    ext i j
    simp [Matrix.mul_apply, U, E, V, q]
  have hr : (1 + E - a.U).det = 1+t := by
    have eq : 1 + E - a.U = 1 + V * Matrix.replicateRow Unit (q - a.p) := by
      ext i j
      simp [E, V, U, Matrix.mul_apply]
      ring
    rw [eq, Matrix.det_one_add_mul_comm, Matrix.det_unique]
    simp [Matrix.mul_apply,V, sum_sub_distrib,a.mass,q]
  have he : (1 + E) * (a.U - (2 : ℤ) • 1) = (-2 : ℤ) • (1 + E - a.U) := by
    rw [mul_sub, add_mul, one_mul, hu, Matrix.mul_smul, mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h' := congrArg Matrix.det he
  rw [Matrix.det_mul, h, Matrix.det_smul, hr] at h'
  rw [a.factor, h']

end Core

theorem stable_eval (v : List ℤ) : Stable (fun x => Coeff.value x v) := by
  induction v with
  | nil => exact fun _ => Int.ModEq.refl _
  | cons c p ih =>
    intro m x y e
    exact (Int.ModEq.refl _).add (e.mul (ih e))

def Built (n : ℕ) (t : ℤ) (f : ℤ → ℤ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (_ : Fintype α),
    Fintype.card α = n ∧ Nonempty (Core α t f)

def Good (n : ℕ) : Prop :=
  ∃ f, Built n 1 f ∧ f 0 = 1 ∧ ∀ x, f (-x) = f x

variable {m n : ℕ}

theorem Built.prod (a : Built m s f) (b : Built n t g) :
    Built (m+n) (s*t) (fun x => f x * g x) := by
  obtain ⟨α,_,_,ha,⟨A⟩⟩ := a
  obtain ⟨β,_,_,hb,⟨B⟩⟩ := b
  exact ⟨α ⊕ β, inferInstance, inferInstance, by simp [ha,hb], ⟨A.product B⟩⟩

theorem Good.add (a : Good m) (b : Good n) : Good (m+n) := by
  obtain ⟨f,A,af,ef⟩ := a
  obtain ⟨g,B,bg,eg⟩ := b
  exact ⟨_, A.prod B, by simp [af,bg], fun x => by simp [ef,eg]⟩

def Exact (n : ℕ) (u v : ℤ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℤ,
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.permanent = u ∧ A.det = v

theorem Core.solve (a : Core α t f) (hc : Fintype.card α = n) {u v : ℤ}
    (hp : a.signs.permanent = u) (hd : a.signs.det = v) : Exact n u v := by
  let e := Fintype.equivFinOfCardEq hc
  exact ⟨Matrix.reindex e e a.signs, fun i j => a.is_sign (e.symm i) (e.symm j),
    (permanent_reindex e _).trans hp, (Matrix.det_reindex_self e _).trans hd⟩

theorem Good.solution (h : Good n) (hn : 0 < n) :
    Exact n ((-2)^n) ((-2)^n) := by
  obtain ⟨f,⟨α,_,_,hc,⟨a⟩⟩,hf,he⟩ := h
  have hp := rook_even _ _ _ a.len (fun x => by rw [a.poly, a.poly, he])
  rw [ways_permanent _ _ a.nodup a.full, a.poly, hf, mul_one, ← a.len, card_univ, hc] at hp
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ hn : 0 < Fintype.card α)
  have hd := a.det i
  rw [hc] at hd
  exact a.solve hc hp (by linarith only [hd])

theorem Built.exception (h : Built n 0 f) (hn : 0 < n) (v : List ℤ)
    {z : ℤ} (hz : 2*z = (-2)^n)
    (he : ∀ x : ℤ, 4 * f x = Coeff.value x v + Coeff.value (x+1) v) :
    Exact n (z * Coeff.value 0 v) z := by
  obtain ⟨α,_,_,hc,⟨a⟩⟩ := h
  have hp := rook_eval _ _ _ a.len 4 _ (stable_eval v) (fun x => by rw [a.poly, he])
  rw [ways_permanent _ _ a.nodup a.full, ← a.len, card_univ, hc, ← hz] at hp
  change 4 * a.signs.permanent = _ at hp
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ hn : 0 < Fintype.card α)
  have hd := a.det i
  rw [hc, ← hz] at hd
  exact a.solve hc (by linarith only [hp]) (by linarith only [hd])

end WangH1

/-!
# Explicit witnesses in every even order ≥ 6

@lania980 with OpenAI Codex (GPT-6)

The board certificates above credit the earlier constructions.
-/

namespace WangH1
open Finset
namespace Examples

theorem table_built {n : ℕ} {t : ℤ} {B : Board (Fin n)} {v : List ℤ}
    (h : triangularPoly B (List.finRange n) (List.finRange n) = v)
    (p : Fin n → ℤ)
    (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (ht : ∀ i j, i < j → B j i = 0)
    (hd : ∀ i, B i i = 1)
    (hr : ∀ j, ∑ i, p i * B i j = 1)
    (hm : ∑ i, p i = 1-t) :
    Built n t (fun x => Coeff.value x v) := by
  have hu : (Matrix.of B).IsUpperTriangular := by
    intro i j hij
    exact ht j i hij
  have he : (Matrix.of B).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    exact prod_eq_one fun i _ => hd i
  exact ⟨Fin n, inferInstance, inferInstance, Fintype.card_fin n,
    ⟨⟨B, List.finRange n, p, List.nodup_finRange n, List.mem_finRange, hb, he, hr, hm,
      fun x => by rw [triangular_table B x hb ht,h]⟩⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem six_built : Built 6 0 (fun x => Coeff.value x [1,1,14,0,11,0,1]) :=
  table_built six_table (fun i => (([1,0,0,1,-1,0] : List ℤ)[i.val]?).getD 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem eight_built : Built 8 1 (fun x => Coeff.value x [1,0,31,0,46,0,14,0,1]) :=
  table_built eight_table (fun i => (([1,0,1,-1,1,-1,-1,0] : List ℤ)[i.val]?).getD 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem ten_built : Built 10 1 (fun x => Coeff.value x [1,0,58,0,187,0,119,0,21,0,1]) :=
  table_built ten_table (fun i => (([1,0,0,1,-1,1,-1,0,0,-1] : List ℤ)[i.val]?).getD 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem left_built : Built 6 (-1) (fun x => Coeff.value x [1,1,19,1,12,0,1]) :=
  table_built left_table (fun i => (([1,0,0,0,1,0] : List ℤ)[i.val]?).getD 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem right_built : Built 6 (-1) (fun x => Coeff.value x [1,-1,19,-1,12,0,1]) :=
  table_built right_table (fun i => (([1,0,0,1,0,0] : List ℤ)[i.val]?).getD 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem good8 : Good 8 :=
  ⟨_, eight_built, by decide, fun x => by simp only [Coeff.value]; ring⟩

theorem good10 : Good 10 :=
  ⟨_, ten_built, by decide, fun x => by simp only [Coeff.value]; ring⟩

theorem good12 : Good 12 :=
  ⟨_, left_built.prod right_built, by decide, fun x => by simp only [Coeff.value]; ring⟩

theorem exact6 : Exact 6 32 32 := by
  exact six_built.exception (by decide) [1,-10,28,-34,22,-6,2]
    (z := 32) (by decide) (fun x => by simp only [Coeff.value]; ring)

set_option maxHeartbeats 1200000 in
theorem exact14 : Exact 14 (-8192) 8192 := by
  exact (six_built.prod eight_built).exception (by decide)
    [-1,-19294,86,31396,871,-17196,1944,1782,1459,-1390,428,-118,50,-14,2]
    (z := 8192) (by decide) (fun x => by simp only [Coeff.value]; ring)

theorem good_large (n : ℕ) (hn : 16 ≤ n) (he : n % 2 = 0) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 24
    · obtain rfl | rfl | rfl | rfl : n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 := by omega
      · exact good8.add good8
      · exact good8.add good10
      · exact good10.add good10
      · exact good10.add good12
    · have hm := ih (n-8) (by omega) (by omega) (by omega)
      simpa [Nat.sub_add_cancel (show 8 ≤ n by omega)] using hm.add good8

end Examples

open Examples

theorem even_exact (n : ℕ) (hn : 6 ≤ n) (he : n % 2 = 0) :
    let z : ℤ := 2 ^ (if n = 6 ∨ n = 14 then n-1 else n)
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A.permanent = (if n = 14 then -z else z) ∧ A.det = z := by
  by_cases a : n = 6
  · subst n
    exact exact6
  by_cases b : n = 14
  · subst n
    exact exact14
  have hg : Good n := by
    by_cases h : 16 ≤ n
    · exact good_large n h he
    obtain rfl | rfl | rfl : n = 8 ∨ n = 10 ∨ n = 12 := by omega
    · exact good8
    · exact good10
    · exact good12
  have e : (-2 : ℤ)^n = 2^n := by
    exact (Nat.even_iff.mpr he).neg_pow _
  have h := hg.solution (by omega)
  rw [e] at h
  simpa only [Exact,a,b,or_self,if_false] using h

end WangH1

theorem OMA.solution : OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1.H1 := WangH1.even_exact
