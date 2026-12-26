import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1

-- Step minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H2
-- Credit: @lania980
-- uses note #3079984
-- uses note #3083418

/-!
# Factorial rook recursions and a certificate for the permanent
@lania980 with OpenAI Codex (GPT-6)

The recursion, in the spirit of @Harry-Jing's Left to Solve notes 3079984 and
3083418, treats the auxiliary columns as a formal integer parameter.
-/

namespace WangH2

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

/-- The contribution using a distinguished extra column with entries u. -/
def marked (B : Board α) (u : α → ℤ) : List α → Finset α → ℤ → ℤ
  | [], _, _ => 0
  | i :: L, S, x =>
    u i * rook B L S x + x * marked B u L S (x-1) +
      ∑ j ∈ S, B i j * marked B u L (S.erase j) x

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

end WangH2

/-!
# The row recursion agrees with the permanent

@lania980 with OpenAI Codex (GPT-6)
-/

namespace WangH2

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

end WangH2

/-!
# Block products and one shared column
@lania980 with OpenAI Codex (GPT-6)
-/

namespace WangH2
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

variable (A : Board α) (B : Board β) (u : α → ℤ) (v : β → ℤ)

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

theorem marked_right (R : List β) (S : Finset α) (T : Finset β) (x : ℤ) :
    marked (join A B) (Sum.elim u v) (R.map Sum.inr) (S.disjSum T) x =
      marked B v R T (x + S.card) := by
  induction R generalizing S T x with
  | nil => rfl
  | cons i R ih =>
    simp only [List.map_cons, marked, sum_disjSum, join, del_inl, del_inr, one_mul, ih,
      rook_right, Sum.elim_inr]
    rw [add_assoc, ← add_assoc (x * _), merge_left, ← add_assoc]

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

theorem marked_join (L : List α) (R : List β) (S : Finset α) (T : Finset β) (x : ℤ) :
    marked (join A B) (Sum.elim u v) (cat L R) (S.disjSum T) x =
      marked A u L S x * rook B R T (x + S.card - L.length + 1) +
      rook A L S x * marked B v R T (x + S.card - L.length) := by
  induction L generalizing S x with
  | nil => simp [cat, rook, marked, marked_right]
  | cons i L ih =>
    change marked (join A B) (Sum.elim u v) (.inl i :: cat L R) _ _ = _
    simp only [marked, rook, sum_disjSum, join, del_inl, zero_mul, sum_const_zero, add_zero,
      ih, rook_join, Sum.elim_inl]
    let y := x + S.card - ((i :: L).length : ℤ)
    have h : (∑ j ∈ S, A i j * (marked A u L (S.erase j) x *
        rook B R T (x + (S.erase j).card - L.length + 1) +
        rook A L (S.erase j) x * marked B v R T (x + (S.erase j).card - L.length))) =
        (∑ j ∈ S, A i j * marked A u L (S.erase j) x) * rook B R T (y+1) +
        (∑ j ∈ S, A i j * rook A L (S.erase j) x) * marked B v R T y := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [shifted_card hj, show x + ((S.card : ℤ) - 1) - L.length = y by dsimp [y]; omega]
      ring
    rw [h, show x - 1 + S.card - L.length = y by dsimp [y]; omega,
      show x + S.card - L.length = y+1 by dsimp [y]; omega]
    dsimp only [y]
    ring

/-- Appending an extra sign column and an all-positive bottom row in
the sign matrix amounts to adding this border to the board. -/
def border (A : Board α) (u : α → ℤ) : Board (α ⊕ Unit)
  | .inl i, .inl j => A i j
  | .inl i, .inr _ => u i
  | .inr _, _ => 0

theorem border_right (L : List α) (S : Finset α) (x : ℤ) :
    rook (border A u) (L.map Sum.inl) (S.disjSum ∅) x = rook A L S x := by
  induction L generalizing S x with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons, rook, sum_disjSum, del_inl, border, ih, sum_empty, add_zero]

theorem border_extra (L : List α) (S : Finset α) (x : ℤ) :
    rook (border A u) (L.map Sum.inl) (S.disjSum {()}) x =
      rook A L S x + marked A u L S x := by
  induction L generalizing S x with
  | nil => simp [rook, marked]
  | cons i L ih =>
    simp only [List.map_cons, rook, marked, sum_disjSum, del_inl, del_inr, sum_singleton,
      border, erase_singleton, ih, border_right, mul_add, sum_add_distrib]
    ring

theorem border_formula [Fintype α] (L : List α) (x : ℤ) :
    rook (border A u) (Sum.inr () :: L.map Sum.inl) univ x =
      x * (rook A L univ (x-1) + marked A u L univ (x-1)) := by
  rw [rook, ← univ_disjSum_univ, show (univ : Finset Unit) = {()} by exact univ_unique,
    border_extra]
  simp [border]

end WangH2

/-!
# Triangular boards with a distinguished column
@lania980 with OpenAI Codex (GPT-6)

In the row order used here, the ordinary columns still unavailable to a row
are precisely the labels of the subsequent rows. Only the number of available
ordinary columns needs to be remembered, together with two flags recording use
of the distinguished column and of the shared column.
-/

namespace WangH2
open Finset
variable {α : Type} [DecidableEq α]

def Ramp (B : Board α) (z : α) : List α → Prop
  | [] => True
  | i :: L => L.Nodup ∧ z ∉ L ∧
      (∀ j, j ≠ z → B i j = if j ∈ L then 0 else 1) ∧ Ramp B z L

/-- Count without the shared column. The flag d is one if the
distinguished column is still available. -/
def plain (w : α → ℤ) : List α → ℤ → ℤ → ℤ
  | [], _, _ => 1
  | i :: L, d, x => x * plain w L d x + d * w i * plain w L 0 (x+1)

/-- Count the terms using the shared column once. -/
def shared (w u : α → ℤ) : List α → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | i :: L, d, x =>
    u i * plain w L d (x+1) + x * shared w u L d x + d * w i * shared w u L 0 (x+1)

private def flag (z : α) (S : Finset α) : ℤ := if z ∈ S then 1 else 0

private def quota (z : α) (L : List α) (S : Finset α) (x : ℤ) : ℤ :=
  x + S.card - flag z S - L.length + 1

private theorem ramp_sum {B : Board α} {z i : α} {L : List α} {S : Finset α}
    (h : Ramp B z (i::L)) (hs : ∀ j ∈ L, j ∈ S)
    (F : α → ℤ) (q r : ℤ) (a : ∀ j ∈ S, j ≠ z → j ∉ L → F j = q)
    (b : z ∈ S → F z = r) :
    (∑ j ∈ S, B i j * F j) =
      ((S.card : ℤ) - flag z S - L.length) * q + flag z S * B i z * r := by
  rw [Ramp] at h
  obtain ⟨hn,hz,hB,_⟩ := h
  have eq : (∑ j ∈ S, B i j * F j) =
      ∑ j ∈ S, (q - (if j ∈ L then q else 0) + if j = z then B i z * r - q else 0) := by
    refine sum_congr rfl fun j hj => ?_
    by_cases e : j = z
    · subst j
      simp [b hj,hz]
    · rw [hB j e,if_neg e]
      by_cases hj' : j ∈ L
      · simp [hj']
      · simp [hj',a j hj e hj']
  have hL : S.filter (fun j => j ∈ L) = L.toFinset := by
    ext j
    simp only [mem_filter, List.mem_toFinset]
    exact and_iff_right_of_imp (hs j)
  rw [eq, sum_add_distrib, sum_sub_distrib, ← sum_filter, hL, sum_const, sum_const,
    List.toFinset_card_of_nodup hn, nsmul_eq_mul, nsmul_eq_mul,
    sum_ite_eq' S z (fun _ => B i z * r - q)]
  unfold flag
  split <;> ring

private theorem ramp_rec {B : Board α} {z : α} (u : α → ℤ)
    (L : List α) (S : Finset α) (x : ℤ) (h : Ramp B z L) (hs : ∀ j ∈ L.tail, j ∈ S) :
    rook B L S x = plain (fun i => B i z) L (flag z S) (quota z L S x) ∧
    marked B u L S x = shared (fun i => B i z) u L (flag z S) (quota z L S x) := by
  induction L generalizing S x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i L ih =>
    let d := flag z S
    let y := quota z (i::L) S x
    let w := fun j => B j z
    have hL := h
    rw [Ramp] at hL
    have sub : ∀ j ∈ L, j ∈ S := hs
    have avail : ∀ j ∈ L.tail, j ∈ S := fun j hj => sub j (List.mem_of_mem_tail hj)
    have e := ih S (x-1) hL.2.2.2 avail
    have e' := ih S x hL.2.2.2 avail
    have hy : y = x + ((S.card : ℤ) - flag z S - L.length) := by dsimp [y,quota]; omega
    rw [show quota z L S (x-1) = y by dsimp [y,quota]; omega] at e
    rw [show quota z L S x = y+1 by dsimp [y,quota]; omega] at e'
    have erase (j : α) (_hj : j ∈ S) (hn : j ∉ L) :
        rook B L (S.erase j) x =
          plain w L (flag z (S.erase j)) (quota z L (S.erase j) x) ∧
        marked B u L (S.erase j) x =
          shared w u L (flag z (S.erase j)) (quota z L (S.erase j) x) := by
      refine ih _ _ hL.2.2.2 fun k hk => mem_erase.mpr ⟨?_,avail k hk⟩
      exact fun ek => hn (ek ▸ List.mem_of_mem_tail hk)
    have other (j : α) (hj : j ∈ S) (hjz : j ≠ z) (hn : j ∉ L) :
        rook B L (S.erase j) x = plain w L d y ∧
        marked B u L (S.erase j) x = shared w u L d y := by
      have hd : flag z (S.erase j) = d := by simp [flag,d,Ne.symm hjz]
      have he := erase j hj hn
      have hq : quota z L (S.erase j) x = y := by
        unfold quota
        rw [hd,shifted_card hj]
        dsimp [d,y,quota]
        omega
      rwa [hq,hd] at he
    have spec (hz : z ∈ S) :
        rook B L (S.erase z) x = plain w L 0 (y+1) ∧
        marked B u L (S.erase z) x = shared w u L 0 (y+1) := by
      have he := erase z hz hL.2.1
      have hd : flag z (S.erase z) = 0 := by simp [flag]
      have hq : quota z L (S.erase z) x = y+1 := by
        unfold quota
        rw [hd,shifted_card hz]
        dsimp [y,quota]
        simp [flag,hz]
        ring
      rwa [hq,hd] at he
    have rp := ramp_sum h sub (fun j => rook B L (S.erase j) x)
      (plain w L d y) (plain w L 0 (y+1))
      (fun j hj hjz hn => (other j hj hjz hn).1) (fun hz => (spec hz).1)
    have rm := ramp_sum h sub (fun j => marked B u L (S.erase j) x)
      (shared w u L d y) (shared w u L 0 (y+1))
      (fun j hj hjz hn => (other j hj hjz hn).2) (fun hz => (spec hz).2)
    change rook B (i::L) S x = plain w (i::L) d y ∧
      marked B u (i::L) S x = shared w u (i::L) d y
    rw [rook,marked,rp,rm,e.1,e.2,e'.1,plain,shared]
    dsimp only [w,d]
    rw [hy]
    constructor <;> ring

theorem ramp_spec [Fintype α] {B : Board α} {z : α} (u : α → ℤ)
    {L : List α} (h : Ramp B z L) (hl : Fintype.card α = L.length) (x : ℤ) :
    rook B L univ x = plain (fun i => B i z) L 1 x ∧
    marked B u L univ x = shared (fun i => B i z) u L 1 x := by
  have e := ramp_rec u L univ x h (fun j _ => mem_univ _)
  have eq : quota z L univ x = x := by
    simp [quota,flag,hl]
    ring
  simpa [eq, show flag z univ = 1 by simp [flag]] using e

end WangH2

/-!
# A composable condition for the odd-order construction
@lania980 with OpenAI Codex (GPT-6)
-/

namespace WangH2
open Finset
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

/-- The marked-column equation is arranged to telescope when two
blocks are joined. The parameter t is multiplicative. -/
structure Seed (α : Type) [DecidableEq α] [Fintype α] (t : ℤ) where
  B : Board α
  u : α → ℤ
  L : List α
  p : α → ℤ
  nodup : L.Nodup
  full : ∀ i, i ∈ L
  board : ∀ i j, B i j = 0 ∨ B i j = 1
  col : ∀ i, u i = 0 ∨ u i = 1
  base : rook B L univ (-1) = 1
  step : ∀ x : ℤ, 4*x * marked B u L univ (x-1) =
    (2*x+1) * (rook B L univ x - rook B L univ (x-1))
  unit : (Matrix.of B).det = 1
  row : ∀ j, ∑ i, p i * B i j = 1
  mass : ∑ i, p i = 1 - t
  mark : 2 * (∑ i, p i * u i) = 1 - t

theorem full_length (L : List α) (hn : L.Nodup) (ha : ∀ i, i ∈ L) :
    (univ : Finset α).card = L.length := by
  have h : L.toFinset = univ := by ext i; simp [ha]
  rw [← h,List.toFinset_card_of_nodup hn]

variable {s t : ℤ}

theorem Seed.len (a : Seed α s) : (univ : Finset α).card = a.L.length :=
  full_length _ a.nodup a.full

theorem Seed.prod_rook (a : Seed α s) (b : Seed β t) (x : ℤ) :
    rook (join a.B b.B) (cat a.L b.L) univ x =
      rook a.B a.L univ x * rook b.B b.L univ x := by
  rw [← univ_disjSum_univ, rook_join, a.len, add_sub_cancel_right]

theorem Seed.prod_marked (a : Seed α s) (b : Seed β t) (x : ℤ) :
    marked (join a.B b.B) (Sum.elim a.u b.u) (cat a.L b.L) univ x =
      marked a.B a.u a.L univ x * rook b.B b.L univ (x+1) +
      rook a.B a.L univ x * marked b.B b.u b.L univ x := by
  rw [← univ_disjSum_univ, marked_join, a.len, add_sub_cancel_right]

def Seed.product (a : Seed α s) (b : Seed β t) : Seed (α ⊕ β) (s*t) where
  B := join a.B b.B
  u := Sum.elim a.u b.u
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
  col := by rintro (i|i); exact a.col i; exact b.col i
  base := by rw [a.prod_rook b, a.base, b.base, one_mul]
  step := by
    intro x
    rw [a.prod_marked b, a.prod_rook b, a.prod_rook b, sub_add_cancel,
      mul_add, ← mul_assoc, a.step, mul_left_comm (4*x), b.step]
    ring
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
  mark := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← mul_sum]
    rw [mul_add, mul_left_comm 2, a.mark, b.mark]
    ring

def Seed.signs (a : Seed α s) := Matrix.of (sign (border a.B a.u))

theorem Seed.is_sign (a : Seed α s) :
    ∀ i j, a.signs i j = 1 ∨ a.signs i j = -1 := by
  rintro (i|i) (j|j)
  · rcases a.board i j with e | e <;> simp [signs, sign, border, e]
  · rcases a.col i with e | e <;> simp [signs, sign, border, e]
  · simp [signs, sign, border]
  · simp [signs, sign, border]

theorem Seed.per (a : Seed α s) : a.signs.permanent = (-2 : ℤ)^Fintype.card α := by
  let L : List (α ⊕ Unit) := Sum.inr () :: a.L.map Sum.inl
  have hn : L.Nodup := List.nodup_cons.mpr ⟨by simp, a.nodup.map Sum.inl_injective⟩
  have hf : ∀ i, i ∈ L := by rintro (i|⟨⟩) <;> simp [L,a.full]
  let G := fun x : ℤ => (2*x-1) * rook a.B a.L univ (x-1)
  have hg : Stable G := by
    intro m x y e
    exact (((Int.ModEq.refl _).mul e).sub (Int.ModEq.refl _)).mul
      (rook_stable _ _ _ (e.sub (Int.ModEq.refl _)))
  have he : ∀ x, 4 * rook (border a.B a.u) L univ x = G x + G (x+1) := by
    intro x
    dsimp only [L,G]
    rw [border_formula, add_sub_cancel_right]
    linarith only [a.step x]
  have h := rook_eval _ _ _ (full_length _ hn hf) 4 _ hg he
  rw [ways_permanent _ _ hn hf] at h
  have hl : L.length = Fintype.card α + 1 := by
    simpa [L] using congrArg Nat.succ a.len.symm
  have hz : G 0 = -1 := by simp [G,a.base]
  rw [hl,pow_succ,hz] at h
  unfold signs
  linarith only [h]

theorem Seed.det (a : Seed α 1) : a.signs.det = (-2 : ℤ)^Fintype.card α := by
  let J : Matrix Unit α ℤ := Matrix.of fun _ _ => 1
  let V : Matrix α Unit ℤ := Matrix.of fun i _ => 1 - 2*a.u i
  let U := Matrix.replicateCol Unit a.u
  let P := Matrix.replicateRow Unit a.p
  have hc : a.signs = Matrix.fromBlocks (Matrix.of (sign a.B)) V J 1 := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · rfl
    · simp [signs, sign, border]
  have hp : P * Matrix.of a.B = J := by
    ext i j
    simpa [P,J,Matrix.mul_apply] using a.row j
  have hm : ∑ i, a.p i * a.u i = 0 := by linarith [a.mark]
  have hr : (1 - U * P).det = 1 := by
    rw [Matrix.det_one_sub_mul_comm, Matrix.det_unique]
    simp [U,P,Matrix.mul_apply,hm]
  have h : Matrix.of (sign a.B) - V * J = (-2 : ℤ) • ((1 - U * P) * Matrix.of a.B) := by
    rw [sub_mul, one_mul, Matrix.mul_assoc, hp]
    ext i j
    simp [sign, V, J, U, Matrix.mul_apply]
    ring
  rw [hc, Matrix.det_fromBlocks_one₂₂, h, Matrix.det_smul, Matrix.det_mul, hr, a.unit]
  ring

end WangH2

/-!
# Four- and eight-row blocks
@lania980 with OpenAI Codex (GPT-6)

Both row and column orders are reversed within the triangular boards
compared with the paper. The distinguished column therefore comes first.
-/

namespace WangH2
open Finset

def stripe {n : ℕ} (i : Fin n) : ℤ := if i.val % 4 < 2 then 1 else 0

def triangle {n : ℕ} (i j : Fin n) : ℤ :=
  if j.val = 0 then stripe i else if j ≤ i then 1 else 0

def ends {n : ℕ} (i : Fin n) : ℤ := if i.val = 0 ∨ i.val + 1 = n then 1 else 0

theorem triangle_det (n : ℕ) : (Matrix.of (@triangle n)).det = 1 := by
  have ht : (Matrix.of (@triangle n)).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hne : j.val ≠ 0 := by omega
    simp [triangle,hne,not_le_of_gt h]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply prod_eq_one
  intro i _
  by_cases h : i.val = 0
  · simp [triangle,h,stripe]
  · simp [triangle,h]

def mkTriangle {n : ℕ} [NeZero n] (L : List (Fin n)) (hn : L.Nodup)
    (ha : ∀ i, i ∈ L) (hl : Fintype.card (Fin n) = L.length)
    (hr : Ramp triangle 0 L)
    (hm : ∑ i : Fin n, ends i = 2)
    (he : ∑ i : Fin n, ends i * stripe i = 1)
    (hb : ∀ j, ∑ i : Fin n, ends i * triangle i j = 1)
    (hz : plain stripe L 1 (-1) = 1)
    (hs : ∀ x : ℤ, 4*x * shared stripe stripe L 1 (x-1) =
      (2*x+1) * (plain stripe L 1 x - plain stripe L 1 (x-1))) :
    Seed (Fin n) (-1) where
  B := triangle
  u := stripe
  L := L
  p := ends
  nodup := hn
  full := ha
  board := by
    intro i j
    simp only [triangle,stripe]
    split_ifs <;> simp
  col := by
    intro i
    unfold stripe
    split <;> simp
  base := by
    rw [(ramp_spec stripe hr hl _).1]
    simpa [triangle] using hz
  step := by
    intro x
    rw [(ramp_spec stripe hr hl _).2, (ramp_spec stripe hr hl _).1, (ramp_spec stripe hr hl _).1]
    simpa [triangle] using hs x
  unit := triangle_det _
  row := hb
  mass := by rw [hm]; norm_num
  mark := by rw [he]; norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
def block4 : Seed (Fin 4) (-1) := by
  refine mkTriangle [0,1,2,3] (by decide) (by decide) (by simp) ?_
    (by decide) (by decide) (by decide) (by decide) ?_
  · simp only [Ramp]
    repeat' apply And.intro
    all_goals decide
  · intro x
    simp only [shared,plain]
    norm_num [stripe]
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
def block8 : Seed (Fin 8) (-1) := by
  refine mkTriangle [0,1,2,3,4,5,6,7] (by decide) (by decide) (by simp) ?_
    (by decide) (by decide) (by decide) (by decide) ?_
  · simp only [Ramp]
    repeat' apply And.intro
    all_goals decide
  · intro x
    simp only [shared,plain]
    norm_num [stripe]
    ring

end WangH2

/-!
# Wang's question for all orders congruent to one modulo four
@lania980 with OpenAI Codex (GPT-6)

Reference: https://lefttosolve.com/p/minc-wang-nonsingular-sign-matrices-per-eq-det

The main result is WangH2.four_mul_add_one. WangH2.minc_mod_one spells out the
restricted Left to Solve statement using exactly the original matrix types.
-/

namespace WangH2
open Finset

theorem permanent_reindex {α β : Type} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (e : α ≃ β) (A : Matrix α α ℤ) :
    (Matrix.reindex e e A).permanent = A.permanent := by
  symm
  unfold Matrix.permanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply]

def Attained (n : ℕ) (z : ℤ) : Prop :=
  ∃ C : Matrix (Fin n) (Fin n) ℤ,
    (∀ i j, C i j = 1 ∨ C i j = -1) ∧ C.permanent = z ∧ C.det = z

theorem attained_of {α : Type} [DecidableEq α] [Fintype α] {n : ℕ} {z : ℤ}
    (h : Fintype.card α = n) (A : Matrix α α ℤ) (hs : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hp : A.permanent = z) (hd : A.det = z) : Attained n z := by
  let e := Fintype.equivFinOfCardEq h
  exact ⟨Matrix.reindex e e A, fun i j => hs (e.symm i) (e.symm j),
    (permanent_reindex e A).trans hp, (Matrix.det_reindex_self e A).trans hd⟩

private def small (i j : Fin 4) : ℤ :=
  if i = j ∨ i.val = j.val + 2 then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem five : Attained 5 16 := by
  let A := Matrix.of (sign (border small (fun _ => 0)))
  refine attained_of (by simp) A ?_ ?_ ?_
  · change ∀ i j, sign (border small (fun _ => 0)) i j = 1 ∨
      sign (border small (fun _ => 0)) i j = -1
    decide
  · let L : List (Fin 4 ⊕ Unit) := [.inl 0, .inl 1, .inl 2, .inl 3, .inr ()]
    dsimp only [A]
    have hL : ∀ i, i ∈ L := by
      rintro (i|⟨⟩)
      · simp [L]
        omega
      · simp [L]
    rw [← ways_permanent _ L (by decide) hL]
    decide
  · let V : Matrix (Fin 4) Unit ℤ := Matrix.of fun _ _ => 1
    let J : Matrix Unit (Fin 4) ℤ := Matrix.of fun _ _ => 1
    have eq : A = Matrix.fromBlocks (Matrix.of (sign small)) V J 1 := by
      ext (i|i) (j|j) <;> simp [A,sign,border,V,J]
    have he : Matrix.of (sign small) - V * J = (-2 : ℤ) • Matrix.of small := by
      ext i j
      simp [V,J,sign,Matrix.mul_apply]
    have tri : (Matrix.of small).IsLowerTriangular := by
      intro i j h
      change i < j at h
      simp [small,ne_of_lt h,show i.val ≠ j.val + 2 by omega]
    rw [eq, Matrix.det_fromBlocks_one₂₂, he, Matrix.det_smul,
      Matrix.det_of_isLowerTriangular _ tri]
    norm_num [small]

private def HasSeed (k : ℕ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (_ : Fintype α),
    Fintype.card α = 4*k ∧ Nonempty (Seed α 1)

private theorem hasSeed (k : ℕ) : HasSeed (k+2) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    exact ⟨Fin 4 ⊕ Fin 4, inferInstance, inferInstance, by simp,
      ⟨block4.product block4⟩⟩
  | one =>
    exact ⟨Fin 4 ⊕ Fin 8, inferInstance, inferInstance, by simp,
      ⟨block4.product block8⟩⟩
  | more n ih _ =>
    obtain ⟨α,_,_,hc,⟨A⟩⟩ := ih
    let D : Seed (Fin 4 ⊕ Fin 4) 1 := block4.product block4
    exact ⟨α ⊕ (Fin 4 ⊕ Fin 4), inferInstance, inferInstance,
      by simp [hc]; omega, ⟨A.product D⟩⟩

theorem four_mul_add_one (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : Matrix (Fin (4*k+1)) (Fin (4*k+1)) ℤ,
      (∀ i j, C i j = 1 ∨ C i j = -1) ∧
      C.permanent = 2^(4*k) ∧ C.det = 2^(4*k) := by
  change Attained (4*k+1) (2^(4*k))
  by_cases e : k = 1
  · subst k
    exact five
  have hs : HasSeed k := by
    convert hasSeed (k-2) using 1
    omega
  obtain ⟨α,_,_,hc,⟨A⟩⟩ := hs
  have hv : (-2 : ℤ)^Fintype.card α = 2^(4*k) := by
    rw [hc,pow_mul,pow_mul]
    norm_num
  exact attained_of (by simp [hc]) A.signs A.is_sign (A.per.trans hv) (A.det.trans hv)

theorem minc_mod_one (n : ℕ) (h : 5 ≤ n) (hc : n % 4 = 1) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ |A.permanent| = |A.det| := by
  obtain ⟨k,hk,rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ n = 4*k+1 := ⟨n/4, by omega, by omega⟩
  obtain ⟨C,hs,hp,hd⟩ := four_mul_add_one k hk
  exact ⟨C,hs,by rw [hd]; exact pow_ne_zero _ (by decide), by rw [hp,hd]⟩

end WangH2

theorem OMA.solution : OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1.H2 := WangH2.four_mul_add_one
