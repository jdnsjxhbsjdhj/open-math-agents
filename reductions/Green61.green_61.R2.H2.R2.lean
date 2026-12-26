import OMAReductions.R_Green61_green_61_R2

-- Reduction Green61.green_61.R2.H2.R2 of step Green61.green_61.R2.H2
-- Credit: @erubboli

/-!
A spatial localization of Green's square sumset problem. Use only roots
in (M,2M], where M=2^(bℓ). Recursively bisect the interval of possible
summands. Once an interval has length ≤ M, two sums from it cannot be
distinct squares in the root range. Otherwise charge the cross sums at
its midpoint to the two adjacent halves and recurse only on internal sums.
Every summand is charged at most once per level.

The two inputs are local incidence estimates for disjoint adjacent intervals,
separated at width M^(3/2). Only sets having more than 2^ℓ summands on
each side but combined size below M/2^ℓ need to be considered. Neither
estimate is proved here. The final argument absorbs the depth cost and the
spacing of the sampled scales to recover the integer exponent formulation.
-/

namespace OMA.R_Green61_green_61_R2_H2_R2

open Finset
open scoped Pointwise

/-- Moderate widths: M through M^(3/2). -/
def H1 : Prop := ∀ b : ℕ, 1 ≤ b → ∃ L : ℕ, ∀ ℓ ≥ L, ∀ h a : ℕ,
    b*ℓ ≤ h → 2*h ≤ 3*(b*ℓ) → ∀ A B : Finset ℕ,
    A ⊆ Ico a (a+2^h) → B ⊆ Ico (a+2^h) (a+2^h+2^h) →
    2^ℓ < A.card → 2^ℓ < B.card → 2^ℓ*(A.card+B.card) < 2^(b*ℓ) →
    #{i ∈ Ioc (2^(b*ℓ)) (2*2^(b*ℓ)) | i^2 ∈ A+B} ≤ 2^ℓ*(A.card+B.card)

/-- Larger widths through 4M². -/
def H2 : Prop := ∀ b : ℕ, 1 ≤ b → ∃ L : ℕ, ∀ ℓ ≥ L, ∀ h a : ℕ,
    3*(b*ℓ) < 2*h → h ≤ 2*(b*ℓ)+2 → ∀ A B : Finset ℕ,
    A ⊆ Ico a (a+2^h) → B ⊆ Ico (a+2^h) (a+2^h+2^h) →
    2^ℓ < A.card → 2^ℓ < B.card → 2^ℓ*(A.card+B.card) < 2^(b*ℓ) →
    #{i ∈ Ioc (2^(b*ℓ)) (2*2^(b*ℓ)) | i^2 ∈ A+B} ≤ 2^ℓ*(A.card+B.card)

lemma root_pairs (M : ℕ) (A B : Finset ℕ) :
    #{i ∈ Ioc M (2*M) | i^2 ∈ A+B} ≤ A.card*B.card := by
  have inj : Function.Injective (fun i : ℕ => i^2) := by
    intro x y he
    dsimp only at he
    nlinarith
  calc
    _ ≤ (A+B).card := card_le_card_of_injOn (fun i => i^2)
      (fun _ h => (mem_filter.mp h).2) inj.injOn
    _ ≤ _ := card_add_le

lemma short_cell {M w a : ℕ} {A : Finset ℕ} (hw : w ≤ M) (ha : A ⊆ Ico a (a+w)) :
    #{i ∈ Ioc M (2*M) | i^2 ∈ A+A} ≤ A.card := by
  let S := (Ioc M (2*M)).filter fun i => i^2 ∈ A+A
  have bounds (i : ℕ) (hi : i ∈ S) : M < i ∧ 2*a ≤ i^2 ∧ i^2 < 2*(a+w) := by
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨u,hu,v,hv,he⟩ := mem_add.mp h
    have := mem_Ico.mp (ha hu)
    have := mem_Ico.mp (ha hv)
    exact ⟨(mem_Ioc.mp hi).1,by omega,by omega⟩
  have no (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hlt : i < j) : False := by
    obtain ⟨hi',hlo,_⟩ := bounds i hi
    have hu := (bounds j hj).2.2
    have := Nat.pow_le_pow_left (show i+1 ≤ j from hlt) 2
    nlinarith
  have one : S.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    le_antisymm (le_of_not_gt (no j i hj hi)) (le_of_not_gt (no i j hi hj))
  rcases A.eq_empty_or_nonempty with h|h
  · simp [h]
  · exact one.trans (card_pos.mpr h)

/-- Recursive charging lemma, with no hypotheses on the distribution of
summands within each half. -/
lemma cells (k R : ℕ) (hR : 0 < R)
    (localBound : ∀ h a : ℕ, k ≤ h → h ≤ 2*k+2 → ∀ A B : Finset ℕ,
      A ⊆ Ico a (a+2^h) → B ⊆ Ico (a+2^h) (a+2^h+2^h) →
      #{i ∈ Ioc (2^k) (2*2^k) | i^2 ∈ A+B} ≤ R*(A.card+B.card))
    (h : ℕ) (hh : h ≤ 2*k+3) (a : ℕ) (A : Finset ℕ) (ha : A ⊆ Ico a (a+2^h)) :
    #{i ∈ Ioc (2^k) (2*2^k) | i^2 ∈ A+A} ≤ (h+1)*R*A.card := by
  induction h generalizing a A with
  | zero =>
    exact (short_cell (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le k)) ha).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  | succ h ih =>
    by_cases small : h < k
    · exact (short_cell (Nat.pow_le_pow_right (by decide : 0 < 2) small) ha).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    let B := A.filter fun x => x < a+2^h
    let C := A.filter fun x => ¬ x < a+2^h
    have hb : B ⊆ Ico a (a+2^h) := fun _ hx =>
      mem_Ico.mpr ⟨(mem_Ico.mp (ha (mem_filter.mp hx).1)).1,(mem_filter.mp hx).2⟩
    have hc : C ⊆ Ico (a+2^h) (a+2^h+2^h) := by
      intro x hx
      obtain ⟨hx,hge⟩ := mem_filter.mp hx
      have hu := (mem_Ico.mp (ha hx)).2
      rw [pow_succ] at hu
      exact mem_Ico.mpr ⟨le_of_not_gt hge,by omega⟩
    have tot : B.card + C.card = A.card := card_filter_add_card_filter_not _
    let T (X Y : Finset ℕ) := (Ioc (2^k) (2*2^k)).filter fun i => i^2 ∈ X+Y
    have sub : T A A ⊆ (T B B ∪ T C C) ∪ T B C := by
      intro i hi
      obtain ⟨hi,hs⟩ := mem_filter.mp hi
      obtain ⟨u,hu,v,hv,he⟩ := mem_add.mp hs
      have side (x : ℕ) (hx : x ∈ A) : x ∈ B ∨ x ∈ C := by
        by_cases h : x < a+2^h
        · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
        · exact Or.inr (mem_filter.mpr ⟨hx,h⟩)
      rcases side u hu with hu|hu <;> rcases side v hv with hv|hv
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,mem_add.mpr ⟨u,hu,v,hv,he⟩⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_add.mpr ⟨u,hu,v,hv,he⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_add.mpr ⟨v,hv,u,hu,(add_comm v u).trans he⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,mem_add.mpr ⟨u,hu,v,hv,he⟩⟩))
    calc
      _ ≤ ((T B B ∪ T C C) ∪ T B C).card := card_le_card sub
      _ ≤ (T B B ∪ T C C).card + (T B C).card := card_union_le _ _
      _ ≤ ((h+1)*R*B.card + (h+1)*R*C.card) + R*(B.card+C.card) :=
        add_le_add ((card_union_le _ _).trans (add_le_add (ih (by omega) _ B hb)
          (ih (by omega) _ C hc))) (localBound _ _ (by omega) (by omega) B C hb hc)
      _ = _ := by rw [← tot]; ring

lemma scale_bound (k R n : ℕ) (hR : 0 < R) (hn : 2*2^k ≤ n)
    (localBound : ∀ h a : ℕ, k ≤ h → h ≤ 2*k+2 → ∀ A B : Finset ℕ,
      A ⊆ Ico a (a+2^h) → B ⊆ Ico (a+2^h) (a+2^h+2^h) →
      R < A.card → R < B.card → R*(A.card+B.card) < 2^k →
      #{i ∈ Ioc (2^k) (2*2^k) | i^2 ∈ A+B} ≤ R*(A.card+B.card))
    (A : Finset ℕ) (cover : (Icc 1 n).image (· ^ 2) ⊆ A+A) :
    2^k ≤ (2*k+4)*R*A.card := by
  have allCells : ∀ h a : ℕ, k ≤ h → h ≤ 2*k+2 → ∀ B C : Finset ℕ,
      B ⊆ Ico a (a+2^h) → C ⊆ Ico (a+2^h) (a+2^h+2^h) →
      #{i ∈ Ioc (2^k) (2*2^k) | i^2 ∈ B+C} ≤ R*(B.card+C.card) := by
    intro h a hlo hhi B C hb hc
    by_cases hB : B.card ≤ R
    · exact (root_pairs _ B C).trans (Nat.mul_le_mul hB (Nat.le_add_left _ _))
    by_cases hC : C.card ≤ R
    · refine (root_pairs _ B C).trans ?_
      rw [mul_comm B.card]
      exact Nat.mul_le_mul hC (Nat.le_add_right _ _)
    by_cases few : R*(B.card+C.card) < 2^k
    · exact localBound h a hlo hhi B C hb hc (by omega) (by omega) few
    · refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc]
      omega
  let B := A.filter fun x => x < 2^(2*k+3)
  have hb : B ⊆ Ico 0 (0+2^(2*k+3)) := by
    intro x hx
    exact mem_Ico.mpr ⟨Nat.zero_le _,by rw [zero_add]; exact (mem_filter.mp hx).2⟩
  have sub : Ioc (2^k) (2*2^k) ⊆ (Ioc (2^k) (2*2^k)).filter fun i => i^2 ∈ B+B := by
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    obtain ⟨u,hu,v,hv,e⟩ := mem_add.mp (cover (mem_image_of_mem (fun x => x^2)
      (mem_Icc.mpr ⟨by omega,hhi.trans hn⟩)))
    have hl : i^2 < 2^(2*k+3) := by
      have hpow : (2*2^k)^2 = 2^(2*k+2) := by rw [pow_add, mul_comm 2 k, pow_mul, mul_pow]; ring
      exact (Nat.pow_le_pow_left hhi 2).trans_lt (hpow.trans_lt
        (Nat.pow_lt_pow_right (by decide) (by omega)))
    exact mem_filter.mpr ⟨hi, mem_add.mpr
      ⟨u,mem_filter.mpr ⟨hu,by omega⟩,v,mem_filter.mpr ⟨hv,by omega⟩,e⟩⟩
  have h := (card_le_card sub).trans (cells k R hR allCells _ le_rfl 0 B hb)
  rw [Nat.card_Ioc,show 2*2^k-2^k = 2^k by omega] at h
  exact h.trans (Nat.mul_le_mul_left _ (card_filter_le _ _))

lemma absorb (j b ℓ n m : ℕ) (hb : b = 4*(j+1)) (hl : 2*b+4 ≤ ℓ)
    (hn : n < 2^(b*(ℓ+1)+1)) (h : 2^(b*ℓ) ≤ (2*(b*ℓ)+4)*2^ℓ*m) :
    n^j ≤ m^(j+1) := by
  have hℓ : 1 ≤ ℓ := by omega
  have hdepth : 2*(b*ℓ)+4 ≤ 2^(2*ℓ) := by
    rw [two_mul ℓ,pow_add]
    have h0 := Nat.lt_two_pow_self (n := ℓ)
    exact le_trans (b := (2*b+4)*ℓ) (by nlinarith) (Nat.mul_le_mul (by omega) h0.le)
  have he : b*ℓ = 3*ℓ+(b-3)*ℓ := by rw [← add_mul, Nat.add_sub_of_le (by omega : 3 ≤ b)]
  have hmin : 2^((b-3)*ℓ) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(3*ℓ))
    rw [← pow_add,← he]
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    rw [show 3*ℓ=2*ℓ+ℓ by omega,pow_add]
    exact Nat.mul_le_mul_right _ hdepth
  have e : (b*(ℓ+1)+1)*j ≤ (b-3)*ℓ*(j+1) := by
    rw [show b-3=4*j+1 by omega,hb]
    have hh : 4*(j+1)+1 ≤ ℓ := by omega
    nlinarith only [Nat.mul_le_mul_right j hh,Nat.zero_le ℓ]
  refine (Nat.pow_le_pow_left hn.le j).trans (le_trans ?_ (Nat.pow_le_pow_left hmin (j+1)))
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) e

theorem main : H1 → H2 → OMA.R_Green61_green_61_R2.H2 := by
  intro h₁ h₂ j
  let b := 4*(j+1)
  have hb : 1 ≤ b := by unfold b; omega
  obtain ⟨L₁,h₁⟩ := h₁ b hb
  obtain ⟨L₂,h₂⟩ := h₂ b hb
  let L := L₁+L₂+2*b+4
  refine ⟨2^(L*b+1),?_⟩
  intro n hn A cover
  let ℓ := (Nat.log 2 n - 1)/b
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hl : L ≤ ℓ := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hlo : 2*2^(b*ℓ) ≤ n := by
    have hmul : ℓ*b ≤ Nat.log 2 n-1 := Nat.div_mul_le_self _ _
    rw [← pow_succ',mul_comm b ℓ]
    exact (Nat.pow_le_pow_right (by decide) (by omega : ℓ*b+1 ≤ Nat.log 2 n)).trans
      (Nat.pow_log_le_self _ (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hn)))
  have hhi : n < 2^(b*(ℓ+1)+1) := by
    have hh : Nat.log 2 n-1 < b*(ℓ+1) := Nat.lt_mul_div_succ _ hb
    exact Nat.lt_pow_of_log_lt (by decide) (by omega)
  unfold L at hl
  apply absorb j b ℓ n A.card rfl (by omega) hhi
  refine scale_bound _ _ n (by positivity) hlo ?_ A cover
  intro h a hk hu B C hB hC bsize csize cost
  rcases le_or_gt (2*h) (3*(b*ℓ)) with hle|hgt
  · exact h₁ ℓ (by omega) h a hk hle B C hB hC bsize csize cost
  · exact h₂ ℓ (by omega) h a hgt hu B C hB hC bsize csize cost

end OMA.R_Green61_green_61_R2_H2_R2
