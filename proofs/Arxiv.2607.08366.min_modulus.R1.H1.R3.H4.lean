import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R3
import Mathlib

-- Credit: @bigdegenenergy
-- Adapted from Robert Renneson, with proofs developed by GPT-6.3 Astra.
-- https://github.com/sidequestbob/fonollosa-minimum-modulus
-- SPDX-License-Identifier: Apache-2.0
-- Combined the listed modules and specialized the conclusion to odd moduli.

namespace AdaptedCenters
-- Adapted from FormalRows/Uniform.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

open scoped Classical in
def ind (p : Prop) : ℚ := if p then 1 else 0

@[simp] theorem ind_true {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem ind_false {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p <;> simp [hp]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases hp : p <;> simp [hp]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg q

section Mean
variable {Ω ι : Type*} [Fintype Ω]

def mean (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω

def prob (E : Ω → Prop) : ℚ := mean (fun ω => ind (E ω))

theorem mean_mono {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) (by positivity)

@[simp] theorem mean_const [Nonempty Ω] (q : ℚ) : mean (fun _ : Ω => q) = q := by
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ q hc]

theorem mean_sum (s : Finset ι) (f : ι → Ω → ℚ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

theorem mean_add (f g : Ω → ℚ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : Ω → ℚ) :
    mean (fun ω => f ω - g ω) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_mul (q : ℚ) (f : Ω → ℚ) :
    mean (fun ω => q * f ω) = q * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem prob_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by rw [show E = F from funext (fun ω => propext (h ω))]

theorem prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := mean_mono (fun ω => ind_mono (h ω))

theorem prob_nonneg (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob mean
  exact div_nonneg (sum_nonneg (fun _ _ => ind_nonneg _)) (by positivity)

@[simp] theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  simp [prob]

theorem prob_le_sum {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω → ∃ i ∈ s, F i ω) : prob E ≤ ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  apply mean_mono
  intro ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := h ω hω
    exact (ind_mono (fun _ => hF)).trans (single_le_sum (f := fun j => ind (F j ω))
      (fun _ _ => ind_nonneg _) hi)
  · rw [ind_false hω]
    exact sum_nonneg (fun _ _ => ind_nonneg _)

theorem prob_partition {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
    (h : ∀ ω, E ω ↔ ∃ i ∈ s, F i ω)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    prob E = ∑ i ∈ s, prob (F i) := by
  unfold prob
  rw [← mean_sum]
  congr 1
  funext ω
  by_cases hω : E ω
  · obtain ⟨i,hi,hF⟩ := (h ω).mp hω
    rw [sum_eq_single_of_mem i hi, ind_true hω, ind_true hF]
    intro j hj hji
    exact ind_false (fun hFj => hji (unique ω j hj i hi hFj hF))
  · rw [ind_false hω]
    exact (sum_eq_zero (fun i hi => ind_false (fun hFi => hω ((h ω).mpr ⟨i,hi,hFi⟩)))).symm

theorem prob_disjoint_sum_le [Nonempty Ω] (s : Finset ι) (F : ι → Ω → Prop)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    ∑ i ∈ s, prob (F i) ≤ 1 := by
  rw [← prob_partition (E := fun ω => ∃ i ∈ s, F i ω) s F (fun _ => Iff.rfl) unique,
    ← prob_true (Ω := Ω)]
  exact prob_mono fun _ _ => trivial

end Mean

abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

variable {α : Type*} [Fintype α] [DecidableEq α]

instance rankingNonempty (α : Type*) [Fintype α] : Nonempty (Ranking α) :=
  ⟨Fintype.equivFin α⟩

def flipAt (x y : α) (σ : Ranking α) : Ranking α := (Equiv.swap x y).trans σ

@[simp] theorem flipAt_apply (x y z : α) (σ : Ranking α) :
    flipAt x y σ z = σ (Equiv.swap x y z) := rfl

@[simp] theorem flipAt_twice (x y : α) (σ : Ranking α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext i
  simp

theorem prob_flip (x y : α) (E : Ranking α → Prop) :
    prob (fun σ => E (flipAt x y σ)) = prob E := by
  let e : Equiv.Perm (Ranking α) :=
    ⟨flipAt x y, flipAt x y, flipAt_twice x y, flipAt_twice x y⟩
  unfold prob mean
  exact congrArg (fun q : ℚ => q / Fintype.card (Ranking α))
    (Equiv.sum_comp e (fun σ => ind (E σ)))

omit [Fintype α] in
theorem swap_mem {x y : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) {z : α}
    (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
  by_cases h : z = x
  · simpa [h] using hy
  by_cases k : z = y
  · simpa [k] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne h k]

def Stable (S : Finset α) (E : Ranking α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ σ, E (flipAt x y σ) ↔ E σ

theorem Stable.mono {S T : Finset α} {E : Ranking α → Prop}
    (h : Stable S E) (ht : T ⊆ S) : Stable T E :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem Stable.and {S : Finset α} {E F : Ranking α → Prop}
    (he : Stable S E) (hf : Stable S F) : Stable S (fun σ => E σ ∧ F σ) :=
  fun x hx y hy σ => and_congr (he x hx y hy σ) (hf x hx y hy σ)

def Extreme (first : Bool) (σ : Ranking α) (S : Finset α) (x : α) : Prop :=
  ∀ y ∈ S, if first then σ x ≤ σ y else σ y ≤ σ x

omit [DecidableEq α] in
theorem extreme_exists (first : Bool) (σ : Ranking α) (S : Finset α) (hne : S.Nonempty) :
    ∃ x ∈ S, Extreme first σ S x := by
  cases first
  · simpa [Extreme] using S.exists_max_image (fun x => σ x) hne
  · simpa [Extreme] using S.exists_min_image (fun x => σ x) hne

omit [DecidableEq α] in
theorem extreme_unique {first : Bool} {σ : Ranking α} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (ex : Extreme first σ S x) (ey : Extreme first σ S y) :
    x = y := by
  have h := ex y hy
  have k := ey x hx
  apply σ.injective
  cases first <;> simp only [Bool.false_eq_true, if_false, if_true] at h k
  · exact le_antisymm k h
  · exact le_antisymm h k

theorem extreme_flip {first : Bool} {x y z : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S)
    (σ : Ranking α) :
    Extreme first (flipAt x y σ) S z ↔ Extreme first σ S (Equiv.swap x y z) := by
  constructor
  · intro h t ht
    simpa only [flipAt_apply, Equiv.swap_apply_self] using h _ (swap_mem hx hy ht)
  · intro h t ht
    exact h _ (swap_mem hx hy ht)

theorem extreme_stable {x : α} {S T : Finset α} (hT : T ⊆ S) (hx : x ∉ T)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hxz : x ≠ z := fun e => hx (e.symm ▸ hz)
  change Extreme first (flipAt y z σ) S x ↔ Extreme first σ S x
  rw [extreme_flip (hT hy) (hT hz), Equiv.swap_apply_of_ne_of_ne hxy hxz]

theorem extreme_stable_off {x : α} {S T : Finset α} (hx : x ∈ S) (hd : Disjoint T S)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have fixed (u : α) (hu : u ∈ S) : flipAt y z σ u = σ u := by
    have ne (v : α) (hv : v ∈ T) : u ≠ v :=
      fun h => disjoint_left.mp hd hv (h ▸ hu)
    rw [flipAt_apply, Equiv.swap_apply_of_ne_of_ne (ne y hy) (ne z hz)]
  unfold Extreme
  exact forall_congr' (fun u => forall_congr' (fun hu => by rw [fixed x hx, fixed u hu]))

theorem prob_extreme {S : Finset α} {x : α} {E : Ranking α → Prop}
    (he : Stable S E) (first : Bool) (hx : x ∈ S) :
    (S.card : ℚ) * prob (fun σ => E σ ∧ Extreme first σ S x) = prob E := by
  let F (u : α) (σ : Ranking α) := E σ ∧ Extreme first σ S u
  have same (y : α) (hy : y ∈ S) : prob (F y) = prob (F x) := by
    rw [← prob_flip x y (F y)]
    apply prob_congr
    intro σ
    unfold F
    rw [he x hx y hy, extreme_flip hx hy, Equiv.swap_apply_right]
  have partition := prob_partition (E := E) S F (by
    intro σ
    constructor
    · intro h
      obtain ⟨u,hu,hu'⟩ := extreme_exists first σ S ⟨x,hx⟩
      exact ⟨u,hu,h,hu'⟩
    · rintro ⟨u,_,h,_⟩
      exact h) (fun _ _ hi _ hj hf hg => extreme_unique hi hj hf.2 hg.2)
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul] at partition
  exact partition.symm

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Permutation.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def cost (p q : ℕ) : ℚ := 1 / ((p+q).choose p : ℚ)
def mass (p q : ℕ) : ℚ := 1 / (2 : ℚ)^(p+q)
def ratio (p q : ℕ) : ℚ := ((p+q).choose p : ℚ) / 2^(p+q)

theorem choose_pos (p q : ℕ) : (0 : ℚ) < (p+q).choose p := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)

theorem cost_pos (p q : ℕ) : 0 < cost p q :=
  div_pos one_pos (choose_pos p q)

theorem mass_pos (p q : ℕ) : 0 < mass p q := by
  unfold mass
  positivity

theorem ratio_mul_cost (p q : ℕ) : ratio p q * cost p q = mass p q := by
  have hc := (choose_pos p q).ne'
  unfold ratio cost mass
  field_simp

variable {α ι : Type*}

def Crossing (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ P i, x ∈ Q j

theorem Crossing.mono {s t : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (ht : t ⊆ s) : Crossing t P Q :=
  fun i hi j hj => h i (ht hi) j (ht hj)

theorem Crossing.symm {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) : Crossing s Q P := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h j hj i hi hne.symm
  exact ⟨x,hy,hx⟩

theorem Crossing.strip [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (U : Finset α)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ Q j → x ∉ U) :
    Crossing s (fun i => P i \ U) (fun i => Q i \ U) := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h i hi j hj hne
  have no := hu i hi j hj x hx hy
  exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩,mem_sdiff.mpr ⟨hy,no⟩⟩

variable [Fintype α]

def Sep (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, σ x < σ y

theorem Sep.mono {σ : Ranking α} {P Q P' Q' : Finset α}
    (h : Sep σ P Q) (hl : P' ⊆ P) (hr : Q' ⊆ Q) : Sep σ P' Q' :=
  fun x hx y hy => h x (hl hx) y (hr hy)

theorem Crossing.unique_sep {s : Finset ι} {P Q : ι → Finset α} (h : Crossing s P Q)
    (σ : Ranking α) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
    (h1 : Sep σ (P i) (Q i)) (h2 : Sep σ (P j) (Q j)) : i = j := by
  by_contra ne
  obtain ⟨x,hx,hy⟩ := h i hi j hj ne
  obtain ⟨y,hz,hw⟩ := h j hj i hi (Ne.symm ne)
  exact lt_asymm (h1 x hx y hw) (h2 y hz x hy)

variable [DecidableEq α]

theorem sep_stable {S P Q : Finset α} (hp : S ⊆ P ∨ Disjoint S P)
    (hq : S ⊆ Q ∨ Disjoint S Q) : Stable S (fun σ => Sep σ P Q) := by
  intro x hx y hy σ
  have good (A : Finset α) (ha : S ⊆ A ∨ Disjoint S A) {z : α} (hz : z ∈ A) :
      Equiv.swap x y z ∈ A := by
    rcases ha with h | h
    · exact swap_mem (h hx) (h hy) hz
    · have hne (u : α) (hu : u ∈ S) : z ≠ u :=
        fun e => disjoint_left.mp h hu (e ▸ hz)
      rwa [Equiv.swap_apply_of_ne_of_ne (hne _ hx) (hne _ hy)]
  have step (τ : Ranking α) (h : Sep τ P Q) : Sep (flipAt x y τ) P Q :=
    fun a ha b hb => h _ (good _ hp ha) _ (good _ hq hb)
  exact ⟨fun h => by simpa only [flipAt_twice] using step _ h, step σ⟩

private theorem sep_first_iff {σ : Ranking α} {P Q : Finset α} (hd : Disjoint P Q)
    (hne : P.Nonempty) :
    Sep σ P Q ↔ ∃ x ∈ P, Extreme true σ (P ∪ Q) x ∧ Sep σ (P.erase x) Q := by
  constructor
  · intro h
    obtain ⟨x,hx,hmin⟩ := P.exists_min_image (fun x => σ x) hne
    refine ⟨x,hx,?_,h.mono (erase_subset _ _) (Subset.refl _)⟩
    intro y hy
    simp only [if_true]
    rcases mem_union.mp hy with hy | hy
    · exact hmin y hy
    · exact (h x hx y hy).le
  · rintro ⟨x,hx,e,h⟩ a ha b hb
    by_cases hax : a = x
    · subst a
      have le : σ x ≤ σ b := e b (mem_union_right _ hb)
      exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ hb))
    · exact h a (mem_erase.mpr ⟨hax,ha⟩) b hb

private theorem choose_step {p : ℕ} (h : p ≠ 0) (q : ℕ) :
    (p : ℚ) * (p+q).choose p =
    ((p+q : ℕ) : ℚ) * (p-1+q).choose (p-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  norm_cast
  rw [Nat.succ_sub_one, Nat.succ_add, mul_comm, ← Nat.add_one_mul_choose_eq]

theorem prob_sep_mul_of_stable (P Q : Finset α) (E : Ranking α → Prop)
    (hd : Disjoint P Q) (hE : Stable (P ∪ Q) E) :
    ((P.card+Q.card).choose P.card : ℚ) * prob (fun σ => E σ ∧ Sep σ P Q) = prob E := by
  induction P using Finset.strongInductionOn generalizing E with
  | _ P ih =>
    by_cases hn : P = ∅
    · simp [hn, Sep]
    have hne := nonempty_iff_ne_empty.mpr hn
    have hc := card_pos.mpr hne
    let U := P ∪ Q
    let B (x : α) (σ : Ranking α) := E σ ∧ Extreme true σ U x
    let F (x : α) (σ : Ranking α) := B x σ ∧ Sep σ (P.erase x) Q
    have partition :
        prob (fun σ => E σ ∧ Sep σ P Q) = ∑ x ∈ P, prob (F x) := by
      apply prob_partition
      · intro σ
        rw [sep_first_iff hd hne]
        constructor
        · rintro ⟨e,x,hx,a,b⟩
          exact ⟨x,hx,⟨e,a⟩,b⟩
        · rintro ⟨x,hx,⟨e,a⟩,b⟩
          exact ⟨e,x,hx,a,b⟩
      · intro σ x hx y hy a b
        exact extreme_unique (mem_union_left _ hx) (mem_union_left _ hy) a.1.2 b.1.2
    have count (x : α) (hx : x ∈ P) :
        ((P.card+Q.card : ℕ) : ℚ) * (((P.card-1+Q.card).choose (P.card-1) : ℚ) *
          prob (F x)) = prob E := by
      have sub : P.erase x ∪ Q ⊆ U := union_subset_union (erase_subset _ _) (Subset.refl _)
      have off : x ∉ P.erase x ∪ Q := by simp [disjoint_left.mp hd hx]
      have stable : Stable (P.erase x ∪ Q) (B x) :=
        (hE.mono sub).and (extreme_stable sub off true)
      have h := ih (P.erase x) (erase_ssubset hx) (B x)
        (hd.mono_left (erase_subset _ _)) stable
      rw [card_erase_of_mem hx] at h
      unfold F
      rw [h, ← card_union_of_disjoint hd]
      exact prob_extreme hE true (mem_union_left _ hx)
    apply mul_left_cancel₀ (show (P.card : ℚ) ≠ 0 by positivity)
    rw [partition, ← mul_assoc, choose_step hc.ne', mul_assoc, mul_sum]
    simp_rw [mul_sum]
    rw [sum_congr rfl count, sum_const, nsmul_eq_mul]

theorem prob_sep (P Q : Finset α) (hd : Disjoint P Q) :
    prob (fun σ => Sep σ P Q) = cost P.card Q.card := by
  have h := prob_sep_mul_of_stable P Q (fun _ => True) hd (fun _ _ _ _ _ => Iff.rfl)
  simp only [true_and, prob_true] at h
  exact (eq_div_iff (choose_pos _ _).ne').mpr ((mul_comm _ _).trans h)

theorem bollobas {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    ∑ i ∈ s, cost (P i).card (Q i).card ≤ 1 := by
  calc
    _ = ∑ i ∈ s, prob (fun σ => Sep σ (P i) (Q i)) :=
      sum_congr rfl (fun i hi => (prob_sep _ _ (hd i hi)).symm)
    _ ≤ 1 := prob_disjoint_sum_le _ _ h.unique_sep

theorem mass_bound {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q)
    {c : ℚ} (hc : 0 ≤ c) (hr : ∀ i ∈ s, ratio (P i).card (Q i).card ≤ c) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost]
      exact mul_le_mul_of_nonneg_right (hr i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right hc (bollobas hd h)

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Ratios.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

theorem ratio_from {k : ℕ} {c : ℚ} (hc : 0 ≤ c)
    (base : (k.choose (k / 2) : ℚ) ≤ c * 2^k)
    {p q : ℕ} (size : k ≤ p + q) : ratio p q ≤ c := by
  have bound (n : ℕ) (hn : k ≤ n) : ∀ i : ℕ, (n.choose i : ℚ) ≤ c * 2^n := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro i
      exact (show (k.choose i : ℚ) ≤ k.choose (k/2) by
        exact_mod_cast Nat.choose_le_middle i k).trans base
    | succ n _ ih =>
      intro i
      rw [pow_succ]
      have h : 0 ≤ c * 2^n := by positivity
      cases i with
      | zero =>
        have hz := ih 0
        simp only [Nat.choose_zero_right, Nat.cast_one] at hz ⊢
        linarith
      | succ i =>
        rw [Nat.choose_succ_succ, Nat.cast_add]
        linarith [ih i, ih (i+1)]
  exact (div_le_iff₀ (by positivity : 0 < (2:ℚ)^(p+q))).mpr (bound _ size p)

theorem ratio_one {p q : ℕ} (h : 1 ≤ p+q) : ratio p q ≤ 1/2 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_three {p q : ℕ} (h : 3 ≤ p+q) : ratio p q ≤ 3/8 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_five {p q : ℕ} (h : 5 ≤ p+q) : ratio p q ≤ 5/16 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_seven {p q : ℕ} (h : 7 ≤ p+q) : ratio p q ≤ 35/128 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_ten {p q : ℕ} (h : 10 ≤ p+q) : ratio p q ≤ 63/256 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem ratio_two_except {p q : ℕ} (h : 2 ≤ p+q) (no : ¬(p = 1 ∧ q = 1)) :
    ratio p q ≤ 3/8 := by
  by_cases big : 3 ≤ p+q
  · exact ratio_three big
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]

theorem ratio_four_except {p q : ℕ} (h : 4 ≤ p+q) (no : ¬(p = 2 ∧ q = 2)) :
    ratio p q ≤ 5/16 := by
  by_cases big : 5 ≤ p+q
  · exact ratio_five big
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]

theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring

def interleave (p q i j : ℕ) : ℚ :=
  (((p+q).choose p : ℚ) * (i+j).choose i) / ((p+i+(q+j)).choose (p+i) : ℚ)

theorem interleave_cost (p q i j : ℕ) :
    cost (p+i) (q+j) = interleave p q i j * cost p q * cost i j := by
  have hp := (choose_pos p q).ne'
  have hi := (choose_pos i j).ne'
  have ha := (choose_pos (p+i) (q+j)).ne'
  unfold cost interleave
  field_simp

theorem interleave_bound {p q : ℕ} {c : ℚ}
    (hc : 0 ≤ c) (a : interleave p q 1 0 ≤ c) (b : interleave p q 0 1 ≤ c)
    {i j : ℕ} (h : 1 ≤ i+j) : interleave p q i j ≤ c := by
  have criterion (u v : ℕ) : interleave p q u v ≤ c ↔
      ((p+q).choose p : ℚ) * (u+v).choose u ≤ c * (p+u+(q+v)).choose (p+u) :=
    div_le_iff₀ (choose_pos (p+u) (q+v))
  rw [criterion] at a b ⊢
  induction i generalizing j with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero] at b ⊢
    exact b.trans (mul_le_mul_of_nonneg_left (by
      exact_mod_cast Nat.choose_le_choose p (show p+(q+1) ≤ p+(q+j) by omega)) hc)
  | succ i ih =>
    induction j with
    | zero =>
      simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one] at a ⊢
      rw [Nat.choose_symm_add (a:=p+1) (b:=q)] at a
      rw [Nat.choose_symm_add (a:=p+i.succ) (b:=q)]
      exact a.trans (mul_le_mul_of_nonneg_left (by
        exact_mod_cast Nat.choose_le_choose q (show p+1+q ≤ p+i.succ+q by omega)) hc)
    | succ j ihj =>
      have x := ih (j:=j+1) (by omega)
      have y := ihj (by omega)
      rw [show i.succ+j.succ = (i+j.succ).succ by omega,
          Nat.choose_succ_succ, Nat.cast_add, mul_add,
          show p+i.succ+(q+j.succ) = (p+i+(q+j.succ)).succ by omega,
          show p+i.succ = (p+i).succ by omega,
          Nat.choose_succ_succ, Nat.cast_add, mul_add]
      rw [show i.succ+j = i+j.succ by omega,
          show p+i.succ+(q+j) = p+i+(q+j.succ) by omega] at y
      exact add_le_add x y

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Inversion.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def block (P : Finset α) (x y : α) : Finset α := insert y (P.erase x)

variable {P Q L R : Finset α} {x y : α}

theorem mem_block_iff {a : α} : a ∈ block P x y ↔ a = y ∨ a ≠ x ∧ a ∈ P := by
  simp [block]

@[simp] theorem mem_block (P : Finset α) (x y : α) : y ∈ block P x y :=
  mem_insert_self _ _

theorem block_subset (P : Finset α) {Q : Finset α} (hy : y ∈ Q) (x : α) :
    block P x y ⊆ P ∪ Q := by
  intro u hu
  rcases mem_block_iff.mp hu with rfl | ⟨_,h⟩
  · exact mem_union_right _ hy
  · exact mem_union_left _ h

theorem block_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    (block P x y).card = P.card := by
  have hn := disjoint_right.mp hd hy
  have hp := card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  rw [block, card_insert_of_notMem (by simp [hn]), card_erase_of_mem hx]
  omega

theorem block_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    Disjoint (block P x y) (block Q y x) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_block_iff.mp ha with rfl | ⟨hne,hp⟩ <;>
    rcases mem_block_iff.mp hb with e | ⟨hne',hq⟩
  · exact disjoint_left.mp hd hx (e ▸ hy)
  · exact hne' rfl
  · exact hne e
  · exact disjoint_left.mp hd hp hq

variable [Fintype α] {σ : Ranking α}

theorem prob_extremes {E : Ranking α → Prop} (hp : Stable P E) (hq : Stable Q E)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => (E σ ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      prob E / ((P.card : ℚ)*Q.card) := by
  have cp : (0:ℚ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  have cq : (0:ℚ) < Q.card := by exact_mod_cast card_pos.mpr (show Q.Nonempty from ⟨y,hy⟩)
  have one := prob_extreme hp false hx
  have two := prob_extreme (hq.and (extreme_stable_off hx hd.symm false)) true hy
  apply (eq_div_iff (mul_pos cp cq).ne').mpr
  rw [mul_comm, mul_assoc, two, one]

def Image (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop :=
  (Sep σ (block P x y) (block Q y x) ∧ Extreme false σ (block P x y) y) ∧
    Extreme true σ (block Q y x) x

theorem Image.mid (h : Image σ P Q x y) : σ y < σ x :=
  h.1.1 _ (mem_block _ _ _) _ (mem_block _ _ _)

theorem Image.left (h : Image σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x)
    (hd : Disjoint P Q) (hy : y ∈ Q) : σ a < σ y := by
  have le : σ a ≤ σ y := h.1.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd ha ((σ.injective eq).symm ▸ hy))

theorem Image.right (h : Image σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y)
    (hd : Disjoint P Q) (hx : x ∈ P) : σ x < σ a := by
  have le : σ x ≤ σ a := h.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ ha))

theorem image_of_bounds (mid : σ y < σ x)
    (left : ∀ a ∈ P, a ≠ x → σ a < σ y)
    (right : ∀ a ∈ Q, a ≠ y → σ x < σ a) : Image σ P Q x y := by
  have a : ∀ u ∈ block P x y, σ u ≤ σ y := by
    intro u hu
    rcases mem_block_iff.mp hu with rfl | ⟨hne,hp⟩
    · exact le_rfl
    · exact (left _ hp hne).le
  have b : ∀ v ∈ block Q y x, σ x ≤ σ v := by
    intro v hv
    rcases mem_block_iff.mp hv with rfl | ⟨hne,hq⟩
    · exact le_rfl
    · exact (right _ hq hne).le
  exact ⟨⟨fun u hu v hv => lt_of_le_of_lt (a u hu) (mid.trans_le (b v hv)),a⟩,b⟩

theorem prob_image (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => Image σ P Q x y) = cost P.card Q.card / ((P.card : ℚ)*Q.card) := by
  have hb := block_disjoint hd hx hy
  unfold Image
  rw [prob_extremes (sep_stable (Or.inl (Subset.refl _)) (Or.inr hb))
    (sep_stable (Or.inr hb.symm) (Or.inl (Subset.refl _))) hb (mem_block _ _ _) (mem_block _ _ _),
    prob_sep _ _ hb, block_card hd hx hy, block_card hd.symm hy hx]

theorem Image.pins {x' y' : α} (h : Image σ P Q x y)
    (h' : Image σ P Q x' y') (hx : x ∈ P) (hy : y ∈ Q)
    (hx' : x' ∈ P) (hy' : y' ∈ Q) (hd : Disjoint P Q) : x = x' ∧ y = y' := by
  constructor
  · by_contra ne
    exact lt_asymm ((h.left hx' (Ne.symm ne) hd hy).trans h.mid) ((h'.left hx ne hd hy').trans h'.mid)
  · by_contra ne
    exact lt_asymm (h.mid.trans (h.right hy' (Ne.symm ne) hd hx))
      (h'.mid.trans (h'.right hy ne hd hx'))

def Inverted (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, Image σ P Q x y

theorem prob_inverted_partition (hd : Disjoint P Q) :
    prob (fun σ => Inverted σ P Q) =
      ∑ x ∈ P, ∑ y ∈ Q, prob (fun σ => Image σ P Q x y) := by
  let E (x : α) (σ : Ranking α) := ∃ y ∈ Q, Image σ P Q x y
  have hp : prob (fun σ => Inverted σ P Q) = ∑ x ∈ P, prob (E x) := by
    apply prob_partition _ _ (fun _ => Iff.rfl)
    rintro σ x hx u hu ⟨y,hy,h⟩ ⟨v,hv,h'⟩
    exact (h.pins h' hx hy hu hv hd).1
  rw [hp]
  apply sum_congr rfl
  intro x hx
  exact prob_partition Q (fun y σ => Image σ P Q x y) (fun _ => Iff.rfl)
    (fun _ _ hy _ hv h h' => (h.pins h' hx hy hx hv hd).2)

theorem prob_inverted (hd : Disjoint P Q) (hp : P.Nonempty) (hq : Q.Nonempty) :
    prob (fun σ => Inverted σ P Q) = cost P.card Q.card := by
  have p := card_pos.mpr hp
  have q := card_pos.mpr hq
  rw [prob_inverted_partition hd]
  calc
    _ = ∑ _x ∈ P, ∑ _y ∈ Q, cost P.card Q.card / ((P.card : ℚ)*Q.card) :=
      sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => prob_image hd hx hy
    _ = _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      field_simp

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Coverage.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]
variable {P Q L R : Finset α} {x y : α}

structure Fits (P Q : Finset α) (x y : α) (L R : Finset α) : Prop where
  pinL : y ∈ L
  pinR : x ∈ R
  sideL : ∀ a ∈ L, a ∈ P ∪ Q → a ∈ block P x y
  sideR : ∀ a ∈ R, a ∈ P ∪ Q → a ∈ block Q y x

theorem Fits.internal (h : Fits P Q x y L R)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0) :
    L ⊆ block P x y ∧ R ⊆ block Q y x := by
  obtain ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp e
  constructor
  · intro a ha
    apply h.sideL a ha
    by_contra no
    have := mem_sdiff.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp hl] at this
    exact notMem_empty _ this
  · intro a ha
    apply h.sideR a ha
    by_contra no
    have := mem_sdiff.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp hr] at this
    exact notMem_empty _ this

theorem Fits.exact_of_size (h : Fits P Q x y L R)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0)
    (hl : P.card ≤ L.card) (hr : Q.card ≤ R.card) :
    L = block P x y ∧ R = block Q y x := by
  exact ⟨eq_of_subset_of_card_le (h.internal e).1 ((block_card hd hx hy).le.trans hl),
    eq_of_subset_of_card_le (h.internal e).2 ((block_card hd.symm hy hx).le.trans hr)⟩

theorem fits_crossing {s : Finset ι} {U V : ι → Finset α}
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hc : Crossing s U V) (hf : ∀ i ∈ s, Fits P Q x y (U i) (V i)) :
    Crossing s (fun i => U i \ (P ∪ Q)) (fun i => V i \ (P ∪ Q)) := by
  apply hc.strip
  intro i hi j hj a ha hb hmem
  exact disjoint_left.mp (block_disjoint hd hx hy)
    ((hf i hi).sideL a ha hmem) ((hf j hj).sideR a hb hmem)

variable [Fintype α] {σ : Ranking α}

structure Gap (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop where
  disj : Disjoint P Q
  pos : x ∈ P
  neg : y ∈ Q
  img : Image σ P Q x y

theorem Gap.left (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x) :
    σ a < σ y := h.img.left ha hne h.disj h.neg

theorem Gap.right (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y) :
    σ x < σ a := h.img.right ha hne h.disj h.pos

theorem Gap.le_last (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) :
    σ a ≤ σ x := by
  by_cases e : a = x
  · rw [e]
  exact ((h.left ha e).trans h.img.mid).le

theorem Gap.first_le (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) :
    σ y ≤ σ a := by
  by_cases e : a = y
  · rw [e]
  exact (h.img.mid.trans (h.right ha e)).le

theorem Gap.outside (h : Gap σ P Q x y) {a : α} (l : σ y < σ a) (r : σ a < σ x) :
    a ∉ P ∪ Q := by
  intro hmem
  rcases mem_union.mp hmem with hp | hq
  · exact lt_asymm l (h.left hp (fun e => r.ne (congrArg σ e)))
  · exact lt_asymm r (h.right hq (fun e => l.ne (congrArg σ e.symm)))

theorem Gap.fits (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sort : ∀ a ∈ L, ∀ b ∈ R, a ∈ Q → b ∈ P → σ a < σ b) :
    Fits P Q x y L R := by
  obtain ⟨i,hi,hq⟩ := lc
  obtain ⟨j,hp,hj⟩ := rc
  have forceL (a : α) (ha : a ∈ L) (ha' : a ∈ Q) : a = y := by
    by_contra ne
    exact lt_asymm (h.right ha' ne) ((sort a ha j hj ha' hp).trans_le (h.le_last hp))
  have forceR (b : α) (hb : b ∈ R) (hb' : b ∈ P) : b = x := by
    by_contra ne
    exact lt_asymm (h.left hb' ne) ((h.first_le hq).trans_lt (sort i hi b hb hq hb'))
  have py : y ∈ L := forceL i hi hq ▸ hi
  have px : x ∈ R := forceR j hj hp ▸ hj
  refine ⟨py,px,?_,?_⟩
  · intro a ha hu
    apply mem_block_iff.mpr
    rcases mem_union.mp hu with hm | hm
    · exact Or.inr ⟨fun e => disjoint_left.mp hd ha (e.symm ▸ px),hm⟩
    · exact Or.inl (forceL _ ha hm)
  · intro b hb hu
    apply mem_block_iff.mpr
    rcases mem_union.mp hu with hm | hm
    · exact Or.inl (forceR _ hb hm)
    · exact Or.inr ⟨fun e => disjoint_right.mp hd hb (e.symm ▸ py),hm⟩

theorem Gap.fits_sep (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sep : Sep σ L R) : Fits P Q x y L R :=
  h.fits hd lc rc (fun a ha b hb _ _ => sep a ha b hb)

theorem Gap.fits_nested {a b : α} (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (left : σ y < σ b) (right : σ a < σ x) : Fits P Q x y L R := by
  have outsideA := h.outside (left.trans k.img.mid) right
  have outsideB := h.outside left (k.img.mid.trans right)
  apply h.fits k.disj lc rc
  intro u hu v hv uq vp
  have ua : u ≠ a := fun e => outsideA (mem_union_right _ (e ▸ uq))
  have vb : v ≠ b := fun e => outsideB (mem_union_left _ (e ▸ vp))
  exact ((k.left hu ua).trans k.img.mid).trans (k.right hv vb)

theorem Gap.merge (h : Gap σ P Q x y) (hl : y ∈ L) (hr : x ∈ R)
    (sep : Sep σ L R) :
    Sep σ (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) := by
  intro a ha b hb
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact h.img.1.1 a ha b hb
  · exact lt_of_le_of_lt (show σ a ≤ σ y from h.img.1.2 a ha)
      (sep y hl b (mem_sdiff.mp hb).1)
  · exact (sep a (mem_sdiff.mp ha).1 x hr).trans_le (show σ x ≤ σ b from h.img.2 b hb)
  · exact sep a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1

omit [Fintype α] in
theorem merged_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) :
    Disjoint (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) := by
  apply disjoint_left.mpr
  intro a ha hb
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact disjoint_left.mp (block_disjoint hd hx hy) ha hb
  · exact (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  · exact (mem_sdiff.mp ha).2 (by rw [union_comm]; exact block_subset _ hx _ hb)
  · exact disjoint_left.mp he (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1

omit [Fintype α] in
theorem merged_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) (L : Finset α) :
    (block P x y ∪ (L \ (P ∪ Q))).card = P.card + (L \ (P ∪ Q)).card := by
  have d : Disjoint (block P x y) (L \ (P ∪ Q)) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  rw [card_union_of_disjoint d, block_card hd hx hy]

theorem prob_pinned (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hp : P ⊆ L) (hq : Q ⊆ R) (he : Disjoint L R) :
    prob (fun σ => (Sep σ L R ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      cost L.card R.card / ((P.card : ℚ)*Q.card) := by
  rw [prob_extremes (sep_stable (Or.inl hp) (Or.inr (he.mono_left hp)))
    (sep_stable (Or.inr (he.symm.mono_left hq)) (Or.inl hq)) hd hx hy, prob_sep _ _ he]

theorem prob_image_sep_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) (hl : y ∈ L) (hr : x ∈ R) :
    prob (fun σ => Image σ P Q x y ∧ Sep σ L R) ≤
      prob (fun σ => Image σ P Q x y) *
      interleave P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card := by
  have d := merged_disjoint hd hx hy he
  let U := block P x y ∪ (L \ (P ∪ Q))
  let V := block Q y x ∪ (R \ (P ∪ Q))
  have p := prob_pinned (block_disjoint hd hx hy) (mem_block _ _ _) (mem_block _ _ _)
    (show block P x y ⊆ U from subset_union_left)
    (show block Q y x ⊆ V from subset_union_left) d
  calc
    _ ≤ prob (fun σ => (Sep σ U V ∧ Extreme false σ (block P x y) y) ∧
        Extreme true σ (block Q y x) x) := by
      apply prob_mono
      rintro σ ⟨img,sep⟩
      exact ⟨⟨(Gap.mk hd hx hy img).merge hl hr sep,img.1.2⟩,img.2⟩
    _ = _ := by
      rw [p, prob_image hd hx hy, block_card hd hx hy, block_card hd.symm hy hx]
      have v : V.card = Q.card + (R \ (P ∪ Q)).card := by
        simpa [V, union_comm Q P] using merged_card hd.symm hy hx R
      rw [v, show U.card = _ from merged_card hd hx hy L, interleave_cost]
      ring

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Intervals.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}

theorem Gap.compare (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (order : σ y ≤ σ b) :
    x = b ∨ σ a < σ x := by
  obtain ⟨t,ht,hr⟩ := cross
  have eq : t = x := by
    by_contra ne
    exact (h.left ht ne).not_ge (order.trans (k.first_le hr))
  subst t
  exact or_iff_not_imp_left.mpr (fun ne => k.right hr ne)

theorem Gap.left_ne (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (rev : ∃ t ∈ L, t ∈ Q) :
    σ y ≠ σ b := by
  intro eq
  have i := h.compare k cross eq.le
  have j := k.compare h rev eq.ge
  rcases i with e | e
  · exact h.img.mid.ne (eq.trans (congrArg σ e.symm))
  rcases j with f | f
  · exact k.img.mid.ne (eq.symm.trans (congrArg σ f.symm))
  exact lt_asymm e f

variable {s : Finset ι} {U V : ι → Finset α}

def Nested (σ : Ranking α) (P Q L R : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, ∃ a ∈ L, ∃ b ∈ R,
    Image σ P Q x y ∧ Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x

theorem first_gap (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → ∀ u v, Gap σ (U j) (V j) u v → σ y < σ v ∧ σ u < σ x := by
  classical
  let T := univ.filter (fun v => ∃ j ∈ s, ∃ u, Gap σ (U j) (V j) u v)
  have ex (i : ι) (hi : i ∈ s) : ∃ u v, Gap σ (U i) (V i) u v := by
    obtain ⟨u,hu,v,hv,img⟩ := active i hi
    exact ⟨u,v,hd _ hi,hu,hv,img⟩
  have nonempty : T.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨u,v,g⟩ := ex i hi
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,i,hi,u,g⟩⟩
  obtain ⟨y,hy,hmin⟩ := T.exists_min_image (fun v => σ v) nonempty
  obtain ⟨i,hi,x,h⟩ := (mem_filter.mp hy).2
  have earliest (j : ι) (hj : j ∈ s) (ne : j ≠ i) (u v : α)
      (g : Gap σ (U j) (V j) u v) : σ y < σ v :=
    lt_of_le_of_ne (hmin v (mem_filter.mpr ⟨mem_univ _,j,hj,u,g⟩))
      (h.left_ne g (cross i hi j hj ne.symm) (cross j hj i hi ne))
  refine ⟨i,hi,x,y,h,?_⟩
  intro j hj ne u v k
  have hj' := earliest j hj ne u v k
  refine ⟨hj',?_⟩
  rcases h.compare k (cross i hi j hj ne.symm) hj'.le with touch | inside
  · have card : 0 < ((s.erase i).erase j).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hj⟩), card_erase_of_mem hi]
      omega
    obtain ⟨l,hl⟩ := card_pos.mp card
    obtain ⟨lj,hl⟩ := mem_erase.mp hl
    obtain ⟨li,hl⟩ := mem_erase.mp hl
    obtain ⟨a,b,t⟩ := ex l hl
    have hl' := earliest l hl li a b t
    have ha : σ a < σ x := by
      rcases h.compare t (cross i hi l hl li.symm) hl'.le with e | r
      · exact False.elim ((t.left_ne k (cross l hl j hj lj) (cross j hj l hl lj.symm))
          (congrArg σ (e.symm.trans touch)))
      · exact r
    subst v
    rcases t.compare k (cross l hl j hj lj) (t.img.mid.trans ha).le with e | r
    · exact False.elim (ha.ne (congrArg σ e))
    · exact False.elim (lt_asymm ha (k.img.mid.trans r))
  · exact inside

theorem first_pins (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (size : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ x y, Gap σ (U i) (V i) x y ∧
      ∀ j ∈ s, j ≠ i → y ∈ U j ∧ x ∈ V j ∧ Nested σ (U i) (V i) (U j) (V j) := by
  obtain ⟨i,hi,x,y,g,strict⟩ := first_gap σ hd cross active size
  refine ⟨i,hi,x,y,g,?_⟩
  intro j hj ne
  obtain ⟨a,ha,b,hb,img⟩ := active j hj
  have t := Gap.mk (hd j hj) ha hb img
  obtain ⟨l,r⟩ := strict j hj ne a b t
  have fit := g.fits_nested t (cross j hj i hi ne) (cross i hi j hj ne.symm) l r
  exact ⟨fit.pinL,fit.pinR,x,g.pos,y,g.neg,a,ha,b,hb,g.img,img,l,r⟩

theorem nested_weight (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (active : ∀ i ∈ s, Inverted σ (U i) (V i))
    (w : ι → ℚ) (bounds : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ s, w i ≤ 2 + (∑ i ∈ s, w i * ∑ j ∈ s, ind (Nested σ (U i) (V i) (U j) (V j))) / 2 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let f (i j : ι) := ind (Nested σ (U i) (V i) (U j) (V j))
    have nonneg (i j : ι) : 0 ≤ f i j := ind_nonneg _
    by_cases small : s.card ≤ 2
    · apply le_add_of_le_of_nonneg
      · have val := sum_le_sum (s:=s) (fun i hi => (bounds i hi).2)
        rw [sum_const, nsmul_eq_mul, mul_one] at val
        exact val.trans (by exact_mod_cast small)
      · exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (bounds i hi).1
          (sum_nonneg fun j _ => nonneg i j)) (by norm_num)
    obtain ⟨i,hi,x,y,g,pins⟩ := first_pins σ hd cross active (by omega)
    have sub := erase_subset i s
    have rest := ih _ (erase_ssubset hi) (fun j hj => hd j (sub hj))
      (cross.mono sub) (fun j hj => active j (sub hj)) (fun j hj => bounds j (sub hj))
    have inc : (∑ j ∈ s.erase i, w j * ∑ k ∈ s.erase i, f j k) ≤
        ∑ j ∈ s.erase i, w j * ∑ k ∈ s, f j k := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun k _ _ => nonneg j k)) (bounds j (sub hj)).1
    have two : 2 ≤ ∑ j ∈ s, f i j := by
      have count : (∑ j ∈ s.erase i, f i j) = (s.erase i).card := by
        have one (j : ι) (hj : j ∈ s.erase i) : f i j = 1 :=
          ind_true (pins j (sub hj) (mem_erase.mp hj).1).2.2
        rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f:=f i) (fun j _ _ => nonneg i j))
      rw [count, card_erase_of_mem hi]
      exact_mod_cast (show 2 ≤ s.card-1 by omega)
    have credit := mul_le_mul_of_nonneg_left two (bounds i hi).1
    change _ ≤ 2 + (∑ j ∈ s, w j * ∑ k ∈ s, f j k) / 2
    rw [← add_sum_erase s w hi, ← add_sum_erase s (fun j => w j * ∑ k ∈ s, f j k) hi]
    change _ ≤ 2 + (∑ j ∈ s.erase i, w j * ∑ k ∈ s.erase i, f j k) / 2 at rest
    linarith

end
end Research.Modulus.SignedRows
end

-- Adapted from Research.lean
section
namespace Research

namespace Modulus
open Finset

def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1

def threshold (n : ℕ) := 2 ^ n - 2 ^ (Nat.log 2 n)

def MinimumConjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 0 < N → N < threshold n →
    ∀ A : Finset (ZMod N), A.card = n → ¬ Valid A

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}

def tupleValid (b : Fin k → G) : Prop :=
  ∀ m : Fin k → ℕ, (∑ i, m i) = k →
    (∑ i, m i • b i) = ∑ i, b i → ∀ i, m i = 1

end Modulus
end Research
end

-- Adapted from ExchangePacking.lean
section
namespace Research.Modulus
open Finset

theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  classical
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]

theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {v w : Multiset (ZMod N)} (hvA : v ≤ A.val) (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = v.card) (hs : w.sum = v.sum) : w = v := by
  classical
  let rest := A.val-v
  have ht : v+rest=A.val := by rw [add_comm]; exact tsub_add_cancel_of_le hvA
  have hin : ∀ x ∈ w+rest, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hw _ hx
    · exact Multiset.mem_of_le (Multiset.sub_le_self ..) hx
  apply add_right_cancel (b:=rest)
  rw [ht]
  apply word_eq_of_valid hv hin
  · change (w+rest).card = A.val.card
    rw [← ht, Multiset.card_add, Multiset.card_add, hlen]
  · rw [← ht, Multiset.sum_add, Multiset.sum_add, hs]

end Research.Modulus
end

-- Adapted from FormalRows/Fixed.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

structure Board (A : Finset (ZMod N)) : Prop where
  valid : Valid A
  double : ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y

def disp {G : Type*} [AddCommGroup G] (P Q : Finset G) : G := P.val.sum - Q.val.sum

structure Rows (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) : Prop where
  pos : ∀ i ∈ s, P i ⊆ A
  neg : ∀ i ∈ s, Q i ⊆ A
  disj : ∀ i ∈ s, Disjoint (P i) (Q i)
  inj : ∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j

structure Fixed (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Rows A s P Q where
  shift : ∀ i ∈ s, disp (P i) (Q i) = z

theorem Rows.mono (h : Rows A s P Q) (ht : t ⊆ s) : Rows A t P Q where
  pos i hi := h.pos i (ht hi)
  neg i hi := h.neg i (ht hi)
  disj i hi := h.disj i (ht hi)
  inj i hi j hj := h.inj i (ht hi) j (ht hj)

theorem Fixed.mono (h : Fixed A s P Q z) (ht : t ⊆ s) : Fixed A t P Q z where
  toRows := h.toRows.mono ht
  shift i hi := h.shift i (ht hi)

theorem Fixed.symm (h : Fixed A s P Q z) : Fixed A s Q P (-z) where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj eq eq' := h.inj i hi j hj eq' eq
  shift i hi := by rw [← h.shift i hi]; exact (neg_sub _ _).symm

theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm

theorem cross_of_disp (hv : Valid A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (size : L.card + T.card = S.card + R.card)
    (shift : disp L R = disp S T)
    (distinct : L = S → R = T → False) : ∃ x ∈ L, x ∈ T := by
  apply not_disjoint_iff.mp
  intro ht
  have sub : L.val + T.val ≤ A.val := by
    change (L.disjUnion T ht).val ≤ A.val
    apply val_le_iff.mpr
    intro x hx
    exact (mem_disjUnion.mp hx).elim (fun k => hL k) (fun k => hT k)
  have incl : ∀ x ∈ S.val + R.val, x ∈ A := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (fun k => hS k) (fun k => hR k)
  have eq : S.val + R.val = L.val + T.val := by
    apply subword_eq_of_valid hv sub incl
    · rw [Multiset.card_add, Multiset.card_add]
      exact size.symm
    · rw [Multiset.sum_add, Multiset.sum_add]
      exact (sub_eq_sub_iff_add_eq_add.mp shift).symm
  have ls : L = S := by
    ext x
    constructor
    · intro hx
      have hy : x ∈ S.val + R.val := eq.symm ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp hd hx)
    · intro hx
      have hy : x ∈ L.val + T.val := eq ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp he hx)
  rw [ls] at eq
  exact distinct ls (val_inj.mp (add_left_cancel eq))

theorem Fixed.crossing (h : Fixed A s P Q z) (hv : Valid A)
    (gain : ∀ i ∈ s, ∀ j ∈ s, (P i).card + (Q j).card = (P j).card + (Q i).card) :
    Crossing s P Q := by
  intro i hi j hj hne
  exact cross_of_disp hv (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (gain i hi j hj)
    ((h.shift i hi).trans (h.shift j hj).symm) (fun p q => hne (h.inj i hi j hj p q))

theorem Fixed.crossing_of_gain (h : Fixed A s P Q z) (hv : Valid A)
    {k : ℕ} (gain : ∀ i ∈ s, (P i).card = (Q i).card + k) :
    Crossing s P Q :=
  h.crossing hv (fun i hi j hj => by rw [gain i hi, gain j hj]; omega)

theorem Fixed.crossing_of_balanced (h : Fixed A s P Q z) (hv : Valid A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Crossing s P Q :=
  h.crossing_of_gain hv (k := 0) bal

theorem Board.difference (h : Board A) {x y u v : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hne : x ≠ y) (hne' : u ≠ v) (eq : x-y = u-v) : x = u ∧ y = v := by
  by_contra no
  have sep : Disjoint ({x} : Finset _) {y} := by simp [hne]
  have sep' : Disjoint ({u} : Finset _) {v} := by simp [hne']
  have diff : disp {x} {y} = disp {u} {v} := by simpa [disp, val_sum_id] using eq
  have neq : ({x} : Finset _) = {u} → ({y} : Finset _) = {v} → False :=
    fun p q => no ⟨singleton_inj.mp p, singleton_inj.mp q⟩
  have one := cross_of_disp h.valid (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv)
    sep sep' (by simp) diff neq
  have two := cross_of_disp h.valid (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hv)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    sep' sep (by simp) diff.symm (fun p q => neq p.symm q.symm)
  obtain rfl : x = v := by simpa using one
  obtain rfl : u = y := by simpa using two
  exact hne (h.double _ hx _ hy (sub_eq_sub_iff_add_eq_add.mp eq))

theorem Board.singleton_unique (h : Board A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (l : L.card = 1) (r : R.card = 1) (a : S.card = 1) (b : T.card = 1)
    (eq : disp L R = disp S T) : L = S ∧ R = T := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp l
  obtain ⟨y,rfl⟩ := card_eq_one.mp r
  obtain ⟨u,rfl⟩ := card_eq_one.mp a
  obtain ⟨v,rfl⟩ := card_eq_one.mp b
  simp only [singleton_subset_iff] at hL hR hS hT
  simp [disp] at eq
  obtain ⟨rfl,rfl⟩ := h.difference hL hR hS hT (by simpa using hd) (by simpa using he) eq
  exact ⟨rfl,rfl⟩

theorem Fixed.singleton_bound (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 1) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (hp i hi) (hq i hi) (hp j hj) (hq j hj)
    ((h.shift i hi).trans (h.shift j hj).symm)
  exact h.inj i hi j hj eq.1 eq.2

theorem disp_strip {G : Type*} [AddCommGroup G] [DecidableEq G]
    {L R X Y : Finset G} (hl : X ⊆ L) (hr : Y ⊆ R) :
    disp (L \ X) (R \ Y) = disp L R - disp X Y := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f := fun x => x) hl, ← sum_sdiff (f := fun x => x) hr]
  abel

theorem Fixed.strip (h : Fixed A s P Q z) {X Y : Finset (ZMod N)}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Fixed A s (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi), ← sdiff_union_of_subset (hx j hj), p])
    (by rw [← sdiff_union_of_subset (hy i hi), ← sdiff_union_of_subset (hy j hj), q])
  shift i hi := by
    rw [disp_strip (hx i hi) (hy i hi), h.shift i hi]

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Multiplicity.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem disp_block {L R : Finset (ZMod N)} {x y : ZMod N}
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) = disp L R - ((x-y)+(x-y)) := by
  have hn := disjoint_right.mp hd hy
  have hm := disjoint_left.mp hd hx
  simp only [disp,val_sum_id,block]
  rw [sum_insert (by simp [hn]),sum_insert (by simp [hm]),
    sum_erase_eq_sub hx, sum_erase_eq_sub hy]
  abel

theorem Board.no_exact_swap (board : Board A)
    {L R : Finset (ZMod N)} {x y : ZMod N} (hL : L ⊆ A) (hR : R ⊆ A)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) ≠ disp L R := by
  intro eq
  rw [disp_block hd hx hy] at eq
  have he : x+x = y+y := by
    have hz : (x-y)+(x-y) = 0 := sub_eq_self.mp eq
    calc
      x+x = (x-y)+(x-y)+(y+y) := by abel
      _ = y+y := by rw [hz,zero_add]
  exact disjoint_left.mp hd hx ((board.double _ (hL hx) _ (hR hy) he).symm ▸ hy)

theorem Fixed.empty_singleton_bound (h : Fixed A s P Q z)
    (hp : ∀ i ∈ s, (P i).card = 0) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,hx⟩ := card_eq_one.mp (hq i hi)
  obtain ⟨y,hy⟩ := card_eq_one.mp (hq j hj)
  have pi := card_eq_zero.mp (hp i hi)
  have pj := card_eq_zero.mp (hp j hj)
  have eq := (h.shift i hi).trans (h.shift j hj).symm
  simp [disp,pi,pj,hx,hy] at eq
  exact h.inj i hi j hj (pi.trans pj.symm) (by rw [hx,hy,eq])

variable [NeZero N]

theorem Fixed.image_bound22 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 2) (hq : ∀ i ∈ s, (Q i).card = 2)
    (σ : Ranking (ZMod N)) (active : ∀ i ∈ s, Inverted σ (P i) (Q i)) :
    s.card ≤ 2 := by
  classical
  by_contra no
  have hc := h.crossing_of_balanced board.valid (fun i hi => (hp i hi).trans (hq i hi).symm)
  obtain ⟨i,hi,x,y,_,pins⟩ := first_pins σ h.disj hc active (by omega)
  have sub := erase_subset i s
  have low (j : ι) (hj : j ∈ s.erase i) : ({y} : Finset _) ⊆ P j :=
    singleton_subset_iff.mpr (pins j (sub hj) (mem_erase.mp hj).1).1
  have high (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ Q j :=
    singleton_subset_iff.mpr (pins j (sub hj) (mem_erase.mp hj).1).2.1
  have small := ((h.mono sub).strip low high).singleton_bound board (by
    intro j hj
    rw [card_sdiff_of_subset (low j hj),hp j (sub hj),card_singleton]) (by
    intro j hj
    rw [card_sdiff_of_subset (high j hj),hq j (sub hj),card_singleton])
  rw [card_erase_of_mem hi] at small
  omega

theorem Fixed.image_bound23 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 2) (hq : ∀ i ∈ s, (Q i).card = 3)
    (σ : Ranking (ZMod N)) (active : ∀ i ∈ s, Inverted σ (P i) (Q i)) :
    s.card ≤ 3 := by
  classical
  by_contra no
  have hc := h.crossing board.valid (by
    intro i hi j hj
    rw [hp i hi, hq i hi, hp j hj, hq j hj])
  obtain ⟨i,hi,x,y,outer,strict⟩ := first_gap σ h.disj hc active (by omega)
  have sub := erase_subset i s
  obtain ⟨j,hj,a,b,gj,pins⟩ := first_pins σ (h.mono sub).disj (hc.mono sub)
    (fun j hj => active j (sub hj)) (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨l,r⟩ := strict j (sub hj) (mem_erase.mp hj).1 a b gj
  have ax : x ≠ a := fun e => r.ne (congrArg σ e.symm)
  have by' : y ≠ b := fun e => l.ne (congrArg σ e)
  have rest := erase_subset j (s.erase i)
  have ss := rest.trans sub
  have fit (k : ι) (hk : k ∈ (s.erase i).erase j) : Fits (P i) (Q i) x y (P k) (Q k) := by
    obtain ⟨m,hm,n,hn,img⟩ := active k (ss hk)
    have gk := Gap.mk (h.disj _ (ss hk)) hm hn img
    have ne := (mem_erase.mp (rest hk)).1
    obtain ⟨l',r'⟩ := strict k (ss hk) ne m n gk
    exact outer.fits_nested gk (hc k (ss hk) i hi ne) (hc i hi k (ss hk) ne.symm) l' r'
  have low (k : ι) (hk : k ∈ (s.erase i).erase j) : ({y,b} : Finset _) ⊆ P k :=
    insert_subset (fit k hk).pinL
      (singleton_subset_iff.mpr (pins k (rest hk) (mem_erase.mp hk).1).1)
  have high (k : ι) (hk : k ∈ (s.erase i).erase j) : ({x,a} : Finset _) ⊆ Q k :=
    insert_subset (fit k hk).pinR
      (singleton_subset_iff.mpr (pins k (rest hk) (mem_erase.mp hk).1).2.1)
  have small := ((h.mono ss).strip low high).empty_singleton_bound (by
    intro k hk
    rw [card_sdiff_of_subset (low k hk), hp k (ss hk), card_pair by']) (by
    intro k hk
    rw [card_sdiff_of_subset (high k hk), hq k (ss hk), card_pair ax])
  rw [card_erase_of_mem hj, card_erase_of_mem hi] at small
  omega

theorem double_half_inj {x y : ZMod N}
    (heq : x+x = y+y) (half : decide (x.val + x.val < N) = decide (y.val + y.val < N)) :
    x = y := by
  have h := congrArg ZMod.val heq
  rw [ZMod.val_add, ZMod.val_add] at h
  have lx := x.val_lt
  have ly := y.val_lt
  have cond : x.val+x.val < N ↔ y.val+y.val < N := by simpa using half
  apply ZMod.val_injective
  by_cases small : x.val+x.val < N
  · rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (cond.mp small)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (show N ≤ x.val+x.val by omega),
        Nat.mod_eq_sub_mod (show N ≤ y.val+y.val by omega),
        Nat.mod_eq_of_lt (show x.val+x.val-N < N by omega),
        Nat.mod_eq_of_lt (show y.val+y.val-N < N by omega)] at h
    omega

theorem Board.two_differences (board : Board A) {X Y : ι → ZMod N}
    (hx : ∀ i ∈ s, X i ∈ A) (hy : ∀ i ∈ s, Y i ∈ A)
    (hne : ∀ i ∈ s, X i ≠ Y i)
    (inj : ∀ i ∈ s, ∀ j ∈ s, X i = X j → Y i = Y j → i = j)
    (diff : ∀ i ∈ s, (X i-Y i)+(X i-Y i) = z) : s.card ≤ 2 := by
  let f (i : ι) := decide ((X i-Y i).val+(X i-Y i).val < N)
  have hf : Set.InjOn f (↑s : Set ι) := by
    intro i hi j hj same
    have eq := double_half_inj ((diff i hi).trans (diff j hj).symm) same
    have pair := board.difference (hx i hi) (hy i hi) (hx j hj) (hy j hj)
      (hne i hi) (hne j hj) eq
    exact inj i hi j hj pair.1 pair.2
  simpa using card_le_card_of_injOn (s:=s) (t:=(univ : Finset Bool)) f
    (fun _ _ => mem_univ _) hf

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Charging.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {Ω ι : Type*} [Fintype Ω]

theorem prob_split (E F : Ω → Prop) :
    prob (fun ω => E ω ∧ F ω) + prob (fun ω => E ω ∧ ¬ F ω) = prob E := by
  unfold prob
  rw [← mean_add]
  congr 1
  funext ω
  by_cases h : F ω <;> simp [h]

theorem sum_ind_eq (s : Finset ι) (G : ι → Prop) [DecidablePred G] :
    (∑ i ∈ s, ind (G i)) = ((s.filter G).card : ℚ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  by_cases h : G i <;> simp [h]

theorem ind_sum_le_card (s : Finset ι) (G : ι → Prop) :
    ∑ i ∈ s, ind (G i) ≤ s.card := by
  classical
  rw [sum_ind_eq]
  exact_mod_cast card_filter_le s G

theorem prob_mult {s : Finset ι} {F : ι → Ω → Prop} (E : Ω → Prop) {k : ℕ}
    (cap : ∀ ω, ∀ t ⊆ s, (∀ i ∈ t, F i ω) → t.card ≤ k) :
    ∑ i ∈ s, prob (fun ω => F i ω ∧ E ω) ≤ (k:ℚ) * prob E := by
  classical
  unfold prob
  rw [← mean_sum, ← mean_mul]
  apply mean_mono
  intro ω
  by_cases h : E ω
  · simp only [h, and_true, ind_true, mul_one]
    rw [sum_ind_eq]
    exact_mod_cast cap ω _ (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
  · simp [h]

end

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {P Q : ι → Finset α}

def Covered (s : Finset ι) (P Q : ι → Finset α) (σ : Ranking α) : Prop :=
  ∃ i ∈ s, Sep σ (P i) (Q i)

def slack (s : Finset ι) (P Q : ι → Finset α) : ℚ :=
  1 - ∑ i ∈ s, cost (P i).card (Q i).card

theorem slack_eq (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    slack s P Q = prob (fun σ => ¬ Covered s P Q σ) := by
  have split := prob_split (fun _ => True) (Covered s P Q)
  simp only [true_and,prob_true] at split
  have eq : prob (Covered s P Q) = ∑ i ∈ s, cost (P i).card (Q i).card := by
    rw [prob_partition (E:=Covered s P Q) s (fun i σ => Sep σ (P i) (Q i)) (fun _ => Iff.rfl) hc.unique_sep]
    exact sum_congr rfl fun i hi => prob_sep _ _ (hd i hi)
  unfold slack
  rw [← eq, ← split]
  ring

theorem slack_nonneg (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    0 ≤ slack s P Q := sub_nonneg.mpr (bollobas hd hc)

theorem uncovered_bound (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    {k : ℕ} (cap : ∀ σ, ∀ u ⊆ t, (∀ i ∈ u, Inverted σ (P i) (Q i)) → u.card ≤ k) :
    ∑ i ∈ t, prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) ≤
      (k : ℚ) * slack s P Q := by
  rw [slack_eq hd hc]
  exact prob_mult _ cap

theorem image_covered {i : ι} {x y : α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    (hi : i ∈ s) (hx : x ∈ P i) (hy : y ∈ Q i)
    {c : ℚ} (cn : 0 ≤ c)
    (cap : ∀ j ∈ s, Fits (P i) (Q i) x y (P j) (Q j) →
      interleave (P i).card (Q i).card (P j \ (P i ∪ Q i)).card (Q j \ (P i ∪ Q i)).card ≤ c) :
    prob (fun σ => Image σ (P i) (Q i) x y ∧ Covered s P Q σ) ≤
      prob (fun σ => Image σ (P i) (Q i) x y) * c := by
  classical
  let U := P i ∪ Q i
  let T := s.filter (fun j => Fits (P i) (Q i) x y (P j) (Q j))
  have sub : T ⊆ s := filter_subset _ _
  have fit (j : ι) (hj : j ∈ T) := (mem_filter.mp hj).2
  have ext := fits_crossing (hd i hi) hx hy (hc.mono sub) fit
  have budget := bollobas (fun j hj => (hd j (sub hj)).mono sdiff_subset sdiff_subset) ext
  let E (σ : Ranking α) := Image σ (P i) (Q i) x y
  calc
    _ ≤ ∑ j ∈ T, prob (fun σ => E σ ∧ Sep σ (P j) (Q j)) := by
      apply prob_le_sum
      rintro σ ⟨img,j,hj,sep⟩
      have ne : i ≠ j := by
        intro eq
        subst j
        exact lt_asymm img.mid (sep x hx y hy)
      have good := (Gap.mk (hd i hi) hx hy img).fits_sep (hd j hj)
        (hc j hj i hi ne.symm) (hc i hi j hj ne) sep
      exact ⟨j,mem_filter.mpr ⟨hj,good⟩,img,sep⟩
    _ ≤ ∑ j ∈ T, prob E * c * cost (P j \ U).card (Q j \ U).card := by
      apply sum_le_sum
      intro j hj
      have f := fit j hj
      exact (prob_image_sep_le (hd i hi) hx hy (hd j (sub hj)) f.pinL f.pinR).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cap j (sub hj) f) (prob_nonneg E)) (cost_pos _ _).le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (prob_nonneg E) cn) budget

theorem image_inverted_split {L R : Finset α} (d : Disjoint L R)
    (E : Ranking α → Prop) :
    prob (fun σ => Inverted σ L R ∧ E σ) =
      ∑ x ∈ L, ∑ y ∈ R, prob (fun σ => Image σ L R x y ∧ E σ) := by
  let F (x : α) (σ : Ranking α) := ∃ y ∈ R, Image σ L R x y ∧ E σ
  have left : prob (fun σ => Inverted σ L R ∧ E σ) = ∑ x ∈ L, prob (F x) := by
    apply prob_partition
    · intro σ
      constructor
      · rintro ⟨⟨x,hx,y,hy,h⟩,u⟩
        exact ⟨x,hx,y,hy,h,u⟩
      · rintro ⟨x,hx,y,hy,h,u⟩
        exact ⟨⟨x,hx,y,hy,h⟩,u⟩
    · rintro σ x hx u hu ⟨y,hy,h,_⟩ ⟨v,hv,h',_⟩
      exact (h.pins h' hx hy hu hv d).1
  rw [left]
  apply sum_congr rfl
  intro x hx
  exact prob_partition R (fun y σ => Image σ L R x y ∧ E σ) (fun _ => Iff.rfl)
    (fun _ _ hy _ hv h h' => (h.1.pins h'.1 hx hy hx hv d).2)

theorem one_image_charge {i : ι} (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (hc : Crossing s P Q) (hi : i ∈ s)
    (exception : α → α → Prop) {c : ℚ} (cn : 0 ≤ c)
    (a : interleave (P i).card (Q i).card 1 0 ≤ c)
    (b : interleave (P i).card (Q i).card 0 1 ≤ c)
    (ex : ∀ x ∈ P i, ∀ y ∈ Q i, ∀ j ∈ s, Fits (P i) (Q i) x y (P j) (Q j) →
      (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0 → exception x y) :
    (((P i).card : ℚ)*(Q i).card - ∑ x ∈ P i, ∑ y ∈ Q i, ind (exception x y)) *
        ((cost (P i).card (Q i).card / ((P i).card * ((Q i).card:ℚ))) * (1-c)) ≤
      prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
  have count : ((P i).card : ℚ)*(Q i).card - ∑ x ∈ P i, ∑ y ∈ Q i, ind (exception x y) =
      ∑ x ∈ P i, ∑ y ∈ Q i, (1 - ind (exception x y)) := by
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [image_inverted_split (hd i hi) (fun σ => ¬ Covered s P Q σ),count,sum_mul]
  apply sum_le_sum
  intro x hx
  rw [sum_mul]
  apply sum_le_sum
  intro y hy
  by_cases bad : exception x y
  · rw [ind_true bad,sub_self,zero_mul]
    exact prob_nonneg _
  · rw [ind_false bad,sub_zero,one_mul,← prob_image (hd i hi) hx hy]
    have cap := image_covered hd hc hi hx hy cn (by
      intro j hj f
      apply interleave_bound cn a b
      exact Nat.one_le_iff_ne_zero.mpr (fun zero => bad (ex _ hx _ hy _ hj f zero)))
    have eq := prob_split (fun σ => Image σ (P i) (Q i) x y) (Covered s P Q)
    linarith

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Swaps.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] {L R : Finset α} {x y : α}

theorem block_undo (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    block (block L x y) y x = L := by
  have hn := disjoint_right.mp hd hy
  rw [block,block,erase_insert (by simp [hn]),insert_erase hx]

theorem block_endpoint (hd : Disjoint L R) {v : α} (hy : y ∈ R)
    (h : y ∈ block L x v) : y = v := by
  rcases mem_block_iff.mp h with e | ⟨_,h'⟩
  · exact e
  · exact False.elim (disjoint_left.mp hd h' hy)

def ExactSwap (L R U V : Finset α) (x y : α) : Prop :=
  U = block L x y ∧ V = block R y x

theorem ExactSwap.symm {U V : Finset α} (h : ExactSwap L R U V x y)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    ExactSwap U V L R y x := by
  rw [h.1,h.2]
  exact ⟨(block_undo hd hx hy).symm,(block_undo hd.symm hy hx).symm⟩

theorem ExactSwap.unique {U V : Finset α} {u v : α} (h : ExactSwap L R U V x y)
    (g : ExactSwap L R U V u v) (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    x = u ∧ y = v := by
  have h1 : x ∈ block R v u := by rw [← g.2,h.2]; exact mem_block _ _ _
  have h2 : y ∈ block L u v := by rw [← g.1,h.1]; exact mem_block _ _ _
  exact ⟨block_endpoint hd.symm hx h1,block_endpoint hd hy h2⟩

omit [DecidableEq α] in
theorem sum_pairs (P Q : Finset α) (f : α → α → Prop)
    [DecidablePred (fun a : α × α => f a.1 a.2)] :
    (∑ x ∈ P, ∑ y ∈ Q, ind (f x y)) =
      (((P ×ˢ Q).filter (fun a => f a.1 a.2) : Finset (α × α)).card : ℚ) := by
  classical
  rw [← sum_ind_eq,sum_product]

theorem swap_uniqueness_count (hd : Disjoint L R) (U V : Finset α) :
    ∑ x ∈ L, ∑ y ∈ R, ind (ExactSwap L R U V x y) ≤
      ind (∃ x ∈ L, ∃ y ∈ R, ExactSwap L R U V x y) := by
  classical
  by_cases e : ∃ x ∈ L, ∃ y ∈ R, ExactSwap L R U V x y
  · rw [ind_true e, sum_pairs]
    norm_cast
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hab,h⟩ := mem_filter.mp ha
    have pair := ExactSwap.unique h (mem_filter.mp hb).2 hd (mem_product.mp hab).1
      (mem_product.mp hab).2
    exact Prod.ext pair.1 pair.2
  · rw [ind_false e]
    apply le_of_eq
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
      ind_false (fun h => e ⟨x,hx,y,hy,h⟩)

section Cyclic
variable {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Board.swaps_at_most_two (board : Board A)
    {L R : Finset (ZMod N)} (hl : L ⊆ A) (hr : R ⊆ A) (hd : Disjoint L R)
    (z : ZMod N) :
    ∑ x ∈ L, ∑ y ∈ R, ind (disp (block L x y) (block R y x) = z) ≤ 2 := by
  classical
  rw [sum_pairs]
  norm_cast
  apply board.two_differences (X:=Prod.fst) (Y:=Prod.snd) (z:=disp L R-z)
  · exact fun _ hi => hl (mem_product.mp (mem_filter.mp hi).1).1
  · exact fun _ hi => hr (mem_product.mp (mem_filter.mp hi).1).2
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact fun eq => disjoint_left.mp hd hx (eq.symm ▸ hy)
  · exact fun _ _ _ _ a b => Prod.ext a b
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp mem
    rw [disp_block hd hx hy] at eq
    rw [← eq]
    abel

theorem Fixed.reverse_swaps (h : Fixed A s P Q z) (board : Board A)
    (L R : Finset (ZMod N)) :
    ∑ i ∈ s, ind (∃ x ∈ P i, ∃ y ∈ Q i, ExactSwap (P i) (Q i) L R x y) ≤ 2 := by
  classical
  let T := s.filter (fun i => ∃ x ∈ P i, ∃ y ∈ Q i, ExactSwap (P i) (Q i) L R x y)
  rw [sum_ind_eq]
  norm_cast
  change T.card ≤ 2
  have good (i : ι) (hi : i ∈ T) :
      ∃ x y, x ∈ P i ∧ y ∈ Q i ∧ ExactSwap (P i) (Q i) L R x y := by
    obtain ⟨x,hx,y,hy,eq⟩ := (mem_filter.mp hi).2
    exact ⟨x,y,hx,hy,eq⟩
  choose! X Y good using good
  have sub : T ⊆ s := filter_subset _ _
  apply board.two_differences (X:=X) (Y:=Y) (z:=z-disp L R)
  · exact fun _ hi => h.pos _ (sub hi) (good _ hi).1
  · exact fun _ hi => h.neg _ (sub hi) (good _ hi).2.1
  · intro i hi eq
    exact disjoint_left.mp (h.disj _ (sub hi)) (good _ hi).1 (eq.symm ▸ (good _ hi).2.1)
  · intro i hi j hj a b
    obtain ⟨x,y,e⟩ := good i hi
    obtain ⟨u,v,f⟩ := good j hj
    have ei := e.symm (h.disj i (sub hi)) x y
    have ej := f.symm (h.disj j (sub hj)) u v
    exact h.inj i (sub hi) j (sub hj)
      (by rw [ei.1,ej.1,a,b]) (by rw [ei.2,ej.2,a,b])
  · intro i hi
    obtain ⟨x,y,e⟩ := good i hi
    rw [e.1,e.2,disp_block (h.disj _ (sub hi)) x y,h.shift _ (sub hi)]
    abel

theorem Fixed.exceptions (h : Fixed A s P Q z) (board : Board A)
    (t : Finset ι) :
    ∑ i ∈ s, ∑ x ∈ P i, ∑ y ∈ Q i,
      ind (∃ j ∈ t, ExactSwap (P i) (Q i) (P j) (Q j) x y) ≤ (t.card : ℚ) * 2 := by
  classical
  let F (i j : ι) (x y : ZMod N) := ExactSwap (P i) (Q i) (P j) (Q j) x y
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, ind (∃ x ∈ P i, ∃ y ∈ Q i, F i j x y) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ x ∈ P i, ∑ y ∈ Q i, ∑ j ∈ t, ind (F i j x y) := by
          apply sum_le_sum
          intro x hx
          apply sum_le_sum
          intro y hy
          by_cases e : ∃ j ∈ t, F i j x y
          · obtain ⟨j,hj,hf⟩ := e
            exact (ind_mono (fun _ => hf)).trans (single_le_sum (f:=fun a => ind (F i a x y))
              (fun _ _ => ind_nonneg _) hj)
          · exact (ind_false e).le.trans (sum_nonneg (fun _ _ => ind_nonneg _))
        _ = ∑ j ∈ t, ∑ x ∈ P i, ∑ y ∈ Q i, ind (F i j x y) := by
          simp_rw [sum_comm (s:=Q i) (t:=t)]
          rw [sum_comm]
        _ ≤ _ := sum_le_sum fun j _ => swap_uniqueness_count (h.disj _ hi) (P j) (Q j)
    _ ≤ _ := by
      rw [sum_comm]
      have c := sum_le_sum (s:=t) (fun j _ => h.reverse_swaps board (P j) (Q j))
      rw [sum_const,nsmul_eq_mul] at c
      exact c

end Cyclic
end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Small.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

def small22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card = 2 ∧ (Q i).card = 2)

theorem basic22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α)
    (large : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
    5/16 * (1 - slack s P Q) + ((small22 s P Q).card : ℚ) / 96 := by
  unfold slack small22
  rw [sub_sub_cancel, ← sum_ind_eq,mul_sum,sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases e : (P i).card = 2 ∧ (Q i).card = 2
  · rw [ind_true e, e.1, e.2]
    norm_num [mass,cost,Nat.choose]
  · rw [ind_false e,zero_div,add_zero,← ratio_mul_cost]
    exact mul_le_mul_of_nonneg_right (ratio_four_except (large i hi) e) (cost_pos _ _).le

theorem mass_s4 (h : Rows A s P Q) (board : Board A)
    (hc : Crossing s P Q) (large : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card)
    (hm : Fixed A t P Q z) (ht : t ⊆ small22 s P Q) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
      5/16 + (((small22 s P Q).card:ℚ) - t.card)/64 := by
  classical
  let V := small22 s P Q \ t
  have sub (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).1
  have pos (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).2.1
  have neg (i : ι) (hi : i ∈ t) := (mem_filter.mp (ht hi)).2.2
  have upper := uncovered_bound (t:=t) (k:=2) h.disj hc (by
    intro σ u hu active
    exact (hm.mono hu).image_bound22 board (fun i hi => pos i (hu hi))
      (fun i hi => neg i (hu hi)) σ active)
  let bad (i : ι) (x y : ZMod N) := ∃ j ∈ V, ExactSwap (P i) (Q i) (P j) (Q j) x y
  let B (i : ι) := ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y)
  have lower (i : ι) (hi : i ∈ t) :
      (4 - B i) * (1/60) ≤
        prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
    have exc (x : ZMod N) (hx : x ∈ P i) (y : ZMod N) (hy : y ∈ Q i)
        (j : ι) (hj : j ∈ s) (f : Fits (P i) (Q i) x y (P j) (Q j))
        (empty : (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0) : bad i x y := by
      have u := card_le_card (f.internal empty).1
      have v := card_le_card (f.internal empty).2
      have d := hm.disj i hi
      rw [block_card d hx hy,pos i hi] at u
      rw [block_card d.symm hy hx,neg i hi] at v
      have sum := large j hj
      have a : (P j).card = 2 := by omega
      have b : (Q j).card = 2 := by omega
      have pair := f.exact_of_size d hx hy empty (by rw [pos i hi,a]) (by rw [neg i hi,b])
      refine ⟨j,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,a,b⟩,?_⟩,pair⟩
      intro hj'
      apply board.no_exact_swap (hm.pos i hi) (hm.neg i hi) d hx hy
      rw [← pair.1,← pair.2,hm.shift i hi,hm.shift j hj']
    have ch := one_image_charge h.disj hc (sub i hi) (bad i) (c:=3/5) (by norm_num)
      (by rw [pos i hi, neg i hi]; norm_num [interleave,Nat.choose])
      (by rw [pos i hi, neg i hi]; norm_num [interleave,Nat.choose]) exc
    rw [pos i hi, neg i hi] at ch
    unfold B
    norm_num [cost,Nat.choose] at ch
    exact ch
  have low := sum_le_sum lower
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at low
  have high : ∑ i ∈ t, B i ≤ (V.card : ℚ)*2 := hm.exceptions board V
  have vs : (V.card : ℚ) = (small22 s P Q).card - (t.card:ℚ) := by
    unfold V
    rw [card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]
  rw [vs] at high
  have mid := low.trans upper
  push_cast at mid
  linarith [basic22 s P Q large]

theorem Fixed.balanced_medium (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 5/16 := by
  have ht : small22 s P Q ⊆ s := filter_subset _ _
  have bound := mass_s4 h.toRows board (h.crossing_of_balanced board.valid bal) (fun i hi => by
    have := big i hi
    have := bal i hi
    omega) (h.mono ht) (Subset.refl _)
  simpa using bound

theorem sum_mass_strip {α : Type*} [DecidableEq α] {U V : ι → Finset α} {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ U i) (hy : ∀ i ∈ s, Y ⊆ V i) :
    ∑ i ∈ s, mass (U i).card (V i).card =
      mass X.card Y.card * ∑ i ∈ s, mass (U i \ X).card (V i \ Y).card := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mass_remove, card_sdiff_of_subset (hx i hi), card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]

theorem Fixed.balanced_strict (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (hz : z ≠ 0) :
    ∑ i ∈ s, mass (P i).card (Q i).card < 1/3 := by
  classical
  induction s using Finset.strongInductionOn generalizing P Q z with
  | _ s ih =>
    by_cases big : ∀ i ∈ s, 2 ≤ (P i).card
    · exact lt_of_le_of_lt (h.balanced_medium board bal big) (by norm_num)
    push Not at big
    obtain ⟨i,hi,lt⟩ := big
    have one : (P i).card = 1 := by
      by_contra no
      have zero : (P i).card = 0 := by omega
      have qzero := (bal i hi).symm.trans zero
      apply hz
      rw [← h.shift i hi,card_eq_zero.mp zero,card_eq_zero.mp qzero]
      simp [disp]
    have two := (bal i hi).symm.trans one
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    obtain ⟨y,hy⟩ := card_eq_one.mp two
    have neq : x ≠ y := by simpa [hx,hy] using h.disj i hi
    have pos := h.pos i hi (show x ∈ P i by simp [hx])
    have neg := h.neg i hi (show y ∈ Q i by simp [hy])
    have newz : z - disp {y} {x} ≠ 0 := by
      intro e
      rw [← h.shift i hi,hx,hy] at e
      simp only [disp] at e
      have d : x - y = y - x := by simpa using sub_eq_zero.mp e
      exact neq (board.double _ pos _ neg (sub_eq_sub_iff_add_eq_add.mp d))
    have cross := h.crossing_of_balanced board.valid bal
    have sub := erase_subset i s
    have lp (j : ι) (hj : j ∈ s.erase i) : ({y} : Finset _) ⊆ P j := by
      obtain ⟨a,ha,hy'⟩ := cross j (sub hj) i hi (mem_erase.mp hj).1
      have : a = y := by simpa [hy] using hy'
      exact singleton_subset_iff.mpr (this ▸ ha)
    have lq (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ Q j := by
      obtain ⟨a,hx',ha⟩ := cross i hi j (sub hj) (mem_erase.mp hj).1.symm
      have : a = x := by simpa [hx] using hx'
      exact singleton_subset_iff.mpr (this ▸ ha)
    have res := ih _ (erase_ssubset hi) ((h.mono sub).strip lp lq) (by
      intro j hj
      rw [card_sdiff_of_subset (lp j hj),card_sdiff_of_subset (lq j hj),
        bal j (sub hj),card_singleton,card_singleton]) newz
    rw [← add_sum_erase s _ hi,one,two,sum_mass_strip lp lq,card_singleton,card_singleton]
    rw [show mass 1 1 = 1/4 by norm_num [mass]]
    linarith

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Gain.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

theorem mass_comm (p q : ℕ) : mass p q = mass q p := by
  unfold mass
  rw [Nat.add_comm]

theorem charge23 (h : Rows A s P Q) (board : Board A)
    (hc : Crossing s P Q) (hp : ∀ i ∈ s, 2 ≤ (P i).card) (hq : ∀ i ∈ s, 3 ≤ (Q i).card)
    (hm : Fixed A t P Q z) (sub : t ⊆ s)
    (tp : ∀ i ∈ t, (P i).card = 2) (tq : ∀ i ∈ t, (Q i).card = 3)
    (d : ∀ j ∈ s, (P j).card = 2 → (Q j).card = 3 →
      disp (P j) (Q j) = z ∨ disp (P j) (Q j) = z') :
    (t.card : ℚ) * (if z' = z then 1/90 else 1/135) ≤ slack s P Q := by
  have upper := uncovered_bound (t:=t) (k:=3) h.disj hc (by
    intro σ u hu active
    exact (hm.mono hu).image_bound23 board (fun i hi => tp i (hu hi))
      (fun i hi => tq i (hu hi)) σ active)
  let bad (i : ι) (x y : ZMod N) := disp (block (P i) x y) (block (Q i) y x) = z'
  have lower (i : ι) (hi : i ∈ t) :
      3 * (if z' = z then 1/90 else 1/135) ≤
        prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) := by
    have exc (x : ZMod N) (hx : x ∈ P i) (y : ZMod N) (hy : y ∈ Q i)
        (j : ι) (hj : j ∈ s) (f : Fits (P i) (Q i) x y (P j) (Q j))
        (e : (P j \ (P i ∪ Q i)).card + (Q j \ (P i ∪ Q i)).card = 0) : bad i x y := by
      have disj := hm.disj _ hi
      have pair := f.exact_of_size disj hx hy e ((tp _ hi).le.trans (hp _ hj))
        ((tq _ hi).le.trans (hq _ hj))
      have dj := d j hj (by rw [pair.1,block_card disj hx hy,tp _ hi])
        (by rw [pair.2,block_card disj.symm hy hx,tq _ hi])
      rw [pair.1,pair.2] at dj
      exact dj.resolve_left (fun u => board.no_exact_swap (hm.pos i hi) (hm.neg i hi)
        disj hx hy (u.trans (hm.shift i hi).symm))
    have ch := one_image_charge h.disj hc (sub hi) (bad i) (c:=2/3) (by norm_num)
      (by rw [tp i hi,tq i hi]; norm_num [interleave,Nat.choose])
      (by rw [tp i hi,tq i hi]; norm_num [interleave,Nat.choose]) exc
    rw [tp i hi,tq i hi] at ch
    norm_num [cost,Nat.choose] at ch
    split
    · next eq =>
      have no : ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y) = 0 := by
        apply sum_eq_zero
        intro x hx
        apply sum_eq_zero
        intro y hy
        exact ind_false (fun a => board.no_exact_swap (hm.pos i hi) (hm.neg i hi)
          (hm.disj i hi) hx hy ((show disp _ _ = z' from a).trans (eq.trans (hm.shift i hi).symm)))
      rw [no] at ch
      linarith
    · have u : ∑ x ∈ P i, ∑ y ∈ Q i, ind (bad i x y) ≤ 2 :=
        board.swaps_at_most_two (hm.pos i hi) (hm.neg i hi) (hm.disj i hi) z'
      linarith
  have total := (sum_le_sum lower).trans upper
  rw [sum_const,nsmul_eq_mul] at total
  push_cast at total
  linarith

theorem Fixed.mass23 (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, 2 ≤ (P i).card) (g : ∀ i ∈ s, (Q i).card = (P i).card + 1) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 9/32 := by
  let T := s.filter (fun i => (P i).card = 2)
  have hc := (h.symm.crossing_of_gain board.valid g).symm
  have sub : T ⊆ s := filter_subset _ _
  have tp (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2
  have tq (i : ι) (hi : i ∈ T) : (Q i).card = 3 := by rw [g i (sub hi),tp i hi]
  have ch := charge23 h.toRows board hc hp (fun i hi => by rw [g i hi]; have := hp i hi; omega)
    (h.mono sub) sub tp tq (z':=z) (fun i hi _ _ => Or.inl (h.shift i hi))
  rw [if_pos rfl] at ch
  have bound : ∑ i ∈ s, mass (P i).card (Q i).card ≤
      9/32 * (1 - slack s P Q + T.card * (1/90)) := by
    unfold slack T
    rw [sub_sub_cancel,← sum_ind_eq,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases small : (P i).card = 2
    · rw [ind_true small,g i hi,small]
      norm_num [mass,cost,Nat.choose]
    · rw [ind_false small,zero_mul,add_zero,← ratio_mul_cost]
      have size := hp i hi
      have q := g i hi
      exact mul_le_mul_of_nonneg_right
        ((ratio_seven (show 7 ≤ (P i).card + (Q i).card by omega)).trans (by norm_num))
        (cost_pos _ _).le
  linarith

omit [NeZero N] in
theorem Fixed.two_small_force (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (one : (Q i).card = 1) (two : (Q j).card = 1) :
    ∃ X Y : Finset (ZMod N), X.card = 2 ∧ Y.card = 2 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  have hc := h.crossing_of_gain board.valid gain
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have xp (k : ι) (hk : k ∈ s) (hne : k ≠ i) : x ∈ P k := by
    obtain ⟨a,ha,ha'⟩ := hc k hk i hi hne
    exact (show a = x by simpa [hx] using ha') ▸ ha
  have yp (k : ι) (hk : k ∈ s) (hne : k ≠ j) : y ∈ P k := by
    obtain ⟨a,ha,ha'⟩ := hc k hk j hj hne
    exact (show a = y by simpa [hy] using ha') ▸ ha
  have yi := yp i hi ne
  have xj := xp j hj ne.symm
  have xy : x ≠ y := fun e => disjoint_left.mp (h.disj i hi) yi (by simp [hx,e])
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((P i).erase y).card = 1 by
    rw [card_erase_of_mem yi,gain i hi,one])
  obtain ⟨v,hv⟩ := card_eq_one.mp (show ((P j).erase x).card = 1 by
    rw [card_erase_of_mem xj,gain j hj,two])
  have yu : y ≠ u := fun eq => notMem_erase y (P i) (by rw [hu,eq]; simp)
  have xv : x ≠ v := fun eq => notMem_erase x (P j) (by rw [hv,eq]; simp)
  have up : P i = {y,u} := by rw [← hu,insert_erase yi]
  have vp : P j = {x,v} := by rw [← hv,insert_erase xj]
  have uv : u ≠ v := by
    intro same
    have eq := (h.shift i hi).trans (h.shift j hj).symm
    rw [up,vp,hx,hy] at eq
    simp [disp,yu,xv] at eq
    rw [same] at eq
    apply xy
    apply board.double _ (h.pos _ hj xj) _ (h.pos _ hi yi)
    linear_combination -eq
  refine ⟨{x,y},{u,v},card_pair xy,card_pair uv,?_⟩
  intro k hk ki kj
  have xk := xp k hk ki
  have yk := yp k hk kj
  have uk : u ∈ Q k := by
    obtain ⟨a,ha,hak⟩ := hc i hi k hk ki.symm
    rw [up,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) yk hak)
    · exact hak
  have vk : v ∈ Q k := by
    obtain ⟨a,ha,hak⟩ := hc j hj k hk kj.symm
    rw [vp,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) xk hak)
    · exact hak
  exact ⟨insert_subset xk (singleton_subset_iff.mpr yk),insert_subset uk (singleton_subset_iff.mpr vk)⟩

omit [NeZero N] in
theorem Fixed.gain_one_count (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1) :
    (s.filter (fun i => (Q i).card = 1)).card ≤ 2 := by
  by_contra no
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp (lt_of_not_ge no)
  obtain ⟨hi,one⟩ := mem_filter.mp hi
  obtain ⟨hj,two⟩ := mem_filter.mp hj
  obtain ⟨hk,three⟩ := mem_filter.mp hk
  obtain ⟨_,Y,_,size,f⟩ := h.two_small_force board gain hi hj ij one two
  have := card_le_card (f k hk ik.symm jk.symm).2
  omega

theorem Fixed.gain_one (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1)
    (pos : ∀ i ∈ s, 1 ≤ (Q i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 9/32 := by
  classical
  by_cases first : ∃ i ∈ s, (Q i).card = 1
  · obtain ⟨i,hi,one⟩ := first
    have sub := erase_subset i s
    rw [← add_sum_erase s _ hi, gain i hi, one]
    by_cases second : ∃ j ∈ s.erase i, (Q j).card = 1
    · obtain ⟨j,hj,two⟩ := second
      obtain ⟨X,Y,x,y,pins⟩ := h.two_small_force board gain hi (sub hj)
        (mem_erase.mp hj).1.symm one two
      have rest := erase_subset j (s.erase i)
      have ss := rest.trans sub
      have force (k : ι) (hk : k ∈ (s.erase i).erase j) :=
        pins k (ss hk) (mem_erase.mp (rest hk)).1 (mem_erase.mp hk).1
      have p (k : ι) (hk : k ∈ (s.erase i).erase j) := (force k hk).1
      have q (k : ι) (hk : k ∈ (s.erase i).erase j) := (force k hk).2
      have rem := (h.mono ss).strip p q
      have diff (k : ι) (hk : k ∈ (s.erase i).erase j) :
          (P k \ X).card = (Q k \ Y).card + 1 := by
        have := card_le_card (q k hk)
        rw [card_sdiff_of_subset (p k hk), card_sdiff_of_subset (q k hk),gain k (ss hk)]
        omega
      have low := mass_bound rem.disj (rem.crossing_of_gain board.valid diff)
        (c:=1/2) (by norm_num) (fun k hk => ratio_one (by rw [diff k hk]; omega))
      rw [← add_sum_erase _ _ hj, gain j (sub hj),two,sum_mass_strip p q,x,y]
      norm_num [show mass (1+1) 1 = 1/8 by norm_num [mass],
        show mass 2 2 = 1/16 by norm_num [mass]]
      linarith
    · push Not at second
      obtain ⟨x,hx⟩ := card_eq_one.mp one
      have p (j : ι) (hj : j ∈ s.erase i) : ({x} : Finset _) ⊆ P j := by
        obtain ⟨a,ha,ha'⟩ := h.crossing_of_gain board.valid gain j (sub hj) i hi (mem_erase.mp hj).1
        exact singleton_subset_iff.mpr ((show a = x by simpa [hx] using ha') ▸ ha)
      have q (j : ι) (_ : j ∈ s.erase i) : (∅ : Finset (ZMod N)) ⊆ Q j := empty_subset _
      have rem := (h.mono sub).strip p q
      have bal (j : ι) (hj : j ∈ s.erase i) :
          (P j \ {x}).card = (Q j \ ∅).card := by
        rw [card_sdiff_of_subset (p j hj),card_singleton,gain j (sub hj)]
        simp
      have low := rem.balanced_medium board bal (by
        intro j hj
        have := second j hj
        have := pos j (sub hj)
        rw [bal j hj,sdiff_empty]
        omega)
      rw [sum_mass_strip p q,card_singleton,card_empty]
      rw [show mass (1+1) 1 = 1/8 by norm_num [mass],show mass 1 0 = 1/2 by norm_num [mass]]
      linarith
  · push Not at first
    have rev := h.symm.mass23 board (by
      intro i hi
      have := first i hi
      have := pos i hi
      omega) gain
    exact le_trans (sum_le_sum fun i _ => (mass_comm _ _).le) rev

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Nested.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}

def FourPins (σ : Ranking α) (P Q L R : Finset α) (x y a b : α) : Prop :=
  (((Sep σ L R ∧ Extreme false σ L a) ∧ Extreme true σ R b) ∧
     Extreme false σ P x) ∧ Extreme true σ Q y

theorem prob_four_pins (hd : Disjoint L R)
    (hp : P ⊆ L) (hq : Q ⊆ R) (hx : x ∈ P) (hy : y ∈ Q)
    (ha : a ∈ L) (hb : b ∈ R) (na : a ∉ P) (nb : b ∉ Q) :
    prob (fun σ => FourPins σ P Q L R x y a b) =
      cost L.card R.card / ((L.card:ℚ)*R.card) / ((P.card:ℚ)*Q.card) := by
  have p := ((sep_stable (Or.inl hp) (Or.inr (hd.mono_left hp))).and
    (extreme_stable hp na false)).and (extreme_stable_off hb (hd.mono_left hp) true)
  have q := ((sep_stable (Or.inr (hd.symm.mono_left hq)) (Or.inl hq)).and
    (extreme_stable_off ha (hd.symm.mono_left hq) false)).and (extreme_stable hq nb true)
  unfold FourPins
  rw [prob_extremes p q (hd.mono hp hq) hx hy,prob_pinned hd ha hb (Subset.refl _) (Subset.refl _) hd]

theorem Gap.nested_swap (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (left : σ y < σ b) (right : σ a < σ x) :
    FourPins (flipAt a b σ) (block P x y) (block Q y x)
      (block P x y ∪ (L \ (P ∪ Q))) (block Q y x ∪ (R \ (P ∪ Q))) y x a b := by
  have na := h.outside (left.trans k.img.mid) right
  have nb := h.outside left (k.img.mid.trans right)
  have off (u : α) (hu : u ∈ P ∪ Q) : flipAt a b σ u = σ u := by
    have ua : u ≠ a := fun e => na (e ▸ hu)
    have ub : u ≠ b := fun e => nb (e ▸ hu)
    rw [flipAt_apply,Equiv.swap_apply_of_ne_of_ne ua ub]
  have sub : block Q y x ⊆ P ∪ Q := by rw [union_comm]; exact block_subset _ h.pos _
  have ea : Extreme false (flipAt a b σ) (block P x y ∪ (L \ (P ∪ Q))) a := by
    intro u hu
    change flipAt a b σ u ≤ flipAt a b σ a
    rcases mem_union.mp hu with hm | hm
    · rw [off _ (block_subset _ h.neg _ hm),flipAt_apply,Equiv.swap_apply_left]
      exact ((show σ u ≤ σ y from h.img.1.2 u hm).trans_lt left).le
    · have hl := (mem_sdiff.mp hm).1
      by_cases ua : u = a
      · rw [ua]
      have ub : u ≠ b := fun e => disjoint_left.mp k.disj hl (e.symm ▸ k.neg)
      rw [flipAt_apply,flipAt_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ua ub]
      exact (k.left hl ua).le
  have eb : Extreme true (flipAt a b σ) (block Q y x ∪ (R \ (P ∪ Q))) b := by
    intro u hu
    change flipAt a b σ b ≤ flipAt a b σ u
    rcases mem_union.mp hu with hm | hm
    · rw [off _ (sub hm),flipAt_apply,Equiv.swap_apply_right]
      exact (right.trans_le (show σ x ≤ σ u from h.img.2 u hm)).le
    · have hr := (mem_sdiff.mp hm).1
      by_cases ub : u = b
      · rw [ub]
      have ua : u ≠ a := fun e => disjoint_right.mp k.disj hr (e.symm ▸ k.pos)
      rw [flipAt_apply,flipAt_apply,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne ua ub]
      exact (k.right hr ub).le
  have mid : flipAt a b σ a < flipAt a b σ b := by simpa using k.img.mid
  refine ⟨⟨⟨⟨?_,ea⟩,eb⟩,?_⟩,?_⟩
  · intro u hu v hv
    exact lt_of_le_of_lt (ea u hu) (mid.trans_le (eb v hv))
  · intro u hu
    change flipAt a b σ u ≤ flipAt a b σ y
    rw [off _ (block_subset _ h.neg _ hu),off _ (mem_union_right _ h.neg)]
    exact h.img.1.2 u hu
  · intro u hu
    change flipAt a b σ x ≤ flipAt a b σ u
    rw [off _ (mem_union_left _ h.pos),off _ (sub hu)]
    exact h.img.2 u hu

def Within (σ : Ranking α) (x y : α) (L R : Finset α) : Prop :=
  ∃ a ∈ L, ∃ b ∈ R, Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x

def nestingRatio (p q i j : ℕ) : ℚ := ((i:ℚ)*j) / (((p+i:ℕ):ℚ)*(q+j:ℕ))

theorem prob_image_within_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) :
    prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) ≤
      prob (fun σ => Image σ P Q x y) *
      interleave P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card *
      nestingRatio P.card Q.card (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card := by
  let I := L \ (P ∪ Q)
  let J := R \ (P ∪ Q)
  let U := block P x y ∪ I
  let V := block Q y x ∪ J
  let F (e : α × α) (σ : Ranking α) :=
    FourPins (flipAt e.1 e.2 σ) (block P x y) (block Q y x) U V y x e.1 e.2
  have start : prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) ≤
      ∑ e ∈ I ×ˢ J, prob (F e) := by
    apply prob_le_sum
    rintro σ ⟨img,a,ha,b,hb,invert,left,right⟩
    have h := Gap.mk hd hx hy img
    have k := Gap.mk he ha hb invert
    have ai : a ∈ I := mem_sdiff.mpr ⟨ha,h.outside (left.trans invert.mid) right⟩
    have bj : b ∈ J := mem_sdiff.mpr ⟨hb,h.outside left (invert.mid.trans right)⟩
    exact ⟨(a,b),mem_product.mpr ⟨ai,bj⟩,h.nested_swap k left right⟩
  have each (e : α × α) (h : e ∈ I ×ˢ J) :
      prob (F e) = cost U.card V.card / ((U.card:ℚ)*V.card) / ((P.card:ℚ)*Q.card) := by
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have ne1 : e.1 ∉ block P x y := fun hu => (mem_sdiff.mp ha).2 (block_subset _ hy _ hu)
    have ne2 : e.2 ∉ block Q y x := fun hv => (mem_sdiff.mp hb).2 (by
      rw [union_comm]; exact block_subset _ hx _ hv)
    let G (σ : Ranking α) := FourPins σ (block P x y) (block Q y x) U V y x e.1 e.2
    have val := prob_four_pins (show Disjoint U V from merged_disjoint hd hx hy he)
      (show block P x y ⊆ U from subset_union_left) (show block Q y x ⊆ V from subset_union_left)
      (mem_block _ _ _) (mem_block _ _ _) (mem_union_right _ ha) (mem_union_right _ hb) ne1 ne2
    rw [block_card hd hx hy,block_card hd.symm hy hx] at val
    exact (prob_flip e.1 e.2 G).trans val
  have u : U.card = P.card+I.card := merged_card hd hx hy L
  have v : V.card = Q.card+J.card := by
    simpa [V,J,union_comm Q P] using merged_card hd.symm hy hx R
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,card_product,u,v,interleave_cost] at start
  apply start.trans_eq
  rw [prob_image hd hx hy]
  unfold nestingRatio I J
  push_cast
  ring

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/NestedCharge.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def saving (k : ℕ) : ℚ := if k = 3 then 23/56 else 13/30

theorem saving_pos (k : ℕ) : 0 < saving k := by unfold saving; split <;> norm_num

theorem saving_le (k : ℕ) : saving k ≤ 1 := by unfold saving; split <;> norm_num

private theorem outer_interleave {k i j : ℕ} (rank : k = 3 ∨ k = 4) (pos : 1 ≤ i+j) :
    interleave k k i j ≤ 1 - saving k := by
  apply interleave_bound _ _ _ pos
  · exact sub_nonneg.mpr (saving_le _)
  all_goals rcases rank with rfl | rfl <;> norm_num [interleave,saving,Nat.choose]

set_option maxHeartbeats 1500000 in
private theorem inner_interleave {k i j : ℕ} (rank : k = 3 ∨ k = 4) (pos : 1 ≤ i+j)
    (hi : i ≤ 3) (hj : j ≤ 3) :
    interleave k k i j * (1 + nestingRatio k k i j / 2) ≤ 1 - saving k := by
  rcases rank with rfl | rfl <;> interval_cases i <;> interval_cases j <;>
    first | omega | norm_num [interleave,saving,nestingRatio,Nat.choose]

variable {α ι : Type*} [DecidableEq α]

def Internal (P Q : Finset α) (x y : α) (L R : Finset α) : Prop :=
  x ∈ P ∧ y ∈ Q ∧ Fits P Q x y L R ∧
  (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0

def lost (s : Finset ι) (P Q : ι → Finset α) (i : ι) : ℚ :=
  ∑ x ∈ P i, ∑ y ∈ Q i, ∑ j ∈ s, ind (Internal (P i) (Q i) x y (P j) (Q j))

variable [Fintype α] {P Q L R : Finset α} {x y : α}

private theorem pin_pair (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (he : Disjoint L R) (fit : Fits P Q x y L R)
    {k : ℕ} (pk : P.card = k) (qk : Q.card = k)
    (rank : k = 3 ∨ k = 4) (mark : Prop) (sizes : mark → L.card ≤ 4 ∧ R.card ≤ 4) :
    prob (fun σ => Image σ P Q x y ∧ Sep σ L R) +
      ind mark * prob (fun σ => Image σ P Q x y ∧ Within σ x y L R) / 2 ≤
    prob (fun σ => Image σ P Q x y) *
      ((1-saving k) * cost (L \ (P ∪ Q)).card (R \ (P ∪ Q)).card +
      saving k * ind (Internal P Q x y L R)) := by
  let i := (L \ (P ∪ Q)).card
  let j := (R \ (P ∪ Q)).card
  have sep := prob_image_sep_le hd hx hy he fit.pinL fit.pinR
  have nest := prob_image_within_le hd hx hy he
  rw [pk,qk] at sep nest
  apply le_trans (add_le_add sep
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left nest (ind_nonneg mark))
      (by norm_num : (0:ℚ) ≤ 2)))
  let pr := prob (fun σ => Image σ P Q x y)
  have factor : pr * interleave k k i j * cost i j +
      ind mark * (pr * interleave k k i j * cost i j * nestingRatio k k i j) / 2 =
      pr * (interleave k k i j * (1 + ind mark * nestingRatio k k i j / 2) * cost i j) := by
    ring
  rw [factor]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
  by_cases zero : i+j=0
  · rw [ind_true (show Internal P Q x y L R from ⟨hx,hy,fit,zero⟩)]
    change interleave k k i j * (1 + ind mark * nestingRatio k k i j / 2) * cost i j ≤
      (1-saving k) * cost i j + saving k * 1
    obtain ⟨zi,zj⟩ := Nat.add_eq_zero_iff.mp zero
    rw [zi,zj]
    rcases rank with rfl | rfl <;> norm_num [interleave,nestingRatio,Nat.choose,cost,saving]
  have pos : 1 ≤ i+j := by omega
  apply le_add_of_le_of_nonneg _ (mul_nonneg (saving_pos _).le (ind_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (cost_pos _ _).le
  by_cases h : mark
  · rw [ind_true h,one_mul]
    have bound {U : Finset α} {a : α} (ha : a ∈ U) (hu : a ∈ P ∪ Q) (l : U.card ≤ 4) :
        (U \ (P ∪ Q)).card ≤ 3 := by
      have sub : U \ (P ∪ Q) ⊆ U.erase a := by
        intro u h
        obtain ⟨i,j⟩ := mem_sdiff.mp h
        exact mem_erase.mpr ⟨fun e => j (e.symm ▸ hu),i⟩
      have c := card_le_card sub
      rw [card_erase_of_mem ha] at c
      omega
    exact inner_interleave rank pos (bound fit.pinL (mem_union_right _ hy) (sizes h).1)
      (bound fit.pinR (mem_union_left _ hx) (sizes h).2)
  · rw [ind_false h,zero_mul,zero_div,add_zero,mul_one]
    exact outer_interleave rank pos

variable {s t : Finset ι} {U V : ι → Finset α}

theorem pinned_deductions (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (sizes : ∀ j ∈ t, (U j).card ≤ 4 ∧ (V j).card ≤ 4)
    {i : ι} (hi : i ∈ s) (hx : x ∈ U i) (hy : y ∈ V i)
    {k : ℕ} (pk : (U i).card = k) (qk : (V i).card = k) (rank : k = 3 ∨ k = 4) :
    prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ) +
      (∑ j ∈ t, prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))) / 2 ≤
    prob (fun σ => Image σ (U i) (V i) x y) *
      ((1-saving k) + saving k * ∑ j ∈ s, ind (Internal (U i) (V i) x y (U j) (V j))) := by
  classical
  let T := s.filter (fun j => Fits (U i) (V i) x y (U j) (V j))
  let C (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Sep σ (U j) (V j))
  let D (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))
  let B (j : ι) := ind (Internal (U i) (V i) x y (U j) (V j))
  let W := U i ∪ V i
  let ext (j : ι) := cost (U j \ W).card (V j \ W).card
  let pr := prob (fun σ => Image σ (U i) (V i) x y)
  have ts : T ⊆ s := filter_subset _ _
  have fit (j : ι) (hj : j ∈ T) := (mem_filter.mp hj).2
  have hcross := fits_crossing (hd i hi) hx hy (cross.mono ts) fit
  have budget : ∑ j ∈ T, ext j ≤ 1 :=
    bollobas (fun j hj => (hd j (ts hj)).mono sdiff_subset sdiff_subset) hcross
  have cover : prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ) ≤
      ∑ j ∈ T, C j := by
    apply prob_le_sum
    rintro σ ⟨im,j,hj,sep⟩
    have ne : i ≠ j := by
      intro e
      subst j
      exact lt_asymm im.mid (sep x hx y hy)
    have f := (Gap.mk (hd i hi) hx hy im).fits_sep (hd j hj)
      (cross j hj i hi ne.symm) (cross i hi j hj ne) sep
    exact ⟨j,mem_filter.mpr ⟨hj,f⟩,im,sep⟩
  have nested : (∑ j ∈ t, D j) = ∑ j ∈ T, ind (j ∈ t) * D j := by
    have zero (j : ι) (hj : j ∈ s) (no : j ∉ T) : D j = 0 := by
      unfold D prob
      have impossible (σ : Ranking α) : ¬ (Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j)) := by
        rintro ⟨im,a,ha,b,hb,m,l,r⟩
        have g := Gap.mk (hd i hi) hx hy im
        have g' := Gap.mk (hd j hj) ha hb m
        have ne : i ≠ j := by
          intro e
          subst j
          have eq := (im.pins m hx hy ha hb (hd i hi)).2
          exact l.ne (congrArg σ eq)
        exact no (mem_filter.mpr ⟨hj,g.fits_nested g' (cross j hj i hi ne.symm)
          (cross i hi j hj ne) l r⟩)
      simpa only [ind_false (impossible _)] using mean_const (Ω:=Ranking α) 0
    have e : T.filter (· ∈ t) ⊆ t := fun _ h => (mem_filter.mp h).2
    rw [← sum_subset e (f:=D) (by
      intro j hj nj
      exact zero j (sub hj) (fun u => nj (mem_filter.mpr ⟨u,hj⟩))),sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases h : j ∈ t <;> simp [h]
  change _ + (∑ j ∈ t, D j)/2 ≤ pr * ((1-saving k)+saving k * ∑ j ∈ s, B j)
  rw [nested]
  apply le_trans (add_le_add_left cover _)
  rw [sum_div,← sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ T, pr * ((1-saving k)*ext j + saving k*B j) := by
      apply sum_le_sum
      intro j hj
      exact pin_pair (hd i hi) hx hy (hd j (ts hj)) (fit j hj) pk qk rank (j ∈ t)
        (fun h => sizes j h)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prob_nonneg _)
      exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (saving_le _)) budget)
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ts (fun _ _ _ => ind_nonneg _))
          (saving_pos _).le)

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/NestedTotal.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {U V : ι → Finset α}

def retained (s t : Finset ι) (U V : ι → Finset α) (i : ι) : ℚ :=
  prob (fun σ => Inverted σ (U i) (V i) ∧ ¬ Covered s U V σ) -
  (∑ j ∈ t, prob (fun σ => Nested σ (U i) (V i) (U j) (V j))) / 2

theorem retained_lower (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (sizes : ∀ j ∈ t, (U j).card ≤ 4 ∧ (V j).card ≤ 4)
    {i : ι} (hi : i ∈ s) {k : ℕ} (pk : (U i).card = k) (qk : (V i).card = k)
    (rank : k = 3 ∨ k = 4) :
    cost k k * saving k - (cost k k / ((k:ℚ)*k)) * saving k * lost s U V i ≤
      retained s t U V i := by
  let G (x y : α) (j : ι) := prob (fun σ => Image σ (U i) (V i) x y ∧ Within σ x y (U j) (V j))
  let C (x y : α) := prob (fun σ => Image σ (U i) (V i) x y ∧ Covered s U V σ)
  let B (x y : α) := ∑ j ∈ s, ind (Internal (U i) (V i) x y (U j) (V j))
  let p := cost k k / ((k:ℚ)*k)
  have both (x : α) (hx : x ∈ U i) (y : α) (hy : y ∈ V i) :
      C x y + (∑ j ∈ t, G x y j) / 2 ≤
        p * (1-saving k) + p * saving k * B x y := by
    have d := pinned_deductions hd cross sub sizes hi hx hy pk qk rank
    rw [prob_image (hd i hi) hx hy, pk,qk,mul_add,← mul_assoc] at d
    exact d
  have inv := prob_inverted (hd i hi)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  rw [pk,qk] at inv
  have split := prob_split (fun σ => Inverted σ (U i) (V i)) (Covered s U V)
  rw [inv,image_inverted_split (hd i hi) (Covered s U V)] at split
  have within : (∑ j ∈ t, prob (fun σ => Nested σ (U i) (V i) (U j) (V j))) ≤
      ∑ x ∈ U i, ∑ y ∈ V i, ∑ j ∈ t, G x y j := by
    rw [sum_comm (s:=U i) (t:=V i)]
    simp_rw [sum_comm (s:=U i) (t:=t)]
    rw [sum_comm (s:=V i) (t:=t)]
    apply sum_le_sum
    intro j hj
    rw [← sum_product']
    apply prob_le_sum
    rintro σ ⟨x,hx,y,hy,a,ha,b,hb,img,inner,l,r⟩
    exact ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,img,a,ha,b,hb,inner,l,r⟩
  have total := sum_le_sum (s:=U i) (fun x hx =>
    sum_le_sum (s:=V i) (fun y hy => both x hx y hy))
  simp only [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,← mul_sum,pk,qk] at total
  have pp : (k : ℚ) * (k * (p * (1 - saving k))) = cost k k * (1-saving k) := by
    have kp : 0 < k := by omega
    unfold p
    field_simp
  rw [pp] at total
  change (∑ x ∈ U i, ∑ y ∈ V i, C x y) + _ = cost k k at split
  change cost k k * saving k - p * saving k *
    (∑ x ∈ U i, ∑ y ∈ V i, B x y) ≤ _
  unfold retained
  linarith

theorem retained_upper (hd : ∀ i ∈ s, Disjoint (U i) (V i))
    (cross : Crossing s U V) (sub : t ⊆ s)
    (w : ι → ℚ) (bounds : ∀ i ∈ t, 0 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ t, w i * retained s t U V i ≤ 2 * slack s U V := by
  classical
  let term (i : ι) (σ : Ranking α) :=
    ind (Inverted σ (U i) (V i) ∧ ¬ Covered s U V σ) -
      (∑ j ∈ t, ind (Nested σ (U i) (V i) (U j) (V j))) / 2
  have point (σ : Ranking α) :
      ∑ i ∈ t, w i * term i σ ≤ 2 * ind (¬ Covered s U V σ) := by
    let T := t.filter (fun i => Inverted σ (U i) (V i))
    let g (i j : ι) := ind (Nested σ (U i) (V i) (U j) (V j))
    have st : T ⊆ t := filter_subset _ _
    have ss := st.trans sub
    have gn (i j : ι) : 0 ≤ g i j := ind_nonneg _
    by_cases cov : Covered s U V σ
    · rw [ind_false (not_not.mpr cov),mul_zero]
      apply sum_nonpos
      intro i hi
      apply mul_nonpos_of_nonneg_of_nonpos (bounds i hi).1
      unfold term
      rw [ind_false (fun h => h.2 cov),zero_sub]
      exact neg_nonpos.mpr (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by norm_num))
    rw [ind_true cov,mul_one]
    have active (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2
    have nested := nested_weight σ (fun i hi => hd i (ss hi)) (cross.mono ss)
      active w (fun i hi => bounds i (st hi))
    have outside (i : ι) (hi : i ∈ t) (hn : i ∉ T) : w i * term i σ ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (bounds i hi).1
      unfold term
      rw [ind_false (fun h => hn (mem_filter.mpr ⟨hi,h.1⟩)),zero_sub]
      exact neg_nonpos.mpr (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by norm_num))
    have smaller : ∑ i ∈ t, w i * term i σ ≤ ∑ i ∈ T, w i * term i σ := by
      rw [← sum_sdiff st,add_le_iff_nonpos_left]
      exact sum_nonpos fun i hi => outside i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    apply smaller.trans
    have each (i : ι) (hi : i ∈ T) :
        w i * term i σ ≤ w i - w i * (∑ j ∈ T, g i j) / 2 := by
      unfold term
      rw [ind_true (And.intro (active i hi) cov),mul_sub,mul_one,← mul_div_assoc]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg st (fun j _ _ => gn i j))
          (bounds i (st hi)).1) (by norm_num)) _
    apply (sum_le_sum each).trans
    rw [sum_sub_distrib,← sum_div]
    exact sub_le_iff_le_add.mpr nested
  have avg := mean_mono point
  rw [mean_sum,mean_mul] at avg
  have eq (i : ι) : mean (term i) = retained s t U V i := by
    have divmean (f : Ranking α → ℚ) :
        mean (fun σ => f σ / 2) = mean f / 2 := by
      unfold mean
      rw [← sum_div]
      ring
    unfold term retained prob
    rw [mean_sub,divmean,mean_sum]
  simp_rw [mean_mul,eq] at avg
  rw [slack_eq hd cross]
  exact avg

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Internal.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

section
variable {α ι : Type*} [DecidableEq α]

theorem Internal.reverse {P Q L R : Finset α} {x y : α}
    (h : Internal P Q x y L R) :
    block L y x ⊆ P ∧ block R x y ⊆ Q := by
  obtain ⟨hx,hy,f,e⟩ := h
  obtain ⟨left,right⟩ := f.internal e
  constructor
  · intro a ha
    rcases mem_block_iff.mp ha with rfl | ⟨neq,h⟩
    · exact hx
    · exact ((mem_block_iff.mp (left h)).resolve_left neq).2
  · intro a ha
    rcases mem_block_iff.mp ha with rfl | ⟨neq,h⟩
    · exact hy
    · exact ((mem_block_iff.mp (right h)).resolve_left neq).2

private theorem sum_change {S T : Finset α} {f : α → ℚ}
    (h : ∀ a, f a ≠ 0 → a ∈ S ∧ a ∈ T) :
    ∑ a ∈ S, f a = ∑ a ∈ T, f a := by
  have l : ∑ a ∈ S ∩ T, f a = ∑ a ∈ S, f a := by
    exact sum_subset inter_subset_left (fun a _ no =>
      Classical.byContradiction fun ne => no (mem_inter.mpr (h a ne)))
  have r : ∑ a ∈ S ∩ T, f a = ∑ a ∈ T, f a := by
    exact sum_subset inter_subset_right (fun a _ no =>
      Classical.byContradiction fun ne => no (mem_inter.mpr (h a ne)))
  exact l.symm.trans r

theorem lost_sum_eq (s t : Finset ι) (P Q : ι → Finset α) :
    ∑ i ∈ t, lost s P Q i =
      ∑ j ∈ s, ∑ x ∈ Q j, ∑ y ∈ P j, ∑ i ∈ t, ind (Internal (P i) (Q i) x y (P j) (Q j)) := by
  let g (i j : ι) (x y : α) := ind (Internal (P i) (Q i) x y (P j) (Q j))
  have changeXY (i j : ι) :
      ∑ x ∈ P i, ∑ y ∈ Q i, g i j x y = ∑ x ∈ Q j, ∑ y ∈ P j, g i j x y := by
    calc
      _ = ∑ x ∈ Q j, ∑ y ∈ Q i, g i j x y := by
        apply sum_change
        intro x hx
        by_contra bad
        apply hx
        apply sum_eq_zero
        intro y _
        exact ind_false (fun h => bad ⟨h.1,h.2.2.1.pinR⟩)
      _ = _ := by
        apply sum_congr rfl
        intro x _
        apply sum_change
        intro y hy
        by_contra bad
        exact hy (ind_false (fun h => bad ⟨h.2.1,h.2.2.1.pinL⟩))
  have one (i : ι) : lost s P Q i = ∑ j ∈ s, ∑ x ∈ Q j, ∑ y ∈ P j, g i j x y := by
    unfold lost
    simp_rw [sum_comm (s:=Q i) (t:=s)]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => changeXY i j
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  exact sum_comm

end

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.internal_lt (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {x y : ZMod N}
    (inte : Internal (P i) (Q i) x y (P j) (Q j)) :
    (P j).card < (P i).card := by
  obtain ⟨hx,hy,f,e⟩ := inte
  by_contra no
  have l := le_of_not_gt no
  have r : (Q i).card ≤ (Q j).card := by rwa [← bal i hi,← bal j hj]
  have eq := f.exact_of_size (h.disj i hi) hx hy e l r
  apply board.no_exact_swap (h.pos _ hi) (h.neg _ hi) (h.disj _ hi) hx hy
  rw [← eq.1, ← eq.2, h.shift i hi,h.shift j hj]

theorem Fixed.lost_three (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card)
    {i : ι} (hi : i ∈ s) (rank : (P i).card = 3) : lost s P Q i = 0 := by
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro y _
  apply sum_eq_zero
  intro j hj
  exact ind_false (fun u => (h.internal_lt board bal hi hj u).not_ge
    (rank.le.trans (large _ hj)))

theorem Fixed.internal_count (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (sub : t ⊆ s) (rank : ∀ i ∈ t, (P i).card = 4)
    {j : ι} (hj : j ∈ s) (three : (P j).card = 3)
    {x y : ZMod N} (hx : x ∈ Q j) (hy : y ∈ P j) :
    ∑ i ∈ t, ind (Internal (P i) (Q i) x y (P j) (Q j)) ≤ 1 := by
  classical
  let K := t.filter (fun i => Internal (P i) (Q i) x y (P j) (Q j))
  have kt : K ⊆ t := filter_subset _ _
  have ks := kt.trans sub
  have both (i : ι) (hi : i ∈ K) := Internal.reverse (mem_filter.mp hi).2
  have low (i : ι) (hi : i ∈ K) := (both i hi).1
  have high (i : ι) (hi : i ∈ K) := (both i hi).2
  have reduced := (h.mono ks).strip low high
  rw [sum_ind_eq]
  norm_cast
  apply reduced.singleton_bound board
  · intro i hi
    rw [card_sdiff_of_subset (low i hi),rank i (kt hi),block_card (h.disj j hj) hy hx,three]
  · intro i hi
    rw [card_sdiff_of_subset (high i hi),← bal i (ks hi),rank i (kt hi),
        block_card (h.disj j hj).symm hx hy, ← bal j hj,three]

theorem Fixed.lost_four (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card)
    (sub : t ⊆ s) (rank : ∀ i ∈ t, (P i).card = 4) :
    ∑ i ∈ t, lost s P Q i ≤ ((s.filter (fun j => (P j).card = 3)).card : ℚ) * 9 := by
  rw [lost_sum_eq, ← sum_ind_eq,sum_mul]
  apply sum_le_sum
  intro j hj
  by_cases three : (P j).card = 3
  · rw [ind_true three,one_mul]
    have m := sum_le_sum (s:=Q j) (fun x hx =>
      sum_le_sum (s:=P j) (fun y hy => h.internal_count board bal sub rank hj three hx hy))
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← bal j hj,three] at m
    norm_num at m
    exact m
  · rw [ind_false three,zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    apply sum_eq_zero
    intro i hi
    apply ind_false
    intro u
    have := h.internal_lt board bal (sub hi) hj u
    have := rank i hi
    have := large j hj
    omega

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Large.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def rankRows {ι α : Type*} (s : Finset ι) (P : ι → Finset α) (k : ℕ) :=
  s.filter (fun i => (P i).card = k)

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

private theorem mass_relaxed {α : Type*} (s : Finset ι) (P Q : ι → Finset α)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (large : ∀ i ∈ s, 3 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
    2555/9792 * (1 - slack s P Q) +
      (1/64 - (2555/9792)/20) * (rankRows s P 3).card +
      (1/256 - (2555/9792)/70) * (rankRows s P 4).card := by
  unfold slack rankRows
  rw [sub_sub_cancel,← sum_ind_eq,← sum_ind_eq,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← bal i hi]
  by_cases three : (P i).card = 3
  · rw [three]
    norm_num [mass,cost,Nat.choose]
  by_cases four : (P i).card = 4
  · rw [four]
    norm_num [mass,cost,Nat.choose]
  rw [ind_false three,ind_false four,mul_zero,mul_zero,add_zero,add_zero,← ratio_mul_cost]
  have := large _ hi
  exact mul_le_mul_of_nonneg_right
    ((ratio_ten (show 10 ≤ (P i).card + (P i).card by omega)).trans (by norm_num)) (cost_pos _ _).le

set_option maxHeartbeats 800000 in
theorem Fixed.balanced_large (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (large : ∀ i ∈ s, 3 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 2555/9792 := by
  classical
  let L := rankRows s P 3
  let H := rankRows s P 4
  let T := L ∪ H
  let w (i : ι) : ℚ := if (P i).card = 3 then 1 else 210/949
  have ls : L ⊆ s := filter_subset _ _
  have hs : H ⊆ s := filter_subset _ _
  have sub : T ⊆ s := union_subset ls hs
  have three (i : ι) (hi : i ∈ L) := (mem_filter.mp hi).2
  have four (i : ι) (hi : i ∈ H) := (mem_filter.mp hi).2
  have disjoint : Disjoint L H := disjoint_left.mpr fun i hi hj =>
    (by have := three i hi; have := four i hj; omega)
  have size (i : ι) (hi : i ∈ T) : (P i).card ≤ 4 ∧ (Q i).card ≤ 4 := by
    rw [← bal _ (sub hi)]
    rcases mem_union.mp hi with a | b
    · rw [three i a]; omega
    · rw [four i b]; omega
  have cross := h.crossing_of_balanced board.valid bal
  have upper := retained_upper h.disj cross sub w (by
    intro i hi
    unfold w
    split <;> norm_num)
  have lower3 (i : ι) (hi : i ∈ L) :
      1/20 * (23/56) ≤ w i * retained s T P Q i := by
    have r := three i hi
    have le := retained_lower h.disj cross sub size (ls hi) r
      ((bal i (ls hi)).symm.trans r) (Or.inl rfl)
    rw [h.lost_three board bal large (ls hi) r] at le
    unfold w
    rw [if_pos r,one_mul]
    norm_num [cost,saving,Nat.choose] at le ⊢
    exact le
  have lower4 (i : ι) (hi : i ∈ H) :
      (210/949) * (1/70 * (13/30)) -
        ((210/949) * (1/70 / (4*4) * (13/30))) * lost s P Q i ≤ w i * retained s T P Q i := by
    have r := four i hi
    have le := retained_lower h.disj cross sub size (hs hi) r
      ((bal i (hs hi)).symm.trans r) (Or.inr rfl)
    have m := mul_le_mul_of_nonneg_left le (show (0:ℚ) ≤ 210/949 by norm_num)
    unfold w
    rw [if_neg (by omega)]
    rw [mul_sub,← mul_assoc] at m
    norm_num [cost,saving,Nat.choose] at m ⊢
    linarith only [m]
  have low := sum_le_sum lower3
  have high := sum_le_sum lower4
  rw [sum_const,nsmul_eq_mul] at low
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at high
  have internal := h.lost_four board bal large hs four
  have rest := mass_relaxed s P Q bal large
  rw [show T = L ∪ H from rfl,sum_union disjoint] at upper
  change _ ≤ (L.card:ℚ)*9 at internal
  change _ ≤ 2555/9792 * (1 - slack s P Q) +
    (1/64 - (2555/9792)/20) * L.card + (1/256 - (2555/9792)/70) * H.card at rest
  linarith only [low,high,upper,internal,rest]

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Cube.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} [DecidableEq α]

def trim (C : Finset α) (P : ι → Finset α) (i : ι) := P i \ C

abbrev Matches (C T P Q : Finset α) : Prop := P ∩ C ⊆ T ∧ Disjoint Q T

def chosen (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) : Finset ι :=
  s.filter (fun i => Matches C T (P i) (Q i))

def total (s : Finset ι) (P Q : ι → Finset α) : ℚ := ∑ i ∈ s, mass (P i).card (Q i).card

def localMass (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) : ℚ :=
  total (chosen s P Q C T) (trim C P) (trim C Q)

variable {s t : Finset ι} {P Q : ι → Finset α} {C T D : Finset α} {i : ι}

theorem mem_chosen : i ∈ chosen s P Q C T ↔ i ∈ s ∧ Matches C T (P i) (Q i) :=
  mem_filter

theorem chosen_subset : chosen s P Q C T ⊆ s := filter_subset _ _

theorem Matches.negative {L R : Finset α} (h : Matches C T L R) : R ∩ C ⊆ C \ T := by
  intro x hx
  obtain ⟨hr,hc⟩ := mem_inter.mp hx
  exact mem_sdiff.mpr ⟨hc,disjoint_left.mp h.2 hr⟩

theorem Matches.symm {L R : Finset α} (h : Matches C T L R) :
    Matches C (C \ T) R L := by
  refine ⟨h.negative,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hy
  exact hn (h.1 (mem_inter.mpr ⟨hx,hc⟩))

theorem chosen_symm (s : Finset ι) (P Q : ι → Finset α) (ht : T ⊆ C) :
    chosen s Q P C (C \ T) = chosen s P Q C T := by
  ext i
  rw [mem_chosen,mem_chosen]
  refine and_congr_right (fun _ => ⟨?_,fun h => h.symm⟩)
  intro h
  have eq : C \ (C \ T) = T := by
    ext x
    simp only [mem_sdiff]
    specialize @ht x
    tauto
  simpa only [eq] using h.symm

omit [DecidableEq α] in
theorem total_symm (s : Finset ι) (P Q : ι → Finset α) : total s Q P = total s P Q :=
  sum_congr rfl fun _ _ => mass_comm _ _

theorem localMass_symm (s : Finset ι) (P Q : ι → Finset α) (ht : T ⊆ C) :
    localMass s Q P C (C \ T) = localMass s P Q C T := by
  rw [localMass,chosen_symm _ _ _ ht,total_symm]
  rfl

theorem trim_disjoint {i : ι} (h : Disjoint (P i) (Q i)) (C : Finset α) :
    Disjoint (trim C P i) (trim C Q i) := h.mono sdiff_subset sdiff_subset

theorem Crossing.chosen (h : Crossing s P Q) (C T : Finset α) :
    Crossing (SignedRows.chosen s P Q C T) (trim C P) (trim C Q) := by
  apply (h.mono chosen_subset).strip
  intro i hi j hj x hpi hqj hc
  exact disjoint_left.mp (mem_chosen.mp hj).2.2 hqj
    ((mem_chosen.mp hi).2.1 (mem_inter.mpr ⟨hpi,hc⟩))

theorem match_count {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (C.powerset.filter (fun T => Matches C T L R)).card = 2^(C \ (L ∪ R)).card := by
  rw [← card_powerset]
  apply card_bij' (fun T _ => T \ L) (fun W _ => W ∪ (L ∩ C))
  · intro T ht
    obtain ⟨sub,_,dis⟩ := mem_filter.mp ht
    rw [mem_powerset]
    intro x h
    obtain ⟨mem,no⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_powerset.mp sub mem,fun e =>
      disjoint_right.mp dis mem ((mem_union.mp e).resolve_left no)⟩
  · intro W hw
    have ws := mem_powerset.mp hw
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (ws.trans sdiff_subset) inter_subset_right),
      subset_union_right,disjoint_left.mpr ?_⟩
    intro x hr hx
    rcases mem_union.mp hx with h | h
    · exact (mem_sdiff.mp (ws h)).2 (mem_union_right _ hr)
    · exact disjoint_right.mp d hr (mem_inter.mp h).1
  · intro T ht
    obtain ⟨sub,pos,_⟩ := mem_filter.mp ht
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact (mem_sdiff.mp h).1
      · exact pos h
    · intro h
      by_cases hl : x ∈ L
      · exact mem_union_right _ (mem_inter.mpr ⟨hl,mem_powerset.mp sub h⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hl⟩)
  · intro W hw
    ext x
    constructor
    · intro h
      obtain ⟨hu,hl⟩ := mem_sdiff.mp h
      exact (mem_union.mp hu).resolve_right (fun a => hl (mem_inter.mp a).1)
    · intro h
      exact mem_sdiff.mpr ⟨mem_union_left _ h,fun a =>
        (mem_sdiff.mp (mem_powerset.mp hw h)).2 (mem_union_left _ a)⟩

theorem match_mass {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
    (2:ℚ)^(C \ (L ∪ R)).card * mass (L \ C).card (R \ C).card =
      2^C.card * mass L.card R.card := by
  have eq : (C \ (L ∪ R)).card + (L.card + R.card) =
      C.card + ((L \ C).card + (R \ C).card) := by
    have e := card_sdiff_add_card_inter C (L ∪ R)
    rw [inter_union_distrib_left,card_union_of_disjoint
      (d.mono inter_subset_right inter_subset_right),inter_comm C L,inter_comm C R] at e
    have := card_sdiff_add_card_inter L C
    have := card_sdiff_add_card_inter R C
    omega
  unfold mass
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add,eq]

theorem cube_split (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (C : Finset α) :
    ∑ T ∈ C.powerset, localMass s P Q C T = 2^C.card * total s P Q := by
  unfold localMass total chosen trim
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,match_count (hd i hi),Nat.cast_pow,Nat.cast_ofNat]
  exact match_mass (hd i hi) C

theorem localMass_nonneg (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) :
    0 ≤ localMass s P Q C T := sum_nonneg fun _ _ => (mass_pos _ _).le

theorem localMass_zero (h : ∀ i ∈ s, ¬ Matches C T (P i) (Q i)) :
    localMass s P Q C T = 0 := by
  have empty : chosen s P Q C T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact h i (mem_chosen.mp hi).1 (mem_chosen.mp hi).2
  simp [localMass,empty,total]

section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {U V : ι → Finset (ZMod N)} {z : ZMod N}

theorem Fixed.trim_of_common (h : Fixed A s U V z) {X Y C : Finset (ZMod N)}
    (hx : ∀ i ∈ s, U i ∩ C = X) (hy : ∀ i ∈ s, V i ∩ C = Y) :
    Fixed A s (trim C U) (trim C V) (z - disp X Y) := by
  have strip := h.strip (X:=X) (Y:=Y)
    (fun i hi => by rw [← hx i hi]; exact inter_subset_left)
    (fun i hi => by rw [← hy i hi]; exact inter_subset_left)
  have a (i : ι) (hi : i ∈ s) : trim C U i = U i \ X := by
    rw [trim,← hx i hi,sdiff_inter_self_left]
  have b (i : ι) (hi : i ∈ s) : trim C V i = V i \ Y := by
    rw [trim,← hy i hi,sdiff_inter_self_left]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [a i hi]; exact strip.pos i hi
  · intro i hi
    rw [b i hi]; exact strip.neg i hi
  · intro i hi
    rw [a i hi,b i hi]; exact strip.disj i hi
  · intro i hi j hj p q
    rw [a i hi,a j hj] at p
    rw [b i hi,b j hj] at q
    exact strip.inj i hi j hj p q
  · intro i hi
    rw [a i hi,b i hi]; exact strip.shift i hi

theorem Rows.trim_of_crossing (h : Rows A s U V) {C : Finset (ZMod N)}
    (hc : Crossing s (trim C U) (trim C V)) :
    Rows A s (trim C U) (trim C V) where
  pos i hi := sdiff_subset.trans (h.pos _ hi)
  neg i hi := sdiff_subset.trans (h.neg _ hi)
  disj i hi := trim_disjoint (h.disj _ hi) _
  inj i hi j hj p _ := by
    by_contra no
    obtain ⟨x,hx,hy⟩ := hc i hi j hj no
    rw [p] at hx
    exact disjoint_left.mp (trim_disjoint (h.disj _ hj) _) hx hy

end
end
end Research.Modulus.SignedRows
end

-- Adapted from FormalRows/Support.lean
section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} {s : Finset ι} {P Q : ι → Finset α} {i j : ι}

theorem Crossing.singleton (h : Crossing s P Q) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) {x : α} (eq : Q j = {x}) : x ∈ P i := by
  obtain ⟨y,hy,hx⟩ := h i hi j hj ne
  exact (show y = x by simpa [eq] using hx) ▸ hy

theorem Crossing.alone (h : Crossing s P Q) (hi : i ∈ s) (empty : P i = ∅) :
    s = {i} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨hi,?_⟩
  intro j hj
  by_contra no
  obtain ⟨x,hx,_⟩ := h i hi j hj (Ne.symm no)
  simp [empty] at hx

theorem Crossing.pin [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Crossing s (fun i => P i \ X) (fun i => Q i \ Y) := by
  intro i hi j hj ne
  obtain ⟨x,a,b⟩ := h i hi j hj ne
  exact ⟨x,mem_sdiff.mpr ⟨a,fun e => disjoint_right.mp (hd j hj) b (hx j hj e)⟩,
    mem_sdiff.mpr ⟨b,fun e => disjoint_left.mp (hd i hi) a (hy i hi e)⟩⟩

theorem Crossing.pin_pos (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) [DecidableEq α] :
    Crossing s (fun i => P i \ X) Q := by
  simpa using h.pin hd hx (Y:=∅) (fun _ _ => empty_subset _)

theorem Crossing.forced (h : Crossing s P Q)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (one : (Q j).card = 1) : Q j ⊆ P i := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  rw [hx,singleton_subset_iff]
  exact h.singleton hi hj ne hx

theorem Crossing.le_default [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) : total s P Q ≤ 1 := by
  apply mass_bound hd h (by norm_num)
  intro i hi
  by_cases pos : 1 ≤ (P i).card + (Q i).card
  · exact (ratio_one pos).trans (by norm_num)
  have a : (P i).card = 0 := by omega
  have b : (Q i).card = 0 := by omega
  simp [ratio,a,b]

theorem Crossing.support_one [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 1 ≤ (P i).card + (Q i).card) : total s P Q ≤ 1/2 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_one (big i hi))

theorem Crossing.support_three [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 3 ≤ (P i).card + (Q i).card) : total s P Q ≤ 3/8 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_three (big i hi))

def Opposite (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ (P i).card = 1 ∧ (Q i).card = 1 ∧ P j = Q i ∧ Q j = P i

theorem Crossing.support_two [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 2 ≤ (P i).card + (Q i).card)
    (no : ¬ Opposite s P Q) : total s P Q ≤ 3/8 := by
  classical
  by_cases small : ∃ i ∈ s, (P i).card = 1 ∧ (Q i).card = 1
  · obtain ⟨i,hi,p,q⟩ := small
    have sub := erase_subset i s
    have x (j : ι) (hj : j ∈ s.erase i) : Q i ⊆ P j :=
      h.forced (sub hj) hi (mem_erase.mp hj).1 q
    have y (j : ι) (hj : j ∈ s.erase i) : P i ⊆ Q j :=
      h.symm.forced (sub hj) hi (mem_erase.mp hj).1 p
    have pinned := (h.mono sub).pin (fun j hj => hd j (sub hj)) x y
    have bound := pinned.support_one
      (fun j hj => (hd j (sub hj)).mono sdiff_subset sdiff_subset) (by
        intro j hj
        rw [card_sdiff_of_subset (x j hj),card_sdiff_of_subset (y j hj),p,q]
        have := card_le_card (x j hj)
        have := card_le_card (y j hj)
        by_contra low
        exact no ⟨i,hi,j,sub hj,(mem_erase.mp hj).1.symm,p,q,
          (eq_of_subset_of_card_le (x j hj) (by omega)).symm,
          (eq_of_subset_of_card_le (y j hj) (by omega)).symm⟩)
    unfold total at *
    rw [← add_sum_erase s _ hi,sum_mass_strip x y,p,q,show mass 1 1 = 1/4 by norm_num [mass]]
    linarith
  · apply mass_bound hd h (by norm_num)
    exact fun i hi => ratio_two_except (big i hi) (fun a => small ⟨i,hi,a⟩)

theorem no_opposite_of_unique (unique : ∀ i ∈ s, ∀ j ∈ s,
    (P i).card = 1 → (Q i).card = 1 → (P j).card = 1 → (Q j).card = 1 → i = j) :
    ¬ Opposite s P Q := by
  rintro ⟨i,hi,j,hj,ne,p,q,a,b⟩
  exact ne (unique i hi j hj p q (a ▸ q) (b ▸ p))

end
end Research.Modulus.SignedRows
end

-- Adapted from FormalDomains/Mixed.lean
section
namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A : Finset (ZMod M)} {s : Finset ι}
    {P Q : ι → Finset (ZMod M)} {v z : ZMod M} {i j k : ι}

def Shape (p q : ℕ) : Prop := (p = q+1 ∧ 1 ≤ q) ∨ p = q+2

def Small (P Q : ι → Finset (ZMod M)) (i : ι) : Prop :=
  (P i).card = 2 ∧ (Q i).card = 1

structure Mixed (A : Finset (ZMod M)) (s : Finset ι)
    (P Q : ι → Finset (ZMod M)) (v z : ZMod M) : Prop extends Rows A s P Q where
  cross : Crossing s P Q
  shape : ∀ i ∈ s, Shape (P i).card (Q i).card
  shifts : ∀ i ∈ s, Small P Q i → disp (P i) (Q i) = v ∨ disp (P i) (Q i) = z

theorem Mixed.negative_ne (h : Mixed A s P Q v z) (hi : i ∈ s) (hj : j ∈ s)
    (ij : i ≠ j) {x y : ZMod M} (qi : Q i = {x}) (qj : Q j = {y}) : x ≠ y := by
  intro e
  have pos := h.cross.singleton hi hj ij qj
  exact disjoint_left.mp (h.disj i hi) pos (by simp [qi,e])

theorem Mixed.small_distinct (h : Mixed A s P Q v z) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : Small P Q i) (sj : Small P Q j) (sk : Small P Q k) :
    disp (P i) (Q i) ≠ disp (P j) (Q j) := by
  obtain ⟨x,qi⟩ := card_eq_one.mp si.2
  obtain ⟨y,qj⟩ := card_eq_one.mp sj.2
  obtain ⟨u,qk⟩ := card_eq_one.mp sk.2
  have xy := h.negative_ne hi hj ij qi qj
  have xu := h.negative_ne hi hk ik qi qk
  have yu := h.negative_ne hj hk jk qj qk
  have xi := h.cross.singleton hj hi ij.symm qi
  have yj := h.cross.singleton hi hj ij qj
  have pi : P i = {y,u} := (eq_of_subset_of_card_le
    (insert_subset yj (singleton_subset_iff.mpr (h.cross.singleton hi hk ik qk)))
    (by rw [card_pair yu,si.1])).symm
  have pj : P j = {x,u} := (eq_of_subset_of_card_le
    (insert_subset xi (singleton_subset_iff.mpr (h.cross.singleton hj hk jk qk)))
    (by rw [card_pair xu,sj.1])).symm
  intro e
  rw [pi,pj,qi,qj] at e
  simp [disp,xu,yu] at e
  apply xy
  apply board.double _ (h.pos _ hj xi) _ (h.pos _ hi yj)
  linear_combination -e

theorem Mixed.no_third (h : Mixed A s P Q v z) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (si : Small P Q i) (sj : Small P Q j) (sk : Small P Q k) : False := by
  have e₁ := h.small_distinct board hi hj hk ij ik jk si sj sk
  have e₂ := h.small_distinct board hi hk hj ik ij jk.symm si sk sj
  have e₃ := h.small_distinct board hj hk hi jk ij.symm ik.symm sj sk si
  have a := h.shifts i hi si
  have b := h.shifts j hj sj
  have c := h.shifts k hk sk
  grind

theorem Mixed.pins (h : Mixed A s P Q v z) (hi : i ∈ s) (hj : j ∈ s)
    (ij : i ≠ j) (si : Small P Q i) (sj : Small P Q j) :
    ∃ X Y : Finset (ZMod M), X.card = 2 ∧ Y.card = 1 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  obtain ⟨x,qi⟩ := card_eq_one.mp si.2
  obtain ⟨y,qj⟩ := card_eq_one.mp sj.2
  have xy := h.negative_ne hi hj ij qi qj
  have yj := h.cross.singleton hi hj ij qj
  obtain ⟨u,hu⟩ := card_eq_one.mp (show ((P i).erase y).card = 1 by
    rw [card_erase_of_mem yj,si.1])
  have pi : P i = {y,u} := by rw [← hu,insert_erase yj]
  refine ⟨{x,y},{u},card_pair xy,card_singleton _,?_⟩
  intro k hk ki kj
  have yp := h.cross.singleton hk hj kj qj
  refine ⟨insert_subset (h.cross.singleton hk hi ki qi) (singleton_subset_iff.mpr yp),
    singleton_subset_iff.mpr ?_⟩
  obtain ⟨a,ha,neg⟩ := h.cross i hi k hk ki.symm
  rw [pi,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact (disjoint_left.mp (h.disj k hk) yp neg).elim
  · exact neg

theorem mixed_ratio {p q : ℕ} (h : Shape p q) (large : ¬ (p = 2 ∧ q = 1)) :
    ratio p q ≤ 5/16 := by
  unfold Shape at h
  by_cases b : 4 ≤ p+q
  · exact ratio_four_except b (by omega)
  have ep : p = 2 := by omega
  have eq : q = 0 := by omega
  norm_num [ep,eq,ratio,Nat.choose]

theorem Mixed.bound [NeZero M] (h : Mixed A s P Q v z) (board : Board A) :
    total s P Q ≤ 5/16 := by
  classical
  by_cases first : ∃ i ∈ s, Small P Q i
  · obtain ⟨i,hi,si⟩ := first
    have sub := erase_subset i s
    unfold total
    rw [← add_sum_erase s _ hi,si.1,si.2]
    by_cases second : ∃ j ∈ s.erase i, Small P Q j
    · obtain ⟨j,hj,sj⟩ := second
      have ne := (mem_erase.mp hj).1.symm
      obtain ⟨X,Y,x,y,pin⟩ := h.pins hi (sub hj) ne si sj
      have rest := erase_subset j (s.erase i)
      have ss := rest.trans sub
      have pins (k : ι) (hk : k ∈ (s.erase i).erase j) :=
        pin k (ss hk) (mem_erase.mp (rest hk)).1 (mem_erase.mp hk).1
      have hp (k) (hk : k ∈ (s.erase i).erase j) := (pins k hk).1
      have hq (k) (hk : k ∈ (s.erase i).erase j) := (pins k hk).2
      have d (k) (hk : k ∈ (s.erase i).erase j) := h.disj k (ss hk)
      have bound := ((h.cross.mono ss).pin d hp hq).support_one
        (fun k hk => (d k hk).mono sdiff_subset sdiff_subset) (by
          intro k hk
          have no := h.no_third board hi (sub hj) (ss hk) ne
            (mem_erase.mp (rest hk)).1.symm (mem_erase.mp hk).1.symm si sj
          unfold Small at no
          have p := card_le_card (hp k hk)
          have q := card_le_card (hq k hk)
          rw [card_sdiff_of_subset (hp k hk),card_sdiff_of_subset (hq k hk)]
          by_contra! low
          exact no ⟨by omega,by omega⟩)
      rw [← add_sum_erase _ _ hj,sj.1,sj.2,sum_mass_strip hp hq,x,y]
      unfold total at bound
      rw [show mass 2 1 = 1/8 by norm_num [mass]]
      linarith
    have pin (j) (hj : j ∈ s.erase i) :=
      h.cross.forced (sub hj) hi (mem_erase.mp hj).1 si.2
    have d (j) (hj : j ∈ s.erase i) := h.disj j (sub hj)
    have bound := ((h.cross.mono sub).pin_pos d pin).support_three
      (fun j hj => (d j hj).mono_left sdiff_subset) (by
        intro j hj
        have no : ¬ Small P Q j := fun sm => second ⟨j,hj,sm⟩
        have shape := h.shape j (sub hj)
        have pos : 0 < (Q j).card := card_pos.mpr (by
          obtain ⟨x,_,hx⟩ := h.cross i hi j (sub hj) (mem_erase.mp hj).1.symm
          exact ⟨x,hx⟩)
        unfold Small at no
        unfold Shape at shape
        rw [card_sdiff_of_subset (pin j hj),si.2]
        omega)
    rw [sum_mass_strip pin (Y := ∅) (fun _ _ => empty_subset _),si.2,card_empty]
    simp only [sdiff_empty]
    unfold total at bound
    rw [show mass 2 1 = 1/8 by norm_num [mass],show mass 1 0 = 1/2 by norm_num [mass]]
    linarith
  exact mass_bound h.disj h.cross (by norm_num)
    (fun i hi => mixed_ratio (h.shape i hi) (fun small => first ⟨i,hi,small⟩))

end
end FormalDomains
end

-- Adapted from FormalDomains/Masks.lean
section
namespace FormalDomains
open Finset Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {ι : Type*} {A B : Finset (ZMod M)} {X : Finset ι} {z : ZMod M}

def density (A : Finset (ZMod M)) (X : Finset ι) : ℚ := X.card / (2:ℚ)^A.card

abbrev Rule (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

def pos (B : Finset (ZMod M)) (r : Rule M) := r.1 \ B
def neg (B : Finset (ZMod M)) (r : Rule M) := r.2 \ B

structure Masks (A : Finset (ZMod M)) (X : Finset ι) (z : ZMod M) where
  left : ι → Finset (ZMod M)
  right : ι → Finset (ZMod M)
  first : ∀ i ∈ X, left i ⊆ A
  second : ∀ i ∈ X, right i ⊆ A
  length : ∀ i ∈ X, (left i).card = (right i).card
  sum : ∀ i ∈ X, disp (left i) (right i) = z
  unique : Set.InjOn left ↑X

namespace Masks

def signs (h : Masks A X z) (i : ι) : Rule M :=
  (h.left i \ h.right i,h.right i \ h.left i)

def rows (h : Masks A X z) := X.image h.signs

def Frozen (h : Masks A X z) (B : Finset (ZMod M)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ x ∈ B,
    (x ∈ h.left i ↔ x ∈ h.left j) ∨ (x ∈ h.right i ↔ x ∈ h.right j)

theorem signs_mem (h : Masks A X z) {i : ι} (hi : i ∈ X) :
    h.signs i ∈ h.rows := mem_image_of_mem _ hi

theorem fixed (h : Masks A X z) : Fixed A h.rows Prod.fst Prod.snd z := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.first i hi)
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (h.second i hi)
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  · exact fun _ _ _ _ e f => Prod.ext e f
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    apply Eq.trans _ (h.sum i hi)
    simp only [signs,disp,val_sum_id]
    exact sum_sdiff_sub_sum_sdiff

theorem balanced (h : Masks A X z) (r) (hr : r ∈ h.rows) : r.1.card = r.2.card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  have a := card_sdiff_add_card_inter (h.left i) (h.right i)
  have b := card_sdiff_add_card_inter (h.right i) (h.left i)
  rw [inter_comm,h.length i hi] at a
  unfold signs
  dsimp only
  omega

theorem crossing (h : Masks A X z) (board : Board A) :
    Crossing h.rows Prod.fst Prod.snd :=
  h.fixed.crossing_of_balanced board.valid h.balanced

theorem residual_cross (h : Masks A X z) (board : Board A) (freeze : h.Frozen B) :
    Crossing h.rows (pos B) (neg B) := by
  apply (h.crossing board).strip
  intro r hr t ht x hp hn xb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨li,ri⟩ := mem_sdiff.mp hp
  obtain ⟨rj,lj⟩ := mem_sdiff.mp hn
  rcases freeze i hi j hj x xb with a | b
  · exact lj (a.mp li)
  · exact ri (b.mpr rj)

theorem residual_rows (h : Masks A X z) (board : Board A) (freeze : h.Frozen B) :
    Rows A h.rows (pos B) (neg B) :=
  h.fixed.toRows.trim_of_crossing (C := B) (h.residual_cross board freeze)

theorem residual_disj (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    Disjoint (pos B r) (neg B r) := (h.fixed.disj r hr).mono sdiff_subset sdiff_subset

theorem recover (h : Masks A X z) (freeze : h.Frozen B) {i j : ι}
    (hi : i ∈ X) (hj : j ∈ X) (same : h.signs i = h.signs j)
    (free : h.left i \ B = h.left j \ B) : i = j := by
  apply h.unique hi hj
  ext x
  by_cases xb : x ∈ B
  · rcases freeze i hi j hj x xb with eq | eq
    · exact eq
    have e : x ∈ h.left i \ h.right i ↔ x ∈ h.left j \ h.right j :=
      Finset.ext_iff.mp (congrArg Prod.fst same) x
    have d : x ∈ h.right i \ h.left i ↔ x ∈ h.right j \ h.left j :=
      Finset.ext_iff.mp (congrArg Prod.snd same) x
    rw [mem_sdiff,mem_sdiff] at e d
    tauto
  have e := Finset.ext_iff.mp free x
  simpa [xb] using e

def fibers (_h : Masks A X z) (B : Finset (ZMod M)) (r : Rule M) :=
  (A \ B).powerset.filter fun T => Matches (A \ B) T (pos B r) (neg B r)

theorem tags (h : Masks A X z) (freeze : h.Frozen B) :
    X.card ≤ (h.rows.sigma (h.fibers B)).card := by
  apply card_le_card_of_injOn (fun i => ⟨h.signs i,h.left i \ B⟩)
  · intro i hi
    refine mem_sigma.mpr ⟨h.signs_mem hi,mem_filter.mpr ⟨mem_powerset.mpr
      (sdiff_subset_sdiff (h.first i hi) (Subset.refl _)),?_,?_⟩⟩
    · intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp (mem_inter.mp hx).1
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,b⟩
    · apply disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp hx').1
  · intro i hi j hj e
    have a : h.signs i = h.signs j := congrArg Sigma.fst e
    have b : h.left i \ B = h.left j \ B :=
      congrArg (fun p : Σ _ : Rule M, Finset (ZMod M) => p.2) e
    exact h.recover freeze hi hj a b

theorem fiber_card (h : Masks A X z) (B : Finset (ZMod M)) (r) (hr : r ∈ h.rows) :
    ((h.fibers B r).card : ℚ) = 2^(A \ B).card * mass (pos B r).card (neg B r).card := by
  have dis := h.residual_disj B r hr
  have fp : pos B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.pos r hr) (Subset.refl _)
  have fq : neg B r ⊆ A \ B := sdiff_subset_sdiff (h.fixed.neg r hr) (Subset.refl _)
  have eq := match_mass dis (A \ B)
  rw [sdiff_eq_empty_iff_subset.mpr fp,sdiff_eq_empty_iff_subset.mpr fq,
    card_empty,show mass 0 0 = 1 by norm_num [mass],mul_one] at eq
  rw [fibers,match_count dis,Nat.cast_pow,Nat.cast_ofNat]
  exact eq

theorem count (h : Masks A X z) (sub : B ⊆ A) (freeze : h.Frozen B) :
    2^B.card * density A X ≤ total h.rows (pos B) (neg B) := by
  have bound : (X.card : ℚ) ≤ (h.rows.sigma (h.fibers B)).card := by
    exact_mod_cast h.tags freeze
  rw [card_sigma,Nat.cast_sum] at bound
  have all : (X.card : ℚ) ≤ 2^(A \ B).card * total h.rows (pos B) (neg B) := by
    rw [total,mul_sum]
    exact bound.trans (sum_le_sum (fun r hr => (h.fiber_card B r hr).le))
  rw [density,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have scaled := mul_le_mul_of_nonneg_left all (show (0:ℚ) ≤ 2^B.card by positivity)
  rw [← mul_assoc,← pow_add,add_comm B.card,card_sdiff_add_card_eq_card sub,mul_comm (2^A.card : ℚ)] at scaled
  exact scaled

end Masks
end
end FormalDomains
end

-- Adapted from FormalCuts/Words.lean
section
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def wordVal (w : Multiset G) : G × ℕ := (w.sum, w.card)

def Supported (A : Finset G) (w : Multiset G) : Prop :=
  ∀ x ∈ w, x ∈ A

def UniqueSums (A : Finset G) : Prop :=
  ∀ {v w : Multiset G}, v ≤ A.val → Supported A w → wordVal v = wordVal w → v = w

theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Research.Modulus.Valid A) : UniqueSums A := by
  intro v w hsub hw h
  exact (Research.Modulus.subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm).symm

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

omit [DecidableEq G] in
lemma val_cons_word (a : G) (w : Multiset G) :
    wordVal (a ::ₘ w) = wordVal w + (a,1) := by
  ext <;> simp [wordVal, add_comm]

omit [DecidableEq G] in
lemma val_add_word (w v : Multiset G) : wordVal (w+v) = wordVal w + wordVal v := by
  simp [wordVal, Prod.mk_add_mk]

lemma val_complement (h : S ⊆ A) :
    wordVal (A\S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff h
  · exact card_sdiff_add_card_eq_card h

section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx

lemma Supported.of_le (h : w ≤ A.val) : Supported A w :=
  fun _ hx => Multiset.mem_of_le h hx

lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)

end

omit [DecidableEq G] in
lemma same_subset (hv : UniqueSums A) (hs : S ⊆ A) (ht : T ⊆ A)
    (e : wordVal S.val = wordVal T.val) : S = T :=
  val_injective (hv (val_le_iff.mpr hs) (Supported.of_sub ht) e)

def stamp (S : Finset G) (b : G) : G × ℕ := wordVal S.val + (b,1)

def pivots (A : Finset G) (z : G × ℕ) : Finset G :=
  A.filter fun b => ∃ S : Finset G, S ⊆ A ∧ b ∈ S ∧ stamp S b = z

def Used (A : Finset G) (a : G) (z : G × ℕ) : Prop :=
  ∃ w : Multiset G, Supported A w ∧ wordVal (a ::ₘ w) = z

lemma used_of_mem (hw : Supported A w) (ha : a ∈ w) : Used A a (wordVal w) := by
  refine ⟨w.erase a, ?_, by rw [Multiset.cons_erase ha]⟩
  exact fun x hx => hw x (Multiset.mem_of_le (Multiset.erase_le ..) hx)

lemma pivot_self (hs : S ⊆ A) (hb : b ∈ S) : b ∈ pivots A (stamp S b) :=
  mem_filter.mpr ⟨hs hb, S, hs, hb, rfl⟩

omit [DecidableEq G] in
lemma stamp_represented (hs : S ⊆ A) (hb : b ∈ S) :
    ∃ w, Supported A w ∧ wordVal w = stamp S b :=
  ⟨b ::ₘ S.val, (Supported.of_sub hs).cons (hs hb), val_cons_word ..⟩

omit [DecidableEq G] in
lemma stamp_not_subset (hv : UniqueSums A) (hs : S ⊆ A) (hb : b ∈ S)
    (hw : w ≤ A.val) : wordVal w ≠ stamp S b := by
  intro e
  have eq := hv hw ((Supported.of_sub hs).cons (hs hb)) (e.trans (val_cons_word ..).symm)
  have hn := Multiset.nodup_of_le hw A.nodup
  rw [eq] at hn
  exact (Multiset.nodup_cons.mp hn).1 hb

def marks (A : Finset G) : Finset (Σ _ : Finset G, G) :=
  A.powerset.sigma fun S => S

def stamps (A : Finset G) : Finset (G × ℕ) :=
  (marks A).image fun m => stamp m.1 m.2

lemma mem_stamps : z ∈ stamps A ↔ ∃ S : Finset G, S ⊆ A ∧ ∃ b ∈ S, stamp S b = z := by
  constructor
  · intro h
    obtain ⟨⟨S,b⟩,hm,e⟩ := mem_image.mp h
    obtain ⟨hs,hb⟩ := mem_sigma.mp hm
    exact ⟨S,mem_powerset.mp hs,b,hb,e⟩
  · rintro ⟨S,hs,b,hb,rfl⟩
    exact mem_image.mpr ⟨⟨S,b⟩, mem_sigma.mpr ⟨mem_powerset.mpr hs,hb⟩,rfl⟩

end
end FormalCuts
end

-- Adapted from FormalExchange/Data.lean
section
namespace FormalExchange

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def step (c b : ZMod M) : ZMod M := b+b-c

def domain (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  A.filter fun b => step c b ∈ A

end
end FormalExchange
end

-- Adapted from FormalExchange/Arrows.lean
section
namespace FormalExchange

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def center (b a : ZMod M) := b+b-a

lemma center_swap : center b a = center a b ↔ b+b+b = a+a+a := by
  unfold center
  rw [sub_eq_sub_iff_add_eq_add]

@[simp] lemma step_center (b a : ZMod M) : step (center b a) b = a := by
  unfold step center; abel

@[simp] lemma center_step (c b : ZMod M) : center b (step c b) = c := by
  unfold center step; abel

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)

lemma domain_input (hb : b ∈ A) (ha : a ∈ A) : b ∈ domain A (center b a) :=
  mem_domain.mpr ⟨hb,by rwa [step_center]⟩

lemma center_out (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    center b a ∉ A := by
  intro hc
  have eq : b - a = center b a - b := by unfold center; abel
  have neq : center b a ≠ b := by
    intro same
    rw [same,sub_self] at eq
    exact hne (sub_eq_zero.mp eq).symm
  exact hne (board.difference hb ha hc hb hne.symm neq eq).2

lemma center_outside (board : Board A) (h : 2 ≤ (domain A c).card) : c ∉ A := by
  by_contra hc
  have sub : domain A c ⊆ {c} := by
    intro b hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    by_cases h : step c b = b
    · exact mem_singleton.mpr (by unfold step at h; linear_combination h)
    · exact (center_out board hb ha h (by rwa [center_step])).elim
  have k := card_le_card sub
  simp at k
  omega

end
end FormalExchange
end

-- Adapted from AntipodalTransfer.lean
section
namespace Research.Modulus

theorem triple_ne_repeated {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a b z x y : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    a+b+z ≠ x+x+y := by
  intro eq
  let v : Multiset (ZMod N) := {a,b,z}
  let w : Multiset (ZMod N) := {x,x,y}
  have nd : v.Nodup := by simp [v, hab, haz, hbz]
  have sub : v ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro p hp
    simp [v] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have mem : ∀ p ∈ w, p ∈ A := by
    intro p hp
    simp [w] at hp
    rcases hp with rfl | rfl <;> assumption
  have same := subword_eq_of_valid hv sub mem (by simp [v,w])
    (by simpa [v,w,add_assoc] using eq.symm)
  have bad : w.Nodup := same ▸ nd
  simp [w] at bad

theorem antipodal_edge_transfer {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {a h x y z : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (ha : a ∈ A) (hb : a+h ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (edge : z=x+x-(a+a-y)) (occupied : z ∈ A ∨ z+h ∈ A) : z ∈ A := by
  rcases occupied with good | wrong
  · exact good
  by_contra absent
  have hab : a ≠ a+h := by intro e; exact hh (by simpa using e.symm)
  have invol : z+h+h=z := by rw [add_assoc,order,add_zero]
  have haz : a ≠ z+h := by
    intro e
    apply absent
    rwa [e,invol] at hb
  have hbz : a+h ≠ z+h := by
    intro e
    exact absent (add_right_cancel e ▸ ha)
  apply triple_ne_repeated hv ha hb wrong hx hy hab haz hbz
  calc
    a+(a+h)+(z+h) = (a+a+z)+(h+h) := by abel
    _ = x+x+y := by rw [order,add_zero,edge]; abel

theorem affine_doubling_lifts {N : ℕ} {Q : Type*} [AddCommGroup Q]
    (π : ZMod N →+ Q) {A : Finset (ZMod N)} (hv : Valid A)
    {a h : ZMod N} (hh : h ≠ 0) (order : h+h=0)
    (kernel : ∀ t, π t=0 → t=0 ∨ t=h) (ha : a ∈ A) (hb : a+h ∈ A)
    {C : Q} (closed : ∀ x ∈ A, ∃ w ∈ A, π w=π x+π x-C) :
    ∃ c : ZMod N, π c=C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨y,hy,ey⟩ := closed a ha
  let c := a+a-y
  have ec : π c=C := by simp [c,map_sub,map_add,ey]
  refine ⟨c,ec,?_⟩
  intro x hx
  obtain ⟨w,hw,ew⟩ := closed x hx
  let z := x+x-c
  have ez : π z=π w := by simp [z,map_sub,map_add,ec,ew]
  have ek : π (w-z)=0 := by rw [map_sub,ez,sub_self]
  apply antipodal_edge_transfer hv hh order ha hb hx hy (z:=z) rfl
  rcases kernel (w-z) ek with e | e
  · exact Or.inl (sub_eq_zero.mp e ▸ hw)
  · have eq : w=z+h := by rw [add_comm]; exact (sub_eq_iff_eq_add).mp e
    exact Or.inr (eq ▸ hw)

end Research.Modulus
end

-- Adapted from FormalReduction/Projection.lean
section
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

theorem antipodal_erase_injective (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Set.InjOn π ↑(A.erase b) := by
  intro x hx y hy he
  obtain ⟨hxb, hxA⟩ := mem_erase.mp hx
  obtain ⟨hyb, hyA⟩ := mem_erase.mp hy
  rcases kernel (x-y) (by rw [map_sub, he, sub_self]) with e | e
  · exact sub_eq_zero.mp e
  exfalso
  let v : Multiset (ZMod N) := {y,a}
  let w : Multiset (ZMod N) := {x,b}
  have nd : w.Nodup := by simp [w,hxb]
  have sub : w ≤ A.val := by
    apply (Multiset.le_iff_subset nd).mpr
    intro z hz
    simp [w] at hz
    rcases hz with rfl | rfl <;> assumption
  have within : ∀ z ∈ v, z ∈ A := by
    intro z hz
    simp [v] at hz
    rcases hz with rfl | rfl <;> assumption
  have eq : y+a = x+b := by rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  have same := subword_eq_of_valid hv sub within (by simp [w,v])
    (by simpa [w,v] using eq)
  have impossible : b ∈ v := by rw [same]; simp [w]
  simp [v, Ne.symm hyb, Ne.symm hab] at impossible

theorem antipodal_projected_counts (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b)
    (f : ZMod N → ℕ)
    (length : ∑ x ∈ A.erase b, f x = (A.erase b).card)
    (weight : ∑ x ∈ A.erase b, f x • π x = ∑ x ∈ A.erase b, π x) :
    ∀ x ∈ A.erase b, f x = 1 := by
  let base : ZMod N → ℕ := fun x => if x = b then 0 else f x
  have length' : (∑ x ∈ A, base x) = (A.erase b).card := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], add_zero, ← length]
    exact sum_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
  have weight' : π (∑ x ∈ A, base x • x) = π (∑ x ∈ A.erase b, x) := by
    rw [← sum_erase_add _ _ hb, show base b = 0 by simp [base], zero_smul, add_zero,
      map_sum, map_sum, ← weight]
    apply sum_congr rfl
    intro x hx
    simp only [map_nsmul,base, if_neg (mem_erase.mp hx).1]
  let d := (∑ x ∈ A.erase b, x) - ∑ x ∈ A, base x • x
  have hd : π d = 0 := by simp only [d, map_sub, weight', sub_self]
  obtain ⟨c,hc,hval⟩ : ∃ c ∈ A, (∑ x ∈ A, base x • x) + c = ∑ x ∈ A, x := by
    rw [← sum_erase_add _ (fun x => x) hb]
    rcases kernel d hd with e | e
    · exact ⟨b,hb,congrArg (· + b) (sub_eq_zero.mp e).symm⟩
    · refine ⟨a,ha,?_⟩
      change (∑ x ∈ A.erase b, x) - (∑ x ∈ A, base x • x) = a - b at e
      rw [sub_eq_sub_iff_add_eq_add.mp e, add_comm]
  let g : ZMod N → ℕ := fun x => base x + if x = c then 1 else 0
  have gl : (∑ x ∈ A, g x) = A.card := by
    simp only [g, sum_add_distrib, length']
    simp [hc, card_erase_add_one hb]
  have gw : (∑ x ∈ A, g x • x) = ∑ x ∈ A, x := by
    simp only [g, add_smul, sum_add_distrib]
    simpa [ite_smul, hc] using hval
  have ones := hv g gl gw
  have cb : b = c := by
    by_contra h
    simpa [g,base,h] using ones b hb
  intro x hx
  simpa [g, base, ← cb, (mem_erase.mp hx).1] using ones x (mem_of_mem_erase hx)

theorem antipodal_projection (hv : Valid A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (same : π a = π b)
    (kernel : ∀ t, π t = 0 → t = 0 ∨ t = a - b) :
    Valid (A.image π) ∧ (A.image π).card + 1 = A.card := by
  have inj := antipodal_erase_injective π hv ha hb hab kernel
  have eq : A.image π = (A.erase b).image π := by
    apply Subset.antisymm _ (image_mono π (erase_subset _ _))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x = b
    · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab,ha⟩, h.symm ▸ same⟩
    · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨h,hx⟩, rfl⟩
  rw [eq]
  constructor
  · intro f length weight z hz
    rw [sum_image inj, card_image_of_injOn inj] at length
    rw [sum_image inj, sum_image inj] at weight
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact antipodal_projected_counts π hv ha hb kernel (f ∘ π) length weight x hx
  · rw [card_image_of_injOn inj, card_erase_add_one hb]

end FullFiber

section Cyclic

variable {N m : ℕ}

def DoubleInj {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  Set.InjOn (fun x : ZMod N => x+x) ↑A

def foldMap (m : ℕ) : ZMod (2*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 2) (ZMod m)

theorem double_collision {x y : ZMod N} (h : x+x = y+y) (hne : x ≠ y) :
    2*(x-y).val = N := by
  have e : -(x-y) = x-y := by
    rw [neg_eq_iff_add_eq_zero]
    linear_combination h
  exact ((ZMod.neg_eq_self_iff _).mp e).resolve_left (sub_ne_zero.mpr hne)

theorem even_of_not_doubleInj {A : Finset (ZMod N)} (h : ¬ DoubleInj A) :
    ∃ m, N = 2*m := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, _, y, _, he, hn⟩ := h
  exact ⟨(x-y).val, (double_collision he hn).symm⟩

theorem foldMap_eq_zero_iff [NeZero m] (x : ZMod (2*m)) :
    foldMap m x = 0 ↔ x+x = 0 := by
  obtain ⟨k,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ZMod.natCast_eq_zero_iff, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    ← two_mul, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

theorem foldMap_eq_iff [NeZero m] (x y : ZMod (2*m)) :
    foldMap m x = foldMap m y ↔ x+x = y+y := by
  rw [← sub_eq_zero, ← map_sub, foldMap_eq_zero_iff, ← sub_eq_zero (a := x+x),
    show (x-y)+(x-y) = (x+x)-(y+y) by abel]

theorem foldMap_kernel [NeZero m] (x : ZMod (2*m)) (hx : foldMap m x = 0) :
    x = 0 ∨ x = (m : ZMod (2*m)) := by
  have h : -x = x := neg_eq_iff_add_eq_zero.mpr ((foldMap_eq_zero_iff x).mp hx)
  rcases (ZMod.neg_eq_self_iff _).mp h with h | h
  · exact Or.inl h
  · have hv : x.val = m := by omega
    exact Or.inr (by simpa only [hv] using (ZMod.natCast_zmod_val x).symm)

theorem foldMap_full_fiber [NeZero m] {A : Finset (ZMod (2*m))}
    (h : ¬ DoubleInj A) :
    ∃ a ∈ A, a + (m : ZMod (2*m)) ∈ A := by
  unfold DoubleInj Set.InjOn at h
  push Not at h
  obtain ⟨x, hx, y, hy, he, hn⟩ := h
  have e : x-y = (m : ZMod (2*m)) :=
    (foldMap_kernel _ (by rw [map_sub, (foldMap_eq_iff x y).mpr he, sub_self])).resolve_left
      (sub_ne_zero.mpr hn)
  exact ⟨y,hy, by rwa [add_comm, ← sub_eq_iff_eq_add.mp e]⟩

theorem half_ne_zero [NeZero m] : (m : ZMod (2*m)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos m) (by have := NeZero.pos m; omega)

theorem half_add_half (m : ℕ) : (m : ZMod (2*m)) + m = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem fold_preserves [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) :
    Valid (A.image (foldMap m)) ∧ (A.image (foldMap m)).card + 1 = A.card := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  have ne : a + (m : ZMod (2*m)) ≠ a := by
    simpa using (half_ne_zero (m := m))
  apply antipodal_projection (foldMap m).toAddMonoidHom hv hb ha ne
  · change foldMap m (a+m) = foldMap m a
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  · intro t ht
    simpa using foldMap_kernel t ht

theorem valid_fold_step {A : Finset (ZMod N)} (hN : 0 < N)
    (hv : Valid A) (h : ¬ DoubleInj A) :
    ∃ m > 0, N = 2*m ∧ ∃ B : Finset (ZMod m),
      Valid B ∧ B.card + 1 = A.card ∧
      (m < 2^B.card ↔ N < 2^A.card) := by
  obtain ⟨m, rfl⟩ := even_of_not_doubleInj h
  have hm : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨vb,card⟩ := fold_preserves hv h
  refine ⟨m,hm,rfl,_,vb,card,?_⟩
  rw [← card, pow_succ, mul_comm _ 2, Nat.mul_lt_mul_left (by decide : 0 < 2)]

theorem valid_fold_to_injective {A : Finset (ZMod N)}
    (hN : 0 < N) (hv : Valid A) :
    ∃ (m k : ℕ) (hm : m ∣ N), 0 < m ∧ N = 2^k * m ∧
      let B := A.image (ZMod.castHom hm (ZMod m))
      Valid B ∧ DoubleInj B ∧ B.card + k = A.card ∧
        (m < 2^B.card ↔ N < 2^A.card) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : DoubleInj A
    · refine ⟨N,0,dvd_refl N,hN,by simp,?_⟩
      have eq : A.image (ZMod.castHom (dvd_refl N) (ZMod N)) = A := by
        rw [ZMod.castHom_self]
        exact image_id
      simpa only [eq, Nat.add_zero, iff_self, and_true] using And.intro hv h
    obtain ⟨p,rfl⟩ := even_of_not_doubleInj h
    have hp : 0 < p := by omega
    have : NeZero p := ⟨by omega⟩
    obtain ⟨hb, card⟩ := fold_preserves hv h
    obtain ⟨m,k,hm,pos,eq,rest⟩ := ih p (by omega) hp hb
    let dv := dvd_trans hm (dvd_mul_left p 2)
    refine ⟨m,k+1,dv,pos,?_,?_⟩
    · rw [pow_succ, mul_comm _ 2, mul_assoc, ← eq]
    · have comp :
          (A.image (foldMap p)).image (ZMod.castHom hm (ZMod m)) =
          A.image (ZMod.castHom dv (ZMod m)) := by
        rw [image_image]
        change A.image ((ZMod.castHom hm (ZMod m)).comp (foldMap p)) = _
        rw [foldMap, ZMod.castHom_comp]
      simp only [comp] at rest
      obtain ⟨valid, inj, size, small⟩ := rest
      exact ⟨valid, inj, by omega, small.trans (by
        rw [← card, pow_succ, mul_comm _ 2, Nat.mul_lt_mul_left (by decide : 0 < 2)])⟩

theorem fold_lifts_closure [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (h : ¬ DoubleInj A) {C : ZMod m}
    (closed : ∀ x ∈ A.image (foldMap m), x+x-C ∈ A.image (foldMap m)) :
    ∃ c : ZMod (2*m), foldMap m c = C ∧ ∀ x ∈ A, x+x-c ∈ A := by
  obtain ⟨a,ha,hb⟩ := foldMap_full_fiber h
  apply affine_doubling_lifts (foldMap m).toAddMonoidHom hv half_ne_zero
    (half_add_half m) foldMap_kernel ha hb
  intro x hx
  exact mem_image.mp (closed _ (mem_image_of_mem _ hx))

theorem valid_fold_induction
    (P : ∀ M : ℕ, Finset (ZMod M) → Prop)
    (base : ∀ (M) (B : Finset (ZMod M)), 0 < M → Valid B → DoubleInj B → P M B)
    (lift : ∀ (m) (A : Finset (ZMod (2*m))), 0 < m → Valid A → ¬ DoubleInj A →
      P m (A.image (foldMap m)) → P (2*m) A)
    {A : Finset (ZMod N)} (hN : 0 < N) (hv : Valid A) :
    P N A := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : DoubleInj A
    · exact base N A hN hv hn
    obtain ⟨m,rfl⟩ := even_of_not_doubleInj hn
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    exact lift m A hm hv hn (ih m (by omega) hm (fold_preserves hv hn).1)
end Cyclic
end Research.Modulus
end

-- Adapted from FormalReduction/Affine.lean
section
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

def AffineEquivalent {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∃ (u v : ZMod N), IsUnit u ∧ A.image (fun x => u*x+v) = B

theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)

theorem AffineEquivalent.trans (ab : AffineEquivalent A B) (bc : AffineEquivalent B C) :
    AffineEquivalent A C := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,z,hw,rfl⟩ := bc
  refine ⟨w*u,w*v+z,hw.mul hu,?_⟩
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem AffineEquivalent.refl (A : Finset (ZMod N)) : AffineEquivalent A A :=
  ⟨1,0,isUnit_one, by simp⟩

theorem AffineEquivalent.symm (ab : AffineEquivalent A B) : AffineEquivalent B A := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨w,rfl⟩ := hu
  refine ⟨↑(w⁻¹),-(↑(w⁻¹)*v),(w⁻¹).isUnit,?_⟩
  rw [image_image]
  have id' :
      (fun x : ZMod N => ↑(w⁻¹)*x + -(↑(w⁻¹)*v)) ∘ (fun x => ↑w*x+v) = id := by
    funext x
    simp [mul_add, ← mul_assoc]
  rw [id', image_id]

theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm

theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx

theorem AffineEquivalent.valid_iff (ab : AffineEquivalent A B) : Valid A ↔ Valid B :=
  ⟨ab.valid,ab.symm.valid⟩

theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]

theorem AffineEquivalent.doubleInj_iff (ab : AffineEquivalent A B) :
    DoubleInj A ↔ DoubleInj B := ⟨ab.doubleInj,ab.symm.doubleInj⟩

theorem exists_unit_lift [NeZero N] (d : m ∣ N) {u : ZMod m} (hu : IsUnit u) :
    ∃ U : ZMod N, IsUnit U ∧ ZMod.castHom d (ZMod m) U = u := by
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d hu.unit
  exact ⟨v.val,v.isUnit, (congrArg Units.val hv).trans hu.unit_spec⟩

theorem lift_affine_equivalence [NeZero N] (d : m ∣ N)
    {D : Finset (ZMod m)}
    (ab : AffineEquivalent (A.image (ZMod.castHom d (ZMod m))) D) :
    ∃ A' : Finset (ZMod N), AffineEquivalent A A' ∧ A'.image (ZMod.castHom d (ZMod m)) = D := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  obtain ⟨U,hU,rfl⟩ := exists_unit_lift d hu
  obtain ⟨V,rfl⟩ := ZMod.castHom_surjective d v
  refine ⟨_, ⟨U,V,hU,rfl⟩, ?_⟩
  rw [image_image,image_image]
  congr 1
  funext x
  simp only [Function.comp_apply,map_add,map_mul]

end Research.Modulus
end

-- Adapted from FormalCenters/Basic.lean
section
namespace FormalCenters

open Finset FormalExchange
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def shift (A : Finset (ZMod M)) (c : ZMod M) := A.image fun x => x-c

lemma shift_equiv (A : Finset (ZMod M)) (c : ZMod M) : AffineEquivalent A (shift A c) :=
  ⟨1,-c,isUnit_one,by simp [shift,sub_eq_add_neg]⟩

lemma shift_board (board : Board A) (c : ZMod M) : Board (shift A c) := by
  have he := shift_equiv A c
  have hd : DoubleInj A := fun _ hx _ hy e => board.double _ hx _ hy e
  exact ⟨he.valid board.valid,fun _ hx _ hy e => he.doubleInj hd hx hy e⟩

@[simp] lemma shift_size (A : Finset (ZMod M)) (c : ZMod M) : (shift A c).card = A.card :=
  (shift_equiv A c).card_eq.symm

@[simp] lemma mem_shift : x ∈ shift A c ↔ x+c ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩

@[simp] lemma sub_mem_shift : x-c ∈ shift A c ↔ x ∈ A := by simp

lemma shift_step (b a c : ZMod M) : step (b-c) (a-c) = step b a - c := by
  unfold step; abel

lemma shift_domain (A : Finset (ZMod M)) (b c : ZMod M) :
    domain (shift A c) (b-c) = shift (domain A b) c := by
  ext x
  rw [mem_domain,mem_shift,mem_shift,mem_shift,mem_domain]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]

lemma shift_domain_zero (A : Finset (ZMod M)) (c : ZMod M) :
    domain (shift A c) 0 = shift (domain A c) c := by simpa using shift_domain A c c

def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)

def starts (A : Finset (ZMod M)) (c : ZMod M) :=
  (domain A c).filter fun b => step c b ∈ domain A c

def ends (A : Finset (ZMod M)) (c : ZMod M) :=
  (starts A c).image (step c)

def isolated (A : Finset (ZMod M)) (c : ZMod M) :=
  domain A c \ (starts A c ∪ ends A c)

lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter

lemma shift_starts (A : Finset (ZMod M)) (b c : ZMod M) :
    starts (shift A c) (b-c) = shift (starts A b) c := by
  ext x
  rw [mem_starts,shift_domain,mem_shift,mem_shift,mem_shift,mem_starts]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]

lemma shift_starts_zero (A : Finset (ZMod M)) (c : ZMod M) :
    starts (shift A c) 0 = shift (starts A c) c := by simpa using shift_starts A c c

lemma shift_outputs (A : Finset (ZMod M)) (b c : ZMod M) :
    outputs (shift A c) (b-c) = shift (outputs A b) c := by
  rw [outputs,shift_domain,shift,outputs,shift,image_image,image_image]
  congr 1
  funext x
  exact shift_step b x c

lemma domain_sub (A : Finset (ZMod M)) (c : ZMod M) : domain A c ⊆ A := filter_subset ..

lemma outputs_sub (A : Finset (ZMod M)) (c : ZMod M) : outputs A c ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_domain.mp hy).2

lemma outputs_card (board : Board A) (c : ZMod M) : (outputs A c).card = (domain A c).card :=
  card_image_of_injOn (fun _ hx _ hy e => step_inj board (mem_domain.mp hx).1 ((mem_domain.mp hy).1) e)

lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e

lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩

lemma occupancy (board : Board A) (c : ZMod M) :
    2*(domain A c).card ≤ A.card + (starts A c).card := by
  have sub := card_le_card (union_subset (domain_sub A c) (outputs_sub A c))
  have eq := card_union_add_card_inter (domain A c) (outputs A c)
  rw [← ends_eq,ends_card board,outputs_card board] at eq
  omega

def NoFour (A : Finset (ZMod M)) : Prop :=
  ∀ c b, b ∈ domain A c → step c b ∈ domain A c →
    step c (step c b) ∈ domain A c →
    ¬ [b,step c b,step c (step c b),step c (step c (step c b))].Nodup

def Short (A : Finset (ZMod M)) (c : ZMod M) : Prop :=
  ∀ b ∈ domain A c, step c b ∈ domain A c → step c (step c b) ∉ domain A c

lemma Short.disjoint (h : Short A c) : Disjoint (starts A c) (ends A c) := by
  refine disjoint_left.mpr ?_
  intro x hs he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hy,hx⟩ := mem_starts.mp hy
  exact h y hy hx (mem_starts.mp hs).2

lemma Short.isolated_count (board : Board A) (h : Short A c) :
    (isolated A c).card + 2*(starts A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  rw [isolated,two_mul]
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint h.disjoint,ends_card board c] at eq
  exact eq

lemma Short.translate (h : Short A c) : Short (shift A c) 0 := by
  rw [← show c-c = 0 by abel]
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, x = y-c := ⟨x+c,(add_sub_cancel_right ..).symm⟩
  simpa only [shift_domain,shift_step,sub_mem_shift] using h y

end
end FormalCenters
end

-- Adapted from FormalCenters/Splits.lean
section
namespace FormalCenters

open Finset FormalExchange
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {w v : Multiset (ZMod M)} {r s : ℕ}

def Capacity (A : Finset (ZMod M)) (c : ZMod M) (w : Multiset (ZMod M)) (r : ℕ) : Prop :=
  ∀ j ≤ r, ∃ v, Supported A v ∧ v.card = w.card + j ∧ v.sum = w.sum + j • c ∧
    (0 < j → ¬ v.Nodup)

lemma cap_zero (hw : Supported A w) (c : ZMod M) : Capacity A c w 0 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨w,hw,by simp,by simp,by simp⟩

lemma cap_empty (A : Finset (ZMod M)) (c : ZMod M) : Capacity A c 0 0 :=
  cap_zero (by intro x hx; simp at hx) c

lemma Capacity.weaken (h : Capacity A c w r) (le : s ≤ r) : Capacity A c w s :=
  fun _ hj => h _ (hj.trans le)

lemma Capacity.add (h : Capacity A c w r) (g : Capacity A c v s) :
    Capacity A c (w+v) (r+s) := by
  intro j hj
  let i := min j r
  let k := j-i
  have ki : i + k = j := by dsimp [i,k]; omega
  obtain ⟨u,hu,cu,su,du⟩ := h i (min_le_right ..)
  obtain ⟨t,ht,ct,st,dt⟩ := g k (by dsimp [i,k]; omega)
  refine ⟨u+t,hu.add ht,?_,?_,?_⟩
  · rw [Multiset.card_add,cu,ct,Multiset.card_add]; omega
  · rw [Multiset.sum_add,su,st,Multiset.sum_add,← ki, add_smul]
    abel
  · intro jpos hn
    obtain ⟨nd,nd',_⟩ := Multiset.nodup_add.mp hn
    by_cases h : 0 < i
    · exact du h nd
    · exact dt (by omega) nd'

lemma Capacity.before (hx : x ∈ A) (hy : step c x ∈ A)
    (h : Capacity A c ({x} + {x}) r) : Capacity A c {step c x} (r+1) := by
  intro j hj
  cases j with
  | zero =>
    exact cap_zero (A:=A) (w:={step c x}) (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c 0 le_rfl
  | succ k =>
    obtain ⟨v,hv,len,sum,rep⟩ := h k (by omega)
    by_cases eq : k = 0
    · subst k
      refine ⟨x ::ₘ x ::ₘ 0,?_,by simp,?_,by simp⟩
      · exact fun a ha => (by simpa using ha : a = x) ▸ hx
      · simp [step]
    · refine ⟨v,hv,?_,?_,fun _ => rep (by omega)⟩
      · simp at len ⊢; omega
      · simp only [Multiset.sum_add, Multiset.sum_singleton] at sum ⊢
        rw [sum,step,succ_nsmul]; abel

lemma cap_single (hx : x ∈ A) (c : ZMod M) : Capacity A c {x} 0 :=
  cap_zero (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c

lemma cap_step (hx : x ∈ domain A c) : Capacity A c {step c x} 1 := by
  obtain ⟨xA,yA⟩ := mem_domain.mp hx
  exact ((cap_single xA c).add (cap_single xA c)).before xA yA

lemma cap_output (hx : x ∈ outputs A c) : Capacity A c {x} 1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact cap_step hy

lemma cap_start (hx : x ∈ starts A c) : Capacity A c {step c (step c x)} 3 := by
  obtain ⟨xD,yD⟩ := mem_starts.mp hx
  obtain ⟨yA,zA⟩ := mem_domain.mp yD
  exact ((cap_step xD).add (cap_step xD)).before yA zA

lemma cap_sum (S : Finset (ZMod M)) (f : ZMod M → ℕ)
    (h : ∀ x ∈ S, Capacity A c {x} (f x)) :
    Capacity A c S.val (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using cap_empty A c
  | @insert x S hx ih =>
    have g := h x (mem_insert_self ..)
    have k := ih (fun y hy => h y (mem_insert_of_mem hy))
    rw [sum_insert hx,insert_val_of_notMem hx]
    simpa using g.add k

lemma cap_outputs (sub : S ⊆ outputs A c) : Capacity A c S.val S.card := by
  simpa using cap_sum S (fun _ => 1) (fun _ hx => cap_output (sub hx))

lemma Capacity.more (h : Capacity A c v r) (hw : Supported A w) (cover : v ≤ w) :
    Capacity A c w r := by
  have g : Supported A (w-v) := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have f := (cap_zero g c).add h
  rwa [zero_add,tsub_add_cancel_of_le cover] at f

theorem split_outputs {F : Finset (ZMod M)} (hw : Supported A w)
    (sub : F ⊆ outputs A c) (cover : F.val ≤ w) :
    ∃ v, Supported A v ∧ v.card = w.card + F.card ∧ v.sum = w.sum + F.card • c ∧
      w - F.val ≤ v ∧ (F.Nonempty → ¬ v.Nodup) := by
  obtain ⟨u,hu,cu,su,du⟩ := cap_outputs sub F.card le_rfl
  let t := w-F.val
  have ht : Supported A t := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have hh : t + F.val = w := tsub_add_cancel_of_le cover
  refine ⟨t+u,ht.add hu,?_,?_,Multiset.le_add_right t u,?_⟩
  · rw [Multiset.card_add,cu,← add_assoc,← Multiset.card_add,hh]
  · rw [Multiset.sum_add,su,← add_assoc,← Multiset.sum_add,hh]
  · exact fun g h => du (card_pos.mpr g) (Multiset.nodup_add.mp h).2.1

end

end FormalCenters
end

-- Adapted from FormalDomains/Parity.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

abbrev Grid (M : ℕ) := ZMod M × ZMod 2

variable {M : ℕ} {A S T : Finset (ZMod M)} {w : Multiset (ZMod M)}
  {x : Grid M} {m n : ℕ}

def sig (S : Finset (ZMod M)) : Grid M := (S.val.sum,S.card)
def unitTag (a : ZMod M) : Grid M := (a,1)
def point (a : ZMod M) (S : Finset (ZMod M)) : Grid M := sig S - unitTag a
def reflect (A : Finset (ZMod M)) (x : Grid M) : Grid M := sig A - x
def reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) := X.image (reflect A)
def cube (A : Finset (ZMod M)) := A.powerset.image sig

theorem sig_complement (sub : S ⊆ A) : sig (A \ S) = sig A - sig S := by
  apply eq_sub_iff_add_eq.mpr
  apply Prod.ext
  · simp only [Prod.fst_add,sig,sum_val]
    exact sum_sdiff sub
  · simp only [Prod.snd_add,sig,← Nat.cast_add,card_sdiff_add_card_eq_card sub]

theorem sig_insert {a : ZMod M} (h : a ∉ S) : sig (insert a S) = unitTag a + sig S := by
  simp [sig,unitTag,insert_val_of_notMem h,card_insert_of_notMem h,add_comm]

@[simp] theorem reflect_reflect (A : Finset (ZMod M)) (x : Grid M) :
    reflect A (reflect A x) = x := sub_sub_cancel ..

theorem mem_reflSet {X : Finset (Grid M)} : x ∈ reflSet A X ↔ reflect A x ∈ X := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rwa [reflect_reflect]
  · intro hx
    exact mem_image.mpr ⟨_,hx,reflect_reflect ..⟩

@[simp] theorem density_reflSet (A : Finset (ZMod M)) (X : Finset (Grid M)) :
    density A (reflSet A X) = density A X := by
  rw [density,density,reflSet,card_image_of_injective]
  exact Function.LeftInverse.injective (reflect_reflect A)

theorem padded (valid : Valid A) (zero : 0 ∈ A) (sub : S ⊆ A)
    (hw : Supported A w) (le : w.card ≤ S.card) (e : w.sum = S.val.sum) :
    w.Nodup ∧ S.card ≤ w.card + 1 := by
  let k := S.card - w.card
  have rep : Supported A (Multiset.replicate k 0) := by
    intro x hx
    rwa [Multiset.eq_of_mem_replicate hx]
  have eq := subword_eq_of_valid valid (val_le_iff.mpr sub) (hw.add rep)
    (by rw [Multiset.card_add,Multiset.card_replicate,card_val]; unfold k; omega)
    (by rw [Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,e])
  have nd := S.nodup
  rw [← eq,Multiset.nodup_add] at nd
  refine ⟨nd.1,?_⟩
  have sk := nd.2.1
  have : k ≤ 1 := by
    match k with
    | 0 | 1 => omega
    | l+2 => simp [Multiset.replicate_succ] at sk
  unfold k at this
  omega

theorem sig_injective (valid : Valid A) (zero : 0 ∈ A)
    (hs : S ⊆ A) (ht : T ⊆ A) (e : sig S = sig T) : S = T := by
  have se : S.val.sum = T.val.sum := congrArg Prod.fst e
  have par := (ZMod.natCast_eq_natCast_iff' S.card T.card 2).mp (congrArg Prod.snd e)
  have length : S.card = T.card := by
    rcases le_total S.card T.card with le | le
    · have h := (padded valid zero ht (Supported.of_sub hs) le se).2
      rw [card_val] at h; omega
    · have h := (padded valid zero hs (Supported.of_sub ht) le se.symm).2
      rw [card_val] at h; omega
  exact same_subset (unique_of_valid valid) hs ht (Prod.ext se length)

theorem cube_card (valid : Valid A) (zero : 0 ∈ A) : (cube A).card = 2^A.card := by
  rw [cube,card_image_of_injOn,card_powerset]
  exact fun _ hs _ ht => sig_injective valid zero (mem_powerset.mp hs) (mem_powerset.mp ht)

section
variable [NeZero M]
def exterior (A : Finset (ZMod M)) := (univ : Finset (Grid M)) \ cube A

theorem exterior_small (valid : Valid A) (zero : 0 ∈ A) (short : M < 2^A.card) :
    density A (exterior A) < 1 := by
  have card : (exterior A).card < 2^A.card := by
    rw [exterior,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_prod,ZMod.card,ZMod.card,cube_card valid zero]
    omega
  rw [density,div_lt_one (by positivity)]
  exact_mod_cast card
end

def Repeated (A : Finset (ZMod M)) (x : Grid M) (m : ℕ) : Prop :=
  ∃ w, Supported A w ∧ w.sum = x.1 ∧ w.card = m ∧ (m : ZMod 2) = x.2 ∧ ¬ w.Nodup

structure Frame (A : Finset (ZMod M)) (x : Grid M) (m : ℕ) : Prop where
  at_point : Repeated A x m
  partner : ∃ k, m+k = A.card+2 ∧ Repeated A (reflect A x) k

namespace Frame

theorem other (h : Frame A x m) (e : m+n = A.card+2) :
    Frame A (reflect A x) n := by
  obtain ⟨k,ek,hk⟩ := h.partner
  have : k = n := by omega
  subst k
  exact ⟨hk,m,by omega,by rw [reflect_reflect]; exact h.at_point⟩

theorem shortest (h : Frame A x m) (valid : Valid A) (zero : 0 ∈ A)
    (hw : Supported A w) (e : w.sum = x.1) (p : (w.card : ZMod 2) = x.2) :
    m ≤ w.card := by
  obtain ⟨_,_,_,_,par,_⟩ := h.at_point
  obtain ⟨k,hk,v,hv,sv,cv,_,dup⟩ := h.partner
  have hp := (ZMod.natCast_eq_natCast_iff' w.card m 2).mp (p.trans par.symm)
  by_contra! less
  have l : (w+v).card ≤ A.card := by rw [Multiset.card_add]; omega
  have sum : (w+v).sum = A.val.sum := by
    rw [Multiset.sum_add,e,sv]
    change x.1 + (A.val.sum - x.1) = _
    abel
  have nd := (padded valid zero (Subset.refl _) (hw.add hv) l sum).1
  exact dup (Multiset.nodup_add.mp nd).2.1

theorem unique (h : Frame A x m) (g : Frame A x n) (valid : Valid A) (zero : 0 ∈ A) : m = n := by
  obtain ⟨w,hw,sw,rfl,pw,_⟩ := h.at_point
  obtain ⟨v,hv,sv,rfl,pv,_⟩ := g.at_point
  exact le_antisymm (h.shortest valid zero hv sv pv) (g.shortest valid zero hw sw pw)

theorem outside [NeZero M] (h : Frame A x m) (valid : Valid A) (zero : 0 ∈ A) :
    x ∈ exterior A := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hx
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  have sub := mem_powerset.mp hs
  have l := h.shortest valid zero (Supported.of_sub sub) rfl rfl
  obtain ⟨w,hw,sw,rfl,_,dup⟩ := h.at_point
  exact dup (padded valid zero sub hw l sw).1

end Frame
end
end FormalDomains
end

-- Adapted from FormalDomains/Source.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A C D : Finset (ZMod M)} {w : ZMod M} {x : Grid M}

structure Active (A : Finset (ZMod M)) (w : ZMod M) : Prop where
  board : Board A
  shared : 0 ∈ domain A (-w)
  degree : 3 ≤ (domain A (-w)).card

def triple (w : ZMod M) := w+w+w
def extra (A : Finset (ZMod M)) (w : ZMod M) := (outputs A (-w)).erase w
def source (A : Finset (ZMod M)) (w : ZMod M) :=
  (A.erase w).powerset \ (A.erase w \ extra A w).powerset
def H (A : Finset (ZMod M)) (w : ZMod M) := (source A w).image (point w)
def Hstar (A : Finset (ZMod M)) (w : ZMod M) := reflSet A (H A w)

theorem mem_source : C ∈ source A w ↔ C ⊆ A ∧ w ∉ C ∧ ∃ x ∈ C, x ∈ extra A w := by
  rw [source,mem_sdiff,mem_powerset,mem_powerset,subset_erase]
  constructor
  · rintro ⟨⟨sub,miss⟩,ne⟩
    refine ⟨sub,miss,?_⟩
    by_contra! h
    exact ne fun x hx => mem_sdiff.mpr ⟨subset_erase.mpr ⟨sub,miss⟩ hx,h x hx⟩
  · rintro ⟨sub,miss,x,hx,he⟩
    exact ⟨⟨sub,miss⟩,fun h => (mem_sdiff.mp (h hx)).2 he⟩

theorem mem_H : x ∈ H A w ↔ ∃ C ∈ source A w, point w C = x := mem_image
theorem mem_Hstar : x ∈ Hstar A w ↔ reflect A x ∈ H A w := mem_reflSet

theorem reflected_point (sub : C ⊆ A) (w : ZMod M) :
    reflect A (point w C) = sig (A \ C) + unitTag w := by
  rw [reflect,point,sig_complement sub]; abel

namespace Active

theorem zero (h : Active A w) : 0 ∈ A := (mem_domain.mp h.shared).1

theorem output (h : Active A w) : w ∈ outputs A (-w) :=
  mem_image.mpr ⟨_,h.shared,by simp [step]⟩

theorem label (h : Active A w) : w ∈ A := outputs_sub A _ h.output

theorem ne_zero (h : Active A w) : w ≠ 0 := by
  intro e
  have neq := center_outside h.board ((by decide : 2 ≤ 3).trans h.degree)
  exact neq (by rw [e,neg_zero]; exact h.zero)

theorem triple_ne (h : Active A w) : triple w ≠ w := by
  intro e
  apply h.ne_zero
  apply h.board.double _ h.label _ h.zero
  unfold triple at e
  linear_combination e

theorem extra_triple (h : Active A w) (t : triple w ∈ A) : triple w ∈ extra A w := by
  have eq : step (-w) w = triple w := by simp [step,triple]
  exact mem_erase.mpr ⟨h.triple_ne,mem_image.mpr
    ⟨w,mem_domain.mpr ⟨h.label,eq.symm ▸ t⟩,eq⟩⟩

theorem frame (h : Active A w) (hc : C ∈ source A w) :
    Frame A (point w C) (C.card+1) := by
  obtain ⟨sub,miss,u,hu,ho⟩ := mem_source.mp hc
  obtain ⟨v,hv,len,sum,_,dup⟩ := split_outputs (Supported.of_sub sub)
    (singleton_subset_iff.mpr (mem_erase.mp ho).2) (val_le_iff.mpr (singleton_subset_iff.mpr hu))
  have hl := card_sdiff_add_card_eq_card sub
  constructor
  · refine ⟨v,hv,?_,?_,?_,dup (singleton_nonempty _)⟩
    · simpa [point,sig,unitTag,sub_eq_add_neg] using sum
    · simpa using len
    · change ((C.card+1 : ℕ) : ZMod 2) = (C.card : ZMod 2) - 1
      rw [Nat.cast_add,Nat.cast_one,sub_eq_add_neg,show -(1:ZMod 2) = 1 by decide]
  · refine ⟨(A\C).card+1,by omega,w ::ₘ (A\C).val,
      (Supported.of_sub (sdiff_subset (s:=A) (t:=C))).cons h.label,?_,
      by rw [Multiset.card_cons,card_val],?_,?_⟩
    · rw [reflected_point sub]
      simp [sig,unitTag,add_comm]
    · rw [reflected_point sub]
      simp [sig,unitTag]
    · intro nd
      exact (Multiset.nodup_cons.mp nd).1 (mem_sdiff.mpr ⟨h.label,miss⟩)

theorem point_inj (h : Active A w) (hc : C ∈ source A w) (hd : D ∈ source A w)
    (eq : point w C = point w D) : C = D :=
  sig_injective h.board.valid h.zero (mem_source.mp hc).1 (mem_source.mp hd).1
    (sub_left_inj.mp eq)

theorem mass_lower (h : Active A w) {k : ℕ} (big : k+1 ≤ (domain A (-w)).card) :
    2^(k+1) * density A (H A w) + 1 ≥ (2:ℚ)^k := by
  have sub : extra A w ⊆ A.erase w := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨ne,outputs_sub _ _ mem⟩
  have gg : (extra A w).card + 1 = (domain A (-w)).card := by
    rw [← outputs_card h.board]
    exact card_erase_add_one h.output
  have n := card_erase_add_one h.label
  have size := card_sdiff_add_card_eq_card sub
  have formula : (H A w).card + 2^(A.erase w \ extra A w).card = 2^(A.erase w).card := by
    have e := card_sdiff_add_card_eq_card
      (powerset_mono.mpr (sdiff_subset (s:=A.erase w) (t:=extra A w)))
    rw [card_powerset,card_powerset] at e
    rw [H,card_image_of_injOn]
    · exact e
    · exact fun _ hc _ hd => h.point_inj hc hd
  have small : 2^(k+1) * 2^(A.erase w \ extra A w).card ≤ 2^A.card := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have scales : 2^(k+1) * 2^(A.erase w).card = 2^k * 2^A.card := by
    rw [← pow_add,← pow_add,show k+1+(A.erase w).card = k+A.card by omega]
  rw [← formula,mul_add] at scales
  rw [density,← mul_div_assoc,ge_iff_le,← sub_le_iff_le_add,le_div_iff₀ (by positivity),
    sub_mul,one_mul,sub_le_iff_le_add]
  exact_mod_cast (show 2^k * 2^A.card ≤ 2^(k+1) * (H A w).card + 2^A.card by omega)

theorem three (h : Active A w) : 3/8 ≤ density A (H A w) := by
  have e := h.mass_lower (k:=2) h.degree
  norm_num at e
  linarith

theorem four (h : Active A w) (big : 4 ≤ (domain A (-w)).card) :
    7/16 ≤ density A (H A w) := by
  have e := h.mass_lower (k:=3) big
  norm_num at e
  linarith

theorem exterior_H [NeZero M] (h : Active A w) : H A w ⊆ exterior A := by
  intro x hx
  obtain ⟨C,hc,rfl⟩ := mem_H.mp hx
  exact (h.frame hc).outside h.board.valid h.zero

theorem exterior_Hstar [NeZero M] (h : Active A w) : Hstar A w ⊆ exterior A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨C,hc,rfl⟩ := mem_H.mp hy
  have cp := card_sdiff_add_card_eq_card (mem_source.mp hc).1
  exact ((h.frame hc).other (n:=(A\C).card+1) (by omega)).outside h.board.valid h.zero

theorem triple_star (h : Active A w) (hc : C ∈ source A w) (hit : triple w ∈ C) :
    point w C ∈ Hstar A w := by
  obtain ⟨sub,miss,_⟩ := mem_source.mp hc
  let D := insert w (C.erase (triple w))
  have ds : D ⊆ A := insert_subset h.label ((erase_subset _ _).trans sub)
  have td : triple w ∉ D := by simp [D,h.triple_ne]
  have decent : A \ D ∈ source A w := mem_source.mpr
    ⟨sdiff_subset,fun e => (mem_sdiff.mp e).2 (mem_insert_self ..),
      triple w,mem_sdiff.mpr ⟨sub hit,td⟩,h.extra_triple (sub hit)⟩
  refine mem_Hstar.mpr (mem_H.mpr ⟨_,decent,?_⟩)
  have eq : sig C = unitTag (triple w) + sig (C.erase (triple w)) := by
    rw [← sig_insert (notMem_erase _ _),insert_erase hit]
  have eq' : sig D = unitTag w + sig (C.erase (triple w)) :=
    sig_insert (fun e => miss (mem_erase.mp e).2)
  have scale : unitTag (triple w) = unitTag w + unitTag w + unitTag w := by
    apply Prod.ext
    · rfl
    · exact (show (1:ZMod 2) = 1+1+1 by decide)
  rw [reflect,point,point,sig_complement ds,eq,eq',scale]
  abel

end Active
end
end FormalDomains
end

-- Adapted from FormalDomains/Pair.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B C : Finset (ZMod M)} {v z w : ZMod M}
  {X : Finset (Grid M)} {x : Grid M}

theorem distinct_repeat {u t : Multiset (ZMod M)} (valid : Valid A)
    (hu : Supported A u) (ht : Supported A t) (len : u.card = t.card)
    (sum : u.sum = t.sum) (ne : u ≠ t) : ¬u.Nodup ∧ ¬t.Nodup := by
  constructor
  · intro nd
    exact ne (subword_eq_of_valid valid ((Multiset.le_iff_subset nd).mpr hu)
      ht len.symm sum.symm).symm
  · intro nd
    exact ne (subword_eq_of_valid valid ((Multiset.le_iff_subset nd).mpr ht) hu len sum)

theorem displaced_positive {P Q : Finset (ZMod M)}
    (h : disp P Q = z) (ne : z ≠ 0) : 1 ≤ P.card + Q.card := by
  by_contra! e
  have p := card_eq_zero.mp (show P.card = 0 by omega)
  have q := card_eq_zero.mp (show Q.card = 0 by omega)
  exact ne (by rw [← h,p,q]; simp [disp])

theorem gain_negative {P Q : Finset (ZMod M)} (sub : P ⊆ A)
    (h : disp P Q = z) (miss : z ∉ A) (gain : P.card = Q.card+1) : 1 ≤ Q.card := by
  by_contra! e
  have q := card_eq_zero.mp (show Q.card = 0 by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show P.card = 1 by omega)
  apply miss
  rw [← h,hx,q]
  simpa [disp] using (sub (show x ∈ P by simp [hx]))

theorem Masks.half [NeZero M] (h : Masks A X v) (board : Board A)
    (sub : B ⊆ A) (freeze : h.Frozen B)
    (big : ∀ r ∈ h.rows, 1 ≤ (pos B r).card + (neg B r).card) :
    2^B.card * density A X ≤ 1/2 :=
  (h.count sub freeze).trans ((h.residual_cross board freeze).support_one
    (h.residual_disj B) big)

def read (A : Finset (ZMod M)) (w : ZMod M) (x : Grid M) :=
  if hx : x ∈ H A w then (mem_H.mp hx).choose else ∅

def dualRead (A : Finset (ZMod M)) (w : ZMod M) (x : Grid M) :=
  A \ read A w (reflect A x)

theorem read_spec (hx : x ∈ H A w) :
    read A w x ∈ source A w ∧ point w (read A w x) = x := by
  rw [read,dif_pos hx]
  exact (mem_H.mp hx).choose_spec

theorem read_sub (hx : x ∈ H A w) : read A w x ⊆ A :=
  (mem_source.mp (read_spec hx).1).1

theorem read_miss (hx : x ∈ H A w) : w ∉ read A w x :=
  (mem_source.mp (read_spec hx).1).2.1

theorem dual_hit (hx : x ∈ Hstar A w) (h : Active A w) : w ∈ dualRead A w x :=
  mem_sdiff.mpr ⟨h.label,read_miss (mem_Hstar.mp hx)⟩

theorem read_frame (hx : x ∈ H A w) (h : Active A w) :
    Frame A x ((read A w x).card+1) := by
  have f := h.frame (read_spec hx).1
  rwa [(read_spec hx).2] at f

theorem read_sig (hx : x ∈ H A w) : sig (read A w x) = x + unitTag w :=
  sub_eq_iff_eq_add.mp (read_spec hx).2

theorem dual_sig (hx : x ∈ Hstar A w) : sig (dualRead A w x) = x - unitTag w := by
  have hr := mem_Hstar.mp hx
  rw [dualRead,sig_complement (read_sub hr),read_sig hr,reflect]
  abel

theorem dual_frame (hx : x ∈ Hstar A w) (h : Active A w) :
    Frame A x ((dualRead A w x).card+1) := by
  have hr := mem_Hstar.mp hx
  have l := card_sdiff_add_card_eq_card (read_sub hr)
  have f := (read_frame hr h).other (n:=(dualRead A w x).card+1)
    (by unfold dualRead; omega)
  rwa [reflect_reflect] at f

theorem read_unique (sub : X ⊆ H A w) : Set.InjOn (read A w) ↑X := by
  intro i hi j hj e
  exact (read_spec (sub hi)).2.symm.trans
    ((congrArg (point w) e).trans (read_spec (sub hj)).2)

theorem next_miss (h : Active A w) (hx : x ∈ H A w) (miss : x ∉ Hstar A w) :
    triple w ∉ read A w x := by
  intro hit
  have t := h.triple_star (read_spec hx).1 hit
  exact miss ((read_spec hx).2 ▸ t)

def J (A : Finset (ZMod M)) (v z : ZMod M) := H A v ∩ H A z
def K (A : Finset (ZMod M)) (v z : ZMod M) := H A v ∩ Hstar A z
def L (A : Finset (ZMod M)) (v : ZMod M) := K A v v

def direct (a : Active A v) (b : Active A z) (sub : X ⊆ J A v z) :
    Masks A X (v-z) where
  left := read A v
  right := read A z
  first _ hx := read_sub (mem_inter.mp (sub hx)).1
  second _ hx := read_sub (mem_inter.mp (sub hx)).2
  length _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    exact Nat.add_right_cancel ((read_frame i a).unique (read_frame j b) a.board.valid a.zero)
  sum _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    have hv := congrArg Prod.fst (read_sig i)
    have hz := congrArg Prod.fst (read_sig j)
    simp only [sig,Prod.fst_add,unitTag] at hv hz
    rw [disp,hv,hz]; abel
  unique := read_unique (sub.trans inter_subset_left)

def reverse (a : Active A v) (b : Active A z) (sub : X ⊆ K A v z) :
    Masks A X (v+z) where
  left := read A v
  right := dualRead A z
  first _ hx := read_sub (mem_inter.mp (sub hx)).1
  second _ _ := sdiff_subset
  length _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    exact Nat.add_right_cancel ((read_frame i a).unique (dual_frame j b) a.board.valid a.zero)
  sum _ hx := by
    obtain ⟨i,j⟩ := mem_inter.mp (sub hx)
    have hv := congrArg Prod.fst (read_sig i)
    have hz := congrArg Prod.fst (dual_sig j)
    simp only [sig,Prod.fst_add,Prod.fst_sub,unitTag] at hv hz
    rw [disp,hv,hz]; abel
  unique := read_unique (sub.trans inter_subset_left)

structure Pair (A : Finset (ZMod M)) (v z : ZMod M) : Prop where
  a : Active A v
  b : Active A z
  ne : v ≠ z

namespace Pair

theorem swap (h : Pair A v z) : Pair A z v := ⟨h.b,h.a,h.ne.symm⟩

theorem both (h : Pair A v z) : ({v,z} : Finset (ZMod M)) ⊆ A :=
  insert_subset h.a.label (singleton_subset_iff.mpr h.b.label)

theorem sum_ne (h : Pair A v z) : v + z ≠ 0 := by
  intro e
  have d : v - 0 = 0 - z := by linear_combination e
  exact h.a.ne_zero
    (h.a.board.difference h.a.label h.a.zero h.a.zero h.b.label
      h.a.ne_zero h.b.ne_zero.symm d).1

theorem double_ne (h : Pair A v z) : v+v-(z+z) ≠ 0 :=
  fun eq => h.ne (h.a.board.double _ h.a.label _ h.b.label (sub_eq_zero.mp eq))

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains/Direct.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B P Q : Finset (ZMod M)} {v z t : ZMod M}
  {X : Finset (Grid M)} {x : Grid M}

theorem Masks.trim_rule (m : Masks A X v) {r : Rule M} (hr : r ∈ m.rows)
    (hp : r.1 ∩ B = P) (hq : r.2 ∩ B = Q) :
    (pos B r).card + P.card = (neg B r).card + Q.card ∧
    disp (pos B r) (neg B r) = v - disp P Q := by
  subst P Q
  constructor
  · rw [pos,neg,card_sdiff_add_card_inter,card_sdiff_add_card_inter]
    exact m.balanced r hr
  · have eq := disp_strip (inter_subset_left (s₁:=r.1) (s₂:=B))
      (inter_subset_left (s₁:=r.2) (s₂:=B))
    rw [sdiff_inter_self_left,sdiff_inter_self_left,m.fixed.shift r hr] at eq
    exact eq

theorem Masks.half_extra [NeZero M] (m : Masks A X v) (board : Board A)
    (sub : B ⊆ A) (freeze : m.Frozen B) (ha : t ∈ A) (hb : t ∉ B)
    (miss : ∀ i ∈ X, t ∉ m.left i) (big : ∀ r ∈ m.rows, 1 ≤ (pos B r).card) :
    2^(B.card+1) * density A X ≤ 1/2 := by
  rw [← card_insert_of_notMem hb]
  apply m.half board (insert_subset ha sub)
  · intro i hi j hj u hu
    rcases mem_insert.mp hu with rfl | e
    · exact Or.inl (iff_of_false (miss i hi) (miss j hj))
    · exact freeze i hi j hj u e
  · intro r hr
    have l := big r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have eq : pos (insert t B) (m.signs i) = pos B (m.signs i) := by
      ext u
      rw [pos,pos,mem_sdiff,mem_sdiff,mem_insert]
      constructor
      · exact fun ⟨p,q⟩ => ⟨p,fun e => q (Or.inr e)⟩
      · rintro ⟨p,q⟩
        refine ⟨p,?_⟩
        rintro (rfl | e)
        · exact miss i hi (mem_sdiff.mp p).1
        · exact q e
    rw [eq]
    omega

namespace Pair

theorem direct_hits (h : Pair A v z) (hx : x ∈ J A v z) :
    z ∈ read A v x ∧ v ∈ read A z x := by
  obtain ⟨i,j⟩ := mem_inter.mp hx
  have len := (direct h.a h.b (Subset.refl (J A v z))).length x hx
  have sum := (direct h.a h.b (Subset.refl (J A v z))).sum x hx
  change (read A v x).card = (read A z x).card at len
  change (read A v x).val.sum - (read A z x).val.sum = v-z at sum
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub (read_sub i)).cons h.b.label)
    ((Supported.of_sub (read_sub j)).cons h.a.label)
    (by rw [Multiset.card_cons,Multiset.card_cons,card_val,card_val,len])
    (by rw [Multiset.sum_cons,Multiset.sum_cons]; linear_combination sum)
    (by
      intro eq
      have mem : v ∈ z ::ₘ (read A v x).val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact read_miss i ((Multiset.mem_cons.mp mem).resolve_left h.ne))
  exact ⟨of_not_not fun miss => dup.1 (Multiset.nodup_cons.mpr ⟨miss,(read A v x).nodup⟩),
    of_not_not fun miss => dup.2 (Multiset.nodup_cons.mpr ⟨miss,(read A z x).nodup⟩)⟩

theorem direct_frozen (h : Pair A v z) (sub : X ⊆ J A v z) :
    (direct h.a h.b sub).Frozen {v,z} := by
  intro i hi j hj u hu
  rcases mem_insert.mp hu with rfl | e
  · exact Or.inl (iff_of_false (read_miss (mem_inter.mp (sub hi)).1)
      (read_miss (mem_inter.mp (sub hj)).1))
  · have : u = z := mem_singleton.mp e
    subst u
    exact Or.inl (iff_of_true (h.direct_hits (sub hi)).1 (h.direct_hits (sub hj)).1)

theorem direct_pins (h : Pair A v z) (sub : X ⊆ J A v z)
    (r : Rule M) (hr : r ∈ (direct h.a h.b sub).rows) :
    r.1 ∩ {v,z} = {z} ∧ r.2 ∩ {v,z} = {v} := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨s,t⟩ := mem_inter.mp (sub hi)
  obtain ⟨p,q⟩ := h.direct_hits (sub hi)
  change (read A v i \ read A z i) ∩ {v,z} = {z} ∧
    (read A z i \ read A v i) ∩ {v,z} = {v}
  constructor
  · ext u
    rw [mem_inter,mem_insert,mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨⟨a,_⟩,rfl | e⟩
      · exact (read_miss s a).elim
      · exact e
    · rintro rfl
      exact ⟨⟨p,read_miss t⟩,Or.inr rfl⟩
  · ext u
    rw [mem_inter,mem_insert,mem_sdiff,mem_singleton,mem_singleton]
    constructor
    · rintro ⟨⟨a,_⟩,e | rfl⟩
      · exact e
      · exact (read_miss t a).elim
    · rintro rfl
      exact ⟨⟨q,read_miss s⟩,Or.inl rfl⟩

theorem direct_fixed (h : Pair A v z) (sub : X ⊆ J A v z) :
    Fixed A (direct h.a h.b sub).rows (pos {v,z}) (neg {v,z}) (v+v-(z+z)) := by
  have f := (direct h.a h.b sub).fixed.trim_of_common
    (X:={z}) (Y:={v}) (C:={v,z})
    (fun r hr => (h.direct_pins sub r hr).1)
    (fun r hr => (h.direct_pins sub r hr).2)
  rw [show v-z-disp {z} {v} = v+v-(z+z) by simp [disp]; abel] at f
  exact f

theorem direct_bal (h : Pair A v z) (sub : X ⊆ J A v z) :
    ∀ r ∈ (direct h.a h.b sub).rows, (pos {v,z} r).card = (neg {v,z} r).card := by
  intro r hr
  obtain ⟨p,q⟩ := h.direct_pins sub r hr
  exact Nat.add_right_cancel (by simpa only [card_singleton] using
    ((direct h.a h.b sub).trim_rule hr p q).1 : (pos {v,z} r).card+1 = (neg {v,z} r).card+1)

theorem direct_bound [NeZero M] (h : Pair A v z) : density A (J A v z) < 1/12 := by
  have sub := Subset.refl (J A v z)
  have f := h.direct_fixed sub
  have est : total _ _ _ < 1/3 :=
    f.balanced_strict h.a.board (h.direct_bal sub) h.double_ne
  have c := (direct h.a h.b sub).count h.both (h.direct_frozen sub)
  rw [card_pair h.ne] at c
  linarith

theorem direct_zero (h : Pair A v z) (e : triple v = z) :
    density A (J A v z \ Hstar A v) = 0 := by
  have empty : J A v z \ Hstar A v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    exact next_miss h.a (mem_inter.mp hx).1 miss (e ▸ (h.direct_hits hx).1)
  simp [empty,density]

theorem direct_extra [NeZero M] (h : Pair A v z) (next : triple v ∈ A) :
    density A (J A v z \ Hstar A v) ≤ 1/16 := by
  by_cases eq : triple v = z
  · rw [h.direct_zero eq]; norm_num
  have sub : J A v z \ Hstar A v ⊆ J A v z := sdiff_subset
  have c := (direct h.a h.b sub).half_extra h.a.board h.both (h.direct_frozen sub) next
    (by simp [eq,h.a.triple_ne])
    (fun _ hx => next_miss h.a (mem_inter.mp (sub hx)).1 (mem_sdiff.mp hx).2)
    (fun r hr => by
      have pos := displaced_positive ((h.direct_fixed sub).shift r hr) h.double_ne
      rw [h.direct_bal sub r hr] at pos ⊢
      omega)
  rw [card_pair h.ne] at c
  linarith

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains/Self.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B : Finset (ZMod M)} {v z w y : ZMod M}
  {R : Finset (Rule M)} {r : Rule M}

def massSum (B : Finset (ZMod M)) (R : Finset (Rule M)) := total R (pos B) (neg B)

theorem pos_miss (hb : w ∈ B) (r : Rule M) : w ∉ pos B r := fun e => (mem_sdiff.mp e).2 hb
theorem neg_miss (hb : w ∈ B) (r : Rule M) : w ∉ neg B r := fun e => (mem_sdiff.mp e).2 hb

structure Gain (A B : Finset (ZMod M)) (R : Finset (Rule M)) (w : ZMod M) : Prop
    extends Fixed A R (pos B) (neg B) w where
  gain : ∀ r ∈ R, (FormalDomains.pos B r).card = (FormalDomains.neg B r).card + 1

namespace Gain

theorem cross (g : Gain A B R w) (board : Board A) : Crossing R (pos B) (neg B) :=
  g.toFixed.crossing_of_gain board.valid g.gain

theorem nonsing (g : Gain A B R w) (miss : w ∉ A) : ∀ r ∈ R, 1 ≤ (neg B r).card :=
  fun i hi => gain_negative (g.pos i hi) (g.shift i hi) miss (g.gain i hi)

theorem basic [NeZero M] (g : Gain A B R w) (board : Board A) : massSum B R ≤ 1/2 :=
  (g.cross board).support_one g.disj (fun i hi => by rw [g.gain i hi]; omega)

theorem absent [NeZero M] (g : Gain A B R w) (board : Board A) (miss : w ∉ A) :
    massSum B R ≤ 9/32 :=
  g.toFixed.gain_one board g.gain (g.nonsing miss)

theorem two_pins [NeZero M] (g : Gain A B R w) (board : Board A)
    (pins : ∀ r ∈ R, v ∈ pos B r ∧ y ∈ neg B r) : massSum B R ≤ 1/8 := by
  have hp : ∀ r ∈ R, ({v} : Finset _) ⊆ pos B r :=
    fun r hr => singleton_subset_iff.mpr (pins r hr).1
  have hq : ∀ r ∈ R, ({y} : Finset _) ⊆ neg B r :=
    fun r hr => singleton_subset_iff.mpr (pins r hr).2
  have f := g.toFixed.strip hp hq
  have gain : ∀ r ∈ R, (pos B r \ {v}).card = (neg B r \ {y}).card + 1 := by
    intro i hi
    have cp := card_sdiff_add_card_eq_card (hp i hi)
    have cq := card_sdiff_add_card_eq_card (hq i hi)
    rw [card_singleton] at cp cq
    have e := g.gain i hi
    omega
  have half := (f.crossing_of_gain board.valid gain).support_one f.disj
    (fun r hr => by rw [gain r hr]; omega)
  rw [massSum,total,sum_mass_strip hp hq,card_singleton,card_singleton,
    show mass 1 1 = 1/4 by norm_num [mass]]
  unfold total at half
  linarith

end Gain

namespace Active

def selfRows (h : Active A w) := (reverse h h (Subset.refl (L A w))).rows

theorem self_count (h : Active A w) : 2 * density A (L A w) ≤ massSum {w} h.selfRows := by
  have sub := Subset.refl (L A w)
  have f : (reverse h h sub).Frozen {w} := by
    intro i hi j hj u hu
    rw [mem_singleton.mp hu]
    exact Or.inl (iff_of_false (read_miss (mem_inter.mp hi).1) (read_miss (mem_inter.mp hj).1))
  have c := (reverse h h sub).count (singleton_subset_iff.mpr h.label) f
  rw [card_singleton,pow_one] at c
  exact c

theorem self_pins (h : Active A w) (hr : r ∈ h.selfRows) :
    r.1 ∩ {w} = ∅ ∧ r.2 ∩ {w} = {w} := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨a,b⟩ := mem_inter.mp hi
  change (read A w i \ dualRead A w i) ∩ {w} = ∅ ∧
    (dualRead A w i \ read A w i) ∩ {w} = {w}
  have miss := read_miss a
  have hit := dual_hit b h
  constructor
  · exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr
      fun e => miss (mem_sdiff.mp e).1)
  · exact inter_eq_right.mpr (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hit,miss⟩))

theorem self_gain (h : Active A w) : Gain A {w} h.selfRows (triple w) := by
  let m := reverse h h (Subset.refl (L A w))
  constructor
  · have f := m.fixed.trim_of_common (X:=∅) (Y:={w}) (C:={w})
      (fun r hr => (h.self_pins hr).1) (fun r hr => (h.self_pins hr).2)
    rw [show w+w - disp ∅ {w} = triple w by simp [disp,triple]] at f
    exact f
  · intro r hr
    obtain ⟨p,q⟩ := h.self_pins hr
    simpa using (m.trim_rule hr p q).1

theorem self_basic [NeZero M] (h : Active A w) : density A (L A w) ≤ 1/4 := by
  linarith [h.self_count,h.self_gain.basic h.board]

theorem self_absent [NeZero M] (h : Active A w) (miss : triple w ∉ A) :
    density A (L A w) ≤ 9/64 := by
  linarith [h.self_count,h.self_gain.absent h.board miss]

end Active

def tail (v z : ZMod M) := v+z+z

namespace Pair

theorem tail_ne (h : Pair A v z) : tail v z ≠ z := by
  intro e
  apply h.sum_ne
  unfold tail at e
  linear_combination e

theorem self_pins (h : Pair A v z) (present : tail v z ∈ A)
    (hr : r ∈ h.b.selfRows) : v ∈ pos {z} r ∧ tail v z ∈ neg {z} r := by
  have g := h.b.self_gain
  have len := g.gain r hr
  have sum := g.shift r hr
  have missp := pos_miss (mem_singleton_self z) r
  have missq := neg_miss (mem_singleton_self z) r
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub (g.pos r hr)).cons h.a.label)
    (((Supported.of_sub (g.neg r hr)).cons present).cons h.b.label)
    (by simp only [Multiset.card_cons,card_val,len])
    (by
      simp only [Multiset.sum_cons]
      unfold disp triple at sum
      unfold tail
      linear_combination sum)
    (by
      intro eq
      have mem : z ∈ v ::ₘ (pos {z} r).val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact missp ((Multiset.mem_cons.mp mem).resolve_left h.ne.symm))
  constructor
  · by_contra miss
    exact dup.1 (Multiset.nodup_cons.mpr ⟨miss,(pos {z} r).nodup⟩)
  · by_contra miss
    exact dup.2 (Multiset.nodup_cons.mpr ⟨fun e => (Multiset.mem_cons.mp e).elim
      h.tail_ne.symm missq,Multiset.nodup_cons.mpr ⟨miss,(neg {z} r).nodup⟩⟩)

theorem self_present [NeZero M] (h : Pair A v z) (present : tail v z ∈ A) :
    density A (L A z) ≤ 1/16 := by
  have f := h.b.self_gain.two_pins h.a.board (fun _ hr => h.self_pins present hr)
  linarith [h.b.self_count]

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains/Cross.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A P Q : Finset (ZMod M)} {v z : ZMod M}
  {X : Finset (Grid M)} {r : Rule M}

namespace Pair

theorem has_negative (h : Pair A v z) (hp : P ⊆ A) (hq : Q ⊆ A)
    (len : P.card = Q.card) (sum : disp P Q = v+z) : v ∈ Q ∨ z ∈ Q := by
  by_contra! e
  have dup := distinct_repeat h.a.board.valid
    (((Supported.of_sub hp).cons h.a.zero).cons h.a.zero)
    (((Supported.of_sub hq).cons h.b.label).cons h.a.label)
    (by simp only [Multiset.card_cons,card_val,len])
    (by simp only [Multiset.sum_cons]; unfold disp at sum; linear_combination sum)
    (by
      intro eq
      have nd : (v ::ₘ z ::ₘ Q.val).Nodup := Multiset.nodup_cons.mpr
        ⟨fun f => (Multiset.mem_cons.mp f).elim h.ne e.1,
          Multiset.nodup_cons.mpr ⟨e.2,Q.nodup⟩⟩
      rw [← eq,Multiset.nodup_cons] at nd
      exact nd.1 (Multiset.mem_cons_self ..))
  exact dup.2 (Multiset.nodup_cons.mpr
    ⟨fun f => (Multiset.mem_cons.mp f).elim h.ne e.1,Multiset.nodup_cons.mpr ⟨e.2,Q.nodup⟩⟩)

theorem stops (h : Pair A v z) (hp : P ⊆ A) (hq : Q ⊆ A)
    (len : P.card = Q.card) (sum : disp P Q = v+z)
    (pv : v ∉ P) (pz : z ∉ P) (hit : v ∈ Q) : triple v ∉ A := by
  intro next
  have less := card_erase_add_one hit
  have sub : Q.erase v ⊆ A := (erase_subset _ _).trans hq
  have ins : v + (Q.erase v).val.sum = Q.val.sum := by
    rw [← Multiset.sum_cons,← insert_val_of_notMem (notMem_erase _ _),insert_erase hit]
  have dup := distinct_repeat h.a.board.valid
    ((Supported.of_sub hp).cons h.a.label)
    (((Supported.of_sub sub).cons next).cons h.b.label)
    (by simp only [Multiset.card_cons,card_val]; omega)
    (by
      simp only [Multiset.sum_cons]
      unfold disp at sum
      unfold triple
      linear_combination sum - ins)
    (by
      intro eq
      have mem : z ∈ v ::ₘ P.val := by rw [eq]; exact Multiset.mem_cons_self ..
      exact pz ((Multiset.mem_cons.mp mem).resolve_left h.ne.symm))
  exact dup.1 (Multiset.nodup_cons.mpr ⟨pv,P.nodup⟩)

theorem cross_frozen (h : Pair A v z) (sub : X ⊆ K A v z) :
    (reverse h.a h.b sub).Frozen {v,z} := by
  intro i hi j hj u hu
  rcases mem_insert.mp hu with rfl | e
  · exact Or.inl (iff_of_false (read_miss (mem_inter.mp (sub hi)).1)
      (read_miss (mem_inter.mp (sub hj)).1))
  · rw [mem_singleton.mp e]
    exact Or.inr (iff_of_true (dual_hit (mem_inter.mp (sub hi)).2 h.b)
      (dual_hit (mem_inter.mp (sub hj)).2 h.b))

theorem cross_avoid (h : Pair A v z) (sub : X ⊆ K A v z)
    (hr : r ∈ (reverse h.a h.b sub).rows) : v ∉ r.1 ∧ z ∉ r.1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨s,t⟩ := mem_inter.mp (sub hi)
  exact ⟨fun e => read_miss s (mem_sdiff.mp e).1,fun e => (mem_sdiff.mp e).2 (dual_hit t h.b)⟩

theorem cross_cases (h : Pair A v z) (sub : X ⊆ K A v z)
    (hr : r ∈ (reverse h.a h.b sub).rows) :
    ((pos {v,z} r).card = (neg {v,z} r).card+1 ∧
      disp (pos {v,z} r) (neg {v,z} r) = tail v z ∧ triple z ∉ A) ∨
    ((pos {v,z} r).card = (neg {v,z} r).card+1 ∧
      disp (pos {v,z} r) (neg {v,z} r) = tail z v ∧ triple v ∉ A) ∨
    ((pos {v,z} r).card = (neg {v,z} r).card+2 ∧ triple v ∉ A ∧ triple z ∉ A) := by
  let m := reverse h.a h.b sub
  have p := m.fixed.pos _ hr
  have q := m.fixed.neg _ hr
  have l := m.balanced r hr
  have s := m.fixed.shift _ hr
  obtain ⟨pv,pz⟩ := h.cross_avoid sub hr
  have a := h.stops p q l s pv pz
  have b := h.swap.stops p q l (s.trans (add_comm _ _)) pz pv
  have hp : r.1 ∩ {v,z} = ∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_left.mpr fun _ e f => (mem_insert.mp f).elim (fun k => pv (k ▸ e))
      (fun k => pz ((mem_singleton.mp k) ▸ e))
  by_cases u : v ∈ r.2
  · by_cases w : z ∈ r.2
    · have hq : r.2 ∩ {v,z} = {v,z} :=
        inter_eq_right.mpr (insert_subset u (singleton_subset_iff.mpr w))
      have c := (m.trim_rule hr hp hq).1
      rw [card_empty,add_zero,card_pair h.ne] at c
      exact Or.inr (Or.inr ⟨c,a u,b w⟩)
    · have hq : r.2 ∩ {v,z} = {v} := by
        ext x
        rw [mem_inter,mem_insert,mem_singleton,mem_singleton]
        constructor
        · rintro ⟨e,k | rfl⟩
          · exact k
          · exact (w e).elim
        · rintro rfl
          exact ⟨u,Or.inl rfl⟩
      obtain ⟨c,d⟩ := m.trim_rule hr hp hq
      rw [card_empty,add_zero,card_singleton] at c
      refine Or.inr (Or.inl ⟨c,?_,a u⟩)
      rw [d]; simp [disp,tail]; abel
  · have w := (h.has_negative p q l s).resolve_left u
    have hq : r.2 ∩ {v,z} = {z} := by
      ext x
      rw [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨e,rfl | k⟩
        · exact (u e).elim
        · exact k
      · rintro rfl
        exact ⟨w,Or.inr rfl⟩
    obtain ⟨c,d⟩ := m.trim_rule hr hp hq
    rw [card_empty,add_zero,card_singleton] at c
    refine Or.inl ⟨c,?_,b w⟩
    rw [d]; simp [disp,tail]

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains/CrossBounds.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {v z : ZMod M}
  {X : Finset (Grid M)} {r : Rule M}

namespace Pair

def crossRows (h : Pair A v z) := (reverse h.a h.b (Subset.refl (K A v z))).rows

theorem cross_count (h : Pair A v z) : 4 * density A (K A v z) ≤ massSum {v,z} h.crossRows := by
  have sub := Subset.refl (K A v z)
  have c := (reverse h.a h.b sub).count h.both (h.cross_frozen sub)
  rw [card_pair h.ne,show (2:ℚ)^2 = 4 by norm_num] at c
  exact c

theorem cross_rows (h : Pair A v z) : Rows A h.crossRows (pos {v,z}) (neg {v,z}) :=
  (reverse h.a h.b (Subset.refl (K A v z))).residual_rows h.a.board
    (h.cross_frozen (Subset.refl _))

theorem cross_cross (h : Pair A v z) : Crossing h.crossRows (pos {v,z}) (neg {v,z}) :=
  (reverse h.a h.b (Subset.refl (K A v z))).residual_cross h.a.board
    (h.cross_frozen (Subset.refl _))

theorem cross_big (h : Pair A v z) (sub : X ⊆ K A v z) (hr : r ∈ (reverse h.a h.b sub).rows) :
    1 ≤ (pos {v,z} r).card := by
  rcases h.cross_cases sub hr with ⟨len,_⟩ | ⟨len,_⟩ | ⟨len,_⟩ <;> omega

theorem cross_basic [NeZero M] (h : Pair A v z) : density A (K A v z) ≤ 1/8 := by
  have f : massSum {v,z} h.crossRows ≤ 1/2 :=
    h.cross_cross.support_one h.cross_rows.disj (fun _ hr =>
      (h.cross_big (Subset.refl _) hr).trans (Nat.le_add_right ..))
  linarith [h.cross_count]

theorem cross_extra [NeZero M] (h : Pair A v z) (next : triple v ∈ A)
    (diff : triple v ≠ z) : density A (K A v z \ Hstar A v) ≤ 1/16 := by
  have sub : K A v z \ Hstar A v ⊆ K A v z := sdiff_subset
  have c := (reverse h.a h.b sub).half_extra h.a.board h.both (h.cross_frozen sub) next
    (by simp [diff,h.a.triple_ne])
    (fun _ hx => next_miss h.a (mem_inter.mp (sub hx)).1 (mem_sdiff.mp hx).2)
    (fun _ hr => h.cross_big sub hr)
  rw [card_pair h.ne] at c
  linarith

theorem cross_zero (h : Pair A v z) (next : triple v ∈ A) (other : triple z ∈ A) :
    density A (K A v z) = 0 := by
  have empty : K A v z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have sub := Subset.refl (K A v z)
    have hr := (reverse h.a h.b sub).signs_mem hx
    rcases h.cross_cases sub hr with ⟨_,_,a⟩ | ⟨_,_,b⟩ | ⟨_,b,_⟩
    · exact a other
    · exact b next
    · exact b next
  simp [empty,density]

theorem cross_mixed (h : Pair A v z) (miss : tail v z ∉ A) (other : tail z v ∉ A) :
    Mixed A h.crossRows (pos {v,z}) (neg {v,z}) (tail v z) (tail z v) := by
  refine ⟨h.cross_rows,h.cross_cross,?_,?_⟩
  · intro r hr
    rcases h.cross_cases (Subset.refl _) hr with ⟨c,d,_⟩ | ⟨c,d,_⟩ | ⟨c,_⟩
    · exact Or.inl ⟨c,gain_negative (h.cross_rows.pos r hr) d miss c⟩
    · exact Or.inl ⟨c,gain_negative (h.cross_rows.pos r hr) d other c⟩
    · exact Or.inr c
  · intro r hr sm
    rcases h.cross_cases (Subset.refl _) hr with ⟨_,d,_⟩ | ⟨_,d,_⟩ | ⟨c,_⟩
    · exact Or.inl d
    · exact Or.inr d
    · unfold Small at sm; omega

theorem cross_absent [NeZero M] (h : Pair A v z) (miss : tail v z ∉ A)
    (other : tail z v ∉ A) : density A (K A v z) ≤ 5/64 := by
  have f : massSum {v,z} h.crossRows ≤ 5/16 := (h.cross_mixed miss other).bound h.a.board
  linarith [h.cross_count]

theorem cross_gain (h : Pair A v z) (next : triple v ∈ A) :
    Gain A {v,z} h.crossRows (tail v z) := by
  have f (r) (hr : r ∈ h.crossRows) :
      (pos {v,z} r).card = (neg {v,z} r).card+1 ∧
        disp (pos {v,z} r) (neg {v,z} r) = tail v z := by
    rcases h.cross_cases (Subset.refl _) hr with ⟨c,d,_⟩ | ⟨_,_,b⟩ | ⟨_,b,_⟩
    · exact ⟨c,d⟩
    · exact (b next).elim
    · exact (b next).elim
  exact ⟨⟨h.cross_rows,fun r hr => (f r hr).2⟩,fun r hr => (f r hr).1⟩

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains/Merge.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A B C P Q : Finset (ZMod M)} {v z w : ZMod M}
  {R S : Finset (Rule M)} {r : Rule M}

theorem duplicate_overlap (miss : v ∉ P) (absent : v ∉ Q)
    (dup : ¬ (v ::ₘ (P.val + Q.val)).Nodup) : ∃ x ∈ P, x ∈ Q := by
  apply not_disjoint_iff.mp
  intro disj
  exact dup (Multiset.nodup_cons.mpr
    ⟨fun e => (Multiset.mem_add.mp e).elim miss absent,
      Multiset.nodup_add.mpr ⟨P.nodup,Q.nodup,disjoint_val.mpr disj⟩⟩)

namespace Gain

theorem mono (g : Gain A B R w) (sub : S ⊆ R) : Gain A B S w :=
  ⟨g.toFixed.mono sub,fun _ hr => g.gain _ (sub hr)⟩

theorem combine [NeZero M] (a : Gain A B R v) (b : Gain A C S z) (board : Board A)
    (ma : v ∉ A) (mb : z ∉ A)
    (both : ∀ i ∈ R, ∀ j ∈ S, (∃ x ∈ pos B i, x ∈ neg C j) ∧ (∃ x ∈ pos C j, x ∈ neg B i)) :
    massSum B R + massSum C S ≤ 5/16 := by
  let U := R.disjSum S
  let P := Sum.elim (pos B) (pos C)
  let Q := Sum.elim (neg B) (neg C)
  have f : Crossing U P Q := by
    intro i h₁ j h₂ ne
    rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases mem_disjSum.mp h₂ with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact a.cross board i hi j hj (fun e => ne (by rw [e]))
    · exact (both i hi j hj).1
    · exact (both j hj i hi).2
    · exact b.cross board i hi j hj (fun e => ne (by rw [e]))
  have d : ∀ i ∈ U, Disjoint (P i) (Q i) := by
    intro i h₁
    rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact a.disj i hi
    · exact b.disj i hi
  have g : Mixed A U P Q v z := by
    refine ⟨⟨?_,?_,d,?_⟩,f,?_,?_⟩
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact a.pos i hi
      · exact b.pos i hi
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact a.neg i hi
      · exact b.neg i hi
    · intro i hi j hj e _
      by_contra ne
      obtain ⟨x,p,q⟩ := f i hi j hj ne
      exact disjoint_left.mp (d j hj) (e ▸ p) q
    · intro i h₁
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact Or.inl ⟨a.gain i hi,a.nonsing ma i hi⟩
      · exact Or.inl ⟨b.gain i hi,b.nonsing mb i hi⟩
    · intro i h₁ _
      rcases mem_disjSum.mp h₁ with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact Or.inl (a.shift i hi)
      · exact Or.inr (b.shift i hi)
  have bound := g.bound board
  rw [total,show U = R.disjSum S from rfl,sum_disjSum] at bound
  exact bound

theorem pinned [NeZero M] (g : Gain A B R w) (board : Board A) (ne : w ≠ v)
    (pin : ∀ r ∈ R, v ∈ pos B r) : massSum B R ≤ 1/6 := by
  have hp : ∀ r ∈ R, ({v} : Finset _) ⊆ pos B r :=
    fun r hr => singleton_subset_iff.mpr (pin r hr)
  have hq : ∀ r ∈ R, (∅ : Finset _) ⊆ neg B r := fun _ _ => empty_subset _
  have f := g.toFixed.strip hp hq
  have bal : ∀ r ∈ R, (pos B r \ {v}).card = (neg B r \ ∅).card := by
    intro i hi
    have cp := card_sdiff_add_card_eq_card (hp i hi)
    rw [card_singleton,g.gain i hi] at cp
    rw [sdiff_empty]
    exact Nat.add_right_cancel cp
  have neq : w - disp {v} ∅ ≠ 0 := by simpa [disp,sub_eq_zero] using ne
  have bound := f.balanced_strict board bal neq
  rw [massSum,total,sum_mass_strip hp hq,card_singleton,card_empty,
    show mass 1 0 = 1/2 by norm_num [mass]]
  linarith

end Gain

namespace Pair

theorem crossed (h : Pair A v z) (next : triple v ∈ A)
    (i) (hi : i ∈ h.crossRows) (j) (hj : j ∈ h.b.selfRows) (no : v ∉ pos {z} j) :
    (∃ x ∈ pos {v,z} i, x ∈ neg {z} j) ∧ (∃ x ∈ pos {z} j, x ∈ neg {v,z} i) := by
  have a := h.cross_gain next
  have b := h.b.self_gain
  have pa := a.pos i hi
  have qa := a.neg i hi
  have pb := b.pos j hj
  have qb := b.neg j hj
  have ga := a.gain i hi
  have gb := b.gain j hj
  have sa := a.shift i hi
  have sb := b.shift j hj
  have zpair : z ∈ ({v,z} : Finset _) := by simp
  have vpair : v ∈ ({v,z} : Finset _) := by simp
  have zs := mem_singleton_self z
  have dup := distinct_repeat h.a.board.valid
    (((Supported.of_sub pa).add (Supported.of_sub qb)).cons h.b.label)
    (((Supported.of_sub pb).add (Supported.of_sub qa)).cons h.a.label)
    (by simp only [Multiset.card_cons,Multiset.card_add,card_val]; omega)
    (by
      simp only [Multiset.sum_cons,Multiset.sum_add]
      unfold disp tail at sa
      unfold disp triple at sb
      linear_combination sa - sb)
    (by
      intro e
      have mem : z ∈ v ::ₘ ((pos {z} j).val + (neg {v,z} i).val) :=
        e ▸ Multiset.mem_cons_self _ _
      have mm := (Multiset.mem_cons.mp mem).resolve_left h.ne.symm
      exact (Multiset.mem_add.mp mm).elim (pos_miss zs j) (neg_miss zpair i))
  exact ⟨duplicate_overlap (pos_miss zpair i) (neg_miss zs j) dup.1,
    duplicate_overlap no (neg_miss vpair i) dup.2⟩

theorem joint_bound [NeZero M] (h : Pair A v z) (next : triple v ∈ A)
    (stop : triple z ∉ A) (miss : tail v z ∉ A) :
    2 * density A (K A v z) + density A (L A z) ≤ 23/96 := by
  let P := fun i : Rule M => v ∈ pos {z} i
  let R := h.b.selfRows.filter P
  let S := h.b.selfRows.filter fun i => ¬P i
  have split : massSum {z} R + massSum {z} S = massSum {z} h.b.selfRows :=
    sum_filter_add_sum_filter_not h.b.selfRows P _
  have ne : triple z ≠ v := fun e => stop (e ▸ h.a.label)
  have left := (h.b.self_gain.mono (show R ⊆ h.b.selfRows from filter_subset ..)).pinned
    h.a.board ne (fun _ hi => (mem_filter.mp hi).2)
  have right := (h.cross_gain next).combine
    (h.b.self_gain.mono (show S ⊆ h.b.selfRows from filter_subset ..)) h.a.board miss stop
    (fun i hi j hj => h.crossed next i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  linarith [h.cross_count,h.b.self_count]

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains/Packing.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {v z : ZMod M}

section
variable {ι : Type*} [DecidableEq ι] {X Y : Finset ι}

omit [DecidableEq ι] in
theorem density_mono (A : Finset (ZMod M)) (h : X ⊆ Y) : density A X ≤ density A Y := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem density_union (A : Finset (ZMod M)) (X Y : Finset ι) :
    density A (X ∪ Y) + density A (X ∩ Y) = density A X + density A Y := by
  unfold density
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,card_union_add_card_inter]

theorem density_subadd (A : Finset (ZMod M)) (X Y : Finset ι) :
    density A (X ∪ Y) ≤ density A X + density A Y := by
  unfold density
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le X Y) (by positivity)

theorem density_cover (A : Finset (ZMod M)) {V W X Y Z : Finset ι} (h : V ⊆ (W ∪ X) ∪ (Y ∪ Z)) :
    density A V ≤ density A W + density A X + (density A Y + density A Z) :=
  (density_mono A h).trans ((density_subadd A _ _).trans
    (add_le_add (density_subadd A _ _) (density_subadd A _ _)))
end

def bothSides (A : Finset (ZMod M)) (v : ZMod M) := H A v ∪ Hstar A v

theorem sides_mass (A : Finset (ZMod M)) (v : ZMod M) :
    density A (bothSides A v) + density A (L A v) = 2 * density A (H A v) := by
  have eq := density_union A (H A v) (Hstar A v)
  rw [show density A (Hstar A v) = density A (H A v) from density_reflSet A _] at eq
  rw [two_mul]
  exact eq

theorem sides_sub [NeZero M] (a : Active A v) : bothSides A v ⊆ exterior A :=
  union_subset a.exterior_H a.exterior_Hstar

def Covers (A : Finset (ZMod M)) (v z : ZMod M) (X Y : Finset (Grid M)) : Prop :=
  bothSides A v ∩ bothSides A z ⊆ (X ∪ Y) ∪ (reflSet A X ∪ reflSet A Y)

theorem cover_all (A : Finset (ZMod M)) (v z : ZMod M) : Covers A v z (J A v z) (K A v z) := by
  intro x
  simp only [bothSides,mem_inter,mem_union,mem_Hstar,J,K,mem_reflSet,reflect_reflect]
  tauto

theorem cover_direct (A : Finset (ZMod M)) (v z : ZMod M) :
    Covers A v z (J A v z \ Hstar A v) (K A v z) := by
  intro x
  simp only [bothSides,mem_inter,mem_union,mem_Hstar,J,K,mem_sdiff,mem_reflSet,reflect_reflect]
  tauto

theorem cover_cross (A : Finset (ZMod M)) (v z : ZMod M) :
    Covers A v z (J A v z) (K A v z \ Hstar A v) := by
  intro x
  simp only [bothSides,mem_inter,mem_union,mem_Hstar,J,K,mem_sdiff,mem_reflSet,reflect_reflect]
  tauto

namespace Pair

variable [NeZero M]

theorem packing (h : Pair A v z) (short : M < 2^A.card)
    (large : 13/8 ≤ 2*(density A (H A v) + density A (H A z)))
    {X Y : Finset (Grid M)} (cover : Covers A v z X Y) :
    13/8 < 1 + 2*density A X + density A (L A v) + density A (L A z) + 2*density A Y := by
  have ext := (density_mono A (union_subset (sides_sub h.a) (sides_sub h.b))).trans_lt
    (exterior_small h.a.board.valid h.a.zero short)
  have pay := density_cover A cover
  rw [density_reflSet,density_reflSet] at pay
  linarith [density_union A (bothSides A v) (bothSides A z),sides_mass A v,sides_mass A z]

theorem neither (h : Pair A v z) (short : M < 2^A.card)
    (large : 13/8 ≤ 2*(density A (H A v) + density A (H A z)))
    (vno : triple v ∉ A) (zno : triple z ∉ A) : False := by
  have est := h.packing short large (cover_all A v z)
  have left := h.a.self_absent vno
  have right := h.b.self_absent zno
  have direct := h.direct_bound
  by_cases a : tail v z ∈ A
  · linarith [h.self_present a,h.cross_basic]
  by_cases b : tail z v ∈ A
  · linarith [h.swap.self_present b,h.cross_basic]
  linarith [h.cross_absent a b]

theorem one (h : Pair A v z) (short : M < 2^A.card)
    (large : 13/8 ≤ 2*(density A (H A v) + density A (H A z)))
    (next : triple v ∈ A) (stop : triple z ∉ A) : False := by
  have left := h.a.self_basic
  by_cases a : tail v z ∈ A
  · have right := h.self_present a
    by_cases e : triple v = z
    · have est := h.packing short large (cover_direct A v z)
      linarith [h.direct_zero e,h.cross_basic]
    · have est := h.packing short large (cover_cross A v z)
      linarith [h.direct_bound,h.cross_extra next e]
  have est := h.packing short large (cover_direct A v z)
  linarith [h.direct_extra next,h.joint_bound next stop a]

theorem impossible (h : Pair A v z) (short : M < 2^A.card)
    (big : 4 ≤ (domain A (-v)).card) : False := by
  have large : 13/8 ≤ 2*(density A (H A v) + density A (H A z)) := by
    linarith [h.a.four big,h.b.three]
  by_cases a : triple v ∈ A <;> by_cases b : triple z ∈ A
  · have est := h.packing short large (cover_direct A v z)
    linarith [h.direct_extra a,h.cross_zero a b,h.a.self_basic,h.b.self_basic]
  · exact h.one short large a b
  · exact h.swap.one short (by rw [add_comm]; exact large) b a
  · exact h.neither short large a b

end Pair
end
end FormalDomains
end

-- Adapted from FormalDomains/Domains.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d b : ZMod M}

theorem four_impossible {p q r s : ZMod M}
    (a : Active A p) (e : Active A q) (f : Active A r) (g : Active A s)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s)
    (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (short : M < 2^A.card) : False := by
  have ab := (show Pair A p q from ⟨a,e,pq⟩).direct_bound
  have ac := (show Pair A p r from ⟨a,f,pr⟩).direct_bound
  have ad := (show Pair A p s from ⟨a,g,ps⟩).direct_bound
  have bc := (show Pair A q r from ⟨e,f,qr⟩).direct_bound
  have bd := (show Pair A q s from ⟨e,g,qs⟩).direct_bound
  have cd := (show Pair A r s from ⟨f,g,rs⟩).direct_bound
  have cap := (density_mono A (union_subset (union_subset a.exterior_H e.exterior_H)
    (union_subset f.exterior_H g.exterior_H))).trans_lt (exterior_small a.board.valid a.zero short)
  have pay : (H A p ∪ H A q) ∩ (H A r ∪ H A s) ⊆
      (J A p r ∪ J A p s) ∪ (J A q r ∪ J A q s) := by
    rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left]
    exact Subset.refl _
  have estimate := density_cover A pay
  unfold J at *
  linarith [density_union A (H A p) (H A q),density_union A (H A r) (H A s),
    density_union A (H A p ∪ H A q) (H A r ∪ H A s),a.three,e.three,f.three,g.three]

omit [NeZero M] in
theorem shifted_active (board : Board A) (mem : b ∈ domain A c) (big : 3 ≤ (domain A c).card) :
    Active (shift A b) (b-c) := by
  refine ⟨shift_board board _,?_,?_⟩
  · rw [neg_sub,shift_domain,mem_shift,zero_add]; exact mem
  · rw [neg_sub,shift_domain,shift_size]; exact big

theorem incidence_three (board : Board A) (short : M < 2^A.card) (b : ZMod M) :
    (univ.filter (fun c => b ∈ domain A c ∧ 3 ≤ (domain A c).card)).card ≤ 3 := by
  by_contra! h
  obtain ⟨p,q,r,s,hp,hq,hr,hs,pq,pr,ps,qr,qs,rs⟩ := three_lt_card_iff.mp h
  have a := shifted_active board (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  have e := shifted_active board (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2
  have f := shifted_active board (mem_filter.mp hr).2.1 (mem_filter.mp hr).2.2
  have g := shifted_active board (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2
  exact four_impossible a e f g (mt sub_right_inj.mp pq) (mt sub_right_inj.mp pr)
    (mt sub_right_inj.mp ps) (mt sub_right_inj.mp qr) (mt sub_right_inj.mp qs)
    (mt sub_right_inj.mp rs) (by rwa [shift_size])

theorem disjoint_domains (board : Board A) (short : M < 2^A.card)
    (hne : c ≠ d) (hc : 4 ≤ (domain A c).card) (hd : 3 ≤ (domain A d).card) :
    Disjoint (domain A c) (domain A d) := by
  apply disjoint_left.mpr
  intro b bc bd
  have a := shifted_active board bc ((by decide : 3 ≤ 4).trans hc)
  have e := shifted_active board bd hd
  have h : Pair (shift A b) (b-c) (b-d) := ⟨a,e,mt sub_right_inj.mp hne⟩
  exact h.impossible (by rwa [shift_size]) (by rwa [neg_sub,shift_domain,shift_size])

end

end FormalDomains
end

-- Adapted from FormalDomains/Retained.lean
section
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {s x y z : ZMod M} {l m n e : ℕ}

def tag (s x : ZMod M) (l : ℕ) : Grid M := (x-(l/2) • s,l)

def need (n l : ℕ) := (n/2 + 1 - l)/2

def Spend (A : Finset (ZMod M)) (s x : ZMod M) (l e : ℕ) : Prop :=
  ∀ q ≤ need A.card l, ∃ w, Supported A w ∧ w.sum = x + q • s ∧
    w.card = l + 2*q ∧ (0 < e + q → ¬ w.Nodup)

structure Retained (A : Finset (ZMod M)) (s x : ZMod M) (l e : ℕ) : Prop where
  small : e ≤ 1
  first : Spend A s x l e
  partner : ∃ y m, x + y = A.val.sum + e • s ∧ l + m = A.card + 2*e ∧ Spend A s y m e

theorem Spend.initial (a : Spend A s x l e) :
    ∃ w, Supported A w ∧ w.sum = x ∧ w.card = l ∧ (0 < e → ¬w.Nodup) := by
  simpa using a 0 (Nat.zero_le _)

theorem matched (a : Spend A s x l e) (b : Spend A s y m e)
    (sum : x+y = A.val.sum + e • s) (len : l+m = A.card + 2*e) (small : e ≤ 1) :
    Retained A s x l e ∧ Retained A s y m e :=
  ⟨⟨small,a,y,m,sum,len,b⟩,⟨small,b,x,l,(add_comm _ _).trans sum,(add_comm _ _).trans len,a⟩⟩

theorem tag_diff (h : tag s x l = tag s z n) (less : n < l) :
    ∃ q > 0, l = n + 2*q ∧ x = z + q • s := by
  have par := (ZMod.natCast_eq_natCast_iff' l n 2).mp (congrArg Prod.snd h)
  let q := l/2-n/2
  have eq : l/2 = n/2 + q := by unfold q; omega
  have e : x - (l/2) • s = z - (n/2) • s := congrArg Prod.fst h
  rw [eq,add_smul] at e
  exact ⟨q,by omega,by omega,by linear_combination e⟩

theorem enough {q N : ℕ} (tot : n+2*q+m = N+2*e) (qpos : 0 < q) (small : e ≤ 1) :
    ∃ i ≤ need N n, ∃ j ≤ need N m, i+j+e = q := by
  refine ⟨min (q-e) (need N n),min_le_right _ _,q-e-min (q-e) (need N n),?_,?_⟩ <;>
    unfold need <;> omega

theorem Retained.shorter (a : Retained A s x l e) (valid : Valid A)
    {f : ℕ} (b : Spend A s z n f) (eq : tag s x l = tag s z n) : l ≤ n := by
  by_contra! less
  obtain ⟨q,hq,len,sum⟩ := tag_diff eq less
  obtain ⟨y,m,sy,ly,by'⟩ := a.partner
  rw [len] at ly
  obtain ⟨i,hi,j,hj,cost⟩ := enough ly hq a.small
  obtain ⟨u,hu,su,cu,du⟩ := b i hi
  obtain ⟨w,hw,sw,cw,dw⟩ := by' j hj
  have count : (u+w).card = A.val.card := by
    rw [Multiset.card_add,cu,cw,card_val]; omega
  have ev : (u+w).sum = A.val.sum := by
    rw [Multiset.sum_add,su,sw]
    rw [sum,← cost,add_smul,add_smul] at sy
    linear_combination sy
  have word := subword_eq_of_valid valid le_rfl (hu.add hw) count ev
  have nd := A.nodup
  rw [← word,Multiset.nodup_add] at nd
  by_cases positive : 0 < i
  · exact du (by omega) nd.1
  · exact dw (by omega) nd.2.1

theorem Retained.unique {f : ℕ} (a : Retained A s x l e) (b : Retained A s z n f)
    (valid : Valid A) (eq : tag s x l = tag s z n) : l = n ∧ x = z := by
  have len := le_antisymm (a.shorter valid b.first eq) (b.shorter valid a.first eq.symm)
  subst n
  exact ⟨rfl,sub_left_inj.mp (congrArg Prod.fst eq : x - (l/2) • s = z - (l/2) • s)⟩

end
end FormalDomains.Joint
end

-- Adapted from FormalDomains/Payment.lean
section
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D X Y U V : Finset (ZMod M)} {c d y : ZMod M}
  {p q r s : ℕ}

theorem allocate {α : Type*} [DecidableEq α] {F G : Finset α}
    (fp : p ≤ F.card) (gq : q ≤ G.card) (tot : p+q ≤ (F ∪ G).card) :
    ∃ X ⊆ F, ∃ Y ⊆ G, X.card = p ∧ Y.card = q ∧ Disjoint X Y := by
  by_cases le : p ≤ (F \ G).card
  · obtain ⟨X,hx,cx⟩ := exists_subset_card_eq le
    obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq gq
    exact ⟨X,hx.trans sdiff_subset,Y,hy,cx,cy,sdiff_disjoint.mono hx hy⟩
  obtain ⟨X,hf,hx,cx⟩ := exists_subsuperset_card_eq sdiff_subset (le_of_not_ge le) fp
  have eq : X ∪ G = F ∪ G := by
    apply Subset.antisymm (union_subset_union hx (Subset.refl _))
    rw [← sdiff_union_self_eq_union (s:=F) (t:=G)]
    exact union_subset_union hf (Subset.refl _)
  have f := card_union_of_disjoint (disjoint_sdiff (s:=X) (t:=G))
  rw [union_sdiff_self_eq_union,eq,cx] at f
  obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq (show q ≤ (G\X).card by omega)
  exact ⟨X,hx,Y,hy.trans sdiff_subset,cx,cy,disjoint_sdiff.mono_right hy⟩

def Pay (A : Finset (ZMod M)) (c d : ZMod M) (D : Finset (ZMod M)) (p q : ℕ) : Prop :=
  ∃ w, Supported A w ∧ w.sum = D.val.sum + p • c + q • d ∧
    w.card = D.card + p + q ∧ (0 < p+q → ¬w.Nodup)

namespace Pay

theorem none (sub : D ⊆ A) (c d : ZMod M) : Pay A c d D 0 0 :=
  ⟨D.val,Supported.of_sub sub,by simp,by simp,by simp⟩

theorem add (a : Pay A c d X p q) (b : Pay A c d Y r s) (disj : Disjoint X Y) :
    Pay A c d (X ∪ Y) (p+r) (q+s) := by
  obtain ⟨u,hu,su,cu,du⟩ := a
  obtain ⟨w,hw,sw,cw,dw⟩ := b
  refine ⟨u+w,hu.add hw,?_,?_,?_⟩
  · rw [Multiset.sum_add,su,sw,val_sum_id,val_sum_id,val_sum_id,sum_union disj,add_smul,add_smul]
    abel
  · rw [Multiset.card_add,cu,cw,card_union_of_disjoint disj]; omega
  · intro h nd
    obtain ⟨nu,nw,_⟩ := Multiset.nodup_add.mp nd
    by_cases left : 0 < p+q
    · exact du left nu
    · exact dw (by omega) nw

theorem more (h : Pay A c d X p q) (sub : X ⊆ D) (safe : D ⊆ A) :
    Pay A c d D p q := by
  have aug := (none (sdiff_subset.trans safe : D \ X ⊆ A) c d).add h sdiff_disjoint
  rwa [zero_add,zero_add,sdiff_union_of_subset sub] at aug

theorem first (d : ZMod M) (sub : X ⊆ outputs A c) : Pay A c d X X.card 0 := by
  obtain ⟨w,hw,cw,sw,dw⟩ := cap_outputs sub X.card le_rfl
  exact ⟨w,hw,by simpa using sw,by simpa using cw,by simpa using dw⟩

theorem second (c : ZMod M) (sub : Y ⊆ outputs A d) : Pay A c d Y 0 Y.card := by
  obtain ⟨w,hw,cw,sw,dw⟩ := cap_outputs sub Y.card le_rfl
  exact ⟨w,hw,by simpa using sw,by simpa using cw,by simpa using dw⟩

theorem single_pair (link : domain A d ⊆ outputs A c) (hy : y ∈ outputs A d) :
    Pay A c d {y} 1 1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,eq⟩ := mem_image.mp (link hx)
  have ax := (mem_domain.mp ha).1
  have bx := (mem_domain.mp hx).1
  have mem : Supported A (a ::ₘ a ::ₘ x ::ₘ 0) := by
    apply Supported.cons ax
    apply Supported.cons ax
    exact Supported.cons bx (by intro u hu; simp at hu)
  refine ⟨_,mem,?_,by simp,by simp⟩
  simp only [Multiset.sum_cons,Multiset.sum_zero,one_smul,singleton_val,Multiset.sum_singleton]
  unfold step at eq ⊢
  linear_combination eq

theorem full_pair (link : domain A d ⊆ outputs A c) (sub : Y ⊆ outputs A d) :
    Pay A c d Y Y.card Y.card := by
  induction Y using Finset.induction_on with
  | empty => exact none (empty_subset _) c d
  | @insert y Y hy ih =>
    have p := single_pair link (sub (mem_insert_self ..))
    have q := ih ((subset_insert _ _).trans sub)
    have a := p.add q (disjoint_singleton_left.mpr hy)
    simpa [card_insert_of_notMem hy,add_comm] using a

theorem part_pair (link : domain A d ⊆ outputs A c) (sub : Y ⊆ outputs A d)
    (le : p ≤ Y.card) : Pay A c d Y p Y.card := by
  obtain ⟨F,hf,cf⟩ := exists_subset_card_eq le
  have a := second c (sdiff_subset.trans sub : Y \ F ⊆ outputs A d)
  have b := full_pair link (hf.trans sub)
  have f := a.add b sdiff_disjoint
  rwa [sdiff_union_of_subset hf,zero_add,card_sdiff_add_card_eq_card hf,cf] at f

theorem disjoint (sub : D ⊆ A)
    (hp : p ≤ (D ∩ outputs A c).card)
    (hq : q ≤ (D ∩ outputs A d).card)
    (tot : p+q ≤ (D ∩ (outputs A c ∪ outputs A d)).card) :
    Pay A c d D p q := by
  rw [inter_union_distrib_left] at tot
  obtain ⟨X,hx,Y,hy,cx,cy,disj⟩ := allocate hp hq tot
  have f := (first d (hx.trans inter_subset_right)).add
    (second c (hy.trans inter_subset_right)) disj
  rw [cx,cy,zero_add,add_zero] at f
  exact f.more (union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left)) sub

theorem linked (sub : D ⊆ A) (link : domain A d ⊆ outputs A c)
    (hp : p ≤ (D ∩ outputs A c).card)
    (hq : q ≤ (D ∩ outputs A d).card)
    (tot : p+q ≤ (D ∩ (outputs A c ∪ outputs A d)).card) (le : r ≤ q) :
    Pay A c d D (p+r) q := by
  rw [inter_union_distrib_left] at tot
  obtain ⟨X,hx,Y,hy,cx,cy,disj⟩ := allocate hp hq tot
  have f := (first d (hx.trans inter_subset_right)).add
    (part_pair link (hy.trans inter_subset_right) (show r ≤ Y.card by omega)) disj
  rw [cx,cy,zero_add] at f
  exact f.more (union_subset (hx.trans inter_subset_left) (hy.trans inter_subset_left)) sub

end Pay
end
end FormalDomains.Joint
end

-- Adapted from FormalDomains/Qualify.lean
section
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D U V : Finset (ZMod M)} {c d : ZMod M}
  {a b n l u v w i j k : ℕ} {link : Bool}

def accept (link : Bool) (n a b l i j k : ℕ) : Bool :=
  let t := need n (l+a+b)
  let p := if link then a else a+t
  let q := b+t
  decide (p ≤ i ∧ q ≤ j ∧ p+q ≤ k)

def qualify (link : Bool) (n u v w a b l i j k : ℕ) : Bool :=
  accept link n a b l i j k &&
  accept link n b a (n-l) (u-i) (v-j) (w-k)

def kept (A U V : Finset (ZMod M)) (link : Bool) (a b : ℕ) :=
  A.powerset.filter fun D => qualify link A.card U.card V.card (U ∪ V).card
    a b D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card

def good (A U V : Finset (ZMod M)) (link : Bool) (a b : ℕ) (D : Finset (ZMod M)) : Prop :=
  accept link A.card a b D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card = true

theorem card_complement (sub : U ⊆ A) (D : Finset (ZMod M)) :
    ((A\D) ∩ U).card = U.card - (D ∩ U).card := by
  have eq : (A\D) ∩ U = U \ (D ∩ U) := by
    ext x
    rw [mem_inter,mem_sdiff,mem_sdiff,mem_inter]
    have := @sub x
    tauto
  rw [eq,card_sdiff_of_subset inter_subset_right]

theorem mem_kept (hu : U ⊆ A) (hv : V ⊆ A) :
    D ∈ kept A U V link a b ↔
      D ⊆ A ∧ good A U V link a b D ∧ good A U V link b a (A\D) := by
  rw [kept,mem_filter,mem_powerset,qualify,Bool.and_eq_true]
  apply and_congr_right
  intro sub
  rw [good,good,card_sdiff_of_subset sub,card_complement hu,
    card_complement hv,card_complement (union_subset hu hv)]

theorem complement_kept (hu : U ⊆ A) (hv : V ⊆ A)
    (h : D ∈ kept A U V link a b) : A\D ∈ kept A U V link b a := by
  rw [mem_kept hu hv] at h ⊢
  exact ⟨sdiff_subset,h.2.2,by rw [Finset.sdiff_sdiff_eq_self h.1]; exact h.2.1⟩

theorem kept_swap (hu : U ⊆ A) (hv : V ⊆ A) (link : Bool) (a b : ℕ) :
    (kept A U V link a b).card = (kept A U V link b a).card := by
  apply card_bij' (fun D _ => A\D) (fun D _ => A\D)
  · exact fun _ h => complement_kept hu hv h
  · exact fun _ h => complement_kept hu hv h
  · exact fun _ h => Finset.sdiff_sdiff_eq_self ((mem_kept hu hv).mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self ((mem_kept hu hv).mp h).1

def Linked (A : Finset (ZMod M)) (c d : ZMod M) (link : Bool) : Prop :=
  link = true → domain A d ⊆ outputs A c

theorem good_pay (sub : D ⊆ A) (extra : Linked A c d link)
    (h : good A (outputs A c) (outputs A d) link a b D)
    {t : ℕ} (ht : t ≤ need A.card (D.card+a+b)) : Pay A c d D (a+t) (b+t) := by
  cases link with
  | false =>
    simp only [good,accept,Bool.false_eq_true,if_false,decide_eq_true_eq] at h
    apply Pay.disjoint sub <;> omega
  | true =>
    simp only [good,accept,if_true,decide_eq_true_eq] at h
    apply Pay.linked sub (extra rfl) <;> omega

theorem good_spend (sub : D ⊆ A) (extra : Linked A c d link)
    (h : good A (outputs A c) (outputs A d) link a b D) :
    Spend A (c+d) (D.val.sum + a • c + b • d) (D.card+a+b) (a+b) := by
  intro t ht
  obtain ⟨w,hw,sw,cw,dw⟩ := good_pay sub extra h ht
  refine ⟨w,hw,?_,by omega,fun e => dw (by omega)⟩
  rw [sw,add_smul,add_smul,smul_add]
  abel

theorem retained (extra : Linked A c d link) (le : a+b ≤ 1)
    (h : D ∈ kept A (outputs A c) (outputs A d) link a b) :
    Retained A (c+d) (D.val.sum + a • c + b • d) (D.card+a+b) (a+b) := by
  obtain ⟨sub,one,two⟩ := (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp h
  have t := good_spend sdiff_subset extra two
  rw [add_comm b a] at t
  refine ⟨le,good_spend sub extra one,_,_,?_,?_,t⟩
  · have eq : (A\D).val.sum + D.val.sum = A.val.sum := congrArg Prod.fst (val_complement sub)
    rw [← eq,smul_add,add_smul,add_smul]
    abel
  · have size := card_sdiff_add_card_eq_card sub
    omega

end
end FormalDomains.Joint
end

-- Adapted from FormalDomains/Binomial.lean
section
namespace FormalDomains.Joint
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α] {F G A U V X Y Z W : Finset α}

def bySize (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range (n+1), n.choose i * f i

omit [DecidableEq α] in
theorem sum_size (F : Finset α) (f : ℕ → ℕ) :
    ∑ S ∈ F.powerset, f S.card = bySize F.card f := by
  have maps : ∀ S ∈ F.powerset, S.card ∈ range (F.card+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp h)))
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro i _
  rw [← powersetCard_eq_filter,sum_powersetCard,nsmul_eq_mul,Nat.cast_id]

theorem sum_parts (disj : Disjoint F G) (f : Finset α → ℕ) :
    ∑ D ∈ (F ∪ G).powerset, f D = ∑ P ∈ F.powerset, ∑ Q ∈ G.powerset, f (P ∪ Q) := by
  rw [← sum_product F.powerset G.powerset (fun p => f (p.1 ∪ p.2))]
  refine sum_bij' (fun D _ => (D ∩ F,D ∩ G)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro D _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro D hD
    exact (inter_union_distrib_left D F G).symm.trans (inter_eq_left.mpr (mem_powerset.mp hD))
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    have left := mem_powerset.mp a
    have right := mem_powerset.mp b
    apply Prod.ext
    · change (p.1 ∪ p.2) ∩ F = p.1
      rw [union_inter_distrib_right,inter_eq_left.mpr left,
        disjoint_iff_inter_eq_empty.mp (disj.symm.mono_left right),union_empty]
    · change (p.1 ∪ p.2) ∩ G = p.2
      rw [union_inter_distrib_right,inter_eq_left.mpr right,
        disjoint_iff_inter_eq_empty.mp (disj.mono_left left),empty_union]
  · intro D hD
    have e := (inter_union_distrib_left D F G).symm.trans (inter_eq_left.mpr (mem_powerset.mp hD))
    exact congrArg f e.symm

def cells (u v s l : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  bySize l fun w => bySize u fun x => bySize v fun y => bySize s fun z =>
    f (w+(x+(y+z))) (x+z) (y+z) (x+(y+z))

theorem cell_formula (hx : X ⊆ U\V) (hy : Y ⊆ V\U)
    (hz : Z ⊆ U ∩ V) (hw : W ⊆ A\(U ∪ V)) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    let D := W ∪ (X ∪ (Y ∪ Z))
    f D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card =
    f (W.card+(X.card+(Y.card+Z.card))) (X.card+Z.card) (Y.card+Z.card)
      (X.card+(Y.card+Z.card)) := by
  have xu : X ⊆ U := hx.trans sdiff_subset
  have yv : Y ⊆ V := hy.trans sdiff_subset
  have zu : Z ⊆ U := hz.trans inter_subset_left
  have zv : Z ⊆ V := hz.trans inter_subset_right
  have yzv := union_subset yv zv
  have xyz := union_subset_union xu yzv
  have xnv : Disjoint X V := sdiff_disjoint.mono_left hx
  have ynu : Disjoint Y U := sdiff_disjoint.mono_left hy
  have wnu : Disjoint W (U ∪ V) := sdiff_disjoint.mono_left hw
  have ueq : (W ∪ (X ∪ (Y ∪ Z))) ∩ U = X ∪ Z := by
    rw [union_inter_distrib_right,union_inter_distrib_right,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (wnu.mono_right subset_union_left),
      disjoint_iff_inter_eq_empty.mp ynu,inter_eq_left.mpr xu,inter_eq_left.mpr zu,
      empty_union,empty_union]
  have veq : (W ∪ (X ∪ (Y ∪ Z))) ∩ V = Y ∪ Z := by
    rw [union_inter_distrib_right,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (wnu.mono_right subset_union_right),
      disjoint_iff_inter_eq_empty.mp xnv,inter_eq_left.mpr yzv,empty_union,empty_union]
  have beq : (W ∪ (X ∪ (Y ∪ Z))) ∩ (U ∪ V) = X ∪ (Y ∪ Z) := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp wnu,inter_eq_left.mpr xyz,empty_union]
  dsimp only
  rw [ueq,veq,beq,card_union_of_disjoint (wnu.mono_right xyz),
    card_union_of_disjoint (xnv.mono_right yzv),card_union_of_disjoint (ynu.mono_right zu),
    card_union_of_disjoint (xnv.mono_right zv)]

theorem sum_cells (hu : U ⊆ A) (hv : V ⊆ A) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    (∑ D ∈ A.powerset, f D.card (D ∩ U).card (D ∩ V).card (D ∩ (U ∪ V)).card) =
      cells (U\V).card (V\U).card (U ∩ V).card (A\(U ∪ V)).card f := by
  have split (B C : Finset α) (sub : C ⊆ B) (g : Finset α → ℕ) :
      ∑ D ∈ B.powerset, g D = ∑ X ∈ (B\C).powerset, ∑ Y ∈ C.powerset, g (X ∪ Y) := by
    simpa only [sdiff_union_of_subset sub] using
      sum_parts (sdiff_disjoint (s:=C) (t:=B)) g
  rw [split A (U ∪ V) (union_subset hu hv),cells,← sum_size]
  apply sum_congr rfl
  intro W hw
  have uv : Disjoint (U\V) V := sdiff_disjoint
  have parts (g : Finset α → ℕ) :
      ∑ D ∈ (U ∪ V).powerset, g D = ∑ X ∈ (U\V).powerset, ∑ Z ∈ V.powerset, g (X ∪ Z) := by
    simpa only [sdiff_union_self_eq_union] using sum_parts uv g
  rw [parts,← sum_size]
  apply sum_congr rfl
  intro X hx
  have vv : V \ (U ∩ V) = V \ U := by
    rw [inter_comm,sdiff_inter_self_left]
  rw [split V (U ∩ V) inter_subset_right,vv,← sum_size]
  apply sum_congr rfl
  intro Y hy
  rw [← sum_size]
  apply sum_congr rfl
  intro Z hz
  exact cell_formula (mem_powerset.mp hx) (mem_powerset.mp hy)
    (mem_powerset.mp hz) (mem_powerset.mp hw) f

end
end FormalDomains.Joint
end

-- Adapted from FormalDomains/Bounds.lean
section
namespace FormalDomains.Joint
open Finset
noncomputable section

def Cases (n t : ℕ) : Prop :=
  (t=6 ∧ 10 ≤ n ∧ n ≤ 14) ∨ (t=5 ∧ 10 ≤ n ∧ n ≤ 12) ∨ (t=4 ∧ n=10)

def count (link : Bool) (n u v s a b : ℕ) :=
  let w := u+v-s
  cells (u-s) (v-s) s (n-w) fun l i j k =>
    if qualify link n u v w a b l i j k then 1 else 0

theorem kept_count {M : ℕ} {A U V : Finset (ZMod M)}
    (hu : U ⊆ A) (hv : V ⊆ A) (link : Bool) (a b : ℕ) :
    (kept A U V link a b).card = count link A.card U.card V.card (U ∩ V).card a b := by
  have eq := card_union_add_card_inter U V
  have cu := card_sdiff_add_card_inter U V
  have cv := card_sdiff_add_card_inter V U
  rw [inter_comm V U] at cv
  have f := sum_cells hu hv (fun l i j k =>
    if qualify link A.card U.card V.card (U ∪ V).card a b l i j k then 1 else 0)
  rw [kept,card_filter,count]
  rw [show U.card + V.card - (U ∩ V).card = (U ∪ V).card by omega,
    show U.card - (U ∩ V).card = (U\V).card by omega,
    show V.card - (U ∩ V).card = (V\U).card by omega,
    ← card_sdiff_of_subset (union_subset hu hv)]
  exact f

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem lower (n t s : ℕ) (cases : Cases n t) (ov : s ≤ 2) (space : 6+t ≤ n+s) :
    7*2^n < 3*(count (t == 4) n 6 t s 0 0 + 2*count (t == 4) n 6 t s 1 0) := by
  rcases cases with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,rfl⟩
  · interval_cases n <;> interval_cases s <;> first | omega | decide +kernel
  · interval_cases n <;> interval_cases s <;> first | omega | decide +kernel
  · interval_cases s <;> decide +kernel

theorem kept_lower {M : ℕ} {A U V : Finset (ZMod M)}
    (hu : U ⊆ A) (hv : V ⊆ A) (six : U.card = 6) (cases : Cases A.card V.card)
    (ov : (U ∩ V).card ≤ 2) :
    7*2^A.card < 3*((kept A U V (V.card == 4) 0 0).card +
      2*(kept A U V (V.card == 4) 1 0).card) := by
  have h := card_le_card (union_subset hu hv)
  have f := card_union_add_card_inter U V
  rw [kept_count hu hv,kept_count hu hv,six]
  exact lower _ _ _ cases ov (by omega)

end

end FormalDomains.Joint
end

-- Adapted from FormalDomains/Images.lean
section
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open FormalCuts
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A D E : Finset (ZMod M)} {c d s u v : ZMod M}
  {F G : Finset (Finset (ZMod M))} {e : ℕ} {x : Grid M} {link : Bool}

def mark (s u : ZMod M) (e : ℕ) (D : Finset (ZMod M)) :=
  tag s (D.val.sum+u) (D.card+e)

def layer (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) := F.image (mark s u e)

structure Sent (A : Finset (ZMod M)) (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) :
    Prop where
  sub : ∀ D ∈ F, D ⊆ A
  rep : ∀ D ∈ F, Retained A s (D.val.sum+u) (D.card+e) e

def reserve (A : Finset (ZMod M)) (c d : ZMod M) (link : Bool) (a b : ℕ) :=
  kept A (outputs A c) (outputs A d) link a b

theorem sent_base (h : Linked A c d link) :
    Sent A (c+d) 0 0 (reserve A c d link 0 0) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 0+0 ≤ 1) hd

theorem sent_first (h : Linked A c d link) :
    Sent A (c+d) c 1 (reserve A c d link 1 0) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 1+0 ≤ 1) hd

theorem sent_second (h : Linked A c d link) :
    Sent A (c+d) d 1 (reserve A c d link 0 1) := by
  constructor
  · exact fun _ hd => (mem_kept (outputs_sub _ _) (outputs_sub _ _)).mp hd |>.1
  · intro D hd
    simpa using retained h (by decide : 0+1 ≤ 1) hd

namespace Sent

theorem card (a : Sent A s u e F) (valid : Valid A) : (layer s u e F).card = F.card := by
  apply card_image_of_injOn
  intro D hd E he eq
  obtain ⟨len,sum⟩ := (a.rep D hd).unique (a.rep E he) valid eq
  have se : D.val.sum = E.val.sum := add_right_cancel sum
  have le : D.card = E.card := Nat.add_right_cancel len
  exact same_subset (unique_of_valid valid) (a.sub _ hd) (a.sub _ he) (Prod.ext se le)

theorem disjoint (a : Sent A s 0 0 F) (b : Sent A s u 1 G) (valid : Valid A) :
    Disjoint (layer s 0 0 F) (layer s u 1 G) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨E,he,e⟩ := mem_image.mp hy
  obtain ⟨len,sum⟩ := (b.rep _ he).unique (a.rep _ hd) valid e
  obtain ⟨w,hw,sw,cw,dw⟩ := (b.rep _ he).first.initial
  have word := subword_eq_of_valid valid (val_le_iff.mpr (a.sub D hd)) hw
    (by rw [cw,len,add_zero,card_val]) (by rw [sw,sum,add_zero])
  exact dw (by decide) (word.symm ▸ D.nodup)

def pick (s u : ZMod M) (e : ℕ) (F : Finset (Finset (ZMod M))) (x : Grid M) :=
  if h : x ∈ layer s u e F then (mem_image.mp h).choose else ∅

theorem pick_spec (h : x ∈ layer s u e F) :
    pick s u e F x ∈ F ∧ mark s u e (pick s u e F x) = x := by
  rw [pick,dif_pos h]
  exact (mem_image.mp h).choose_spec

theorem match_pair (a : Sent A s u 1 F) (b : Sent A s v 1 G) (valid : Valid A)
    (hx : x ∈ layer s u 1 F ∩ layer s v 1 G) :
    (pick s u 1 F x).card = (pick s v 1 G x).card ∧
    disp (pick s u 1 F x) (pick s v 1 G x) = v-u := by
  obtain ⟨hd,de⟩ := pick_spec (mem_inter.mp hx).1
  obtain ⟨he,ee⟩ := pick_spec (mem_inter.mp hx).2
  obtain ⟨len,sum⟩ := (a.rep _ hd).unique (b.rep _ he) valid (de.trans ee.symm)
  exact ⟨Nat.add_right_cancel len,by unfold disp; linear_combination sum⟩

def masks (a : Sent A s u 1 F) (b : Sent A s v 1 G) (valid : Valid A) :
    Masks A (layer s u 1 F ∩ layer s v 1 G) (v-u) where
  left := pick s u 1 F
  right := pick s v 1 G
  first _ hx := a.sub _ (pick_spec (mem_inter.mp hx).1).1
  second _ hx := b.sub _ (pick_spec (mem_inter.mp hx).2).1
  length _ hx := (a.match_pair b valid hx).1
  sum _ hx := (a.match_pair b valid hx).2
  unique := by
    intro x hx y hy eq
    exact (pick_spec (mem_inter.mp hx).1).2.symm.trans
      ((congrArg (mark s u 1) eq).trans (pick_spec (mem_inter.mp hy).1).2)

theorem intersection [NeZero M] (a : Sent A s u 1 F) (b : Sent A s v 1 G) (board : Board A)
    (ne : u ≠ v) : density A (layer s u 1 F ∩ layer s v 1 G) < 1/3 := by
  let m := a.masks b board.valid
  have freeze : m.Frozen ∅ := by intro i hi j hj x hx; simp at hx
  have h := m.count (empty_subset _) freeze
  have k := m.fixed.balanced_strict board m.balanced (sub_ne_zero.mpr ne.symm)
  simp only [card_empty,pow_zero,one_mul,total,pos,neg,sdiff_empty] at h
  exact h.trans_lt k

theorem bound [NeZero M] {T : Finset (Finset (ZMod M))}
    (a : Sent A s 0 0 F) (b : Sent A s u 1 G) (c : Sent A s v 1 T)
    (board : Board A) (short : M < 2^A.card) (ne : u ≠ v) :
    3*(F.card + G.card + T.card) < 7*2^A.card := by
  have cap := card_le_univ (layer s 0 0 F ∪ (layer s u 1 G ∪ layer s v 1 T))
  have dis := disjoint_union_right.mpr ⟨a.disjoint b board.valid,a.disjoint c board.valid⟩
  rw [card_union_of_disjoint dis,a.card board.valid,Fintype.card_prod,ZMod.card,ZMod.card] at cap
  have sum := card_union_add_card_inter (layer s u 1 G) (layer s v 1 T)
  rw [b.card board.valid,c.card board.valid] at sum
  have cross := b.intersection c board ne
  rw [density,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm] at cross
  have nat : 3*(layer s u 1 G ∩ layer s v 1 T).card < 2^A.card := by exact_mod_cast cross
  omega

end Sent
end
end FormalDomains.Joint
end

-- Adapted from FormalDomains/Link.lean
section
namespace FormalDomains.Joint
open Finset FormalExchange FormalCenters
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d a b x y : ZMod M}

def Common (A : Finset (ZMod M)) (c d x a b : ZMod M) : Prop :=
  a ∈ A ∧ b ∈ A ∧ step c a = x ∧ step d b = x

omit [NeZero M] in
theorem common_inputs (h : x ∈ outputs A c ∩ outputs A d) :
    ∃ a b, Common A c d x a b := by
  obtain ⟨l,r⟩ := mem_inter.mp h
  obtain ⟨a,ha,sa⟩ := mem_image.mp l
  obtain ⟨b,hb,sb⟩ := mem_image.mp r
  exact ⟨a,b,(mem_domain.mp ha).1,(mem_domain.mp hb).1,sa,sb⟩

omit [NeZero M] in
theorem Common.eq (h : Common A c d x a b) : (a-b)+(a-b) = c-d := by
  obtain ⟨_,_,u,v⟩ := h
  unfold step at u v
  linear_combination u - v

omit [NeZero M] in
theorem Common.ne (h : Common A c d x a b) (cd : c ≠ d) : a ≠ b := by
  intro e
  have f := h.eq
  rw [e,sub_self,zero_add] at f
  exact cd (sub_eq_zero.mp f.symm)

omit [NeZero M] in
theorem Common.different (h : Common A c d x a b) {u v : ZMod M}
    (l : Common A c d y u v) (board : Board A) (cd : c ≠ d) (xy : x ≠ y) : a-b ≠ u-v := by
  intro eq
  have same := (board.difference h.1 h.2.1 l.1 l.2.1 (h.ne cd) (l.ne cd) eq).1
  apply xy
  rw [← h.2.2.1,same,l.2.2.1]

theorem overlap (board : Board A) (cd : c ≠ d) :
    (outputs A c ∩ outputs A d).card ≤ 2 := by
  by_contra! gt
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp gt
  obtain ⟨a,b,h⟩ := common_inputs hx
  obtain ⟨p,q,f⟩ := common_inputs hy
  obtain ⟨u,v,g⟩ := common_inputs hz
  have one := double_collision (f.eq.trans h.eq.symm) (f.different h board cd xy.symm)
  have two := double_collision (g.eq.trans h.eq.symm) (g.different h board cd xz.symm)
  have eq : p-q-(a-b) = u-v-(a-b) := ZMod.val_injective M (by omega)
  exact f.different g board cd yz (sub_left_inj.mp eq)

theorem link_four (board : Board A) (short : M < 2^A.card)
    (cd : c ≠ d) (six : (domain A c).card = 6) (four : (domain A d).card = 4)
    (size : A.card = 10) (paths : (starts A c).card ≤ 2) :
    domain A d ⊆ outputs A c := by
  have dis := disjoint_domains board short cd (by omega) (by omega)
  have full : domain A c ∪ outputs A c = A := by
    apply eq_of_subset_of_card_le (union_subset (domain_sub A c) (outputs_sub A c))
    have sum := card_union_add_card_inter (domain A c) (outputs A c)
    rw [outputs_card board,← ends_eq,ends_card board] at sum
    omega
  intro x hx
  have mem : x ∈ A := domain_sub A _ hx
  rw [← full] at mem
  exact (mem_union.mp mem).resolve_left (disjoint_left.mp dis.symm hx)

end
end FormalDomains.Joint
end

-- Adapted from FormalDomains/Main.lean
section
namespace FormalDomains
open Finset FormalExchange FormalCenters Joint
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {c d : ZMod M}

theorem two_centers_of_link (board : Board A) (short : M < 2^A.card)
    (hne : c ≠ d) (hc : (domain A c).card = 6)
    (range : Cases A.card (domain A d).card)
    (four : (domain A d).card = 4 → domain A d ⊆ outputs A c) : False := by
  let link := (outputs A d).card == 4
  have extra : Linked A c d link := by
    intro eq
    apply four
    rw [← outputs_card board]
    exact eq_of_beq eq
  have slim := (sent_base extra).bound (sent_first extra) (sent_second extra) board short hne
  unfold reserve at slim
  have same := kept_swap (outputs_sub A c) (outputs_sub A d) link 1 0
  have big := kept_lower (outputs_sub A c) (outputs_sub A d)
    ((outputs_card board c).trans hc) (by rwa [outputs_card board]) (overlap board hne)
  change 7*2^A.card < 3*((kept A (outputs A c) (outputs A d) link 0 0).card +
    2*(kept A (outputs A c) (outputs A d) link 1 0).card) at big
  omega

theorem two_centers (board : Board A) (short : M < 2^A.card)
    (paths : ∀ c, (domain A c).card = 6 → (starts A c).card ≤ 2)
    (hne : c ≠ d) (hc : (domain A c).card = 6)
    (range : ((domain A d).card = 6 ∧ 10 ≤ A.card ∧ A.card ≤ 14) ∨
      ((domain A d).card = 5 ∧ 10 ≤ A.card ∧ A.card ≤ 12) ∨
      ((domain A d).card = 4 ∧ A.card = 10)) : False := by
  apply two_centers_of_link board short hne hc range
  intro four
  exact link_four board short hne hc four (by omega) (paths c hc)

end

end FormalDomains
end

open Finset FormalCenters FormalExchange Research.Modulus Research.Modulus.SignedRows

private theorem excludeCenters : OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3.H4 := by
  intro N A odd short valid c d ne six paths range
  letI : NeZero N := ⟨by omega⟩
  have board : Board A := by
    constructor
    · intro m hm hs
      exact valid m hm (by simpa only [nsmul_eq_mul] using hs)
    · intro x hx y hy equal
      by_contra different
      have collision := double_collision equal different
      omega
  have hc : (domain A c).card = 6 := six
  have filter_eq : (starts A c) = A.filter (fun b => b + b - c ∈ A ∧
      (b + b - c) + (b + b - c) - c ∈ A) := by
    ext b
    simp only [mem_starts, mem_domain, step, Finset.mem_filter]
    tauto
  have hd : (starts A c).card ≤ 2 := by rwa [filter_eq]
  change FormalDomains.Joint.Cases #A (domain A d).card at range
  apply FormalDomains.two_centers_of_link board (by omega) ne hc range
  intro four
  have size : #A = 10 := by rcases range with h | h | h <;> omega
  exact FormalDomains.Joint.link_four board (by omega) ne hc four size hd

end AdaptedCenters

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3.H4 :=
  AdaptedCenters.excludeCenters
