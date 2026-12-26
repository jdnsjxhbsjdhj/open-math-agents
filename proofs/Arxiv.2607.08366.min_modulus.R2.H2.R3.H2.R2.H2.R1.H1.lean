import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H2_R1
import Mathlib

-- Source: https://github.com/sidequestbob/fonollosa-minimum-modulus (v1.0.0)
-- Credit: Robert Renneson (CC BY 4.0, https://doi.org/10.5281/zenodo.25136977)

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
open scoped Classical in
private def ind (p : Prop) : ℚ := if p then 1 else 0
@[simp] theorem ind_true {p : Prop} (hp : p) : ind p = 1 := by simp [ind, hp]
@[simp] theorem ind_false {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind, hp]
private theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p <;> simp [hp]
private theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases hp : p <;> simp [hp]
private theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg q
section Mean
variable {Ω ι : Type*} [Fintype Ω]
private def mean (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω
private def prob (E : Ω → Prop) : ℚ := mean (fun ω => ind (E ω))
private theorem mean_mono {f g : Ω → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => h ω)) (by positivity)
@[simp] theorem mean_const [Nonempty Ω] (q : ℚ) : mean (fun _ : Ω => q) = q := by
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ q hc]
private theorem mean_sum (s : Finset ι) (f : ι → Ω → ℚ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm, sum_div]
private theorem mean_add (f g : Ω → ℚ) :
    mean (fun ω => f ω + g ω) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]
private theorem mean_sub (f g : Ω → ℚ) :
    mean (fun ω => f ω - g ω) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]
private theorem mean_mul (q : ℚ) (f : Ω → ℚ) :
    mean (fun ω => q * f ω) = q * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]
private theorem prob_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by rw [show E = F from funext (fun ω => propext (h ω))]
private theorem prob_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := mean_mono (fun ω => ind_mono (h ω))
private theorem prob_nonneg (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob mean
  exact div_nonneg (sum_nonneg (fun _ _ => ind_nonneg _)) (by positivity)
@[simp] theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  simp [prob]
private theorem prob_le_sum {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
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
private theorem prob_partition {E : Ω → Prop} (s : Finset ι) (F : ι → Ω → Prop)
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
private theorem prob_disjoint_sum_le [Nonempty Ω] (s : Finset ι) (F : ι → Ω → Prop)
    (unique : ∀ ω i, i ∈ s → ∀ j ∈ s, F i ω → F j ω → i = j) :
    ∑ i ∈ s, prob (F i) ≤ 1 := by
  rw [← prob_partition (E := fun ω => ∃ i ∈ s, F i ω) s F (fun _ => Iff.rfl) unique,
    ← prob_true (Ω := Ω)]
  exact prob_mono fun _ _ => trivial
end Mean
private abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)
variable {α : Type*} [Fintype α] [DecidableEq α]
private instance rankingNonempty (α : Type*) [Fintype α] : Nonempty (Ranking α) :=
  ⟨Fintype.equivFin α⟩
private def flipAt (x y : α) (σ : Ranking α) : Ranking α := (Equiv.swap x y).trans σ
@[simp] theorem flipAt_apply (x y z : α) (σ : Ranking α) :
    flipAt x y σ z = σ (Equiv.swap x y z) := rfl
@[simp] theorem flipAt_twice (x y : α) (σ : Ranking α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext i
  simp
private theorem prob_flip (x y : α) (E : Ranking α → Prop) :
    prob (fun σ => E (flipAt x y σ)) = prob E := by
  let e : Equiv.Perm (Ranking α) :=
    ⟨flipAt x y, flipAt x y, flipAt_twice x y, flipAt_twice x y⟩
  unfold prob mean
  exact congrArg (fun q : ℚ => q / Fintype.card (Ranking α))
    (Equiv.sum_comp e (fun σ => ind (E σ)))
omit [Fintype α] in
private theorem swap_mem {x y : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S) {z : α}
    (hz : z ∈ S) : Equiv.swap x y z ∈ S := by
  by_cases h : z = x
  · simpa [h] using hy
  by_cases k : z = y
  · simpa [k] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne h k]
private def Stable (S : Finset α) (E : Ranking α → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ σ, E (flipAt x y σ) ↔ E σ
private theorem Stable.mono {S T : Finset α} {E : Ranking α → Prop}
    (h : Stable S E) (ht : T ⊆ S) : Stable T E :=
  fun x hx y hy => h x (ht hx) y (ht hy)
private theorem Stable.and {S : Finset α} {E F : Ranking α → Prop}
    (he : Stable S E) (hf : Stable S F) : Stable S (fun σ => E σ ∧ F σ) :=
  fun x hx y hy σ => and_congr (he x hx y hy σ) (hf x hx y hy σ)
private def Extreme (first : Bool) (σ : Ranking α) (S : Finset α) (x : α) : Prop :=
  ∀ y ∈ S, if first then σ x ≤ σ y else σ y ≤ σ x
omit [DecidableEq α] in
private theorem extreme_exists (first : Bool) (σ : Ranking α) (S : Finset α) (hne : S.Nonempty) :
    ∃ x ∈ S, Extreme first σ S x := by
  cases first
  · simpa [Extreme] using S.exists_max_image (fun x => σ x) hne
  · simpa [Extreme] using S.exists_min_image (fun x => σ x) hne
omit [DecidableEq α] in
private theorem extreme_unique {first : Bool} {σ : Ranking α} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (ex : Extreme first σ S x) (ey : Extreme first σ S y) :
    x = y := by
  have h := ex y hy
  have k := ey x hx
  apply σ.injective
  cases first <;> simp only [Bool.false_eq_true, if_false, if_true] at h k
  · exact le_antisymm k h
  · exact le_antisymm h k
private theorem extreme_flip {first : Bool} {x y z : α} {S : Finset α} (hx : x ∈ S) (hy : y ∈ S)
    (σ : Ranking α) :
    Extreme first (flipAt x y σ) S z ↔ Extreme first σ S (Equiv.swap x y z) := by
  constructor
  · intro h t ht
    simpa only [flipAt_apply, Equiv.swap_apply_self] using h _ (swap_mem hx hy ht)
  · intro h t ht
    exact h _ (swap_mem hx hy ht)
private theorem extreme_stable {x : α} {S T : Finset α} (hT : T ⊆ S) (hx : x ∉ T)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  have hxz : x ≠ z := fun e => hx (e.symm ▸ hz)
  change Extreme first (flipAt y z σ) S x ↔ Extreme first σ S x
  rw [extreme_flip (hT hy) (hT hz), Equiv.swap_apply_of_ne_of_ne hxy hxz]
private theorem extreme_stable_off {x : α} {S T : Finset α} (hx : x ∈ S) (hd : Disjoint T S)
    (first : Bool) : Stable T (fun σ => Extreme first σ S x) := by
  intro y hy z hz σ
  have fixed (u : α) (hu : u ∈ S) : flipAt y z σ u = σ u := by
    have ne (v : α) (hv : v ∈ T) : u ≠ v :=
      fun h => disjoint_left.mp hd hv (h ▸ hu)
    rw [flipAt_apply, Equiv.swap_apply_of_ne_of_ne (ne y hy) (ne z hz)]
  unfold Extreme
  exact forall_congr' (fun u => forall_congr' (fun hu => by rw [fixed x hx, fixed u hu]))
private theorem prob_extreme {S : Finset α} {x : α} {E : Ranking α → Prop}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private def cost (p q : ℕ) : ℚ := 1 / ((p+q).choose p : ℚ)
private def mass (p q : ℕ) : ℚ := 1 / (2 : ℚ)^(p+q)
private def ratio (p q : ℕ) : ℚ := ((p+q).choose p : ℚ) / 2^(p+q)
private theorem choose_pos (p q : ℕ) : (0 : ℚ) < (p+q).choose p := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)
private theorem cost_pos (p q : ℕ) : 0 < cost p q :=
  div_pos one_pos (choose_pos p q)
private theorem mass_pos (p q : ℕ) : 0 < mass p q := by
  unfold mass
  positivity
private theorem ratio_mul_cost (p q : ℕ) : ratio p q * cost p q = mass p q := by
  have hc := (choose_pos p q).ne'
  unfold ratio cost mass
  field_simp
variable {α ι : Type*}
private def Crossing (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ P i, x ∈ Q j
private theorem Crossing.mono {s t : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (ht : t ⊆ s) : Crossing t P Q :=
  fun i hi j hj => h i (ht hi) j (ht hj)
private theorem Crossing.symm {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) : Crossing s Q P := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h j hj i hi hne.symm
  exact ⟨x,hy,hx⟩
private theorem Crossing.strip [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α}
    (h : Crossing s P Q) (U : Finset α)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ P i, x ∈ Q j → x ∉ U) :
    Crossing s (fun i => P i \ U) (fun i => Q i \ U) := by
  intro i hi j hj hne
  obtain ⟨x,hx,hy⟩ := h i hi j hj hne
  have no := hu i hi j hj x hx hy
  exact ⟨x,mem_sdiff.mpr ⟨hx,no⟩,mem_sdiff.mpr ⟨hy,no⟩⟩
variable [Fintype α]
private def Sep (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, σ x < σ y
private theorem Sep.mono {σ : Ranking α} {P Q P' Q' : Finset α}
    (h : Sep σ P Q) (hl : P' ⊆ P) (hr : Q' ⊆ Q) : Sep σ P' Q' :=
  fun x hx y hy => h x (hl hx) y (hr hy)
private theorem Crossing.unique_sep {s : Finset ι} {P Q : ι → Finset α} (h : Crossing s P Q)
    (σ : Ranking α) (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
    (h1 : Sep σ (P i) (Q i)) (h2 : Sep σ (P j) (Q j)) : i = j := by
  by_contra ne
  obtain ⟨x,hx,hy⟩ := h i hi j hj ne
  obtain ⟨y,hz,hw⟩ := h j hj i hi (Ne.symm ne)
  exact lt_asymm (h1 x hx y hw) (h2 y hz x hy)
variable [DecidableEq α]
private theorem sep_stable {S P Q : Finset α} (hp : S ⊆ P ∨ Disjoint S P)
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
private theorem prob_sep_mul_of_stable (P Q : Finset α) (E : Ranking α → Prop)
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
private theorem prob_sep (P Q : Finset α) (hd : Disjoint P Q) :
    prob (fun σ => Sep σ P Q) = cost P.card Q.card := by
  have h := prob_sep_mul_of_stable P Q (fun _ => True) hd (fun _ _ _ _ _ => Iff.rfl)
  simp only [true_and, prob_true] at h
  exact (eq_div_iff (choose_pos _ _).ne').mpr ((mul_comm _ _).trans h)
private theorem bollobas {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q) :
    ∑ i ∈ s, cost (P i).card (Q i).card ≤ 1 := by
  calc
    _ = ∑ i ∈ s, prob (fun σ => Sep σ (P i) (Q i)) :=
      sum_congr rfl (fun i hi => (prob_sep _ _ (hd i hi)).symm)
    _ ≤ 1 := prob_disjoint_sum_le _ _ h.unique_sep
private theorem mass_bound {s : Finset ι} {P Q : ι → Finset α}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private theorem ratio_from {k : ℕ} {c : ℚ} (hc : 0 ≤ c)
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
private theorem ratio_one {p q : ℕ} (h : 1 ≤ p+q) : ratio p q ≤ 1/2 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_three {p q : ℕ} (h : 3 ≤ p+q) : ratio p q ≤ 3/8 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_five {p q : ℕ} (h : 5 ≤ p+q) : ratio p q ≤ 5/16 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_seven {p q : ℕ} (h : 7 ≤ p+q) : ratio p q ≤ 35/128 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_ten {p q : ℕ} (h : 10 ≤ p+q) : ratio p q ≤ 63/256 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h
private theorem ratio_two_except {p q : ℕ} (h : 2 ≤ p+q) (no : ¬(p = 1 ∧ q = 1)) :
    ratio p q ≤ 3/8 := by
  by_cases big : 3 ≤ p+q
  · exact ratio_three big
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]
private theorem ratio_four_except {p q : ℕ} (h : 4 ≤ p+q) (no : ¬(p = 2 ∧ q = 2)) :
    ratio p q ≤ 5/16 := by
  by_cases big : 5 ≤ p+q
  · exact ratio_five big
  have hp : p ≤ 4 := by omega
  have hq : q ≤ 4 := by omega
  interval_cases p <;> interval_cases q <;> first | omega | norm_num [ratio,Nat.choose]
private theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring
private def interleave (p q i j : ℕ) : ℚ :=
  (((p+q).choose p : ℚ) * (i+j).choose i) / ((p+i+(q+j)).choose (p+i) : ℚ)
private theorem interleave_cost (p q i j : ℕ) :
    cost (p+i) (q+j) = interleave p q i j * cost p q * cost i j := by
  have hp := (choose_pos p q).ne'
  have hi := (choose_pos i j).ne'
  have ha := (choose_pos (p+i) (q+j)).ne'
  unfold cost interleave
  field_simp
private theorem interleave_bound {p q : ℕ} {c : ℚ}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α]
private def block (P : Finset α) (x y : α) : Finset α := insert y (P.erase x)
variable {P Q L R : Finset α} {x y : α}
private theorem mem_block_iff {a : α} : a ∈ block P x y ↔ a = y ∨ a ≠ x ∧ a ∈ P := by
  simp [block]
@[simp] theorem mem_block (P : Finset α) (x y : α) : y ∈ block P x y :=
  mem_insert_self _ _
private theorem block_subset (P : Finset α) {Q : Finset α} (hy : y ∈ Q) (x : α) :
    block P x y ⊆ P ∪ Q := by
  intro u hu
  rcases mem_block_iff.mp hu with rfl | ⟨_,h⟩
  · exact mem_union_right _ hy
  · exact mem_union_left _ h
private theorem block_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    (block P x y).card = P.card := by
  have hn := disjoint_right.mp hd hy
  have hp := card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  rw [block, card_insert_of_notMem (by simp [hn]), card_erase_of_mem hx]
  omega
private theorem block_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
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
private theorem prob_extremes {E : Ranking α → Prop} (hp : Stable P E) (hq : Stable Q E)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => (E σ ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      prob E / ((P.card : ℚ)*Q.card) := by
  have cp : (0:ℚ) < P.card := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  have cq : (0:ℚ) < Q.card := by exact_mod_cast card_pos.mpr (show Q.Nonempty from ⟨y,hy⟩)
  have one := prob_extreme hp false hx
  have two := prob_extreme (hq.and (extreme_stable_off hx hd.symm false)) true hy
  apply (eq_div_iff (mul_pos cp cq).ne').mpr
  rw [mul_comm, mul_assoc, two, one]
private def Image (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop :=
  (Sep σ (block P x y) (block Q y x) ∧ Extreme false σ (block P x y) y) ∧
    Extreme true σ (block Q y x) x
private theorem Image.mid (h : Image σ P Q x y) : σ y < σ x :=
  h.1.1 _ (mem_block _ _ _) _ (mem_block _ _ _)
private theorem Image.left (h : Image σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x)
    (hd : Disjoint P Q) (hy : y ∈ Q) : σ a < σ y := by
  have le : σ a ≤ σ y := h.1.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd ha ((σ.injective eq).symm ▸ hy))
private theorem Image.right (h : Image σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y)
    (hd : Disjoint P Q) (hx : x ∈ P) : σ x < σ a := by
  have le : σ x ≤ σ a := h.2 a (mem_block_iff.mpr (Or.inr ⟨hne,ha⟩))
  exact lt_of_le_of_ne le (fun eq => disjoint_left.mp hd hx ((σ.injective eq).symm ▸ ha))
private theorem image_of_bounds (mid : σ y < σ x)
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
private theorem prob_image (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) :
    prob (fun σ => Image σ P Q x y) = cost P.card Q.card / ((P.card : ℚ)*Q.card) := by
  have hb := block_disjoint hd hx hy
  unfold Image
  rw [prob_extremes (sep_stable (Or.inl (Subset.refl _)) (Or.inr hb))
    (sep_stable (Or.inr hb.symm) (Or.inl (Subset.refl _))) hb (mem_block _ _ _) (mem_block _ _ _),
    prob_sep _ _ hb, block_card hd hx hy, block_card hd.symm hy hx]
private theorem Image.pins {x' y' : α} (h : Image σ P Q x y)
    (h' : Image σ P Q x' y') (hx : x ∈ P) (hy : y ∈ Q)
    (hx' : x' ∈ P) (hy' : y' ∈ Q) (hd : Disjoint P Q) : x = x' ∧ y = y' := by
  constructor
  · by_contra ne
    exact lt_asymm ((h.left hx' (Ne.symm ne) hd hy).trans h.mid) ((h'.left hx ne hd hy').trans h'.mid)
  · by_contra ne
    exact lt_asymm (h.mid.trans (h.right hy' (Ne.symm ne) hd hx))
      (h'.mid.trans (h'.right hy ne hd hx'))
private def Inverted (σ : Ranking α) (P Q : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, Image σ P Q x y
private theorem prob_inverted_partition (hd : Disjoint P Q) :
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
private theorem prob_inverted (hd : Disjoint P Q) (hp : P.Nonempty) (hq : Q.Nonempty) :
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α]
variable {P Q L R : Finset α} {x y : α}
private structure Fits (P Q : Finset α) (x y : α) (L R : Finset α) : Prop where
  pinL : y ∈ L
  pinR : x ∈ R
  sideL : ∀ a ∈ L, a ∈ P ∪ Q → a ∈ block P x y
  sideR : ∀ a ∈ R, a ∈ P ∪ Q → a ∈ block Q y x
private theorem Fits.internal (h : Fits P Q x y L R)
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
private theorem Fits.exact_of_size (h : Fits P Q x y L R)
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (e : (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0)
    (hl : P.card ≤ L.card) (hr : Q.card ≤ R.card) :
    L = block P x y ∧ R = block Q y x := by
  exact ⟨eq_of_subset_of_card_le (h.internal e).1 ((block_card hd hx hy).le.trans hl),
    eq_of_subset_of_card_le (h.internal e).2 ((block_card hd.symm hy hx).le.trans hr)⟩
private theorem fits_crossing {s : Finset ι} {U V : ι → Finset α}
    (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hc : Crossing s U V) (hf : ∀ i ∈ s, Fits P Q x y (U i) (V i)) :
    Crossing s (fun i => U i \ (P ∪ Q)) (fun i => V i \ (P ∪ Q)) := by
  apply hc.strip
  intro i hi j hj a ha hb hmem
  exact disjoint_left.mp (block_disjoint hd hx hy)
    ((hf i hi).sideL a ha hmem) ((hf j hj).sideR a hb hmem)
variable [Fintype α] {σ : Ranking α}
private structure Gap (σ : Ranking α) (P Q : Finset α) (x y : α) : Prop where
  disj : Disjoint P Q
  pos : x ∈ P
  neg : y ∈ Q
  img : Image σ P Q x y
private theorem Gap.left (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) (hne : a ≠ x) :
    σ a < σ y := h.img.left ha hne h.disj h.neg
private theorem Gap.right (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) (hne : a ≠ y) :
    σ x < σ a := h.img.right ha hne h.disj h.pos
private theorem Gap.le_last (h : Gap σ P Q x y) {a : α} (ha : a ∈ P) :
    σ a ≤ σ x := by
  by_cases e : a = x
  · rw [e]
  exact ((h.left ha e).trans h.img.mid).le
private theorem Gap.first_le (h : Gap σ P Q x y) {a : α} (ha : a ∈ Q) :
    σ y ≤ σ a := by
  by_cases e : a = y
  · rw [e]
  exact (h.img.mid.trans (h.right ha e)).le
private theorem Gap.outside (h : Gap σ P Q x y) {a : α} (l : σ y < σ a) (r : σ a < σ x) :
    a ∉ P ∪ Q := by
  intro hmem
  rcases mem_union.mp hmem with hp | hq
  · exact lt_asymm l (h.left hp (fun e => r.ne (congrArg σ e)))
  · exact lt_asymm r (h.right hq (fun e => l.ne (congrArg σ e.symm)))
private theorem Gap.fits (h : Gap σ P Q x y)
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
private theorem Gap.fits_sep (h : Gap σ P Q x y)
    (hd : Disjoint L R) (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (sep : Sep σ L R) : Fits P Q x y L R :=
  h.fits hd lc rc (fun a ha b hb _ _ => sep a ha b hb)
private theorem Gap.fits_nested {a b : α} (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (lc : ∃ a ∈ L, a ∈ Q) (rc : ∃ b ∈ P, b ∈ R)
    (left : σ y < σ b) (right : σ a < σ x) : Fits P Q x y L R := by
  have outsideA := h.outside (left.trans k.img.mid) right
  have outsideB := h.outside left (k.img.mid.trans right)
  apply h.fits k.disj lc rc
  intro u hu v hv uq vp
  have ua : u ≠ a := fun e => outsideA (mem_union_right _ (e ▸ uq))
  have vb : v ≠ b := fun e => outsideB (mem_union_left _ (e ▸ vp))
  exact ((k.left hu ua).trans k.img.mid).trans (k.right hv vb)
private theorem Gap.merge (h : Gap σ P Q x y) (hl : y ∈ L) (hr : x ∈ R)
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
private theorem merged_disjoint (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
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
private theorem merged_card (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q) (L : Finset α) :
    (block P x y ∪ (L \ (P ∪ Q))).card = P.card + (L \ (P ∪ Q)).card := by
  have d : Disjoint (block P x y) (L \ (P ∪ Q)) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (block_subset _ hy _ ha)
  rw [card_union_of_disjoint d, block_card hd hx hy]
private theorem prob_pinned (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hp : P ⊆ L) (hq : Q ⊆ R) (he : Disjoint L R) :
    prob (fun σ => (Sep σ L R ∧ Extreme false σ P x) ∧ Extreme true σ Q y) =
      cost L.card R.card / ((P.card : ℚ)*Q.card) := by
  rw [prob_extremes (sep_stable (Or.inl hp) (Or.inr (he.mono_left hp)))
    (sep_stable (Or.inr (he.symm.mono_left hq)) (Or.inl hq)) hd hx hy, prob_sep _ _ he]
private theorem prob_image_sep_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}
private theorem Gap.compare (h : Gap σ P Q x y) (k : Gap σ L R a b)
    (cross : ∃ t ∈ P, t ∈ R) (order : σ y ≤ σ b) :
    x = b ∨ σ a < σ x := by
  obtain ⟨t,ht,hr⟩ := cross
  have eq : t = x := by
    by_contra ne
    exact (h.left ht ne).not_ge (order.trans (k.first_le hr))
  subst t
  exact or_iff_not_imp_left.mpr (fun ne => k.right hr ne)
private theorem Gap.left_ne (h : Gap σ P Q x y) (k : Gap σ L R a b)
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
private def Nested (σ : Ranking α) (P Q L R : Finset α) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, ∃ a ∈ L, ∃ b ∈ R,
    Image σ P Q x y ∧ Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x
private theorem first_gap (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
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
private theorem first_pins (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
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
private theorem nested_weight (σ : Ranking α) (hd : ∀ i ∈ s, Disjoint (U i) (V i))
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

section
namespace Research
namespace Modulus
open Finset
private def Valid {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, (∑ a ∈ A, m a) = A.card →
    (∑ a ∈ A, m a • a) = (∑ a ∈ A, a) → ∀ a ∈ A, m a = 1
private def threshold (n : ℕ) := 2 ^ n - 2 ^ (Nat.log 2 n)
private def MinimumConjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 0 < N → N < threshold n →
    ∀ A : Finset (ZMod N), A.card = n → ¬ Valid A
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}
private def tupleValid (b : Fin k → G) : Prop :=
  ∀ m : Fin k → ℕ, (∑ i, m i) = k →
    (∑ i, m i • b i) = ∑ i, b i → ∀ i, m i = 1
end Modulus
end Research
end

section
namespace Research.Modulus
open Finset
private theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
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
private theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private structure Board (A : Finset (ZMod N)) : Prop where
  valid : Valid A
  double : ∀ x ∈ A, ∀ y ∈ A, x+x = y+y → x = y
private def disp {G : Type*} [AddCommGroup G] (P Q : Finset G) : G := P.val.sum - Q.val.sum
private structure Rows (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) : Prop where
  pos : ∀ i ∈ s, P i ⊆ A
  neg : ∀ i ∈ s, Q i ⊆ A
  disj : ∀ i ∈ s, Disjoint (P i) (Q i)
  inj : ∀ i ∈ s, ∀ j ∈ s, P i = P j → Q i = Q j → i = j
private structure Fixed (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Rows A s P Q where
  shift : ∀ i ∈ s, disp (P i) (Q i) = z
private theorem Rows.mono (h : Rows A s P Q) (ht : t ⊆ s) : Rows A t P Q where
  pos i hi := h.pos i (ht hi)
  neg i hi := h.neg i (ht hi)
  disj i hi := h.disj i (ht hi)
  inj i hi j hj := h.inj i (ht hi) j (ht hj)
private theorem Fixed.mono (h : Fixed A s P Q z) (ht : t ⊆ s) : Fixed A t P Q z where
  toRows := h.toRows.mono ht
  shift i hi := h.shift i (ht hi)
private theorem Fixed.symm (h : Fixed A s P Q z) : Fixed A s Q P (-z) where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj eq eq' := h.inj i hi j hj eq' eq
  shift i hi := by rw [← h.shift i hi]; exact (neg_sub _ _).symm
private theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm
private theorem cross_of_disp (hv : Valid A) {L R S T : Finset (ZMod N)}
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
private theorem Fixed.crossing (h : Fixed A s P Q z) (hv : Valid A)
    (gain : ∀ i ∈ s, ∀ j ∈ s, (P i).card + (Q j).card = (P j).card + (Q i).card) :
    Crossing s P Q := by
  intro i hi j hj hne
  exact cross_of_disp hv (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (gain i hi j hj)
    ((h.shift i hi).trans (h.shift j hj).symm) (fun p q => hne (h.inj i hi j hj p q))
private theorem Fixed.crossing_of_gain (h : Fixed A s P Q z) (hv : Valid A)
    {k : ℕ} (gain : ∀ i ∈ s, (P i).card = (Q i).card + k) :
    Crossing s P Q :=
  h.crossing hv (fun i hi j hj => by rw [gain i hi, gain j hj]; omega)
private theorem Fixed.crossing_of_balanced (h : Fixed A s P Q z) (hv : Valid A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Crossing s P Q :=
  h.crossing_of_gain hv (k := 0) bal
private theorem Board.difference (h : Board A) {x y u v : ZMod N}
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
private theorem Board.singleton_unique (h : Board A) {L R S T : Finset (ZMod N)}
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
private theorem Fixed.singleton_bound (h : Fixed A s P Q z) (board : Board A)
    (hp : ∀ i ∈ s, (P i).card = 1) (hq : ∀ i ∈ s, (Q i).card = 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) (hp i hi) (hq i hi) (hp j hj) (hq j hj)
    ((h.shift i hi).trans (h.shift j hj).symm)
  exact h.inj i hi j hj eq.1 eq.2
private theorem disp_strip {G : Type*} [AddCommGroup G] [DecidableEq G]
    {L R X Y : Finset G} (hl : X ⊆ L) (hr : Y ⊆ R) :
    disp (L \ X) (R \ Y) = disp L R - disp X Y := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f := fun x => x) hl, ← sum_sdiff (f := fun x => x) hr]
  abel
private theorem Fixed.strip (h : Fixed A s P Q z) {X Y : Finset (ZMod N)}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private theorem disp_block {L R : Finset (ZMod N)} {x y : ZMod N}
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    disp (block L x y) (block R y x) = disp L R - ((x-y)+(x-y)) := by
  have hn := disjoint_right.mp hd hy
  have hm := disjoint_left.mp hd hx
  simp only [disp,val_sum_id,block]
  rw [sum_insert (by simp [hn]),sum_insert (by simp [hm]),
    sum_erase_eq_sub hx, sum_erase_eq_sub hy]
  abel
private theorem Board.no_exact_swap (board : Board A)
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
private theorem Fixed.empty_singleton_bound (h : Fixed A s P Q z)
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
private theorem Fixed.image_bound22 (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.image_bound23 (h : Fixed A s P Q z) (board : Board A)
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
private theorem double_half_inj {x y : ZMod N}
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
private theorem Board.two_differences (board : Board A) {X Y : ι → ZMod N}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
section
variable {Ω ι : Type*} [Fintype Ω]
private theorem prob_split (E F : Ω → Prop) :
    prob (fun ω => E ω ∧ F ω) + prob (fun ω => E ω ∧ ¬ F ω) = prob E := by
  unfold prob
  rw [← mean_add]
  congr 1
  funext ω
  by_cases h : F ω <;> simp [h]
private theorem sum_ind_eq (s : Finset ι) (G : ι → Prop) [DecidablePred G] :
    (∑ i ∈ s, ind (G i)) = ((s.filter G).card : ℚ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  by_cases h : G i <;> simp [h]
private theorem ind_sum_le_card (s : Finset ι) (G : ι → Prop) :
    ∑ i ∈ s, ind (G i) ≤ s.card := by
  classical
  rw [sum_ind_eq]
  exact_mod_cast card_filter_le s G
private theorem prob_mult {s : Finset ι} {F : ι → Ω → Prop} (E : Ω → Prop) {k : ℕ}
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
private def Covered (s : Finset ι) (P Q : ι → Finset α) (σ : Ranking α) : Prop :=
  ∃ i ∈ s, Sep σ (P i) (Q i)
private def slack (s : Finset ι) (P Q : ι → Finset α) : ℚ :=
  1 - ∑ i ∈ s, cost (P i).card (Q i).card
private theorem slack_eq (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    slack s P Q = prob (fun σ => ¬ Covered s P Q σ) := by
  have split := prob_split (fun _ => True) (Covered s P Q)
  simp only [true_and,prob_true] at split
  have eq : prob (Covered s P Q) = ∑ i ∈ s, cost (P i).card (Q i).card := by
    rw [prob_partition (E:=Covered s P Q) s (fun i σ => Sep σ (P i) (Q i)) (fun _ => Iff.rfl) hc.unique_sep]
    exact sum_congr rfl fun i hi => prob_sep _ _ (hd i hi)
  unfold slack
  rw [← eq, ← split]
  ring
private theorem slack_nonneg (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q) :
    0 ≤ slack s P Q := sub_nonneg.mpr (bollobas hd hc)
private theorem uncovered_bound (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (hc : Crossing s P Q)
    {k : ℕ} (cap : ∀ σ, ∀ u ⊆ t, (∀ i ∈ u, Inverted σ (P i) (Q i)) → u.card ≤ k) :
    ∑ i ∈ t, prob (fun σ => Inverted σ (P i) (Q i) ∧ ¬ Covered s P Q σ) ≤
      (k : ℚ) * slack s P Q := by
  rw [slack_eq hd hc]
  exact prob_mult _ cap
private theorem image_covered {i : ι} {x y : α}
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
private theorem image_inverted_split {L R : Finset α} (d : Disjoint L R)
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
private theorem one_image_charge {i : ι} (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α] {L R : Finset α} {x y : α}
private theorem block_undo (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    block (block L x y) y x = L := by
  have hn := disjoint_right.mp hd hy
  rw [block,block,erase_insert (by simp [hn]),insert_erase hx]
private theorem block_endpoint (hd : Disjoint L R) {v : α} (hy : y ∈ R)
    (h : y ∈ block L x v) : y = v := by
  rcases mem_block_iff.mp h with e | ⟨_,h'⟩
  · exact e
  · exact False.elim (disjoint_left.mp hd h' hy)
private def ExactSwap (L R U V : Finset α) (x y : α) : Prop :=
  U = block L x y ∧ V = block R y x
private theorem ExactSwap.symm {U V : Finset α} (h : ExactSwap L R U V x y)
    (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    ExactSwap U V L R y x := by
  rw [h.1,h.2]
  exact ⟨(block_undo hd hx hy).symm,(block_undo hd.symm hy hx).symm⟩
private theorem ExactSwap.unique {U V : Finset α} {u v : α} (h : ExactSwap L R U V x y)
    (g : ExactSwap L R U V u v) (hd : Disjoint L R) (hx : x ∈ L) (hy : y ∈ R) :
    x = u ∧ y = v := by
  have h1 : x ∈ block R v u := by rw [← g.2,h.2]; exact mem_block _ _ _
  have h2 : y ∈ block L u v := by rw [← g.1,h.1]; exact mem_block _ _ _
  exact ⟨block_endpoint hd.symm hx h1,block_endpoint hd hy h2⟩
omit [DecidableEq α] in
private theorem sum_pairs (P Q : Finset α) (f : α → α → Prop)
    [DecidablePred (fun a : α × α => f a.1 a.2)] :
    (∑ x ∈ P, ∑ y ∈ Q, ind (f x y)) =
      (((P ×ˢ Q).filter (fun a => f a.1 a.2) : Finset (α × α)).card : ℚ) := by
  classical
  rw [← sum_ind_eq,sum_product]
private theorem swap_uniqueness_count (hd : Disjoint L R) (U V : Finset α) :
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
private theorem Board.swaps_at_most_two (board : Board A)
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
private theorem Fixed.reverse_swaps (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.exceptions (h : Fixed A s P Q z) (board : Board A)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private def small22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card = 2 ∧ (Q i).card = 2)
private theorem basic22 {α : Type*} (s : Finset ι) (P Q : ι → Finset α)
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
private theorem mass_s4 (h : Rows A s P Q) (board : Board A)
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
private theorem Fixed.balanced_medium (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 5/16 := by
  have ht : small22 s P Q ⊆ s := filter_subset _ _
  have bound := mass_s4 h.toRows board (h.crossing_of_balanced board.valid bal) (fun i hi => by
    have := big i hi
    have := bal i hi
    omega) (h.mono ht) (Subset.refl _)
  simpa using bound
private theorem sum_mass_strip {α : Type*} [DecidableEq α] {U V : ι → Finset α} {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ U i) (hy : ∀ i ∈ s, Y ⊆ V i) :
    ∑ i ∈ s, mass (U i).card (V i).card =
      mass X.card Y.card * ∑ i ∈ s, mass (U i \ X).card (V i \ Y).card := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mass_remove, card_sdiff_of_subset (hx i hi), card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]
private theorem Fixed.balanced_strict (h : Fixed A s P Q z) (board : Board A)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}
private theorem mass_comm (p q : ℕ) : mass p q = mass q p := by
  unfold mass
  rw [Nat.add_comm]
private theorem charge23 (h : Rows A s P Q) (board : Board A)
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
private theorem Fixed.mass23 (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.two_small_force (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.gain_one_count (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.gain_one (h : Fixed A s P Q z) (board : Board A)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]
variable {P Q L R : Finset α} {x y a b : α} {σ : Ranking α}
private def FourPins (σ : Ranking α) (P Q L R : Finset α) (x y a b : α) : Prop :=
  (((Sep σ L R ∧ Extreme false σ L a) ∧ Extreme true σ R b) ∧
     Extreme false σ P x) ∧ Extreme true σ Q y
private theorem prob_four_pins (hd : Disjoint L R)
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
private theorem Gap.nested_swap (h : Gap σ P Q x y) (k : Gap σ L R a b)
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
private def Within (σ : Ranking α) (x y : α) (L R : Finset α) : Prop :=
  ∃ a ∈ L, ∃ b ∈ R, Image σ L R a b ∧ σ y < σ b ∧ σ a < σ x
private def nestingRatio (p q i j : ℕ) : ℚ := ((i:ℚ)*j) / (((p+i:ℕ):ℚ)*(q+j:ℕ))
private theorem prob_image_within_le (hd : Disjoint P Q) (hx : x ∈ P) (hy : y ∈ Q)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private def saving (k : ℕ) : ℚ := if k = 3 then 23/56 else 13/30
private theorem saving_pos (k : ℕ) : 0 < saving k := by unfold saving; split <;> norm_num
private theorem saving_le (k : ℕ) : saving k ≤ 1 := by unfold saving; split <;> norm_num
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
private def Internal (P Q : Finset α) (x y : α) (L R : Finset α) : Prop :=
  x ∈ P ∧ y ∈ Q ∧ Fits P Q x y L R ∧
  (L \ (P ∪ Q)).card + (R \ (P ∪ Q)).card = 0
private def lost (s : Finset ι) (P Q : ι → Finset α) (i : ι) : ℚ :=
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
private theorem pinned_deductions (hd : ∀ i ∈ s, Disjoint (U i) (V i))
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α] [Fintype α]
variable {s t : Finset ι} {U V : ι → Finset α}
private def retained (s t : Finset ι) (U V : ι → Finset α) (i : ι) : ℚ :=
  prob (fun σ => Inverted σ (U i) (V i) ∧ ¬ Covered s U V σ) -
  (∑ j ∈ t, prob (fun σ => Nested σ (U i) (V i) (U j) (V j))) / 2
private theorem retained_lower (hd : ∀ i ∈ s, Disjoint (U i) (V i))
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
private theorem retained_upper (hd : ∀ i ∈ s, Disjoint (U i) (V i))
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
section
variable {α ι : Type*} [DecidableEq α]
private theorem Internal.reverse {P Q L R : Finset α} {x y : α}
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
private theorem lost_sum_eq (s t : Finset ι) (P Q : ι → Finset α) :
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
private theorem Fixed.internal_lt (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.lost_three (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.internal_count (h : Fixed A s P Q z) (board : Board A)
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
private theorem Fixed.lost_four (h : Fixed A s P Q z) (board : Board A)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private def rankRows {ι α : Type*} (s : Finset ι) (P : ι → Finset α) (k : ℕ) :=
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
private theorem Fixed.balanced_large (h : Fixed A s P Q z) (board : Board A)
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α]
private def trim (C : Finset α) (P : ι → Finset α) (i : ι) := P i \ C
private abbrev Matches (C T P Q : Finset α) : Prop := P ∩ C ⊆ T ∧ Disjoint Q T
private def chosen (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) : Finset ι :=
  s.filter (fun i => Matches C T (P i) (Q i))
private def total (s : Finset ι) (P Q : ι → Finset α) : ℚ := ∑ i ∈ s, mass (P i).card (Q i).card
private def localMass (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) : ℚ :=
  total (chosen s P Q C T) (trim C P) (trim C Q)
variable {s t : Finset ι} {P Q : ι → Finset α} {C T D : Finset α} {i : ι}
private theorem mem_chosen : i ∈ chosen s P Q C T ↔ i ∈ s ∧ Matches C T (P i) (Q i) :=
  mem_filter
private theorem chosen_subset : chosen s P Q C T ⊆ s := filter_subset _ _
private theorem Matches.negative {L R : Finset α} (h : Matches C T L R) : R ∩ C ⊆ C \ T := by
  intro x hx
  obtain ⟨hr,hc⟩ := mem_inter.mp hx
  exact mem_sdiff.mpr ⟨hc,disjoint_left.mp h.2 hr⟩
private theorem Matches.symm {L R : Finset α} (h : Matches C T L R) :
    Matches C (C \ T) R L := by
  refine ⟨h.negative,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hy
  exact hn (h.1 (mem_inter.mpr ⟨hx,hc⟩))
private theorem chosen_symm (s : Finset ι) (P Q : ι → Finset α) (ht : T ⊆ C) :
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
private theorem total_symm (s : Finset ι) (P Q : ι → Finset α) : total s Q P = total s P Q :=
  sum_congr rfl fun _ _ => mass_comm _ _
private theorem localMass_symm (s : Finset ι) (P Q : ι → Finset α) (ht : T ⊆ C) :
    localMass s Q P C (C \ T) = localMass s P Q C T := by
  rw [localMass,chosen_symm _ _ _ ht,total_symm]
  rfl
private theorem trim_disjoint {i : ι} (h : Disjoint (P i) (Q i)) (C : Finset α) :
    Disjoint (trim C P i) (trim C Q i) := h.mono sdiff_subset sdiff_subset
private theorem Crossing.chosen (h : Crossing s P Q) (C T : Finset α) :
    Crossing (SignedRows.chosen s P Q C T) (trim C P) (trim C Q) := by
  apply (h.mono chosen_subset).strip
  intro i hi j hj x hpi hqj hc
  exact disjoint_left.mp (mem_chosen.mp hj).2.2 hqj
    ((mem_chosen.mp hi).2.1 (mem_inter.mpr ⟨hpi,hc⟩))
private theorem match_count {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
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
private theorem match_mass {L R : Finset α} (d : Disjoint L R) (C : Finset α) :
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
private theorem cube_split (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (C : Finset α) :
    ∑ T ∈ C.powerset, localMass s P Q C T = 2^C.card * total s P Q := by
  unfold localMass total chosen trim
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,match_count (hd i hi),Nat.cast_pow,Nat.cast_ofNat]
  exact match_mass (hd i hi) C
private theorem localMass_nonneg (s : Finset ι) (P Q : ι → Finset α) (C T : Finset α) :
    0 ≤ localMass s P Q C T := sum_nonneg fun _ _ => (mass_pos _ _).le
private theorem localMass_zero (h : ∀ i ∈ s, ¬ Matches C T (P i) (Q i)) :
    localMass s P Q C T = 0 := by
  have empty : chosen s P Q C T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact h i (mem_chosen.mp hi).1 (mem_chosen.mp hi).2
  simp [localMass,empty,total]
section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {U V : ι → Finset (ZMod N)} {z : ZMod N}
private theorem Fixed.trim_of_common (h : Fixed A s U V z) {X Y C : Finset (ZMod N)}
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
private theorem Rows.trim_of_crossing (h : Rows A s U V) {C : Finset (ZMod N)}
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

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α]
private def Four (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
private def Five (a b c d e : α) : Prop :=
  Four a b c d ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e
private def Six (a b c d e f : α) : Prop :=
  Five a b c d e ∧ a ≠ f ∧ b ≠ f ∧ c ≠ f ∧ d ≠ f ∧ e ≠ f
private def Clash (L R S T : Finset α) : Prop :=
  (¬ Disjoint L T) ∧ (¬ Disjoint S R) ∧ (Disjoint L S ∨ Disjoint R T)
private theorem pair_of_member {L : Finset α} {x : α} (size : L.card = 2) (hx : x ∈ L) :
    ∃ y, x ≠ y ∧ L = {x,y} := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show (L.erase x).card = 1 by rw [card_erase_of_mem hx,size])
  exact ⟨y,fun eq => notMem_erase x L (by rw [e,eq]; simp),by rw [← e,insert_erase hx]⟩
private theorem pair_of_two {L : Finset α} {x y : α} (size : L.card = 2)
    (hx : x ∈ L) (hy : y ∈ L) (ne : x ≠ y) : L = {x,y} :=
  (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by
    rw [size,card_pair ne])).symm
private theorem pair_disj {L R : Finset α} {a b c d : α}
    (hl : L.card = 2) (hr : R.card = 2) (disj : Disjoint L R)
    (el : L = {a,b}) (er : R = {c,d}) : Four a b c d := by
  subst L R
  have ab : a ≠ b := by rintro rfl; simp at hl
  have cd : c ≠ d := by rintro rfl; simp at hr
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at disj
  unfold Four
  grind only
private theorem pair_eq_or {x y u v : α} :
    ({x,y} : Finset α) = {u,v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro h
    have := h.le
    have := h.ge
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at *
    grind only
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact pair_comm _ _
section
variable {N : ℕ} {A : Finset (ZMod N)}
variable {s : Finset ι} {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private structure Pairs (A : Finset (ZMod N)) (s : Finset ι)
    (P Q : ι → Finset (ZMod N)) (z : ZMod N) : Prop extends Fixed A s P Q z where
  board : Board A
  left : ∀ i ∈ s, (P i).card = 2
  right : ∀ i ∈ s, (Q i).card = 2
private theorem Pairs.symm (h : Pairs A s P Q z) : Pairs A s Q P (-z) :=
  ⟨h.toFixed.symm,h.board,h.right,h.left⟩
private theorem Pairs.cross (h : Pairs A s P Q z) : Crossing s P Q :=
  h.crossing_of_balanced h.board.valid (fun i hi => (h.left i hi).trans (h.right i hi).symm)
private theorem Pairs.clash (h : Pairs A s P Q z) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) : Clash (P i) (Q i) (P j) (Q j) := by
  refine ⟨not_disjoint_iff.mpr (h.cross i hi j hj ne),
    not_disjoint_iff.mpr (h.cross j hj i hi ne.symm),?_⟩
  by_contra! no
  obtain ⟨x,xi,xj⟩ := not_disjoint_iff.mp no.1
  obtain ⟨y,yi,yj⟩ := not_disjoint_iff.mp no.2
  classical
  have sub : ({i,j} : Finset ι) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have pin := (h.toFixed.mono sub).strip (X:={x}) (Y:={y})
    (by simpa using And.intro xi xj)
    (by simpa using And.intro yi yj)
  have size := pin.singleton_bound h.board
    (by
      intro k hk
      rw [sdiff_singleton_eq_erase, card_erase_of_mem (by simp at hk; rcases hk with rfl|rfl <;> assumption),
        h.left k (sub hk)])
    (by
      intro k hk
      rw [sdiff_singleton_eq_erase, card_erase_of_mem (by simp at hk; rcases hk with rfl|rfl <;> assumption),
        h.right k (sub hk)])
  rw [card_pair ne] at size
  omega
private theorem Pairs.label (h : Pairs A s P Q z) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    ∃ a b c d e f, Four a b c d ∧ Four c e a f ∧
      P i = {a,b} ∧ Q i = {c,d} ∧ P j = {c,e} ∧ Q j = {a,f} := by
  obtain ⟨a,ai,aj⟩ := h.cross i hi j hj ne
  obtain ⟨c,cj,ci⟩ := h.cross j hj i hi ne.symm
  obtain ⟨b,_,b'⟩ := pair_of_member (h.left i hi) ai
  obtain ⟨d,_,d'⟩ := pair_of_member (h.right i hi) ci
  obtain ⟨e,_,e'⟩ := pair_of_member (h.left j hj) cj
  obtain ⟨f,_,f'⟩ := pair_of_member (h.right j hj) aj
  exact ⟨a,b,c,d,e,f,pair_disj (h.left i hi) (h.right i hi) (h.disj i hi) b' d',
    pair_disj (h.left j hj) (h.right j hj) (h.disj j hj) e' f',b',d',e',f'⟩
private theorem Pairs.shared (h : Pairs A s P Q z) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (share : ¬ Disjoint (Q i) (Q j)) :
    ∃ a b c d e, Five a b c d e ∧
      P i = {a,b} ∧ Q i = {c,d} ∧ P j = {c,e} ∧ Q j = {a,d} := by
  obtain ⟨a,b,c,d,e,f,one,two,pi,qi,pj,qj⟩ := h.label hi hj ne
  have sep := (h.clash hi hj ne).2.2.resolve_right share
  rw [pi,pj] at sep
  rw [qi,qj] at share
  have df : d = f := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at share
    unfold Four at *
    grind only
  subst f
  refine ⟨a,b,c,d,e,?_,pi,qi,pj,qj⟩
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at sep
  unfold Five Four at *
  grind only
end
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] {a b c d e f : α} {L R S T : Finset α}
private def TripleChoices (a b c d e : α) (L R : Finset α) : Prop :=
  (L = {a,c} ∧ R = {b,e}) ∨ (L = {a,d} ∧ R = {b,e}) ∨
  (L = {b,d} ∧ R = {a,e}) ∨ (L = {c,d} ∧ R = {b,e}) ∨
  (L = {d,e} ∧ R = {b,c}) ∨ (d ∈ L ∧ Disjoint L {a,b,c,e} ∧
    (R = {a,c} ∨ R = {a,e} ∨ R = {b,c} ∨ R = {b,e}))
set_option maxHeartbeats 1500000 in
private theorem third_shared (h : Five a b c d e) (l : L.card = 2) (r : R.card = 2)
    (dj : Disjoint L R) (i : Clash {a,b} {c,d} L R) (j : Clash {c,e} {a,d} L R) :
    TripleChoices a b c d e L R := by
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp l
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp r
  simp only [Five,Four,TripleChoices,Clash,pair_eq_or,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton] at *
  grind (splits := 36) only
private theorem third_inside (h : TripleChoices a b c d e L R) : R ⊆ {a,b,c,e} := by
  unfold TripleChoices at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl|rfl|rfl|rfl⟩ <;>
    simp [insert_subset_iff,singleton_subset_iff]
private def AtPair (L R : Finset α) (a b c d : α) : Prop := L = {a,b} ∧ R = {c,d}
private theorem fourth_shared (_h : Five a b c d e) (k : TripleChoices a b c d e L R)
    (m : TripleChoices a b c d e S T) (cros : Clash L R S T) :
    ((AtPair L R a c b e ∧ AtPair S T b d a e) ∨
     (AtPair S T a c b e ∧ AtPair L R b d a e)) ∨
    ((AtPair L R a c b e ∧ AtPair S T d e b c) ∨
     (AtPair S T a c b e ∧ AtPair L R d e b c)) ∨
    ((AtPair L R b d a e ∧ AtPair S T d e b c) ∨
     (AtPair S T b d a e ∧ AtPair L R d e b c)) := by
  have ki : ¬ Disjoint L {a,b,c,e} := fun no => cros.1 (no.mono_right (third_inside m))
  have mi : ¬ Disjoint S {a,b,c,e} := fun no => cros.2.1 (no.mono_right (third_inside k))
  unfold TripleChoices at k m
  unfold AtPair
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,bad,_⟩
  all_goals try exact False.elim (ki bad)
  all_goals rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,bad,_⟩
  all_goals try exact False.elim (mi bad)
  all_goals simp only [Five,Four,Clash,pair_eq_or,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton] at *
  all_goals grind only
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private theorem Board.no_four (h : Board A) {x a b c d : ZMod N} (hx : x ∈ A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (four : Four a b c d) (ne : x ≠ a) : 4*x ≠ a+b+c+d := by
  intro eq
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := four
  have sub : ({a,b,c,d} : Finset _) ⊆ A := by
    simp [insert_subset_iff,singleton_subset_iff,ha,hb,hc,hd]
  have equal : Multiset.replicate 4 x = ({a,b,c,d} : Finset _).val := by
    apply subword_eq_of_valid h.valid (val_le_iff.mpr sub)
    · intro y hy
      exact (Multiset.mem_replicate.mp hy).2.symm ▸ hx
    · simp [ab,ac,ad,bc,bd,cd]
    · rw [Multiset.sum_replicate,val_sum_id]
      simp [ab,ac,ad,bc,bd,cd,nsmul_eq_mul,eq,add_assoc]
  have mem : a ∈ Multiset.replicate 4 x := by rw [equal]; simp
  exact ne (Multiset.mem_replicate.mp mem).2.symm
private theorem disp_pair {a b c d : ZMod N} (ab : a ≠ b) (cd : c ≠ d) :
    disp {a,b} {c,d} = a+b-(c+d) := by simp [disp,ab,cd]
private theorem Pairs.no_four (h : Pairs A s P Q z) {i j k l : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hl : l ∈ s)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (share : ¬ Disjoint (Q i) (Q j)) : False := by
  obtain ⟨a,b,c,d,e,five,pi,qi,pj,qj⟩ := h.shared hi hj ij share
  have labels := And.intro (h.pos i hi) (And.intro (h.neg i hi) (h.pos j hj))
  simp only [pi,qi,pj,insert_subset_iff,singleton_subset_iff] at labels
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩,_,he⟩ := labels
  have each (r : ι) (hr : r ∈ s) (ir : i ≠ r) (jr : j ≠ r) :
      TripleChoices a b c d e (P r) (Q r) :=
    third_shared five (h.left r hr) (h.right r hr) (h.disj r hr)
      (by rw [← pi,← qi]; exact h.clash hi hr ir)
      (by rw [← pj,← qj]; exact h.clash hj hr jr)
  have choices := fourth_shared five (each k hk ik jk) (each l hl il jl) (h.clash hk hl kl)
  obtain ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩ := five
  have i' := h.shift i hi
  have j' := h.shift j hj
  rw [pi,qi,disp_pair ab cd] at i'
  rw [pj,qj,disp_pair ce ad] at j'
  have combine {u v w x u' v' w' x' : ZMod N}
      (row : (AtPair (P k) (Q k) u v w x ∧ AtPair (P l) (Q l) u' v' w' x') ∨
        (AtPair (P l) (Q l) u v w x ∧ AtPair (P k) (Q k) u' v' w' x'))
      (uv : u ≠ v) (wx : w ≠ x) (uv' : u' ≠ v') (wx' : w' ≠ x') :
      u+v-(w+x) = z ∧ u'+v'-(w'+x') = z := by
    have e1 := h.shift k hk
    have e2 := h.shift l hl
    rcases row with ⟨⟨p,q⟩,⟨r,t⟩⟩|⟨⟨p,q⟩,⟨r,t⟩⟩
    · rw [p,q,disp_pair uv wx] at e1
      rw [r,t,disp_pair uv' wx'] at e2
      exact ⟨e1,e2⟩
    · rw [p,q,disp_pair uv wx] at e2
      rw [r,t,disp_pair uv' wx'] at e1
      exact ⟨e2,e1⟩
  rcases choices with row | row | row
  · obtain ⟨k',l'⟩ := combine row ac be bd ae
    apply h.board.no_four ha hb hc hd he ⟨bc,bd,be,cd,ce,de⟩ ab
    linear_combination i' - j' + k' - l'
  · obtain ⟨k',l'⟩ := combine row ac be de bc
    apply h.board.no_four hc ha hb hd he ⟨ab,ad,ae,bd,be,de⟩ ac.symm
    linear_combination -i' + j' + k' - l'
  · obtain ⟨k',l'⟩ := combine row bd ae de bc
    apply h.board.no_four hd ha hb hc he ⟨ab,ac,ae,bc,be,ce⟩ ad.symm
    linear_combination -i' - j' + k' + l'
private theorem Pairs.count (h : Pairs A s P Q z) : s.card ≤ 3 := by
  by_contra! no
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := three_lt_card.mp no
  obtain ⟨x,xi,xj⟩ := h.cross i hi j hj ij
  obtain ⟨y,yi,yk⟩ := h.cross i hi k hk ik
  obtain ⟨w,wi,wl⟩ := h.cross i hi l hl il
  have cases : x = y ∨ x = w ∨ y = w := by
    obtain ⟨u,v,_,pair⟩ := card_eq_two.mp (h.left i hi)
    simp only [pair,mem_insert,mem_singleton] at xi yi wi
    grind only
  rcases cases with rfl | rfl | rfl
  · exact h.no_four hj hk hi hl jk ij.symm jl ik.symm kl il (not_disjoint_iff.mpr ⟨_,xj,yk⟩)
  · exact h.no_four hj hl hi hk jl ij.symm jk il.symm kl.symm ik (not_disjoint_iff.mpr ⟨_,xj,wl⟩)
  · exact h.no_four hk hl hi hj kl ik.symm jk.symm il.symm jl.symm ij (not_disjoint_iff.mpr ⟨_,yk,wl⟩)
private theorem Fixed.pairs (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : Pairs A (rankRows s P 2) P Q z where
  toFixed := h.mono (filter_subset _ _)
  board := board
  left _ hi := (mem_filter.mp hi).2
  right i hi := (bal i (mem_filter.mp hi).1).symm.trans (mem_filter.mp hi).2
private theorem Fixed.rank_two_count (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) : (rankRows s P 2).card ≤ 3 :=
  (h.pairs board bal).count
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*} {s : Finset ι} {P Q : ι → Finset α} {i j : ι}
private theorem Crossing.singleton (h : Crossing s P Q) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) {x : α} (eq : Q j = {x}) : x ∈ P i := by
  obtain ⟨y,hy,hx⟩ := h i hi j hj ne
  exact (show y = x by simpa [eq] using hx) ▸ hy
private theorem Crossing.alone (h : Crossing s P Q) (hi : i ∈ s) (empty : P i = ∅) :
    s = {i} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨hi,?_⟩
  intro j hj
  by_contra no
  obtain ⟨x,hx,_⟩ := h i hi j hj (Ne.symm no)
  simp [empty] at hx
private theorem Crossing.pin [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Crossing s (fun i => P i \ X) (fun i => Q i \ Y) := by
  intro i hi j hj ne
  obtain ⟨x,a,b⟩ := h i hi j hj ne
  exact ⟨x,mem_sdiff.mpr ⟨a,fun e => disjoint_right.mp (hd j hj) b (hx j hj e)⟩,
    mem_sdiff.mpr ⟨b,fun e => disjoint_left.mp (hd i hi) a (hy i hi e)⟩⟩
private theorem Crossing.pin_pos (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) [DecidableEq α] :
    Crossing s (fun i => P i \ X) Q := by
  simpa using h.pin hd hx (Y:=∅) (fun _ _ => empty_subset _)
private theorem Crossing.forced (h : Crossing s P Q)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (one : (Q j).card = 1) : Q j ⊆ P i := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  rw [hx,singleton_subset_iff]
  exact h.singleton hi hj ne hx
private theorem Crossing.le_default [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) : total s P Q ≤ 1 := by
  apply mass_bound hd h (by norm_num)
  intro i hi
  by_cases pos : 1 ≤ (P i).card + (Q i).card
  · exact (ratio_one pos).trans (by norm_num)
  have a : (P i).card = 0 := by omega
  have b : (Q i).card = 0 := by omega
  simp [ratio,a,b]
private theorem Crossing.support_one [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 1 ≤ (P i).card + (Q i).card) : total s P Q ≤ 1/2 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_one (big i hi))
private theorem Crossing.support_three [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 3 ≤ (P i).card + (Q i).card) : total s P Q ≤ 3/8 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_three (big i hi))
private def Opposite (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ (P i).card = 1 ∧ (Q i).card = 1 ∧ P j = Q i ∧ Q j = P i
private theorem Crossing.support_two [Fintype α] [DecidableEq α] (h : Crossing s P Q)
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
private theorem no_opposite_of_unique (unique : ∀ i ∈ s, ∀ j ∈ s,
    (P i).card = 1 → (Q i).card = 1 → (P j).card = 1 → (Q j).card = 1 → i = j) :
    ¬ Opposite s P Q := by
  rintro ⟨i,hi,j,hj,ne,p,q,a,b⟩
  exact ne (unique i hi j hj p q (a ▸ q) (b ▸ p))
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
section
variable {α ι : Type*} [DecidableEq α] {C T U L R : Finset α}
variable {s : Finset ι} {P Q : ι → Finset α}
private theorem Matches.size (h : Matches C T L R) (sub : T ⊆ C) :
    (L ∩ C).card + (R ∩ C).card ≤ C.card := by
  have := card_le_card h.1
  have := card_le_card h.negative
  have := card_le_card sub
  have := card_sdiff_of_subset sub
  omega
private theorem Matches.full (h : Matches C T L R) (sub : T ⊆ C)
    (size : C.card ≤ (L ∩ C).card + (R ∩ C).card) :
    L ∩ C = T ∧ R ∩ C = C \ T := by
  have := card_le_card h.1
  have := card_le_card h.negative
  have := card_le_card sub
  have := card_sdiff_of_subset sub
  exact ⟨eq_of_subset_of_card_le h.1 (by omega),eq_of_subset_of_card_le h.negative (by omega)⟩
private theorem trim_card (C : Finset α) (P : ι → Finset α) (i : ι) :
    (trim C P i).card + (P i ∩ C).card = (P i).card :=
  card_sdiff_add_card_inter _ _
private theorem Crossing.comparable (h : Crossing s P Q) (sub : T ⊆ U)
    {i j : ι} (hi : i ∈ SignedRows.chosen s P Q C T) (hj : j ∈ SignedRows.chosen s P Q C U) (ne : i ≠ j) :
    ∃ x ∈ trim C P i, x ∈ trim C Q j := by
  obtain ⟨si,pi,_⟩ := mem_chosen.mp hi
  obtain ⟨sj,_,qj⟩ := mem_chosen.mp hj
  obtain ⟨x,hx,hy⟩ := h i si j sj ne
  have outside : x ∉ C := fun a => disjoint_left.mp qj hy (sub (pi (mem_inter.mpr ⟨hx,a⟩)))
  exact ⟨x,mem_sdiff.mpr ⟨hx,outside⟩,mem_sdiff.mpr ⟨hy,outside⟩⟩
private theorem Crossing.compare_one (h : Crossing s P Q) (sub : T ⊆ U)
    {i j : ι} (hi : i ∈ SignedRows.chosen s P Q C T) (hj : j ∈ SignedRows.chosen s P Q C U) (ne : i ≠ j)
    (one : (trim C P i).card = 1) : trim C P i ⊆ trim C Q j := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy,hy'⟩ := h.comparable sub hi hj ne
  rw [hx,singleton_subset_iff]
  exact (show y = x by simpa [hx] using hy) ▸ hy'
end
variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}
private structure High (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (z : ZMod N) : Prop extends Fixed A s P Q z where
  board : Board A
  bal : ∀ i ∈ s, (P i).card = (Q i).card
  big : ∀ i ∈ s, 3 ≤ (P i).card
private theorem High.symm (h : High A s P Q z) : High A s Q P (-z) :=
  ⟨h.toFixed.symm,h.board,fun i hi => (h.bal i hi).symm,fun i hi => h.bal i hi ▸ h.big i hi⟩
private theorem High.mono (h : High A s P Q z) (sub : t ⊆ s) : High A t P Q z :=
  ⟨h.toFixed.mono sub,h.board,fun i hi => h.bal i (sub hi),fun i hi => h.big i (sub hi)⟩
private theorem High.cross (h : High A s P Q z) : Crossing s P Q :=
  h.crossing_of_balanced h.board.valid h.bal
private theorem High.rows (h : High A s P Q z) (C T : Finset (ZMod N)) :
    Rows A (chosen s P Q C T) (trim C P) (trim C Q) :=
  (h.toRows.mono chosen_subset).trim_of_crossing (h.cross.chosen C T)
private theorem High.lower (h : High A s P Q z) (sub : T ⊆ C) (hi : i ∈ SignedRows.chosen s P Q C T) :
    6 ≤ C.card + (trim C P i).card + (trim C Q i).card := by
  obtain ⟨si,m⟩ := mem_chosen.mp hi
  have := h.big i si
  have := h.bal i si
  have := m.size sub
  have := trim_card C P i
  have := trim_card C Q i
  omega
private theorem High.fill (_h : High A s P Q z) (sub : T ⊆ C) (hi : i ∈ SignedRows.chosen s P Q C T)
    (small : C.card + (trim C P i).card + (trim C Q i).card ≤ (P i).card + (Q i).card) :
    P i ∩ C = T ∧ Q i ∩ C = C \ T := by
  apply (mem_chosen.mp hi).2.full sub
  have := trim_card C P i
  have := trim_card C Q i
  omega
private theorem Fixed.residual (h : Fixed A s P Q z) (C : Finset (ZMod N)) (hi : i ∈ s) :
    disp (trim C P i) (trim C Q i) = z - disp (P i ∩ C) (Q i ∩ C) := by
  rw [← h.shift i hi,← disp_strip inter_subset_left inter_subset_left,
    sdiff_inter_self_left,sdiff_inter_self_left]
  rfl
private theorem Fixed.same_residual (h : Fixed A s P Q z) (hi : i ∈ s) (hj : j ∈ s)
    (p : P i ∩ C = P j ∩ C) (q : Q i ∩ C = Q j ∩ C) :
    disp (trim C P i) (trim C Q i) = disp (trim C P j) (trim C Q j) := by
  rw [h.residual C hi,h.residual C hj,p,q]
private theorem Rows.unique_small (h : Rows A s P Q) (board : Board A)
    (hi : i ∈ s) (hj : j ∈ s)
    (pi : (P i).card = 1) (qi : (Q i).card = 1)
    (pj : (P j).card = 1) (qj : (Q j).card = 1)
    (same : disp (P i) (Q i) = disp (P j) (Q j)) : i = j := by
  have eq := board.singleton_unique (h.pos i hi) (h.neg i hi) (h.pos j hj) (h.neg j hj)
    (h.disj i hi) (h.disj j hj) pi qi pj qj same
  exact h.inj i hi j hj eq.1 eq.2
private theorem High.half [NeZero N] (h : High A s P Q z) (sub : T ⊆ C) (size : C.card ≤ 5) :
    localMass s P Q C T ≤ 1/2 :=
  (h.cross.chosen C T).support_one (h.rows C T).disj (by
    intro i hi
    have := h.lower sub hi
    omega)
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
section
variable {α : Type*} [DecidableEq α] {T U C : Finset α}
private structure Adjacent (C T U : Finset α) : Prop where
  step : T ⊆ U
  sub : U ⊆ C
  size : U.card = T.card + 1
omit [DecidableEq α] in
private theorem Adjacent.lower (a : Adjacent C T U) : T ⊆ C := a.step.trans a.sub
private theorem Adjacent.rev (a : Adjacent C T U) : Adjacent C (C \ U) (C \ T) where
  step := sdiff_subset_sdiff (Subset.refl _) a.step
  sub := sdiff_subset
  size := by
    have := card_le_card a.sub
    rw [card_sdiff_of_subset a.lower,card_sdiff_of_subset a.sub]
    have := a.size
    omega
private theorem Adjacent.flip (a : Adjacent C T U) :
    ∃ x ∈ C, x ∉ T ∧ x ∈ U ∧ U = insert x T ∧ C \ T = insert x (C \ U) := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (U \ T).card = 1 by
    rw [card_sdiff_of_subset a.step,a.size]; omega)
  have both := mem_sdiff.mp (show x ∈ U \ T by simp [hx])
  have u : U = insert x T := by rw [← singleton_union,← hx,sdiff_union_of_subset a.step]
  refine ⟨x,a.sub both.1,both.2,both.1,u,?_⟩
  have xc := a.sub both.1
  ext y
  simp only [u,mem_insert,mem_sdiff]
  grind only
end
variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}
private theorem High.one_full (h : High A s P Q z) (size : C.card = 5)
    (sub : T ⊆ C) (hi : i ∈ chosen s P Q C T)
    (one : (trim C P i).card + (trim C Q i).card ≤ 1) :
    P i ∩ C = T ∧ Q i ∩ C = C \ T := by
  apply h.fill sub hi
  have := h.big i (chosen_subset hi)
  have := h.bal i (chosen_subset hi)
  omega
private theorem High.exterior (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (one : (trim C P i).card + (trim C Q i).card ≤ 1)
    (hj : j ∈ chosen s P Q C U) :
    trim C P i ⊆ trim C Q j ∧ (trim C P i).card = 1 ∧
      2 ≤ (trim C P j).card + (trim C Q j).card := by
  obtain ⟨x,xc,xt,xu,e1,e2⟩ := a.flip
  obtain ⟨pi,qi⟩ := h.one_full size a.lower hi one
  have xq : x ∈ Q i := (mem_inter.mp (show x ∈ Q i ∩ C by rw [qi]; exact mem_sdiff.mpr ⟨xc,xt⟩)).1
  have ne : i ≠ j := by
    rintro rfl
    exact disjoint_left.mp (mem_chosen.mp hj).2.2 xq xu
  obtain ⟨y,yi,yj⟩ := h.cross.comparable a.step hi hj ne
  have pos := card_pos.mpr (show (trim C P i).Nonempty from ⟨_,yi⟩)
  have p := show (trim C P i).card = 1 by omega
  have sub := h.cross.compare_one a.step hi hj ne p
  refine ⟨sub,p,?_⟩
  by_contra! no
  obtain ⟨pj,qj⟩ := h.one_full size a.sub hj (by omega)
  have pos' := card_pos.mpr (show (trim C Q j).Nonempty from ⟨_,yj⟩)
  have iy : trim C P i = {y} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr yi) (by rw [p,card_singleton])).symm
  have jy : trim C Q j = {y} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr yj) (by rw [card_singleton]; omega)).symm
  have eqi := h.residual C (chosen_subset hi)
  have eqj := h.residual C (chosen_subset hj)
  rw [pi,qi,e2,iy,card_eq_zero.mp (show (trim C Q i).card = 0 by omega)] at eqi
  rw [pj,e1,qj,jy,card_eq_zero.mp (show (trim C P j).card = 0 by omega)] at eqj
  have xu' : x ∉ C \ U := fun k => (mem_sdiff.mp k).2 xu
  simp only [disp,val_sum_id,sum_singleton,sum_empty,sum_insert xt,sum_insert xu'] at eqi eqj
  have xy : x ≠ y := by
    rintro rfl
    exact (mem_sdiff.mp yi).2 xc
  exact xy (h.board.double _ (h.neg i (chosen_subset hi) xq)
    _ (h.pos i (chosen_subset hi) (mem_sdiff.mp yi).1) (by linear_combination -eqi + eqj))
private theorem High.singleton_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (one : (trim C P i).card + (trim C Q i).card ≤ 1) :
    localMass s P Q C U ≤ 1/4 := by
  by_cases empty : chosen s P Q C U = ∅
  · simp [localMass,empty,total]
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
  have p := (h.exterior size a hi one hj).2.1
  have sub (k : ι) (hk : k ∈ chosen s P Q C U) := (h.exterior size a hi one hk).1
  have rows := h.rows C U
  have cross := (h.cross.chosen C U).symm.pin_pos (fun k hk => (rows.disj k hk).symm) sub
  have b := cross.support_one (fun k hk => (rows.disj k hk).symm.mono_left sdiff_subset) (by
    intro k hk
    have := (h.exterior size a hi one hk).2.2
    rw [card_sdiff_of_subset (sub k hk),p]
    omega)
  rw [localMass,← total_symm]
  unfold total at *
  rw [sum_mass_strip sub (Y:=∅) (fun _ _ => empty_subset _),p]
  simp only [card_empty,sdiff_empty]
  rw [show mass 1 0 = 1/2 by norm_num [mass]]
  linarith
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}
private theorem High.both (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (hi' : i ∈ chosen s P Q C U)
    (p : (trim C P i).card = 1) (q : (trim C Q i).card = 1) :
    P i ∩ C = T ∧ Q i ∩ C = C \ U := by
  have pos := (mem_chosen.mp hi).2.1
  have neg := (mem_chosen.mp hi').2.negative
  have := card_le_card pos
  have := card_le_card neg
  have := card_sdiff_of_subset a.sub
  have := card_le_card a.sub
  have := a.size
  have := h.big i (chosen_subset hi)
  have := h.bal i (chosen_subset hi)
  have := trim_card C P i
  have := trim_card C Q i
  exact ⟨eq_of_subset_of_card_le pos (by omega),eq_of_subset_of_card_le neg (by omega)⟩
private theorem High.survivor (h : High A s P Q z) (size : C.card = 5) (a : Adjacent C T U)
    (hi : i ∈ chosen s P Q C T) (hj : j ∈ chosen s P Q C T) (ne : i ≠ j)
    (p : (trim C P i).card = 1) (q : (trim C Q i).card = 1)
    (r : trim C P j = trim C Q i) (t : trim C Q j = trim C P i)
    (hi' : i ∈ chosen s P Q C U) : localMass s P Q C U ≤ 1/4 := by
  have pj : (trim C P j).card = 1 := by rw [r,q]
  have qj : (trim C Q j).card = 1 := by rw [t,p]
  have stop : j ∉ chosen s P Q C U := by
    intro hj'
    obtain ⟨u,v⟩ := h.both size a hi hi' p q
    obtain ⟨w,x⟩ := h.both size a hj hj' pj qj
    exact ne ((h.rows C T).unique_small h.board hi hj p q pj qj
      (h.same_residual (chosen_subset hi) (chosen_subset hj) (u.trans w.symm) (v.trans x.symm)))
  have unique : chosen s P Q C U = {i} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hi',?_⟩
    intro k hk
    by_contra no
    have jk : j ≠ k := fun eq => stop (eq.symm ▸ hk)
    have sub := h.cross.compare_one a.step hj hk jk pj
    rw [r] at sub
    obtain ⟨x,hx,hy⟩ := h.cross.chosen C U k hk i hi' no
    exact disjoint_left.mp ((h.rows C U).disj k hk) hx (sub hy)
  norm_num [localMass,unique,total,p,q,mass]
private theorem High.opposite_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (pair : Opposite (chosen s P Q C T) (trim C P) (trim C Q)) :
    localMass s P Q C U ≤ 1/4 := by
  obtain ⟨i,hi,j,hj,ne,p,q,r,t⟩ := pair
  have pj : (trim C P j).card = 1 := by rw [r,q]
  have qj : (trim C Q j).card = 1 := by rw [t,p]
  by_cases si : i ∈ chosen s P Q C U
  · exact h.survivor size a hi hj ne p q r t si
  by_cases sj : j ∈ chosen s P Q C U
  · exact h.survivor size a hj hi ne.symm pj qj t.symm r.symm sj
  let X := trim C P i ∪ trim C P j
  have two : X.card = 2 := by
    unfold X
    rw [r,card_union_of_disjoint ((h.rows C T).disj i hi),p,q]
  have pin (k : ι) (hk : k ∈ chosen s P Q C U) : X ⊆ trim C Q k :=
    union_subset (h.cross.compare_one a.step hi hk (fun eq => si (eq.symm ▸ hk)) p)
      (h.cross.compare_one a.step hj hk (fun eq => sj (eq.symm ▸ hk)) pj)
  have rows := h.rows C U
  have cross := (h.cross.chosen C U).symm.pin_pos (fun k hk => (rows.disj k hk).symm) pin
  have b := cross.le_default (fun k hk => (rows.disj k hk).symm.mono_left sdiff_subset)
  rw [localMass,← total_symm]
  unfold total at *
  rw [sum_mass_strip pin (Y:=∅) (fun _ _ => empty_subset _),two]
  simp only [card_empty,sdiff_empty]
  rw [show mass 2 0 = 1/4 by norm_num [mass]]
  linarith
private theorem High.heavy_neighbor [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U)
    (heavy : 3/8 < localMass s P Q C T) : localMass s P Q C U ≤ 1/4 := by
  by_cases pair : Opposite (chosen s P Q C T) (trim C P) (trim C Q)
  · exact h.opposite_neighbor size a pair
  by_cases small : ∃ i ∈ chosen s P Q C T, (trim C P i).card + (trim C Q i).card ≤ 1
  · obtain ⟨i,hi,one⟩ := small
    exact h.singleton_neighbor size a hi one
  exact False.elim ((not_le.mpr heavy) ((h.cross.chosen C T).support_two (h.rows C T).disj
    (by intro i hi; by_contra! no; exact small ⟨i,hi,by omega⟩) pair))
private theorem High.adjacent [NeZero N] (h : High A s P Q z)
    (size : C.card = 5) (a : Adjacent C T U) :
    localMass s P Q C T + localMass s P Q C U ≤ 3/4 := by
  by_cases lo : 3/8 < localMass s P Q C T
  · linarith [h.heavy_neighbor size a lo,h.half a.lower size.le]
  by_cases hi : 3/8 < localMass s P Q C U
  · rw [← localMass_symm _ _ _ a.sub] at hi
    have other := h.symm.heavy_neighbor size a.rev hi
    rw [localMass_symm _ _ _ a.lower] at other
    linarith [h.half a.sub size.le]
  linarith
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A C T U D : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j : ι}
private theorem High.internal [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (sub : T ⊆ C) (heavy : 1/2 < localMass s P Q C T) :
    T.card = 3 ∧ ∃ i ∈ s, P i = T ∧ Q i = C \ T := by
  have small : ∃ i ∈ chosen s P Q C T, (trim C P i).card + (trim C Q i).card < 1 := by
    by_contra! no
    exact (not_le.mpr heavy) ((h.cross.chosen C T).support_one (h.rows C T).disj no)
  obtain ⟨i,hi,tiny⟩ := small
  have si := chosen_subset hi
  have := h.big i si
  have := h.bal i si
  have := (mem_chosen.mp hi).2.size sub
  have := trim_card C P i
  have := trim_card C Q i
  obtain ⟨p,q⟩ := h.fill sub hi (by omega)
  have pi : P i = T := (eq_of_subset_of_card_le inter_subset_left
    (show (P i).card ≤ (P i ∩ C).card by omega)).symm.trans p
  have qi : Q i = C \ T := (eq_of_subset_of_card_le inter_subset_left
    (show (Q i).card ≤ (Q i ∩ C).card by omega)).symm.trans q
  exact ⟨by rw [← pi]; omega,i,si,pi,qi⟩
private theorem High.forbidden [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (sub : T ⊆ C) (heavy : 1/2 < localMass s P Q C T)
    (small : D.card = 2) (below : D ⊆ T) : localMass s P Q C D = 0 := by
  obtain ⟨three,i,hi,pi,qi⟩ := h.internal size sub heavy
  apply localMass_zero
  intro j hj agree
  by_cases ne : j = i
  · subst j
    have := card_le_card agree.1
    rw [pi,inter_eq_left.mpr sub] at this
    omega
  obtain ⟨x,hx,hy⟩ := h.cross j hj i hi ne
  rw [qi] at hy
  exact (mem_sdiff.mp hy).2 (below (agree.1 (mem_inter.mpr ⟨hx,(mem_sdiff.mp hy).1⟩)))
private theorem disp_full (sub : T ⊆ C) :
    disp T (C \ T) = (∑ x ∈ T, x) + (∑ x ∈ T, x) - ∑ x ∈ C, x := by
  simp only [disp,val_sum_id]
  rw [← sum_sdiff (f:=fun x => x) sub]
  abel
private theorem High.unique_forbidden [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    (st : T ⊆ C) (su : U ⊆ C)
    (ht : 1/2 < localMass s P Q C T) (hu : 1/2 < localMass s P Q C U)
    (small : D.card = 2) (dt : D ⊆ T) (du : D ⊆ U) : T = U := by
  obtain ⟨t,i,hi,pi,qi⟩ := h.internal size st ht
  obtain ⟨u,j,hj,pj,qj⟩ := h.internal size su hu
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (T \ D).card = 1 by rw [card_sdiff_of_subset dt,t,small])
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (U \ D).card = 1 by rw [card_sdiff_of_subset du,u,small])
  have tx : x ∈ T := (mem_sdiff.mp (show x ∈ T \ D by simp [hx])).1
  have uy : y ∈ U := (mem_sdiff.mp (show y ∈ U \ D by simp [hy])).1
  have eq := (h.shift i hi).trans (h.shift j hj).symm
  rw [pi,qi,pj,qj,disp_full st,disp_full su,← sum_sdiff (f:=fun x => x) dt,
    ← sum_sdiff (f:=fun x => x) du,hx,hy,sum_singleton,sum_singleton] at eq
  have xy := h.board.double x (h.pos i hi (by rw [pi]; exact tx))
    y (h.pos j hj (by rw [pj]; exact uy)) (by linear_combination eq)
  rw [← sdiff_union_of_subset dt,← sdiff_union_of_subset du,hx,hy,xy]
private theorem sum_half_of_compensation {β : Type*} (V : Finset β) (f : β → ℚ)
    (bound : ∀ T ∈ V, f T ≤ 1) (count : (V.filter (fun T => 1/2 < f T)).card ≤
      (V.filter (fun T => f T = 0)).card) : ∑ T ∈ V, f T ≤ V.card / 2 := by
  have le : ∑ T ∈ V, f T ≤ ∑ T ∈ V, (1 + ind (1/2 < f T) - ind (f T = 0))/2 := by
    apply sum_le_sum
    intro T ht
    by_cases zero : f T = 0
    · norm_num [zero,ind]
    by_cases big : 1/2 < f T
    · rw [ind_true big,ind_false zero]
      linarith [bound T ht]
    · rw [ind_false big,ind_false zero]
      linarith
  rw [← sum_div,sum_sub_distrib,sum_add_distrib,sum_ind_eq,sum_ind_eq,sum_const,nsmul_eq_mul] at le
  have cast : ((V.filter (fun T => 1/2 < f T)).card : ℚ) ≤
      (V.filter (fun T => f T = 0)).card := by exact_mod_cast count
  linarith
private theorem High.six [NeZero N] (h : High A s P Q z) (size : C.card = 6)
    {V : Finset (Finset (ZMod N))} (sub : ∀ T ∈ V, T ⊆ C)
    (pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T) :
    ∑ T ∈ V, localMass s P Q C T ≤ V.card / 2 := by
  apply sum_half_of_compensation
  · exact fun T _ => (h.cross.chosen C T).le_default (h.rows C T).disj
  let W := V.filter (fun T => 1/2 < localMass s P Q C T)
  have exists_good (T : Finset (ZMod N)) (ht : T ∈ W) :
      ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    obtain ⟨tv,big⟩ := mem_filter.mp ht
    exact pair T tv (h.internal size (sub T tv) big).1
  choose! g good using exists_good
  apply card_le_card_of_injOn g
  · intro T ht
    obtain ⟨tv,big⟩ := mem_filter.mp ht
    obtain ⟨dv,two,below⟩ := good T ht
    exact mem_filter.mpr ⟨dv,h.forbidden size (sub T tv) big two below⟩
  · intro T ht U hu same
    obtain ⟨tv,bt⟩ := mem_filter.mp ht
    obtain ⟨uv,bu⟩ := mem_filter.mp hu
    obtain ⟨_,two,dt⟩ := good T ht
    exact h.unique_forbidden size (sub T tv) (sub U uv) bt bu two dt
      (by rw [same]; exact (good U hu).2.2)
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*}
private def Meets (s : Finset ι) (P Q : ι → Finset α) (X Y : Finset α) : Prop :=
  ∀ i ∈ s, (¬ Disjoint X (Q i)) ∧ (¬ Disjoint Y (P i))
private def Test (T X Y : Finset α) : Prop := ¬ X ⊆ T ∧ ¬ Disjoint Y T
variable [DecidableEq α] {s : Finset ι} {P Q : ι → Finset α} {C T X Y : Finset α}
variable {V : Finset (Finset α)} {i : ι}
private def Cover (s : Finset ι) (P Q : ι → Finset α) (C : Finset α)
    (V : Finset (Finset α)) : Prop :=
  ∀ T ⊆ C, ∀ i ∈ s, Matches C T (P i) (Q i) → T ∈ V
omit [DecidableEq α] in
private theorem Meets.symm (h : Meets s P Q X Y) : Meets s Q P Y X :=
  fun i hi => (h i hi).symm
private theorem Meets.test (h : Meets s P Q X Y) (sub : Y ⊆ C)
    (hi : i ∈ s) (mat : Matches C T (P i) (Q i)) : Test T X Y := by
  obtain ⟨x,hx,xq⟩ := not_disjoint_iff.mp (h i hi).1
  obtain ⟨y,hy,yp⟩ := not_disjoint_iff.mp (h i hi).2
  exact ⟨fun no => disjoint_left.mp mat.2 xq (no hx),
    not_disjoint_iff.mpr ⟨y,hy,mat.1 (mem_inter.mpr ⟨yp,sub hy⟩)⟩⟩
private theorem Cover.sum (h : Cover s P Q C V) (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) :
    2^C.card * total s P Q ≤ ∑ T ∈ V, localMass s P Q C T := by
  rw [← cube_split hd C]
  let W := C.powerset ∪ V
  have one : ∑ T ∈ C.powerset, localMass s P Q C T ≤ ∑ T ∈ W, localMass s P Q C T :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => localMass_nonneg _ _ _ _ _)
  apply le_trans one
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro T ht no
  apply localMass_zero
  intro i hi mat
  exact no (h T (mem_powerset.mp ((mem_union.mp ht).resolve_right no)) i hi mat)
private theorem sum_cons_le {β : Type*} [DecidableEq β] (y : β) (Y : Finset β)
    {f : β → ℚ} (nonneg : ∀ x, 0 ≤ f x) {b : ℚ} (h : ∑ x ∈ Y, f x ≤ b) :
    ∑ x ∈ insert y Y, f x ≤ f y + b := by
  by_cases mem : y ∈ Y
  · rw [insert_eq_of_mem mem]
    exact h.trans (le_add_of_nonneg_left (nonneg y))
  · rw [sum_insert mem]
    exact add_le_add_right h _
private theorem card_cons_le {β : Type*} [DecidableEq β] (y : β) (Y : Finset β)
    {n : ℕ} (h : Y.card ≤ n) : (insert y Y).card ≤ n+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right h _)
private theorem eq4 {a b c d : α} {T : Finset α} (sub : T ⊆ {a,b,c,d}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only
private theorem eq5 {a b c d e : α} {T : Finset α} (sub : T ⊆ {a,b,c,d,e}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d,e} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) ∧ (e ∈ T ↔ e ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd,he⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only
private theorem eq6 {a b c d e f : α} {T : Finset α} (sub : T ⊆ {a,b,c,d,e,f}) (S : Finset α) :
    T = S ↔ S ⊆ {a,b,c,d,e,f} ∧
      (a ∈ T ↔ a ∈ S) ∧ (b ∈ T ↔ b ∈ S) ∧ (c ∈ T ↔ c ∈ S) ∧ (d ∈ T ↔ d ∈ S) ∧ (e ∈ T ↔ e ∈ S) ∧ (f ∈ T ↔ f ∈ S) := by
  constructor
  · rintro rfl
    simp [sub]
  · rintro ⟨ss,ha,hb,hc,hd,he,hf⟩
    ext x
    have := @sub x
    have := @ss x
    simp only [mem_insert, mem_singleton] at *
    grind only
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}
set_option maxHeartbeats 1500000 in
private theorem cover_one {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d}) :
    Cover s P Q {a,b,c,d}
      {{c},{d},{a,c},{a,d},{b,c},{b,d},{c,d},{a,c,d},{b,c,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq4 sub] at t0 ⊢
  simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cdab {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,b}) :
    Cover s P Q {a,b,c,d}
      {{a,c},{a,d},{b,c},{b,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq4 sub] at t0 t1 ⊢
  simp [ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d}) :
    Cover s P Q {a,b,c,d,e}
      {{d},{a,c},{a,d},{b,d},{c,d},{d,e},{a,c,d},{a,d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cdae {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,e}) :
    Cover s P Q {a,b,c,d,e}
      {{a,c},{a,d},{c,e},{d,e},{a,c,e},{a,d,e},{b,c,e},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_ceaf {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{a,d},{c,f},{d,f},{a,c,d},{a,c,f},{a,d,e},{a,d,f},{b,c,f},{b,d,f},{c,d,f},{d,e,f},{a,c,d,f},{a,d,e,f},{b,c,d,f},{b,d,e,f}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}
set_option maxHeartbeats 1500000 in
private theorem High.cap_cdab [NeZero N] (h : High A s P Q z)
    {a b c d : ZMod N} (letters : Four a b c d)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,b}) :
    total s P Q ≤ 1/8 := by
  have bound : 2^(#({a,b,c,d} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d} {a,c} +
        localMass s P Q {a,b,c,d} {a,d} +
        localMass s P Q {a,b,c,d} {b,c} +
        localMass s P Q {a,b,c,d} {b,d} := by
    apply le_trans ((cover_cdab letters r0 r1).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨ab,ac,ad,bc,bd,cd⟩
  have size : (#({a,b,c,d} : Finset _)) = 4 := by simp [ab,ac,ad,bc,bd,cd]
  have s0 := h.half (C:={a,b,c,d}) (T:={a,c}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s1 := h.half (C:={a,b,c,d}) (T:={a,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s2 := h.half (C:={a,b,c,d}) (T:={b,c}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s3 := h.half (C:={a,b,c,d}) (T:={b,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d}) :
    total s P Q ≤ 1/8 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {d} +
        localMass s P Q {a,b,c,d,e} {a,c} +
        localMass s P Q {a,b,c,d,e} {a,d} +
        localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {c,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,c,d} +
        localMass s P Q {a,b,c,d,e} {a,d,e} +
        localMass s P Q {a,b,c,d,e} {b,c,d} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cead letters r0 r1).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have p0 := h.adjacent (T:={d}) (U:={d,e}) size
    ⟨by simp [singleton_subset_iff],by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [de]⟩
  have p1 := h.adjacent (T:={a,c}) (U:={a,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ac,ad,cd]⟩
  have p2 := h.adjacent (T:={a,d}) (U:={a,d,e}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ad,ae,de]⟩
  have p3 := h.adjacent (T:={c,d}) (U:={b,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [bc,bd,cd]⟩
  have p4 := h.adjacent (T:={b,d}) (U:={b,d,e}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [bd,be,de]⟩
  rw [size] at bound
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cdae [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,d} {a,e}) :
    total s P Q ≤ 1/8 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {a,c} +
        localMass s P Q {a,b,c,d,e} {a,d} +
        localMass s P Q {a,b,c,d,e} {c,e} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,c,e} +
        localMass s P Q {a,b,c,d,e} {a,d,e} +
        localMass s P Q {a,b,c,d,e} {b,c,e} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cdae letters r0 r1).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have s0 := h.half (C:={a,b,c,d,e}) (T:={a,c}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s1 := h.half (C:={a,b,c,d,e}) (T:={a,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s2 := h.half (C:={a,b,c,d,e}) (T:={c,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s3 := h.half (C:={a,b,c,d,e}) (T:={d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s4 := h.half (C:={a,b,c,d,e}) (T:={a,c,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s5 := h.half (C:={a,b,c,d,e}) (T:={a,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s6 := h.half (C:={a,b,c,d,e}) (T:={b,c,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s7 := h.half (C:={a,b,c,d,e}) (T:={b,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_ceaf [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f}) :
    total s P Q ≤ 1/8 := by
  let V : Finset (Finset (ZMod N)) :=
    {{a,c},{a,d},{c,f},{d,f},{a,c,d},{a,c,f},{a,d,e},{a,d,f},{b,c,f},{b,d,f},{c,d,f},{d,e,f},{a,c,d,f},{a,d,e,f},{b,c,d,f},{b,d,e,f}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_ceaf letters r0 r1).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ac] at three
    · simp [ad] at three
    · simp [cf] at three
    · simp [df] at three
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,d},by simp [V],card_pair ad,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,d},by simp [V],card_pair ad,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{c,f},by simp [V],card_pair cf,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{d,f},by simp [V],card_pair df,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{c,f},by simp [V],card_pair cf,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{d,f},by simp [V],card_pair df,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · simp [ac,ad,af,cd,cf,df] at three
    · simp [ad,ae,af,de,df,ef] at three
    · simp [bc,bd,bf,cd,cf,df] at three
    · simp [bd,be,bf,de,df,ef] at three
  have count : V.card ≤ 16 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 16 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}
set_option maxHeartbeats 1500000 in
private theorem cover_cead_acbe {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {a,c} {b,e}) :
    Cover s P Q {a,b,c,d,e}
      {{b,d},{d,e},{a,d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead_adbe {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {a,d} {b,e}) :
    Cover s P Q {a,b,c,d,e}
      {{b,d},{d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead_bdae {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {b,d} {a,e}) :
    Cover s P Q {a,b,c,d,e}
      {{a,c},{a,d},{d,e},{a,c,d},{a,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead_cdbe {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {c,d} {b,e}) :
    Cover s P Q {a,b,c,d,e}
      {{b,d},{d,e},{a,d,e},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead_debc {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,e} {b,c}) :
    Cover s P Q {a,b,c,d,e}
      {{a,c},{b,d},{c,d},{a,c,d},{b,c,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq5 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de,ab.symm,ac.symm,ad.symm,ae.symm,bc.symm,bd.symm,be.symm,cd.symm,ce.symm,de.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead_dfac {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {a,c}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{a,d},{c,d},{a,c,d},{a,c,f},{a,d,e},{b,c,d}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead_dfae {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {a,e}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{a,d},{d,e},{a,c,d},{a,c,f},{a,d,e},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead_dfbc {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {b,c}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,c},{b,d},{c,d},{a,c,d},{a,c,f},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_cead_dfbe {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {b,e}) :
    Cover s P Q {a,b,c,d,e,f}
      {{b,d},{d,e},{a,d,e},{b,c,d},{b,d,e}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only
set_option maxHeartbeats 1500000 in
private theorem cover_ceaf_dfbe {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f})
    (r2 : Meets s P Q {d,f} {b,e}) :
    Cover s P Q {a,b,c,d,e,f}
      {{a,d,e},{b,c,f}} := by
  intro T sub i hi mat
  have t0 := r0.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t1 := r1.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  have t2 := r2.test (C:={a,b,c,d,e,f}) (by simp [insert_subset_iff,singleton_subset_iff]) hi mat
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  simp only [Test,insert_subset_iff,singleton_subset_iff,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,eq6 sub] at t0 t1 t2 ⊢
  simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  grind (splits := 24) only
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {A : Finset (ZMod N)}
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_acbe [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {a,c} {b,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,d,e} +
        localMass s P Q {a,b,c,d,e} {b,c,d} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cead_acbe letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have p0 := h.adjacent (T:={b,d}) (U:={b,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [bc,bd,cd]⟩
  have p1 := h.adjacent (T:={d,e}) (U:={a,d,e}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ad,ae,de]⟩
  have s0 := h.half (C:={a,b,c,d,e}) (T:={b,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_adbe [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {a,d} {b,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {b,c,d} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cead_adbe letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have s0 := h.half (C:={a,b,c,d,e}) (T:={b,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s1 := h.half (C:={a,b,c,d,e}) (T:={d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s2 := h.half (C:={a,b,c,d,e}) (T:={b,c,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s3 := h.half (C:={a,b,c,d,e}) (T:={b,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_bdae [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {b,d} {a,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {a,c} +
        localMass s P Q {a,b,c,d,e} {a,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,c,d} +
        localMass s P Q {a,b,c,d,e} {a,d,e} := by
    apply le_trans ((cover_cead_bdae letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have p0 := h.adjacent (T:={a,c}) (U:={a,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ac,ad,cd]⟩
  have p1 := h.adjacent (T:={a,d}) (U:={a,d,e}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ad,ae,de]⟩
  have s0 := h.half (C:={a,b,c,d,e}) (T:={d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_cdbe [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {c,d} {b,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {d,e} +
        localMass s P Q {a,b,c,d,e} {a,d,e} +
        localMass s P Q {a,b,c,d,e} {b,d,e} := by
    apply le_trans ((cover_cead_cdbe letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have s0 := h.half (C:={a,b,c,d,e}) (T:={b,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s1 := h.half (C:={a,b,c,d,e}) (T:={d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s2 := h.half (C:={a,b,c,d,e}) (T:={a,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  have s3 := h.half (C:={a,b,c,d,e}) (T:={b,d,e}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_debc [NeZero N] (h : High A s P Q z)
    {a b c d e : ZMod N} (letters : Five a b c d e)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,e} {b,c}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e} {a,c} +
        localMass s P Q {a,b,c,d,e} {b,d} +
        localMass s P Q {a,b,c,d,e} {c,d} +
        localMass s P Q {a,b,c,d,e} {a,c,d} +
        localMass s P Q {a,b,c,d,e} {b,c,d} := by
    apply le_trans ((cover_cead_debc letters r0 r1 r2).sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩
  have size : (#({a,b,c,d,e} : Finset _)) = 5 := by simp [ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  have p0 := h.adjacent (T:={a,c}) (U:={a,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [ac,ad,cd]⟩
  have p1 := h.adjacent (T:={b,d}) (U:={b,c,d}) size
    ⟨by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp only [insert_subset_iff,singleton_subset_iff]; simp,by simp [bc,bd,cd]⟩
  have s0 := h.half (C:={a,b,c,d,e}) (T:={c,d}) (by simp only [insert_subset_iff,singleton_subset_iff]; simp) (by omega)
  rw [size] at bound
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_dfac [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {a,c}) :
    total s P Q ≤ 1/16 := by
  let V : Finset (Finset (ZMod N)) :=
    {{a,c},{a,d},{c,d},{a,c,d},{a,c,f},{a,d,e},{b,c,d}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_cead_dfac letters r0 r1 r2).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ac] at three
    · simp [ad] at three
    · simp [cd] at three
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,d},by simp [V],card_pair ad,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{c,d},by simp [V],card_pair cd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  have count : V.card ≤ 7 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 7 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_dfae [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {a,e}) :
    total s P Q ≤ 1/16 := by
  let V : Finset (Finset (ZMod N)) :=
    {{a,c},{a,d},{d,e},{a,c,d},{a,c,f},{a,d,e},{b,d,e}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_cead_dfae letters r0 r1 r2).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ac] at three
    · simp [ad] at three
    · simp [de] at three
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,d},by simp [V],card_pair ad,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{d,e},by simp [V],card_pair de,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  have count : V.card ≤ 7 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 7 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_dfbc [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {b,c}) :
    total s P Q ≤ 1/16 := by
  let V : Finset (Finset (ZMod N)) :=
    {{a,c},{b,d},{c,d},{a,c,d},{a,c,f},{b,c,d},{b,d,e}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_cead_dfbc letters r0 r1 r2).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [ac] at three
    · simp [bd] at three
    · simp [cd] at three
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{a,c},by simp [V],card_pair ac,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{b,d},by simp [V],card_pair bd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{b,d},by simp [V],card_pair bd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  have count : V.card ≤ 7 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 7 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_cead_dfbe [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,d})
    (r2 : Meets s P Q {d,f} {b,e}) :
    total s P Q ≤ 1/16 := by
  let V : Finset (Finset (ZMod N)) :=
    {{b,d},{d,e},{a,d,e},{b,c,d},{b,d,e}}
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤ ∑ T ∈ V, localMass s P Q {a,b,c,d,e,f} T :=
    (cover_cead_dfbe letters r0 r1 r2).sum h.disj
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have sub : ∀ T ∈ V, T ⊆ {a,b,c,d,e,f} := by
    intro T ht
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;>
      simp [insert_subset_iff,singleton_subset_iff]
  have pair : ∀ T ∈ V, T.card = 3 → ∃ D ∈ V, D.card = 2 ∧ D ⊆ T := by
    intro T ht three
    simp only [V,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · simp [bd] at three
    · simp [de] at three
    · exact ⟨{d,e},by simp [V],card_pair de,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{b,d},by simp [V],card_pair bd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
    · exact ⟨{b,d},by simp [V],card_pair bd,by simp only [insert_subset_iff,singleton_subset_iff]; simp⟩
  have count : V.card ≤ 5 := by
    unfold V
    repeat' apply card_cons_le
    simp
  have cast : (V.card : ℚ) ≤ 5 := by exact_mod_cast count
  have estimate := bound.trans (h.six size sub pair)
  rw [size] at estimate
  linarith
set_option maxHeartbeats 1500000 in
private theorem High.cap_ceaf_dfbe [NeZero N] (h : High A s P Q z)
    {a b c d e f : ZMod N} (letters : Six a b c d e f)
    (r0 : Meets s P Q {a,b} {c,d})
    (r1 : Meets s P Q {c,e} {a,f})
    (r2 : Meets s P Q {d,f} {b,e}) :
    total s P Q ≤ 1/16 := by
  have bound : 2^(#({a,b,c,d,e,f} : Finset _)) * total s P Q ≤
      localMass s P Q {a,b,c,d,e,f} {a,d,e} +
        localMass s P Q {a,b,c,d,e,f} {b,c,f} := by
    apply le_trans ((cover_ceaf_dfbe letters r0 r1 r2).sum h.disj)
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q _)
    exact le_of_eq (sum_singleton _ _)
  rcases letters with ⟨⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩,af,bf,cf,df,ef⟩
  have size : (#({a,b,c,d,e,f} : Finset _)) = 6 := by simp [ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef]
  have s0 : localMass s P Q {a,b,c,d,e,f} {a,d,e} ≤ 1 :=
    (h.cross.chosen _ _).le_default (h.rows _ _).disj
  have s1 : localMass s P Q {a,b,c,d,e,f} {b,c,f} ≤ 1 :=
    (h.cross.chosen _ _).le_default (h.rows _ _).disj
  rw [size] at bound
  linarith
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j k : ι}
private theorem Pairs.two (h : Pairs A s P Q z) (high : High A t P Q z)
    (meet : ∀ i ∈ s, Meets t P Q (P i) (Q i)) (size : 2 ≤ s.card) : total t P Q ≤ 1/8 := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp size
  have mi := meet i hi
  have mj := meet j hj
  by_cases q : Disjoint (Q i) (Q j)
  case neg =>
    obtain ⟨a,b,c,d,e,l,pi,qi,pj,qj⟩ := h.shared hi hj ne q
    rw [pi,qi] at mi
    rw [pj,qj] at mj
    exact high.cap_cead l mi mj
  by_cases p : Disjoint (P i) (P j)
  case neg =>
    obtain ⟨a,b,c,d,e,l,qi,pi,qj,pj⟩ := h.symm.shared hi hj ne p
    rw [pi,qi] at mi
    rw [pj,qj] at mj
    rw [← total_symm]
    exact high.symm.cap_cead l mi.symm mj.symm
  obtain ⟨a,b,c,d,e,f,one,two,pi,qi,pj,qj⟩ := h.label hi hj ne
  rw [pi,qi] at mi
  rw [pj,qj] at mj
  simp only [pi,qi,pj,qj,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at p q
  by_cases ed : e = d
  · subst e
    by_cases fb : f = b
    · subst f
      exact high.cap_cdab one mi mj
    have letters : Five a b c d f := by unfold Five Four at *; grind only
    exact high.cap_cdae letters mi mj
  by_cases fb : f = b
  · subst f
    have letters : Five c d a b e := by unfold Five Four at *; grind only
    rw [← total_symm]
    exact high.symm.cap_cdae letters mi.symm mj.symm
  have letters : Six a b c d e f := by unfold Six Five Four at *; grind only
  exact high.cap_ceaf letters mi mj
private theorem Pairs.three_shared (h : Pairs A s P Q z) (high : High A t P Q z)
    (meet : ∀ i ∈ s, Meets t P Q (P i) (Q i)) (size : 3 ≤ s.card)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) (share : ¬ Disjoint (Q i) (Q j)) :
    total t P Q ≤ 1/16 := by
  classical
  have third : ∃ k ∈ s, i ≠ k ∧ j ≠ k := by
    by_contra! no
    have sub : s ⊆ {i,j} := by
      intro k hk
      by_cases eq : i = k
      · simp [eq]
      · simp [no k hk eq]
    have := card_le_card sub
    rw [card_pair ne] at this
    omega
  obtain ⟨k,hk,ik,jk⟩ := third
  obtain ⟨a,b,c,d,e,l,pi,qi,pj,qj⟩ := h.shared hi hj ne share
  have mi := meet i hi
  have mj := meet j hj
  have mk := meet k hk
  rw [pi,qi] at mi
  rw [pj,qj] at mj
  have choices := third_shared l (h.left k hk) (h.right k hk) (h.disj k hk)
    (by rw [← pi,← qi]; exact h.clash hi hk ik)
    (by rw [← pj,← qj]; exact h.clash hj hk jk)
  rcases choices with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨dk,dis,other⟩
  · rw [p,q] at mk; exact high.cap_cead_acbe l mi mj mk
  · rw [p,q] at mk; exact high.cap_cead_adbe l mi mj mk
  · rw [p,q] at mk; exact high.cap_cead_bdae l mi mj mk
  · rw [p,q] at mk; exact high.cap_cead_cdbe l mi mj mk
  · rw [p,q] at mk; exact high.cap_cead_debc l mi mj mk
  obtain ⟨f,df,p⟩ := pair_of_member (h.left k hk) dk
  rw [p] at mk dis
  have six : Six a b c d e f := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton] at dis
    unfold Six
    grind only
  rcases other with q | q | q | q
  · rw [q] at mk; exact high.cap_cead_dfac six mi mj mk
  · rw [q] at mk; exact high.cap_cead_dfae six mi mj mk
  · rw [q] at mk; exact high.cap_cead_dfbc six mi mj mk
  · rw [q] at mk; exact high.cap_cead_dfbe six mi mj mk
private theorem Pairs.three (h : Pairs A s P Q z) (high : High A t P Q z)
    (meet : ∀ i ∈ s, Meets t P Q (P i) (Q i)) (size : 3 ≤ s.card) : total t P Q ≤ 1/16 := by
  by_cases qs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Q i) (Q j)
  case neg =>
    push Not at qs
    obtain ⟨i,hi,j,hj,ne,q⟩ := qs
    exact h.three_shared high meet size hi hj ne q
  by_cases ps : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j)
  case neg =>
    push Not at ps
    obtain ⟨i,hi,j,hj,ne,p⟩ := ps
    rw [← total_symm]
    exact h.symm.three_shared high.symm (fun r hr => (meet r hr).symm) size hi hj ne p
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp size
  obtain ⟨a,b,c,d,e,f,one,two,pi,qi,pj,qj⟩ := h.label hi hj ij
  have pik := ps i hi k hk ik
  have pjk := ps j hj k hk jk
  have qik := qs i hi k hk ik
  have qjk := qs j hj k hk jk
  have pij := ps i hi j hj ij
  have qij := qs i hi j hj ij
  have ci := h.clash hi hk ik
  have cj := h.clash hj hk jk
  obtain ⟨x,y,xy,pk⟩ := card_eq_two.mp (h.left k hk)
  obtain ⟨u,v,uv,qk⟩ := card_eq_two.mp (h.right k hk)
  simp only [pi,qi,pj,qj,pk,qk,Clash,disjoint_insert_left,disjoint_singleton_left,
    mem_insert,mem_singleton,Four] at pik pjk qik qjk pij qij ci cj one two
  have whole : Six a b c d e f ∧ ({x,y} : Finset _) = {d,f} ∧ ({u,v} : Finset _) = {b,e} := by
    simp only [Six,Five,Four,pair_eq_or]
    grind (splits := 20) only
  have mi := meet i hi
  have mj := meet j hj
  have mk := meet k hk
  rw [pi,qi] at mi
  rw [pj,qj] at mj
  rw [pk,qk,whole.2.1,whole.2.2] at mk
  exact high.cap_ceaf_dfbe whole.1 mi mj mk
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private def higher (s : Finset ι) (P : ι → Finset (ZMod N)) : Finset ι :=
  s.filter (fun i => (P i).card ≠ 2)
private theorem Fixed.higher (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card)
    (big : ∀ i ∈ s, 2 ≤ (P i).card) : High A (SignedRows.higher s P) P Q z where
  toFixed := h.mono (filter_subset _ _)
  board := board
  bal i hi := bal i (mem_filter.mp hi).1
  big i hi := by
    obtain ⟨si,ne⟩ := mem_filter.mp hi
    have := big i si
    omega
private theorem Fixed.meets (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) :
    ∀ i ∈ rankRows s P 2, Meets (SignedRows.higher s P) P Q (P i) (Q i) := by
  intro i hi j hj
  obtain ⟨si,eq⟩ := mem_filter.mp hi
  obtain ⟨sj,ne⟩ := mem_filter.mp hj
  have ij : i ≠ j := by rintro rfl; exact ne eq
  have hc := h.crossing_of_balanced board.valid bal
  exact ⟨not_disjoint_iff.mpr (hc i si j sj ij),not_disjoint_iff.mpr (hc.symm i si j sj ij)⟩
private theorem total_higher (bal : ∀ i ∈ s, (P i).card = (Q i).card) :
    total s P Q = (rankRows s P 2).card / 16 + total (higher s P) P Q := by
  unfold total rankRows higher
  rw [← sum_filter_add_sum_filter_not s (fun i => (P i).card = 2)]
  congr 1
  have eq : ∀ i ∈ s.filter (fun i => (P i).card = 2), mass (P i).card (Q i).card = 1/16 := by
    intro i hi
    obtain ⟨si,two⟩ := mem_filter.mp hi
    rw [← bal i si,two]
    norm_num [mass]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  ring
private theorem Fixed.balanced_multiple [NeZero N] (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card)
    (multiple : 2 ≤ (rankRows s P 2).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 1/4 := by
  have pairs := h.pairs board bal
  have high := h.higher board bal big
  have meet := h.meets board bal
  have count := pairs.count
  change total s P Q ≤ 1/4
  rw [total_higher bal]
  by_cases two : (rankRows s P 2).card = 2
  · have := pairs.two high meet multiple
    rw [two]
    push_cast
    linarith
  have three : (rankRows s P 2).card = 3 := by omega
  have := pairs.three high meet three.ge
  rw [three]
  push_cast
  linarith
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {α ι : Type*}
private def marksA (s : Finset ι) (P Q : ι → Finset α) (n : ι → ℕ) :=
  (small22 s P Q).filter (fun i => n i = 3)
private def marksB (s : Finset ι) (P Q : ι → Finset α) :=
  s.filter (fun i => (P i).card + (Q i).card = 3)
private def HasC (s : Finset ι) (P Q : ι → Finset α) : Prop :=
  ∃ i ∈ s, (P i).card = 1 ∧ (Q i).card = 1
private def score (s : Finset ι) (P Q : ι → Finset α) : ℚ := 64 * total s P Q - 20
section
variable {s : Finset ι} {P Q : ι → Finset α} {n : ι → ℕ} {i : ι}
private theorem mem_A : i ∈ marksA s P Q n ↔
    i ∈ s ∧ (P i).card = 2 ∧ (Q i).card = 2 ∧ n i = 3 := by
  simp only [marksA,small22,mem_filter,and_assoc]
private theorem mem_B : i ∈ marksB s P Q ↔ i ∈ s ∧ (P i).card + (Q i).card = 3 :=
  mem_filter
private theorem marksA_symm (s : Finset ι) (P Q : ι → Finset α) (n : ι → ℕ) :
    marksA s Q P n = marksA s P Q n := by ext; simp only [mem_A]; tauto
private theorem marksB_symm (s : Finset ι) (P Q : ι → Finset α) :
    marksB s Q P = marksB s P Q := by ext; simp only [mem_B,add_comm]
private theorem hasC_symm (s : Finset ι) (P Q : ι → Finset α) :
    HasC s Q P ↔ HasC s P Q := by simp only [HasC,and_comm]
private theorem score_symm (s : Finset ι) (P Q : ι → Finset α) :
    score s Q P = score s P Q := by rw [score,total_symm,score]
end
variable {N : ℕ} {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}
private structure Cell (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Rows A s P Q where
  board : Board A
  cross : Crossing s P Q
  rank : ∀ i ∈ s, 3 ≤ n i
  lp : ∀ i ∈ s, (P i).card + 1 ≤ n i
  lq : ∀ i ∈ s, (Q i).card + 1 ≤ n i
  lower : ∀ i ∈ s, 2*n i ≤ (P i).card + (Q i).card + 4
  full : ∃ z, ∀ i ∈ s, 2*n i = (P i).card + (Q i).card + 4 → disp (P i) (Q i) = z
private theorem Cell.symm (h : Cell A s P Q n) : Cell A s Q P n where
  pos := h.neg
  neg := h.pos
  disj i hi := (h.disj i hi).symm
  inj i hi j hj p q := h.inj i hi j hj q p
  board := h.board
  cross := h.cross.symm
  rank := h.rank
  lp := h.lq
  lq := h.lp
  lower i hi := by rw [add_comm (Q i).card]; exact h.lower i hi
  full := by
    obtain ⟨z,f⟩ := h.full
    refine ⟨-z,?_⟩
    intro i hi eq
    rw [add_comm (Q i).card] at eq
    rw [← f _ hi eq]
    exact (neg_sub _ _).symm
private theorem Cell.B_size (h : Cell A s P Q n) (hi : i ∈ marksB s P Q) :
    n i = 3 ∧ (((P i).card = 2 ∧ (Q i).card = 1) ∨ ((P i).card = 1 ∧ (Q i).card = 2)) := by
  obtain ⟨si,e⟩ := mem_B.mp hi
  have := h.rank i si
  have := h.lower i si
  have := h.lp i si
  have := h.lq i si
  omega
private theorem Cell.support (h : Cell A s P Q n) (hi : i ∈ s) :
    2 ≤ (P i).card + (Q i).card := by
  have := h.rank i hi
  have := h.lower i hi
  omega
private theorem Cell.unique_C (h : Cell A s P Q n) (hi : i ∈ s) (hj : j ∈ s)
    (pi : (P i).card = 1) (qi : (Q i).card = 1)
    (pj : (P j).card = 1) (qj : (Q j).card = 1) : i = j := by
  obtain ⟨z,f⟩ := h.full
  have := h.rank i hi
  have := h.lower i hi
  have := h.rank j hj
  have := h.lower j hj
  exact h.toRows.unique_small h.board hi hj pi qi pj qj
    ((f _ hi (by omega)).trans (f _ hj (by omega)).symm)
private theorem Cell.basic [NeZero N] (h : Cell A s P Q n) : SignedRows.score s P Q ≤ 4 := by
  have bound := h.cross.support_two h.disj (fun _ hi => h.support hi)
    (no_opposite_of_unique (fun _ hi _ hj => h.unique_C hi hj))
  unfold SignedRows.score
  linarith
private theorem Cell.A_count (h : Cell A s P Q n) (fixed : Fixed A (marksA s P Q n) P Q z) :
    (marksA s P Q n).card ≤ 3 :=
  (show Pairs A (marksA s P Q n) P Q z from
    ⟨fixed,h.board,fun _ hi => (mem_A.mp hi).2.1,fun _ hi => (mem_A.mp hi).2.2.1⟩).count
private theorem Cell.A_cost [NeZero N] (h : Cell A s P Q n) : (marksA s P Q n).card ≤ 6 := by
  have sub : marksA s P Q n ⊆ s := fun _ hi => (mem_A.mp hi).1
  have bound := bollobas (fun i hi => h.disj i (sub hi)) (h.cross.mono sub)
  have eq (i : ι) (hi : i ∈ marksA s P Q n) : cost (P i).card (Q i).card = 1/6 := by
    obtain ⟨_,p,q,_⟩ := mem_A.mp hi
    norm_num [p,q,cost,Nat.choose]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at bound
  have : ((marksA s P Q n).card : ℚ) ≤ 6 := by linarith
  exact_mod_cast this
private theorem Cell.score_marked [NeZero N] (h : Cell A s P Q n)
    (big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card)
    (fixed : Fixed A t P Q z) (sub : t ⊆ small22 s P Q) :
    SignedRows.score s P Q ≤ ((small22 s P Q).card : ℚ) - t.card := by
  have bound := mass_s4 h.toRows h.board h.cross big fixed sub
  unfold SignedRows.score total
  linarith
private theorem Cell.score_large [NeZero N] (h : Cell A s P Q n)
    (big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card) :
    SignedRows.score s P Q ≤ (marksA s P Q n).card := by
  obtain ⟨z,f⟩ := h.full
  let t := (small22 s P Q).filter (fun i => n i ≠ 3)
  have sub : t ⊆ small22 s P Q := filter_subset _ _
  have sub' : t ⊆ s := sub.trans (filter_subset _ _)
  have fixed : Fixed A t P Q z := by
    refine ⟨h.toRows.mono sub',?_⟩
    intro i hi
    obtain ⟨mem,ne⟩ := mem_filter.mp hi
    obtain ⟨si,p,q⟩ := mem_filter.mp mem
    have := h.rank i si
    have := h.lower i si
    exact f _ si (by omega)
  have card : (marksA s P Q n).card + t.card = (small22 s P Q).card :=
    card_filter_add_card_filter_not (fun i => n i = 3)
  have cast : ((marksA s P Q n).card : ℚ) + t.card = (small22 s P Q).card := by exact_mod_cast card
  linarith [h.score_marked big fixed sub]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A X Y : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}
private theorem Crossing.closed {α : Type*} {L R : ι → Finset α} (h : Crossing s L R)
    (hd : ∀ i ∈ s, Disjoint (L i) (R i)) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (qi : (R i).card = 1) (pj : (L j).card = 1) :
    ∀ k ∈ s, k = i ∨ k = j := by
  have eq := eq_of_subset_of_card_le (h.forced hj hi ne.symm qi) (le_of_eq (pj.trans qi.symm))
  intro k hk
  by_contra! no
  have a := h.forced hk hi no.1 qi
  have b := h.symm.forced hk hj no.2 pj
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R i).card by omega)
  exact disjoint_left.mp (hd k hk) (a hx) (b (eq ▸ hx))
private theorem Rows.pin (h : Rows A s P Q) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Rows A s (fun i => P i \ X) (fun i => Q i \ Y) where
  pos i hi := sdiff_subset.trans (h.pos i hi)
  neg i hi := sdiff_subset.trans (h.neg i hi)
  disj i hi := (h.disj i hi).mono sdiff_subset sdiff_subset
  inj i hi j hj p q := h.inj i hi j hj
    (by rw [← sdiff_union_of_subset (hx i hi),← sdiff_union_of_subset (hx j hj),p])
    (by rw [← sdiff_union_of_subset (hy i hi),← sdiff_union_of_subset (hy j hj),q])
private theorem Cell.pin_two [NeZero N] (h : Cell A s P Q n)
    (sub : t ⊆ s) (hx : ∀ i ∈ t, X ⊆ P i) (hy : ∀ i ∈ t, Y ⊆ Q i)
    (two : X.card + Y.card = 2)
    (big : ∀ i ∈ t, 4 ≤ (P i).card + (Q i).card)
    (rank : ∀ i ∈ t, (P i \ X).card = 1 → (Q i \ Y).card = 1 → 4 ≤ n i) :
    total t P Q ≤ 3/32 := by
  have pinned := (h.toRows.mono sub).pin hx hy
  have cross := (h.cross.mono sub).pin (fun i hi => h.disj i (sub hi)) hx hy
  obtain ⟨z,f⟩ := h.full
  have disp' (i : ι) (hi : i ∈ t) (p : (P i \ X).card = 1) (q : (Q i \ Y).card = 1) :
      disp (P i \ X) (Q i \ Y) = z - disp X Y := by
    have := rank i hi p q
    have := h.lower i (sub hi)
    rw [card_sdiff_of_subset (hx i hi)] at p
    rw [card_sdiff_of_subset (hy i hi)] at q
    rw [disp_strip (hx i hi) (hy i hi),f _ (sub hi) (by omega)]
  have bound := cross.support_two pinned.disj (by
    intro i hi
    have := big i hi
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi)]
    omega) (no_opposite_of_unique (by
      intro i hi j hj p q r u
      exact pinned.unique_small h.board hi hj p q r u
        ((disp' i hi p q).trans (disp' j hj r u).symm)))
  unfold total at *
  rw [sum_mass_strip hx hy,show mass X.card Y.card = 1/4 by norm_num [mass,two]]
  linarith
private theorem Cell.C_A (h : Cell A s P Q n) (c : HasC s P Q)
    (fixed : Fixed A (marksA s P Q n) P Q z) : (marksA s P Q n).card ≤ 1 := by
  obtain ⟨i,hi,p,q⟩ := c
  have ne (j : ι) (hj : j ∈ marksA s P Q n) : j ≠ i := by
    rintro rfl
    have := (mem_A.mp hj).2.1
    omega
  have x (j : ι) (hj : j ∈ marksA s P Q n) :=
    h.cross.forced (mem_A.mp hj).1 hi (ne j hj) q
  have y (j : ι) (hj : j ∈ marksA s P Q n) :=
    h.cross.symm.forced (mem_A.mp hj).1 hi (ne j hj) p
  apply (fixed.strip x y).singleton_bound h.board
  · intro j hj
    rw [card_sdiff_of_subset (x j hj),(mem_A.mp hj).2.1,q]
  · intro j hj
    rw [card_sdiff_of_subset (y j hj),(mem_A.mp hj).2.2.1,p]
private theorem Cell.C_B (h : Cell A s P Q n) (c : HasC s P Q)
    (b : (marksB s P Q).Nonempty) : (marksB s P Q).card = 1 ∧ (marksA s P Q n).card = 0 := by
  obtain ⟨i,hi,p,q⟩ := c
  obtain ⟨j,hj⟩ := b
  obtain ⟨sj,e⟩ := mem_B.mp hj
  have ne : i ≠ j := by rintro rfl; omega
  have only2 : ∀ k ∈ s, k = i ∨ k = j := by
    rcases (h.B_size hj).2 with ⟨_,u⟩ | ⟨u,_⟩
    · exact h.cross.symm.closed (fun k hk => (h.disj k hk).symm) hi sj ne p u
    · exact h.cross.closed h.disj hi sj ne q u
  constructor
  · apply card_eq_one.mpr
    refine ⟨j,eq_singleton_iff_unique_mem.mpr ⟨hj,?_⟩⟩
    intro k hk
    obtain ⟨sk,bk⟩ := mem_B.mp hk
    rcases only2 k sk with rfl | rfl <;> first | rfl | omega
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨sk,pk,qk,_⟩ := mem_A.mp hk
    rcases only2 k sk with rfl | rfl <;> omega
private theorem Cell.C_only [NeZero N] (h : Cell A s P Q n) (c : HasC s P Q)
    (a : (marksA s P Q n).card = 0) (b : (marksB s P Q).card = 0) : score s P Q ≤ 2 := by
  classical
  obtain ⟨i,hi,p,q⟩ := c
  have sub := erase_subset i s
  have x (j : ι) (hj : j ∈ s.erase i) := h.cross.forced (sub hj) hi (mem_erase.mp hj).1 q
  have y (j : ι) (hj : j ∈ s.erase i) := h.cross.symm.forced (sub hj) hi (mem_erase.mp hj).1 p
  have four (j : ι) (hj : j ∈ s.erase i) : 4 ≤ n j := by
    have sj := sub hj
    have := h.rank j sj
    have := h.lp j sj
    have := h.lq j sj
    have := card_le_card (x j hj)
    have := card_le_card (y j hj)
    have na : j ∉ marksA s P Q n := by simp [card_eq_zero.mp a]
    have nb : j ∉ marksB s P Q := by simp [card_eq_zero.mp b]
    rw [mem_A] at na
    rw [mem_B] at nb
    simp only [sj,true_and] at na nb
    have nc : ¬ ((P j).card = 1 ∧ (Q j).card = 1) :=
      fun r => (mem_erase.mp hj).1 (h.unique_C sj hi r.1 r.2 p q)
    omega
  have bound := h.pin_two sub x y (by omega)
    (by intro j hj; have := h.lower j (sub hj); have := four j hj; omega)
    (fun j hj _ _ => four j hj)
  unfold score total at *
  rw [← add_sum_erase s _ hi,p,q,show mass 1 1 = 1/4 by norm_num [mass]]
  linarith
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι}
private structure Oriented (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Cell A s P Q n where
  one : ∀ i ∈ marksB s P Q, (Q i).card = 1
private def labelsB (s : Finset ι) (P Q : ι → Finset (ZMod N)) : Finset (ZMod N) :=
  (marksB s P Q).biUnion Q
private theorem Oriented.two (h : Oriented A s P Q n) (hi : i ∈ marksB s P Q) : (P i).card = 2 := by
  have := h.one i hi
  have := (mem_B.mp hi).2
  omega
private theorem Oriented.separate (h : Oriented A s P Q n)
    (hi : i ∈ marksB s P Q) (hj : j ∈ marksB s P Q) (ne : i ≠ j) : Disjoint (Q i) (Q j) :=
  (h.disj j (mem_B.mp hj).1).mono_left (h.cross.forced (mem_B.mp hj).1
    (mem_B.mp hi).1 ne.symm (h.one i hi))
private theorem Oriented.card (h : Oriented A s P Q n) : (labelsB s P Q).card = (marksB s P Q).card := by
  have d : ((marksB s P Q) : Set ι).PairwiseDisjoint Q :=
    fun _ hi _ hj ne => h.separate hi hj ne
  rw [labelsB,card_biUnion d,sum_congr rfl h.one]
  simp
private theorem Oriented.join (h : Oriented A s P Q n) (hi : i ∈ s) :
    labelsB s P Q ⊆ P i ∪ Q i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  by_cases eq : i = j
  · subst j; exact mem_union_right _ hx
  · exact mem_union_left _ (h.cross.forced hi (mem_B.mp hj).1 eq (h.one j hj) hx)
private theorem Oriented.pin (h : Oriented A s P Q n) (hi : i ∈ s) (no : i ∉ marksB s P Q) :
    labelsB s P Q ⊆ P i := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact h.cross.forced hi (mem_B.mp hj).1 (fun e => no (e.symm ▸ hj)) (h.one j hj) hx
private theorem Oriented.count (h : Oriented A s P Q n) : (marksB s P Q).card ≤ 3 := by
  by_cases empty : marksB s P Q = ∅
  · simp [empty]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
  have a := (mem_B.mp hi).1
  have bound := card_le_card (h.join a)
  rwa [h.card,card_union_of_disjoint (h.disj _ a),(mem_B.mp hi).2] at bound
private theorem Oriented.full_three (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    (hi : i ∈ marksB s P Q) : labelsB s P Q = P i ∪ Q i := by
  apply eq_of_subset_of_card_le (h.join (mem_B.mp hi).1)
  rw [card_union_of_disjoint (h.disj _ (mem_B.mp hi).1),h.card,three,(mem_B.mp hi).2]
private theorem Oriented.no_common (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    {x : ZMod N} (common : ∀ i ∈ marksB s P Q, x ∈ P i) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (marksB s P Q).card by omega)
  have xw : x ∈ labelsB s P Q := by
    rw [h.full_three three hi]
    exact mem_union_left _ (common i hi)
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp xw
  exact disjoint_left.mp (h.disj j (mem_B.mp hj).1) (common j hj) xj
private theorem Oriented.different (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3)
    (hi : i ∈ marksB s P Q) (hj : j ∈ marksB s P Q) (ne : i ≠ j) :
    disp (P i) (Q i) ≠ disp (P j) (Q j) := by
  intro eq
  have whole : (∑ x ∈ P i, x) + (∑ x ∈ Q i, x) = (∑ x ∈ P j, x) + ∑ x ∈ Q j, x := by
    rw [← sum_union (h.disj _ (mem_B.mp hi).1),← sum_union (h.disj _ (mem_B.mp hj).1),
      ← h.full_three three hi,← h.full_three three hj]
  obtain ⟨x,hx⟩ := card_eq_one.mp (h.one _ hi)
  obtain ⟨y,hy⟩ := card_eq_one.mp (h.one _ hj)
  have xi : x ∈ Q i := by simp [hx]
  have yj : y ∈ Q j := by simp [hy]
  simp only [disp,val_sum_id,hx,hy,sum_singleton] at eq whole
  have xy := h.board.double _ (h.neg i (mem_B.mp hi).1 xi) _ (h.neg j (mem_B.mp hj).1 yj)
    (by linear_combination whole - eq)
  exact disjoint_left.mp (h.separate hi hj ne) xi (xy.symm ▸ yj)
private theorem Oriented.A_fixed (h : Oriented A s P Q n) (hi : i ∈ marksA s P Q n) :
    labelsB s P Q ⊆ P i := by
  obtain ⟨si,p,q,_⟩ := mem_A.mp hi
  exact h.pin si (by simp [mem_B,p,q])
private theorem Oriented.no_A (h : Oriented A s P Q n) (three : (marksB s P Q).card = 3) :
    (marksA s P Q n).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  have le := card_le_card (h.A_fixed hi)
  rw [h.card,three,(mem_A.mp hi).2.1] at le
  omega
private theorem Oriented.A_le (h : Oriented A s P Q n) (two : (marksB s P Q).card = 2) :
    (marksA s P Q n).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra no
  have eq (k : ι) (hk : k ∈ marksA s P Q n) : labelsB s P Q = P k :=
    eq_of_subset_of_card_le (h.A_fixed hk) (by rw [h.card,two,(mem_A.mp hk).2.1])
  have si := (mem_A.mp hi).1
  have sj := (mem_A.mp hj).1
  obtain ⟨x,hx,hy⟩ := h.cross i si j sj no
  rw [← eq i hi,eq j hj] at hx
  exact disjoint_left.mp (h.disj _ sj) hx hy
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι}
private theorem mass_B (hi : i ∈ marksB s P Q) : mass (P i).card (Q i).card = 1/8 := by
  norm_num [mass,(mem_B.mp hi).2]
private theorem total_B (s : Finset ι) (P Q : ι → Finset (ZMod N)) :
    total (marksB s P Q) P Q = (marksB s P Q).card / 8 := by
  unfold total
  rw [sum_congr rfl (fun _ hi => mass_B hi),sum_const,nsmul_eq_mul]
  ring
private theorem Cell.orientation (h : Cell A s P Q n) :
    Oriented A s P Q n ∨ Oriented A s Q P n ∨
      ((marksB s P Q).card = 2 ∧ (marksA s P Q n).card = 0 ∧ score s P Q = -4) := by
  classical
  by_cases a : ∀ i ∈ marksB s P Q, (Q i).card = 1
  · exact Or.inl ⟨h,a⟩
  by_cases b : ∀ i ∈ marksB s P Q, (P i).card = 1
  · exact Or.inr (Or.inl ⟨h.symm,by rw [marksB_symm]; exact b⟩)
  push Not at a b
  obtain ⟨j,hj,bigj⟩ := a
  obtain ⟨i,hi,bigi⟩ := b
  have pi := (h.B_size hi).2
  have pj := (h.B_size hj).2
  have qi : (Q i).card = 1 := by omega
  have qj : (P j).card = 1 := by omega
  have ne : i ≠ j := by rintro rfl; omega
  have si := (mem_B.mp hi).1
  have sj := (mem_B.mp hj).1
  have all := h.cross.closed h.disj si sj ne qi qj
  have pair : s = {i,j} := by
    apply Subset.antisymm
    · intro k hk
      simpa only [mem_insert,mem_singleton] using all k hk
    · exact insert_subset si (singleton_subset_iff.mpr sj)
  have every : marksB s P Q = s := by
    apply Subset.antisymm (filter_subset _ _)
    intro k hk
    rcases all k hk with rfl | rfl <;> assumption
  have count : (marksB s P Q).card = 2 := by rw [every,pair,card_pair ne]
  refine Or.inr (Or.inr ⟨count,?_,?_⟩)
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨sk,p,q,_⟩ := mem_A.mp hk
    have := (mem_B.mp (show k ∈ marksB s P Q by rw [every]; exact sk)).2
    omega
  · have eq := total_B s P Q
    rw [count,every] at eq
    norm_num [score,eq]
private theorem Cell.B_count (h : Cell A s P Q n) : (marksB s P Q).card ≤ 3 := by
  rcases h.orientation with oriented | oriented | ⟨c,_,_⟩
  · exact oriented.count
  · rw [← marksB_symm]; exact oriented.count
  · omega
private theorem Oriented.score_B [NeZero N] (h : Oriented A s P Q n) (no : ¬ HasC s P Q)
    (someB : (marksB s P Q).Nonempty) : score s P Q ≤ 2*((marksB s P Q).card : ℚ) - 2 := by
  classical
  let t := s \ marksB s P Q
  have sub : t ⊆ s := sdiff_subset
  have split : total s P Q = total t P Q + (marksB s P Q).card / 8 := by
    rw [← total_B]
    exact (sum_sdiff (show marksB s P Q ⊆ s from filter_subset _ _)).symm
  have pin (k : ι) (hk : k ∈ t) := h.pin (sub hk) (mem_sdiff.mp hk).2
  have big (k : ι) (hk : k ∈ t) : 4 ≤ (P k).card + (Q k).card := by
    obtain ⟨j,hj⟩ := someB
    have sk := sub hk
    have sj := (mem_B.mp hj).1
    have ne : k ≠ j := fun eq => (mem_sdiff.mp hk).2 (eq.symm ▸ hj)
    obtain ⟨x,hx,_⟩ := h.cross k sk j sj ne
    obtain ⟨y,hy,_⟩ := h.cross.symm k sk j sj ne
    have := card_pos.mpr (show (P k).Nonempty from ⟨x,hx⟩)
    have := card_pos.mpr (show (Q k).Nonempty from ⟨y,hy⟩)
    have nb : (P k).card + (Q k).card ≠ 3 := fun e => (mem_sdiff.mp hk).2 (mem_B.mpr ⟨sk,e⟩)
    have nc : ¬ ((P k).card = 1 ∧ (Q k).card = 1) := fun e => no ⟨k,sk,e⟩
    omega
  have c := h.count
  have pos := card_pos.mpr someB
  rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 ∨
      (marksB s P Q).card = 3 by omega with one | two | three
  · have rows := h.toRows.mono sub
    have cross := (h.cross.mono sub).pin_pos rows.disj pin
    have b := cross.support_three (fun k hk => (rows.disj k hk).mono_left sdiff_subset) (by
      intro k hk
      have := big k hk
      rw [card_sdiff_of_subset (pin k hk),h.card,one]
      omega)
    have bt : total t P Q ≤ 3/16 := by
      unfold total at *
      rw [sum_mass_strip pin (Y:=∅) (fun _ _ => empty_subset _),h.card,one]
      simp only [card_empty,sdiff_empty]
      rw [show mass 1 0 = 1/2 by norm_num [mass]]
      linarith
    rw [score,split,one]
    push_cast
    linarith
  · have bt := h.pin_two sub pin (Y:=∅) (fun _ _ => empty_subset _)
      (by rw [h.card,two,card_empty]) big (by
        intro k hk p _
        rw [card_sdiff_of_subset (pin k hk),h.card,two] at p
        have := h.lp k (sub hk)
        omega)
    rw [score,split,two]
    push_cast
    linarith
  · rw [three]
    push_cast
    linarith [h.basic]
private theorem Cell.with_B [NeZero N] (h : Cell A s P Q n) (no : ¬ HasC s P Q)
    (someB : (marksB s P Q).Nonempty) :
    score s P Q ≤ 2*((marksB s P Q).card : ℚ) - 2 ∧
    ((marksB s P Q).card = 2 → (marksA s P Q n).card ≤ 1) := by
  rcases h.orientation with a | b | ⟨two,zero,neg⟩
  · exact ⟨a.score_B no someB,a.A_le⟩
  · rw [← score_symm,← marksB_symm,← marksA_symm]
    rw [← marksB_symm] at someB
    exact ⟨b.score_B (by rw [hasC_symm]; exact no) someB,b.A_le⟩
  · norm_num [two,zero,neg]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private structure Corner (w : ℚ) (a t : ℕ) (c : Prop) : Prop where
  count : a ≤ 3
  basic : w + a + t ≤ 5 + ind (a = 3)
  spare : a = 0 → (¬c ∨ t ≠ 1) → w + a + t ≤ 4
private structure Center (w : ℚ) (a t : ℕ) (c : Prop) : Prop where
  count : a ≤ 6
  basic : w + t ≤ 4 + ind (c ∧ t = 1)
  zero : c → t = 1 → a = 0
private structure Edge (w : ℚ) (u a b : ℕ) (c d c₀ : Prop) : Prop where
  count : u ≤ 3
  basic : w ≤ (min a b : ℕ) + (u : ℚ) + ind (u = 3) - ind (u = 1)
  forced : u = 3 → a = 0 ∧ b = 0 ∧ ¬c ∧ ¬d ∧ ¬c₀
private theorem Edge.symm {w : ℚ} {u a b : ℕ} {c d c₀ : Prop} (h : Edge w u a b c d c₀) :
    Edge w u b a d c c₀ where
  count := h.count
  basic := by rw [min_comm]; exact h.basic
  forced hu := by obtain ⟨r,t,f,g,k⟩ := h.forced hu; exact ⟨t,r,g,f,k⟩
variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z : ZMod N}
private structure Balanced (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (n : ι → ℕ) : Prop extends Cell A s P Q n where
  positive : ∀ i ∈ s, 1 ≤ (P i).card
  negative : ∀ i ∈ s, 1 ≤ (Q i).card
  top : (marksB s P Q).card ≤ 2
private theorem Balanced.large (h : Balanced A s P Q n) (no : ¬ HasC s P Q)
    (b : (marksB s P Q).card = 0) : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card := by
  intro i hi
  have := h.positive i hi
  have := h.negative i hi
  have nc : ¬ ((P i).card = 1 ∧ (Q i).card = 1) := fun c => no ⟨i,hi,c⟩
  have nb : (P i).card + (Q i).card ≠ 3 := by
    intro eq
    have := card_pos.mpr (show (marksB s P Q).Nonempty from ⟨i,mem_B.mpr ⟨hi,eq⟩⟩)
    omega
  omega
private theorem Balanced.corner [NeZero N] (h : Balanced A s P Q n)
    (fixed : Fixed A (marksA s P Q n) P Q z) :
    Corner (score s P Q) (marksA s P Q n).card (marksB s P Q).card (HasC s P Q) := by
  have a := h.A_count fixed
  have b := h.top
  have w := h.basic
  have extra := ind_nonneg ((marksA s P Q n).card = 3)
  refine ⟨a,?basic,?spare⟩
  case basic =>
    by_cases c : HasC s P Q
    · by_cases pos : (marksB s P Q).Nonempty
      · obtain ⟨one,zero⟩ := h.C_B c pos
        rw [one,zero]
        norm_num [ind]
        linarith
      · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
        have few : ((marksA s P Q n).card : ℚ) ≤ 1 := by exact_mod_cast h.C_A c fixed
        rw [zero,Nat.cast_zero]
        linarith
    by_cases pos : (marksB s P Q).Nonempty
    · obtain ⟨wb,few⟩ := h.with_B c pos
      have := card_pos.mpr pos
      rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 by omega with one | two
      · rw [one,Nat.cast_one] at wb ⊢
        have : ((marksA s P Q n).card : ℚ) ≤ 3 := by exact_mod_cast a
        linarith
      · rw [two,Nat.cast_ofNat] at wb ⊢
        have : ((marksA s P Q n).card : ℚ) ≤ 1 := by exact_mod_cast few two
        linarith
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have wb := h.score_large (h.large c zero)
    rw [zero,Nat.cast_zero]
    by_cases three : (marksA s P Q n).card = 3
    · rw [ind_true three,three,Nat.cast_ofNat]
      rw [three,Nat.cast_ofNat] at wb
      linarith
    · have : ((marksA s P Q n).card : ℚ) ≤ 2 := by exact_mod_cast (show (marksA s P Q n).card ≤ 2 by omega)
      linarith
  case spare =>
    intro zero guard
    rw [zero,Nat.cast_zero,add_zero]
    by_cases c : HasC s P Q
    · have none : ¬ (marksB s P Q).Nonempty := fun pos =>
        guard.resolve_left (not_not.mpr c) (h.C_B c pos).1
      have b0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp none)
      rw [b0,Nat.cast_zero]
      linarith [h.C_only c zero b0]
    by_cases pos : (marksB s P Q).Nonempty
    · have limit : ((marksB s P Q).card : ℚ) ≤ 2 := by exact_mod_cast b
      linarith [(h.with_B c pos).1]
    have b0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have wb := h.score_large (h.large c b0)
    rw [zero,Nat.cast_zero] at wb
    rw [b0,Nat.cast_zero]
    linarith
private theorem Balanced.center [NeZero N] (h : Balanced A s P Q n) :
    Center (score s P Q) (marksA s P Q n).card (marksB s P Q).card (HasC s P Q) := by
  refine ⟨h.A_cost,?_,?_⟩
  · have w := h.basic
    by_cases pos : (marksB s P Q).Nonempty
    · by_cases c : HasC s P Q
      · have one := (h.C_B c pos).1
        rw [ind_true ⟨c,one⟩,one,Nat.cast_one]
        linarith
      · have limit : ((marksB s P Q).card : ℚ) ≤ 2 := by exact_mod_cast h.top
        rw [ind_false (fun p => c p.1)]
        linarith [(h.with_B c pos).1]
    · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
      rw [zero,Nat.cast_zero]
      linarith [ind_nonneg (HasC s P Q ∧ (0:ℕ) = 1)]
  · intro c one
    exact (h.C_B c (card_pos.mp (by omega))).2
private theorem Cell.edge_marked [NeZero N] (h : Cell A s P Q n)
    (pos : ∀ i ∈ s, 2 ≤ (P i).card) (none : (marksB s P Q).card = 0)
    (fixed : Fixed A t P Q z) (sub : t ⊆ small22 s P Q) :
    score s P Q ≤ ((small22 s P Q).card : ℚ) - t.card := by
  by_cases big : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card
  · exact h.score_marked big fixed sub
  push Not at big
  obtain ⟨i,hi,lt⟩ := big
  have nb : (P i).card + (Q i).card ≠ 3 := fun e => by
    have := card_pos.mpr (show (marksB s P Q).Nonempty from ⟨i,mem_B.mpr ⟨hi,e⟩⟩)
    omega
  have := pos i hi
  have p : (P i).card = 2 := by omega
  have q : (Q i).card = 0 := by omega
  have w : score s P Q = -4 := by
    have eq := h.cross.symm.alone hi (card_eq_zero.mp q)
    rw [score,eq]
    norm_num [total,p,q,mass]
  have count : (t.card : ℚ) ≤ (small22 s P Q).card := by exact_mod_cast card_le_card sub
  linarith
private theorem Cell.edge_bound [NeZero N] (h : Cell A s P Q n)
    (no : ¬ HasC s P Q) {a b : ℕ}
    (empty : (marksB s P Q).card = 0 → score s P Q ≤ a ∧ score s P Q ≤ b) :
    score s P Q ≤ (min a b : ℕ) + ((marksB s P Q).card : ℚ) +
      ind ((marksB s P Q).card = 3) - ind ((marksB s P Q).card = 1) := by
  by_cases pos : (marksB s P Q).Nonempty
  · have w := (h.with_B no pos).1
    have := card_pos.mpr pos
    have := h.B_count
    have nn : (0:ℚ) ≤ (min a b : ℕ) := by positivity
    rcases show (marksB s P Q).card = 1 ∨ (marksB s P Q).card = 2 ∨
        (marksB s P Q).card = 3 by omega with e | e | e
    · rw [e,Nat.cast_one] at w ⊢
      rw [ind_false (by decide : (1:ℕ) ≠ 3),ind_true rfl]
      linarith
    · rw [e,Nat.cast_ofNat] at w ⊢
      rw [ind_false (by decide : (2:ℕ) ≠ 3),ind_false (by decide : (2:ℕ) ≠ 1)]
      linarith
    · rw [e,Nat.cast_ofNat] at w ⊢
      rw [ind_true rfl,ind_false (by decide : (3:ℕ) ≠ 1)]
      linarith
  · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)
    have pair := empty zero
    rw [zero]
    simpa [ind] using le_min pair.1 pair.2
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
noncomputable section
private theorem nat_ind (p : Prop) [Decidable p] :
    ind p = ((if p then 1 else 0 : ℕ) : ℚ) := by
  by_cases hp : p <;> simp [hp]
set_option maxHeartbeats 1000000 in
private theorem cycle_min {a b c d : ℕ} (a3 : a ≤ 3) (b3 : b ≤ 3) (c3 : c ≤ 3) (d3 : d ≤ 3)
    (six : a + b + c + d ≤ 6) :
    ((min a b : ℕ) : ℚ) + (min b c : ℕ) + (min c d : ℕ) + (min d a : ℕ) +
      ind (a = 3) + ind (b = 3) + ind (c = 3) + ind (d = 3) ≤ (a:ℚ) + b + c + d := by
  have raw : min a b + min b c + min c d + min d a + (if a = 3 then 1 else 0) +
      (if b = 3 then 1 else 0) + (if c = 3 then 1 else 0) + (if d = 3 then 1 else 0) ≤ a+b+c+d := by
    split_ifs <;> omega
  rw [nat_ind,nat_ind,nat_ind,nat_ind]
  exact_mod_cast raw
private theorem Corner.charge {w : ℚ} {u a t : ℕ} {c : Prop} (h : Corner w a t c)
    (forced : u = 3 → a = 0 ∧ ¬c) :
    w + a + t + ind (u = 3) ≤ 5 + ind (a = 3) := by
  by_cases e : u = 3
  · obtain ⟨zero,no⟩ := forced e
    rw [ind_true e]
    linarith [h.spare zero (Or.inl no),ind_nonneg (a = 3)]
  · rw [ind_false e,add_zero]
    exact h.basic
private theorem Corner.at_zero {w : ℚ} {a t : ℕ} {c : Prop} (h : Corner w a t c) (zero : a = 0) :
    w + t + ind (t ≠ 1) ≤ 5 := by
  by_cases e : t = 1
  · have b := h.basic
    rw [zero,Nat.cast_zero,ind_false (by decide : (0:ℕ) ≠ 3)] at b
    rw [ind_false (not_not.mpr e)]
    linarith
  · have b := h.spare zero (Or.inr e)
    rw [zero,Nat.cast_zero] at b
    rw [ind_true e]
    linarith
private theorem Edge.at_zero {w : ℚ} {u a b : ℕ} {c d c₀ : Prop} (h : Edge w u a b c d c₀)
    (zero : a = 0) (center : c₀) :
    u ≤ 2 ∧ w + ind (u = 1) ≤ u := by
  have ne : u ≠ 3 := fun e => (h.forced e).2.2.2.2 center
  have := h.count
  have bnd := h.basic
  rw [zero,Nat.zero_min,Nat.cast_zero,ind_false ne] at bnd
  exact ⟨by omega,by linarith⟩
private theorem parity {t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℕ}
    (balance : u₁+u₂+u₃+u₄ = t₁+t₂+t₃+t₄+1)
    (a : u₁ ≤ 2) (b : u₂ ≤ 2) (c : u₃ ≤ 2) (d : u₄ ≤ 2) :
    1 ≤ ind (t₁ ≠ 1) + ind (t₂ ≠ 1) + ind (t₃ ≠ 1) + ind (t₄ ≠ 1) +
        ind (u₁ = 1) + ind (u₂ = 1) + ind (u₃ = 1) + ind (u₄ = 1) := by
  have raw : t₁ ≠ 1 ∨ t₂ ≠ 1 ∨ t₃ ≠ 1 ∨ t₄ ≠ 1 ∨ u₁ = 1 ∨ u₂ = 1 ∨ u₃ = 1 ∨ u₄ = 1 := by omega
  have a1 := ind_nonneg (t₁ ≠ 1)
  have a2 := ind_nonneg (t₂ ≠ 1)
  have a3 := ind_nonneg (t₃ ≠ 1)
  have a4 := ind_nonneg (t₄ ≠ 1)
  have b1 := ind_nonneg (u₁ = 1)
  have b2 := ind_nonneg (u₂ = 1)
  have b3 := ind_nonneg (u₃ = 1)
  have b4 := ind_nonneg (u₄ = 1)
  rcases raw with e|e|e|e|e|e|e|e <;> linarith [ind_true e]
set_option maxHeartbeats 1200000 in
private theorem nine_scores {a b c d t₀ t₁ t₂ t₃ t₄ u₁ u₂ u₃ u₄ : ℕ}
    {w₀ w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ : ℚ} {c₀ c₁ c₂ c₃ c₄ : Prop}
    (h₁ : Corner w₁ a t₁ c₁) (h₂ : Corner w₂ b t₂ c₂)
    (h₃ : Corner w₃ c t₃ c₃) (h₄ : Corner w₄ d t₄ c₄)
    (h₀ : Center w₀ (a+b+c+d) t₀ c₀)
    (e₁ : Edge v₁ u₁ a b c₁ c₂ c₀) (e₂ : Edge v₂ u₂ b c c₂ c₃ c₀)
    (e₃ : Edge v₃ u₃ c d c₃ c₄ c₀) (e₄ : Edge v₄ u₄ d a c₄ c₁ c₀)
    (balance : u₁+u₂+u₃+u₄ = t₁+t₂+t₃+t₄+t₀) :
    w₀+w₁+w₂+w₃+w₄+v₁+v₂+v₃+v₄ ≤ 24 := by
  have eq : (u₁:ℚ)+u₂+u₃+u₄ = (t₁:ℚ)+t₂+t₃+t₄+t₀ := by exact_mod_cast balance
  have core := h₀.basic
  by_cases ex : c₀ ∧ t₀ = 1
  · have sum := h₀.zero ex.1 ex.2
    have za : a = 0 := by omega
    have zb : b = 0 := by omega
    have zc : c = 0 := by omega
    have zd : d = 0 := by omega
    obtain ⟨A,E⟩ := e₁.at_zero za ex.1
    obtain ⟨B,F⟩ := e₂.at_zero zb ex.1
    obtain ⟨C,G⟩ := e₃.at_zero zc ex.1
    obtain ⟨D,H⟩ := e₄.at_zero zd ex.1
    rw [ex.2] at balance
    rw [ind_true ex] at core
    linarith only [eq,core,E,F,G,H,parity balance A B C D,
      h₁.at_zero za,h₂.at_zero zb,h₃.at_zero zc,h₄.at_zero zd]
  · have W := h₁.charge (u:=u₁) (fun u => ⟨(e₁.forced u).1,(e₁.forced u).2.2.1⟩)
    have X := h₂.charge (u:=u₂) (fun u => ⟨(e₂.forced u).1,(e₂.forced u).2.2.1⟩)
    have Y := h₃.charge (u:=u₃) (fun u => ⟨(e₃.forced u).1,(e₃.forced u).2.2.1⟩)
    have Z := h₄.charge (u:=u₄) (fun u => ⟨(e₄.forced u).1,(e₄.forced u).2.2.1⟩)
    have cost := cycle_min h₁.count h₂.count h₃.count h₄.count h₀.count
    rw [ind_false ex] at core
    linarith only [eq,core,cost,W,X,Y,Z,e₁.basic,e₂.basic,e₃.basic,e₄.basic,
      ind_nonneg (u₁ = 1),ind_nonneg (u₂ = 1),ind_nonneg (u₃ = 1),ind_nonneg (u₄ = 1)]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}
private def aSet (s : Finset ι) (P Q : ι → Finset (ZMod N)) (n : ι → ℕ) (C T : Finset (ZMod N)) :=
  marksA (chosen s P Q C T) (trim C P) (trim C Q) n
private def bSet (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) :=
  marksB (chosen s P Q C T) (trim C P) (trim C Q)
private def siteC (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) : Prop :=
  HasC (chosen s P Q C T) (trim C P) (trim C Q)
private def siteW (s : Finset ι) (P Q : ι → Finset (ZMod N)) (C T : Finset (ZMod N)) : ℚ :=
  score (chosen s P Q C T) (trim C P) (trim C Q)
private theorem aSet_rev (s : Finset ι) (P Q : ι → Finset (ZMod N)) (n : ι → ℕ)
    (sub : T ⊆ C) : aSet s Q P n C (C \ T) = aSet s P Q n C T := by
  rw [aSet,aSet,chosen_symm _ _ _ sub,marksA_symm]
private theorem bSet_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : bSet s Q P C (C \ T) = bSet s P Q C T := by
  rw [bSet,bSet,chosen_symm _ _ _ sub,marksB_symm]
private theorem siteC_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : siteC s Q P C (C \ T) ↔ siteC s P Q C T := by
  rw [siteC,siteC,chosen_symm _ _ _ sub,hasC_symm]
private theorem siteW_rev (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (sub : T ⊆ C) : siteW s Q P C (C \ T) = siteW s P Q C T := by
  rw [siteW,siteW,chosen_symm _ _ _ sub,score_symm]
private structure Face (A : Finset (ZMod N)) (s : Finset ι) (P Q : ι → Finset (ZMod N))
    (z : ZMod N) (n : ι → ℕ) (C : Finset (ZMod N)) (a b c d : ZMod N) :
    Prop extends High A s P Q z where
  letters : Four a b c d
  core : C = {a,b,c,d}
  meets : Meets s P Q {a,b} {c,d}
  original : ∀ i ∈ s, n i = (P i).card
private theorem Face.size (h : Face A s P Q z n C a b c d) : C.card = 4 := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h.letters
  simp [h.core,ab,ac,ad,bc,bd,cd]
private theorem Face.rev (h : Face A s P Q z n C a b c d) : Face A s Q P (-z) n C c d a b := by
  refine ⟨h.toHigh.symm,?_,?_,h.meets.symm,fun i hi => (h.original i hi).trans (h.bal i hi)⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core]
    ext x
    simp only [mem_insert,mem_singleton]
    tauto
private theorem Face.swapP (h : Face A s P Q z n C a b c d) : Face A s P Q z n C b a c d := by
  refine ⟨h.toHigh,?_,?_,?_,h.original⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core,insert_comm]
  · rw [pair_comm]; exact h.meets
private theorem Face.swapQ (h : Face A s P Q z n C a b c d) : Face A s P Q z n C a b d c := by
  refine ⟨h.toHigh,?_,?_,?_,h.original⟩
  · have := h.letters
    unfold Four at *
    grind only
  · rw [h.core,pair_comm c d]
  · rw [pair_comm d c]; exact h.meets
private theorem Face.member (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    c ∈ P i ∩ C ∨ d ∈ P i ∩ C := by
  obtain ⟨x,hx,xp⟩ := not_disjoint_iff.mp (h.meets i hi).2
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [h.core,xp]
private theorem Face.use (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    1 ≤ (P i ∩ C).card := card_pos.mpr (by
  rcases h.member hi with e | e <;> exact ⟨_,e⟩)
private theorem Face.split (h : Face A s P Q z n C a b c d) (hi : i ∈ s) :
    (trim C P i).card + (P i ∩ C).card = n i := by
  rw [h.original i hi,trim_card]
private theorem Face.capacity (h : Face A s P Q z n C a b c d)
    (hi : i ∈ chosen s P Q C T) :
    n i ≤ (trim C P i).card + T.card := by
  have := h.split (chosen_subset hi)
  have := card_le_card (mem_chosen.mp hi).2.1
  omega
private theorem Face.cell (h : Face A s P Q z n C a b c d) (sub : T ⊆ C) :
    Cell A (chosen s P Q C T) (trim C P) (trim C Q) n where
  toRows := h.rows C T
  board := h.board
  cross := h.cross.chosen C T
  rank i hi := by rw [h.original i (chosen_subset hi)]; exact h.big _ (chosen_subset hi)
  lp i hi := by
    have := h.split (chosen_subset hi)
    have := h.use (chosen_subset hi)
    omega
  lq i hi := by
    have := h.rev.split (chosen_subset hi)
    have := h.rev.use (chosen_subset hi)
    omega
  lower i hi := by
    have := h.split (chosen_subset hi)
    have := h.rev.split (chosen_subset hi)
    have := (mem_chosen.mp hi).2.size sub
    have := h.size
    omega
  full := by
    refine ⟨z - disp T (C \ T),?_⟩
    intro i hi eq
    obtain ⟨p,q⟩ := h.fill sub hi (by
      have := h.size
      have := h.original i (chosen_subset hi)
      have := h.bal i (chosen_subset hi)
      omega)
    rw [h.residual C (chosen_subset hi),p,q]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}
private theorem Face.oriented_count (h : Face A s P Q z n C a b c d)
    (sub : T ⊆ C) (size : T.card = 2)
    (o : Oriented A (chosen s P Q C T) (trim C P) (trim C Q) n) :
    (bSet s P Q C T).card ≤ 2 := by
  by_contra! no
  have bound : (bSet s P Q C T).card ≤ 3 := o.count
  have three : (bSet s P Q C T).card = 3 := by omega
  have shape (k : ι) (hk : k ∈ bSet s P Q C T) :
      P k ∩ C ∈ T.powersetCard 1 ∧ Q k ∩ C = C \ T := by
    have ck := (mem_B.mp hk).1
    have sk := chosen_subset ck
    have m := (mem_chosen.mp ck).2
    have := h.split sk
    have := h.rev.split sk
    have := o.one _ hk
    have := o.two hk
    have := (o.B_size hk).1
    have := card_sdiff_of_subset sub
    have := h.size
    exact ⟨mem_powersetCard.mpr ⟨m.1,by omega⟩,eq_of_subset_of_card_le m.negative (by omega)⟩
  have small : (bSet s P Q C T).card ≤ (T.powersetCard 1).card := by
    apply card_le_card_of_injOn (fun i => P i ∩ C)
    · exact fun _ hi => (shape _ hi).1
    · intro i hi j hj eq
      by_contra ne
      apply o.different three hi hj ne
      exact h.same_residual (chosen_subset (mem_B.mp hi).1) (chosen_subset (mem_B.mp hj).1)
        eq ((shape _ hi).2.trans (shape _ hj).2.symm)
  simp [size] at small
  omega
private theorem Face.balanced (h : Face A s P Q z n C a b c d)
    (sub : T ⊆ C) (size : T.card = 2) :
    Balanced A (chosen s P Q C T) (trim C P) (trim C Q) n where
  toCell := h.cell sub
  positive i hi := by
    have := h.capacity hi
    have := (h.cell sub).rank i hi
    omega
  negative i hi := by
    have := h.rev.capacity (T:=C \ T) (i:=i) (by rw [chosen_symm _ _ _ sub]; exact hi)
    have := (h.cell sub).rank i hi
    have := card_sdiff_of_subset sub
    have := h.size
    omega
  top := by
    rcases (h.cell sub).orientation with f | f | ⟨e,_,_⟩
    · exact h.oriented_count sub size f
    · change (bSet s P Q C T).card ≤ 2
      rw [← bSet_rev s P Q sub]
      apply h.rev.oriented_count sdiff_subset (by rw [card_sdiff_of_subset sub,h.size,size])
      rw [chosen_symm _ _ _ sub]
      exact f
    · exact e.le
private theorem Face.center [NeZero N] (h : Face A s P Q z n C a b c d) :
    Center (siteW s P Q C {c,d}) (aSet s P Q n C {c,d}).card (bSet s P Q C {c,d}).card
      (siteC s P Q C {c,d}) :=
  (h.balanced (T:={c,d}) (by simp [h.core,insert_subset_iff,singleton_subset_iff])
    (card_pair h.letters.2.2.2.2.2)).center
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}
private theorem mem_aSet : i ∈ aSet s P Q n C T ↔
    i ∈ marksA s (trim C P) (trim C Q) n ∧ Matches C T (P i) (Q i) := by
  simp only [aSet,mem_A,mem_chosen]
  tauto
private theorem mem_bSet : i ∈ bSet s P Q C T ↔
    i ∈ marksB s (trim C P) (trim C Q) ∧ Matches C T (P i) (Q i) := by
  simp only [bSet,mem_B,mem_chosen]
  tauto
private theorem matches_core {L R : Finset (ZMod N)} (sub : T ⊆ C) :
    Matches C T L R ↔ L ∩ C ⊆ T ∧ R ∩ C ⊆ C \ T := by
  refine ⟨fun h => ⟨h.1,h.negative⟩,fun h => ⟨h.1,disjoint_left.mpr ?_⟩⟩
  intro x hx xt
  exact (mem_sdiff.mp (h.2 (mem_inter.mpr ⟨hx,sub xt⟩))).2 xt
private theorem Face.singleton_core (h : Face A s P Q z n C a b c d) (hi : i ∈ s)
    (p : (trim C P i).card = 2) (rank : n i = 3) :
    ∃ x, (x = c ∨ x = d) ∧ P i ∩ C = {x} := by
  have := h.split hi
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (P i ∩ C).card = 1 by omega)
  have := h.member hi
  rw [hx,mem_singleton,mem_singleton] at this
  exact ⟨x,by grind only,hx⟩
private theorem Face.a_pattern (h : Face A s P Q z n C a b c d)
    (hi : i ∈ marksA s (trim C P) (trim C Q) n) :
    ∃ x y, (x = c ∨ x = d) ∧ (y = a ∨ y = b) ∧ P i ∩ C = {x} ∧ Q i ∩ C = {y} ∧
      ∀ T ⊆ C, i ∈ aSet s P Q n C T ↔ x ∈ T ∧ y ∉ T := by
  obtain ⟨si,p,q,r⟩ := mem_A.mp hi
  obtain ⟨x,hx,px⟩ := h.singleton_core si p r
  obtain ⟨y,hy,qy⟩ := h.rev.singleton_core si q r
  refine ⟨x,y,hx,hy,px,qy,?_⟩
  intro T sub
  have yc : y ∈ C := (mem_inter.mp (show y ∈ Q i ∩ C by rw [qy]; simp)).2
  simp only [mem_aSet,hi,true_and,matches_core sub,px,qy,singleton_subset_iff,mem_sdiff,yc]
private theorem Face.fixed_A (h : Face A s P Q z n C a b c d) :
    Fixed A (aSet s P Q n C {a,c}) (trim C P) (trim C Q) (z - disp {c} {b}) := by
  have sub : aSet s P Q n C {a,c} ⊆ s := fun _ hi => (mem_A.mp (mem_aSet.mp hi).1).1
  have both (k : ι) (hk : k ∈ aSet s P Q n C {a,c}) : P k ∩ C = {c} ∧ Q k ∩ C = {b} := by
    obtain ⟨x,y,xs,ys,px,qy,pattern⟩ := h.a_pattern (mem_aSet.mp hk).1
    have mem := (pattern {a,c} (by simp [h.core,insert_subset_iff,singleton_subset_iff])).mp hk
    have diff := h.letters
    simp only [Four,mem_insert,mem_singleton] at diff mem
    grind only
  exact (h.toFixed.mono sub).trim_of_common (fun k hk => (both k hk).1) (fun k hk => (both k hk).2)
private theorem Face.corner [NeZero N] (h : Face A s P Q z n C a b c d) :
    Corner (siteW s P Q C {a,c}) (aSet s P Q n C {a,c}).card (bSet s P Q C {a,c}).card
      (siteC s P Q C {a,c}) :=
  (h.balanced (T:={a,c}) (by simp [h.core,insert_subset_iff,singleton_subset_iff])
    (card_pair h.letters.2.1)).corner h.fixed_A
private theorem Face.edge_A [DecidableEq ι] (h : Face A s P Q z n C a b c d) :
    aSet s P Q n C {c} = aSet s P Q n C {a,c} ∪ aSet s P Q n C {b,c} ∧
    Disjoint (aSet s P Q n C {a,c}) (aSet s P Q n C {b,c}) := by
  have sa : ({a,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have sb : ({b,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have sc : ({c} : Finset _) ⊆ C := by simp [h.core]
  have diff := h.letters
  unfold Four at diff
  constructor
  · ext i
    by_cases hi : i ∈ marksA s (trim C P) (trim C Q) n
    · obtain ⟨x,y,xs,ys,_,_,pattern⟩ := h.a_pattern hi
      simp only [mem_union,pattern _ sa,pattern _ sb,pattern _ sc,mem_insert,mem_singleton]
      grind only
    · simp [mem_aSet,hi]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,_,ys,_,_,pattern⟩ := h.a_pattern (mem_aSet.mp hi).1
    rw [pattern _ sa] at hi
    rw [pattern _ sb] at hj
    simp only [mem_insert,mem_singleton] at hi hj
    grind only
private theorem Face.center_A [DecidableEq ι] (h : Face A s P Q z n C a b c d) :
    aSet s P Q n C {c,d} = aSet s P Q n C {c} ∪ aSet s P Q n C {d} ∧
    Disjoint (aSet s P Q n C {c}) (aSet s P Q n C {d}) := by
  have sc : ({c} : Finset _) ⊆ C := by simp [h.core]
  have sd : ({d} : Finset _) ⊆ C := by simp [h.core]
  have ss : ({c,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have diff := h.letters
  unfold Four at diff
  constructor
  · ext i
    by_cases hi : i ∈ marksA s (trim C P) (trim C Q) n
    · obtain ⟨x,y,xs,ys,_,_,pattern⟩ := h.a_pattern hi
      simp only [mem_union,pattern _ sc,pattern _ sd,pattern _ ss,mem_insert,mem_singleton]
      grind only
    · simp [mem_aSet,hi]
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,_,_,_,_,pattern⟩ := h.a_pattern (mem_aSet.mp hi).1
    rw [pattern _ sc] at hi
    rw [pattern _ sd] at hj
    simp only [mem_singleton] at hi hj
    grind only
private theorem Face.sum_A (h : Face A s P Q z n C a b c d) :
    (aSet s P Q n C {c,d}).card =
      (aSet s P Q n C {a,c}).card + (aSet s P Q n C {b,c}).card +
      (aSet s P Q n C {b,d}).card + (aSet s P Q n C {a,d}).card := by
  classical
  rw [h.center_A.1,card_union_of_disjoint h.center_A.2,
    h.edge_A.1,card_union_of_disjoint h.edge_A.2,
    h.swapQ.swapP.edge_A.1,card_union_of_disjoint h.swapQ.swapP.edge_A.2]
  omega
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}
private def Bpart (a b c d : ZMod N) (L R : Finset (ZMod N)) : Prop :=
  (L = {c} ∧ (R = {a,b} ∨ R = {a,d} ∨ R = {b,d})) ∨
  (L = {d} ∧ (R = {a,b} ∨ R = {a,c} ∨ R = {b,c}))
private def matchValue (L R T : Finset (ZMod N)) : ℚ := ind (L ⊆ T ∧ Disjoint R T)
private theorem Face.Bpart (h : Face A s P Q z n C a b c d) (hi : i ∈ s) (rank : n i = 3)
    (p : (trim C P i).card = 2) (q : (trim C Q i).card = 1) :
    SignedRows.Bpart a b c d (P i ∩ C) (Q i ∩ C) := by
  obtain ⟨x,hx,px⟩ := h.singleton_core hi p rank
  have := h.rev.split hi
  obtain ⟨y,w,yw,qy⟩ := card_eq_two.mp (show (Q i ∩ C).card = 2 by omega)
  have ys : ({y,w} : Finset _) ⊆ C := by rw [← qy]; exact inter_subset_right
  have dj : Disjoint (P i ∩ C) (Q i ∩ C) := (h.disj i hi).mono inter_subset_left inter_subset_left
  rw [px,qy] at dj ⊢
  rw [h.core] at ys
  simp only [insert_subset_iff,singleton_subset_iff,disjoint_singleton_left,mem_insert,
    mem_singleton,SignedRows.Bpart,pair_eq_or,singleton_inj] at ys dj ⊢
  grind (splits := 24) only
private theorem Face.pattern_B (h : Face A s P Q z n C a b c d)
    (hi : i ∈ marksB s (trim C P) (trim C Q)) :
    SignedRows.Bpart a b c d (P i ∩ C) (Q i ∩ C) ∨
    SignedRows.Bpart c d a b (Q i ∩ C) (P i ∩ C) := by
  have si := (mem_B.mp hi).1
  have m : i ∈ bSet s P Q C (P i ∩ C) :=
    mem_bSet.mpr ⟨hi,Subset.refl _,(h.disj i si).symm.mono_right inter_subset_left⟩
  have size := (h.cell (T:=P i ∩ C) inter_subset_right).B_size m
  rcases size with ⟨rank,⟨p,q⟩|⟨p,q⟩⟩
  · exact Or.inl (h.Bpart si rank p q)
  · exact Or.inr (h.rev.Bpart si rank q p)
set_option maxHeartbeats 800000 in
private theorem matchValue_flow {L R : Finset (ZMod N)} (diff : Four a b c d)
    (shape : Bpart a b c d L R ∨ Bpart c d a b R L) :
    matchValue L R {c} + matchValue L R {b,c,d} + matchValue L R {d} + matchValue L R {a,c,d} =
      matchValue L R {a,c} + matchValue L R {b,c} + matchValue L R {b,d} + matchValue L R {a,d} +
        matchValue L R {c,d} := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := diff
  have ba := ab.symm
  have ca := ac.symm
  have da := ad.symm
  have cb := bc.symm
  have db := bd.symm
  have dc := cd.symm
  unfold Bpart at shape
  rcases shape with
    (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩) | (⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩)
  all_goals
    simp only [matchValue,ind,insert_subset_iff,singleton_subset_iff,
      disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
    simp [*]
private theorem bSet_sum (s : Finset ι) (P Q : ι → Finset (ZMod N)) (sub : T ⊆ C) :
    ((bSet s P Q C T).card : ℚ) = ∑ i ∈ marksB s (trim C P) (trim C Q),
      matchValue (P i ∩ C) (Q i ∩ C) T := by
  unfold matchValue
  rw [sum_ind_eq]
  congr 2
  ext i
  simp only [mem_bSet,mem_filter,Matches]
  have iff0 : Disjoint (Q i) T ↔ Disjoint (Q i ∩ C) T := by
    refine ⟨fun h => h.mono_left inter_subset_left,fun h => disjoint_left.mpr ?_⟩
    intro x hx xt
    exact disjoint_left.mp h (mem_inter.mpr ⟨hx,sub xt⟩) xt
  rw [iff0]
set_option maxHeartbeats 800000 in
private theorem Face.sum_B (h : Face A s P Q z n C a b c d) :
    (bSet s P Q C {c}).card + (bSet s P Q C {b,c,d}).card +
      (bSet s P Q C {d}).card + (bSet s P Q C {a,c,d}).card =
    (bSet s P Q C {a,c}).card + (bSet s P Q C {b,c}).card +
      (bSet s P Q C {b,d}).card + (bSet s P Q C {a,d}).card +
      (bSet s P Q C {c,d}).card := by
  apply Nat.cast_injective (R:=ℚ)
  simp only [Nat.cast_add]
  have flow := sum_congr (show marksB s (trim C P) (trim C Q) = _ from rfl)
    (fun _ hi => matchValue_flow h.letters (h.pattern_B hi))
  simp only [sum_add_distrib] at flow
  rw [bSet_sum _ _ _ (by simp [h.core]),bSet_sum _ _ _ (by simp [h.core]),
    bSet_sum _ _ _ (by simp [h.core]),bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff]),
    bSet_sum _ _ _ (by simp [h.core,insert_subset_iff,singleton_subset_iff])]
  exact flow
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*}
variable {A C T U : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {i j : ι} {z a b c d : ZMod N}
private theorem Face.positive_edge (h : Face A s P Q z n C a b c d)
    (hi : i ∈ chosen s P Q C {c}) : 2 ≤ (trim C P i).card := by
  have cap := h.capacity hi
  rw [card_singleton] at cap
  have := h.big i (chosen_subset hi)
  have := h.original i (chosen_subset hi)
  omega
private theorem Face.edge_oriented (h : Face A s P Q z n C a b c d) :
    Oriented A (chosen s P Q C {c}) (trim C P) (trim C Q) n := by
  have cell := h.cell (T:={c}) (by simp [h.core])
  refine ⟨cell,?_⟩
  intro i hi
  have := (cell.B_size hi).2
  have := h.positive_edge (mem_B.mp hi).1
  omega
private theorem Face.edge_22 (h : Face A s P Q z n C a b c d) :
    small22 (chosen s P Q C {c}) (trim C P) (trim C Q) = aSet s P Q n C {c} := by
  ext i
  simp only [aSet,marksA,small22,mem_filter]
  constructor
  · intro hi
    have cap := h.capacity hi.1
    rw [card_singleton] at cap
    have := h.big i (chosen_subset hi.1)
    have := h.original i (chosen_subset hi.1)
    exact ⟨hi,by omega⟩
  · exact And.left
private theorem Face.edge_not_C (h : Face A s P Q z n C a b c d)
    (three : (bSet s P Q C {c}).card = 3) (mem : c ∈ T) : ¬ siteC s P Q C T := by
  rintro ⟨j,hj,p,q⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp q
  apply h.edge_oriented.no_common three (x:=x)
  intro i hi
  have ci := (mem_B.mp hi).1
  have ne : i ≠ j := by
    rintro rfl
    have := h.positive_edge ci
    omega
  obtain ⟨y,hy,yj⟩ := h.cross.comparable (singleton_subset_iff.mpr mem) ci hj ne
  exact (show y = x by simpa [hx] using yj) ▸ hy
private theorem Face.edge [NeZero N] (h : Face A s P Q z n C a b c d) :
    Edge (siteW s P Q C {c}) (bSet s P Q C {c}).card
      (aSet s P Q n C {a,c}).card (aSet s P Q n C {b,c}).card
      (siteC s P Q C {a,c}) (siteC s P Q C {b,c}) (siteC s P Q C {c,d}) := by
  classical
  have o := h.edge_oriented
  have no : ¬ siteC s P Q C {c} := by
    rintro ⟨i,hi,p,_⟩
    have := h.positive_edge hi
    omega
  have eq := h.edge_A.1
  have dj := h.edge_A.2
  have count : (aSet s P Q n C {c}).card =
      (aSet s P Q n C {a,c}).card + (aSet s P Q n C {b,c}).card := by
    rw [eq,card_union_of_disjoint dj]
  refine ⟨o.count,o.edge_bound no ?_,?_⟩
  · intro zero
    have lhs := o.edge_marked (fun _ hi => h.positive_edge hi) zero h.fixed_A
      (by rw [h.edge_22,eq]; exact subset_union_left)
    have rhs := o.edge_marked (fun _ hi => h.positive_edge hi) zero h.swapP.fixed_A
      (by rw [h.edge_22,eq]; exact subset_union_right)
    rw [h.edge_22,count,Nat.cast_add] at lhs rhs
    exact ⟨by linarith,by linarith⟩
  · intro three
    have zero : (aSet s P Q n C {c}).card = 0 := o.no_A three
    refine ⟨by omega,by omega,h.edge_not_C three (by simp),
      h.edge_not_C three (by simp),h.edge_not_C three (by simp)⟩
private theorem Face.upper_edge [NeZero N] (h : Face A s P Q z n C a b c d) :
    Edge (siteW s P Q C {b,c,d}) (bSet s P Q C {b,c,d}).card
      (aSet s P Q n C {b,c}).card (aSet s P Q n C {b,d}).card
      (siteC s P Q C {b,c}) (siteC s P Q C {b,d}) (siteC s P Q C {c,d}) := by
  have edge := h.rev.edge.symm
  have e : ({b,c,d} : Finset _) ⊆ C := by simp [h.core]
  have x : ({b,c} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have y : ({b,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have r : ({c,d} : Finset _) ⊆ C := by simp [h.core,insert_subset_iff,singleton_subset_iff]
  have diff := h.letters
  unfold Four at diff
  have ee : C \ {b,c,d} = {a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have xx : C \ {b,c} = {d,a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have yy : C \ {b,d} = {c,a} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have rr : C \ {c,d} = {a,b} := by
    rw [h.core]; ext t; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  rw [← siteW_rev _ _ _ e,← bSet_rev _ _ _ e,← aSet_rev _ _ _ _ x,← aSet_rev _ _ _ _ y,
    ← siteC_rev _ _ _ x,← siteC_rev _ _ _ y,← siteC_rev _ _ _ r,ee,xx,yy,rr]
  exact edge
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A C : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {z a b c d : ZMod N}
private theorem Face.scores (h : Face A s P Q z n C a b c d) :
    siteW s P Q C {c,d} + siteW s P Q C {a,c} + siteW s P Q C {b,c} +
      siteW s P Q C {b,d} + siteW s P Q C {a,d} + siteW s P Q C {c} +
      siteW s P Q C {b,c,d} + siteW s P Q C {d} + siteW s P Q C {a,c,d} ≤ 24 := by
  have center := h.center
  rw [h.sum_A] at center
  have third := h.swapQ.edge.symm
  rw [pair_comm d c] at third
  exact nine_scores h.corner h.swapP.corner h.swapP.swapQ.corner h.swapQ.corner center
    h.edge h.upper_edge third h.swapP.upper_edge.symm h.sum_B
private theorem Face.bound (h : Face A s P Q z n C a b c d) : total s P Q ≤ 51/256 := by
  have cov := cover_one h.letters h.meets
  rw [← h.core] at cov
  have bound : 2^C.card * total s P Q ≤
      localMass s P Q C {c} + localMass s P Q C {d} + localMass s P Q C {a,c} +
      localMass s P Q C {a,d} + localMass s P Q C {b,c} + localMass s P Q C {b,d} +
      localMass s P Q C {c,d} + localMass s P Q C {a,c,d} + localMass s P Q C {b,c,d} := by
    apply le_trans (cov.sum h.disj)
    simp only [add_assoc]
    repeat' apply sum_cons_le _ _ (localMass_nonneg s P Q C)
    exact le_of_eq (sum_singleton _ _)
  have w := h.scores
  rw [h.size] at bound
  unfold siteW score at w
  unfold localMass at bound
  linarith only [w,bound]
private theorem Fixed.balanced_single (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card)
    (single : (rankRows s P 2).card = 1) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 67/256 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (rankRows s P 2).card by omega)
  have pairs := h.pairs board bal
  have p := pairs.left i hi
  have q := pairs.right i hi
  obtain ⟨a,b,_,pi⟩ := card_eq_two.mp p
  obtain ⟨c,d,_,qi⟩ := card_eq_two.mp q
  have letters := pair_disj p q (pairs.disj i hi) pi qi
  have meet := h.meets board bal i hi
  rw [pi,qi] at meet
  have face : Face A (SignedRows.higher s P) P Q z (fun k => (P k).card) {a,b,c,d} a b c d :=
    ⟨h.higher board bal big,letters,rfl,meet,fun _ _ => rfl⟩
  change total s P Q ≤ 67/256
  rw [total_higher bal,single,Nat.cast_one]
  linarith only [face.bound]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
private theorem adjacent_binom (q : ℕ) :
    (2*q+4).choose (q+1) ≤ 4 * (2*q+2).choose q := by
  have a := Nat.add_one_mul_choose_eq (2*q+3) q
  have b := Nat.choose_mul_succ_eq (2*q+2) q
  rw [show 2*q+2+1-q = q+3 by omega] at b
  have pos : 0 < (q+1)*(q+3) := by positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (2*q+4) * ((2*q+2).choose q * (2*q+3)) := by
      rw [← mul_assoc, ← a, mul_assoc (2*q+4), ← b]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right ((2*q+2).choose q)
        (show (2*q+4)*(2*q+3) ≤ 4*((q+1)*(q+3)) by nlinarith)
      convert h using 1 <;> ring
private theorem ratio_boundary (q : ℕ) :
    4 * (2*q+2).choose q ≤ 2^(2*q+2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 2*(q+1)+2 = 2*q+2+2 by omega, pow_add]
    calc
      _ ≤ 4 * (4 * (2*q+2).choose q) := Nat.mul_le_mul_left _ (adjacent_binom q)
      _ ≤ _ := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_left 4 ih
private theorem ratio_imbalance {p q : ℕ} (h : q+2 ≤ p) : ratio p q ≤ 1/4 := by
  have bound : 4 * (p+q).choose q ≤ 2^(p+q) := by
    induction p, h using Nat.le_induction with
    | base =>
      rw [show q+2+q = 2*q+2 by omega]
      exact ratio_boundary q
    | succ p hp ih =>
      rw [show p.succ+q = p+q+1 by omega, pow_succ]
      have a := Nat.choose_mul_succ_eq (p+q) q
      rw [show p+q+1-q = p+1 by omega] at a
      have step : (p+q+1).choose q ≤ (p+q).choose q * 2 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
        rw [← a, mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact (Nat.mul_le_mul_left 4 step).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right 2 ih)
  unfold ratio
  rw [Nat.choose_symm_add]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ) < 4)).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast bound
private theorem ratio_comm (p q : ℕ) : ratio p q = ratio q p := by
  unfold ratio
  rw [Nat.choose_symm_add, Nat.add_comm]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}
private theorem Fixed.balanced_small (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 67/256 := by
  by_cases none : (rankRows s P 2).card = 0
  · have large (i : ι) (hi : i ∈ s) : 3 ≤ (P i).card := by
      have ne : (P i).card ≠ 2 := by
        intro eq
        have := card_pos.mpr (show (rankRows s P 2).Nonempty from ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩)
        omega
      have := big i hi
      omega
    exact (h.balanced_large board bal large).trans (by norm_num)
  by_cases one : (rankRows s P 2).card = 1
  · exact h.balanced_single board bal big one
  exact (h.balanced_multiple board bal big (by omega)).trans (by norm_num)
private theorem Fixed.balanced_slope (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
      67/256 + 3/512 - (3/512) * (rankRows s P 2).card := by
  by_cases multiple : 2 ≤ (rankRows s P 2).card
  · have count : ((rankRows s P 2).card : ℚ) ≤ 3 := by exact_mod_cast h.rank_two_count board bal
    linarith only [count,h.balanced_multiple board bal big multiple]
  · have count : ((rankRows s P 2).card : ℚ) ≤ 1 := by
      exact_mod_cast (show (rankRows s P 2).card ≤ 1 by omega)
    linarith only [count,h.balanced_small board bal big]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} {ι : Type*} [DecidableEq ι]
variable {A X Y : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}
private def coeff (C : Finset ι) (i : ι) : ℚ := if i ∈ C then 2 else 1
private def weighted (s C : Finset ι) (P Q : ι → Finset (ZMod N)) : ℚ :=
  ∑ i ∈ s, coeff C i * mass (P i).card (Q i).card
private theorem weighted_bound [NeZero N] (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (cross : Crossing s P Q) {c : ℚ} (nonneg : 0 ≤ c)
    (bound : ∀ i ∈ s, coeff C i * ratio (P i).card (Q i).card ≤ c) :
    weighted s C P Q ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right nonneg (bollobas hd cross)
private theorem weighted_strip (C : Finset ι) (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    weighted s C P Q =
      mass X.card Y.card * weighted s C (fun i => P i \ X) (fun i => Q i \ Y) := by
  unfold weighted
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm,← mass_remove,card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]
private theorem weighted_one [NeZero N] (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (cross : Crossing s P Q) (positive : ∀ i ∈ s, i ∈ C → 1 ≤ (P i).card + (Q i).card) :
    weighted s C P Q ≤ 1 := by
  apply weighted_bound hd cross (by norm_num)
  intro i hi
  rw [coeff]
  by_cases ci : i ∈ C
  · rw [if_pos ci]
    linarith [ratio_one (positive i hi ci)]
  rw [if_neg ci,one_mul]
  exact ratio_from (k:=0) (by norm_num) (by norm_num) (Nat.zero_le _)
private structure Mixed (A : Finset (ZMod N)) (s C : Finset ι) (P Q : ι → Finset (ZMod N))
    (z z' : ZMod N) : Prop extends Rows A s P Q where
  board : Board A
  cross : Crossing s P Q
  small : ∀ i ∈ s, i ∈ C →
    1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z
  other : ∀ i ∈ s, i ∉ C →
    ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2
omit [DecidableEq ι] in
private theorem Mixed.mono (h : Mixed A s C P Q z z') (sub : t ⊆ s) : Mixed A t C P Q z z' :=
  ⟨h.toRows.mono sub,h.board,h.cross.mono sub,fun i hi => h.small i (sub hi),
    fun i hi => h.other i (sub hi)⟩
private theorem Mixed.gain (h : Mixed A s C P Q z z') (i : ι) (hi : i ∈ s) :
    (P i).card + 1 ≤ (Q i).card := by
  by_cases ci : i ∈ C
  · exact (h.small i hi ci).2.1.ge
  rcases h.other i hi ci with ⟨e,_⟩ | e <;> omega
omit [DecidableEq ι] in
private theorem Mixed.strip_one (h : Mixed A s C P Q z z') (hx : ∀ i ∈ s, X ⊆ P i)
    (hy : ∀ i ∈ s, Y ⊆ Q i) (a : X.card = 1) (b : Y.card = 1)
    (large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card) :
    Mixed A s C (fun i => P i \ X) (fun i => Q i \ Y) (z - disp X Y) (z' - disp X Y) := by
  refine ⟨h.toRows.pin hx hy,h.board,h.cross.pin h.disj hx hy,?_,?_⟩
  · intro i hi ci
    obtain ⟨_,g,d⟩ := h.small i hi ci
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),a,b,
      disp_strip (hx i hi) (hy i hi),d]
    have := large i hi ci
    exact ⟨by omega,by omega,rfl⟩
  · intro i hi ci
    rw [card_sdiff_of_subset (hx i hi),card_sdiff_of_subset (hy i hi),a,b,
      disp_strip (hx i hi) (hy i hi)]
    have := card_le_card (hx i hi)
    rcases h.other i hi ci with ⟨g,d⟩ | g
    · exact Or.inl ⟨by omega,by rw [d]⟩
    · exact Or.inr (by omega)
private theorem Mixed.pinned [NeZero N] (h : Mixed A s C P Q z z')
    (pin : ∃ a, ∀ i ∈ s, a ∈ Q i)
    (positive : ∀ i ∈ s, (Q i).card = (P i).card + 1 → 1 ≤ (P i).card) :
    weighted s C P Q ≤ 1/2 := by
  obtain ⟨x,p⟩ := pin
  have hx (i : ι) (_ : i ∈ s) : (∅ : Finset _) ⊆ P i := empty_subset _
  have hy (i : ι) (hi : i ∈ s) : ({x} : Finset _) ⊆ Q i := singleton_subset_iff.mpr (p i hi)
  have bound := weighted_one (C:=C) (h.toRows.pin hx hy).disj (h.cross.pin h.disj hx hy) (by
    intro i hi ci
    rw [sdiff_empty]
    exact (positive i hi (h.small i hi ci).2.1).trans (Nat.le_add_right _ _))
  rw [weighted_strip C hx hy,card_empty,card_singleton,
    show mass 0 1 = 1/2 by norm_num [mass]]
  linarith
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}
private theorem Mixed.large (h : Mixed A s C P Q z z') (big : ∀ i ∈ s, 2 ≤ (P i).card) :
    weighted s C P Q ≤ 135/232 := by
  let T := s.filter (fun i => i ∈ C ∧ (P i).card = 2)
  have sub : T ⊆ s := filter_subset _ _
  have tp (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2.2
  have tc (i : ι) (hi : i ∈ T) := (mem_filter.mp hi).2.1
  have tq (i : ι) (hi : i ∈ T) : (Q i).card = 3 := by
    rw [(h.small i (sub hi) (tc i hi)).2.1,tp i hi]
  have marked : Fixed A T P Q z :=
    ⟨h.toRows.mono sub,fun i hi => (h.small i (sub hi) (tc i hi)).2.2⟩
  have size (i : ι) (hi : i ∈ s) : 3 ≤ (Q i).card := by
    have := big i hi
    have := h.gain i hi
    omega
  have charge := charge23 h.toRows h.board h.cross big size marked sub tp tq (z':=z') (by
    intro i hi p q
    by_cases ci : i ∈ C
    · exact Or.inl (h.small i hi ci).2.2
    rcases h.other i hi ci with ⟨_,e⟩ | e
    · exact Or.inr e
    · omega)
  have slack_bound : (T.card : ℚ) * (1/135) ≤ slack s P Q := by
    apply le_trans _ charge
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split <;> norm_num
  have bound : weighted s C P Q ≤ 135/232 * (1 - slack s P Q + T.card * (1/135)) := by
    unfold slack T weighted
    rw [sub_sub_cancel,← sum_ind_eq,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    have := big i hi
    have := h.gain i hi
    by_cases mark : i ∈ C ∧ (P i).card = 2
    · rw [ind_true mark,coeff,if_pos mark.1,(h.small i hi mark.1).2.1,mark.2]
      norm_num [mass,cost,Nat.choose]
    rw [ind_false mark,zero_mul,add_zero,← ratio_mul_cost,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (cost_pos _ _).le
    rw [coeff]
    by_cases ci : i ∈ C
    · rw [if_pos ci]
      have ne : (P i).card ≠ 2 := fun e => mark ⟨ci,e⟩
      linarith [ratio_seven (show 7 ≤ (P i).card + (Q i).card by omega)]
    · rw [if_neg ci,one_mul]
      exact (ratio_one (by omega)).trans (by norm_num)
  linarith only [slack_bound,bound]
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N} {i j : ι}
omit [NeZero N] [DecidableEq ι] in
private theorem Mixed.small_positions (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (hj : j ∈ s) (cj : j ∈ C) (two : (P j).card = 1) (ne : i ≠ j) :
    ∃ X Y : Finset (ZMod N), X.card = 2 ∧ Y.card = 2 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → X ⊆ P k ∧ Y ⊆ Q k := by
  obtain ⟨_,gi,ei⟩ := h.small i hi ci
  obtain ⟨_,gj,ej⟩ := h.small j hj cj
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨y,hy⟩ := card_eq_one.mp two
  have iy := h.cross.symm.singleton hi hj ne hy
  have jx := h.cross.symm.singleton hj hi ne.symm hx
  have xi : x ∈ P i := by simp [hx]
  have yj : y ∈ P j := by simp [hy]
  have xy : x ≠ y := fun e => disjoint_left.mp (h.disj i hi) xi (e.symm ▸ iy)
  obtain ⟨u,yu,ui⟩ := pair_of_member (show (Q i).card = 2 by omega) iy
  obtain ⟨v,xv,vj⟩ := pair_of_member (show (Q j).card = 2 by omega) jx
  have uv : u ≠ v := by
    intro same
    rw [hx,ui] at ei
    rw [hy,vj] at ej
    simp [disp,yu,xv] at ei ej
    rw [same] at ei
    apply xy
    exact h.board.double _ (h.pos _ hi xi) _ (h.pos _ hj yj) (by linear_combination ei - ej)
  refine ⟨{u,v},{x,y},card_pair uv,card_pair xy,?_⟩
  intro k hk ki kj
  have kx := h.cross.symm.singleton hk hi ki hx
  have ky := h.cross.symm.singleton hk hj kj hy
  have ku : u ∈ P k := by
    obtain ⟨a,ak,ai⟩ := h.cross k hk i hi ki
    rw [ui,mem_insert,mem_singleton] at ai
    rcases ai with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) ak ky)
    · exact ak
  have kv : v ∈ P k := by
    obtain ⟨a,ak,aj⟩ := h.cross k hk j hj kj
    rw [vj,mem_insert,mem_singleton] at aj
    rcases aj with rfl | rfl
    · exact False.elim (disjoint_left.mp (h.disj k hk) ak kx)
    · exact ak
  exact ⟨insert_subset ku (singleton_subset_iff.mpr kv),insert_subset kx (singleton_subset_iff.mpr ky)⟩
private theorem Mixed.two_small (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (hj : j ∈ s) (cj : j ∈ C) (two : (P j).card = 1) (ne : i ≠ j) :
    weighted s C P Q ≤ 9/16 := by
  obtain ⟨X,Y,x,y,pin⟩ := h.small_positions hi ci one hj cj two ne
  let t := s \ {i,j}
  have sub : t ⊆ s := sdiff_subset
  have fixed (k : ι) (hk : k ∈ t) : X ⊆ P k ∧ Y ⊆ Q k := by
    have no := (mem_sdiff.mp hk).2
    simp only [mem_insert,mem_singleton,not_or] at no
    exact pin k (sub hk) no.1 no.2
  have hx (k : ι) (hk : k ∈ t) := (fixed k hk).1
  have hy (k : ι) (hk : k ∈ t) := (fixed k hk).2
  have g := h.mono sub
  have rest := weighted_one (C:=C) (g.toRows.pin hx hy).disj (g.cross.pin g.disj hx hy) (by
    intro k hk ck
    have := (g.small k hk ck).2.1
    have := card_le_card (hx k hk)
    rw [card_sdiff_of_subset (hx k hk),card_sdiff_of_subset (hy k hk),x,y]
    omega)
  have bound : weighted t C P Q ≤ 1/16 := by
    rw [weighted_strip C hx hy,x,y,show mass 2 2 = 1/16 by norm_num [mass]]
    linarith
  have split : weighted s C P Q = weighted t C P Q + weighted {i,j} C P Q :=
    (sum_sdiff (show ({i,j} : Finset _) ⊆ s from insert_subset hi (singleton_subset_iff.mpr hj))).symm
  have part : weighted {i,j} C P Q = 1/2 := by
    unfold weighted
    rw [sum_pair ne,(h.small i hi ci).2.1,(h.small j hj cj).2.1,one,two]
    norm_num [coeff,ci,cj,mass]
  rw [split,part]
  linarith
private theorem Mixed.after_one (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (one : (P i).card = 1)
    (large : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card) :
    weighted (s.erase i) C P Q ≤ 3/8 := by
  have sub := erase_subset i s
  have pin (k : ι) (hk : k ∈ s.erase i) :=
    h.cross.symm.forced (sub hk) hi (mem_erase.mp hk).1 one
  have empty (k : ι) (_ : k ∈ s.erase i) : (∅ : Finset _) ⊆ P k := empty_subset _
  have g := h.mono sub
  have bound : weighted (s.erase i) C (fun k => P k \ ∅) (fun k => Q k \ P i) ≤ 3/4 := by
    apply weighted_bound (g.toRows.pin empty pin).disj (g.cross.pin g.disj empty pin) (by norm_num)
    intro k hk
    have ne := (mem_erase.mp hk).1
    rw [coeff,sdiff_empty,card_sdiff_of_subset (pin k hk),one]
    have gain := g.gain k hk
    by_cases ck : k ∈ C
    · rw [if_pos ck]
      have := large k (sub hk) ck ne
      linarith [ratio_three (show 3 ≤ (P k).card + ((Q k).card - 1) by omega)]
    · rw [if_neg ck,one_mul]
      obtain ⟨x,hx,_⟩ := h.cross k (sub hk) i hi ne
      have := card_pos.mpr (show (P k).Nonempty from ⟨x,hx⟩)
      exact (ratio_one (by omega)).trans (by norm_num)
  rw [weighted_strip C empty pin,card_empty,one,show mass 0 1 = 1/2 by norm_num [mass]]
  linarith
private theorem Mixed.coarse (h : Mixed A s C P Q z z') : weighted s C P Q ≤ 5/8 := by
  by_cases small : ∃ i ∈ s, i ∈ C ∧ (P i).card = 1
  · obtain ⟨i,hi,ci,one⟩ := small
    by_cases extra : ∃ j ∈ s, j ∈ C ∧ (P j).card = 1 ∧ j ≠ i
    · obtain ⟨j,hj,cj,two,ne⟩ := extra
      exact (h.two_small hi ci one hj cj two ne.symm).trans (by norm_num)
    have rest := h.after_one hi one (by
      intro j hj cj ne
      have := (h.small j hj cj).1
      by_contra! no
      exact extra ⟨j,hj,cj,by omega,ne⟩)
    have split : weighted s C P Q = 1/4 + weighted (s.erase i) C P Q := by
      unfold weighted
      rw [← add_sum_erase s _ hi,(h.small i hi ci).2.1,one]
      norm_num [coeff,ci,mass]
    linarith
  apply weighted_bound h.disj h.cross (by norm_num)
  intro i hi
  have := h.gain i hi
  rw [coeff]
  by_cases ci : i ∈ C
  · rw [if_pos ci]
    have := (h.small i hi ci).1
    have ne : (P i).card ≠ 1 := fun e => small ⟨i,hi,ci,e⟩
    linarith [ratio_five (show 5 ≤ (P i).card + (Q i).card by omega)]
  · rw [if_neg ci,one_mul]
    exact (ratio_one (by omega)).trans (by norm_num)
end
end Research.Modulus.SignedRows
end

section
namespace Research.Modulus.SignedRows
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
variable {A : Finset (ZMod N)} {s t C : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N} {i : ι}
private theorem Mixed.one_small (h : Mixed A s C P Q z z')
    (hi : i ∈ s) (ci : i ∈ C) (one : (P i).card = 1)
    (large : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card) : weighted s C P Q ≤ 9/16 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp one
  obtain ⟨u,v,_,pair⟩ := card_eq_two.mp (show (Q i).card = 2 by rw [(h.small i hi ci).2.1,one])
  let L := (s.erase i).filter (fun k => u ∈ P k)
  let R := (s.erase i).filter (fun k => u ∉ P k)
  have part (t : Finset ι) (sub : t ⊆ s.erase i) (a : ZMod N) (fix : ∀ k ∈ t, a ∈ P k) :
      weighted t C P Q ≤ 5/32 := by
    have incl := sub.trans (erase_subset i s)
    have pin (k : ι) (hk : k ∈ t) : ({a} : Finset _) ⊆ P k := singleton_subset_iff.mpr (fix k hk)
    have neg (k : ι) (hk : k ∈ t) : ({x} : Finset _) ⊆ Q k :=
      singleton_subset_iff.mpr (h.cross.symm.singleton (incl hk) hi (mem_erase.mp (sub hk)).1 hx)
    have residual := (h.mono incl).strip_one pin neg (card_singleton _) (card_singleton _)
      (fun k hk ck => large k (incl hk) ck (mem_erase.mp (sub hk)).1)
    rw [weighted_strip C pin neg,card_singleton,card_singleton,
      show mass 1 1 = 1/4 by norm_num [mass]]
    linarith only [residual.coarse]
  have left := part L (filter_subset _ _) u (fun _ hk => (mem_filter.mp hk).2)
  have right := part R (filter_subset _ _) v (by
    intro k hk
    obtain ⟨mem,notu⟩ := mem_filter.mp hk
    obtain ⟨ne,sk⟩ := mem_erase.mp mem
    obtain ⟨y,yk,yi⟩ := h.cross k sk i hi ne
    rw [pair,mem_insert,mem_singleton] at yi
    rcases yi with rfl | rfl
    · exact False.elim (notu yk)
    · exact yk)
  have split : weighted s C P Q = 1/4 + (weighted L C P Q + weighted R C P Q) := by
    unfold weighted L R
    rw [sum_filter_add_sum_filter_not,← add_sum_erase s _ hi,(h.small i hi ci).2.1,one]
    norm_num [coeff,ci,mass]
  linarith only [split,left,right]
private theorem Mixed.none_small (h : Mixed A s C P Q z z')
    (large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card) : weighted s C P Q ≤ 135/232 := by
  by_cases big : ∀ i ∈ s, 2 ≤ (P i).card
  · exact h.large big
  push Not at big
  obtain ⟨i,hi,tiny⟩ := big
  have ci : i ∉ C := fun c => (not_le.mpr tiny) (large i hi c)
  rcases show (P i).card = 0 ∨ (P i).card = 1 by omega with zero | one
  · have eq := h.cross.alone hi (card_eq_zero.mp zero)
    unfold weighted
    rw [eq,sum_singleton,coeff,if_neg ci]
    rcases h.other i hi ci with ⟨g,_⟩ | g <;> norm_num [mass,g,zero]
  · have rest := h.after_one hi one (fun j hj cj _ => large j hj cj)
    have size : mass (P i).card (Q i).card ≤ 1/8 := by
      rcases h.other i hi ci with ⟨g,_⟩ | g <;> norm_num [mass,g,one]
    have split : weighted s C P Q = mass (P i).card (Q i).card + weighted (s.erase i) C P Q := by
      unfold weighted
      rw [← add_sum_erase s _ hi,coeff,if_neg ci,one_mul]
    linarith only [rest,size,split]
private theorem Mixed.high (h : Mixed A s C P Q z z') : weighted s C P Q ≤ 135/232 := by
  by_cases large : ∀ i ∈ s, i ∈ C → 2 ≤ (P i).card
  · exact h.none_small large
  push Not at large
  obtain ⟨i,hi,ci,sm⟩ := large
  have one : (P i).card = 1 := by have := (h.small i hi ci).1; omega
  by_cases rest : ∀ j ∈ s, j ∈ C → j ≠ i → 2 ≤ (P j).card
  · exact (h.one_small hi ci one rest).trans (by norm_num)
  push Not at rest
  obtain ⟨j,hj,cj,ne,low⟩ := rest
  have two : (P j).card = 1 := by have := (h.small j hj cj).1; omega
  exact (h.two_small hi ci one hj cj two ne.symm).trans (by norm_num)
private theorem weighted_high (h : Rows A s P Q) (board : Board A) (cross : Crossing s P Q)
    (small : ∀ i ∈ s, i ∈ C →
      1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z)
    (other : ∀ i ∈ s, i ∉ C →
      ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2) :
    (∑ i ∈ s, (if i ∈ C then 2 else 1) * mass (P i).card (Q i).card) ≤ 135/232 :=
  (show Mixed A s C P Q z z' from ⟨h,board,cross,small,other⟩).high
private theorem weighted_pinned (h : Rows A s P Q) (board : Board A) (cross : Crossing s P Q)
    (small : ∀ i ∈ s, i ∈ C →
      1 ≤ (P i).card ∧ (Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z)
    (other : ∀ i ∈ s, i ∉ C →
      ((Q i).card = (P i).card + 1 ∧ disp (P i) (Q i) = z') ∨ (Q i).card = (P i).card + 2)
    (pin : ∃ a, ∀ i ∈ s, a ∈ Q i)
    (positive : ∀ i ∈ s, (Q i).card = (P i).card + 1 → 1 ≤ (P i).card) :
    (∑ i ∈ s, (if i ∈ C then 2 else 1) * mass (P i).card (Q i).card) ≤ 1/2 :=
  (show Mixed A s C P Q z z' from ⟨h,board,cross,small,other⟩).pinned pin positive
end
end Research.Modulus.SignedRows
end

section
open Finset Arxiv.«2607.08366» Research.Modulus Research.Modulus.SignedRows

private theorem valid_iff_isValidMod {N : ℕ} {A : Finset (ZMod N)} : Valid A ↔ IsValidMod A := by
  constructor <;> intro hv w hlen hsum
  · exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)
  · exact hv w hlen (by simpa only [nsmul_eq_mul] using hsum)

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R2_H2_R1.H1 := by
  intro M _ A hvm hinj
  have board : Board A := ⟨valid_iff_isValidMod.mpr hvm, fun x hx y hy e => hinj x hx y hy e⟩
  refine ⟨?_, ?_⟩
  · intro s z hall
    have hf : Fixed A s Prod.fst Prod.snd z :=
      ⟨⟨fun i hi => (hall i hi).1, fun i hi => (hall i hi).2.1,
        fun i hi => (hall i hi).2.2.1, fun i _ j _ h1 h2 => Prod.ext h1 h2⟩,
       fun i hi => (hall i hi).2.2.2.1⟩
    exact hf.balanced_small board (fun i hi => (hall i hi).2.2.2.2.1) (fun i hi => (hall i hi).2.2.2.2.2)
  · intro s C z z' hrows hcross hsmall hother
    have hr : Rows A s Prod.fst Prod.snd :=
      ⟨fun i hi => (hrows i hi).1, fun i hi => (hrows i hi).2.1,
       fun i hi => (hrows i hi).2.2, fun i _ j _ h1 h2 => Prod.ext h1 h2⟩
    refine ⟨weighted_high hr board hcross hsmall hother, ?_⟩
    intro hpin hpos1
    exact weighted_pinned hr board hcross hsmall hother hpin hpos1

end
