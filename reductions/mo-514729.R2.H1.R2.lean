import OMAReductions.R_mo_514729_R2
import Mathlib

-- Reduction mo-514729.R2.H1.R2 of step mo-514729.R2.H1
-- Credit: @Valdemar1703

/-!
# Many copies with a shared count

MO 514729, https://arxiv.org/abs/2609.05546, Conjecture 3.1.
Uniform k-subset entropies for count-revealing sums were discussed by rongou
in desk note 3048537. Here no count assumption is made on the input. Take
independent copies and disclose just two extra totals across *all* copies.
They refine the output but cost only logarithmic entropy. In the refined
law every fiber has a fixed count and hence a uniform posterior whenever it is
observed. A logarithmic error in the Jensen inequality also disappears.

For the independent-copy and large-base device see also Abbe, Li and Madiman,
https://arxiv.org/abs/1512.00135, Theorem 4. Here we retain the sums of all
copies and use a separate scale for two shared totals. All the calculations
below concern finite sums over the masks or their observed values.
-/

namespace OMA.R_mo_514729_R2_H1_R2

open OMA.S_mo_514729 Finset

theorem entropy_divide (d : ℕ) (hd : 0 < d) (v : Fin d → ℝ)
    (hv : ∀ j, 0 ≤ v j) :
    let a := ∑ j, v j
    a * Real.log a - a * Real.log d ≤ ∑ j, v j * Real.log (v j) := by
  intro a
  have ha : 0 ≤ a := Finset.sum_nonneg fun j _ => hv j
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases ha.eq_or_lt with h0 | h
  · have all0 : ∀ j, v j = 0 := by
      intro j
      exact le_antisymm ((Finset.single_le_sum (f := v) (fun j _ => hv j)
        (Finset.mem_univ j) : v j ≤ a).trans h0.ge) (hv j)
    simp [← h0, all0]
  have aux (j : Fin d) : v j * (Real.log a - Real.log d) + v j - a / d ≤
      v j * Real.log (v j) := by
    rcases (hv j).eq_or_lt with h0 | hj
    · simp [← h0, div_nonneg h.le hd'.le]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < a / d / v j by positivity)
    rw [Real.log_div (by positivity) hj.ne', Real.log_div h.ne' hd'.ne'] at hlog
    have hu := mul_le_mul_of_nonneg_right hlog hj.le
    rw [sub_mul (a / d / v j), div_mul_cancel₀ _ hj.ne'] at hu
    linarith
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun j _ => aux j)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne']
  change a * _ - a * _ ≤ a * _ + a - a
  exact le_of_eq (by ring)

theorem split_sum {Ω Z : Type} [Fintype Ω] [DecidableEq Z] (X : Ω → Z) (f : Ω → ℝ)
    (S : Finset Z) (hS : ∀ a, X a ∈ S) (g : Z → ℝ) :
    (∑ a, f a * g (X a)) =
      ∑ z ∈ S, (∑ a, if X a = z then f a else 0) * g z := by
  conv_lhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (g := X) (t := S) (fun a _ => hS a)]
  refine sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem auxiliary_channel {Ω Z : Type} [Fintype Ω] [DecidableEq Z] (d : ℕ) (hd : 0 < d)
    (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1)
    (X : Ω → Z) (Y : Ω → Fin d) :
    let a := fun z => ∑ i, if X i = z then f i else 0
    let b := fun z j => ∑ i, if X i = z ∧ Y i = j then f i else 0
    (-(∑ i, f i * Real.log (a (X i)))) ≤ -(∑ i, f i * Real.log (b (X i) (Y i))) ∧
    (-(∑ i, f i * Real.log (b (X i) (Y i)))) ≤
      -(∑ i, f i * Real.log (a (X i))) + Real.log d := by
  classical
  intro a b
  constructor
  · apply neg_le_neg
    refine sum_le_sum fun i _ => ?_
    rcases (hf i).eq_or_lt with h | h
    · simp [← h]
    apply mul_le_mul_of_nonneg_left _ h.le
    apply Real.log_le_log
    · unfold b
      refine lt_of_lt_of_le h ?_
      apply le_trans (b := if X i = X i ∧ Y i = Y i then f i else 0) (by simp)
      exact single_le_sum (f := fun j => if X j = X i ∧ Y j = Y i then f j else 0)
        (fun j _ => by split <;> simp [hf]) (mem_univ i)
    unfold b a
    exact sum_le_sum fun j _ => by
      by_cases h : X j = X i <;> by_cases k : Y j = Y i <;> simp [h,k,hf]
  · let S := univ.image X
    have mem (i : Ω) : X i ∈ S := mem_image_of_mem X (mem_univ i)
    have hsum : ∑ z ∈ S, a z = 1 := by
      simpa only [mul_one,hs,a] using (split_sum X f S mem (fun _ => 1)).symm
    have group : (∑ i, f i * Real.log (b (X i) (Y i))) =
        ∑ z ∈ S, ∑ j, b z j * Real.log (b z j) := by
      rw [split_sum (fun i => (X i,Y i)) f (S ×ˢ univ)
        (fun i => mem_product.mpr ⟨mem i, mem_univ _⟩) (fun q => Real.log (b q.1 q.2))]
      simp only [Finset.sum_product, Prod.mk.injEq, b]
    have eq (z : Z) : ∑ j, b z j = a z := by
      unfold b a
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : X i = z <;> simp [h]
    have step (z : Z) (_ : z ∈ S) :
        a z * Real.log (a z) - a z * Real.log d ≤ ∑ j, b z j * Real.log (b z j) := by
      have h := entropy_divide d hd (b z) fun j =>
        sum_nonneg fun i _ => by split <;> simp [hf]
      simpa only [eq] using h
    have r := sum_le_sum step
    rw [sum_sub_distrib, ← sum_mul, hsum, one_mul] at r
    rw [group, split_sum X f S mem (fun z => Real.log (a z))]
    change _ ≤ -(∑ z ∈ S, a z * Real.log (a z)) + _
    linarith

theorem iid_marginal {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    (f : Ω → ℝ) (hs : ∑ i, f i = 1) (g : Ω → ℝ) (j : I) :
    (∑ x : I → Ω, (∏ i, f (x i)) * g (x j)) = ∑ a, f a * g a := by
  let row : I → Ω → ℝ := fun i a => f a * if j = i then g a else 1
  have one (i : I) : ∑ a, row i a = if j = i then ∑ a, f a * g a else 1 := by
    by_cases h : j = i <;> simp [h,row,hs]
  calc
    _ = ∑ x : I → Ω, ∏ i, row i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      unfold row
      rw [prod_mul_distrib]
      simp
    _ = ∏ i, ∑ a, row i a := (Fintype.prod_sum row).symm
    _ = _ := by simp [one]

theorem iid_cells {Ω Z I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [DecidableEq Z] (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1)
    (X : Ω → Z) :
    let a := fun z => ∑ i, if X i = z then f i else 0
    let P := fun x : I → Ω => ∏ i, f (x i)
    let A := fun x : I → Ω => fun i => X (x i)
    (∑ x, P x * Real.log (∑ y, if A y = A x then P y else 0)) =
      (Fintype.card I : ℝ) * (∑ i, f i * Real.log (a (X i))) := by
  intro a P A
  have cell (x : I → Ω) :
      ∑ y, (if A y = A x then P y else 0) = ∏ i, a (X (x i)) := by
    unfold a
    rw [Fintype.prod_sum (fun i y => if X y = X (x i) then f y else 0)]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : A y = A x
    · rw [if_pos h]
      exact prod_congr rfl fun i _ => (if_pos (show X (y i) = X (x i) from congrFun h i)).symm
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ i) (if_neg (show X (y i) ≠ X (x i) from hi))).symm
  have term (x : I → Ω) :
      P x * Real.log (∑ y, if A y = A x then P y else 0) =
      ∑ i, P x * Real.log (a (X (x i))) := by
    rw [cell, ← mul_sum]
    by_cases z : P x = 0
    · simp [z]
    congr 1
    apply Real.log_prod
    intro i hi
    have e : f (x i) ≠ 0 := (Finset.prod_ne_zero_iff.mp z) i hi
    apply ne_of_gt
    have hb := lt_of_le_of_ne (hf (x i)) (Ne.symm e)
    refine lt_of_lt_of_le hb ?_
    simpa only [if_true] using
      (single_le_sum (f := fun b => if X b = X (x i) then f b else 0)
        (fun b _ => by split <;> simp [hf]) (mem_univ (x i)))
  rw [sum_congr rfl (fun x _ => term x), sum_comm]
  have marg (i : I) : ∑ x, P x * Real.log (a (X (x i))) =
      ∑ x, f x * Real.log (a (X x)) :=
    iid_marginal f hs (fun b => Real.log (a (X b))) i
  simp only [marg, sum_const, card_univ, nsmul_eq_mul]

theorem mask_mass {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) :
    (∑ x : I → Bool, ∏ i, if x i then (1-p) else p) = (1:ℝ) := by
  rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => if b then 1-p else p)]
  simp

theorem mask_eval {I : Type} [Fintype I] (p : ℝ) (x : I → Bool) :
    (∏ i, if x i then 1-p else p) =
      (1-p)^(∑ i, if x i then 1 else 0 : ℕ) *
        p^(Fintype.card I - (∑ i, if x i then 1 else 0 : ℕ)) := by
  rw [← Finset.card_univ, Finset.sum_boole]
  have h := Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (fun i => x i = true) (fun i => if x i then 1-p else p)
  rw [← h]
  have a : ∏ i ∈ univ.filter (fun i => x i = true), (if x i then 1-p else p) =
      (1-p)^((univ.filter (fun i => x i = true)).card) := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => if_pos (mem_filter.mp hi).2
  have b : ∏ i ∈ univ.filter (fun i => ¬ x i = true), (if x i then 1-p else p) =
      p^((univ.filter (fun i => ¬ x i = true)).card) := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => if_neg (mem_filter.mp hi).2
  rw [a,b]
  have c := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
  simp only [Nat.cast_id]
  rw [← c, Nat.add_sub_cancel_left]

theorem mask_entropy {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) :
    let P := fun x : I → Bool => ∏ i, if x i then 1-p else p
    ∑ x, P x * Real.log (P x) =
      (Fintype.card I:ℝ) * ((1-p) * Real.log (1-p) + p*Real.log p) := by
  intro P
  let f : Bool → ℝ := fun b => if b then 1-p else p
  have h : ∑ b, f b = 1 := by simp [f]
  have term (x : I → Bool) :
      P x * Real.log (P x) = ∑ i, P x * Real.log (f (x i)) := by
    rw [← mul_sum]
    by_cases hz : P x = 0
    · simp [hz]
    change _ * Real.log (∏ i, f (x i)) = _
    rw [Real.log_prod (Finset.prod_ne_zero_iff.mp hz)]
  rw [sum_congr rfl (fun x _ => term x),sum_comm]
  have e (i : I) : ∑ x, P x * Real.log (f (x i)) = ∑ b, f b * Real.log (f b) :=
    iid_marginal f h (fun b => Real.log (f b)) i
  simp only [e, sum_const, card_univ, nsmul_eq_mul, Fintype.sum_bool, f, if_true,
    Bool.false_eq_true, if_false]

theorem mask_collapse {I Z : Type} [Fintype I] [DecidableEq I] [DecidableEq Z]
    (p : ℝ) (X : (I → Bool) → Z)
    (hc : ∀ s t, X t = X s →
        (∑ i, if t i then 1 else 0 : ℕ) = ∑ i, if s i then 1 else 0) :
    let P := fun s : I → Bool => ∏ i, if s i then 1-p else p
    let M := fun s => (univ.filter fun t => X t = X s).card;
    -(∑ s, P s * Real.log (∑ t, if X t = X s then P t else 0)) =
      (Fintype.card I : ℝ) * (-(1-p)*Real.log (1-p) - p*Real.log p) -
        ∑ s, P s * Real.log (M s) := by
  intro P M
  have coll (s : I → Bool) : (∑ t, if X t = X s then P t else 0) = (M s:ℝ) * P s := by
    rw [← sum_filter]
    calc
      _ = ∑ _t ∈ univ.filter (fun t => X t = X s), P s := by
        refine sum_congr rfl fun t ht => ?_
        unfold P
        rw [mask_eval p t,mask_eval p s,hc s t (mem_filter.mp ht).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have term (s : I → Bool) :
      P s * Real.log (∑ t, if X t = X s then P t else 0) =
      P s * Real.log (P s) + P s * Real.log (M s) := by
    rw [coll]
    by_cases hz : P s = 0
    · simp [hz]
    have hm : 0 < M s := Finset.card_pos.mpr ⟨s, by simp⟩
    rw [Real.log_mul (by positivity) hz]
    ring
  have eh : (∑ s, P s * Real.log (P s)) =
      (Fintype.card I:ℝ) * ((1-p) * Real.log (1-p) + p*Real.log p) := mask_entropy p
  rw [sum_congr rfl (fun s _ => term s), sum_add_distrib, eh]
  ring

theorem logarithmic_error (m : ℕ) (u : ℝ)
    (h : ∀ K : ℕ, (K:ℝ)*u ≤ 4 * Real.log ((K:ℝ)*m + 1)) : u ≤ 0 := by
  by_contra! hpos
  obtain ⟨L,hL⟩ := exists_nat_gt (8*((m:ℝ)+1) / u)
  have hlo : (0:ℝ) < L := lt_trans (by positivity) hL
  have one : (1:ℝ) ≤ L := by
    exact_mod_cast (show 1 ≤ L from Nat.succ_le_of_lt (by exact_mod_cast hlo))
  have small : (L:ℝ)^2*m + 1 ≤ ((L:ℝ)*(m+1))^2 := by
    have e : (m:ℝ)+1 ≤ ((m:ℝ)+1)^2 := by nlinarith
    have e' := mul_le_mul_of_nonneg_left e (sq_nonneg (L:ℝ))
    rw [mul_pow]
    nlinarith
  have hlog := Real.log_le_log (by positivity) small
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hlog' := Real.log_le_sub_one_of_pos (show (0:ℝ) < (L:ℝ)*(m+1) by positivity)
  have hi := h (L^2)
  rw [Nat.cast_pow] at hi
  have hbig := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hL) hlo
  linarith

theorem reveal_nat {Ω Z : Type} [Fintype Ω] [DecidableEq Z] (d : ℕ) (hd : 0 < d)
    (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1)
    (X : Ω → Z) (Y : Ω → ℕ) (hY : ∀ i, Y i < d) :
    let A := -(∑ i, f i * Real.log (∑ j, if X j = X i then f j else 0))
    let B := -(∑ i, f i * Real.log (∑ j, if (X j,Y j) = (X i,Y i) then f j else 0))
    A ≤ B ∧ B ≤ A + Real.log d := by
  let V : Ω → Fin d := fun i => ⟨Y i, hY i⟩
  have eq (i j : Ω) : V j = V i ↔ Y j = Y i := Fin.ext_iff
  simpa only [Prod.mk.injEq, eq] using auxiliary_channel d hd f hf hs X V

theorem reveal_indices {I Z : Type} [Fintype I] [DecidableEq I] [DecidableEq Z]
    (tag : I → ℕ) (ht : ∀ i, tag i < Fintype.card I)
    (f : (I → Bool) → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1)
    (X : (I → Bool) → Z) :
    let Y := fun s : I → Bool =>
      (X s, (∑ i, if s i then 1 else 0 : ℕ), ∑ i, if s i then tag i else 0)
    let A := -(∑ i, f i * Real.log (∑ j, if X j = X i then f j else 0))
    let B := -(∑ i, f i * Real.log (∑ j, if Y j = Y i then f j else 0))
    A ≤ B ∧ B ≤ A + 3*Real.log ((Fintype.card I:ℝ)+1) := by
  intro Y A B
  let N := Fintype.card I
  let k := fun s : I → Bool => (∑ i, if s i then 1 else 0 : ℕ)
  let t := fun s : I → Bool => ∑ i, if s i then tag i else 0
  have h1 (s : I → Bool) : k s < N+1 := by
    refine Nat.lt_succ_of_le (le_trans ?_ (show (∑ _i : I, 1 : ℕ) ≤ N by simp [N]))
    exact sum_le_sum (fun i _ => by split <;> simp)
  have h2 (s : I → Bool) : t s < (N+1)^2 := by
    have e : t s ≤ ∑ _i : I, N := sum_le_sum fun i _ => by
      split
      · exact le_of_lt (ht i)
      · exact Nat.zero_le _
    have c : (∑ _i : I, N) = N*N := by simp [N]
    rw [c] at e
    nlinarith
  let V := fun i => (X i,k i)
  let C := -(∑ i, f i * Real.log (∑ j, if V j = V i then f j else 0))
  obtain ⟨l,u⟩ := reveal_nat (N+1) (by omega) f hf hs X k h1
  obtain ⟨l',u'⟩ := reveal_nat ((N+1)^2) (by positivity) f hf hs V t h2
  have h : C ≤ B ∧ B ≤ C + Real.log (↑((N+1)^2 : ℕ) : ℝ) := by
    simpa only [C,B,V,Y,k,t,Prod.mk.injEq,and_assoc] using And.intro l' u'
  refine ⟨le_trans l h.1, ?_⟩
  change C ≤ A + Real.log (↑(N+1:ℕ) : ℝ) at u
  have hu := h.2
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hu
  rw [Nat.cast_add, Nat.cast_one] at u
  change B ≤ A + 3 * Real.log ((N:ℝ)+1)
  linarith

theorem iid_mask {m : ℕ} (K : ℕ) (w : Fin m → ℕ) (p : ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) (1/2)) :
    let f := fun s : Fin m → Bool => ∏ i, if s i then 1-p else p
    let S := fun s : Fin m → Bool => ∑ i, if s i then w i else 0
    let P := fun s : Fin K × Fin m → Bool => ∏ i, if s i then 1-p else p
    let X := fun s : Fin K × Fin m → Bool => fun j : Fin K => ∑ i, if s (j,i) then w i else 0
    (∑ s, P s * Real.log (∑ t, if X t = X s then P t else 0)) =
      (K:ℝ) * (∑ s, f s * Real.log (∑ t, if S t = S s then f t else 0)) := by
  intro f S P X
  have hf (s : Fin m → Bool) : 0 ≤ f s :=
    prod_nonneg fun i _ => by split <;> linarith [hp.1, hp.2]
  have hs : ∑ s, f s = 1 := mask_mass p
  let e := Equiv.curry (Fin K) (Fin m) Bool
  let A := fun x : Fin K → Fin m → Bool => fun i => S (x i)
  let F := fun x : Fin K → Fin m → Bool => ∏ i, f (x i)
  have he (s : Fin K × Fin m → Bool) : P s = F (e s) := by
    unfold P
    rw [Fintype.prod_prod_type]
    rfl
  have hc (s : Fin K × Fin m → Bool) :
      (∑ t, if X t = X s then P t else 0) =
      ∑ y, if A y = A (e s) then F y else 0 := by
    apply Fintype.sum_equiv e
    intro t
    rw [he]
    rfl
  have h := iid_cells (I := Fin K) f hf hs S
  rw [Fintype.card_fin] at h
  refine Eq.trans ?_ h
  apply Fintype.sum_equiv e
  intro s
  rw [he, hc]

theorem row_measurement {m K : ℕ} (w : Fin m → ℕ) (s : Fin K × Fin m → Bool) :
    (fun j : Fin K => ∑ i : Fin K × Fin m, if s i then (if j = i.1 then w i.2 else 0) else 0) =
      fun j : Fin K => ∑ i, if s (j,i) then w i else 0 := by
  funext j
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- Separate two digits using the known bound on the second. -/
theorem two_digits {u v r s B : ℕ} (hr : r < B) (hs : s < B) :
    u*B+r = v*B+s ↔ u = v ∧ r = s := by
  constructor
  · intro h
    have e : u = v := by
      rcases lt_trichotomy u v with hlt | eq | hgt
      · have hb := Nat.mul_le_mul_right B (Nat.succ_le_iff.mpr hlt)
        rw [Nat.succ_mul] at hb
        omega
      · exact eq
      · have hb := Nat.mul_le_mul_right B (Nat.succ_le_iff.mpr hgt)
        rw [Nat.succ_mul] at hb
        omega
    subst v
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem mask_dot_add {I : Type} [Fintype I] (x : I → Bool) (a b : I → ℕ) (B : ℕ) :
    (∑ i, if x i then a i * B + b i else 0) =
    (∑ i, if x i then a i else 0) * B + ∑ i, if x i then b i else 0 := by
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem encode_vector {I J : Type} [Fintype I] [DecidableEq J] (w : I → J → ℕ) (S : Finset J) :
    ∃ c : I → ℕ, ∀ x y : I → Bool,
      ((∑ i, if x i then c i else 0) = ∑ i, if y i then c i else 0) ↔
      ∀ j ∈ S, (∑ i, if x i then w i j else 0) = ∑ i, if y i then w i j else 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun x y => by simp⟩
  | @insert j S _ ih =>
    obtain ⟨c,hc⟩ := ih
    let B := (∑ i, c i)+1
    have small (x : I → Bool) : (∑ i, if x i then c i else 0) < B := by
      apply Nat.lt_succ_of_le
      exact sum_le_sum fun i _ => by split <;> simp
    refine ⟨fun i => w i j * B + c i, ?_⟩
    intro x y
    rw [mask_dot_add x (fun i => w i j) c B,mask_dot_add y (fun i => w i j) c B,
      two_digits (small x) (small y),hc]
    simp

/-- Embed arbitrary vector measurements and the two tags into scalar integer weights.
The weights sit in pairwise disjoint short intervals just above consecutive multiples of B. -/
theorem encode_all {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → J → ℕ) (tag : I → ℕ) (ht : ∀ i, tag i < Fintype.card I) :
    let N := Fintype.card I
    let X := fun s : I → Bool =>
      ((fun j => ∑ i, if s i then w i j else 0),
       (∑ i, if s i then 1 else 0 : ℕ), ∑ i, if s i then tag i else 0)
    ∃ B : ℕ, ∃ c : I → ℕ, (∀ i, (N+1)*c i < B) ∧ 0 < B ∧
      ∀ x y : I → Bool, X x = X y ↔
        (∑ i, if x i then (N^2+1+tag i)*B+c i else 0) =
         ∑ i, if y i then (N^2+1+tag i)*B+c i else 0 := by
  intro N X
  obtain ⟨c,hc⟩ := encode_vector w Finset.univ
  let B := (N+1)*(∑ i, c i)+1
  let d := N^2+1
  have sm (s : I → Bool) : (∑ i, if s i then c i else 0) < B := by
    refine Nat.lt_succ_of_le ?_
    have h : (∑ i, if s i then c i else 0) ≤ ∑ i, c i :=
      sum_le_sum fun i _ => by split <;> simp
    exact h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have st (s : I → Bool) : (∑ i, if s i then tag i else 0) < d := by
    refine Nat.lt_succ_of_le (le_trans ?_ (show (∑ _i : I, N) ≤ N^2 by simp [N,sq]))
    exact sum_le_sum fun i _ => by split <;> [exact (ht i).le; exact Nat.zero_le _]
  have strip (x : I → Bool) :
      (∑ i, if x i then (d+tag i)*B+c i else 0) =
      ((∑ i, if x i then 1 else 0 : ℕ)*d + ∑ i, if x i then tag i else 0)*B +
         ∑ i, if x i then c i else 0 := by
    rw [mask_dot_add x (fun i => d+tag i) c B]
    have e := mask_dot_add x (fun _ => 1) tag d
    simpa only [one_mul] using congrArg (fun z => z*B + ∑ i, if x i then c i else 0) e
  refine ⟨B,c,fun i => Nat.lt_succ_of_le (Nat.mul_le_mul_left _
      (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i))), Nat.succ_pos _, ?_⟩
  intro x y
  rw [strip x,strip y,two_digits (sm x) (sm y),two_digits (st x) (st y),hc]
  simp only [X,Prod.mk.injEq,mem_univ,forall_const,funext_iff]
  tauto

/-- An isolated interface between the recursive columns and weighted Boolean masks. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 →
  ∀ n : ℕ, a n ≤ 2 + 3*n*n.factorial →
    ∃ w : Fin (n+1) → ℕ, (∀ i, 0 < w i) ∧ ∀ p ∈ Set.Icc (0:ℝ) (1/2),
      let P := fun s : Fin (n+1) → Bool => ∏ i, if s i then 1-p else p
      let S := fun s : Fin (n+1) → Bool => ∑ i, if s i then w i else 0
      entropy a n p = -(∑ s, P s * Real.log (∑ t, if S t = S s then P t else 0))

/-- It suffices to bound the mean log multiplicity for *scalar* weights. The N weights
are distinct, one at or just above each of N consecutive lattice points starting at (N²+1)B.
A logarithmic error in the Jensen inequality is allowed. -/
def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (tag : I → ℕ), Function.Injective tag →
    (∀ i, tag i < Fintype.card I) →
    let N := Fintype.card I
    ∀ B : ℕ, 0 < B → ∀ c : I → ℕ, (∀ i, (N+1)*c i < B) →
    let X := fun s : I → Bool => ∑ i, if s i then (N^2+1+tag i)*B+c i else 0
    let M := fun s => (univ.filter fun t => X t = X s).card
    let L := fun p : ℝ => ∑ s : I → Bool, (∏ i, if s i then 1-p else p) * Real.log (M s)
    let h := fun p : ℝ => -(1-p)*Real.log (1-p) - p*Real.log p
    ∀ x ∈ Set.Icc (0:ℝ) (1/2), ∀ y ∈ Set.Icc (0:ℝ) (1/2),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        L (a*x + b*y) ≤ a*L x + b*L y +
          N * (h (a*x + b*y) - a*h x - b*h y) + Real.log (N+1)

theorem log_jensen (hm : H2) {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (w : I → J → ℕ) (tag : I → ℕ) (hinj : Function.Injective tag)
    (ht : ∀ i, tag i < Fintype.card I)
    (x y a b : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    let X := fun s : I → Bool =>
      ((fun j => ∑ i, if s i then w i j else 0),
       (∑ i, if s i then 1 else 0 : ℕ), ∑ i, if s i then tag i else 0)
    let E := fun p : ℝ =>
      let P := fun s : I → Bool => ∏ i, if s i then 1-p else p;
      -(∑ s, P s * Real.log (∑ t, if X t = X s then P t else 0))
    a*E x + b*E y ≤ E (a*x + b*y) + Real.log ((Fintype.card I:ℝ)+1) := by
  intro X E
  let M := fun s => (univ.filter fun t => X t = X s).card
  let L := fun p : ℝ => ∑ s : I → Bool, (∏ i, if s i then 1-p else p) * Real.log (M s)
  let h := fun p : ℝ => -(1-p)*Real.log (1-p) - p*Real.log p
  have hc (s t : I → Bool) (e : X t = X s) :
      (∑ i, if t i then 1 else 0 : ℕ) = ∑ i, if s i then 1 else 0 :=
    congrArg (fun z => z.2.1) e
  have e (p : ℝ) : E p = Fintype.card I * h p - L p := mask_collapse p X hc
  obtain ⟨B,c,hs,hB,he⟩ := encode_all w tag ht
  let N := Fintype.card I
  let U := fun s : I → Bool => ∑ i, if s i then (N^2+1+tag i)*B+c i else 0
  have heq : M = fun s => (univ.filter fun t => U t = U s).card := by
    funext s
    exact congrArg Finset.card (Finset.filter_congr fun t _ => he t s)
  have r : L (a*x+b*y) ≤ a*L x + b*L y +
      Fintype.card I * (h (a*x+b*y) - a*h x - b*h y) + Real.log ((Fintype.card I:ℝ)+1) := by
    unfold L
    rw [heq]
    exact hm I tag hinj ht B hB c hs x hx y hy a b ha hb hab
  rw [e,e,e]
  linarith only [r]

theorem transfer (hm : H2) {m : ℕ} (w : Fin m → ℕ) (E : ℝ → ℝ)
    (he : ∀ p ∈ Set.Icc (0:ℝ) (1/2),
      let f := fun s : Fin m → Bool => ∏ i, if s i then 1-p else p
      let S := fun s : Fin m → Bool => ∑ i, if s i then w i else 0
      E p = -(∑ s, f s * Real.log (∑ t, if S t = S s then f t else 0))) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) (1/2)) E := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hz : a*x+b*y ∈ Set.Icc (0:ℝ) (1/2) := by
    simpa only [smul_eq_mul] using (convex_Icc (0:ℝ) (1/2)) hx hy ha hb hab
  apply sub_nonpos.mp
  apply logarithmic_error m
  intro K
  let I := Fin K × Fin m
  let tag := fun i : I => (Fintype.equivFin I i).val
  have ht (i : I) : tag i < Fintype.card I := (Fintype.equivFin I i).isLt
  have hinj : Function.Injective tag := fun _ _ e =>
    (Fintype.equivFin I).injective (Fin.ext e)
  let W := fun (i : I) (j : Fin K) => if j = i.1 then w i.2 else 0
  let X := fun s : I → Bool => fun j => ∑ i, if s i then W i j else 0
  let Y := fun s : I → Bool =>
    (X s, (∑ i, if s i then 1 else 0 : ℕ), ∑ i, if s i then tag i else 0)
  let P := fun (p : ℝ) (s : I → Bool) => ∏ i, if s i then 1-p else p
  let F := fun p : ℝ => -(∑ s, P p s * Real.log (∑ t, if Y t = Y s then P p t else 0))
  let r := Real.log ((Fintype.card I:ℝ)+1)
  have hj : a*F x + b*F y ≤ F (a*x+b*y) + r :=
    log_jensen hm W tag hinj ht x y a b hx hy ha hb hab
  have bound (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) (1/2)) :
      K * E p ≤ F p ∧ F p ≤ K * E p + 3*r := by
    have nonneg (s : I → Bool) : 0 ≤ P p s :=
      prod_nonneg fun i _ => by split <;> linarith [hp.1,hp.2]
    have eq : -(∑ s, P p s * Real.log (∑ t, if X t = X s then P p t else 0)) = K * E p := by
      have ex : X = fun s : I → Bool => fun j : Fin K => ∑ i, if s (j,i) then w i else 0 :=
        funext (row_measurement w)
      rw [ex, he p hp, mul_neg]
      exact congrArg Neg.neg (iid_mask K w p hp)
    rw [← eq]
    exact reveal_indices tag ht (P p) nonneg (mask_mass p) X
  have lx := mul_le_mul_of_nonneg_left (bound x hx).1 ha
  have ly := mul_le_mul_of_nonneg_left (bound y hy).1 hb
  have uz := (bound _ hz).2
  have hr : r = Real.log ((K:ℝ)*m + 1) := by simp [r,I]
  rw [← hr]
  linarith only [hj,lx,ly,uz]

theorem main : H1 → H2 → OMA.R_mo_514729_R2.H1 := by
  intro masks logBound a ha h0 n hn
  obtain ⟨w,_,he⟩ := masks a ha h0 n hn
  exact transfer logBound w (entropy a n) he

end OMA.R_mo_514729_R2_H1_R2
