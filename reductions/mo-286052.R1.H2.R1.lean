import OMAReductions.R_mo_286052_R1
import Mathlib

/-!
# Permanent sumsets by the number of cofactors used

For an r by r+1 binary matrix B sum any selection of the permanents
obtained by deleting one column. These sums are exactly the permanents
of order r+1, by expansion along a new row. Selections of size at most
two give precisely the parent's common-column certificates.

On the remaining sumset U, D counts distinct values obtained with three
columns. These are triangle sums, since the three deleted-column minors
keep each pair of the selected columns. E counts the remaining values
obtainable with at least four columns. In particular a value with both
kinds of representation is counted only once.

Both children involve only permanents of order r=n+1. Below the threshold
c+2d≤u, larger supports have to overcome an explicit shortfall. Above it,
a uniform surplus from the triangles or a positive fraction of additional
values suffices. We prove both directions.

Parent and source of the column expansion proof
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-286052.R1.lean
-/
-- Credit: @ihor-sokoliuk

namespace OMA.R_mo_286052_R1_H2_R1

open OMA.S_mo_286052 Matrix Equiv

theorem expand {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) :
    M.permanent = ∑ i, M i 0 * (M.submatrix i.succAbove Fin.succ).permanent := by
  classical
  conv_lhs => rw [Matrix.permanent,Finset.univ_perm_fin_succ,← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ,← Finset.mul_sum]
  congr 1
  induction i using Fin.cases with
  | zero => simp [Matrix.permanent,Matrix.submatrix]
  | succ k =>
    have h := Matrix.permanent_permute_cols k.cycleRange (M.submatrix k.succ.succAbove Fin.succ)
    rw [← h]
    simp [Matrix.permanent,Matrix.submatrix,Fin.succAbove_cycleRange]

theorem row_expand {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Bool) :
    perm01 A = ∑ i, (if A 0 i then 1 else 0) *
      perm01 (fun r c => A r.succ (i.succAbove c)) := by
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℕ :=
    Matrix.of fun i j => if A i j then 1 else 0
  change M.permanent = _
  rw [← Matrix.permanent_transpose,expand]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : ℕ => (if A 0 i then 1 else 0)*t)
    (Matrix.permanent_transpose (Matrix.of fun r c : Fin n =>
      if A r.succ (i.succAbove c) then (1:ℕ) else 0))

theorem support_value {n : ℕ} (B : Fin n → Fin (n+1) → Bool)
    (I : Finset (Fin (n+1))) :
    perm01 (Fin.cons (fun i => decide (i∈I)) B) =
      ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c)) := by
  rw [row_expand]
  simp [ite_mul]

theorem support_iff {n t : ℕ} :
    t ∈ R (n+1) ↔ ∃ (B : Fin n → Fin (n+1) → Bool) (I : Finset (Fin (n+1))),
      t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c)) := by
  constructor
  · intro ht
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨fun r => A r.succ,Finset.univ.filter (fun i => A 0 i),?_⟩
    rw [row_expand,Finset.sum_filter]
    simp [ite_mul]
  · rintro ⟨B,I,rfl⟩
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,support_value B I⟩

theorem gated {n : ℕ} (B : Fin (n+1) → Fin n → Bool)
    (x : Fin (n+1) → Bool) (b : Bool) :
    (if b then 1 else 0) * perm01 (fun i => Fin.cons (x i) (B i)) =
      perm01 (fun i => Fin.cons (b && x i) (B i)) := by
  cases b with
  | true => simp
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true,if_false,zero_mul]
    let M : Matrix (Fin (n+1)) (Fin (n+1)) ℕ :=
      Matrix.of fun i j => if (Fin.cons false (B i) : Fin (n+1) → Bool) j then 1 else 0
    change 0 = M.permanent
    rw [expand]
    simp [M]

theorem shared_first_two {n : ℕ} (A : Fin (n+2) → Fin (n+2) → Bool)
    (h : ∀ i : Fin n, A 0 i.succ.succ=false) :
    ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      perm01 A = perm01 (fun i => Fin.cons (x i) (B i)) +
        perm01 (fun i => Fin.cons (y i) (B i)) := by
  let B := fun (i : Fin (n+1)) (j : Fin n) => A i.succ j.succ.succ
  let x := fun i : Fin (n+1) => A i.succ (Fin.succ 0)
  let y := fun i : Fin (n+1) => A i.succ 0
  have f : (fun (i j : Fin (n+1)) => A i.succ ((0:Fin (n+2)).succAbove j)) =
      fun i => Fin.cons (x i) (B i) := by
    funext i j
    induction j using Fin.cases <;> simp [x,B]
  have g : (fun (i j : Fin (n+1)) => A i.succ ((Fin.succ 0:Fin (n+2)).succAbove j)) =
      fun i => Fin.cons (y i) (B i) := by
    funext i j
    induction j using Fin.cases <;> simp [y,B]
  refine ⟨B,fun i => A 0 0 && x i,fun i => A 0 (Fin.succ 0) && y i,?_⟩
  rw [row_expand,Fin.sum_univ_succ,Fin.sum_univ_succ,←gated,←gated,f,g]
  simp [h]

theorem short_support {n t : ℕ} (B : Fin (n+1) → Fin (n+2) → Bool)
    (I : Finset (Fin (n+2))) (hi : I.card ≤ 2)
    (he : t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))) :
    ∃ (C : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (C i)) +
        perm01 (fun i => Fin.cons (y i) (C i)) := by
  obtain ⟨J,hij,_,hj⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ I) hi (by simp)
  let K : Finset (Fin (n+2)) := {0,Fin.succ 0}
  have hk : K.card = J.card := by simp [K,hj]
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq K J hk
  let A : Fin (n+2) → Fin (n+2) → Bool := Fin.cons (fun i => decide (i∈I)) B
  have hv : perm01 (fun i j => A i (σ j)) = t := by
    rw [he,←support_value]
    exact Matrix.permanent_permute_rows σ (Matrix.of fun i j =>
      if A i j then (1:ℕ) else 0)
  rw [←hv]
  apply shared_first_two
  intro i
  have hs : σ i.succ.succ ∉ I := by
    intro hi'
    have hh := hij hi'
    rw [←hσ] at hh
    have hin : i.succ.succ ∈ K := (Finset.mem_map' _).mp hh
    simp only [K,Finset.mem_insert,Finset.mem_singleton,Fin.succ_inj,
      Fin.succ_ne_zero,or_self] at hin
  simp [A,hs]

theorem short_converse {n : ℕ} (C : Fin (n+1) → Fin n → Bool)
    (x y : Fin (n+1) → Bool) :
    ∃ (B : Fin (n+1) → Fin (n+2) → Bool) (I : Finset (Fin (n+2))),
      I.card = 2 ∧
      perm01 (fun i => Fin.cons (x i) (C i)) + perm01 (fun i => Fin.cons (y i) (C i)) =
        ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c)) := by
  let B : Fin (n+1) → Fin (n+2) → Bool :=
    fun i => Fin.cons (y i) (Fin.cons (x i) (C i))
  have f : (fun (r c : Fin (n+1)) => B r ((0:Fin (n+2)).succAbove c)) =
      fun i => Fin.cons (x i) (C i) := by
    funext i j
    simp [B]
  have g : (fun (r c : Fin (n+1)) => B r ((Fin.succ 0:Fin (n+2)).succAbove c)) =
      fun i => Fin.cons (y i) (C i) := by
    funext i j
    induction j using Fin.cases <;> simp [B]
  refine ⟨B,{0,Fin.succ 0},by simp,?_⟩
  rw [Finset.sum_insert (by simp),Finset.sum_singleton,f,g]

open scoped Classical

theorem exact_count {n : ℕ} (U : Finset ℕ)
    (hu : ∀ t ∈ U, ¬∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (B i)) +
          perm01 (fun i => Fin.cons (y i) (B i))) :
    let D := U.filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), I.card = 3 ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let E := (U \ D).filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), 4 ≤ I.card ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    ((U ∩ R (n+2)).card : ℝ) = D.card + (E.card : ℝ) := by
  intro D E
  have disj : Disjoint D E := by
    apply Finset.disjoint_left.mpr
    intro t hd he
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2 hd
  have cover : U ∩ R (n+2) = D ∪ E := by
    ext t
    rw [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨ht,hr⟩
      obtain ⟨B,I,h⟩ := support_iff.mp hr
      by_cases hd : t∈D
      · exact Or.inl hd
      have h4 : 4 ≤ I.card := by
        by_contra! h3
        by_cases hi : I.card=3
        · exact hd (Finset.mem_filter.mpr ⟨ht,B,I,hi,h⟩)
        exact hu t ht (short_support B I (by omega) h)
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht,hd⟩,B,I,h4,h⟩)
    · rintro (hd|he)
      · obtain ⟨ht,B,I,_,h⟩ := Finset.mem_filter.mp hd
        exact ⟨ht,support_iff.mpr ⟨B,I,h⟩⟩
      obtain ⟨ht,B,I,_,h⟩ := Finset.mem_filter.mp he
      exact ⟨(Finset.mem_sdiff.mp ht).1,support_iff.mpr ⟨B,I,h⟩⟩
  rw [cover,Finset.card_union_of_disjoint disj,Nat.cast_add]

/-- Convert a positive margin to the two tests, allowing different
sources of surplus in the second one. -/
theorem tests_of_margin {a c u d e : ℝ} (ha : 0<a) (hc : 0≤c)
    (hd : 0≤d) (he : 0≤e)
    (h : (u-c)+a*c < (2-a)*(d+e)) :
    (c+2*d≤u → u-c-2*d+(a/6)*u < 2*e) ∧
    (u<c+2*d → (a/6)*u < c+2*d-u ∨ (a/6)*u < e) := by
  have small : u < 2*(c+d+e) := by
    linarith [mul_nonneg ha.le (show 0≤c+d+e by linarith)]
  have grow := mul_lt_mul_of_pos_left small ha
  constructor
  · intro hlow
    have u0 : 0≤u := by linarith
    linarith [mul_nonneg ha.le u0]
  · intro _
    by_contra! hbad
    obtain ⟨h1,h2⟩ := hbad
    linarith

theorem margin_of_tests {a b c u d e : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c)
    (he : 0≤e) (hu : c<u) (hsize : d+e≤u)
    (h1 : c+2*d≤u → u-c-2*d+a*u < 2*e)
    (h2 : u<c+2*d → b*u < c+2*d-u ∨ b*u < e) :
    (u-c)+(min a b / 2)*c < (2-min a b / 2)*(d+e) := by
  have up : 0<u := by linarith
  have hp : 0 < min a b := lt_min ha hb
  have gap : u-c+min a b*u < 2*(d+e) := by
    rcases le_or_gt (c+2*d) u with h|h
    · linarith [h1 h,mul_le_mul_of_nonneg_right (min_le_left a b) up.le]
    have hb' := mul_le_mul_of_nonneg_right (min_le_right a b) up.le
    rcases h2 h with h'|h' <;> linarith
  linarith [mul_le_mul_of_nonneg_left (show c+(d+e) ≤ 2*u by linarith) hp.le]

theorem decomposition (n : ℕ) :
    let S := R2 (n+1)
    let C := S.filter fun t => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))
    let U := S \ C
    let D := U.filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), I.card = 3 ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let E := (U \ D).filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), 4 ≤ I.card ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let u : ℝ := U.card
    let d : ℝ := D.card
    let e : ℝ := E.card
    let j : ℝ := (U ∩ R (n+2)).card
    j=d+e ∧ j≤u := by
  intro S C U D E u d e j
  constructor
  · apply exact_count (n:=n) U
    intro t ht h
    have ⟨hs,hc⟩ := Finset.mem_sdiff.mp ht
    exact hc (Finset.mem_filter.mpr ⟨hs,h⟩)
  · unfold j u
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₁:=U) (s₂:=R (n+2)))

/-- Additional values with larger supports must cover the triangle shortfall. -/
def H1 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n : ℕ, N < n →
    let S := R2 (n+1)
    let C := S.filter fun t => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))
    let U := S \ C
    let D := U.filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), I.card = 3 ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let E := (U \ D).filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), 4 ≤ I.card ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let c : ℝ := C.card
    let u : ℝ := U.card
    let d : ℝ := D.card
    let e : ℝ := E.card
    c<u → c+2*d≤u → u-c-2*d+a*u < 2*e

/-- Above the threshold either source can provide a uniform surplus. -/
def H2 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n : ℕ, N < n →
    let S := R2 (n+1)
    let C := S.filter fun t => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))
    let U := S \ C
    let D := U.filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), I.card = 3 ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let E := (U \ D).filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), 4 ≤ I.card ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let c : ℝ := C.card
    let u : ℝ := U.card
    let d : ℝ := D.card
    let e : ℝ := E.card
    c<u → u<c+2*d → a*u < c+2*d-u ∨ a*u < e

theorem converse (h : OMA.R_mo_286052_R1.H2) : H1 ∧ H2 := by
  obtain ⟨a,ha,N,hN⟩ := h
  have both (n : ℕ) (hn : N<n) :
    let S := R2 (n+1)
    let C := S.filter fun t => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))
    let U := S \ C
    let D := U.filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), I.card = 3 ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let E := (U \ D).filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
      (I : Finset (Fin (n+2))), 4 ≤ I.card ∧
        t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
    let c : ℝ := C.card
    let u : ℝ := U.card
    let d : ℝ := D.card
    let e : ℝ := E.card
    c<u →
    (c+2*d≤u → u-c-2*d+(a/6)*u < 2*e) ∧
    (u<c+2*d → (a/6)*u < c+2*d-u ∨ (a/6)*u < e) := by
    intro S C U D E c u d e hu
    let j : ℝ := (U ∩ R (n+2)).card
    have hj : j=d+e := (decomposition n).1
    have h' : (u-c)+a*c < (2-a)*j := hN n hn hu
    rw [hj] at h'
    exact tests_of_margin ha (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h'
  exact ⟨⟨a/6,by positivity,N,fun n hn h => (both n hn h).1⟩,
    ⟨a/6,by positivity,N,fun n hn h => (both n hn h).2⟩⟩

theorem main : H1 → H2 → OMA.R_mo_286052_R1.H2 := by
  rintro ⟨a,ha,A,hA⟩ ⟨b,hb,B,hB⟩
  refine ⟨min a b / 2,div_pos (lt_min ha hb) (by norm_num),max A B,?_⟩
  intro n hn
  let S := R2 (n+1)
  let C := S.filter fun t => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
    t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))
  let U := S \ C
  let D := U.filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
    (I : Finset (Fin (n+2))), I.card = 3 ∧
      t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
  let E := (U \ D).filter fun t => ∃ (B : Fin (n+1) → Fin (n+2) → Bool)
    (I : Finset (Fin (n+2))), 4 ≤ I.card ∧
      t = ∑ i ∈ I, perm01 (fun r c => B r (i.succAbove c))
  let c : ℝ := C.card
  let u : ℝ := U.card
  let d : ℝ := D.card
  let e : ℝ := E.card
  let j : ℝ := (U ∩ R (n+2)).card
  change c<u → (u-c)+(min a b / 2)*c < (2-min a b / 2)*j
  intro hu
  have hj : j=d+e := (decomposition n).1
  have hju : j≤u := (decomposition n).2
  rw [hj] at hju ⊢
  exact margin_of_tests ha hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) hu hju
    (hA n (by omega) hu) (hB n (by omega) hu)

end OMA.R_mo_286052_R1_H2_R1
