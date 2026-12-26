import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Reduction can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H4.R1 of step can-several-blocks-resting-on-a-table-give-a-greater-overhan-p-0049.R1.H4
-- Credit: @0thomas

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1

open Finset
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049

/-!
# Moment bounds, comparison stacks and upper motions

For a fixed balanced stack write W for load, P for centre of pressure.
A family of positive moments, summing W max(P-z,0) on each row,
can be bounded by cutting at one or two points on the row below.
This gives a finite list of comparison values in the small and low cases.
Separate the upper bounds from the physical realisations so these can
be checked independently. The pairs in the lists are block counts and
rational lower bounds on the attainable right end. C is half the harmonic
sum and accounts for extra blocks.

A different set of restrictions comes from affine vertical velocities.
Any upper placement admitting a rebalancing on a unit interval can be
handled by a single base. Failure gives a compatible motion for every
position z of the left endpoint. Its sum at block centres is positive.

The last step retains the improvement problem for the remaining stacks.
-/

/-- Upper bounds for a marked block by the row moments. -/
def H1 : Prop :=
  ∀ (N : ℕ) (s : Stack N) (i : Fin N),
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    let E : List (ℕ × ℝ) := [
    (12, 77/40), (14, 1019/500), (16, 2143/1000), (18, 1117/500),
    (20, 1159/500), (22, 479/200), (23, 243/100), (24, 493/200),
    (25, 25269/10000), (26, 25689/10000), (27, 26067/10000), (28, 26431/10000),
    (29, 13381/5000), (30, 6771/2500), (31, 27401/10000), (32, 13857/5000),
    (33, 28019/10000), (34, 28313/10000), (35, 5719/2000), (36, 7217/2500),
    (37, 364/125), (38, 29389/10000), (39, 14783/5000), (40, 7453/2500),
    (41, 15147/5000), (42, 30529/10000), (43, 123/40), (44, 6193/2000),
    (45, 1247/400), (46, 15687/5000), (47, 7891/2500), (48, 317/100),
    (53, 33/10), (70, 3669/1000), (95, 4), (131, 9/2)]
    12 ≤ N → 2 ≤ s.layer i → IsBalanced s →
    2 ≤ (univ.filter fun k => s.layer k = 1).card →
    2 ≤ (univ.filter fun k => s.layer k = 2).card →
    2 ≤ (univ.filter fun k => s.layer k = 3).card →
    s.x i + 1/2 ≤ 1 + ((s.layer i:ℝ)-2)/4 + (Real.log N - Real.log 2)/2 ∧
    (N ≤ 31 ∨ s.layer i ≤ 9 →
      ((70 ≤ N ∧ s.x i + 1/2 ≤ Real.log N - 39/50) ∨
      ∃ b ∈ E, b.1 ≤ N ∧ s.x i + 1/2 ≤ b.2 + (C N-C b.1)))

/-- All the listed reaches and their extensions are attained or exceeded. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (x : ℝ),
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    let E : List (ℕ × ℝ) := [
    (12, 77/40), (14, 1019/500), (16, 2143/1000), (18, 1117/500),
    (20, 1159/500), (22, 479/200), (23, 243/100), (24, 493/200),
    (25, 25269/10000), (26, 25689/10000), (27, 26067/10000), (28, 26431/10000),
    (29, 13381/5000), (30, 6771/2500), (31, 27401/10000), (32, 13857/5000),
    (33, 28019/10000), (34, 28313/10000), (35, 5719/2000), (36, 7217/2500),
    (37, 364/125), (38, 29389/10000), (39, 14783/5000), (40, 7453/2500),
    (41, 15147/5000), (42, 30529/10000), (43, 123/40), (44, 6193/2000),
    (45, 1247/400), (46, 15687/5000), (47, 7891/2500), (48, 317/100),
    (53, 33/10), (70, 3669/1000), (95, 4), (131, 9/2)]
    ((70 ≤ n ∧ x ≤ Real.log n - 39/50) ∨
      ∃ b ∈ E, b.1 ≤ n ∧ x ≤ b.2 + (C n-C b.1)) →
    ∃ t : Stack n, IsBalanced t ∧ HasSingleBase t ∧ x ≤ overhang hn t

/-- Reach by a parabolic stack, height, exponential moments and
a compatible upward motion on the labels above the table blocks. -/
def H3 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N) (i : Fin N), IsBalanced s →
    let U := univ.filter (fun j => 1 < s.layer j)
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    (∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1/2 ≤ overhang hN t) ∨
    ((∀ d m : ℕ, 3+d*(d+1)*(2*d+1) = 3*m → m ≤ N → (d:ℝ)/2 + (C N-C m) < s.x i) ∧
     2*(s.x i)^2 ≤ (s.layer i:ℝ)*Real.log N ∧
     (∀ b : ℝ, 0 ≤ b → (∑ j, Real.exp (b*s.x j-(s.layer j:ℝ)*b^2/8)) ≤ N) ∧
     ∀ z : ℝ, ∃ c v : U → ℝ,
      (∀ j k : U, s.layer j.1 = s.layer k.1 + 1 →
        ∀ x ∈ Set.Icc (s.x j.1-1/2) (s.x j.1+1/2),
        x ∈ Set.Icc (s.x k.1-1/2) (s.x k.1+1/2) →
          c j+x*v j ≤ c k+x*v k) ∧
      (∀ j : U, s.layer j.1 = 2 → c j+z*v j ≤ 0 ∧ c j+(z+1)*v j ≤ 0) ∧
      0 < ∑ j : U, (c j+s.x j.1*v j))

/-- Local improvement for a tall, wide placement which beats the
parabolic stacks and meets the motion and moment tests. -/
def H4 : Prop :=
  ∀ (N : ℕ) (s : Stack N) (i : Fin N) (f p : Fin N → Fin N → ℝ) (w q : Fin N → ℝ),
    let X := s.x
    let Y := s.layer
    let A j := Set.Icc (X j-1/2) (X j+1/2)
    let R k := (univ.filter fun j => Y j=k).card
    let U := univ.filter (fun j => 1 < Y j)
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    32≤N → 10≤Y i → 2≤R 1 → R 1≤R 2 → IsValidPlacement s →
    (∀ j, X j≤X i) → (∀ j, Y j<Y i → X j<X i) →
    (∀ j k, 0≤f j k) → (∀ j k, f j k≠0 → Y j=Y k+1 ∧ p j k∈A j ∧ p j k∈A k) →
    (∀ j, w j=1+∑ k, f k j) → (∀ j, w j*q j=X j+∑ k, f k j*p k j) →
    (∀ j, Y j=1 → q j≤0) → (∀ j, 1<Y j → ∑ k, f j k=w j) →
    (∀ j, 1<Y j → ∑ k, f j k*p j k=w j*q j) →
    (∃ u v, Y u=2 ∧ Y v=2 ∧ q v+R 1-1<q u) → (∃ u v, Y u=3 ∧ Y v=3 ∧ q v+1<q u) →
    (∀ k (S : Finset (Fin N)), i∈S → S.card<N → (∀ j∈S, k<Y j) →
      (∀ j b, k<Y b → f j b≠0 → (j∈S ↔ b∈S)) → ∃ j∈S, Y j=k+1 ∧ C N-C S.card<q j) →
    (∃ j b, 2<Y j ∧ Y j<Y i ∧ f j b≠0 ∧ (∀ k, f j k≠0 → X k≤X b) ∧
      f j b+3/2<w j ∧ X j≤X b ∧ q j<q b ∧ ∀ k, Y k=Y b → X b≤X k → w k+1/2<w j) →
    (∃ j b, 2<Y j ∧ Y j<Y i ∧ Y j=Y b+1 ∧ (∀ k, Y k=Y j → X k≤X j) ∧
      (∀ k, Y k=Y b → X k≤X b) ∧ w b+1/2<w j) →
    X i+1/2≤1+((Y i:ℝ)-2)/4+(Real.log N-Real.log 2)/2 →
    (70≤N → Real.log N-39/50<X i+1/2) →
    13857/5000+(C N-C 32)<X i+1/2 →
    (∀ d m : ℕ, 3+d*(d+1)*(2*d+1)=3*m → m≤N → (d:ℝ)/2+(C N-C m)<X i) →
    2*(X i)^2≤(Y i:ℝ)*Real.log N →
    (∀ b:ℝ, 0≤b → (∑ j, Real.exp (b*X j-(Y j:ℝ)*b^2/8))≤N) →
    (∀ z:ℝ, ∃ c v : U → ℝ,
      (∀ j k:U, Y j.1=Y k.1+1 → ∀ x∈A j.1, x∈A k.1 → c j+x*v j≤c k+x*v k) ∧
      (∀ j:U, Y j.1=2 → c j+z*v j≤0 ∧ c j+(z+1)*v j≤0) ∧ 0<∑ j:U, (c j+X j.1*v j)) →
    ∃ (M:ℕ) (h:0<M) (t:Stack M) (d:ℝ), IsBalanced t ∧
      (M<N ∨ (M=N ∧ (univ.filter fun k => t.layer k=1).card<R 1)) ∧
      (d=C N-C M ∨ ((247≤M ∨ 495≤N) ∧ d=(N-(M:ℝ)-3/2)/((N:ℝ)-1))) ∧
      X i+1/2≤overhang h t+d

/-- Restore table reactions from the internal forces and pressures. -/
lemma recover {N : ℕ} {s : Stack N} {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}
    (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (floor : ∀ j, s.layer j = 1 → q j ≤ 0)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j) :
    IsBalanced s := by
  have pos (i : Fin N) : 0 < w i := by
    rw [hw]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun l _ => nn l i)
  have inside (i : Fin N) : q i ∈ Set.Icc (s.x i-1/2) (s.x i+1/2) := by
    constructor
    · apply le_of_mul_le_mul_left _ (pos i)
      rw [hq,hw,add_mul,sum_mul]
      apply add_le_add (by linarith) (sum_le_sum fun k _ => ?_)
      by_cases z : f k i = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_left (edge k i z).2.2.1 (nn k i)
    · apply le_of_mul_le_mul_left _ (pos i)
      rw [hq,hw,add_mul,sum_mul]
      apply add_le_add (by linarith) (sum_le_sum fun k _ => ?_)
      by_cases z : f k i = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_left (edge k i z).2.2.2 (nn k i)
  have bottom (i : Fin N) (hi : s.layer i = 1) (j : Fin N) : f i j = 0 := by
    by_contra nz
    have := (edge i j nz).1
    have := (valid.1 j).1
    omega
  let F : Fin N → Option (Fin N) → ℝ := fun i j =>
    Option.elim j (if s.layer i = 1 then w i else 0) (f i)
  let P : Fin N → Option (Fin N) → ℝ := fun i j => Option.elim j (q i) (p i)
  refine ⟨valid,F,P,?_,?_,?_,?_⟩
  · intro i j
    cases j with
    | none =>
      change 0 ≤ if s.layer i = 1 then w i else 0
      split
      · exact (pos i).le
      · exact le_rfl
    | some j => exact nn i j
  · intro i j hij
    cases j with
    | none =>
      have e : s.layer i = 1 := by
        by_contra hn
        exact hij (if_neg hn)
      exact ⟨e,inside i,floor i e⟩
    | some j => exact edge i j hij
  · intro i
    rw [Fintype.sum_option]
    change (if s.layer i = 1 then w i else 0) + ∑ j, f i j = 1 + ∑ k, f k i
    rw [← hw]
    split
    next ht => simp [bottom i ht]
    next ht => rw [zero_add, wt i (by have := (valid.1 i).1; omega)]
  · intro i
    rw [Fintype.sum_option]
    change (if s.layer i = 1 then w i else 0) * q i +
      ∑ j, f i j * p i j = s.x i + ∑ k, f k i * p k i
    rw [← hq]
    split
    next ht => simp [bottom i ht]
    next ht => rw [zero_mul,zero_add,mom i (by have := (valid.1 i).1; omega)]

theorem main : H1 → H2 → H3 → H4 → OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1.H4 := by
  intro a b c d N s i f p w q B C lo top many counts valid far low nn edge hw hq floor wt mom
    two three component jmp reset
  have hN : 0 < N := by omega
  have hs := recover valid nn edge hw hq floor wt mom
  by_cases win : ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1/2 ≤ overhang hN t
  · obtain ⟨t,ht,⟨j,_,uniq⟩,high⟩ := win
    have one : (univ.filter fun k => t.layer k = 1).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      exact (uniq u (mem_filter.mp hu).2).trans (uniq v (mem_filter.mp hv).2).symm
    exact ⟨N,hN,t,0,ht,Or.inr ⟨rfl,lt_of_le_of_lt one many⟩,Or.inl (sub_self _).symm,
      by simpa using high⟩
  have n3 : 2 ≤ (univ.filter fun k => s.layer k = 3).card := by
    by_contra! h
    obtain ⟨u,v,hu,hv,gt⟩ := three
    have e : u = v := card_le_one.mp (show (univ.filter fun k => s.layer k = 3).card ≤ 1 by omega)
      u (mem_filter.mpr ⟨mem_univ _,hu⟩) v (mem_filter.mpr ⟨mem_univ _,hv⟩)
    rw [e] at gt
    linarith
  obtain ⟨height,small⟩ := a N s i lo (by omega) hs many (many.trans counts) n3
  have deny := mt (b N hN (s.x i + 1/2)) win
  have rem := mt small deny
  have geometry := (c N hN s i hs).resolve_left win
  have loglow (big : 70 ≤ N) : Real.log N - 39/50 < s.x i + 1/2 :=
    lt_of_not_ge (fun e => deny (Or.inl ⟨big,e⟩))
  have floor32 : 13857/5000 + (C N-C 32) < s.x i+1/2 := by
    refine lt_of_not_ge (fun e => deny (Or.inr ⟨(32,13857/5000),?_,by change 32 ≤ N; omega,e⟩))
    simp only [List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))))))
  exact d N s i f p w q (by omega) (by omega) many counts valid far low nn edge hw hq floor wt mom
    two three component jmp reset height loglow floor32 geometry.1 geometry.2.1 geometry.2.2.1 geometry.2.2.2

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1
