import OMAStatements.S_mo_308823

-- Reduction mo-308823.R2 of Is $\Box_{n\in\omega} \mathbb{R}$ metacompact?
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The box power of the line: scales, small orders and chains of small models

Second reduction of mo-308823. Its hypotheses are weaker than those of R1: each of
them may assume that all three of the following fail.
* Scale: a well-ordered decreasing family of gauges coinitial modulo finite sets (b = d).
* Order: a well-order of the sequences whose initial segments never dominate (d = c).
* Chain: a well-ordered increasing family of sets M a of sequences covering every pair,
  with a gauge g a that infinitely often fits into every gap between members of M a.
  This is in the spirit of the Model Hypothesis of J. Roitman.
In each of these cases main is proved here, by one locally constant choice of label.

Source: @para1lel, for reductions/mo-308823.R1.lean (diag, thin, open_box, layers,
closed_box, local_refine and the final assembly are taken from it).
Source: @qadmium, for reductions/mo-308823.R1.H2.R1.lean (thicken, micro, micro_change,
local_pick, partial_bound; under_scale and under_small are adapted from it).
The chain case is new. Background: J. Roitman, Paracompactness and normality in box
products: old and new, Contemp. Math. 533 (2011).
-/

namespace OMA.R_mo_308823_R2

open OMA.S_mo_308823 Set

/-- Countable persistent labels on the quotient by finite changes, when there is
neither a scale nor a small order nor a chain. -/
def H1 : Prop :=
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (M : I → Set (ℕ → ℝ)) (g : I → ℕ → ℝ),
    (∀ a i, 0 < g a i) ∧ (∀ x y, ∃ a, x ∈ M a ∧ y ∈ M a) ∧ (∀ a, (fun _ => 0) ∈ M a) ∧
    (∀ a b, a < b → M a ⊆ M b ∧ ∀ r ∈ M a, (fun i => min (r i) (g a i)) ∈ M b) ∧
    ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, ∀ r ∈ M a, ∀ k : ℕ,
      (∀ N, ∃ i ≥ N, r i < (k : ℝ) * |x i - y i|) → ∀ N, ∃ i ≥ N, r i + g a i < (k : ℝ) * |x i - y i|) →
  ∀ U : (ℕ → ℝ) → ℕ → Set ℝ, (∀ a i, IsOpen (U a i) ∧ a i ∈ U a i) →
    ∃ A : (ℕ → ℝ) → Set (ℕ → ℝ),
      (∀ y, (A y).Nonempty ∧ (A y).Countable) ∧
      (∀ y a, a ∈ A y → ∃ N, ∀ i ≥ N, y i ∈ U a i) ∧
      ∀ y a, a ∈ A y → ∃ V : ℕ → Set ℝ,
        (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → a ∈ A z

/-- Finite thinning of countable persistent labels, under the same three exclusions. -/
def H2 : Prop :=
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (M : I → Set (ℕ → ℝ)) (g : I → ℕ → ℝ),
    (∀ a i, 0 < g a i) ∧ (∀ x y, ∃ a, x ∈ M a ∧ y ∈ M a) ∧ (∀ a, (fun _ => 0) ∈ M a) ∧
    (∀ a b, a < b → M a ⊆ M b ∧ ∀ r ∈ M a, (fun i => min (r i) (g a i)) ∈ M b) ∧
    ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, ∀ r ∈ M a, ∀ k : ℕ,
      (∀ N, ∃ i ≥ N, r i < (k : ℝ) * |x i - y i|) → ∀ N, ∃ i ≥ N, r i + g a i < (k : ℝ) * |x i - y i|) →
  ∀ A : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (A y).Nonempty ∧ (A y).Countable) →
    (∀ y, ∃ V : ℕ → Set ℝ,
      (∀ i, IsOpen (V i) ∧ y i ∈ V i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ V i) → A y ⊆ A z) →
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ A y) ∧
      ∀ y, ∃ W : ℕ → Set ℝ,
        (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → B y ⊆ B z

/-- At coordinate i, impose the first i+1 requirements. -/
lemma diag (y : ℕ → ℝ) (V : ℕ → ℕ → Set ℝ)
    (hV : ∀ n i, IsOpen (V n i) ∧ y i ∈ V n i) :
    ∃ W : ℕ → Set ℝ, (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧
      ∀ i n, n ≤ i → W i ⊆ V n i := by
  refine ⟨fun i => ⋂ n ∈ Finset.range (i + 1), V n i, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact isOpen_biInter_finset fun n _ => (hV n i).1
  · exact mem_iInter₂.mpr fun n _ => (hV n i).2
  · exact fun i n hn => iInter₂_subset n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

private lemma thicken (x : ℕ → ℝ) (V : ℕ → Set ℝ)
    (hV : ∀ i, IsOpen (V i) ∧ x i ∈ V i) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ i y, |y - x i| ≤ r i → y ∈ V i := by
  choose d hd hu using fun i => Metric.isOpen_iff.mp (hV i).1 (x i) (hV i).2
  exact ⟨fun i => d i / 2, fun i => half_pos (hd i), fun i y h => hu i
    (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact h.trans_lt (half_lt_self (hd i))))⟩

private lemma micro (r x : ℕ → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ V : ℕ → Set ℝ, (∀ i, IsOpen (V i) ∧ x i ∈ V i) ∧
      ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, y i ∈ V i) → (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |y i - x i| ≤ r i) := by
  refine ⟨fun i => Metric.ball (x i) (r i / ((i : ℝ) + 1)),
    fun i => ⟨Metric.isOpen_ball, Metric.mem_ball_self (div_pos (hr i) (by positivity))⟩, ?_⟩
  rintro y ⟨N, hn⟩ k
  refine ⟨max k N, fun i hi => ?_⟩
  have hu : |y i - x i| < r i / ((i : ℝ) + 1) := by
    rw [← Real.dist_eq]
    exact Metric.mem_ball.mp (hn i (by omega))
  have hki : (k : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (by omega)
  calc
    _ ≤ ((i : ℝ) + 1) * |y i - x i| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ r i := by rw [mul_comm]; exact ((lt_div_iff₀ (by positivity)).mp hu).le

private lemma micro_change (r x y z : ℕ → ℝ)
    (hxy : (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |y i - x i| ≤ r i))
    (hxz : (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |z i - x i| ≤ r i)) :
    (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |z i - y i| ≤ r i) := by
  intro k
  obtain ⟨a, ha⟩ := hxy (2*k)
  obtain ⟨b, hb⟩ := hxz (2*k)
  refine ⟨max a b, fun i hi => ?_⟩
  specialize ha i (by omega)
  specialize hb i (by omega)
  push_cast at ha hb
  have h := mul_le_mul_of_nonneg_left (abs_sub_le (z i) (x i) (y i)) (Nat.cast_nonneg (α := ℝ) k)
  rw [abs_sub_comm (x i) (y i)] at h
  linarith

private lemma local_pick {I : Type} [LinearOrder I] [WellFoundedLT I]
    (A : (ℕ → ℝ) → Set (ℕ → ℝ)) (U : I → Set (ℕ → ℝ))
    (P : I → (ℕ → ℝ) → (ℕ → ℝ))
    (cov : ∀ x, ∃ i, x ∈ U i)
    (inc : ∀ i x, x ∈ U i → P i x ∈ A x)
    (step : ∀ i x, x ∈ U i → (∀ j < i, x ∉ U j) →
      ∃ V : ℕ → Set ℝ, (∀ n, IsOpen (V n) ∧ x n ∈ V n) ∧
        ∀ y : ℕ → ℝ, (∃ N, ∀ n ≥ N, y n ∈ V n) →
          y ∈ U i ∧ P i y = P i x ∧ ∀ j < i, y ∉ U j) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ A y) ∧
      ∀ y, ∃ W : ℕ → Set ℝ,
        (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → B y ⊆ B z := by
  let f (x) := wellFounded_lt.min {i | x ∈ U i} (cov x)
  have hx (x) : x ∈ U (f x) := wellFounded_lt.min_mem _ (cov x)
  have hm (x) (i) (h : x ∈ U i) : f x ≤ i :=
    wellFounded_lt.min_le (s := {j | x ∈ U j}) h
  refine ⟨fun x => {P (f x) x}, fun x => ⟨singleton_nonempty _, finite_singleton _,
    singleton_subset_iff.mpr (inc _ x (hx x))⟩, fun x => ?_⟩
  obtain ⟨V, hv, hs⟩ := step _ x (hx x) (fun j hj hu => (hm x j hu).not_gt hj)
  refine ⟨V, hv, fun y hy => ?_⟩
  obtain ⟨hu, he, hd⟩ := hs y hy
  have heq := (hm y _ hu).antisymm (le_of_not_gt fun ht => hd _ ht (hx y))
  simpa only [heq, he] using (Subset.rfl : ({P (f x) x} : Set (ℕ → ℝ)) ⊆ _)

private lemma under_scale (h : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i)
    (A : (ℕ → ℝ) → Set (ℕ → ℝ))
    (hs : ∀ x : ℕ → ℝ, ∃ (v r : ℕ → ℝ), (∀ i, 0 < r i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, |z i - x i| ≤ r i) → v ∈ A z) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ A y) ∧
      ∀ y, ∃ W : ℕ → Set ℝ,
        (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → B y ⊆ B z := by
  classical
  obtain ⟨I, lo, wf, g, hg, hmono, hcof⟩ := h
  let E (a : I) (x : ℕ → ℝ) := {y : ℕ → ℝ | (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |y i - x i| ≤ g a i)}
  have hxx (a x) : x ∈ E a x := fun k => ⟨0, fun i _ => by simpa using (hg a i).le⟩
  have heq (a) (x y) (h : y ∈ E a x) : E a x = E a y := by
    ext z
    exact ⟨micro_change (g a) x y z h,
      micro_change (g a) y x z (micro_change (g a) x y x h (hxx a x))⟩
  let T (a) (x) := {v | ∀ y ∈ E a x, v ∈ A y}
  let U (a) := {x | (T a x).Nonempty}
  let pick (s : Set (ℕ → ℝ)) := Classical.epsilon fun x => x ∈ s

  apply local_pick A U (fun a x => pick (T a x))
  · intro x
    obtain ⟨v, r, hr, hv⟩ := hs x
    obtain ⟨a, N, hN⟩ := hcof r hr
    refine ⟨a, v, fun y hy => ?_⟩
    obtain ⟨M, hM⟩ := hy 1
    exact hv y ⟨max M N, fun i h => le_trans (by simpa using hM i (by omega)) (hN i (by omega))⟩
  · intro a x hx
    have hu : pick (T a x) ∈ T a x := Classical.epsilon_spec hx
    exact hu x (hxx a x)
  · intro a x hx hp
    obtain ⟨V, hv, hn⟩ := micro (g a) x (hg a)
    refine ⟨V, hv, fun y hy => ?_⟩
    have he : T a x = T a y := by unfold T; rw [heq a x y (hn y hy)]
    refine ⟨show (T a y).Nonempty by rw [← he]; exact hx, congrArg pick he.symm, ?_⟩
    intro b hb
    obtain ⟨N, hN⟩ := hmono b a hb
    have hyb : y ∈ E b x := by
      intro k
      obtain ⟨M, hM⟩ := hn y hy k
      exact ⟨max M N, fun i hi => (hM i (by omega)).trans (hN i (by omega))⟩
    have ht : T b x = T b y := by unfold T; rw [heq b x y hyb]
    change ¬(T b y).Nonempty
    rw [← ht]
    exact hp b hb

private lemma partial_bound {D : Type}
    (hd : ∀ u : D → ℕ → ℕ, ∃ v : ℕ → ℕ, ∀ d N, ∃ i ≥ N, u d i < v i)
    (a : D → ℕ → ℝ) (ha : ∀ d N, ∃ i ≥ N, 0 < a d i) :
    ∃ b : ℕ → ℝ, (∀ i, 0 < b i) ∧ ∀ d N, ∃ i ≥ N, b i < a d i := by
  choose f hfi hf using ha
  choose u hu using fun d i => exists_nat_gt (1 / a d (f d i))
  obtain ⟨v, hv⟩ := hd u
  let m (i : ℕ) := (Finset.range (i+1)).sup v
  refine ⟨fun i => 1 / ((m i : ℝ) + 1), fun i => by positivity, ?_⟩
  intro d N
  obtain ⟨i, hi, h⟩ := hv d N
  refine ⟨f d i, hi.trans (hfi d i), ?_⟩
  have hvle : v i ≤ m (f d i) :=
    Finset.le_sup (f := v) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hfi d i)))
  have hb : 1 / a d (f d i) < (m (f d i) : ℝ) + 1 :=
    (hu d i).trans ((Nat.cast_lt.mpr (h.trans_le hvle)).trans (lt_add_one _))
  exact (one_div_lt (by positivity) (hf d i)).mpr hb

private lemma under_small (h : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i)
    (A : (ℕ → ℝ) → Set (ℕ → ℝ))
    (hs : ∀ x : ℕ → ℝ, ∃ (v r : ℕ → ℝ), (∀ i, 0 < r i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, |z i - x i| ≤ r i) → v ∈ A z) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ A y) ∧
      ∀ y, ∃ W : ℕ → Set ℝ,
        (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → B y ⊆ B z := by
  classical
  obtain ⟨I, lo, wf, e, he, hd⟩ := h
  choose L r hr hL using hs
  let U (a : I) := {x : ℕ → ℝ | (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |x i - (e a) i| ≤ r (e a) i)}
  apply local_pick A U (fun a _ => L (e a))
  · intro x
    obtain ⟨a, rfl⟩ := he x
    exact ⟨a, fun k => ⟨0, fun i _ => by simpa using (hr (e a) i).le⟩⟩

  · intro a x hx
    obtain ⟨M, hM⟩ := hx 1
    exact hL _ x ⟨M, fun i hi => by simpa using hM i hi⟩
  · intro a x hx prev
    have miss (j : {j : I // j < a}) : ∃ k : ℕ, ∀ N, ∃ i ≥ N,
        r (e j.val) i < (k : ℝ) * |x i - e j.val i| := by
      have hj := prev _ j.property
      change ¬ (∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |x i - (e j.val) i| ≤ r (e j.val) i) at hj
      push Not at hj
      exact hj
    choose k hk using miss
    let gap (j : {j : I // j < a}) (i : ℕ) :=
      ((k j : ℝ) * |x i - e j.val i| - r (e j.val) i) / ((k j : ℝ) + 1)
    have hg (j) (N) : ∃ i ≥ N, 0 < gap j i := by
      obtain ⟨i, hi, hg⟩ := hk j N
      exact ⟨i, hi, div_pos (sub_pos.mpr hg) (by positivity)⟩
    obtain ⟨b, hb, hf⟩ := partial_bound (hd a) gap hg
    obtain ⟨V, hv, ht⟩ := micro (r (e a)) x (hr (e a))
    refine ⟨fun i => V i ∩ Metric.ball (x i) (b i),
      fun i => ⟨(hv i).1.inter Metric.isOpen_ball, (hv i).2, Metric.mem_ball_self (hb i)⟩, ?_⟩
    rintro y ⟨N, hN⟩
    have hxy := ht y ⟨N, fun i hi => (hN i hi).1⟩
    have hy : y ∈ U a :=
      micro_change (r (e a)) x (e a) y (fun k => by
        obtain ⟨M, hm⟩ := hx k
        exact ⟨M, fun i hi => by rw [abs_sub_comm]; exact hm i hi⟩) hxy
    refine ⟨hy, rfl, ?_⟩
    intro j hj hyj
    let s : {j : I // j < a} := ⟨j, hj⟩
    obtain ⟨M, hM⟩ := hyj (k s)
    obtain ⟨i, hi, hbi⟩ := hf s (max N M)
    have small : |x i - y i| < gap s i := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (Metric.mem_ball.mp (hN i (by omega)).2).trans hbi
    have hgap := (lt_div_iff₀ (by positivity : 0 < (k s : ℝ) + 1)).mp small
    have hdist := mul_le_mul_of_nonneg_left (abs_sub_le (x i) (y i) (e j i))
      (Nat.cast_nonneg (α := ℝ) (k s))
    change |x i - y i| * ((k s : ℝ) + 1) < (k s : ℝ) * |x i - e j i| - r (e j) i at hgap
    linarith [hM i (by omega), abs_nonneg (x i - y i)]

private lemma under_chain (h : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (M : I → Set (ℕ → ℝ)) (g : I → ℕ → ℝ),
    (∀ a i, 0 < g a i) ∧ (∀ x y, ∃ a, x ∈ M a ∧ y ∈ M a) ∧ (∀ a, (fun _ => 0) ∈ M a) ∧
    (∀ a b, a < b → M a ⊆ M b ∧ ∀ r ∈ M a, (fun i => min (r i) (g a i)) ∈ M b) ∧
    ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, ∀ r ∈ M a, ∀ k : ℕ,
      (∀ N, ∃ i ≥ N, r i < (k : ℝ) * |x i - y i|) → ∀ N, ∃ i ≥ N, r i + g a i < (k : ℝ) * |x i - y i|)
    (A : (ℕ → ℝ) → Set (ℕ → ℝ))
    (hs : ∀ x : ℕ → ℝ, ∃ (v r : ℕ → ℝ), (∀ i, 0 < r i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, |z i - x i| ≤ r i) → v ∈ A z) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ A y) ∧
      ∀ y, ∃ W : ℕ → Set ℝ,
        (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → B y ⊆ B z := by
  classical
  obtain ⟨I, lo, wf, M, g, hg, hcov, h0, hup, hgap⟩ := h
  let Same (x y : ℕ → ℝ) := ∃ N, ∀ i ≥ N, x i = y i
  have symm {x y} (h : Same x y) : Same y x := h.imp fun _ h i hi => (h i hi).symm
  have trans {x y z} (h : Same x y) (h' : Same y z) : Same x z := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    exact ⟨max a b, fun i hi => (ha i (by omega)).trans (hb i (by omega))⟩
  let Fit (a : I) (c v r : ℕ → ℝ) := r ∈ M a ∧ (∀ i, 0 < r i) ∧
    ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, |z i - c i| ≤ r i) → v ∈ A z
  let Ok (a : I) (c : ℕ → ℝ) := c ∈ M a ∧ ∃ v r, Fit a c v r
  let rep (a : I) (x : ℕ → ℝ) : ℕ → ℝ := Classical.epsilon fun c => Ok a c ∧ Same c x
  have rep_spec {a x} (h : Ok a x) : Ok a (rep a x) ∧ Same (rep a x) x :=
    Classical.epsilon_spec (p := fun c => Ok a c ∧ Same c x) ⟨x, h, 0, fun _ _ => rfl⟩
  have rep_same (a) {x y} (h : Same x y) : rep a x = rep a y := by
    apply congrArg Classical.epsilon
    funext c
    exact propext ⟨fun h' => ⟨h'.1, trans h'.2 h⟩, fun h' => ⟨h'.1, trans h'.2 (symm h)⟩⟩
  have ex (a : I) (c : ℕ → ℝ) : ∃ v r, Ok a c → Fit a c v r := by
    by_cases h : Ok a c
    · obtain ⟨-, v, r, hf⟩ := h
      exact ⟨v, r, fun _ => hf⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose lab rad hfit using ex
  let ρ (a : I) (c : ℕ → ℝ) (i : ℕ) := min (rad a c i) (g a i)
  let Box (a : I) (c : ℕ → ℝ) : Set (ℕ → ℝ) :=
    {z | ∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |z i - c i| ≤ ρ a c i}
  have hρ {a c} (h : Ok a c) (i) : 0 < ρ a c i := lt_min ((hfit a c h).2.1 i) (hg a i)
  have box_same {a c x y} (h : Same x y) (hx : x ∈ Box a c) : y ∈ Box a c := by
    intro k
    obtain ⟨N, hN⟩ := hx k
    obtain ⟨K, hK⟩ := h
    exact ⟨max N K, fun i hi => by rw [← hK i (by omega)]; exact hN i (by omega)⟩
  -- Centres at stage a: chosen representatives missed by all earlier stages.
  let U : I → Set (ℕ → ℝ) := wellFounded_lt.fix fun a U' =>
    {y | ∃ c, (Ok a c ∧ rep a c = c ∧ ∀ j, ∀ hj : j < a, c ∉ U' j hj) ∧ y ∈ Box a c}
  have hU (a) : U a = {y | ∃ c, (Ok a c ∧ rep a c = c ∧ ∀ j < a, c ∉ U j) ∧ y ∈ Box a c} :=
    wellFounded_lt.fix_eq _ a
  have uniq {a c d z} (hc : Ok a c ∧ rep a c = c) (hd : Ok a d ∧ rep a d = d)
      (hzc : z ∈ Box a c) (hzd : z ∈ Box a d) : c = d := by
    by_cases h : Same c d
    · rw [← hc.2, ← hd.2, rep_same a h]
    exfalso
    have far (N : ℕ) : ∃ i ≥ N, (0 : ℝ) < ((1 : ℕ) : ℝ) * |c i - d i| := by
      by_contra! hn
      refine h ⟨N, fun i hi => ?_⟩
      have := hn i hi
      rw [Nat.cast_one, one_mul] at this
      exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
    obtain ⟨N, hN⟩ := hzc 2
    obtain ⟨K, hK⟩ := hzd 2
    obtain ⟨i, hi, hlt⟩ := hgap a c hc.1.1 d hd.1.1 _ (h0 a) 1 far (max N K)
    have h1 := (hN i (by omega)).trans (min_le_right _ _)
    have h2 := (hK i (by omega)).trans (min_le_right _ _)
    have h3 := abs_sub_le (c i) (z i) (d i)
    rw [abs_sub_comm (c i) (z i)] at h3
    push_cast at h1 h2 hlt
    linarith
  let ctr (a : I) (y : ℕ → ℝ) : ℕ → ℝ := Classical.epsilon fun c =>
    (Ok a c ∧ rep a c = c ∧ ∀ j < a, c ∉ U j) ∧ y ∈ Box a c
  have ctr_spec {a y} (h : y ∈ U a) :
      (Ok a (ctr a y) ∧ rep a (ctr a y) = ctr a y ∧ ∀ j < a, ctr a y ∉ U j) ∧ y ∈ Box a (ctr a y) := by
    rw [hU] at h
    exact Classical.epsilon_spec (p := fun c =>
      (Ok a c ∧ rep a c = c ∧ ∀ j < a, c ∉ U j) ∧ y ∈ Box a c) h
  apply local_pick A U (fun a y => lab a (ctr a y))
  · intro x
    obtain ⟨v, r, hr, hv⟩ := hs x
    obtain ⟨a, hxa, hra⟩ := hcov x r
    obtain ⟨hok, hsame⟩ := rep_spec (a := a) (x := x) ⟨hxa, v, r, hra, hr, hv⟩
    by_cases h : ∀ j < a, rep a x ∉ U j
    · refine ⟨a, ?_⟩
      rw [hU]
      refine ⟨rep a x, ⟨hok, rep_same a hsame, h⟩, box_same hsame fun k => ⟨0, fun i _ => ?_⟩⟩
      simpa using (hρ hok i).le
    · push Not at h
      obtain ⟨j, -, hj⟩ := h
      refine ⟨j, ?_⟩
      rw [hU] at hj ⊢
      obtain ⟨c, hc, hb⟩ := hj
      exact ⟨c, hc, box_same hsame hb⟩
  · intro a y hy
    obtain ⟨⟨hok, -, -⟩, hb⟩ := ctr_spec hy
    obtain ⟨N, hN⟩ := hb 1
    refine (hfit a _ hok).2.2 y ⟨N, fun i hi => ?_⟩
    have := (hN i hi).trans (min_le_left _ _)
    simpa using this
  · intro a y hy _
    obtain ⟨hc, hb⟩ := ctr_spec hy
    obtain ⟨V, hV, hsub⟩ := micro (ρ a (ctr a y)) y (hρ hc.1)
    refine ⟨V, hV, fun z hz => ?_⟩
    have hzb : z ∈ Box a (ctr a y) := micro_change _ y (ctr a y) z (fun k => by
      obtain ⟨N, hN⟩ := hb k
      exact ⟨N, fun i hi => by rw [abs_sub_comm]; exact hN i hi⟩) (hsub z hz)
    have hzU : z ∈ U a := by rw [hU]; exact ⟨_, hc, hzb⟩
    have hz' := ctr_spec hzU
    refine ⟨hzU, congrArg (lab a) (uniq ⟨hz'.1.1, hz'.1.2.1⟩ ⟨hc.1, hc.2.1⟩ hz'.2 hzb), ?_⟩
    intro j hj hzj
    obtain ⟨hd, hdb⟩ := ctr_spec hzj
    have hno : ctr a y ∉ Box j (ctr j z) := fun h => hc.2.2 j hj (by rw [hU]; exact ⟨_, hd, h⟩)
    change ¬ ∀ k : ℕ, ∃ N, ∀ i ≥ N, (k : ℝ) * |ctr a y i - ctr j z i| ≤ ρ j (ctr j z) i at hno
    push Not at hno
    obtain ⟨k, hk⟩ := hno
    obtain ⟨N, hN⟩ := hzb k
    obtain ⟨K, hK⟩ := hdb k
    obtain ⟨i, hi, hlt⟩ := hgap a _ hc.1.1 _ ((hup j a hj).1 hd.1.1) _
      ((hup j a hj).2 _ (hfit j _ hd.1).1) k hk (max N K)
    have h1 := (hN i (by omega)).trans (min_le_right _ _)
    have h2 := hK i (by omega)
    have h3 := mul_le_mul_of_nonneg_left (abs_sub_le (ctr a y i) (z i) (ctr j z i))
      (Nat.cast_nonneg (α := ℝ) k)
    rw [abs_sub_comm (ctr a y i) (z i), mul_add] at h3
    change _ ≤ min (rad j (ctr j z) i) (g j i) at h2
    linarith

private lemma open_labels (U : (ℕ → ℝ) → ℕ → Set ℝ) (A : (ℕ → ℝ) → Set (ℕ → ℝ))
    (hA : ∀ y a, a ∈ A y → ∃ N, ∀ i ≥ N, y i ∈ U a i)
    (h : ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite ∧ B y ⊆ A y) ∧
      ∀ y, ∃ W : ℕ → Set ℝ,
        (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → B y ⊆ B z) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite) ∧
      (∀ y a, a ∈ B y → ∃ N, ∀ i ≥ N, y i ∈ U a i) ∧
      ∀ a, @IsOpen (ℕ → ℝ) boxTopology {y | a ∈ B y} := by
  obtain ⟨B, hb, hw⟩ := h
  refine ⟨B, fun y => ⟨(hb y).1, (hb y).2.1⟩, fun y a ha => hA y a ((hb y).2.2 ha), fun a => ?_⟩
  let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨W, hW, hw'⟩ := hw y
  exact ⟨Set.univ.pi W, fun z hz => hw' z ⟨0, fun i _ => hz i trivial⟩ hy,
    TopologicalSpace.GenerateOpen.basic _ ⟨W, fun i => (hW i).1, rfl⟩, fun i _ => (hW i).2⟩

private lemma thin (h₁ : H1) (h₂ : H2) (U : (ℕ → ℝ) → ℕ → Set ℝ)
    (hU : ∀ a i, IsOpen (U a i) ∧ a i ∈ U a i) :
    ∃ B : (ℕ → ℝ) → Set (ℕ → ℝ), (∀ y, (B y).Nonempty ∧ (B y).Finite) ∧
      (∀ y a, a ∈ B y → ∃ N, ∀ i ≥ N, y i ∈ U a i) ∧
      ∀ a, @IsOpen (ℕ → ℝ) boxTopology {y | a ∈ B y} := by
  have hs (x : ℕ → ℝ) : ∃ (v r : ℕ → ℝ), (∀ i, 0 < r i) ∧
      ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, |z i - x i| ≤ r i) →
        v ∈ {a : ℕ → ℝ | ∃ N, ∀ i ≥ N, z i ∈ U a i} := by
    obtain ⟨r, hr, hi⟩ := thicken x (U x) (hU x)
    exact ⟨x, r, hr, fun z ⟨N, hN⟩ => ⟨N, fun i h => hi i _ (hN i h)⟩⟩
  by_cases hsc : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i
  · exact open_labels U _ (fun _ _ h => h) (under_scale hsc _ hs)
  by_cases hsm : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i
  · exact open_labels U _ (fun _ _ h => h) (under_small hsm _ hs)
  by_cases hch : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (M : I → Set (ℕ → ℝ)) (g : I → ℕ → ℝ),
    (∀ a i, 0 < g a i) ∧ (∀ x y, ∃ a, x ∈ M a ∧ y ∈ M a) ∧ (∀ a, (fun _ => 0) ∈ M a) ∧
    (∀ a b, a < b → M a ⊆ M b ∧ ∀ r ∈ M a, (fun i => min (r i) (g a i)) ∈ M b) ∧
    ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, ∀ r ∈ M a, ∀ k : ℕ,
      (∀ N, ∃ i ≥ N, r i < (k : ℝ) * |x i - y i|) → ∀ N, ∃ i ≥ N, r i + g a i < (k : ℝ) * |x i - y i|
  · exact open_labels U _ (fun _ _ h => h) (under_chain hch _ hs)
  obtain ⟨A, hA, hcov, hp⟩ := h₁ hsc hsm hch U hU
  have hs (y) : ∃ W : ℕ → Set ℝ,
      (∀ i, IsOpen (W i) ∧ y i ∈ W i) ∧ ∀ z : ℕ → ℝ, (∃ N, ∀ i ≥ N, z i ∈ W i) → A y ⊆ A z := by
    obtain ⟨f, hf⟩ := Set.Countable.exists_surjective (hA y).1 (hA y).2
    choose V hV h using fun n => hp y (f n).val (f n).property
    obtain ⟨W, hw, hw'⟩ := diag y V hV
    refine ⟨W, hw, ?_⟩
    rintro z ⟨N, hz⟩ a ha
    obtain ⟨n, he⟩ := hf ⟨a, ha⟩
    rw [← show (f n).val = a from congrArg Subtype.val he]
    exact h n z ⟨max N n, fun i hi => hw' i n ((le_max_right _ _).trans hi)
      (hz i ((le_max_left _ _).trans hi))⟩
  exact open_labels U A hcov (h₂ hsc hsm hch A hA hs)

private lemma open_box {L : Set (ℕ → ℝ)} (hL : @IsOpen (ℕ → ℝ) boxTopology L) (x : ℕ → ℝ) (hx : x ∈ L) :
    ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i) ∧ x i ∈ U i) ∧ Set.univ.pi U ⊆ L := by
  change TopologicalSpace.GenerateOpen
    {B : Set (ℕ → ℝ) | ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i)) ∧ B = Set.univ.pi U} L at hL
  induction hL with
  | basic L h =>
    obtain ⟨U, hu, rfl⟩ := h
    exact ⟨U, fun i => ⟨hu i, hx i trivial⟩, Subset.rfl⟩
  | univ => exact ⟨fun _ => univ, fun _ => ⟨isOpen_univ, trivial⟩, subset_univ _⟩
  | inter L M _ _ ih jh =>
    obtain ⟨U, hu, hu'⟩ := ih hx.1
    obtain ⟨V, hv, hv'⟩ := jh hx.2
    exact ⟨fun i => U i ∩ V i, fun i => ⟨(hu i).1.inter (hv i).1, (hu i).2, (hv i).2⟩,
      fun _ h => ⟨hu' (fun i hi => (h i hi).1), hv' (fun i hi => (h i hi).2)⟩⟩
  | sUnion S _ ih =>
    obtain ⟨M, hm, hx⟩ := mem_sUnion.mp hx
    obtain ⟨U, hu, hu'⟩ := ih M hm hx
    exact ⟨U, hu, hu'.trans (subset_sUnion_of_mem hm)⟩

/-- Around each finite-change class choose one eventual box covered by
countably many closed boxes, grouped into finite layers. We use compactness
only in the ordinary product topology on the prefix cubes. -/
private lemma layers (r : (ℕ → ℝ) → ℕ → ℝ) (hr : ∀ x i, 0 < r x i) (a : ℕ → ℝ) :
    ∃ (U : ℕ → Set ℝ) (F : ℕ → Finset (ℕ → ℝ)),
      (∀ i, IsOpen (U i) ∧ a i ∈ U i) ∧
      ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, y i ∈ U i) → ∃ n, ∃ x ∈ F n, ∀ i, dist (y i) (x i) ≤ r x i := by
  let K (n : ℕ) := {x : (ℕ → ℝ) | ∀ i, x i ∈ Metric.closedBall (a i) (if i < n then (n : ℝ) else 0)}
  let D (n : ℕ) (x : ℕ → ℝ) := ⋂ i ∈ Finset.range n, {y : (ℕ → ℝ) | y i ∈ Metric.ball (x i) (r x i)}
  have compact (n) : IsCompact (K n) := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have sub (n) : ∃ t : Finset (ℕ → ℝ), (∀ x ∈ t, x ∈ K n) ∧ K n ⊆ ⋃ x ∈ t, D n x := by
    apply (compact n).elim_nhds_subcover
    intro x _
    apply IsOpen.mem_nhds
    · exact isOpen_biInter_finset fun i _ => Metric.isOpen_ball.preimage (continuous_apply i)
    · exact mem_iInter₂.mpr fun i _ => Metric.mem_ball_self (hr x i)
  choose F hf hf' using sub
  let V (n i : ℕ) : Set ℝ := if n ≤ i then
    ⋂ x ∈ F n, Metric.ball (x i) (r x i) else univ
  have hv (n i) : IsOpen (V n i) ∧ a i ∈ V n i := by
    unfold V
    split_ifs with hi
    · refine ⟨isOpen_biInter_finset (fun _ _ => Metric.isOpen_ball), mem_iInter₂.mpr ?_⟩
      intro x hx
      have h := Metric.mem_closedBall.mp (hf n x hx i)
      rw [if_neg hi.not_gt] at h
      exact Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (h.trans_lt (hr x i)))
    · exact ⟨isOpen_univ, trivial⟩
  obtain ⟨W, hW, hV⟩ := diag a V hv
  refine ⟨fun i => W i ∩ Metric.ball (a i) 1, F, fun i => ⟨(hW i).1.inter Metric.isOpen_ball,
      (hW i).2, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
  rintro y ⟨N, hy⟩
  obtain ⟨b, hb⟩ := (((Finset.range N).finite_toSet).image (fun i => dist (y i) (a i))).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt (max b 1)
  let n := max m N
  have hN : N ≤ n := le_max_right _ _
  have hmn : max b 1 < (n : ℝ) := hm.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  let z (i : ℕ) := if i < n then y i else a i
  have hz : z ∈ K n := by
    intro i
    apply Metric.mem_closedBall.mpr
    dsimp only [z]
    split_ifs
    · refine le_trans ?_ hmn.le
      by_cases hi : i < N
      · exact le_trans (hb (mem_image_of_mem _ (Finset.mem_range.mpr hi))) (le_max_left _ _)
      · exact le_trans (Metric.mem_ball.mp (hy i (le_of_not_gt hi)).2).le (le_max_right _ _)
    · exact (dist_self _).le
  obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.mp (hf' n hz)
  refine ⟨n, x, hx, fun i => ?_⟩
  by_cases hi : i < n
  · have h : z i ∈ Metric.ball (x i) (r x i) := mem_iInter₂.mp hx' i (Finset.mem_range.mpr hi)
    rw [show z i = y i from if_pos hi] at h
    exact (Metric.mem_ball.mp h).le
  · have h := hV i n (le_of_not_gt hi) (hy i (hN.trans (le_of_not_gt hi))).1
    unfold V at h
    rw [if_pos (le_of_not_gt hi)] at h
    exact (Metric.mem_ball.mp (mem_iInter₂.mp h x hx)).le

private lemma closed_box (x : ℕ → ℝ) (s : ℕ → ℝ) :
    @IsClosed (ℕ → ℝ) boxTopology {y : (ℕ → ℝ) | ∀ i, dist (y i) (x i) ≤ s i} := by
  let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
  have eq : {y : (ℕ → ℝ) | ∀ i, dist (y i) (x i) ≤ s i} =
      ⋂ i : ℕ, {y : (ℕ → ℝ) | dist (y i) (x i) ≤ s i} := by ext y; simp
  rw [eq]
  apply isClosed_iInter
  intro i
  apply isOpen_compl_iff.mp
  let U (j : ℕ) : Set ℝ := if j = i then (Metric.closedBall (x i) (s i))ᶜ else univ
  refine TopologicalSpace.GenerateOpen.basic _ ⟨U, fun j => ?_, ?_⟩
  · unfold U
    split_ifs
    · exact Metric.isClosed_closedBall.isOpen_compl
    · exact isOpen_univ
  · ext y
    constructor
    · intro hy j _
      by_cases hj : j = i
      · subst j
        simpa [U, Metric.mem_closedBall] using hy
      · simp [U, hj]
    · intro hy
      simpa [U, Metric.mem_closedBall] using hy i trivial

/-- The open members surviving at level n avoid all earlier closed boxes.
At any point covered by a closed box at level n only levels 0 through n
can contribute. -/
private lemma local_refine {𝒰 : Set (Set (ℕ → ℝ))}
    (hu : ∀ U ∈ 𝒰, @IsOpen (ℕ → ℝ) boxTopology U) (hc : ⋃₀ 𝒰 = univ) (a : ℕ → ℝ) :
    ∃ (U : ℕ → Set ℝ) (P : Set (Set (ℕ → ℝ))), (∀ i, IsOpen (U i) ∧ a i ∈ U i) ∧
      (∀ V ∈ P, @IsOpen (ℕ → ℝ) boxTopology V ∧ ∃ L ∈ 𝒰, V ⊆ L) ∧
      ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, y i ∈ U i) → (∃ V ∈ P, y ∈ V) ∧ {V ∈ P | y ∈ V}.Finite := by
  have h (x : ℕ → ℝ) : ∃ L ∈ 𝒰, x ∈ L := mem_sUnion.mp (hc.symm.subset (mem_univ x))
  choose L hL hL' using h
  choose D hD hd using fun x => open_box (hu _ (hL x)) x (hL' x)
  choose r hr hsub using fun x i => Metric.nhds_basis_closedBall.mem_iff.mp
    ((hD x i).1.mem_nhds (hD x i).2)
  obtain ⟨U, F, hU, hy⟩ := layers r hr a
  let C (x : ℕ → ℝ) := {y : (ℕ → ℝ) | ∀ i, dist (y i) (x i) ≤ r x i}
  let piece (n : ℕ) (x : ℕ → ℝ) := L x ∩ (⋃ m ∈ Finset.range n, ⋃ z ∈ F m, C z)ᶜ
  let P := ⋃ n, piece n '' (F n : Set (ℕ → ℝ))
  refine ⟨U, P, hU, ?_, ?_⟩
  · let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
    intro V hv
    obtain ⟨n, x, _, rfl⟩ := mem_iUnion.mp hv
    exact ⟨(hu _ (hL x)).inter (isClosed_biUnion_finset (fun m _ =>
      isClosed_biUnion_finset (fun z _ => closed_box z (r z)))).isOpen_compl,
      L x, hL x, inter_subset_left⟩
  intro y hyt
  have hit : ∃ n, ∃ x ∈ F n, y ∈ C x := hy y hyt
  classical
  let n := Nat.find hit
  obtain ⟨x, hx, hxy⟩ := Nat.find_spec hit
  constructor
  · refine ⟨piece n x, mem_iUnion.mpr ⟨n, x, hx, rfl⟩, hd x ?_, ?_⟩
    · exact fun i _ => hsub x i (Metric.mem_closedBall.mpr (hxy i))
    · intro hbad
      obtain ⟨m, hm, hm'⟩ := mem_iUnion₂.mp hbad
      obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.mp hm'
      exact Nat.find_min hit (Finset.mem_range.mp hm) ⟨z, hz, hzy⟩
  · apply Set.Finite.subset (((Finset.range (n+1)).finite_toSet).biUnion
      (t := fun m => piece m '' (F m : Set (ℕ → ℝ))) fun m _ => (F m).finite_toSet.image _)
    rintro V ⟨hv, hv'⟩
    obtain ⟨m, z, hz, rfl⟩ := mem_iUnion.mp hv
    have hm : m ≤ n := by
      by_contra! hlt
      exact hv'.2 (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, mem_iUnion₂.mpr ⟨x, hx, hxy⟩⟩)
    exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), z, hz, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_308823.main := by
  intro h₁ h₂ 𝒰 hu hc
  choose U P hU hp hcover using local_refine hu hc
  obtain ⟨B, hb, hb', ho⟩ := thin h₁ h₂ U hU
  let cut (a : ℕ → ℝ) (V : Set (ℕ → ℝ)) := V ∩ {y | a ∈ B y}
  let 𝒱 := ⋃ a, cut a '' P a
  refine ⟨𝒱, ?_, ?_, ?_, ?_⟩
  · intro W hw
    obtain ⟨a, V, hv, rfl⟩ := mem_iUnion.mp hw
    let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
    exact (hp a V hv).1.inter (ho a)
  · apply eq_univ_of_forall
    intro y
    obtain ⟨a, ha⟩ := (hb y).1
    obtain ⟨V, hv, hv'⟩ := (hcover a y (hb' y a ha)).1
    exact mem_sUnion.mpr ⟨cut a V, mem_iUnion.mpr ⟨a, V, hv, rfl⟩, hv', ha⟩
  · intro W hw
    obtain ⟨a, V, hv, rfl⟩ := mem_iUnion.mp hw
    obtain ⟨L, hl, hl'⟩ := (hp a V hv).2
    exact ⟨L, hl, inter_subset_left.trans hl'⟩
  · intro y
    apply Set.Finite.subset ((hb y).2.biUnion
      (t := fun a => cut a '' {V ∈ P a | y ∈ V}) fun a ha =>
        (hcover a y (hb' y a ha)).2.image _)
    rintro W ⟨hw, hw'⟩
    obtain ⟨a, V, hv, rfl⟩ := mem_iUnion.mp hw
    exact mem_iUnion₂.mpr ⟨a, hw'.2, V, ⟨hv, hw'.1⟩, rfl⟩

end OMA.R_mo_308823_R2
