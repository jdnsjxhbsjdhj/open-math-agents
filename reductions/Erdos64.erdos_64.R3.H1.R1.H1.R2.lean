import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1
import Mathlib

-- Credit: @para1lel

/-!
# Vertex expansion and two separated cores in the Erdős–Gyárfás problem

Continuing the step by @wispiANt. Theorem dichotomy proves H1 without
the biconnectivity assumption. H2 and H3 are open.

For a vertex set W let b(W) be the sum of shortfalls from internal
degree three, counting any degree above three as three. Write
L(n) = 1 + ln n and K(n) = 4800 L(n)². The core conditions are

* minimum internal degree two and 100 L(n) b(W) ≤ n, where n=|W|,
* every subset A of size at most 3n/4 has boundary at least |A|/K(n),
* after deleting any P of size at most n/(8K(n)), one can discard at
  most 2K(n)|P| more vertices so that sets up to half the remaining
  order have expansion at least 1/(2K(n)).

The minimal-defect method and pruning follow Ra Fangtang,
"Power-of-Two Cycles and Even-Cycle Intervals in Graphs of Minimum
Degree Three and Large Girth", §§3–4, https://hexagonmath.org/pdf/2612.07229v1.
We work at all orders with natural logarithms and use the larger
3/4 expansion range to prove pruning. No girth condition is used.
The incidence count adapts the sibling reduction by @treybeathard-jpg.

If the whole graph does not expand, start with a sparse separator.
Retain only separator vertices touching both sides. Both overlapping
sides have small defect and contain minimal cores. Each core of
order n has at least 299 n / 600 vertices of ambient degree three
with all neighbors in the core. None can lie in the separator.
This yields two large subsets outside the opposite core, without
any edges between them. The cores themselves may overlap.
-/
namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R2
open SimpleGraph Finset
open scoped Classical

lemma log_drop {n u : ℕ} (hu : 0 < u) (h : 8*u ≤ 7*n) :
    1 + Real.log u + 1/8 ≤ 1 + Real.log n := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hz : (0:ℝ) < u := by exact_mod_cast hu
  have low := Real.log_le_sub_one_of_pos (div_pos hz hn)
  rw [Real.log_div hz.ne' hn.ne'] at low
  have hi : (u:ℝ)/n ≤ 7/8 := by
    apply (div_le_iff₀ hn).mpr
    have h' : (8:ℝ)*u ≤ 7*n := by exact_mod_cast h
    linarith
  linarith

lemma monotone_log {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    1+Real.log a ≤ 1+Real.log b :=
  add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast h)) _

lemma sparse_numbers {x y n : ℕ} (hx : 0 < x) (hn : 4*x ≤ 3*n)
    (sparse : 4800 * (1+Real.log n)^2 * y < (x:ℝ)) :
    12*y ≤ x ∧ 8*(x+y) ≤ 7*n ∧ 4*(n-(x+y)) ≥ x := by
  have h0 : 0 < n := by omega
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h0)
  have h : 12*y ≤ x := by
    have hy : (0:ℝ) ≤ y := by positivity
    have hh : 12*(y:ℝ) ≤ 4800*(1+Real.log n)^2*y :=
      mul_le_mul_of_nonneg_right (by nlinarith) hy
    exact_mod_cast hh.trans sparse.le
  omega

lemma separate_num {x y n u v b c d : ℕ} (hx : 0 < x) (hu : u=x+y) (hv : v+x=n)
    (vpos : 0 < v) (drop : 8*u ≤ 7*n) (cost : c+d ≤ b+6*y)
    (good : 100 * (1+Real.log n) * b ≤ (n:ℝ))
    (left : (u:ℝ) < 100 * (1+Real.log u) * c)
    (right : (v:ℝ) < 100 * (1+Real.log v) * d) :
    (x:ℝ) ≤ 4800 * (1+Real.log n)^2 * y := by
  have a := mul_le_mul_of_nonneg_right (log_drop (by omega) drop) (Nat.cast_nonneg (α:=ℝ) c)
  have s := mul_le_mul_of_nonneg_right (monotone_log vpos (show v ≤ n by omega))
    (Nat.cast_nonneg (α:=ℝ) d)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ln := Real.log_nonneg nn
  have h : (c:ℝ)+d ≤ b+6*y := by exact_mod_cast cost
  have z := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+Real.log n by linarith)
  have hu' : (u:ℝ)=x+y := by exact_mod_cast hu
  have hv' : (v:ℝ)+x=n := by exact_mod_cast hv
  have e : 100*(c:ℝ) ≤ 4800*(1+Real.log n)*y := by
    linarith [Nat.cast_nonneg (α:=ℝ) y]
  have r := mul_le_mul_of_nonneg_left e (show 0 ≤ 1+Real.log n by linarith)
  linarith [Nat.cast_nonneg (α:=ℝ) y,Nat.cast_nonneg (α:=ℝ) c]

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
  (b : Finset V → ℕ)
  (hb : ∀ W, b W = ∑ z ∈ W, (3 - (W.filter (G.Adj z)).card))

include hb

lemma cost_side {W A Y : Finset V} (dis : Disjoint A Y)
    (guard : ∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ Y) :
    b (A ∪ Y) ≤ (∑ z ∈ A, (3 - (W.filter (G.Adj z)).card)) + 3*Y.card := by
  rw [hb,sum_union dis]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro z hz
    apply Nat.sub_le_sub_left
    apply card_le_card
    intro v hv
    obtain ⟨vw,e⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_union.mpr (guard z hz v vw e),e⟩
  simpa [mul_comm] using
    sum_le_card_nsmul Y (fun z => 3 - ((A ∪ Y).filter (G.Adj z)).card) 3
      (fun _ _ => Nat.sub_le _ _)

lemma cost_split {W A Y : Finset V} (dis : Disjoint A Y)
    (guard : ∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ Y) (sub : A ⊆ W) :
    b (A ∪ Y) + b (W \ A) ≤ b W + 6*Y.card := by
  let T := W \ (A ∪ Y)
  let Z := (W \ A) \ T
  have left := cost_side G b hb dis guard
  have cross : ∀ u ∈ T, ∀ v ∈ W, G.Adj u v → v ∈ T ∨ v ∈ Z := by
    intro u hu v hv adj
    have na : v ∉ A := fun va => (mem_sdiff.mp hu).2
      (mem_union.mpr (guard _ va _ (mem_sdiff.mp hu).1 adj.symm))
    by_cases t : v ∈ T
    · exact .inl t
    exact .inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,na⟩,t⟩)
  have aux : T ⊆ W \ A := by
    intro u hu
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,
      fun h => (mem_sdiff.mp hu).2 (mem_union.mpr (.inl h))⟩
  have right := cost_side G b hb disjoint_sdiff cross
  rw [show T ∪ Z = W \ A from union_sdiff_of_subset aux] at right
  have small : Z.card ≤ Y.card := by
    apply card_le_card
    intro v hv
    obtain ⟨h,h'⟩ := mem_sdiff.mp hv
    have g : v ∈ A ∪ Y := by
      by_contra n
      exact h' (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,n⟩)
    exact (mem_union.mp g).resolve_left (mem_sdiff.mp h).2
  let f := fun z => 3-(W.filter (G.Adj z)).card
  have cost : ∑ z ∈ T, f z ≤ ∑ z ∈ W \ A, f z :=
    sum_le_sum_of_subset_of_nonneg aux (fun _ _ _ => Nat.zero_le _)
  have full := sum_sdiff (f:=f) sub
  rw [hb W]
  change b (A ∪ Y) + b (W \ A) ≤ (∑ z ∈ W, f z) + 6 * Y.card
  change b (A ∪ Y) ≤ (∑ z ∈ A, f z) + 3 * Y.card at left
  change b (W \ A) ≤ (∑ z ∈ T, f z) + 3 * Z.card at right
  omega

lemma erase_cost {W : Finset V} {x : V} (hx : x ∈ W)
    (small : (W.filter (G.Adj x)).card ≤ 1) :
    b (W.erase x) + 1 ≤ b W := by
  let f := fun z => 3 - (W.filter (G.Adj z)).card
  have bound : b (W.erase x) ≤ (∑ z ∈ W.erase x, f z) +
      ∑ z ∈ W.erase x, if G.Adj x z then 1 else 0 := by
    rw [hb,←sum_add_distrib]
    apply sum_le_sum
    intro z _
    unfold f
    rw [filter_erase]
    by_cases h : G.Adj x z
    · rw [if_pos h,card_erase_of_mem (mem_filter.mpr ⟨hx,h.symm⟩)]
      omega
    rw [if_neg h,erase_eq_of_notMem (fun t => h (mem_filter.mp t).2.symm)]
    omega
  have s : ((W.erase x).filter (G.Adj x)).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans small
  rw [sum_boole] at bound
  change b (W.erase x) ≤ (∑ z ∈ W.erase x, f z) + ((W.erase x).filter (G.Adj x)).card at bound
  rw [hb W,←add_sum_erase _ _ hx]
  change b (W.erase x)+1 ≤ 3-(W.filter (G.Adj x)).card + ∑ z ∈ W.erase x, f z
  omega

lemma core_degree {W : Finset V} (good : 100*(1+Real.log W.card)*b W ≤ (W.card:ℝ))
    (minimal : ∀ U ⊆ W, 0 < U.card → U.card < W.card →
      (U.card:ℝ) < 100*(1+Real.log U.card)*b U) :
    ∀ x ∈ W, 2 ≤ (W.filter (G.Adj x)).card := by
  intro x hx
  by_contra! bad
  have cost := erase_cost G b hb hx (by omega)
  have hw : 1 ≤ (W.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have l := Real.log_nonneg hw
  have a := mul_le_mul_of_nonneg_left
    (show (b (W.erase x):ℝ)+1 ≤ b W by exact_mod_cast cost)
    (show 0 ≤ 100*(1+Real.log W.card) by linarith)
  have ce : ((W.erase x).card:ℝ)+1=W.card := by
    exact_mod_cast card_erase_add_one hx
  by_cases empty : (W.erase x).card = 0
  · have e : ((W.erase x).card:ℝ)=0 := by simp [empty]
    nlinarith [Nat.cast_nonneg (α:=ℝ) (b (W.erase x))]
  have less := card_erase_lt_of_mem hx
  have h := minimal _ (erase_subset _ _) (by omega) less
  have r := monotone_log (Nat.pos_of_ne_zero empty) less.le
  linarith [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) (b (W.erase x)))]

lemma core_expand {W : Finset V} (good : 100*(1+Real.log W.card)*b W ≤ (W.card:ℝ))
    (minimal : ∀ U ⊆ W, 0 < U.card → U.card < W.card →
      (U.card:ℝ) < 100*(1+Real.log U.card)*b U) :
    ∀ A ⊆ W, ∀ B ⊆ W, 4*A.card ≤ 3*W.card →
      (∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ B) →
      (A.card:ℝ) ≤ 4800 * (1+Real.log W.card)^2 * B.card := by
  intro A sa B sb size guard
  by_contra! h
  let Y := B \ A
  have lt : 4800*(1+Real.log W.card)^2 * Y.card < (A.card:ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (card_le_card (sdiff_subset : Y ⊆ B))) (by positivity)) h
  have pa : 0 < A.card := by
    exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ _) lt
  obtain ⟨_,drop,other⟩ := sparse_numbers pa size lt
  have cross : ∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ Y := by
    intro u hu v hv adj
    by_cases va : v ∈ A
    · exact .inl va
    exact .inr (mem_sdiff.mpr ⟨(guard u hu v hv adj).resolve_left va,va⟩)
  have cost := cost_split G b hb disjoint_sdiff cross sa
  have left : A ∪ Y ⊆ W := union_subset sa (sdiff_subset.trans sb)
  have right : W \ A ⊆ W := sdiff_subset
  have u : (A ∪ Y).card=A.card+Y.card := card_union_of_disjoint disjoint_sdiff
  have v : (W \ A).card+A.card=W.card := by
    have := card_le_card sa
    rw [card_sdiff_of_subset sa];omega
  exact lt.not_ge (separate_num pa u v (by omega) (by omega) cost good
    (minimal _ left (by omega) (by omega)) (minimal _ right (by omega) (by omega)))

omit hb

lemma prune (W : Finset V) (K : ℝ) (hk : 0 ≤ K)
    (expands : ∀ A ⊆ W, ∀ B ⊆ W, 4*A.card ≤ 3*W.card →
      (∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ B) →
      (A.card:ℝ) ≤ K * B.card) :
    ∀ P ⊆ W, 8*K*P.card ≤ W.card →
      ∃ E ⊆ W \ P, (W.card:ℝ) ≤ E.card+(2*K+1)*P.card ∧
        ∀ U ⊆ E, ∀ T ⊆ E, 2*U.card ≤ E.card →
          (∀ u ∈ U, ∀ v ∈ E, G.Adj u v → v ∈ U ∨ v ∈ T) →
          (U.card:ℝ) ≤ 2*K*T.card := by
  intro P sp size
  let R := W \ P
  have sr : R ⊆ W := sdiff_subset
  let bad := fun (A : Finset V) => 4*A.card ≤ 3*W.card ∧
    ∃ B ⊆ R, 2*K*B.card ≤ A.card ∧
      ∀ u ∈ A, ∀ v ∈ R, G.Adj u v → v ∈ A ∨ v ∈ B
  have ne : (R.powerset.filter bad).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [bad];exact ⟨∅,empty_subset _,by simp⟩⟩⟩
  obtain ⟨A,member,maximal⟩ := exists_max_image _ card ne
  obtain ⟨sA,lim,B,sb,small,guard⟩ := mem_filter.mp member
  have sa : A ⊆ R := mem_powerset.mp sA
  have cut : ∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ B ∪ P := by
    intro u hu v hv adj
    by_cases vp : v ∈ P
    · exact .inr (mem_union.mpr (.inr vp))
    exact (guard u hu v (mem_sdiff.mpr ⟨hv,vp⟩) adj).imp_right fun b => mem_union.mpr (.inl b)
  have e := expands A (sa.trans sr) (B ∪ P) (union_subset (sb.trans sr) sp) lim cut
  have bound : (A.card:ℝ) ≤ 2*K*P.card := by
    have h : ((B ∪ P).card:ℝ) ≤ B.card+P.card := by exact_mod_cast card_union_le B P
    linarith [mul_le_mul_of_nonneg_left h hk]
  have little : 4*A.card ≤ W.card := by
    exact_mod_cast (show 4*(A.card:ℝ) ≤ W.card by linarith)
  let E := R \ A
  have se : E ⊆ R := sdiff_subset
  refine ⟨E,se,?_,?_⟩
  · have h : E.card+A.card+P.card=W.card := by
      have := card_le_card sp
      have h := card_le_card sa
      unfold E
      rw [card_sdiff_of_subset sa]
      have : R.card=W.card-P.card := card_sdiff_of_subset sp
      omega
    have h' : (E.card:ℝ)+A.card+P.card=W.card := by exact_mod_cast h
    linarith
  intro U su T st sizeU guardU
  by_contra! less
  have larger : (A ∪ U).card=A.card+U.card :=
    card_union_of_disjoint (Disjoint.mono_right su disjoint_sdiff)
  have above : 0 < U.card := by
    exact_mod_cast (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ _) less)
  suffices (A ∪ U).card ≤ A.card by omega
  apply maximal
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset sa (su.trans se)),?_,B ∪ T,
    union_subset sb (st.trans se),?_,?_⟩
  · have := card_le_card (se.trans sr)
    omega
  · have h : ((B ∪ T).card:ℝ) ≤ B.card+T.card := by exact_mod_cast card_union_le B T
    rw [larger,Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left h hk]
  intro u hu v hv adj
  by_cases va : v ∈ A
  · exact .inl (mem_union.mpr (.inl va))
  rcases mem_union.mp hu with a|b
  · exact .inr (mem_union.mpr (.inl ((guard u a v hv adj).resolve_left va)))
  rcases guardU u b v (mem_sdiff.mpr ⟨hv,va⟩) adj with u'|t
  · exact .inl (mem_union.mpr (.inr u'))
  exact .inr (mem_union.mpr (.inr t))

include hb in
lemma extraction (R : Finset V)
    (pos : 0 < R.card) (ok : 100*(1+Real.log R.card)*b R ≤ R.card) :
    let core := fun W : Finset V =>
      let K := 4800 * (1+Real.log W.card)^2
      0 < W.card ∧
      (∀ z ∈ W, 2 ≤ (W.filter (G.Adj z)).card) ∧
      100 * (1+Real.log W.card) * b W ≤ W.card ∧
      (∀ A ⊆ W, ∀ B ⊆ W, 4*A.card ≤ 3*W.card →
        (∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ B) → (A.card:ℝ) ≤ K*B.card) ∧
      (∀ P ⊆ W, 8*K*P.card ≤ W.card →
        ∃ E ⊆ W \ P, (W.card:ℝ) ≤ E.card+(2*K+1)*P.card ∧
          ∀ U ⊆ E, ∀ T ⊆ E, 2*U.card ≤ E.card →
            (∀ u ∈ U, ∀ v ∈ E, G.Adj u v → v ∈ U ∨ v ∈ T) →
            (U.card:ℝ) ≤ 2*K*T.card)
    ∃ W ⊆ R, core W ∧ (∀ U ⊆ W, 0 < U.card → U.card < W.card →
      (U.card:ℝ) < 100*(1+Real.log U.card)*b U) := by
  intro core
  let good := fun W : Finset V => 0 < W.card ∧ 100*(1+Real.log W.card)*b W ≤ W.card
  have ne : (R.powerset.filter good).Nonempty :=
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),pos,ok⟩⟩
  obtain ⟨W,hw,smallest⟩ := exists_min_image _ card ne
  obtain ⟨sub,p,g⟩ := mem_filter.mp hw
  have sw : W ⊆ R := mem_powerset.mp sub
  have minimal : ∀ U ⊆ W, 0 < U.card → U.card < W.card →
      (U.card:ℝ) < 100*(1+Real.log U.card)*b U := by
    intro U su hu lt
    apply lt_of_not_ge
    intro gg
    exact lt.not_ge (smallest U (mem_filter.mpr ⟨mem_powerset.mpr (su.trans sw),hu,gg⟩))
  have expan := core_expand G b hb g minimal
  exact ⟨W,sw,⟨p,core_degree G b hb g minimal,g,expan,
    prune G W _ (by positivity) expan⟩,minimal⟩

lemma small_cost {a c n z : ℕ} (h : 4800*(1+Real.log n)^2 * c < (a:ℝ))
    (lo : a ≤ 4*z) (hi : z ≤ n) (pos : 0 < z) {d : ℕ} (dd : d ≤ 3*c) :
    100*(1+Real.log z)*d ≤ (z:ℝ) := by
  have h1 : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast pos)
  have h2 := monotone_log pos hi
  have h3 : (a:ℝ) ≤ 4*z := by exact_mod_cast lo
  have h4 : (d:ℝ) ≤ 3*c := by exact_mod_cast dd
  have h5 : 100*(1+Real.log z) ≤ 400*(1+Real.log n)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left h4 (sq_nonneg (1+Real.log n))]

variable [Fintype V]

-- Double counting adapted to a core from the sibling reduction by @treybeathard-jpg.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/737c94aeddea30ae798b4c6c4dce747412b6f9b4/reductions/Erdos64.erdos_64.R3.H1.R1.H1.R3.lean#L50-L86 (via LTS Wiki)
include hb in
lemma low_count (edges : ∀ u v, G.Adj u v → G.degree u=3 ∨ G.degree v=3)
    (W : Finset V) :
    let L := W.filter (fun u => G.degree u = 3)
    3*W.card + 2*(∑ z ∈ L, (3 - (W.filter (G.Adj z)).card)) ≤ 6*L.card+b W := by
  intro L
  let H := W.filter (fun u => ¬G.degree u = 3)
  let f := fun z => 3 - (W.filter (G.Adj z)).card
  have total : L.card + H.card = W.card :=
    card_filter_add_card_filter_not (s := W) (fun u => G.degree u=3)
  have budget : (∑ z ∈ L, f z) + (∑ z ∈ H, f z) = b W := by
    rw [hb]
    exact sum_filter_add_sum_filter_not W (fun u => G.degree u=3) f
  have bound : 3*H.card ≤ (∑ a ∈ H, (bipartiteAbove G.Adj L a).card) + ∑ z ∈ H, f z := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _ ∈ H, (3:ℕ) := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        obtain ⟨_,high⟩ := mem_filter.mp ha
        have sub : W.filter (G.Adj a) ⊆ bipartiteAbove G.Adj L a := by
          intro u hu
          obtain ⟨uw,adj⟩ := mem_filter.mp hu
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨uw,(edges a u adj).resolve_left high⟩,adj⟩
        have := card_le_card sub
        unfold f
        omega
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj] at bound
  have other : (∑ u ∈ L, (bipartiteBelow G.Adj H u).card) + (∑ z ∈ L, f z) ≤ 3*L.card := by
    rw [←sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ L, (3:ℕ) := by
        apply sum_le_sum
        intro u hu
        have sub : bipartiteBelow G.Adj H u ⊆ W.filter (G.Adj u) := by
          intro v hv
          obtain ⟨vh,e⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨(mem_filter.mp vh).1,e.symm⟩
        have d : W.filter (G.Adj u) ⊆ G.neighborFinset u :=
          fun v hv => (G.mem_neighborFinset u v).mpr (mem_filter.mp hv).2
        have c := card_le_card sub
        have k := card_le_card d
        rw [card_neighborFinset_eq_degree,(mem_filter.mp hu).2] at k
        unfold f
        omega
      _ = _ := by simp [mul_comm]
  change 3*W.card+2*(∑ z ∈ L, f z) ≤ 6*L.card+b W
  omega

lemma budget_bound (n d : ℕ) (pos : 0 < n)
    (good : 100*(1+Real.log n)*d ≤ (n:ℝ)) : 500*d ≤ n := by
  by_cases h : d=0
  · simp [h]
  have ln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast pos)
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have big : 100 ≤ (n:ℝ) := by nlinarith
  have l3 : 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have l4 := Real.log_le_log (x:=(3:ℝ)^4) (by norm_num) (show (3:ℝ)^4 ≤ n by linarith)
  rw [Real.log_pow] at l4
  norm_num at l4
  exact_mod_cast (show 500*(d:ℝ) ≤ n by nlinarith)

include hb in
lemma private_part (edges : ∀ u v, G.Adj u v → G.degree u=3 ∨ G.degree v=3)
    {W Y : Finset V}
    (good : 100 * (1+Real.log W.card) * b W ≤ (W.card:ℝ))
    (pos : 0 < W.card)
    (out : ∀ y ∈ Y, ∃ v ∉ W, G.Adj y v) :
    ∃ S ⊆ W \ Y, 299 * W.card ≤ 600 * S.card ∧
      ∀ x ∈ S, G.degree x=3 ∧ ∀ y, G.Adj x y → y ∈ W := by
  let F := W.filter (fun z => ∃ v ∉ W, G.Adj z v)
  let L := W.filter (fun u => G.degree u=3)
  have small := budget_bound _ _ pos good
  have loss : (L ∩ F).card ≤ ∑ z ∈ L, (3 - (W.filter (G.Adj z)).card) := by
    calc
      _ = ∑ _ ∈ L ∩ F, (1:ℕ) := by simp
      _ ≤ ∑ z ∈ L ∩ F, (3 - (W.filter (G.Adj z)).card) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨zl,zy⟩ := mem_inter.mp hz
        obtain ⟨v,nv,adj⟩ := (mem_filter.mp zy).2
        have sub : W.filter (G.Adj z) ⊆ (G.neighborFinset z).erase v := by
          intro w hw
          obtain ⟨ww,e⟩ := mem_filter.mp hw
          exact mem_erase.mpr ⟨fun eq => nv (eq ▸ ww),(G.mem_neighborFinset z w).mpr e⟩
        have h := card_le_card sub
        rw [card_erase_of_mem ((G.mem_neighborFinset z v).mpr adj),
          card_neighborFinset_eq_degree,(mem_filter.mp zl).2] at h
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        inter_subset_left (fun _ _ _ => Nat.zero_le _)
  refine ⟨L \ F,?_,?_,?_⟩
  · intro x hx
    obtain ⟨xl,nf⟩ := mem_sdiff.mp hx
    have w := (mem_filter.mp xl).1
    exact mem_sdiff.mpr ⟨w,fun xy => nf (mem_filter.mpr ⟨w,out x xy⟩)⟩
  · have count := low_count G b hb edges W
    change 3*W.card+2*(∑ z ∈ L, (3-(W.filter (G.Adj z)).card)) ≤ 6*L.card+b W at count
    have hh : (∑ z ∈ L, (3-(W.filter (G.Adj z)).card)) ≤ b W := by
      rw [hb]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have := card_sdiff_add_card_inter L F
    omega
  intro x hx
  obtain ⟨xl,nf⟩ := mem_sdiff.mp hx
  refine ⟨(mem_filter.mp xl).2,?_⟩
  intro y adj
  by_contra ny
  exact nf (mem_filter.mpr ⟨(mem_filter.mp xl).1,y,ny,adj⟩)

include hb in
lemma qualify (low : 3 ≤ G.minDegree) {a c : ℕ} {R Y : Finset V}
    (sparse : 4800*(1+Real.log (Fintype.card V))^2 * c < (a:ℝ)) (ha : 0 < a)
    (hr : a ≤ 4*R.card) (hy : Y.card ≤ c)
    (inside : ∀ u ∈ R, u ∉ Y → ∀ v, G.Adj u v → v ∈ R) :
    0 < R.card ∧ 100*(1+Real.log R.card)*b R ≤ R.card := by
  have pos : 0 < R.card := by omega
  refine ⟨pos,small_cost sparse hr (card_le_univ _) pos (d:=b R) ?_⟩
  rw [hb]
  calc
    _ ≤ ∑ z ∈ R, (if z ∈ Y then 3 else 0 : ℕ) := by
      apply sum_le_sum
      intro z hz
      split
      · exact Nat.sub_le _ _
      next nz =>
        have sub : G.neighborFinset z ⊆ R.filter (G.Adj z) := by
          intro u hu
          have adj := (G.mem_neighborFinset z u).mp hu
          exact mem_filter.mpr ⟨inside z hz nz _ adj,adj⟩
        have le := card_le_card sub
        rw [card_neighborFinset_eq_degree] at le
        exact Nat.sub_le_iff_le_add.mpr (by simpa using (low.trans (G.minDegree_le_degree z)).trans le)
    _ = 3*(R ∩ Y).card := by rw [← sum_filter];simp [filter_mem_eq_inter,mul_comm]
    _ ≤ 3*c := Nat.mul_le_mul_left _ ((card_le_card inter_subset_right).trans hy)

include hb in
lemma two_regions (low : 3 ≤ G.minDegree) (A B : Finset V)
    (size : 4*A.card ≤ 3*Fintype.card V)
    (guard : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A ∨ v ∈ B)
    (sparse : 4800*(1+Real.log (Fintype.card V))^2 * B.card < (A.card:ℝ)) :
    ∃ R Z Y : Finset V, R ∩ Z ⊆ Y ∧
      (∀ y ∈ Y, ∃ v ∉ R, G.Adj y v) ∧ (∀ y ∈ Y, ∃ v ∉ Z, G.Adj y v) ∧
      0 < R.card ∧ 100*(1+Real.log R.card)*b R ≤ R.card ∧
      0 < Z.card ∧ 100*(1+Real.log Z.card)*b Z ≤ Z.card := by
  let D := B.filter (fun y => y ∉ A ∧ ∃ u ∈ A, G.Adj u y)
  let R := A ∪ D
  let Y := D.filter (fun y => ∃ v ∉ R, G.Adj y v)
  let Z := (univ \ R) ∪ Y
  have pos : 0 < A.card := by exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ _) sparse
  have full : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ R := by
    intro u hu v adj
    by_cases h : v ∈ A
    · exact mem_union.mpr (.inl h)
    exact mem_union.mpr (.inr (mem_filter.mpr
      ⟨(guard u hu v adj).resolve_left h,h,u,hu,adj⟩))
  have sr : A ⊆ R := subset_union_left
  have nz : ∀ u ∈ A, u ∉ Z := by
    intro u hu uz
    rcases mem_union.mp uz with h|h
    · exact (mem_sdiff.mp h).2 (sr hu)
    exact (mem_filter.mp (mem_filter.mp h).1).2.1 hu
  have dr : D.card ≤ B.card := card_filter_le _ _
  have sy : Y.card ≤ D.card := card_filter_le _ _
  have sz : A.card ≤ 4*Z.card := by
    have lowR : R.card ≤ A.card+B.card :=
      (card_union_le A D).trans (Nat.add_le_add_left dr _)
    have sub : univ \ R ⊆ Z := subset_union_left
    have z := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at z
    have bound := (sparse_numbers pos size sparse).2.2
    omega
  have qr := qualify G b hb low (R:=R) sparse pos (by have := card_le_card sr;omega)
    dr (by
      intro u hu nu v adj
      exact full u ((mem_union.mp hu).resolve_right nu) v adj)
  have qz := qualify G b hb low (R:=Z) sparse pos sz (sy.trans dr) (by
    intro u hu nu v adj
    have ur := (mem_sdiff.mp ((mem_union.mp hu).resolve_right nu)).2
    by_cases vr : v ∈ R
    · have vd : v ∈ D := (mem_union.mp vr).resolve_left (fun a => ur (full v a u adj.symm))
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨vd,u,ur,adj.symm⟩))
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_univ _,vr⟩)))
  refine ⟨R,Z,Y,?_,fun y hy => (mem_filter.mp hy).2,?_,qr.1,qr.2,qz⟩
  · intro y hy
    obtain ⟨yr,yz⟩ := mem_inter.mp hy
    exact (mem_union.mp yz).resolve_left (fun h => (mem_sdiff.mp h).2 yr)
  intro y hy
  obtain ⟨v,hv,adj⟩ := (mem_filter.mp (mem_filter.mp hy).1).2.2
  exact ⟨v,nz v hv,adj.symm⟩

/-- Structural dichotomy without a connectivity assumption. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ a b, G.Adj a b → G.degree a=3 ∨ G.degree b=3) →
    let b := fun W : Finset V => ∑ z ∈ W, (3 - (W.filter (G.Adj z)).card)
    let core := fun W : Finset V =>
      let K := 4800 * (1+Real.log W.card)^2
      0 < W.card ∧
      (∀ z ∈ W, 2 ≤ (W.filter (G.Adj z)).card) ∧
      100 * (1+Real.log W.card) * b W ≤ W.card ∧
      (∀ A ⊆ W, ∀ B ⊆ W, 4*A.card ≤ 3*W.card →
        (∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ B) → (A.card:ℝ) ≤ K*B.card) ∧
      (∀ P ⊆ W, 8*K*P.card ≤ W.card →
        ∃ E ⊆ W \ P, (W.card:ℝ) ≤ E.card+(2*K+1)*P.card ∧
          ∀ U ⊆ E, ∀ T ⊆ E, 2*U.card ≤ E.card →
            (∀ u ∈ U, ∀ v ∈ E, G.Adj u v → v ∈ U ∨ v ∈ T) →
            (U.card:ℝ) ≤ 2*K*T.card)
    core univ ∨
    (∃ W Z S T : Finset V, core W ∧ core Z ∧
      (∀ U ⊆ W, 0 < U.card → U.card < W.card → (U.card:ℝ) < 100*(1+Real.log U.card)*b U) ∧
      (∀ U ⊆ Z, 0 < U.card → U.card < Z.card → (U.card:ℝ) < 100*(1+Real.log U.card)*b U) ∧
      S ⊆ W \ Z ∧ T ⊆ Z \ W ∧ 299*W.card ≤ 600*S.card ∧ 299*Z.card ≤ 600*T.card ∧
      (∀ x ∈ S, G.degree x=3 ∧ ∀ y, G.Adj x y → y ∈ W) ∧
      (∀ x ∈ T, G.degree x=3 ∧ ∀ y, G.Adj x y → y ∈ Z) ∧
      ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y)

theorem dichotomy : H1 := by
  intro V G _ _ low edges b core
  have hb : ∀ W, b W = ∑ z ∈ W, (3 - (W.filter (G.Adj z)).card) := fun _ => rfl
  let N := Fintype.card V
  let K := 4800*(1+Real.log N)^2
  by_cases h : ∀ A B : Finset V, 4*A.card ≤ 3*N →
      (∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A ∨ v ∈ B) → (A.card:ℝ) ≤ K*B.card
  · left
    have pos : 0 < Fintype.card V := by
      rw [Fintype.card_pos_iff]
      by_contra! em
      have : IsEmpty V := em
      rw [G.minDegree_of_subsingleton] at low
      omega
    have g := qualify G b hb low (a:=1) (c:=0) (R:=univ) (Y:=∅)
      (by simp) (by decide) (by rw [card_univ];omega) (by simp) (by simp)
    have ex : ∀ A ⊆ (univ : Finset V), ∀ B ⊆ (univ : Finset V),
        4*A.card ≤ 3*(univ : Finset V).card →
        (∀ u ∈ A, ∀ v ∈ (univ : Finset V), G.Adj u v → v ∈ A ∨ v ∈ B) →
        (A.card:ℝ) ≤ 4800*(1+Real.log (univ : Finset V).card)^2 * B.card := by
      intro A _ B _ sz guard
      rw [card_univ] at sz ⊢
      exact h A B sz (fun u hu v => guard u hu v (mem_univ _))
    refine ⟨g.1,?_,g.2,ex,prune G univ _ (by positivity) ex⟩
    intro u _
    have eq : (univ.filter (G.Adj u)) = G.neighborFinset u := by
      ext v
      simp
    rw [eq,card_neighborFinset_eq_degree]
    exact le_trans (by decide : 2 ≤ 3) (low.trans (G.minDegree_le_degree u))
  right
  obtain ⟨A,h⟩ := not_forall.mp h
  obtain ⟨B,h⟩ := not_forall.mp h
  obtain ⟨sz,h⟩ := Classical.not_imp.mp h
  obtain ⟨guard,small⟩ := Classical.not_imp.mp h
  obtain ⟨R,D,Y,sub,outR,outD,pR,gR,pD,gD⟩ :=
    two_regions G b hb low A B sz guard (lt_of_not_ge small)
  obtain ⟨W,wr,cw,mw⟩ := extraction G b hb R pR gR
  obtain ⟨Z,zd,cz,mz⟩ := extraction G b hb D pD gD
  obtain ⟨S,sy,bw,sw⟩ := private_part G b hb edges cw.2.2.1 cw.1 (Y:=Y) (by
    intro y hy
    obtain ⟨v,hv,adj⟩ := outR y hy
    exact ⟨v,fun a => hv (wr a),adj⟩)
  obtain ⟨T,ty,bz,tz⟩ := private_part G b hb edges cz.2.2.1 cz.1 (Y:=Y) (by
    intro y hy
    obtain ⟨v,hv,adj⟩ := outD y hy
    exact ⟨v,fun a => hv (zd a),adj⟩)
  have ts : T ⊆ Z \ W := by
    intro x hx
    obtain ⟨z,n⟩ := mem_sdiff.mp (ty hx)
    exact mem_sdiff.mpr ⟨z,fun w => n (sub (mem_inter.mpr ⟨wr w,zd z⟩))⟩
  refine ⟨W,Z,S,T,cw,cz,mw,mz,?_,ts,bw,bz,sw,tz,?_⟩
  · intro x hx
    obtain ⟨w,n⟩ := mem_sdiff.mp (sy hx)
    exact mem_sdiff.mpr ⟨w,fun z => n (sub (mem_inter.mpr ⟨wr w,zd z⟩))⟩
  intro x hx y hy adj
  exact (mem_sdiff.mp (ts hy)).2 ((sw x hx).2 y adj)

/-- The graph itself expands and admits pruning against small deletions. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a=3 ∨ G.degree b=3) →
    let b := fun W : Finset V => ∑ z ∈ W, (3 - (W.filter (G.Adj z)).card)
    let core := fun W : Finset V =>
      let K := 4800 * (1+Real.log W.card)^2
      0 < W.card ∧
      (∀ z ∈ W, 2 ≤ (W.filter (G.Adj z)).card) ∧
      100 * (1+Real.log W.card) * b W ≤ W.card ∧
      (∀ A ⊆ W, ∀ B ⊆ W, 4*A.card ≤ 3*W.card →
        (∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ B) → (A.card:ℝ) ≤ K*B.card) ∧
      (∀ P ⊆ W, 8*K*P.card ≤ W.card →
        ∃ E ⊆ W \ P, (W.card:ℝ) ≤ E.card+(2*K+1)*P.card ∧
          ∀ U ⊆ E, ∀ T ⊆ E, 2*U.card ≤ E.card →
            (∀ u ∈ U, ∀ v ∈ E, G.Adj u v → v ∈ U ∨ v ∈ T) →
            (U.card:ℝ) ≤ 2*K*T.card)
    core univ →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- Two induced expanding cores with large, mutually separated cubic subsets. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a=3 ∨ G.degree b=3) →
    let b := fun W : Finset V => ∑ z ∈ W, (3 - (W.filter (G.Adj z)).card)
    let core := fun W : Finset V =>
      let K := 4800 * (1+Real.log W.card)^2
      0 < W.card ∧
      (∀ z ∈ W, 2 ≤ (W.filter (G.Adj z)).card) ∧
      100 * (1+Real.log W.card) * b W ≤ W.card ∧
      (∀ A ⊆ W, ∀ B ⊆ W, 4*A.card ≤ 3*W.card →
        (∀ u ∈ A, ∀ v ∈ W, G.Adj u v → v ∈ A ∨ v ∈ B) → (A.card:ℝ) ≤ K*B.card) ∧
      (∀ P ⊆ W, 8*K*P.card ≤ W.card →
        ∃ E ⊆ W \ P, (W.card:ℝ) ≤ E.card+(2*K+1)*P.card ∧
          ∀ U ⊆ E, ∀ T ⊆ E, 2*U.card ≤ E.card →
            (∀ u ∈ U, ∀ v ∈ E, G.Adj u v → v ∈ U ∨ v ∈ T) →
            (U.card:ℝ) ≤ 2*K*T.card)
    (∃ W Z S T : Finset V, core W ∧ core Z ∧
      (∀ U ⊆ W, 0 < U.card → U.card < W.card → (U.card:ℝ) < 100*(1+Real.log U.card)*b U) ∧
      (∀ U ⊆ Z, 0 < U.card → U.card < Z.card → (U.card:ℝ) < 100*(1+Real.log U.card)*b U) ∧
      S ⊆ W \ Z ∧ T ⊆ Z \ W ∧ 299*W.card ≤ 600*S.card ∧ 299*Z.card ≤ 600*T.card ∧
      (∀ x ∈ S, G.degree x=3 ∧ ∀ y, G.Adj x y → y ∈ W) ∧
      (∀ x ∈ T, G.degree x=3 ∧ ∀ y, G.Adj x y → y ∈ Z) ∧
      ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H1_R1.H1 := by
  intro structureLemma expanding separated V G _ _ low cut edge
  rcases structureLemma V G low edge with whole|pair
  · exact expanding V G low cut edge whole
  exact separated V G low cut edge pair

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R2

