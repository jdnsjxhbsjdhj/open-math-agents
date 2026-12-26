import OMAStatements.S_arxiv_2609_06822
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Finsupp.Interval

/-!
# Conjecture A on the square of a linear series

Credit: @MattGaiser.
Nihan Tanısalı and Mieke Wessel (arXiv:2609.06822) introduced the question
and the method of bounding the weight of forms annihilating the square.
Related background includes the function field Freiman theorem of Couvreur
and Zémor (arXiv:2408.00183) and linear Kneser theory of Hou, Leung and Xiang.

Read from `SquareRR.small_square` for the application. The argument uses two
main estimates. The first, `mixed_by_sec`, is a product bound for two series
of different degrees. Restrict to a generic line in a plane model. Compare
the nonidentity embeddings of its coordinate field using independence over
the constants. The field has no proper intermediate fields, so a linear
Dyson transform gives the required estimate in every characteristic.

The second, `Setup.all_held`, gives a *common* divisor supporting every
annihilator of the square. Split a maximal support into fixed and moving
parts. A rank argument on a pencil doubles only the moving part in a bound
for all the supports. Isolate a minimal extra dependence in that part.
The mixed estimate applied to two spaces cut out by vanishing conditions
then forces the square to have dimension at least 3k−3.

The curve and genus hypotheses used in this argument are derived below.
The proofs of parameter exchange, separability and counting conjugates
adapt arguments from Mathlib's FunctionField, SeparablyGenerated, and
PrimitiveElement files.
-/

/-! ## Divisors, cancellation and dimensions of spaces of sections -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero
open scoped Classical
variable {ι : Type*}
def wt : (ι →₀ ℤ) →+ ℤ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id _)
def pt (p : ι) := Finsupp.single p (1:ℤ)
@[simp] lemma wt_single (i : ι) (n : ℤ) : wt (Finsupp.single i n) = n := by
  simp [wt]
@[simp] lemma wt_pt (i : ι) : wt (pt i) = 1 := wt_single i 1
@[simp] lemma pt_self (i : ι) : pt i i = 1 := Finsupp.single_eq_same
lemma pt_nonneg (i : ι) : 0 ≤ pt i := by
  intro j
  simp [pt,Finsupp.single_apply]; split <;> simp
lemma wt_nonneg {A : ι →₀ ℤ} (h : 0 ≤ A) : 0 ≤ wt A := by
  change 0 ≤ ∑ i ∈ A.support, A i
  exact Finset.sum_nonneg fun i _ => h i
lemma wt_mono : Monotone (wt (ι := ι)) := by
  intro A B h
  have := wt_nonneg (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at this
lemma exists_pt {A B : ι →₀ ℤ} (h : A < B) : ∃ p, A + pt p ≤ B := by
  obtain ⟨h₁,h₂⟩ := lt_iff_le_not_ge.mp h
  rw [Finsupp.le_def] at h₂
  push Not at h₂
  obtain ⟨p,hp⟩ := h₂
  refine ⟨p,fun i => ?_⟩
  by_cases hi : p = i
  · subst i; rw [Finsupp.add_apply, pt_self]; omega
  · simpa [pt,Finsupp.single_apply,hi] using h₁ i
lemma wt_strict : StrictMono (wt (ι := ι)) := by
  intro x y h
  obtain ⟨i,hi⟩ := exists_pt h
  have := wt_mono hi
  rw [map_add, wt_pt] at this
  omega

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
abbrev L (D : Divisor K F) := riemannRoch K F D

lemma memL {D : Divisor K F} {x : F} :
    x ∈ L D ↔ ∀ p, p.val x ≤ exp (D p) := by
  let W : Submodule K F :=
    { carrier := {x : F | ∀ p : Place K F, p.val x ≤ exp (D p)}
      zero_mem' := by intro p; simp
      add_mem' := fun {_ _} ha hb p => p.val.map_add_le (ha p) (hb p)
      smul_mem' := by
        intro c x hx p
        by_cases hc : c = 0
        · simp [hc]
        · rw [Algebra.smul_def,map_mul,p.property.2 c hc,one_mul]; exact hx p }
  exact ⟨fun h => show x ∈ W from (span_le.mpr (show (W : Set F) ⊆ W from Set.Subset.rfl)) h,
    fun h => subset_span h⟩

lemma L_mono : Monotone (L (K := K) (F := F)) := by
  intro D E h x hx
  exact memL.mpr fun p => (memL.mp hx p).trans (exp_le_exp.mpr (h p))

lemma L_mul (D E : Divisor K F) : L D * L E ≤ L (D+E) := by
  apply mul_le.mpr
  intro x hx y hy
  apply memL.mpr
  intro p
  rw [map_mul,Finsupp.add_apply,exp_add]
  exact mul_le_mul' (memL.mp hx p) (memL.mp hy p)

lemma L_inf (D E : Divisor K F) : L (D ⊓ E) = L D ⊓ L E := by
  refine le_antisymm (le_inf (L_mono inf_le_left) (L_mono inf_le_right)) ?_
  intro x hx
  apply memL.mpr
  intro p
  change p.val x ≤ exp (min (D p) (E p))
  rcases le_total (D p) (E p) with h|h
  · rw [min_eq_left h]; exact memL.mp hx.1 p
  · rw [min_eq_right h]; exact memL.mp hx.2 p

lemma exp_lt_step {a : ValueGroup} {n : ℤ} : a < exp n ↔ a ≤ exp (n-1) := by
  by_cases h : a = 0
  · simp [h]
  rw [← exp_log h,exp_lt_exp,exp_le_exp]
  omega

lemma L_drop {D : Divisor K F} {p : Place K F} {x : F} (h : x ∈ L D) :
    x ∈ L (D - pt p) ↔ p.val x < exp (D p) := by
  rw [exp_lt_step]
  constructor
  · intro hx; simpa using memL.mp hx p
  · intro hh
    refine memL.mpr fun q => ?_
    by_cases hq : p=q
    · subst q; simpa using hh
    · simpa [pt,Finsupp.single_apply,hq] using memL.mp h q

/-- Geometric properties of places used below. -/
structure Curve (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop where
  some : Nonempty (Place K F)
  prod : ∀ x : F, x ≠ 0 → ∃ D : Divisor K F, wt D = 0 ∧ ∀ p, p.val x = exp (D p)
  residue : ∀ (p : Place K F) (x : F), p.val x = 1 → ∃ c : K, p.val (x-algebraMap K F c) < 1

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (C : Curve K F)
include C
lemma wt_of_mem {D : Divisor K F} {x : F} (hx : x ∈ L D) (hn : x ≠ 0) : 0 ≤ wt D := by
  obtain ⟨A,ha,he⟩ := C.prod x hn
  have : A ≤ D := by
    intro p
    exact exp_le_exp.mp ((he p).symm.le.trans (memL.mp hx p))
  exact ha ▸ wt_mono this

lemma L_negative {D : Divisor K F} (h : wt D < 0) : L D = ⊥ := by
  by_contra hn
  obtain ⟨x,hx,hne⟩ := exists_mem_ne_zero_of_ne_bot hn
  exact h.not_ge (wt_of_mem C hx hne)

omit C in
lemma L_span_gen (residue : ∀ (p : Place K F) (x : F), p.val x = 1 → ∃ c : K, p.val (x-algebraMap K F c) < 1) {D : Divisor K F} (p : Place K F) (x : F) (hx : x ∈ L D)
    (hn : x ∉ L (D - pt p)) : L D = L (D - pt p) ⊔ K ∙ x := by
  have hle : L (D - pt p) ≤ L D := L_mono (sub_le_self _ (pt_nonneg _))
  refine le_antisymm ?_ (sup_le hle (span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  have hx0 : x ≠ 0 := by intro h; exact hn (h.symm ▸ Submodule.zero_mem _)
  have hxp := le_antisymm (memL.mp hx p) (le_of_not_gt (fun h => hn ((L_drop hx).mpr h)))
  intro y hy
  by_cases hr : y ∈ L (D - pt p)
  · exact (le_sup_left : L (D - pt p) ≤ L (D - pt p) ⊔ K ∙ x) hr
  have hyp := le_antisymm (memL.mp hy p) (le_of_not_gt (fun h => hr ((L_drop hy).mpr h)))
  have hdiv : p.val (y/x) = 1 := by
    rw [map_div₀, hyp, ←hxp, div_self (p.val.ne_zero_iff.mpr hx0)]
  obtain ⟨c,hc⟩ := residue p (y/x) hdiv
  have hsub : y - c • x ∈ L (D - pt p) := by
    rw [L_drop ((L D).sub_mem hy ((L D).smul_mem c hx))]
    rw [Algebra.smul_def, show y-algebraMap K F c*x = (y/x-algebraMap K F c)*x by
      rw [sub_mul,div_mul_cancel₀ _ hx0], map_mul,← hxp]
    exact (mul_lt_mul_of_pos_right hc (pos_of_ne_zero (p.val.ne_zero_iff.mpr hx0))).trans_eq
      (one_mul _)
  exact mem_sup.mpr ⟨_,hsub,_,mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩

lemma L_finite (D : Divisor K F) : Module.Finite K (L D) := by
  obtain ⟨p⟩ := C.some
  induction heq : (wt D+1).toNat generalizing D with
  | zero =>
    rw [L_negative C (show wt D < 0 by omega)]
    infer_instance
  | succ n ih =>
    have hh : (wt (D - pt p) + 1).toNat = n := by rw [map_sub,wt_pt]; omega
    have := ih _ hh
    by_cases h : L D ≤ L (D - pt p)
    · exact Module.Finite.of_injective (inclusion h) (inclusion_injective h)
    · change ¬ ∀ ⦃x⦄, x ∈ L D → x ∈ L (D - pt p) at h
      push Not at h
      obtain ⟨x,hx,hn⟩ := h
      rw [L_span_gen C.residue p x hx hn]
      infer_instance

lemma L_step (D : Divisor K F) (p : Place K F) :
    finrank K (L D) = finrank K (L (D - pt p)) +
      if L D ≤ L (D - pt p) then 0 else 1 := by
  split
  next h =>
    rw [le_antisymm h (L_mono (sub_le_self _ (pt_nonneg _))),add_zero]
  next h =>
    change ¬ ∀ ⦃x⦄, x ∈ L D → x ∈ L (D - pt p) at h
    push Not at h
    obtain ⟨x,hx,hn⟩ := h
    have hx0 : x ≠ 0 := by intro h; exact hn (h.symm ▸ Submodule.zero_mem _)
    have := L_finite C (D - pt p)
    have hdim := finrank_sup_add_finrank_inf_eq (L (D - pt p)) (K ∙ x)
    rw [← L_span_gen C.residue p x hx hn,finrank_span_singleton hx0] at hdim
    have := L_finite C D
    have hh := finrank_lt_finrank_of_lt
      (show L (D - pt p) < L D from lt_of_le_not_ge (L_mono (sub_le_self _ (pt_nonneg _)))
        (fun h => hn (h hx)))
    omega
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
def df (D : Divisor K F) : ℤ := wt D + 1 - finrank K (L D)
variable (C : Curve K F)
include C

lemma df_mono : Monotone (df (K := K) (F := F)) := by
  intro A B h
  induction he : (wt B - wt A).toNat using Nat.strong_induction_on generalizing B with
  | h n ih =>
    rcases h.eq_or_lt with h|h
    · rw [h]
    obtain ⟨p,hp⟩ := exists_pt h
    have h' := le_sub_iff_add_le.mpr hp
    have := wt_mono h'
    rw [map_sub,wt_pt] at this
    have hr := ih _ (show (wt (B - pt p) - wt A).toNat < n by rw [map_sub,wt_pt]; omega)
      h' rfl
    refine hr.trans ?_
    have hstep := L_step C B p
    unfold df
    rw [map_sub,wt_pt]
    split at hstep <;> omega

lemma df_zero : df (0 : Divisor K F) = 0 := by
  obtain ⟨p⟩ := C.some
  have hn : (1:F) ∈ L (0 : Divisor K F) := memL.mpr fun q => by simp
  have hb : L (0 - pt p) = ⊥ := L_negative C (by simp)
  have hh : ¬ L (0 : Divisor K F) ≤ L (0 - pt p) := by
    rw [hb]
    intro h
    exact one_ne_zero (show (1:F) = 0 from h hn)
  unfold df
  rw [L_step C 0 p,if_neg hh,hb]
  simp

lemma df_cmp {A B : Divisor K F} (h : L (B-A) ≠ ⊥) : df A ≤ df B := by
  obtain ⟨x,hx,hne⟩ := exists_mem_ne_zero_of_ne_bot h
  obtain ⟨P,hP,hp⟩ := C.prod x hne
  have hle : A+P ≤ B := by
    rw [add_comm,← le_sub_iff_add_le]
    intro p
    exact exp_le_exp.mp ((hp p).symm.le.trans (memL.mp hx p))
  suffices df A ≤ df (A+P) from this.trans (df_mono C hle)
  let e := LinearEquiv.ofBijective (LinearMap.mulLeft K x⁻¹)
    ⟨fun _ _ h => mul_left_cancel₀ (inv_ne_zero hne) h,
      fun z => ⟨x*z,inv_mul_cancel_left₀ hne z⟩⟩
  have hsub : (L (A+P)).map e.toLinearMap ≤ L A := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
    apply memL.mpr
    intro q
    change q.val (x⁻¹*z) ≤ _
    have hq := memL.mp hz q
    rw [Finsupp.add_apply,exp_add,← hp,mul_comm] at hq
    rw [map_mul,map_inv₀,inv_mul_le_iff₀ (pos_of_ne_zero (q.val.ne_zero_iff.mpr hne))]
    exact hq
  have := L_finite C A
  have hh := finrank_mono hsub
  rw [e.finrank_map_eq] at hh
  unfold df
  rw [map_add,hP]
  omega

omit C in
lemma L_nonzero_of_df {D : Divisor K F} (h : df D ≤ wt D) : L D ≠ ⊥ := by
  intro he
  unfold df at h
  rw [he] at h
  simp at h

/-- A bounded defect on any sequence of increasing degrees suffices globally. -/
lemma df_bound {b : ℤ} (hb : ∀ n : ℤ, ∃ D : Divisor K F, n ≤ wt D ∧ df D ≤ b)
    (A : Divisor K F) : df A ≤ b := by
  obtain ⟨D,hd,he⟩ := hb (b + wt (A ⊔ 0))
  have hs : df (D-(A ⊔ 0)) ≤ b :=
    (df_mono C (sub_le_self D le_sup_right)).trans he
  have hn : L (D-(A ⊔ 0)) ≠ ⊥ := L_nonzero_of_df (by rw [map_sub]; omega)
  exact (df_cmp C (ne_bot_of_le_ne_bot hn (L_mono (sub_le_sub_left le_sup_left D)))).trans he

structure Gen (K F : Type*) [Field K] [Field F] [Algebra K F] (g : ℕ) : Prop
    extends Curve K F where
  bound : ∀ D : Divisor K F, df D ≤ g
  hits : ∃ D : Divisor K F, df D = g

lemma gen_exists {b : ℤ} (hb : ∀ n : ℤ, ∃ D : Divisor K F, n ≤ wt D ∧ df D ≤ b) :
    ∃ g : ℕ, (g : ℤ) ≤ b ∧ Gen K F g := by
  let P (n : ℕ) := ∃ D : Divisor K F, df D = n
  have h0 : P 0 := ⟨0,by simpa using df_zero C⟩
  let g := Nat.findGreatest P b.toNat
  have hg : P g := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨D,hd⟩ := hg
  refine ⟨g,hd ▸ df_bound C hb D,C,?_,D,hd⟩
  intro A
  have hA := df_bound C hb A
  by_cases h : 0 ≤ df A
  · have hP : P (df A).toNat := ⟨A,by omega⟩
    have : (df A).toNat ≤ g := Nat.le_findGreatest (by omega) hP
    omega
  · omega

end SquareRR
end

/-! ## Gap counting and the large degree dimension formula -/

namespace SquareRR
open Finset

/-- If nongaps for an arbitrary divisor are stable by addition of the pole
semigroup, the number preceding a later gap satisfies Clifford's bound. -/
lemma gap_count (A H : Finset ℕ) (hcard : A.card = H.card)
    (hadd : ∀ i j : ℕ, i ∉ A → j ∉ H → i+j ∉ A) (n : ℕ) :
    let a := ((range (n+1)) \ A).card
    a + H.card = n+1 ∨ 2*a ≤ n+2 := by
  classical
  let U := range (n+1) \ A
  let V := A \ range (n+1)
  have hbal : U.card + H.card = n+1 + V.card := by
    have h₁ := card_sdiff_add_card_inter (range (n+1)) A
    have h₂ := card_sdiff_add_card_inter A (range (n+1))
    rw [inter_comm] at h₂
    rw [card_range] at h₁
    unfold U V
    omega
  change U.card + H.card = n+1 ∨ 2*U.card ≤ n+2
  by_cases hv : V.Nonempty
  · right
    by_cases hu : U.Nonempty
    · have sep : ∀ i ∈ U, ∀ j ∈ V, i < j ∧ j-i ∈ H := by
        intro i hi j hj
        obtain ⟨hi,ha⟩ := mem_sdiff.mp hi
        obtain ⟨hb,hj⟩ := mem_sdiff.mp hj
        rw [mem_range] at hi hj
        exact ⟨by omega, by
          by_contra hh
          exact hadd i (j-i) ha hh (by rwa [Nat.add_sub_of_le (by omega)])⟩
      let x := U.min' hu
      let y := V.min' hv
      have hx : x ∈ U := min'_mem _ _
      have hy : y ∈ V := min'_mem _ _
      let L := U.image (fun i => y-i)
      let R := (V.erase y).image (fun j => j-x)
      have hL : L.card = U.card := by
        apply card_image_of_injOn
        intro i hi j hj he
        have := (sep i hi y hy).1
        have := (sep j hj y hy).1
        dsimp at he
        omega
      have hR : R.card = V.card - 1 := by
        unfold R
        rw [card_image_of_injOn, card_erase_of_mem hy]
        intro i hi j hj he
        have := (sep x hx i (mem_of_mem_erase hi)).1
        have := (sep x hx j (mem_of_mem_erase hj)).1
        dsimp at he
        omega
      have hd : Disjoint L R := by
        rw [disjoint_left]
        intro k hk hk'
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        obtain ⟨j,hj,h⟩ := mem_image.mp hk'
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        have h₁ : x ≤ i := min'_le _ _ hi
        have h₂ : y ≤ j := min'_le _ _ hj
        have := (sep i hi y hy).1
        omega
      have hsub : L ∪ R ⊆ H := by
        intro k hk
        rcases mem_union.mp hk with h|h
        · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
          exact (sep i hi y hy).2
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
          exact (sep x hx j (mem_of_mem_erase hj)).2
      have hh := card_le_card hsub
      rw [card_union_of_disjoint hd,hL,hR] at hh
      omega
    · rw [not_nonempty_iff_eq_empty.mp hu,card_empty]
      omega
  · left
    rw [not_nonempty_iff_eq_empty.mp hv,card_empty] at hbal
    omega

end SquareRR

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero Finset
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}

lemma Gen.eventual (h : Gen K F g) :
    ∃ n : ℕ, ∀ D : Divisor K F, (n:ℤ) ≤ wt D → df D = g := by
  obtain ⟨A,hA⟩ := h.hits
  refine ⟨(g + wt A).toNat, fun D hD => le_antisymm (h.bound D) ?_⟩
  rw [← hA]
  apply df_cmp h.toCurve
  apply L_nonzero_of_df
  have := h.bound (D-A)
  rw [map_sub]
  omega

lemma Gen.hasGenus (h : Gen K F g) : HasGenus K F g := by
  obtain ⟨n,hn⟩ := h.eventual
  refine ⟨h.some, fun p => ⟨n, fun m hm => ⟨L_finite h.toCurve _,?_⟩⟩⟩
  have hh := hn (Finsupp.single p (m:ℤ)) (by simpa)
  unfold df L at hh
  rw [wt_single] at hh
  omega

def tw (p : Place K F) (D : Divisor K F) (n : ℤ) :=
  D + Finsupp.single p (n-wt D)
@[simp] lemma wt_tw (p : Place K F) (D : Divisor K F) (n : ℤ) :
    wt (tw p D n) = n := by simp [tw]
lemma tw_drop (p : Place K F) (D : Divisor K F) (n : ℤ) :
    tw p D n - pt p = tw p D (n-1) := by
  unfold tw pt
  rw [add_sub_assoc,← Finsupp.single_sub]
  congr 2
  omega

def gap (p : Place K F) (D : Divisor K F) (n : ℕ) : Prop :=
  L (tw p D n) ≤ L (tw p D n - pt p)
lemma nongap {p : Place K F} {D : Divisor K F} {n : ℕ} :
    ¬ gap p D n ↔ ∃ x ∈ L (tw p D n), p.val x = exp (tw p D n p) := by
  unfold gap
  constructor
  · intro h
    by_contra! hn
    apply h
    intro x hx
    exact (L_drop hx).mpr (lt_of_le_of_ne (memL.mp hx p) (hn x hx))
  · rintro ⟨x,hx,he⟩ h
    exact (ne_of_lt ((L_drop hx).mp (h hx))) he

lemma add_nongap {p : Place K F} {D : Divisor K F} {n m : ℕ}
    (hn : ¬ gap p D n) (hm : ¬ gap p 0 m) : ¬ gap p D (n+m) := by
  obtain ⟨x,hx,he⟩ := nongap.mp hn
  obtain ⟨y,hy,hf⟩ := nongap.mp hm
  rw [nongap]
  have eq : tw p D ↑(n+m) = tw p D n + tw p 0 m := by
    simp only [tw,Nat.cast_add,map_zero,zero_add,sub_zero,add_assoc,← Finsupp.single_add]
    rw [add_sub_right_comm]
  rw [eq]
  refine ⟨x*y,L_mul _ _ (mul_mem_mul hx hy),?_⟩
  rw [map_mul,he,hf,Finsupp.add_apply,exp_add]

lemma tw_dim (C : Curve K F) (p : Place K F) (D : Divisor K F) (n : ℕ) :
    finrank K (L (tw p D (n-1 : ℤ))) = ((range n).filter fun j => ¬ gap p D j).card := by
  induction n with
  | zero =>
    rw [L_negative C (by simp)]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_sub_cancel_right,L_step C _ p,tw_drop,ih,range_add_one]
    rw [filter_insert]
    by_cases hg : gap p D n
    · have hl := hg
      unfold gap at hl
      rw [tw_drop] at hl
      simp [hg,hl]
    · have hl := hg
      unfold gap at hl
      rw [tw_drop] at hl
      simp [hg,hl]

lemma Gen.gap_set (h : Gen K F g) (p : Place K F) (D : Divisor K F) :
    ∃ A : Finset ℕ, A.card = g ∧ ∀ j, j ∈ A ↔ gap p D j := by
  obtain ⟨n,hn⟩ := h.eventual
  let A := (range (n+1)).filter (gap p D)
  have hh := hn (tw p D n) (by simp)
  unfold df at hh
  rw [wt_tw] at hh
  have hd := tw_dim h.toCurve p D (n+1)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hd
  have hc := card_filter_add_card_filter_not (s := range (n+1)) (gap p D)
  rw [card_range] at hc
  refine ⟨A,by unfold A; omega, fun j => ?_⟩
  rw [show A = (range (n+1)).filter (gap p D) from rfl,mem_filter]
  refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
  rw [mem_range]
  by_contra! hj'
  have h₁ := hn (tw p D j) (by rw [wt_tw];omega)
  have h₂ := hn (tw p D j - pt p) (by rw [map_sub,wt_tw,wt_pt];omega)
  unfold df at h₁ h₂
  unfold gap at hj
  rw [wt_tw, L_step h.toCurve _ p, if_pos hj] at h₁
  rw [map_sub, wt_tw,wt_pt] at h₂
  omega

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero Finset
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}

lemma Gen.cliff (h : Gen K F g) (D : Divisor K F) (hD : 0 ≤ wt D) :
    df D = g ∨ 2 * (finrank K (L D) : ℤ) ≤ wt D + 2 := by
  obtain ⟨p⟩ := h.some
  obtain ⟨A,ha,he⟩ := h.gap_set p D
  obtain ⟨H,hh,hf⟩ := h.gap_set p 0
  let n := (wt D).toNat
  have hw : (n:ℤ) = wt D := by simp [n,hD]
  have hg := gap_count A H (ha.trans hh.symm) (fun i j => by
    rw [he,hf,he]; exact add_nongap) n
  have hd := tw_dim h.toCurve p D (n+1)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,hw] at hd
  have ht : tw p D (wt D) = D := by simp [tw]
  rw [ht] at hd
  have hd' : finrank K (L D) = ((range (n+1)) \ A).card := by
    rw [hd]
    congr 1
    ext i
    simp [he]
  dsimp only at hg
  rw [← hd',hh] at hg
  unfold df
  omega

lemma Gen.rr (h : Gen K F g) (D : Divisor K F) (hD : 2*(g:ℤ) ≤ wt D) :
    df D = g := by
  rcases h.cliff D (by omega) with hh|hh
  · exact hh
  have := h.bound D
  unfold df at *
  omega

end SquareRR
end

/-! ## Vanishing orders in products and complete multiplication -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
abbrev Space (K F : Type*) [Field K] [Field F] [Algebra K F] := Submodule K F
def dim (V : Space K F) : ℤ := finrank K V
abbrev cut (V : Space K F) (D : Divisor K F) := V ⊓ L D
def res (V : Space K F) (D E : Divisor K F) := dim V - dim (cut V (D-E))
lemma dim_mono {U V : Space K F} [Module.Finite K V] (h : U ≤ V) :
    dim U ≤ dim V := Int.ofNat_le.mpr (finrank_mono h)
lemma dim_strict {U V : Space K F} [Module.Finite K V] (h : U < V) :
    dim U < dim V := Int.ofNat_lt.mpr (finrank_lt_finrank_of_lt h)
lemma dim_add (U V : Space K F) [Module.Finite K U] [Module.Finite K V] :
    dim (U ⊔ V) + dim (U ⊓ V) = dim U + dim V := by
  unfold dim
  exact_mod_cast finrank_sup_add_finrank_inf_eq U V

variable (C : Curve K F)
include C

lemma cut_fin (V : Space K F) (D : Divisor K F) : Module.Finite K (cut V D) := by
  have := L_finite C D
  have h : cut V D ≤ L D := inf_le_right
  exact Module.Finite.of_injective (inclusion h) (inclusion_injective h)

lemma dim_cut_mono (V : Space K F) {D E : Divisor K F} (h : D ≤ E) :
    dim (cut V D) ≤ dim (cut V E) := by
  have := cut_fin C V E
  exact dim_mono (inf_le_inf_left _ (L_mono h))

lemma dim_cut_diff (V : Space K F) {D E : Divisor K F} (h : D ≤ E) :
    dim (cut V E) - dim (cut V D) ≤ wt E - wt D := by
  have := L_finite C D
  have := L_finite C E
  have := cut_fin C V E
  have hf := dim_add (cut V E) (L D)
  have hs := dim_mono (show cut V E ⊔ L D ≤ L E from sup_le inf_le_right (L_mono h))
  have he : cut V E ⊓ L D = cut V D := by
    rw [cut, inf_assoc,inf_eq_right.mpr (L_mono h)]
  rw [he] at hf
  have hh := df_mono C h
  unfold df at hh
  unfold dim at *
  omega

lemma cut_witness {V : Space K F} {D : Divisor K F} {p : Place K F}
    (h : dim (cut V (D - pt p)) < dim (cut V D)) :
    ∃ x ∈ V, x ∈ L D ∧ p.val x = exp (D p) := by
  have := cut_fin C V (D-pt p)
  by_contra! hn
  apply h.not_ge
  apply dim_mono
  intro x hx
  exact ⟨hx.1,(L_drop hx.2).mpr (lt_of_le_of_ne (memL.mp hx.2 p) (hn x hx.1 hx.2))⟩

/-- A lower bound on the number of independent evaluations follows
by looking at complementary orders of vanishing. -/
lemma cut_pair {U V Q : Space K F} {D E Z : Divisor K F} (hz : 0 ≤ Z)
    (hu : U ≤ L D) (hv : V ≤ L E) (hm : U*V ≤ Q)
    (hq : L (D+E-Z) ≤ Q)
    (hmin : ∀ p, pt p ≤ Z → ¬ L (D+E-Z+pt p) ≤ Q) :
    res U D Z + res V E Z ≤ wt Z := by
  have aux (X : Divisor K F) (hX : 0 ≤ X) (hx : X ≤ Z) :
      dim U - dim (cut U (D-X)) + dim (cut V (E-Z+X)) - dim (cut V (E-Z)) ≤ wt X := by
    induction he : (wt X).toNat using Nat.strong_induction_on generalizing X with
    | h n ih =>
      rcases hX.eq_or_lt with hh|hh
      · subst X
        simp [cut, inf_eq_left.mpr hu]
      obtain ⟨p,hp⟩ := exists_pt hh
      rw [zero_add] at hp
      have hh' := sub_nonneg.mpr hp
      have hw := wt_nonneg hh'
      rw [map_sub,wt_pt] at hw
      have hi := ih _ (show (wt (X-pt p)).toNat < n by rw [map_sub,wt_pt]; omega)
        (X-pt p) hh' ((sub_le_self X (pt_nonneg p)).trans hx) rfl
      have e1 : D-(X-pt p) = D-X+pt p := by abel
      have e2 : E-Z+(X-pt p) = E-Z+X-pt p := by abel
      rw [e1,e2,map_sub,wt_pt] at hi
      have h₁ := dim_cut_diff C U (le_add_of_nonneg_right (a := D-X) (pt_nonneg p))
      have h₂ := dim_cut_diff C V (sub_le_self (E-Z+X) (pt_nonneg p))
      rw [map_add,wt_pt] at h₁
      rw [map_sub,wt_pt] at h₂
      by_contra! hbad
      obtain ⟨x,hu',hu'',hpx⟩ := cut_witness C (V := U) (D := D-X+pt p) (p := p)
        (by rw [add_sub_cancel_right]; omega)
      obtain ⟨y,hv',hv'',hpy⟩ := cut_witness C (V := V) (D := E-Z+X) (p := p) (by omega)
      have eq : D-X+pt p+(E-Z+X) = D+E-Z+pt p := by abel
      have hxy := L_mul _ _ (mul_mem_mul hu'' hv'')
      rw [eq] at hxy
      have hn : x*y ∉ L (D+E-Z+pt p-pt p) := by
        rw [L_drop hxy, map_mul,hpx,hpy,← exp_add,← Finsupp.add_apply, eq]
        exact lt_irrefl _
      apply hmin p (hp.trans hx)
      rw [L_span_gen C.residue p _ hxy hn,add_sub_cancel_right]
      exact sup_le hq (span_le.mpr (Set.singleton_subset_iff.mpr (hm (mul_mem_mul hu' hv'))))
  have h := aux Z hz le_rfl
  rw [sub_add_cancel,show cut V E = V from inf_eq_left.mpr hv] at h
  unfold res
  omega

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}

/-- Base point free, including the choice of ambient divisor. -/
structure Series (U : Space K F) (D : Divisor K F) : Prop where
  sub : U ≤ L D
  hit : ∀ p, ∃ x ∈ U, p.val x = exp (D p)

lemma minwt {P : Divisor K F → Prop} (h : ∃ D, 0 ≤ D ∧ P D) :
    ∃ D, 0 ≤ D ∧ P D ∧ ∀ A, 0 ≤ A → P A → wt D ≤ wt A := by
  have hn : ∃ n : ℕ, ∃ D, 0 ≤ D ∧ P D ∧ wt D = n := by
    obtain ⟨D,hd,hp⟩ := h
    exact ⟨_,D,hd,hp,(Int.toNat_of_nonneg (wt_nonneg hd)).symm⟩
  obtain ⟨D,hd,hp,he⟩ := Nat.find_spec hn
  refine ⟨D,hd,hp,fun A ha hq => ?_⟩
  have hh := Nat.find_min' hn (m := (wt A).toNat)
    ⟨A,ha,hq,(Int.toNat_of_nonneg (wt_nonneg ha)).symm⟩
  have ha0 := wt_nonneg ha
  omega

lemma min_supp {Z E : Divisor K F} {Q : Space K F}
    (h : 0 ≤ Z) (hq : L (E-Z) ≤ Q) :
    ∃ A, 0 ≤ A ∧ A ≤ Z ∧ L (E-A) ≤ Q ∧ ∀ p, pt p ≤ A → ¬ L (E-A+pt p) ≤ Q := by
  obtain ⟨A,ha,⟨hh,hl⟩,hm⟩ := minwt (P := fun A => A ≤ Z ∧ L (E-A) ≤ Q)
    ⟨Z,h,le_rfl,hq⟩
  refine ⟨A,ha,hh,hl,fun p hp hsub => ?_⟩
  have ht := hm _ (sub_nonneg.mpr hp) ⟨(sub_le_self _ (pt_nonneg _)).trans hh,
    by rwa [sub_sub_eq_add_sub,add_sub_right_comm]⟩
  rw [map_sub,wt_pt] at ht
  omega

lemma Series.zero_div {U : Space K F} {E : Divisor K F} (H : Series U E)
    (C : Curve K F) (D : Divisor K F) :
    ∃ Z, 0 ≤ Z ∧ wt Z = wt E ∧ L (D+E-Z) ≤ L D * U := by
  obtain ⟨p⟩ := C.some
  obtain ⟨x,hx,he⟩ := H.hit p
  have hn : x ≠ 0 := p.val.ne_zero_iff.mp (by rw [he]; exact exp_ne_zero)
  obtain ⟨P,hp,hr⟩ := C.prod x hn
  have hle : P ≤ E := fun q => exp_le_exp.mp ((hr q).symm.le.trans (memL.mp (H.sub hx) q))
  refine ⟨E-P,sub_nonneg.mpr hle,by rw [map_sub,hp,sub_zero],?_⟩
  intro y hy
  have hh : y/x ∈ L D := by
    refine memL.mpr fun q => ?_
    have ht := memL.mp hy q
    rw [show D+E-(E-P) = D+P by abel,Finsupp.add_apply,exp_add,← hr q] at ht
    rw [map_div₀,div_le_iff₀ (pos_of_ne_zero (q.val.ne_zero_iff.mpr hn))]
    exact ht
  simpa [hn] using mul_mem_mul hh hx

lemma Gen.dimL (h : Gen K F g) (D : Divisor K F) (hd : 2*(g:ℤ) ≤ wt D) :
    dim (L D) = wt D + 1 - g := by
  have := h.rr D hd
  unfold df at this
  unfold dim
  omega

lemma Gen.small (h : Gen K F g) (D : Divisor K F) (hd : 0 ≤ wt D)
    (hl : wt D ≤ 2*(g:ℤ)) : 2 * dim (L D) ≤ wt D + 2 := by
  rcases h.cliff D hd with hh|hh
  · unfold df at hh
    unfold dim
    omega
  · exact hh

lemma res_L {D Z : Divisor K F} (hz : 0 ≤ Z) :
    res (L D) D Z = dim (L D) - dim (L (D-Z)) := by
  rw [res, cut, inf_eq_right.mpr (L_mono (sub_le_self _ hz))]

lemma Gen.full (h : Gen K F g) {V : Space K F} {D E : Divisor K F}
    (hs : Series V E) (hd : 2*(g:ℤ)+2 ≤ wt D) (hle : wt E ≤ wt D)
    (hv : g+3 ≤ dim V) : L D * V = L (D+E) := by
  obtain ⟨Z,hz,hw,hZ⟩ := hs.zero_div h.toCurve D
  obtain ⟨A,ha,haz,hq,hm⟩ := min_supp hz hZ
  have hca := cut_pair h.toCurve ha le_rfl hs.sub le_rfl hq hm
  rw [res_L ha, h.dimL D (by omega)] at hca
  have hwe := (wt_mono haz).trans hw.le
  have hwa := wt_nonneg ha
  have hwd : wt (D-A) = wt D - wt A := map_sub _ _ _
  have hwe' : wt (E-A) = wt E - wt A := map_sub _ _ _
  have hfin := L_finite h.toCurve (E-A)
  have hr := dim_mono (show cut V (E-A) ≤ L (E-A) from inf_le_right)
  have he : A = 0 := by
    by_cases hbig : 2*(g:ℤ) ≤ wt (D-A)
    · rw [h.dimL _ hbig,res] at hca
      by_contra hn
      obtain ⟨p,hp⟩ := exists_pt (lt_of_le_of_ne ha (Ne.symm hn))
      rw [zero_add] at hp
      obtain ⟨x,hx,hpx⟩ := hs.hit p
      have := L_finite h.toCurve E
      have := Module.Finite.of_injective (inclusion hs.sub) (inclusion_injective hs.sub)
      have ht : cut V (E-A) < V := by
        apply lt_of_le_not_ge inf_le_left
        intro hh
        have hx' := L_mono (sub_le_sub_left hp E) (hh hx).2
        exact (ne_of_lt ((L_drop (hs.sub hx)).mp hx')) hpx
      have := dim_strict ht
      omega
    · have h₁ := h.small (D-A) (by omega) (by omega)
      have h₂ := h.small (E-A) (by omega) (by omega)
      unfold res at hca
      omega
  rw [he,sub_zero] at hq
  exact le_antisymm ((mul_le.mpr (fun _ x _ y => mul_mem_mul x (hs.sub y))).trans (L_mul _ _)) hq

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}

lemma Series.le {V : Space K F} {D E : Divisor K F} (h : Series V D)
    (he : V ≤ L E) : D ≤ E := by
  intro p
  obtain ⟨x,hx,heq⟩ := h.hit p
  exact exp_le_exp.mp (heq.symm.le.trans (memL.mp (he hx) p))

lemma Series.fin {V : Space K F} {D : Divisor K F} (h : Series V D) (C : Curve K F) :
    Module.Finite K V := by
  have := L_finite C D
  exact Module.Finite.of_injective (inclusion h.sub) (inclusion_injective h.sub)

lemma Series.pos {V : Space K F} {D : Divisor K F} (h : Series V D) (C : Curve K F) :
    0 ≤ wt D := by
  obtain ⟨p⟩ := C.some
  obtain ⟨x,hx,he⟩ := h.hit p
  exact wt_of_mem C (h.sub hx) (p.val.ne_zero_iff.mp (by rw [he]; exact exp_ne_zero))

lemma series_of_sub (C : Curve K F) {V : Space K F} {D : Divisor K F}
    (hn : V ≠ ⊥) (h : V ≤ L D) : ∃ E, Series V E := by
  obtain ⟨x,hx,hne⟩ := exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨P,hp,he⟩ := C.prod x hne
  have hh : ∀ A, V ≤ L A → P ≤ A :=
    fun _ ha p => exp_le_exp.mp ((he p).symm.le.trans (memL.mp (ha hx) p))
  obtain ⟨E,_,hs,hm⟩ := minwt (P := fun Z => V ≤ L (Z+P))
    ⟨D-P,sub_nonneg.mpr (hh _ h),by simpa⟩
  refine ⟨E+P,hs,fun p => ?_⟩
  by_contra! hbad
  have hv : V ≤ L (E - pt p + P) := by
    rw [sub_add_eq_add_sub]
    intro z hz
    exact (L_drop (hs hz)).mpr (lt_of_le_of_ne (memL.mp (hs hz) p) (hbad z hz))
  have h₁ := hh _ hv
  have h₂ := hm (E-pt p) (by simpa using h₁) hv
  rw [map_sub,wt_pt] at h₂
  omega

lemma Gen.series_L (h : Gen K F g) {D : Divisor K F} (hd : 2*(g:ℤ)+1 ≤ wt D) :
    Series (L D) D := by
  refine ⟨le_rfl, fun p => ?_⟩
  have h₁ := h.dimL D (by omega)
  have h₂ := h.dimL (D-pt p) (by rw [map_sub,wt_pt]; omega)
  rw [map_sub,wt_pt] at h₂
  have := L_finite h.toCurve (D-pt p)
  by_contra! hbad
  have ht := dim_mono (show L D ≤ L (D-pt p) from fun x hx =>
    (L_drop hx).mpr (lt_of_le_of_ne (memL.mp hx p) (hbad x hx)))
  omega

lemma Gen.full_L (h : Gen K F g) {D E : Divisor K F}
    (hd : 2*(g:ℤ)+2 ≤ wt D) (he : 2*(g:ℤ)+2 ≤ wt E) : L D * L E = L (D+E) := by
  rcases le_total (wt E) (wt D) with hl|hl
  · exact h.full (h.series_L (by omega)) hd hl (by rw [h.dimL E (by omega)]; omega)
  · rw [mul_comm,add_comm]
    exact h.full (h.series_L (by omega)) he hl (by rw [h.dimL D (by omega)]; omega)
end SquareRR
end

/-! ## Annihilators and support of an individual form -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def pairing (U V : Space K F) (f : Dual K F) : U →ₗ[K] Dual K V where
  toFun x := (f.comp (LinearMap.mulLeft K x.val)).comp V.subtype
  map_add' x y := by ext z; simp [add_mul]
  map_smul' c x := by ext z; simp
@[simp] lemma pairing_apply (U V : Space K F) (f : Dual K F) (x : U) (y : V) :
    pairing U V f x y = f (x.val * y.val) := rfl

def rad (U V : Space K F) (f : Dual K F) : Space K F :=
  (LinearMap.ker (pairing U V f)).map U.subtype
lemma mem_rad {U V : Space K F} {f : Dual K F} {x : F} :
    x ∈ rad U V f ↔ x ∈ U ∧ ∀ y ∈ V, f (x*y) = 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨a.property, fun y hy => ?_⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp ha) ⟨y,hy⟩
  · rintro ⟨hx,h⟩
    refine ⟨⟨x,hx⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext y
    exact h _ y.property

lemma rad_le (U V : Space K F) (f : Dual K F) : rad U V f ≤ U :=
  fun _ h => (mem_rad.mp h).1
lemma rad_mul (U V : Space K F) (f : Dual K F) :
    rad U V f * V ≤ LinearMap.ker f := mul_le.mpr fun _ h => (mem_rad.mp h).2

lemma dim_rad (U V : Space K F) [Module.Finite K U] (f : Dual K F) :
    (finrank K (LinearMap.range (pairing U V f)) : ℤ) + dim (rad U V f) = dim U := by
  unfold dim rad
  rw [finrank_map_subtype_eq]
  exact_mod_cast LinearMap.finrank_range_add_finrank_ker (pairing U V f)

lemma rad_iso {U S : Space K F} [Module.Finite K S] [Module.Finite K U]
    {f : Dual K F} (hs : S ≤ U) (hq : S*S ≤ LinearMap.ker f) :
    2*dim S ≤ dim U + dim (rad U U f) := by
  let T := S.comap U.subtype
  have he : T.map U.subtype = S := by rw [map_comap_subtype, inf_eq_right.mpr hs]
  have ht : finrank K T = finrank K S := by rw [←finrank_map_subtype_eq U T,he]
  have hl : LinearMap.range (pairing S U f) ≤ T.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (mem_dualAnnihilator _).mpr fun y hy => hq (mul_mem_mul x.property (show y.val ∈ S from hy))
  have h₁ := finrank_mono hl
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  have h₃ := dim_rad S U f
  have : Module.Finite K (rad U U f) :=
    Module.Finite.of_injective (inclusion (rad_le _ _ _)) (inclusion_injective _)
  have h₄ := dim_mono (show rad S U f ≤ rad U U f from fun _ h =>
    mem_rad.mpr ⟨hs (mem_rad.mp h).1,(mem_rad.mp h).2⟩)
  unfold dim at *
  omega
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D R E : Divisor K F} {S : Space K F} {f : Dual K F}

structure Setup (S : Space K F) (D : Divisor K F) (g : ℕ) : Prop where
  gen : Gen K F g
  series : Series S D
  high : 2*(g:ℤ)+2 ≤ wt D
  deg : wt D ≤ 2*dim S-4
  small : dim (S*S)+4 ≤ 3*dim S

def held (D R : Divisor K F) (f : Dual K F) := L (D+D-R) ≤ LinearMap.ker f

structure Support (D R : Divisor K F) (f : Dual K F) (g : ℕ) : Prop where
  pos : 0 ≤ R
  high : 2*(g:ℤ)+2 ≤ wt (D-R)
  hold : held D R f
  kernel : rad (L D) (L D) f = L (D-R)

lemma held_rad (h : held D E f) (he : 0 ≤ E) :
    L (D-E) ≤ rad (L D) (L D) f := by
  intro x hx
  refine mem_rad.mpr ⟨L_mono (sub_le_self _ he) hx,fun y hy => ?_⟩
  apply h
  rw [← sub_add_eq_add_sub]
  exact L_mul _ _ (mul_mem_mul hx hy)

lemma Support.minimal (h : Support D R f g) (G : Gen K F g) (he : 0 ≤ E)
    (hh : 2*(g:ℤ)+1 ≤ wt (D-E)) (hk : held D E f) : R ≤ E := by
  have ht := held_rad hk he
  rw [h.kernel] at ht
  exact (sub_le_sub_iff_left D).mp ((G.series_L hh).le ht)

lemma Support.min (h : Support D R f g) (G : Gen K F g) (p : Place K F)
    (hp : pt p ≤ R) : ¬ L (D+D-R+pt p) ≤ LinearMap.ker f := by
  intro hh
  have h₀ := h.high
  have he : held D (R-pt p) f := by
    unfold held
    rwa [sub_sub_eq_add_sub,add_sub_right_comm]
  have h₁ := h.minimal G (sub_nonneg.mpr hp) (by
    rw [map_sub] at h₀
    rw [map_sub,map_sub,wt_pt];omega) he
  have := wt_mono h₁
  rw [map_sub,wt_pt] at this
  omega

lemma Support.iso (h : Support D R f g) (G : Gen K F g) (hs : S ≤ L D)
    (hq : S*S ≤ LinearMap.ker f) : 2*res S D R ≤ wt R := by
  simpa [two_mul] using cut_pair G.toCurve h.pos hs hs hq h.hold (h.min G)

lemma Setup.support (H : Setup S D g) (hq : S*S ≤ LinearMap.ker f) :
    ∃ R, Support D R f g ∧ wt R ≤ 2*(wt D+1-g-dim S) := by
  have C := H.gen.toCurve
  have hd := H.high
  have hd' := H.deg
  have hs := H.series.fin C
  have hD := L_finite C D
  let V := rad (L D) (L D) f
  have hV : V ≤ L D := rad_le _ _ _
  have hl := rad_iso H.series.sub hq
  change 2*dim S ≤ dim (L D) + dim V at hl
  rw [H.gen.dimL D (by omega)] at hl
  have hv : (g:ℤ)+3 ≤ dim V := by omega
  have hn : V ≠ ⊥ := by
    intro he
    rw [he,dim] at hv
    simp at hv
    omega
  obtain ⟨E,he⟩ := series_of_sub C hn hV
  have ht := he.le hV
  have hm := wt_mono ht
  have := L_finite C E
  have hh := dim_mono he.sub
  have hhigh : 2*(g:ℤ)+2 ≤ wt E := by
    rcases H.gen.cliff E (he.pos C) with h|h
    · unfold df at h
      unfold dim at *
      omega
    · unfold dim at *
      omega
  have hz : held D (D-E) f := by
    unfold held
    rw [show D+D-(D-E)=D+E by abel, ←H.gen.full he hd hm hv,mul_comm]
    exact rad_mul _ _ _
  have h0 := sub_nonneg.mpr ht
  have heq : V = L (D-(D-E)) :=
    le_antisymm (by simpa using he.sub) (held_rad hz h0)
  refine ⟨D-E,⟨h0,by simpa,hz,heq⟩,?_⟩
  rw [H.gen.dimL E (by omega)] at hh
  rw [map_sub]
  omega

end SquareRR
end

/-! ## Maximal rank, rectangular pairings and the common fixed divisor -/

namespace SquareRR
open Module Filter
variable {K U V : Type*} [Field K] [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
  [Module.Finite K U]

lemma rank_pencil (f g : U →ₗ[K] V) :
    ∀ᶠ t : K in cofinite, finrank K (LinearMap.range f) ≤
      finrank K (LinearMap.range (t • f + g)) := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let e : Module.End K f.range := p.comp (g.comp s)
  have hh : ∀ᶠ t : K in cofinite, ¬ e.HasEigenvalue (-t) := by
    simp only [eventually_cofinite,not_not]
    exact e.finite_hasEigenvalue.preimage (neg_injective.injOn)
  filter_upwards [hh] with t ht
  let b := (t • f + g).comp s
  have hi : Function.Injective b := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    apply ht
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hn⟩
    have hfx : f (s x) = x.val := congrArg Subtype.val (LinearMap.congr_fun hs x)
    change t • f (s x) + g (s x) = 0 at hx
    rw [hfx] at hx
    change p (g (s x)) = _
    rw [eq_neg_of_add_eq_zero_right hx,map_neg,map_smul,neg_smul]
    rw [show p x.val = x from LinearMap.congr_fun hp x]
  rw [← LinearMap.finrank_range_of_inj hi]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

lemma rank_pencil_enlarge (f g : U →ₗ[K] V) (x : U) (hx : f x = 0)
    (hg : g x ∉ LinearMap.range f) :
    ∀ᶠ t : K in cofinite, finrank K (LinearMap.range f) <
      finrank K (LinearMap.range (t • f + g)) := by
  let F := f.coprod ((LinearMap.id : K →ₗ[K] K).smulRight (g x))
  let G := g.coprod (0 : K →ₗ[K] V)
  have hle : LinearMap.range f < LinearMap.range F := by
    apply lt_of_le_not_ge
    · rintro _ ⟨y,rfl⟩
      exact ⟨(y,0),by simp [F]⟩
    · exact fun h => hg (h ⟨(0,1),by simp [F]⟩)
  filter_upwards [rank_pencil F G] with t ht
  have hsub : LinearMap.range (t • F + G) ≤ LinearMap.range (t • f + g) := by
    rintro _ ⟨⟨y,a⟩,rfl⟩
    refine ⟨y+(t*a) • x,?_⟩
    simp [F,G,hx,smul_add,mul_smul,add_comm,add_left_comm]
  exact (Submodule.finrank_lt_finrank_of_lt hle).trans_le (ht.trans (Submodule.finrank_mono hsub))

end SquareRR

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule Filter
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D R E : Divisor K F} {S : Space K F} {f : Dual K F}

def rk (D E : Divisor K F) (f : Dual K F) : ℤ :=
  finrank K (LinearMap.range (pairing (L (D-E)) (L D) f))

lemma rad_cut (D : Divisor K F) (h : Support D R f g) (he : 0 ≤ E) :
    rad (L (D-E)) (L D) f = cut (L (D-R)) (D-E) := by
  rw [cut,← h.kernel]
  ext x
  rw [mem_inf,mem_rad,mem_rad]
  exact ⟨fun H => ⟨⟨L_mono (sub_le_self _ he) H.1,H.2⟩,H.1⟩,fun H => ⟨H.2,H.1.2⟩⟩

lemma Support.rk_eq (h : Support D R f g) (G : Gen K F g) (he : 0 ≤ E)
    (hl : E ≤ R) : rk D E f = wt R - wt E := by
  have hh := h.high
  have ht := wt_mono hl
  rw [map_sub] at hh
  have hf := L_finite G.toCurve (D-E)
  have hm := dim_rad (L (D-E)) (L D) f
  rw [rad_cut D h he,cut,inf_eq_left.mpr (L_mono (sub_le_sub_left hl D)),
      G.dimL _ (by rw [map_sub];omega),G.dimL _ (by rw [map_sub];omega),
      map_sub,map_sub] at hm
  unfold rk
  omega

lemma Support.rk_gt (h : Support D R f g) (G : Gen K F g) (he : 0 ≤ E)
    (hh : 2*(g:ℤ)+2 ≤ wt (D-E)) (hl : ¬ E ≤ R) : wt R - wt E < rk D E f := by
  have hf := L_finite G.toCurve (D-E)
  have hf' := L_finite G.toCurve (D-R)
  have hlt : cut (L (D-R)) (D-E) < L (D-R) := by
    apply lt_of_le_not_ge inf_le_left
    intro ht
    have hsub : L (D-R) ≤ L (D-E) := ht.trans inf_le_right
    have ha := h.high
    exact hl ((sub_le_sub_iff_left D).mp ((G.series_L (by omega)).le hsub))
  have hm := dim_rad (L (D-E)) (L D) f
  rw [rad_cut D h he] at hm
  have hu := dim_strict hlt
  have hr := h.high
  rw [G.dimL _ (by omega)] at hu
  rw [G.dimL _ (by omega)] at hm
  rw [map_sub] at hu hm
  unfold rk
  omega

lemma pairing_sum (U V : Space K F) (f u : Dual K F) (t : K) :
    pairing U V (t • f + u) = t • pairing U V f + pairing U V u := by
  ext x y
  simp

lemma rk_near (C : Curve K F) (D E : Divisor K F) (f u : Dual K F) :
    ∀ᶠ t : K in cofinite, rk D E f ≤ rk D E (t • f + u) := by
  have := L_finite C (D-E)
  filter_upwards [rank_pencil (pairing (L (D-E)) (L D) f) (pairing (L (D-E)) (L D) u)]
    with t ht
  unfold rk
  rw [pairing_sum]
  exact Int.ofNat_le.mpr ht

lemma rk_far (C : Curve K F) (D E : Divisor K F) (f u : Dual K F) :
    ∀ᶠ t : K in cofinite, rk D E u ≤ rk D E (t • f + u) := by
  have h : ∀ᶠ t : K in cofinite, rk D E u ≤ rk D E (t⁻¹ • u + f) := by
    apply eventually_cofinite.mpr
    exact (eventually_cofinite.mp (rk_near C D E u f)).preimage inv_injective.injOn
  filter_upwards [h,eventually_cofinite_ne 0] with t ht ht0
  apply ht.trans
  unfold rk
  rw [show t • f + u = t • (t⁻¹ • u + f) by rw [smul_add,smul_inv_smul₀ ht0,add_comm]]
  have := L_finite C (D-E)
  apply Int.ofNat_le.mpr
  apply finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨t⁻¹ • x,?_⟩
  ext y
  simp [ht0]
  rw [mul_add,inv_mul_cancel_left₀ ht0]

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule Filter
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D R E I : Divisor K F} {S : Space K F} {f : Dual K F}

def Ann (S : Space K F) (f : Dual K F) : Prop := S*S ≤ LinearMap.ker f
lemma Ann.pencil {u : Dual K F} (h : Ann S f) (h' : Ann S u) (t : K) :
    Ann S (t • f + u) := by
  intro x hx
  have hh : f x = 0 := h hx
  have hu : u x = 0 := h' hx
  rw [LinearMap.mem_ker]
  simp [hh,hu]

structure Peak (S : Space K F) (D : Divisor K F) (g : ℕ) (R : Divisor K F)
    (f : Dual K F) : Prop extends Support D R f g where
  ann : Ann S f
  greatest : ∀ (u : Dual K F), Ann S u → rk D 0 u ≤ wt R

lemma Support.rk_zero (h : Support D R f g) (G : Gen K F g) : rk D 0 f = wt R := by
  simpa using h.rk_eq G le_rfl h.pos

lemma Setup.peak_of_le (H : Setup S D g) (hf : Peak S D g R f) {u : Dual K F}
    (hu : Ann S u) (hh : rk D 0 f ≤ rk D 0 u) :
    ∃ A, Peak S D g A u ∧ wt A = wt R := by
  obtain ⟨A,ha,_⟩ := H.support hu
  have he : wt A = wt R := by
    rw [←ha.rk_zero H.gen]
    exact le_antisymm (hf.greatest u hu) ((hf.toSupport.rk_zero H.gen).symm.le.trans hh)
  exact ⟨A,⟨ha,hu,he.symm ▸ hf.greatest⟩,he⟩

lemma Setup.tangent [Infinite K] (H : Setup S D g) (hf : Peak S D g R f)
    (hi : 0 ≤ I) (hall : ∀ (A : Divisor K F) (u : Dual K F), Peak S D g A u → I ≤ A)
    {w : Dual K F} (hw : Ann S w) : held D (R+(R-I)) w := by
  have hir := hall _ _ hf
  have C := H.gen.toCurve
  have hr := hf.high
  have hh : 2*(g:ℤ)+2 ≤ wt (D-(R-I)) :=
    hr.trans (wt_mono (sub_le_sub_left (sub_le_self _ hi) _))
  unfold held
  rw [show D+D-(R+(R-I)) = D-R+(D-(R-I)) by abel,← H.gen.full_L hr hh]
  apply mul_le.mpr
  intro x hx y hy
  let a : L (D-I) := ⟨x,L_mono (sub_le_sub_left hir _) hx⟩
  let b : L D := ⟨y,L_mono (sub_le_self _ (sub_nonneg.mpr hir)) hy⟩
  let P := pairing (L (D-I)) (L D) f
  let Q := pairing (L (D-I)) (L D) w
  have ha : P a = 0 := by
    have hx' : x ∈ rad (L D) (L D) f := by rwa [hf.kernel]
    ext z
    exact (mem_rad.mp hx').2 z.val z.property
  have hb : ∀ z, P z b = 0 := by
    intro z
    apply hf.hold
    rw [show D+D-R = D-I+(D-(R-I)) by abel]
    exact L_mul _ _ (mul_mem_mul z.property hy)
  have := L_finite C (D-I)
  have hq : Q a ∈ LinearMap.range P := by
    by_contra hn
    obtain ⟨t,ht,ht'⟩ := ((rank_pencil_enlarge P Q a ha hn).and (rk_near C D 0 f w)).exists
    obtain ⟨A,hA,he⟩ := H.peak_of_le hf (hf.ann.pencil hw t) ht'
    have hlt : rk D I f < rk D I (t • f + w) := by
      unfold rk
      rw [pairing_sum]
      exact Int.ofNat_lt.mpr ht
    rw [hf.toSupport.rk_eq H.gen hi hir, hA.toSupport.rk_eq H.gen hi (hall _ _ hA),he] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨z,hz⟩ := hq
  change Q a b = 0
  rw [←hz,hb]

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule Filter
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D R E I : Divisor K F} {S : Space K F} {f u : Dual K F}

lemma Setup.peak (H : Setup S D g) : ∃ R f, Peak S D g R f := by
  let P (n : ℕ) := ∃ f : Dual K F, Ann S f ∧ rk D 0 f = n
  let N := (2*(wt D+1-g-dim S)).toNat
  have hle (u : Dual K F) (hu : Ann S u) : (rk D 0 u).toNat ≤ N := by
    obtain ⟨B,hB,hb⟩ := H.support hu
    rw [hB.rk_zero H.gen]
    exact Int.toNat_le_toNat hb
  have hzero : Ann S (0 : Dual K F) := fun _ _ => rfl
  have hr (u : Dual K F) : rk D 0 u = ((rk D 0 u).toNat:ℤ) := by simp [rk]
  have hp : P (Nat.findGreatest P N) := Nat.findGreatest_spec (hle _ hzero)
    (show P (rk D 0 0).toNat from ⟨0,hzero,hr 0⟩)
  obtain ⟨f,hf,he⟩ := hp
  obtain ⟨R,hR,_⟩ := H.support hf
  refine ⟨R,f,hR,hf,fun u hu => ?_⟩
  have hn := Nat.le_findGreatest (P := P) (hle u hu) ⟨u,hu,hr u⟩
  rw [← hR.rk_zero H.gen,he,hr u]
  exact Int.ofNat_le.mpr hn

lemma Peak.eq_wt (hf : Peak S D g R f) (hu : Peak S D g E u) (G : Gen K F g) :
    wt R = wt E := by
  exact le_antisymm ((hf.toSupport.rk_zero G).symm.le.trans (hu.greatest f hf.ann))
    ((hu.toSupport.rk_zero G).symm.le.trans (hf.greatest u hu.ann))

lemma Peak.bound (hf : Peak S D g R f) (H : Setup S D g) :
    wt R ≤ 2*(wt D+1-g-dim S) := by
  obtain ⟨B,hB,hb⟩ := H.support hf.ann
  rwa [←hf.toSupport.rk_zero H.gen,hB.rk_zero H.gen]

variable [Infinite K]
lemma Setup.mix (H : Setup S D g) (hf : Peak S D g R f) (hu : Peak S D g E u)
    (J : Divisor K F) (hj : 0 ≤ J) :
    ∃ A w, Peak S D g A w ∧ A ⊓ J ≤ R ⊓ E := by
  have C := H.gen.toCurve
  have hall : ∀ᶠ t : K in cofinite, ∀ B ∈ Finset.Icc 0 J,
      rk D B f ≤ rk D B (t • f + u) ∧ rk D B u ≤ rk D B (t • f + u) :=
    (eventually_all_finset _).mpr fun B _ => (rk_near C D B f u).and (rk_far C D B f u)
  obtain ⟨t,ht⟩ := hall.exists
  obtain ⟨A,hA,ha⟩ := H.peak_of_le hf (hf.ann.pencil hu.ann t)
    (ht 0 (Finset.mem_Icc.mpr ⟨le_rfl,hj⟩)).1
  refine ⟨A,_,hA,?_⟩
  have hn := le_inf hA.pos hj
  obtain ⟨h₁,h₂⟩ := ht (A ⊓ J) (Finset.mem_Icc.mpr ⟨hn,inf_le_right⟩)
  have hh := hA.high.trans (wt_mono (sub_le_sub_left (inf_le_left : A ⊓ J ≤ A) D))
  rw [hA.toSupport.rk_eq H.gen hn inf_le_left,ha] at h₁ h₂
  refine le_inf (of_not_not fun h => (hf.toSupport.rk_gt H.gen hn hh h).not_ge h₁) ?_
  rw [hf.eq_wt hu H.gen] at h₂
  exact of_not_not fun h => (hu.toSupport.rk_gt H.gen hn hh h).not_ge h₂

structure Fixed (S : Space K F) (D : Divisor K F) (g : ℕ) (I : Divisor K F) : Prop where
  pos : 0 ≤ I
  le : ∀ A w, Peak S D g A w → I ≤ A
  avoid : ∀ J : Divisor K F, 0 ≤ J → ∃ B w, 0 ≤ B ∧ B ⊓ J = 0 ∧ Peak S D g (I+B) w

lemma Setup.fixed (H : Setup S D g) : ∃ I, Fixed S D g I := by
  obtain ⟨R,f,hf⟩ := H.peak
  obtain ⟨I,hi,⟨E,u,hu,he⟩,hm⟩ := minwt
    (P := fun I => ∃ E u, Peak S D g E u ∧ I = R ⊓ E)
    ⟨R,hf.pos,R,f,hf,(inf_idem _).symm⟩
  have hh (A : Divisor K F) (w : Dual K F) (hw : Peak S D g A w) : I ≤ A := by
    obtain ⟨B,v,hv,hb⟩ := H.mix hu hw R hf.pos
    have h₀ := hm (R ⊓ B) (le_inf hf.pos hv.pos) ⟨B,v,hv,rfl⟩
    rw [inf_comm] at hb
    have hl : R ⊓ B ≤ I := he.symm ▸ le_inf inf_le_left (hb.trans inf_le_left)
    have eq := hl.eq_or_lt.resolve_right (fun h => (wt_strict h).not_ge h₀)
    rw [←eq]
    exact hb.trans inf_le_right
  refine ⟨I,hi,hh,fun J hj => ?_⟩
  obtain ⟨A,w,hw,ha⟩ := H.mix hf hu (I+J) (add_nonneg hi hj)
  have hl := hh A w hw
  refine ⟨A-I,w,sub_nonneg.mpr hl,?_,by simpa using hw⟩
  rw [← he] at ha
  apply le_antisymm _ (le_inf (sub_nonneg.mpr hl) hj)
  intro p
  have := ha p
  change min (A p) (I p + J p) ≤ I p at this
  change min (A p - I p) (J p) ≤ 0
  omega

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {ι : Type*}

lemma wt_lattice (A B : ι →₀ ℤ) :
    wt (A ⊓ B) + wt (A ⊔ B) = wt A + wt B := by
  rw [←map_add,←map_add]
  congr 1
  ext i
  change min (A i) (B i) + max (A i) (B i) = A i + B i
  omega

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D A B E : Divisor K F} {S : Space K F} {f : Dual K F}

lemma Gen.sum (H : Gen K F g) (hd : 2*(g:ℤ) ≤ wt (A ⊓ B)) :
    L A ⊔ L B = L (A ⊔ B) := by
  have C := H.toCurve
  have := L_finite C A
  have := L_finite C B
  have := L_finite C (A ⊔ B)
  have ha := hd.trans (wt_mono (inf_le_left : A ⊓ B ≤ A))
  have hb := hd.trans (wt_mono (inf_le_right : A ⊓ B ≤ B))
  have he := ha.trans (wt_mono (le_sup_left : A ≤ A ⊔ B))
  have h := dim_add (L A) (L B)
  rw [← L_inf,H.dimL _ hd,H.dimL _ ha,H.dimL _ hb] at h
  apply (sup_le (L_mono (le_sup_left : A ≤ A ⊔ B)) (L_mono le_sup_right)).eq_or_lt.resolve_right
  intro ht
  have hh := dim_strict ht
  rw [H.dimL _ he] at hh
  have := wt_lattice A B
  omega

lemma held.mono (hf : held D A f) (h : A ≤ B) : held D B f :=
  (L_mono (sub_le_sub_left h _)).trans hf

lemma held.meet (h : Gen K F g) (ha : held D A f) (hb : held D B f)
    (hl : wt (A ⊔ B) ≤ 2*wt D-2*g) : held D (A ⊓ B) f := by
  have hi : (D+D-A) ⊓ (D+D-B) = D+D-(A ⊔ B) := by
    ext i
    change min (D i+D i-A i) (D i+D i-B i) = D i+D i-max (A i) (B i)
    omega
  have he : (D+D-A) ⊔ (D+D-B) = D+D-(A ⊓ B) := by
    ext i
    change max (D i+D i-A i) (D i+D i-B i) = D i+D i-min (A i) (B i)
    omega
  unfold held
  rw [← he, ← h.sum (by rw [hi,map_sub,map_add];omega)]
  exact sup_le ha hb

def van (S : Space K F) (D E : Divisor K F) := S*S ⊔ L (D+D-E)
def loss (S : Space K F) (D E : Divisor K F) := dim (L (D+D)) - dim (van S D E)
lemma van_anti (S : Space K F) (D : Divisor K F) (h : A ≤ B) :
    van S D B ≤ van S D A := sup_le_sup_left (L_mono (sub_le_sub_left h _)) _

lemma van_le (hs : S ≤ L D) (ha : 0 ≤ A) : van S D A ≤ L (D+D) :=
  sup_le ((mul_le.mpr fun _ hx _ hy => mul_mem_mul (hs hx) (hs hy)).trans (L_mul D D))
    (L_mono (sub_le_self _ ha))

lemma van_test (h : ∀ f : Dual K F, Ann S f → held D A f → held D B f) :
    van S D B ≤ van S D A := by
  apply sup_le le_sup_left
  intro x hx
  by_contra hbad
  obtain ⟨u,hu,hl⟩ := exists_le_ker_of_notMem hbad
  exact hu (h u (le_sup_left.trans hl) (le_sup_right.trans hl) hx)

lemma van_wt (C : Curve K F) (A : Divisor K F) (h : S ≤ L D) :
    Module.Finite K (van S D A) := by
  have := L_finite C (D+D)
  have hh : S*S ≤ L (D+D) :=
    (mul_le.mpr fun _ hx _ hy => mul_mem_mul (h hx) (h hy)).trans (L_mul D D)
  have := Module.Finite.of_injective (inclusion hh) (inclusion_injective hh)
  have := L_finite C (D+D-A)
  unfold van
  infer_instance

lemma loss_mono (C : Curve K F) (hs : S ≤ L D) (h : A ≤ B) :
    loss S D A ≤ loss S D B := by
  have := van_wt C A hs
  exact sub_le_sub_left (dim_mono (van_anti S D h)) _

lemma Setup.loss_eq (H : Setup S D g) (_ha : 0 ≤ A) (hl : wt A ≤ 2*wt D-2*g) :
    loss S D A = wt A - res (S*S) (D+D) A := by
  have C := H.gen.toCurve
  have hs := H.series.sub
  have := L_finite C (D+D)
  have hh : S*S ≤ L (D+D) :=
    (mul_le.mpr fun _ hx _ hy => mul_mem_mul (hs hx) (hs hy)).trans (L_mul D D)
  have := Module.Finite.of_injective (inclusion hh) (inclusion_injective hh)
  have := L_finite C (D+D-A)
  have ht := H.high
  have h := dim_add (S*S) (L (D+D-A))
  rw [H.gen.dimL _ (by rw [map_sub,map_add];omega),map_sub,map_add] at h
  unfold loss van res cut
  rw [H.gen.dimL _ (by rw [map_add];omega),map_add]
  omega
end SquareRR
end

/-! ## The dimension cost of imposing a divisor -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D R E A B : Divisor K F} {S : Space K F}
namespace Setup
variable (H : Setup S D g)
include H

lemma square_le : S*S ≤ L (D+D) :=
  (mul_le.mpr fun _ hx _ hy => mul_mem_mul (H.series.sub hx) (H.series.sub hy)).trans (L_mul D D)

lemma cost (ha : 0 ≤ A) : res S D A ≤ res (S*S) (D+D) A := by
  have C := H.gen.toCurve
  induction he : (wt A).toNat using Nat.strong_induction_on generalizing A with
  | h n ih =>
    rcases ha.eq_or_lt with hh|hh
    · subst A
      simp [res,cut,inf_eq_left.mpr H.square_le,inf_eq_left.mpr H.series.sub]
    obtain ⟨p,hp⟩ := exists_pt hh
    rw [zero_add] at hp
    have hh' := sub_nonneg.mpr hp
    have hw := wt_nonneg hh'
    rw [map_sub,wt_pt] at hw
    have hi := ih _ (show (wt (A-pt p)).toNat < n by rw [map_sub,wt_pt]; omega) hh' rfl
    unfold res at hi ⊢
    rw [show D-(A-pt p)=D-A+pt p by abel,show D+D-(A-pt p)=D+D-A+pt p by abel] at hi
    have hu := dim_cut_diff C S (le_add_of_nonneg_right (a := D-A) (pt_nonneg p))
    have hv := dim_cut_mono C (S*S) (le_add_of_nonneg_right (a := D+D-A) (pt_nonneg p))
    rw [map_add,wt_pt] at hu
    by_contra! hb
    obtain ⟨x,hx,hx',hpx⟩ := cut_witness C (V := S) (D := D-A+pt p) (p := p)
      (by rw [add_sub_cancel_right];omega)
    obtain ⟨y,hy,hpy⟩ := H.series.hit p
    have heq : D-A+pt p+D=D+D-A+pt p := by abel
    have hm := L_mul _ _ (mul_mem_mul hx' (H.series.sub hy))
    rw [heq] at hm
    have := cut_fin C (S*S) (D+D-A+pt p)
    have ht : cut (S*S) (D+D-A) < cut (S*S) (D+D-A+pt p) := by
      apply lt_of_le_not_ge (inf_le_inf_left _ (L_mono (le_add_of_nonneg_right (pt_nonneg p))))
      intro h
      have hl := (h ⟨mul_mem_mul hx hy,hm⟩).2
      have hlt := (L_drop (p := p) hm).mp (by simpa using hl)
      rw [map_mul,hpx,hpy,← exp_add,← Finsupp.add_apply,heq] at hlt
      exact lt_irrefl _ hlt
    have := dim_strict ht
    omega

lemma loss_step (ha : 0 ≤ A) (hab : A ≤ B) (hl : wt B ≤ 2*wt D-2*g) :
    loss S D B ≤ loss S D A + (wt B - wt A) := by
  rw [H.loss_eq (ha.trans hab) hl, H.loss_eq ha ((wt_mono hab).trans hl)]
  have hh := dim_cut_mono H.gen.toCurve (S*S) (sub_le_sub_left hab (D+D))
  unfold res
  omega

lemma minimum (ha : 0 ≤ A) :
    ∃ B, 0 ≤ B ∧ B ≤ A ∧ van S D B = van S D A ∧ 2*res S D B ≤ wt B := by
  obtain ⟨B,hb,hBA,hq,hm⟩ := min_supp (E := D+D) (Q := van S D A) ha le_sup_right
  have hv := H.series.sub
  have he := cut_pair H.gen.toCurve hb hv hv (show S*S ≤ van S D A from le_sup_left) hq hm
  exact ⟨B,hb,hBA,le_antisymm (sup_le le_sup_left hq) (van_anti _ _ hBA),by simpa [two_mul] using he⟩

lemma loss_prod (ha : 0 ≤ A) (hl : wt A ≤ 2*wt D-2*g)
    {U V : Space K F} (hu : U ≤ S) (hv : V ≤ S) (hp : U*V ≤ L (D+D-A)) :
    dim (U*V) + wt A - loss S D A ≤ 3*dim S-4 := by
  have := cut_fin H.gen.toCurve (S*S) (D+D-A)
  have hm := dim_mono (show U*V ≤ cut (S*S) (D+D-A) from
    le_inf (mul_le.mpr fun _ hx _ hy => mul_mem_mul (hu hx) (hv hy)) hp)
  rw [H.loss_eq ha hl]
  unfold res
  have := H.small
  omega

end Setup
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D I J A B E : Divisor K F} {S : Space K F} {f : Dual K F}

lemma subweight {ι : Type*} (A : ι →₀ ℤ) (ha : 0 ≤ A) (w : ℤ) (hw : 0 ≤ w)
    (hle : w ≤ wt A) : ∃ E, 0 ≤ E ∧ E ≤ A ∧ wt E = w := by
  induction hn : w.toNat using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h0 : w=0
    · exact ⟨0,le_rfl,ha,by simp [h0]⟩
    obtain ⟨E,he,hEA,hh⟩ := ih _ (show (w-1).toNat < n by omega) (w-1) (by omega)
      (by omega) rfl
    have hh' : E < A := lt_of_le_of_ne hEA (fun ht => by rw [ht] at hh; omega)
    obtain ⟨p,hp⟩ := exists_pt hh'
    exact ⟨E+pt p,add_nonneg he (pt_nonneg p),hp,by rw [map_add,wt_pt];omega⟩

def slack (S : Space K F) (D : Divisor K F) (g : ℕ) :=
  4*dim S-2*wt D+2*g-4

lemma Setup.room (H : Setup S D g) : 2*(g:ℤ)+4 ≤ slack S D g := by
  have := H.deg
  unfold slack
  omega

lemma Fixed.bound (P : Fixed S D g I) (H : Setup S D g) :
    wt I ≤ 2*(wt D+1-g-dim S) := by
  obtain ⟨R,f,hf⟩ := H.peak
  exact (wt_mono (P.le _ _ hf)).trans (hf.bound H)

lemma wt_sup_le {ι : Type*} {A B : ι →₀ ℤ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    wt (A ⊔ B) ≤ wt A + wt B := by
  have := wt_lattice A B
  have := wt_nonneg (le_inf ha hb)
  omega

lemma loss_eq_of_van (h : van S D A = van S D B) : loss S D A = loss S D B := by
  rw [loss,h,loss]

variable [Infinite K]
lemma Fixed.outside (P : Fixed S D g I) (H : Setup S D g) (ha : 0 ≤ A)
    (hl : wt A - wt (A ⊓ I) ≤ slack S D g + wt I) :
    van S D A = van S D (A ⊓ I) := by
  refine le_antisymm (van_anti _ _ inf_le_left) (van_test ?_)
  intro f hf hk
  obtain ⟨B,u,hb,hba,hu⟩ := P.avoid A ha
  have hz := H.tangent hu P.pos P.le hf
  rw [add_sub_cancel_left] at hz
  have hh : A ⊓ (I+B+B) = A ⊓ I := by
    ext i
    have := congrArg (fun x : Divisor K F => x i) hba
    change min (B i) (A i) = 0 at this
    have hip : 0 ≤ I i := P.pos i
    change min (A i) (I i+B i+B i) = min (A i) (I i)
    omega
  have hw : wt (A ⊔ (I+B+B)) ≤ 2*wt D-2*g := by
    have h := wt_lattice A (I+B+B)
    have ht := hu.bound H
    rw [hh,map_add,map_add] at h
    rw [map_add] at ht
    unfold slack at hl
    omega
  rw [←hh]
  exact held.meet H.gen hk hz hw

lemma Fixed.same (P : Fixed S D g I) (H : Setup S D g)
    (hj : 0 ≤ J) (he : van S D J = van S D I) (ha : J ≤ A)
    (hl : wt A - wt J ≤ slack S D g + wt I) (hji : J ≤ I) :
    van S D A = van S D I := by
  have hh := le_inf ha hji
  rw [P.outside H (hj.trans ha) ((sub_le_sub_left (wt_mono hh) _).trans hl)]
  exact le_antisymm ((van_anti S D hh).trans he.le) (van_anti S D inf_le_right)

omit [Infinite K] in
lemma Fixed.cost (P : Fixed S D g I) (H : Setup S D g)
    (hj : 0 ≤ J) (hji : J ≤ I) (he : van S D J = van S D I) :
    loss S D I ≤ wt J - res S D J := by
  have hh := P.bound H
  have := H.high
  have := H.deg
  have := wt_mono hji
  rw [←loss_eq_of_van he,H.loss_eq hj (by omega)]
  exact sub_le_sub_left (H.cost hj) _

end SquareRR
end

/-! ## Excess base points and a minimal dependence outside the fixed divisor -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D I J A B E : Divisor K F} {S : Space K F} {f : Dual K F}

def Mixed (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ {X Y : Space K F} {D E : Divisor K F}, Series X D → Series Y E →
    3 ≤ dim X → wt D ≤ 2*dim X-4 → wt E < wt D →
    min (wt D + dim Y) (dim X + 2*dim Y - 2) ≤ dim (X*Y)

lemma Setup.trim (H : Setup S D g) (_hj : 0 ≤ J)
    (hiso : 2*res S D J ≤ wt J) (hwt : wt J ≤ 2*(wt D+1-g-dim S)) :
    ∃ A : Divisor K F, 0 ≤ A ∧ Series (cut S (D-J)) (D-(J+A)) := by
  have h₁ := H.deg
  have hh : cut S (D-J) ≠ ⊥ := by
    intro he
    unfold res at hiso
    rw [he] at hiso
    have hzero : dim (⊥ : Space K F) = 0 := by simp [dim]
    rw [hzero] at hiso
    omega
  obtain ⟨E,hE⟩ := series_of_sub H.gen.toCurve hh (show cut S (D-J) ≤ L (D-J) from inf_le_right)
  have hle := hE.le (show cut S (D-J) ≤ L (D-J) from inf_le_right)
  refine ⟨D-J-E,sub_nonneg.mpr hle,?_⟩
  rwa [show D-(J+(D-J-E))=E by abel]

lemma trim_wt {V : Space K F} (h : Series V (D-A)) (C : Curve K F) : wt A ≤ wt D := by
  have := h.pos C
  rwa [map_sub,sub_nonneg] at this

lemma Fixed.trim_bound [Infinite K] (P : Fixed S D g I) (H : Setup S D g)
    (M : Mixed K F) (hj : 0 ≤ J) (hji : J ≤ I) (he : van S D J = van S D I)
    (hiso : 2*res S D J ≤ wt J) (ha : 0 ≤ A)
    (hs : Series (cut S (D-J)) (D-(J+A))) :
    wt A ≤ max (2*dim S-wt D-4) (res S D J-2) := by
  let w := max (2*dim S-wt D-4) (res S D J-2)
  have hdeg := H.deg
  have hh := H.high
  have hw : 0 ≤ w := by unfold w;omega
  by_contra! hbad
  change w < wt A at hbad
  obtain ⟨B,hb,hba,hb'⟩ := subweight A ha (w+1) (by omega) (by omega)
  have hwj := wt_nonneg hj
  have hwi := wt_mono hji
  have hwl := wt_mono hba
  have he₁ := trim_wt hs H.gen.toCurve
  rw [map_add] at he₁
  have hv : van S D (J+B) = van S D I := by
    apply P.same H hj he (le_add_of_nonneg_right hb) _ hji
    rw [map_add]
    unfold slack
    unfold w at *
    omega
  have hp : S * cut S (D-J) ≤ L (D+D-(J+B)) := by
    rw [add_sub_assoc]
    have hh' : cut S (D-J) ≤ L (D-(J+B)) :=
      hs.sub.trans (L_mono (sub_le_sub_left (add_le_add_right hba J) D))
    exact (mul_le.mpr fun _ h _ h' => mul_mem_mul (H.series.sub h) (hh' h')).trans (L_mul _ _)
  have hc := H.loss_prod (add_nonneg hj hb) (by rw [map_add];omega) le_rfl inf_le_left hp
  have hm := M H.series hs (by omega) hdeg (by rw [map_sub,map_add];omega)
  have hl := P.cost H hj hji he
  rw [map_add,loss_eq_of_van hv] at hc
  unfold w at *
  unfold res at *
  unfold cut at *
  simp only [min_def] at hm
  split at hm <;> omega
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D I J A B E : Divisor K F} {S : Space K F} {f : Dual K F}
variable [Infinite K]

lemma Fixed.isolate (P : Fixed S D g I) (H : Setup S D g) (hb : 0 ≤ B)
    (hf : Peak S D g (I+B) f) (hn : B ≠ 0) :
    ∃ E, 0 ≤ E ∧ E ≤ B ∧ slack S D g + wt I < wt E ∧
      van S D (I+E) < van S D I ∧
      (∀ A, 0 ≤ A → A ≤ E → van S D (I+A) < van S D I → E ≤ A) ∧
      loss S D (I+E) ≤ loss S D I + 1 := by
  have hsub (X : Divisor K F) (h : 0 ≤ X) :=
    van_anti S D (show I ≤ I+X from le_add_of_nonneg_right h)
  have ht : van S D (I+B) < van S D I := by
    apply lt_of_le_not_ge (hsub _ hb)
    intro h
    have hh : held D I f := le_sup_right.trans (h.trans (sup_le hf.ann hf.hold))
    have hl := hf.high
    have hi := wt_nonneg hb
    rw [map_sub,map_add] at hl
    have hmm := hf.toSupport.minimal H.gen P.pos (by rw [map_sub];omega) hh
    exact hn (le_antisymm (by simpa using hmm) hb)
  obtain ⟨E,he,⟨heb,het⟩,hmin⟩ := minwt
    (P := fun E => E ≤ B ∧ van S D (I+E) < van S D I) ⟨B,hb,le_rfl,ht⟩
  refine ⟨E,he,heb,?_,het,?_,?_⟩
  · by_contra! hlow
    have := P.same H P.pos rfl (le_add_of_nonneg_right he)
      (by rw [map_add];omega) le_rfl
    exact het.ne this
  · intro A ha hl h
    have hl' := hmin A ha ⟨hl.trans heb,h⟩
    exact le_of_eq (hl.eq_or_lt.resolve_right (fun ht => (wt_strict ht).not_ge hl')).symm
  · have hn' : 0 < E := lt_of_le_of_ne he (by rintro rfl; simp at het)
    obtain ⟨p,hp⟩ := exists_pt hn'
    rw [zero_add] at hp
    have hh := sub_nonneg.mpr hp
    have hl : van S D (I+(E-pt p)) = van S D I := by
      refine (hsub _ hh).eq_or_lt.resolve_right (fun h => ?_)
      have hw := hmin _ hh ⟨(sub_le_self _ (pt_nonneg p)).trans heb,h⟩
      rw [map_sub,wt_pt] at hw
      omega
    have hd := H.high
    have hpos := wt_nonneg hf.pos
    have hhigh := hf.high
    rw [map_sub] at hhigh
    have hwt := wt_mono (show I+E ≤ I+B from add_le_add_right heb I)
    have ht' := H.loss_step (add_nonneg P.pos hh)
      (show I+(E-pt p) ≤ I+E from add_le_add_right (sub_le_self _ (pt_nonneg p)) I) (by omega)
    rw [loss_eq_of_van hl,map_add,map_add,map_sub,wt_pt] at ht'
    omega
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D I J A B E : Divisor K F} {S : Space K F} {f : Dual K F}

lemma Setup.core (H : Setup S D g) (hi : 0 ≤ I) :
    ∃ J, 0 ≤ J ∧ J ≤ I ∧ van S D J = van S D I ∧ 2*res S D J ≤ wt J ∧
      ∀ A, 0 ≤ A → wt (J ⊔ A) ≤ 2*wt D-2*g → van S D A ≤ van S D I → J ≤ A := by
  obtain ⟨J,hj,⟨hl,he⟩,hm⟩ := minwt
    (P := fun J => J ≤ I ∧ van S D J = van S D I) ⟨I,hi,le_rfl,rfl⟩
  refine ⟨J,hj,hl,he,?_,?_⟩
  · obtain ⟨B,hb,hbj,hbe,hiso⟩ := H.minimum hj
    have hh := hm B hb ⟨hbj.trans hl,hbe.trans he⟩
    rwa [←hbj.eq_or_lt.resolve_right (fun h => (wt_strict h).not_ge hh)]
  · intro A ha hw hh
    have hle : van S D (J ⊓ A) ≤ van S D J := by
      apply van_test
      intro u han hu
      have hv : van S D J ≤ LinearMap.ker u := sup_le han hu
      exact held.meet H.gen hu (le_sup_right.trans ((hh.trans he.ge).trans hv)) hw
    have hq := hm _ (le_inf hj ha) ⟨inf_le_left.trans hl,
      (le_antisymm hle (van_anti _ _ inf_le_left)).trans he⟩
    have h₁ : J ⊓ A = J :=
      (inf_le_left : J ⊓ A ≤ J).eq_or_lt.resolve_right (fun ht => (wt_strict ht).not_ge hq)
    exact inf_eq_left.mp h₁

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D I J A B E X : Divisor K F} {S : Space K F} {f : Dual K F}
variable [Infinite K]

lemma Fixed.expand (P : Fixed S D g I) (H : Setup S D g)
    (hf : Peak S D g (I+B) f) (hb : 0 ≤ B) (ha : A ≤ I+E)
    (he : 0 ≤ E) (heb : E ≤ B) (hx : 0 ≤ X) (hxb : B ⊓ X = 0)
    (hw : wt X ≤ wt I + slack S D g) :
    wt (A+X) ≤ 2*wt D-2*g ∧ loss S D (A+X) ≤ loss S D (I+E) := by
  have hs : wt ((A+X) ⊔ (I+B+B)) ≤ 2*wt D-2*g := by
    have hle : (A+X) ⊔ (I+B+B) ≤ I+B+B+X :=
      sup_le (add_le_add_left ((ha.trans (add_le_add_right heb I)).trans
        (le_add_of_nonneg_right hb)) X) (le_add_of_nonneg_right hx)
    apply (wt_mono hle).trans
    have h := hf.bound H
    rw [map_add] at h
    rw [map_add,map_add,map_add]
    unfold slack at hw
    omega
  refine ⟨(wt_mono le_sup_left).trans hs,?_⟩
  have hl : (A+X) ⊓ (I+B+B) ≤ I+E := by
    intro p
    have he' := he p
    have hx' := hx p
    have hb' := hb p
    have ha' := ha p
    have hxb' := congrArg (fun v : Divisor K F => v p) hxb
    change min (B p) (X p) = 0 at hxb'
    change A p ≤ I p + E p at ha'
    change min (A p + X p) (I p + B p + B p) ≤ I p + E p
    change 0 ≤ E p at he'
    omega
  have hh : van S D (I+E) ≤ van S D (A+X) := by
    apply van_test
    intro w hw h'
    have ht := H.tangent hf P.pos P.le hw
    rw [add_sub_cancel_left] at ht
    exact (held.meet H.gen h' ht hs).mono hl
  have := van_wt H.gen.toCurve (A+X) H.series.sub
  exact sub_le_sub_left (dim_mono hh) _

lemma Fixed.pick (P : Fixed S D g I) (H : Setup S D g)
    (hf : Peak S D g (I+B) f) (hb : 0 ≤ B) (hn : B ≠ 0)
    (_hj : 0 ≤ J) (hji : J ≤ I)
    (hc : ∀ A, 0 ≤ A → wt (J ⊔ A) ≤ 2*wt D-2*g → van S D A ≤ van S D I → J ≤ A) :
    ∃ A E, 0 ≤ A ∧ 0 ≤ E ∧ E ≤ B ∧ A ≤ I+E ∧ J ≤ A ∧
      2*res S D A ≤ wt A ∧ wt A ≤ 2*(wt D+1-g-dim S) ∧
      slack S D g + wt I + wt J < wt A ∧
      loss S D (I+E) ≤ loss S D I + 1 ∧ I+E = I ⊔ A := by
  obtain ⟨E,he,heb,hw,hlt,hm,hl⟩ := P.isolate H hb hf hn
  obtain ⟨A,ha,hae,hv,his⟩ := H.minimum (add_nonneg P.pos he)
  have hwt := hf.bound H
  have hl' : I+E ≤ I+B := add_le_add_right heb I
  have hd := H.high
  have hdeg := H.deg
  have hj' : J ≤ A := hc A ha
    ((wt_mono (sup_le (hji.trans (le_add_of_nonneg_right he)) hae)).trans
      ((wt_mono hl').trans (by omega))) (hv.le.trans hlt.le)
  have hu : I+E = I ⊔ A := by
    have hle : I ⊔ A ≤ I+E := sup_le (le_add_of_nonneg_right he) hae
    have h₀ : 0 ≤ (I ⊔ A)-I := sub_nonneg.mpr le_sup_left
    have h₁ : (I ⊔ A)-I ≤ E := sub_le_iff_le_add'.mpr hle
    have h₂ : van S D (I+((I ⊔ A)-I)) < van S D I := by
      rw [add_sub_cancel]
      exact lt_of_le_of_lt (van_anti S D le_sup_right) (hv.le.trans_lt hlt)
    exact le_antisymm (by simpa using add_le_add_right (hm _ h₀ h₁ h₂) I) hle
  refine ⟨A,E,ha,he,heb,hae,hj',his,(wt_mono (hae.trans hl')).trans hwt,?_,hl,hu⟩
  have ht := wt_lattice I A
  rw [←hu,map_add] at ht
  have := wt_mono (le_inf hji hj')
  omega
end SquareRR
end

/-! ## Contradiction from the mixed product bound and the common support conclusion -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {g : ℕ}
variable {D I J A B E X : Divisor K F} {S : Space K F} {f : Dual K F}
variable [Infinite K]

lemma Fixed.contra (P : Fixed S D g I) (H : Setup S D g) (M : Mixed K F)
    (hf : Peak S D g (I+B) f) (hb : 0 ≤ B) (hn : B ≠ 0)
    (hj : 0 ≤ J) (hji : J ≤ I) (hje : van S D J = van S D I)
    (hj' : 2*res S D J ≤ wt J)
    (hc : ∀ A, 0 ≤ A → wt (J ⊔ A) ≤ 2*wt D-2*g → van S D A ≤ van S D I → J ≤ A)
    (hx : 0 ≤ X) (hxb : B ⊓ (J+X) = 0)
    (hs : Series (cut S (D-J)) (D-(J+X))) : False := by
  have C := H.gen.toCurve
  have hdeg := H.deg
  have hhigh := H.high
  have hwi := P.bound H
  have hwj := wt_mono hji
  have hwj' := wt_nonneg hj
  have hwx := wt_nonneg hx
  have htrim := P.trim_bound H M hj hji hje hj' hx hs
  obtain ⟨A,E,ha,he,heb,hae,hja,hi,haw,hlo,hl,_⟩ := P.pick H hf hb hn hj hji hc
  obtain ⟨Y,hy,hU⟩ := H.trim ha hi haw
  have hwy := wt_nonneg hy
  obtain ⟨Z,hz,hzx,hwz⟩ := subweight X hx (min (wt X) (slack S D g))
    (le_min hwx (by have := H.room;omega)) (min_le_left _ _)
  have hJZ := add_nonneg hj hz
  have hle : J+Z ≤ J+X := add_le_add_right hzx J
  have hbz : B ⊓ (J+Z) = 0 :=
    le_antisymm ((inf_le_inf_left B hle).trans hxb.le) (le_inf hb hJZ)
  obtain ⟨hbig,hloss⟩ := P.expand H hf hb hae he heb hJZ hbz (by rw [map_add];omega)
  have hp : cut S (D-J) * cut S (D-A) ≤ L (D+D-(A+(J+Z))) := by
    rw [show D+D-(A+(J+Z))=D-(J+Z)+(D-A) by abel]
    exact (mul_le_mul' (hs.sub.trans (L_mono (sub_le_sub_left hle D)))
      (show cut S (D-A) ≤ L (D-A) from inf_le_right)).trans (L_mul _ _)
  have hu := H.loss_prod (add_nonneg ha hJZ) hbig inf_le_left inf_le_left hp
  have hc' := P.cost H hj hji hje
  have hh : wt X ≤ slack S D g + wt I := by
    unfold slack
    omega
  have hs₁ : 3 ≤ dim (cut S (D-J)) := by unfold res at hj'; omega
  have hs₂ : wt (D-(J+X)) ≤ 2*dim (cut S (D-J))-4 := by
    rw [map_sub,map_add]
    unfold res at hj'
    omega
  have hm := M hs hU hs₁ hs₂ (by rw [map_sub,map_sub,map_add,map_add];omega)
  rw [map_sub,map_add] at hm
  rw [map_add,map_add] at hu
  unfold res at hi hc' htrim hj'
  unfold slack at hwz hlo
  unfold cut at *
  have hz' : wt X - wt Z ≤ dim S - dim (S ⊓ L (D-J)) := by
    rcases le_total (wt X) (4*dim S-2*wt D+2*↑g-4) with h|h
    · rw [min_eq_left h] at hwz
      have := H.series.fin C
      have := dim_mono (show (S ⊓ L (D-J)) ≤ S from inf_le_left)
      omega
    · rw [min_eq_right h] at hwz
      rcases le_total (2*dim S-wt D-4) (dim S - dim (S ⊓ L (D-J)) - 2) with h'|h'
      · rw [max_eq_right h'] at htrim; omega
      · rw [max_eq_left h'] at htrim; omega
  rcases le_total (wt D - (wt J + wt X) + dim (S ⊓ L (D-A))) (dim (S ⊓ L (D-J)) + 2 * dim (S ⊓ L (D-A)) - 2) with h|h
  · rw [min_eq_left h] at hm; omega
  · rw [min_eq_right h] at hm; omega

lemma Setup.all_held (H : Setup S D g) (M : Mixed K F) :
    ∃ R : Divisor K F, 0 ≤ R ∧ wt R ≤ 2*(wt D+1-g-dim S) ∧ L (D+D-R) ≤ S*S := by
  obtain ⟨I,P⟩ := H.fixed
  obtain ⟨J,hj,hji,hje,hj',hc⟩ := H.core P.pos
  obtain ⟨X,hx,hs⟩ := H.trim hj hj' ((wt_mono hji).trans (P.bound H))
  obtain ⟨B,f,hb,hxb,hf⟩ := P.avoid (J+X) (add_nonneg hj hx)
  have he : B = 0 := by
    by_contra hn
    exact P.contra H M hf hb hn hj hji hje hj' hc hx hxb hs
  subst B
  rw [add_zero] at hf
  refine ⟨I,P.pos,P.bound H,fun z hz => ?_⟩
  by_contra hn
  obtain ⟨u,hu,hq⟩ := exists_le_ker_of_notMem hn
  have h := H.tangent hf P.pos P.le (show Ann S u from hq)
  rw [sub_self,add_zero] at h
  exact hu (h hz)

lemma Setup.conclusion (H : Setup S D g) (M : Mixed K F) :
    HasGenus K F g ∧ ∃ E : Divisor K F, L E ≤ S*S ∧
      2*finrank K S + g ≤ finrank K (L E)+1 := by
  obtain ⟨R,_,hw,h⟩ := H.all_held M
  refine ⟨H.gen.hasGenus,D+D-R,h,?_⟩
  have hd := H.deg
  have hh := H.high
  have he := H.gen.dimL (D+D-R) (by rw [map_sub,map_add];omega)
  rw [map_sub,map_add] at he
  unfold dim at *
  omega

end SquareRR
end

/-! ## Constructing normalized places and proving the principal divisor formula -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule WithZero Polynomial IntermediateField
open scoped Classical
variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

def Line (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ x : F, Transcendental K x → FiniteDimensional K⟮x⟯ F

lemma val_rat (v : Valuation F Γ) [v.IsTrivialOn K] {x : F} (_hx : 1 < v x)
    (a : K⟮x⟯) (ha : a ≠ 0) :
    ∃ n : ℤ, ∀ (Γ' : Type*) [LinearOrderedCommGroupWithZero Γ'] (w : Valuation F Γ')
      [w.IsTrivialOn K], 1 < w x → w a = w x ^ n := by
  obtain ⟨p,q,he⟩ := (mem_adjoin_simple_iff K _).mp a.property
  have hn : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
  have hp : p ≠ 0 := by rintro rfl; simp at he; contradiction
  have hq : q ≠ 0 := by rintro rfl; simp at he; contradiction
  refine ⟨(p.natDegree:ℤ) - q.natDegree,?_⟩
  intro Γ' _ w _ hw
  rw [he,map_div₀,valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ hw hp,
    valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ hw hq,
    zpow_sub₀ (by exact (zero_lt_one.trans hw).ne'),zpow_natCast,zpow_natCast]

lemma top_pair {ι : Type*} [Fintype ι] [LinearOrder ι] (v : Valuation F Γ)
    (a : ι → F) (h : ∑ i, a i = 0) {k : ι} (hk : a k ≠ 0) :
    ∃ i j, i < j ∧ a i ≠ 0 ∧ a j ≠ 0 ∧ v (a i) = v (a j) := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (a i)) ⟨k,by simp⟩
  have hip := (pos_of_ne_zero (v.ne_zero_iff.mpr hk)).trans_le (hmax k (Finset.mem_univ _))
  have hi' := v.ne_zero_iff.mp hip.ne'
  by_cases ht : ∀ j ∈ Finset.univ \ {i}, v (a j) < v (a i)
  · have hc := v.map_sum_eq_of_lt hi ht
    rw [h,map_zero] at hc
    exact (hip.ne hc).elim
  push Not at ht
  obtain ⟨j,hj,hle⟩ := ht
  obtain ⟨hj,hne⟩ := Finset.mem_sdiff.mp hj
  have he := le_antisymm (hmax j hj) hle
  have hj' := v.ne_zero_iff.mp (he.trans_ne hip.ne')
  rcases lt_or_gt_of_ne (show j ≠ i by simpa using hne) with hl|hl
  · exact ⟨j,i,hl,hj',hi',he⟩
  · exact ⟨i,j,hl,hi',hj',he.symm⟩

lemma power_rel (v : Valuation F Γ) [v.IsTrivialOn K] {x : F} (hx : 1 < v x)
    [FiniteDimensional K⟮x⟯ F] {y : F} (hy : y ≠ 0) :
    ∃ n : ℤ, v y ^ (finrank K⟮x⟯ F).factorial = v x ^ n := by
  let d := finrank K⟮x⟯ F
  let f : Fin (d+1) → F := fun i => y ^ i.val
  have hn : ¬ LinearIndependent K⟮x⟯ f := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact Nat.not_succ_le_self d this
  obtain ⟨c,hc,k,hk⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨i,j,hlt,hi,hj,he⟩ := top_pair v _ hc
    (k := k) (smul_ne_zero hk (pow_ne_zero _ hy))
  have hi' : c i ≠ 0 := fun h => hi (by rw [h,zero_smul])
  have hj' : c j ≠ 0 := fun h => hj (by rw [h,zero_smul])
  obtain ⟨a,ha⟩ := val_rat v hx _ hi'
  obtain ⟨b,hb⟩ := val_rat v hx _ hj'
  change v ((c i:F)*y^i.val) = v ((c j:F)*y^j.val) at he
  rw [map_mul,map_mul,map_pow,map_pow,ha _ v hx,hb _ v hx] at he
  have he' : v y ^ (j.val-i.val) = v x ^ (a-b) := by
    rw [pow_sub₀ _ (v.ne_zero_iff.mpr hy) (show i.val ≤ j.val from Fin.le_of_lt hlt), ← div_eq_mul_inv, zpow_sub₀ (zero_lt_one.trans hx).ne',
      div_eq_div_iff (pow_ne_zero _ (v.ne_zero_iff.mpr hy)) (zpow_ne_zero _ (zero_lt_one.trans hx).ne'),
      mul_comm]
    exact he.symm
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (show 0 < j.val-i.val from Nat.sub_pos_of_lt hlt)
    (show j.val-i.val ≤ d by omega)
  refine ⟨(a-b)*m,?_⟩
  change v y ^ d.factorial = _
  rw [hm,pow_mul,he',zpow_mul,zpow_natCast]

end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField MonoidWithZeroHom
open Valuation.IsRankOneDiscrete
open scoped Classical
variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]

lemma normalize_val (H : Line K F) (v : Valuation F Γ) [hv : v.IsTrivialOn K]
    (hs : Function.Surjective v) {x : F} (hx : 1 < v x) :
    ∃ p : Place K F, 1 < p.val x := by
  have h0 := (zero_lt_one.trans hx).ne'
  have ht := Valuation.transcendental_of_ne_one K (v := v) x (v.ne_zero_iff.mp h0) hx.ne'
  have := H x ht
  let g : Γˣ := Units.mk0 (v x) h0
  let d := (finrank K⟮x⟯ F).factorial
  have hr : ∀ z : Γˣ, (powMonoidHom d) z ∈ Subgroup.zpowers g := by
    intro z
    obtain ⟨y,hy⟩ := hs z
    obtain ⟨n,hn⟩ := power_rel (K := K) v hx (y := y) (v.ne_zero_iff.mp (hy.trans_ne z.ne_zero))
    refine Subgroup.mem_zpowers_iff.mpr ⟨n,Units.ext ?_⟩
    change ((g ^ n : Γˣ) : Γ) = ((z ^ d : Γˣ) : Γ)
    rw [Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val,← hy]
    exact hn.symm
  have hcyc : IsCyclic Γˣ := isCyclic_of_injective ((powMonoidHom d).codRestrict _ hr)
    (fun _ _ h => pow_left_injective (Nat.factorial_pos _).ne' (congrArg Subtype.val h))
  have hx' : 1 < v.restrict x := by rw [← map_one v.restrict, v.restrict_lt_iff,map_one]; exact hx
  have hn : v.IsNontrivial := Valuation.IsNontrivial_iff_exists_one_lt.mpr ⟨_,hx⟩
  have : IsCyclic (valueGroup (.ofClass v)) := inferInstance
  let e := valueGroup₀_equiv_withZeroMulInt v
  have em : StrictMono e := valueGroup₀_equiv_withZeroMulInt_strictMono v
  let w := Valuation.map (.ofClass e) em.monotone v.restrict
  have he : ∀ a, w a = e (v.restrict a) := fun _ => rfl
  have hw : Function.Surjective w := e.surjective.comp (ValueGroup₀.restrict₀_surjective (.ofClass v))
  refine ⟨⟨w,hw,fun c hc => ?_⟩,?_⟩
  · have h1 : v.restrict (algebraMap K F c) = v.restrict 1 := by
      rw [v.restrict_inj,map_one,hv.eq_one c hc]
    rw [he,h1,map_one,map_one]
  · change 1 < w x
    rw [he, ← map_one e]
    exact em hx'
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField Polynomial
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]

lemma scalar_of_alg {x : F} (hx : IsAlgebraic K x) :
    x ∈ Set.range (algebraMap K F) := by
  have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  have he := mem_adjoin_simple_self K x
  rwa [eq_bot_of_isAlgClosed_of_isAlgebraic K⟮x⟯,IntermediateField.mem_bot] at he

lemma Line.pole (H : Line K F) {x : F} (hx : Transcendental K x) :
    ∃ p : Place K F, 1 < p.val x := by
  let R := (⊥ : IntermediateField K F).toSubfield.toSubring
  have hxr : x ∉ R := by
    intro h
    obtain ⟨a,rfl⟩ := (IntermediateField.mem_bot.mp (show x ∈ (⊥ : IntermediateField K F) from h))
    exact hx (isAlgebraic_algebraMap a)
  have hR : IsIntegrallyClosedIn R F := by
    apply Subring.isIntegrallyClosedIn_iff.mpr
    intro y hy
    change IsIntegral (↥(⊥ : IntermediateField K F)) y at hy
    exact scalar_of_alg (K := K) (hy.isAlgebraic.restrictScalars K)
  obtain ⟨B,hB,hxB⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxr
  have ht : B.valuation.IsTrivialOn K := by
    constructor
    intro c hc
    have h : ∀ a : K, B.valuation (algebraMap K F a) ≤ 1 :=
      fun a => (B.valuation_le_one_iff _).mpr (hB (show algebraMap K F a ∈ R from ⟨a,rfl⟩))
    apply le_antisymm (h _)
    have hi := h c⁻¹
    rw [map_inv₀,map_inv₀,inv_le_one₀ (pos_of_ne_zero (B.valuation.ne_zero_iff.mpr
      ((_root_.map_ne_zero (algebraMap K F)).mpr hc)))] at hi
    exact hi
  exact normalize_val H B.valuation B.valuation_surjective
    (lt_of_not_ge fun h => hxB ((B.valuation_le_one_iff _).mp h))

omit [IsAlgClosed K] in
lemma val_const (p : Place K F) (c : K) : p.val (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (p.property.2 c hc).le

lemma Line.residue_any {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (H : Line K F) (v : Valuation F Γ) [hvK : v.IsTrivialOn K]
    {z : F} (ht' : 1 < v z) (x : F) (h : v x = 1) :
    ∃ c : K, v (x-algebraMap K F c) < 1 := by
  have hconst (a : K) : v (algebraMap K F a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hvK.eq_one a ha).le
  by_contra! hn
  have ht : Transcendental K x := by
    intro ha
    obtain ⟨a,rfl⟩ := scalar_of_alg ha
    simpa using hn a
  have hu : ∀ c : K, v (x-algebraMap K F c) = 1 :=
    fun c => le_antisymm (v.map_sub_le h.le (hconst _)) (hn c)
  have he (r : K[X]) (hr : r ≠ 0) : v (aeval x r) = 1 := by
    nth_rw 1 [(IsAlgClosed.splits r).eq_prod_roots]
    rw [map_mul,map_mul,aeval_C,hvK.eq_one _ (leadingCoeff_ne_zero.mpr hr),one_mul]
    generalize r.roots = s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul,map_sub,aeval_X,
        aeval_C,hu,ih,one_mul]
  have hv : v.IsTrivialOn K⟮x⟯ := by
    constructor
    intro a ha
    obtain ⟨r,s,heq⟩ := (mem_adjoin_simple_iff K _).mp a.property
    have h0 : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
    have hr : r ≠ 0 := by rintro rfl; simp at heq; contradiction
    have hs : s ≠ 0 := by rintro rfl; simp at heq; contradiction
    change v (a : F) = 1
    rw [heq,map_div₀,he r hr,he s hs,div_one]
  have := H x ht
  exact (Valuation.transcendental_of_ne_one K⟮x⟯ (v := v) z
    (v.ne_zero_iff.mp (zero_lt_one.trans ht').ne') ht'.ne') (Algebra.IsAlgebraic.isAlgebraic z)

lemma Line.residue (H : Line K F) (p : Place K F) (x : F) (h : p.val x = 1) :
    ∃ c : K, p.val (x - algebraMap K F c) < 1 := by
  obtain ⟨z,hz⟩ := p.property.1 (exp 1)
  have ht' : 1 < p.val z := by rw [hz,← exp_zero,exp_lt_exp]; norm_num
  have : p.val.IsTrivialOn K := ⟨p.property.2⟩
  exact H.residue_any p.val ht' x h
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

abbrev ordP (p : Place K F) (x : F) := log (p.val x)
lemma exp_ordP (p : Place K F) {x : F} (h : x ≠ 0) : exp (ordP p x) = p.val x :=
  exp_log (p.val.ne_zero_iff.mpr h)
lemma ordP_pos (p : Place K F) {x : F} (h : 1 < p.val x) : 0 < ordP p x :=
  exp_lt_exp.mp (by rw [exp_zero,exp_ordP p (p.val.ne_zero_iff.mp (zero_lt_one.trans h).ne')];exact h)

lemma separate {p q : Place K F} (hne : p ≠ q) : ∃ x, p.val x ≤ 1 ∧ 1 < q.val x := by
  by_contra! h
  obtain ⟨t,ht⟩ := p.property.1 (exp 1)
  have ht0 := p.val.ne_zero_iff.mp (ht.trans_ne exp_pos.ne')
  have hut : 1 ≤ q.val t := by
    have hh : p.val t⁻¹ ≤ 1 := by rw [map_inv₀,ht,←exp_neg,←exp_zero,exp_le_exp];norm_num
    have := h _ hh
    rwa [map_inv₀,inv_le_one₀ (pos_of_ne_zero (q.val.ne_zero_iff.mpr ht0))] at this
  have hnt : 0 ≤ ordP q t := by
    apply exp_le_exp.mp
    rw [exp_zero,exp_ordP q ht0];exact hut
  have he (x : F) (hx : x ≠ 0) : ordP q x = ordP q t * ordP p x := by
    let y := x / t ^ ordP p x
    have hy0 : y ≠ 0 := div_ne_zero hx (zpow_ne_zero _ ht0)
    have hp : p.val y = 1 := by
      unfold y
      rw [map_div₀,map_zpow₀,ht,←exp_zsmul,zsmul_eq_mul, Int.cast_id,mul_one,exp_ordP p hx,
        div_self (p.val.ne_zero_iff.mpr hx)]
    have hq := h y⁻¹ (by rw [map_inv₀,hp,inv_one])
    rw [map_inv₀,inv_le_one₀ (pos_of_ne_zero (q.val.ne_zero_iff.mpr hy0))] at hq
    have he := le_antisymm (h y hp.le) hq
    change q.val (x/t^ordP p x) = 1 at he
    rw [map_div₀,div_eq_one_iff_eq (q.val.ne_zero_iff.mpr (zpow_ne_zero _ ht0)),map_zpow₀] at he
    unfold ordP at *
    rw [he,log_zpow,zsmul_eq_mul,Int.cast_id,mul_comm]
  obtain ⟨u,hu⟩ := q.property.1 (exp 1)
  have hu0 := q.val.ne_zero_iff.mp (hu.trans_ne exp_pos.ne')
  have h1 := Int.eq_one_of_mul_eq_one_right hnt ((he u hu0).symm.trans (by simp [ordP,hu]))
  apply hne
  apply Subtype.ext
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · rw [←exp_ordP p hx,←exp_ordP q hx,he x hx,h1,one_mul]

variable [Infinite K]
lemma clear_units (s : Finset (Place K F)) (x : F) :
    ∃ c : K, ∀ p ∈ s, 1 ≤ p.val (x - algebraMap K F c) := by
  let B (p : Place K F) := {c : K | p.val (x - algebraMap K F c) < 1}
  have hB (p : Place K F) : (B p).Subsingleton := by
    intro a ha b hb
    by_contra hn
    have hh := p.val.map_sub_le (le_max_left _ _ : p.val (x-algebraMap K F b) ≤
      max _ (p.val (x-algebraMap K F a))) (le_max_right _ _)
    rw [sub_sub_sub_cancel_left, ← map_sub, p.property.2 _ (sub_ne_zero.mpr hn)] at hh
    exact (max_lt hb ha).not_ge hh
  obtain ⟨c,hc⟩ := (s.finite_toSet.biUnion fun p _ => (hB p).finite).exists_notMem
  exact ⟨c,fun p hp => le_of_not_gt fun he => hc (Set.mem_iUnion₂.mpr ⟨p,hp,he⟩)⟩

lemma prescribe (p : Place K F) (s : Finset (Place K F)) (j : ℤ) :
    ∃ y, p.val y = exp j ∧ ∀ q ∈ s, q ≠ p → q.val y < 1 := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨y,hy⟩ := p.property.1 (exp j); exact ⟨y,hy,by simp⟩
  | @insert q s _ ih =>
    obtain ⟨y,hy,hys⟩ := ih
    by_cases h : q=p
    · subst q; exact ⟨y,hy,by simpa using fun r hr => hys r hr⟩
    obtain ⟨x,hx,hxq⟩ := separate (Ne.symm h)
    have hy0 := p.val.ne_zero_iff.mp (hy.trans_ne exp_pos.ne')
    let n := (ordP q y).toNat + 1
    have hg : max (q.val y) 1 < q.val (x^n) := by
      rw [map_pow]
      refine max_lt ?_ (one_lt_pow₀ hxq (Nat.succ_ne_zero _))
      rw [←exp_ordP q hy0, ←exp_ordP q (q.val.ne_zero_iff.mp (zero_lt_one.trans hxq).ne'), ←exp_nsmul,exp_lt_exp, nsmul_eq_mul]
      exact lt_of_lt_of_le (by unfold n;omega : ordP q y < (n:ℤ)) (le_mul_of_one_le_right (by omega) (ordP_pos q hxq))
    obtain ⟨c,hc⟩ := clear_units (insert p s) (x^n)
    let z := x^n-algebraMap K F c
    have hp : p.val z = 1 := le_antisymm
      (p.val.map_sub_le (by rw [map_pow];exact pow_le_one₀ zero_le hx) (val_const p c))
      (hc p (by simp))
    refine ⟨y/z,by rw [map_div₀,hp,div_one,hy],?_⟩
    intro r hr hne
    rw [map_div₀]
    rcases Finset.mem_insert.mp hr with rfl|hr
    · have hq : r.val z = r.val (x ^ n) := r.val.map_sub_eq_of_lt_left
        ((val_const r c).trans_lt ((le_max_right _ _).trans_lt hg))
      rw [hq,div_lt_one₀ (zero_lt_one.trans ((le_max_right _ _).trans_lt hg))]
      exact (le_max_left _ _).trans_lt hg
    · have h1 : 1 ≤ r.val z := hc r (by simp [hr])
      exact (div_lt_one₀ (zero_lt_one.trans_le h1)).mpr ((hys r hr hne).trans_le h1)
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Infinite K]
variable {x : F}

omit [Infinite K] in
lemma rational_ord (a : K⟮x⟯) :
    ∃ n : ℤ, ∀ p : Place K F, 1 < p.val x → a ≠ 0 → ordP p (a:F) = n * ordP p x := by
  by_cases h : ∃ p : Place K F, 1 < p.val x ∧ a ≠ 0
  · obtain ⟨p,hp,ha⟩ := h
    have hv : p.val.IsTrivialOn K := ⟨p.property.2⟩
    obtain ⟨n,hn⟩ := val_rat p.val hp a ha
    refine ⟨n,fun q hq _ => ?_⟩
    have hw : q.val.IsTrivialOn K := ⟨q.property.2⟩
    unfold ordP
    rw [hn _ _ hq,log_zpow,zsmul_eq_mul,Int.cast_id]
  · exact ⟨0,fun p hp ha => (h ⟨p,hp,ha⟩).elim⟩

omit [Infinite K] in
lemma ord_smul {p : Place K F} {a : K⟮x⟯} {y : F} (ha : a ≠ 0) (hy : y ≠ 0) :
    ordP p (a • y) = ordP p (a:F) + ordP p y := by
  change log (p.val ((a:F)*y)) = _
  rw [map_mul,log_mul (p.val.ne_zero_iff.mpr (fun h => ha (Subtype.ext h)))
    (p.val.ne_zero_iff.mpr hy)]

abbrev Jets (s : Finset (Place K F)) (x : F) :=
  (p : ↥s) × Fin (ordP p.val x).toNat

omit [Infinite K] in
lemma jets_ext {s : Finset (Place K F)} {i j : Jets s x} (h : i.1 = j.1)
    (hv : i.2.val = j.2.val) : i = j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change a = c at h
  subst c
  rw [show b = d from Fin.ext hv]

lemma fibre_bound (s : Finset (Place K F)) (hs : ∀ p ∈ s, 1 < p.val x)
    [FiniteDimensional K⟮x⟯ F] : ∑ p ∈ s, (ordP p x).toNat ≤ finrank K⟮x⟯ F := by
  choose y hy hy' using fun i : Jets s x => prescribe i.1.val s (i.2.val : ℤ)
  have hy0 (i : Jets s x) : y i ≠ 0 :=
    i.1.val.val.ne_zero_iff.mp ((hy i).trans_ne exp_pos.ne')
  have hbase (i : Jets s x) : ordP i.1.val (y i) = i.2.val := by
    rw [ordP,hy i,log_exp]
  have hind : LinearIndependent K⟮x⟯ y := by
    by_contra hn
    obtain ⟨c,hc,k,hk⟩ := Fintype.not_linearIndependent_iff.mp hn
    choose n hn using fun i => rational_ord (c i)
    let t := Finset.univ.filter fun i => c i ≠ 0
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image t n ⟨k,by simp [t,hk]⟩
    let u := t.filter fun i => n i = n a
    obtain ⟨i,hi,hj⟩ := Finset.exists_max_image u (fun j => j.2.val) ⟨a,by simp [u,ha]⟩
    obtain ⟨hit,hni⟩ := Finset.mem_filter.mp hi
    have hci := (Finset.mem_filter.mp hit).2
    let p := i.1.val
    have hp : 1 < p.val x := hs _ i.1.property
    have hne := p.val.ne_zero_iff.mpr (smul_ne_zero hci (hy0 i))
    suffices hv : p.val (∑ j, c j • y j) = p.val (c i • y i) by rw [hc,map_zero] at hv; exact hne hv.symm
    apply p.val.map_sum_eq_of_lt (j := i) (Finset.mem_univ _)
    intro j hji
    have hne' : j ≠ i := by simpa using hji
    by_cases hz : c j = 0
    · rw [hz,zero_smul,map_zero]; exact pos_of_ne_zero hne
    rw [←exp_ordP p (smul_ne_zero hz (hy0 j)),←exp_ordP p (smul_ne_zero hci (hy0 i)),
      exp_lt_exp,ord_smul hz (hy0 j),ord_smul hci (hy0 i),hn j p hp hz,hn i p hp hci]
    have hi' : ordP p (y i) = i.2.val := hbase i
    have hjt : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    have hnle : n j ≤ n i := (hmax j hjt).trans_eq hni.symm
    have hpos := ordP_pos p hp
    by_cases he : j.1 = i.1
    · have hj' : ordP p (y j) = j.2.val := by rw [show p = j.1.val from congrArg Subtype.val he.symm]; exact hbase j
      have hsize : (j.2.val:ℤ) < ordP p x := by
        have hm := j.2.isLt
        have hmp : ordP j.1.val x = ordP p x := by rw [he]
        rw [←hmp]
        omega
      rcases hnle.eq_or_lt with hn'|hn'
      · have hv := hj j (Finset.mem_filter.mpr ⟨hjt,hn'.trans hni⟩)
        have hneq : j.2.val ≠ i.2.val := by
          intro hv'
          apply hne'
          exact jets_ext he hv'
        rw [hn']; omega
      · have := mul_le_mul_of_nonneg_right (show n j + 1 ≤ n i by omega) hpos.le
        rw [add_mul,one_mul] at this
        omega
    · have hv : ordP p (y j) < 0 := exp_lt_exp.mp (by
        rw [exp_ordP p (hy0 j),exp_zero]
        exact hy' j p i.1.property (fun h => he (Subtype.ext h.symm)))
      have := mul_le_mul_of_nonneg_right hnle hpos.le
      omega
  have hc := hind.fintype_card_le_finrank
  rw [← Finset.sum_attach s (fun p => (ordP p x).toNat)]
  simpa [Jets,Fintype.card_sigma] using hc
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
variable {x : F}

lemma Line.poles (H : Line K F) (ht : Transcendental K x) :
    ∃ D : Divisor K F, 0 ≤ D ∧ wt D ≤ finrank K⟮x⟯ F ∧
      ∀ p, D p = max (ordP p x) 0 := by
  have := H x ht
  have hx : x ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  let T := {p : Place K F | 1 < p.val x}
  have hT : T.Finite := by
    by_contra hn
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hn (finrank K⟮x⟯ F+1)
    have hh : s.card ≤ ∑ p ∈ s, (ordP p x).toNat := by
      have eq : s.card = ∑ _ ∈ s, (1:ℕ) := by simp
      rw [eq]
      apply Finset.sum_le_sum
      intro p hp
      have := ordP_pos p (x := x) (hs hp)
      omega
    have := hh.trans (fibre_bound s (fun _ hp => hs hp) (x := x))
    omega
  let D := Finsupp.onFinset hT.toFinset (fun p => max (ordP p x) 0) (by
    intro p hp
    rw [Set.Finite.mem_toFinset]
    change 1 < p.val x
    rw [←exp_ordP p hx, ← exp_zero, exp_lt_exp]
    omega)
  refine ⟨D,fun p => le_max_right _ _,?_,fun _ => rfl⟩
  have hb := fibre_bound hT.toFinset (x := x) (fun p hp => (show p ∈ T from (hT.mem_toFinset).mp hp))
  change ∑ p ∈ D.support, D p ≤ _
  have hsub : D.support ⊆ hT.toFinset := by
    intro p hp
    rw [Set.Finite.mem_toFinset]
    change 1 < p.val x
    have hh : max (ordP p x) 0 ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [←exp_ordP p hx,←exp_zero,exp_lt_exp];omega
  have eq := Finsupp.sum_of_support_subset D hsub (fun _ a => a) (by simp)
  change D.sum (fun _ a => a) ≤ _
  rw [eq]
  apply le_trans _ (Int.ofNat_le.mpr hb)
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  change max (ordP i x) 0 ≤ _
  omega

lemma Line.effective (H : Line K F) {D : Divisor K F} (h : 0 ≤ D) :
    Module.Finite K (L D) ∧ (finrank K (L D) : ℤ) ≤ wt D + 1 := by
  have hd := wt_nonneg h
  induction hn : (wt D).toNat using Nat.strong_induction_on generalizing D with
  | h n ih =>
    rcases h.eq_or_lt with h|h
    · subst D
      have he : L (0 : Divisor K F) ≤ K ∙ (1:F) := by
        intro y hy
        by_cases ha : IsAlgebraic K y
        · obtain ⟨a,rfl⟩ := scalar_of_alg ha
          exact mem_span_singleton.mpr ⟨a,by simp [Algebra.smul_def]⟩
        · obtain ⟨p,hp⟩ := H.pole ha
          exact (hp.not_ge (by simpa using memL.mp hy p)).elim
      refine ⟨Module.Finite.of_injective (inclusion he) (inclusion_injective he),?_⟩
      have hh := finrank_mono he
      rw [finrank_span_singleton one_ne_zero] at hh
      simp;exact hh
    obtain ⟨p,hp⟩ := exists_pt h
    rw [zero_add] at hp
    have he := sub_nonneg.mpr hp
    have hw := wt_nonneg he
    obtain ⟨hfin,hb⟩ := ih _ (show (wt (D-pt p)).toNat < n by rw [map_sub,wt_pt] at hw ⊢;omega)
      he hw rfl
    rw [map_sub,wt_pt] at hb
    by_cases hl : L D ≤ L (D-pt p)
    · refine ⟨Module.Finite.of_injective (inclusion hl) (inclusion_injective hl),?_⟩
      have := finrank_mono hl; omega
    · change ¬ ∀ ⦃x⦄, x ∈ L D → x ∈ L (D-pt p) at hl
      push Not at hl
      obtain ⟨y,hy,hny⟩ := hl
      have hn : y ≠ 0 := by intro h;exact hny (h.symm ▸ Submodule.zero_mem _)
      rw [L_span_gen H.residue p y hy hny]
      refine ⟨inferInstance,?_⟩
      have heq := finrank_sup_add_finrank_inf_eq (L (D-pt p)) (K ∙ y)
      rw [finrank_span_singleton hn] at heq
      omega

end SquareRR
end

noncomputable section
namespace SquareRR
open Module WithZero IntermediateField Polynomial
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {x : F}
lemma powers_li (ht : Transcendental K x) :
    LinearIndependent K (fun j : ℕ => x ^ j) := by
  have h := (basisMonomials K).linearIndependent.map'
    (aeval x : K[X] →ₐ[K] F).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  simpa [Function.comp_def,coe_basisMonomials,← C_mul_X_pow_eq_monomial] using h

lemma blocks_li {ι : Type*} {b : ι → F} (ht : Transcendental K x)
    (hb : LinearIndependent K⟮x⟯ b) (n : ℕ) :
    LinearIndependent K (fun i : Fin n × ι => x ^ i.1.val * b i.2) := by
  let y : K⟮x⟯ := ⟨x,mem_adjoin_simple_self K x⟩
  have hy : Transcendental K y := by
    intro h
    exact ht (h.algHom (K⟮x⟯.val))
  have hh := (powers_li hy).comp (fun i : Fin n => i.val) Fin.val_injective
  exact linearIndependent_smul hh hb
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
variable {x : F} {D : Divisor K F}

lemma Line.bound (H : Line K F) (x : F) : ∃ A : Divisor K F, 0 ≤ A ∧ x ∈ L A := by
  by_cases hx : IsAlgebraic K x
  · obtain ⟨a,rfl⟩ := scalar_of_alg hx
    exact ⟨0,le_rfl,memL.mpr fun p => by simpa using val_const p a⟩
  obtain ⟨A,ha,_,hA⟩ := H.poles hx
  have hx0 : x ≠ 0 := by rintro rfl;exact hx isAlgebraic_zero
  refine ⟨A,ha,memL.mpr fun p => ?_⟩
  rw [←exp_ordP p hx0,exp_le_exp,hA];exact le_max_left _ _

lemma Line.common (H : Line K F) (s : Finset F) :
    ∃ A : Divisor K F, 0 ≤ A ∧ ∀ x ∈ s, x ∈ L A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | insert a s _ ih =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨B,hb,hB⟩ := H.bound a
    refine ⟨A ⊔ B,ha.trans le_sup_left,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact L_mono le_sup_right hB
    · exact L_mono le_sup_left (hA x hx)

omit [IsAlgClosed K] in
lemma L_power (_h : 0 ≤ D) (hx : x ∈ L D) (n : ℕ) : x^n ∈ L (n • D) := by
  induction n with
  | zero => simp; exact memL.mpr fun _ => by simp
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact L_mul _ _ (mul_mem_mul ih hx)

omit [IsAlgClosed K] in
lemma rate_le {a b c : ℤ} (h : ∀ n : ℕ, n*a ≤ n*b+c) : a ≤ b := by
  by_contra! hn
  let n := c.toNat + 1
  have ht := mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) (Int.natCast_nonneg n)
  have := h n
  rw [mul_add,mul_one] at ht
  unfold n at *
  omega

lemma Line.growth (H : Line K F) (h : 0 ≤ D) (hx : x ∈ L D) (ht : Transcendental K x) :
    (finrank K⟮x⟯ F : ℤ) ≤ wt D := by
  have := H x ht
  let b := finBasis K⟮x⟯ F
  obtain ⟨A,ha,hA⟩ := H.common (Finset.univ.image b)
  apply rate_le (c := wt A + 1)
  intro n
  have hh := blocks_li ht b.linearIndependent n
  have hl : span K (Set.range (fun i : Fin n × Fin (finrank K⟮x⟯ F) => x^i.1.val * b i.2)) ≤
      L (n • D + A) := by
    apply span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    have hle : i.val • D ≤ n • D := nsmul_le_nsmul_left h i.isLt.le
    exact L_mul _ _ (mul_mem_mul (L_mono hle (L_power h hx i.val))
      (hA _ (Finset.mem_image.mpr ⟨j,by simp,rfl⟩)))
  obtain ⟨hfin,hb⟩ := H.effective (add_nonneg (nsmul_nonneg h n) ha)
  have hc := finrank_mono hl
  rw [finrank_span_eq_card hh,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  rw [map_add,map_nsmul,nsmul_eq_mul] at hb
  have hl' := Int.ofNat_le.mpr hc
  rw [Int.natCast_mul] at hl'
  omega
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
variable {x : F}

lemma Line.degree (H : Line K F) (ht : Transcendental K x) :
    ∃ D : Divisor K F, 0 ≤ D ∧ wt D = finrank K⟮x⟯ F ∧ ∀ p, D p = max (ordP p x) 0 := by
  obtain ⟨D,hd,hl,hD⟩ := H.poles ht
  refine ⟨D,hd,le_antisymm hl (H.growth hd ?_ ht),hD⟩
  have hx : x ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  exact memL.mpr fun p => by rw [←exp_ordP p hx,exp_le_exp,hD];exact le_max_left _ _

lemma Line.curve (H : Line K F) (hne : ¬ Function.Surjective (algebraMap K F)) :
    Curve K F := by
  refine ⟨?_,?_,H.residue⟩
  · unfold Function.Surjective at hne
    push Not at hne
    obtain ⟨y,hy⟩ := hne
    have ht : Transcendental K y := fun ha => by
      obtain ⟨a,he⟩ := scalar_of_alg ha
      exact hy a he
    obtain ⟨p,_⟩ := H.pole ht
    exact ⟨p⟩
  intro y hy
  by_cases ht : IsAlgebraic K y
  · obtain ⟨a,rfl⟩ := scalar_of_alg ht
    have ha := (_root_.map_ne_zero _).mp hy
    exact ⟨0,map_zero _,fun p => by simp [p.property.2 a ha]⟩
  have hi : Transcendental K y⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨D,_,hd,hD⟩ := H.degree ht
  obtain ⟨E,_,he,hE⟩ := H.degree hi
  have heq : K⟮y⁻¹⟯ = K⟮y⟯ := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · exact inv_mem (mem_adjoin_simple_self K y)
    · simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)
  refine ⟨D-E,by rw [map_sub,hd,he,heq,sub_self],fun p => ?_⟩
  rw [Finsupp.sub_apply,hD,hE,←exp_ordP p hy]
  apply congrArg exp
  have hv : ordP p y⁻¹ = -ordP p y := by rw [ordP,map_inv₀,log_inv]
  omega
end SquareRR
end

/-! ## A linear Dyson transform -/

namespace SquareRR
open Module Submodule
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- No nontrivial scalar stabilizers of proper finite-dimensional spaces. -/
def Prim (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ P : Submodule K F, Module.Finite K P → P ≠ ⊥ → P ≠ ⊤ →
    ∀ u : F, (∀ x ∈ P, x * u ∈ P) → u ∈ (1 : Submodule K F)

lemma dyson (hp : Prim K F) (C : Submodule K F) [Module.Finite K C]
    (hc : C ≠ ⊤) (A B : Submodule K F) [Module.Finite K A] [Module.Finite K B]
    (ha : A ≠ ⊥) (hb : (1 : F) ∈ B) (hm : A * B ≤ C) :
    finrank K A + finrank K B ≤ finrank K C + 1 := by
  classical
  induction n : finrank K B using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    have hAC : A ≤ C := fun a h => by simpa using hm (mul_mem_mul h hb)
    by_cases hs : ∀ x ∈ A, ∀ b ∈ B, x*b ∈ A
    · have hB : B ≤ K ∙ (1:F) := by
        intro b h
        obtain ⟨c,rfl⟩ := Submodule.mem_one.mp
          (hp A inferInstance ha (ne_top_of_le_ne_top hc hAC) b (fun a ha => hs a ha b h))
        exact Submodule.mem_span_singleton.mpr ⟨c, by simp [Algebra.smul_def]⟩
      have hr := Submodule.finrank_mono hB
      rw [finrank_span_singleton (one_ne_zero : (1:F) ≠ 0)] at hr
      exact add_le_add (Submodule.finrank_mono hAC) (n ▸ hr)
    push Not at hs
    obtain ⟨x,hx,b,hb',hn⟩ := hs
    have hx0 : x ≠ 0 := by rintro rfl; simp at hn
    let e := LinearEquiv.ofBijective (LinearMap.mulLeft K x)
      ⟨fun _ _ h => mul_left_cancel₀ hx0 h, fun u => ⟨u/x, mul_div_cancel₀ u hx0⟩⟩
    let B' := B ⊓ A.comap e.toLinearMap
    let A' := A ⊔ B.map e.toLinearMap
    have hlt : B' < B := lt_of_le_not_ge inf_le_left fun h => hn (h hb').2
    have : Module.Finite K B' := Module.Finite.of_injective (inclusion hlt.le) (inclusion_injective hlt.le)
    have h1 : (1:F) ∈ B' := ⟨hb, by change x*1 ∈ A; simpa using hx⟩
    have ha' : A' ≠ ⊥ := ne_bot_of_le_ne_bot ha le_sup_left
    have hm' : A' * B' ≤ C := by
      apply mul_le.mpr
      intro a h y hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hv
      rw [add_mul]
      apply C.add_mem (hm (mul_mem_mul hu hy.1))
      change x*z*y ∈ C
      rw [mul_right_comm]
      exact hm (mul_mem_mul (show x*y ∈ A from hy.2) hz)
    have hdim : finrank K A' + finrank K B' = finrank K A + finrank K B := by
      have he : B'.map e.toLinearMap = A ⊓ B.map e.toLinearMap := by
        unfold B'
        rw [Submodule.map_inf _ e.injective, map_comap_eq,
          LinearEquiv.range, top_inf_eq, inf_comm]
      rw [← e.finrank_map_eq B', he, ← e.finrank_map_eq B]
      exact finrank_sup_add_finrank_inf_eq _ _
    have hrec := ih (finrank K B') ((Submodule.finrank_lt_finrank_of_lt hlt).trans_eq n)
        A' B' ha' h1 hm' rfl
    omega

open IntermediateField in
lemma primitive_of_no_mid (h : ∀ u : F, IsIntegral K u → K⟮u⟯ = ⊥ ∨ K⟮u⟯ = ⊤) :
    Prim K F := by
  intro P hf hp ht u hu
  have hi : IsIntegral K u := isIntegral_of_smul_mem_submodule P hp
    (Module.Finite.iff_fg.mp hf) u (fun a ha => by simpa [mul_comm] using hu a ha)
  rcases h u hi with h0|h1
  · have he := mem_adjoin_simple_self K u
    rw [h0, IntermediateField.mem_bot] at he
    exact Submodule.mem_one.mpr he
  · exfalso
    apply ht
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    apply top_unique
    intro z _
    have hz : z / x ∈ Algebra.adjoin K ({u} : Set F) := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,h1]
      exact Set.mem_univ _
    have H : ∀ a ∈ P, a * (z/x) ∈ P := by
      generalize z / x = y at hz ⊢
      induction hz using Algebra.adjoin_induction with
      | mem a ha => obtain rfl := Set.mem_singleton_iff.mp ha; exact hu
      | algebraMap r =>
        intro a ha
        simpa [Algebra.smul_def,mul_comm] using P.smul_mem r ha
      | add y w _ _ hy hw =>
        intro a ha
        rw [mul_add]
        exact P.add_mem (hy a ha) (hw a ha)
      | mul y w _ _ hy hw =>
        intro a ha
        rw [← mul_assoc]
        exact hw _ (hy a ha)
    simpa [mul_div_cancel₀ _ hne] using H x hx

open IntermediateField in
lemma primitive_algClosed [IsAlgClosed K] : Prim K F := by
  apply primitive_of_no_mid
  intro u hu
  have : FiniteDimensional K K⟮u⟯ := adjoin.finiteDimensional hu
  exact Or.inl (eq_bot_of_isAlgClosed_of_isAlgebraic _)
end SquareRR

noncomputable section
namespace SquareRR
open Module Submodule IntermediateField
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma fin_product (A B : Submodule K F) [Module.Finite K A] [Module.Finite K B] :
    Module.Finite K (A*B) := Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp (inferInstance : Module.Finite K A)).mul
      (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B)))

def times (K : Type*) [Field K] [Algebra K F] (s : F) (hs : s ≠ 0) : F ≃ₗ[K] F :=
  LinearEquiv.ofBijective (LinearMap.mulLeft K s)
    ⟨fun _ _ h => mul_left_cancel₀ hs h, fun y => ⟨y/s,mul_div_cancel₀ _ hs⟩⟩

lemma prod_lower (hp : Prim K F) {A B C : Submodule K F}
    [Module.Finite K A] [Module.Finite K B] [Module.Finite K C]
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) (hm : A * B ≤ C) (hc : C ≠ ⊤) :
    finrank K A + finrank K B ≤ finrank K C + 1 := by
  obtain ⟨b,hb,hne⟩ := exists_mem_ne_zero_of_ne_bot hb
  let e := times K b⁻¹ (inv_ne_zero hne)
  have hn : C.map e.toLinearMap ≠ ⊤ := by
    intro h
    apply hc
    apply top_unique
    intro z _
    obtain ⟨a,ha,hz⟩ := mem_map.mp (show e z ∈ C.map e.toLinearMap by rw [h];trivial)
    exact (show a = z from e.injective hz) ▸ ha
  have h₁ : (1:F) ∈ B.map e.toLinearMap := mem_map.mpr ⟨b,hb,inv_mul_cancel₀ hne⟩
  have h₂ : A * B.map e.toLinearMap ≤ C.map e.toLinearMap := by
    apply mul_le.mpr
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨x*z,hm (mul_mem_mul hx hz),mul_left_comm _ _ _⟩
  rw [← e.finrank_map_eq B, ← e.finrank_map_eq C]
  exact dyson hp _ hn A _ ha h₁ h₂

lemma alg_prod [IsAlgClosed K] {A B C : Submodule K F}
    [Module.Finite K A] [Module.Finite K B] [Module.Finite K C]
    (ha : A ≠ ⊥) (hb : B ≠ ⊥) (hm : A * B ≤ C) :
    finrank K A + finrank K B ≤ finrank K C + 1 := by
  by_cases ht : C = ⊤
  · subst C
    have : Module.Finite K F := Module.Finite.of_surjective
      (⊤ : Submodule K F).subtype (by intro y; exact ⟨⟨y,trivial⟩,rfl⟩)
    have he : (⊤ : Submodule K F) ≤ K ∙ (1:F) := by
      intro x _
      obtain ⟨c,he⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2 x
      exact mem_span_singleton.mpr ⟨c,by simpa [Algebra.smul_def] using he⟩
    have hh := finrank_mono he
    rw [finrank_span_singleton one_ne_zero] at hh
    exact add_le_add (finrank_mono le_top) ((finrank_mono le_top).trans hh)
  exact prod_lower primitive_algClosed ha hb hm ht
end SquareRR
end

/-! ## Growth in a valuation filtration and reduction to transcendence degree one -/

namespace SquareRR
open Finset
open scoped Classical
variable {G : Type*} [CommGroup G]

def Tri (A : Finset G) (a : G → ℤ) :=
  (∀ i ∈ A, 0 < a i) ∧ 2 ≤ A.card ∧ ∃ i ∈ A, 2 ≤ a i

def Sums (A B : Finset G) (a b : G → ℤ) :=
  (∀ i ∈ B, 0 ≤ b i) ∧ ∀ i ∈ A, ∀ j ∈ A, i*j ∈ B ∧ a i + a j ≤ b (i*j)+1

noncomputable def down (a : G → ℤ) (x : G) := fun j => a j - if j = x then 1 else 0

omit [CommGroup G] in
lemma sum_down {A : Finset G} (a : G → ℤ) {x : G} (hx : x ∈ A) :
    ∑ i ∈ A, down a x i = ∑ i ∈ A, a i - 1 := by
  simp [down,sum_sub_distrib,hx]

omit [CommGroup G] in
lemma sum_min {A : Finset G} {a : G → ℤ} (ha : ∀ i ∈ A, 0 < a i) :
    0 ≤ ∑ i ∈ A, a i := sum_nonneg fun i hi => (ha i hi).le

lemma two_layers [LinearOrder G] [IsOrderedMonoid G]
    {A B : Finset G} {a b : G → ℤ} (h : Sums A B a b) (hc : A.card = 2) :
    3 * ∑ i ∈ A, a i ≤ ∑ i ∈ B, b i + 3 := by
  obtain ⟨x,y,hxy,hA⟩ := card_eq_two.mp hc
  have hx : x ∈ A := by simp [hA]
  have hy : y ∈ A := by simp [hA]
  obtain ⟨hu,hu'⟩ := h.2 x hx x hx
  obtain ⟨hv,hv'⟩ := h.2 x hx y hy
  obtain ⟨hw,hw'⟩ := h.2 y hy y hy
  have he : x*x ≠ y*y := by
    rcases lt_or_gt_of_ne hxy with hh|hh
    · exact (mul_lt_mul_of_lt_of_lt hh hh).ne
    · exact (mul_lt_mul_of_lt_of_lt hh hh).ne'
  have ht := sum_le_sum_of_subset_of_nonneg
    (show ({x*x,x*y,y*y} : Finset G) ⊆ B by intro i hi; simp at hi;rcases hi with rfl|rfl|rfl <;> assumption)
    (f := b) (fun i hi _ => h.1 i hi)
  simp [hxy,he,hA] at ht ⊢
  omega

def CountStep (A B : Finset G) (a b : G → ℤ) :=
  ∀ (X : Finset G) (c d : G → ℤ), Tri X c → Sums X B c d →
    ∑ i ∈ X, c i = ∑ i ∈ A, a i - 1 → ∑ i ∈ B, d i = ∑ i ∈ B, b i - 3 →
    3 * ∑ i ∈ A, a i ≤ ∑ i ∈ B, b i + 3

variable [LinearOrder G] [IsOrderedMonoid G]
variable {A B : Finset G} {a b : G → ℤ} {x y : G}

lemma first_products (hx : ∀ i ∈ A, x ≤ i)
    (hy : ∀ i ∈ A, i ≠ x → y ≤ i) (hxy : x < y)
    {i j : G} (hi : i ∈ A) (hj : j ∈ A) :
    (i*j = x*x → i = x ∧ j = x) ∧ (i*j = x*y → i=x ∨ j=x) := by
  have hi' := hx i hi
  have hj' := hx j hj
  constructor
  · intro he
    constructor
    · by_contra hn
      exact (mul_lt_mul_of_lt_of_le (hi'.lt_of_ne (Ne.symm hn)) hj').ne he.symm
    · by_contra hn
      exact (mul_lt_mul_of_le_of_lt hi' (hj'.lt_of_ne (Ne.symm hn))).ne he.symm
  · intro he
    by_contra! hn
    exact (mul_lt_mul_of_lt_of_le (hxy.trans_le (hy i hi hn.1)) (hy j hj hn.2)).ne he.symm

lemma thick (ha : Tri A a) (hb : Sums A B a b) (recH : CountStep A B a b)
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) (hmin : ∀ i ∈ A, x ≤ i)
    (hmin' : ∀ i ∈ A, i ≠ x → y ≤ i) (hth : 2 ≤ a x)
    (hz : ∃ z ∈ A, x < z ∧ 2 ≤ a z) :
    3 * ∑ i ∈ A, a i ≤ ∑ i ∈ B, b i + 3 := by
  obtain ⟨z,hz,hxz,hzz⟩ := hz
  obtain ⟨hu,hu'⟩ := hb.2 x hx x hx
  obtain ⟨hv,hv'⟩ := hb.2 x hx y hy
  have hne : x*x ≠ x*y := (mul_lt_mul_right hxy x).ne
  apply recH A (down a x) (down (down (down b (x*x)) (x*x)) (x*y))
  · refine ⟨fun i hi => ?_,ha.2.1,z,hz,by simp [down,hxz.ne',hzz]⟩
    have := ha.1 i hi
    unfold down;split <;> grind
  · constructor
    · intro i hi
      have := hb.1 i hi
      have := ha.1 y hy
      unfold down;split_ifs <;> grind
    intro i hi j hj
    obtain ⟨ht,ht'⟩ := hb.2 i hi j hj
    have := first_products hmin hmin' hxy hi hj
    refine ⟨ht,?_⟩
    unfold down;split_ifs <;> grind
  · exact sum_down _ hx
  · rw [sum_down _ hv,sum_down _ hu,sum_down _ hu];omega
end SquareRR

namespace SquareRR
open Finset
open scoped Classical
variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
variable {A B : Finset G} {a b : G → ℤ} {x y : G}

lemma thin (ha : Tri A a) (hb : Sums A B a b) (recH : CountStep A B a b)
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) (hmin : ∀ i ∈ A, x ≤ i)
    (hmin' : ∀ i ∈ A, i ≠ x → y ≤ i) (hth : a x = 1) (hc : 3 ≤ A.card) :
    3 * ∑ i ∈ A, a i ≤ ∑ i ∈ B, b i + 3 := by
  let R := A.filter fun i => 2 ≤ a i
  obtain ⟨w,hw,hw'⟩ := ha.2.2
  have hr : R.Nonempty := ⟨w,mem_filter.mpr ⟨hw,hw'⟩⟩
  let z := R.min' hr
  obtain ⟨hz,hzz⟩ := mem_filter.mp (min'_mem R hr)
  change z ∈ A at hz
  change 2 ≤ a z at hzz
  have hxz := (hmin z hz).lt_of_ne (by intro h;rw [h] at hth;omega)
  obtain ⟨hu,hu'⟩ := hb.2 x hx x hx
  obtain ⟨hv,hv'⟩ := hb.2 x hx y hy
  obtain ⟨ht,ht'⟩ := hb.2 x hx z hz
  have hne : x*x ≠ x*y := (mul_lt_mul_right hxy x).ne
  have hne' : x*x ≠ x*z := (mul_lt_mul_right hxz x).ne
  apply recH (A.erase x) a (down (down (down b (x*x)) (x*y)) (x*z))
  · refine ⟨fun i hi => ha.1 i (mem_erase.mp hi).2,?_,z,mem_erase.mpr ⟨hxz.ne',hz⟩,hzz⟩
    rw [card_erase_of_mem hx];omega
  · constructor
    · intro i hi
      have := hb.1 i hi
      have := ha.1 y hy
      unfold down;split_ifs <;> grind
    intro i hi j hj
    obtain ⟨hi',hi⟩ := mem_erase.mp hi
    obtain ⟨hj',hj⟩ := mem_erase.mp hj
    obtain ⟨hp,hp'⟩ := hb.2 i hi j hj
    obtain ⟨hne₁,hne₂⟩ := first_products hmin hmin' hxy hi hj
    have h₁ : i*j ≠ x*x := fun h => hi' (hne₁ h).1
    have h₂ : i*j ≠ x*y := fun h => (hne₂ h).elim hi' hj'
    refine ⟨hp,?_⟩
    simp only [down,if_neg h₁,if_neg h₂,sub_zero]
    split
    next he =>
      have hi₀ : a i < 2 := lt_of_not_ge fun hm =>
        (mul_lt_mul_of_lt_of_le (hxy.trans_le (hmin' j hj hj'))
          (show z ≤ i from min'_le R _ (mem_filter.mpr ⟨hi,hm⟩))).ne
          (by rw [mul_comm j i,he])
      have hj₀ : a j < 2 := lt_of_not_ge fun hm =>
        (mul_lt_mul_of_lt_of_le (hxy.trans_le (hmin' i hi hi'))
          (show z ≤ j from min'_le R _ (mem_filter.mpr ⟨hj,hm⟩))).ne he.symm
      rw [he]; omega
    · omega
  · have := add_sum_erase A a hx; omega
  · rw [sum_down _ ht,sum_down _ hv,sum_down _ hu];omega
end SquareRR

namespace SquareRR
open Finset
open scoped Classical
variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
variable {A B : Finset G} {a b : G → ℤ}

lemma peel (ha : Tri A a) (hb : Sums A B a b) (recH : CountStep A B a b)
    (hc : 3 ≤ A.card) {z w : G} (hz : z ∈ A) (hzz : 2 ≤ a z) (hw : w ∈ A)
    (hwz : w < z) :
    3 * ∑ i ∈ A, a i ≤ ∑ i ∈ B, b i + 3 := by
  let x := A.min' ⟨w,hw⟩
  have hx : x ∈ A := min'_mem _ _
  have hmin : ∀ i ∈ A, x ≤ i := fun i hi => min'_le _ _ hi
  have hxz := (hmin _ hw).trans_lt hwz
  have he : (A.erase x).Nonempty := ⟨z,mem_erase.mpr ⟨hxz.ne',hz⟩⟩
  let y := (A.erase x).min' he
  obtain ⟨hne,hy⟩ := mem_erase.mp (show y ∈ A.erase x from min'_mem _ _)
  have hmin' : ∀ i ∈ A, i ≠ x → y ≤ i :=
    fun i hi h => min'_le _ _ (mem_erase.mpr ⟨h,hi⟩)
  have hxy := (hmin _ hy).lt_of_ne hne.symm
  by_cases h : 2 ≤ a x
  · exact thick ha hb recH hx hy hxy hmin hmin' h ⟨z,hz,hxz,hzz⟩
  · exact thin ha hb recH hx hy hxy hmin hmin' (by have := ha.1 _ hx;omega) hc

lemma triple (ha : Tri A a) (hb : Sums A B a b) :
    3 * ∑ i ∈ A, a i ≤ ∑ i ∈ B, b i + 3 := by
  induction he : (∑ i ∈ A, a i).toNat using Nat.strong_induction_on generalizing A a b with
  | h n ih =>
    have hh : CountStep A B a b := by
      intro X c d hc hd he' hh
      have h0 := sum_min hc.1
      have := ih _ (show (∑ i ∈ X, c i).toNat < n by omega) hc hd rfl
      omega
    rcases ha.2.1.eq_or_lt with hs|hs
    · exact two_layers hb hs.symm
    obtain ⟨z,hz,hzz⟩ := ha.2.2
    obtain ⟨w,hw,hne⟩ := exists_mem_ne (show 1 < A.card by omega) z
    rcases lt_or_gt_of_ne hne with h|h
    · exact peel ha hb hh hs hz hzz hw h
    · exact peel (G := Gᵒᵈ) ha hb hh hs hz hzz hw h
end SquareRR

noncomputable section
namespace SquareRR
open Module Submodule
open scoped Classical
variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ) [hv : v.IsTrivialOn K] (S : Submodule K F)

def upto (r : Γˣ) : Submodule K F where
  carrier := {x | x ∈ S ∧ v x ≤ r.val}
  zero_mem' := ⟨zero_mem _,by simp⟩
  add_mem' hx hy := ⟨S.add_mem hx.1 hy.1,v.map_add_le hx.2 hy.2⟩
  smul_mem' c x hx := by
    refine ⟨S.smul_mem c hx.1,?_⟩
    by_cases hc : c=0
    · simp [hc]
    rw [Algebra.smul_def,map_mul,hv.eq_one c hc,one_mul];exact hx.2

def deep (r : Γˣ) : Submodule K F where
  carrier := {x | x ∈ S ∧ v x < r.val}
  zero_mem' := ⟨zero_mem _,by rw [map_zero];exact pos_of_ne_zero r.ne_zero⟩
  add_mem' hx hy := ⟨S.add_mem hx.1 hy.1,(v.map_add_le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hx.2 hy.2)⟩
  smul_mem' c x hx := by
    refine ⟨S.smul_mem c hx.1,?_⟩
    by_cases hc : c=0
    · rw [hc,zero_smul,map_zero]; exact pos_of_ne_zero r.ne_zero
    rw [Algebra.smul_def,map_mul,hv.eq_one c hc,one_mul];exact hx.2

def hits (r : Γˣ) := ∃ x ∈ S, v x = r.val
def jump (r : Γˣ) : ℤ := finrank K (upto v S r) - (finrank K (deep v S r) : ℤ)

lemma upto_le (r : Γˣ) : upto v S r ≤ S := fun _ h => h.1
lemma deep_le (r : Γˣ) : deep v S r ≤ upto v S r := fun _ h => ⟨h.1,h.2.le⟩
variable [Module.Finite K S]
instance fin_upto (r : Γˣ) : Module.Finite K (upto v S r) :=
  Module.Finite.of_injective (inclusion (upto_le v S r)) (inclusion_injective _)
instance fin_deep (r : Γˣ) : Module.Finite K (deep v S r) :=
  Module.Finite.of_injective (inclusion (deep_le v S r)) (inclusion_injective _)

lemma hit_pos (r : Γˣ) (h : hits v S r) : 0 < jump v S r := by
  obtain ⟨x,hx,he⟩ := h
  have hl : deep v S r < upto v S r := lt_of_le_not_ge (deep_le _ _ _)
    fun hc => (hc (show x ∈ upto v S r from ⟨hx,he.le⟩)).2.ne he
  exact sub_pos.mpr (Int.ofNat_lt.mpr (finrank_lt_finrank_of_lt hl))

open Finset
lemma levels : ∃ A : Finset Γˣ, (∀ r, r ∈ A ↔ hits v S r) ∧
    ∑ r ∈ A, jump v S r = finrank K S := by
  have hf : {r | hits v S r}.Finite := by
    refine Set.Finite.of_injOn (t := Set.Iic (finrank K S)) (f := fun r => finrank K (upto v S r))
      (fun {r} _ => finrank_mono (upto_le v S r)) ?_
      (Set.finite_Iic _)
    have hl {r s : Γˣ} (h : r < s) (hs : hits v S s) :
        finrank K (upto v S r) < finrank K (upto v S s) := by
      have hh : upto v S r ≤ deep v S s :=
        fun _ hx => ⟨hx.1,hx.2.trans_lt (Units.val_lt_val.mpr h)⟩
      have hh' := finrank_mono hh
      have ht := hit_pos v S s hs
      unfold jump at ht
      omega
    intro r hr s hs he
    exact le_antisymm (le_of_not_gt fun h => (hl h hr).ne he.symm) (le_of_not_gt fun h => (hl h hs).ne he)
  let A := hf.toFinset
  have ha : ∀ r, r ∈ A ↔ hits v S r := fun _ => hf.mem_toFinset
  have key (B : Finset Γˣ) (hb : B ⊆ A) (U : Submodule K F) (hu : U ≤ S)
      (he : ∀ x ∈ S, ∀ r : Γˣ, v x = r.val → (x ∈ U ↔ r ∈ B)) :
      ∑ r ∈ B, jump v S r = finrank K U := by
    induction B using Finset.strongInductionOn generalizing U with
    | _ B ih =>
      by_cases hB : B.Nonempty
      · let r := B.max' hB
        have hr : r ∈ B := max'_mem B hB
        have hu' : U = upto v S r := by
          ext x
          by_cases hx : x = 0
          · simp [hx]
          let t := Units.mk0 (v x) (v.ne_zero_iff.mpr hx)
          refine ⟨fun h => ⟨hu h,Units.val_le_val.mpr (show t ≤ r from le_max' _ _ ((he x (hu h) t rfl).mp h))⟩,?_⟩
          intro h
          apply (he x h.1 t rfl).mpr
          rcases (show t ≤ r from h.2).eq_or_lt with ht|ht
          · exact ht.symm ▸ hr
          · by_contra hn
            obtain ⟨y,hy,hvy⟩ := (ha r).mp (hb hr)
            have hh := U.sub_mem ((he (x+y) (S.add_mem h.1 hy) r
              ((v.map_add_eq_of_lt_right (show v x < v y by rw [hvy];exact ht)).trans hvy)).mpr hr)
              ((he y hy r hvy).mpr hr)
            exact hn ((he x h.1 t rfl).mp (by simpa using hh))
        have he' : ∀ x ∈ S, ∀ t : Γˣ, v x = t.val → (x ∈ deep v S r ↔ t ∈ B.erase r) := by
          intro x hx t ht
          have ht' := he x hx t ht
          rw [hu'] at ht'
          rw [Finset.mem_erase,←ht']
          change (x ∈ S ∧ v x < r.val) ↔ t ≠ r ∧ (x ∈ S ∧ v x ≤ r.val)
          simp only [ht,hx,true_and,Units.val_lt_val,Units.val_le_val]
          exact lt_iff_le_and_ne.trans and_comm
        have hh := ih (B.erase r) (erase_ssubset hr) ((erase_subset r _).trans hb)
          (deep v S r) ((deep_le v S r).trans (upto_le _ _ _)) he'
        rw [←add_sum_erase B _ hr,hh,hu',jump]
        omega
      · have ht : U = ⊥ := by
          apply eq_bot_iff.mpr
          intro x hx
          by_contra hn
          exact hB ⟨_,(he x (hu hx) (Units.mk0 (v x) (v.ne_zero_iff.mpr hn)) rfl).mp hx⟩
        rw [ht]
        simp [not_nonempty_iff_eq_empty.mp hB]
  exact ⟨A,ha,key A le_rfl S le_rfl (fun x hx r he => iff_of_true hx ((ha _).mpr ⟨x,hx,he⟩))⟩
end SquareRR
end

noncomputable section
namespace SquareRR
open Module Submodule IsLocalRing
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (R : ValuationSubring F) [hv : R.valuation.IsTrivialOn K]

def baseResidue (K : Type*) [Field K] [Algebra K F] (R : ValuationSubring F)
    [hv : R.valuation.IsTrivialOn K] : K →+* ResidueField R :=
  (residue R).comp ((algebraMap K F).codRestrict R (fun a =>
    (R.valuation_le_one_iff _).mp (by
      by_cases ha : a = 0
      · simp [ha]
      · exact (hv.eq_one a ha).le)))

local instance residueAlg (K : Type*) [Field K] [Algebra K F] (R : ValuationSubring F)
    [R.valuation.IsTrivialOn K] : Algebra K (ResidueField R) := (baseResidue K R).toAlgebra

variable (S : Submodule K F) {r : R.ValueGroupˣ} {u : F}
def part (hu : R.valuation u = r.val) (x : upto R.valuation S r) : R :=
  ⟨x.val / u,(R.valuation_le_one_iff _).mp (by
    rw [map_div₀,hu,div_le_one₀ (pos_of_ne_zero r.ne_zero)]
    exact x.property.2)⟩

def coeffAt (hu : R.valuation u = r.val) :
    upto R.valuation S r →ₗ[K] ResidueField R where
  toFun x := residue R (part R S hu x)
  map_add' x y := by
    rw [←map_add]
    congr 1
    exact Subtype.ext (add_div x.val y.val u)
  map_smul' c x := by
    rw [RingHom.id_apply,Algebra.smul_def]
    change _ = (residue R) _ * _
    rw [←map_mul]
    congr 1
    apply Subtype.ext
    change c • x.val / u = algebraMap K F c * (x.val / u)
    rw [Algebra.smul_def,mul_div_assoc]

lemma rank_coeff [Module.Finite K S] (hu : R.valuation u = r.val) :
    jump R.valuation S r = finrank K (LinearMap.range (coeffAt R S hu)) := by
  let f := coeffAt R S hu
  have he : (LinearMap.ker f).map (upto R.valuation S r).subtype = deep R.valuation S r := by
    ext x
    have hk (a : upto R.valuation S r) : a ∈ LinearMap.ker f ↔ R.valuation a.val < r.val := by
      change residue R (part R S hu a) = 0 ↔ _
      rw [residue_eq_zero_iff,R.valuation_lt_one_iff]
      change R.valuation (a.val/u) < 1 ↔ _
      rw [map_div₀,hu,div_lt_one₀ (pos_of_ne_zero r.ne_zero)]
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact ⟨a.property.1,(hk a).mp ha⟩
    · intro hx
      exact mem_map.mpr ⟨⟨x,deep_le _ _ _ hx⟩,(hk _).mpr hx.2,rfl⟩
  have ht := f.finrank_range_add_finrank_ker
  have hq := (Submodule.equivMapOfInjective (upto R.valuation S r).subtype
        (upto R.valuation S r).injective_subtype (LinearMap.ker f)).finrank_eq
  rw [he] at hq
  change _ = (finrank K (LinearMap.range f) : ℤ)
  unfold jump
  omega
end SquareRR
end

noncomputable section
namespace SquareRR
open Module Submodule IsLocalRing
open scoped Classical
local instance residueAlgAux {F : Type*} [Field F] (K : Type*) [Field K] [Algebra K F]
    (R : ValuationSubring F) [R.valuation.IsTrivialOn K] : Algebra K (ResidueField R) := residueAlg K R
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
variable (R : ValuationSubring F) [hv : R.valuation.IsTrivialOn K]
variable (S : Submodule K F) [Module.Finite K S]

omit [IsAlgClosed K] in
lemma grade_hit {r : R.ValueGroupˣ} {u : F} (hu : R.valuation u = r.val)
    (hr : hits R.valuation S r) : LinearMap.range (coeffAt R S hu) ≠ ⊥ := by
  have h := hit_pos R.valuation S r hr
  intro he
  rw [rank_coeff R S hu,he] at h
  simp at h

lemma grade_mul {r s : R.ValueGroupˣ} (hr : hits R.valuation S r) (hs : hits R.valuation S s) :
 
    hits R.valuation (S*S) (r*s) ∧
    jump R.valuation S r + jump R.valuation S s ≤ jump R.valuation (S*S) (r*s)+1 := by
  have := fin_product S S
  obtain ⟨u,hu,hu'⟩ := hr
  obtain ⟨w,hw,hw'⟩ := hs
  have he : R.valuation (u*w) = (r*s).val := by rw [map_mul,hu',hw'];rfl
  refine ⟨⟨u*w,mul_mem_mul hu hw,he⟩,?_⟩
  have hl : LinearMap.range (coeffAt R S hu') * LinearMap.range (coeffAt R S hw') ≤
      LinearMap.range (coeffAt R (S*S) he) := by
    apply mul_le.mpr
    intro a ha b hb
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    let z : upto R.valuation (S*S) (r*s) :=
      ⟨x.val*y.val,mul_mem_mul x.property.1 y.property.1,by rw [map_mul];exact mul_le_mul' x.property.2 y.property.2⟩
    refine ⟨z,?_⟩
    change residue R (part R _ he z) = residue R (part R _ hu' x) * residue R (part R _ hw' y)
    rw [← map_mul]
    exact congrArg (residue R) (Subtype.ext (div_mul_div_comm _ _ _ _).symm)
  have hh := alg_prod (grade_hit R S hu' ⟨_,hu,hu'⟩) (grade_hit R S hw' ⟨_,hw,hw'⟩) hl
  rw [rank_coeff R S hu',rank_coeff R S hw',rank_coeff R _ he]
  exact_mod_cast hh

end SquareRR
end

noncomputable section
namespace SquareRR
open Module Submodule IsLocalRing
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (R : ValuationSubring F) [hv : R.valuation.IsTrivialOn K]
variable (S : Submodule K F) [Module.Finite K S]

lemma double_jump {r : R.ValueGroupˣ} {s x : F} (hs : s ∈ S) (hx : x ∈ S)
    (he : R.valuation s = r.val) (hh : ∀ c : K, R.valuation (x-c • s) = r.val) :
    2 ≤ jump R.valuation S r := by
  let U := deep R.valuation S r
  let V := upto R.valuation S r
  have hu : U < U ⊔ K ∙ s := lt_of_le_not_ge le_sup_left fun h =>
    (show R.valuation s < r.val from
      (h ((le_sup_right : K ∙ s ≤ U ⊔ K ∙ s) (mem_span_singleton_self s))).2).ne he
  have hv' : U ⊔ K ∙ s < V := by
    apply lt_of_le_not_ge (sup_le (deep_le _ _ _) (span_le.mpr
      (Set.singleton_subset_iff.mpr (show s ∈ V from ⟨hs,he.le⟩))))
    intro h
    have hxt : x ∈ V := ⟨hx,by simpa using (hh 0).le⟩
    obtain ⟨y,hy,z,hz,heq⟩ := mem_sup.mp (h hxt)
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
    have hh' := hh c
    rw [←heq,add_sub_cancel_right] at hh'
    exact hy.2.ne hh'
  have h₁ := finrank_lt_finrank_of_lt hu
  have h₂ := finrank_lt_finrank_of_lt hv'
  unfold U V at *
  unfold jump
  omega

lemma large_square [IsAlgClosed K] {s x y : F} (hs : s ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hs0 : s ≠ 0) (hh : ∀ c : K, R.valuation (x-c • s) = R.valuation s)
    (hy' : R.valuation s < R.valuation y) :
    3 * finrank K S ≤ finrank K (S*S) + 3 := by
  have := fin_product S S
  obtain ⟨A,hA,ha⟩ := levels R.valuation S
  obtain ⟨B,hB,hb⟩ := levels R.valuation (S*S)
  have hr := R.valuation.ne_zero_iff.mpr hs0
  let r := Units.mk0 _ hr
  let t := Units.mk0 _ (lt_trans (pos_of_ne_zero hr) hy').ne'
  have hrs : r ∈ A := (hA r).mpr ⟨s,hs,rfl⟩
  have ht : t ∈ A := (hA t).mpr ⟨y,hy,rfl⟩
  have hrt : r ≠ t := (show r < t from hy').ne
  have hm : Tri A (jump R.valuation S) := by
    refine ⟨fun i hi => hit_pos _ _ _ ((hA i).mp hi),?_,r,hrs,double_jump R S hs hx rfl hh⟩
    exact Finset.one_lt_card.mpr ⟨_,hrs,_,ht,hrt⟩
  have hn : Sums A B (jump R.valuation S) (jump R.valuation (S*S)) := by
    refine ⟨fun i hi => (hit_pos _ _ _ ((hB i).mp hi)).le,fun i hi j hj => ?_⟩
    obtain ⟨h₁,h₂⟩ := grade_mul R S ((hA i).mp hi) ((hA j).mp hj)
    exact ⟨(hB _).mpr h₁,h₂⟩
  have hl := triple hm hn
  rw [ha,hb] at hl
  omega
end SquareRR
end

noncomputable section
namespace SquareRR
open Module Submodule IntermediateField
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma outside_val {x : F} (hx : Transcendental K x) :
    ∃ R : ValuationSubring F, R.valuation.IsTrivialOn K ∧ 1 < R.valuation x := by
  let R := (algebraicClosure K F).toSubfield.toSubring
  have hxr : x ∉ R := fun h => hx (mem_algebraicClosure_iff.mp h)
  have hR : IsIntegrallyClosedIn R F := by
    apply Subring.isIntegrallyClosedIn_iff.mpr
    intro y hy
    change IsIntegral (↥(algebraicClosure K F)) y at hy
    exact mem_algebraicClosure_iff.mpr (hy.isAlgebraic.restrictScalars K)
  obtain ⟨B,hB,hxB⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxr
  refine ⟨B,⟨?_⟩,lt_of_not_ge fun h => hxB ((B.valuation_le_one_iff _).mp h)⟩
  intro c hc
  have h : ∀ a : K, B.valuation (algebraMap K F a) ≤ 1 :=
    fun a => (B.valuation_le_one_iff _).mpr (hB ((algebraicClosure K F).algebraMap_mem a))
  apply le_antisymm (h _)
  have hi := h c⁻¹
  rwa [map_inv₀,map_inv₀,inv_le_one₀ (pos_of_ne_zero (B.valuation.ne_zero_iff.mpr
    ((_root_.map_ne_zero (algebraMap K F)).mpr hc)))] at hi

lemma larger_generates {T : Set F} (h : IntermediateField.adjoin K T = ⊤)
    (E : IntermediateField K F) : IntermediateField.adjoin E T = ⊤ := by
  apply top_unique
  intro z _
  have hh : (⊤ : IntermediateField K F) ≤ (IntermediateField.adjoin E T).restrictScalars K := by
    rw [←h]
    exact adjoin_le_iff.mpr (fun _ hx => subset_adjoin E _ hx)
  exact hh (show z ∈ (⊤ : IntermediateField K F) from trivial)

lemma finite_gen {S : Submodule K F} [Module.Finite K S] {s : F}
    (h : IntermediateField.adjoin K ((fun z => s⁻¹ * z) '' (S : Set F)) = ⊤) :
    Algebra.EssFiniteType K F := by
  let f := LinearMap.mulLeft K s⁻¹
  let U := S.map f
  obtain ⟨t,ht⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K U)
  apply fg_top_iff.mp
  refine ⟨t,?_⟩
  have hle : U ≤ (IntermediateField.adjoin K (t : Set F)).toSubalgebra.toSubmodule := by
    rw [←ht]
    exact span_le.mpr (subset_adjoin _ _)
  apply top_unique
  rw [← h]
  exact adjoin_le_iff.mpr (fun y hy => hle (show y ∈ U from hy))

lemma finite_ratios {S : Submodule K F} [Module.Finite K S] {s : F}
    (h : IntermediateField.adjoin K ((fun z => s⁻¹ * z) '' (S : Set F)) = ⊤)
    (E : IntermediateField K F)
    (ha : ∀ y ∈ S, IsAlgebraic E (s⁻¹*y)) : FiniteDimensional E F := by
  have hf := finite_gen h
  have : Algebra.EssFiniteType E F := by
    obtain ⟨t,ht⟩ := fg_top K F
    exact fg_top_iff.mp ⟨t,larger_generates ht E⟩
  have hh : (⊤ : IntermediateField E F) ≤ algebraicClosure E F := by
    rw [←larger_generates h E]
    apply adjoin_le_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact mem_algebraicClosure_iff.mpr (ha y hy)
  have : Algebra.IsAlgebraic E F :=
    ⟨fun y => mem_algebraicClosure_iff.mp (hh (show y ∈ (⊤ : IntermediateField E F) from trivial))⟩
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- Exchange of the transcendental parameter, adapting Mathlib's
FunctionField.finiteDimensional_of_adjoin_transcendental. -/
lemma exchange_parameter {x y : F} [FiniteDimensional K⟮x⟯ F]
    (hx : Transcendental K x) (hy : Transcendental K y) : FiniteDimensional K⟮y⟯ F := by
  have h : IsAlgebraic K⟮y⟯ x :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton hx hy
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y)))
  let U := IntermediateField.restrictScalars K K⟮y⟯⟮x⟯
  let V := IntermediateField.restrictScalars K K⟮x⟯⟮y⟯
  let : Algebra K⟮y⟯ U := K⟮y⟯⟮x⟯.algebra
  let : Algebra K⟮x⟯ V := K⟮x⟯⟮y⟯.algebra
  have : FiniteDimensional K⟮y⟯ U := adjoin.finiteDimensional h.isIntegral
  have : FiniteDimensional U F := by
    unfold U
    rw [adjoin_simple_comm]
    have : IsScalarTower K⟮x⟯ V F := isScalarTower_mid' K⟮x⟯⟮y⟯
    exact .right K⟮x⟯ V F
  have : IsScalarTower K⟮y⟯ U F := isScalarTower_mid' K⟮y⟯⟮x⟯
  exact .trans K⟮y⟯ U F
end SquareRR
end

noncomputable section
namespace SquareRR
open Module Submodule IntermediateField
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
variable {S : Submodule K F} [Module.Finite K S] {s : F}

lemma line_of_small (hne : ¬Function.Surjective (algebraMap K F))
    (hs : s ∈ S) (hs0 : s ≠ 0)
    (hg : IntermediateField.adjoin K ((fun z => s⁻¹*z) '' (S : Set F)) = ⊤)
    (hl : finrank K (S*S)+4 ≤ 3*finrank K S) : Line K F := by
  have hex : ∃ a ∈ S, Transcendental K (s⁻¹*a) := by
    by_contra! hn
    have hh : (⊤ : IntermediateField K F) ≤ ⊥ := by
      rw [←hg]
      apply adjoin_le_iff.mpr
      rintro _ ⟨z,hz,rfl⟩
      exact IntermediateField.mem_bot.mpr (scalar_of_alg (not_not.mp (hn _ hz)))
    exact hne (fun y => IntermediateField.mem_bot.mp (hh (show y ∈ (⊤ : IntermediateField K F) from trivial)))
  obtain ⟨a,ha,ht⟩ := hex
  let x := s⁻¹*a
  have hf : FiniteDimensional K⟮x⟯ F := by
    apply finite_ratios hg
    intro b hb
    by_contra hn
    obtain ⟨R,hr,hu⟩ := outside_val (K := K⟮x⟯) (x := s⁻¹*b) hn
    have ht' : R.valuation.IsTrivialOn K := by
      constructor
      intro c hc
      rw [IsScalarTower.algebraMap_apply K K⟮x⟯ F]
      exact hr.eq_one _ ((_root_.map_ne_zero _).mpr hc)
    have hh (c : K) : R.valuation (a-c • s) = R.valuation s := by
      have hx : x ≠ algebraMap K F c := fun he => ht (by change IsAlgebraic K x;rw [he];exact isAlgebraic_algebraMap c)
      let z : K⟮x⟯ := ⟨x - algebraMap K F c,sub_mem (mem_adjoin_simple_self K x)
        (K⟮x⟯.algebraMap_mem c)⟩
      have hz : z ≠ 0 := fun h => sub_ne_zero.mpr hx (congrArg Subtype.val h)
      have he : a-c • s = z.val*s := by
        change a-c • s = (s⁻¹*a-algebraMap K F c)*s
        rw [sub_mul,mul_right_comm,inv_mul_cancel₀ hs0,one_mul,Algebra.smul_def]
      rw [he,map_mul,show R.valuation z.val = 1 from hr.eq_one z hz,one_mul]
    have hu' : R.valuation s < R.valuation b := by
      rw [map_mul,map_inv₀,inv_mul_eq_div,one_lt_div₀ (pos_of_ne_zero (R.valuation.ne_zero_iff.mpr hs0))] at hu
      exact hu
    have := large_square R S hs ha hb hs0 hh hu'
    omega
  intro y hy
  exact exchange_parameter ht hy

end SquareRR
end

/-! ## Independence of power blocks and specialization of a pencil -/

noncomputable section
namespace SquareRR
open Module Polynomial IntermediateField
open scoped Classical
variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] {x : F}
variable [Fintype ι]

lemma clear_rat (a : ι → K⟮x⟯) :
    ∃ (d : F) (p : ι → K[X]), d ≠ 0 ∧ ∀ i, aeval x (p i) = d * (a i:F) := by
  have H (i : ι) : ∃ p q : K[X], (a i : F) = aeval x p / aeval x q ∧ aeval x q ≠ 0 := by
    by_cases h : (a i : F) = 0
    · exact ⟨0,1,by simp [h]⟩
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff K _).mp (a i).property
    exact ⟨p,q,hpq,fun hq => h (hpq.trans (by rw [hq,div_zero]))⟩
  choose p q h hq using H
  refine ⟨∏ i, aeval x (q i),fun i => (∏ j ∈ Finset.univ.erase i, q j)*p i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hq i),fun i => ?_⟩
  rw [map_mul,map_prod,h i,←Finset.prod_erase_mul _ (fun j => aeval x (q j)) (Finset.mem_univ i),
    mul_assoc,mul_div_cancel₀ _ (hq i)]

def FreePolys (K : Type*) [Field K] [Algebra K F] (x : F) (w : ι → F) :=
  ∀ p : ι → K[X], ∑ i, aeval x (p i) * w i = 0 → ∀ i, p i = 0

lemma FreePolys.li {w : ι → F} (h : FreePolys K x w) : LinearIndependent K⟮x⟯ w := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  obtain ⟨d,p,hd,he⟩ := clear_rat c
  have hf := h p (by
    simp_rw [he,mul_assoc,←Finset.mul_sum]
    change ∑ i, (c i:F) * w i = 0 at hc
    rw [hc,mul_zero])
  intro i
  have h₁ := he i
  rw [hf,map_zero] at h₁
  exact Subtype.ext ((mul_eq_zero.mp h₁.symm).resolve_left hd)

lemma free_blocks {w : ι → F}
    (h : ∀ n : ℕ, LinearIndependent K (fun i : Fin n × ι => x^i.1.val * w i.2)) :
    FreePolys K x w := by
  intro p hp
  let n := Finset.univ.sup (fun i => (p i).natDegree) + 1
  have hn (i : ι) : (p i).natDegree < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := (fun j => (p j).natDegree)) (Finset.mem_univ i))
  let c : Fin n × ι → K := fun i => (p i.2).coeff i.1.val
  have hzero := Fintype.linearIndependent_iff.mp (h n) c (by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Eq.trans _ hp
    apply Finset.sum_congr rfl
    intro i _
    rw [aeval_eq_sum_range' (hn i),← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => (smul_mul_assoc _ _ _).symm))
  intro i
  ext j
  rw [coeff_zero]
  by_cases hj : j < n
  · exact hzero (⟨j,hj⟩,i)
  · exact coeff_eq_zero_of_natDegree_lt (by have := hn i;omega)

lemma FreePolys.transcendental {w : ι → F} [Nonempty ι] (h : FreePolys K x w) :
    Transcendental K x := by
  rintro ⟨p,hp,he⟩
  exact hp (h (fun _ => p) (by simp [he]) (Classical.arbitrary ι))
end SquareRR
end

noncomputable section
namespace SquareRR
open Module Polynomial IntermediateField
open scoped Classical
variable {K F E ι : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] {t : E} [Fintype ι]

lemma poly_specialize (q : ι → F[X]) (hq : LinearIndependent K (fun i => (q i).eval 0))
    (p : ι → K[X]) (hp : ∑ i, (p i).map (algebraMap K F) * q i = 0) :
    ∀ i, p i = 0 := by
  suffices ∀ n : ℕ, ∀ i, (p i).coeff n = 0 by
    intro i
    ext n
    rw [this,coeff_zero]
  intro n
  induction n generalizing p
  all_goals
    have h0 : ∀ i, (p i).coeff 0 = 0 := by
      apply Fintype.linearIndependent_iff.mp hq
      have he := congrArg (eval 0) hp
      simpa [eval_finsetSum,eval_mul,eval_map,Algebra.smul_def,coeff_zero_eq_eval_zero] using he
  case zero => exact h0
  case succ m ih =>
    have hd : ∀ i, X*(p i).divX = p i := fun i => by
      simpa [h0 i] using (p i).X_mul_divX_add
    have hp' : ∑ i, (p i).divX.map (algebraMap K F) * q i = 0 := by
      apply (mul_right_injective₀ (X_ne_zero (R := F)))
      dsimp only
      rw [mul_zero,Finset.mul_sum,← hp]
      apply Finset.sum_congr rfl
      intro i _
      rw [←mul_assoc,←map_X (algebraMap K F),←Polynomial.map_mul,hd]
    intro i
    simpa using ih (fun i => (p i).divX) hp' i

lemma spec_li (ht : Transcendental F t) (q : ι → F[X])
    (hq : LinearIndependent K (fun i => (q i).eval 0)) :
    LinearIndependent K⟮t⟯ (fun i => aeval t (q i)) := by
  apply FreePolys.li
  intro p hp
  apply poly_specialize q hq p
  apply transcendental_iff_injective.mp ht
  simp only [map_sum,map_mul,aeval_map_algebraMap,map_zero]
  exact hp

lemma pencil_free (ht : Transcendental F t) {u : F} (hu : Transcendental K u)
    (v : F) {w : ι → F} (hw : LinearIndependent K⟮u⟯ w) :
    FreePolys K⟮t⟯ (algebraMap F E u + t * algebraMap F E v) (fun i => algebraMap F E (w i)) := by
  apply free_blocks
  intro n
  let q : Fin n × ι → F[X] := fun i => (C u + X * C v) ^ i.1.val * C (w i.2)
  have hq : LinearIndependent K (fun i => (q i).eval 0) := by
    simpa [q] using blocks_li hu hw n
  simpa only [q,map_add,map_mul,map_pow,aeval_X,aeval_C] using spec_li ht q hq
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField Submodule
open scoped Classical
variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] [Fintype ι]
variable {A B : Divisor K F} {u : F}

def FullPole (A : Divisor K F) (u : F) :=
  0 ≤ A ∧ ∀ p, A p = max (ordP p u) 0

lemma FullPole.mem (h : FullPole A u) : u ∈ L A := by
  by_cases hn : u = 0
  · rw [hn];exact zero_mem _
  apply memL.mpr
  intro p
  rw [←exp_ordP p hn,exp_le_exp,h.2]
  exact le_max_left _ _

lemma FullPole.top (h : FullPole A u) (hu : u ≠ 0)
    {y : F} (hy : y ∈ L B) {m : ℕ} (hm : u^(m+1)*y ∈ L (m • A+B)) :
    y ∈ L (B-A) := by
  apply memL.mpr
  intro p
  rw [Finsupp.sub_apply]
  by_cases ha : A p = 0
  · rw [ha,sub_zero]; exact memL.mp hy p
  have hp : p.val u = exp (A p) := by
    have := h.2 p
    rw [←exp_ordP p hu]
    congr 1
    omega
  have hv := memL.mp hm p
  rw [map_mul,map_pow,hp,pow_succ,mul_assoc,Finsupp.add_apply,Finsupp.smul_apply,
    exp_add,exp_nsmul] at hv
  have ht := le_of_mul_le_mul_left hv (pow_pos exp_pos _)
  rw [exp_sub,le_div_iff₀ exp_pos,mul_comm]
  exact ht

lemma FullPole.blocks (h : FullPole A u) (hu : u ≠ 0)
    {W : Submodule K F} (hW : W ≤ L B) (hd : Disjoint W (L (B-A)))
    (n : ℕ) (f : Fin n → F) (hf : ∀ i, f i ∈ W)
    (he : ∑ i, u^i.val * f i = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at he
    have hz : f (Fin.last n) = 0 := by
      by_cases hn : n=0
      · subst n;simpa using he
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      apply (Submodule.disjoint_def.mp hd _ (hf _))
      apply h.top hu (hW (hf _)) (m := m)
      rw [show u^(m+1)*f (Fin.last (m+1)) = _ from eq_neg_of_add_eq_zero_right he]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro i _
      exact L_mul _ _ (mul_mem_mul
        (L_mono (nsmul_le_nsmul_left h.1 (show i.castSucc.val ≤ m from Nat.le_of_lt_succ i.isLt))
          (L_power h.1 h.mem _)) (hW (hf _)))
    rw [hz,mul_zero,add_zero] at he
    exact Fin.lastCases hz (ih (fun i => f i.castSucc) (fun i => hf _) he)

lemma FullPole.indep (h : FullPole A u) (hu : u ≠ 0)
    {W : Submodule K F} (hW : W ≤ L B) (hd : Disjoint W (L (B-A)))
    {w : ι → F} (hw : LinearIndependent K w) (hs : ∀ i, w i ∈ W) :
    LinearIndependent K⟮u⟯ w := by
  apply FreePolys.li
  apply free_blocks
  intro n
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let f := fun i : Fin n => ∑ j, c (i,j) • w j
  have hh : ∀ i, f i ∈ W := fun i => W.sum_mem fun j _ => W.smul_mem _ (hs j)
  have he : ∑ i, u^i.val * f i = 0 := by
    rw [Fintype.sum_prod_type] at hc
    simpa [f,Finset.mul_sum,mul_smul_comm] using hc
  rintro ⟨i,j⟩
  exact Fintype.linearIndependent_iff.mp hw (fun j => c (i,j)) (h.blocks hu hW hd _ _ hh he i) j
end SquareRR
end

/-! ## Choosing a separating plane projection -/

noncomputable section
namespace SquareRR
open Module IntermediateField
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]

/-- Two generators of transcendence degree one over a perfect field.
Uses Mathlib's separating transcendence basis theorem. -/
lemma sep_pair {x y : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F] :
    IsSeparable K⟮x⟯ y ∨ IsSeparable K⟮y⟯ x := by
  obtain _ | ⟨p,hp,hk⟩ := CharP.exists' K
  · exact Or.inl (Algebra.IsSeparable.isSeparable K⟮x⟯ y)
  have : ExpChar K p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap K F) p hp.out.ne_zero
  have hlin : ∀ s : Finset F, LinearIndepOn K id (s : Set F) →
      LinearIndepOn K (fun z => z ^ p) (s : Set F) := by
    intro s hs
    apply hs.map_of_injective_injective (frobeniusEquiv K p).symm (frobenius F p).toAddMonoidHom <;>
      simp [frobenius, Algebra.smul_def]
    intro r m
    left
    change algebraMap K F ((frobeniusEquiv K p).symm r) ^ p = _
    rw [←map_pow,←map_pow,frobeniusEquiv_symm_pow]
  let a := fun i : Bool => if i then y else x
  have hd (i : {i : Bool // i ≠ true}) : i.val = false := by
    obtain ⟨i,hi⟩ := i;cases i <;> simp_all
  have : Subsingleton {i : Bool // i ≠ true} :=
    ⟨fun i j => Subtype.ext ((hd i).trans (hd j).symm)⟩
  have hb : IsTranscendenceBasis K (fun i : {i : Bool // i ≠ true} => a i) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
      algebraicIndependent_singleton_iff ⟨false,by decide⟩,← isAlgebraic_adjoin_iff_top]
    have hr : Set.range (fun i : {i : Bool // i ≠ true} => a i) = {x} := by
      ext z
      exact ⟨by rintro ⟨i,rfl⟩; change a i.val ∈ ({x} : Set F); rw [hd i];rfl, fun h => ⟨⟨false,by decide⟩,(Set.mem_singleton_iff.mp h).symm⟩⟩
    rw [hr]
    exact ⟨hx,inferInstance⟩
  obtain ⟨i,_,hi⟩ := exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow p hp.out hlin true hb
  cases i
  · have he : a '' ({false}ᶜ : Set Bool) = {y} := by
      ext z
      simp [a]
    rw [he] at hi
    exact Or.inr hi
  · have he : a '' ({true}ᶜ : Set Bool) = {x} := by
      ext z
      simp [a]
    rw [he] at hi
    exact Or.inl hi

lemma sep_choose (T : Set F) (ht : T.Nonempty)
    (ha : ∀ x ∈ T, Transcendental K x) (hf : ∀ x ∈ T, FiniteDimensional K⟮x⟯ F)
    (hg : IntermediateField.adjoin K T = ⊤) :
    ∃ x ∈ T, Algebra.IsSeparable K⟮x⟯ F := by
  let D := fun x : F => (separableClosure K⟮x⟯ F).restrictScalars K
  let f := fun x => finrank (D x) F
  have hex : ∃ d, ∃ x ∈ T, f x = d := ⟨_,ht.choose,ht.choose_spec,rfl⟩
  obtain ⟨x,hx,hx'⟩ := Nat.find_spec hex
  refine ⟨x,hx,(separableClosure.eq_top_iff _ _).mp ((restrictScalars_eq_top_iff (K := K)).mp ?_)⟩
  change D x = ⊤
  have := hf x hx
  apply top_unique
  rw [←hg]
  apply adjoin_le_iff.mpr
  intro y hy
  change IsSeparable K⟮x⟯ y
  by_contra hn
  have hu := (sep_pair (y := y) (ha x hx)).resolve_left hn
  have hlt : D x < D y := by
    apply lt_of_le_not_ge
    · exact (separableClosure_le_separableClosure_iff K F K⟮y⟯).mpr
        (adjoin_simple_le_iff.mpr hu)
    · intro h
      exact hn (h (le_restrictScalars_separableClosure K⟮y⟯ (mem_adjoin_simple_self _ _)))
  have : FiniteDimensional (D x) F := by
    change FiniteDimensional (separableClosure K⟮x⟯ F) F
    exact .right K⟮x⟯ _ F
  exact (finrank_lt_of_gt hlt).not_ge (show f x ≤ f y from hx'.trans_le (Nat.find_min' hex ⟨y,hy,rfl⟩))
end SquareRR
end

noncomputable section
namespace SquareRR
open Module Submodule IntermediateField Filter
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Infinite K]

omit [Infinite K] in
lemma avoid_line {a b : F} {W : Submodule K F} (h : a ∉ W ∨ b ∉ W) :
    ∀ᶠ t : K in cofinite, a + t • b ∉ W := by
  apply eventually_cofinite.mpr
  apply Set.Subsingleton.finite
  intro c hc d hd
  by_contra hn
  have hc' : a + c • b ∈ W := not_not.mp hc
  have hd' : a + d • b ∈ W := not_not.mp hd
  have hb := W.sub_mem hc' hd'
  rw [add_sub_add_left_eq_sub,← sub_smul] at hb
  have hb' : b ∈ W := (W.smul_mem_iff (sub_ne_zero.mpr hn)).mp hb
  exact h.elim (fun h => h (by simpa using W.sub_mem hc' (W.smul_mem c hb'))) (fun h => h hb')

lemma avoid_fin (V : Submodule K F) (U : Finset (Submodule K F))
    (h : ∀ W ∈ U, ¬ V ≤ W) : ∃ a ∈ V, ∀ W ∈ U, a ∉ W := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,zero_mem _,by simp⟩
  | insert W U _ ih =>
    obtain ⟨a,ha,ha'⟩ := ih (fun Z hz => h Z (by simp [hz]))
    have hh := h W (by simp)
    change ¬∀ ⦃b⦄, b ∈ V → b ∈ W at hh
    push Not at hh
    obtain ⟨b,hb,hb'⟩ := hh
    have he : ∀ᶠ t : K in cofinite, ∀ Z ∈ insert W U, a + t • b ∉ Z := by
      rw [eventually_all_finset]
      intro Z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact avoid_line (.inr hb')
      · exact avoid_line (.inl (ha' Z hz))
    obtain ⟨t,ht⟩ := he.exists
    exact ⟨_,V.add_mem ha (V.smul_mem t hb),ht⟩

lemma plane_gen (V : Submodule K F) (hg : IntermediateField.adjoin K (V : Set F) = ⊤)
    (x : F) [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F] :
    ∃ y ∈ V, K⟮x⟯⟮y⟯ = ⊤ := by
  let B := K⟮x⟯
  have : Finite (IntermediateField B F) := Field.finite_intermediateField_of_exists_primitive_element B F (Field.exists_primitive_element B F)
  let T := (Set.univ : Set (IntermediateField B F)).toFinite.toFinset.erase ⊤
  let W := fun U : IntermediateField B F => (U.restrictScalars K).toSubalgebra.toSubmodule
  have h : ∀ D ∈ T.image W, ¬ V ≤ D := by
    intro D hD hle
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hD
    apply (Finset.mem_erase.mp hU).1
    apply (restrictScalars_eq_top_iff (K := K)).mp
    apply top_unique
    rw [← hg]
    exact adjoin_le_iff.mpr hle
  obtain ⟨y,hy,hy'⟩ := avoid_fin V _ h
  refine ⟨y,hy,?_⟩
  by_contra hn
  exact hy' _ (Finset.mem_image.mpr ⟨B⟮y⟯,Finset.mem_erase.mpr ⟨hn,by simp⟩,rfl⟩)
    (mem_adjoin_simple_self B y)
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
variable {V : Space K F} {A : Divisor K F}

def good (V : Space K F) (A : Divisor K F) : Set F := {u | u ∈ V ∧ FullPole A u}

lemma full_choice (h : Series V A) (ha : 0 ≤ A) (W : Space K F) (hn : ¬V ≤ W) :
    ∃ u ∈ good V A, u ∉ W := by
  let T := A.support.image fun p => L (A-pt p)
  have hh : ∀ Z ∈ insert W T, ¬V ≤ Z := by
    intro Z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hn
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,he⟩ := h.hit p
    exact fun hl => ((L_drop (h.sub ha)).mp (hl ha)).ne he
  obtain ⟨u,hu,ht⟩ := avoid_fin V _ hh
  have hnu := ht W (by simp)
  have hu0 : u ≠ 0 := fun he => hnu (he.symm ▸ W.zero_mem)
  refine ⟨u,⟨hu,ha,fun p => ?_⟩,hnu⟩
  have hle := memL.mp (h.sub hu) p
  rw [←exp_ordP p hu0,exp_le_exp] at hle
  have h₀ : 0 ≤ A p := ha p
  by_cases hp : A p = 0
  · omega
  have hdrop := ht (L (A-pt p)) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨p,Finsupp.mem_support_iff.mpr hp,rfl⟩))
  rw [L_drop (h.sub hu),←exp_ordP p hu0,exp_lt_exp] at hdrop
  omega

lemma choose_pair (H : Line K F) (h : Series V A) (ha : 0 ≤ A) (hm : 0 < wt A)
    (hg : IntermediateField.adjoin K (V : Set F) = ⊤) :
    ∃ u ∈ V, ∃ v ∈ V, FullPole A u ∧ Transcendental K u ∧ Algebra.IsSeparable K⟮u⟯ F ∧ K⟮u⟯⟮v⟯ = ⊤ := by
  have hv : ¬ V ≤ ⊥ := by
    obtain ⟨p,hp⟩ := exists_pt (show 0 < A from lt_of_le_of_ne ha (by
      intro he; rw [← he,map_zero] at hm;omega))
    obtain ⟨a,ha,he⟩ := h.hit p
    exact fun hl => (p.val.ne_zero_iff.mp (he.trans_ne exp_ne_zero)) (hl ha)
  obtain ⟨a,hat,_⟩ := full_choice h ha _ hv
  have ht : ∀ u ∈ good V A, Transcendental K u := by
    intro u hu halg
    obtain ⟨c,rfl⟩ := scalar_of_alg halg
    have he : A = 0 := by
      ext p
      rw [hu.2.2 p]
      by_cases hc : c=0
      · simp [ordP,hc]
      · simp [ordP,p.property.2 c hc]
    rw [he,map_zero] at hm
    omega
  have hgen : IntermediateField.adjoin K (good V A) = ⊤ := by
    apply top_unique
    rw [←hg]
    apply adjoin_le_iff.mpr
    change V ≤ (IntermediateField.adjoin K (good V A)).toSubalgebra.toSubmodule
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := full_choice h ha _ hn
    exact hz' (subset_adjoin K _ hz)
  obtain ⟨u,hu,hs⟩ := sep_choose _ ⟨a,hat⟩ ht (fun _ he => H _ (ht _ he)) hgen
  have := H u (ht u hu)
  obtain ⟨v,hw,hw'⟩ := plane_gen V hg u
  exact ⟨u,hu.1,v,hw,hu.2,ht u hu,hs,hw'⟩
end SquareRR
end

/-! ## Extension of scalars and degree of the generic line section -/

noncomputable section
namespace SquareRR
open Module Submodule
open scoped Classical
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
variable (R : Type*) [Field R] [Algebra R E]
def extV (E : Type*) [Field E] [Algebra F E] (R : Type*) [Field R] [Algebra R E]
    (V : Submodule K F) : Submodule R E := span R (algebraMap F E '' (V : Set F))

variable (E) {U V : Submodule K F}
lemma ext_mem {x : F} (hx : x ∈ V) : algebraMap F E x ∈ extV E R V :=
  subset_span ⟨x,hx,rfl⟩

lemma ext_mono (h : U ≤ V) : extV E R U ≤ extV E R V :=
  span_mono (Set.image_mono h)

lemma ext_mul (U V : Submodule K F) : extV E R U * extV E R V ≤ extV E R (U*V) := by
  rw [extV,extV,span_mul_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  dsimp only
  rw [←map_mul]
  exact ext_mem _ _ (mul_mem_mul hx hy)

lemma basis_span (V : Submodule K F) [Module.Finite K V] :
    span K (Set.range fun i => ((finBasis K V) i : F)) = V :=
  (span_range_subtype_eq_top_iff V (fun i => ((finBasis K V) i).property)).mp (finBasis K V).span_eq

lemma basis_li (V : Submodule K F) [Module.Finite K V] :
    LinearIndependent K (fun i => ((finBasis K V) i : F)) :=
  (finBasis K V).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.injective_subtype)

variable [kE : Algebra K E] [kR : Algebra K R] [hE : IsScalarTower K F E] [hR : IsScalarTower K R E]
include kE kR hE hR

lemma ext_span {ι : Type*} {w : ι → F} (hw : span K (Set.range w) = V) :
    extV E R V = span R (Set.range fun i => algebraMap F E (w i)) := by
  subst V
  let W := span R (Set.range fun i => algebraMap F E (w i))
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨x,hx,rfl⟩
    have hl : span K (Set.range w) ≤
        (W.restrictScalars K).comap (IsScalarTower.toAlgHom K F E).toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (show algebraMap F E (w i) ∈ W from subset_span ⟨i,rfl⟩)
    exact hl hx
  · rintro _ ⟨i,rfl⟩
    exact ext_mem _ _ (subset_span ⟨i,rfl⟩)

lemma ext_fin (V : Submodule K F) [Module.Finite K V] : Module.Finite R (extV E R V) := by
  rw [ext_span E R (basis_span V)]
  exact Module.Finite.span_of_finite R (Set.finite_range _)

lemma ext_bound (V : Submodule K F) [Module.Finite K V] :
    finrank R (extV E R V) ≤ finrank K V := by
  rw [ext_span E R (basis_span V)]
  simpa using! finrank_range_le_card (R := R) (fun i => algebraMap F E ((finBasis K V) i : F))

omit kE kR hE hR in
lemma ext_lower [Module.Finite R (extV E R V)] {ι : Type*} [Fintype ι]
    {w : ι → F} (hw : ∀ i, w i ∈ V) (hl : LinearIndependent R (fun i => algebraMap F E (w i))) :
    Fintype.card ι ≤ finrank R (extV E R V) := by
  rw [←finrank_span_eq_card hl]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ext_mem _ _ (hw i)
end SquareRR
end

noncomputable section
namespace SquareRR
open Module Submodule Polynomial IntermediateField
open scoped Classical
variable {K F E ι : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] {t : E}

lemma const_li [Fintype ι] {w : ι → F} (ht : Transcendental F t) (hw : LinearIndependent K w) :
    LinearIndependent K⟮t⟯ (fun i => algebraMap F E (w i)) := by
  simpa using spec_li (K := K) ht (fun i => C (w i)) (by simpa using hw)

lemma ext_dim (ht : Transcendental F t) (V : Submodule K F) [Module.Finite K V] :
    finrank K⟮t⟯ (extV E K⟮t⟯ V) = finrank K V := by
  have := ext_fin E K⟮t⟯ V
  exact le_antisymm (ext_bound E K⟮t⟯ V)
    ((Fintype.card_fin _).symm.le.trans
      (ext_lower E K⟮t⟯ (fun i => ((finBasis K V) i).property) (const_li ht (basis_li V))))
end SquareRR
end

noncomputable section
namespace SquareRR
open Module Polynomial
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

lemma sep_powers {v : F} (hs : IsSeparable K v) (s : Finset ℕ)
    (hd : ∀ i ∈ s, i ≤ (minpoly K v).natDegree) (hz : ∀ i ∈ s, (i:K) = 0) :
    LinearIndependent K (fun i : ↥s => v ^ i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let p := ∑ i : ↥s, monomial i.val (c i)
  have hcoeff (i : ℕ) (hi : i ∉ s) : p.coeff i = 0 := by
    unfold p
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_monomial,if_neg (show k.val ≠ i from fun he => hi (he ▸ k.property))]
  have he : aeval v p = 0 := by
    simpa only [p,map_sum,aeval_monomial,Algebra.smul_def] using hc
  have hd' : p.natDegree ≤ (minpoly K v).natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hcoeff i fun hm => hi.not_ge (hd _ hm)
  have hder : derivative p = 0 := by
    ext i
    rw [coeff_derivative,coeff_zero,←Nat.cast_succ]
    by_cases hi : i+1 ∈ s
    · rw [hz _ hi,mul_zero]
    · rw [hcoeff _ hi,zero_mul]
  have hi := hs.isIntegral
  have hh := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    (minpoly.dvd K v he) hd'
  have h0 : p = 0 := by
    rw [hh,derivative_mul,derivative_C,mul_zero,add_zero] at hder
    have hn := (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mp hs
    exact leadingCoeff_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hder).resolve_left hn))
  have hco := congrArg (fun r : K[X] => r.coeff j.val) h0
  simpa [p,finsetSum_coeff,coeff_monomial,Subtype.val_inj] using hco

lemma sep_transfer {M E : Type*} [Field M] [Field E] [Algebra M E]
    {x : F} {y : E} (hx : IsSeparable K x) (hy : IsIntegral M y)
    (hd : (minpoly M y).natDegree ≤ (minpoly K x).natDegree)
    (hchar : ∀ n : ℕ, (n : M) = 0 → (n : K) = 0)
    (hli : ∀ s : Finset ℕ, LinearIndependent K (fun i : ↥s => x^i.val) →
      LinearIndependent M (fun i : ↥s => y^i.val)) :
    IsSeparable M y := by
  apply (separable_iff_derivative_ne_zero (minpoly.irreducible hy)).mpr
  let p := minpoly M y
  intro hn
  have hz (i : ℕ) (hi : i ∈ p.support) : (i : K) = 0 := by
    apply hchar
    cases i with
    | zero => simp
    | succ i =>
      have he : (derivative p).coeff i = 0 := by rw [show derivative p = 0 from hn,coeff_zero]
      rw [coeff_derivative,←Nat.cast_succ] at he
      exact (mul_eq_zero.mp he).resolve_left (mem_support_iff.mp hi)
  have hl := hli _ (sep_powers hx p.support (fun i hi => (le_natDegree_of_mem_supp i hi).trans hd) hz)
  have hzero : ∑ i : ↥p.support, p.coeff i.val • y^i.val = 0 := by
    rw [show ∑ i : ↥p.support, p.coeff i.val • y^i.val =
      ∑ i ∈ p.support, p.coeff i • y^i from Finset.sum_attach _ (fun i => p.coeff i • y^i)]
    simpa [aeval_def,eval₂_eq_sum,sum,Algebra.smul_def] using (show aeval y p = 0 from minpoly.aeval M y)
  have he := Fintype.linearIndependent_iff.mp hl (fun i => p.coeff i.val) hzero
  obtain ⟨i,hi⟩ := support_nonempty.mpr (show p ≠ 0 from minpoly.ne_zero hy)
  exact (mem_support_iff.mp hi) (he ⟨i,hi⟩)
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module IntermediateField Submodule Polynomial
open scoped Classical
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] {t : E} {A B : Divisor K F}

omit [Algebra K E] [IsScalarTower K F E] in
lemma ext_product (R : Type*) [Field R] [Algebra R E] {a b : E}
    (ha : a ∈ extV E R (L A)) (hb : b ∈ extV E R (L B)) : a*b ∈ extV E R (L (A+B)) :=
  ext_mono _ _ (L_mul A B) (ext_mul _ _ _ _ (mul_mem_mul ha hb))

omit [Algebra K E] [IsScalarTower K F E] in
lemma ext_power (R : Type*) [Field R] [Algebra R E] {z : E} (hz : z ∈ extV E R (L A)) (n : ℕ) :
    z^n ∈ extV E R (L (n • A)) := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero,←map_one (algebraMap F E)]
    exact ext_mem _ _ (memL.mpr fun _ => by simp)
  | succ n ih =>
    rw [succ_nsmul,pow_succ]
    exact ext_product _ ih hz

lemma pow_le_wt (H : Curve K F) (ha : 0 ≤ A) {z v : E}
    (hz : z ∈ extV E K⟮t⟯ (L A)) (hv : v ∈ extV E K⟮t⟯ (L A))
    (ht : Transcendental K⟮t⟯ z) (d : ℕ)
    (hd : LinearIndependent K⟮t⟯⟮z⟯ (fun i : Fin d => v^i.val)) : (d:ℤ) ≤ wt A := by
  apply rate_le (c := d * wt A + 1)
  intro n
  let W := extV E K⟮t⟯ (L ((n+d) • A))
  have hl : span K⟮t⟯ (Set.range (fun i : Fin n × Fin d => z^i.1.val * v^i.2.val)) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hle : i.1.val • A + i.2.val • A ≤ (n+d) • A := by
      rw [add_smul]
      exact add_le_add (nsmul_le_nsmul_left ha i.1.isLt.le) (nsmul_le_nsmul_left ha i.2.isLt.le)
    exact ext_mono _ _ (L_mono hle) (ext_product _ (ext_power _ hz _) (ext_power _ hv _))
  have hfin := L_finite H ((n+d) • A)
  have hdf := df_mono H (nsmul_nonneg ha (n+d))
  rw [df_zero H,df] at hdf
  have hb := sub_nonneg.mp hdf
  have := ext_fin E K⟮t⟯ (L ((n+d) • A))
  have hh := (finrank_mono hl).trans (ext_bound E K⟮t⟯ (L ((n+d) • A)))
  rw [finrank_span_eq_card (blocks_li ht hd n),Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at hh
  have hhi := Int.ofNat_le.mpr hh
  rw [Int.natCast_mul] at hhi
  rw [map_nsmul,nsmul_eq_mul,Nat.cast_add,add_mul] at hb
  omega

lemma deg_le_wt (H : Curve K F) (ha : 0 ≤ A) {z v : E}
    (hz : z ∈ extV E K⟮t⟯ (L A)) (hv : v ∈ extV E K⟮t⟯ (L A))
    (ht : Transcendental K⟮t⟯ z) :
    IsIntegral K⟮t⟯⟮z⟯ v ∧ ((minpoly K⟮t⟯⟮z⟯ v).natDegree : ℤ) ≤ wt A := by
  refine ⟨?_,pow_le_wt H ha hz hv ht _ (linearIndependent_pow v)⟩
  by_contra hn
  have ht' : Transcendental K⟮t⟯⟮z⟯ v := fun h => hn h.isIntegral
  have hl := (powers_li ht').comp (fun i : Fin ((wt A).toNat+1) => i.val) Fin.val_injective
  have := pow_le_wt H ha hz hv ht _ hl
  omega
end SquareRR
end

noncomputable section
namespace SquareRR
open Module IntermediateField
open scoped Classical
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] {t : E} {u v : F}

abbrev linZ (t : E) (u v : F) := algebraMap F E u + t * algebraMap F E v

lemma lin_generate (h : F⟮t⟯ = ⊤) (g : K⟮u⟯⟮v⟯ = ⊤) :
    K⟮t⟯⟮linZ t u v⟯⟮algebraMap F E v⟯ = ⊤ := by
  let z := linZ t u v
  let B := K⟮t⟯⟮z⟯⟮algebraMap F E v⟯
  have he : ∀ w ∈ K⟮t⟯, w ∈ B := fun w hw =>
    B.algebraMap_mem (⟨w,K⟮t⟯⟮z⟯.algebraMap_mem ⟨w,hw⟩⟩)
  have ht : t ∈ B := he _ (mem_adjoin_simple_self _ _)
  have hv : algebraMap F E v ∈ B := mem_adjoin_simple_self _ _
  have hz : z ∈ B := B.algebraMap_mem ⟨z,mem_adjoin_simple_self _ _⟩
  have hu : algebraMap F E u ∈ B := by
    simpa [z,linZ] using B.sub_mem hz (B.mul_mem ht hv)
  have hb (x : F) : algebraMap F E x ∈ B := by
    have hx : x ∈ K⟮u,v⟯ := by rw [←adjoin_simple_adjoin_simple,g,restrictScalars_top];trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl|ha
      · exact hu
      · obtain rfl := Set.mem_singleton_iff.mp ha
        exact hv
    | algebraMap c => rw [← IsScalarTower.algebraMap_apply K F E]; exact he _ (K⟮t⟯.algebraMap_mem c)
    | add _ _ _ _ ha hb => rw [map_add];exact B.add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul];exact B.mul_mem ha hb
    | inv _ _ ha => rw [map_inv₀];exact B.inv_mem ha
  change B = ⊤
  apply top_unique
  intro x hx₀
  clear hx₀
  have hx : x ∈ F⟮t⟯ := by rw [h];trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => obtain rfl := Set.mem_singleton_iff.mp ha;exact ht
  | algebraMap c => exact hb c
  | add _ _ _ _ ha hb => exact B.add_mem ha hb
  | mul _ _ _ _ ha hb => exact B.mul_mem ha hb
  | inv _ _ ha => exact B.inv_mem ha

lemma plane_degree {x : F} (hi : IsIntegral K x) (hx : K⟮x⟯ = ⊤) :
    (minpoly K x).natDegree = finrank K F := by
  rw [← adjoin.finrank hi,hx]
  exact (topEquiv (F := K) (E := F)).toLinearEquiv.finrank_eq

lemma plane_sep {x : F} (hs : IsSeparable K x) (hx : K⟮x⟯ = ⊤) :
    Algebra.IsSeparable K F := by
  rw [←separableClosure.eq_top_iff]
  apply top_unique
  rw [←hx]
  exact adjoin_simple_le_iff.mpr hs

lemma plane_fin {x : F} (hi : IsIntegral K x) (hx : K⟮x⟯ = ⊤) :
    FiniteDimensional K F := by
  have hf := adjoin.finiteDimensional hi
  rw [hx] at hf
  exact Module.Finite.of_surjective (topEquiv (F := K) (E := F)).toLinearEquiv.toLinearMap
    topEquiv.surjective
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module IntermediateField Polynomial
open scoped Classical
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] {t : E} {u v : F} {A : Divisor K F}

lemma lin_trans (ht : Transcendental F t) (hu : Transcendental K u) (v : F) :
    Transcendental K⟮t⟯ (linZ t u v) := by
  have h : LinearIndependent K⟮u⟯ (fun _ : Unit => (1:F)) :=
    linearIndependent_unique_iff.mpr one_ne_zero
  exact (pencil_free ht hu v h).transcendental

omit [IsScalarTower K F E] in
lemma lin_mem (t : E) (hu : u ∈ L A) (hv : v ∈ L A) :
    linZ t u v ∈ extV E K⟮t⟯ (L A) := by
  let W := extV E K⟮t⟯ (L A)
  let a : K⟮t⟯ := ⟨t,mem_adjoin_simple_self K t⟩
  exact W.add_mem (ext_mem _ _ hu) (W.smul_mem a (ext_mem _ _ hv))

lemma gen_degree (H : Curve K F) (ht : Transcendental F t) (he : F⟮t⟯ = ⊤)
    (ha : 0 ≤ A) (hu : u ∈ L A) (hv : v ∈ L A)
    (htr : Transcendental K u) [FiniteDimensional K⟮u⟯ F] [Algebra.IsSeparable K⟮u⟯ F]
    (hd : wt A = finrank K⟮u⟯ F) (hg : K⟮u⟯⟮v⟯ = ⊤) :
    let M := K⟮t⟯⟮linZ t u v⟯
    FiniteDimensional M E ∧ Algebra.IsSeparable M E ∧ (finrank M E : ℤ) = wt A := by
  let M := K⟮t⟯⟮linZ t u v⟯
  let y := algebraMap F E v
  have gy : M⟮y⟯ = ⊤ := lin_generate he hg
  obtain ⟨hi,hb⟩ := deg_le_wt H ha (lin_mem t hu hv) (ext_mem _ _ hv) (lin_trans ht htr v)
  have hf : FiniteDimensional M E := plane_fin hi gy
  have hl : (minpoly M y).natDegree ≤ (minpoly K⟮u⟯ v).natDegree := by
    rw [plane_degree (Algebra.IsIntegral.isIntegral v) hg]
    exact Int.ofNat_le.mp (hb.trans_eq hd)
  have hs : IsSeparable M y := by
    apply sep_transfer (Algebra.IsSeparable.isSeparable K⟮u⟯ v) hi hl
    · intro n hn
      apply (algebraMap K⟮u⟯ F).injective
      apply (algebraMap F E).injective
      have he' := congrArg (algebraMap M E) hn
      simpa using he'
    intro s hh
    have hi' := (pencil_free ht htr v hh).li
    simpa only [map_pow] using! hi'
  refine ⟨hf,plane_sep hs gy,le_antisymm ?_ ?_⟩
  · rw [←plane_degree hi gy]; exact hb
  · have hli := (pencil_free ht htr v (finBasis K⟮u⟯ F).linearIndependent).li
    have hle : Fintype.card (Fin (finrank K⟮u⟯ F)) ≤ finrank M E := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    rw [hd];exact Int.ofNat_le.mpr hle
end SquareRR
end

/-! ## Comparing conjugates via a valuation trivial on one copy of the field -/

noncomputable section
namespace SquareRR
open Module IntermediateField
open scoped Classical TensorProduct
variable {K F Ω ι : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra F Ω]
  [Algebra K Ω] [IsScalarTower K F Ω] [IsAlgClosed K] {u : F}

lemma relation (H : Line K F) (f : F →ₐ[K] Ω) (hu : Transcendental F (f u))
    (s : Finset ι) (a b : ι → F) (ha : LinearIndependent K a)
    (he : ∑ i ∈ s, f (b i) * algebraMap F Ω (a i) = 0) : ∀ i ∈ s, b i = 0 := by
  by_contra! hn
  obtain ⟨i,hi,hi'⟩ := hn
  obtain ⟨R,hr,hr'⟩ := outside_val hu
  let v := R.valuation
  let w := v.comap f.toRingHom
  have hw : w.IsTrivialOn K := by
    constructor
    intro c hc
    change v (f (algebraMap K F c)) = 1
    rw [f.commutes,IsScalarTower.algebraMap_apply K F Ω]
    exact hr.eq_one _ ((map_ne_zero _).mpr hc)
  have hp : 1 < w u := hr'
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun i => w (b i)) ⟨i,hi⟩
  have hpos := (pos_of_ne_zero (w.ne_zero_iff.mpr hi')).trans_le (hmax i hi)
  let r i := b i / b j
  have hav (i : ι) (hi : i ∈ s) : ∃ c : K, w (r i - algebraMap K F c) < 1 := by
    have hle : w (r i) ≤ 1 := by rw [show r i = b i/b j from rfl,map_div₀,div_le_one₀ hpos];exact hmax i hi
    rcases hle.eq_or_lt with h|h
    · exact H.residue_any w hp _ h
    · exact ⟨0,by simpa using h⟩
  choose! c hc using hav
  have hcj : c j ≠ 0 := by
    intro h
    have := hc j hj
    rw [h,map_zero,sub_zero,show r j = 1 from div_self (w.ne_zero_iff.mp hpos.ne'),map_one] at this
    exact lt_irrefl _ this
  have hsmall : v (∑ i ∈ s, f (r i - algebraMap K F (c i)) * algebraMap F Ω (a i)) < 1 := by
    apply v.map_sum_lt one_ne_zero
    intro k hk
    rw [map_mul]
    by_cases hz : a k = 0
    · simp [hz]
    rw [hr.eq_one _ hz,mul_one];exact hc k hk
  have hzero : ∑ i ∈ s, f (r i) * algebraMap F Ω (a i) = 0 := by
    simp only [r,map_div₀,div_mul_eq_mul_div,← Finset.sum_div,he,zero_div]
  have hs : ∑ i ∈ s, c i • a i ≠ 0 := fun hz =>
    hcj ((linearIndependent_iff'.mp ha) s c hz j hj)
  simp only [map_sub,sub_mul,Finset.sum_sub_distrib,hzero,zero_sub,v.map_neg] at hsmall
  have heq (i : ι) : f (algebraMap K F (c i)) * algebraMap F Ω (a i) =
      algebraMap F Ω (c i • a i) := by
    rw [f.commutes,IsScalarTower.algebraMap_apply K F Ω,Algebra.smul_def,map_mul]
  simp only [heq,←map_sum] at hsmall
  exact hsmall.ne (hr.eq_one _ hs)

def mix (f : F →ₐ[K] Ω) : F ⊗[K] F →ₐ[K] Ω :=
  Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom K F Ω) (fun _ _ => Commute.all _ _)

lemma mix_inj (H : Line K F) (f : F →ₐ[K] Ω) (hu : Transcendental F (f u)) :
    Function.Injective (mix f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let a := Basis.ofVectorSpace K F
  let e := TensorProduct.equivFinsuppOfBasisRight (M := F) a
  obtain ⟨b,rfl⟩ := e.symm.surjective x
  change mix f ((TensorProduct.equivFinsuppOfBasisRight a).symm b) = 0 at hx
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply,Finsupp.sum,map_sum] at hx
  have hb := relation H f hu b.support a b a.linearIndependent (by
    simpa [mix,Algebra.TensorProduct.lift_tmul] using hx)
  have h0 : b = 0 := by
    ext i
    by_contra h
    exact h (hb i (Finsupp.mem_support_iff.mpr h))
  rw [h0,map_zero]
end SquareRR
end

noncomputable section
namespace SquareRR
open scoped Classical
variable {A Ω : Type*} [CommRing A] [Field Ω] {f g : A →+* Ω}
variable {x y u v : Ω}

structure Link (f g : A →+* Ω) (x y : Ω) : Prop where
  data : ∃ a b, f b ≠ 0 ∧ g b ≠ 0 ∧ x = f a / f b ∧ y = g a / g b

lemma Link.mk' (f g : A →+* Ω) (a : A) : Link f g (f a) (g a) :=
  ⟨a,1,by simp⟩

lemma Link.add (h : Link f g x y) (h' : Link f g u v) : Link f g (x+u) (y+v) := by
  obtain ⟨a,b,hb,hb',rfl,rfl⟩ := h.data
  obtain ⟨c,d,hd,hd',rfl,rfl⟩ := h'.data
  exact ⟨a*d+b*c,b*d,by simp [hb,hd],by simp [hb',hd'],
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hb hd],
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hb' hd']⟩

lemma Link.neg (h : Link f g x y) : Link f g (-x) (-y) := by
  obtain ⟨a,b,hb,hb',rfl,rfl⟩ := h.data
  exact ⟨-a,b,hb,hb',by rw [map_neg,neg_div],by rw [map_neg,neg_div]⟩

lemma Link.sub (h : Link f g x y) (h' : Link f g u v) : Link f g (x-u) (y-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg];exact h.add h'.neg

lemma Link.mul (h : Link f g x y) (h' : Link f g u v) : Link f g (x*u) (y*v) := by
  obtain ⟨a,b,hb,hb',rfl,rfl⟩ := h.data
  obtain ⟨c,d,hd,hd',rfl,rfl⟩ := h'.data
  exact ⟨a*c,b*d,by simp [hb,hd],by simp [hb',hd'],
    by rw [map_mul,map_mul,div_mul_div_comm],by rw [map_mul,map_mul,div_mul_div_comm]⟩

lemma Link.zero (h : Link f g x y) (hf : Function.Injective f) (hx : x = 0) : y = 0 := by
  obtain ⟨a,b,hb,_,rfl,rfl⟩ := h.data
  have ha := hf (((div_eq_zero_iff.mp hx).resolve_right hb).trans (map_zero _).symm)
  rw [ha,map_zero,zero_div]

lemma Link.inv (h : Link f g x y) (hf : Function.Injective f) (hg : Function.Injective g) :
    Link f g x⁻¹ y⁻¹ := by
  obtain ⟨a,b,_,_,rfl,rfl⟩ := h.data
  by_cases ha : a = 0
  · simpa [ha] using Link.mk' f g 0
  · exact ⟨b,a,fun he => ha (hf (he.trans (map_zero _).symm)),
      fun he => ha (hg (he.trans (map_zero _).symm)),inv_div _ _,inv_div _ _⟩
end SquareRR
end

noncomputable section
namespace SquareRR
open Module IntermediateField
open scoped Classical TensorProduct
variable {K F E Ω : Type*} [Field K] [Field F] [Field E] [Field Ω] [Algebra K F] [Algebra F E]
    [Algebra K E] [IsScalarTower K F E] [Algebra E Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower F E Ω] [IsScalarTower K F Ω] [IsScalarTower K E Ω] [IsAlgClosed K]
    {t : E} {u v : F}

def other (F : Type*) [Field F] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
    (σ : E →ₐ[K] Ω) := σ.comp (IsScalarTower.toAlgHom K F E)

def GoodEmb (t : E) (u v : F) (σ : E →ₐ[K] Ω) : Prop :=
  σ t = algebraMap E Ω t ∧ σ (linZ t u v) = algebraMap E Ω (linZ t u v) ∧
    σ (algebraMap F E v) ≠ algebraMap E Ω (algebraMap F E v)

omit [IsScalarTower K F Ω] [IsScalarTower K E Ω] [IsAlgClosed K] in
lemma formula {σ : E →ₐ[K] Ω} (h : GoodEmb t u v σ) :
    algebraMap E Ω t =
      (other F σ u - algebraMap F Ω u) / (algebraMap F Ω v - other F σ v) := by
  obtain ⟨ht,hz,hv⟩ := h
  rw [IsScalarTower.algebraMap_apply F E Ω, IsScalarTower.algebraMap_apply F E Ω]
  change _ = (σ (algebraMap F E u) - _) / (_ - σ (algebraMap F E v))
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hv))]
  unfold linZ at hz
  rw [map_add,map_mul,map_add,map_mul,ht] at hz
  linear_combination -hz

omit [IsScalarTower K E Ω] in
lemma twin_inj (H : Line K F) (ht : Transcendental F t) {σ : E →ₐ[K] Ω} (h : GoodEmb t u v σ) :
    Function.Injective (mix (other F σ)) := by
  by_contra hn
  have hall (a : F) : IsAlgebraic F (other F σ a) :=
    of_not_not (fun ha => hn (mix_inj H _ (u := a) ha))
  have ha : IsAlgebraic F (algebraMap E Ω t) := by
    rw [formula h,div_eq_mul_inv]
    exact ((hall u).sub (isAlgebraic_algebraMap _)).mul
      (IsAlgebraic.inv_iff.mpr ((isAlgebraic_algebraMap _).sub (hall v)))
  exact ht (IsIntegral.tower_bot (algebraMap E Ω).injective ha.isIntegral).isAlgebraic

omit [IsScalarTower K E Ω] in
lemma same_fix (H : Line K F) (ht : Transcendental F t) (he : F⟮t⟯ = ⊤)
    {σ τ : E →ₐ[K] Ω} (h : GoodEmb t u v σ) (h' : GoodEmb t u v τ)
    (w : E) (hw : σ w = algebraMap E Ω w) : τ w = algebraMap E Ω w := by
  let f := (mix (other F σ)).toRingHom
  let g := (mix (other F τ)).toRingHom
  have hf : Function.Injective f := twin_inj H ht h
  have hg : Function.Injective g := twin_inj H ht h'
  have h₁ (a : F) : Link f g (other F σ a) (other F τ a) := by
    simpa [f,g,mix] using Link.mk' f g (a ⊗ₜ[K] (1:F))
  have h₂ (a : F) : Link f g (algebraMap F Ω a) (algebraMap F Ω a) := by
    simpa [f,g,mix] using Link.mk' f g ((1:F) ⊗ₜ[K] a)
  have h₃ : Link f g (algebraMap E Ω t) (algebraMap E Ω t) := by
    have hlink := ((h₁ u).sub (h₂ u)).mul (((h₂ v).sub (h₁ v)).inv hf hg)
    rw [←div_eq_mul_inv,←div_eq_mul_inv,←formula h,←formula h'] at hlink
    exact hlink
  have hw' : w ∈ F⟮t⟯ := by rw [he];trivial
  have h₄ : Link f g (σ w) (τ w) ∧ Link f g (algebraMap E Ω w) (algebraMap E Ω w) := by
    clear hw
    induction hw' using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain rfl := Set.mem_singleton_iff.mp ha
      rw [h.1,h'.1]
      exact ⟨h₃,h₃⟩
    | algebraMap c => exact ⟨h₁ c,by rw [←IsScalarTower.algebraMap_apply F E Ω];exact h₂ c⟩
    | add _ _ _ _ ha hb => simp only [map_add];exact ⟨ha.1.add hb.1,ha.2.add hb.2⟩
    | mul _ _ _ _ ha hb => simp only [map_mul];exact ⟨ha.1.mul hb.1,ha.2.mul hb.2⟩
    | inv _ _ ha => simp only [map_inv₀];exact ⟨ha.1.inv hf hg,ha.2.inv hf hg⟩
  exact sub_eq_zero.mp ((h₄.1.sub h₄.2).zero hf (sub_eq_zero.mpr hw))
end SquareRR
end

noncomputable section
namespace SquareRR
open Module IntermediateField Polynomial
open scoped Classical
variable {L E Ω : Type*} [Field L] [Field E] [Field Ω] [Algebra L E] [Algebra E Ω] [Algebra L Ω]
    [IsScalarTower L E Ω] [FiniteDimensional L E] [Algebra.IsSeparable L E] [IsAlgClosed Ω]

lemma all_conjugates (w : E) (h : ∀ σ : E →ₐ[L] Ω, σ w = algebraMap E Ω w) :
    L⟮w⟯ = ⊥ := by
  have hA (x : E) : ((minpoly L x).map (algebraMap L Ω)).Splits := IsAlgClosed.splits _
  rw [←IntermediateField.finrank_eq_one_iff,adjoin.finrank (IsIntegral.of_finite L w),
    ← card_rootSet_eq_natDegree (K := Ω) (Algebra.IsSeparable.isSeparable L w) (hA _)]
  have hroot := (Algebra.IsAlgebraic.of_finite L E).range_eval_eq_rootSet_minpoly_of_splits Ω hA w
  have he : Set.range (fun σ : E →ₐ[L] Ω => σ w) = {algebraMap E Ω w} :=
    Set.ext fun x => ⟨by rintro ⟨σ,rfl⟩;exact h σ,
      fun hx => ⟨IsScalarTower.toAlgHom L E Ω,(Set.mem_singleton_iff.mp hx).symm⟩⟩
  simp [← hroot,he]

lemma transitive_prim {y : E} (hg : L⟮y⟯ = ⊤)
    (hh : ∀ (σ τ : E →ₐ[L] Ω), σ y ≠ algebraMap E Ω y → τ y ≠ algebraMap E Ω y →
      ∀ w, σ w = algebraMap E Ω w → τ w = algebraMap E Ω w) : Prim L E := by
  have hA (x : E) : ((minpoly L x).map (algebraMap L Ω)).Splits := IsAlgClosed.splits _
  let ι := IsScalarTower.toAlgHom L E Ω
  have hy (σ : E →ₐ[L] Ω) (h : ι ≠ σ) : σ y ≠ algebraMap E Ω y :=
    fun he => h ((Field.primitive_element_iff_algHom_eq_of_eval L Ω hA y ι).mp hg σ he.symm)
  apply primitive_of_no_mid
  intro w _
  by_cases ht : L⟮w⟯ = ⊤
  · exact Or.inr ht
  rw [Field.primitive_element_iff_algHom_eq_of_eval L Ω hA w ι] at ht
  push Not at ht
  obtain ⟨σ,hw,hσ⟩ := ht
  left
  apply all_conjugates (Ω := Ω)
  intro τ
  by_cases hτ : ι = τ
  · subst τ; rfl
  exact hh σ τ (hy σ hσ) (hy τ hτ) w hw.symm
end SquareRR
end

noncomputable section
namespace SquareRR
open Module IntermediateField
open scoped Classical
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] [IsAlgClosed K] {t : E} {u v : F}

lemma gen_prim (H : Line K F) (ht : Transcendental F t) (he : F⟮t⟯ = ⊤)
    (hg : K⟮u⟯⟮v⟯ = ⊤) [FiniteDimensional K⟮t⟯⟮linZ t u v⟯ E]
    [Algebra.IsSeparable K⟮t⟯⟮linZ t u v⟯ E] : Prim K⟮t⟯⟮linZ t u v⟯ E := by
  let L := K⟮t⟯⟮linZ t u v⟯
  let Ω := AlgebraicClosure E
  have h₁ (σ : E →ₐ[L] Ω) (a : E) (ha : a ∈ L) :
      σ a = algebraMap E Ω a := by
    have hh := σ.commutes (⟨a,ha⟩ : L)
    rw [IsScalarTower.algebraMap_apply L E Ω] at hh
    exact hh
  have h₂ (σ : E →ₐ[L] Ω) (hs : σ (algebraMap F E v) ≠ algebraMap E Ω (algebraMap F E v)) :
      GoodEmb t u v ((σ.restrictScalars K⟮t⟯).restrictScalars K) :=
    ⟨h₁ σ t (L.algebraMap_mem ⟨t,mem_adjoin_simple_self _ _⟩),
      h₁ σ _ (mem_adjoin_simple_self _ _),hs⟩
  apply transitive_prim (Ω := Ω) (lin_generate he hg)
  intro σ τ hσ hτ w hw
  exact same_fix H ht he (h₂ σ hσ) (h₂ τ hτ) w hw
end SquareRR
end

/-! ## Dimension lost under restriction to the generic section -/

noncomputable section
namespace SquareRR
open Module IntermediateField Submodule
open scoped Classical
variable {R E : Type*} [Field R] [Field E] [Algebra R E]

lemma split_in {J U : Submodule R E} (h : J ≤ U) :
    ∃ Q, Q ≤ U ∧ J ⊔ Q = U ∧ Disjoint J Q := by
  obtain ⟨V,hv⟩ := Submodule.exists_isCompl J
  refine ⟨U ⊓ V,inf_le_left,?_,hv.disjoint.mono_right inf_le_right⟩
  rw [inf_comm,←sup_inf_assoc_of_le V h,hv.sup_eq_top,top_inf_eq]

lemma restrict_span (z : E) (ht : Transcendental R z)
    (U J Q : Submodule R E) [Module.Finite R U]
    (he : J ⊔ Q = U) (hz : ∀ x ∈ J, z*x ∈ U) :
    U ≤ (span R⟮z⟯ (Q : Set E)).restrictScalars R := by
  intro x hx
  change x ∈ span R⟮z⟯ (Q : Set E)
  by_contra hn
  obtain ⟨f,hf,hk⟩ := exists_le_ker_of_notMem hn
  let N := U.map (f.restrictScalars R)
  have hne : N ≠ ⊥ := by
    intro h
    have hh : f x ∈ N := mem_map.mpr ⟨_,hx,rfl⟩
    rw [h] at hh
    exact hf hh
  let t : R⟮z⟯ := ⟨z,mem_adjoin_simple_self R z⟩
  have hi : IsIntegral R t := by
    apply isIntegral_of_smul_mem_submodule N hne (Module.Finite.iff_fg.mp inferInstance)
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
    rw [← he] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup.mp ha
    have hc' : f c = 0 := hk (subset_span hc)
    refine mem_map.mpr ⟨z*b,hz b hb,?_⟩
    change f (t • b) = t • f (b+c)
    rw [map_smul,map_add,hc',add_zero]
  exact ht (hi.isAlgebraic.algHom R⟮z⟯.val)

lemma restrict_dim (z : E) (ht : Transcendental R z)
    (U J : Submodule R E) [Module.Finite R U] [Module.Finite R J]
    (h : J ≤ U) (hz : ∀ x ∈ J, z*x ∈ U) :
    finrank R⟮z⟯ (span R⟮z⟯ (U : Set E)) + finrank R J ≤ finrank R U := by
  obtain ⟨Q,hq,he,hd⟩ := split_in h
  have := Module.Finite.of_injective (inclusion hq) (inclusion_injective hq)
  have hle : span R⟮z⟯ (U : Set E) ≤ span R⟮z⟯ (Q : Set E) :=
    span_le.mpr (restrict_span z ht U J Q he hz)
  have hf := ext_fin E R⟮z⟯ Q
  have hb := ext_bound E R⟮z⟯ Q
  rw [extV, show algebraMap E E '' (Q : Set E) = (Q : Set E) from Set.image_id _] at hf hb
  have hm := (finrank_mono hle).trans hb
  have hs := finrank_sup_add_finrank_inf_eq J Q
  rw [he,hd.eq_bot] at hs
  simp at hs
  omega
end SquareRR
end

noncomputable section
namespace SquareRR
open Module IntermediateField Submodule
open scoped Classical
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] {t : E} {u v s : F} {S : Submodule K F}

lemma rank_drop (ht : Transcendental F t) (hz : Transcendental K⟮t⟯ (linZ t u v))
    [FiniteDimensional K⟮t⟯⟮linZ t u v⟯ E] [Module.Finite K S]
    (hs : s ∈ S) (hs0 : s ≠ 0) (hu : u*s ∈ S) (hv : v*s ∈ S)
    (W : Submodule K F) [Module.Finite K W] :
    finrank K⟮t⟯⟮linZ t u v⟯ (extV E K⟮t⟯⟮linZ t u v⟯ (S*W)) + finrank K W ≤ finrank K (S*W) := by
  let R := K⟮t⟯
  let z := linZ t u v
  let e := times K s hs0
  let P := W.map e.toLinearMap
  let U := extV E R (S*W)
  let J := extV E R P
  have := fin_product S W
  have := ext_fin E R (S*W)
  have := ext_fin E R P
  have hj : J ≤ U := by
    apply ext_mono
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_map.mp ha
    exact mul_mem_mul hs hw
  have hk : ∀ a ∈ J, z*a ∈ U := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,hy,rfl⟩ := hx
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
      have h₁ := ext_mem E R (show u*s*w ∈ S*W from mul_mem_mul hu hw)
      have h₂ := ext_mem E R (show v*s*w ∈ S*W from mul_mem_mul hv hw)
      let c : R := ⟨t,mem_adjoin_simple_self K t⟩
      have hh := U.add_mem h₁ (U.smul_mem c h₂)
      change algebraMap F E (u*s*w) + t*algebraMap F E (v*s*w) ∈ U at hh
      change (algebraMap F E u + t * algebraMap F E v)*algebraMap F E (s*w) ∈ U
      simpa only [add_mul,map_mul,mul_assoc] using hh
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact U.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact U.smul_mem c hx
  have hle : extV E R⟮z⟯ (S*W) ≤ span R⟮z⟯ (U : Set E) := by
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact subset_span (ext_mem E R ha)
  have h₁ := restrict_dim _ hz U J hj hk
  have h₂ := finrank_mono hle
  have h₃ : finrank R U = finrank K (S*W) := ext_dim ht _
  have h₄ : finrank R J = finrank K W := (ext_dim ht P).trans (e.finrank_map_eq W)
  rw [←h₃,←h₄]
  exact (Nat.add_le_add_right h₂ _).trans h₁
end SquareRR
end

/-! ## Consequences of the section rank estimates for products and genus -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Dimensions after passage to a generic member of a pencil in the linear series. -/
structure SectionRank (S : Space K F) (D : Divisor K F) (r : Space K F → ℤ) : Prop where
  pos : 0 < wt D
  self : dim S - 1 ≤ r S
  inj : ∀ {W : Space K F} {B : Divisor K F}, W ≤ L B → wt B < wt D → dim W ≤ r W
  prod : ∀ W : Space K F, W ≠ ⊥ → min (wt D) (r S + r W - 1) ≤ r (S*W)
  drop : ∀ W : Space K F, Module.Finite K W → dim W + r (S*W) ≤ dim (S*W)

def bySections (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∀ {S : Space K F} {D : Divisor K F} {s : F}, Series S D →
    s ∈ S → s ≠ 0 → 3 ≤ dim S →
    (wt D ≤ 2*dim S-4 ∨
      IntermediateField.adjoin K ((fun z : F => s⁻¹*z) '' (S : Set F)) = ⊤) →
    ∃ r, SectionRank S D r
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {S : Space K F} {D A : Divisor K F} {s : F}

def normSpace (S : Space K F) (s : F) := S.map (LinearMap.mulLeft K s⁻¹)

lemma norm_iff {x : F} (hs : s ≠ 0) : x ∈ normSpace S s ↔ x*s ∈ S := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    change s⁻¹*a*s ∈ S
    rwa [mul_right_comm,inv_mul_cancel₀ hs,one_mul]
  · intro h
    exact mem_map.mpr ⟨x*s,h,by change s⁻¹*(x*s) = x;rw [mul_comm x,inv_mul_cancel_left₀ hs]⟩

structure Scaled (S : Space K F) (D : Divisor K F) (s : F) (A : Divisor K F) : Prop where
  mem : s ∈ S
  nz : s ≠ 0
  ser : Series S D
  norm : Series (normSpace S s) A
  eq : L (D-A) = K ∙ s
  eff : 0 ≤ A
  wt_eq : wt A = wt D
  pos : 0 < wt A

lemma scaled_exists (C : Curve K F) (h : Series S D) (hs : s ∈ S) (hn : s ≠ 0)
    (hk : 3 ≤ dim S) : ∃ A, Scaled S D s A := by
  obtain ⟨P,hp,hP⟩ := C.prod s hn
  have he : P ≤ D := fun p => exp_le_exp.mp ((hP p).symm.le.trans (memL.mp (h.sub hs) p))
  have hwt : wt (D-P) = wt D := by rw [map_sub,hp,sub_zero]
  have hV : Series (normSpace S s) (D-P) := by
    constructor
    · intro x hx
      apply memL.mpr
      intro p
      have hh := memL.mp (h.sub ((norm_iff hn).mp hx)) p
      rw [map_mul,hP p] at hh
      rw [Finsupp.sub_apply,exp_sub,le_div_iff₀ exp_pos]
      exact hh
    · intro p
      obtain ⟨x,hx,hpx⟩ := h.hit p
      refine ⟨s⁻¹*x,mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
      rw [map_mul,map_inv₀,hP p,hpx,Finsupp.sub_apply,exp_sub,div_eq_mul_inv,mul_comm]
  have hdim := df_mono C (sub_nonneg.mpr he)
  rw [df_zero C,df] at hdim
  have := L_finite C (D-P)
  have hVd := finrank_mono hV.sub
  have hVe : finrank K (normSpace S s) = finrank K S := (times K _ (inv_ne_zero hn)).finrank_map_eq S
  unfold dim at hk
  refine ⟨D-P,hs,hn,h,hV,?_,sub_nonneg.mpr he,hwt,by omega⟩
  rw [sub_sub_cancel]
  have := L_finite C P
  have h₁ := df_cmp C (A := 0) (B := P) (by
    rw [sub_zero]
    intro he
    have hx : s ∈ L P := memL.mpr fun p => (hP p).le
    rw [he] at hx;exact hn hx)
  rw [df_zero C,df,hp] at h₁
  symm
  apply Submodule.eq_of_le_of_finrank_le (span_le.mpr (Set.singleton_subset_iff.mpr (memL.mpr fun p => (hP p).le)))
  rw [finrank_span_singleton hn];omega

lemma Scaled.comp (h : Scaled S D s A) (C : Curve K F) :
    ∃ W : Space K F, W ≤ S ∧ Disjoint W (L (D-A)) ∧ dim W = dim S-1 := by
  have := h.ser.fin C
  obtain ⟨W,hw,he,hd⟩ := split_in (show K ∙ s ≤ S from span_le.mpr (Set.singleton_subset_iff.mpr h.mem))
  have := Module.Finite.of_injective (inclusion hw) (inclusion_injective hw)
  refine ⟨W,hw,by rw [h.eq]; exact hd.symm,?_⟩
  have hh := finrank_sup_add_finrank_inf_eq (K ∙ s) W
  rw [he,hd.eq_bot,finrank_span_singleton h.nz] at hh
  simp at hh
  unfold dim;omega
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {S : Space K F} {D : Divisor K F} {r : Space K F → ℤ}

lemma mixed_by_sec (C : Curve K F) (H : bySections K F) : Mixed K F := by
  intro X Y A B hx hy hk ha hb
  obtain ⟨p⟩ := C.some
  obtain ⟨s,hs,he⟩ := hx.hit p
  obtain ⟨t,ht,ht'⟩ := hy.hit p
  have hs0 := p.val.ne_zero_iff.mp (he.trans_ne WithZero.exp_ne_zero)
  have hn : Y ≠ ⊥ := fun h =>
    p.val.ne_zero_iff.mp (ht'.trans_ne WithZero.exp_ne_zero) (by rw [h] at ht;exact ht)
  obtain ⟨r,hr⟩ := H hx hs hs0 hk (.inl ha)
  have h₁ := hr.self
  have h₂ := hr.inj hy.sub hb
  have h₃ := hr.prod Y hn
  have h₄ := hr.drop Y (hy.fin C)
  omega

lemma SectionRank.to_setup (C : Curve K F) (h : Series S D)
    (hr : SectionRank S D r) (hk : 3 ≤ dim S) (hs : dim (S*S)+4 ≤ 3*dim S) :
    ∃ g, Setup S D g := by
  have hf := h.fin C
  have ha : S ≠ ⊥ := by intro he; rw [he] at hk; simp [dim] at hk
  have h₁ := hr.self
  have h₂ := hr.prod S ha
  have h₃ := hr.drop S hf
  have hd : wt D ≤ 2*dim S-4 := by omega
  have hp := hr.pos
  have grow (n : ℕ) : S^(n+1) ≤ L ((n+1) • D) ∧ S^(n+1) ≠ ⊥ ∧
      Module.Finite K (S^(n+1) : Space K F) ∧ (dim S-1 ≤ r (S^(n+1)) ∨ wt D ≤ r (S^(n+1))) ∧
      dim (S^(n+1)) ≥ dim S + n * wt D := by
    induction n with
    | zero =>
      simp only [zero_add,pow_one,one_smul,Nat.cast_zero,zero_mul,add_zero]
      exact ⟨h.sub,ha,by rw [zero_add,pow_one];exact hf,by omega,le_rfl⟩
    | succ n ih =>
      obtain ⟨hsub,hn,hfin,hrr,hl⟩ := ih
      rw [pow_succ',succ_nsmul', Nat.cast_succ,add_mul,one_mul]
      have hh := hr.prod _ hn
      have hh' := hr.drop _ hfin
      have hh₀ : wt D ≤ r (S*S^(n+1)) := by omega
      refine ⟨(mul_le_mul' h.sub hsub).trans (L_mul _ _),?_,fin_product _ _,by omega,by omega⟩
      intro he
      rw [he] at hh' hh₀
      have hb : dim (⊥ : Space K F) = 0 := by simp [dim]
      have := mul_nonneg (Int.natCast_nonneg n) hp.le
      omega
  obtain ⟨g,hg,hG⟩ := gen_exists C (b := wt D+1-dim S) (by
    intro z
    let n := z.toNat
    obtain ⟨hsub,_,_,_,hl⟩ := grow n
    have := L_finite C ((n+1) • D)
    have hm := dim_mono hsub
    have hn := le_mul_of_one_le_right (Int.natCast_nonneg n) hp
    refine ⟨(n+1) • D,?_,?_⟩
    · rw [map_nsmul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      unfold n at *;omega
    · unfold df
      unfold dim at *
      rw [map_nsmul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      omega)
  exact ⟨g,hG,h,by omega,hd,hs⟩
end SquareRR
end

/-! ## Generation by low degree series and construction of the section rank -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module WithZero IntermediateField Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
variable {S : Space K F} {D A : Divisor K F} {s u : F}

lemma degree_full (H : Line K F) (ha : FullPole A u) (ht : Transcendental K u) :
    wt A = finrank K⟮u⟯ F := by
  obtain ⟨B,_,hb,hB⟩ := H.degree ht
  have : A = B := Finsupp.ext fun p => (ha.2 p).trans (hB p).symm
  rwa [this]

lemma trans_full (ha : FullPole A u) (hp : 0 < wt A) : Transcendental K u := by
  intro halg
  obtain ⟨c,rfl⟩ := scalar_of_alg halg
  have he : A = 0 := by
    ext p
    rw [ha.2 p]
    by_cases hc : c=0
    · simp [ordP,hc]
    · simp [ordP,p.property.2 c hc]
  rw [he,map_zero] at hp
  omega

lemma Scaled.gen (H : Line K F) (C : Curve K F) (h : Scaled S D s A)
    (hd : wt D ≤ 2*dim S-4) :
    IntermediateField.adjoin K (normSpace S s : Set F) = ⊤ := by
  have hn : ¬ normSpace S s ≤ ⊥ := by
    intro hl
    have hi : (1:F) ∈ normSpace S s := (norm_iff h.nz).mpr (by simpa using h.mem)
    exact one_ne_zero (show (1:F) = 0 from hl hi)
  obtain ⟨u,⟨hu,hp⟩,_⟩ := full_choice h.norm h.eff _ hn
  have ht := trans_full hp h.pos
  have hu0 : u ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hm := degree_full H hp ht
  have := H u ht
  let V := normSpace S s
  let T := IntermediateField.adjoin K⟮u⟯ (V : Set F)
  suffices T = ⊤ by
    have hh : K⟮u⟯ ≤ IntermediateField.adjoin K (V : Set F) :=
      adjoin_simple_le_iff.mpr (subset_adjoin _ _ hu)
    have he := (restrictScalars_eq_top_iff (K := K)).mpr this
    unfold T at he
    rwa [restrictScalars_adjoin_eq_sup,sup_eq_right.mpr hh] at he
  obtain ⟨W,hw,hdw,hwd⟩ := h.comp C
  have := h.ser.fin C
  have := Module.Finite.of_injective (inclusion hw) (inclusion_injective hw)
  have hi := hp.indep hu0 (hw.trans h.ser.sub) hdw (basis_li W)
    (fun i => ((finBasis K W) i).property)
  let e := times K⟮u⟯ s⁻¹ (inv_ne_zero h.nz)
  have hli := hi.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hl : span K⟮u⟯ (Set.range (e.toLinearMap ∘ fun i => ((finBasis K W) i : F))) ≤
      T.toSubalgebra.toSubmodule := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin K⟮u⟯ (V : Set F)
      (mem_map.mpr ⟨_,hw ((finBasis K W) i).property,rfl⟩)
  have hle : finrank K W ≤ finrank K⟮u⟯ T := by
    have hh := finrank_mono hl
    rw [finrank_span_eq_card hli,Fintype.card_fin] at hh
    exact hh
  by_contra hne
  have hl' := IntermediateField.finrank_lt_of_gt (lt_top_iff_ne_top.mpr hne)
  have ht' : 0 < finrank (⊤ : IntermediateField K⟮u⟯ F) F := Module.finrank_pos
  have hlow := Nat.mul_le_mul_left (finrank K⟮u⟯ T) (show 2 ≤ finrank T F by omega)
  rw [Module.finrank_mul_finrank] at hlow
  have := h.wt_eq
  unfold dim at *
  omega
end SquareRR
end

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module IntermediateField Submodule
open scoped Classical
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] {t : E} {u v s : F} {S : Space K F} {D A : Divisor K F}

lemma make_rank (C : Curve K F) (h : Scaled S D s A)
    (hu : u ∈ normSpace S s) (hv : v ∈ normSpace S s) (hp : FullPole A u)
    (htr : Transcendental K u) (ht : Transcendental F t)
    [FiniteDimensional K⟮t⟯⟮linZ t u v⟯ E]
    (hpr : Prim K⟮t⟯⟮linZ t u v⟯ E) (hd : (finrank K⟮t⟯⟮linZ t u v⟯ E : ℤ) = wt A) :
    ∃ r, SectionRank S D r := by
  let M := K⟮t⟯⟮linZ t u v⟯
  let r := fun U : Space K F => dim (extV E M U)
  have hfin := h.ser.fin C
  have hwt := h.wt_eq
  have hu0 : u ≠ 0 := by rintro rfl; exact htr isAlgebraic_zero
  have lower {U W : Space K F} {B : Divisor K F} (hw : W ≤ U) (hb : W ≤ L B)
      (hdw : Disjoint W (L (B-A))) : dim W ≤ r U := by
    have := L_finite C B
    have := Module.Finite.of_injective (inclusion hb) (inclusion_injective hb)
    have hi := hp.indep hu0 hb hdw (basis_li W) (fun i => ((finBasis K W) i).property)
    have hli := (pencil_free ht htr v hi).li
    have hl := ext_lower E M (V := U) (w := fun i => ((finBasis K W) i : F))
      (fun i => hw ((finBasis K W) i).property) hli
    rw [Fintype.card_fin] at hl
    exact Int.ofNat_le.mpr hl
  refine ⟨r,hwt ▸ h.pos,?_,?_,?_,?_⟩
  · obtain ⟨W,hw,hdw,he⟩ := h.comp C
    exact he.symm.le.trans (lower hw (hw.trans h.ser.sub) hdw)
  · intro W B hb hw
    apply lower le_rfl hb
    rw [L_negative C (show wt (B-A) < 0 by rw [map_sub,hwt];omega)]
    exact disjoint_bot_right
  · intro W hw
    by_cases he : extV E M (S*W) = ⊤
    · apply min_le_of_left_le
      unfold r dim
      rw [he,finrank_top]
      exact (hd.trans hwt).symm.le
    have nz {U : Space K F} {a : F} (ha : a ∈ U) (hn : a ≠ 0) : extV E M U ≠ ⊥ := by
      intro he
      have hi := ext_mem E M ha
      rw [he] at hi
      exact ((map_ne_zero (algebraMap F E)).mpr hn) hi
    obtain ⟨w,hw,hw0⟩ := exists_mem_ne_zero_of_ne_bot hw
    have hl := prod_lower (K := M) hpr (nz h.mem h.nz) (nz hw hw0) (ext_mul E M S W) he
    apply min_le_of_right_le
    unfold r dim
    omega
  · intro W hw
    have hh := rank_drop ht (lin_trans ht htr v) h.mem h.nz
      ((norm_iff h.nz).mp hu) ((norm_iff h.nz).mp hv) W
    unfold r dim
    rw [add_comm]
    exact_mod_cast hh
end SquareRR
end

/-! ## Application to the given field and subspace -/

noncomputable section
namespace SquareRR
open OMA.S_arxiv_2609_06822 Module IntermediateField Submodule
open scoped Classical
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]

lemma by_sections (H : Line K F) (C : Curve K F) : bySections K F := by
  intro S D s h hs hs0 hk hgen
  obtain ⟨A,hh⟩ := scaled_exists C h hs hs0 hk
  have hg : IntermediateField.adjoin K (normSpace S s : Set F) = ⊤ :=
    hgen.elim (hh.gen H C) (fun h => h)
  obtain ⟨u,hu,v,hv,hp,htr,hsep,hg'⟩ := choose_pair H hh.norm hh.eff hh.pos hg
  have := H u htr
  have hd := degree_full H hp htr
  let t := (RatFunc.X : RatFunc F)
  have ht : Transcendental F t := RatFunc.transcendental_X
  have he : F⟮t⟯ = ⊤ := RatFunc.adjoin_X
  obtain ⟨hf,hse,hdeg⟩ := gen_degree C ht he hh.eff (hh.norm.sub hu) (hh.norm.sub hv) htr hd hg'
  exact make_rank C hh hu hv hp htr ht (gen_prim H ht he hg') hdeg

lemma small_square (hne : ¬ Function.Surjective (algebraMap K F))
    (S : Space K F) (hf : Module.Finite K S) (s : F) (hs : s ∈ S) (hs0 : s ≠ 0)
    (hg : IntermediateField.adjoin K ((fun z : F => s⁻¹*z) '' (S : Set F)) = ⊤)
    (hsmall : finrank K (S*S) + 4 ≤ 3 * finrank K S) :
    ∃ g : ℕ, HasGenus K F g ∧ ∃ D : Divisor K F,
      L D ≤ S*S ∧ 2*finrank K S + g ≤ finrank K (L D) + 1 := by
  have H := line_of_small hne hs hs0 hg hsmall
  have C := H.curve hne
  have M : bySections K F := @by_sections K F _ _ _ _ H C
  have hn : S ≠ ⊥ := by intro he; rw [he] at hs;exact hs0 hs
  obtain ⟨T,hT⟩ := Module.Finite.iff_fg.mp hf
  obtain ⟨B,_,hb⟩ := H.common T
  have hsub : S ≤ L B := by
    rw [←hT]
    apply span_le.mpr
    intro x hx
    exact hb x hx
  obtain ⟨D,h⟩ := series_of_sub C hn hsub
  have := fin_product S S
  have hl := alg_prod hn hn (le_rfl : S*S ≤ S*S)
  have hk : 3 ≤ dim S := by unfold dim;omega
  obtain ⟨r,hr⟩ := M h hs hs0 hk (.inr hg)
  obtain ⟨g,G⟩ := hr.to_setup C h hk (by unfold dim;omega)
  exact ⟨g,G.conclusion (mixed_by_sec C M)⟩
end SquareRR
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06822.main := by
  intro K _ _ F _ _ hne S hf s hs hs0 hg hl
  exact SquareRR.small_square hne S hf s hs hs0 hg hl
