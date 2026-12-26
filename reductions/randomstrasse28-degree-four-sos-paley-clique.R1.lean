import OMAStatements.S_randomstrasse28_degree_four_sos_paley_clique
import Mathlib

-- Reduction randomstrasse28-degree-four-sos-paley-clique.R1
-- Credit: @para1lel
-- Statement: @cenyejinxi, proposal by @rpinho, previous analysis by @Harry-Jing
-- Source: https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/ (Bandeira, Conjecture 28)
-- Source: https://arxiv.org/abs/2211.02713 (Kunisky and Yu, (10), (13), Remark 2.8)

/-
Pass to the homogeneous edge block, normalized to have diagonal one.
H1 is proved below. H2 asks for a power saving on a single sum of entries
on disjoint edges. It drops the original PSD extension conditions involving
the empty set and singleton rows. We prove sufficiency only.

Write X for the formal clique size and Y = X(X-1). If their expectations
are S,T then T ≥ S²-S. Testing the centered polynomial Y-2X gives a lower
bound (T-2S)²+2T-4S on the expectation of X(X-1)(X-2)(X-3).
Subtracting T(S-2)(S-3) from this bound leaves (T+S-S²)(T-4).
In particular, if S>3+B with B nonnegative, the disjoint sum exceeds T B².
This uses no positivity assumption on individual fourth moments.
Averaging over automorphisms and using the affine action localizes the
estimate at (0,1). All sums count ordered pairs.
-/

namespace OMA.R_randomstrasse28_degree_four_sos_paley_clique_R1

open Finset Matrix SimpleGraph OMA.S_randomstrasse28_degree_four_sos_paley_clique

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {y : Finset V → ℝ}

/-- The constant vector on a multiset of monomials, centered at its mean. -/
theorem variance (hy : IsDegFourMoment G y)
    {I : Type} [Fintype I] (u : I → Finset V) (hu : ∀ i, (u i).card ≤ 2) :
    (∑ i, y (u i)) ^ 2 ≤ ∑ i, ∑ j, y (u i ∪ u j) := by
  let r : Option I → {S : Finset V // S.card ≤ 2}
    | none => ⟨∅, by simp⟩
    | some i => ⟨u i, hu i⟩
  let T := ∑ i, y (u i)
  let a : Option I → ℝ
    | none => -T
    | some _ => 1
  have h := (hy.2.2.submatrix r).dotProduct_mulVec_nonneg a
  simp only [dotProduct, mulVec, Fintype.sum_option, Pi.star_apply, star_trivial,
    submatrix_apply, of_apply, r, a, empty_union, union_empty, hy.1, one_mul, mul_one,
    sum_add_distrib] at h
  dsimp [T] at h
  rw [← Finset.sum_mul] at h
  linarith only [h]

/-- The constant vector on a multiset of monomials, centered at its mean. -/
theorem weighted_variance (hy : IsDegFourMoment G y)
    {I : Type} [Fintype I] (c : I → ℝ) (u : I → Finset V) (hu : ∀ i, (u i).card ≤ 2) :
    (∑ i, c i * y (u i)) ^ 2 ≤ ∑ i, ∑ j, c i * (y (u i ∪ u j) * c j) := by
  let r : Option I → {S : Finset V // S.card ≤ 2}
    | none => ⟨∅, by simp⟩
    | some i => ⟨u i, hu i⟩
  let T := ∑ i, c i * y (u i)
  let a : Option I → ℝ
    | none => -T
    | some i => c i
  have h := (hy.2.2.submatrix r).dotProduct_mulVec_nonneg a
  simp only [dotProduct, mulVec, Fintype.sum_option, Pi.star_apply, star_trivial,
    submatrix_apply, of_apply, r, a, empty_union, union_empty, hy.1, one_mul] at h
  dsimp [T] at h
  simp only [mul_add, Finset.mul_sum, sum_add_distrib, ← mul_assoc] at h
  have hx : (∑ i, c i * y (u i) * -(∑ j, c j * y (u j))) =
      (∑ i, c i * y (u i)) * -(∑ j, c j * y (u j)) := (sum_mul _ _ _).symm
  have hv : (∑ i, -(∑ j, c j * y (u j)) * y (u i) * c i) =
      -(∑ i, c i * y (u i)) * (∑ j, c j * y (u j)) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hx,hv] at h
  simp only [← mul_assoc]
  linarith only [h]

variable [Fintype V] [DecidableRel G.Adj]

theorem trace_with_zero
    (hy : ∀ i j, i ≠ j → ¬ G.Adj i j → y {i,j} = 0) :
    (∑ i, ∑ j, y ({i,j} : Finset V)) =
      (∑ e : G.Dart, y {e.fst,e.snd}) + ∑ i, y {i} := by
  classical
  let w := fun x : V × V => y ({x.1,x.2} : Finset V)
  let R := fun x : V × V => G.Adj x.1 x.2
  let E : G.Dart ≃ {x // R x} :=
    ⟨fun e => ⟨e.toProd,e.adj⟩, fun e => ⟨e.1,e.2⟩, fun _ => rfl, fun _ => rfl⟩
  change (∑ i, ∑ j, w (i,j)) = _
  rw [← Fintype.sum_prod_type w, ← Fintype.sum_subtype_add_sum_subtype R]
  congr 1
  · exact (E.sum_comp (fun x => w x.val)).symm
  · let f := fun x : V × V => if x.1 = x.2 then y {x.1} else 0
    have h0 : ∑ x : {x // R x}, f x.val = 0 :=
      sum_eq_zero fun x _ => if_neg (G.ne_of_adj x.2)
    have h1 : ∀ x : {x // ¬R x}, w x.val = f x.val := by
      rintro ⟨⟨i,j⟩,h⟩
      change ¬ G.Adj i j at h
      change y ({i,j} : Finset V) = if i = j then _ else _
      split
      · subst j
        simp
      · next hij => exact hy i j hij h
    rw [sum_congr rfl (fun x _ => h1 x), ← zero_add (∑ x : {x // ¬R x}, f x.val),
        ← h0, Fintype.sum_subtype_add_sum_subtype, Fintype.sum_prod_type]
    simp [f]

theorem trace_identity (hy : IsDegFourMoment G y) :
    (∑ i, ∑ j, y ({i,j} : Finset V)) =
      (∑ e : G.Dart, y {e.fst,e.snd}) + ∑ i, y {i} := by
  apply trace_with_zero
  intro i j hij h
  apply hy.2.1
  · exact (card_insert_le _ _).trans (by simp)
  · rw [coe_insert, coe_singleton, isClique_pair]
    exact fun a => h (a hij)

theorem edge_variance (hy : IsDegFourMoment G y) :
    (∑ i, y {i}) ^ 2 ≤ (∑ e : G.Dart, y {e.fst,e.snd}) + ∑ i, y {i} ∧
    (∑ e : G.Dart, y {e.fst,e.snd}) ^ 2 ≤
      ∑ e : G.Dart, ∑ f : G.Dart, y ({e.fst,e.snd} ∪ {f.fst,f.snd}) := by
  constructor
  · rw [← trace_identity hy]
    simpa only [singleton_union] using variance hy (fun i : V => {i}) (by simp)
  · exact variance hy (fun e : G.Dart => {e.fst,e.snd})
      (fun e => (card_insert_le _ _).trans (by simp))

theorem mixed_bound (hy : IsDegFourMoment G y) :
    ((∑ d : G.Dart, y {d.fst,d.snd}) - 2 * ∑ i, y {i}) ^ 2 ≤
      (∑ d : G.Dart, ∑ e : G.Dart, y ({d.fst,d.snd} ∪ {e.fst,e.snd})) -
      4 * (∑ d : G.Dart, ∑ i, y ({d.fst,d.snd} ∪ {i})) +
      4 * ((∑ d : G.Dart, y {d.fst,d.snd}) + ∑ i, y {i}) := by
  let u : G.Dart ⊕ V → Finset V
    | .inl d => {d.fst,d.snd}
    | .inr i => {i}
  let c : G.Dart ⊕ V → ℝ := Sum.elim (fun _ => 1) (fun _ => -2)
  have hu : ∀ j, (u j).card ≤ 2 := by
    rintro (d|i)
    · exact (card_insert_le _ _).trans (by simp)
    · simp [u]
  have h := weighted_variance hy c u hu
  simp only [Fintype.sum_sum_type, u, c, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one,
    sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have swap : (∑ i, ∑ d : G.Dart, y ({i} ∪ {d.fst,d.snd})) =
      ∑ d : G.Dart, ∑ i, y ({d.fst,d.snd} ∪ {i}) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg y (union_comm _ _)
  rw [swap] at h
  rw [← trace_identity hy]
  simp only [singleton_union] at h ⊢
  linarith only [h]

omit [DecidableRel G.Adj] in
theorem outside_pair (w : Finset V → ℝ) {u v : V} (huv : u ≠ v) :
    (∑ i ∈ (univ.erase u).erase v, ∑ j ∈ ((univ.erase u).erase v).erase i,
        w ({u,v} ∪ {i,j})) =
    (∑ i, ∑ j, w ({u,v} ∪ {i,j})) - 5 * (∑ i, w ({u,v} ∪ {i})) + 6 * w {u,v} := by
  let s := (univ.erase u).erase v
  have out (f : V → ℝ) : ∑ i ∈ s, f i = (∑ i, f i) - f u - f v := by
    unfold s
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨huv.symm, mem_univ _⟩),
      sum_erase_eq_sub (mem_univ _)]
  have a (i : V) : ({u,v} ∪ {i,u} : Finset V) = {u,v} ∪ {i} := by
    ext; simp; tauto
  have b (i : V) : ({u,v} ∪ {i,v} : Finset V) = {u,v} ∪ {i} := by
    ext; simp; tauto
  have c (i : V) : ({u,v} ∪ {u,i} : Finset V) = {u,v} ∪ {i} := by
    rw [pair_comm u i, a]
  have d (i : V) : ({u,v} ∪ {v,i} : Finset V) = {u,v} ∪ {i} := by
    rw [pair_comm v i, b]
  have e : ({u,v} ∪ {u} : Finset V) = {u,v} := by ext; simp; tauto
  have f : ({u,v} ∪ {v} : Finset V) = {u,v} := by ext; simp
  have row (i : V) (hi : i ∈ s) :
      (∑ j ∈ s.erase i, w ({u,v} ∪ {i,j})) =
        (∑ j, w ({u,v} ∪ {i,j})) - 3 * w ({u,v} ∪ {i}) := by
    rw [sum_erase_eq_sub hi,out,a,b,insert_eq_of_mem (mem_singleton_self i)]
    ring
  rw [sum_congr rfl row, sum_sub_distrib, ← Finset.mul_sum, out, out]
  simp only [c,d,e,f]
  ring

theorem disjoint_identity (hy : IsDegFourMoment G y) (u v : V) (huv : u ≠ v) :
    (∑ i ∈ (univ.erase u).erase v, ∑ j ∈ ((univ.erase u).erase v).erase i,
        y ({u,v} ∪ {i,j})) =
      (∑ d : G.Dart, y ({u,v} ∪ {d.fst,d.snd})) -
      4 * (∑ i, y ({u,v} ∪ {i})) + 6 * y {u,v} := by
  have ht := trace_with_zero (G := G) (y := fun S => y ({u,v} ∪ S))
  have hz : ∀ i j, i ≠ j → ¬ G.Adj i j → y ({u,v} ∪ {i,j}) = 0 := by
    intro i j hij he
    apply hy.2.1
    · exact (card_union_le _ _).trans (add_le_add
        (show #({u,v} : Finset V) ≤ 2 from (card_insert_le _ _).trans (by simp))
        (show #({i,j} : Finset V) ≤ 2 from (card_insert_le _ _).trans (by simp)))
    · intro hc
      exact he (hc (by simp) (by simp) hij)
  rw [outside_pair y huv, ht hz]
  ring

theorem scalar_bound {S T B : ℝ} (h : 3 + B < S) (hb : 0 ≤ B) (ht : S^2 ≤ T + S) :
    T * B^2 < (T - 2*S)^2 + 2*T - 4*S := by
  have he : 4 < T := by nlinarith
  have h₁ : B^2 < (S - 2) * (S - 3) := by
    nlinarith [mul_pos (show 0 < S - 3 - B by linarith) (show 0 < S - 3 + B by linarith)]
  refine (mul_lt_mul_of_pos_left h₁ (by linarith : 0 < T)).trans_le ?_
  have hv := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he.le)
  linarith only [hv]

theorem dart_change (a : G ≃g G) (f : Finset V → ℝ) :
    (∑ d : G.Dart, f (({d.fst,d.snd} : Finset V).image a)) =
      ∑ d : G.Dart, f {d.fst,d.snd} := by
  let e : G.Dart ≃ G.Dart :=
    { toFun := fun d => ⟨(a d.fst, a d.snd), a.map_adj_iff.mpr d.adj⟩
      invFun := fun d => ⟨(a.symm d.fst, a.symm d.snd), a.symm.map_adj_iff.mpr d.adj⟩
      left_inv := fun d => Dart.ext _ _ (Prod.ext (a.symm_apply_apply _) (a.symm_apply_apply _))
      right_inv := fun d => Dart.ext _ _ (Prod.ext (a.apply_symm_apply _) (a.apply_symm_apply _)) }
  refine Fintype.sum_equiv e _ _ fun d => ?_
  rw [image_insert, image_singleton]
  rfl

omit [DecidableRel G.Adj] in
/-- Average before deleting rows. This retains all positivity constraints. -/
theorem invariant_moment (hy : IsDegFourMoment G y) :
    ∃ z : Finset V → ℝ, IsDegFourMoment G z ∧
      (∀ (a : G ≃g G) (U : Finset V), z (U.image a) = z U) ∧
      ∑ v, z {v} = ∑ v, y {v} := by
  classical
  let : Finite (G ≃g G) := Finite.of_injective (fun a : G ≃g G => (a : V → V))
    (fun a b h => RelIso.ext (congrFun h))
  let := Fintype.ofFinite (G ≃g G)
  let : Nonempty (G ≃g G) := ⟨RelIso.refl _⟩
  let n := (Fintype.card (G ≃g G) : ℝ)
  have hn : 0 < n := by unfold n; positivity
  let z := fun U : Finset V => n⁻¹ * ∑ a : G ≃g G, y (U.image a)
  refine ⟨z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold z
    simp only [image_empty, hy.1, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hn.ne'
  · intro U hU h
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro a _
    refine hy.2.1 _ (card_image_le.trans hU) ?_
    intro hc
    apply h
    intro i hi j hj hij
    exact a.map_adj_iff.mp (hc (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
      (a.injective.ne hij))
  · let u := fun (a : G ≃g G) (S : {S : Finset V // S.card ≤ 2}) =>
      (⟨S.val.image a, card_image_le.trans S.property⟩ : {S : Finset V // S.card ≤ 2})
    let M := Matrix.of fun S T : {S : Finset V // S.card ≤ 2} => y (S.1 ∪ T.1)
    have hM := (Matrix.posSemidef_sum (x := fun a : G ≃g G => M.submatrix (u a) (u a))
      univ (fun a _ => hy.2.2.submatrix (u a))).smul (inv_nonneg.mpr hn.le)
    convert hM using 1
    ext S T
    simp only [M, of_apply, submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
      z, u, image_union, smul_eq_mul]
  · intro b U
    let e : (G ≃g G) ≃ (G ≃g G) :=
      ⟨fun a => RelIso.trans b a, fun a => RelIso.trans b.symm a,
        fun a => RelIso.ext (fun x => congrArg a (b.apply_symm_apply x)),
        fun a => RelIso.ext (fun x => congrArg a (b.symm_apply_apply x))⟩
    unfold z
    congr 1
    refine Fintype.sum_equiv e _ _ fun a => ?_
    rw [image_image]
    rfl
  · unfold z
    rw [← Finset.mul_sum, sum_comm]
    simp_rw [image_singleton]
    have eq : ∀ a : G ≃g G, (∑ i, y {a i}) = ∑ i, y {i} :=
      fun a => Fintype.sum_equiv a.toEquiv _ _ fun _ => rfl
    simp_rw [eq, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

/-- An affine map sends (0,1) to the specified dart. -/
theorem paley_trans {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (d : (paleyGraph p).Dart) :
    ∃ a : paleyGraph p ≃g paleyGraph p, a 0 = d.fst ∧ a 1 = d.snd := by
  let b := d.snd - d.fst
  have hb : b ≠ 0 := sub_ne_zero.mpr d.snd_ne_fst
  have hs : IsSquare b := by
    rcases d.adj.2 with h | h
    · have hm : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      simpa [b] using hm.mul h
    · exact h
  let e := (Equiv.mulLeft₀ b hb).trans (Equiv.addLeft d.fst)
  have step (x y : ZMod p) : IsSquare (e x - e y) ↔ IsSquare (x - y) := by
    have he : e x - e y = b * (x-y) := by
      change d.fst + b*x - (d.fst + b*y) = _
      ring
    rw [he]
    constructor
    · intro h
      simpa [hb] using hs.inv.mul h
    · exact hs.mul
  have ha : ∀ x y, (paleyGraph p).Adj (e x) (e y) ↔ (paleyGraph p).Adj x y := by
    intro x y
    simp only [paleyGraph, SimpleGraph.fromRel_adj, ne_eq, e.injective.eq_iff, step]
  refine ⟨⟨e, fun {x y} => ha x y⟩, ?_, ?_⟩
  · change d.fst + b * 0 = _
    simp
  · change d.fst + b * 1 = _
    simp [b]

/-- A large objective forces mass on the disjoint edges at one fixed dart. -/
theorem row_obstruction {u v : V} (huv : u ≠ v)
    (ht : ∀ d : G.Dart, ∃ a : G ≃g G, a u = d.fst ∧ a v = d.snd)
    (hy : IsDegFourMoment G y) {B : ℝ} (hB : 0 ≤ B) (h : 3 + B < ∑ i, y {i}) :
    ∃ w : Finset V → ℝ, (∀ d : G.Dart, w {d.fst,d.snd} = 1) ∧
      (∀ U : Finset V, U.card ≤ 4 → ¬ G.IsClique (U : Set V) → w U = 0) ∧
      (∀ (a : G ≃g G) (U : Finset V), w (U.image a) = w U) ∧
      (Matrix.of fun d e : G.Dart => w ({d.fst,d.snd} ∪ {e.fst,e.snd})).PosSemidef ∧
      B^2 < ∑ i ∈ (univ.erase u).erase v, ∑ j ∈ ((univ.erase u).erase v).erase i,
        w ({u,v} ∪ {i,j}) := by
  obtain ⟨z,hz,hi,hs⟩ := invariant_moment hy
  rw [← hs] at h
  have h₁ := (edge_variance hz).1
  have h₂ := mixed_bound hz
  let D := z {u,v}
  let T := ∑ d : G.Dart, z {d.fst,d.snd}
  have he : ∀ d : G.Dart, z {d.fst,d.snd} = D := by
    intro d
    obtain ⟨a,ha,hb⟩ := ht d
    simpa only [image_insert,image_singleton,ha,hb] using hi a {u,v}
  have htB := scalar_bound h hB h₁
  have hT : 0 < T := by unfold T; nlinarith only [h₁,h,hB]
  have hd : 0 < D := by
    by_contra! hn
    exact hT.not_ge (sum_nonpos fun d _ => (he d).le.trans hn)
  let w := fun U => D⁻¹ * z U
  refine ⟨w, fun d => ?_, fun U hU hG => ?_, fun a U => ?_, ?_, ?_⟩
  · unfold w
    rw [he d,inv_mul_cancel₀ hd.ne']
  · simp [w,hz.2.1 U hU hG]
  · simp only [w,hi a U]
  · let f := fun d : G.Dart =>
      (⟨{d.fst,d.snd}, (card_insert_le _ _).trans (by simp)⟩ :
        {S : Finset V // S.card ≤ 2})
    exact (hz.2.2.submatrix f).smul (inv_nonneg.mpr hd.le)
  · by_contra! hn
    unfold w at hn
    simp_rw [← Finset.mul_sum] at hn
    rw [inv_mul_le_iff₀ hd,disjoint_identity hz u v huv] at hn
    have each (d : G.Dart) :
        (∑ e : G.Dart, z ({d.fst,d.snd} ∪ {e.fst,e.snd})) -
          4 * (∑ i, z ({d.fst,d.snd} ∪ {i})) + 6 * z {d.fst,d.snd} ≤
          z {d.fst,d.snd} * B^2 := by
      obtain ⟨a,ha,hb⟩ := ht d
      have r : (∑ e : G.Dart, z ({d.fst,d.snd} ∪ {e.fst,e.snd})) =
          ∑ e : G.Dart, z ({u,v} ∪ {e.fst,e.snd}) := by
        rw [← dart_change a (fun S => z ({d.fst,d.snd} ∪ S))]
        refine sum_congr rfl fun e _ => ?_
        simpa only [image_union,image_insert,image_singleton,ha,hb] using hi a ({u,v} ∪ {e.fst,e.snd})
      have s : (∑ i, z ({u,v} ∪ {i})) = ∑ i, z ({d.fst,d.snd} ∪ {i}) := by
        refine Fintype.sum_equiv a.toEquiv _ _ fun i => ?_
        change z ({u,v} ∪ {i}) = z ({d.fst,d.snd} ∪ {a i})
        simpa only [image_union,image_insert,image_singleton,ha,hb] using (hi a ({u,v} ∪ {i})).symm
      rw [r,← s,he d]
      exact hn
    have tot := sum_le_sum (s := univ) (fun d _ => each d)
    rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul] at tot
    linarith only [tot,h₂,htB]

/-- The general transformation to a homogeneous edge kernel. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [DecidableRel (paleyGraph p).Adj], p % 4 = 1 →
    ∀ (y : Finset (ZMod p) → ℝ), IsDegFourMoment (paleyGraph p) y →
      ∀ B : ℝ, 0 ≤ B → 3 + B < ∑ i, y {i} →
        ∃ w : Finset (ZMod p) → ℝ,
          (∀ d : (paleyGraph p).Dart, w {d.fst,d.snd} = 1) ∧
          (∀ U : Finset (ZMod p), U.card ≤ 4 →
            ¬ (paleyGraph p).IsClique (U : Set (ZMod p)) → w U = 0) ∧
          (∀ (a : paleyGraph p ≃g paleyGraph p) (U : Finset (ZMod p)), w (U.image a) = w U) ∧
          (Matrix.of fun d e : (paleyGraph p).Dart =>
            w ({d.fst,d.snd} ∪ {e.fst,e.snd})).PosSemidef ∧
          B^2 < ∑ i ∈ (univ.erase 0).erase 1, ∑ j ∈ ((univ.erase 0).erase 1).erase i,
            w ({0,1} ∪ {i,j})

/-- Only disjoint edges completing a four-clique at (0,1) contribute to this sum. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] [DecidableRel (paleyGraph p).Adj], N ≤ p → p % 4 = 1 →
      ∀ w : Finset (ZMod p) → ℝ,
        (∀ d : (paleyGraph p).Dart, w {d.fst,d.snd} = 1) →
        (∀ U : Finset (ZMod p), U.card ≤ 4 →
          ¬ (paleyGraph p).IsClique (U : Set (ZMod p)) → w U = 0) →
        (∀ (a : paleyGraph p ≃g paleyGraph p) (U : Finset (ZMod p)), w (U.image a) = w U) →
        (Matrix.of fun d e : (paleyGraph p).Dart =>
          w ({d.fst,d.snd} ∪ {e.fst,e.snd})).PosSemidef →
        (∑ i ∈ (univ.erase 0).erase 1, ∑ j ∈ ((univ.erase 0).erase 1).erase i,
          w ({0,1} ∪ {i,j})) ≤ (C * (p : ℝ) ^ ((1 : ℝ)/2 - ε))^2

theorem edge_reduction : H1 := by
  intro p hp inst hp1 y hy B hB h
  exact row_obstruction (zero_ne_one : (0 : ZMod p) ≠ 1) (paley_trans hp1) hy hB h

theorem main : H1 → H2 → type_of% @OMA.S_randomstrasse28_degree_four_sos_paley_clique.main := by
  classical
  intro h₁ h₂
  obtain ⟨ε,hε,hε',C,hC,N,hN⟩ := h₂
  refine ⟨ε,hε,C + 3,by positivity,N,?_⟩
  intro p hp hn h4
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hx := Real.one_le_rpow hp' (sub_nonneg.mpr hε')
  refine Real.sSup_le ?_ (by positivity)
  rintro t ⟨y,hy,rfl⟩
  by_contra! he
  have hb : 0 ≤ C * (p : ℝ) ^ ((1 : ℝ)/2 - ε) := by positivity
  obtain ⟨w,hd,hz,hi,hm,hw⟩ :=
    h₁ p h4 y hy _ hb (by linarith only [hx,he])
  exact hw.not_ge (hN p hn h4 w hd hz hi hm)

end OMA.R_randomstrasse28_degree_four_sos_paley_clique_R1
