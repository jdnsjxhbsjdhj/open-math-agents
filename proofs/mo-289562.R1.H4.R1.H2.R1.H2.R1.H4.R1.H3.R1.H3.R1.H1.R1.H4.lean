import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4

open OMA.S_mo_289562

/-!
The top homogeneous components of a submodule form its associated graded submodule
inside a weighted finite free module. Lifting homogeneous generators gives a strict
filtered presentation and identifies the associated graded kernel. A graded splitting
at the projective syzygy gives an idempotent on the presenting free module. The
filtered presentation restricts to an isomorphism on the range of that idempotent.
-/

section OppositeGrading

variable {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]

private def oppositeGrade (i : ℕ) : AddSubgroup Rᵐᵒᵖ :=
  (A i).comap (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom

private def oppositeGradeEquiv (i : ℕ) : A i ≃+ oppositeGrade A i where
  toFun x := ⟨MulOpposite.op x.1, x.2⟩
  invFun x := ⟨x.1.unop, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private instance gradedRingOppositeGrade : GradedRing (oppositeGrade A) where
  one_mem := show (1 : R) ∈ A 0 from SetLike.GradedOne.one_mem
  mul_mem {i j} {x y} hx hy := by
    change y.unop * x.unop ∈ A (i + j)
    rw [Nat.add_comm i j]
    exact SetLike.GradedMul.mul_mem (show y.unop ∈ A j from hy) (show x.unop ∈ A i from hx)
  toDecomposition := by
    let e := DirectSum.congrAddEquiv (oppositeGradeEquiv A)
    let f := e.toAddMonoidHom.comp ((DirectSum.decomposeAddEquiv A).toAddMonoidHom.comp
      (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom)
    have he : (DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom =
        (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) := by
      apply DirectSum.addHom_ext
      intro i a
      simp only [AddMonoidHom.comp_apply]
      change DirectSum.coeAddMonoidHom (oppositeGrade A)
          (DirectSum.map (fun j => (oppositeGradeEquiv A j).toAddMonoidHom) (DirectSum.of (fun j => ↥(A j)) i a)) = _
      rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    have hreal : ∀ x : Rᵐᵒᵖ, DirectSum.coeAddMonoidHom (oppositeGrade A) (f x) = x := by
      intro x
      change ((DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom)
          (DirectSum.decompose A x.unop) = x
      rw [he]
      exact congrArg MulOpposite.op ((DirectSum.decompose A).left_inv x.unop)
    refine DirectSum.Decomposition.ofAddHom (oppositeGrade A) f (AddMonoidHom.ext hreal) ?_
    apply AddMonoidHom.ext
    intro x
    have hf : Function.Surjective f :=
      (e.surjective.comp (DirectSum.decompose A).surjective).comp MulOpposite.opEquiv.symm.surjective
    obtain ⟨t, rfl⟩ := hf x
    change f (DirectSum.coeAddMonoidHom (oppositeGrade A) (f t)) = f t
    rw [hreal]

@[simp]
private lemma proj_oppositeGrade (q : ℕ) (x : R) :
    GradedRing.proj (oppositeGrade A) q (MulOpposite.op x) =
      MulOpposite.op (GradedRing.proj A q x) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ x
  · simp
  · intro j a
    have ha : MulOpposite.op (a : R) ∈ oppositeGrade A j := a.2
    simp only [GradedRing.proj_apply]
    by_cases h : j = q
    · subst j
      rw [DirectSum.decompose_of_mem_same _ ha, DirectSum.decompose_of_mem_same A a.2]
    · rw [DirectSum.decompose_of_mem_ne _ ha h, DirectSum.decompose_of_mem_ne A a.2 h]
      rfl
  · intro a b ha hb
    rw [MulOpposite.op_add, map_add, ha, hb, map_add, MulOpposite.op_add]

end OppositeGrading

namespace DegreeFiltration

open DirectSum

variable {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
variable {m : ℕ} (w : Fin m → ℕ)

abbrev Free (R : Type) (m : ℕ) := Fin m → R

def piece (q : ℕ) : Free R m →+ Free R m where
  toFun x i := if w i ≤ q then GradedRing.proj A (q - w i) (x i) else 0
  map_zero' := by ext i; split_ifs <;> simp
  map_add' x y := by ext i; by_cases h : w i ≤ q <;> simp [h]

def Below (q : ℕ) (x : Free R m) : Prop :=
  ∀ n ≥ q, piece A w n x = 0

def Pure (q : ℕ) (x : Free R m) : Prop :=
  piece A w q x = x

lemma proj_proj (j k : ℕ) (x : R) :
    GradedRing.proj A j (GradedRing.proj A k x) =
      if j = k then GradedRing.proj A k x else 0 := by
  have hmem : GradedRing.proj A k x ∈ A k := (decompose A x k).2
  by_cases h : j = k
  · subst j
    rw [if_pos rfl, GradedRing.proj_apply, decompose_of_mem_same A hmem]
  · rw [if_neg h, GradedRing.proj_apply, decompose_of_mem_ne A hmem (Ne.symm h)]

lemma piece_piece (q r : ℕ) (x : Free R m) :
    piece A w q (piece A w r x) = if q = r then piece A w r x else 0 := by
  ext i
  have eqn (n : ℕ) (v : Free R m) : piece A w n v i =
      if w i ≤ n then GradedRing.proj A (n - w i) (v i) else 0 := rfl
  rw [eqn q, eqn r]
  by_cases h : q = r
  · subst q
    simp only [if_true, eqn r]
    by_cases hr : w i ≤ r
    · simp only [if_pos hr, proj_proj, if_true]
    · simp [hr]
  · rw [if_neg h]
    change _ = (0 : R)
    by_cases hq : w i ≤ q <;> by_cases hr : w i ≤ r
    · simp only [if_pos hq, if_pos hr, proj_proj]
      exact if_neg (by omega)
    · simp [hq, hr]
    · simp [hq]
    · simp [hq]

lemma piece_smul (a : R) {s : ℕ} (ha : a ∈ A s) (q : ℕ) (x : Free R m) :
    piece A w q (a • x) = if s ≤ q then a • piece A w (q - s) x else 0 := by
  ext i
  by_cases hq : w i ≤ q
  · by_cases hs : s ≤ q
    · by_cases ht : w i ≤ q - s
      · have heq : q - w i - s = q - s - w i := by omega
        have hsq : s ≤ q - w i := by omega
        simp only [piece, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hq, if_pos, hs, ht,
          Pi.smul_apply, smul_eq_mul, GradedRing.proj_apply]
        rw [coe_decompose_mul_of_left_mem_of_le A ha hsq, heq]
      · have hsq : ¬ s ≤ q - w i := by omega
        simp only [piece, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hq, if_pos, hs, ht, if_false,
          Pi.smul_apply, smul_eq_mul, mul_zero, GradedRing.proj_apply]
        exact coe_decompose_mul_of_left_mem_of_not_le A ha hsq
    · have hsq : ¬ s ≤ q - w i := by omega
      simp only [piece, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hq, if_pos, hs, if_false,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, GradedRing.proj_apply]
      exact coe_decompose_mul_of_left_mem_of_not_le A ha hsq
  · by_cases hs : s ≤ q
    · have ht : ¬ w i ≤ q - s := by omega
      simp [piece, hq, hs, ht]
    · simp [piece, hq, hs]

def initial (K : Submodule R (Free R m)) : Submodule R (Free R m) where
  carrier := {x | ∀ q, ∃ y ∈ K, Below A w (q + 1) y ∧ piece A w q y = piece A w q x}
  zero_mem' := fun q => ⟨0, K.zero_mem, fun _ _ => map_zero _, rfl⟩
  add_mem' := by
    intro x x' hx hx' q
    obtain ⟨y, hy, hby, hpy⟩ := hx q
    obtain ⟨y', hy', hby', hpy'⟩ := hx' q
    refine ⟨y + y', K.add_mem hy hy', ?_, ?_⟩
    · intro n hn
      rw [map_add, hby n hn, hby' n hn, add_zero]
    · rw [map_add, map_add, hpy, hpy']
  smul_mem' := by
    intro a x hx
    refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ a
    · intro q
      exact ⟨0, K.zero_mem, fun _ _ => map_zero _, by simp⟩
    · intro s a q
      by_cases hsq : s ≤ q
      · obtain ⟨y, hy, hby, hpy⟩ := hx (q - s)
        refine ⟨(a : R) • y, K.smul_mem _ hy, ?_, ?_⟩
        · intro n hn
          rw [piece_smul A w a a.2, if_pos (by omega : s ≤ n),
            hby (n - s) (by omega), smul_zero]
        · rw [piece_smul A w a a.2, piece_smul A w a a.2, if_pos hsq, hpy, if_pos hsq]
      · refine ⟨0, K.zero_mem, (fun _ _ => map_zero _), ?_⟩
        rw [map_zero, piece_smul A w a a.2, if_neg hsq]
    · intro a b ha hb q
      obtain ⟨y, hy, hby, hpy⟩ := ha q
      obtain ⟨z, hz, hbz, hpz⟩ := hb q
      refine ⟨y + z, K.add_mem hy hz, ?_, ?_⟩
      · intro n hn
        rw [map_add, hby n hn, hbz n hn, add_zero]
      · rw [add_smul, map_add, map_add, hpy, hpz]

lemma piece_mem_initial {K : Submodule R (Free R m)} {x : Free R m}
    (hx : x ∈ initial A w K) (q : ℕ) : piece A w q x ∈ initial A w K := by
  intro r
  rw [piece_piece]
  split_ifs with h
  · subst r; exact hx q
  · exact ⟨0, K.zero_mem, fun _ _ => map_zero _, map_zero _⟩

lemma below_exists (x : Free R m) : ∃ q, Below A w q x := by
  classical
  have h (i : Fin m) : ∃ q : ℕ, ∀ d ≥ q, decompose A (x i) d = 0 := by
    refine ⟨((decompose A (x i)).support.sup id) + 1, ?_⟩
    intro d hd
    rw [← DFinsupp.notMem_support_iff]
    intro hm
    have hle := Finset.le_sup (f := id) hm
    change d ≤ _ at hle
    omega
  choose N hN using h
  refine ⟨(Finset.univ.sup fun i => N i + w i), ?_⟩
  intro q hq
  ext i
  have hi : N i + w i ≤ q := (Finset.le_sup (f := fun i => N i + w i) (Finset.mem_univ i)).trans hq
  change (if w i ≤ q then GradedRing.proj A (q - w i) (x i) else 0) = 0
  rw [if_pos (by omega), GradedRing.proj_apply, hN i _ (by omega)]
  rfl


lemma sum_pieces {q : ℕ} {x : Free R m} (hx : Below A w q x) :
    (∑ j ∈ Finset.range q, piece A w j x) = x := by
  classical
  ext i
  let e : ℕ ↪ ℕ := ⟨fun j => j + w i, fun _ _ h => Nat.add_right_cancel h⟩
  let T := (decompose A (x i)).support.map e
  have hT : T ⊆ Finset.range q := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    apply Finset.mem_range.mpr
    by_contra h
    have hle : q ≤ k + w i := Nat.le_of_not_gt h
    have hp := congrFun (hx (k + w i) hle) i
    change (if w i ≤ k + w i then GradedRing.proj A (k + w i - w i) (x i) else 0) = 0 at hp
    rw [if_pos (by omega), Nat.add_sub_cancel, GradedRing.proj_apply] at hp
    exact DFinsupp.mem_support_iff.mp hk (Subtype.ext hp)
  rw [Finset.sum_apply, ← Finset.sum_subset hT]
  · rw [Finset.sum_map]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (DirectSum.sum_support_decompose A (x i))
    change (if w i ≤ j + w i then GradedRing.proj A (j + w i - w i) (x i) else 0) = _
    rw [if_pos (by omega), Nat.add_sub_cancel, GradedRing.proj_apply]
  · intro j _ hj
    change (if w i ≤ j then GradedRing.proj A (j - w i) (x i) else 0) = 0
    by_cases hi : w i ≤ j
    · rw [if_pos hi, GradedRing.proj_apply]
      have hn : j - w i ∉ (decompose A (x i)).support := by
        intro h
        exact hj (Finset.mem_map.mpr ⟨j - w i, h, by change j - w i + w i = j; omega⟩)
      rw [DFinsupp.notMem_support_iff.mp hn]
      rfl
    · rw [if_neg hi]

lemma initial_generated_by_pure (K : Submodule R (Free R m)) :
    Submodule.span R {x | x ∈ initial A w K ∧ ∃ q, Pure A w q x} = initial A w K := by
  refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1) ?_
  intro x hx
  obtain ⟨q, hq⟩ := below_exists A w x
  rw [← sum_pieces A w hq]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨piece_mem_initial A w hx j, j, by
    simp [Pure, piece_piece]⟩

lemma exists_initial_generators [IsNoetherianRing R] (K : Submodule R (Free R m)) :
    ∃ (l : ℕ) (deg : Fin l → ℕ) (v : Fin l → Free R m),
      (∀ i, v i ∈ K) ∧ (∀ i, Below A w (deg i + 1) (v i)) ∧
      Submodule.span R (Set.range fun i => piece A w (deg i) (v i)) = initial A w K := by
  classical
  let G := {x | x ∈ initial A w K ∧ ∃ q, Pure A w q x}
  have eqG : Submodule.span R G = initial A w K := initial_generated_by_pure A w K
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (initial A w K)
  have hsG : (s : Set (Free R m)) ⊆ Submodule.span R G := by
    rw [eqG, ← hs]
    exact Submodule.subset_span
  obtain ⟨t, htG, hst⟩ := Submodule.subset_span_finite_of_subset_span hsG
  let e := (Fintype.equivFin {x : Free R m // x ∈ t}).symm
  have h (i : Fin (Fintype.card {x : Free R m // x ∈ t})) :
      ∃ (q : ℕ) (v : Free R m), v ∈ K ∧ Below A w (q + 1) v ∧ piece A w q v = (e i : Free R m) := by
    obtain ⟨hi, q, hpure⟩ := htG (e i).2
    obtain ⟨v, hv, hbelow, hpiece⟩ := hi q
    exact ⟨q, v, hv, hbelow, hpiece.trans hpure⟩
  choose deg v hv hb hp using h
  refine ⟨_, deg, v, hv, hb, ?_⟩
  have eqt : Set.range (fun i => piece A w (deg i) (v i)) = (t : Set (Free R m)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      change piece A w (deg i) (v i) ∈ (t : Set (Free R m))
      rw [hp]
      exact (e i).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      simp only [hp, e.apply_symm_apply]
  rw [eqt]
  exact le_antisymm (eqG ▸ Submodule.span_mono htG) (hs ▸ Submodule.span_le.mpr hst)


def matrixMap {l : ℕ} (v : Fin l → Free R m) : Free R l →ₗ[R] Free R m where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma matrix_mem {l : ℕ} (v : Fin l → Free R m) (K : Submodule R (Free R m))
    (hv : ∀ i, v i ∈ K) (x : Free R l) : matrixMap v x ∈ K := by
  change ∑ i, x i • v i ∈ K
  exact K.sum_mem fun i _ => K.smul_mem _ (hv i)

lemma below_mono {p q : ℕ} (hpq : p ≤ q) {x : Free R m} (hx : Below A w p x) :
    Below A w q x := fun j hj => hx j (hpq.trans hj)

lemma below_smul {s t : ℕ} {a : R} (ha : a ∈ A s) {v : Free R m}
    (hv : Below A w (t + 1) v) : Below A w (s + t + 1) (a • v) := by
  intro d hd
  rw [piece_smul A w a ha, if_pos (by omega), hv (d - s) (by omega), smul_zero]

lemma matrix_piece_below {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (hv : ∀ i, Below A w (deg i + 1) (v i)) (q : ℕ) (x : Free R l) :
    Below A w (q + 1) (matrixMap v (piece A deg q x)) := by
  intro j hj
  change piece A w j (∑ i, piece A deg q x i • v i) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : deg i ≤ q
  · have ha : piece A deg q x i ∈ A (q - deg i) := by
      change (if deg i ≤ q then GradedRing.proj A (q - deg i) (x i) else 0) ∈ _
      rw [if_pos hi]
      exact (decompose A (x i) (q - deg i)).2
    exact below_smul A w ha (hv i) j (by omega)
  · have hz : piece A deg q x i = 0 := if_neg hi
    rw [hz, zero_smul, map_zero]

lemma matrix_piece_lead {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (q : ℕ) (x : Free R l) :
    piece A w q (matrixMap v (piece A deg q x)) =
      matrixMap (fun i => piece A w (deg i) (v i)) (piece A deg q x) := by
  change piece A w q (∑ i, piece A deg q x i • v i) =
    ∑ i, piece A deg q x i • piece A w (deg i) (v i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : deg i ≤ q
  · have ha : piece A deg q x i ∈ A (q - deg i) := by
      change (if deg i ≤ q then GradedRing.proj A (q - deg i) (x i) else 0) ∈ _
      rw [if_pos hi]
      exact (decompose A (x i) (q - deg i)).2
    rw [piece_smul A w _ ha, if_pos (by omega), show q - (q - deg i) = deg i by omega]
  · have hz : piece A deg q x i = 0 := if_neg hi
    rw [hz, zero_smul, zero_smul, map_zero]

lemma matrix_below {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (hv : ∀ i, Below A w (deg i + 1) (v i)) {q : ℕ} {x : Free R l}
    (hx : Below A deg q x) : Below A w q (matrixMap v x) := by
  intro j hj
  rw [← sum_pieces A deg hx, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  exact matrix_piece_below A w deg v hv k x j (by have := Finset.mem_range.mp hk; omega)

lemma matrix_top_piece {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (hv : ∀ i, Below A w (deg i + 1) (v i)) {q : ℕ} {x : Free R l}
    (hx : Below A deg (q + 1) x) :
    piece A w q (matrixMap v x) =
      matrixMap (fun i => piece A w (deg i) (v i)) (piece A deg q x) := by
  conv_lhs => rw [← sum_pieces A deg hx, Finset.sum_range_succ, map_add, map_add]
  have hlower : piece A w q (matrixMap v (∑ j ∈ Finset.range q, piece A deg j x)) = 0 := by
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact matrix_piece_below A w deg v hv j x q (Finset.mem_range.mp hj)
  rw [hlower, zero_add, matrix_piece_lead]

lemma pure_below {q : ℕ} {x : Free R m} (hx : Pure A w q x) : Below A w (q + 1) x := by
  intro j hj
  conv_lhs => rw [← hx, piece_piece, if_neg (by omega : j ≠ q)]

lemma matrix_pure {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (hv : ∀ i, Pure A w (deg i) (v i)) (q : ℕ) (x : Free R l) :
    piece A w q (matrixMap v x) = matrixMap v (piece A deg q x) := by
  change piece A w q (∑ i, x i • v i) = ∑ i, piece A deg q x i • v i
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul (a : R) :
      piece A w q (a • v i) =
        (if deg i ≤ q then GradedRing.proj A (q - deg i) a else 0) • v i := by
    refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ a
    · by_cases h : deg i ≤ q <;> simp [h]
    · intro s a
      rw [piece_smul A w a a.2]
      by_cases h : q = s + deg i
      · subst q
        rw [if_pos (by omega), show s + deg i - s = deg i by omega, hv i,
          if_pos (by omega), Nat.add_sub_cancel, GradedRing.proj_apply,
          decompose_of_mem_same A a.2]
      · have hz (j : ℕ) (hj : j ≠ deg i) : piece A w j (v i) = 0 := by
          conv_lhs => rw [← hv i, piece_piece, if_neg hj]
        have hleft : (if s ≤ q then (a : R) • piece A w (q - s) (v i) else 0) = 0 := by
          split_ifs with hs
          · rw [hz _ (by omega), smul_zero]
          · rfl
        rw [hleft]
        by_cases hd : deg i ≤ q
        · rw [if_pos hd, GradedRing.proj_apply, decompose_of_mem_ne A a.2 (by omega)]
          exact (zero_smul R (v i)).symm
        · rw [if_neg hd, zero_smul]
    · intro a b ha hb
      rw [add_smul, map_add, ha, hb]
      by_cases h : deg i ≤ q <;> simp [h, add_smul]
  exact hmul (x i)


lemma leading_mem_initial {K : Submodule R (Free R m)} {x : Free R m} {q : ℕ}
    (hx : x ∈ K) (hbelow : Below A w (q + 1) x) :
    piece A w q x ∈ initial A w K := by
  intro j
  rw [piece_piece]
  split_ifs with hj
  · subst j
    exact ⟨x, hx, hbelow, rfl⟩
  · exact ⟨0, K.zero_mem, (fun j _ => map_zero _), map_zero _⟩

lemma liftBelow {l : ℕ} (K : Submodule R (Free R m)) (deg : Fin l → ℕ)
    (v : Fin l → Free R m) (hv : ∀ i, v i ∈ K) (hb : ∀ i, Below A w (deg i + 1) (v i))
    (hgen : Submodule.span R (Set.range fun i => piece A w (deg i) (v i)) = initial A w K)
    (q : ℕ) (x : Free R m) (hx : x ∈ K) (hxb : Below A w q x) :
    ∃ y : Free R l, Below A deg q y ∧ matrixMap v y = x := by
  induction q generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using (sum_pieces A w hxb).symm
    subst x
    exact ⟨0, fun _ _ => map_zero _, map_zero _⟩
  | succ q ih =>
    let vg := fun i => piece A w (deg i) (v i)
    have htop : piece A w q x ∈ Submodule.span R (Set.range vg) :=
      hgen ▸ leading_mem_initial A w hx hxb
    obtain ⟨y, hy⟩ := Submodule.mem_span_range_iff_exists_fun R |>.mp htop
    change matrixMap vg y = piece A w q x at hy
    let yq := piece A deg q y
    have hyq : Below A deg (q + 1) yq :=
      pure_below A deg (show Pure A deg q yq by simp [Pure, yq, piece_piece])
    have hytop : piece A w q (matrixMap v yq) = piece A w q x := by
      rw [matrix_top_piece A w deg v hb hyq, show piece A deg q yq = yq by
        simp [yq, piece_piece], ← matrix_pure A w deg vg
        (fun i => by simp [Pure, vg, piece_piece]), hy, piece_piece, if_pos rfl]
    have hdiff : x - matrixMap v yq ∈ K :=
      K.sub_mem hx (matrix_mem v K hv yq)
    have hdb : Below A w q (x - matrixMap v yq) := by
      intro j hj
      rw [map_sub]
      by_cases he : j = q
      · subst j
        rw [hytop, sub_self]
      · have hj' : q + 1 ≤ j := by omega
        rw [hxb j hj', matrix_below A w deg v hb hyq j hj', sub_zero]
    obtain ⟨y', hy', he⟩ := ih _ hdiff hdb
    refine ⟨y' + yq, ?_, by rw [map_add, he, sub_add_cancel]⟩
    intro j hj
    rw [map_add, hy' j (by omega), hyq j hj, add_zero]

lemma matrix_range {l : ℕ} (K : Submodule R (Free R m)) (deg : Fin l → ℕ)
    (v : Fin l → Free R m) (hv : ∀ i, v i ∈ K) (hb : ∀ i, Below A w (deg i + 1) (v i))
    (hgen : Submodule.span R (Set.range fun i => piece A w (deg i) (v i)) = initial A w K) :
    LinearMap.range (matrixMap v) = K := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact matrix_mem v K hv y
  · intro x hx
    obtain ⟨q, hq⟩ := below_exists A w x
    obtain ⟨y, _, hy⟩ := liftBelow A w K deg v hv hb hgen q x hx hq
    exact ⟨y, hy⟩

lemma initial_ker_matrix {l : ℕ} (K : Submodule R (Free R m)) (deg : Fin l → ℕ)
    (v : Fin l → Free R m) (hv : ∀ i, v i ∈ K) (hb : ∀ i, Below A w (deg i + 1) (v i))
    (hgen : Submodule.span R (Set.range fun i => piece A w (deg i) (v i)) = initial A w K) :
    initial A deg (LinearMap.ker (matrixMap v)) =
      LinearMap.ker (matrixMap fun i => piece A w (deg i) (v i)) := by
  let vg := fun i => piece A w (deg i) (v i)
  have hvg (i : Fin l) : Pure A w (deg i) (vg i) := by simp [Pure, vg, piece_piece]
  ext x
  constructor
  · intro hx
    apply LinearMap.mem_ker.mpr
    obtain ⟨q, hq⟩ := below_exists A deg x
    rw [← sum_pieces A deg hq, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨y, hy, hyb, hp⟩ := hx j
    rw [← hp, ← matrix_top_piece A w deg v hb hyb, LinearMap.mem_ker.mp hy, map_zero]
  · intro hx q
    let u := piece A deg q x
    have hub : Below A deg (q + 1) u :=
      pure_below A deg (by simp [Pure, u, piece_piece])
    have hmu : matrixMap v u ∈ K := matrix_mem v K hv u
    have hmtop : piece A w q (matrixMap v u) = 0 := by
      rw [matrix_top_piece A w deg v hb hub, show piece A deg q u = u by
        simp [u, piece_piece], ← matrix_pure A w deg vg hvg, LinearMap.mem_ker.mp hx, map_zero]
    have hmb : Below A w q (matrixMap v u) := by
      intro j hj
      by_cases he : j = q
      · simpa [he] using hmtop
      · exact matrix_below A w deg v hb hub j (by omega)
    obtain ⟨y, hyb, hy⟩ := liftBelow A w K deg v hv hb hgen q _ hmu hmb
    refine ⟨u - y, LinearMap.mem_ker.mpr (by rw [map_sub, hy, sub_self]), ?_, ?_⟩
    · intro j hj
      rw [map_sub, hub j hj, hyb j (by omega), sub_zero]
    · rw [map_sub, hyb q le_rfl, sub_zero]
      simp [u, piece_piece]


lemma matrixMap_columns {l : ℕ} (t : Free R l →ₗ[R] Free R m) (x : Free R l) :
    matrixMap (fun i => t (Pi.single i (1 : R))) x = t x := by
  classical
  have hx : x = ∑ i : Fin l, x i • Pi.single i (1 : R) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    matrixMap (fun i => t (Pi.single i (1 : R))) x =
        ∑ i, t (x i • Pi.single i (1 : R)) := by
      change (∑ i, x i • t (Pi.single i (1 : R))) = ∑ i, t (x i • Pi.single i (1 : R))
      simp only [map_smul]
    _ = t x := by rw [← map_sum, ← hx]

set_option maxHeartbeats 1500000 in
lemma projective_of_initial [IsNoetherianRing R] (K : Submodule R (Free R m))
    [Module.Projective R (initial A w K)] : Module.Projective R K := by
  classical
  obtain ⟨l, deg, v, hv, hb, hgen⟩ := exists_initial_generators A w K
  let vg := fun i => piece A w (deg i) (v i)
  have hvg (i : Fin l) : Pure A w (deg i) (vg i) := by simp [Pure, vg, piece_piece]
  let g : Free R l →ₗ[R] initial A w K := (matrixMap vg).codRestrict _ (fun x => by
    change ∑ i, x i • vg i ∈ initial A w K
    rw [← hgen]
    exact Submodule.mem_span_range_iff_exists_fun R |>.mpr ⟨x, rfl⟩)
  have hg : Function.Surjective g := by
    intro x
    have hx : (x : Free R m) ∈ Submodule.span R (Set.range vg) := by
      rw [hgen]
      exact x.2
    obtain ⟨y, hy⟩ := Submodule.mem_span_range_iff_exists_fun R |>.mp hx
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  let t := s.comp g
  have hgt (x : Free R l) : matrixMap vg (t x) = matrixMap vg x := by
    have h := LinearMap.congr_fun hs (g x)
    exact congrArg Subtype.val h
  have htk (x : Free R l) (h : matrixMap vg x = 0) : t x = 0 := by
    have hx : g x = 0 := Subtype.ext h
    change s (g x) = 0
    rw [hx, map_zero]
  let tg (i : Fin l) := t (Pi.single i (1 : R))
  have ht (x : Free R l) : matrixMap tg x = t x := matrixMap_columns t x
  let ev (i : Fin l) := piece A deg (deg i) (tg i)
  let e := matrixMap ev
  have hev (i : Fin l) : Pure A deg (deg i) (ev i) := by simp [Pure, ev, piece_piece]
  have hecomm (q : ℕ) (x : Free R l) : piece A deg q (e x) = e (piece A deg q x) :=
    matrix_pure A deg deg ev hev q x
  have hepiece (q : ℕ) (x : Free R l) : e (piece A deg q x) = piece A deg q (t (piece A deg q x)) := by
    rw [← ht, matrix_piece_lead A deg deg tg q x]
  have hge (x : Free R l) : matrixMap vg (e x) = matrixMap vg x := by
    obtain ⟨q, hq⟩ := below_exists A deg x
    rw [← sum_pieces A deg hq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hepiece, ← matrix_pure A w deg vg hvg, hgt, matrix_pure A w deg vg hvg, piece_piece, if_pos rfl]
  have hek (x : Free R l) (hx : matrixMap vg x = 0) : e x = 0 := by
    obtain ⟨q, hq⟩ := below_exists A deg x
    conv_lhs => rw [← sum_pieces A deg hq, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [hepiece, htk, map_zero]
    rw [← matrix_pure A w deg vg hvg, hx, map_zero]
  have hee (x : Free R l) : e (e x) = e x := by
    have h : matrixMap vg (e x - x) = 0 := by rw [map_sub, hge, sub_self]
    exact sub_eq_zero.mp (by simpa only [map_sub] using hek (e x - x) h)
  let E := LinearMap.range e
  have hes (x : Free R l) (hx : x ∈ E) : e x = x := by
    obtain ⟨y, rfl⟩ := hx
    exact hee y
  letI : Module.Projective R E :=
    Module.Projective.of_split E.subtype e.rangeRestrict
      (LinearMap.ext fun y => Subtype.ext (hes y.1 y.2))
  let f : E →ₗ[R] K := ((matrixMap v).comp E.subtype).codRestrict _ (fun x =>
    matrix_mem v K hv x.1)
  have hinj (x : Free R l) (hx : x ∈ E) (hz : matrixMap v x = 0) (q : ℕ)
      (hbelow : Below A deg q x) : x = 0 := by
    induction q with
    | zero => simpa using (sum_pieces A deg hbelow).symm
    | succ q ih =>
      have h0 : matrixMap vg (piece A deg q x) = 0 := by
        rw [← matrix_top_piece A w deg v hb hbelow, hz, map_zero]
      have hf : piece A deg q x = 0 := by
        calc
          piece A deg q x = piece A deg q (e x) := congrArg (piece A deg q) (hes x hx).symm
          _ = e (piece A deg q x) := hecomm q x
          _ = 0 := hek _ h0
      apply ih
      intro j hj
      by_cases hjq : j = q
      · simpa [hjq] using hf
      · exact hbelow j (by omega)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, hq⟩ := below_exists A deg (x : Free R l)
    exact Subtype.ext (hinj x x.2 (congrArg Subtype.val hx) q hq)
  have hsurj (q : ℕ) (x : Free R m) (hx : x ∈ K) (hq : Below A w q x) :
      ∃ y ∈ E, matrixMap v y = x := by
    induction q generalizing x with
    | zero =>
      have hz : x = 0 := by simpa using (sum_pieces A w hq).symm
      exact ⟨0, E.zero_mem, by simp [hz]⟩
    | succ q ih =>
      obtain ⟨y, hyb, hy⟩ := liftBelow A w K deg v hv hb hgen (q + 1) x hx hq
      have heyb : Below A deg (q + 1) (e y) := by
        intro j hj
        rw [hecomm, hyb j hj, map_zero]
      have hpt : piece A w q (matrixMap v (e y)) = piece A w q x := by
        rw [matrix_top_piece A w deg v hb heyb, hecomm, hge,
          ← matrix_top_piece A w deg v hb hyb, hy]
      have hyK : matrixMap v (e y) ∈ K := matrix_mem v K hv _
      have hlow : Below A w q (x - matrixMap v (e y)) := by
        intro j hj
        rw [map_sub]
        by_cases hjq : j = q
        · subst j
          rw [hpt, sub_self]
        · rw [hq j (by omega), matrix_below A w deg v hb heyb j (by omega), sub_zero]
      obtain ⟨z, hz, hze⟩ := ih _ (K.sub_mem hx hyK) hlow
      exact ⟨z + e y, E.add_mem hz ⟨y, rfl⟩, by rw [map_add, hze, sub_add_cancel]⟩
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨q, hq⟩ := below_exists A w (x : Free R m)
    obtain ⟨y, hy, h⟩ := hsurj q x x.2 hq
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩)


open CategoryTheory CategoryTheory.Abelian

set_option maxHeartbeats 1200000 in
lemma pd_of_initial [IsNoetherianRing R] (d : ℕ) (K : Submodule R (Free R m))
    (h : HasProjectiveDimensionLE (ModuleCat.of R (initial A w K)) d) :
    HasProjectiveDimensionLE (ModuleCat.of R K) d := by
  induction d generalizing m with
  | zero =>
    letI : Projective (ModuleCat.of R (initial A w K)) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr h
    letI : Module.Projective R (initial A w K) :=
      (ModuleCat.of R (initial A w K)).projective_of_module_projective
    letI : Module.Projective R K := projective_of_initial A w K
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | succ d ih =>
    obtain ⟨l, deg, v, hv, hb, hgen⟩ := exists_initial_generators A w K
    let vg := fun i => piece A w (deg i) (v i)
    let f : Free R l →ₗ[R] K := (matrixMap v).codRestrict _ (matrix_mem v K hv)
    let g : Free R l →ₗ[R] initial A w K := (matrixMap vg).codRestrict _ (fun x => by
      change ∑ i, x i • vg i ∈ initial A w K
      rw [← hgen]
      exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨x, rfl⟩)
    have hf : Function.Surjective f := by
      intro x
      have hx : (x : Free R m) ∈ LinearMap.range (matrixMap v) := by
        rw [matrix_range A w K deg v hv hb hgen]
        exact x.2
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, Subtype.ext hy⟩
    have hg : Function.Surjective g := by
      intro x
      have hx : (x : Free R m) ∈ Submodule.span R (Set.range vg) := by
        rw [hgen]
        exact x.2
      obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
      exact ⟨y, Subtype.ext hy⟩
    have hfex := LinearMap.shortExact_shortComplexKer hf
    have hgex := LinearMap.shortExact_shortComplexKer hg
    have hgK : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker g)) d :=
      (hgex.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp h
    have hfK : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker f)) d := by
      apply ih deg
      have hkerf : LinearMap.ker f = LinearMap.ker (matrixMap v) := LinearMap.ker_codRestrict ..
      have hkerg : LinearMap.ker g = LinearMap.ker (matrixMap vg) := LinearMap.ker_codRestrict ..
      rw [hkerf, initial_ker_matrix A w K deg v hv hb hgen, ← hkerg]
      exact hgK
    exact (hfex.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr hfK

def freeOne : R ≃ₗ[R] Free R 1 where
  toFun r := fun _ => r
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; rw [show i = 0 from Subsingleton.elim _ _]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pd_cyclic_of_homogeneous [IsNoetherianRing R] (n : ℕ)
    (h : ∀ I : Submodule R R, (∀ x ∈ I, ∀ q, GradedRing.proj A q x ∈ I) →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n) (I : Submodule R R) :
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (n + 1) := by
  let e : R ≃ₗ[R] Free R 1 := freeOne
  let K := I.map e.toLinearMap
  let w : Fin 1 → ℕ := fun _ => 0
  let J := (initial A w K).comap e.toLinearMap
  have hJ : ∀ x ∈ J, ∀ q, GradedRing.proj A q x ∈ J := by
    intro x hx q
    change e (GradedRing.proj A q x) ∈ initial A w K
    have hp : e (GradedRing.proj A q x) = piece A w q (e x) := by
      ext i
      change GradedRing.proj A q x = if 0 ≤ q then GradedRing.proj A (q - 0) x else 0
      simp
    rw [hp]
    exact piece_mem_initial A w hx q
  let eqK : I ≃ₗ[R] K := Submodule.equivMapOfInjective _ e.injective I
  let jmap : J →ₗ[R] initial A w K :=
    (e.toLinearMap.comp J.subtype).codRestrict _ (fun x => x.2)
  let eqJ : J ≃ₗ[R] initial A w K := LinearEquiv.ofBijective jmap
    ⟨fun x y hh => Subtype.ext (e.injective (congrArg Subtype.val hh)),
      fun x => ⟨⟨e.symm x, by change e (e.symm x) ∈ initial A w K; rw [e.apply_symm_apply]; exact x.2⟩,
        Subtype.ext (e.apply_symm_apply x.1)⟩⟩
  have hJex := LinearMap.shortExact_shortComplexKer J.mkQ_surjective
  have hIex := LinearMap.shortExact_shortComplexKer I.mkQ_surjective
  have hJq : HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ J)) (n + 2) :=
    letI := h J hJ
    hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by omega)
  have hJpd : HasProjectiveDimensionLE (ModuleCat.of R J) n := by
    have hker := (hJex.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hJq
    change HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker J.mkQ)) n at hker
    rwa [Submodule.ker_mkQ] at hker
  have hinit : HasProjectiveDimensionLE (ModuleCat.of R (initial A w K)) n :=
    letI := hJpd
    hasProjectiveDimensionLT_of_iso eqJ.toModuleIso (n + 1)
  have hK := pd_of_initial A w n K hinit
  have hI : HasProjectiveDimensionLE (ModuleCat.of R I) n :=
    letI := hK
    hasProjectiveDimensionLT_of_iso eqK.symm.toModuleIso (n + 1)
  apply (hIex.hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr
  change HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker I.mkQ)) n
  rwa [Submodule.ker_mkQ]

end DegreeFiltration

open CategoryTheory CategoryTheory.Abelian DegreeFiltration

private lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)


theorem h4 : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro R _ _ A _ n h I
  let B := oppositeGrade A
  have hleft : ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
      (∀ x ∈ J, ∀ q, GradedRing.proj B q x ∈ J) →
      HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n := by
    intro J hJ
    apply (projDim_le_iff _ n).mp
    apply h J
    intro x hx q
    have hz := hJ (MulOpposite.op x.unop) (by simpa only [MulOpposite.op_unop] using hx) q
    change GradedRing.proj (oppositeGrade A) q (MulOpposite.op x.unop) ∈ J at hz
    rwa [proj_oppositeGrade] at hz
  exact (projDim_le_iff _ (n + 1)).mpr (pd_cyclic_of_homogeneous B n hleft I)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4.h4
