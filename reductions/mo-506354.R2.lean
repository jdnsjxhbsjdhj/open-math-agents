import OMAStatements.S_mo_506354
import Mathlib

-- Credit: @erubboli
namespace OMA.R_mo_506354_R2

open OMA.S_mo_506354 Set Filter Topology
open scoped Cardinal Classical

/-- Finite interpolation using a strict bound on each coordinate. -/
def H1 : Prop := ∀ (s : Finset (Plane × Plane)) (x : Plane),
    (∀ p ∈ s, x ≠ p.1) →
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ j, 2 * |p.2 j - q.2 j| < dist p.1 q.1) →
    ∃ y : Plane, ∀ p ∈ s, ∀ j, 2 * |y j - p.2 j| < dist x p.1

/-- The remaining set-theoretic thinning question only compares the same
column of two rows. No order, filter or extension property is assumed. -/
def H2 : Prop := MartinsAxiomAlephOne → ∀ A B : Set Plane,
    IsAlephOneDense A → IsAlephOneDense B →
    ∃ R ⊆ A ×ˢ B, (∀ x ∈ A, Dense {y | (x,y) ∈ R}) ∧
      (∀ y ∈ B, Dense {x | (x,y) ∈ R}) ∧
      ∀ (n : ℕ) (T : Set (Fin n → Plane × Plane)),
        (∀ f ∈ T, ∀ i, f i ∈ R) →
        (∀ f ∈ T, ∀ i j, i ≠ j → ((f i).2 ≠ (f j).2 ∧
          ∀ k, 2 * |(f i).2 k - (f j).2 k| < dist (f i).1 (f j).1)) →
        (∀ f ∈ T, ∀ g ∈ T,
          (∀ i, f i = g i ∨ ((f i).2 ≠ (g i).2 ∧
            ∀ j, 2 * |(f i).2 j - (g i).2 j| < dist (f i).1 (g i).1)) → f = g) → T.Countable

-- Coordinate interpolation and the final graph extraction adapt the corresponding R1 arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/281cfeb0b5b1e82fe4cf1a051a2f8a7d63985504/reductions/mo-506354.R1.lean#L37-L82 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/281cfeb0b5b1e82fe4cf1a051a2f8a7d63985504/reductions/mo-506354.R1.lean#L105-L179 (via LTS Wiki)
-- Credit: @bigdegenenergy.
/-- The two intervals can be solved separately, avoiding an extension
assumption for Euclidean balls. -/
lemma interpolate : H1 := by
  intro s x fresh strict
  by_cases hs : s.Nonempty
  · have scalar (j : Fin 2) : ∃ z : ℝ, ∀ p ∈ s, 2 * |z - p.2 j| < dist x p.1 := by
      let L := fun p : Plane × Plane => p.2 j - dist x p.1 / 2
      let U := fun p : Plane × Plane => p.2 j + dist x p.1 / 2
      have gap : s.sup' hs L < s.inf' hs U := by
        apply (Finset.sup'_lt_iff hs).mpr
        intro p hp
        apply (Finset.lt_inf'_iff hs).mpr
        intro q hq
        unfold L U
        by_cases e : p = q
        · subst q
          linarith [dist_pos.mpr (fresh p hp)]
        · have h := dist_triangle p.1 x q.1
          rw [dist_comm p.1 x] at h
          linarith [strict p hp q hq e j, le_abs_self (p.2 j - q.2 j)]
      obtain ⟨z, hz, hz'⟩ := exists_between gap
      refine ⟨z, fun p hp => ?_⟩
      have h := (Finset.le_sup' L hp).trans_lt hz
      have h' := hz'.trans_le (Finset.inf'_le U hp)
      unfold L at h
      unfold U at h'
      have : |z - p.2 j| < dist x p.1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    choose y hy using scalar
    exact ⟨WithLp.toLp 2 y, fun p hp j => hy j p hp⟩
  · exact ⟨0, by simp [Finset.not_nonempty_iff_eq_empty.mp hs]⟩

lemma coordinate_bound (u v : Plane) (d : ℝ) (h : ∀ j, 2 * |u j - v j| < d) :
    dist u v ≤ d := by
  have hd : 0 < d := lt_of_le_of_lt (by positivity) (h 0)
  have each (j : Fin 2) : (2 * |u j - v j|)^2 ≤ d^2 :=
    pow_le_pow_left₀ (by positivity) (h j).le _
  have e := EuclideanSpace.dist_sq_eq u v
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq] at e
  nlinarith [each 0, each 1, dist_nonneg (x := u) (y := v)]

/-- The open off-diagonal comparisons can be enforced on countably many
charts. On each chart the only comparisons left concern a single column. -/
lemma countable_charts {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {T : Set X} (V : Set (X × X)) (ho : IsOpen V) (self : ∀ x ∈ T, (x,x) ∈ V)
    (localCount : ∀ U ⊆ T, U ×ˢ U ⊆ V → U.Countable) : T.Countable := by
  have patch (x : X) (hx : x ∈ T) : ∃ U ∈ 𝓝[T] x, U ⊆ T ∧ U ×ˢ U ⊆ V := by
    obtain ⟨s, hs, t, ht, sub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (self x hx))
    refine ⟨(s ∩ t) ∩ T, inter_mem (nhdsWithin_le_nhds (inter_mem hs ht)) self_mem_nhdsWithin,
      inter_subset_right, ?_⟩
    exact fun z hz => sub ⟨hz.1.1.1, hz.2.1.2⟩
  choose! U hU hsub hpair using patch
  obtain ⟨C, hC, hc, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  exact (hc.biUnion (fun x hx => localCount _ (hsub x (hC hx)) (hpair x (hC hx)))).mono cov

lemma countable_matchings {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (R : Set X) (V : X → X → Prop) (ho : IsOpen {p : X × X | V p.1 p.2})
    (irr : ∀ x, ¬ V x x)
    (diag : ∀ (n : ℕ) (T : Set (Fin n → X)), (∀ f ∈ T, ∀ i, f i ∈ R) →
      (∀ f ∈ T, ∀ i j, i ≠ j → V (f i) (f j)) →
      (∀ f ∈ T, ∀ g ∈ T, (∀ i, f i = g i ∨ V (f i) (g i)) → f = g) → T.Countable)
    (S : Set (Finset X)) (mem : ∀ s ∈ S, ∀ x ∈ s, x ∈ R)
    (good : ∀ s ∈ S, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → V x y)
    (bad : ∀ s ∈ S, ∀ t ∈ S, (∀ x ∈ s, ∀ y ∈ t, x ≠ y → V x y) → s = t) :
    S.Countable := by
  let W (n : ℕ) := {f : Fin n → X | Function.Injective f ∧ Finset.univ.image f ∈ S}
  have rows (n : ℕ) : (W n).Countable := by
    let O := ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
      {p : (Fin n → X) × (Fin n → X) | V (p.1 i) (p.2 j)}
    have openO : IsOpen O := by
      apply isOpen_iInter_of_finite; intro i
      apply isOpen_iInter_of_finite; intro j
      apply isOpen_iInter_of_finite; intro _
      exact ho.preimage (show Continuous (fun p : (Fin n → X) × (Fin n → X) =>
        (p.1 i, p.2 j)) by fun_prop)
    have inside (f : Fin n → X) (i : Fin n) : f i ∈ Finset.univ.image f :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    apply countable_charts O openO
    · intro f hf
      simp only [O, mem_iInter, mem_ofPred_eq]
      exact fun i j hij => good _ hf.2 _ (inside f i) _ (inside f j) (hf.1.ne hij)
    intro U hU hpair
    apply diag n U (fun f hf i => mem _ (hU hf).2 _ (inside f i))
    · intro f hf i j hne
      exact good _ (hU hf).2 _ (inside f i) _ (inside f j) ((hU hf).1.ne hne)
    intro f hf g hg hdiag
    have off := hpair (show (f,g) ∈ U ×ˢ U from ⟨hf,hg⟩)
    simp only [O, mem_iInter, mem_ofPred_eq] at off
    have eq := bad _ (hU hf).2 _ (hU hg).2 (by
      intro x hx y hy hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases h : i = j
      · subst j; exact (hdiag i).resolve_left hne
      · exact off i j h)
    funext i
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (eq ▸ inside f i : f i ∈ Finset.univ.image g)
    by_cases hij : i = j
    · subst j; exact hj.symm
    · exact (irr _ (hj ▸ off i j hij)).elim
  refine (countable_iUnion (fun n => (rows n).image (fun f => Finset.univ.image f))).mono ?_
  intro s hs
  let f : Fin s.card → X := fun i => (s.equivFin.symm i).val
  have eq : Finset.univ.image f = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (s.equivFin.symm i).prop
    · intro hx
      exact Finset.mem_image.mpr ⟨s.equivFin ⟨x,hx⟩, Finset.mem_univ _, by simp [f]⟩
  exact mem_iUnion.mpr ⟨s.card, f, ⟨Subtype.val_injective.comp s.equivFin.symm.injective,
    by rwa [eq]⟩, eq⟩

/-- The MA application for a symmetric open compatibility graph. The
requests are subsets of vertices which the resulting clique must meet. -/
lemma select_clique {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (ma : MartinsAxiomAlephOne) (R : Set X) (V : X → X → Prop)
    (ho : IsOpen {p : X × X | V p.1 p.2}) (irr : ∀ x, ¬ V x x)
    (sym : ∀ x y, V x y → V y x)
    (diag : ∀ (n : ℕ) (T : Set (Fin n → X)), (∀ f ∈ T, ∀ i, f i ∈ R) →
      (∀ f ∈ T, ∀ i j, i ≠ j → V (f i) (f j)) →
      (∀ f ∈ T, ∀ g ∈ T, (∀ i, f i = g i ∨ V (f i) (g i)) → f = g) → T.Countable)
    (I : Type) (size : Cardinal.mk I ≤ ℵ₁) (request : I → Set X)
    (extend : ∀ (i : I) (s : Finset X), (∀ x ∈ s, x ∈ R) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → V x y) →
      (∀ x ∈ s, x ∉ request i) → ∃ z ∈ request i, z ∈ R ∧ ∀ x ∈ s, V z x) :
    ∃ G ⊆ R, (∀ x ∈ G, ∀ y ∈ G, x ≠ y → V x y) ∧ ∀ i, (G ∩ request i).Nonempty := by
  let valid (s : Finset X) := (∀ x ∈ s, x ∈ R) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → V x y
  let P := OrderDual {s : Finset X // valid s}
  let data : P → Finset X := fun p => (OrderDual.ofDual p).val
  have vp (p : P) : valid (data p) := (OrderDual.ofDual p).prop
  have order (p q : P) : p ≤ q ↔ data q ⊆ data p := Iff.rfl
  let _ : Nonempty P := ⟨OrderDual.toDual (show {s : Finset X // valid s} from ⟨∅, by simp [valid]⟩)⟩
  have ccc : HasCountableChainCondition P := by
    intro T incompatible
    have bad : ∀ s ∈ data '' T, ∀ t ∈ data '' T,
        (∀ x ∈ s, ∀ y ∈ t, x ≠ y → V x y) → s = t := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ cross
      by_contra ne
      apply incompatible p hp q hq (fun e => ne (congrArg data e))
      have vu : valid (data p ∪ data q) := by
        constructor
        · intro x hx
          exact (Finset.mem_union.mp hx).elim ((vp p).1 x) ((vp q).1 x)
        intro x hx y hy hne
        rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
        · exact (vp p).2 x hx y hy hne
        · exact cross x hx y hy hne
        · exact sym _ _ (cross y hy x hx hne.symm)
        · exact (vp q).2 x hx y hy hne
      exact ⟨OrderDual.toDual (show {s : Finset X // valid s} from ⟨_, vu⟩),
        Finset.subset_union_left, Finset.subset_union_right⟩
    have hc := countable_matchings R V ho irr diag (data '' T)
      (by rintro _ ⟨p, -, rfl⟩; exact (vp p).1)
      (by rintro _ ⟨p, -, rfl⟩; exact (vp p).2) bad
    have inj : Function.Injective data := fun _ _ h => Subtype.ext h
    exact (hc.preimage inj).mono (subset_preimage_image data T)
  let D (i : I) := {p : P | ∃ x ∈ data p, x ∈ request i}
  have dens (i : I) (p : P) : ∃ q ∈ D i, q ≤ p := by
    by_cases done : p ∈ D i
    · exact ⟨p, done, le_rfl⟩
    obtain ⟨z, hz, hR, hV⟩ := extend i (data p) (vp p).1 (vp p).2
      (fun x hx h => done ⟨x,hx,h⟩)
    have vi : valid (insert z (data p)) := by
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hR
        · exact (vp p).1 x hx
      intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with rfl|hold
      · exact hV y ((Finset.mem_insert.mp hy).resolve_left hne.symm)
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact sym _ _ (hV x hold)
      · exact (vp p).2 x hold y hy hne
    exact ⟨OrderDual.toDual (show {s : Finset X // valid s} from ⟨_,vi⟩),
      ⟨z, Finset.mem_insert_self _ _, hz⟩, Finset.subset_insert _ _⟩
  obtain ⟨F, -, -, directed, meets⟩ := ma P ccc I size D dens
  refine ⟨{x | ∃ p ∈ F, x ∈ data p}, ?_, ?_, ?_⟩
  · rintro x ⟨p, -, hx⟩
    exact (vp p).1 x hx
  · rintro x ⟨p, hp, hx⟩ y ⟨q, hq, hy⟩ hne
    obtain ⟨u, -, hu, hv⟩ := directed p hp q hq
    exact (vp u).2 x ((order _ _).mp hu hx) y ((order _ _).mp hv hy) hne
  · intro i
    obtain ⟨p, hp, x, hx, hr⟩ := meets i
    exact ⟨x, ⟨p, hp, hx⟩, hr⟩

lemma plane_size {A : Set Plane} (ha : IsAlephOneDense A) : Cardinal.mk A = ℵ₁ := by
  simpa using ha univ isOpen_univ univ_nonempty

lemma far_point (s : Finset (Plane × Plane)) (y : Plane) :
    ∃ x : Plane, ∀ p ∈ s, ∀ j, 2 * |y j - p.2 j| < dist x p.1 := by
  let radius := fun p : Plane × Plane => ‖p.1‖ +
    ∑ j : Fin 2, 2 * |y j - p.2 j|
  obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ Plane (∑ p ∈ s, radius p)
  refine ⟨x, fun p hp j => ?_⟩
  have h : radius p < ‖x‖ := lt_of_le_of_lt (Finset.single_le_sum
    (f := radius) (fun q _ => by unfold radius; positivity) hp) hx
  have hj := Finset.single_le_sum (f := fun j : Fin 2 => 2 * |y j - p.2 j|)
    (fun _ _ => by positivity) (Finset.mem_univ j)
  have ht := dist_triangle x p.1 0
  rw [dist_zero_right, dist_zero_right] at ht
  unfold radius at h
  linarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_506354.main := by
  intro interp thin ma A B ha hb
  obtain ⟨R, sub, rows, cols, diag⟩ := thin ma A B ha hb
  let V := fun p q : Plane × Plane => p.2 ≠ q.2 ∧
    ∀ j, 2 * |p.2 j - q.2 j| < dist p.1 q.1
  have ho : IsOpen {p : (Plane × Plane) × (Plane × Plane) | V p.1 p.2} := by
    simp only [V, ofPred_and, ofPred_forall]
    apply IsOpen.inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have sym (p q : Plane × Plane) (h : V p q) : V q p := by
    refine ⟨h.1.symm, fun j => ?_⟩
    rw [abs_sub_comm, dist_comm]
    exact h.2 j
  let request : (↥A ⊕ ↥B) → Set (Plane × Plane) := Sum.elim
    (fun x => {p | p.1 = x.val}) (fun y => {p | p.2 = y.val})
  have size : Cardinal.mk (↥A ⊕ ↥B) ≤ ℵ₁ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id, plane_size ha, plane_size hb]
    exact (Cardinal.add_eq_self (Cardinal.aleph0_le_aleph _)).le
  have extension (i : ↥A ⊕ ↥B) (s : Finset (Plane × Plane)) (_ : ∀ p ∈ s, p ∈ R)
      (good : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → V p q) (miss : ∀ p ∈ s, p ∉ request i) :
      ∃ z ∈ request i, z ∈ R ∧ ∀ p ∈ s, V z p := by
    cases i with
    | inl x =>
      let U := {y : Plane | ∀ p ∈ s, ∀ j, 2 * |y j - p.2 j| < dist x.val p.1}
      have hu : IsOpen U := by
        simp only [U, ofPred_forall]
        apply isOpen_biInter_finset; intro p _
        apply isOpen_iInter_of_finite; intro j
        exact isOpen_lt (by fun_prop) continuous_const
      have ne : U.Nonempty := interp s x.val (fun p hp h => miss p hp h.symm)
        (fun p hp q hq h => (good p hp q hq h).2)
      obtain ⟨y, hy, hr, diff⟩ := ((rows x.val x.prop).sdiff_finite
        (s.image Prod.snd).finite_toSet).inter_open_nonempty U hu ne
      refine ⟨(x.val,y), rfl, hr, fun p hp => ⟨?_, hy p hp⟩⟩
      intro e
      exact diff (Finset.mem_image.mpr ⟨p, hp, e.symm⟩)
    | inr y =>
      let U := {x : Plane | ∀ p ∈ s, ∀ j, 2 * |y.val j - p.2 j| < dist x p.1}
      have hu : IsOpen U := by
        simp only [U, ofPred_forall]
        apply isOpen_biInter_finset; intro p _
        apply isOpen_iInter_of_finite; intro j
        exact isOpen_lt continuous_const (by fun_prop)
      obtain ⟨x, hx, hr⟩ := (cols y.val y.prop).inter_open_nonempty U hu (far_point s y.val)
      exact ⟨(x,y.val), rfl, hr, fun p hp => ⟨fun e => miss p hp e.symm, hx p hp⟩⟩
  obtain ⟨G, hG, good, meets⟩ := select_clique ma R V ho (fun _ h => h.1 rfl)
    sym diag _ size request extension
  have dom (x : A) : ∃ y : B, (x.val, y.val) ∈ G := by
    obtain ⟨⟨a,b⟩, hg, h⟩ := meets (.inl x)
    change a = x.val at h
    subst a
    exact ⟨⟨b, (sub (hG hg)).2⟩, hg⟩
  choose f hf using dom
  have unique (x : A) (b : Plane) (h : (x.val,b) ∈ G) : (f x).val = b := by
    by_contra ne
    have v := good _ (hf x) _ h (fun e => ne (congrArg Prod.snd e))
    have h0 : 2 * |(f x).val 0 - b 0| < dist x.val x.val := v.2 0
    rw [dist_self] at h0
    exact (not_lt_of_ge (by positivity)) h0
  have inj : Function.Injective f := by
    intro x y h
    by_contra ne
    have v := good _ (hf x) _ (hf y) (fun e => ne (Subtype.ext (congrArg Prod.fst e)))
    exact v.1 (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨⟨a,b⟩, hg, h⟩ := meets (.inr y)
    change b = y.val at h
    subst b
    exact ⟨⟨a, (sub (hG hg)).1⟩, Subtype.ext (unique _ _ hg)⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (f x).val (f y).val ≤ (↑(1 : NNReal) : ℝ) * dist x.val y.val
  rw [NNReal.coe_one, one_mul]
  by_cases e : x = y
  · simp [e]
  exact coordinate_bound _ _ _ (good _ (hf x) _ (hf y)
    (fun h => e (Subtype.ext (congrArg Prod.fst h)))).2

end OMA.R_mo_506354_R2
