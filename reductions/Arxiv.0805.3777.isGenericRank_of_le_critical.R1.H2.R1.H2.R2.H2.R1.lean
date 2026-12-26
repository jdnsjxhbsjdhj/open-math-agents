import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2

-- Credit: @bigdegenenergy

/-! Structural reduction for the remaining square-ended critical tensor formats.

This reduction settles the entire three-slice even family (3, 2p, 2p) directly,
proves the universal width-two off-diagonal cross condition Cross a 2 a for every
a ≥ 2 via explicit triangular block inversion, proves universal width-two growth
for both full tensors and borders, and proves the exact asymptotic rank
stabilization formula r(a, d + 2t) = r(a, d) + a * t once 2d + a - 2 ≥ a(a - 2)^2.

The remaining square-ended formats reduce to four orthogonal targets:
H1: the four-slice square family (4, m, m), m ≥ 4;
H2: the cubic family (m, m, m), m ≥ 7;
H3: minimal width-two borders at d0 ∈ {(a-1)/2, (a-1)/2 + 1} for each a ≥ 7;
H4: the finite base window a < m ≤ N(a) + 1 for each a ≥ 7, excluding (7, 9).

See Friedland, Conjecture 5.1, https://arxiv.org/abs/0805.3777. -/

namespace SquareCriticalReduction

open MvPolynomial

private def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
          x t i * (y t j * w t k))

/-- A diagonal block with a regular coordinate part of length h and a base of length d. -/
private def Border (a d h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ, ∃ Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ,
  ∃ x : Fin base → Fin a → ℂ, ∃ y z : Fin base → Fin d → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin d) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V W : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ v w : Fin base → Fin h → ℂ, ∀ i j k, (j.isLeft = true ∨ k.isLeft = true) →
      T i j k =
        (∑ t, (U t i * (Y t j * Z t k) + X t i * (V t j * Z t k) + X t i * (Y t j * W t k))) +
        ∑ t, (x t i * (j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i * (j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

/-- Two independent regular groups interact through one single-axis variation
of each point in the opposite group. -/
private def Cross (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i * (v t j * z t k) + x₁ t i * (y t j * w t k))

section PolynomialHelpers

private lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

private lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

private lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

private lemma graded_surjective {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
    (f : R → S) (g : C → S) (priority : S → Fin 3) (A : Matrix R C ℂ)
    (zero_above : ∀ i j, f i ≠ g j → priority (f i) ≤ priority (g j) → A i j = 0)
    (local_maps : ∀ s : S, Function.Surjective
      (A.submatrix (fun i : {i // f i = s} => i.val) (fun j : {j // g j = s} => j.val)).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  have hpre (j : R) : ∃ v : {k // g k = f j} → ℂ, ∀ i : {i // f i = f j},
      (∑ k, A i.val k.val * v k) = if i.val = j then 1 else 0 := by
    obtain ⟨v, hv⟩ := local_maps (f j) fun i => if i.val = j then 1 else 0
    exact ⟨v, fun i => congrFun hv i⟩
  choose v hv using hpre
  let B : Matrix C R ℂ := fun k j => if h : g k = f j then v j ⟨k, h⟩ else 0
  let L := A * B
  have entries (i j : R) : L i j = ∑ k : {k // g k = f j}, A i k.val * v j k := by
    change (∑ k : C, A i k * (if h : g k = f j then v j ⟨k, h⟩ else 0)) = _
    let F (k : C) := A i k * (if h : g k = f j then v j ⟨k, h⟩ else 0)
    have e := (Equiv.sumCompl (fun k : C => g k = f j)).sum_comp F
    rw [Fintype.sum_sum_type] at e
    have hp (q : {k // g k = f j}) : g q.val = f j := q.property
    have hn (q : {k // g k ≠ f j}) : g q.val ≠ f j := q.property
    simpa [F, hp, hn] using e.symm
  have off (i j : R) (h : f i ≠ f j) (hle : priority (f i) ≤ priority (f j)) : L i j = 0 := by
    rw [entries]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_above i k.val (by simpa only [k.property] using h)
      (by simpa only [k.property] using hle), zero_mul]
  have triangular : L.BlockTriangular (fun i => OrderDual.toDual (priority (f i))) := by
    intro i j h
    change priority (f i) < priority (f j) at h
    exact off i j (fun he => (ne_of_lt h) (congrArg priority he)) (le_of_lt h)
  have diag (s : (Fin 3)ᵒᵈ) : L.toSquareBlock (fun i => OrderDual.toDual (priority (f i))) s = 1 := by
    ext i j
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    have hlev : priority (f i) = priority (f j) := hi.trans hj.symm
    change L i j = _
    by_cases hij : f i = f j
    · rw [entries, hv j ⟨i, hij⟩, Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    · rw [off i j hij (le_of_eq hlev), Matrix.one_apply]
      simp [show i ≠ j from fun h => hij (congrArg f h)]
  have detL : L.det = 1 := by rw [triangular.det_fintype]; simp [diag]
  have hL : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [detL]; exact isUnit_one))
  intro y
  obtain ⟨z, hz⟩ := hL y
  refine ⟨B.mulVec z, ?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz

private lemma cover_matrix {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
    (A : Matrix R C ℂ) (L : Matrix I J ℂ) (rmap : I → R) (cmap : J → C)
    (hR : Function.Surjective rmap) (hM : ∀ i j, A (rmap i) (cmap j) = L i j)
    (hs : Function.Surjective L.mulVec) : Function.Surjective A.mulVec := by
  classical
  let E : Matrix C J ℂ := fun k j => if k = cmap j then 1 else 0
  have hcols (i j) : (A * E) (rmap i) j = L i j := by
    rw [Matrix.mul_apply]
    simpa [E, mul_ite, Finset.sum_ite_eq'] using hM i j
  intro y
  obtain ⟨z, hz⟩ := hs (fun i => y (rmap i))
  refine ⟨E.mulVec z, ?_⟩
  rw [Matrix.mulVec_mulVec]
  funext r
  obtain ⟨i, rfl⟩ := hR r
  change (∑ j, (A * E) (rmap i) j * z j) = _
  simpa only [hcols, Matrix.mulVec, dotProduct] using congrFun hz i

end PolynomialHelpers

namespace Growth

private structure Dimensions where
  a : ℕ
  d : ℕ
  h : ℕ
  base : ℕ
  extra : ℕ

variable (p : Dimensions)

private abbrev Pt (G : Type) := Fin p.base ⊕ (G × Fin p.extra)
private abbrev Axis (G : Type) := Fin p.d ⊕ (G × Fin p.h)
private abbrev LocalAxis := Fin p.h ⊕ Fin p.d
private abbrev Dir (I : Type) := Fin p.a ⊕ (I ⊕ I)
private abbrev V (G : Type) := (Fin p.base × Dir p (Fin p.d)) ⊕ (G × Fin p.extra × Dir p (LocalAxis p))
private abbrev RR (G : Type) := Fin p.a × Axis p G × Axis p G
private abbrev CC (G : Type) := Pt p G × Dir p (Axis p G)
private abbrev Pair (G : Type) := {z : G × G // z.1 ≠ z.2}
private abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
private abbrev Arm := (Fin p.h × Fin p.d) ⊕ ((Fin p.d × Fin p.h) ⊕ (Fin p.h × Fin p.h))

private def arms : Arm p → LocalAxis p × LocalAxis p
  | .inl (j, k) => (.inl j, .inr k)
  | .inr (.inl (j, k)) => (.inr j, .inl k)
  | .inr (.inr (j, k)) => (.inl j, .inl k)

private def loc {G : Type} (g : G) : LocalAxis p → Axis p G
  | .inl u => .inr (g, u)
  | .inr j => .inl j

private def Row {G : Type} : Sector G → Type
  | .inl _ => Fin p.a × Fin p.d × Fin p.d
  | .inr (.inl _) => Fin p.a × Arm p
  | .inr (.inr _) => Fin p.a × Fin p.h × Fin p.h

private def Col {G : Type} : Sector G → Type
  | .inl _ => Fin p.base × Dir p (Fin p.d)
  | .inr (.inl _) => (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h))
  | .inr (.inr _) => Fin p.extra × (Fin p.h ⊕ Fin p.h)

private instance {G : Type} (s : Sector G) : Fintype (Row p s) := by
  rcases s with u | g | z <;> dsimp [Row] <;> infer_instance

private instance {G : Type} (s : Sector G) : DecidableEq (Row p s) := by
  rcases s with u | g | z <;> dsimp [Row] <;> infer_instance

private instance {G : Type} (s : Sector G) : Fintype (Col p s) := by
  rcases s with u | g | z <;> dsimp [Col] <;> infer_instance

private instance {G : Type} (s : Sector G) : DecidableEq (Col p s) := by
  rcases s with u | g | z <;> dsimp [Col] <;> infer_instance

private def row {G : Type} : (s : Sector G) → Row p s → RR p G
  | .inl _, (i, j, k) => (i, .inl j, .inl k)
  | .inr (.inl g), (i, z) => (i, loc p g (arms p z).1, loc p g (arms p z).2)
  | .inr (.inr q), (i, j, k) => (i, .inr (q.val.1, j), .inr (q.val.2, k))

private def col {G : Type} : (s : Sector G) → Col p s → CC p G
  | .inl _, (t, h) => (.inl t, h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g), .inl (t, h) => (.inr (g, t), h.map id (Sum.map (loc p g) (loc p g)))
  | .inr (.inl g), .inr (t, .inl h) => (.inl t, .inr (.inl (.inr (g, h))))
  | .inr (.inl g), .inr (t, .inr h) => (.inl t, .inr (.inr (.inr (g, h))))
  | .inr (.inr q), (t, .inl h) => (.inr (q.val.2, t), .inr (.inl (.inr (q.val.1, h))))
  | .inr (.inr q), (t, .inr h) => (.inr (q.val.1, t), .inr (.inr (.inr (q.val.2, h))))

private def lev {G : Type} : Sector G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

private def A (x : V p G → K) : Pt p G → Fin p.a → K
  | .inl t, i => x (.inl (t, .inl i))
  | .inr (g, t), i => x (.inr (g, t, .inl i))

private def tail (b : Fin p.base → Fin p.d → K) (B : G → Fin p.extra → LocalAxis p → K) :
    Pt p G → Axis p G → K
  | .inl t, .inl j => b t j
  | .inl _, .inr _ => 0
  | .inr (g, t), .inl j => B g t (.inr j)
  | .inr (g, t), .inr (h, i) => if h = g then B g t (.inl i) else 0

private def B (x : V p G → K) :=
  tail p (fun t j => x (.inl (t, .inr (.inl j)))) (fun g t j => x (.inr (g, t, .inr (.inl j))))

private def Cc (x : V p G → K) :=
  tail p (fun t k => x (.inl (t, .inr (.inr k)))) (fun g t k => x (.inr (g, t, .inr (.inr k))))

private def tangent (x : V p G → K) (r : RR p G) : CC p G → K
  | (t, .inl h) => if h = r.1 then B p x t r.2.1 * Cc p x t r.2.2 else 0
  | (t, .inr (.inl h)) => if h = r.2.1 then A p x t r.1 * Cc p x t r.2.2 else 0
  | (t, .inr (.inr h)) => if h = r.2.2 then A p x t r.1 * B p x t r.2.1 else 0

private def full (x : V p G → K) : Matrix (Σ s : Sector G, Row p s) (Σ s : Sector G, Col p s) K :=
  fun r c => tangent p x (row p r.1 r.2) (col p c.1 c.2)

private def block (x : V p G → K) (s : Sector G) : Matrix (Row p s) (Col p s) K :=
  fun r c => tangent p x (row p s r) (col p s c)

private lemma tail_loc (b : Fin p.base → Fin p.d → K) (H : G → Fin p.extra → LocalAxis p → K)
    (g : G) (t : Fin p.extra) (j : LocalAxis p) : tail p b H (.inr (g, t)) (loc p g j) = H g t j := by
  cases j <;> simp [tail, loc]

omit [DecidableEq G] in
private lemma loc_eq (g : G) (j k : LocalAxis p) : loc p g j = loc p g k ↔ j = k := by
  cases j <;> cases k <;> simp [loc]

private lemma tail_map {L : Type} [CommSemiring L] (φ : K →+* L)
    (b : Fin p.base → Fin p.d → K) (H : G → Fin p.extra → LocalAxis p → K)
    (t : Pt p G) (j : Axis p G) :
    φ (tail p b H t j) = tail p (fun t j => φ (b t j)) (fun g t j => φ (H g t j)) t j := by
  rcases t with t | ⟨g, t⟩ <;> rcases j with j | ⟨h, j⟩ <;> simp only [tail, map_zero]
  by_cases he : h = g <;> simp [he]

private lemma block_eval (x : V p G → ℂ) (s : Sector G) :
    (block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s).map (eval x) = block p x s := by
  ext r j
  change eval x (tangent p MvPolynomial.X (row p s r) (col p s j)) = tangent p x (row p s r) (col p s j)
  generalize hc : col p s j = z
  rcases z with ⟨t, h | h | h⟩ <;> rcases t with t | ⟨g, t⟩ <;>
    simp only [tangent, A, B, Cc, apply_ite, tail_map, map_mul, map_zero, eval_X]
  all_goals split <;> simp_all

end

private lemma row_surj {G : Type} [DecidableEq G] :
    Function.Surjective (fun z : Σ s : Sector G, Row p s => row p z.1 z.2) := by
  rintro ⟨i, j | ⟨g, j⟩, k | ⟨l, k⟩⟩
  · exact ⟨⟨.inl (), i, j, k⟩, rfl⟩
  · exact ⟨⟨.inr (.inl l), i, .inr (.inl (j, k))⟩, rfl⟩
  · exact ⟨⟨.inr (.inl g), i, .inl (j, k)⟩, rfl⟩
  · by_cases h : g = l
    · subst l
      exact ⟨⟨.inr (.inl g), i, .inr (.inr (j, k))⟩, rfl⟩
    · exact ⟨⟨.inr (.inr ⟨(g, l), h⟩), i, j, k⟩, rfl⟩

section Sectors
variable {G : Type} [DecidableEq G]

private def param (a : Fin p.base → Fin p.a → ℂ) (b c : Fin p.base → Fin p.d → ℂ)
    (A0 : G → Fin p.extra → Fin p.a → ℂ) (B0 C0 : G → Fin p.extra → LocalAxis p → ℂ) : V p G → ℂ
  | .inl (t, .inl i) => a t i
  | .inl (t, .inr (.inl j)) => b t j
  | .inl (t, .inr (.inr k)) => c t k
  | .inr (g, t, .inl i) => A0 g t i
  | .inr (g, t, .inr (.inl j)) => B0 g t j
  | .inr (g, t, .inr (.inr k)) => C0 g t k

private lemma base_rank (hb : Spans p.a p.d p.d p.base) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inl ())).mulVec := by
  classical
  obtain ⟨a, b, c, hb⟩ := hb
  let x : V p G → ℂ := param p a b c 0 0 0
  refine ⟨x, ?_⟩
  intro y
  obtain ⟨u, v, w, hu⟩ := hb fun i j k => y (i, j, k)
  let z : Fin p.base × Dir p (Fin p.d) → ℂ := fun (t, h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z, ?_⟩
  funext r
  obtain ⟨i, j, k⟩ := r
  change (∑ s : Fin p.base × Dir p (Fin p.d),
    tangent p x (i, .inl j, .inl k) (col p (.inl ()) s) * z s) = y (i, j, k)
  rw [hu, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [tangent, col, x, param, A, B, Cc, tail, z, ite_mul, Finset.sum_ite_eq']
  ring

private def target (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) : LocalAxis p → LocalAxis p → ℂ
  | .inl j, .inl k => y (i, .inr (.inr (j, k)))
  | .inl j, .inr k => y (i, .inl (j, k))
  | .inr j, .inl k => y (i, .inr (.inl (j, k)))
  | .inr _, .inr _ => 0

private lemma target_arms (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) (r : Arm p) :
    target p y i (arms p r).1 (arms p r).2 = y (i, r) := by
  rcases r with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;> rfl

private lemma arms_hit (r : Arm p) : (arms p r).1.isLeft = true ∨ (arms p r).2.isLeft = true := by
  rcases r with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;> simp [arms]

private lemma border_rank (g : G) (hr : Border p.a p.d p.h p.base p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inl g))).mulVec := by
  classical
  obtain ⟨aa, bb, cc, a, b, c, hr⟩ := hr
  let x : V p G → ℂ := param p a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x, ?_⟩
  intro y
  obtain ⟨u, v, w, vb, wb, hu⟩ := hr (target p y)
  let z : (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)) → ℂ
    | .inl (t, h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t, h) => h.elim (vb t) (wb t)
  refine ⟨z, ?_⟩
  funext r
  obtain ⟨i, r⟩ := r
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    tangent p x (i, loc p g (arms p r).1, loc p g (arms p r).2) (col p (.inr (.inl g)) s) * z s) =
    y (i, r)
  rw [← target_arms p y i r, hu i _ _ (arms_hit p r), Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [tangent, col, x, param, A, B, Cc, z, tail_loc, loc_eq, ite_mul, Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;>
      simp [tangent, col, x, param, A, B, Cc, tail, z, arms, loc, ite_mul, Finset.sum_ite_eq'] <;> ring

private lemma cross_rank (q : Pair G) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inr q))).mulVec := by
  classical
  obtain ⟨x₁, x₂, b, c, hc⟩ := hc
  let x : V p G → ℂ := param p 0 0 0 (fun g => if g = q.val.1 then x₁ else x₂)
    (fun _ t => Sum.elim (b t) 0) (fun _ t => Sum.elim (c t) 0)
  refine ⟨x, ?_⟩
  intro y
  obtain ⟨v, w, hw⟩ := hc fun i j k => y (i, j, k)
  let z : Fin p.extra × (Fin p.h ⊕ Fin p.h) → ℂ := fun (t, h) => h.elim (v t) (w t)
  refine ⟨z, ?_⟩
  funext r
  obtain ⟨i, j, k⟩ := r
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    tangent p x (i, .inr (q.val.1, j), .inr (q.val.2, k)) (col p (.inr (.inr q)) s) * z s) =
    y (i, j, k)
  rw [hw, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [tangent, col, x, param, A, B, Cc, tail, z, ite_mul, Finset.sum_ite_eq', q.property.symm]
  ring

private lemma arm_base (x : V p G → ℂ) (g : G) (r : Row p (.inr (.inl g)))
    (z : Col p (G := G) (.inl ())) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inl ()) z) = 0 := by
  rcases r with ⟨i, ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩⟩ <;> rcases z with ⟨t, h | h | h⟩ <;>
    simp [row, col, tangent, arms, loc, B, Cc, tail]

private lemma arm_other (x : V p G → ℂ) (g h : G) (gh : g ≠ h) (r : Row p (.inr (.inl g)))
    (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inr (.inl h)) z) = 0 := by
  rcases r with ⟨i, ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩⟩ <;> rcases z with ⟨t, u | (u | u) | (u | u)⟩ | ⟨t, u | u⟩ <;>
    simp [row, col, tangent, arms, loc, B, Cc, tail, gh, gh.symm]

private lemma pair_base (x : V p G → ℂ) (q : Pair G) (r : Row p (.inr (.inr q)))
    (z : Col p (G := G) (.inl ())) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inl ()) z) = 0 := by
  rcases r with ⟨i, j, k⟩
  rcases z with ⟨t, h | h | h⟩ <;> simp [row, col, tangent, B, Cc, tail]

private lemma pair_arm (x : V p G → ℂ) (q : Pair G) (h : G) (r : Row p (.inr (.inr q)))
    (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inl h)) z) = 0 := by
  rcases q with ⟨⟨g, l⟩, hg⟩
  change g ≠ l at hg
  rcases r with ⟨i, j, k⟩
  rcases z with ⟨t, u | (u | u) | (u | u)⟩ | ⟨t, u | u⟩ <;>
    by_cases he : g = h <;> by_cases hf : l = h <;>
    simp_all [row, col, tangent, loc, B, Cc, tail]
  all_goals grind

private lemma pair_other (x : V p G → ℂ) (q q' : Pair G) (hpq : q ≠ q')
    (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inr q'))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inr q')) z) = 0 := by
  rcases q with ⟨⟨a, b⟩, hab⟩
  rcases q' with ⟨⟨c, d⟩, hcd⟩
  have h : a = c → b ≠ d := by rintro rfl rfl; exact (hpq rfl).elim
  rcases r with ⟨i, j, k⟩
  rcases z with ⟨t, v | v⟩ <;> by_cases hac : a = c <;> by_cases hbd : b = d <;>
    simp_all [row, col, tangent, B, Cc, tail, eq_comm]

private lemma off (x : V p G → ℂ) (s t : Sector G) (h : s ≠ t) (hl : lev s ≤ lev t)
    (r : Row p s) (z : Col p t) :
    tangent p x (row p s r) (col p t z) = 0 := by
  rcases s with ⟨⟩ | g | q <;> rcases t with ⟨⟩ | h' | q'
  · exact (h rfl).elim
  · exact (by decide : ¬((2 : Fin 3) ≤ 1)) hl |>.elim
  · exact (by decide : ¬((2 : Fin 3) ≤ 0)) hl |>.elim
  · exact arm_base p x g r z
  · exact arm_other p x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1 : Fin 3) ≤ 0)) hl |>.elim
  · exact pair_base p x q r z
  · exact pair_arm p x q h' r z
  · exact pair_other p x q q' (fun e => h (e ▸ rfl)) r z

private def actual (x : V p G → ℂ) : Matrix (RR p G) (CC p G) ℂ := tangent p x

private lemma common [Fintype G] (hb : Spans p.a p.d p.d p.base)
    (hr : Border p.a p.d p.h p.base p.extra) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (actual p x).mulVec := by
  classical
  have each (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective (block p x s).mulVec := by
    rcases s with ⟨⟩ | g | q
    · exact base_rank p hb
    · exact border_rank p g hr
    · exact cross_rank p q hc
  let M (s : Sector G) := block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s
  have openSet (s : Sector G) :
      ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x, h⟩ := each s
    exact ⟨x, by simpa only [M, block_eval] using h⟩
  obtain ⟨x, _, hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block p x s).mulVec := by
    simpa only [M, block_eval] using hx s
  have hfull : Function.Surjective (full p x).mulVec := by
    apply graded_surjective (fun r => r.1) (fun j => j.1) lev (full p x)
    · rintro ⟨s, i⟩ ⟨t, j⟩ h ht
      exact off p x s t h ht i j
    · intro s
      apply cover_matrix _ (block p x s) (fun i => ⟨⟨s, i⟩, rfl⟩) (fun j => ⟨⟨s, j⟩, rfl⟩)
      · rintro ⟨⟨t, i⟩, ht⟩
        change t = s at ht
        subst t
        exact ⟨i, rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x, cover_matrix (actual p x) (full p x) (fun r => row p r.1 r.2) (fun j => col p j.1 j.2)
    (row_surj p) (fun _ _ => rfl) hfull⟩

private lemma action [Fintype G] (x : V p G → ℂ) (z : CC p G → ℂ)
    (i : Fin p.a) (j k : Axis p G) :
    (actual p x).mulVec z (i, j, k) = ∑ t : Pt p G,
      (z (t, .inl i) * (B p x t j * Cc p x t k) +
        A p x t i * (z (t, .inr (.inl j)) * Cc p x t k) +
        A p x t i * (B p x t j * z (t, .inr (.inr k)))) := by
  classical
  change (∑ w : CC p G, tangent p x (i, j, k) w * z w) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [tangent, ite_mul, Finset.sum_ite_eq']
  ring

end Sectors

end Growth

private theorem grow (a d h base extra t : ℕ) (hb : Spans a d d base)
    (hr : Border a d h base extra) (hc : Cross a h extra) :
    Spans a (d + h * t) (d + h * t) (base + extra * t) := by
  classical
  let p : Growth.Dimensions := ⟨a, d, h, base, extra⟩
  let G := Fin t
  let e : Fin (d + h * t) ≃ Growth.Axis p G :=
    Fintype.equivOfCardEq (by simp [G, p, Growth.Axis, Nat.mul_comm])
  let f : Fin (base + extra * t) ≃ Growth.Pt p G :=
    Fintype.equivOfCardEq (by simp [G, p, Growth.Pt, Nat.mul_comm])
  obtain ⟨x, hx⟩ := Growth.common p (G := G) hb hr hc
  refine ⟨fun t i => Growth.A p x (f t) i,
    fun t j => Growth.B p x (f t) (e j),
    fun t k => Growth.Cc p x (f t) (e k), ?_⟩
  intro T
  obtain ⟨z, hz⟩ := hx fun r => T r.1 (e.symm r.2.1) (e.symm r.2.2)
  refine ⟨fun t i => z (f t, .inl i),
    fun t j => z (f t, .inr (.inl (e j))),
    fun t k => z (f t, .inr (.inr (e k))), ?_⟩
  intro i j k
  have hw := (congrFun hz (i, e j, e k)).symm
  simp only [Equiv.symm_apply_apply] at hw
  rw [Growth.action] at hw
  exact hw.trans (f.sum_comp (fun t =>
    z (t, Sum.inl i) * (Growth.B p x t (e j) * Growth.Cc p x t (e k)) +
    Growth.A p x t i * (z (t, Sum.inr (Sum.inl (e j))) * Growth.Cc p x t (e k)) +
    Growth.A p x t i * (Growth.B p x t (e j) * z (t, Sum.inr (Sum.inr (e k)))))).symm

section UniversalCross

private lemma cross_two : Cross 2 2 2 := by
  let x₁ : Fin 2 → Fin 2 → ℂ := fun t i => if t = i then 1 else 0
  let x₂ : Fin 2 → Fin 2 → ℂ := fun _ _ => 1
  let y : Fin 2 → Fin 2 → ℂ := fun t j =>
    match t.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 1
    | _, _ => 1
  let z : Fin 2 → Fin 2 → ℂ := fun t k => if t = k then 1 else 0
  refine ⟨x₁, x₂, y, z, ?_⟩
  intro T
  let v : Fin 2 → Fin 2 → ℂ := fun t j =>
    match j.val with
    | 0 => T 1 0 t - T 1 1 t + T 0 1 t
    | _ => T 0 1 t
  let w : Fin 2 → Fin 2 → ℂ := fun t k =>
    match t.val with
    | 0 => T 0 0 k - T 1 0 k + T 1 1 k - T 0 1 k
    | _ => T 1 1 k - T 0 1 k
  refine ⟨v, w, ?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, x₁, x₂, y, z, v, w]

private lemma cross_three : Cross 3 2 3 := by
  let x₁ : Fin 3 → Fin 3 → ℂ := fun t i => if t = i then 1 else 0
  let x₂ : Fin 3 → Fin 3 → ℂ := fun t i =>
    match t.val, i.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 0 | _, _ => 1
  let y : Fin 3 → Fin 2 → ℂ := fun t j =>
    match t.val, j.val with
    | _, 0 => 1
    | 0, _ => 0
    | 1, _ => 1
    | _, _ => 2
  let z : Fin 3 → Fin 2 → ℂ := fun t k =>
    match t.val, k.val with
    | 0, 0 => 1 | 0, _ => 0
    | 1, 0 => 0 | 1, _ => 1
    | _, _ => 1
  refine ⟨x₁, x₂, y, z, ?_⟩
  intro T
  let v21 : ℂ := T 0 1 1
  let v01 : ℂ := T 0 1 0 - v21
  let w10 : ℂ := T 1 1 0 - v01
  let v00 : ℂ := T 1 0 0 - w10
  let w20 : ℂ := (T 2 1 0 - v21) / 2
  let v20 : ℂ := T 2 0 0 - w20
  let w00 : ℂ := T 0 0 0 - v00 - v20
  let w01 : ℂ := T 0 0 1 - v20
  let w21 : ℂ := (T 2 1 1 - T 2 0 1) - (T 1 1 1 - T 1 0 1) - (v21 - v20)
  let v10 : ℂ := T 2 0 1 - v20 - w21
  let w11 : ℂ := T 1 0 1 - v10
  let v11 : ℂ := T 1 1 1 - w11
  let v : Fin 3 → Fin 2 → ℂ := fun t j =>
    match t.val, j.val with
    | 0, 0 => v00 | 0, _ => v01
    | 1, 0 => v10 | 1, _ => v11
    | _, 0 => v20 | _, _ => v21
  let w : Fin 3 → Fin 2 → ℂ := fun t k =>
    match t.val, k.val with
    | 0, 0 => w00 | 0, _ => w01
    | 1, 0 => w10 | 1, _ => w11
    | _, 0 => w20 | _, _ => w21
  refine ⟨v, w, ?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_three, x₁, x₂, y, z, v, w, v21, v01, w10, v00, w20, v20, w00, w01,
      w21, v10, w11, v11] <;> ring

private lemma cross_add {a₁ a₂ : ℕ} (h₁ : Cross a₁ 2 a₁) (h₂ : Cross a₂ 2 a₂) :
    Cross (a₁ + a₂) 2 (a₁ + a₂) := by
  classical
  obtain ⟨x₁a, x₂a, ya, za, ha⟩ := h₁
  obtain ⟨x₁b, x₂b, yb, zb, hb⟩ := h₂
  let e : Fin (a₁ + a₂) ≃ Fin a₁ ⊕ Fin a₂ := finSumFinEquiv.symm
  let x₁ : Fin (a₁ + a₂) → Fin (a₁ + a₂) → ℂ := fun t i =>
    match e t, e i with
    | .inl t', .inl i' => x₁a t' i'
    | .inr t', .inr i' => x₁b t' i'
    | _, _ => 0
  let x₂ : Fin (a₁ + a₂) → Fin (a₁ + a₂) → ℂ := fun t i =>
    match e t, e i with
    | .inl t', .inl i' => x₂a t' i'
    | .inr t', .inr i' => x₂b t' i'
    | _, _ => 0
  let y : Fin (a₁ + a₂) → Fin 2 → ℂ := fun t => (e t).elim ya yb
  let z : Fin (a₁ + a₂) → Fin 2 → ℂ := fun t => (e t).elim za zb
  refine ⟨x₁, x₂, y, z, ?_⟩
  intro T
  obtain ⟨va, wa, hva⟩ := ha fun i j k => T (e.symm (.inl i)) j k
  obtain ⟨vb, wb, hvb⟩ := hb fun i j k => T (e.symm (.inr i)) j k
  refine ⟨fun t => (e t).elim va vb, fun t => (e t).elim wa wb, ?_⟩
  intro i j k
  rw [← e.symm_apply_apply i]
  let F (s : Fin a₁ ⊕ Fin a₂) : ℂ :=
    x₂ (e.symm s) (e.symm (e i)) * (s.elim va vb j * s.elim za zb k) +
    x₁ (e.symm s) (e.symm (e i)) * (s.elim ya yb j * s.elim wa wb k)
  have hsum : (∑ t : Fin (a₁ + a₂),
      (x₂ t (e.symm (e i)) * ((e t).elim va vb j * z t k) +
       x₁ t (e.symm (e i)) * (y t j * (e t).elim wa wb k))) =
      ∑ s : Fin a₁ ⊕ Fin a₂, F s := by
    have hs := e.symm.sum_comp (fun t =>
      x₂ t (e.symm (e i)) * ((e t).elim va vb j * z t k) +
      x₁ t (e.symm (e i)) * (y t j * (e t).elim wa wb k))
    rw [← hs]
    apply Finset.sum_congr rfl
    intro s _
    simp [F, y, z]
  rw [hsum, Fintype.sum_sum_type]
  cases hi : e i with
  | inl i' =>
    have hzero : (∑ s : Fin a₂, F (.inr s)) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      simp [F, x₁, x₂, hi]
    rw [hzero, add_zero]
    simpa [F, x₁, x₂, hi] using hva i' j k
  | inr i' =>
    have hzero : (∑ s : Fin a₁, F (.inl s)) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      simp [F, x₁, x₂, hi]
    rw [hzero, zero_add]
    simpa [F, x₁, x₂, hi] using hvb i' j k

private theorem cross_all (a : ℕ) (ha : 2 ≤ a) : Cross a 2 a := by
  induction a using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h2 : n = 2
    · subst h2; exact cross_two
    by_cases h3 : n = 3
    · subst h3; exact cross_three
    have h4 : 2 ≤ n - 2 := by omega
    have hlt : n - 2 < n := by omega
    have hrec := cross_add (ih (n - 2) hlt h4) cross_two
    have heq : n - 2 + 2 = n := by omega
    simpa only [heq] using hrec

end UniversalCross

section ThreeEvenDirect

private lemma spans_three_zero : Spans 3 0 0 0 := by
  refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩⟩
  intro _ j
  exact Fin.elim0 j

private lemma border_three_zero : Border 3 0 2 0 3 := by
  let X : Fin 3 → Fin 3 → ℂ := fun t i => if t = i then 1 else 0
  let Y : Fin 3 → (Fin 2 ⊕ Fin 0) → ℂ := fun t j =>
    match j with
    | .inr j0 => Fin.elim0 j0
    | .inl j' =>
      match t.val, j'.val with
      | 0, 0 => 1 | 0, _ => 0
      | 1, 0 => 0 | 1, _ => 1
      | _, 0 => 1 | _, _ => 0
  let Z : Fin 3 → (Fin 2 ⊕ Fin 0) → ℂ := Y
  refine ⟨X, Y, Z, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
  intro T
  let U : Fin 3 → Fin 3 → ℂ := fun t i =>
    match t.val with
    | 0 => T i (.inl 0) (.inl 0)
    | 1 => T i (.inl 1) (.inl 1)
    | _ => 0
  let V : Fin 3 → (Fin 2 ⊕ Fin 0) → ℂ := fun t j =>
    match j with
    | .inr j0 => Fin.elim0 j0
    | .inl j' =>
      match t.val, j'.val with
      | 0, 1 => T 0 (.inl 1) (.inl 0)
      | 1, 0 => T 1 (.inl 0) (.inl 1)
      | 2, 1 => T 2 (.inl 1) (.inl 0)
      | _, _ => 0
  let W : Fin 3 → (Fin 2 ⊕ Fin 0) → ℂ := fun t k =>
    match k with
    | .inr k0 => Fin.elim0 k0
    | .inl k' =>
      match t.val, k'.val with
      | 0, 1 => T 0 (.inl 0) (.inl 1)
      | 1, 0 => T 1 (.inl 1) (.inl 0)
      | 2, 1 => T 2 (.inl 0) (.inl 1)
      | _, _ => 0
  refine ⟨U, V, W, Fin.elim0, Fin.elim0, ?_⟩
  intro i j k _
  rcases j with j | j0
  · rcases k with k | k0
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Fin.sum_univ_three, X, Y, Z, U, V, W]
    · exact Fin.elim0 k0
  · exact Fin.elim0 j0

private lemma ceiling_between {n d q : ℕ} (hd : 0 < d) (hlo : d * q < n) (hhi : n ≤ d * (q + 1)) :
    n ⌈/⌉ d = q + 1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hhi) ?_
  by_contra! h
  exact (not_le_of_gt hlo) ((ceilDiv_le_iff_le_mul hd).mp (show n ⌈/⌉ d ≤ q by omega))

private theorem three_even_spans (m : ℕ) (hm : 4 ≤ m) (heven : m % 2 = 0) :
    Spans 3 m m (3 * m * m ⌈/⌉ (3 + m + m - 2)) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p, 2 ≤ p ∧ m = 2 * p := ⟨m / 2, by omega, by omega⟩
  have hden : 3 + 2 * p + 2 * p - 2 = 4 * p + 1 := by omega
  have hrank : 3 * (2 * p) * (2 * p) ⌈/⌉ (4 * p + 1) = 3 * p := by
    have hq : 3 * p = (3 * p - 1) + 1 := by omega
    rw [hq]
    apply ceiling_between (by omega)
    · have hsub : 3 * p - 1 + 1 = 3 * p := by omega
      nlinarith
    · rw [← hq]; nlinarith
  rw [hden, hrank]
  simpa only [Nat.zero_add] using grow 3 0 2 0 3 p spans_three_zero border_three_zero cross_three

end ThreeEvenDirect

section BorderGrowth

private lemma border_pad {a d b b' : ℕ} (hbb : b ≤ b') (hb : Border a d 2 b a) :
    Border a d 2 b' a := by
  classical
  obtain ⟨X, Y, Z, x, y, z, hspec⟩ := hb
  let lift {α : Type} [Zero α] (f : Fin b → α) (s : Fin b') : α :=
    if h : s.val < b then f ⟨s.val, h⟩ else 0
  refine ⟨X, Y, Z, lift x, lift y, lift z, ?_⟩
  intro T
  obtain ⟨U, V, W, v, w, hT⟩ := hspec T
  refine ⟨U, V, W, lift v, lift w, ?_⟩
  intro i j k hjk
  rw [hT i j k hjk]
  congr 1
  have hsum : ∀ (g : Fin b → ℂ),
      (∑ s : Fin b', if h : s.val < b then g ⟨s.val, h⟩ else 0) = ∑ s : Fin b, g s := by
    intro g
    induction b', hbb using Nat.le_induction with
    | base =>
      apply Finset.sum_congr rfl
      intro s _
      simp [s.isLt]
    | succ k hk ih =>
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.val_castSucc, Fin.val_last, dif_neg (Nat.not_lt.mpr hk), add_zero] using ih
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.val < b
  · simp [lift, hs]
  · simp [lift, hs]

namespace BorderStep

variable (a d b : ℕ)

private abbrev V :=
  (Fin a × (Fin a ⊕ ((Fin 2 ⊕ Fin d) ⊕ (Fin 2 ⊕ Fin d)))) ⊕
  ((Fin b × (Fin a ⊕ (Fin d ⊕ Fin d))) ⊕
   (Fin a × (Fin a ⊕ (Fin 2 ⊕ Fin 2))))

private abbrev Row0 := Fin a × ((Fin 2 × Fin d) ⊕ ((Fin d × Fin 2) ⊕ (Fin 2 × Fin 2)))
private abbrev Col0 := (Fin a × (Fin a ⊕ ((Fin 2 ⊕ Fin d) ⊕ (Fin 2 ⊕ Fin d)))) ⊕ (Fin b × (Fin 2 ⊕ Fin 2))
private abbrev Row1 := Fin a × Fin 2 × Fin 2
private abbrev Col1 := Fin a × (Fin 2 ⊕ Fin 2)

section
variable {K : Type} [CommSemiring K]

private def pX (p : V a d b → K) (t i : Fin a) : K := p (.inl (t, .inl i))
private def pY (p : V a d b → K) (t : Fin a) (j : Fin 2 ⊕ Fin d) : K := p (.inl (t, .inr (.inl j)))
private def pZ (p : V a d b → K) (t : Fin a) (k : Fin 2 ⊕ Fin d) : K := p (.inl (t, .inr (.inr k)))
private def px1 (p : V a d b → K) (s : Fin b) (i : Fin a) : K := p (.inr (.inl (s, .inl i)))
private def py1 (p : V a d b → K) (s : Fin b) (j : Fin d) : K := p (.inr (.inl (s, .inr (.inl j))))
private def pz1 (p : V a d b → K) (s : Fin b) (k : Fin d) : K := p (.inr (.inl (s, .inr (.inr k))))
private def px2 (p : V a d b → K) (s i : Fin a) : K := p (.inr (.inr (s, .inl i)))
private def py2 (p : V a d b → K) (s : Fin a) (j : Fin 2) : K := p (.inr (.inr (s, .inr (.inl j))))
private def pz2 (p : V a d b → K) (s : Fin a) (k : Fin 2) : K := p (.inr (.inr (s, .inr (.inr k))))

private def arm0 : (Fin 2 × Fin d) ⊕ ((Fin d × Fin 2) ⊕ (Fin 2 × Fin 2)) → (Fin 2 ⊕ Fin d) × (Fin 2 ⊕ Fin d)
  | .inl (j, k) => (.inl j, .inr k)
  | .inr (.inl (j, k)) => (.inr j, .inl k)
  | .inr (.inr (j, k)) => (.inl j, .inl k)

private def mat0 (p : V a d b → K) : Matrix (Row0 a d) (Col0 a d b) K := fun (i, r) c =>
  let (j, k) := arm0 d r
  match c with
  | .inl (t, .inl ii) => if ii = i then pY a d b p t j * pZ a d b p t k else 0
  | .inl (t, .inr (.inl jj)) => if jj = j then pX a d b p t i * pZ a d b p t k else 0
  | .inl (t, .inr (.inr kk)) => if kk = k then pX a d b p t i * pY a d b p t j else 0
  | .inr (s, .inl jj) =>
    match j, k with
    | .inl j', .inr k' => if jj = j' then px1 a d b p s i * pz1 a d b p s k' else 0
    | _, _ => 0
  | .inr (s, .inr kk) =>
    match j, k with
    | .inr j', .inl k' => if kk = k' then px1 a d b p s i * py1 a d b p s j' else 0
    | _, _ => 0

private def mat1 (p : V a d b → K) : Matrix (Row1 a) (Col1 a) K := fun (i, j, k) (t, c) =>
  match c with
  | .inl jj => if jj = j then px2 a d b p t i * pz2 a d b p t k else 0
  | .inr kk => if kk = k then pX a d b p t i * pY a d b p t (.inl j) else 0

private def mat2 (p : V a d b → K) : Matrix (Row1 a) (Col1 a) K := fun (i, j, k) (t, c) =>
  match c with
  | .inl kk => if kk = k then px2 a d b p t i * py2 a d b p t j else 0
  | .inr jj => if jj = j then pX a d b p t i * pZ a d b p t (.inl k) else 0

end

private lemma eval_ite_zero {p : V a d b → ℂ} {P : Prop} [Decidable P]
    (q : MvPolynomial (V a d b) ℂ) :
    eval p (if P then q else 0) = if P then eval p q else 0 := by
  split_ifs <;> simp

private lemma mat0_eval (p : V a d b → ℂ) :
    (mat0 a d b (MvPolynomial.X : V a d b → MvPolynomial (V a d b) ℂ)).map (eval p) =
      mat0 a d b p := by
  ext ⟨i, r⟩ c
  change eval p (mat0 a d b MvPolynomial.X (i, r) c) = mat0 a d b p (i, r) c
  rcases r with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;>
    rcases c with ⟨t, u | u | u⟩ | ⟨s, u | u⟩ <;>
    simp only [mat0, arm0, pX, pY, pZ, px1, py1, pz1, eval_ite_zero, map_mul, map_zero, eval_X]
  all_goals
    rcases u with u | u <;> simp [eval_ite_zero]

private lemma mat1_eval (p : V a d b → ℂ) :
    (mat1 a d b (MvPolynomial.X : V a d b → MvPolynomial (V a d b) ℂ)).map (eval p) =
      mat1 a d b p := by
  ext ⟨i, j, k⟩ ⟨t, u | u⟩ <;>
    (change eval p (mat1 a d b MvPolynomial.X _ _) = mat1 a d b p _ _;
     dsimp only [mat1, pX, pY, px2, pz2]; split_ifs <;> simp)

private lemma mat2_eval (p : V a d b → ℂ) :
    (mat2 a d b (MvPolynomial.X : V a d b → MvPolynomial (V a d b) ℂ)).map (eval p) =
      mat2 a d b p := by
  ext ⟨i, j, k⟩ ⟨t, u | u⟩ <;>
    (change eval p (mat2 a d b MvPolynomial.X _ _) = mat2 a d b p _ _;
     dsimp only [mat2, pX, pZ, px2, py2]; split_ifs <;> simp)

private def mkParam
    (X : Fin a → Fin a → ℂ) (Y Z : Fin a → (Fin 2 ⊕ Fin d) → ℂ)
    (x1 : Fin b → Fin a → ℂ) (y1 z1 : Fin b → Fin d → ℂ)
    (x2 : Fin a → Fin a → ℂ) (y2 z2 : Fin a → Fin 2 → ℂ) : V a d b → ℂ
  | .inl (t, .inl i) => X t i
  | .inl (t, .inr (.inl j)) => Y t j
  | .inl (t, .inr (.inr k)) => Z t k
  | .inr (.inl (s, .inl i)) => x1 s i
  | .inr (.inl (s, .inr (.inl j))) => y1 s j
  | .inr (.inl (s, .inr (.inr k))) => z1 s k
  | .inr (.inr (s, .inl i)) => x2 s i
  | .inr (.inr (s, .inr (.inl j))) => y2 s j
  | .inr (.inr (s, .inr (.inr k))) => z2 s k

private lemma mat0_surj (hb : Border a d 2 b a) :
    ∃ p : V a d b → ℂ, Function.Surjective (mat0 a d b p).mulVec := by
  classical
  obtain ⟨X, Y, Z, x1, y1, z1, hspec⟩ := hb
  let p := mkParam a d b X Y Z x1 y1 z1 0 0 0
  refine ⟨p, ?_⟩
  intro rhs
  let T : Fin a → (Fin 2 ⊕ Fin d) → (Fin 2 ⊕ Fin d) → ℂ := fun i j k =>
    match j, k with
    | .inl j', .inr k' => rhs (i, .inl (j', k'))
    | .inr j', .inl k' => rhs (i, .inr (.inl (j', k')))
    | .inl j', .inl k' => rhs (i, .inr (.inr (j', k')))
    | .inr _, .inr _ => 0
  obtain ⟨U, V0, W0, v1, w1, hT⟩ := hspec T
  let colVec : Col0 a d b → ℂ
    | .inl (t, .inl i) => U t i
    | .inl (t, .inr (.inl j)) => V0 t j
    | .inl (t, .inr (.inr k)) => W0 t k
    | .inr (s, .inl j) => v1 s j
    | .inr (s, .inr k) => w1 s k
  refine ⟨colVec, ?_⟩
  funext ⟨i, r⟩
  change (∑ c : Col0 a d b, mat0 a d b p (i, r) c * colVec c) = rhs (i, r)
  have hhit : (arm0 d r).1.isLeft = true ∨ (arm0 d r).2.isLeft = true := by
    rcases r with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;> simp [arm0]
  have hTr : T i (arm0 d r).1 (arm0 d r).2 = rhs (i, r) := by
    rcases r with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;> rfl
  rw [← hTr, hT i (arm0 d r).1 (arm0 d r).2 hhit, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases r with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;>
      simp [mat0, arm0, p, mkParam, pX, pY, pZ, colVec, ite_mul, Finset.sum_ite_eq'] <;> ring
  · apply Finset.sum_congr rfl
    intro s _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j, k⟩ | ⟨j, k⟩ | ⟨j, k⟩ <;>
      simp [mat0, arm0, p, mkParam, px1, py1, pz1, colVec, ite_mul, Finset.sum_ite_eq'] <;> ring

private lemma mat1_surj (hc : Cross a 2 a) :
    ∃ p : V a d b → ℂ, Function.Surjective (mat1 a d b p).mulVec := by
  classical
  obtain ⟨x1, x2, y, z, hspec⟩ := hc
  let p := mkParam a d b x1 (fun t => Sum.elim (y t) 0) 0 0 0 0 x2 0 z
  refine ⟨p, ?_⟩
  intro rhs
  obtain ⟨v, w, hT⟩ := hspec fun i j k => rhs (i, j, k)
  let colVec : Col1 a → ℂ := fun (t, c) => c.elim (v t) (w t)
  refine ⟨colVec, ?_⟩
  funext ⟨i, j, k⟩
  change (∑ c : Col1 a, mat1 a d b p (i, j, k) c * colVec c) = rhs (i, j, k)
  rw [hT i j k, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [mat1, p, mkParam, pX, pY, px2, pz2, colVec, ite_mul, Finset.sum_ite_eq']
  ring

private lemma mat2_surj (hc : Cross a 2 a) :
    ∃ p : V a d b → ℂ, Function.Surjective (mat2 a d b p).mulVec := by
  classical
  obtain ⟨x1, x2, y, z, hspec⟩ := hc
  let p := mkParam a d b x1 0 (fun t => Sum.elim (y t) 0) 0 0 0 x2 z 0
  refine ⟨p, ?_⟩
  intro rhs
  obtain ⟨v, w, hT⟩ := hspec fun i k j => rhs (i, j, k)
  let colVec : Col1 a → ℂ := fun (t, c) => c.elim (v t) (w t)
  refine ⟨colVec, ?_⟩
  funext ⟨i, j, k⟩
  change (∑ c : Col1 a, mat2 a d b p (i, j, k) c * colVec c) = rhs (i, j, k)
  rw [hT i k j, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [mat2, p, mkParam, pX, pZ, px2, py2, colVec, ite_mul, Finset.sum_ite_eq']
  ring

private lemma step (hb : Border a d 2 b a) (hc : Cross a 2 a) :
    Border a (d + 2) 2 (b + a) a := by
  classical
  obtain ⟨p0, hp0⟩ := mat0_surj a d b hb
  obtain ⟨p1, hp1⟩ := mat1_surj a d b hc
  obtain ⟨p2, hp2⟩ := mat2_surj a d b hc
  obtain ⟨Q0, hQ0, hgood0⟩ := surjectivity_polynomial (mat0 a d b MvPolynomial.X) p0
    (by rwa [mat0_eval])
  obtain ⟨Q1, hQ1, hgood1⟩ := surjectivity_polynomial (mat1 a d b MvPolynomial.X) p1
    (by rwa [mat1_eval])
  obtain ⟨Q2, hQ2, hgood2⟩ := surjectivity_polynomial (mat2 a d b MvPolynomial.X) p2
    (by rwa [mat2_eval])
  obtain ⟨p, hp0', hp12⟩ := avoid_two hQ0 (mul_ne_zero hQ1 hQ2)
  rw [map_mul] at hp12
  have h0 : Function.Surjective (mat0 a d b p).mulVec := by
    rw [← mat0_eval]; exact hgood0 p hp0'
  have h1 : Function.Surjective (mat1 a d b p).mulVec := by
    rw [← mat1_eval]; exact hgood1 p (left_ne_zero_of_mul hp12)
  have h2 : Function.Surjective (mat2 a d b p).mulVec := by
    rw [← mat2_eval]; exact hgood2 p (right_ne_zero_of_mul hp12)
  let ed : Fin (d + 2) ≃ Fin d ⊕ Fin 2 := finSumFinEquiv.symm
  let eb : Fin (b + a) ≃ Fin b ⊕ Fin a := finSumFinEquiv.symm
  let X : Fin a → Fin a → ℂ := pX a d b p
  let Y : Fin a → (Fin 2 ⊕ Fin (d + 2)) → ℂ := fun t j =>
    match j with
    | .inl j0 => pY a d b p t (.inl j0)
    | .inr j1 => (ed j1).elim (fun j' => pY a d b p t (.inr j')) (fun _ => 0)
  let Z : Fin a → (Fin 2 ⊕ Fin (d + 2)) → ℂ := fun t k =>
    match k with
    | .inl k0 => pZ a d b p t (.inl k0)
    | .inr k1 => (ed k1).elim (fun k' => pZ a d b p t (.inr k')) (fun _ => 0)
  let x : Fin (b + a) → Fin a → ℂ := fun s => (eb s).elim (px1 a d b p) (px2 a d b p)
  let y : Fin (b + a) → Fin (d + 2) → ℂ := fun s j =>
    match eb s, ed j with
    | .inl s1, .inl j1 => py1 a d b p s1 j1
    | .inr s2, .inr j2 => py2 a d b p s2 j2
    | _, _ => 0
  let z : Fin (b + a) → Fin (d + 2) → ℂ := fun s k =>
    match eb s, ed k with
    | .inl s1, .inl k1 => pz1 a d b p s1 k1
    | .inr s2, .inr k2 => pz2 a d b p s2 k2
    | _, _ => 0
  refine ⟨X, Y, Z, x, y, z, ?_⟩
  intro T
  let rhs0 : Row0 a d → ℂ
    | (i, .inl (j, k)) => T i (.inl j) (.inr (ed.symm (.inl k)))
    | (i, .inr (.inl (j, k))) => T i (.inr (ed.symm (.inl j))) (.inl k)
    | (i, .inr (.inr (j, k))) => T i (.inl j) (.inl k)
  obtain ⟨c0, hc0⟩ := h0 rhs0
  obtain ⟨c1, hc1⟩ := h1 fun (i, j, k) => T i (.inl j) (.inr (ed.symm (.inr k)))
  obtain ⟨c2, hc2⟩ := h2 fun (i, j, k) => T i (.inr (ed.symm (.inr j))) (.inl k)
  let U : Fin a → Fin a → ℂ := fun t i => c0 (.inl (t, .inl i))
  let V0 : Fin a → (Fin 2 ⊕ Fin (d + 2)) → ℂ := fun t j =>
    match j with
    | .inl j0 => c0 (.inl (t, .inr (.inl (.inl j0))))
    | .inr j1 => (ed j1).elim (fun j' => c0 (.inl (t, .inr (.inl (.inr j')))))
        (fun j' => c2 (t, .inr j'))
  let W0 : Fin a → (Fin 2 ⊕ Fin (d + 2)) → ℂ := fun t k =>
    match k with
    | .inl k0 => c0 (.inl (t, .inr (.inr (.inl k0))))
    | .inr k1 => (ed k1).elim (fun k' => c0 (.inl (t, .inr (.inr (.inr k')))))
        (fun k' => c1 (t, .inr k'))
  let v : Fin (b + a) → Fin 2 → ℂ := fun s j =>
    (eb s).elim (fun s1 => c0 (.inr (s1, .inl j))) (fun s2 => c1 (s2, .inl j))
  let w : Fin (b + a) → Fin 2 → ℂ := fun s k =>
    (eb s).elim (fun s1 => c0 (.inr (s1, .inr k))) (fun s2 => c2 (s2, .inl k))
  refine ⟨U, V0, W0, v, w, ?_⟩
  have hbase_split : ∀ (f : Fin (b + a) → ℂ),
      (∑ s : Fin (b + a), f s) =
        (∑ s1 : Fin b, f (eb.symm (.inl s1))) + ∑ s2 : Fin a, f (eb.symm (.inr s2)) := by
    intro f
    rw [← eb.symm.sum_comp f, Fintype.sum_sum_type]
  intro i j k hjk
  rcases j with j0 | j1
  · rcases k with k0 | k1
    · have h := (congrFun hc0 (i, .inr (.inr (j0, k0)))).symm
      change T i (.inl j0) (.inl k0) =
        ∑ c : Col0 a d b, mat0 a d b p (i, .inr (.inr (j0, k0))) c * c0 c at h
      rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hzero : (∑ s : Fin (b + a),
          (x s i * (v s j0 * 0) + x s i * (0 * w s k0))) = 0 := by simp
      have hzero' : (∑ s : Fin b, ∑ u : Fin 2 ⊕ Fin 2,
          mat0 a d b p (i, .inr (.inr (j0, k0))) (.inr (s, u)) * c0 (.inr (s, u))) = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        rw [Fintype.sum_sum_type]
        simp [mat0, arm0]
      simp only [Sum.elim_inl]
      rw [hzero, hzero', add_zero, add_zero]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [mat0, arm0, X, Y, Z, U, V0, W0, ite_mul, Finset.sum_ite_eq']
      ring
    · rw [← ed.symm_apply_apply k1]
      cases hk : ed k1 with
      | inl k' =>
        have h := (congrFun hc0 (i, .inl (j0, k'))).symm
        change T i (.inl j0) (.inr (ed.symm (.inl k'))) =
          ∑ c : Col0 a d b, mat0 a d b p (i, .inl (j0, k')) c * c0 c at h
        rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, hbase_split]
        have hzero2 : (∑ s2 : Fin a,
            (x (eb.symm (.inr s2)) i * (v (eb.symm (.inr s2)) j0 * z (eb.symm (.inr s2)) (ed.symm (.inl k'))) +
             x (eb.symm (.inr s2)) i * (0 * w (eb.symm (.inr s2)) j0))) = 0 := by
          apply Finset.sum_eq_zero
          intro s2 _
          simp [z]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hzero2' : (∑ s2 : Fin a,
            (x (eb.symm (.inr s2)) i * (v (eb.symm (.inr s2)) j0 * z (eb.symm (.inr s2)) (ed.symm (.inl k'))) +
             x (eb.symm (.inr s2)) i * (0 * 0))) = 0 := by
          apply Finset.sum_eq_zero
          intro s2 _
          simp [z]
        rw [hzero2', add_zero]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp [mat0, arm0, X, Y, Z, U, V0, W0, ite_mul, Finset.sum_ite_eq']
          ring
        · apply Finset.sum_congr rfl
          intro s1 _
          rw [Fintype.sum_sum_type]
          simp [mat0, arm0, x, z, v, ite_mul, Finset.sum_ite_eq']
          ring
      | inr k' =>
        have h := (congrFun hc1 (i, j0, k')).symm
        change T i (.inl j0) (.inr (ed.symm (.inr k'))) =
          ∑ c : Col1 a, mat1 a d b p (i, j0, k') c * c1 c at h
        rw [h, Fintype.sum_prod_type, hbase_split]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hzero1 : (∑ s1 : Fin b,
            (x (eb.symm (.inl s1)) i * (v (eb.symm (.inl s1)) j0 * z (eb.symm (.inl s1)) (ed.symm (.inr k'))) +
             x (eb.symm (.inl s1)) i * (0 * 0))) = 0 := by
          apply Finset.sum_eq_zero
          intro s1 _
          simp [z]
        rw [hzero1, zero_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        rw [Fintype.sum_sum_type]
        simp [mat1, X, Y, Z, U, V0, W0, x, z, v, ite_mul, Finset.sum_ite_eq']
        ring
  · rcases k with k0 | k1
    · rw [← ed.symm_apply_apply j1]
      cases hj : ed j1 with
      | inl j' =>
        have h := (congrFun hc0 (i, .inr (.inl (j', k0)))).symm
        change T i (.inr (ed.symm (.inl j'))) (.inl k0) =
          ∑ c : Col0 a d b, mat0 a d b p (i, .inr (.inl (j', k0))) c * c0 c at h
        rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, hbase_split]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hzero2 : (∑ s2 : Fin a,
            (x (eb.symm (.inr s2)) i * (0 * 0) +
             x (eb.symm (.inr s2)) i * (y (eb.symm (.inr s2)) (ed.symm (.inl j')) * w (eb.symm (.inr s2)) k0))) = 0 := by
          apply Finset.sum_eq_zero
          intro s2 _
          simp [y]
        rw [hzero2, add_zero]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp [mat0, arm0, X, Y, Z, U, V0, W0, ite_mul, Finset.sum_ite_eq']
          ring
        · apply Finset.sum_congr rfl
          intro s1 _
          rw [Fintype.sum_sum_type]
          simp [mat0, arm0, x, y, w, ite_mul, Finset.sum_ite_eq']
          ring
      | inr j' =>
        have h := (congrFun hc2 (i, j', k0)).symm
        change T i (.inr (ed.symm (.inr j'))) (.inl k0) =
          ∑ c : Col1 a, mat2 a d b p (i, j', k0) c * c2 c at h
        rw [h, Fintype.sum_prod_type, hbase_split]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hzero1 : (∑ s1 : Fin b,
            (x (eb.symm (.inl s1)) i * (0 * 0) +
             x (eb.symm (.inl s1)) i * (y (eb.symm (.inl s1)) (ed.symm (.inr j')) * w (eb.symm (.inl s1)) k0))) = 0 := by
          apply Finset.sum_eq_zero
          intro s1 _
          simp [y]
        rw [hzero1, zero_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        rw [Fintype.sum_sum_type]
        simp [mat2, X, Y, Z, U, V0, W0, x, y, w, ite_mul, Finset.sum_ite_eq']
        ring
    · simp at hjk

end BorderStep

private theorem border_grow (a d0 b0 q : ℕ) (hb : Border a d0 2 b0 a) (hc : Cross a 2 a) :
    Border a (d0 + 2 * q) 2 (b0 + a * q) a := by
  induction q with
  | zero => simpa using hb
  | succ q ih =>
    have hstep := BorderStep.step a (d0 + 2 * q) (b0 + a * q) ih hc
    have hd : d0 + 2 * (q + 1) = d0 + 2 * q + 2 := by omega
    have hb' : b0 + a * (q + 1) = b0 + a * q + a := by ring
    rw [hd, hb']
    exact hstep

end BorderGrowth

section RankArithmetic

private lemma exact_identity (a d : ℕ) (ha : 3 ≤ a) (hd : a ≤ d) :
    4 * (a * d * d) = a * (2 * d + 2 - a) * (a + d + d - 2) + a * (a - 2) ^ 2 := by
  zify [show 2 ≤ a by omega, show a ≤ 2 * d + 2 by omega, show 2 ≤ a + d + d by omega]
  ring

private lemma four_mul_rank_gt (a d : ℕ) (ha : 3 ≤ a) (hd : a ≤ d) :
    a * (2 * d + 2 - a) < 4 * (a * d * d ⌈/⌉ (a + d + d - 2)) := by
  set den := a + d + d - 2
  set r := a * d * d ⌈/⌉ den
  have hden : 0 < den := by dsimp [den]; omega
  have hle : a * d * d ≤ den * r := by
    simpa [r] using (le_smul_ceilDiv hden (b := a * d * d))
  have hid := exact_identity a d ha hd
  have hpos : 0 < a * (a - 2) ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hmul : a * (2 * d + 2 - a) * den < (4 * r) * den := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem rank_formula_tail (a d : ℕ) (ha : 3 ≤ a) (hd : a ≤ d)
    (htail : a * (a - 2) ^ 2 ≤ a + d + d - 2) :
    a * d * d ⌈/⌉ (a + d + d - 2) = a * (2 * d + 2 - a) / 4 + 1 := by
  set den := a + d + d - 2
  set k := a * (2 * d + 2 - a)
  have hden : 0 < den := by dsimp [den]; omega
  have hgt : k < 4 * (a * d * d ⌈/⌉ den) := four_mul_rank_gt a d ha hd
  have hlo : k / 4 + 1 ≤ a * d * d ⌈/⌉ den := by omega
  have hhi : a * d * d ⌈/⌉ den ≤ k / 4 + 1 := by
    apply (ceilDiv_le_iff_le_mul hden).mpr
    have hid : 4 * (a * d * d) = k * den + a * (a - 2) ^ 2 := exact_identity a d ha hd
    have hk4 : k + 1 ≤ 4 * (k / 4 + 1) := by omega
    have hmul : 4 * (a * d * d) ≤ 4 * (den * (k / 4 + 1)) := by nlinarith
    omega
  exact le_antisymm hhi hlo

private theorem rank_add_two_mul (a d t : ℕ) (ha : 3 ≤ a) (hd : a ≤ d)
    (htail : a * (a - 2) ^ 2 ≤ a + d + d - 2) :
    a * (d + 2 * t) * (d + 2 * t) ⌈/⌉ (a + (d + 2 * t) + (d + 2 * t) - 2) =
      a * d * d ⌈/⌉ (a + d + d - 2) + a * t := by
  have h1 := rank_formula_tail a d ha hd htail
  have h2 := rank_formula_tail a (d + 2 * t) ha (by omega) (by omega)
  rw [h1, h2]
  have hlin : a * (2 * (d + 2 * t) + 2 - a) = a * (2 * d + 2 - a) + 4 * (a * t) := by
    zify [show a ≤ 2 * d + 2 by omega, show a ≤ 2 * (d + 2 * t) + 2 by omega]
    ring
  rw [hlin, Nat.add_mul_div_left _ _ (by norm_num : 0 < 4)]
  omega

private theorem minimal_base_le_rank (a d d0 q : ℕ) (ha : 3 ≤ a) (hd : a ≤ d)
    (hd0 : a ≤ 2 * d0 + 2) (hstep : d = d0 + 2 * q) :
    (a * (2 * d0 + 2 - a) + 3) / 4 + a * q ≤ a * d * d ⌈/⌉ (a + d + d - 2) := by
  set b0 := (a * (2 * d0 + 2 - a) + 3) / 4
  have hgt := four_mul_rank_gt a d ha hd
  have hb0 : 4 * b0 ≤ a * (2 * d0 + 2 - a) + 3 := by dsimp [b0]; omega
  have hlin : a * (2 * d0 + 2 - a) + 4 * (a * q) = a * (2 * d + 2 - a) := by
    subst hstep
    zify [hd0, show a ≤ 2 * (d0 + 2 * q) + 2 by omega]
    ring
  omega

end RankArithmetic

end SquareCriticalReduction

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1

open SquareCriticalReduction

/-- The four-slice square family (4, m, m) for m ≥ 4. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let r := 4 * m * m ⌈/⌉ (4 + m + m - 2)
    ∃ x : Fin r → Fin 4 → ℂ, ∃ y z : Fin r → Fin m → ℂ,
      ∀ T : Fin 4 → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin 4 → ℂ, ∃ v w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (y t j * z t k) +
              x t i * (v t j * z t k) +
              x t i * (y t j * w t k))

/-- The cubic family (m, m, m) for m ≥ 7. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m →
    let r := m * m * m ⌈/⌉ (m + m + m - 2)
    ∃ x y z : Fin r → Fin m → ℂ,
      ∀ T : Fin m → Fin m → Fin m → ℂ,
        ∃ u v w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (y t j * z t k) +
              x t i * (v t j * z t k) +
              x t i * (y t j * w t k))

/-- Minimal width-two borders at d0 ∈ {(a-1)/2, (a-1)/2 + 1} for every a ≥ 7. -/
def H3 : Prop :=
  ∀ a d0 : ℕ, 7 ≤ a → (d0 = (a - 1) / 2 ∨ d0 = (a - 1) / 2 + 1) →
    let b0 := (a * (2 * d0 + 2 - a) + 3) / 4
    ∃ X : Fin a → Fin a → ℂ, ∃ Y Z : Fin a → (Fin 2 ⊕ Fin d0) → ℂ,
    ∃ x : Fin b0 → Fin a → ℂ, ∃ y z : Fin b0 → Fin d0 → ℂ,
      ∀ T : Fin a → (Fin 2 ⊕ Fin d0) → (Fin 2 ⊕ Fin d0) → ℂ,
        ∃ U : Fin a → Fin a → ℂ, ∃ V W : Fin a → (Fin 2 ⊕ Fin d0) → ℂ,
        ∃ v w : Fin b0 → Fin 2 → ℂ, ∀ i j k, (j.isLeft = true ∨ k.isLeft = true) →
          T i j k =
            (∑ t, (U t i * (Y t j * Z t k) + X t i * (V t j * Z t k) + X t i * (Y t j * W t k))) +
            ∑ t, (x t i * (j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
              x t i * (j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

/-- The finite base window a < m ≤ N(a) + 1 for every a ≥ 7, excluding (7, 9). -/
def H4 : Prop :=
  ∀ a m : ℕ, 7 ≤ a → a < m → m ≤ (a * (a - 2) ^ 2 - a + 3) / 2 + 1 → (a, m) ≠ (7, 9) →
    let r := a * m * m ⌈/⌉ (a + m + m - 2)
    ∃ x : Fin r → Fin a → ℂ, ∃ y z : Fin r → Fin m → ℂ,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (y t j * z t k) +
              x t i * (v t j * z t k) +
              x t i * (y t j * w t k))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 a m ha ham hm hexc h5 h6 h79
  apply CriticalReduction.bounded_of_witness
  by_cases ha3 : a = 3
  · subst a
    have hm4 : 4 ≤ m := by
      by_contra! hlt
      have : m = 3 := by omega
      subst m
      exact hexc 1 rfl
    have heven : m % 2 = 0 := by
      by_contra hodd
      have hp : m = 2 * (m / 2) + 1 := by omega
      exact hexc (m / 2) (Prod.ext rfl (Prod.ext hp hp))
    exact three_even_spans m hm4 heven
  by_cases ha4 : a = 4
  · subst a
    exact h1 m ham
  have ha7 : 7 ≤ a := by omega
  by_cases hcube : a = m
  · subst m
    exact h2 a ha7
  have hlt : a < m := by omega
  let N := (a * (a - 2) ^ 2 - a + 3) / 2
  by_cases hsmall : m ≤ N + 1
  · exact h4 a m ha7 hlt hsmall h79
  let d := N + (m - N) % 2
  let t := (m - N) / 2
  have hm_eq : m = d + 2 * t := by dsimp [d, t]; omega
  have hN_gt : a < N := by
    dsimp [N]
    have ha2 : 5 ≤ a - 2 := by omega
    have hsq : 25 ≤ (a - 2) ^ 2 := by nlinarith
    have hmul : 25 * a ≤ a * (a - 2) ^ 2 := by nlinarith
    omega
  have hd_gt : a < d := by dsimp [d]; omega
  have hd_le : d ≤ N + 1 := by dsimp [d]; omega
  have hd_ne79 : (a, d) ≠ (7, 9) := by
    intro heq
    have ha7' : a = 7 := congrArg Prod.fst heq
    have hd9 : d = 9 := congrArg Prod.snd heq
    subst ha7'
    have hN85 : N = 85 := rfl
    omega
  have htail : a * (a - 2) ^ 2 ≤ a + d + d - 2 := by
    have hNd : N ≤ d := by dsimp [d]; omega
    have h2N : a * (a - 2) ^ 2 - a + 2 ≤ 2 * N := by dsimp [N]; omega
    have ha2 : 5 ≤ a - 2 := by omega
    have hsq : 25 ≤ (a - 2) ^ 2 := by nlinarith
    have hsub : a ≤ a * (a - 2) ^ 2 := by nlinarith
    omega
  have hbase : Spans a d d (a * d * d ⌈/⌉ (a + d + d - 2)) :=
    h4 a d ha7 hd_gt hd_le hd_ne79
  let d0_base := (a - 1) / 2
  let d0 := d0_base + (d - d0_base) % 2
  let q := (d - d0_base) / 2
  have hd0_le_d : d0_base ≤ d := by dsimp [d0_base]; omega
  have hd_step : d = d0 + 2 * q := by dsimp [d0, q]; omega
  have hd0_cases : d0 = (a - 1) / 2 ∨ d0 = (a - 1) / 2 + 1 := by
    dsimp [d0, d0_base]; omega
  have hd0_ge : a ≤ 2 * d0 + 2 := by dsimp [d0, d0_base]; omega
  have hmin_border : Border a d0 2 ((a * (2 * d0 + 2 - a) + 3) / 4) a :=
    h3 a d0 ha7 hd0_cases
  have hcross : Cross a 2 a := cross_all a (by omega)
  have hgrown_border : Border a d 2 ((a * (2 * d0 + 2 - a) + 3) / 4 + a * q) a := by
    simpa only [← hd_step] using border_grow a d0 ((a * (2 * d0 + 2 - a) + 3) / 4) q hmin_border hcross
  have hble : (a * (2 * d0 + 2 - a) + 3) / 4 + a * q ≤ a * d * d ⌈/⌉ (a + d + d - 2) :=
    minimal_base_le_rank a d d0 q (by omega) (by omega) hd0_ge hd_step
  have hborder : Border a d 2 (a * d * d ⌈/⌉ (a + d + d - 2)) a :=
    border_pad hble hgrown_border
  have hrank := rank_add_two_mul a d t (by omega) (by omega) htail
  rw [hm_eq, hrank]
  exact grow a d 2 (a * d * d ⌈/⌉ (a + d + d - 2)) a t hbase hborder hcross

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1
