import OMAStatements.S_mo_327626
import Mathlib

/-!
Almost Dunford–Pettis operators and positive completely continuous operators coincide.

For an order-bounded positive weakly null sequence, a weak-star cluster point of positive
majorants of norming functionals controls the loss in disjoint truncations. Geometrically
weighted sums reduce the general positive weakly null case to that order-bounded case.
In the reverse direction, Hahn–Banach separation and finite disjoint sums show that the
positive and negative parts of a disjoint weakly null sequence are weakly null.
-/

open Filter Topology Set
open scoped BigOperators

namespace OMA.Mo327626

variable {X E : Type*} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X]
  [IsOrderedAddMonoid X] [NormedSpace ℝ X] [IsOrderedModule ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open OMA.S_mo_327626

omit [NormedSpace ℝ X] [IsOrderedModule ℝ X] in
private theorem norm_mono_pos {a b : X} (ha : 0 ≤ a) (hab : a ≤ b) : ‖a‖ ≤ ‖b‖ := by
  apply norm_le_norm_of_abs_le_abs
  simpa only [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)] using hab

omit [HasSolidNorm X] [NormedSpace ℝ X] [IsOrderedModule ℝ X] in
private theorem pos_sub_eq (a b : X) : (a - b)⁺ = a - a ⊓ b := by
  change (a - b) ⊔ 0 = _
  rw [sub_inf, sub_self, sup_comm]

omit [HasSolidNorm X] [NormedSpace ℝ X] [IsOrderedModule ℝ X] in
private theorem pos_le_abs (a : X) : a⁺ ≤ |a| := by
  rw [posPart]
  exact sup_le (le_abs_self a) (abs_nonneg a)

omit [HasSolidNorm X] [NormedSpace ℝ X] [IsOrderedModule ℝ X] in
private theorem neg_le_abs (a : X) : a⁻ ≤ |a| := by
  simpa only [posPart_neg, abs_neg] using pos_le_abs (-a)

omit [HasSolidNorm X] [IsOrderedAddMonoid X] [NormedSpace ℝ X] [IsOrderedModule ℝ X] in
private theorem inf_eq_zero_of_le {a b c d : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) (h : c ⊓ d = 0) : a ⊓ b = 0 :=
  le_antisymm (h ▸ inf_le_inf hac hbd) (le_inf ha hb)

omit [HasSolidNorm X] [NormedSpace ℝ X] [IsOrderedModule ℝ X] in
private theorem split_positive {a b x : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (h : x ≤ a + b) :
    ∃ y ∈ Icc 0 a, ∃ z ∈ Icc 0 b, x = y + z := by
  refine ⟨x ⊓ a, ⟨le_inf hx ha, inf_le_right⟩, (x - a)⁺, ⟨posPart_nonneg _, ?_⟩, ?_⟩
  · change (x - a) ⊔ 0 ≤ b
    rw [sup_le_iff]
    exact ⟨sub_le_iff_le_add.mpr (by simpa only [add_comm] using h), hb⟩
  · rw [pos_sub_eq]
    abel

omit [IsOrderedModule ℝ X] in
/-- The positive part of a bounded functional is additive on the positive cone. -/
private theorem positive_majorant (f : X →L[ℝ] ℝ) :
    ∃ g : X →L[ℝ] ℝ, ‖g‖ ≤ 3 * ‖f‖ ∧
      (∀ x, 0 ≤ x → 0 ≤ g x) ∧ (∀ x, 0 ≤ x → |f x| ≤ g x) := by
  let p (x : X) := sSup (f '' Icc 0 x)
  have pb {x : X} : BddAbove (f '' Icc 0 x) := by
    refine ⟨‖f‖ * ‖x‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (le_abs_self _).trans ((f.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (norm_mono_pos hy.1 hy.2) (norm_nonneg _)))
  have pn {x : X} (hx : 0 ≤ x) : (f '' Icc 0 x).Nonempty :=
    ⟨0, 0, ⟨le_rfl, hx⟩, map_zero f⟩
  have pl {x y : X} (hy : y ∈ Icc 0 x) : f y ≤ p x := le_csSup pb ⟨y, hy, rfl⟩
  have pnon {x : X} (hx : 0 ≤ x) : 0 ≤ p x := by simpa using pl (x := x) (y := 0) ⟨le_rfl, hx⟩
  have pup {x : X} (hx : 0 ≤ x) : p x ≤ ‖f‖ * ‖x‖ := by
    apply csSup_le (pn hx)
    rintro _ ⟨y, hy, rfl⟩
    exact (le_abs_self _).trans ((f.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (norm_mono_pos hy.1 hy.2) (norm_nonneg _)))
  have pzero : p 0 = 0 := by
    simp [p]
  have padd {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) : p (a + b) = p a + p b := by
    apply le_antisymm
    · apply csSup_le (pn (add_nonneg ha hb))
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := split_positive ha hb hx.1 hx.2
      rw [map_add]
      exact add_le_add (pl hy) (pl hz)
    · apply le_of_sub_nonneg
      have hyb : ∀ y ∈ Icc 0 a, f y + p b ≤ p (a + b) := by
        intro y hy
        rw [← le_sub_iff_add_le']
        apply csSup_le (pn hb)
        rintro _ ⟨z, hz, rfl⟩
        rw [le_sub_iff_add_le', ← map_add]
        exact pl ⟨add_nonneg hy.1 hz.1, add_le_add hy.2 hz.2⟩
      have : p a ≤ p (a + b) - p b := by
        apply csSup_le (pn ha)
        rintro _ ⟨y, hy, rfl⟩
        exact le_sub_iff_add_le.mpr (hyb y hy)
      linarith
  let q (x : X) := p x⁺ - p x⁻
  have qdiff {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) : q (a - b) = p a - p b := by
    have he : (a - b)⁺ + b = (a - b)⁻ + a := by
      calc
        (a - b)⁺ + b = ((a - b)⁺ - (a - b)⁻) + (a - b)⁻ + b := by abel
        _ = (a - b)⁻ + a := by rw [posPart_sub_negPart]; abel
    have h := congrArg p he
    rw [padd (posPart_nonneg _) hb, padd (negPart_nonneg _) ha] at h
    dsimp [q]
    linarith
  have qadd (x y : X) : q (x + y) = q x + q y := by
    have h : x + y = (x⁺ + y⁺) - (x⁻ + y⁻) := by
      nth_rw 1 [← posPart_sub_negPart x, ← posPart_sub_negPart y]
      abel
    rw [h, qdiff (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
      (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
      padd (posPart_nonneg _) (posPart_nonneg _), padd (negPart_nonneg _) (negPart_nonneg _)]
    dsimp [q]
    ring
  have qbound (x : X) : ‖q x‖ ≤ ‖f‖ * ‖x‖ := by
    have hp : p x⁺ ≤ ‖f‖ * ‖x‖ := (pup (posPart_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_le_norm_of_abs_le_abs
        (by simpa only [abs_of_nonneg (posPart_nonneg _)] using pos_le_abs x)) (norm_nonneg _))
    have hn : p x⁻ ≤ ‖f‖ * ‖x‖ := (pup (negPart_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_le_norm_of_abs_le_abs
        (by simpa only [abs_of_nonneg (negPart_nonneg _)] using neg_le_abs x)) (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_le]
    dsimp [q]
    have h₁ := pnon (posPart_nonneg x)
    have h₂ := pnon (negPart_nonneg x)
    constructor <;> linarith
  let qaddHom : X →+ ℝ := AddMonoidHom.mk' q qadd
  have hcont : Continuous qaddHom := AddMonoidHomClass.continuous_of_bound qaddHom ‖f‖ qbound
  let Q := qaddHom.toRealLinearMap hcont
  have hQ (x : X) (hx : 0 ≤ x) : Q x = p x := by
    change q x = p x
    simp [q, pzero, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx]
  have hQf (x : X) (hx : 0 ≤ x) : f x ≤ Q x := (pl ⟨hx, le_rfl⟩).trans_eq (hQ x hx).symm
  have hQn (x : X) (hx : 0 ≤ x) : 0 ≤ Q x := hQ x hx ▸ pnon hx
  let g := Q + (Q - f)
  refine ⟨g, ?_, ?_, ?_⟩
  · have hQnorm : ‖Q‖ ≤ ‖f‖ :=
      ContinuousLinearMap.opNorm_le_bound Q (norm_nonneg _) qbound
    calc
      ‖g‖ ≤ ‖Q‖ + ‖Q - f‖ := norm_add_le _ _
      _ ≤ ‖Q‖ + (‖Q‖ + ‖f‖) := add_le_add_right (norm_sub_le _ _) _
      _ ≤ _ := by linarith
  · intro x hx
    exact add_nonneg (hQn x hx) (sub_nonneg.mpr (hQf x hx))
  · intro x hx
    change |f x| ≤ Q x + (Q x - f x)
    exact abs_le.mpr ⟨by linarith [hQn x hx], by linarith [hQf x hx]⟩

omit [HasSolidNorm X] [IsOrderedAddMonoid X] in
private theorem pos_smul (c : ℝ) (hc : 0 < c) (x : X) : (c • x)⁺ = c • x⁺ := by
  have h := (OrderIso.smulRight (β := X) hc).map_sup x 0
  change c • (x ⊔ 0) = c • x ⊔ c • (0 : X) at h
  change c • x ⊔ 0 = c • (x ⊔ 0)
  simpa only [smul_zero] using h.symm

omit [HasSolidNorm X] in
private theorem inf_zero_smul {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ⊓ y = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a • x) ⊓ (b • y) = 0 := by
  let c := max a b + 1
  have hc : 0 < c := by dsimp [c]; linarith [le_max_left a b]
  have hax : a • x ≤ c • x := by
    apply smul_le_smul_of_nonneg_right _ hx
    dsimp [c]
    linarith [le_max_left a b]
  have hby : b • y ≤ c • y := by
    apply smul_le_smul_of_nonneg_right _ hy
    dsimp [c]
    linarith [le_max_right a b]
  have hcxy := (OrderIso.smulRight (β := X) hc).map_inf x y
  change c • (x ⊓ y) = (c • x) ⊓ (c • y) at hcxy
  rw [h, smul_zero] at hcxy
  exact inf_eq_zero_of_le (smul_nonneg ha hx) (smul_nonneg hb hy) hax hby hcxy.symm

omit [IsOrderedModule ℝ X] in
private theorem weaklyNull_of_dominated {x y : ℕ → X} (hx : WeaklyNull x)
    (hy : ∀ n, 0 ≤ y n) (hyx : ∀ n, y n ≤ x n) : WeaklyNull y := by
  intro f
  obtain ⟨g, _, hgp, hgf⟩ := positive_majorant f
  have hmon : Monotone g := by
    intro a b hab
    have := hgp (b - a) (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at this
  refine squeeze_zero_norm (fun n => ?_) (hx g)
  rw [Real.norm_eq_abs]
  exact (hgf _ (hy n)).trans (hmon (hyx n))

omit [HasSolidNorm X] [Lattice X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] in
private theorem weaklyNull_reindex {x : ℕ → X} (hx : WeaklyNull x) {k : ℕ → ℕ}
    (hk : ∀ n, n ≤ k n) : WeaklyNull (x ∘ k) := by
  intro f
  exact (hx f).comp (tendsto_atTop_mono hk tendsto_id)

private theorem extract_bad {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n)
    (h : ¬ Tendsto v atTop (𝓝 0)) :
    ∃ ε > 0, ∃ k : ℕ → ℕ, (∀ n, n ≤ k n) ∧ ∀ n, ε ≤ v (k n) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  choose k hk hbad using h
  exact ⟨ε, hε, k, hk, fun n => by simpa [Real.dist_eq, abs_of_nonneg (hv _)] using hbad n⟩

omit [IsOrderedModule ℝ X] in
private theorem positive_norming (T : X →L[ℝ] E) (x : X) :
    ∃ f g : X →L[ℝ] ℝ, ‖g‖ ≤ 3 * ‖T‖ ∧
      (∀ y, 0 ≤ y → 0 ≤ g y) ∧ (∀ y, 0 ≤ y → |f y| ≤ g y) ∧
      f x = ‖T x‖ ∧ ∀ y, f y ≤ ‖T y‖ := by
  obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (T x)
  obtain ⟨g, hg, hp, hdom⟩ := positive_majorant (l.comp T)
  refine ⟨l.comp T, g, hg.trans ?_, hp, hdom, he, ?_⟩
  · have hb := (l.opNorm_comp_le T).trans
      (mul_le_of_le_one_left (norm_nonneg T) hl)
    linarith
  · intro y
    exact (le_abs_self _).trans ((l.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hl))

/-- Above a fixed positive threshold, each term can be separated from all earlier terms. -/
private theorem tendsto_order_bounded (T : X →L[ℝ] E) (hT : AlmostDunfordPettis T)
    {x : ℕ → X} {u : X} (hx : WeaklyNull x) (hp : ∀ n, 0 ≤ x n)
    (hu : ∀ n, x n ≤ u) : Tendsto (fun n => ‖T (x n)‖) atTop (𝓝 0) := by
  classical
  by_contra h
  obtain ⟨ε, hε, k, hk, hbad⟩ := extract_bad (fun n => norm_nonneg (T (x n))) h
  let v := x ∘ k
  have hv := weaklyNull_reindex hx hk
  have vpos n : 0 ≤ v n := hp (k n)
  have vle n : v n ≤ u := hu (k n)
  have up : 0 ≤ u := (vpos 0).trans (vle 0)
  choose f g hgn hgp hgf hfv hfT using fun n => positive_norming T (v n)
  have gmono (n : ℕ) : Monotone (g n) := by
    intro a b hab
    have := hgp n (b - a) (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at this
  let C := 3 * ‖T‖
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let G (n : ℕ) : WeakDual ℝ X := StrongDual.toWeakDual (g n)
  obtain ⟨l, _, hl⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) C).ultrafilter_le_nhds
    (U.map G) (by
      apply le_principal_iff.mpr
      change ∀ᶠ n in (U : Filter ℕ), G n ∈ _
      exact Eventually.of_forall fun n => by
        simpa [G, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, C] using hgn n)
  let ψ : X →L[ℝ] ℝ := WeakDual.toStrongDual l
  have hlim (s : X) : Tendsto (fun n => g n s) (U : Filter ℕ) (𝓝 (ψ s)) :=
    (WeakDual.eval_continuous s).continuousAt.tendsto.comp hl
  let α := ε / (4 * (C * ‖u‖ + 1))
  have αpos : 0 < α := by dsimp [α, C]; positivity
  have αbound : α * (C * ‖u‖) ≤ ε / 4 := by
    have hC : 0 ≤ C * ‖u‖ := by dsimp [C]; positivity
    dsimp [α]
    calc
      ε / (4 * (C * ‖u‖ + 1)) * (C * ‖u‖) ≤
          ε / (4 * (C * ‖u‖ + 1)) * (C * ‖u‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) αpos.le
      _ = ε / 4 := by field_simp
  let δ := ε * α / 8
  have δpos : 0 < δ := by dsimp [δ]; positivity
  let budget (n : ℕ) := δ * (1 - (1 / 2 : ℝ) ^ n)
  have budget_lt (n : ℕ) : budget n < δ := by
    simpa [budget] using mul_lt_mul_of_pos_left
      (sub_lt_self (1 : ℝ) (pow_pos (by norm_num : 0 < (1 / 2 : ℝ)) n)) δpos
  have budget_inc (n : ℕ) : budget n < budget (n + 1) := by
    dsimp [budget]
    rw [pow_succ]
    have hpow : 0 < (1 / 2 : ℝ) ^ n := by positivity
    exact mul_lt_mul_of_pos_left (by linarith) δpos
  have step (n : ℕ) (s : {s : X // ψ s ≤ budget n}) :
      ∃ j, n ≤ j ∧ g j s < 2 * δ ∧ ψ (v j) < budget (n + 1) - budget n := by
    have h₁ := (hlim (s : X)).eventually_lt_const
      (show ψ (s : X) < 2 * δ from s.property.trans_lt ((budget_lt n).trans (by linarith)))
    have h₂ := ((hv ψ).mono_left hU).eventually_lt_const (sub_pos.mpr (budget_inc n))
    have h₃ : ∀ᶠ j in (U : Filter ℕ), n ≤ j := hU (eventually_ge_atTop n)
    exact (h₃.and (h₁.and h₂)).exists
  choose j hj hjg hjψ using step
  let S : (n : ℕ) → {s : X // ψ s ≤ budget n} := fun n =>
    Nat.rec (motive := fun n => {s : X // ψ s ≤ budget n}) ⟨0, by simp [budget]⟩
      (fun i s => ⟨(s : X) + v (j i s), by
        change ψ ((s : X) + v (j i s)) ≤ budget (i + 1)
        rw [map_add]
        exact (add_lt_add_of_le_of_lt s.property (hjψ i s)).le.trans_eq (by abel)⟩) n
  let a n := j n (S n)
  let s (n : ℕ) : X := (S n).val
  have s_succ n : s (n + 1) = s n + v (a n) := rfl
  have s_pos n : 0 ≤ s n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [s_succ]; exact add_nonneg ih (vpos _)
  have s_mono : Monotone s := monotone_nat_of_le_succ fun n => by
    rw [s_succ]
    exact le_add_of_nonneg_right (vpos _)
  let y n := (v (a n) - α • u - α⁻¹ • s n)⁺
  have y_pos n : 0 ≤ y n := posPart_nonneg _
  have y_le n : y n ≤ v (a n) := by
    change _ ⊔ 0 ≤ _
    exact sup_le ((sub_le_self _ (smul_nonneg (inv_nonneg.mpr αpos.le) (s_pos n))).trans
      (sub_le_self _ (smul_nonneg αpos.le up))) (vpos _)
  have y_disj : ∀ m n, m ≠ n → |y m| ⊓ |y n| = 0 := by
    suffices forward : ∀ m n, m < n → y m ⊓ y n = 0 by
      intro m n hne
      rw [abs_of_nonneg (y_pos m), abs_of_nonneg (y_pos n)]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact forward m n hlt
      · rw [inf_comm]; exact forward n m hgt
    intro m n hmn
    let d := v (a m) - α • u
    have hm : y m ≤ d⁺ := posPart_mono (sub_le_self _ (smul_nonneg (by positivity) (s_pos m)))
    have hmn' : v (a m) ≤ s n := calc
      v (a m) ≤ s m + v (a m) := le_add_of_nonneg_left (s_pos m)
      _ = s (m + 1) := (s_succ m).symm
      _ ≤ s n := s_mono hmn
    have hn : y n ≤ α⁻¹ • d⁻ := by
      have he : u - α⁻¹ • v (a m) = α⁻¹ • -d := by
        dsimp [d]
        rw [neg_sub, smul_sub, smul_smul, inv_mul_cancel₀ αpos.ne', one_smul]
      rw [← posPart_neg, ← pos_smul _ (inv_pos.mpr αpos), ← he]
      apply posPart_mono
      exact sub_le_sub ((sub_le_self _ (smul_nonneg αpos.le up)).trans (vle _))
        (smul_le_smul_of_nonneg_left hmn' (by positivity))
    apply inf_eq_zero_of_le (y_pos m) (y_pos n) hm hn
    simpa only [one_smul] using inf_zero_smul (posPart_nonneg d) (negPart_nonneg d)
      (posPart_inf_negPart_eq_zero d) (a := 1) (b := α⁻¹) zero_le_one (by positivity)
  have weak_y : WeaklyNull y :=
    weaklyNull_of_dominated (weaklyNull_reindex hv (fun n => hj n (S n))) y_pos y_le
  have y_bad (n : ℕ) : ε / 2 ≤ ‖T (y n)‖ := by
    -- A norming functional at the original term also measures its loss under truncation.
    let lost := v (a n) - y n
    have lost_pos : 0 ≤ lost := sub_nonneg.mpr (y_le n)
    have lost_le : lost ≤ α • u + α⁻¹ • s n := by
      have hy : v (a n) - α • u - α⁻¹ • s n ≤ y n := le_sup_left
      rw [sub_sub] at hy
      exact sub_le_comm.mp hy
    have hg_lost : f (a n) lost ≤ α * g (a n) u + α⁻¹ * g (a n) (s n) := by
      calc
        f (a n) lost ≤ g (a n) lost := (le_abs_self _).trans (hgf _ _ lost_pos)
        _ ≤ g (a n) (α • u + α⁻¹ • s n) := gmono _ lost_le
        _ = _ := by simp
    have hα : α * g (a n) u ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (((g (a n)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hgn _) (norm_nonneg _)))) αpos.le).trans αbound
    have hδ : α⁻¹ * g (a n) (s n) < ε / 4 := by
      calc
        α⁻¹ * g (a n) (s n) < α⁻¹ * (2 * δ) :=
          mul_lt_mul_of_pos_left (hjg n (S n)) (inv_pos.mpr αpos)
        _ = ε / 4 := by dsimp [δ]; field_simp; ring
    have he : f (a n) lost = ‖T (v (a n))‖ - f (a n) (y n) := by
      rw [show lost = v (a n) - y n from rfl, map_sub, hfv]
    have hb : ε ≤ ‖T (v (a n))‖ := hbad (a n)
    linarith [hfT (a n) (y n)]
  have hy0 := hT y y_disj weak_y
  obtain ⟨n, hn⟩ := (hy0.eventually_lt_const (by linarith : 0 < ε / 2)).exists
  exact (not_lt_of_ge (y_bad n)) hn

omit [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] in
private theorem weaklyNull_bounded {x : ℕ → X} (hx : WeaklyNull x) :
    ∃ B > 0, ∀ n, ‖x n‖ ≤ B := by
  let e : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun n => e (x n)) (fun f => by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ (hx f))
    exact ⟨M, fun n => hM _ (mem_range_self n)⟩)
  exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n => (by simpa only [e.norm_map] using hB n : ‖x n‖ ≤ B).trans (le_max_left _ _)⟩

/-- Geometrically weighted terms allow all later terms to be subtracted with a uniformly small loss. -/
private theorem positive_of_almost (T : X →L[ℝ] E) [CompleteSpace X]
    (hT : AlmostDunfordPettis T) : PositiveCompletelyContinuous T := by
  classical
  intro x hp hx
  by_contra h
  obtain ⟨ε, hε, k, hk, hbad⟩ := extract_bad (fun n => norm_nonneg (T (x n))) h
  let v := x ∘ k
  have hv := weaklyNull_reindex hx hk
  have vp (n : ℕ) : 0 ≤ v n := hp (k n)
  obtain ⟨B, hB, hBn⟩ := weaklyNull_bounded hv
  let r := min (1 / 4 : ℝ) (ε / (8 * (‖T‖ * B + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrhalf : r ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hrone : r < 1 := hrhalf.trans_lt (by norm_num)
  have rloss : ‖T‖ * (2 * (r * B)) ≤ ε / 4 := by
    have hP : 0 ≤ ‖T‖ * B := by positivity
    have hq : r * (‖T‖ * B + 1) ≤ ε / 8 := by
      calc
        r * (‖T‖ * B + 1) ≤ ε / (8 * (‖T‖ * B + 1)) * (‖T‖ * B + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε / 8 := by field_simp
    nlinarith only [hq, hr.le]
  let w (n : ℕ) := r ^ n
  have wp (n : ℕ) : 0 < w n := pow_pos hr _
  have choose_term (n : ℕ) (s : {s : X // 0 ≤ s}) :
      ∃ j, n ≤ j ∧ 3 * ε / 4 ≤ ‖T ((v j - (w n)⁻¹ • (s : X))⁺)‖ := by
    let b := (w n)⁻¹ • (s : X)
    have bp : 0 ≤ b := smul_nonneg (inv_nonneg.mpr (wp n).le) s.property
    have hc := tendsto_order_bounded T hT
      (weaklyNull_of_dominated hv (fun j => le_inf (vp j) bp) (fun _ => inf_le_left))
      (fun j => le_inf (vp j) bp) (fun _ => inf_le_right)
    obtain ⟨j, hnj, hj⟩ := ((eventually_ge_atTop n).and
      (hc.eventually_lt_const (by linarith : 0 < ε / 4))).exists
    have he : v j = (v j - b)⁺ + (v j ⊓ b) := by rw [pos_sub_eq]; abel
    have htri : ‖T (v j)‖ ≤ ‖T ((v j - b)⁺)‖ + ‖T (v j ⊓ b)‖ := by
      calc
        ‖T (v j)‖ = ‖T ((v j - b)⁺) + T (v j ⊓ b)‖ := by
          exact (congrArg (fun t : X => ‖T t‖) he).trans (by rw [map_add])
        _ ≤ _ := norm_add_le _ _
    have hb : ε ≤ ‖T (v j)‖ := hbad j
    exact ⟨j, hnj, by change 3 * ε / 4 ≤ ‖T ((v j - b)⁺)‖; linarith⟩
  choose j hj hjT using choose_term
  let S : ℕ → {s : X // 0 ≤ s} := fun n =>
    Nat.rec ⟨0, le_rfl⟩ (fun i s => ⟨(s : X) + w i • v (j i s),
      add_nonneg s.property (smul_nonneg (wp i).le (vp _))⟩) n
  let a n := j n (S n)
  let A n := w n • v (a n)
  have Apos n : 0 ≤ A n := smul_nonneg (wp n).le (vp _)
  have S_sum (n : ℕ) : (S n).val = ∑ i ∈ Finset.range n, A i := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
  have geom := summable_geometric_of_lt_one hr.le hrone
  have A_sum : Summable A := Summable.of_norm_bounded (geom.mul_right B) fun i => by
    rw [show A i = w i • v (a i) from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (wp i).le]
    exact mul_le_mul_of_nonneg_left (hBn _) (wp i).le
  let tail (n : ℕ) := ∑' i : ℕ, r ^ (i + 1) • v (a (i + (n + 1)))
  have tp n : 0 ≤ tail n := tsum_nonneg fun _ => smul_nonneg (by positivity) (vp _)
  have tail_term_bound (n i : ℕ) :
      ‖r ^ (i + 1) • v (a (i + (n + 1)))‖ ≤ r ^ i * (r * B) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _), pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBn _) hr.le)
      (pow_nonneg hr.le _)
  have tail_majorant := geom.mul_right (r * B)
  have tn (n : ℕ) : ‖tail n‖ ≤ 2 * (r * B) := by
    refine (tsum_of_norm_bounded tail_majorant.hasSum (tail_term_bound n)).trans ?_
    rw [geom.tsum_mul_right (r * B)]
    rw [tsum_geometric_of_lt_one hr.le hrone]
    have hi : (1 - r)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - r)]
      linarith
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  let u := ∑' i : ℕ, A i
  have u_split (n : ℕ) : u = (S n).val + A n + w n • tail n := by
    dsimp only [u]
    rw [S_sum, ← Finset.sum_range_succ, ← A_sum.sum_add_tsum_nat_add (n + 1)]
    congr 1
    have htail : Summable (fun i : ℕ => r ^ (i + 1) • v (a (i + (n + 1)))) :=
      Summable.of_norm_bounded tail_majorant (tail_term_bound n)
    rw [show tail n = _ from rfl, ← htail.tsum_const_smul (w n)]
    congr 1
    funext i
    dsimp [A, w]
    rw [smul_smul, ← pow_add]
    congr 2
    omega
  let z n := (v (a n) - (w n)⁻¹ • (S n).val)⁺
  let y n := (v (a n) - (w n)⁻¹ • (S n).val - tail n)⁺
  have yp n : 0 ≤ y n := posPart_nonneg _
  have yv n : y n ≤ v (a n) := by
    change _ ⊔ 0 ≤ _
    exact sup_le ((sub_le_self _ (tp n)).trans
      (sub_le_self _ (smul_nonneg (inv_nonneg.mpr (wp n).le) (S n).property))) (vp _)
  have yw (n : ℕ) : w n • y n = (A n - (u - A n))⁺ := by
    rw [show y n = _ from rfl, ← pos_smul _ (wp n)]
    congr 1
    rw [smul_sub, smul_sub, smul_inv_smul₀ (wp n).ne', u_split]
    change A n - (S n).val - w n • tail n = _
    abel
  have y_disj (m n : ℕ) (hmn : m ≠ n) : |y m| ⊓ |y n| = 0 := by
    have hmn' : A m + A n ≤ u := by
      simpa [Finset.sum_pair hmn] using
        A_sum.sum_le_tsum ({m, n} : Finset ℕ) (fun i _ => Apos i)
    have hm : w m • y m ≤ (A m - A n)⁺ := by
      rw [yw]
      exact posPart_mono (sub_le_sub_left (le_sub_iff_add_le.mpr (by simpa [add_comm] using hmn')) _)
    have hn : w n • y n ≤ (A m - A n)⁻ := by
      rw [yw, ← posPart_neg, neg_sub]
      exact posPart_mono (sub_le_sub_left (le_sub_iff_add_le.mpr hmn') _)
    have h := inf_eq_zero_of_le (smul_nonneg (wp m).le (yp m)) (smul_nonneg (wp n).le (yp n))
      hm hn (posPart_inf_negPart_eq_zero _)
    simpa only [inv_smul_smul₀ (wp m).ne', inv_smul_smul₀ (wp n).ne',
      abs_of_nonneg (yp m), abs_of_nonneg (yp n)] using
        inf_zero_smul (smul_nonneg (wp m).le (yp m)) (smul_nonneg (wp n).le (yp n))
          h (inv_nonneg.mpr (wp m).le) (inv_nonneg.mpr (wp n).le)
  have weak_y : WeaklyNull y :=
    weaklyNull_of_dominated (weaklyNull_reindex hv (fun n => hj n (S n))) yp yv
  have y_bad n : ε / 2 ≤ ‖T (y n)‖ := by
    have hdist : ‖z n - y n‖ ≤ ‖tail n‖ := by
      have he (a b : X) : a - (a - b) = b := by abel
      simpa only [z, y, posPart, he] using
        norm_sup_sub_sup_le_norm (v (a n) - (w n)⁻¹ • (S n).val)
          (v (a n) - (w n)⁻¹ • (S n).val - tail n) 0
    have hcut : ‖T (z n - y n)‖ ≤ ε / 4 :=
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdist.trans (tn n)) (norm_nonneg _))).trans rloss
    have htri : ‖T (z n)‖ ≤ ‖T (z n - y n)‖ + ‖T (y n)‖ := by
      simpa only [← map_add, sub_add_cancel] using norm_add_le (T (z n - y n)) (T (y n))
    have hb : 3 * ε / 4 ≤ ‖T (z n)‖ := hjT n (S n)
    linarith
  obtain ⟨n, hn⟩ := ((hT y y_disj weak_y).eventually_lt_const (by linarith : 0 < ε / 2)).exists
  exact (not_lt_of_ge (y_bad n)) hn

omit [HasSolidNorm X] [NormedSpace ℝ X] [IsOrderedModule ℝ X] in
private theorem inf_sum_zero {ι : Type*} (s : Finset ι) (x : X) (hx : 0 ≤ x) (y : ι → X)
    (hy : ∀ i ∈ s, 0 ≤ y i) (h : ∀ i ∈ s, x ⊓ y i = 0) : x ⊓ ∑ i ∈ s, y i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inf_eq_right.mpr hx]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hi0 := hy i (Finset.mem_insert_self _ _)
    have hs0 : 0 ≤ ∑ j ∈ s, y j := Finset.sum_nonneg fun j hj => hy j (Finset.mem_insert_of_mem hj)
    have hm : 0 ≤ x ⊓ (y i + ∑ j ∈ s, y j) := le_inf hx (add_nonneg hi0 hs0)
    obtain ⟨a, ha, b, hb, he⟩ := split_positive hi0 hs0 hm inf_le_right
    have hax : a ≤ x := (le_add_of_nonneg_right hb.1).trans (he ▸ inf_le_left)
    have hbx : b ≤ x := (le_add_of_nonneg_left ha.1).trans (he ▸ inf_le_left)
    have ha0 : a = 0 := le_antisymm ((le_inf hax ha.2).trans_eq (h i (Finset.mem_insert_self _ _))) ha.1
    have hb0 : b = 0 := le_antisymm ((le_inf hbx hb.2).trans_eq (ih
      (fun j hj => hy j (Finset.mem_insert_of_mem hj))
      (fun j hj => h j (Finset.mem_insert_of_mem hj)))) hb.1
    simp [he, ha0, hb0]

omit [HasSolidNorm X] in
private theorem posPart_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → X)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hx : ∀ i j, i ≠ j → |x i| ⊓ |x j| = 0) :
    (∑ i ∈ s, c i • x i)⁺ = ∑ i ∈ s, c i • (x i)⁺ := by
  let p i := c i • (x i)⁺
  let q i := c i • (x i)⁻
  have hp i hi : 0 ≤ p i := smul_nonneg (hc i hi) (posPart_nonneg _)
  have hq i hi : 0 ≤ q i := smul_nonneg (hc i hi) (negPart_nonneg _)
  have hcross i (hi : i ∈ s) j (hj : j ∈ s) : p i ⊓ q j = 0 := by
    apply inf_zero_smul (posPart_nonneg _) (negPart_nonneg _) _ (hc i hi) (hc j hj)
    by_cases h : i = j
    · subst j
      exact posPart_inf_negPart_eq_zero _
    · exact inf_eq_zero_of_le (posPart_nonneg _) (negPart_nonneg _) (pos_le_abs _) (neg_le_abs _)
        (hx i j h)
  have hinf : (∑ i ∈ s, p i) ⊓ (∑ i ∈ s, q i) = 0 := by
    rw [inf_comm]
    apply inf_sum_zero s _ (Finset.sum_nonneg hq) p hp
    intro i hi
    rw [inf_comm]
    exact inf_sum_zero s _ (hp i hi) q hq (hcross i hi)
  have hsum : (∑ i ∈ s, c i • x i) = (∑ i ∈ s, p i) - ∑ i ∈ s, q i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show p i - q i = c i • ((x i)⁺ - (x i)⁻) from (smul_sub _ _ _).symm, posPart_sub_negPart]
  rw [hsum, pos_sub_eq, hinf, sub_zero]

omit [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] in
private theorem zero_mem_closedConvexHull {x : ℕ → X} (hx : WeaklyNull x) :
    (0 : X) ∈ closure (convexHull ℝ (range x)) := by
  by_contra h
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (range x)).closure isClosed_closure h
  rw [map_zero] at hu
  obtain ⟨n, hn⟩ := ((hx f).eventually_lt_const hu).exists
  exact (not_lt_of_ge (hf _ (subset_closure (subset_convexHull ℝ _ (mem_range_self n)))).le) hn

/-- Positive parts commute with convex combinations of disjoint vectors. -/
private theorem weaklyNull_posPart {x : ℕ → X}
    (hd : ∀ m n, m ≠ n → |x m| ⊓ |x n| = 0) (hx : WeaklyNull x) :
    WeaklyNull (fun n => (x n)⁺) := by
  classical
  intro f
  obtain ⟨g, _, hgp, hgf⟩ := positive_majorant f
  refine squeeze_zero_norm (a := fun n => g (x n)⁺) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hgf _ (posPart_nonneg _)
  · by_contra h
    obtain ⟨ε, hε, k, hk, hbad⟩ := extract_bad (fun n => hgp _ (posPart_nonneg (x n))) h
    let v := x ∘ k
    have hv := weaklyNull_reindex hx hk
    have hclosed : IsClosed {z : X | ε ≤ g z⁺} :=
      isClosed_le continuous_const (g.continuous.comp continuous_posPart)
    have hsub : convexHull ℝ (range v) ⊆ {z : X | ε ≤ g z⁺} := by
      intro z hz
      obtain ⟨ι, _, b, c, hb, hbi, hc, hcs, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hz
      have hbi' := hbi.injective
      have hbd (i j : ι) (hij : i ≠ j) : |b i| ⊓ |b j| = 0 := by
        obtain ⟨m, hm⟩ := hb (mem_range_self i)
        obtain ⟨n, hn⟩ := hb (mem_range_self j)
        rw [← hm, ← hn]
        exact hd _ _ (fun h => hij (hbi' (hm.symm.trans ((congrArg x h).trans hn))))
      have hbε (i : ι) : ε ≤ g (b i)⁺ := by
        obtain ⟨m, hm⟩ := hb (mem_range_self i)
        rw [← hm]
        exact hbad m
      change ε ≤ g z⁺
      rw [← hsum, posPart_finset_sum Finset.univ c b (fun i _ => (hc i).le) hbd, map_sum]
      calc
        ε = ∑ i, c i * ε := by rw [← Finset.sum_mul, hcs, one_mul]
        _ ≤ ∑ i, g (c i • (b i)⁺) :=
          Finset.sum_le_sum fun i _ => by
            rw [map_smul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hbε i) (hc i).le
    have hzero := closure_minimal hsub hclosed (zero_mem_closedConvexHull hv)
    change ε ≤ g (0 : X)⁺ at hzero
    simp at hzero
    exact hε.not_ge hzero

private theorem almost_of_positive (T : X →L[ℝ] E)
    (hT : PositiveCompletelyContinuous T) : AlmostDunfordPettis T := by
  intro x hd hx
  have hp := weaklyNull_posPart hd hx
  have hn : WeaklyNull (fun n => (x n)⁻) := by
    have hneg : WeaklyNull (fun n => -x n) := by
      intro f
      simpa only [map_neg, neg_zero] using (hx f).neg
    simpa only [posPart_neg] using weaklyNull_posPart
      (fun m n h => by simpa only [abs_neg] using hd m n h) hneg
  have hp0 := hT _ (fun n => posPart_nonneg (x n)) hp
  have hn0 := hT _ (fun n => negPart_nonneg (x n)) hn
  refine squeeze_zero (g := fun n => ‖T (x n)⁺‖ + ‖T (x n)⁻‖)
    (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hp0.add hn0)
  calc
    ‖T (x n)‖ = ‖T (x n)⁺ - T (x n)⁻‖ := by rw [← map_sub, posPart_sub_negPart]
    _ ≤ _ := norm_sub_le _ _

end OMA.Mo327626

theorem OMA.solution : type_of% @OMA.S_mo_327626.main := by
  intro X _ _ _ _ _ _ _ E _ _ _ T
  exact ⟨Mo327626.positive_of_almost T, Mo327626.almost_of_positive T⟩
