-- Credit: @longvvy
import OMAReductions.R_mo_361723_R1

/-!
# Simply connected acyclic finite clique realizations are contractible (`OMA.R_mo_361723_R1.H3`)

We give a self-contained, elementary proof of the Hurewicz vanishing theorem and Whitehead's
contractibility theorem for finite clique realizations:

1. **Homotopy groups `PiN n X x₀`** defined via maps `(Iⁿ, ∂Iⁿ) → (X, x₀)`, with group laws
   for `n ≥ 1`, Eckmann–Hilton commutativity (`AddCommGroup`) for `n ≥ 2`, basepoint-free
   homotopy invariance when `SimplyConnectedSpace X`, and reflection sign `(-1)`.
2. **Explicit Minkowski-gauge homeomorphisms** `Simp n ≃ₜ Cube n`, `Box n ≃ₜ Cube (n + 1)`,
   `bdrySimp (n + 1) ≃ₜ Sⁿ`, and `bdrySimp (n + 1) \ {v₀} ≃ₜ Hₙ` (which is the exact affine
   identity on the `0`-th face `F₀`).
3. **Disjoint-cube additivity in `ℝⁿ` (`n ≥ 2`)** via a 3-phase collision-free translation
   homotopy, yielding the simplicial boundary identity
   `∑ j : Fin (n + 2), (-1)^j • [G ∘ faceMap j] = 0` in `PiN n X x₀` for any
   `G : C(Simp (n + 1), X)` vanishing on the `(n - 1)`-skeleton (using adjacent transpositions
   `s_j` as reflections of `Sⁿ`).
4. **Hurewicz vanishing**: unpacking `IsZero (graphHomology H n)` from Mathlib's
   `singularHomologyFunctor` produces a chain `c` with `∂c = single f 1 - single (const x₀) 1`.
   A finite skeletal homotopy family `H_k` (`k = 0..n+1`) on the faces of `c.support ∪ {f, const x₀}`
   collapses the `(n - 1)`-skeleton to `x₀` while fixing `const x₀`, reducing `[f]` to
   `∑ ε_i ∑ (-1)^j [H_{n+1} σ_i (1, ·) ∘ d_j] = 0`.
5. **Whitehead / contractibility**: induction on `n ≥ 1` gives `PiN n X x₀ = 0` for all `n ≥ 1`.
   Applying the same finite skeletal homotopy construction to the finite set of cliques of `H`
   and pasting over the finitely many closed simplices contracts `cliqueRealization H` to `x₀`.
-/

namespace MO361723H3

open CategoryTheory Limits AlgebraicTopology
open OMA.S_mo_361723

/-! ### Section 1: Simplices, cubes, boxes, and radial retraction -/

abbrev Simp (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

abbrev Cube (n : ℕ) : Type := Fin n → unitInterval

abbrev Box (n : ℕ) : Type := unitInterval × Simp n

def bdrySimp (n : ℕ) : Set (Simp n) := {t | ∃ j : Fin (n + 1), t.1 j = 0}

def bdryCube (n : ℕ) : Set (Cube n) := {x | ∃ i : Fin n, x i = 0 ∨ x i = 1}

def boxHorn (n : ℕ) : Set (Box n) := {p | p.1 = 0 ∨ p.2 ∈ bdrySimp n}

def boxBdry (n : ℕ) : Set (Box n) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ bdrySimp n}

def faceMap (n : ℕ) (j : Fin (n + 2)) : C(Simp n, Simp (n + 1)) where
  toFun t :=
    ⟨Fin.insertNth j 0 t.1,
      ⟨fun k => by
        refine Fin.succAboveCases j ?_ ?_ k
        · simp [Fin.insertNth_apply_same]
        · intro i; simp [Fin.insertNth_apply_succAbove]; exact t.2.1 i,
       by
        rw [Fin.sum_univ_succAbove _ j]
        simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, t.2.2]⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine Fin.succAboveCases j ?_ ?_ k
    · simpa [Fin.insertNth_apply_same] using continuous_const
    · intro i
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply i).comp continuous_subtype_val

lemma faceMap_apply_same (n : ℕ) (j : Fin (n + 2)) (t : Simp n) :
    (faceMap n j t).1 j = 0 := by
  simp [faceMap]

lemma faceMap_apply_succAbove (n : ℕ) (j : Fin (n + 2)) (i : Fin (n + 1)) (t : Simp n) :
    (faceMap n j t).1 (j.succAbove i) = t.1 i := by
  simp [faceMap]

lemma faceMap_mem_bdrySimp (n : ℕ) (j : Fin (n + 2)) (t : Simp n) :
    faceMap n j t ∈ bdrySimp (n + 1) :=
  ⟨j, faceMap_apply_same n j t⟩

lemma faceMap_surj_bdrySimp (n : ℕ) {x : Simp (n + 1)} (hx : x ∈ bdrySimp (n + 1)) :
    ∃ (j : Fin (n + 2)) (t : Simp n), faceMap n j t = x := by
  rcases hx with ⟨j, hj⟩
  refine ⟨j, ⟨fun i => x.1 (j.succAbove i), ⟨fun i => x.2.1 _, ?_⟩⟩, ?_⟩
  · have hsum := x.2.2
    rw [Fin.sum_univ_succAbove _ j, hj, zero_add] at hsum
    exact hsum
  · apply Subtype.ext; funext k
    refine Fin.succAboveCases j ?_ ?_ k
    · rw [faceMap_apply_same, hj]
    · intro i; exact faceMap_apply_succAbove n j i _

lemma faceMap_eq_iff (n : ℕ) (j : Fin (n + 2)) (t₁ t₂ : Simp n) :
    faceMap n j t₁ = faceMap n j t₂ ↔ t₁ = t₂ := by
  constructor
  · intro h
    apply Subtype.ext; funext i
    have := congrFun (congrArg Subtype.val h) (j.succAbove i)
    simpa [faceMap_apply_succAbove] using this
  · intro h; exact congrArg (faceMap n j) h

lemma faceMap_overlap (n : ℕ) {i j : Fin (n + 2)} (hij : i ≠ j)
    {t₁ t₂ : Simp n} (h : faceMap n i t₁ = faceMap n j t₂) :
    t₁ ∈ bdrySimp n ∧ t₂ ∈ bdrySimp n := by
  constructor
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    refine ⟨k, ?_⟩
    have := congrFun (congrArg Subtype.val h) j
    rw [← hk, faceMap_apply_succAbove, faceMap_apply_same] at this
    exact this
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
    refine ⟨k, ?_⟩
    have := congrFun (congrArg Subtype.val h) i
    rw [← hk, faceMap_apply_same, faceMap_apply_succAbove] at this
    exact this.symm

private lemma succAbove_val {k : ℕ} (a : Fin (k + 1)) (b : Fin k) :
    (a.succAbove b).1 = if b.1 < a.1 then b.1 else b.1 + 1 := by
  unfold Fin.succAbove
  by_cases h : b.castSucc < a
  · rw [if_pos h, if_pos (by simpa [Fin.lt_def] using h)]; rfl
  · rw [if_neg h, if_neg (by simpa [Fin.lt_def] using h)]; rfl

lemma faceMap_comp_comm (n : ℕ) {i j : Fin (n + 3)} (hij : i < j) :
    let i' : Fin (n + 2) := ⟨i.1, by omega⟩
    let j' : Fin (n + 2) := ⟨j.1 - 1, by omega⟩
    ∀ t : Simp n, faceMap (n + 1) j (faceMap n i' t) = faceMap (n + 1) i (faceMap n j' t) := by
  intro i' j' t
  apply Subtype.ext; funext k
  have h1 : j.succAbove i' = i := by
    apply Fin.ext; rw [succAbove_val]; dsimp [i']; split_ifs <;> omega
  have h2 : i.succAbove j' = j := by
    apply Fin.ext; rw [succAbove_val]; dsimp [j']; split_ifs <;> omega
  by_cases hkj : k = j
  · subst hkj
    rw [faceMap_apply_same, ← h2, faceMap_apply_succAbove, faceMap_apply_same]
  · by_cases hki : k = i
    · subst hki
      rw [← h1, faceMap_apply_succAbove, faceMap_apply_same, faceMap_apply_same]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hkj
      have hai' : a ≠ i' := fun ha => hki (by rw [ha, h1])
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hai'
      have hcomm : j.succAbove (i'.succAbove b) = i.succAbove (j'.succAbove b) := by
        apply Fin.ext
        rw [succAbove_val, succAbove_val, succAbove_val, succAbove_val]
        dsimp [i', j']; split_ifs <;> omega
      rw [hcomm, faceMap_apply_succAbove, faceMap_apply_succAbove,
        ← hcomm, faceMap_apply_succAbove, faceMap_apply_succAbove]

/-- Explicit radial retraction `Box n → boxHorn n` from `(2, barycenter)`. -/
noncomputable def retractBox (n : ℕ) : C(Box n, boxHorn n) :=
  let M : Box n → ℝ := fun p =>
    max ((2 - (p.1 : ℝ)) / 2)
      (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j : Fin (n + 1) => 1 - ((n + 1 : ℕ) : ℝ) * p.2.1 j))
  have hM_ge : ∀ p : Box n, (1 : ℝ) / 2 ≤ M p := fun p =>
    le_trans (by have := p.1.2.2; linarith) (le_max_left _ _)
  have hM_pos : ∀ p : Box n, 0 < M p := fun p => lt_of_lt_of_le (by norm_num) (hM_ge p)
  have hM_le : ∀ p : Box n, M p ≤ 1 := fun p => by
    refine max_le (by have := p.1.2.1; linarith) ?_
    refine Finset.sup'_le _ _ fun j _ => ?_
    have hj : 0 ≤ p.2.1 j := p.2.2.1 j
    have : 0 ≤ ((n + 1 : ℕ) : ℝ) * p.2.1 j := by positivity
    linarith
  have hM_cont : Continuous M :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2).max
      (Continuous.finset_sup'_apply ⟨0, Finset.mem_univ 0⟩ fun j _ =>
        continuous_const.sub (continuous_const.mul ((continuous_apply j).comp
          (continuous_subtype_val.comp continuous_snd))))
  let s' : Box n → unitInterval := fun p =>
    ⟨2 - (M p)⁻¹ * (2 - (p.1 : ℝ)),
      ⟨by
        have h1 : (2 - (p.1 : ℝ)) / 2 ≤ M p := le_max_left _ _
        have h2 : (M p)⁻¹ * (2 - (p.1 : ℝ)) ≤ 2 := by
          rw [inv_mul_le_iff₀ (hM_pos p)]; linarith
        linarith,
       by
        have h1 : (1 : ℝ) ≤ (M p)⁻¹ := (one_le_inv₀ (hM_pos p)).mpr (hM_le p)
        have h2 : 0 ≤ 2 - (p.1 : ℝ) := by have := p.1.2.2; linarith
        nlinarith [p.1.2.2]⟩⟩
  let t' : Box n → Simp n := fun p =>
    ⟨fun j => 1 / ((n + 1 : ℕ) : ℝ) - (M p)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) - p.2.1 j),
      ⟨fun j => by
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hle : 1 - ((n + 1 : ℕ) : ℝ) * p.2.1 j ≤ M p :=
          le_trans (Finset.le_sup' (fun k : Fin (n + 1) => 1 - ((n + 1 : ℕ) : ℝ) * p.2.1 k)
            (Finset.mem_univ j)) (le_max_right _ _)
        have hmul : (M p)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) - p.2.1 j) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [inv_mul_le_iff₀ (hM_pos p)]
          have : M p * (1 / ((n + 1 : ℕ) : ℝ)) = M p / ((n + 1 : ℕ) : ℝ) := by ring
          rw [this, le_div_iff₀ hpos]
          field_simp at *
          linarith
        linarith,
       by
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, p.2.2.2]
        field_simp
        ring⟩⟩
  { toFun := fun p =>
      ⟨(s' p, t' p), by
        dsimp only [boxHorn, Set.mem_ofPred_eq]
        rcases max_choice ((2 - (p.1 : ℝ)) / 2)
            (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j : Fin (n + 1) => 1 - ((n + 1 : ℕ) : ℝ) * p.2.1 j)) with hL | hR
        · left
          apply Subtype.ext
          change 2 - (M p)⁻¹ * (2 - (p.1 : ℝ)) = 0
          have hMeq : M p = (2 - (p.1 : ℝ)) / 2 := hL
          have hne : (2 - (p.1 : ℝ)) ≠ 0 := by have := p.1.2.2; linarith
          rw [hMeq]; field_simp; ring
        · right
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩
            (fun j : Fin (n + 1) => 1 - ((n + 1 : ℕ) : ℝ) * p.2.1 j)
          refine ⟨j, ?_⟩
          change 1 / ((n + 1 : ℕ) : ℝ) - (M p)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) - p.2.1 j) = 0
          have hMeq : M p = 1 - ((n + 1 : ℕ) : ℝ) * p.2.1 j := hR.trans hj
          have hMne : M p ≠ 0 := (hM_pos p).ne'
          have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hMeq] at hMne ⊢
          field_simp
          ring⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · refine Continuous.subtype_mk ?_ _
        exact continuous_const.sub ((hM_cont.inv₀ fun p => (hM_pos p).ne').mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
      · refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        exact continuous_const.sub ((hM_cont.inv₀ fun p => (hM_pos p).ne').mul
          (continuous_const.sub ((continuous_apply j).comp
            (continuous_subtype_val.comp continuous_snd)))) }

lemma retractBox_eq_self (n : ℕ) {p : Box n} (hp : p ∈ boxHorn n) :
    (retractBox n p).1 = p := by
  have hM1 : max ((2 - (p.1 : ℝ)) / 2)
      (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j : Fin (n + 1) => 1 - ((n + 1 : ℕ) : ℝ) * p.2.1 j)) = 1 := by
    refine le_antisymm ?_ ?_
    · refine max_le (by have := p.1.2.1; linarith) ?_
      refine Finset.sup'_le _ _ fun j _ => ?_
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) * p.2.1 j := by have := p.2.2.1 j; positivity
      linarith
    · rcases hp with hs | ⟨j, hj⟩
      · have hs0 : (p.1 : ℝ) = 0 := congrArg Subtype.val hs
        exact le_trans (by rw [hs0]; norm_num) (le_max_left _ _)
      · have hle := Finset.le_sup' (fun k : Fin (n + 1) => 1 - ((n + 1 : ℕ) : ℝ) * p.2.1 k)
          (Finset.mem_univ j)
        rw [hj, mul_zero, sub_zero] at hle
        exact le_trans hle (le_max_right _ _)
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (max _ _)⁻¹ * (2 - (p.1 : ℝ)) = (p.1 : ℝ)
    rw [hM1, inv_one, one_mul]; ring
  · apply Subtype.ext; funext j
    change 1 / ((n + 1 : ℕ) : ℝ) - (max _ _)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) - p.2.1 j) = p.2.1 j
    rw [hM1, inv_one, one_mul]; ring

/-! ### Section 2: Minkowski-gauge homeomorphism `Simp n ≃ₜ Cube n` and `Box n ≃ₜ Cube (n + 1)` -/

section SimpCube

private def gaugeS (n : ℕ) [NeZero n] (w : Fin n → ℝ) : ℝ :=
  max (((n + 1 : ℕ) : ℝ) * ∑ i : Fin n, w i)
    (Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => -((n + 1 : ℕ) : ℝ) * w i))

private def gaugeC (n : ℕ) [NeZero n] (w : Fin n → ℝ) : ℝ :=
  2 * Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => |w i|)

private lemma gaugeS_nonneg (n : ℕ) [NeZero n] (w : Fin n → ℝ) : 0 ≤ gaugeS n w := by
  by_contra h
  push Not at h
  have h1 : ((n + 1 : ℕ) : ℝ) * ∑ i : Fin n, w i < 0 := lt_of_le_of_lt (le_max_left _ _) h
  have h2 : ∀ i : Fin n, -((n + 1 : ℕ) : ℝ) * w i < 0 := fun i =>
    lt_of_le_of_lt (le_trans (Finset.le_sup' (fun j => -((n + 1 : ℕ) : ℝ) * w j) (Finset.mem_univ i))
      (le_max_right _ _)) h
  have hsum_pos : 0 < ∑ i : Fin n, ((n + 1 : ℕ) : ℝ) * w i := by
    have : ∀ i : Fin n, 0 < ((n + 1 : ℕ) : ℝ) * w i := fun i => by linarith [h2 i]
    exact Finset.sum_pos (fun i _ => this i) ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
  rw [← Finset.mul_sum] at hsum_pos
  linarith

private lemma gaugeS_eq_zero_iff (n : ℕ) [NeZero n] (w : Fin n → ℝ) : gaugeS n w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have h1 : ((n + 1 : ℕ) : ℝ) * ∑ i : Fin n, w i ≤ 0 := h ▸ le_max_left _ _
    have h2 : ∀ i : Fin n, -((n + 1 : ℕ) : ℝ) * w i ≤ 0 := fun i =>
      le_trans (Finset.le_sup' (fun j => -((n + 1 : ℕ) : ℝ) * w j) (Finset.mem_univ i))
        (h ▸ le_max_right _ _)
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hwnn : ∀ i : Fin n, 0 ≤ w i := fun i => by nlinarith [h2 i]
    have hsum0 : ∑ i : Fin n, w i ≤ 0 := by nlinarith
    funext i
    exact le_antisymm (le_trans (Finset.single_le_sum (fun j _ => hwnn j) (Finset.mem_univ i)) hsum0) (hwnn i)
  · rintro rfl
    have h0 : Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun _ : Fin n => (0 : ℝ)) ≤ 0 :=
      Finset.sup'_le _ _ fun _ _ => le_rfl
    simp only [gaugeS, Pi.zero_apply, Finset.sum_const_zero, mul_zero]
    exact max_eq_left h0

private lemma gaugeS_smul (n : ℕ) [NeZero n] {a : ℝ} (ha : 0 ≤ a) (w : Fin n → ℝ) :
    gaugeS n (a • w) = a * gaugeS n w := by
  unfold gaugeS
  rw [mul_max_of_nonneg _ _ ha]
  congr 1
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ => ?_
      have h1 := Finset.le_sup' (fun j : Fin n => -((n + 1 : ℕ) : ℝ) * w j) (Finset.mem_univ i)
      change -((n + 1 : ℕ) : ℝ) * (a * w i) ≤ _
      nlinarith
    · by_cases ha0 : a = 0
      · subst ha0; simp only [zero_mul]
        have hmem : Finset.univ.Nonempty (α := Fin n) := ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
        have h1 := Finset.le_sup' (s := Finset.univ) (f := fun j : Fin n => -((n + 1 : ℕ) : ℝ) * ((0 : ℝ) • w) j)
          (Finset.mem_univ ⟨0, NeZero.pos n⟩)
        simpa using h1
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
          (fun j : Fin n => -((n + 1 : ℕ) : ℝ) * w j)
        rw [hi]
        have h1 := Finset.le_sup' (s := Finset.univ) (f := fun j : Fin n => -((n + 1 : ℕ) : ℝ) * (a • w) j)
          (Finset.mem_univ i)
        have hrew : -((n + 1 : ℕ) : ℝ) * (a • w) i = a * (-((n + 1 : ℕ) : ℝ) * w i) := by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        linarith

private lemma gaugeC_nonneg (n : ℕ) [NeZero n] (w : Fin n → ℝ) : 0 ≤ gaugeC n w := by
  have h := Finset.le_sup' (fun i : Fin n => |w i|) (Finset.mem_univ ⟨0, NeZero.pos n⟩)
  unfold gaugeC; linarith [abs_nonneg (w ⟨0, NeZero.pos n⟩)]

private lemma gaugeC_eq_zero_iff (n : ℕ) [NeZero n] (w : Fin n → ℝ) : gaugeC n w = 0 ↔ w = 0 := by
  constructor
  · intro h
    funext i
    have h1 := Finset.le_sup' (fun j : Fin n => |w j|) (Finset.mem_univ i)
    have h2 : |w i| ≤ 0 := by unfold gaugeC at h; linarith
    exact abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
  · rintro rfl
    have h0 : Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun _ : Fin n => (0 : ℝ)) = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ => le_rfl)
        (Finset.le_sup' (fun _ : Fin n => (0 : ℝ)) (Finset.mem_univ ⟨0, NeZero.pos n⟩))
    simp only [gaugeC, Pi.zero_apply, abs_zero, h0, mul_zero]

private lemma gaugeC_smul (n : ℕ) [NeZero n] {a : ℝ} (ha : 0 ≤ a) (w : Fin n → ℝ) :
    gaugeC n (a • w) = a * gaugeC n w := by
  unfold gaugeC
  have h1 : Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => |a * w i|) =
      a * Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => |w i|) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ => ?_
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin n => |w j|) (Finset.mem_univ i)) ha
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
        (fun j : Fin n => |w j|)
      rw [hi]
      calc a * |w i| = |a * w i| := by rw [abs_mul, abs_of_nonneg ha]
        _ ≤ _ := Finset.le_sup' (fun j : Fin n => |a * w j|) (Finset.mem_univ i)
  simp only [Pi.smul_apply, smul_eq_mul, h1]; ring

private lemma gaugeS_le_const_mul_gaugeC (n : ℕ) [NeZero n] (w : Fin n → ℝ) :
    gaugeS n w ≤ ((n + 1 : ℕ) : ℝ) * ((n : ℝ) / 2) * gaugeC n w ∧
    gaugeC n w ≤ 2 * gaugeS n w := by
  have habs : ∀ i : Fin n, |w i| ≤ gaugeC n w / 2 := fun i => by
    have h1 := Finset.le_sup' (fun j : Fin n => |w j|) (Finset.mem_univ i)
    unfold gaugeC; linarith
  constructor
  · refine max_le ?_ ?_
    · have hsum : ∑ i : Fin n, w i ≤ ∑ _i : Fin n, (gaugeC n w / 2) :=
        Finset.sum_le_sum fun i _ => le_trans (le_abs_self _) (habs i)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    · refine Finset.sup'_le _ _ fun i _ => ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
      have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      have hwi : -w i ≤ gaugeC n w / 2 := le_trans (neg_le_abs _) (habs i)
      have hcg : 0 ≤ gaugeC n w := gaugeC_nonneg n w
      calc -((n + 1 : ℕ) : ℝ) * w i = ((n + 1 : ℕ) : ℝ) * (-w i) := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * (gaugeC n w / 2) := mul_le_mul_of_nonneg_left hwi hpos
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((n : ℝ) / 2) * gaugeC n w := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hpos
          have : gaugeC n w / 2 = (1 / 2) * gaugeC n w := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) hcg
  · unfold gaugeC
    have hsup : Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => |w i|) ≤ gaugeS n w := by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hneg : -w i ≤ gaugeS n w := by
        have h1 := Finset.le_sup' (fun j : Fin n => -((n + 1 : ℕ) : ℝ) * w j) (Finset.mem_univ i)
        have h2 : -((n + 1 : ℕ) : ℝ) * w i ≤ gaugeS n w := le_trans h1 (le_max_right _ _)
        have hnn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hgs : 0 ≤ gaugeS n w := gaugeS_nonneg n w
        nlinarith
      have hpos : w i ≤ gaugeS n w := by
        have h1 : ((n + 1 : ℕ) : ℝ) * ∑ j : Fin n, w j ≤ gaugeS n w := le_max_left _ _
        have hrest : -((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.univ.erase i, w j ≤ ((n - 1 : ℕ) : ℝ) * gaugeS n w := by
          rw [Finset.mul_sum]
          calc ∑ j ∈ Finset.univ.erase i, -((n + 1 : ℕ) : ℝ) * w j
              ≤ ∑ _j ∈ Finset.univ.erase i, gaugeS n w :=
                Finset.sum_le_sum fun j _ => le_trans
                  (Finset.le_sup' (fun k => -((n + 1 : ℕ) : ℝ) * w k) (Finset.mem_univ j))
                  (le_max_right _ _)
            _ = ((n - 1 : ℕ) : ℝ) * gaugeS n w := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_fin, nsmul_eq_mul]
        have hsplit : ∑ j : Fin n, w j = w i + ∑ j ∈ Finset.univ.erase i, w j := by
          rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        rw [hsplit] at h1
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ n from NeZero.pos n), Nat.cast_one]
        rw [hn1] at hrest
        have h1' : ((n : ℝ) + 1) * w i + ((n : ℝ) + 1) * ∑ j ∈ Finset.univ.erase i, w j ≤ gaugeS n w := by
          push_cast at h1; linarith
        have hrest' : -(((n : ℝ) + 1) * ∑ j ∈ Finset.univ.erase i, w j) ≤ ((n : ℝ) - 1) * gaugeS n w := by
          push_cast at hrest; linarith
        have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
        nlinarith [gaugeS_nonneg n w]
      exact abs_le.mpr ⟨by linarith, hpos⟩
    linarith

private lemma gaugeS_cont (n : ℕ) [NeZero n] : Continuous (gaugeS n) :=
  (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i)).max
    (Continuous.finset_sup'_apply ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ fun i _ =>
      continuous_const.mul (continuous_apply i))

private lemma gaugeC_cont (n : ℕ) [NeZero n] : Continuous (gaugeC n) :=
  continuous_const.mul
    (Continuous.finset_sup'_apply ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ fun i _ =>
      (continuous_apply i).abs)

private lemma gaugeS_le_one_iff (n : ℕ) [NeZero n] (w : Fin n → ℝ) :
    gaugeS n w ≤ 1 ↔ (∀ i : Fin n, 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) + w i) ∧
      ∑ i : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + w i) ≤ 1 := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold gaugeS
  rw [max_le_iff]
  have hsup_iff : (Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
      (fun i : Fin n => -((n + 1 : ℕ) : ℝ) * w i)) ≤ 1 ↔
      ∀ i : Fin n, -((n + 1 : ℕ) : ℝ) * w i ≤ 1 := by
    constructor
    · intro h i
      exact le_trans (Finset.le_sup' (fun j : Fin n => -((n + 1 : ℕ) : ℝ) * w j) (Finset.mem_univ i)) h
    · intro h
      exact Finset.sup'_le _ _ fun i _ => h i
  rw [hsup_iff]
  constructor
  · rintro ⟨hsum, hcoord⟩
    refine ⟨fun i => ?_, ?_⟩
    · have hi := hcoord i
      have : 0 ≤ 1 + ((n + 1 : ℕ) : ℝ) * w i := by linarith
      have := div_nonneg this hpos.le
      have hrew : 1 / ((n + 1 : ℕ) : ℝ) + w i = (1 + ((n + 1 : ℕ) : ℝ) * w i) / ((n + 1 : ℕ) : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hpos.ne']
      rwa [hrew]
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have : (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) + ∑ i : Fin n, w i ≤ 1 ↔
          ((n + 1 : ℕ) : ℝ) * ∑ i : Fin n, w i ≤ 1 := by
        field_simp; push_cast; constructor <;> intro h <;> linarith
      exact this.mpr hsum
  · rintro ⟨hcoord, hsum⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      have : (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) + ∑ i : Fin n, w i ≤ 1 ↔
          ((n + 1 : ℕ) : ℝ) * ∑ i : Fin n, w i ≤ 1 := by
        field_simp; push_cast; constructor <;> intro h <;> linarith
      exact this.mp hsum
    · have hi := hcoord i
      have := mul_nonneg hpos.le hi
      rw [mul_add, mul_one_div_cancel hpos.ne'] at this
      linarith

private lemma gaugeS_eq_one_iff (n : ℕ) [NeZero n] (w : Fin n → ℝ) :
    gaugeS n w = 1 ↔ (∀ i : Fin n, 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) + w i) ∧
      ∑ i : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + w i) ≤ 1 ∧
      ((∃ i : Fin n, 1 / ((n + 1 : ℕ) : ℝ) + w i = 0) ∨
        ∑ i : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + w i) = 1) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · intro heq
    have hle := (gaugeS_le_one_iff n w).mp heq.le
    refine ⟨hle.1, hle.2, ?_⟩
    unfold gaugeS at heq
    rcases max_choice (((n + 1 : ℕ) : ℝ) * ∑ i : Fin n, w i)
        (Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => -((n + 1 : ℕ) : ℝ) * w i)) with hL | hR
    · right
      have h1 : ((n + 1 : ℕ) : ℝ) * ∑ i : Fin n, w i = 1 := hL.symm.trans heq
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp; push_cast at h1 ⊢; linarith
    · left
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
        (fun j => -((n + 1 : ℕ) : ℝ) * w j)
      refine ⟨i, ?_⟩
      have h1 : -((n + 1 : ℕ) : ℝ) * w i = 1 := (hR.trans hi).symm.trans heq
      field_simp; linarith
  · rintro ⟨hc, hs, hbd⟩
    refine le_antisymm ((gaugeS_le_one_iff n w).mpr ⟨hc, hs⟩) ?_
    rcases hbd with ⟨i, hi⟩ | hsum
    · have h1 : -((n + 1 : ℕ) : ℝ) * w i = 1 := by
        have := congrArg (((n + 1 : ℕ) : ℝ) * ·) hi
        rw [mul_add, mul_one_div_cancel hpos.ne', mul_zero] at this
        linarith
      exact le_trans (h1 ▸ Finset.le_sup' (fun j => -((n + 1 : ℕ) : ℝ) * w j) (Finset.mem_univ i))
        (le_max_right _ _)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      have h1 : ((n + 1 : ℕ) : ℝ) * ∑ i : Fin n, w i = 1 := by
        field_simp at hsum; push_cast at hsum ⊢; linarith
      exact le_trans h1.ge (le_max_left _ _)

private lemma gaugeC_le_one_iff (n : ℕ) [NeZero n] (w : Fin n → ℝ) :
    gaugeC n w ≤ 1 ↔ ∀ i : Fin n, 0 ≤ 1 / 2 + w i ∧ 1 / 2 + w i ≤ 1 := by
  unfold gaugeC
  constructor
  · intro h i
    have hi := Finset.le_sup' (fun j : Fin n => |w j|) (Finset.mem_univ i)
    have hab : |w i| ≤ 1 / 2 := by linarith
    have := abs_le.mp hab
    exact ⟨by linarith, by linarith⟩
  · intro h
    have hsup : Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => |w i|) ≤ 1 / 2 :=
      Finset.sup'_le _ _ fun i _ => abs_le.mpr ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
    linarith

private lemma gaugeC_eq_one_iff (n : ℕ) [NeZero n] (w : Fin n → ℝ) :
    gaugeC n w = 1 ↔ (∀ i : Fin n, 0 ≤ 1 / 2 + w i ∧ 1 / 2 + w i ≤ 1) ∧
      ∃ i : Fin n, 1 / 2 + w i = 0 ∨ 1 / 2 + w i = 1 := by
  constructor
  · intro h
    refine ⟨(gaugeC_le_one_iff n w).mp h.le, ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun j => |w j|)
    have hwi : |w i| = 1 / 2 := by unfold gaugeC at h; linarith [hi]
    refine ⟨i, ?_⟩
    rcases eq_or_eq_neg_of_abs_eq hwi with hp | hn
    · right; linarith
    · left; linarith
  · rintro ⟨hle, i, hi⟩
    refine le_antisymm ((gaugeC_le_one_iff n w).mpr hle) ?_
    have hwi : |w i| = 1 / 2 := by
      rcases hi with h0 | h1
      · rw [show w i = -1 / 2 by linarith]; norm_num
      · rw [show w i = 1 / 2 by linarith]; norm_num
    have := Finset.le_sup' (fun j : Fin n => |w j|) (Finset.mem_univ i)
    unfold gaugeC; linarith

private noncomputable def radialMap (n : ℕ) [NeZero n]
    (g₁ g₂ : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  if g₂ w = 0 then 0 else (g₁ w / g₂ w) • w

private lemma continuous_radialMap (n : ℕ) [NeZero n]
    (g₁ g₂ : (Fin n → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hnn₁ : ∀ w, 0 ≤ g₁ w) (hnn₂ : ∀ w, 0 ≤ g₂ w)
    (hz₂ : ∀ w, g₂ w = 0 ↔ w = 0)
    (hbd : ∀ w, g₁ w ≤ C * g₂ w) :
    Continuous (radialMap n g₁ g₂) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (C + 1), by positivity, fun x hx => ?_⟩
    simp only [radialMap, (hz₂ 0).mpr rfl, ↓reduceIte, dist_zero_right] at hx ⊢
    by_cases hx0 : x = 0
    · simp [hx0, hε]
    · have hpos : 0 < g₂ x := lt_of_le_of_ne (hnn₂ x) (Ne.symm fun h => hx0 ((hz₂ x).mp h))
      rw [if_neg hpos.ne', norm_smul, Real.norm_of_nonneg (div_nonneg (hnn₁ x) hpos.le)]
      have hrat : g₁ x / g₂ x ≤ C := (div_le_iff₀ hpos).mpr (hbd x)
      calc g₁ x / g₂ x * ‖x‖ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right hrat (norm_nonneg x)
        _ ≤ (C + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hx (by linarith)
        _ = ε := mul_div_cancel₀ ε (by linarith)
  · have hpos : g₂ w ≠ 0 := fun h => hw ((hz₂ w).mp h)
    have hmem : g₂ ⁻¹' {y : ℝ | y ≠ 0} ∈ nhds w :=
      (isOpen_ne.preimage hc₂).mem_nhds hpos
    have hev : (fun x => (g₁ x / g₂ x) • x) =ᶠ[nhds w] radialMap n g₁ g₂ := by
      filter_upwards [hmem] with x hx
      dsimp only [radialMap]
      rw [if_neg hx]
    have hcont : ContinuousAt (fun x => (g₁ x / g₂ x) • x) w :=
      ((hc₁.continuousAt.div hc₂.continuousAt hpos).smul continuousAt_id)
    exact hcont.congr hev

noncomputable def simpCubeEquiv (n : ℕ) [NeZero n] : Simp n ≃ₜ Cube n where
  toFun t :=
    let w : Fin n → ℝ := fun i => t.1 i.castSucc - 1 / ((n + 1 : ℕ) : ℝ)
    let v : Fin n → ℝ := radialMap n (gaugeS n) (gaugeC n) w
    fun i => ⟨1 / 2 + v i, by
      have hgS : gaugeS n w ≤ 1 := (gaugeS_le_one_iff n w).mpr
        ⟨fun j => by simp only [w]; linarith [t.2.1 j.castSucc],
         by
          have hsum := t.2.2
          rw [Fin.sum_univ_castSucc] at hsum
          have : ∑ j : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + w j) = ∑ j : Fin n, t.1 j.castSucc :=
            Finset.sum_congr rfl fun j _ => by simp [w]
          rw [this]; linarith [t.2.1 (Fin.last n)]⟩
      have hgCv : gaugeC n v ≤ 1 := by
        dsimp only [v, radialMap]
        split_ifs with hz
        · rw [(gaugeC_eq_zero_iff n 0).mpr rfl]; norm_num
        · have hpos : 0 < gaugeC n w := lt_of_le_of_ne (gaugeC_nonneg n w) (Ne.symm hz)
          rw [gaugeC_smul n (div_nonneg (gaugeS_nonneg n w) hpos.le),
            div_mul_cancel₀ _ hpos.ne']
          exact hgS
      exact (gaugeC_le_one_iff n v).mp hgCv i⟩
  invFun x :=
    let v : Fin n → ℝ := fun i => (x i : ℝ) - 1 / 2
    let w : Fin n → ℝ := radialMap n (gaugeC n) (gaugeS n) v
    let hS : gaugeS n w ≤ 1 := by
      have hgC : gaugeC n v ≤ 1 := (gaugeC_le_one_iff n v).mpr fun i =>
        ⟨by simp only [v]; linarith [(x i).2.1], by simp only [v]; linarith [(x i).2.2]⟩
      dsimp only [w, radialMap]
      split_ifs with hz
      · rw [(gaugeS_eq_zero_iff n 0).mpr rfl]; norm_num
      · have hpos : 0 < gaugeS n v := lt_of_le_of_ne (gaugeS_nonneg n v) (Ne.symm hz)
        rw [gaugeS_smul n (div_nonneg (gaugeC_nonneg n v) hpos.le),
          div_mul_cancel₀ _ hpos.ne']
        exact hgC
    let hprops := (gaugeS_le_one_iff n w).mp hS
    ⟨Fin.snoc (fun i => 1 / ((n + 1 : ℕ) : ℝ) + w i)
        (1 - ∑ i : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + w i)),
      ⟨fun k => by
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp only [Fin.snoc_last]; linarith [hprops.2]
        · simp only [Fin.snoc_castSucc]; exact hprops.1 i,
       by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring⟩⟩
  left_inv t := by
    apply Subtype.ext; funext k
    set w : Fin n → ℝ := fun i => t.1 i.castSucc - 1 / ((n + 1 : ℕ) : ℝ)
    have hround : radialMap n (gaugeC n) (gaugeS n) (radialMap n (gaugeS n) (gaugeC n) w) = w := by
      dsimp only [radialMap]
      by_cases hw : w = 0
      · simp [hw, (gaugeC_eq_zero_iff n 0).mpr rfl, (gaugeS_eq_zero_iff n 0).mpr rfl]
      · have hCne : gaugeC n w ≠ 0 := fun h => hw ((gaugeC_eq_zero_iff n w).mp h)
        have hSne : gaugeS n w ≠ 0 := fun h => hw ((gaugeS_eq_zero_iff n w).mp h)
        have hCpos : 0 < gaugeC n w := lt_of_le_of_ne (gaugeC_nonneg n w) (Ne.symm hCne)
        have hSpos : 0 < gaugeS n w := lt_of_le_of_ne (gaugeS_nonneg n w) (Ne.symm hSne)
        rw [if_neg hCne]
        have hSsm : gaugeS n ((gaugeS n w / gaugeC n w) • w) =
            (gaugeS n w / gaugeC n w) * gaugeS n w :=
          gaugeS_smul n (div_nonneg hSpos.le hCpos.le) w
        have hCsm : gaugeC n ((gaugeS n w / gaugeC n w) • w) = gaugeS n w := by
          rw [gaugeC_smul n (div_nonneg hSpos.le hCpos.le) w, div_mul_cancel₀ _ hCne]
        rw [if_neg (by rw [hSsm]; positivity), hCsm, hSsm, smul_smul]
        have : gaugeS n w / (gaugeS n w / gaugeC n w * gaugeS n w) * (gaugeS n w / gaugeC n w) = 1 := by
          field_simp
        rw [this, one_smul]
    have hsub : ∀ i : Fin n, (1 / 2 + radialMap n (gaugeS n) (gaugeC n) w i) - 1 / 2 =
        radialMap n (gaugeS n) (gaugeC n) w i := fun _ => by ring
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.snoc_last]
      have hsub' : (fun j : Fin n => (1 / 2 + radialMap n (gaugeS n) (gaugeC n) w j) - 1 / 2) =
          radialMap n (gaugeS n) (gaugeC n) w := funext fun j => by ring
      rw [hsub', hround]
      have hsum := t.2.2
      rw [Fin.sum_univ_castSucc] at hsum
      have : ∑ j : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + w j) = ∑ j : Fin n, t.1 j.castSucc :=
        Finset.sum_congr rfl fun j _ => by simp [w]
      rw [this]; linarith
    · simp only [Fin.snoc_castSucc]
      have hsub' : (fun j : Fin n => (1 / 2 + radialMap n (gaugeS n) (gaugeC n) w j) - 1 / 2) =
          radialMap n (gaugeS n) (gaugeC n) w := funext fun j => by ring
      rw [hsub', hround]; simp only [w]; ring
  right_inv x := by
    funext i
    apply Subtype.ext
    set v : Fin n → ℝ := fun j => (x j : ℝ) - 1 / 2
    have hround : radialMap n (gaugeS n) (gaugeC n) (radialMap n (gaugeC n) (gaugeS n) v) = v := by
      dsimp only [radialMap]
      by_cases hv : v = 0
      · simp [hv, (gaugeC_eq_zero_iff n 0).mpr rfl, (gaugeS_eq_zero_iff n 0).mpr rfl]
      · have hCne : gaugeC n v ≠ 0 := fun h => hv ((gaugeC_eq_zero_iff n v).mp h)
        have hSne : gaugeS n v ≠ 0 := fun h => hv ((gaugeS_eq_zero_iff n v).mp h)
        have hCpos : 0 < gaugeC n v := lt_of_le_of_ne (gaugeC_nonneg n v) (Ne.symm hCne)
        have hSpos : 0 < gaugeS n v := lt_of_le_of_ne (gaugeS_nonneg n v) (Ne.symm hSne)
        rw [if_neg hSne]
        have hCsm : gaugeC n ((gaugeC n v / gaugeS n v) • v) =
            (gaugeC n v / gaugeS n v) * gaugeC n v :=
          gaugeC_smul n (div_nonneg hCpos.le hSpos.le) v
        have hSsm : gaugeS n ((gaugeC n v / gaugeS n v) • v) = gaugeC n v := by
          rw [gaugeS_smul n (div_nonneg hCpos.le hSpos.le) v, div_mul_cancel₀ _ hSne]
        rw [if_neg (by rw [hCsm]; positivity), hSsm, hCsm, smul_smul]
        have : gaugeC n v / (gaugeC n v / gaugeS n v * gaugeC n v) * (gaugeC n v / gaugeS n v) = 1 := by
          field_simp
        rw [this, one_smul]
    simp only [Fin.snoc_castSucc]
    have hsub : (fun j : Fin n => 1 / ((n + 1 : ℕ) : ℝ) + radialMap n (gaugeC n) (gaugeS n) v j -
        1 / ((n + 1 : ℕ) : ℝ)) = radialMap n (gaugeC n) (gaugeS n) v := by funext j; ring
    rw [hsub, hround]; simp [v]
  continuous_toFun := by
    have hrm := continuous_radialMap n (gaugeS n) (gaugeC n) (((n + 1 : ℕ) : ℝ) * ((n : ℝ) / 2))
      (by positivity) (gaugeS_cont n) (gaugeC_cont n) (gaugeS_nonneg n) (gaugeC_nonneg n)
      (gaugeC_eq_zero_iff n) (fun w => (gaugeS_le_const_mul_gaugeC n w).1)
    have hw : Continuous (fun t : Simp n => fun i : Fin n => t.1 i.castSucc - 1 / ((n + 1 : ℕ) : ℝ)) :=
      continuous_pi fun i => ((continuous_apply i.castSucc).comp continuous_subtype_val).sub continuous_const
    exact continuous_pi fun i => Continuous.subtype_mk
      (continuous_const.add ((continuous_apply i).comp (hrm.comp hw))) _
  continuous_invFun := by
    have hrm := continuous_radialMap n (gaugeC n) (gaugeS n) 2 (by norm_num)
      (gaugeC_cont n) (gaugeS_cont n) (gaugeC_nonneg n) (gaugeS_nonneg n)
      (gaugeS_eq_zero_iff n) (fun w => (gaugeS_le_const_mul_gaugeC n w).2)
    have hv : Continuous (fun x : Cube n => fun i : Fin n => (x i : ℝ) - 1 / 2) :=
      continuous_pi fun i => (continuous_subtype_val.comp (continuous_apply i)).sub continuous_const
    have hw := hrm.comp hv
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.snoc_last]
      exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
        continuous_const.add ((continuous_apply i).comp hw))
    · simp only [Fin.snoc_castSucc]
      exact continuous_const.add ((continuous_apply i).comp hw)

lemma simpCubeEquiv_mem_bdry (n : ℕ) [NeZero n] (t : Simp n) :
    simpCubeEquiv n t ∈ bdryCube n ↔ t ∈ bdrySimp n := by
  set w : Fin n → ℝ := fun i => t.1 i.castSucc - 1 / ((n + 1 : ℕ) : ℝ)
  set v : Fin n → ℝ := radialMap n (gaugeS n) (gaugeC n) w
  have hgCv_eq : gaugeC n v = gaugeS n w := by
    dsimp only [v, radialMap]
    by_cases hw : w = 0
    · simp [hw, (gaugeC_eq_zero_iff n 0).mpr rfl, (gaugeS_eq_zero_iff n 0).mpr rfl]
    · have hCne : gaugeC n w ≠ 0 := fun h => hw ((gaugeC_eq_zero_iff n w).mp h)
      have hCpos : 0 < gaugeC n w := lt_of_le_of_ne (gaugeC_nonneg n w) (Ne.symm hCne)
      rw [if_neg hCne, gaugeC_smul n (div_nonneg (gaugeS_nonneg n w) hCpos.le),
        div_mul_cancel₀ _ hCne]
  have h1 : simpCubeEquiv n t ∈ bdryCube n ↔ gaugeC n v = 1 := by
    rw [gaugeC_eq_one_iff]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨fun j => by
          have hj := ((simpCubeEquiv n t) j).2
          exact ⟨hj.1, hj.2⟩,
        i, ?_⟩
      rcases hi with h0 | h1
      · left; exact congrArg Subtype.val h0
      · right; exact congrArg Subtype.val h1
    · rintro ⟨_, i, hi⟩
      refine ⟨i, ?_⟩
      rcases hi with h0 | h1
      · left; exact Subtype.ext h0
      · right; exact Subtype.ext h1
  have h2 : t ∈ bdrySimp n ↔ gaugeS n w = 1 := by
    rw [gaugeS_eq_one_iff]
    have hsum_eq : ∑ i : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + w i) = ∑ i : Fin n, t.1 i.castSucc :=
      Finset.sum_congr rfl fun i _ => by simp [w]
    have hlast_eq : ∑ i : Fin n, t.1 i.castSucc + t.1 (Fin.last n) = 1 := by
      have := t.2.2; rwa [Fin.sum_univ_castSucc] at this
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨fun i => by simp only [w]; linarith [t.2.1 i.castSucc],
        by rw [hsum_eq]; linarith [t.2.1 (Fin.last n)], ?_⟩
      revert hk
      refine Fin.lastCases ?_ (fun i => ?_) k
      · intro hk; right; rw [hsum_eq]; linarith [hk]
      · intro hk; left; exact ⟨i, by simp only [w]; linarith [hk]⟩
    · rintro ⟨_, _, ⟨i, hi⟩ | hsum⟩
      · exact ⟨i.castSucc, by simp only [w] at hi; linarith⟩
      · exact ⟨Fin.last n, by rw [hsum_eq] at hsum; linarith⟩
  rw [h1, hgCv_eq, h2]

noncomputable def boxCubeEquiv (n : ℕ) : Box n ≃ₜ Cube (n + 1) :=
  match n with
  | 0 =>
    { toFun := fun p _ => p.1
      invFun := fun x => (x 0, ⟨fun _ => 1, ⟨fun _ => by norm_num, by simp⟩⟩)
      left_inv := fun ⟨s, t⟩ => Prod.ext rfl (Subtype.ext (funext fun i => by
        have := t.2.2; simp at this; rw [Fin.eq_zero i]; exact this.symm))
      right_inv := fun x => funext fun i => by rw [Fin.eq_zero i]
      continuous_toFun := continuous_pi fun _ => continuous_fst
      continuous_invFun := (continuous_apply 0).prodMk continuous_const }
  | m + 1 =>
    { toFun := fun ⟨s, t⟩ => Fin.cons s (simpCubeEquiv (m + 1) t)
      invFun := fun x => (x 0, (simpCubeEquiv (m + 1)).symm (fun i => x i.succ))
      left_inv := fun ⟨s, t⟩ => by
        apply Prod.ext
        · simp
        · change (simpCubeEquiv (m + 1)).symm (fun i => (simpCubeEquiv (m + 1) t) i) = t
          exact (simpCubeEquiv (m + 1)).symm_apply_apply t
      right_inv := fun x => by
        funext k; refine Fin.cases ?_ ?_ k
        · simp
        · intro i; simp [(simpCubeEquiv (m + 1)).apply_symm_apply]
      continuous_toFun := continuous_pi fun k => Fin.cases continuous_fst
        (fun i => (continuous_apply i).comp ((simpCubeEquiv (m + 1)).continuous.comp continuous_snd)) k
      continuous_invFun := (continuous_apply 0).prodMk
        ((simpCubeEquiv (m + 1)).symm.continuous.comp (continuous_pi fun i => continuous_apply i.succ)) }

lemma boxCubeEquiv_mem_bdry (n : ℕ) (p : Box n) :
    boxCubeEquiv n p ∈ bdryCube (n + 1) ↔ p ∈ boxBdry n := by
  cases n with
  | zero =>
    simp only [boxCubeEquiv, bdryCube, boxBdry, bdrySimp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨j, hj⟩)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨0, Or.inr h⟩
      · have hsum := p.2.2.2; simp at hsum; rw [Fin.eq_zero j] at hj; linarith
  | succ m =>
    simp only [boxCubeEquiv, bdryCube, boxBdry, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.cases ?_ (fun i => ?_) k
      · intro hk
        rcases hk with h0 | h1
        · exact Or.inl (by simpa using h0)
        · exact Or.inr (Or.inl (by simpa using h1))
      · intro hk
        right; right
        rw [← simpCubeEquiv_mem_bdry (m + 1) p.2]
        exact ⟨i, by simpa using hk⟩
    · rintro (h0 | h1 | hb)
      · exact ⟨0, Or.inl h0⟩
      · exact ⟨0, Or.inr h1⟩
      · rw [← simpCubeEquiv_mem_bdry (m + 1) p.2] at hb
        rcases hb with ⟨i, hi⟩
        exact ⟨i.succ, by simpa using hi⟩

end SimpCube

/-! ### Section 3: Homotopy groups `PiN n X x₀` and disjoint-cube additivity -/

section HomotopyGroups

variable {X : Type} [TopologicalSpace X]

abbrev CubeLoop (n : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) : Type :=
  {f : C(Cube n, X) // ∀ x ∈ bdryCube n, f x = x₀}

def CubeRel {n : ℕ} {x₀ : X} (f g : CubeLoop n X x₀) : Prop :=
  ∃ H : C(unitInterval × Cube n, X),
    (∀ x, H (0, x) = f.1 x) ∧
    (∀ x, H (1, x) = g.1 x) ∧
    (∀ s x, x ∈ bdryCube n → H (s, x) = x₀)

/-- Clamp a real to `unitInterval`. -/
def clampI (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampI_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampI r : ℝ) = r := by
  simp [clampI, min_eq_right h1, max_eq_right h0]

instance cubeSetoid (n : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) : Setoid (CubeLoop n X x₀) where
  r := CubeRel
  iseqv :=
    ⟨fun f => ⟨⟨fun p => f.1 p.2, f.1.continuous.comp continuous_snd⟩,
        fun _ => rfl, fun _ => rfl, fun _ _ hx => f.2 _ hx⟩,
     fun ⟨H, h0, h1, hb⟩ =>
       ⟨⟨fun p => H (unitInterval.symm p.1, p.2),
          H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
        fun x => by simpa using h1 x,
        fun x => by simpa using h0 x,
        fun s x hx => hb _ x hx⟩,
     fun {f y z} ⟨H₁, h10, h11, h1b⟩ ⟨H₂, h20, h21, h2b⟩ =>
       ⟨⟨fun p => if (p.1 : ℝ) ≤ 1 / 2
            then H₁ (clampI (2 * (p.1 : ℝ)), p.2)
            else H₂ (clampI (2 * (p.1 : ℝ) - 1), p.2),
         Continuous.if_le
           (H₁.continuous.comp ((continuous_clampI.comp
             (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd))
           (H₂.continuous.comp ((continuous_clampI.comp
             ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
             continuous_snd))
           (continuous_subtype_val.comp continuous_fst) continuous_const
           (fun p hp => by
             change (p.1 : ℝ) = 1 / 2 at hp
             have hL : clampI (2 * (p.1 : ℝ)) = 1 :=
               Subtype.ext (by show (clampI (2 * (p.1 : ℝ)) : ℝ) = 1; rw [hp]; norm_num [clampI])
             have hR : clampI (2 * (p.1 : ℝ) - 1) = 0 :=
               Subtype.ext (by show (clampI (2 * (p.1 : ℝ) - 1) : ℝ) = 0; rw [hp]; norm_num [clampI])
             rw [hL, hR, h11, h20])⟩,
        fun x => by
          change (if (0 : ℝ) ≤ 1 / 2 then H₁ (clampI (2 * 0), x) else H₂ (clampI (2 * 0 - 1), x)) = f.1 x
          rw [if_pos (by norm_num), show clampI (2 * (0 : ℝ)) = 0 from
            Subtype.ext (by norm_num [clampI])]
          exact h10 x,
        fun x => by
          change (if (1 : ℝ) ≤ 1 / 2 then H₁ (clampI (2 * 1), x) else H₂ (clampI (2 * 1 - 1), x)) = z.1 x
          rw [if_neg (by norm_num), show clampI (2 * (1 : ℝ) - 1) = 1 from
            Subtype.ext (by norm_num [clampI])]
          exact h21 x,
        fun s x hx => by
          by_cases h : (s : ℝ) ≤ 1 / 2
          · change (if (s : ℝ) ≤ 1 / 2 then _ else _) = x₀; rw [if_pos h]; exact h1b _ x hx
          · change (if (s : ℝ) ≤ 1 / 2 then _ else _) = x₀; rw [if_neg h]; exact h2b _ x hx⟩⟩

def PiN (n : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) : Type :=
  Quotient (cubeSetoid n X x₀)

def piMk {n : ℕ} {x₀ : X} (f : CubeLoop n X x₀) : PiN n X x₀ :=
  Quotient.mk (cubeSetoid n X x₀) f

lemma piMk_eq_iff {n : ℕ} {x₀ : X} {f g : CubeLoop n X x₀} :
    piMk f = piMk g ↔ CubeRel f g :=
  Quotient.eq

def cubeConst (n : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) : CubeLoop n X x₀ :=
  ⟨ContinuousMap.const _ x₀, fun _ _ => rfl⟩

/-- Replace coordinate `i` of a cube point. -/
def updCube {n : ℕ} (x : Cube n) (i : Fin n) (t : unitInterval) : Cube n :=
  Function.update x i t

lemma continuous_updCube {n : ℕ} (i : Fin n) :
    Continuous (fun p : Cube n × unitInterval => updCube p.1 i p.2) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = i
  · subst h; simp only [updCube, Function.update_self]; exact continuous_snd
  · simp only [updCube, Function.update_of_ne h]; exact (continuous_apply j).comp continuous_fst

/-- Helper for `unitInterval` clamping moved above `cubeSetoid`. -/
lemma clampI_zero : clampI 0 = 0 := Subtype.ext (by norm_num [clampI])

/-- Concatenate two cube loops along coordinate `i`. -/
noncomputable def cubeMulAt {n : ℕ} {x₀ : X} (i : Fin n) (f g : CubeLoop n X x₀) : CubeLoop n X x₀ :=
  ⟨⟨fun x =>
      if (x i : ℝ) ≤ 1 / 2 then
        f.1 (updCube x i (clampI (2 * (x i : ℝ))))
      else
        g.1 (updCube x i (clampI (2 * (x i : ℝ) - 1))),
    Continuous.if_le
      (f.1.continuous.comp ((continuous_updCube i).comp
        (continuous_id.prodMk (continuous_clampI.comp
          (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i)))))))
      (g.1.continuous.comp ((continuous_updCube i).comp
        (continuous_id.prodMk (continuous_clampI.comp
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)))))
      (continuous_subtype_val.comp (continuous_apply i)) continuous_const
      (fun x hx => by
        change (x i : ℝ) = 1 / 2 at hx
        have hL : f.1 (updCube x i (clampI (2 * (x i : ℝ)))) = x₀ :=
          f.2 _ ⟨i, Or.inr (by
            simp only [updCube, Function.update_self]; apply Subtype.ext
            show (clampI (2 * (x i : ℝ)) : ℝ) = 1; rw [hx]; norm_num [clampI])⟩
        have hR : g.1 (updCube x i (clampI (2 * (x i : ℝ) - 1))) = x₀ :=
          g.2 _ ⟨i, Or.inl (by
            simp only [updCube, Function.update_self]; apply Subtype.ext
            show (clampI (2 * (x i : ℝ) - 1) : ℝ) = 0; rw [hx]; norm_num [clampI])⟩
        rw [hL, hR])⟩,
   fun x ⟨j, hj⟩ => by
    by_cases hji : j = i
    · subst hji
      rcases hj with h0 | h1
      · have h0r : (x j : ℝ) = 0 := congrArg Subtype.val h0
        change (if (x j : ℝ) ≤ 1 / 2 then _ else _) = x₀
        rw [if_pos (by linarith)]
        exact f.2 _ ⟨j, Or.inl (by simp [updCube, h0r, clampI])⟩
      · have h1r : (x j : ℝ) = 1 := congrArg Subtype.val h1
        change (if (x j : ℝ) ≤ 1 / 2 then _ else _) = x₀
        rw [if_neg (by linarith)]
        exact g.2 _ ⟨j, Or.inr (by simp [updCube, h1r, clampI]; norm_num)⟩
    · change (if (x i : ℝ) ≤ 1 / 2 then _ else _) = x₀
      split_ifs
      · exact f.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩
      · exact g.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩⟩

/-- Flip coordinate `i` of a cube loop (group inverse). -/
def cubeInvAt {n : ℕ} {x₀ : X} (i : Fin n) (f : CubeLoop n X x₀) : CubeLoop n X x₀ :=
  ⟨⟨fun x => f.1 (updCube x i (unitInterval.symm (x i))),
    f.1.continuous.comp ((continuous_updCube i).comp
      (continuous_id.prodMk (unitInterval.continuous_symm.comp (continuous_apply i))))⟩,
   fun x ⟨j, hj⟩ => by
    by_cases hji : j = i
    · subst hji
      rcases hj with h0 | h1
      · exact f.2 _ ⟨j, Or.inr (by simp [updCube, h0])⟩
      · exact f.2 _ ⟨j, Or.inl (by simp [updCube, h1])⟩
    · exact f.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩⟩

lemma cubeRel_mulAt {n : ℕ} {x₀ : X} (i : Fin n) {f₁ f₂ g₁ g₂ : CubeLoop n X x₀}
    (hf : CubeRel f₁ f₂) (hg : CubeRel g₁ g₂) :
    CubeRel (cubeMulAt i f₁ g₁) (cubeMulAt i f₂ g₂) := by
  rcases hf with ⟨Hf, hf0, hf1, hfb⟩
  rcases hg with ⟨Hg, hg0, hg1, hgb⟩
  refine ⟨⟨fun p =>
      if (p.2 i : ℝ) ≤ 1 / 2 then
        Hf (p.1, updCube p.2 i (clampI (2 * (p.2 i : ℝ))))
      else
        Hg (p.1, updCube p.2 i (clampI (2 * (p.2 i : ℝ) - 1))),
    Continuous.if_le
      (Hf.continuous.comp (continuous_fst.prodMk ((continuous_updCube i).comp
        (continuous_snd.prodMk (continuous_clampI.comp
          (continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))))))
      (Hg.continuous.comp (continuous_fst.prodMk ((continuous_updCube i).comp
        (continuous_snd.prodMk (continuous_clampI.comp
          ((continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
            continuous_const))))))
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)) continuous_const
      (fun p hp => by
        change (p.2 i : ℝ) = 1 / 2 at hp
        have hL := hfb p.1 (updCube p.2 i (clampI (2 * (p.2 i : ℝ))))
          ⟨i, Or.inr (by
            simp only [updCube, Function.update_self]; apply Subtype.ext
            show (clampI (2 * (p.2 i : ℝ)) : ℝ) = 1; rw [hp]; norm_num [clampI])⟩
        have hR := hgb p.1 (updCube p.2 i (clampI (2 * (p.2 i : ℝ) - 1)))
          ⟨i, Or.inl (by
            simp only [updCube, Function.update_self]; apply Subtype.ext
            show (clampI (2 * (p.2 i : ℝ) - 1) : ℝ) = 0; rw [hp]; norm_num [clampI])⟩
        rw [hL, hR])⟩,
   fun x => by
     change (if (x i : ℝ) ≤ 1 / 2 then _ else _) = (if (x i : ℝ) ≤ 1 / 2 then _ else _)
     by_cases h : (x i : ℝ) ≤ 1 / 2
     · rw [if_pos h, if_pos h]; exact hf0 _
     · rw [if_neg h, if_neg h]; exact hg0 _,
   fun x => by
     change (if (x i : ℝ) ≤ 1 / 2 then _ else _) = (if (x i : ℝ) ≤ 1 / 2 then _ else _)
     by_cases h : (x i : ℝ) ≤ 1 / 2
     · rw [if_pos h, if_pos h]; exact hf1 _
     · rw [if_neg h, if_neg h]; exact hg1 _,
   fun s x ⟨j, hj⟩ => by
     change (if (x i : ℝ) ≤ 1 / 2 then _ else _) = x₀
     by_cases hji : j = i
     · subst hji; rcases hj with h0 | h1
       · have h0r : (x j : ℝ) = 0 := congrArg Subtype.val h0
         rw [if_pos (by linarith)]
         exact hfb s _ ⟨j, Or.inl (by simp [updCube, h0r, clampI])⟩
       · have h1r : (x j : ℝ) = 1 := congrArg Subtype.val h1
         rw [if_neg (by linarith)]
         exact hgb s _ ⟨j, Or.inr (by simp [updCube, h1r, clampI]; norm_num)⟩
     · split_ifs
       · exact hfb s _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩
       · exact hgb s _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩⟩

/-- Helper: reparametrize coordinate `i` of a cube loop by a continuous `φ : I × I → I`
    fixing `{0, 1}` in its second argument. -/
def cubeReparam {n : ℕ} {x₀ : X} (i : Fin n) (f : CubeLoop n X x₀)
    (φ : C(unitInterval × unitInterval, unitInterval))
    (hφ0 : ∀ s, φ (s, 0) = 0 ∨ φ (s, 0) = 1)
    (hφ1 : ∀ s, φ (s, 1) = 0 ∨ φ (s, 1) = 1) :
    CubeRel (⟨⟨fun x => f.1 (updCube x i (φ (0, x i))),
        f.1.continuous.comp ((continuous_updCube i).comp
          (continuous_id.prodMk (φ.continuous.comp (continuous_const.prodMk (continuous_apply i)))))⟩,
        fun x ⟨j, hj⟩ => by
      by_cases hji : j = i
      · subst hji; rcases hj with h0 | h1
        · exact f.2 _ ⟨j, by rw [updCube, Function.update_self, h0]; exact hφ0 0⟩
        · exact f.2 _ ⟨j, by rw [updCube, Function.update_self, h1]; exact hφ1 0⟩
      · exact f.2 _ ⟨j, by rw [updCube, Function.update_of_ne hji]; exact hj⟩⟩)
      (⟨⟨fun x => f.1 (updCube x i (φ (1, x i))),
        f.1.continuous.comp ((continuous_updCube i).comp
          (continuous_id.prodMk (φ.continuous.comp (continuous_const.prodMk (continuous_apply i)))))⟩,
        fun x ⟨j, hj⟩ => by
          by_cases hji : j = i
          · subst hji; rcases hj with h0 | h1
            · exact f.2 _ ⟨j, by rw [updCube, Function.update_self, h0]; exact hφ0 1⟩
            · exact f.2 _ ⟨j, by rw [updCube, Function.update_self, h1]; exact hφ1 1⟩
          · exact f.2 _ ⟨j, by rw [updCube, Function.update_of_ne hji]; exact hj⟩⟩) :=
  ⟨⟨fun p => f.1 (updCube p.2 i (φ (p.1, p.2 i))),
    f.1.continuous.comp ((continuous_updCube i).comp
      (continuous_snd.prodMk (φ.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))))⟩,
   fun _ => rfl, fun _ => rfl, fun s x ⟨j, hj⟩ => by
     by_cases hji : j = i
     · subst hji; rcases hj with h0 | h1
       · exact f.2 _ ⟨j, by simp only [updCube, Function.update_self, h0]; exact hφ0 s⟩
       · exact f.2 _ ⟨j, by simp only [updCube, Function.update_self, h1]; exact hφ1 s⟩
     · exact f.2 _ ⟨j, by rw [updCube, Function.update_of_ne hji]; exact hj⟩⟩

/-- Lift a 1D path homotopy (rel `{0, 1}`) to coordinate `i` of a cube loop. -/
lemma cubeRel_of_path_reparam {n : ℕ} {x₀ : X} (i : Fin n)
    (f g : CubeLoop n X x₀)
    (H : C(unitInterval × unitInterval, unitInterval))
    (hH : ∀ (x : Cube n),
      f.1 (updCube x i (H (0, x i))) = f.1 x)
    (hH1 : ∀ (x : Cube n),
      f.1 (updCube x i (H (1, x i))) = g.1 x)
    (h0 : ∀ s, H (s, 0) = 0 ∨ H (s, 0) = 1)
    (h1 : ∀ s, H (s, 1) = 0 ∨ H (s, 1) = 1) :
    CubeRel f g :=
  ⟨⟨fun p => f.1 (updCube p.2 i (H (p.1, p.2 i))),
    f.1.continuous.comp ((continuous_updCube i).comp
      (continuous_snd.prodMk (H.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))))⟩,
   hH, hH1, fun s x ⟨j, hj⟩ => by
     by_cases hji : j = i
     · subst hji; rcases hj with hx0 | hx1
       · exact f.2 _ ⟨j, by simp only [updCube, Function.update_self, hx0]; exact h0 s⟩
       · exact f.2 _ ⟨j, by simp only [updCube, Function.update_self, hx1]; exact h1 s⟩
     · exact f.2 _ ⟨j, by rw [updCube, Function.update_of_ne hji]; exact hj⟩⟩

/-- Clamp a real to `unitInterval` (duplicate marker removed). -/

lemma cubeRel_one_mulAt {n : ℕ} {x₀ : X} (i : Fin n) (f : CubeLoop n X x₀) :
    CubeRel (cubeMulAt i (cubeConst n X x₀) f) f := by
  let H : C(unitInterval × Cube n, X) :=
    ⟨fun p => f.1 (updCube p.2 i (clampI ((2 * (p.2 i : ℝ) - (1 - (p.1 : ℝ))) / (1 + (p.1 : ℝ))))),
     f.1.continuous.comp ((continuous_updCube i).comp
       (continuous_snd.prodMk (continuous_clampI.comp
         (((continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
           (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).div
           (continuous_const.add (continuous_subtype_val.comp continuous_fst))
           (fun p => by have := p.1.2.1; show (1 : ℝ) + (p.1 : ℝ) ≠ 0; linarith)))))⟩
  refine ⟨H, fun x => ?_, fun x => ?_, fun s x ⟨j, hj⟩ => ?_⟩
  · change f.1 (updCube x i (clampI ((2 * (x i : ℝ) - (1 - (0 : ℝ))) / (1 + (0 : ℝ))))) =
        (if (x i : ℝ) ≤ 1 / 2 then x₀ else f.1 (updCube x i (clampI (2 * (x i : ℝ) - 1))))
    by_cases h : (x i : ℝ) ≤ 1 / 2
    · rw [if_pos h]
      apply f.2 _ ⟨i, Or.inl ?_⟩
      simp only [updCube, Function.update_self]; apply Subtype.ext
      simp only [clampI, Subtype.coe_mk, Set.Icc.coe_zero]
      have : (2 * (x i : ℝ) - (1 - (0 : ℝ))) / (1 + (0 : ℝ)) ≤ 0 := by linarith
      rw [min_eq_right (by linarith), max_eq_left this]
    · rw [if_neg h]
      apply congrArg f.1; funext j; simp only [updCube]
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; apply Subtype.ext
        have hpos : (0 : ℝ) ≤ 2 * (x j : ℝ) - 1 := by linarith
        have hle : 2 * (x j : ℝ) - 1 ≤ 1 := by linarith [(x j).2.2]
        rw [show (2 * (x j : ℝ) - (1 - (0 : ℝ))) / (1 + (0 : ℝ)) = 2 * (x j : ℝ) - 1 by ring,
          clampI_of_mem hpos hle]
      · simp [hj]
  · change f.1 (updCube x i (clampI ((2 * (x i : ℝ) - (1 - (1 : ℝ))) / (1 + (1 : ℝ))))) = f.1 x
    congr 1; funext j; simp only [updCube]
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; apply Subtype.ext
      rw [show (2 * (x j : ℝ) - (1 - (1 : ℝ))) / (1 + (1 : ℝ)) = (x j : ℝ) by ring,
        clampI_of_mem (x j).2.1 (x j).2.2]
    · simp [hj]
  · dsimp only [H]
    by_cases hji : j = i
    · subst hji; rcases hj with h0 | h1
      · refine f.2 _ ⟨j, Or.inl ?_⟩
        simp only [updCube, Function.update_self]; apply Subtype.ext
        simp only [clampI, Subtype.coe_mk, h0, Set.Icc.coe_zero]
        have : (2 * (0 : ℝ) - (1 - (s : ℝ))) / (1 + (s : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [s.2.2]) (by linarith [s.2.1])
        rw [min_eq_right (by linarith), max_eq_left this]
      · refine f.2 _ ⟨j, Or.inr ?_⟩
        simp only [updCube, Function.update_self]; apply Subtype.ext
        simp only [clampI, Subtype.coe_mk, h1, Set.Icc.coe_one]
        have : (2 * (1 : ℝ) - (1 - (s : ℝ))) / (1 + (s : ℝ)) = 1 := by
          field_simp [show (1 + (s : ℝ)) ≠ 0 by linarith [s.2.1]]; ring
        rw [this, min_self, max_eq_right (by norm_num)]
    · exact f.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩

lemma cubeRel_mulAt_one {n : ℕ} {x₀ : X} (i : Fin n) (f : CubeLoop n X x₀) :
    CubeRel (cubeMulAt i f (cubeConst n X x₀)) f := by
  let H : C(unitInterval × Cube n, X) :=
    ⟨fun p => f.1 (updCube p.2 i (clampI (2 * (p.2 i : ℝ) / (1 + (p.1 : ℝ))))),
     f.1.continuous.comp ((continuous_updCube i).comp
       (continuous_snd.prodMk (continuous_clampI.comp
         ((continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).div
           (continuous_const.add (continuous_subtype_val.comp continuous_fst))
           (fun p => by have := p.1.2.1; show (1 : ℝ) + (p.1 : ℝ) ≠ 0; linarith)))))⟩
  refine ⟨H, fun x => ?_, fun x => ?_, fun s x ⟨j, hj⟩ => ?_⟩
  · change f.1 (updCube x i (clampI (2 * (x i : ℝ) / (1 + (0 : ℝ))))) =
        (if (x i : ℝ) ≤ 1 / 2 then f.1 (updCube x i (clampI (2 * (x i : ℝ)))) else x₀)
    by_cases h : (x i : ℝ) ≤ 1 / 2
    · rw [if_pos h]
      congr 1; funext j; simp only [updCube]
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; apply Subtype.ext
        rw [show 2 * (x j : ℝ) / (1 + (0 : ℝ)) = 2 * (x j : ℝ) by ring,
          clampI_of_mem (by linarith [(x j).2.1]) (by linarith)]
      · simp [hj]
    · rw [if_neg h]
      apply f.2 _ ⟨i, Or.inr ?_⟩
      simp only [updCube, Function.update_self]; apply Subtype.ext
      simp only [clampI, Subtype.coe_mk, Set.Icc.coe_one]
      have : 1 ≤ 2 * (x i : ℝ) / (1 + (0 : ℝ)) := by linarith
      rw [min_eq_left this, max_eq_right (by norm_num)]
  · change f.1 (updCube x i (clampI (2 * (x i : ℝ) / (1 + (1 : ℝ))))) = f.1 x
    congr 1; funext j; simp only [updCube]
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; apply Subtype.ext
      rw [show 2 * (x j : ℝ) / (1 + (1 : ℝ)) = (x j : ℝ) by ring,
        clampI_of_mem (x j).2.1 (x j).2.2]
    · simp [hj]
  · dsimp only [H]
    by_cases hji : j = i
    · subst hji; rcases hj with h0 | h1
      · refine f.2 _ ⟨j, Or.inl ?_⟩
        simp only [updCube, Function.update_self]; apply Subtype.ext
        simp only [clampI, Subtype.coe_mk, h0, Set.Icc.coe_zero]
        rw [show 2 * (0 : ℝ) / (1 + (s : ℝ)) = 0 by ring, min_eq_right (by norm_num), max_self]
      · refine f.2 _ ⟨j, Or.inr ?_⟩
        simp only [updCube, Function.update_self]; apply Subtype.ext
        simp only [clampI, Subtype.coe_mk, h1, Set.Icc.coe_one]
        have : 1 ≤ 2 * (1 : ℝ) / (1 + (s : ℝ)) :=
          (one_le_div (by linarith [s.2.1])).mpr (by linarith [s.2.2])
        rw [min_eq_left this, max_eq_right (by norm_num)]
    · exact f.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩

lemma cubeRel_mulAt_inv {n : ℕ} {x₀ : X} (i : Fin n) (f : CubeLoop n X x₀) :
    CubeRel (cubeMulAt i f (cubeInvAt i f)) (cubeConst n X x₀) := by
  let H : C(unitInterval × Cube n, X) :=
    ⟨fun p => f.1 (updCube p.2 i (clampI ((1 - (p.1 : ℝ)) * (1 - abs (2 * (p.2 i : ℝ) - 1))))),
     f.1.continuous.comp ((continuous_updCube i).comp
       (continuous_snd.prodMk (continuous_clampI.comp
         ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           (continuous_const.sub ((continuous_const.mul
             (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
             continuous_const).abs)))))⟩
  refine ⟨H, fun x => ?_, fun x => ?_, fun s x ⟨j, hj⟩ => ?_⟩
  · change f.1 (updCube x i (clampI ((1 - (0 : ℝ)) * (1 - abs (2 * (x i : ℝ) - 1))))) =
        (if (x i : ℝ) ≤ 1 / 2 then f.1 (updCube x i (clampI (2 * (x i : ℝ))))
         else (cubeInvAt i f).1 (updCube x i (clampI (2 * (x i : ℝ) - 1))))
    by_cases h : (x i : ℝ) ≤ 1 / 2
    · rw [if_pos h]
      congr 1; funext j; simp only [updCube]
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; apply Subtype.ext
        have habs : abs (2 * (x j : ℝ) - 1) = 1 - 2 * (x j : ℝ) := by
          rw [abs_of_nonpos (by linarith)]; ring
        rw [habs, show (1 - (0 : ℝ)) * (1 - (1 - 2 * (x j : ℝ))) = 2 * (x j : ℝ) by ring,
          clampI_of_mem (by linarith [(x j).2.1]) (by linarith)]
      · simp [hj]
    · rw [if_neg h]
      apply congrArg f.1; funext j; simp only [updCube]
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; apply Subtype.ext
        have habs : abs (2 * (x j : ℝ) - 1) = 2 * (x j : ℝ) - 1 := abs_of_nonneg (by linarith)
        rw [habs, show (1 - (0 : ℝ)) * (1 - (2 * (x j : ℝ) - 1)) = 2 - 2 * (x j : ℝ) by ring,
          clampI_of_mem (by linarith [(x j).2.2]) (by linarith)]
        symm
        change (unitInterval.symm (clampI (2 * (x j : ℝ) - 1)) : ℝ) = 2 - 2 * (x j : ℝ)
        rw [unitInterval.coe_symm_eq, clampI_of_mem (by linarith) (by linarith [(x j).2.2])]; ring
      · simp [hj]
  · dsimp only [H, cubeConst]
    refine f.2 _ ⟨i, Or.inl ?_⟩
    simp only [updCube, Function.update_self]; apply Subtype.ext
    simp [clampI]
  · dsimp only [H]
    by_cases hji : j = i
    · subst hji; rcases hj with h0 | h1
      · refine f.2 _ ⟨j, Or.inl ?_⟩
        simp only [updCube, Function.update_self]; apply Subtype.ext
        simp [clampI, h0]
      · refine f.2 _ ⟨j, Or.inl ?_⟩
        simp only [updCube, Function.update_self]; apply Subtype.ext
        simp only [clampI, Subtype.coe_mk, h1, Set.Icc.coe_one]
        norm_num
    · exact f.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩

lemma cubeRel_inv_mulAt {n : ℕ} {x₀ : X} (i : Fin n) (f : CubeLoop n X x₀) :
    CubeRel (cubeMulAt i (cubeInvAt i f) f) (cubeConst n X x₀) := by
  have heq : cubeMulAt i (cubeInvAt i f) f =
      cubeMulAt i (cubeInvAt i f) (cubeInvAt i (cubeInvAt i f)) := by
    apply Subtype.ext; ext x
    by_cases h : (x i : ℝ) ≤ 1 / 2
    · change (if (x i : ℝ) ≤ 1 / 2 then _ else _) = (if (x i : ℝ) ≤ 1 / 2 then _ else _)
      rw [if_pos h, if_pos h]
    · change (if (x i : ℝ) ≤ 1 / 2 then _ else _) = (if (x i : ℝ) ≤ 1 / 2 then _ else _)
      rw [if_neg h, if_neg h]
      apply congrArg (fun g : CubeLoop n X x₀ => g.1 (updCube x i (clampI (2 * (x i : ℝ) - 1))))
      apply Subtype.ext; apply ContinuousMap.ext; intro y; dsimp only [cubeInvAt, updCube]
      apply congrArg f.1; funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  rw [heq]
  exact cubeRel_mulAt_inv i (cubeInvAt i f)

lemma cubeRel_mulAt_assoc {n : ℕ} {x₀ : X} (i : Fin n) (f g h : CubeLoop n X x₀) :
    CubeRel (cubeMulAt i (cubeMulAt i f g) h) (cubeMulAt i f (cubeMulAt i g h)) := by
  let a (s : ℝ) : ℝ := (1 + s) / 4
  let b (s : ℝ) : ℝ := (2 + s) / 4
  let H : C(unitInterval × Cube n, X) :=
    ⟨fun p =>
      let s : ℝ := p.1
      let t : ℝ := p.2 i
      if t ≤ (1 + s) / 4 then
        f.1 (updCube p.2 i (clampI (t / ((1 + s) / 4))))
      else if t ≤ (2 + s) / 4 then
        g.1 (updCube p.2 i (clampI ((t - (1 + s) / 4) / (1 / 4))))
      else
        h.1 (updCube p.2 i (clampI ((t - (2 + s) / 4) / ((2 - s) / 4)))),
     by
      have h1 : Continuous (fun p : unitInterval × Cube n =>
          f.1 (updCube p.2 i (clampI ((p.2 i : ℝ) / ((1 + (p.1 : ℝ)) / 4))))) :=
        f.1.continuous.comp ((continuous_updCube i).comp
          (continuous_snd.prodMk (continuous_clampI.comp
            ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).div
              ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4)
            (fun p => by have := p.1.2.1; show ((1 : ℝ) + (p.1 : ℝ)) / 4 ≠ 0; linarith)))))
      have h2 : Continuous (fun p : unitInterval × Cube n =>
          g.1 (updCube p.2 i (clampI (((p.2 i : ℝ) - (1 + (p.1 : ℝ)) / 4) / (1 / 4))))) :=
        g.1.continuous.comp ((continuous_updCube i).comp
          (continuous_snd.prodMk (continuous_clampI.comp
            (((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
              ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4)).div_const
              (1 / 4)))))
      have h3 : Continuous (fun p : unitInterval × Cube n =>
          h.1 (updCube p.2 i (clampI (((p.2 i : ℝ) - (2 + (p.1 : ℝ)) / 4) / ((2 - (p.1 : ℝ)) / 4))))) :=
        h.1.continuous.comp ((continuous_updCube i).comp
          (continuous_snd.prodMk (continuous_clampI.comp
            (((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
              (((continuous_const : Continuous (fun _ : unitInterval × Cube n => (2 : ℝ))).add
                (continuous_subtype_val.comp continuous_fst)).div_const 4)).div
              (((continuous_const : Continuous (fun _ : unitInterval × Cube n => (2 : ℝ))).sub
                (continuous_subtype_val.comp continuous_fst)).div_const 4)
              (fun p => by have := p.1.2.2; show ((2 : ℝ) - (p.1 : ℝ)) / 4 ≠ 0; linarith)))))
      have h23 : Continuous (fun p : unitInterval × Cube n =>
          if (p.2 i : ℝ) ≤ (2 + (p.1 : ℝ)) / 4 then
            g.1 (updCube p.2 i (clampI (((p.2 i : ℝ) - (1 + (p.1 : ℝ)) / 4) / (1 / 4))))
          else
            h.1 (updCube p.2 i (clampI (((p.2 i : ℝ) - (2 + (p.1 : ℝ)) / 4) / ((2 - (p.1 : ℝ)) / 4))))) :=
        Continuous.if_le h2 h3
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
          (((continuous_const : Continuous (fun _ : unitInterval × Cube n => (2 : ℝ))).add
            (continuous_subtype_val.comp continuous_fst)).div_const 4)
          (fun p hp => by
            change (p.2 i : ℝ) = (2 + (p.1 : ℝ)) / 4 at hp
            have hL : g.1 (updCube p.2 i (clampI (((p.2 i : ℝ) - (1 + (p.1 : ℝ)) / 4) / (1 / 4)))) = x₀ :=
              g.2 _ ⟨i, Or.inr (by
                show updCube p.2 i (clampI (((p.2 i : ℝ) - (1 + (p.1 : ℝ)) / 4) / (1 / 4))) i = 1
                rw [updCube, Function.update_self]; apply Subtype.ext
                show (clampI (((p.2 i : ℝ) - (1 + (p.1 : ℝ)) / 4) / (1 / 4)) : ℝ) = 1
                rw [hp, show ((2 + (p.1 : ℝ)) / 4 - (1 + (p.1 : ℝ)) / 4) / (1 / 4) = 1 by ring]
                exact clampI_of_mem (by norm_num) (by norm_num))⟩
            have hR : h.1 (updCube p.2 i (clampI (((p.2 i : ℝ) - (2 + (p.1 : ℝ)) / 4) / ((2 - (p.1 : ℝ)) / 4)))) = x₀ :=
              h.2 _ ⟨i, Or.inl (by
                show updCube p.2 i (clampI (((p.2 i : ℝ) - (2 + (p.1 : ℝ)) / 4) / ((2 - (p.1 : ℝ)) / 4))) i = 0
                rw [updCube, Function.update_self]; apply Subtype.ext
                show (clampI (((p.2 i : ℝ) - (2 + (p.1 : ℝ)) / 4) / ((2 - (p.1 : ℝ)) / 4)) : ℝ) = 0
                rw [hp, sub_self, zero_div]
                exact clampI_of_mem (by norm_num) (by norm_num))⟩
            rw [hL, hR])
      exact Continuous.if_le h1 h23
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4)
        (fun p hp => by
          change (p.2 i : ℝ) = (1 + (p.1 : ℝ)) / 4 at hp
          have hle : (p.2 i : ℝ) ≤ (2 + (p.1 : ℝ)) / 4 := by linarith
          rw [if_pos hle]
          have hL : f.1 (updCube p.2 i (clampI ((p.2 i : ℝ) / ((1 + (p.1 : ℝ)) / 4)))) = x₀ :=
            f.2 _ ⟨i, Or.inr (by
              show updCube p.2 i (clampI ((p.2 i : ℝ) / ((1 + (p.1 : ℝ)) / 4))) i = 1
              rw [updCube, Function.update_self]; apply Subtype.ext
              show (clampI ((p.2 i : ℝ) / ((1 + (p.1 : ℝ)) / 4)) : ℝ) = 1
              rw [hp, div_self (by have := p.1.2.1; linarith)]
              exact clampI_of_mem (by norm_num) (by norm_num))⟩
          have hR : g.1 (updCube p.2 i (clampI (((p.2 i : ℝ) - (1 + (p.1 : ℝ)) / 4) / (1 / 4)))) = x₀ :=
            g.2 _ ⟨i, Or.inl (by
              show updCube p.2 i (clampI (((p.2 i : ℝ) - (1 + (p.1 : ℝ)) / 4) / (1 / 4))) i = 0
              rw [updCube, Function.update_self]; apply Subtype.ext
              show (clampI (((p.2 i : ℝ) - (1 + (p.1 : ℝ)) / 4) / (1 / 4)) : ℝ) = 0
              rw [hp, sub_self, zero_div]
              exact clampI_of_mem (by norm_num) (by norm_num))⟩
          rw [hL, hR])⟩
  refine ⟨H, fun x => ?_, fun x => ?_, fun s x ⟨j, hj⟩ => ?_⟩
  · simp only [H, cubeMulAt, ContinuousMap.coe_mk, Set.Icc.coe_zero]
    by_cases h14 : (x i : ℝ) ≤ 1 / 4
    · have h12 : (x i : ℝ) ≤ 1 / 2 := by linarith
      rw [if_pos (by linarith), if_pos h12,
          if_pos (by rw [updCube, Function.update_self, clampI_of_mem (by linarith [(x i).2.1]) (by linarith)]; linarith)]
      apply congrArg f.1; funext j; simp only [updCube]
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; apply Subtype.ext
        rw [clampI_of_mem (by linarith [(x j).2.1]) (by linarith)]
        have hc1 : (clampI (2 * (x j : ℝ)) : ℝ) = 2 * (x j : ℝ) :=
          clampI_of_mem (by linarith [(x j).2.1]) (by linarith)
        rw [hc1, clampI_of_mem (by linarith [(x j).2.1]) (by linarith)]; ring
      · simp [hj]
    · by_cases h12 : (x i : ℝ) ≤ 1 / 2
      · rw [if_neg (by linarith), if_pos (by linarith), if_pos h12,
            if_neg (by rw [updCube, Function.update_self, clampI_of_mem (by linarith [(x i).2.1]) (by linarith)]; linarith)]
        apply congrArg g.1; funext j; simp only [updCube]
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; apply Subtype.ext
          have hc1 : (clampI (2 * (x j : ℝ)) : ℝ) = 2 * (x j : ℝ) :=
            clampI_of_mem (by linarith [(x j).2.1]) (by linarith)
          rw [clampI_of_mem (by linarith) (by linarith), hc1, clampI_of_mem (by linarith) (by linarith)]; ring
        · simp [hj]
      · rw [if_neg (by linarith), if_neg (by linarith), if_neg h12]
        apply congrArg h.1; funext j; simp only [updCube]
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; apply Subtype.ext
          rw [clampI_of_mem (by linarith) (by linarith [(x j).2.2]),
              clampI_of_mem (by linarith) (by linarith [(x j).2.2])]; ring
        · simp [hj]
  · simp only [H, cubeMulAt, ContinuousMap.coe_mk, Set.Icc.coe_one]
    by_cases h12 : (x i : ℝ) ≤ 1 / 2
    · rw [if_pos (by linarith), if_pos h12]
      apply congrArg f.1; funext j; simp only [updCube]
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; apply Subtype.ext
        rw [clampI_of_mem (by linarith [(x j).2.1]) (by linarith),
            clampI_of_mem (by linarith [(x j).2.1]) (by linarith)]; ring
      · simp [hj]
    · by_cases h34 : (x i : ℝ) ≤ 3 / 4
      · rw [if_neg (by linarith), if_pos (by linarith), if_neg h12,
            if_pos (by rw [updCube, Function.update_self, clampI_of_mem (by linarith) (by linarith [(x i).2.2])]; linarith)]
        apply congrArg g.1; funext j; simp only [updCube]
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; apply Subtype.ext
          have hc1 : (clampI (2 * (x j : ℝ) - 1) : ℝ) = 2 * (x j : ℝ) - 1 :=
            clampI_of_mem (by linarith) (by linarith [(x j).2.2])
          rw [clampI_of_mem (by linarith) (by linarith), hc1, clampI_of_mem (by linarith) (by linarith)]; ring
        · simp [hj]
      · rw [if_neg (by linarith), if_neg (by linarith), if_neg h12,
            if_neg (by rw [updCube, Function.update_self, clampI_of_mem (by linarith) (by linarith [(x i).2.2])]; linarith)]
        apply congrArg h.1; funext j; simp only [updCube]
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; apply Subtype.ext
          have hc1 : (clampI (2 * (x j : ℝ) - 1) : ℝ) = 2 * (x j : ℝ) - 1 :=
            clampI_of_mem (by linarith) (by linarith [(x j).2.2])
          rw [clampI_of_mem (by linarith) (by linarith [(x j).2.2]), hc1,
              clampI_of_mem (by linarith) (by linarith [(x j).2.2])]; ring
        · simp [hj]
  · change (if (x i : ℝ) ≤ (1 + (s : ℝ)) / 4 then f.1 (updCube x i (clampI ((x i : ℝ) / ((1 + (s : ℝ)) / 4))))
        else if (x i : ℝ) ≤ (2 + (s : ℝ)) / 4 then g.1 (updCube x i (clampI (((x i : ℝ) - (1 + (s : ℝ)) / 4) / (1 / 4))))
        else h.1 (updCube x i (clampI (((x i : ℝ) - (2 + (s : ℝ)) / 4) / ((2 - (s : ℝ)) / 4))))) = x₀
    by_cases hji : j = i
    · subst hji; rcases hj with h0 | h1
      · have h0r : (x j : ℝ) = 0 := congrArg Subtype.val h0
        rw [if_pos (by rw [h0r]; linarith [s.2.1])]
        refine f.2 _ ⟨j, Or.inl ?_⟩
        simp only [updCube, Function.update_self]; apply Subtype.ext
        simp [clampI, h0r]
      · have h1r : (x j : ℝ) = 1 := congrArg Subtype.val h1
        rw [if_neg (by rw [h1r]; linarith [s.2.2]), if_neg (by rw [h1r]; linarith [s.2.2])]
        refine h.2 _ ⟨j, Or.inr ?_⟩
        simp only [updCube, Function.update_self]; apply Subtype.ext
        rw [h1r]
        have : (1 - (2 + (s : ℝ)) / 4) / ((2 - (s : ℝ)) / 4) = 1 := by
          field_simp [show (2 - (s : ℝ)) ≠ 0 by linarith [s.2.2]]; ring
        rw [this, clampI_of_mem (by norm_num) (by norm_num)]; rfl
    · by_cases h1 : (x i : ℝ) ≤ (1 + (s : ℝ)) / 4
      · rw [if_pos h1]; exact f.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩
      · rw [if_neg h1]; by_cases h2 : (x i : ℝ) ≤ (2 + (s : ℝ)) / 4
        · rw [if_pos h2]; exact g.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩
        · rw [if_neg h2]; exact h.2 _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩

/-- Eckmann–Hilton interchange law for two distinct coordinates `i ≠ j`. -/
lemma cubeRel_interchange {n : ℕ} {x₀ : X} {i j : Fin n} (hij : i ≠ j)
    (f g h k : CubeLoop n X x₀) :
    CubeRel (cubeMulAt i (cubeMulAt j f g) (cubeMulAt j h k))
            (cubeMulAt j (cubeMulAt i f h) (cubeMulAt i g k)) := by
  have heq : cubeMulAt i (cubeMulAt j f g) (cubeMulAt j h k) =
      cubeMulAt j (cubeMulAt i f h) (cubeMulAt i g k) := by
    apply Subtype.ext; ext x
    dsimp only [cubeMulAt]
    by_cases hi : (x i : ℝ) ≤ 1 / 2 <;> by_cases hj : (x j : ℝ) ≤ 1 / 2
    · simp only [cubeMulAt, ContinuousMap.coe_mk, updCube, Function.update_of_ne hij, Function.update_of_ne hij.symm, hi, hj, ↓reduceIte]
      exact congrArg f.1 (Function.update_comm hij _ _ x)
    · simp only [cubeMulAt, ContinuousMap.coe_mk, updCube, Function.update_of_ne hij, Function.update_of_ne hij.symm, hi, hj, ↓reduceIte]
      exact congrArg g.1 (Function.update_comm hij _ _ x)
    · simp only [cubeMulAt, ContinuousMap.coe_mk, updCube, Function.update_of_ne hij, Function.update_of_ne hij.symm, hi, hj, ↓reduceIte]
      exact congrArg h.1 (Function.update_comm hij _ _ x)
    · simp only [cubeMulAt, ContinuousMap.coe_mk, updCube, Function.update_of_ne hij, Function.update_of_ne hij.symm, hi, hj, ↓reduceIte]
      exact congrArg k.1 (Function.update_comm hij _ _ x)
  rw [heq]; exact (cubeSetoid n X x₀).refl _

/-- Eckmann–Hilton: for `n ≥ 2`, `cubeMulAt 0` equals `cubeMulAt 1` and is commutative! -/
lemma cubeRel_mulAt_eq_of_ne {n : ℕ} {x₀ : X} {i j : Fin n} (hij : i ≠ j)
    (f g : CubeLoop n X x₀) :
    CubeRel (cubeMulAt i f g) (cubeMulAt j f g) := by
  let c := cubeConst n X x₀
  have h1 := cubeRel_mulAt i ((cubeSetoid n X x₀).symm (cubeRel_mulAt_one j f))
    ((cubeSetoid n X x₀).symm (cubeRel_one_mulAt j g))
  have h2 := cubeRel_interchange hij f c c g
  have h3 := cubeRel_mulAt j (cubeRel_mulAt_one i f) (cubeRel_one_mulAt i g)
  exact (cubeSetoid n X x₀).trans h1 ((cubeSetoid n X x₀).trans h2 h3)

lemma cubeRel_mulAt_comm {n : ℕ} {x₀ : X} {i j : Fin n} (hij : i ≠ j)
    (f g : CubeLoop n X x₀) :
    CubeRel (cubeMulAt i f g) (cubeMulAt i g f) := by
  let c := cubeConst n X x₀
  have h1 := cubeRel_mulAt i ((cubeSetoid n X x₀).symm (cubeRel_one_mulAt j f))
    ((cubeSetoid n X x₀).symm (cubeRel_mulAt_one j g))
  have h2 := cubeRel_interchange hij c f g c
  have h3 := cubeRel_mulAt j (cubeRel_one_mulAt i g) (cubeRel_mulAt_one i f)
  have h4 := (cubeSetoid n X x₀).symm (cubeRel_mulAt_eq_of_ne hij g f)
  exact (cubeSetoid n X x₀).trans h1 ((cubeSetoid n X x₀).trans h2 ((cubeSetoid n X x₀).trans h3 h4))

/-- `AddCommGroup` instance on `PiN n X x₀` for `n ≥ 2` (using coordinate `0`). -/
noncomputable def piNAddCommGroup (n : ℕ) (hn : 2 ≤ n) (X : Type) [TopologicalSpace X] (x₀ : X) :
    AddCommGroup (PiN n X x₀) :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let addFn : PiN n X x₀ → PiN n X x₀ → PiN n X x₀ :=
    Quotient.lift₂ (fun f g => piMk (cubeMulAt i0 f g))
      (fun _ _ _ _ hf hg => Quotient.sound (cubeRel_mulAt i0 hf hg))
  let zeroEl : PiN n X x₀ := piMk (cubeConst n X x₀)
  let negFn : PiN n X x₀ → PiN n X x₀ :=
    Quotient.lift (fun f => piMk (cubeInvAt i0 f))
      (fun _ _ ⟨H, h0, h1, hb⟩ => Quotient.sound
        ⟨⟨fun p => H (p.1, updCube p.2 i0 (unitInterval.symm (p.2 i0))),
          H.continuous.comp (continuous_fst.prodMk ((continuous_updCube i0).comp
            (continuous_snd.prodMk (unitInterval.continuous_symm.comp
              ((continuous_apply i0).comp continuous_snd)))))⟩,
         fun x => h0 _, fun x => h1 _,
         fun s x ⟨j, hj⟩ => by
           by_cases hji : j = i0
           · subst hji; rcases hj with hx0 | hx1
             · exact hb s _ ⟨i0, Or.inr (by simp [updCube, hx0])⟩
             · exact hb s _ ⟨i0, Or.inl (by simp [updCube, hx1])⟩
           · exact hb s _ ⟨j, by simpa [updCube, Function.update_of_ne hji] using hj⟩⟩)
  { add := addFn
    zero := zeroEl
    neg := negFn
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
      Quotient.sound (cubeRel_mulAt_assoc i0 f g h)
    zero_add := fun a => Quotient.inductionOn a fun f => Quotient.sound (cubeRel_one_mulAt i0 f)
    add_zero := fun a => Quotient.inductionOn a fun f => Quotient.sound (cubeRel_mulAt_one i0 f)
    neg_add_cancel := fun a => Quotient.inductionOn a fun f => Quotient.sound (cubeRel_inv_mulAt i0 f)
    add_comm := fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound (cubeRel_mulAt_comm h01 f g)
    nsmul := @nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := @zsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩ ⟨negFn⟩ (@nsmulRec _ ⟨zeroEl⟩ ⟨addFn⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

end HomotopyGroups

/-! ### Section 3b: `ofSupport`, disjoint-cube additivity, and box-boundary extension -/

section DisjointCubes

variable {X : Type} [TopologicalSpace X]

/-- Map a cube `[0, 1]ⁿ` homeomorphically onto `[-R, R]ⁿ`. -/
noncomputable def cubeToBox (n : ℕ) (R : ℝ) (x : Cube n) : Fin n → ℝ :=
  fun i => R * (2 * (x i : ℝ) - 1)

lemma continuous_cubeToBox (n : ℕ) (R : ℝ) : Continuous (cubeToBox n R) :=
  continuous_pi fun i => continuous_const.mul
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)

/-- Restrict a continuous map `ℝⁿ → X` vanishing outside `(-R, R)ⁿ` to a `CubeLoop n X x₀`. -/
noncomputable def ofSupport {n : ℕ} {x₀ : X} (R : ℝ) (hR : 0 < R)
    (f : C(Fin n → ℝ, X)) (hf : ∀ y, (∃ i : Fin n, R ≤ |y i|) → f y = x₀) :
    CubeLoop n X x₀ :=
  ⟨⟨fun x => f (cubeToBox n R x), f.continuous.comp (continuous_cubeToBox n R)⟩,
   fun x ⟨i, hi⟩ => hf _ ⟨i, by
     dsimp only [cubeToBox]
     rcases hi with h0 | h1
     · rw [h0, Set.Icc.coe_zero]; norm_num; exact (abs_of_pos hR).symm.le
     · rw [h1, Set.Icc.coe_one]; norm_num; exact (abs_of_pos hR).symm.le⟩⟩

lemma ofSupport_rel_of_homotopy {n : ℕ} {x₀ : X} (R : ℝ) (hR : 0 < R)
    (f g : C(Fin n → ℝ, X))
    (hf : ∀ y, (∃ i : Fin n, R ≤ |y i|) → f y = x₀)
    (hg : ∀ y, (∃ i : Fin n, R ≤ |y i|) → g y = x₀)
    (H : C(unitInterval × (Fin n → ℝ), X))
    (h0 : ∀ y, H (0, y) = f y)
    (h1 : ∀ y, H (1, y) = g y)
    (hb : ∀ s y, (∃ i : Fin n, R ≤ |y i|) → H (s, y) = x₀) :
    CubeRel (ofSupport R hR f hf) (ofSupport R hR g hg) :=
  ⟨⟨fun p => H (p.1, cubeToBox n R p.2),
    H.continuous.comp (continuous_fst.prodMk ((continuous_cubeToBox n R).comp continuous_snd))⟩,
   fun x => h0 _, fun x => h1 _,
   fun s x ⟨i, hi⟩ => hb s _ ⟨i, by
     dsimp only [cubeToBox]
     rcases hi with h0' | h1'
     · rw [h0', Set.Icc.coe_zero]; norm_num; exact (abs_of_pos hR).symm.le
     · rw [h1', Set.Icc.coe_one]; norm_num; exact (abs_of_pos hR).symm.le⟩⟩

lemma ofSupport_mono_radius {n : ℕ} {x₀ : X} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hle : R₁ ≤ R₂)
    (f : C(Fin n → ℝ, X)) (hf : ∀ y, (∃ i : Fin n, R₁ ≤ |y i|) → f y = x₀) :
    CubeRel (ofSupport R₁ hR₁ f hf)
            (ofSupport R₂ (lt_of_lt_of_le hR₁ hle) f
              (fun y ⟨i, hi⟩ => hf y ⟨i, le_trans hle hi⟩)) := by
  refine ⟨⟨fun p => f (cubeToBox n ((1 - (p.1 : ℝ)) * R₁ + (p.1 : ℝ) * R₂) p.2),
    f.continuous.comp (continuous_pi fun i =>
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
        ((continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
          continuous_const))⟩,
    fun x => by
      dsimp only [ofSupport, ContinuousMap.coe_mk]
      congr 1; funext i; dsimp only [cubeToBox, Set.Icc.coe_zero]; ring,
    fun x => by
      dsimp only [ofSupport, ContinuousMap.coe_mk]
      congr 1; funext i; dsimp only [cubeToBox, Set.Icc.coe_one]; ring,
    fun s x ⟨i, hi⟩ => hf _ ⟨i, by
      dsimp only [cubeToBox]
      have hrad : R₁ ≤ (1 - (s : ℝ)) * R₁ + (s : ℝ) * R₂ := by nlinarith [s.2.1, s.2.2]
      have hpos : 0 ≤ (1 - (s : ℝ)) * R₁ + (s : ℝ) * R₂ := by linarith
      rcases hi with h0' | h1'
      · rw [h0', Set.Icc.coe_zero]
        have : ((1 - (s : ℝ)) * R₁ + (s : ℝ) * R₂) * (2 * 0 - 1) = -((1 - (s : ℝ)) * R₁ + (s : ℝ) * R₂) := by ring
        rw [this, abs_neg, abs_of_nonneg hpos]; exact hrad
      · rw [h1', Set.Icc.coe_one]
        have : ((1 - (s : ℝ)) * R₁ + (s : ℝ) * R₂) * (2 * 1 - 1) = (1 - (s : ℝ)) * R₁ + (s : ℝ) * R₂ := by ring
        rw [this, abs_of_nonneg hpos]; exact hrad⟩⟩

/-- Sup-norm distance between two points in `ℝⁿ` (`n ≥ 1`). -/
def supDist {n : ℕ} [NeZero n] (y c : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ (fun i => |y i - c i|)

lemma supDist_le_iff {n : ℕ} [NeZero n] (y c : Fin n → ℝ) (r : ℝ) :
    supDist y c ≤ r ↔ ∀ i : Fin n, |y i - c i| ≤ r := by
  unfold supDist
  constructor
  · intro h i
    exact le_trans (Finset.le_sup' (fun k : Fin n => |y k - c k|) (Finset.mem_univ i)) h
  · intro h
    exact Finset.sup'_le _ _ fun i _ => h i

lemma continuous_supDist {n : ℕ} [NeZero n] :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => supDist p.1 p.2) :=
  Continuous.finset_sup'_apply ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩ fun i _ =>
    (((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)).abs

/-- Place `m` cube loops `g j` inside closed sup-norm cubes of half-width `r` centered at `c j`. -/
noncomputable def placeCubesFun {n : ℕ} [NeZero n] {x₀ : X} (r : ℝ) :
    ∀ {m : ℕ}, (Fin m → Fin n → ℝ) → (Fin m → CubeLoop n X x₀) → (Fin n → ℝ) → X
  | 0, _, _, _ => x₀
  | _ + 1, c, g, y =>
    if supDist y (c 0) ≤ r then
      (g 0).1 (fun i => clampI ((y i - c 0 i + r) / (2 * r)))
    else
      placeCubesFun r (fun j => c j.succ) (fun j => g j.succ) y

lemma placeCubesFun_eq_base_of_outside {n : ℕ} [NeZero n] {x₀ : X} (r : ℝ) :
    ∀ {m : ℕ} (c : Fin m → Fin n → ℝ) (g : Fin m → CubeLoop n X x₀) (y : Fin n → ℝ),
      (∀ j : Fin m, r ≤ supDist y (c j)) → placeCubesFun r c g y = x₀
  | 0, _, _, _, _ => rfl
  | _ + 1, c, g, y, hy => by
    dsimp only [placeCubesFun]
    split_ifs with hle
    · have heq : supDist y (c 0) = r := le_antisymm hle (hy 0)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
        (fun i => |y i - c 0 i|)
      have hab : |y i - c 0 i| = r := by rw [← hi]; exact heq
      have hr : 0 ≤ r := le_trans (abs_nonneg _) hab.le
      by_cases hr0 : r = 0
      · subst hr0
        exact (g 0).2 _ ⟨i, Or.inl (by simp [clampI])⟩
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        rcases eq_or_eq_neg_of_abs_eq hab with hp | hn
        · refine (g 0).2 _ ⟨i, Or.inr ?_⟩
          apply Subtype.ext; dsimp only [Set.Icc.coe_one]
          rw [show (y i - c 0 i + r) / (2 * r) = 1 by rw [hp]; field_simp; ring]
          exact clampI_of_mem (by norm_num) (by norm_num)
        · refine (g 0).2 _ ⟨i, Or.inl ?_⟩
          apply Subtype.ext; dsimp only [Set.Icc.coe_zero]
          rw [show (y i - c 0 i + r) / (2 * r) = 0 by rw [hn]; ring]
          exact clampI_of_mem (by norm_num) (by norm_num)
    · exact placeCubesFun_eq_base_of_outside r (fun j => c j.succ) (fun j => g j.succ) y
        (fun j => hy j.succ)

lemma placeCubesFun_eq_of_mem {n : ℕ} [NeZero n] {x₀ : X} (r : ℝ) :
    ∀ {m : ℕ} (c : Fin m → Fin n → ℝ) (g : Fin m → CubeLoop n X x₀)
      (hdisj : ∀ j k : Fin m, j ≠ k → 2 * r ≤ supDist (c j) (c k))
      (j : Fin m) (y : Fin n → ℝ) (hy : supDist y (c j) ≤ r),
      placeCubesFun r c g y = (g j).1 (fun i => clampI ((y i - c j i + r) / (2 * r)))
  | 0, _, _, _, j, _, _ => Fin.elim0 j
  | _ + 1, c, g, hdisj, j, y, hy => by
    dsimp only [placeCubesFun]
    revert hy
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hy; rw [if_pos hy]
    · intro hy
      by_cases h0 : supDist y (c 0) ≤ r
      · rw [if_pos h0]
        have hbd0 : r ≤ supDist y (c 0) := by
          have hge := hdisj 0 k.succ (Fin.succ_ne_zero k).symm
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
            (fun i => |c 0 i - c k.succ i|)
          have h2 : |y i - c k.succ i| ≤ r := (supDist_le_iff _ _ _).mp hy i
          have htri : |c 0 i - c k.succ i| ≤ |y i - c 0 i| + |y i - c k.succ i| := by
            have := abs_sub (c 0 i - y i) (c k.succ i - y i)
            rw [show (c 0 i - y i) - (c k.succ i - y i) = c 0 i - c k.succ i by ring,
                abs_sub_comm (c 0 i) (y i), abs_sub_comm (c k.succ i) (y i)] at this
            exact this
          have h1 : r ≤ |y i - c 0 i| := by unfold supDist at hge; rw [hi] at hge; linarith
          exact le_trans h1 (Finset.le_sup' (fun l => |y l - c 0 l|) (Finset.mem_univ i))
        have hbdk : r ≤ supDist y (c k.succ) := by
          have hge := hdisj 0 k.succ (Fin.succ_ne_zero k).symm
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
            (fun i => |c 0 i - c k.succ i|)
          have h1 : |y i - c 0 i| ≤ r := (supDist_le_iff _ _ _).mp h0 i
          have htri : |c 0 i - c k.succ i| ≤ |y i - c 0 i| + |y i - c k.succ i| := by
            have := abs_sub (c 0 i - y i) (c k.succ i - y i)
            rw [show (c 0 i - y i) - (c k.succ i - y i) = c 0 i - c k.succ i by ring,
                abs_sub_comm (c 0 i) (y i), abs_sub_comm (c k.succ i) (y i)] at this
            exact this
          have h2 : r ≤ |y i - c k.succ i| := by unfold supDist at hge; rw [hi] at hge; linarith
          exact le_trans h2 (Finset.le_sup' (fun l => |y l - c k.succ l|) (Finset.mem_univ i))
        have hL : (g 0).1 (fun i => clampI ((y i - c 0 i + r) / (2 * r))) = x₀ := by
          have := placeCubesFun_eq_base_of_outside r (fun _ : Fin 1 => c 0) (fun _ => g 0) y
            (fun _ => hbd0)
          dsimp only [placeCubesFun] at this; rwa [if_pos h0] at this
        have hR : (g k.succ).1 (fun i => clampI ((y i - c k.succ i + r) / (2 * r))) = x₀ := by
          have := placeCubesFun_eq_base_of_outside r (fun _ : Fin 1 => c k.succ) (fun _ => g k.succ) y
            (fun _ => hbdk)
          dsimp only [placeCubesFun] at this; rwa [if_pos hy] at this
        rw [hL, hR]
      · rw [if_neg h0]
        exact placeCubesFun_eq_of_mem r (fun j => c j.succ) (fun j => g j.succ)
          (fun a b hab => hdisj a.succ b.succ (Fin.succ_inj.not.mpr hab)) k y hy

lemma continuous_placeCubesFun_family {α : Type} [TopologicalSpace α]
    {n : ℕ} [NeZero n] {x₀ : X} (r : ℝ) :
    ∀ {m : ℕ} (C : Fin m → C(α, Fin n → ℝ)) (g : Fin m → CubeLoop n X x₀)
      (hdisj : ∀ a : α, ∀ j k : Fin m, j ≠ k → 2 * r ≤ supDist (C j a) (C k a)),
      Continuous (fun p : α × (Fin n → ℝ) => placeCubesFun r (fun j => C j p.1) g p.2)
  | 0, _, _, _ => continuous_const
  | _ + 1, C, g, hdisj => by
    have hhead : Continuous (fun p : α × (Fin n → ℝ) =>
        (g 0).1 (fun i => clampI ((p.2 i - C 0 p.1 i + r) / (2 * r)))) :=
      (g 0).1.continuous.comp (continuous_pi fun i => continuous_clampI.comp
        ((((continuous_apply i).comp continuous_snd).sub
          ((continuous_apply i).comp ((C 0).continuous.comp continuous_fst)) |>.add continuous_const).div_const
          (2 * r)))
    have htail := continuous_placeCubesFun_family r (fun j => C j.succ) (fun j => g j.succ)
      (fun a j k hjk => hdisj a j.succ k.succ (by simpa using hjk))
    refine Continuous.if_le hhead htail
      (continuous_supDist.comp (continuous_snd.prodMk ((C 0).continuous.comp continuous_fst)))
      continuous_const (fun p hp => ?_)
    have hbd : supDist p.2 (C 0 p.1) = r := hp
    have hL : (g 0).1 (fun i => clampI ((p.2 i - C 0 p.1 i + r) / (2 * r))) = x₀ := by
      have := placeCubesFun_eq_base_of_outside r (fun _ : Fin 1 => C 0 p.1) (fun _ => g 0) p.2
        (fun _ => hbd.ge)
      dsimp only [placeCubesFun] at this
      rwa [if_pos hbd.le] at this
    have hR : placeCubesFun r (fun j => C j.succ p.1) (fun j => g j.succ) p.2 = x₀ := by
      refine placeCubesFun_eq_base_of_outside r _ _ _ fun k => ?_
      have hge := hdisj p.1 0 k.succ (Fin.succ_ne_zero k).symm
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
        (fun i => |C 0 p.1 i - C k.succ p.1 i|)
      have h1 : |p.2 i - C 0 p.1 i| ≤ r := (supDist_le_iff _ _ _).mp hbd.le i
      have htri : |C 0 p.1 i - C k.succ p.1 i| ≤ |p.2 i - C 0 p.1 i| + |p.2 i - C k.succ p.1 i| := by
        have := abs_sub (C 0 p.1 i - p.2 i) (C k.succ p.1 i - p.2 i)
        rw [show (C 0 p.1 i - p.2 i) - (C k.succ p.1 i - p.2 i) = C 0 p.1 i - C k.succ p.1 i by ring,
            abs_sub_comm (C 0 p.1 i) (p.2 i), abs_sub_comm (C k.succ p.1 i) (p.2 i)] at this
        exact this
      have h2 : r ≤ |p.2 i - C k.succ p.1 i| := by unfold supDist at hge; linarith
      exact le_trans h2 (Finset.le_sup' (fun j => |p.2 j - C k.succ p.1 j|) (Finset.mem_univ i))
    rw [hL, hR]

lemma continuous_placeCubesFun {n : ℕ} [NeZero n] {x₀ : X} (r : ℝ)
    {m : ℕ} (c : Fin m → Fin n → ℝ) (g : Fin m → CubeLoop n X x₀)
    (hdisj : ∀ j k : Fin m, j ≠ k → 2 * r ≤ supDist (c j) (c k)) :
    Continuous (placeCubesFun r c g) := by
  have := continuous_placeCubesFun_family r (fun j => ContinuousMap.const Unit (c j)) g
    (fun _ => hdisj)
  exact this.comp ((continuous_const (y := ())).prodMk continuous_id)

lemma placeCubes_eq_outside_radius {n : ℕ} [NeZero n] {x₀ : X} (r R : ℝ)
    {m : ℕ} (c : Fin m → Fin n → ℝ) (g : Fin m → CubeLoop n X x₀)
    (hbd : ∀ j i, |c j i| + r ≤ R) {y : Fin n → ℝ} (hy : ∃ i : Fin n, R ≤ |y i|) :
    placeCubesFun r c g y = x₀ := by
  refine placeCubesFun_eq_base_of_outside r c g y fun j => ?_
  rcases hy with ⟨i, hi⟩
  have htri : |y i| ≤ |y i - c j i| + |c j i| := by
    have := abs_add_le (y i - c j i) (c j i)
    rwa [sub_add_cancel] at this
  have hge : r ≤ |y i - c j i| := by linarith [hbd j i]
  exact le_trans hge (Finset.le_sup' (fun k => |y k - c j k|) (Finset.mem_univ i))

lemma placeCubes_rel_of_path {n : ℕ} [NeZero n] {x₀ : X} (r R : ℝ) (hR : 0 < R)
    {m : ℕ} (C : Fin m → C(unitInterval, Fin n → ℝ)) (g : Fin m → CubeLoop n X x₀)
    (hdisj : ∀ s : unitInterval, ∀ j k : Fin m, j ≠ k → 2 * r ≤ supDist (C j s) (C k s))
    (hbd : ∀ s : unitInterval, ∀ j i, |C j s i| + r ≤ R) :
    CubeRel
      (ofSupport R hR ⟨placeCubesFun r (fun j => C j 0) g,
          continuous_placeCubesFun r _ g (hdisj 0)⟩
        (fun _ hy => placeCubes_eq_outside_radius r R _ g (hbd 0) hy))
      (ofSupport R hR ⟨placeCubesFun r (fun j => C j 1) g,
          continuous_placeCubesFun r _ g (hdisj 1)⟩
        (fun _ hy => placeCubes_eq_outside_radius r R _ g (hbd 1) hy)) :=
  ofSupport_rel_of_homotopy R hR _ _ _ _
    ⟨fun p => placeCubesFun r (fun j => C j p.1) g p.2,
     continuous_placeCubesFun_family r C g hdisj⟩
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ hy => placeCubes_eq_outside_radius r R _ g (hbd s) hy)

/-- Standard line centers `((3*j + 1)*r, 0, ..., 0)` for `j : Fin m`. -/
def lineCenters (n m : ℕ) (r : ℝ) : Fin m → Fin n → ℝ :=
  fun j i => if i.1 = 0 then (3 * (j.1 : ℝ) + 1) * r else 0

lemma lineCenters_disj {n m : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    letI : NeZero n := ⟨by omega⟩
    ∀ j k : Fin m, j ≠ k → 2 * r ≤ supDist (lineCenters n m r j) (lineCenters n m r k) := by
  letI : NeZero n := ⟨by omega⟩
  intro j k hjk
  have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
  have hge1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt : (j.1 : ℝ) < (k.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (sub_neg.mpr hlt)]
      have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast h
      linarith
    · have hlt : (k.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (sub_pos.mpr hlt)]
      have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
      linarith
  let i0 : Fin n := ⟨0, by omega⟩
  have h0 : 2 * r ≤ |lineCenters n m r j i0 - lineCenters n m r k i0| := by
    dsimp only [lineCenters, i0]; simp only [↓reduceIte]
    rw [show (3 * (j.1 : ℝ) + 1) * r - (3 * (k.1 : ℝ) + 1) * r =
        3 * r * ((j.1 : ℝ) - (k.1 : ℝ)) by ring, abs_mul, abs_of_pos (by linarith)]
    nlinarith
  exact le_trans h0 (Finset.le_sup' (fun i => |lineCenters n m r j i - lineCenters n m r k i|) (Finset.mem_univ i0))

/-- Map `[0, 1]ⁿ` onto `[0, 3*m*r] × [-r, r]^{n-1}` (with `x₀` on the entire boundary). -/
noncomputable def placeLine {n : ℕ} (hn : 1 ≤ n) {x₀ : X} (r : ℝ) (hr : 0 < r)
    (m : ℕ) (g : Fin m → CubeLoop n X x₀) : CubeLoop n X x₀ :=
  letI : NeZero n := ⟨by omega⟩
  let φ : Cube n → Fin n → ℝ := fun x i =>
    if i.1 = 0 then 3 * (m : ℝ) * r * (x i : ℝ) else r * (2 * (x i : ℝ) - 1)
  have hφ : Continuous φ := continuous_pi fun i => by
    dsimp only [φ]; split_ifs
    · exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
    · exact continuous_const.mul ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const)
  ⟨⟨fun x => placeCubesFun r (lineCenters n m r) g (φ x),
    (continuous_placeCubesFun r _ g (lineCenters_disj hn hr)).comp hφ⟩,
   fun x ⟨i, hi⟩ => by
     refine placeCubesFun_eq_base_of_outside r _ g (φ x) fun j => ?_
     by_cases hi0 : i.1 = 0
     · have hge : r ≤ |φ x i - lineCenters n m r j i| := by
         dsimp only [φ, lineCenters]; simp only [hi0, ↓reduceIte]
         rcases hi with h0 | h1
         · rw [h0, Set.Icc.coe_zero, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
           nlinarith [j.2]
         · rw [h1, Set.Icc.coe_one, mul_one]
           have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
           rw [abs_of_nonneg (by nlinarith)]; nlinarith
       exact le_trans hge (Finset.le_sup' (fun k => |φ x k - lineCenters n m r j k|) (Finset.mem_univ i))
     · have hge : r ≤ |φ x i - lineCenters n m r j i| := by
         dsimp only [φ, lineCenters]; simp only [hi0, ↓reduceIte, sub_zero]
         rcases hi with h0 | h1
         · rw [h0, Set.Icc.coe_zero]; norm_num; exact (abs_of_pos hr).symm.le
         · rw [h1, Set.Icc.coe_one]; norm_num; exact (abs_of_pos hr).symm.le
       exact le_trans hge (Finset.le_sup' (fun k => |φ x k - lineCenters n m r j k|) (Finset.mem_univ i))⟩

lemma placeLine_eq_shift {n : ℕ} (hn : 1 ≤ n) {x₀ : X} (r : ℝ) (hr : 0 < r)
    (m : ℕ) (g : Fin (m + 1) → CubeLoop n X x₀) (y : Fin n → ℝ) :
    letI : NeZero n := ⟨by omega⟩
    (y ⟨0, by omega⟩ ≤ 3 * r →
      placeCubesFun r (lineCenters n (m + 1) r) g y =
      placeCubesFun r (lineCenters n 1 r) (fun _ => g 0) y) ∧
    (3 * r ≤ y ⟨0, by omega⟩ →
      placeCubesFun r (lineCenters n (m + 1) r) g y =
      placeCubesFun r (lineCenters n m r) (fun j => g j.succ)
        (fun i => if i.1 = 0 then y i - 3 * r else y i)) := by
  letI : NeZero n := ⟨by omega⟩
  have hshift_eq : ∀ (y : Fin n → ℝ),
      placeCubesFun r (fun j : Fin m => lineCenters n (m + 1) r j.succ) (fun j => g j.succ) y =
      placeCubesFun r (lineCenters n m r) (fun j => g j.succ)
        (fun i => if i.1 = 0 then y i - 3 * r else y i) := by
    intro y
    have haux : ∀ (k : ℕ) (c₁ c₂ : Fin k → Fin n → ℝ) (h : Fin k → CubeLoop n X x₀)
        (hdiff : ∀ j i, (if i.1 = 0 then y i - 3 * r else y i) - c₂ j i = y i - c₁ j i),
        placeCubesFun r c₁ h y =
        placeCubesFun r c₂ h (fun i => if i.1 = 0 then y i - 3 * r else y i) := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro c₁ c₂ h hdiff
        dsimp only [placeCubesFun]
        have hsd : supDist (fun i => if i.1 = 0 then y i - 3 * r else y i) (c₂ 0) = supDist y (c₁ 0) := by
          unfold supDist; congr 1; funext i; rw [hdiff 0 i]
        rw [hsd]
        split_ifs
        · congr 1; funext i; rw [hdiff 0 i]
        · exact ih (fun j => c₁ j.succ) (fun j => c₂ j.succ) (fun j => h j.succ) (fun j i => hdiff j.succ i)
    exact haux m _ _ _ fun j i => by
      dsimp only [lineCenters]; split_ifs with hi
      · simp only [Fin.val_succ]; push_cast; ring
      · rfl
  constructor
  · intro hle
    dsimp only [placeCubesFun]
    have h0eq : lineCenters n (m + 1) r 0 = lineCenters n 1 r 0 := by
      funext i; dsimp only [lineCenters]; simp
    rw [h0eq]
    split_ifs
    · rfl
    · refine (placeCubesFun_eq_base_of_outside r _ _ y fun j => ?_).trans
        (by rfl : x₀ = placeCubesFun r (fun j : Fin 0 => lineCenters n 1 r j.succ) _ y)
      have hge : r ≤ |y ⟨0, by omega⟩ - lineCenters n (m + 1) r j.succ ⟨0, by omega⟩| := by
        dsimp only [lineCenters]; simp only [↓reduceIte]
        have hj : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
        have hle' : y ⟨0, by omega⟩ - (3 * ((j.1 + 1 : ℕ) : ℝ) + 1) * r ≤ 0 := by nlinarith
        change r ≤ |y ⟨0, by omega⟩ - (3 * ((j.1 + 1 : ℕ) : ℝ) + 1) * r|
        rw [abs_of_nonpos hle']; nlinarith
      exact le_trans hge (Finset.le_sup' (fun i => |y i - lineCenters n (m + 1) r j.succ i|) (Finset.mem_univ ⟨0, by omega⟩))
  · intro hge
    dsimp only [placeCubesFun]
    have hbd0 : r ≤ supDist y (lineCenters n (m + 1) r 0) := by
      have h0 : r ≤ |y ⟨0, by omega⟩ - lineCenters n (m + 1) r 0 ⟨0, by omega⟩| := by
        dsimp only [lineCenters]; simp only [↓reduceIte, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
        rw [abs_of_nonneg (by linarith)]; linarith
      exact le_trans h0 (Finset.le_sup' (fun i => |y i - lineCenters n (m + 1) r 0 i|) (Finset.mem_univ ⟨0, by omega⟩))
    split_ifs with h0
    · have := placeCubesFun_eq_base_of_outside r (fun _ : Fin 1 => lineCenters n (m + 1) r 0)
        (fun _ => g 0) y (fun _ => hbd0)
      dsimp only [placeCubesFun] at this; rw [if_pos h0] at this
      rw [this, ← hshift_eq]
      symm; refine placeCubesFun_eq_base_of_outside r _ _ y fun j => ?_
      have h0eq : y ⟨0, by omega⟩ = 3 * r := by
        have := (supDist_le_iff _ _ _).mp h0 ⟨0, by omega⟩
        dsimp only [lineCenters] at this
        simp only [↓reduceIte, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul] at this
        linarith [(abs_le.mp this).2]
      have hgej : r ≤ |y ⟨0, by omega⟩ - lineCenters n (m + 1) r j.succ ⟨0, by omega⟩| := by
        dsimp only [lineCenters]; simp only [↓reduceIte, h0eq]
        have hj : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
        have hle' : 3 * r - (3 * ((j.1 + 1 : ℕ) : ℝ) + 1) * r ≤ 0 := by nlinarith
        change r ≤ |3 * r - (3 * ((j.1 + 1 : ℕ) : ℝ) + 1) * r|
        rw [abs_of_nonpos hle']; nlinarith
      exact le_trans hgej (Finset.le_sup' (fun i => |y i - lineCenters n (m + 1) r j.succ i|) (Finset.mem_univ ⟨0, by omega⟩))
    · exact hshift_eq y

lemma placeLine_one_eq_piMk {n : ℕ} (hn : 1 ≤ n) {x₀ : X} (r : ℝ) (hr : 0 < r)
    (g : CubeLoop n X x₀) :
    piMk (placeLine hn r hr 1 (fun _ => g)) = piMk g := by
  letI : NeZero n := ⟨by omega⟩
  apply Quotient.sound
  let i0 : Fin n := ⟨0, by omega⟩
  -- Interpolate axis 0 from `3 * r * u` to `2 * r * u` (since `[2r, 3r]` is constant `x₀`)
  let H : C(unitInterval × Cube n, X) :=
    ⟨fun p => placeCubesFun r (lineCenters n 1 r) (fun _ => g)
      (fun i => if i.1 = 0 then ((3 - (p.1 : ℝ)) * r * (p.2 i : ℝ)) else r * (2 * (p.2 i : ℝ) - 1)),
     (continuous_placeCubesFun r _ _ (lineCenters_disj hn hr)).comp
       (continuous_pi fun i => by
         split_ifs
         · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).mul
             (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
         · exact continuous_const.mul ((continuous_const.mul
             (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub continuous_const))⟩
  refine ⟨H, fun x => by dsimp [H, placeLine]; congr 1; funext i; split_ifs <;> ring,
    fun x => ?_, fun s x ⟨i, hi⟩ => ?_⟩
  · dsimp only [H]
    have hsup : supDist (fun i => if i.1 = 0 then ((3 - (1 : ℝ)) * r * (x i : ℝ))
        else r * (2 * (x i : ℝ) - 1)) (lineCenters n 1 r 0) ≤ r := by
      rw [supDist_le_iff]; intro i; dsimp only [lineCenters]; split_ifs
      · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
        rw [show (3 - (1 : ℝ)) * r * (x i : ℝ) - r = r * (2 * (x i : ℝ) - 1) by ring,
            abs_mul, abs_of_pos hr]
        have : |2 * (x i : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(x i).2.1], by linarith [(x i).2.2]⟩
        nlinarith
      · simp only [sub_zero, abs_mul, abs_of_pos hr]
        have : |2 * (x i : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(x i).2.1], by linarith [(x i).2.2]⟩
        nlinarith
    change (if supDist (fun i => if i.1 = 0 then (3 - (1 : ℝ)) * r * (x i : ℝ)
        else r * (2 * (x i : ℝ) - 1)) (lineCenters n 1 r 0) ≤ r then _ else _) = g.1 x
    rw [if_pos hsup]
    congr 1; funext i; apply Subtype.ext; dsimp only [lineCenters]; split_ifs
    · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul, Set.Icc.coe_one]
      have hne : r ≠ 0 := hr.ne'
      rw [show ((3 - (1 : ℝ)) * r * (x i : ℝ) - r + r) / (2 * r) = (x i : ℝ) by field_simp [hne]; ring]
      exact clampI_of_mem (x i).2.1 (x i).2.2
    · simp only [sub_zero]
      rw [show (r * (2 * (x i : ℝ) - 1) + r) / (2 * r) = (x i : ℝ) by field_simp; ring]
      exact clampI_of_mem (x i).2.1 (x i).2.2
  · dsimp only [H]
    refine placeCubesFun_eq_base_of_outside r _ _ _ fun j => ?_
    rw [Fin.eq_zero j]
    by_cases hi0 : i.1 = 0
    · have hge : r ≤ |((3 - (s : ℝ)) * r * (x i : ℝ)) - r| := by
        rcases hi with h0 | h1
        · rw [h0, Set.Icc.coe_zero, mul_zero, zero_sub, abs_neg, abs_of_pos hr]
        · rw [h1, Set.Icc.coe_one, mul_one, abs_of_nonneg (by nlinarith [s.2.2])]; nlinarith [s.2.2]
      refine le_trans hge ?_
      have hval : |(if i.1 = 0 then (3 - (s : ℝ)) * r * (x i : ℝ) else r * (2 * (x i : ℝ) - 1)) -
          lineCenters n 1 r 0 i| = |(3 - (s : ℝ)) * r * (x i : ℝ) - r| := by
        simp [lineCenters, hi0]
      rw [← hval]
      exact Finset.le_sup' (fun k : Fin n =>
        |(if k.1 = 0 then (3 - (s : ℝ)) * r * (x k : ℝ) else r * (2 * (x k : ℝ) - 1)) - lineCenters n 1 r 0 k|)
        (Finset.mem_univ i)
    · have hge : r ≤ |r * (2 * (x i : ℝ) - 1)| := by
        rcases hi with h0 | h1
        · rw [h0, Set.Icc.coe_zero]; norm_num; exact (abs_of_pos hr).symm.le
        · rw [h1, Set.Icc.coe_one]; norm_num; exact (abs_of_pos hr).symm.le
      refine le_trans hge ?_
      have hval : |(if i.1 = 0 then (3 - (s : ℝ)) * r * (x i : ℝ) else r * (2 * (x i : ℝ) - 1)) -
          lineCenters n 1 r 0 i| = |r * (2 * (x i : ℝ) - 1)| := by
        simp [lineCenters, hi0]
      rw [← hval]
      exact Finset.le_sup' (fun k : Fin n =>
        |(if k.1 = 0 then (3 - (s : ℝ)) * r * (x k : ℝ) else r * (2 * (x k : ℝ) - 1)) - lineCenters n 1 r 0 k|)
        (Finset.mem_univ i)

lemma placeLine_sum {n : ℕ} (hn : 2 ≤ n) {x₀ : X} (r : ℝ) (hr : 0 < r) :
    letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
    ∀ (m : ℕ) (g : Fin m → CubeLoop n X x₀),
      piMk (placeLine (by omega) r hr m g) = ∑ j : Fin m, piMk (g j) := by
  letI : NeZero n := ⟨by omega⟩
  letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
  let i0 : Fin n := ⟨0, by omega⟩
  intro m
  induction m with
  | zero =>
    intro g; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    change piMk _ = piMk (cubeConst n X x₀)
    apply Quotient.sound
    have heq : placeLine (by omega) r hr 0 g = cubeConst n X x₀ := by
      apply Subtype.ext; ext x; rfl
    exact heq ▸ (cubeSetoid n X x₀).refl _
  | succ m ih =>
    intro g
    rw [Fin.sum_univ_succ, ← placeLine_one_eq_piMk (by omega) r hr (g 0), ← ih (fun j => g j.succ)]
    change piMk _ = piMk (cubeMulAt i0 (placeLine (by omega) r hr 1 (fun _ => g 0))
      (placeLine (by omega) r hr m (fun j => g j.succ)))
    apply Quotient.sound
    by_cases hm : m = 0
    · subst hm
      have h0 : placeLine (by omega) r hr 0 (fun j : Fin 0 => g j.succ) = cubeConst n X x₀ := by
        apply Subtype.ext; ext x; rfl
      rw [h0]
      have h1 : placeLine (by omega) r hr 1 g = placeLine (by omega) r hr 1 (fun _ => g 0) := by
        congr 1; funext j; rw [Fin.eq_zero j]
      rw [h1]
      exact (cubeSetoid n X x₀).symm (cubeRel_mulAt_one i0 _)
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let p (s : ℝ) : ℝ := (1 - s) * (1 / ((m + 1 : ℕ) : ℝ)) + s * (1 / 2)
    have hp_pos : ∀ s : unitInterval, 0 < p s := fun s => by
      have h1 : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have h1s : 0 ≤ 1 - (s : ℝ) := by linarith
      have h2 : (0 : ℝ) < 1 / 2 := by norm_num
      have hmin : min (1 / ((m + 1 : ℕ) : ℝ)) (1 / 2) ≤ (1 - (s : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ)) + (s : ℝ) * (1 / 2) := by
        nlinarith [min_le_left (1 / ((m + 1 : ℕ) : ℝ)) (1 / 2), min_le_right (1 / ((m + 1 : ℕ) : ℝ)) (1 / 2)]
      exact lt_of_lt_of_le (lt_min h1 h2) hmin
    have h1mp_pos : ∀ s : unitInterval, 0 < 1 - p s := fun s => by
      have hlt : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast Nat.succ_lt_succ hm_pos
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have h1s : 0 ≤ 1 - (s : ℝ) := by linarith
      have hmax : (1 - (s : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ)) + (s : ℝ) * (1 / 2) ≤
          max (1 / ((m + 1 : ℕ) : ℝ)) (1 / 2) := by
        nlinarith [le_max_left (1 / ((m + 1 : ℕ) : ℝ)) (1 / 2), le_max_right (1 / ((m + 1 : ℕ) : ℝ)) (1 / 2)]
      have hmlt : max (1 / ((m + 1 : ℕ) : ℝ)) (1 / 2) < 1 := max_lt hlt (by norm_num)
      change 0 < 1 - ((1 - (s : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ)) + (s : ℝ) * (1 / 2))
      linarith
    let y0 (s : ℝ) (u : ℝ) : ℝ :=
      if u ≤ p s then 3 * r * (u / p s)
      else 3 * r + 3 * (m : ℝ) * r * ((u - p s) / (1 - p s))
    have hp_cont : Continuous (fun q : unitInterval × Cube n => p (q.1 : ℝ)) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    have hy0_cont : Continuous (fun q : unitInterval × Cube n => y0 (q.1 : ℝ) (q.2 i0 : ℝ)) := by
      refine Continuous.if_le
        (continuous_const.mul ((continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd)).div
          hp_cont (fun q => (hp_pos q.1).ne')))
        (continuous_const.add (continuous_const.mul
          (((continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd)).sub hp_cont).div
            (continuous_const.sub hp_cont) (fun q => (h1mp_pos q.1).ne'))))
        (continuous_subtype_val.comp ((continuous_apply i0).comp continuous_snd))
        hp_cont (fun q hq => by
          change (q.2 i0 : ℝ) = p (q.1 : ℝ) at hq
          rw [hq, div_self (hp_pos q.1).ne', sub_self, zero_div]; ring)
    let H : C(unitInterval × Cube n, X) :=
      ⟨fun q => placeCubesFun r (lineCenters n (m + 1) r) g
        (fun i => if i.1 = 0 then y0 (q.1 : ℝ) (q.2 i0 : ℝ) else r * (2 * (q.2 i : ℝ) - 1)),
       (continuous_placeCubesFun r _ g (lineCenters_disj (by omega) hr)).comp
         (continuous_pi fun i => by
           split_ifs
           · exact hy0_cont
           · exact continuous_const.mul ((continuous_const.mul
               (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub continuous_const))⟩
    refine ⟨H, fun x => ?_, fun x => ?_, fun s x ⟨i, hi⟩ => ?_⟩
    · dsimp only [H, placeLine, ContinuousMap.coe_mk]
      exact congrArg (placeCubesFun r (lineCenters n (m + 1) r) g) (funext fun i => by
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte]
          have h_ieq : i = i0 := Fin.ext hi0
          subst h_ieq; dsimp only [y0, p, Set.Icc.coe_zero]
          have hm1ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hmne : (m : ℝ) ≠ 0 := by positivity
          have h0eq : (1 - (0 : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ)) + 0 * (1 / 2) = 1 / ((m + 1 : ℕ) : ℝ) := by ring
          simp only [h0eq]
          by_cases hle : (x i0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ)
          · rw [if_pos hle]; push_cast at hm1ne ⊢; field_simp
          · rw [if_neg hle]; push_cast at hm1ne hmne ⊢
            have hden : 1 - 1 / ((m + 1 : ℕ) : ℝ) ≠ 0 := by
              have : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
                rw [div_lt_one (by positivity)]; exact_mod_cast Nat.succ_lt_succ hm_pos
              linarith
            field_simp [hden, hm1ne, hmne]; ring
        · simp only [hi0, ↓reduceIte])
    · dsimp only [H, cubeMulAt, placeLine, ContinuousMap.coe_mk]
      have hp1 : p (1 : ℝ) = 1 / 2 := by dsimp [p]; ring
      by_cases h12 : (x i0 : ℝ) ≤ 1 / 2
      · simp only [if_pos h12]
        have hle : y0 (1 : ℝ) (x i0 : ℝ) ≤ 3 * r := by
          dsimp only [y0, Set.Icc.coe_one]; rw [hp1, if_pos h12]
          have : (x i0 : ℝ) / (1 / 2) ≤ 1 := by linarith
          nlinarith
        have hsh := (placeLine_eq_shift (by omega) r hr m g
          (fun i => if i.1 = 0 then y0 (1 : ℝ) (x i0 : ℝ) else r * (2 * (x i : ℝ) - 1))).1
          (by simpa [i0] using hle)
        trans placeCubesFun r (lineCenters n 1 r) (fun _ => g 0)
            (fun i => if i.1 = 0 then y0 (1 : ℝ) (x i0 : ℝ) else r * (2 * (x i : ℝ) - 1))
        · exact hsh
        · exact congrArg (placeCubesFun r (lineCenters n 1 r) (fun _ => g 0)) (funext fun i => by
            by_cases hi0 : i.1 = 0
            · have h_ieq : i = i0 := Fin.ext hi0
              subst h_ieq; simp only [i0, ↓reduceIte, y0, updCube, Function.update_self, Set.Icc.coe_one]
              rw [hp1, if_pos h12, clampI_of_mem (by linarith [(x i0).2.1]) (by linarith)]
              push_cast; ring
            · have hne : i ≠ i0 := fun h => hi0 (by rw [h])
              simp [hi0, updCube, Function.update_of_ne hne])
      · simp only [if_neg h12]
        have hge : 3 * r ≤ y0 (1 : ℝ) (x i0 : ℝ) := by
          dsimp only [y0, Set.Icc.coe_one]; rw [hp1, if_neg h12]
          have hpos_m : 0 ≤ 3 * (m : ℝ) * r * (((x i0 : ℝ) - 1 / 2) / (1 - 1 / 2)) := by
            have : (0 : ℝ) ≤ (x i0 : ℝ) - 1 / 2 := by linarith
            have : (0 : ℝ) < 1 - 1 / 2 := by norm_num
            positivity
          linarith
        have hsh := (placeLine_eq_shift (by omega) r hr m g
          (fun i => if i.1 = 0 then y0 (1 : ℝ) (x i0 : ℝ) else r * (2 * (x i : ℝ) - 1))).2
          (by simpa [i0] using hge)
        trans placeCubesFun r (lineCenters n m r) (fun j => g j.succ)
            (fun i => if i.1 = 0 then (if i.1 = 0 then y0 (1 : ℝ) (x i0 : ℝ) else r * (2 * (x i : ℝ) - 1)) - 3 * r
                      else (if i.1 = 0 then y0 (1 : ℝ) (x i0 : ℝ) else r * (2 * (x i : ℝ) - 1)))
        · exact hsh
        · exact congrArg (placeCubesFun r (lineCenters n m r) (fun j => g j.succ)) (funext fun i => by
            by_cases hi0 : i.1 = 0
            · have h_ieq : i = i0 := Fin.ext hi0
              subst h_ieq; simp only [i0, ↓reduceIte, y0, updCube, Function.update_self, Set.Icc.coe_one]
              rw [hp1, if_neg h12, clampI_of_mem (by linarith) (by linarith [(x i0).2.2])]
              ring
            · have hne : i ≠ i0 := fun h => hi0 (by rw [h])
              simp [hi0, updCube, Function.update_of_ne hne])
    · dsimp only [H]
      refine placeCubesFun_eq_base_of_outside r _ g _ fun j => ?_
      by_cases hi0 : i.1 = 0
      · have h_ieq : i = i0 := Fin.ext hi0
        subst h_ieq
        have hge : r ≤ |y0 (s : ℝ) (x i0 : ℝ) - lineCenters n (m + 1) r j i0| := by
          dsimp only [y0, lineCenters, i0]; simp only [↓reduceIte]
          rcases hi with h0 | h1
          · rw [h0, Set.Icc.coe_zero, if_pos (hp_pos s).le, zero_div, mul_zero,
              zero_sub, abs_neg, abs_of_nonneg (by positivity)]
            nlinarith
          · rw [h1, Set.Icc.coe_one, if_neg (not_le_of_gt (by
              have := h1mp_pos s; linarith)), div_self (h1mp_pos s).ne', mul_one]
            have hj : (j.1 : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast j.2
            push_cast at hj; rw [abs_of_nonneg (by nlinarith)]; nlinarith
        refine le_trans hge ?_
        have hval : |(if i0.1 = 0 then y0 (s : ℝ) (x i0 : ℝ) else r * (2 * (x i0 : ℝ) - 1)) -
            lineCenters n (m + 1) r j i0| = |y0 (s : ℝ) (x i0 : ℝ) - lineCenters n (m + 1) r j i0| := by
          simp [i0]
        rw [← hval]
        exact Finset.le_sup' (fun k : Fin n =>
          |(if k.1 = 0 then y0 (s : ℝ) (x i0 : ℝ) else r * (2 * (x k : ℝ) - 1)) - lineCenters n (m + 1) r j k|)
          (Finset.mem_univ i0)
      · have hge : r ≤ |r * (2 * (x i : ℝ) - 1)| := by
          rcases hi with h0 | h1
          · rw [h0, Set.Icc.coe_zero]; norm_num; exact (abs_of_pos hr).symm.le
          · rw [h1, Set.Icc.coe_one]; norm_num; exact (abs_of_pos hr).symm.le
        refine le_trans hge ?_
        have hval : |(if i.1 = 0 then y0 (s : ℝ) (x i0 : ℝ) else r * (2 * (x i : ℝ) - 1)) -
            lineCenters n (m + 1) r j i| = |r * (2 * (x i : ℝ) - 1)| := by
          simp [lineCenters, hi0]
        rw [← hval]
        exact Finset.le_sup' (fun k : Fin n =>
          |(if k.1 = 0 then y0 (s : ℝ) (x i0 : ℝ) else r * (2 * (x k : ℝ) - 1)) - lineCenters n (m + 1) r j k|)
          (Finset.mem_univ i)

lemma placeCubes_line_sum {n : ℕ} (hn : 2 ≤ n) {x₀ : X} (r : ℝ) (hr : 0 < r)
    (m : ℕ) (g : Fin m → CubeLoop n X x₀) (R : ℝ) (hR : 0 < R)
    (hbd : ∀ j i, |lineCenters n m r j i| + r ≤ R) :
    letI : NeZero n := ⟨by omega⟩
    letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
    piMk (ofSupport R hR
      ⟨placeCubesFun r (lineCenters n m r) g,
       continuous_placeCubesFun r _ g (lineCenters_disj (by omega) hr)⟩
      (fun _ hy => placeCubes_eq_outside_radius r R _ g hbd hy)) =
    ∑ j : Fin m, piMk (g j) := by
  letI : NeZero n := ⟨by omega⟩
  letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
  rw [← placeLine_sum hn r hr m g]
  apply Quotient.sound
  let H : C(unitInterval × Cube n, X) :=
    ⟨fun p => placeCubesFun r (lineCenters n m r) g
      (fun i => if i.1 = 0 then
          (1 - (p.1 : ℝ)) * (R * (2 * (p.2 i : ℝ) - 1)) + (p.1 : ℝ) * (3 * (m : ℝ) * r * (p.2 i : ℝ))
        else
          ((1 - (p.1 : ℝ)) * R + (p.1 : ℝ) * r) * (2 * (p.2 i : ℝ) - 1)),
     (continuous_placeCubesFun r _ g (lineCenters_disj (by omega) hr)).comp
       (continuous_pi fun i => by
         split_ifs
         · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
             (continuous_const.mul ((continuous_const.mul
               (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub continuous_const))).add
             ((continuous_subtype_val.comp continuous_fst).mul
               (continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))
         · exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
             ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
             ((continuous_const.mul
               (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub continuous_const))⟩
  refine ⟨H, fun x => congrArg (placeCubesFun r (lineCenters n m r) g) (funext fun i => by
      dsimp only [ofSupport, cubeToBox, Set.Icc.coe_zero]; split_ifs <;> ring),
    fun x => congrArg (placeCubesFun r (lineCenters n m r) g) (funext fun i => by
      dsimp only [Set.Icc.coe_one]; split_ifs <;> ring),
    fun s x ⟨i, hi⟩ => ?_⟩
  dsimp only [H]
  refine placeCubesFun_eq_base_of_outside r _ g _ fun j => ?_
  by_cases hi0 : i.1 = 0
  · have hge : r ≤ |((1 - (s : ℝ)) * (R * (2 * (x i : ℝ) - 1)) +
        (s : ℝ) * (3 * (m : ℝ) * r * (x i : ℝ))) - lineCenters n m r j i| := by
      have hRbd := hbd j i
      dsimp only [lineCenters] at hRbd ⊢; simp only [hi0, ↓reduceIte] at hRbd ⊢
      rw [abs_of_nonneg (by positivity)] at hRbd
      rcases hi with h0 | h1
      · rw [h0, Set.Icc.coe_zero]
        have : (1 - (s : ℝ)) * (R * (2 * 0 - 1)) + (s : ℝ) * (3 * (m : ℝ) * r * 0) ≤ 0 := by
          nlinarith [s.2.1, s.2.2]
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      · rw [h1, Set.Icc.coe_one]
        have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
        have : (3 * (j.1 : ℝ) + 1) * r + r ≤ R := by linarith
        have : (3 * (j.1 : ℝ) + 1) * r + r ≤ 3 * (m : ℝ) * r := by nlinarith
        have hval : (3 * (j.1 : ℝ) + 1) * r + r ≤
            (1 - (s : ℝ)) * (R * (2 * 1 - 1)) + (s : ℝ) * (3 * (m : ℝ) * r * 1) := by
          nlinarith [s.2.1, s.2.2]
        rw [abs_of_nonneg (by linarith)]; linarith
    refine le_trans hge ?_
    have hval : |(if i.1 = 0 then (1 - (s : ℝ)) * (R * (2 * (x i : ℝ) - 1)) +
            (s : ℝ) * (3 * (m : ℝ) * r * (x i : ℝ))
          else ((1 - (s : ℝ)) * R + (s : ℝ) * r) * (2 * (x i : ℝ) - 1)) - lineCenters n m r j i| =
        |((1 - (s : ℝ)) * (R * (2 * (x i : ℝ) - 1)) +
          (s : ℝ) * (3 * (m : ℝ) * r * (x i : ℝ))) - lineCenters n m r j i| := by
      simp [hi0]
    rw [← hval]
    exact Finset.le_sup' (fun k : Fin n =>
      |(if k.1 = 0 then (1 - (s : ℝ)) * (R * (2 * (x k : ℝ) - 1)) +
          (s : ℝ) * (3 * (m : ℝ) * r * (x k : ℝ))
        else ((1 - (s : ℝ)) * R + (s : ℝ) * r) * (2 * (x k : ℝ) - 1)) - lineCenters n m r j k|)
      (Finset.mem_univ i)
  · have hge : r ≤ |(((1 - (s : ℝ)) * R + (s : ℝ) * r) * (2 * (x i : ℝ) - 1))| := by
      have hRbd := hbd j i
      dsimp only [lineCenters] at hRbd; simp only [hi0, ↓reduceIte, abs_zero, zero_add] at hRbd
      have hrad : r ≤ (1 - (s : ℝ)) * R + (s : ℝ) * r := by nlinarith [s.2.1, s.2.2]
      rcases hi with h0 | h1
      · rw [h0, Set.Icc.coe_zero]
        have hneg : ((1 - (s : ℝ)) * R + (s : ℝ) * r) * (2 * 0 - 1) = -((1 - (s : ℝ)) * R + (s : ℝ) * r) := by ring
        rw [hneg, abs_neg, abs_of_nonneg (by linarith)]; exact hrad
      · rw [h1, Set.Icc.coe_one]
        have hpos : ((1 - (s : ℝ)) * R + (s : ℝ) * r) * (2 * 1 - 1) = (1 - (s : ℝ)) * R + (s : ℝ) * r := by ring
        rw [hpos, abs_of_nonneg (by linarith)]; exact hrad
    refine le_trans hge ?_
    have hval : |(if i.1 = 0 then (1 - (s : ℝ)) * (R * (2 * (x i : ℝ) - 1)) +
            (s : ℝ) * (3 * (m : ℝ) * r * (x i : ℝ))
          else ((1 - (s : ℝ)) * R + (s : ℝ) * r) * (2 * (x i : ℝ) - 1)) - lineCenters n m r j i| =
        |((1 - (s : ℝ)) * R + (s : ℝ) * r) * (2 * (x i : ℝ) - 1)| := by
      simp [lineCenters, hi0]
    rw [← hval]
    exact Finset.le_sup' (fun k : Fin n =>
      |(if k.1 = 0 then (1 - (s : ℝ)) * (R * (2 * (x k : ℝ) - 1)) +
          (s : ℝ) * (3 * (m : ℝ) * r * (x k : ℝ))
        else ((1 - (s : ℝ)) * R + (s : ℝ) * r) * (2 * (x k : ℝ) - 1)) - lineCenters n m r j k|)
      (Finset.mem_univ i)

/-- **Disjoint-cube additivity in `ℝⁿ` (`n ≥ 2`)**: if `m` cubes `Q(c j, r)` have pairwise
    separated coordinate `0` (`2 * r ≤ |c j 0 - c k 0|`), a 3-phase collision-free translation
    homotopy proves `[placeCubesFun r c g] = ∑ j, [g j]` in `PiN n X x₀`. -/
lemma disjoint_cubes_sum {n : ℕ} (hn : 2 ≤ n) {x₀ : X} (r : ℝ) (hr : 0 < r)
    {m : ℕ} (c : Fin m → Fin n → ℝ) (g : Fin m → CubeLoop n X x₀)
    (R : ℝ) (hR : 0 < R)
    (hsep : ∀ j k : Fin m, j ≠ k → 2 * r ≤ |c j ⟨0, by omega⟩ - c k ⟨0, by omega⟩|)
    (hbd : ∀ j i, |c j i| + r ≤ R) :
    letI : NeZero n := ⟨by omega⟩
    letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
    piMk (ofSupport R hR
      ⟨placeCubesFun r c g,
       continuous_placeCubesFun r c g (fun j k h =>
         le_trans (hsep j k h) (Finset.le_sup' (fun i => |c j i - c k i|) (Finset.mem_univ ⟨0, by omega⟩)))⟩
      (fun _ hy => placeCubes_eq_outside_radius r R c g hbd hy)) =
    ∑ j : Fin m, piMk (g j) := by
  letI : NeZero n := ⟨by omega⟩
  letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let R' : ℝ := max R ((3 * (m : ℝ) + 1) * r)
  have hR'_pos : 0 < R' := lt_of_lt_of_le hR (le_max_left _ _)
  have hR_le : R ≤ R' := le_max_left _ _
  have hline_le : (3 * (m : ℝ) + 1) * r ≤ R' := le_max_right _ _
  have hline_bd : ∀ j i, |lineCenters n m r j i| + r ≤ R' := fun j i => by
    dsimp only [lineCenters]; split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
      nlinarith
    · simp only [abs_zero, zero_add]; nlinarith
  have hdisj0 : ∀ j k : Fin m, j ≠ k → 2 * r ≤ supDist (c j) (c k) := fun j k h =>
    le_trans (hsep j k h) (Finset.le_sup' (fun i => |c j i - c k i|) (Finset.mem_univ i0))
  have hsep_idx : ∀ j k : Fin m, j ≠ k → 2 * r ≤ |(3 * (j.1 : ℝ) + 1) * r - (3 * (k.1 : ℝ) + 1) * r| := by
    intro j k hjk
    have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    have hge1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h : (j.1 : ℝ) < (k.1 : ℝ)))]
        have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast h
        linarith
      · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast h : (k.1 : ℝ) < (j.1 : ℝ)))]
        have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
        linarith
    rw [show (3 * (j.1 : ℝ) + 1) * r - (3 * (k.1 : ℝ) + 1) * r =
        3 * r * ((j.1 : ℝ) - (k.1 : ℝ)) by ring, abs_mul, abs_of_pos (by linarith)]
    nlinarith
  -- Step 1: enlarge radius to `R'`
  have hstep0 : piMk (ofSupport R hR ⟨placeCubesFun r c g, continuous_placeCubesFun r c g hdisj0⟩
      (fun _ hy => placeCubes_eq_outside_radius r R c g hbd hy)) =
      piMk (ofSupport R' hR'_pos ⟨placeCubesFun r c g, continuous_placeCubesFun r c g hdisj0⟩
        (fun _ hy => placeCubes_eq_outside_radius r R' c g (fun j i => le_trans (hbd j i) hR_le) hy)) :=
    Quotient.sound (ofSupport_mono_radius hR hR_le
      ⟨placeCubesFun r c g, continuous_placeCubesFun r c g hdisj0⟩
      (fun _ hy => placeCubes_eq_outside_radius r R c g hbd hy))
  -- Phase 1: slide coordinate 1 to `(3*j + 1)*r` while coordinate 0 stays at `c j 0`
  let C1 : Fin m → C(unitInterval, Fin n → ℝ) := fun j =>
    ⟨fun s i => if i = i1 then (1 - (s : ℝ)) * c j i1 + (s : ℝ) * ((3 * (j.1 : ℝ) + 1) * r) else c j i,
     continuous_pi fun i => by
       split_ifs
       · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
           (continuous_subtype_val.mul continuous_const)
       · exact continuous_const⟩
  have h1d : ∀ s j k, j ≠ k → 2 * r ≤ supDist (C1 j s) (C1 k s) := fun s j k hjk => by
    have h0 : 2 * r ≤ |C1 j s i0 - C1 k s i0| := by
      dsimp only [C1, ContinuousMap.coe_mk]; rw [if_neg h10.symm, if_neg h10.symm]; exact hsep j k hjk
    exact le_trans h0 (Finset.le_sup' (fun i => |C1 j s i - C1 k s i|) (Finset.mem_univ i0))
  have h1b : ∀ s j i, |C1 j s i| + r ≤ R' := fun s j i => by
    dsimp only [C1, ContinuousMap.coe_mk]; split_ifs
    · have ha : |c j i1| + r ≤ R' := le_trans (hbd j i1) hR_le
      have hb : |(3 * (j.1 : ℝ) + 1) * r| + r ≤ R' := by
        rw [abs_of_nonneg (by positivity)]; have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
        nlinarith
      have htri : |(1 - (s : ℝ)) * c j i1 + (s : ℝ) * ((3 * (j.1 : ℝ) + 1) * r)| ≤
          (1 - (s : ℝ)) * |c j i1| + (s : ℝ) * |(3 * (j.1 : ℝ) + 1) * r| := by
        calc _ ≤ |(1 - (s : ℝ)) * c j i1| + |(s : ℝ) * ((3 * (j.1 : ℝ) + 1) * r)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [s.2.2]), abs_of_nonneg s.2.1]
      have hconv : (1 - (s : ℝ)) * |c j i1| + (s : ℝ) * |(3 * (j.1 : ℝ) + 1) * r| ≤
          (1 - (s : ℝ)) * (R' - r) + (s : ℝ) * (R' - r) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith [s.2.2]))
          (mul_le_mul_of_nonneg_left (by linarith) s.2.1)
      linarith
    · exact le_trans (hbd j i) hR_le
  have hstep1 := @Quotient.sound _ (cubeSetoid n X x₀) _ _ (placeCubes_rel_of_path r R' hR'_pos C1 g h1d h1b)
  -- Phase 2: slide coordinate 0 to `(3*j + 1)*r` while coordinate 1 stays at `(3*j + 1)*r`
  let C2 : Fin m → C(unitInterval, Fin n → ℝ) := fun j =>
    ⟨fun s i =>
       if i = i0 then (1 - (s : ℝ)) * c j i0 + (s : ℝ) * ((3 * (j.1 : ℝ) + 1) * r)
       else if i = i1 then (3 * (j.1 : ℝ) + 1) * r
       else c j i,
     continuous_pi fun i => by
       split_ifs
       · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
           (continuous_subtype_val.mul continuous_const)
       · exact continuous_const
       · exact continuous_const⟩
  have h2d : ∀ s j k, j ≠ k → 2 * r ≤ supDist (C2 j s) (C2 k s) := fun s j k hjk => by
    have h1 : 2 * r ≤ |C2 j s i1 - C2 k s i1| := by
      simpa [C2, h10] using hsep_idx j k hjk
    exact le_trans h1 (Finset.le_sup' (fun i => |C2 j s i - C2 k s i|) (Finset.mem_univ i1))
  have h2b : ∀ s j i, |C2 j s i| + r ≤ R' := fun s j i => by
    dsimp only [C2, ContinuousMap.coe_mk]; split_ifs
    · have ha : |c j i0| + r ≤ R' := le_trans (hbd j i0) hR_le
      have hb : |(3 * (j.1 : ℝ) + 1) * r| + r ≤ R' := by
        rw [abs_of_nonneg (by positivity)]; have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
        nlinarith
      have htri : |(1 - (s : ℝ)) * c j i0 + (s : ℝ) * ((3 * (j.1 : ℝ) + 1) * r)| ≤
          (1 - (s : ℝ)) * |c j i0| + (s : ℝ) * |(3 * (j.1 : ℝ) + 1) * r| := by
        calc _ ≤ |(1 - (s : ℝ)) * c j i0| + |(s : ℝ) * ((3 * (j.1 : ℝ) + 1) * r)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [s.2.2]), abs_of_nonneg s.2.1]
      nlinarith [s.2.1, s.2.2]
    · rw [abs_of_nonneg (by positivity)]
      have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
      nlinarith
    · exact le_trans (hbd j i) hR_le
  have hstep2 := @Quotient.sound _ (cubeSetoid n X x₀) _ _ (placeCubes_rel_of_path r R' hR'_pos C2 g h2d h2b)
  -- Phase 3: slide coordinates `i ≠ i0` to `0` while coordinate 0 stays at `(3*j + 1)*r`
  let C3 : Fin m → C(unitInterval, Fin n → ℝ) := fun j =>
    ⟨fun s i =>
       if i = i0 then (3 * (j.1 : ℝ) + 1) * r
       else (1 - (s : ℝ)) * C2 j 1 i,
     continuous_pi fun i => by
       split_ifs
       · exact continuous_const
       · exact (continuous_const.sub continuous_subtype_val).mul continuous_const⟩
  have h3d : ∀ s j k, j ≠ k → 2 * r ≤ supDist (C3 j s) (C3 k s) := fun s j k hjk => by
    have h0 : 2 * r ≤ |C3 j s i0 - C3 k s i0| := by
      simpa [C3] using hsep_idx j k hjk
    exact le_trans h0 (Finset.le_sup' (fun i => |C3 j s i - C3 k s i|) (Finset.mem_univ i0))
  have h3b : ∀ s j i, |C3 j s i| + r ≤ R' := fun s j i => by
    dsimp only [C3, ContinuousMap.coe_mk]; split_ifs with hi
    · rw [abs_of_nonneg (by positivity)]
      have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
      nlinarith
    · have hb : |C2 j 1 i| + r ≤ R' := by
        dsimp only [C2, ContinuousMap.coe_mk]; rw [if_neg hi]; split_ifs
        · rw [abs_of_nonneg (by positivity)]
          have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
          nlinarith
        · exact le_trans (hbd j i) hR_le
      rw [abs_mul, abs_of_nonneg (by linarith [s.2.2])]
      have hrle : r ≤ R' := by linarith [show r ≤ (3 * (m : ℝ) + 1) * r by nlinarith]
      nlinarith [s.2.1, s.2.2, abs_nonneg (C2 j 1 i)]
  have hstep3 := @Quotient.sound _ (cubeSetoid n X x₀) _ _ (placeCubes_rel_of_path r R' hR'_pos C3 g h3d h3b)
  have heq01 : (fun j => C1 j 0) = c := by
    funext j i; change (if i = i1 then (1 - (0 : ℝ)) * c j i1 + 0 * ((3 * (j.1 : ℝ) + 1) * r) else c j i) = c j i
    split_ifs with h
    · subst h; ring
    · rfl
  have heq12 : (fun j => C1 j 1) = (fun j => C2 j 0) := by
    funext j i
    change (if i = i1 then (1 - (1 : ℝ)) * c j i1 + 1 * ((3 * (j.1 : ℝ) + 1) * r) else c j i) =
           (if i = i0 then (1 - (0 : ℝ)) * c j i0 + 0 * ((3 * (j.1 : ℝ) + 1) * r)
            else if i = i1 then (3 * (j.1 : ℝ) + 1) * r else c j i)
    by_cases h0 : i = i0
    · rw [if_neg (by rw [h0]; exact h10.symm), if_pos h0, h0]; ring
    · rw [if_neg h0]; split_ifs <;> ring
  have heq23 : (fun j => C2 j 1) = (fun j => C3 j 0) := by
    funext j i
    change (if i = i0 then (1 - (1 : ℝ)) * c j i0 + 1 * ((3 * (j.1 : ℝ) + 1) * r)
            else if i = i1 then (3 * (j.1 : ℝ) + 1) * r else c j i) =
           (if i = i0 then (3 * (j.1 : ℝ) + 1) * r else (1 - (0 : ℝ)) * C2 j 1 i)
    by_cases h0 : i = i0
    · rw [if_pos h0, if_pos h0]; ring
    · rw [if_neg h0, if_neg h0]; dsimp only [C2, ContinuousMap.coe_mk]; rw [if_neg h0]; split_ifs <;> ring
  have heq3L : (fun j => C3 j 1) = lineCenters n m r := by
    funext j i
    change (if i = i0 then (3 * (j.1 : ℝ) + 1) * r else (1 - (1 : ℝ)) * C2 j 1 i) =
           (if i.1 = 0 then (3 * (j.1 : ℝ) + 1) * r else 0)
    by_cases hi : i.1 = 0
    · have : i = i0 := Fin.ext hi; rw [if_pos this, if_pos hi]
    · have : i ≠ i0 := fun h => hi (by rw [h]); rw [if_neg this, if_neg hi]; ring
  rw [hstep0]
  have h1 : piMk (ofSupport R' hR'_pos ⟨placeCubesFun r c g, continuous_placeCubesFun r c g hdisj0⟩
      (fun _ hy => placeCubes_eq_outside_radius r R' c g (fun j i => le_trans (hbd j i) hR_le) hy)) =
      piMk (ofSupport R' hR'_pos ⟨placeCubesFun r (fun j => C1 j 0) g, continuous_placeCubesFun r _ g (h1d 0)⟩
      (fun _ hy => placeCubes_eq_outside_radius r R' _ g (h1b 0) hy)) := by
    congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x; dsimp only [ofSupport, ContinuousMap.coe_mk]; rw [heq01]
  have h2 : piMk (ofSupport R' hR'_pos ⟨placeCubesFun r (fun j => C1 j 1) g, continuous_placeCubesFun r _ g (h1d 1)⟩
      (fun _ hy => placeCubes_eq_outside_radius r R' _ g (h1b 1) hy)) =
      piMk (ofSupport R' hR'_pos ⟨placeCubesFun r (fun j => C2 j 0) g, continuous_placeCubesFun r _ g (h2d 0)⟩
      (fun _ hy => placeCubes_eq_outside_radius r R' _ g (h2b 0) hy)) := by
    congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x; dsimp only [ofSupport, ContinuousMap.coe_mk]; rw [heq12]
  have h3 : piMk (ofSupport R' hR'_pos ⟨placeCubesFun r (fun j => C2 j 1) g, continuous_placeCubesFun r _ g (h2d 1)⟩
      (fun _ hy => placeCubes_eq_outside_radius r R' _ g (h2b 1) hy)) =
      piMk (ofSupport R' hR'_pos ⟨placeCubesFun r (fun j => C3 j 0) g, continuous_placeCubesFun r _ g (h3d 0)⟩
      (fun _ hy => placeCubes_eq_outside_radius r R' _ g (h3b 0) hy)) := by
    congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x; dsimp only [ofSupport, ContinuousMap.coe_mk]; rw [heq23]
  have h4 : piMk (ofSupport R' hR'_pos ⟨placeCubesFun r (fun j => C3 j 1) g, continuous_placeCubesFun r _ g (h3d 1)⟩
      (fun _ hy => placeCubes_eq_outside_radius r R' _ g (h3b 1) hy)) =
      piMk (ofSupport R' hR'_pos ⟨placeCubesFun r (lineCenters n m r) g,
        continuous_placeCubesFun r _ g (lineCenters_disj (by omega) hr)⟩
        (fun _ hy => placeCubes_eq_outside_radius r R' _ g hline_bd hy)) := by
    congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x; dsimp only [ofSupport, ContinuousMap.coe_mk]; rw [heq3L]
  exact ((((((h1.trans hstep1).trans h2).trans hstep2).trans h3).trans hstep3).trans h4).trans
    (placeCubes_line_sum hn r hr m g R' hR'_pos hline_bd)

/-! ### Box-boundary extension from `PiN k X x₀ = 0` -/

/-- `SimplyConnectedSpace X` implies `PiN 1 X x₀` is trivial. -/
lemma piN_one_eq_zero_of_simplyConnected [SimplyConnectedSpace X] (x₀ : X)
    (f : CubeLoop 1 X x₀) :
    CubeRel f (cubeConst 1 X x₀) := by
  let p : Path x₀ x₀ :=
    { toFun := fun t => f.1 (fun _ => t)
      continuous_toFun := f.1.continuous.comp (continuous_pi fun _ => continuous_id)
      source' := f.2 _ ⟨0, Or.inl rfl⟩
      target' := f.2 _ ⟨0, Or.inr rfl⟩ }
  have hhom : p.Homotopic (Path.refl x₀) := SimplyConnectedSpace.paths_homotopic p (Path.refl x₀)
  rcases hhom with ⟨H⟩
  refine ⟨⟨fun q => H (q.1, q.2 0),
    H.continuous.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))⟩,
    fun x => by
      change H (0, x 0) = f.1 x
      rw [H.apply_zero]; change f.1 (fun _ => x 0) = f.1 x
      congr 1; funext i; rw [Fin.eq_zero i],
    fun x => by
      change H (1, x 0) = x₀
      rw [H.apply_one]; rfl,
    fun s x ⟨i, hi⟩ => by
      rw [Fin.eq_zero i] at hi
      rcases hi with h0 | h1
      · change H (s, x 0) = x₀; rw [h0]; exact (H.prop' s 0 (Set.mem_insert 0 {1})).trans p.source
      · change H (s, x 0) = x₀; rw [h1]; exact (H.prop' s 1 (Set.mem_insert_of_mem 0 rfl)).trans p.target⟩

/-- Given `h : C(boxBdry k, X)` with `h (1, t) = x₀` everywhere on the top face,
    if `PiN k X x₀` is trivial (`k ≥ 1`), then `h` extends to `Box k`. -/
lemma ext_boxBdry_of_piN_eq_zero (k : ℕ) [NeZero k] (x₀ : X)
    (htriv : ∀ f : CubeLoop k X x₀, CubeRel f (cubeConst k X x₀))
    (h : C(boxBdry k, X))
    (htop : ∀ (t : Simp k) (ht : ((1 : unitInterval), t) ∈ boxBdry k), h ⟨(1, t), ht⟩ = x₀) :
    ∃ E : C(Box k, X), ∀ (p : Box k) (hp : p ∈ boxBdry k), E p = h ⟨p, hp⟩ := by
  let e : Simp k ≃ₜ Cube k := simpCubeEquiv k
  let eB : Box k ≃ₜ unitInterval × Cube k := Homeomorph.prodCongr (Homeomorph.refl _) e
  let rC : Cube k → ℝ := fun y =>
    Finset.univ.sup' ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩ (fun i => |(y i : ℝ) - 1 / 2|)
  have hrC_cont : Continuous rC :=
    Continuous.finset_sup'_apply ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩ fun i _ =>
      ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).abs
  have hrC_nn : ∀ y : Cube k, 0 ≤ rC y := fun y =>
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin k => |(y i : ℝ) - 1 / 2|) (Finset.mem_univ ⟨0, NeZero.pos k⟩))
  have hrC_le : ∀ y : Cube k, rC y ≤ 1 / 2 := fun y =>
    Finset.sup'_le _ _ fun i _ => abs_le.mpr ⟨by linarith [(y i).2.1], by linarith [(y i).2.2]⟩
  have hrC_eq_half_iff : ∀ y : Cube k, rC y = 1 / 2 ↔ y ∈ bdryCube k := by
    intro y; constructor
    · intro hhalf
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
        (fun j : Fin k => |(y j : ℝ) - 1 / 2|)
      have hab : |(y i : ℝ) - 1 / 2| = 1 / 2 := by rw [← hi]; exact hhalf
      refine ⟨i, ?_⟩
      rcases eq_or_eq_neg_of_abs_eq hab with hp | hn
      · right; exact Subtype.ext (by change (y i : ℝ) = 1; linarith)
      · left; exact Subtype.ext (by change (y i : ℝ) = 0; linarith)
    · rintro ⟨i, hi⟩
      refine le_antisymm (hrC_le y) ?_
      have hab : |(y i : ℝ) - 1 / 2| = 1 / 2 := by
        rcases hi with h0 | h1
        · rw [h0, Set.Icc.coe_zero]; norm_num
        · rw [h1, Set.Icc.coe_one]; norm_num
      exact hab ▸ Finset.le_sup' (fun j : Fin k => |(y j : ℝ) - 1 / 2|) (Finset.mem_univ i)
  -- Polynomial homeomorphism `ψ : Cube k → ({0} × Cube k) ∪ (I × bdryCube k)`
  let ψs : Cube k → unitInterval := fun u =>
    ⟨max 0 (4 * rC u - 1), ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hrC_le u])⟩⟩
  let ψy : Cube k → Cube k := fun u i =>
    ⟨1 / 2 + (2 / (1 + (ψs u : ℝ))) * ((u i : ℝ) - 1 / 2), by
      have hden_pos : 0 < 1 + (ψs u : ℝ) := by linarith [(ψs u).2.1]
      have hab : |(u i : ℝ) - 1 / 2| ≤ rC u :=
        Finset.le_sup' (fun j : Fin k => |(u j : ℝ) - 1 / 2|) (Finset.mem_univ i)
      have h4r : 4 * rC u ≤ 1 + (ψs u : ℝ) := by
        dsimp only [ψs]; linarith [le_max_right (0 : ℝ) (4 * rC u - 1)]
      have hbound : |(2 / (1 + (ψs u : ℝ))) * ((u i : ℝ) - 1 / 2)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) hden_pos)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
        linarith
      have hpair := abs_le.mp hbound
      exact ⟨by linarith, by linarith⟩⟩
  have hψ_mem : ∀ u : Cube k, (ψs u, e.symm (ψy u)) ∈ boxBdry k := fun u => by
    by_cases hr : rC u ≤ 1 / 4
    · left; apply Subtype.ext
      show max 0 (4 * rC u - 1) = 0
      exact max_eq_left (by linarith)
    · right; right
      rw [← simpCubeEquiv_mem_bdry k, e.apply_symm_apply, ← hrC_eq_half_iff]
      have h1s : 1 + (ψs u : ℝ) = 4 * rC u := by
        dsimp only [ψs]; rw [max_eq_right (by linarith)]; ring
      have hrpos : 0 < rC u := by linarith
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
        (fun j : Fin k => |(u j : ℝ) - 1 / 2|)
      refine le_antisymm (hrC_le _) ?_
      have hval : |(ψy u i : ℝ) - 1 / 2| = 1 / 2 := by
        change |1 / 2 + 2 / (1 + (ψs u : ℝ)) * ((u i : ℝ) - 1 / 2) - 1 / 2| = 1 / 2
        rw [show 1 / 2 + 2 / (1 + (ψs u : ℝ)) * ((u i : ℝ) - 1 / 2) - 1 / 2 =
            (2 / (4 * rC u)) * ((u i : ℝ) - 1 / 2) by rw [h1s]; ring,
            abs_mul, abs_of_pos (by positivity), ← hi]
        have hrc : Finset.univ.sup' ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩ (fun j : Fin k => |(u j : ℝ) - 1 / 2|) = rC u := rfl
        rw [hrc]; field_simp [hrpos.ne']; ring
      exact hval ▸ Finset.le_sup' (fun j : Fin k => |(ψy u j : ℝ) - 1 / 2|) (Finset.mem_univ i)
  have hψs_cont : Continuous ψs :=
    Continuous.subtype_mk (continuous_const.max ((continuous_const.mul hrC_cont).sub continuous_const)) _
  have hψy_cont : Continuous ψy :=
    continuous_pi fun i => Continuous.subtype_mk
      (continuous_const.add ((continuous_const.div (continuous_const.add (continuous_subtype_val.comp hψs_cont))
        (fun u => ne_of_gt (by linarith [(ψs u).2.1] : 0 < 1 + (ψs u : ℝ)))).mul
        ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const))) _
  let fLoop : CubeLoop k X x₀ :=
    ⟨⟨fun u => h ⟨(ψs u, e.symm (ψy u)), hψ_mem u⟩,
      h.continuous.comp (Continuous.subtype_mk (hψs_cont.prodMk (e.symm.continuous.comp hψy_cont)) _)⟩,
     fun u hu => by
       have hr : rC u = 1 / 2 := (hrC_eq_half_iff u).mpr hu
       have hs1 : ψs u = 1 := Subtype.ext (by show max 0 (4 * rC u - 1) = 1; rw [hr]; norm_num)
       have hpair : (ψs u, e.symm (ψy u)) = (1, e.symm (ψy u)) := Prod.ext hs1 rfl
       have htop' := htop (e.symm (ψy u)) (hpair ▸ hψ_mem u)
       convert htop' using 1
       exact congrArg h (Subtype.ext hpair)⟩
  rcases htriv fLoop with ⟨K, hK0, hK1, hKb⟩
  -- Inverse projection from cone apex `(1, 1/2)` to the horn `M(s, y) = max (1 - s) (2 * rC y)`
  let M : unitInterval × Cube k → ℝ := fun q => max (1 - (q.1 : ℝ)) (2 * rC q.2)
  have hM_nn : ∀ q, 0 ≤ M q := fun q => le_trans (by linarith [q.1.2.2]) (le_max_left _ _)
  have hM_le : ∀ q, M q ≤ 1 := fun q => max_le (by linarith [q.1.2.1]) (by linarith [hrC_le q.2])
  have hM_cont : Continuous M :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max (continuous_const.mul (hrC_cont.comp continuous_snd))
  -- Exact polynomial inverse `w(s, y) = 1/2 + ((1 + s)/2) * (y - 1/2)` of `ψ` on the horn!
  let Efun (q : unitInterval × Cube k) : X :=
    if M q = 0 then x₀
    else
      let m := M q
      let qs : ℝ := 1 - (1 - (q.1 : ℝ)) / m
      K (clampI (1 - m), fun i => clampI (1 / 2 + ((1 + qs) / 2) * (((q.2 i : ℝ) - 1 / 2) / m)))
  have hEfun_eq : ∀ q : unitInterval × Cube k, M q ≠ 0 →
      Efun q = K (clampI (1 - M q),
        fun i => clampI (1 / 2 + ((1 + (1 - (1 - (q.1 : ℝ)) / M q)) / 2) * (((q.2 i : ℝ) - 1 / 2) / M q))) :=
    fun q hne => by dsimp only [Efun]; rw [if_neg hne]
  have hEfun_arg_mem : ∀ (q : unitInterval × Cube k), M q ≠ 0 → ∀ i : Fin k,
      0 ≤ 1 / 2 + ((1 + (1 - (1 - (q.1 : ℝ)) / M q)) / 2) * (((q.2 i : ℝ) - 1 / 2) / M q) ∧
      1 / 2 + ((1 + (1 - (1 - (q.1 : ℝ)) / M q)) / 2) * (((q.2 i : ℝ) - 1 / 2) / M q) ≤ 1 := by
    intro q hne i
    have hmpos : 0 < M q := lt_of_le_of_ne (hM_nn q) (Ne.symm hne)
    have hqs0 : 0 ≤ 1 - (1 - (q.1 : ℝ)) / M q := by
      have : (1 - (q.1 : ℝ)) / M q ≤ 1 := (div_le_one hmpos).mpr (le_max_left _ _)
      linarith
    have hqs1 : 1 - (1 - (q.1 : ℝ)) / M q ≤ 1 := by
      have : 0 ≤ (1 - (q.1 : ℝ)) / M q := div_nonneg (by linarith [q.1.2.2]) hmpos.le
      linarith
    have hab1 : |(q.2 i : ℝ) - 1 / 2| ≤ rC q.2 :=
      Finset.le_sup' (fun j : Fin k => |(q.2 j : ℝ) - 1 / 2|) (Finset.mem_univ i)
    have hab2 : |((q.2 i : ℝ) - 1 / 2) / M q| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
      linarith [le_max_right (1 - (q.1 : ℝ)) (2 * rC q.2)]
    have hpair := abs_le.mp hab2
    constructor <;> nlinarith
  have hEfun_cont : Continuous Efun := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hM0 : M q = 0
    · refine continuousAt_def.mpr fun U hU => ?_
      have hEq0 : Efun q = x₀ := by dsimp only [Efun]; rw [if_pos hM0]
      rw [hEq0] at hU
      have hsub : ({(1 : unitInterval)} ×ˢ (Set.univ : Set (Cube k))) ⊆ K ⁻¹' interior U := by
        rintro ⟨t, u⟩ ⟨ht, _⟩
        rw [Set.mem_singleton_iff] at ht; subst ht
        show K (1, u) ∈ interior U
        rw [hK1]; exact mem_interior_iff_mem_nhds.mpr hU
      obtain ⟨V, W, hVo, _, h1V, hUW, hVW⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ
          (isOpen_interior.preimage K.continuous) hsub
      have hmem : (fun p : unitInterval × Cube k => clampI (1 - M p)) ⁻¹' V ∈ nhds q := by
        have hcont : Continuous (fun p : unitInterval × Cube k => clampI (1 - M p)) :=
          continuous_clampI.comp (continuous_const.sub hM_cont)
        refine (hVo.preimage hcont).mem_nhds ?_
        have hcl1 : clampI (1 - M q) = 1 := Subtype.ext (by
          rw [hM0, sub_zero]
          exact clampI_of_mem (by norm_num) (by norm_num))
        exact show clampI (1 - M q) ∈ V by rw [hcl1]; exact h1V rfl
      filter_upwards [hmem] with p hp
      change Efun p ∈ U
      dsimp only [Efun]
      split_ifs
      · exact mem_of_mem_nhds hU
      · exact interior_subset (hVW ⟨hp, hUW (Set.mem_univ _)⟩)
    · have hmpos_q : 0 < M q / 2 := div_pos (lt_of_le_of_ne (hM_nn q) (Ne.symm hM0)) (by norm_num)
      have hmc : Continuous (fun p : unitInterval × Cube k => max (M p) (M q / 2)) :=
        hM_cont.max continuous_const
      have hmc_ne : ∀ p : unitInterval × Cube k, max (M p) (M q / 2) ≠ 0 :=
        fun p => (lt_of_lt_of_le hmpos_q (le_max_right _ _)).ne'
      let Eopen : unitInterval × Cube k → X := fun p =>
        let m := max (M p) (M q / 2)
        K (clampI (1 - M p),
          fun i => clampI (1 / 2 + ((1 + (1 - (1 - (p.1 : ℝ)) / m)) / 2) * (((p.2 i : ℝ) - 1 / 2) / m)))
      have hEopen_cont : Continuous Eopen :=
        K.continuous.comp ((continuous_clampI.comp (continuous_const.sub hM_cont)).prodMk
          (continuous_pi fun i => continuous_clampI.comp (continuous_const.add
            (((continuous_const.add (continuous_const.sub
              ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div hmc hmc_ne))).div_const 2).mul
              (((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub continuous_const).div hmc hmc_ne)))))
      have hmem2 : {p : unitInterval × Cube k | M q / 2 < M p} ∈ nhds q :=
        (isOpen_lt continuous_const hM_cont).mem_nhds (by
          change M q / 2 < M q
          have hpos : 0 < M q := lt_of_le_of_ne (hM_nn q) (Ne.symm hM0)
          linarith)
      have hev : Eopen =ᶠ[nhds q] Efun := by
        filter_upwards [hmem2] with p hp
        have hmp : M p ≠ 0 := (lt_trans hmpos_q hp).ne'
        rw [hEfun_eq p hmp]
        dsimp only [Eopen]
        rw [max_eq_left hp.le]
      exact hEopen_cont.continuousAt.congr hev
  refine ⟨⟨fun p => Efun (eB p), hEfun_cont.comp eB.continuous⟩, fun p hp => ?_⟩
  rcases hp with hs0 | hs1 | hbd
  · -- Bottom face `s = 0`: `M = 1`, `qs = 0`, `qy = e p.2`, `wu = 1/2 + (1/2)*(y - 1/2)`
    have hM1 : M (eB p) = 1 := by
      change max (1 - (p.1 : ℝ)) (2 * rC (e p.2)) = 1
      rw [hs0, Set.Icc.coe_zero, sub_zero]
      exact max_eq_left (by linarith [hrC_le (e p.2)])
    have hMne : M (eB p) ≠ 0 := by linarith
    change Efun (eB p) = h ⟨p, _⟩
    rw [hEfun_eq (eB p) hMne]
    have h0eq : clampI (1 - M (eB p)) = 0 := Subtype.ext (by
      rw [hM1, sub_self, clampI_of_mem (by norm_num) (by norm_num)]; rfl)
    rw [h0eq, hK0]
    dsimp only [fLoop, ContinuousMap.coe_mk]
    congr 1; apply Subtype.ext
    set y : Cube k := e p.2
    set wu : Cube k := fun i => clampI (1 / 2 + ((1 + (1 - (1 - ((eB p).1 : ℝ)) / M (eB p))) / 2) *
        ((((eB p).2 i : ℝ) - 1 / 2) / M (eB p)))
    have hwu_val : ∀ i : Fin k, (wu i : ℝ) = 1 / 2 + ((y i : ℝ) - 1 / 2) / 2 := fun i => by
      have hm := hEfun_arg_mem (eB p) hMne i
      dsimp only [wu]; rw [clampI_of_mem hm.1 hm.2, hM1, show (eB p).1 = 0 from hs0,
        show (eB p).2 = y from rfl, Set.Icc.coe_zero]; ring
    have hwu_r : rC wu ≤ 1 / 4 := Finset.sup'_le _ _ fun i _ => by
      rw [hwu_val i]
      have hab : |(y i : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(y i).2.1], by linarith [(y i).2.2]⟩
      rw [show 1 / 2 + ((y i : ℝ) - 1 / 2) / 2 - 1 / 2 = ((y i : ℝ) - 1 / 2) / 2 by ring, abs_div]
      norm_num; linarith
    apply Prod.ext
    · apply Subtype.ext
      change max 0 (4 * rC wu - 1) = (p.1 : ℝ)
      rw [hs0, Set.Icc.coe_zero, max_eq_left (by linarith)]
    · have hsψ : (ψs wu : ℝ) = 0 := by
        show max 0 (4 * rC wu - 1) = 0; exact max_eq_left (by linarith)
      change e.symm (ψy wu) = p.2
      rw [show ψy wu = y by
        funext i; apply Subtype.ext; dsimp only [ψy]
        rw [hsψ, hwu_val i]; ring]
      exact e.symm_apply_apply p.2
  · -- Top face `s = 1`: `Efun = x₀ = h (1, p.2)`
    have htop' := htop p.2 (Or.inr (Or.inl rfl))
    have heq : p = (1, p.2) := Prod.ext hs1 rfl
    rw [show h ⟨p, Or.inr (Or.inl hs1)⟩ = x₀ by rw [← htop']; exact congrArg h (Subtype.ext heq)]
    change Efun (eB p) = x₀
    by_cases hM0 : M (eB p) = 0
    · dsimp only [Efun]; rw [if_pos hM0]
    · rw [hEfun_eq (eB p) hM0]
      have hmpos : 0 < M (eB p) := lt_of_le_of_ne (hM_nn _) (Ne.symm hM0)
      have hm_eq : M (eB p) = 2 * rC (e p.2) := by
        change max (1 - (p.1 : ℝ)) (2 * rC (e p.2)) = 2 * rC (e p.2)
        rw [hs1, Set.Icc.coe_one, sub_self]
        exact max_eq_right (by linarith [hrC_nn (e p.2)])
      have hqs1 : 1 - (1 - ((eB p).1 : ℝ)) / M (eB p) = 1 := by
        show 1 - (1 - (p.1 : ℝ)) / M (eB p) = 1; rw [hs1, Set.Icc.coe_one]; ring
      refine hKb _ _ ?_
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
        (fun j : Fin k => |(e p.2 j : ℝ) - 1 / 2|)
      have hval : |((e p.2 i : ℝ) - 1 / 2) / M (eB p)| = 1 / 2 := by
        rw [abs_div, abs_of_pos hmpos, hm_eq, ← hi]
        have hrc : Finset.univ.sup' ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
            (fun j : Fin k => |(e p.2 j : ℝ) - 1 / 2|) = rC (e p.2) := rfl
        rw [hrc]
        have hne : rC (e p.2) ≠ 0 := by rw [hm_eq] at hmpos; linarith
        field_simp [hne]
      have hm := hEfun_arg_mem (eB p) hM0 i
      refine ⟨i, ?_⟩
      rcases eq_or_eq_neg_of_abs_eq hval with hp' | hn'
      · right; apply Subtype.ext; rw [clampI_of_mem hm.1 hm.2, hqs1]
        change 1 / 2 + (1 + 1) / 2 * (((e p.2 i : ℝ) - 1 / 2) / M (eB p)) = 1; linarith
      · left; apply Subtype.ext; rw [clampI_of_mem hm.1 hm.2, hqs1]
        change 1 / 2 + (1 + 1) / 2 * (((e p.2 i : ℝ) - 1 / 2) / M (eB p)) = 0; linarith
  · -- Side face `p.2 ∈ bdrySimp k`: `rC (e p.2) = 1/2`, `M = 1`, `qs = p.1`, `qy = e p.2`
    have hr_half : rC (e p.2) = 1 / 2 := (hrC_eq_half_iff (e p.2)).mpr ((simpCubeEquiv_mem_bdry k p.2).mpr hbd)
    have hM1 : M (eB p) = 1 := by
      change max (1 - (p.1 : ℝ)) (2 * rC (e p.2)) = 1
      rw [hr_half, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact max_eq_right (sub_le_self 1 p.1.2.1)
    have hMne : M (eB p) ≠ 0 := by linarith
    change Efun (eB p) = h ⟨p, _⟩
    rw [hEfun_eq (eB p) hMne]
    have h0eq : clampI (1 - M (eB p)) = 0 := Subtype.ext (by
      rw [hM1, sub_self, clampI_of_mem (by norm_num) (by norm_num)]; rfl)
    rw [h0eq, hK0]
    dsimp only [fLoop, ContinuousMap.coe_mk]
    congr 1; apply Subtype.ext
    set y : Cube k := e p.2
    set wu : Cube k := fun i => clampI (1 / 2 + ((1 + (1 - (1 - ((eB p).1 : ℝ)) / M (eB p))) / 2) *
        ((((eB p).2 i : ℝ) - 1 / 2) / M (eB p)))
    have hwu_val : ∀ i : Fin k, (wu i : ℝ) = 1 / 2 + ((1 + (p.1 : ℝ)) / 2) * ((y i : ℝ) - 1 / 2) := fun i => by
      have hm := hEfun_arg_mem (eB p) hMne i
      dsimp only [wu]; rw [clampI_of_mem hm.1 hm.2, hM1, show (eB p).1 = p.1 from rfl,
        show (eB p).2 = y from rfl]; ring
    have hwu_r : rC wu = (1 + (p.1 : ℝ)) / 4 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ => ?_
        rw [hwu_val i]
        have hab : |(y i : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(y i).2.1], by linarith [(y i).2.2]⟩
        rw [show 1 / 2 + (1 + (p.1 : ℝ)) / 2 * ((y i : ℝ) - 1 / 2) - 1 / 2 =
            (1 + (p.1 : ℝ)) / 2 * ((y i : ℝ) - 1 / 2) by ring, abs_mul, abs_of_nonneg (by linarith [p.1.2.1])]
        nlinarith [p.1.2.1]
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
          (fun j : Fin k => |(y j : ℝ) - 1 / 2|)
        have hval : |(wu i : ℝ) - 1 / 2| = (1 + (p.1 : ℝ)) / 4 := by
          rw [hwu_val i, show 1 / 2 + (1 + (p.1 : ℝ)) / 2 * ((y i : ℝ) - 1 / 2) - 1 / 2 =
              (1 + (p.1 : ℝ)) / 2 * ((y i : ℝ) - 1 / 2) by ring,
              abs_mul, abs_of_nonneg (by linarith [p.1.2.1]), ← hi]
          have : Finset.univ.sup' ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
              (fun j : Fin k => |(y j : ℝ) - 1 / 2|) = 1 / 2 := hr_half
          rw [this]; ring
        exact hval ▸ Finset.le_sup' (fun j : Fin k => |(wu j : ℝ) - 1 / 2|) (Finset.mem_univ i)
    apply Prod.ext
    · apply Subtype.ext
      change max 0 (4 * rC wu - 1) = (p.1 : ℝ)
      rw [hwu_r, show 4 * ((1 + (p.1 : ℝ)) / 4) - 1 = (p.1 : ℝ) by ring, max_eq_right p.1.2.1]
    · have hsψ : (ψs wu : ℝ) = (p.1 : ℝ) := by
        show max 0 (4 * rC wu - 1) = (p.1 : ℝ)
        rw [hwu_r, show 4 * ((1 + (p.1 : ℝ)) / 4) - 1 = (p.1 : ℝ) by ring, max_eq_right p.1.2.1]
      change e.symm (ψy wu) = p.2
      rw [show ψy wu = y by
        funext i; apply Subtype.ext; dsimp only [ψy]
        rw [hsψ, hwu_val i]
        field_simp [show 1 + (p.1 : ℝ) ≠ 0 by linarith [p.1.2.1]]; ring]
      exact e.symm_apply_apply p.2

end DisjointCubes

/-! ### Section 4a: Hyperplane sphere `SV`, stereographic frames, and `connect_frames_avoiding` -/

section SphereFrames

variable {X : Type} [TopologicalSpace X]

def dotV {m : ℕ} (u v : Fin m → ℝ) : ℝ := ∑ k : Fin m, u k * v k

noncomputable def nrmV {m : ℕ} (u : Fin m → ℝ) : ℝ := Real.sqrt (dotV u u)

lemma dotV_comm {m : ℕ} (u v : Fin m → ℝ) : dotV u v = dotV v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dotV_self_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ dotV u u :=
  Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)

lemma dotV_self_eq_zero_iff {m : ℕ} (u : Fin m → ℝ) : dotV u u = 0 ↔ u = 0 := by
  constructor
  · intro h; funext k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp h k (Finset.mem_univ k)
    exact mul_self_eq_zero.mp h1
  · rintro rfl; simp [dotV]

lemma dotV_add_left {m : ℕ} (u v w : Fin m → ℝ) : dotV (u + v) w = dotV u w + dotV v w := by
  simp [dotV, add_mul, Finset.sum_add_distrib]

lemma dotV_add_right {m : ℕ} (u v w : Fin m → ℝ) : dotV u (v + w) = dotV u v + dotV u w := by
  simp [dotV, mul_add, Finset.sum_add_distrib]

lemma dotV_sub_left {m : ℕ} (u v w : Fin m → ℝ) : dotV (u - v) w = dotV u w - dotV v w := by
  simp [dotV, sub_mul, Finset.sum_sub_distrib]

lemma dotV_sub_right {m : ℕ} (u v w : Fin m → ℝ) : dotV u (v - w) = dotV u v - dotV u w := by
  simp [dotV, mul_sub, Finset.sum_sub_distrib]

lemma dotV_smul_left {m : ℕ} (a : ℝ) (u v : Fin m → ℝ) : dotV (a • u) v = a * dotV u v := by
  simp [dotV, Finset.mul_sum, mul_assoc]

lemma dotV_smul_right {m : ℕ} (a : ℝ) (u v : Fin m → ℝ) : dotV u (a • v) = a * dotV u v := by
  simp only [dotV, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma dotV_neg_left {m : ℕ} (u v : Fin m → ℝ) : dotV (-u) v = -dotV u v := by
  simp [dotV, Finset.sum_neg_distrib]

lemma dotV_neg_right {m : ℕ} (u v : Fin m → ℝ) : dotV u (-v) = -dotV u v := by
  simp [dotV, Finset.sum_neg_distrib]

lemma dotV_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℝ) (v : Fin m → ℝ) :
    dotV (∑ i ∈ s, f i) v = ∑ i ∈ s, dotV (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotV]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dotV_add_left, ih, Finset.sum_insert ha]

lemma dotV_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (u : Fin m → ℝ) (f : ι → Fin m → ℝ) :
    dotV u (∑ i ∈ s, f i) = ∑ i ∈ s, dotV u (f i) := by
  rw [dotV_comm, dotV_sum_left]; exact Finset.sum_congr rfl fun _ _ => dotV_comm _ _

lemma nrmV_sq {m : ℕ} (u : Fin m → ℝ) : nrmV u ^ 2 = dotV u u :=
  Real.sq_sqrt (dotV_self_nonneg u)

lemma nrmV_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ nrmV u := Real.sqrt_nonneg _

lemma nrmV_eq_zero_iff {m : ℕ} (u : Fin m → ℝ) : nrmV u = 0 ↔ u = 0 := by
  rw [nrmV, Real.sqrt_eq_zero (dotV_self_nonneg u), dotV_self_eq_zero_iff]

lemma nrmV_smul {m : ℕ} (a : ℝ) (u : Fin m → ℝ) : nrmV (a • u) = |a| * nrmV u := by
  unfold nrmV
  rw [dotV_smul_left, dotV_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

lemma continuous_dotV {m : ℕ} : Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) => dotV p.1 p.2) :=
  continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_fst).mul ((continuous_apply k).comp continuous_snd)

lemma continuous_nrmV {m : ℕ} : Continuous (nrmV (m := m)) :=
  Real.continuous_sqrt.comp (continuous_dotV.comp (continuous_id.prodMk continuous_id))

/-- Unit sphere in the zero-sum hyperplane `{v : Fin (n + 2) → ℝ | ∑ v = 0}`. -/
abbrev SV (n : ℕ) : Type :=
  {v : Fin (n + 2) → ℝ // (∑ k : Fin (n + 2), v k = 0) ∧ dotV v v = 1}

noncomputable def baryCoord (n : ℕ) : Fin (n + 2) → ℝ := fun _ => 1 / ((n + 2 : ℕ) : ℝ)

lemma nrmV_sq_sub_of_unit {m : ℕ} {u v : Fin m → ℝ} (hu : dotV u u = 1) (hv : dotV v v = 1) :
    nrmV (u - v) ^ 2 = 2 * (1 - dotV u v) := by
  rw [nrmV_sq, dotV_sub_left, dotV_sub_right, dotV_sub_right, hu, hv, dotV_comm v u]; ring

/-- Explicit radial homeomorphism `bdrySimp (n + 1) ≃ₜ SV n`. -/
noncomputable def bdryToSphere (n : ℕ) : bdrySimp (n + 1) ≃ₜ SV n where
  toFun x :=
    let w : Fin (n + 2) → ℝ := x.1.1 - baryCoord n
    have hwsum : ∑ k : Fin (n + 2), w k = 0 := by
      simp only [w, Pi.sub_apply, baryCoord, Finset.sum_sub_distrib, x.1.2.2,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp; ring
    have hwne : w ≠ 0 := by
      intro h0
      rcases x.2 with ⟨j, hj⟩
      have := congrFun h0 j
      simp only [w, Pi.sub_apply, Pi.zero_apply, baryCoord, hj, zero_sub] at this
      have : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hrpos : 0 < nrmV w := lt_of_le_of_ne (nrmV_nonneg w) (Ne.symm fun h => hwne ((nrmV_eq_zero_iff w).mp h))
    ⟨(nrmV w)⁻¹ • w,
      ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hwsum, mul_zero],
       by rw [dotV_smul_left, dotV_smul_right, ← nrmV_sq]; field_simp⟩⟩
  invFun v :=
    let M : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 2) => -v.1 k)
    have hMpos : 0 < M := by
      by_contra hle; push Not at hle
      have hvnn : ∀ k : Fin (n + 2), 0 ≤ v.1 k := fun k => by
        have := le_trans (Finset.le_sup' (fun j : Fin (n + 2) => -v.1 j) (Finset.mem_univ k)) hle
        linarith
      have hv0 : v.1 = 0 := by
        funext k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hvnn j)).mp v.2.1 k (Finset.mem_univ k)
      have := v.2.2; rw [hv0] at this; simp [dotV] at this
    let t : ℝ := 1 / (((n + 2 : ℕ) : ℝ) * M)
    have htpos : 0 < t := by positivity
    ⟨⟨fun k => 1 / ((n + 2 : ℕ) : ℝ) + t * v.1 k,
      ⟨fun k => by
        have hk : -v.1 k ≤ M := Finset.le_sup' (fun j : Fin (n + 2) => -v.1 j) (Finset.mem_univ k)
        have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have : -t * v.1 k ≤ 1 / ((n + 2 : ℕ) : ℝ) := by
          dsimp only [t]
          rw [show -(1 / (((n + 2 : ℕ) : ℝ) * M)) * v.1 k = (-v.1 k) / (((n + 2 : ℕ) : ℝ) * M) by ring,
              div_le_div_iff₀ (by positivity) hpos]
          nlinarith
        linarith,
       by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, v.2.1, mul_zero, add_zero]
        field_simp⟩⟩,
     by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 2) => -v.1 k)
      refine ⟨j, ?_⟩
      change 1 / ((n + 2 : ℕ) : ℝ) + t * v.1 j = 0
      dsimp only [t]
      have hvj : v.1 j = -M := by linarith
      rw [hvj]; field_simp; ring⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; funext k
    set w : Fin (n + 2) → ℝ := x.1.1 - baryCoord n
    have hwne : w ≠ 0 := by
      intro h0; rcases x.2 with ⟨j, hj⟩
      have := congrFun h0 j; simp only [w, Pi.sub_apply, Pi.zero_apply, baryCoord, hj, zero_sub] at this
      have : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hrpos : 0 < nrmV w := lt_of_le_of_ne (nrmV_nonneg w) (Ne.symm fun h => hwne ((nrmV_eq_zero_iff w).mp h))
    have hM : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j : Fin (n + 2) => -((nrmV w)⁻¹ * w j)) =
        (nrmV w)⁻¹ * (1 / ((n + 2 : ℕ) : ℝ)) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun j _ => ?_
        have hxj : 0 ≤ x.1.1 j := x.1.2.1 j
        have : -w j ≤ 1 / ((n + 2 : ℕ) : ℝ) := by dsimp [w, baryCoord]; linarith
        nlinarith [inv_pos.mpr hrpos]
      · rcases x.2 with ⟨j, hj⟩
        have hwj : -w j = 1 / ((n + 2 : ℕ) : ℝ) := by dsimp [w, baryCoord]; rw [hj]; ring
        have := Finset.le_sup' (fun l : Fin (n + 2) => -((nrmV w)⁻¹ * w l)) (Finset.mem_univ j)
        have hrew : -((nrmV w)⁻¹ * w j) = (nrmV w)⁻¹ * (1 / ((n + 2 : ℕ) : ℝ)) := by rw [← hwj]; ring
        linarith
    change 1 / ((n + 2 : ℕ) : ℝ) +
      1 / (((n + 2 : ℕ) : ℝ) * Finset.univ.sup' _ (fun j => -((nrmV w)⁻¹ * w j))) * ((nrmV w)⁻¹ * w k) = x.1.1 k
    rw [hM]; dsimp only [w, baryCoord]
    have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnr : nrmV w ≠ 0 := hrpos.ne'
    have heq : 1 / ((n + 2 : ℕ) : ℝ) +
        1 / (((n + 2 : ℕ) : ℝ) * ((nrmV w)⁻¹ * (1 / ((n + 2 : ℕ) : ℝ)))) * ((nrmV w)⁻¹ * (x.1.1 k - 1 / ((n + 2 : ℕ) : ℝ))) =
        x.1.1 k := by field_simp [hne, hnr]; ring
    exact heq
  right_inv v := by
    apply Subtype.ext; funext k
    set M : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j : Fin (n + 2) => -v.1 j)
    have hMpos : 0 < M := by
      by_contra hle; push Not at hle
      have hvnn : ∀ j : Fin (n + 2), 0 ≤ v.1 j := fun j => by
        have := le_trans (Finset.le_sup' (fun l : Fin (n + 2) => -v.1 l) (Finset.mem_univ j)) hle
        linarith
      have hv0 : v.1 = 0 := funext fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hvnn l)).mp v.2.1 j (Finset.mem_univ j)
      have := v.2.2; rw [hv0] at this; simp [dotV] at this
    set t : ℝ := 1 / (((n + 2 : ℕ) : ℝ) * M)
    have htpos : 0 < t := by positivity
    have hsub : (fun j : Fin (n + 2) => 1 / ((n + 2 : ℕ) : ℝ) + t * v.1 j) - baryCoord n = t • v.1 := by
      funext j; simp [baryCoord]
    have hnrm : nrmV (t • v.1) = t := by
      rw [nrmV_smul, abs_of_pos htpos, nrmV, v.2.2, Real.sqrt_one, mul_one]
    change (nrmV ((fun j => 1 / ((n + 2 : ℕ) : ℝ) + t * v.1 j) - baryCoord n))⁻¹ *
      (1 / ((n + 2 : ℕ) : ℝ) + t * v.1 k - baryCoord n k) = v.1 k
    rw [hsub, hnrm]; dsimp only [baryCoord]; field_simp; ring
  continuous_toFun := by
    have hw : Continuous (fun x : bdrySimp (n + 1) => x.1.1 - baryCoord n) :=
      (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const
    have hne : ∀ x : bdrySimp (n + 1), nrmV (x.1.1 - baryCoord n) ≠ 0 := fun x h => by
      have h0 := (nrmV_eq_zero_iff _).mp h
      rcases x.2 with ⟨j, hj⟩
      have := congrFun h0 j; simp only [Pi.sub_apply, Pi.zero_apply, baryCoord, hj, zero_sub] at this
      have : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith
    exact Continuous.subtype_mk (((continuous_nrmV.comp hw).inv₀ hne).smul hw) _
  continuous_invFun := by
    have hM : Continuous (fun v : SV n =>
        Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 2) => -v.1 k)) :=
      Continuous.finset_sup'_apply ⟨0, Finset.mem_univ 0⟩ fun k _ =>
        ((continuous_apply k).comp continuous_subtype_val).neg
    have hMne : ∀ v : SV n, ((n + 2 : ℕ) : ℝ) *
        Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 2) => -v.1 k) ≠ 0 := fun v => by
      have hMpos : 0 < Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 2) => -v.1 k) := by
        by_contra hle; push Not at hle
        have hvnn : ∀ j : Fin (n + 2), 0 ≤ v.1 j := fun j => by
          have := le_trans (Finset.le_sup' (fun l : Fin (n + 2) => -v.1 l) (Finset.mem_univ j)) hle
          linarith
        have hv0 : v.1 = 0 := funext fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hvnn l)).mp v.2.1 j (Finset.mem_univ j)
        have := v.2.2; rw [hv0] at this; simp [dotV] at this
      positivity
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun k => ?_) _) _
    exact continuous_const.add ((continuous_const.div (continuous_const.mul hM) hMne).mul
      ((continuous_apply k).comp continuous_subtype_val))

/-- Orthonormal frame for the hyperplane `{v : Fin (n + 2) → ℝ | ∑ v = 0}`. -/
abbrev Frame (n : ℕ) : Type :=
  {e : Fin (n + 1) → Fin (n + 2) → ℝ //
    (∀ i, ∑ k : Fin (n + 2), e i k = 0) ∧
    (∀ i j, dotV (e i) (e j) = if i = j then 1 else 0)}

def pole {n : ℕ} (e : Frame n) : Fin (n + 2) → ℝ := e.1 (Fin.last n)

lemma pole_mem_SV {n : ℕ} (e : Frame n) :
    (∑ k : Fin (n + 2), pole e k = 0) ∧ dotV (pole e) (pole e) = 1 :=
  ⟨e.2.1 (Fin.last n), by simpa [pole] using e.2.2 (Fin.last n) (Fin.last n)⟩

/-- Stereographic projection `SV n \ {pole e} → ℝⁿ`. -/
noncomputable def stereoTo {n : ℕ} (e : Frame n) (v : Fin (n + 2) → ℝ) : Fin n → ℝ :=
  fun i => dotV v (e.1 i.castSucc) / (1 - dotV v (pole e))

/-- Inverse stereographic projection `ℝⁿ → SV n`. -/
noncomputable def stereoInv {n : ℕ} (e : Frame n) (y : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  let s := dotV y y
  (∑ i : Fin n, (2 * y i / (1 + s)) • e.1 i.castSucc) + ((s - 1) / (1 + s)) • pole e

lemma stereoInv_mem_SV {n : ℕ} (e : Frame n) (y : Fin n → ℝ) :
    (∑ k : Fin (n + 2), stereoInv e y k = 0) ∧ dotV (stereoInv e y) (stereoInv e y) = 1 := by
  set s := dotV y y
  have hs_pos : 0 < 1 + s := by linarith [dotV_self_nonneg y]
  constructor
  · dsimp only [stereoInv]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have h1 : ∑ i : Fin n, ∑ k : Fin (n + 2), 2 * y i / (1 + s) * e.1 i.castSucc k = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, e.2.1 i.castSucc, mul_zero]
    have h2 : ∑ k : Fin (n + 2), (s - 1) / (1 + s) * pole e k = 0 := by
      rw [← Finset.mul_sum, show ∑ k, pole e k = 0 from e.2.1 (Fin.last n), mul_zero]
    rw [h1, h2, add_zero]
  · dsimp only [stereoInv]
    have hdot_ep : ∀ i : Fin n, dotV (e.1 i.castSucc) (pole e) = 0 := fun i => by
      dsimp only [pole]; rw [e.2.2]; simp [Fin.castSucc_ne_last]
    have hsum_pp : dotV (pole e) (pole e) = 1 := (pole_mem_SV e).2
    rw [dotV_add_left, dotV_add_right, dotV_add_right,
      dotV_sum_left, dotV_sum_left, dotV_sum_right,
      dotV_smul_left, dotV_smul_right, hsum_pp, mul_one]
    have hcross : ∑ i : Fin n, dotV ((2 * y i / (1 + s)) • e.1 i.castSucc) (((s - 1) / (1 + s)) • pole e) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [dotV_smul_left, dotV_smul_right, hdot_ep i, mul_zero, mul_zero]
    have hcross2 : ∑ i : Fin n, dotV (((s - 1) / (1 + s)) • pole e) ((2 * y i / (1 + s)) • e.1 i.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [dotV_smul_left, dotV_smul_right, dotV_comm, hdot_ep i, mul_zero, mul_zero]
    have hdiag : ∑ i : Fin n, dotV ((2 * y i / (1 + s)) • e.1 i.castSucc)
        (∑ j : Fin n, (2 * y j / (1 + s)) • e.1 j.castSucc) = 4 * s / (1 + s) ^ 2 := by
      have hterm : ∀ i : Fin n, dotV ((2 * y i / (1 + s)) • e.1 i.castSucc)
          (∑ j : Fin n, (2 * y j / (1 + s)) • e.1 j.castSucc) = 4 * (y i * y i) / (1 + s) ^ 2 := fun i => by
        rw [dotV_sum_right, Finset.sum_eq_single i]
        · rw [dotV_smul_left, dotV_smul_right, e.2.2 i.castSucc i.castSucc, if_pos rfl]
          field_simp [hs_pos.ne']; ring
        · intro j _ hji
          rw [dotV_smul_left, dotV_smul_right, e.2.2 i.castSucc j.castSucc,
            if_neg (Fin.castSucc_inj.not.mpr hji.symm)]; ring
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div, ← Finset.mul_sum]; rfl
    rw [hdiag, hcross, hcross2]; dsimp only [s]
    have hs_pos' : 0 < 1 + dotV y y := hs_pos
    field_simp [hs_pos'.ne']; ring

lemma stereoInv_dot_pole {n : ℕ} (e : Frame n) (y : Fin n → ℝ) :
    dotV (stereoInv e y) (pole e) = (dotV y y - 1) / (1 + dotV y y) := by
  dsimp only [stereoInv]
  rw [dotV_add_left, dotV_sum_left, dotV_smul_left, (pole_mem_SV e).2, mul_one]
  have : ∑ i : Fin n, dotV ((2 * y i / (1 + dotV y y)) • e.1 i.castSucc) (pole e) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [dotV_smul_left]; dsimp only [pole]; rw [e.2.2, if_neg (Fin.castSucc_ne_last i), mul_zero]
  rw [this, zero_add]

lemma stereoInv_ne_pole {n : ℕ} (e : Frame n) (y : Fin n → ℝ) :
    stereoInv e y ≠ pole e := by
  intro h
  have hd := congrArg (fun v => dotV v (pole e)) h
  rw [stereoInv_dot_pole, (pole_mem_SV e).2] at hd
  have hpos : 0 < 1 + dotV y y := by linarith [dotV_self_nonneg y]
  rw [div_eq_iff hpos.ne'] at hd; linarith

lemma stereoInv_dist_pole_sq {n : ℕ} (e : Frame n) (y : Fin n → ℝ) :
    nrmV (stereoInv e y - pole e) ^ 2 = 4 / (1 + dotV y y) := by
  rw [nrmV_sq_sub_of_unit (stereoInv_mem_SV e y).2 (pole_mem_SV e).2, stereoInv_dot_pole]
  have hpos : 0 < 1 + dotV y y := by linarith [dotV_self_nonneg y]
  field_simp; ring

lemma stereoTo_stereoInv {n : ℕ} (e : Frame n) (y : Fin n → ℝ) :
    stereoTo e (stereoInv e y) = y := by
  funext i
  dsimp only [stereoTo]
  rw [stereoInv_dot_pole]
  have hpos : 0 < 1 + dotV y y := by linarith [dotV_self_nonneg y]
  have hnum : dotV (stereoInv e y) (e.1 i.castSucc) = 2 * y i / (1 + dotV y y) := by
    dsimp only [stereoInv]
    rw [dotV_add_left, dotV_sum_left, dotV_smul_left,
      show dotV (pole e) (e.1 i.castSucc) = 0 by dsimp [pole]; rw [e.2.2, if_neg (Fin.castSucc_ne_last i).symm],
      mul_zero, add_zero, Finset.sum_eq_single i]
    · rw [dotV_smul_left, e.2.2, if_pos rfl, mul_one]
    · intro j _ hji; rw [dotV_smul_left, e.2.2, if_neg (Fin.castSucc_inj.not.mpr hji), mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hnum]; field_simp; ring

lemma continuous_stereoInv {n : ℕ} :
    Continuous (fun p : Frame n × (Fin n → ℝ) => stereoInv p.1 p.2) := by
  have hs : Continuous (fun p : Frame n × (Fin n → ℝ) => dotV p.2 p.2) :=
    continuous_dotV.comp (continuous_snd.prodMk continuous_snd)
  have hden : ∀ p : Frame n × (Fin n → ℝ), 1 + dotV p.2 p.2 ≠ 0 := fun p => by
    linarith [dotV_self_nonneg p.2]
  refine continuous_pi fun k => ?_
  simp only [stereoInv, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Continuous.add (continuous_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => ?_)) ?_
  · exact (((continuous_const (y := (2 : ℝ))).mul ((continuous_apply i).comp continuous_snd)).div
      ((continuous_const (y := (1 : ℝ))).add hs) hden).mul
      ((continuous_apply k).comp ((continuous_apply i.castSucc).comp (continuous_subtype_val.comp continuous_fst)))
  · exact ((hs.sub (continuous_const (y := (1 : ℝ)))).div ((continuous_const (y := (1 : ℝ))).add hs) hden).mul
      ((continuous_apply k).comp ((continuous_apply (Fin.last n)).comp (continuous_subtype_val.comp continuous_fst)))

/-- Permutation action on `Frame n` and `SV n` (preserves `stereoTo` and `stereoInv` identically!). -/
def permVec {n : ℕ} (T : Equiv.Perm (Fin (n + 2))) (v : Fin (n + 2) → ℝ) : Fin (n + 2) → ℝ :=
  fun k => v (T.symm k)

lemma dotV_permVec {n : ℕ} (T : Equiv.Perm (Fin (n + 2))) (u v : Fin (n + 2) → ℝ) :
    dotV (permVec T u) (permVec T v) = dotV u v :=
  Equiv.sum_comp T.symm (fun k => u k * v k)

def permFrame {n : ℕ} (T : Equiv.Perm (Fin (n + 2))) (e : Frame n) : Frame n :=
  ⟨fun i => permVec T (e.1 i),
   ⟨fun i => by dsimp only [permVec]; rw [Equiv.sum_comp T.symm]; exact e.2.1 i,
    fun i j => by rw [dotV_permVec]; exact e.2.2 i j⟩⟩

lemma stereoInv_permFrame {n : ℕ} (T : Equiv.Perm (Fin (n + 2))) (e : Frame n) (y : Fin n → ℝ) :
    stereoInv (permFrame T e) y = permVec T (stereoInv e y) := by
  funext k; simp [stereoInv, permFrame, permVec, pole]

/-- Flip sign of basis vector `e 0` (negates coordinate `0` of stereographic projection). -/
def refl0Frame {n : ℕ} [NeZero n] (e : Frame n) : Frame n :=
  ⟨fun i => if i.1 = 0 then -e.1 i else e.1 i,
   ⟨fun i => by
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte, Pi.neg_apply, Finset.sum_neg_distrib, e.2.1 i, neg_zero]
      · simp only [hi, ↓reduceIte, e.2.1 i],
    fun i j => by
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · simp only [hi, hj, ↓reduceIte, dotV_neg_left, dotV_neg_right, neg_neg, e.2.2]
      · have hne : i ≠ j := fun h => hj (by rw [← h]; exact hi)
        simp only [hi, hj, ↓reduceIte, dotV_neg_left, e.2.2, if_neg hne, neg_zero]
      · have hne : i ≠ j := fun h => hi (by rw [h]; exact hj)
        simp only [hi, hj, ↓reduceIte, dotV_neg_right, e.2.2, if_neg hne, neg_zero]
      · simp only [hi, hj, ↓reduceIte, e.2.2]⟩⟩

lemma stereoInv_refl0Frame {n : ℕ} [NeZero n] (e : Frame n) (y : Fin n → ℝ) :
    stereoInv (refl0Frame e) y = stereoInv e (fun i => if i.1 = 0 then -y i else y i) := by
  have hs : dotV (fun i : Fin n => if i.1 = 0 then -y i else y i)
      (fun i : Fin n => if i.1 = 0 then -y i else y i) = dotV y y := by
    dsimp only [dotV]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring
  have hpole : pole (refl0Frame e) = pole e := by
    dsimp [pole, refl0Frame]; rw [if_neg (NeZero.ne n)]
  dsimp only [stereoInv]; rw [hs, hpole]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [refl0Frame]; simp only [Fin.val_castSucc]
  split_ifs
  · funext k; simp; ring
  · rfl

/-! ### 2-plane rotations `rot2`, orientation `orient`, and `connect_frames_avoiding` -/

/-- Planar rotation by angle `θ` in `span(u, v)` for orthonormal `u, v`. -/
noncomputable def rot2 {m : ℕ} (u v : Fin m → ℝ) (θ : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  x + ((Real.cos θ - 1) * dotV x u - Real.sin θ * dotV x v) • u +
      ((Real.cos θ - 1) * dotV x v + Real.sin θ * dotV x u) • v

lemma rot2_zero {m : ℕ} (u v : Fin m → ℝ) (x : Fin m → ℝ) : rot2 u v 0 x = x := by
  simp [rot2]

lemma rot2_sum_zero {m : ℕ} {u v x : Fin m → ℝ}
    (hu : ∑ k, u k = 0) (hv : ∑ k, v k = 0) (hx : ∑ k, x k = 0) (θ : ℝ) :
    ∑ k, rot2 u v θ x k = 0 := by
  simp only [rot2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, hu, hv, mul_zero, add_zero]

lemma rot2_dot {m : ℕ} {u v : Fin m → ℝ}
    (huu : dotV u u = 1) (hvv : dotV v v = 1) (huv : dotV u v = 0)
    (θ : ℝ) (x y : Fin m → ℝ) :
    dotV (rot2 u v θ x) (rot2 u v θ y) = dotV x y := by
  dsimp only [rot2]
  have hvu : dotV v u = 0 := by rw [dotV_comm, huv]
  simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
    huu, hvv, huv, hvu, dotV_comm u y, dotV_comm v y]
  linear_combination (dotV x u * dotV y u + dotV x v * dotV y v) * Real.sin_sq_add_cos_sq θ

noncomputable def rot2Frame {n : ℕ} {u v : Fin (n + 2) → ℝ}
    (hu : ∑ k, u k = 0) (hv : ∑ k, v k = 0)
    (huu : dotV u u = 1) (hvv : dotV v v = 1) (huv : dotV u v = 0)
    (θ : ℝ) (e : Frame n) : Frame n :=
  ⟨fun i => rot2 u v θ (e.1 i),
   ⟨fun i => rot2_sum_zero hu hv (e.2.1 i) θ,
    fun i j => by rw [rot2_dot huu hvv huv]; exact e.2.2 i j⟩⟩

lemma continuous_rot2Frame {n : ℕ} {u v : Fin (n + 2) → ℝ}
    (hu : ∑ k, u k = 0) (hv : ∑ k, v k = 0)
    (huu : dotV u u = 1) (hvv : dotV v v = 1) (huv : dotV u v = 0)
    (e : Frame n) : Continuous (fun θ : ℝ => rot2Frame hu hv huu hvv huv θ e) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun k => by
    dsimp only [rot2Frame, rot2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (continuous_const.add (((Real.continuous_cos.sub continuous_const).mul continuous_const |>.sub
      (Real.continuous_sin.mul continuous_const)).mul continuous_const)).add
      (((Real.continuous_cos.sub continuous_const).mul continuous_const |>.add
        (Real.continuous_sin.mul continuous_const)).mul continuous_const)) _

/-- Unit normal vector to the hyperplane `{∑ v = 0}`. -/
noncomputable def normalVec (n : ℕ) : Fin (n + 2) → ℝ :=
  fun _ => 1 / Real.sqrt ((n + 2 : ℕ) : ℝ)

/-- Orientation determinant of a `Frame n` (values in `{-1, +1}`). -/
noncomputable def frameMat {n : ℕ} (e : Frame n) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  fun i => Fin.snoc (α := fun _ => Fin (n + 2) → ℝ) e.1 (normalVec n) i

noncomputable def orient {n : ℕ} (e : Frame n) : ℝ := (frameMat e).det

lemma frameMat_mul_transpose {n : ℕ} (e : Frame n) :
    frameMat e * (frameMat e).transpose = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  change dotV (Fin.snoc (α := fun _ => Fin (n + 2) → ℝ) e.1 (normalVec n) i)
    (Fin.snoc (α := fun _ => Fin (n + 2) → ℝ) e.1 (normalVec n) j) = if i = j then 1 else 0
  have hn_dot : dotV (normalVec n) (normalVec n) = 1 := by
    dsimp only [dotV, normalVec]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← sq, div_pow, one_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  have he_dot : ∀ a : Fin (n + 1), dotV (e.1 a) (normalVec n) = 0 := fun a => by
    dsimp only [dotV, normalVec]; rw [← Finset.sum_mul, e.2.1 a, zero_mul]
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp only [Fin.snoc_last, ↓reduceIte, hn_dot]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last b).symm]
      rw [dotV_comm]; exact he_dot b
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, if_neg (Fin.castSucc_ne_last a), he_dot a]
    · simp only [Fin.snoc_castSucc, Fin.castSucc_inj, e.2.2 a b]

lemma orient_sq_eq_one {n : ℕ} (e : Frame n) : orient e ^ 2 = 1 := by
  have h := congrArg Matrix.det (frameMat_mul_transpose e)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  exact h

lemma orient_eq_or_neg_one {n : ℕ} (e : Frame n) : orient e = 1 ∨ orient e = -1 :=
  sq_eq_one_iff.mp (orient_sq_eq_one e)

lemma continuous_orient {n : ℕ} : Continuous (orient (n := n)) := by
  unfold orient
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun k => ?_)
  refine Fin.lastCases ?_ (fun a => ?_) i
  · change Continuous (fun e : Frame n => Fin.snoc (α := fun _ => Fin (n + 2) → ℝ) e.1 (normalVec n) (Fin.last (n + 1)) k)
    simp only [Fin.snoc_last]; exact continuous_const
  · change Continuous (fun e : Frame n => Fin.snoc (α := fun _ => Fin (n + 2) → ℝ) e.1 (normalVec n) a.castSucc k)
    simp only [Fin.snoc_castSucc]; exact (continuous_apply k).comp ((continuous_apply a).comp continuous_subtype_val)

lemma orient_eq_of_path {n : ℕ} (γ : C(unitInterval, Frame n)) :
    orient (γ 0) = orient (γ 1) := by
  let g : unitInterval → ℝ := fun s => orient (γ s)
  have hg : Continuous g := continuous_orient.comp γ.continuous
  have hpm : ∀ s, g s = 1 ∨ g s = -1 := fun s => orient_eq_or_neg_one (γ s)
  by_contra hne
  have h0 : g 0 = 1 ∨ g 0 = -1 := hpm 0
  have h1 : g 1 = 1 ∨ g 1 = -1 := hpm 1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact hne (h0.trans h1.symm)
  · have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by constructor <;> linarith
    obtain ⟨s, hs⟩ := intermediate_value_Icc' (show (0 : unitInterval) ≤ 1 by exact zero_le_one) hg.continuousOn hmem
    rcases hpm s with h | h <;> linarith [hs]
  · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by constructor <;> linarith
    obtain ⟨s, hs⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 by exact zero_le_one) hg.continuousOn hmem
    rcases hpm s with h | h <;> linarith [hs]
  · exact hne (h0.trans h1.symm)

lemma orient_refl0Frame {n : ℕ} [NeZero n] (e : Frame n) :
    orient (refl0Frame e) = -orient e := by
  unfold orient
  let i0 : Fin (n + 2) := ⟨0, by omega⟩
  have hmat : frameMat (refl0Frame e) = (frameMat e).updateRow i0 (-frameMat e i0) := by
    ext i k
    refine Fin.lastCases ?_ (fun a => ?_) i
    · have hne : Fin.last (n + 1) ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0] at this
      rw [Matrix.updateRow_ne hne]; simp [frameMat]
    · by_cases ha : a.1 = 0
      · have heq : a.castSucc = i0 := Fin.ext ha
        rw [heq, Matrix.updateRow_self]
        simp only [frameMat, ← heq, Fin.snoc_castSucc, refl0Frame, ha, ↓reduceIte]
      · have hne : a.castSucc ≠ i0 := fun h => ha (by simpa [i0] using congrArg Fin.val h)
        have ha' : a ≠ 0 := fun h => ha (by rw [h]; rfl)
        rw [Matrix.updateRow_ne hne]; simp [frameMat, refl0Frame, ha']
  rw [hmat, show -frameMat e i0 = (-1 : ℝ) • frameMat e i0 by simp, Matrix.det_updateRow_smul]
  simp [Matrix.updateRow_eq_self]

lemma orient_permFrame_swap {n : ℕ} (j : Fin (n + 1)) (e : Frame n) :
    orient (permFrame (Equiv.swap j.castSucc j.succ) e) = -orient e := by
  unfold orient
  set T := Equiv.swap j.castSucc j.succ
  have hne : j.castSucc ≠ j.succ := fun h => by have := congrArg Fin.val h; simp at this
  have hmat : frameMat (permFrame T e) = (frameMat e).submatrix id T.symm := by
    ext i k; dsimp only [frameMat, Matrix.submatrix_apply, id_eq]
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp [normalVec]
    · simp [permFrame, permVec]
  rw [hmat, Matrix.det_permute' T.symm (frameMat e)]
  have hsign : Equiv.Perm.sign T.symm = -1 := by
    rw [Equiv.Perm.sign_symm, Equiv.Perm.sign_swap hne]
  rw [hsign]; simp

lemma orient_permFrame_swap_refl0 {n : ℕ} [NeZero n] (j : Fin (n + 1)) (e : Frame n) :
    orient (permFrame (Equiv.swap j.castSucc j.succ) (refl0Frame e)) = orient e := by
  rw [orient_permFrame_swap, orient_refl0Frame, neg_neg]

end SphereFrames

/-! ### Section 4b: `connect_frames_avoiding`, `stdFrame`, `shrinkFace`, and `simplex_boundary_sum_eq_zero` -/

section SimplicialBoundary

variable {X : Type} [TopologicalSpace X]

/-- Construct a `Frame n` from a pole `p ∈ SV n` and any orthonormal basis of `p⊥`
    inside the zero-sum hyperplane `{v : Fin (n + 2) → ℝ | ∑ v = 0}`. -/
lemma exists_frame_with_pole {n : ℕ} (p : Fin (n + 2) → ℝ)
    (hp_sum : ∑ k, p k = 0) (hp_unit : dotV p p = 1) :
    ∃ e : Frame n, pole e = p := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let toE : (Fin (n + 2) → ℝ) → E := fun v => (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm v
  let fromE : E → (Fin (n + 2) → ℝ) := fun v => WithLp.equiv 2 (Fin (n + 2) → ℝ) v
  have hdot : ∀ u v : Fin (n + 2) → ℝ, @inner ℝ E _ (toE u) (toE v) = dotV u v := fun u v => by
    simp only [toE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotV, star_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let S : Submodule ℝ E :=
    (Submodule.span ℝ {toE (normalVec n), toE p})ᗮ
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ {toE (normalVec n), toE p}) ≤ 2 := by
    classical
    let F : Finset E := {toE (normalVec n), toE p}
    have hset : ({toE (normalVec n), toE p} : Set E) = (F : Set E) := by simp [F]
    rw [hset]
    refine le_trans (finrank_span_le_card (F : Set E)) ?_
    have hcard : F.card ≤ ({toE p} : Finset E).card + 1 := Finset.card_insert_le _ _
    simp only [Finset.card_singleton] at hcard
    change (F : Set E).toFinset.card ≤ 2
    rw [Finset.toFinset_coe]; omega
  have hdim_E : Module.finrank ℝ E = n + 2 := by simp [E]
  have hdim_S : n ≤ Module.finrank ℝ S := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {toE (normalVec n), toE p})
    change Module.finrank ℝ _ + Module.finrank ℝ S = Module.finrank ℝ E at hsum
    omega
  let B := stdOrthonormalBasis ℝ S
  let b : Fin n → Fin (n + 2) → ℝ := fun i =>
    fromE (B (Fin.castLE hdim_S i)).1
  have hb_sum : ∀ i : Fin n, ∑ k, b i k = 0 := fun i => by
    have hmem : (B (Fin.castLE hdim_S i)).1 ∈ (Submodule.span ℝ {toE (normalVec n), toE p})ᗮ :=
      (B (Fin.castLE hdim_S i)).2
    have h0 : @inner ℝ E _ (toE (normalVec n)) (B (Fin.castLE hdim_S i)).1 = 0 :=
      hmem _ (Submodule.subset_span (by simp))
    have h1 := hdot (normalVec n) (b i)
    have : toE (b i) = (B (Fin.castLE hdim_S i)).1 := rfl
    rw [this, h0] at h1
    dsimp [dotV, normalVec] at h1
    rw [← Finset.mul_sum] at h1
    have hne : (1 : ℝ) / Real.sqrt ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1.symm).resolve_left hne
  have hb_p : ∀ i : Fin n, dotV (b i) p = 0 := fun i => by
    have hmem := (B (Fin.castLE hdim_S i)).2
    have h0 : @inner ℝ E _ (toE p) (B (Fin.castLE hdim_S i)).1 = 0 :=
      hmem _ (Submodule.subset_span (by simp))
    rw [dotV_comm, ← hdot p (b i)]; exact h0
  have hb_dot : ∀ i j : Fin n, dotV (b i) (b j) = if i = j then 1 else 0 := fun i j => by
    rw [← hdot (b i) (b j)]
    have hB := orthonormal_iff_ite.mp B.orthonormal (Fin.castLE hdim_S i) (Fin.castLE hdim_S j)
    have h1 : @inner ℝ E _ (B (Fin.castLE hdim_S i)).1 (B (Fin.castLE hdim_S j)).1 =
        if Fin.castLE hdim_S i = Fin.castLE hdim_S j then 1 else 0 := hB
    rw [show toE (b i) = (B (Fin.castLE hdim_S i)).1 from rfl,
        show toE (b j) = (B (Fin.castLE hdim_S j)).1 from rfl, h1]
    simp [Fin.castLE_inj]
  refine ⟨⟨Fin.snoc b p, ⟨fun i => ?_, fun i j => ?_⟩⟩, by simp [pole]⟩
  · refine Fin.lastCases ?_ (fun a => ?_) i
    · simpa using hp_sum
    · simpa using hb_sum a
  · refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun c => ?_) j
      · simpa using hp_unit
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last c).symm,
          dotV_comm p (b c), hb_p c]
    · refine Fin.lastCases ?_ (fun c => ?_) j
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, if_neg (Fin.castSucc_ne_last a), hb_p a]
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj, hb_dot a c]

/-- Build a `Frame n` whose pole is `p` and whose `0`-th vector is a prescribed unit `u ∈ p⊥`. -/
lemma exists_frame_with_pole_and_first {n : ℕ} [NeZero n] (p u : Fin (n + 2) → ℝ)
    (hp_sum : ∑ k, p k = 0) (hp_unit : dotV p p = 1)
    (hu_sum : ∑ k, u k = 0) (hu_unit : dotV u u = 1) (hup : dotV u p = 0) :
    ∃ e : Frame n, pole e = p ∧ e.1 ⟨0, by omega⟩ = u := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let toE : (Fin (n + 2) → ℝ) → E := fun v => (WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm v
  let fromE : E → (Fin (n + 2) → ℝ) := fun v => WithLp.equiv 2 (Fin (n + 2) → ℝ) v
  have hdot : ∀ a b : Fin (n + 2) → ℝ, @inner ℝ E _ (toE a) (toE b) = dotV a b := fun a b => by
    simp only [toE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotV, star_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let S : Submodule ℝ E := (Submodule.span ℝ {toE (normalVec n), toE p, toE u})ᗮ
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ ({toE (normalVec n), toE p, toE u} : Set E)) ≤ 3 := by
    classical
    let F : Finset E := {toE (normalVec n), toE p, toE u}
    have hset : ({toE (normalVec n), toE p, toE u} : Set E) = (F : Set E) := by simp [F]
    rw [hset]
    refine le_trans (finrank_span_le_card (F : Set E)) ?_
    have h1 : F.card ≤ ({toE p, toE u} : Finset E).card + 1 := Finset.card_insert_le _ _
    have h2 : ({toE p, toE u} : Finset E).card ≤ ({toE u} : Finset E).card + 1 := Finset.card_insert_le _ _
    simp only [Finset.card_singleton] at h2
    change (F : Set E).toFinset.card ≤ 3
    rw [Finset.toFinset_coe]; omega
  have hdim_E : Module.finrank ℝ E = n + 2 := by simp [E]
  have hdim_S : n - 1 ≤ Module.finrank ℝ S := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {toE (normalVec n), toE p, toE u})
    change Module.finrank ℝ _ + Module.finrank ℝ S = Module.finrank ℝ E at hsum
    omega
  let B := stdOrthonormalBasis ℝ S
  let b : Fin (n - 1) → Fin (n + 2) → ℝ := fun i => fromE (B (Fin.castLE hdim_S i)).1
  have hb_sum : ∀ i, ∑ k, b i k = 0 := fun i => by
    have h0 : @inner ℝ E _ (toE (normalVec n)) (B (Fin.castLE hdim_S i)).1 = 0 :=
      (B (Fin.castLE hdim_S i)).2 _ (Submodule.subset_span (by simp))
    have h1 := hdot (normalVec n) (b i)
    rw [show toE (b i) = (B (Fin.castLE hdim_S i)).1 from rfl, h0] at h1
    dsimp [dotV, normalVec] at h1; rw [← Finset.mul_sum] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
  have hb_p : ∀ i, dotV (b i) p = 0 := fun i => by
    rw [dotV_comm, ← hdot p (b i)]
    exact (B (Fin.castLE hdim_S i)).2 _ (Submodule.subset_span (by simp))
  have hb_u : ∀ i, dotV (b i) u = 0 := fun i => by
    rw [dotV_comm, ← hdot u (b i)]
    exact (B (Fin.castLE hdim_S i)).2 _ (Submodule.subset_span (by simp))
  have hb_dot : ∀ i j, dotV (b i) (b j) = if i = j then 1 else 0 := fun i j => by
    rw [← hdot (b i) (b j)]
    have hB : @inner ℝ E _ (B (Fin.castLE hdim_S i)).1 (B (Fin.castLE hdim_S j)).1 =
        if Fin.castLE hdim_S i = Fin.castLE hdim_S j then 1 else 0 :=
      orthonormal_iff_ite.mp B.orthonormal (Fin.castLE hdim_S i) (Fin.castLE hdim_S j)
    rw [show toE (b i) = (B (Fin.castLE hdim_S i)).1 from rfl,
        show toE (b j) = (B (Fin.castLE hdim_S j)).1 from rfl, hB]
    simp [Fin.castLE_inj]
  let basis : Fin (n + 1) → Fin (n + 2) → ℝ := fun i =>
    if hi0 : i.1 = 0 then u
    else if hil : i.1 = n then p
    else b ⟨i.1 - 1, by omega⟩
  refine ⟨⟨basis, ⟨fun i => ?_, fun i j => ?_⟩⟩, ?_, ?_⟩
  · dsimp only [basis]; split_ifs
    · exact hu_sum
    · exact hp_sum
    · exact hb_sum _
  · dsimp only [basis]
    have hn0 : n ≠ 0 := NeZero.ne n
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      simp only [hi0, hj0, hij, ↓reduceDIte, ↓reduceIte]; exact hu_unit
    · have hij : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
      by_cases hjl : j.1 = n
      · simp only [hi0, hj0, hjl, hn0, hij, ↓reduceDIte, ↓reduceIte]; exact hup
      · simp only [hi0, hj0, hjl, hij, ↓reduceDIte, ↓reduceIte, dotV_comm u (b _)]; exact hb_u _
    · have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
      by_cases hil : i.1 = n
      · simp only [hi0, hj0, hil, hn0, hij, ↓reduceDIte, ↓reduceIte, dotV_comm p u]; exact hup
      · simp only [hi0, hj0, hil, hij, ↓reduceDIte, ↓reduceIte]; exact hb_u _
    · by_cases hil : i.1 = n <;> by_cases hjl : j.1 = n
      · have hij : i = j := Fin.ext (by omega)
        simp only [hi0, hj0, hil, hjl, hn0, hij, ↓reduceDIte, ↓reduceIte]; exact hp_unit
      · have hij : i ≠ j := fun h => hjl (by rw [← h]; exact hil)
        simp only [hi0, hj0, hil, hjl, hn0, hij, ↓reduceDIte, ↓reduceIte, dotV_comm p (b _)]; exact hb_p _
      · have hij : i ≠ j := fun h => hil (by rw [h]; exact hjl)
        simp only [hi0, hj0, hil, hjl, hn0, hij, ↓reduceDIte, ↓reduceIte]; exact hb_p _
      · simp only [hi0, hj0, hil, hjl, ↓reduceDIte, hb_dot]; congr 1; apply propext
        constructor
        · intro h; have := congrArg Fin.val h; exact Fin.ext (by dsimp at this; omega)
        · intro h; have := congrArg Fin.val h; exact Fin.ext (by dsimp; omega)
  · dsimp only [pole, basis]; simp only [Fin.val_last, NeZero.ne n, ↓reduceDIte]
  · dsimp only [basis]; rw [dif_pos rfl]

/-- Concatenate two continuous paths of frames. -/
noncomputable def catFramePath {n : ℕ} (γ₁ γ₂ : C(unitInterval, Frame n))
    (h : γ₁ 1 = γ₂ 0) : C(unitInterval, Frame n) :=
  ⟨fun s =>
    if (s : ℝ) ≤ 1 / 2 then γ₁ (clampI (2 * (s : ℝ)))
    else γ₂ (clampI (2 * (s : ℝ) - 1)),
   Continuous.if_le
     (γ₁.continuous.comp (continuous_clampI.comp (continuous_const.mul continuous_subtype_val)))
     (γ₂.continuous.comp (continuous_clampI.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
       continuous_subtype_val continuous_const (fun s hs => by
         have h1 : clampI (2 * (s : ℝ)) = 1 := Subtype.ext (by rw [hs]; norm_num [clampI])
         have h2 : clampI (2 * (s : ℝ) - 1) = 0 := Subtype.ext (by rw [hs]; norm_num [clampI])
         rw [h1, h2, h])⟩

/-- Rotate a single frame `e` so that `pole e` moves to `-q`, strictly increasing its distance
    from `q` throughout the entire path! -/
lemma rotate_pole_to_neg {n : ℕ} (e : Frame n) (q : Fin (n + 2) → ℝ)
    (hq_sum : ∑ k, q k = 0) (hq_unit : dotV q q = 1) (hne : pole e ≠ q) :
    ∃ (e' : Frame n) (γ : C(unitInterval, Frame n)),
      γ 0 = e ∧ γ 1 = e' ∧ pole e' = -q ∧
      ∀ s : unitInterval, nrmV (pole e - q) ≤ nrmV (pole (γ s) - q) := by
  let p := pole e
  have hp_unit : dotV p p = 1 := (pole_mem_SV e).2
  have hp_sum : ∑ k, p k = 0 := (pole_mem_SV e).1
  let c := dotV p q
  let rem : Fin (n + 2) → ℝ := p - c • q
  by_cases hrem : rem = 0
  · -- `p = c • q` with `c² = 1` and `p ≠ q`, so `p = -q` already!
    have hpc : p = c • q := sub_eq_zero.mp hrem
    have hc2 : c ^ 2 = 1 := by
      have := hp_unit; rw [hpc, dotV_smul_left, dotV_smul_right, hq_unit, mul_one, ← sq] at this; exact this
    have hc_neg : c = -1 := by
      rcases sq_eq_one_iff.mp hc2 with h1 | hm1
      · exact (hne (by change p = q; rw [hpc, h1, one_smul])).elim
      · exact hm1
    exact ⟨e, ContinuousMap.const _ e, rfl, rfl, by change p = -q; rw [hpc, hc_neg, neg_one_smul],
      fun _ => le_rfl⟩
  · have hr_pos : 0 < nrmV rem := lt_of_le_of_ne (nrmV_nonneg rem) (Ne.symm fun h => hrem ((nrmV_eq_zero_iff rem).mp h))
    let w : Fin (n + 2) → ℝ := (nrmV rem)⁻¹ • rem
    have hw_sum : ∑ k, w k = 0 := by
      simp only [w, rem, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hp_sum, hq_sum, mul_zero, sub_self]
    have hw_unit : dotV w w = 1 := by
      rw [dotV_smul_left, dotV_smul_right, ← nrmV_sq]; field_simp
    have hqw : dotV q w = 0 := by
      rw [dotV_smul_right]; dsimp only [rem]
      rw [dotV_sub_right, dotV_smul_right, hq_unit, mul_one, dotV_comm q p, sub_self, mul_zero]
    have hpw : dotV p w = nrmV rem := by
      have hp_eq : p = c • q + nrmV rem • w := by
        dsimp only [w, rem]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]; abel
      rw [hp_eq, dotV_add_left, dotV_smul_left, dotV_smul_left, hqw, hw_unit]; ring
    let α := Real.arccos c
    have hα0 : 0 ≤ α := Real.arccos_nonneg c
    have hαπ : α ≤ Real.pi := Real.arccos_le_pi c
    have hcosα : Real.cos α = c := by
      refine Real.cos_arccos ?_ ?_
      · have hsq := nrmV_sq_sub_of_unit hp_unit hq_unit
        have hsq2 := nrmV_sq_sub_of_unit hp_unit (show dotV (-q) (-q) = 1 by rw [dotV_neg_left, dotV_neg_right, neg_neg, hq_unit])
        rw [dotV_neg_right] at hsq2
        nlinarith [sq_nonneg (nrmV (p - (-q)))]
      · have hsq := nrmV_sq_sub_of_unit hp_unit hq_unit
        nlinarith [sq_nonneg (nrmV (p - q))]
    have hsinα : Real.sin α = nrmV rem := by
      rw [Real.sin_arccos]
      have hsq : nrmV rem ^ 2 = 1 - c ^ 2 := by
        rw [nrmV_sq]; dsimp only [rem]
        rw [dotV_sub_left, dotV_sub_right, dotV_sub_right, dotV_smul_left, dotV_smul_right,
          dotV_smul_left, dotV_smul_right, hp_unit, hq_unit, dotV_comm q p]
        ring
      rw [← hsq, Real.sqrt_sq hr_pos.le]
    let θ (s : unitInterval) : ℝ := (s : ℝ) * (Real.pi - α)
    let γ : C(unitInterval, Frame n) :=
      ⟨fun s => rot2Frame hq_sum hw_sum hq_unit hw_unit hqw (θ s) e,
       (continuous_rot2Frame hq_sum hw_sum hq_unit hw_unit hqw e).comp
         (continuous_subtype_val.mul continuous_const)⟩
    have hdot_pole : ∀ s : unitInterval, dotV (pole (γ s)) q = Real.cos (α + θ s) := fun s => by
      change dotV (rot2 q w (θ s) (pole e)) q = Real.cos (α + θ s)
      dsimp only [rot2]
      rw [dotV_add_left, dotV_add_left, dotV_smul_left, dotV_smul_left, hq_unit, mul_one,
        dotV_comm w q, hqw, mul_zero, add_zero, show dotV (pole e) q = c from rfl,
        show dotV (pole e) w = nrmV rem from hpw, ← hcosα, ← hsinα, Real.cos_add]
      ring
    refine ⟨γ 1, γ, by apply Subtype.ext; funext i; simp [γ, θ, rot2Frame, rot2_zero], rfl, ?_, ?_⟩
    · -- At `s = 1`, `α + θ 1 = π`, so `dotV (pole (γ 1)) q = -1`, hence `pole (γ 1) = -q`!
      have hd1 : dotV (pole (γ 1)) q = -1 := by
        rw [hdot_pole 1]; dsimp only [θ, Set.Icc.coe_one]; rw [one_mul, add_sub_cancel, Real.cos_pi]
      have hsq : nrmV (pole (γ 1) - (-q)) ^ 2 = 0 := by
        rw [nrmV_sq_sub_of_unit (pole_mem_SV (γ 1)).2
          (by rw [dotV_neg_left, dotV_neg_right, neg_neg, hq_unit]), dotV_neg_right, hd1]; ring
      have := (nrmV_eq_zero_iff _).mp (sq_eq_zero_iff.mp hsq)
      exact sub_eq_zero.mp this
    · intro s
      have hcos_le : Real.cos (α + θ s) ≤ Real.cos α :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨hα0, hαπ⟩
          ⟨by dsimp [θ]; nlinarith [s.2.1], by dsimp [θ]; nlinarith [s.2.2]⟩
          (by dsimp [θ]; nlinarith [s.2.1])
      have hsq1 : nrmV (p - q) ^ 2 = 2 * (1 - Real.cos α) := by
        rw [nrmV_sq_sub_of_unit hp_unit hq_unit, hcosα]
      have hsq2 : nrmV (pole (γ s) - q) ^ 2 = 2 * (1 - Real.cos (α + θ s)) := by
        rw [nrmV_sq_sub_of_unit (pole_mem_SV (γ s)).2 hq_unit, hdot_pole s]
      nlinarith [nrmV_nonneg (p - q), nrmV_nonneg (pole (γ s) - q)]

/-- Connect two `Frame n`s that share the SAME pole `p` and the SAME orientation `orient`
    via a continuous path of frames **fixing `pole = p`** (Givens rotations). -/
lemma connect_frames_same_pole {n : ℕ} (e₁ e₂ : Frame n)
    (hpole : pole e₁ = pole e₂) (horient : orient e₁ = orient e₂) :
    ∃ γ : C(unitInterval, Frame n),
      γ 0 = e₁ ∧ γ 1 = e₂ ∧ ∀ s : unitInterval, pole (γ s) = pole e₂ := by
  -- Induction on the number `k` of remaining vectors to align (`k = 0..n`).
  suffices hstep : ∀ (k : ℕ) (hk : k ≤ n) (e : Frame n),
      pole e = pole e₂ → orient e = orient e₂ →
      (∀ i : Fin n, i.1 < k → e.1 i.castSucc = e₂.1 i.castSucc) →
      ∃ γ : C(unitInterval, Frame n),
        γ 0 = e ∧ γ 1 = e₂ ∧ ∀ s : unitInterval, pole (γ s) = pole e₂ by
    exact hstep 0 (Nat.zero_le n) e₁ hpole horient (fun _ h => (Nat.not_lt_zero _ h).elim)
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    intro e hp _ hagree
    have heq : e = e₂ := by
      apply Subtype.ext; funext i
      refine Fin.lastCases hp (fun a => hagree a a.2) i
    exact ⟨ContinuousMap.const _ e₂, heq.symm, rfl, fun _ => rfl⟩
  | succ d ih =>
    intro e hp ho hagree
    let idx : Fin n := ⟨k, by omega⟩
    by_cases hlast : d = 0
    · -- Final vector `idx = n - 1`: orthogonal to all others + same `orient` forces equality!
      have hkn : k + 1 = n := by omega
      let u := e.1 idx.castSucc
      let v := e₂.1 idx.castSucc
      have hu_unit : dotV u u = 1 := by simpa [u] using e.2.2 idx.castSucc idx.castSucc
      have hv_unit : dotV v v = 1 := by simpa [v] using e₂.2.2 idx.castSucc idx.castSucc
      -- `u` is orthogonal to `e₂.1 j.castSucc` for `j ≠ idx`, to `pole e₂`, and to `normalVec n`.
      -- Hence `frameMat e` agrees with `frameMat e₂` on every row except `idx.castSucc`!
      have hmat_eq : ∀ i : Fin (n + 2), i ≠ idx.castSucc.castSucc → frameMat e i = frameMat e₂ i := by
        intro i
        refine Fin.lastCases (fun _ => by simp [frameMat]) (fun a => ?_) i
        refine Fin.lastCases (fun _ => by simpa [frameMat, pole] using hp) (fun j hj => ?_) a
        by_cases hjk : j.1 < k
        · simpa [frameMat] using hagree j hjk
        · have hjeq : j = idx := Fin.ext (by dsimp [idx]; omega)
          exact (hj (by rw [hjeq])).elim
      have hdet_rel : dotV u v * orient e₂ = orient e := by
        -- Expand `frameMat e * (frameMat e₂).transpose`!
        let M := frameMat e * (frameMat e₂).transpose
        have hM_det : M.det = orient e * orient e₂ := by
          dsimp [M, orient]; rw [Matrix.det_mul, Matrix.det_transpose]
        have hM_diag : M = Matrix.diagonal (fun i : Fin (n + 2) =>
            if i = idx.castSucc.castSucc then dotV u v else 1) := by
          ext i j
          simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
          change dotV (frameMat e i) (frameMat e₂ j) = _
          by_cases hi : i = idx.castSucc.castSucc
          · subst hi
            by_cases hj : j = idx.castSucc.castSucc
            · subst hj; simp [frameMat, u, v]
            · simp only [if_neg hj, ← hmat_eq j hj]
              have := congrFun (congrFun (frameMat_mul_transpose e) idx.castSucc.castSucc) j
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Ne.symm hj, dotV] using this
          · rw [hmat_eq i hi]
            have := congrFun (congrFun (frameMat_mul_transpose e₂) i) j
            have h1 : dotV (frameMat e₂ i) (frameMat e₂ j) = if i = j then 1 else 0 := by
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotV] using this
            rw [h1]; split_ifs <;> simp_all
        rw [hM_diag, Matrix.det_diagonal] at hM_det
        have hprod : ∏ i : Fin (n + 2), (if i = idx.castSucc.castSucc then dotV u v else (1 : ℝ)) = dotV u v := by
          rw [Finset.prod_eq_single idx.castSucc.castSucc]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hprod] at hM_det
        have hsq := orient_sq_eq_one e₂
        rw [hM_det, mul_assoc, ← sq, hsq, mul_one]
      have hdot_uv : dotV u v = 1 := by
        have hsq := orient_sq_eq_one e₂
        rw [ho] at hdet_rel
        have h1 : dotV u v * orient e₂ ^ 2 = orient e₂ ^ 2 := by
          rw [sq, ← mul_assoc, hdet_rel]
        rwa [hsq, mul_one] at h1
      have huv : u = v := by
        have hsq : nrmV (u - v) ^ 2 = 0 := by rw [nrmV_sq_sub_of_unit hu_unit hv_unit, hdot_uv]; ring
        exact sub_eq_zero.mp ((nrmV_eq_zero_iff _).mp (sq_eq_zero_iff.mp hsq))
      have heq : e = e₂ := by
        apply Subtype.ext; funext i
        refine Fin.lastCases hp (fun a => ?_) i
        by_cases ha : a.1 < k
        · exact hagree a ha
        · have : a = idx := Fin.ext (by dsimp [idx]; omega); subst this; exact huv
      exact ⟨ContinuousMap.const _ e₂, heq.symm, rfl, fun _ => rfl⟩
    · -- `d ≥ 1`, so there is a second free vector `idx2 := ⟨k + 1, _⟩` to rotate in `span(u, w)`!
      let u := e.1 idx.castSucc
      let v := e₂.1 idx.castSucc
      have hu_unit : dotV u u = 1 := by simpa [u] using e.2.2 idx.castSucc idx.castSucc
      have hu_sum : ∑ l, u l = 0 := e.2.1 idx.castSucc
      have hv_unit : dotV v v = 1 := by simpa [v] using e₂.2.2 idx.castSucc idx.castSucc
      have hv_sum : ∑ l, v l = 0 := e₂.2.1 idx.castSucc
      have hfix_agree : ∀ (a b : Fin (n + 2) → ℝ) (θ : ℝ) (j : Fin n), j.1 < k →
          dotV (e.1 j.castSucc) a = 0 → dotV (e.1 j.castSucc) b = 0 →
          rot2 a b θ (e.1 j.castSucc) = e.1 j.castSucc := fun _ _ _ _ _ h1 h2 => by
        simp [rot2, h1, h2]
      have hfix_pole : ∀ (a b : Fin (n + 2) → ℝ) (θ : ℝ),
          dotV (pole e) a = 0 → dotV (pole e) b = 0 →
          rot2 a b θ (pole e) = pole e := fun _ _ _ h1 h2 => by
        simp [rot2, h1, h2]
      let c := dotV v u
      let rem := v - c • u
      by_cases hrem : rem = 0
      · -- `v = ±u`. If `v = u`, done; if `v = -u`, rotate by `π` in `span(u, e.1 (k+1))`!
        have hvc : v = c • u := sub_eq_zero.mp hrem
        have hc2 : c ^ 2 = 1 := by
          have := hv_unit; rw [hvc, dotV_smul_left, dotV_smul_right, hu_unit, mul_one, ← sq] at this; exact this
        rcases sq_eq_one_iff.mp hc2 with h1 | hm1
        · have huv : e.1 idx.castSucc = e₂.1 idx.castSucc := by dsimp [u, v] at hvc ⊢; rw [hvc, h1, one_smul]
          exact ih (k + 1) (by omega) (by omega) e hp ho (fun j hj => by
            by_cases hjk : j.1 < k
            · exact hagree j hjk
            · have : j = idx := Fin.ext (by dsimp [idx]; omega); subst this; exact huv)
        · let idx2 : Fin n := ⟨k + 1, by omega⟩
          let w := e.1 idx2.castSucc
          have hw_sum : ∑ l, w l = 0 := e.2.1 idx2.castSucc
          have hw_unit : dotV w w = 1 := by simpa [w] using e.2.2 idx2.castSucc idx2.castSucc
          have huw : dotV u w = 0 := by
            dsimp [u, w]; rw [e.2.2, if_neg (by intro h; have := congrArg Fin.val h; simp [idx, idx2] at this)]
          let γ₁ : C(unitInterval, Frame n) :=
            ⟨fun s => rot2Frame hu_sum hw_sum hu_unit hw_unit huw ((s : ℝ) * Real.pi) e,
             (continuous_rot2Frame hu_sum hw_sum hu_unit hw_unit huw e).comp
               (continuous_subtype_val.mul continuous_const)⟩
          have hγ₁_pole : ∀ s : unitInterval, pole (γ₁ s) = pole e₂ := fun s => by
            rw [← hp]; exact hfix_pole u w _
              (by dsimp [pole, u]; rw [e.2.2, if_neg (Fin.castSucc_ne_last _).symm])
              (by dsimp [pole, w]; rw [e.2.2, if_neg (Fin.castSucc_ne_last _).symm])
          have hγ₁_1_u : (γ₁ 1).1 idx.castSucc = v := by
            change rot2 u w ((1 : ℝ) * Real.pi) (e.1 idx.castSucc) = v
            dsimp only [rot2]
            rw [one_mul, Real.cos_pi, Real.sin_pi, show dotV (e.1 idx.castSucc) u = 1 from hu_unit,
              show dotV (e.1 idx.castSucc) w = 0 from huw, hvc, hm1, neg_one_smul]
            funext l; dsimp [u]; ring
          have hγ₁_agree : ∀ j : Fin n, j.1 < k → (γ₁ 1).1 j.castSucc = e₂.1 j.castSucc := fun j hj => by
            rw [← hagree j hj]; exact hfix_agree u w _ j hj
              (by dsimp [u]; rw [e.2.2, if_neg (by intro h; have := congrArg Fin.val h; simp [idx] at this; omega)])
              (by dsimp [w]; rw [e.2.2, if_neg (by intro h; have := congrArg Fin.val h; simp [idx2] at this; omega)])
          have ho1 : orient (γ₁ 1) = orient e₂ := by
            rw [← ho, ← show γ₁ 0 = e by apply Subtype.ext; funext i; simp [γ₁, rot2Frame, rot2_zero]]
            exact (orient_eq_of_path γ₁).symm
          obtain ⟨γ₂, hγ20, hγ21, hγ2p⟩ := ih (k + 1) (by omega) (by omega) (γ₁ 1) (hγ₁_pole 1) ho1
            (fun j hj => by
              by_cases hjk : j.1 < k
              · exact hγ₁_agree j hjk
              · have : j = idx := Fin.ext (by dsimp [idx]; omega); subst this; exact hγ₁_1_u)
          refine ⟨catFramePath γ₁ γ₂ hγ20.symm, ?_, ?_, ?_⟩
          · dsimp only [catFramePath, ContinuousMap.coe_mk, Set.Icc.coe_zero]
            rw [if_pos (by norm_num), show clampI (2 * (0 : ℝ)) = 0 from Subtype.ext (by norm_num [clampI])]
            apply Subtype.ext; funext i; simp [γ₁, rot2Frame, rot2_zero]
          · dsimp only [catFramePath, ContinuousMap.coe_mk, Set.Icc.coe_one]
            rw [if_neg (by norm_num), show clampI (2 * (1 : ℝ) - 1) = 1 from Subtype.ext (by norm_num [clampI])]
            exact hγ21
          · intro s; dsimp only [catFramePath, ContinuousMap.coe_mk]; split_ifs
            · exact hγ₁_pole _
            · exact hγ2p _
      · -- `rem ≠ 0`: set `w := rem / ‖rem‖`, rotate `u` directly to `v` in `span(u, w)`!
        have hr_pos : 0 < nrmV rem := lt_of_le_of_ne (nrmV_nonneg rem) (Ne.symm fun h => hrem ((nrmV_eq_zero_iff rem).mp h))
        let w : Fin (n + 2) → ℝ := (nrmV rem)⁻¹ • rem
        have hw_sum : ∑ l, w l = 0 := by
          simp only [w, rem, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, hv_sum, hu_sum, mul_zero, sub_self]
        have hw_unit : dotV w w = 1 := by
          rw [dotV_smul_left, dotV_smul_right, ← nrmV_sq]; field_simp
        have huw : dotV u w = 0 := by
          rw [dotV_smul_right]; dsimp only [rem]
          rw [dotV_sub_right, dotV_smul_right, hu_unit, mul_one, dotV_comm u v, sub_self, mul_zero]
        have hup : dotV (pole e) u = 0 := by dsimp [pole, u]; rw [e.2.2, if_neg (Fin.castSucc_ne_last _).symm]
        have hvp : dotV (pole e) v = 0 := by rw [hp]; dsimp [pole, v]; rw [e₂.2.2, if_neg (Fin.castSucc_ne_last _).symm]
        have hwp : dotV (pole e) w = 0 := by
          rw [dotV_smul_right]; dsimp only [rem]; rw [dotV_sub_right, dotV_smul_right, hvp, hup]; ring
        have hprev_u : ∀ j : Fin n, j.1 < k → dotV (e.1 j.castSucc) u = 0 := fun j hj => by
          dsimp [u]; rw [e.2.2, if_neg (by intro h; have := congrArg Fin.val h; simp [idx] at this; omega)]
        have hprev_w : ∀ j : Fin n, j.1 < k → dotV (e.1 j.castSucc) w = 0 := fun j hj => by
          have hvj : dotV (e.1 j.castSucc) v = 0 := by
            rw [hagree j hj]; dsimp [v]; rw [e₂.2.2, if_neg (by intro h; have := congrArg Fin.val h; simp [idx] at this; omega)]
          rw [dotV_smul_right]; dsimp only [rem]; rw [dotV_sub_right, dotV_smul_right, hvj, hprev_u j hj]; ring
        let α := Real.arccos c
        have hcosα : Real.cos α = c := Real.cos_arccos
          (by have := nrmV_sq_sub_of_unit hv_unit (show dotV (-u) (-u) = 1 by rw [dotV_neg_left, dotV_neg_right, neg_neg, hu_unit])
              rw [dotV_neg_right] at this; nlinarith [sq_nonneg (nrmV (v - (-u)))])
          (by have := nrmV_sq_sub_of_unit hv_unit hu_unit; nlinarith [sq_nonneg (nrmV (v - u))])
        have hsinα : Real.sin α = nrmV rem := by
          rw [Real.sin_arccos]
          have hsq : nrmV rem ^ 2 = 1 - c ^ 2 := by
            rw [nrmV_sq]; dsimp only [rem]
            rw [dotV_sub_left, dotV_sub_right, dotV_sub_right, dotV_smul_left, dotV_smul_right,
              dotV_smul_left, dotV_smul_right, hv_unit, hu_unit, dotV_comm u v]; ring
          rw [← hsq, Real.sqrt_sq hr_pos.le]
        let γ₁ : C(unitInterval, Frame n) :=
          ⟨fun s => rot2Frame hu_sum hw_sum hu_unit hw_unit huw ((s : ℝ) * α) e,
           (continuous_rot2Frame hu_sum hw_sum hu_unit hw_unit huw e).comp
             (continuous_subtype_val.mul continuous_const)⟩
        have hγ₁_pole : ∀ s : unitInterval, pole (γ₁ s) = pole e₂ := fun s => by
          rw [← hp]; exact hfix_pole u w _ hup hwp
        have hγ₁_1_u : (γ₁ 1).1 idx.castSucc = v := by
          change rot2 u w ((1 : ℝ) * α) (e.1 idx.castSucc) = v
          dsimp only [rot2]
          rw [one_mul, hcosα, hsinα, show dotV (e.1 idx.castSucc) u = 1 from hu_unit,
            show dotV (e.1 idx.castSucc) w = 0 from huw]
          funext l
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, rem, Pi.sub_apply]
          change u l + ((c - 1) * 1 - nrmV rem * 0) * u l +
            ((c - 1) * 0 + nrmV rem * 1) * ((nrmV rem)⁻¹ * (v l - c * u l)) = v l
          field_simp [hr_pos.ne']; ring
        have hγ₁_agree : ∀ j : Fin n, j.1 < k → (γ₁ 1).1 j.castSucc = e₂.1 j.castSucc := fun j hj => by
          rw [← hagree j hj]; exact hfix_agree u w _ j hj (hprev_u j hj) (hprev_w j hj)
        have ho1 : orient (γ₁ 1) = orient e₂ := by
          rw [← ho, ← show γ₁ 0 = e by apply Subtype.ext; funext i; simp [γ₁, rot2Frame, rot2_zero]]
          exact (orient_eq_of_path γ₁).symm
        obtain ⟨γ₂, hγ20, hγ21, hγ2p⟩ := ih (k + 1) (by omega) (by omega) (γ₁ 1) (hγ₁_pole 1) ho1
          (fun j hj => by
            by_cases hjk : j.1 < k
            · exact hγ₁_agree j hjk
            · have : j = idx := Fin.ext (by dsimp [idx]; omega); subst this; exact hγ₁_1_u)
        refine ⟨catFramePath γ₁ γ₂ hγ20.symm, ?_, ?_, ?_⟩
        · dsimp only [catFramePath, ContinuousMap.coe_mk, Set.Icc.coe_zero]
          rw [if_pos (by norm_num), show clampI (2 * (0 : ℝ)) = 0 from Subtype.ext (by norm_num [clampI])]
          apply Subtype.ext; funext i; simp [γ₁, rot2Frame, rot2_zero]
        · dsimp only [catFramePath, ContinuousMap.coe_mk, Set.Icc.coe_one]
          rw [if_neg (by norm_num), show clampI (2 * (1 : ℝ) - 1) = 1 from Subtype.ext (by norm_num [clampI])]
          exact hγ21
        · intro s; dsimp only [catFramePath, ContinuousMap.coe_mk]; split_ifs
          · exact hγ₁_pole _
          · exact hγ2p _

/-- **Main Frame-Connectivity Theorem**: any two frames of the same orientation whose poles
    stay at distance `≥ δ` from `q` can be joined by a continuous path of frames whose pole
    stays at distance `≥ δ` from `q` throughout! -/
lemma connect_frames_avoiding {n : ℕ} (e₁ e₂ : Frame n) (q : Fin (n + 2) → ℝ)
    (hq_sum : ∑ k, q k = 0) (hq_unit : dotV q q = 1) (δ : ℝ) (hδ : 0 < δ)
    (ho : orient e₁ = orient e₂)
    (h1 : δ ≤ nrmV (pole e₁ - q)) (h2 : δ ≤ nrmV (pole e₂ - q)) :
    ∃ γ : C(unitInterval, Frame n),
      γ 0 = e₁ ∧ γ 1 = e₂ ∧ ∀ s : unitInterval, δ ≤ nrmV (pole (γ s) - q) := by
  have hne1 : pole e₁ ≠ q := fun h => by rw [h, sub_self, (nrmV_eq_zero_iff _).mpr rfl] at h1; linarith
  have hne2 : pole e₂ ≠ q := fun h => by rw [h, sub_self, (nrmV_eq_zero_iff _).mpr rfl] at h2; linarith
  obtain ⟨e₁', γ₁, hγ10, hγ11, hp1, hd1⟩ := rotate_pole_to_neg e₁ q hq_sum hq_unit hne1
  obtain ⟨e₂', γ₂, hγ20, hγ21, hp2, hd2⟩ := rotate_pole_to_neg e₂ q hq_sum hq_unit hne2
  have ho1' : orient e₁' = orient e₁ := by rw [← hγ11, ← hγ10]; exact (orient_eq_of_path γ₁).symm
  have ho2' : orient e₂' = orient e₂ := by rw [← hγ21, ← hγ20]; exact (orient_eq_of_path γ₂).symm
  obtain ⟨γM, hγM0, hγM1, hγMp⟩ := connect_frames_same_pole e₁' e₂' (hp1.trans hp2.symm) (by rw [ho1', ho2', ho])
  let γ₂rev : C(unitInterval, Frame n) :=
    ⟨fun s => γ₂ (unitInterval.symm s), γ₂.continuous.comp unitInterval.continuous_symm⟩
  have hγ2rev0 : γ₂rev 0 = e₂' := by simp [γ₂rev, hγ21]
  have hγ2rev1 : γ₂rev 1 = e₂ := by simp [γ₂rev, hγ20]
  let γ1M := catFramePath γ₁ γM (hγ11.trans hγM0.symm)
  have h1M1 : γ1M 1 = e₂' := by
    dsimp only [γ1M, catFramePath, ContinuousMap.coe_mk, Set.Icc.coe_one]
    rw [if_neg (by norm_num), show clampI (2 * (1 : ℝ) - 1) = 1 from Subtype.ext (by norm_num [clampI])]
    exact hγM1
  refine ⟨catFramePath γ1M γ₂rev (h1M1.trans hγ2rev0.symm), ?_, ?_, ?_⟩
  · dsimp only [catFramePath, ContinuousMap.coe_mk, Set.Icc.coe_zero]
    rw [if_pos (by norm_num), show clampI (2 * (0 : ℝ)) = 0 from Subtype.ext (by norm_num [clampI])]
    dsimp only [γ1M, catFramePath, ContinuousMap.coe_mk, Set.Icc.coe_zero]
    rw [if_pos (by norm_num), show clampI (2 * (0 : ℝ)) = 0 from Subtype.ext (by norm_num [clampI])]
    exact hγ10
  · dsimp only [catFramePath, ContinuousMap.coe_mk, Set.Icc.coe_one]
    rw [if_neg (by norm_num), show clampI (2 * (1 : ℝ) - 1) = 1 from Subtype.ext (by norm_num [clampI])]
    exact hγ2rev1
  · intro s; dsimp only [catFramePath, ContinuousMap.coe_mk]
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [if_pos hs]; dsimp only [γ1M, catFramePath, ContinuousMap.coe_mk]
      by_cases hs' : (clampI (2 * (s : ℝ)) : ℝ) ≤ 1 / 2
      · rw [if_pos hs']; exact le_trans h1 (hd1 _)
      · rw [if_neg hs', hγMp _, hp2]
        have hsq : nrmV (-q - q) ^ 2 = 4 := by
          rw [nrmV_sq_sub_of_unit (by rw [dotV_neg_left, dotV_neg_right, neg_neg, hq_unit]) hq_unit,
            dotV_neg_left, hq_unit]; ring
        have hsq1 : nrmV (pole e₁ - q) ^ 2 ≤ 4 := by
          rw [nrmV_sq_sub_of_unit (pole_mem_SV e₁).2 hq_unit]
          have := nrmV_sq_sub_of_unit (pole_mem_SV e₁).2 (show dotV (-q) (-q) = 1 by rw [dotV_neg_left, dotV_neg_right, neg_neg, hq_unit])
          rw [dotV_neg_right] at this; nlinarith [sq_nonneg (nrmV (pole e₁ - (-q)))]
        exact le_trans h1 (by nlinarith [nrmV_nonneg (-q - q), nrmV_nonneg (pole e₁ - q)])
    · rw [if_neg hs]; dsimp only [γ₂rev, ContinuousMap.coe_mk]; exact le_trans h2 (hd2 _)

end SimplicialBoundary

/-! ### Section 4c: Shrinking faces, sign reversal under transpositions, and `simplex_boundary_sum_eq_zero` -/

section SimplicialBoundaryProof

variable {X : Type} [TopologicalSpace X]

/-- Barycenter of the `j`-th face of `Simp (n + 1)`. -/
noncomputable def faceBary (n : ℕ) (j : Fin (n + 2)) : Simp (n + 1) :=
  ⟨fun k => if k = j then 0 else 1 / ((n + 1 : ℕ) : ℝ),
   ⟨fun k => by dsimp only; split_ifs <;> positivity,
    by
      rw [Fin.sum_univ_succAbove _ j]
      simp only [↓reduceIte, zero_add]
      have hne : ∀ i : Fin (n + 1), j.succAbove i ≠ j := fun i => Fin.succAbove_ne j i
      simp only [hne, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp⟩⟩

lemma faceBary_mem_bdry (n : ℕ) (j : Fin (n + 2)) : faceBary n j ∈ bdrySimp (n + 1) :=
  ⟨j, by simp [faceBary]⟩

/-- Unit sphere image of `faceBary n j`. -/
noncomputable def faceCenter (n : ℕ) (j : Fin (n + 2)) : Fin (n + 2) → ℝ :=
  (bdryToSphere n ⟨faceBary n j, faceBary_mem_bdry n j⟩).1

lemma faceCenter_mem_SV (n : ℕ) (j : Fin (n + 2)) :
    (∑ k, faceCenter n j k = 0) ∧ dotV (faceCenter n j) (faceCenter n j) = 1 :=
  (bdryToSphere n ⟨faceBary n j, faceBary_mem_bdry n j⟩).2

lemma faceCenter_ne_neg_zero (n : ℕ) (hn : 1 ≤ n) (j : Fin (n + 2)) :
    -faceCenter n 0 ≠ faceCenter n j := by
  intro h
  have hcoord : ∀ k : Fin (n + 2),
      faceCenter n j k = -(faceCenter n 0 k) := fun k => by
    have := congrFun h k; dsimp only [Pi.neg_apply] at this; linarith
  have h1 : ∀ k : Fin (n + 2), k ≠ 0 → 0 < faceCenter n 0 k := fun k hk => by
    dsimp only [faceCenter, bdryToSphere, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, faceBary, baryCoord]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, if_neg hk]
    refine mul_pos (inv_pos.mpr (lt_of_le_of_ne (nrmV_nonneg _) (Ne.symm fun hz => ?_))) ?_
    · have := congrFun ((nrmV_eq_zero_iff _).mp hz) 0
      simp only [Pi.sub_apply, Pi.zero_apply, faceBary, baryCoord, ↓reduceIte, zero_sub] at this
      have : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith
    · exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith))
  have h0_neg : faceCenter n 0 0 < 0 := by
    dsimp only [faceCenter, bdryToSphere, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, faceBary, baryCoord]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ↓reduceIte, zero_sub]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr (lt_of_le_of_ne (nrmV_nonneg _) (Ne.symm fun hz => ?_))) ?_
    · have := congrFun ((nrmV_eq_zero_iff _).mp hz) 0
      simp only [Pi.sub_apply, Pi.zero_apply, faceBary, baryCoord, ↓reduceIte, zero_sub] at this
      have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith
    · exact neg_neg_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)))
  by_cases hj : j = 0
  · subst hj; linarith [hcoord 0]
  · have h2 : ∀ k : Fin (n + 2), k ≠ j → 0 < faceCenter n j k := fun k hk => by
      dsimp only [faceCenter, bdryToSphere, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, faceBary, baryCoord]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, if_neg hk]
      refine mul_pos (inv_pos.mpr (lt_of_le_of_ne (nrmV_nonneg _) (Ne.symm fun hz => ?_))) ?_
      · have := congrFun ((nrmV_eq_zero_iff _).mp hz) j
        simp only [Pi.sub_apply, Pi.zero_apply, faceBary, baryCoord, ↓reduceIte, zero_sub] at this
        have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
        have hzero : 1 / ((n + 2 : ℕ) : ℝ) = 0 := by linarith
        exact (hpos.ne' hzero).elim
      · exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by norm_cast; omega))
    have ⟨k, hk0, hkj⟩ : ∃ k : Fin (n + 2), k ≠ 0 ∧ k ≠ j := by
      have hcard : ({0, j} : Finset (Fin (n + 2))).card ≤ 2 := Finset.card_le_two
      have hlt : ({0, j} : Finset (Fin (n + 2))).card < (Finset.univ : Finset (Fin (n + 2))).card := by
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨k, by intro h; exact hk (by simp [h]), by intro h; exact hk (by simp [h])⟩
    linarith [hcoord k, h1 k hk0, h2 k hkj]

/-- Clean `shrinkFace` using `Finset.inf'` so continuity is a 5-line proof! -/
noncomputable def shrinkFace {n : ℕ} {x₀ : X} (g : C(Simp n, X))
    (hg : ∀ t ∈ bdrySimp n, g t = x₀) (ε : ℝ) (hε : 0 < ε) (t : Simp n) : X :=
  let m : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 1) => t.1 k)
  let low : ℝ := (1 - ε) / ((n + 1 : ℕ) : ℝ)
  let α : ℝ := max 0 (min 1 ((m - low) / (1 / ((n + 1 : ℕ) : ℝ) - low)))
  -- If `m ≤ low`, `t` is outside the shrunk simplex `Δ(ε)`, so output `x₀`!
  -- Actually, simple radial clamping: pull every point outside `Δ(ε)` to the boundary `∂Simp n`!
  if h : ∀ k : Fin (n + 1), low ≤ t.1 k then
    g ⟨fun k => (t.1 k - low) / ε,
      ⟨fun k => div_nonneg (sub_nonneg.mpr (h k)) hε.le,
       by
         rw [← Finset.sum_div, Finset.sum_sub_distrib, t.2.2,
           Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
         dsimp only [low]; field_simp [hε.ne']; ring⟩⟩
  else x₀

lemma continuous_shrinkFace_family {n : ℕ} {x₀ : X} (g : C(Simp n, X))
    (hg : ∀ t ∈ bdrySimp n, g t = x₀) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    Continuous (fun p : {ε : ℝ // ε₀ ≤ ε} × Simp n =>
      shrinkFace g hg p.1.1 (lt_of_lt_of_le hε₀ p.1.2) p.2) := by
  let S := {ε : ℝ // ε₀ ≤ ε} × Simp n
  let low (p : S) : ℝ := (1 - p.1.1) / ((n + 1 : ℕ) : ℝ)
  let m (p : S) : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 1) => p.2.1 k)
  have hlow_c : Continuous low :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const _
  have hm_c : Continuous m :=
    Continuous.finset_inf'_apply ⟨0, Finset.mem_univ 0⟩ fun k _ =>
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  let A : Set S := {p | low p ≤ m p}
  let B : Set S := {p | m p ≤ low p}
  have hAc : IsClosed A := isClosed_le hlow_c hm_c
  have hBc : IsClosed B := isClosed_le hm_c hlow_c
  let fn : S → X := fun p => shrinkFace g hg p.1.1 (lt_of_lt_of_le hε₀ p.1.2) p.2
  have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun p => le_total (low p) (m p)
  have hcontA : ContinuousOn fn A := by
    rw [continuousOn_iff_continuous_restrict]
    let liftA (p : A) : Simp n :=
      ⟨fun k => (p.1.2.1 k - low p.1) / p.1.1.1,
       ⟨fun k => div_nonneg (sub_nonneg.mpr (le_trans p.2 (Finset.inf'_le _ (Finset.mem_univ k))))
          (lt_of_lt_of_le hε₀ p.1.1.2).le,
        by
          have hpos : p.1.1.1 ≠ 0 := (lt_of_lt_of_le hε₀ p.1.1.2).ne'
          rw [← Finset.sum_div, Finset.sum_sub_distrib, p.1.2.2.2,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp [low]; field_simp; ring⟩⟩
    have heq : A.domRestrict fn = fun p : A => g (liftA p) := by
      funext p
      have hall : ∀ k : Fin (n + 1), low p.1 ≤ p.1.2.1 k := fun k =>
        le_trans p.2 (Finset.inf'_le _ (Finset.mem_univ k))
      dsimp only [Set.domRestrict_apply, fn, shrinkFace]
      rw [dif_pos hall]
    rw [heq]
    refine g.continuous.comp (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
    exact (((continuous_apply k).comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))).sub (hlow_c.comp continuous_subtype_val)).div
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      (fun p => (lt_of_lt_of_le hε₀ p.1.1.2).ne')
  have hcontB : ContinuousOn fn B := by
    have heq : Set.EqOn fn (fun _ => x₀) B := fun p hp => by
      dsimp only [fn, shrinkFace]
      split_ifs with hall
      · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 1) => p.2.1 k)
        have hle : p.2.1 k ≤ low p := hk ▸ hp
        have hkeq : p.2.1 k = low p := le_antisymm hle (hall k)
        refine hg _ ⟨k, ?_⟩
        dsimp only; rw [hkeq, sub_self, zero_div]
      · rfl
    exact continuous_const.continuousOn.congr heq
  refine continuous_iff_isClosed.mpr fun s hs => ?_
  have hrew : fn ⁻¹' s = (A ∩ fn ⁻¹' s) ∪ (B ∩ fn ⁻¹' s) := by
    rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
  rw [hrew]
  exact (hcontA.preimage_isClosed_of_isClosed hAc hs).union (hcontB.preimage_isClosed_of_isClosed hBc hs)

/-- Extend `shrinkFace g hg ε` onto the `j`-th face of `bdrySimp (n + 1)` (constant `x₀` elsewhere). -/
noncomputable def faceBump {n : ℕ} {x₀ : X} (j : Fin (n + 2)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (g : C(Simp n, X)) (hg : ∀ t ∈ bdrySimp n, g t = x₀) : C(bdrySimp (n + 1), X) :=
  let fn (x : bdrySimp (n + 1)) : X :=
    if h : x.1.1 j = 0 then
      shrinkFace g hg ε hε
        ⟨fun i => x.1.1 (j.succAbove i),
         ⟨fun _ => x.1.2.1 _,
          by have hs := x.1.2.2; rw [Fin.sum_univ_succAbove _ j, h, zero_add] at hs; exact hs⟩⟩
    else x₀
  have hcont : Continuous fn := by
    let F : Set (bdrySimp (n + 1)) := {x | x.1.1 j = 0}
    let G : Set (bdrySimp (n + 1)) := {x | ∃ k : Fin (n + 2), k ≠ j ∧ x.1.1 k = 0}
    have hFc : IsClosed F := isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    have hGc : IsClosed G := by
      have : G = ⋃ (k : {k : Fin (n + 2) // k ≠ j}), {x : bdrySimp (n + 1) | x.1.1 k.1 = 0} := by
        ext x; simp [G]
      rw [this]
      exact isClosed_iUnion_of_finite fun k =>
        isClosed_eq ((continuous_apply k.1).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    have hcov : F ∪ G = Set.univ := Set.eq_univ_of_forall fun x => by
      rcases x.2 with ⟨k, hk⟩
      by_cases hkj : k = j
      · subst hkj; exact Or.inl hk
      · exact Or.inr ⟨k, hkj, hk⟩
    have hcontF : ContinuousOn fn F := by
      rw [continuousOn_iff_continuous_restrict]
      let liftF (x : F) : Simp n :=
        ⟨fun i => x.1.1.1 (j.succAbove i),
         ⟨fun _ => x.1.1.2.1 _,
          by have hs := x.1.1.2.2; rw [Fin.sum_univ_succAbove _ j, x.2, zero_add] at hs; exact hs⟩⟩
      have heq : F.domRestrict fn = fun x : F => shrinkFace g hg ε hε (liftF x) := by
        funext x; rw [Set.domRestrict_apply]; dsimp only [fn, liftF]; exact dif_pos x.2
      rw [heq]
      have hsf := (continuous_shrinkFace_family g hg ε hε).comp
        ((continuous_const (y := (⟨ε, le_rfl⟩ : {r : ℝ // ε ≤ r}))).prodMk
          (Continuous.subtype_mk (continuous_pi fun i =>
            (continuous_apply (j.succAbove i)).comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
            (fun x : F => (liftF x).2)))
      exact hsf
    have hcontG : ContinuousOn fn G := by
      have heq : Set.EqOn fn (fun _ => x₀) G := fun x ⟨k, hkj, hk⟩ => by
        dsimp only [fn]; split_ifs with hxj
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hkj
          have h0 : x.1.1 (j.succAbove i) = 0 := by rw [hi, hk]
          dsimp only [shrinkFace]; split_ifs with hall
          · have hlow_nn : 0 ≤ (1 - ε) / ((n + 1 : ℕ) : ℝ) :=
              div_nonneg (by linarith) (by positivity)
            have hlow_0 : (1 - ε) / ((n + 1 : ℕ) : ℝ) = 0 := le_antisymm (by linarith [hall i]) hlow_nn
            refine hg _ ⟨i, ?_⟩
            dsimp only; rw [h0, hlow_0, sub_zero, zero_div]
          · rfl
        · rfl
      exact continuous_const.continuousOn.congr heq
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have hrew : fn ⁻¹' s = (F ∩ fn ⁻¹' s) ∪ (G ∩ fn ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [hrew]
    exact (hcontF.preimage_isClosed_of_isClosed hFc hs).union (hcontG.preimage_isClosed_of_isClosed hGc hs)
  ⟨fn, hcont⟩

end SimplicialBoundaryProof

/-! ### Section 4e: `SV`-based stereographic invariance, transposition sign reversal, and `bumpLoop 0` -/

section SimplicialBoundaryHelpers

variable {X : Type} [TopologicalSpace X]

/-- `ofSupport` applied to a continuous map `f : C(SV n, X)` composed with `stereoInv e`. -/
noncomputable def stereoLoop {n : ℕ} {x₀ : X} (e : Frame n) (R : ℝ) (hR : 0 < R)
    (f : C(SV n, X))
    (hf : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
      f ⟨stereoInv e y, stereoInv_mem_SV e y⟩ = x₀) : CubeLoop n X x₀ :=
  ofSupport R hR
    ⟨fun y => f ⟨stereoInv e y, stereoInv_mem_SV e y⟩,
     f.continuous.comp (Continuous.subtype_mk
       (continuous_stereoInv.comp (continuous_const.prodMk continuous_id)) _)⟩
    hf

lemma stereo_rel_of_frame_path_SV {n : ℕ} {x₀ : X} (γ : C(unitInterval, Frame n))
    (δ : ℝ) (hδ : 0 < δ) (R : ℝ) (hR : 2 / δ ≤ R)
    (f : C(SV n, X))
    (hf : ∀ (s : unitInterval) (v : SV n), nrmV (v.1 - pole (γ s)) ≤ δ → f v = x₀) :
    let hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
    have hbd : ∀ (s : unitInterval) (y : Fin n → ℝ), (∃ i : Fin n, R ≤ |y i|) →
        f ⟨stereoInv (γ s) y, stereoInv_mem_SV (γ s) y⟩ = x₀ := fun s y ⟨i, hi⟩ =>
      hf s ⟨stereoInv (γ s) y, stereoInv_mem_SV (γ s) y⟩ (by
        have hsq : nrmV (stereoInv (γ s) y - pole (γ s)) ^ 2 ≤ δ ^ 2 := by
          rw [stereoInv_dist_pole_sq]
          have hR2 : 4 / δ ^ 2 ≤ y i * y i := by
            have h1 : 2 / δ ≤ |y i| := le_trans hR hi
            have h2 : (2 / δ) ^ 2 ≤ |y i| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            rw [sq_abs, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq (y i)] at h2; exact h2
          have hy_ge : 4 / δ ^ 2 ≤ 1 + dotV y y := by
            have := Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
            dsimp [dotV]; linarith
          rw [div_le_iff₀ (by linarith [dotV_self_nonneg y])]
          calc (4 : ℝ) = δ ^ 2 * (4 / δ ^ 2) := by field_simp
            _ ≤ δ ^ 2 * (1 + dotV y y) := mul_le_mul_of_nonneg_left hy_ge (sq_nonneg δ)
        nlinarith [nrmV_nonneg (stereoInv (γ s) y - pole (γ s))])
    CubeRel (stereoLoop (γ 0) R hRpos f (hbd 0)) (stereoLoop (γ 1) R hRpos f (hbd 1)) := by
  intro hRpos hbd
  exact ofSupport_rel_of_homotopy R hRpos _ _ _ _
    ⟨fun p => f ⟨stereoInv (γ p.1) p.2, stereoInv_mem_SV (γ p.1) p.2⟩,
     f.continuous.comp (Continuous.subtype_mk
       (continuous_stereoInv.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)) _)⟩
    (fun _ => rfl) (fun _ => rfl)
    (fun s y hy => hbd s y hy)

lemma piMk_refl0Frame_SV {n : ℕ} (hn : 2 ≤ n) {x₀ : X} (e : Frame n) (R : ℝ) (hR : 0 < R)
    (f : C(SV n, X))
    (hf : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
      f ⟨stereoInv e y, stereoInv_mem_SV e y⟩ = x₀) :
    letI : NeZero n := ⟨by omega⟩
    letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
    piMk (stereoLoop (refl0Frame e) R hR f
      (fun y ⟨i, hi⟩ => by
        have : (⟨stereoInv (refl0Frame e) y, stereoInv_mem_SV (refl0Frame e) y⟩ : SV n) =
               ⟨stereoInv e (fun j => if j.1 = 0 then -y j else y j), stereoInv_mem_SV e _⟩ :=
          Subtype.ext (stereoInv_refl0Frame e y)
        rw [this]
        exact hf _ ⟨i, by split_ifs <;> simpa using hi⟩)) =
    -piMk (stereoLoop e R hR f hf) := by
  letI : NeZero n := ⟨by omega⟩
  letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
  change piMk _ = piMk (cubeInvAt ⟨0, by omega⟩ _)
  congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x
  dsimp only [stereoLoop, ofSupport, cubeInvAt, cubeToBox, ContinuousMap.coe_mk]
  have heq : stereoInv (refl0Frame e) (fun i => R * (2 * (x i : ℝ) - 1)) =
      stereoInv e (fun i => R * (2 * (updCube x ⟨0, by omega⟩ (unitInterval.symm (x ⟨0, by omega⟩)) i : ℝ) - 1)) := by
    rw [stereoInv_refl0Frame]; congr 1; funext i
    by_cases hi : i.1 = 0
    · have h_ieq : i = ⟨0, by omega⟩ := Fin.ext hi
      simp only [hi, ↓reduceIte, h_ieq, updCube, Function.update_self, unitInterval.coe_symm_eq]; ring
    · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (by rw [h])
      simp only [hi, ↓reduceIte, updCube, Function.update_of_ne hne]
  exact congrArg f (Subtype.ext heq)

/-- An adjacent transposition `swap j.castSucc j.succ` takes `faceMap n j.castSucc`
    to `faceMap n j.succ` on the nose! -/
lemma permVec_swap_faceMap {n : ℕ} (j : Fin (n + 1)) (t : Simp n) :
    permVec (Equiv.swap j.castSucc j.succ) (faceMap n j.castSucc t).1 = (faceMap n j.succ t).1 := by
  funext k
  dsimp only [permVec]
  rw [Equiv.symm_swap]
  by_cases h1 : k = j.succ
  · subst h1
    rw [Equiv.swap_apply_right, faceMap_apply_same, faceMap_apply_same]
  · by_cases h2 : k = j.castSucc
    · subst h2
      rw [Equiv.swap_apply_left]
      have ha : j.castSucc.succAbove j = j.succ := by
        apply Fin.ext; rw [succAbove_val]; simp
      have hb : j.succ.succAbove j = j.castSucc := by
        apply Fin.ext; rw [succAbove_val]; simp
      calc (faceMap n j.castSucc t).1 j.succ
          = (faceMap n j.castSucc t).1 (j.castSucc.succAbove j) := by rw [ha]
        _ = t.1 j := faceMap_apply_succAbove n j.castSucc j t
        _ = (faceMap n j.succ t).1 (j.succ.succAbove j) := (faceMap_apply_succAbove n j.succ j t).symm
        _ = (faceMap n j.succ t).1 j.castSucc := by rw [hb]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h2
      have hij : i ≠ j := fun heq => h1 (by rw [← hi, heq]; apply Fin.ext; rw [succAbove_val]; simp)
      have hb : j.succ.succAbove i = k := by
        rw [← hi]; apply Fin.ext; rw [succAbove_val, succAbove_val]
        simp only [Fin.val_castSucc, Fin.val_succ]
        have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        split_ifs <;> omega
      rw [← hi, faceMap_apply_succAbove, show j.castSucc.succAbove i = j.succ.succAbove i from hi.trans hb.symm,
        faceMap_apply_succAbove]

/-- `permVec T` commutes with `bdryToSphere n`. -/
lemma permVec_bdryToSphere {n : ℕ} (T : Equiv.Perm (Fin (n + 2))) (x : bdrySimp (n + 1)) :
    permVec T (bdryToSphere n x).1 =
    (bdryToSphere n ⟨⟨permVec T x.1.1,
      ⟨fun k => x.1.2.1 _, by dsimp only [permVec]; rw [Equiv.sum_comp T.symm]; exact x.1.2.2⟩⟩,
      let ⟨j, hj⟩ := x.2; ⟨T j, by simp [permVec, hj]⟩⟩).1 := by
  have hsub : permVec T (x.1.1 - baryCoord n) = permVec T x.1.1 - baryCoord n := by
    funext k; simp [permVec, baryCoord]
  have hnrm : nrmV (permVec T (x.1.1 - baryCoord n)) = nrmV (x.1.1 - baryCoord n) := by
    unfold nrmV; rw [dotV_permVec]
  funext k
  dsimp only [bdryToSphere, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul]
  rw [← hsub, hnrm]; rfl

/-- `faceBump j.succ` composed with `permVec (swap j.castSucc j.succ)` equals `faceBump j.castSucc`! -/
lemma faceBump_perm_swap {n : ℕ} {x₀ : X} (j : Fin (n + 1)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (g : C(Simp n, X)) (hg : ∀ t ∈ bdrySimp n, g t = x₀) (x : bdrySimp (n + 1)) :
    let T := Equiv.swap j.castSucc j.succ
    let Tx : bdrySimp (n + 1) := ⟨⟨permVec T x.1.1,
      ⟨fun _ => x.1.2.1 _, by dsimp only [permVec]; rw [Equiv.sum_comp T.symm]; exact x.1.2.2⟩⟩,
      let ⟨l, hl⟩ := x.2; ⟨T l, by simp [permVec, hl]⟩⟩
    faceBump j.succ ε hε hε1 g hg Tx = faceBump j.castSucc ε hε hε1 g hg x := by
  intro T Tx
  have hcoord : Tx.1.1 j.succ = x.1.1 j.castSucc := by
    change permVec T x.1.1 j.succ = x.1.1 j.castSucc
    dsimp only [permVec, T]; rw [Equiv.symm_swap, Equiv.swap_apply_right]
  dsimp only [faceBump, ContinuousMap.coe_mk]
  by_cases hx : x.1.1 j.castSucc = 0
  · rw [dif_pos (by rw [hcoord, hx]), dif_pos hx]
    congr 1; apply Subtype.ext; funext i
    dsimp only [Tx, permVec, T]; rw [Equiv.symm_swap]
    have hswap : Equiv.swap j.castSucc j.succ (j.succ.succAbove i) = j.castSucc.succAbove i := by
      by_cases hi : i = j
      · subst hi
        have ha : (Fin.succ i).succAbove i = i.castSucc := by apply Fin.ext; rw [succAbove_val]; simp
        have hb : (Fin.castSucc i).succAbove i = i.succ := by apply Fin.ext; rw [succAbove_val]; simp
        rw [ha, hb, Equiv.swap_apply_left]
      · have ha : j.succ.succAbove i = j.castSucc.succAbove i := by
          apply Fin.ext; rw [succAbove_val, succAbove_val]; simp only [Fin.val_castSucc, Fin.val_succ]
          have : i.1 ≠ j.1 := fun h => hi (Fin.ext h)
          split_ifs <;> omega
        rw [ha, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne j.castSucc i)]
        intro heq; exact hi (by
          have := congrArg Fin.val heq; rw [succAbove_val] at this; simp only [Fin.val_castSucc, Fin.val_succ] at this
          apply Fin.ext; split_ifs at this <;> omega)
    rw [hswap]
  · rw [dif_neg (by rw [hcoord]; exact hx), dif_neg hx]

/-- `faceBump j ε hε hε1 g hg ∘ (bdryToSphere n).symm` has support inside `B(faceCenter n j, δ)`
    whenever `Δ_j(ε) ⊆ B(faceCenter n j, δ)`. -/
lemma faceBumpSV_eq_base_outside {n : ℕ} {x₀ : X} (j : Fin (n + 2)) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (δ : ℝ)
    (hsub : ∀ x : bdrySimp (n + 1), x.1.1 j = 0 →
      (∀ k : Fin (n + 2), k ≠ j → (1 - ε) / ((n + 1 : ℕ) : ℝ) ≤ x.1.1 k) →
      nrmV ((bdryToSphere n x).1 - faceCenter n j) < δ)
    (g : C(Simp n, X)) (hg : ∀ t ∈ bdrySimp n, g t = x₀)
    (v : SV n) (hv : δ ≤ nrmV (v.1 - faceCenter n j)) :
    faceBump j ε hε hε1 g hg ((bdryToSphere n).symm v) = x₀ := by
  set x := (bdryToSphere n).symm v
  dsimp only [faceBump, ContinuousMap.coe_mk]
  split_ifs with hx
  · dsimp only [shrinkFace]
    split_ifs with hall
    · have hlt := hsub x hx (fun k hkj => by
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hkj
        rw [← hi]; exact hall i)
      have hvx : (bdryToSphere n x).1 = v.1 := congrArg Subtype.val ((bdryToSphere n).apply_symm_apply v)
      rw [hvx] at hlt; linarith
    · rfl
  · rfl

end SimplicialBoundaryHelpers

/-! ### Section 4f: `GL_n(ℝ)` connectedness, `cube_linear_homotopy`, and `bumpLoop_zero_eq_pm_simpCube` -/

section GLAndBumpZero

variable {X : Type} [TopologicalSpace X]

/-- A continuous path in `GL_n(ℝ)` from `A` to `B`, carrying its continuous inverse. -/
structure GLPath (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) where
  toFun : C(unitInterval, Matrix (Fin n) (Fin n) ℝ)
  invFun : C(unitInterval, Matrix (Fin n) (Fin n) ℝ)
  mul_inv : ∀ s, toFun s * invFun s = 1
  inv_mul : ∀ s, invFun s * toFun s = 1
  map_zero : toFun 0 = A
  map_one : toFun 1 = B

noncomputable def GLPath.refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) : GLPath n A A where
  toFun := ContinuousMap.const _ A
  invFun := ContinuousMap.const _ A⁻¹
  mul_inv := fun _ => Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  inv_mul := fun _ => Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  map_zero := rfl
  map_one := rfl

def GLPath.symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (p : GLPath n A B) : GLPath n B A where
  toFun := ⟨fun s => p.toFun (unitInterval.symm s), p.toFun.continuous.comp unitInterval.continuous_symm⟩
  invFun := ⟨fun s => p.invFun (unitInterval.symm s), p.invFun.continuous.comp unitInterval.continuous_symm⟩
  mul_inv := fun s => p.mul_inv _
  inv_mul := fun s => p.inv_mul _
  map_zero := by show p.toFun (unitInterval.symm 0) = B; simp [p.map_one]
  map_one := by show p.toFun (unitInterval.symm 1) = A; simp [p.map_zero]

noncomputable def GLPath.trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (p : GLPath n A B) (q : GLPath n B C) : GLPath n A C :=
  let hinvB : p.invFun 1 = q.invFun 0 := by
    have h1 := p.inv_mul 1
    have h2 := q.mul_inv 0
    rw [p.map_one] at h1
    rw [q.map_zero] at h2
    calc p.invFun 1 = p.invFun 1 * (B * q.invFun 0) := by rw [h2, Matrix.mul_one]
      _ = (p.invFun 1 * B) * q.invFun 0 := (Matrix.mul_assoc _ _ _).symm
      _ = q.invFun 0 := by rw [h1, Matrix.one_mul]
  let tf (s : unitInterval) : Matrix (Fin n) (Fin n) ℝ :=
    if (s : ℝ) ≤ 1 / 2 then p.toFun (clampI (2 * (s : ℝ)))
    else q.toFun (clampI (2 * (s : ℝ) - 1))
  let ifn (s : unitInterval) : Matrix (Fin n) (Fin n) ℝ :=
    if (s : ℝ) ≤ 1 / 2 then p.invFun (clampI (2 * (s : ℝ)))
    else q.invFun (clampI (2 * (s : ℝ) - 1))
  { toFun := ⟨tf, Continuous.if_le
      (p.toFun.continuous.comp (continuous_clampI.comp (continuous_const.mul continuous_subtype_val)))
      (q.toFun.continuous.comp (continuous_clampI.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
      continuous_subtype_val continuous_const (fun s hs => by
        change (s : ℝ) = 1 / 2 at hs
        have h1 : clampI (2 * (s : ℝ)) = 1 := Subtype.ext (by rw [hs]; norm_num [clampI])
        have h0 : clampI (2 * (s : ℝ) - 1) = 0 := Subtype.ext (by rw [hs]; norm_num [clampI])
        rw [h1, h0, p.map_one, q.map_zero])⟩
    invFun := ⟨ifn, Continuous.if_le
      (p.invFun.continuous.comp (continuous_clampI.comp (continuous_const.mul continuous_subtype_val)))
      (q.invFun.continuous.comp (continuous_clampI.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
      continuous_subtype_val continuous_const (fun s hs => by
        change (s : ℝ) = 1 / 2 at hs
        have h1 : clampI (2 * (s : ℝ)) = 1 := Subtype.ext (by rw [hs]; norm_num [clampI])
        have h0 : clampI (2 * (s : ℝ) - 1) = 0 := Subtype.ext (by rw [hs]; norm_num [clampI])
        rw [h1, h0, hinvB])⟩
    mul_inv := fun s => by
      change tf s * ifn s = 1; dsimp only [tf, ifn]; split_ifs <;> [exact p.mul_inv _; exact q.mul_inv _]
    inv_mul := fun s => by
      change ifn s * tf s = 1; dsimp only [tf, ifn]; split_ifs <;> [exact p.inv_mul _; exact q.inv_mul _]
    map_zero := by
      dsimp only [tf, ContinuousMap.coe_mk, Set.Icc.coe_zero]
      rw [if_pos (by norm_num), show clampI (2 * 0) = 0 from Subtype.ext (by norm_num [clampI]), p.map_zero]
    map_one := by
      dsimp only [tf, ContinuousMap.coe_mk, Set.Icc.coe_one]
      rw [if_neg (by norm_num), show clampI (2 * 1 - 1) = 1 from Subtype.ext (by norm_num [clampI]), q.map_one] }

def GLPath.mul {n : ℕ} {A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (p : GLPath n A₁ B₁) (q : GLPath n A₂ B₂) : GLPath n (A₁ * A₂) (B₁ * B₂) where
  toFun := ⟨fun s => p.toFun s * q.toFun s, p.toFun.continuous.matrix_mul q.toFun.continuous⟩
  invFun := ⟨fun s => q.invFun s * p.invFun s, q.invFun.continuous.matrix_mul p.invFun.continuous⟩
  mul_inv := fun s => by
    calc (p.toFun s * q.toFun s) * (q.invFun s * p.invFun s)
        = p.toFun s * (q.toFun s * q.invFun s) * p.invFun s := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [q.mul_inv, Matrix.mul_one, p.mul_inv]
  inv_mul := fun s => by
    calc (q.invFun s * p.invFun s) * (p.toFun s * q.toFun s)
        = q.invFun s * (p.invFun s * p.toFun s) * q.toFun s := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [p.inv_mul, Matrix.mul_one, q.inv_mul]
  map_zero := by change p.toFun 0 * q.toFun 0 = _; rw [p.map_zero, q.map_zero]
  map_one := by change p.toFun 1 * q.toFun 1 = _; rw [p.map_one, q.map_one]

/-- Any transvection connects continuously to `1`. -/
def GLPath.transvection {n : ℕ} (t : Matrix.TransvectionStruct (Fin n) ℝ) :
    GLPath n t.toMatrix 1 where
  toFun := ⟨fun s => Matrix.transvection t.i t.j ((1 - (s : ℝ)) * t.c),
    continuous_matrix fun a b => by
      dsimp only [Matrix.transvection, Matrix.add_apply, Matrix.single, Matrix.of_apply]
      by_cases h : t.i = a ∧ t.j = b
      · simp only [h, and_self, ↓reduceIte]
        exact continuous_const.add (((continuous_const (y := (1 : ℝ))).sub continuous_subtype_val).mul (continuous_const (y := t.c)))
      · simp only [h, ↓reduceIte, add_zero]
        exact continuous_const⟩
  invFun := ⟨fun s => Matrix.transvection t.i t.j (-((1 - (s : ℝ)) * t.c)),
    continuous_matrix fun a b => by
      dsimp only [Matrix.transvection, Matrix.add_apply, Matrix.single, Matrix.of_apply]
      by_cases h : t.i = a ∧ t.j = b
      · simp only [h, and_self, ↓reduceIte]
        exact continuous_const.add ((((continuous_const (y := (1 : ℝ))).sub continuous_subtype_val).mul (continuous_const (y := t.c))).neg)
      · simp only [h, ↓reduceIte, add_zero]
        exact continuous_const⟩
  mul_inv := fun s => by
    change Matrix.transvection t.i t.j ((1 - (s : ℝ)) * t.c) * Matrix.transvection t.i t.j (-((1 - (s : ℝ)) * t.c)) = 1
    rw [Matrix.transvection_mul_transvection_same (h := t.hij), add_neg_cancel, Matrix.transvection_zero]
  inv_mul := fun s => by
    change Matrix.transvection t.i t.j (-((1 - (s : ℝ)) * t.c)) * Matrix.transvection t.i t.j ((1 - (s : ℝ)) * t.c) = 1
    rw [Matrix.transvection_mul_transvection_same (h := t.hij), neg_add_cancel, Matrix.transvection_zero]
  map_zero := by
    change Matrix.transvection t.i t.j ((1 - (0 : ℝ)) * t.c) = t.toMatrix
    simp [Matrix.TransvectionStruct.toMatrix]
  map_one := by
    change Matrix.transvection t.i t.j ((1 - (1 : ℝ)) * t.c) = 1
    simp [Matrix.transvection_zero]

/-- A diagonal matrix with all positive entries connects continuously to `1`. -/
noncomputable def GLPath.diagPos {n : ℕ} (D : Fin n → ℝ) (hD : ∀ i, 0 < D i) :
    GLPath n (Matrix.diagonal D) 1 where
  toFun := ⟨fun s => Matrix.diagonal (fun i => (1 - (s : ℝ)) * D i + (s : ℝ)),
    continuous_matrix fun a b => by
      dsimp only [Matrix.diagonal_apply]; split_ifs
      · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val
      · exact continuous_const⟩
  invFun := ⟨fun s => Matrix.diagonal (fun i => ((1 - (s : ℝ)) * D i + (s : ℝ))⁻¹),
    continuous_matrix fun a b => by
      dsimp only [Matrix.diagonal_apply]; split_ifs
      · exact (((continuous_const (y := (1 : ℝ))).sub continuous_subtype_val).mul (continuous_const (y := D a))
          |>.add continuous_subtype_val).inv₀
          (fun s => (by
            by_cases hs0 : (s : ℝ) = 0
            · simp [hs0, hD a]
            · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
              have hnn : 0 ≤ (1 - (s : ℝ)) * D a := mul_nonneg (sub_nonneg.mpr s.2.2) (hD a).le
              linarith : 0 < (1 - (s : ℝ)) * D a + (s : ℝ)).ne')
      · exact continuous_const⟩
  mul_inv := fun s => by
    change Matrix.diagonal (fun i => (1 - (s : ℝ)) * D i + (s : ℝ)) *
      Matrix.diagonal (fun i => ((1 - (s : ℝ)) * D i + (s : ℝ))⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal, show (fun i => ((1 - (s : ℝ)) * D i + (s : ℝ)) * ((1 - (s : ℝ)) * D i + (s : ℝ))⁻¹) =
      fun _ => (1 : ℝ) from funext fun i => mul_inv_cancel₀
        (by
          by_cases hs0 : (s : ℝ) = 0
          · simp [hs0, hD i]
          · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
            have hnn : 0 ≤ (1 - (s : ℝ)) * D i := mul_nonneg (sub_nonneg.mpr s.2.2) (hD i).le
            linarith : 0 < (1 - (s : ℝ)) * D i + (s : ℝ)).ne',
      Matrix.diagonal_one]
  inv_mul := fun s => by
    change Matrix.diagonal (fun i => ((1 - (s : ℝ)) * D i + (s : ℝ))⁻¹) *
      Matrix.diagonal (fun i => (1 - (s : ℝ)) * D i + (s : ℝ)) = 1
    rw [Matrix.diagonal_mul_diagonal, show (fun i => ((1 - (s : ℝ)) * D i + (s : ℝ))⁻¹ * ((1 - (s : ℝ)) * D i + (s : ℝ))) =
      fun _ => (1 : ℝ) from funext fun i => inv_mul_cancel₀
        (by
          by_cases hs0 : (s : ℝ) = 0
          · simp [hs0, hD i]
          · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
            have hnn : 0 ≤ (1 - (s : ℝ)) * D i := mul_nonneg (sub_nonneg.mpr s.2.2) (hD i).le
            linarith : 0 < (1 - (s : ℝ)) * D i + (s : ℝ)).ne',
      Matrix.diagonal_one]
  map_zero := by ext a b; simp [Matrix.diagonal_apply]
  map_one := by ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Diagonal matrix flipping two distinct coordinates `i ≠ j` connects to `1` via a 2D rotation. -/
noncomputable def GLPath.flipPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    GLPath n (Matrix.diagonal (fun k => if k = i ∨ k = j then (-1 : ℝ) else 1)) 1 :=
  let rotMat (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun a b =>
    if a = i ∧ b = i then Real.cos θ
    else if a = j ∧ b = j then Real.cos θ
    else if a = i ∧ b = j then -Real.sin θ
    else if a = j ∧ b = i then Real.sin θ
    else if a = b then 1
    else 0
  have hmul : ∀ θ : ℝ, rotMat θ * rotMat (-θ) = 1 := fun θ => by
    ext a b
    dsimp only [Matrix.mul_apply, rotMat, Matrix.one_apply]
    have hsplit : ∀ f : Fin n → ℝ, (∀ k, k ≠ i → k ≠ j → f k = 0) →
        ∑ k : Fin n, f k = f i + f j := fun f hf =>
      Finset.sum_eq_add i j hij (fun k _ h => hf k h.1 h.2)
        (fun h => (h (Finset.mem_univ i)).elim) (fun h => (h (Finset.mem_univ j)).elim)
    by_cases ha : a = i
    · rw [ha]
      change ∑ k : Fin n, rotMat θ i k * rotMat (-θ) k b = _
      rw [hsplit _ (fun k hki hkj => by simp [rotMat, hki, hkj, hki.symm, hkj.symm])]
      simp only [rotMat, true_and, and_true, hij, hij.symm, false_and, and_false, ↓reduceIte, Real.cos_neg, Real.sin_neg]
      by_cases hb1 : b = i
      · rw [hb1]; simp only [true_and, and_true, hij, hij.symm, false_and, and_false, ↓reduceIte]
        linear_combination Real.sin_sq_add_cos_sq θ
      · by_cases hb2 : b = j
        · rw [hb2]; simp only [true_and, and_true, hij, hij.symm, false_and, and_false, ↓reduceIte]; ring
        · simp only [hb1, hb2, Ne.symm hb1, Ne.symm hb2, hij, hij.symm, false_and, and_false, ↓reduceIte, mul_zero, zero_mul, add_zero]
    · by_cases haj : a = j
      · rw [haj]
        change ∑ k : Fin n, rotMat θ j k * rotMat (-θ) k b = _
        rw [hsplit _ (fun k hki hkj => by simp [rotMat, hki, hkj, hki.symm, hkj.symm])]
        simp only [rotMat, true_and, and_true, hij, hij.symm, false_and, and_false, ↓reduceIte, Real.cos_neg, Real.sin_neg]
        by_cases hb1 : b = i
        · rw [hb1]; simp only [true_and, and_true, hij, hij.symm, false_and, and_false, ↓reduceIte]; ring
        · by_cases hb2 : b = j
          · rw [hb2]; simp only [true_and, and_true, hij, hij.symm, false_and, and_false, ↓reduceIte]
            linear_combination Real.sin_sq_add_cos_sq θ
          · simp only [hb1, hb2, Ne.symm hb1, Ne.symm hb2, hij, hij.symm, false_and, and_false, ↓reduceIte, mul_zero, zero_mul, add_zero]
      · change ∑ k : Fin n, rotMat θ a k * rotMat (-θ) k b = _
        rw [Finset.sum_eq_single a]
        · simp only [rotMat, ha, haj, false_and, ↓reduceIte]
          by_cases hab : a = b
          · subst hab; simp [ha, haj]
          · simp [hab]
        · intro k _ hka; simp [rotMat, ha, haj, hka.symm]
        · intro h; exact (h (Finset.mem_univ a)).elim
  have hcont : ∀ (s : ℝ), Continuous (fun t : unitInterval => rotMat (s * (1 - (t : ℝ)) * Real.pi)) :=
    fun s => continuous_matrix fun a b => by
      dsimp only [rotMat]
      have hθ : Continuous (fun t : unitInterval => s * (1 - (t : ℝ)) * Real.pi) :=
        ((continuous_const (y := s)).mul ((continuous_const (y := (1 : ℝ))).sub continuous_subtype_val)).mul
          (continuous_const (y := Real.pi))
      split_ifs
      · exact Real.continuous_cos.comp hθ
      · exact Real.continuous_cos.comp hθ
      · exact (Real.continuous_sin.comp hθ).neg
      · exact Real.continuous_sin.comp hθ
      · exact continuous_const
      · exact continuous_const
  { toFun := ⟨fun t => rotMat (1 * (1 - (t : ℝ)) * Real.pi), hcont 1⟩
    invFun := ⟨fun t => rotMat ((-1) * (1 - (t : ℝ)) * Real.pi), hcont (-1)⟩
    mul_inv := fun t => by
      change rotMat (1 * (1 - (t : ℝ)) * Real.pi) * rotMat ((-1) * (1 - (t : ℝ)) * Real.pi) = 1
      have : (-1) * (1 - (t : ℝ)) * Real.pi = -(1 * (1 - (t : ℝ)) * Real.pi) := by ring
      rw [this]; exact hmul _
    inv_mul := fun t => by
      change rotMat ((-1) * (1 - (t : ℝ)) * Real.pi) * rotMat (1 * (1 - (t : ℝ)) * Real.pi) = 1
      have : 1 * (1 - (t : ℝ)) * Real.pi = -((-1) * (1 - (t : ℝ)) * Real.pi) := by ring
      rw [this]; exact hmul _
    map_zero := by
      ext a b
      change rotMat (1 * (1 - (0 : ℝ)) * Real.pi) a b = Matrix.diagonal (fun k => if k = i ∨ k = j then (-1 : ℝ) else 1) a b
      dsimp only [rotMat, Matrix.diagonal_apply]
      rw [sub_zero, one_mul, one_mul, Real.cos_pi, Real.sin_pi, neg_zero]
      by_cases ha : a = i
      · rw [ha]; by_cases hb : b = i
        · rw [hb]; simp [hij]
        · by_cases hbj : b = j
          · rw [hbj]; simp [hij, hij.symm]
          · simp [hb, hbj, hij, hij.symm, Ne.symm hb]
      · by_cases haj : a = j
        · rw [haj]; by_cases hb : b = i
          · rw [hb]; simp [hij, hij.symm]
          · by_cases hbj : b = j
            · rw [hbj]; simp [hij, hij.symm]
            · simp [hb, hbj, hij, hij.symm, Ne.symm hbj]
        · by_cases hab : a = b
          · subst hab; simp [ha, haj]
          · simp [ha, haj, hab]
    map_one := by
      ext a b
      change rotMat (1 * (1 - (1 : ℝ)) * Real.pi) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b
      dsimp only [rotMat, Matrix.one_apply]
      rw [sub_self, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero, neg_zero]
      by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;> by_cases hbj : b = j
      all_goals try exact (False.elim (hij (hai.symm.trans haj)))
      all_goals try exact (False.elim (hij (hbi.symm.trans hbj)))
      all_goals simp only [rotMat, Matrix.diagonal_apply, hai, haj, hbi, hbj, hij, hij.symm,
        true_and, and_true, false_and, and_false, ↓reduceIte, neg_zero, or_true, true_or, or_self, or_false, false_or]
      all_goals try (by_cases hab : a = b <;> simp [hab, hai, haj, hbi, hbj, hij, hij.symm]) }

/-- Reflection matrix `diag(-1, 1, ..., 1)`. -/
def refl0Mat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k => if k.1 = 0 then (-1 : ℝ) else 1)

/-- Every invertible real matrix `M` (`M.det ≠ 0`) connects in `GL_n(ℝ)` to either `1` or `refl0Mat n`. -/
lemma gl_connect_id_or_refl0 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hdet : M.det ≠ 0) :
    Nonempty (GLPath n M 1) ∨ Nonempty (GLPath n M (refl0Mat n)) := by
  let P (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
    Nonempty (GLPath n A 1) ∨ Nonempty (GLPath n A (refl0Mat n))
  change P M
  have hrefl0_sq : refl0Mat n * refl0Mat n = 1 := by
    rw [refl0Mat, Matrix.diagonal_mul_diagonal]
    have : (fun k : Fin n => (if k.1 = 0 then (-1 : ℝ) else 1) * (if k.1 = 0 then -1 else 1)) = fun _ => 1 := by
      funext k; split_ifs <;> norm_num
    rw [this, Matrix.diagonal_one]
  have hrefl0_det : (refl0Mat n).det ≠ 0 := by
    rw [refl0Mat, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by split_ifs <;> norm_num
  have hdiag_sgn : ∀ (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) → P (Matrix.diagonal s) := by
    intro s hs
    have hstep : ∀ (S : Finset (Fin n)),
        P (Matrix.diagonal (fun i => if i ∈ S then (-1 : ℝ) else 1)) := by
      intro S
      induction S using Finset.strongInduction with
      | H S ih =>
        by_cases hcard : S.card ≤ 1
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
          · rw [Finset.card_eq_zero.mp hc0]
            left; convert Nonempty.intro (GLPath.refl (1 : Matrix (Fin n) (Fin n) ℝ) (by simp))
            ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
          · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc1
            right
            by_cases hk0 : k.1 = 0
            · have heq : Matrix.diagonal (fun i : Fin n => if i ∈ ({k} : Finset (Fin n)) then (-1 : ℝ) else 1) =
                  refl0Mat n := by
                ext a b; dsimp only [refl0Mat, Matrix.diagonal_apply]
                by_cases hab : a = b
                · subst hab; simp only [↓reduceIte, Finset.mem_singleton]
                  by_cases hak : a = k
                  · rw [if_pos hak, if_pos (hak ▸ hk0)]
                  · rw [if_neg hak, if_neg (fun ha0 => hak (Fin.ext (ha0.trans hk0.symm)))]
                · simp [hab]
              rw [heq]; exact ⟨GLPath.refl _ hrefl0_det⟩
            · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 k)⟩
              have hne : i0 ≠ k := fun h => hk0 (by rw [← h])
              have heq : Matrix.diagonal (fun i : Fin n => if i ∈ ({k} : Finset (Fin n)) then (-1 : ℝ) else 1) =
                  Matrix.diagonal (fun i : Fin n => if i = i0 ∨ i = k then (-1 : ℝ) else 1) * refl0Mat n := by
                rw [refl0Mat, Matrix.diagonal_mul_diagonal]
                ext a b; simp only [Matrix.diagonal_apply, Finset.mem_singleton]
                by_cases hab : a = b
                · subst hab; simp only [↓reduceIte]
                  by_cases h1 : a = i0
                  · subst h1; simp [hne, i0]
                  · by_cases h2 : a = k
                    · subst h2; simp [hk0]
                    · have : a.1 ≠ 0 := fun h => h1 (Fin.ext h)
                      simp [h1, h2, this]
                · simp [hab]
              rw [heq]
              have hp := (GLPath.flipPair i0 k hne).mul (GLPath.refl (refl0Mat n) hrefl0_det)
              rw [Matrix.one_mul] at hp; exact ⟨hp⟩
        · have hge2 : 2 ≤ S.card := by omega
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hrest : 0 < (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hrest
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
          let S' := (S.erase i).erase j
          have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
            ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
             fun h => by have := h ▸ hi; simp [S'] at this⟩
          have hfac : Matrix.diagonal (fun k => if k ∈ S then (-1 : ℝ) else 1) =
              Matrix.diagonal (fun k => if k = i ∨ k = j then (-1 : ℝ) else 1) *
              Matrix.diagonal (fun k => if k ∈ S' then (-1 : ℝ) else 1) := by
            rw [Matrix.diagonal_mul_diagonal]
            ext a b; simp only [Matrix.diagonal_apply]
            by_cases hab : a = b
            · subst hab; simp only [↓reduceIte, S', Finset.mem_erase]
              by_cases hai : a = i
              · subst hai; simp [hi, hij]
              · by_cases haj : a = j
                · subst haj; simp [hjS]
                · simp [hai, haj]
            · simp [hab]
          rw [hfac]
          rcases ih S' hss with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
          · left; have q := (GLPath.flipPair i j hij).mul p; rw [Matrix.one_mul] at q; exact ⟨q⟩
          · right; have q := (GLPath.flipPair i j hij).mul p; rw [Matrix.one_mul] at q; exact ⟨q⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun i => s i = -1
    have heq : s = fun i => if i ∈ S then (-1 : ℝ) else 1 := by
      funext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hs i with h | h <;> simp [h]
    rw [heq]; exact hstep S
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P M hdet ?_ ?_ ?_
  · intro D hDdet
    have hDne : ∀ i, D i ≠ 0 := by
      rw [Matrix.det_diagonal] at hDdet
      exact fun i => Finset.prod_ne_zero_iff.mp hDdet i (Finset.mem_univ i)
    let s : Fin n → ℝ := fun i => if 0 < D i then 1 else -1
    let p : Fin n → ℝ := fun i => |D i|
    have hfac : Matrix.diagonal D = Matrix.diagonal p * Matrix.diagonal s := by
      rw [Matrix.diagonal_mul_diagonal]; ext a b; simp only [Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, p, s]
        split_ifs with hpos
        · rw [abs_of_pos hpos, mul_one]
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (hDne a))]; ring
      · simp [hab]
    have hpp := GLPath.diagPos p (fun i => abs_pos.mpr (hDne i))
    rw [hfac]
    rcases hdiag_sgn s (fun i => by dsimp [s]; split_ifs <;> [left; right] <;> rfl) with ⟨⟨q⟩⟩ | ⟨⟨q⟩⟩
    · left; have r := GLPath.mul hpp q; rw [Matrix.one_mul] at r; exact ⟨r⟩
    · right; have r := GLPath.mul hpp q; rw [Matrix.one_mul] at r; exact ⟨r⟩
  · intro t; left; exact ⟨GLPath.transvection t⟩
  · intro A B _ _ hA hB
    rcases hA with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩ <;> rcases hB with ⟨⟨q⟩⟩ | ⟨⟨q⟩⟩
    · left; have r := GLPath.mul p q; rw [Matrix.one_mul] at r; exact ⟨r⟩
    · right; have r := GLPath.mul p q; rw [Matrix.one_mul] at r; exact ⟨r⟩
    · right; have r := GLPath.mul p q; rw [Matrix.mul_one] at r; exact ⟨r⟩
    · left; have r := GLPath.mul p q; rw [hrefl0_sq] at r; exact ⟨r⟩

/-- Precomposing a compactly supported map `f : ℝⁿ → X` with a continuous path in `GL_n(ℝ)`
    preserves its class in `PiN n X x₀`. -/
lemma cube_linear_homotopy {n : ℕ} (hn : 1 ≤ n) {x₀ : X}
    {A B : Matrix (Fin n) (Fin n) ℝ} (γ : GLPath n A B)
    (R : ℝ) (hR : 0 < R)
    (f : C(Fin n → ℝ, X)) (hf : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) → f y = x₀) :
    ∃ (R₀ : ℝ) (hR₀ : 0 < R₀),
      ∀ (R' : ℝ) (hR' : R₀ ≤ R')
        (hA : ∀ y, (∃ i : Fin n, R' ≤ |y i|) → f (A.mulVec y) = x₀)
        (hB : ∀ y, (∃ i : Fin n, R' ≤ |y i|) → f (B.mulVec y) = x₀),
          CubeRel (ofSupport R' (lt_of_lt_of_le hR₀ hR') ⟨fun y => f (A.mulVec y),
                    f.continuous.comp (continuous_pi fun i =>
                      continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))⟩ hA)
                  (ofSupport R' (lt_of_lt_of_le hR₀ hR') ⟨fun y => f (B.mulVec y),
                    f.continuous.comp (continuous_pi fun i =>
                      continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))⟩ hB) := by
  letI : NeZero n := ⟨by omega⟩
  have hnorm_cont : Continuous (fun s : unitInterval =>
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n =>
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin n => |γ.invFun s i j|) :=
    Continuous.finset_sup'_apply ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ =>
      Continuous.finset_sup'_apply ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp γ.invFun.continuous)).abs
  obtain ⟨s₀, _, hs₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hnorm_cont.continuousOn
  let C : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n =>
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin n => |γ.invFun s₀ i j|)
  have hC_ge : ∀ (s : unitInterval) (i j : Fin n), |γ.invFun s i j| ≤ C := fun s i j =>
    le_trans (le_trans (Finset.le_sup' (fun j => |γ.invFun s i j|) (Finset.mem_univ j))
      (le_trans (Finset.le_sup' (fun i => Finset.univ.sup' _ fun j => |γ.invFun s i j|) (Finset.mem_univ i))
        (hs₀ (Set.mem_univ s)))) (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let R₀ : ℝ := (n : ℝ) * C * R
  have hR₀_pos : 0 < R₀ := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  refine ⟨R₀, hR₀_pos, fun R' hR' hA hB => ?_⟩
  refine ofSupport_rel_of_homotopy R' (lt_of_lt_of_le hR₀_pos hR') _ _ hA hB
    ⟨fun p => f ((γ.toFun p.1).mulVec p.2),
     f.continuous.comp (continuous_pi fun i =>
       continuous_finsetSum Finset.univ fun j _ =>
         ((continuous_apply j).comp ((continuous_apply i).comp (γ.toFun.continuous.comp continuous_fst))).mul
           ((continuous_apply j).comp continuous_snd))⟩
    (fun y => by dsimp; rw [γ.map_zero])
    (fun y => by dsimp; rw [γ.map_one])
    (fun s y ⟨i, hi⟩ => hf _ ?_)
  by_contra hlt
  push Not at hlt
  have hyeq : y = (γ.invFun s).mulVec ((γ.toFun s).mulVec y) := by
    rw [Matrix.mulVec_mulVec, γ.inv_mul, Matrix.one_mulVec]
  have hbd : |y i| < R₀ := by
    rw [congrFun hyeq i]; dsimp only [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin n, γ.invFun s i j * (γ.toFun s).mulVec y j|
        ≤ ∑ j : Fin n, |γ.invFun s i j * (γ.toFun s).mulVec y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |γ.invFun s i j| * |(γ.toFun s).mulVec y j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ < ∑ _j : Fin n, C * R := by
          refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ => ?_
          exact mul_lt_mul' (hC_ge s i j) (hlt j) (abs_nonneg _) hC_pos
      _ = R₀ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [R₀]; ring
  linarith

/-- Deform `gaugeS n` to `gaugeC n` on `ℝⁿ`, giving `[fun v => g (toSimp v)] = [g ∘ (simpCubeEquiv n).symm]`. -/
lemma gaugeS_loop_eq_simpCube {n : ℕ} (hn : 1 ≤ n) {x₀ : X}
    (g : C(Simp n, X)) (hg : ∀ t ∈ bdrySimp n, g t = x₀)
    (R : ℝ) (hR : max 2 (((n + 1 : ℕ) : ℝ) * ((n : ℝ) / 2)) ≤ R) :
    letI : NeZero n := ⟨by omega⟩
    let hRpos : 0 < R := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR)
    let toSimpFn : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun v =>
      Fin.snoc (fun i : Fin n => 1 / ((n + 1 : ℕ) : ℝ) + v i)
        (1 - ∑ i : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + v i))
    let fS : (Fin n → ℝ) → X := fun v =>
      if h : gaugeS n v ≤ 1 then
        g ⟨toSimpFn v, by
          have ⟨hnn, hsum⟩ := (gaugeS_le_one_iff n v).mp h
          refine ⟨fun k => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun i => ?_) k
            · simp only [toSimpFn, Fin.snoc_last]; linarith
            · simp only [toSimpFn, Fin.snoc_castSucc]; exact hnn i
          · rw [Fin.sum_univ_castSucc]; simp [toSimpFn]⟩
      else x₀
    ∀ (hfSc : Continuous fS) (hfSb : ∀ v, (∃ i : Fin n, R ≤ |v i|) → fS v = x₀),
      CubeRel (ofSupport R hRpos ⟨fS, hfSc⟩ hfSb)
        (⟨⟨fun x => g ((simpCubeEquiv n).symm x), g.continuous.comp (simpCubeEquiv n).symm.continuous⟩,
          fun x hx => hg _ ((simpCubeEquiv_mem_bdry n _).mp (by rwa [(simpCubeEquiv n).apply_symm_apply]))⟩ :
          CubeLoop n X x₀) := by
  letI : NeZero n := ⟨by omega⟩
  intro hRpos toSimpFn fS hfSc hfSb
  let K : ℝ := ((n + 1 : ℕ) : ℝ) * ((n : ℝ) / 2)
  have hKpos : 0 < K := by
    dsimp only [K]
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  let μ (τ : unitInterval) (v : Fin n → ℝ) : ℝ :=
    if v = 0 then 1 else (1 - (τ : ℝ)) + (τ : ℝ) * (gaugeC n v / gaugeS n v)
  let rMap (τ : unitInterval) (v : Fin n → ℝ) : Fin n → ℝ := μ τ v • v
  have hrMap_cont : Continuous (fun p : unitInterval × (Fin n → ℝ) => rMap p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro ⟨τ, v⟩
    by_cases hv : v = 0
    · subst hv
      refine continuousAt_def.mpr fun U hU => ?_
      have h0 : rMap τ 0 = 0 := by simp [rMap]
      rw [h0] at hU
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hden : ∀ (s : unitInterval) (w : Fin n → ℝ), |μ s w| ≤ 2 := fun s w => by
        dsimp only [μ]; split_ifs with hw
        · norm_num
        · have hSpos : 0 < gaugeS n w := lt_of_le_of_ne (gaugeS_nonneg n w) (Ne.symm fun h => hw ((gaugeS_eq_zero_iff n w).mp h))
          have hCpos : 0 < gaugeC n w := lt_of_le_of_ne (gaugeC_nonneg n w) (Ne.symm fun h => hw ((gaugeC_eq_zero_iff n w).mp h))
          have hbd1 : gaugeC n w / gaugeS n w ≤ 2 := by
            rw [div_le_iff₀ hSpos]; exact (gaugeS_le_const_mul_gaugeC n w).2
          have hnn : 0 ≤ (1 - (s : ℝ)) + (s : ℝ) * (gaugeC n w / gaugeS n w) := by
            nlinarith [s.2.1, s.2.2, div_nonneg hCpos.le hSpos.le]
          rw [abs_of_nonneg hnn]
          nlinarith [s.2.1, s.2.2]
      have hmem : Set.univ ×ˢ Metric.ball (0 : Fin n → ℝ) (η / 2) ∈ nhds (τ, (0 : Fin n → ℝ)) :=
        prod_mem_nhds Filter.univ_mem (Metric.ball_mem_nhds 0 (by linarith))
      filter_upwards [hmem] with ⟨s, w⟩ ⟨_, hw⟩
      apply hball
      change dist (μ s w • w) 0 < η
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hwn : ‖w‖ < η / 2 := by simpa [dist_zero_right] using hw
      calc |μ s w| * ‖w‖ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_right (hden s w) (norm_nonneg w)
        _ < 2 * (η / 2) := by linarith
        _ = η := by ring
    · have hne : {p : unitInterval × (Fin n → ℝ) | p.2 ≠ 0} ∈ nhds (τ, v) :=
        (isOpen_ne.preimage continuous_snd).mem_nhds hv
      have hcont_at : ContinuousAt (fun p : unitInterval × (Fin n → ℝ) =>
          ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * (gaugeC n p.2 / gaugeS n p.2)) • p.2) (τ, v) := by
        have hC : Continuous (fun p : unitInterval × (Fin n → ℝ) => gaugeC n p.2) :=
          (gaugeC_cont n).comp continuous_snd
        have hS : Continuous (fun p : unitInterval × (Fin n → ℝ) => gaugeS n p.2) :=
          (gaugeS_cont n).comp continuous_snd
        have hSne : gaugeS n v ≠ 0 := fun h => hv ((gaugeS_eq_zero_iff n v).mp h)
        exact (((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp continuous_fst)).continuousAt.add
          ((continuous_subtype_val.comp continuous_fst).continuousAt.mul
            (hC.continuousAt.div hS.continuousAt hSne))).smul continuous_snd.continuousAt
      refine hcont_at.congr ?_
      filter_upwards [hne] with p hp
      dsimp only [rMap, μ]; rw [if_neg hp]
  have hG_eq : ∀ (τ : unitInterval) (v : Fin n → ℝ),
      gaugeS n (rMap τ v) = (1 - (τ : ℝ)) * gaugeS n v + (τ : ℝ) * gaugeC n v := fun τ v => by
    dsimp only [rMap, μ]; split_ifs with hv
    · subst hv; simp [(gaugeS_eq_zero_iff n 0).mpr rfl, (gaugeC_eq_zero_iff n 0).mpr rfl]
    · have hSne : gaugeS n v ≠ 0 := fun h => hv ((gaugeS_eq_zero_iff n v).mp h)
      have hSpos : 0 < gaugeS n v := lt_of_le_of_ne (gaugeS_nonneg n v) (Ne.symm hSne)
      have hnn : 0 ≤ (1 - (τ : ℝ)) + (τ : ℝ) * (gaugeC n v / gaugeS n v) := by
        nlinarith [τ.2.1, τ.2.2, div_nonneg (gaugeC_nonneg n v) hSpos.le]
      rw [gaugeS_smul n hnn v]; field_simp
  let Hfun : unitInterval × (Fin n → ℝ) → X := fun p =>
    if h : (1 - (p.1 : ℝ)) * gaugeS n p.2 + (p.1 : ℝ) * gaugeC n p.2 ≤ 1 then
      g ⟨toSimpFn (rMap p.1 p.2), by
        have hle : gaugeS n (rMap p.1 p.2) ≤ 1 := by rwa [hG_eq]
        have ⟨hnn, hsum⟩ := (gaugeS_le_one_iff n _).mp hle
        refine ⟨fun k => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) k
          · simp only [toSimpFn, Fin.snoc_last]; linarith
          · simp only [toSimpFn, Fin.snoc_castSucc]; exact hnn i
        · rw [Fin.sum_univ_castSucc]; simp [toSimpFn]⟩
    else x₀
  have hH_cont : Continuous Hfun := by
    let gcomb (p : unitInterval × (Fin n → ℝ)) : ℝ :=
      (1 - (p.1 : ℝ)) * gaugeS n p.2 + (p.1 : ℝ) * gaugeC n p.2
    have hgc : Continuous gcomb :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((gaugeS_cont n).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul ((gaugeC_cont n).comp continuous_snd))
    let A := {p : unitInterval × (Fin n → ℝ) | gcomb p ≤ 1}
    let B := {p : unitInterval × (Fin n → ℝ) | 1 ≤ gcomb p}
    have hAc : IsClosed A := isClosed_le hgc continuous_const
    have hBc : IsClosed B := isClosed_le continuous_const hgc
    have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun p => le_total (gcomb p) 1
    have hcontA : ContinuousOn Hfun A := by
      rw [continuousOn_iff_continuous_domRestrict]
      let liftA (p : A) : Simp n :=
        ⟨toSimpFn (rMap p.1.1 p.1.2), by
          have hle : gaugeS n (rMap p.1.1 p.1.2) ≤ 1 := by rw [hG_eq]; exact p.2
          have ⟨hnn, hsum⟩ := (gaugeS_le_one_iff n _).mp hle
          refine ⟨fun k => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun i => ?_) k
            · simp only [toSimpFn, Fin.snoc_last]; linarith
            · simp only [toSimpFn, Fin.snoc_castSucc]; exact hnn i
          · rw [Fin.sum_univ_castSucc]; simp [toSimpFn]⟩
      have heq : A.domRestrict Hfun = fun p : A => g (liftA p) := by
        funext p; rw [Set.domRestrict_apply]; dsimp only [Hfun]; exact dif_pos p.2
      rw [heq]
      refine g.continuous.comp (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [toSimpFn, Fin.snoc_last]
        exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
          continuous_const.add ((continuous_apply i).comp (hrMap_cont.comp continuous_subtype_val)))
      · simp only [toSimpFn, Fin.snoc_castSucc]
        exact continuous_const.add ((continuous_apply i).comp (hrMap_cont.comp continuous_subtype_val))
    have hcontB : ContinuousOn Hfun B := by
      refine (continuous_const (y := x₀)).continuousOn.congr fun p hp => ?_
      dsimp only [Hfun]; split_ifs with hle
      · have heq1 : gaugeS n (rMap p.1 p.2) = 1 := by rw [hG_eq]; exact le_antisymm hle hp
        have ⟨_, _, hbd⟩ := (gaugeS_eq_one_iff n _).mp heq1
        refine hg _ ?_
        rcases hbd with ⟨i, hi⟩ | hsum
        · exact ⟨i.castSucc, by dsimp only [toSimpFn]; rw [Fin.snoc_castSucc]; exact hi⟩
        · exact ⟨Fin.last n, by dsimp only [toSimpFn]; rw [Fin.snoc_last]; linarith⟩
      · rfl
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have : Hfun ⁻¹' s = (A ∩ Hfun ⁻¹' s) ∪ (B ∩ Hfun ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [this]
    exact (hcontA.preimage_isClosed_of_isClosed hAc hs).union (hcontB.preimage_isClosed_of_isClosed hBc hs)
  have hH_bdry : ∀ (τ : unitInterval) (v : Fin n → ℝ), (∃ i : Fin n, R ≤ |v i|) → Hfun (τ, v) = x₀ := by
    intro τ v ⟨i, hi⟩
    have hCge : 2 * R ≤ gaugeC n v := by
      have : |v i| ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => |v j|) :=
        Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)
      unfold gaugeC; linarith
    have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
    have hSge : 1 < gaugeS n v := by
      have h1 := (gaugeS_le_const_mul_gaugeC n v).2
      linarith
    have hCgt : 1 < gaugeC n v := by linarith
    have hgt : 1 < (1 - (τ : ℝ)) * gaugeS n v + (τ : ℝ) * gaugeC n v := by
      have h1 : 0 ≤ (1 - (τ : ℝ)) * (gaugeS n v - 1) := mul_nonneg (by linarith [τ.2.2]) (by linarith)
      have h2 : 0 ≤ (τ : ℝ) * (gaugeC n v - 1) := mul_nonneg τ.2.1 (by linarith)
      by_cases hτ : (τ : ℝ) = 0
      · rw [hτ]; linarith
      · have : 0 < (τ : ℝ) * (gaugeC n v - 1) := mul_pos (lt_of_le_of_ne τ.2.1 (Ne.symm hτ)) (by linarith)
        linarith
    dsimp only [Hfun]; rw [dif_neg (not_le_of_gt hgt)]
  let f1 : C(Fin n → ℝ, X) := ⟨fun v => Hfun (1, v), hH_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hf1b : ∀ v, (∃ i : Fin n, R ≤ |v i|) → f1 v = x₀ := hH_bdry 1
  have hrel1 : CubeRel (ofSupport R hRpos ⟨fS, hfSc⟩ hfSb) (ofSupport R hRpos f1 hf1b) :=
    ofSupport_rel_of_homotopy R hRpos _ _ hfSb hf1b ⟨Hfun, hH_cont⟩
      (fun v => by
        change Hfun (0, v) = fS v
        dsimp only [Hfun, fS]; simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        split_ifs with h
        · congr 1; apply Subtype.ext; congr 1; dsimp [rMap, μ]; split_ifs with hv <;> simp [hv]
        · rfl)
      (fun v => rfl) hH_bdry
  -- Step 2: Shrink radius of `f1` from `R` down to `1/2` (since `f1` vanishes for `gaugeC v ≥ 1`, i.e. `|v i| ≥ 1/2`!)
  have hf1_half : ∀ v : Fin n → ℝ, (∃ i : Fin n, (1 / 2 : ℝ) ≤ |v i|) → f1 v = x₀ := by
    intro v ⟨i, hi⟩
    have hCge : 1 ≤ gaugeC n v := by
      have : |v i| ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => |v j|) :=
        Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)
      unfold gaugeC; linarith
    dsimp only [f1, Hfun, ContinuousMap.coe_mk]
    simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    split_ifs with hle
    · have heq : gaugeS n (rMap 1 v) = 1 := by rw [hG_eq]; simp only [Set.Icc.coe_one]; linarith
      have ⟨_, _, hbd⟩ := (gaugeS_eq_one_iff n _).mp heq
      refine hg _ ?_
      rcases hbd with ⟨j, hj⟩ | hsum
      · exact ⟨j.castSucc, by dsimp only [toSimpFn]; rw [Fin.snoc_castSucc]; exact hj⟩
      · exact ⟨Fin.last n, by dsimp only [toSimpFn]; rw [Fin.snoc_last]; linarith⟩
    · rfl
  have hrel2 : CubeRel (ofSupport (1 / 2) (by norm_num) f1 hf1_half) (ofSupport R hRpos f1 hf1b) :=
    ofSupport_mono_radius (by norm_num) (by linarith [le_trans (le_max_left _ _) hR]) f1 hf1_half
  have hrel2_eq : ofSupport (1 / 2) (by norm_num) f1 hf1_half =
      ⟨⟨fun x => g ((simpCubeEquiv n).symm x), g.continuous.comp (simpCubeEquiv n).symm.continuous⟩,
        fun x hx => hg _ ((simpCubeEquiv_mem_bdry n _).mp (by rwa [(simpCubeEquiv n).apply_symm_apply]))⟩ := by
    apply Subtype.ext; apply ContinuousMap.ext; intro x
    set v : Fin n → ℝ := fun i => (x i : ℝ) - 1 / 2
    have hbox : cubeToBox n (1 / 2) x = v := funext fun i => by dsimp [cubeToBox, v]; ring
    have hCle : gaugeC n v ≤ 1 := by
      unfold gaugeC
      have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => |v i|) ≤ 1 / 2 :=
        Finset.sup'_le _ _ fun i _ => by
          dsimp only [v]; rw [abs_le]; constructor <;> linarith [(x i).2.1, (x i).2.2]
      linarith
    dsimp only [ofSupport, f1, Hfun, ContinuousMap.coe_mk]
    rw [hbox]; simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [dif_pos hCle]
    have hrm : rMap 1 v = radialMap n (gaugeC n) (gaugeS n) v := by
      dsimp only [rMap, μ, radialMap]; simp only [Set.Icc.coe_one, sub_self, zero_add, one_mul]
      by_cases hv : v = 0
      · rw [hv]; simp
      · have hCne : gaugeC n v ≠ 0 := fun h => hv ((gaugeC_eq_zero_iff n v).mp h)
        have hSne : gaugeS n v ≠ 0 := fun h => hv ((gaugeS_eq_zero_iff n v).mp h)
        simp [hv, hCne, hSne]
    refine congrArg g (Subtype.ext (funext fun k => ?_))
    change toSimpFn (rMap 1 v) k = (simpCubeEquiv n).symm x k
    rw [hrm]; rfl
  exact (cubeSetoid n X x₀).trans hrel1 (hrel2_eq ▸ (cubeSetoid n X x₀).symm hrel2)

/-- Left inverse of stereographic projection away from `pole e`. -/
private lemma stereoInv_stereoTo_SV {n : ℕ} (e : Frame n) {v : Fin (n + 2) → ℝ}
    (hv_sum : ∑ l, v l = 0) (hv_unit : dotV v v = 1) (hv_ne : v ≠ pole e) :
    stereoInv e (stereoTo e v) = v := by
  have hden_pos : 0 < 1 - dotV v (pole e) := by
    have hsq := nrmV_sq_sub_of_unit hv_unit (pole_mem_SV e).2
    have hne : nrmV (v - pole e) ≠ 0 := fun h => hv_ne (sub_eq_zero.mp ((nrmV_eq_zero_iff _).mp h))
    have : 0 < nrmV (v - pole e) ^ 2 := by positivity
    linarith
  have horth' : (frameMat e).transpose * frameMat e = 1 := mul_eq_one_comm.mp (frameMat_mul_transpose e)
  have hv_exp : v = ∑ i : Fin (n + 1), dotV v (e.1 i) • e.1 i := by
    funext l
    have hsum : ∑ i : Fin (n + 2), frameMat e i l * dotV v (frameMat e i) = v l := by
      dsimp only [dotV]
      calc ∑ i, frameMat e i l * ∑ m, v m * frameMat e i m
          = ∑ i, ∑ m, frameMat e i l * (v m * frameMat e i m) :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ m, ∑ i, frameMat e i l * (v m * frameMat e i m) := Finset.sum_comm
        _ = ∑ m, v m * ∑ i, (frameMat e).transpose l i * frameMat e i m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]; ring
        _ = ∑ m, v m * (if l = m then 1 else 0) :=
            Finset.sum_congr rfl fun m _ => congrArg _ (congrFun (congrFun horth' l) m)
        _ = v l := by simp
    rw [← hsum, Fin.sum_univ_castSucc]
    simp only [frameMat, Fin.snoc_last, Fin.snoc_castSucc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hn0 : dotV v (normalVec n) = 0 := by
      dsimp only [dotV, normalVec]; rw [← Finset.sum_mul, hv_sum, zero_mul]
    rw [hn0, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hdot_sq : ∑ i : Fin n, dotV v (e.1 i.castSucc) ^ 2 + dotV v (pole e) ^ 2 = 1 := by
    have hv' := hv_unit
    conv_lhs at hv' => rw [hv_exp]
    rw [dotV_sum_left] at hv'
    have hterm : ∀ i : Fin (n + 1), dotV (dotV v (e.1 i) • e.1 i) (∑ j, dotV v (e.1 j) • e.1 j) =
        dotV v (e.1 i) ^ 2 := fun i => by
      rw [dotV_sum_right, Finset.sum_eq_single i]
      · rw [dotV_smul_left, dotV_smul_right, e.2.2, if_pos rfl]; ring
      · intro j _ hji; rw [dotV_smul_left, dotV_smul_right, e.2.2, if_neg hji.symm]; ring
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [Finset.sum_congr rfl fun i _ => hterm i, Fin.sum_univ_castSucc] at hv'
    exact hv'
  have hs : dotV (stereoTo e v) (stereoTo e v) = (1 + dotV v (pole e)) / (1 - dotV v (pole e)) := by
    have hstep1 : dotV (stereoTo e v) (stereoTo e v) =
        (∑ i : Fin n, dotV v (e.1 i.castSucc) ^ 2) / (1 - dotV v (pole e)) ^ 2 := by
      dsimp only [dotV, stereoTo]
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [← sq, div_pow]
    rw [hstep1, show ∑ i : Fin n, dotV v (e.1 i.castSucc) ^ 2 = 1 - dotV v (pole e) ^ 2 by linarith]
    field_simp [hden_pos.ne']; ring
  dsimp only [stereoInv]; rw [hs]
  conv_rhs => rw [hv_exp, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [stereoTo]; congr 1; field_simp [hden_pos.ne']; ring
  · congr 1; rw [show e.1 (Fin.last n) = pole e from rfl]; field_simp [hden_pos.ne']; ring

/-- Injectivity of `y ↦ (2 / (1 - ‖y‖²)) • y` on the open unit ball `{y | ‖y‖² < 1}`. -/
private lemma proj_ball_inj {n : ℕ} {y₁ y₂ : Fin n → ℝ}
    (h1 : dotV y₁ y₁ < 1) (h2 : dotV y₂ y₂ < 1)
    (heq : (2 / (1 - dotV y₁ y₁)) • y₁ = (2 / (1 - dotV y₂ y₂)) • y₂) : y₁ = y₂ := by
  have hpos1 : 0 < 1 - dotV y₁ y₁ := by linarith
  have hpos2 : 0 < 1 - dotV y₂ y₂ := by linarith
  set s₁ := dotV y₁ y₁; set s₂ := dotV y₂ y₂
  have hsq : (2 / (1 - s₁)) ^ 2 * s₁ = (2 / (1 - s₂)) ^ 2 * s₂ := by
    have hdot := congrArg (fun v => dotV v v) heq
    rw [dotV_smul_left, dotV_smul_right, dotV_smul_left, dotV_smul_right] at hdot
    change (2 / (1 - s₁)) * ((2 / (1 - s₁)) * s₁) = (2 / (1 - s₂)) * ((2 / (1 - s₂)) * s₂) at hdot
    nlinarith [hdot]
  have hs_eq : s₁ = s₂ := by
    have hdiff : (s₁ - s₂) * (1 - s₁ * s₂) = 0 := by
      rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (pow_ne_zero 2 hpos1.ne') (pow_ne_zero 2 hpos2.ne')] at hsq
      linarith
    have hs1_nn : 0 ≤ s₁ := dotV_self_nonneg y₁
    have hprod : s₁ * s₂ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2.le hs1_nn) (by linarith)
    linarith [(mul_eq_zero.mp hdiff).resolve_right (by linarith : 1 - s₁ * s₂ ≠ 0)]
  have hsmul := congrArg (((1 - s₁) / 2) • ·) heq
  rw [← hs_eq] at hsmul
  have hcancel : ((1 - s₁) / 2) * (2 / (1 - s₁)) = 1 := by field_simp [hpos1.ne']
  simpa only [smul_smul, hcancel, one_smul] using hsmul

set_option maxHeartbeats 800000 in
/-- Exact sign relation for the `0`-th face bump loop under `stdFrame` with `pole e = -faceCenter n 0`:
    there exists a fixed sign `s ∈ {1, -1}` (depending ONLY on `n, e`) such that for EVERY
    `g : C(Simp n, X)` vanishing on `bdrySimp n`, `[stereoLoop e (faceBump 0 ε g)] = s • [g ∘ simpCubeEquiv⁻¹]`. -/
lemma bumpLoop_zero_eq_pm_simpCube {n : ℕ} (hn : 2 ≤ n) (e : Frame n) (he_p : pole e = -faceCenter n 0) :
    letI : NeZero n := ⟨by omega⟩
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ {X : Type} [TopologicalSpace X] {x₀ : X}
        (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
        (R : ℝ) (hR : 0 < R)
        (hbd : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
          ∀ (g : C(Simp n, X)) (hg : ∀ t ∈ bdrySimp n, g t = x₀),
            faceBump 0 ε hε hε1 g hg ((bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩) = x₀)
        (g : C(Simp n, X)) (hg : ∀ t ∈ bdrySimp n, g t = x₀),
        letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
        piMk (stereoLoop e R hR
          ⟨fun v => faceBump 0 ε hε hε1 g hg ((bdryToSphere n).symm v),
           (faceBump 0 ε hε hε1 g hg).continuous.comp (bdryToSphere n).symm.continuous⟩
          (fun y hy => hbd y hy g hg)) =
        s • piMk (⟨⟨fun x => g ((simpCubeEquiv n).symm x), g.continuous.comp (simpCubeEquiv n).symm.continuous⟩,
                   fun x hx => hg _ ((simpCubeEquiv_mem_bdry n _).mp (by rwa [(simpCubeEquiv n).apply_symm_apply]))⟩ :
                  CubeLoop n X x₀) := by
  letI : NeZero n := ⟨by omega⟩
  -- Explicit scale `a = 1 / √((n + 1)(n + 2))` of `faceCenter n 0`.
  let a : ℝ := 1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = 1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
    dsimp only [a]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hw0_nrm : nrmV ((faceBary n 0).1 - baryCoord n) = a := by
    have hsq : dotV ((faceBary n 0).1 - baryCoord n) ((faceBary n 0).1 - baryCoord n) =
        1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
      dsimp only [dotV, Pi.sub_apply, faceBary, baryCoord]
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, Fin.succ_ne_zero, zero_sub, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; push_cast; ring
    rw [nrmV, hsq, show (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) = a ^ 2 from ha_sq.symm,
      Real.sqrt_sq ha_pos.le]
  have hpole_0 : pole e 0 = ((n + 1 : ℕ) : ℝ) * a := by
    rw [he_p]; dsimp only [Pi.neg_apply, faceCenter, bdryToSphere, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Pi.smul_apply, smul_eq_mul]
    rw [hw0_nrm]; dsimp only [Pi.sub_apply, faceBary, baryCoord]; simp only [↓reduceIte, zero_sub]
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have : a⁻¹ = ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * a := by
      have : a * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * a) = 1 := by
        rw [show a * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * a) = a ^ 2 * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) by ring,
          ha_sq]; field_simp
      exact mul_left_cancel₀ ha_pos.ne' (by rw [mul_inv_cancel₀ ha_pos.ne', this])
    rw [this]; field_simp
  have hpole_succ : ∀ k : Fin (n + 1), pole e k.succ = -a := fun k => by
    rw [he_p]; dsimp only [Pi.neg_apply, faceCenter, bdryToSphere, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Pi.smul_apply, smul_eq_mul]
    rw [hw0_nrm]; dsimp only [Pi.sub_apply, faceBary, baryCoord]; simp only [Fin.succ_ne_zero, ↓reduceIte]
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have : a⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) = a := by
      have hdiff : 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
          1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by field_simp; push_cast; ring
      rw [hdiff, ← ha_sq, sq]; field_simp
    linarith
  have he_zero : ∀ i : Fin n, e.1 i.castSucc 0 = 0 := fun i => by
    have hsum := e.2.1 i.castSucc
    rw [Fin.sum_univ_succ] at hsum
    have hdot : dotV (e.1 i.castSucc) (pole e) = 0 := by
      dsimp only [pole]; rw [e.2.2, if_neg (Fin.castSucc_ne_last i)]
    dsimp only [dotV] at hdot
    rw [Fin.sum_univ_succ, hpole_0] at hdot
    have htail : ∑ k : Fin (n + 1), e.1 i.castSucc k.succ * pole e k.succ =
        -a * ∑ k : Fin (n + 1), e.1 i.castSucc k.succ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hpole_succ]; ring
    rw [htail, show ∑ k : Fin (n + 1), e.1 i.castSucc k.succ = -e.1 i.castSucc 0 by linarith] at hdot
    have hfac : ((n + 2 : ℕ) : ℝ) * a * e.1 i.castSucc 0 = 0 := by push_cast at hdot ⊢; linarith
    have hpos : ((n + 2 : ℕ) : ℝ) * a ≠ 0 := by positivity
    exact (mul_eq_zero.mp hfac).resolve_left hpos
  have he_sum : ∀ i : Fin n, ∑ k : Fin (n + 1), e.1 i.castSucc k.succ = 0 := fun i => by
    have hsum := e.2.1 i.castSucc; rw [Fin.sum_univ_succ, he_zero i, zero_add] at hsum; exact hsum
  -- The exact `n × n` linear map `M₀ i j = e.1 i.castSucc j.castSucc.succ` and its explicit inverse!
  let M₀ : Matrix (Fin n) (Fin n) ℝ := fun i j => e.1 i.castSucc j.castSucc.succ
  let M₀_inv : Matrix (Fin n) (Fin n) ℝ := fun j i => e.1 i.castSucc j.castSucc.succ - e.1 i.castSucc (Fin.last n).succ
  have hM₀_mul : M₀ * M₀_inv = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [M₀, M₀_inv]
    have h1 : ∑ j : Fin n, e.1 i.castSucc j.castSucc.succ *
        (e.1 l.castSucc j.castSucc.succ - e.1 l.castSucc (Fin.last n).succ) =
        ∑ k : Fin (n + 1), e.1 i.castSucc k.succ * e.1 l.castSucc k.succ := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hsum_i : ∑ j : Fin n, e.1 i.castSucc j.castSucc.succ = -e.1 i.castSucc (Fin.last n).succ := by
        have := he_sum i; rw [Fin.sum_univ_castSucc] at this; linarith
      rw [hsum_i]; ring
    rw [h1]
    have hdot := e.2.2 i.castSucc l.castSucc
    dsimp only [dotV] at hdot
    rw [Fin.sum_univ_succ, he_zero i, zero_mul, zero_add] at hdot
    simpa [Fin.castSucc_inj] using hdot
  have hM₀_det : M₀.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hM₀_mul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    norm_num at this
  -- `M₀ᵀ` is invertible too! Pick sign `s ∈ {1, -1}` from `gl_connect_id_or_refl0 M₀ᵀ`!
  let M := M₀.transpose
  have hM_det : M.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hgl := gl_connect_id_or_refl0 M hM_det
  -- Choose `s = 1` if `M` connects to `1`, `s = -1` if `M` connects to `refl0Mat n`.
  classical
  refine ⟨if Nonempty (GLPath n M 1) then 1 else -1,
    by split_ifs <;> [left; right] <;> rfl, ?_⟩
  intro X _ x₀ ε hε hε1 R hR hbd g hg
  letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
  -- Define exact linear simplex lift `L z k = 1/(n+1) + a * ∑ i, z i * e_i(k.succ)`.
  let L (z : Fin n → ℝ) : Fin (n + 1) → ℝ :=
    fun k => 1 / ((n + 1 : ℕ) : ℝ) + a * ∑ i : Fin n, z i * e.1 i.castSucc k.succ
  have hL_sum : ∀ z : Fin n → ℝ, ∑ k : Fin (n + 1), L z k = 1 := fun z => by
    dsimp only [L]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_comm]
    have h0 : ∑ i : Fin n, ∑ k : Fin (n + 1), z i * e.1 i.castSucc k.succ = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, he_sum i, mul_zero]
    rw [h0, mul_zero, add_zero]; field_simp
  have hL_dist : ∀ z : Fin n → ℝ,
      ∑ k : Fin (n + 1), (L z k - 1 / ((n + 1 : ℕ) : ℝ)) ^ 2 = a ^ 2 * dotV z z := fun z => by
    have : ∀ k : Fin (n + 1), (L z k - 1 / ((n + 1 : ℕ) : ℝ)) ^ 2 =
        a ^ 2 * (∑ i : Fin n, z i * e.1 i.castSucc k.succ) ^ 2 := fun k => by dsimp [L]; ring
    simp_rw [this, ← Finset.mul_sum]
    congr 1
    have hswap : ∑ k : Fin (n + 1), (∑ i : Fin n, z i * e.1 i.castSucc k.succ) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, z i * z j * (∑ k : Fin (n + 1), e.1 i.castSucc k.succ * e.1 j.castSucc k.succ) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]; dsimp only [dotV]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have hdot := e.2.2 i.castSucc i.castSucc
      dsimp only [dotV] at hdot; rw [Fin.sum_univ_succ, he_zero i, zero_mul, zero_add] at hdot
      rw [if_pos rfl] at hdot; rw [hdot, mul_one]
    · intro j _ hji
      have hdot := e.2.2 i.castSucc j.castSucc
      dsimp only [dotV] at hdot; rw [Fin.sum_univ_succ, he_zero i, zero_mul, zero_add] at hdot
      rw [if_neg (by simpa [Fin.castSucc_inj] using hji.symm)] at hdot; rw [hdot, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  -- Exact recovery on `faceMap n 0 t`!
  have hface_stereo : ∀ t : Simp n,
      let v := (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).1
      let y := stereoTo e v
      dotV y y < 1 ∧ L ((2 / (1 - dotV y y)) • y) = t.1 := by
    intro t
    set w : Fin (n + 2) → ℝ := (faceMap n 0 t).1 - baryCoord n
    have hw_0 : w 0 = -1 / ((n + 2 : ℕ) : ℝ) := by
      dsimp [w, baryCoord]; rw [faceMap_apply_same]; ring
    have hw_s : ∀ k : Fin (n + 1), w k.succ = t.1 k - 1 / ((n + 2 : ℕ) : ℝ) := fun k => by
      dsimp [w, baryCoord]
      have : (0 : Fin (n + 2)).succAbove k = k.succ := by apply Fin.ext; rw [succAbove_val]; simp
      rw [← this, faceMap_apply_succAbove]
    have hw_ne : w ≠ 0 := fun h0 => by
      have h0' : w 0 = 0 := congrFun h0 0
      rw [hw_0] at h0'
      have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith [show -1 / ((n + 2 : ℕ) : ℝ) = -(1 / ((n + 2 : ℕ) : ℝ)) by ring]
    set N := nrmV w
    have hN_pos : 0 < N := lt_of_le_of_ne (nrmV_nonneg w) (Ne.symm fun h => hw_ne ((nrmV_eq_zero_iff w).mp h))
    have hv_eq : (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).1 = N⁻¹ • w := rfl
    have hdp : dotV (N⁻¹ • w) (pole e) = -a / N := by
      rw [dotV_smul_left]; dsimp only [dotV]; rw [Fin.sum_univ_succ, hw_0, hpole_0]
      have htail : ∑ k : Fin (n + 1), w k.succ * pole e k.succ = -a / ((n + 2 : ℕ) : ℝ) := by
        simp_rw [hw_s, hpole_succ]
        rw [show (∑ k : Fin (n + 1), (t.1 k - 1 / ((n + 2 : ℕ) : ℝ)) * -a) =
          -a * ∑ k : Fin (n + 1), (t.1 k - 1 / ((n + 2 : ℕ) : ℝ)) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
        rw [Finset.sum_sub_distrib, t.2.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp; push_cast; ring
      rw [htail]
      have : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; push_cast; ring
    have hde : ∀ i : Fin n, dotV (N⁻¹ • w) (e.1 i.castSucc) = N⁻¹ * ∑ k : Fin (n + 1), t.1 k * e.1 i.castSucc k.succ := by
      intro i; rw [dotV_smul_left]; congr 1
      dsimp only [dotV]; rw [Fin.sum_univ_succ, he_zero i, mul_zero, zero_add]
      simp_rw [hw_s, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, he_sum i, mul_zero, sub_zero]
    have h1mdp : 1 - dotV (N⁻¹ • w) (pole e) = (N + a) / N := by rw [hdp]; field_simp; ring
    have hden_pos : 0 < N + a := by linarith
    have hy_val : ∀ i : Fin n, stereoTo e (N⁻¹ • w) i = (∑ k : Fin (n + 1), t.1 k * e.1 i.castSucc k.succ) / (N + a) := by
      intro i; dsimp only [stereoTo]; rw [hde i, h1mdp]; field_simp
    have hsum_sq : ∑ i : Fin n, dotV (N⁻¹ • w) (e.1 i.castSucc) ^ 2 + dotV (N⁻¹ • w) (pole e) ^ 2 = 1 := by
      have hv_unit : dotV (N⁻¹ • w) (N⁻¹ • w) = 1 := (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).2.2
      have horth' := mul_eq_one_comm.mp (frameMat_mul_transpose e)
      have hv_sum : ∑ l, (N⁻¹ • w) l = 0 := (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).2.1
      have hv_exp : N⁻¹ • w = ∑ i : Fin (n + 1), dotV (N⁻¹ • w) (e.1 i) • e.1 i := by
        funext l
        have hsum : ∑ i : Fin (n + 2), frameMat e i l * dotV (N⁻¹ • w) (frameMat e i) = (N⁻¹ • w) l := by
          dsimp only [dotV]
          calc ∑ i, frameMat e i l * ∑ m, (N⁻¹ • w) m * frameMat e i m
              = ∑ i, ∑ m, frameMat e i l * ((N⁻¹ • w) m * frameMat e i m) :=
                Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            _ = ∑ m, ∑ i, frameMat e i l * ((N⁻¹ • w) m * frameMat e i m) := Finset.sum_comm
            _ = ∑ m, (N⁻¹ • w) m * ∑ i, (frameMat e).transpose l i * frameMat e i m := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]; ring
            _ = ∑ m, (N⁻¹ • w) m * (if l = m then 1 else 0) :=
                Finset.sum_congr rfl fun m _ => congrArg _ (congrFun (congrFun horth' l) m)
            _ = (N⁻¹ • w) l := by simp
        rw [← hsum, Fin.sum_univ_castSucc]
        simp only [frameMat, Fin.snoc_last, Fin.snoc_castSucc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hn0 : dotV (N⁻¹ • w) (normalVec n) = 0 := by
          dsimp only [dotV, normalVec]; rw [← Finset.sum_mul, hv_sum, zero_mul]
        rw [hn0, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      conv_lhs at hv_unit => rw [hv_exp]
      rw [dotV_sum_left] at hv_unit
      have hterm : ∀ i : Fin (n + 1), dotV (dotV (N⁻¹ • w) (e.1 i) • e.1 i)
          (∑ j, dotV (N⁻¹ • w) (e.1 j) • e.1 j) = dotV (N⁻¹ • w) (e.1 i) ^ 2 := fun i => by
        rw [dotV_sum_right, Finset.sum_eq_single i]
        · rw [dotV_smul_left, dotV_smul_right, e.2.2, if_pos rfl]; ring
        · intro j _ hji; rw [dotV_smul_left, dotV_smul_right, e.2.2, if_neg hji.symm]; ring
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [Finset.sum_congr rfl fun i _ => hterm i, Fin.sum_univ_castSucc] at hv_unit
      exact hv_unit
    have hy_sq : dotV (stereoTo e (N⁻¹ • w)) (stereoTo e (N⁻¹ • w)) = (N - a) / (N + a) := by
      have h1 : dotV (stereoTo e (N⁻¹ • w)) (stereoTo e (N⁻¹ • w)) =
          (∑ i : Fin n, dotV (N⁻¹ • w) (e.1 i.castSucc) ^ 2) / (1 - dotV (N⁻¹ • w) (pole e)) ^ 2 := by
        dsimp only [dotV, stereoTo]
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [← sq, div_pow]
      rw [h1, show ∑ i : Fin n, dotV (N⁻¹ • w) (e.1 i.castSucc) ^ 2 = 1 - dotV (N⁻¹ • w) (pole e) ^ 2 by linarith,
          h1mdp, hdp]
      field_simp [hN_pos.ne', hden_pos.ne']; ring
    have hy_lt1 : dotV (stereoTo e (N⁻¹ • w)) (stereoTo e (N⁻¹ • w)) < 1 := by
      rw [hy_sq, div_lt_one hden_pos]; linarith
    refine ⟨hy_lt1, ?_⟩
    have hscale : 2 / (1 - dotV (stereoTo e (N⁻¹ • w)) (stereoTo e (N⁻¹ • w))) = (N + a) / a := by
      rw [hy_sq]; field_simp [ha_pos.ne', hden_pos.ne']; ring
    have hz_val : ∀ i : Fin n, ((2 / (1 - dotV (stereoTo e (N⁻¹ • w)) (stereoTo e (N⁻¹ • w)))) •
        stereoTo e (N⁻¹ • w)) i = (1 / a) * ∑ k : Fin (n + 1), t.1 k * e.1 i.castSucc k.succ := fun i => by
      dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hscale, hy_val i]; field_simp
    -- Expand `u := (0, t_0 - 1/(n+1), ..., t_n - 1/(n+1))` in the orthonormal basis `e.1`!
    let u : Fin (n + 2) → ℝ := Fin.cons 0 (fun k : Fin (n + 1) => t.1 k - 1 / ((n + 1 : ℕ) : ℝ))
    have hu_sum : ∑ l : Fin (n + 2), u l = 0 := by
      rw [Fin.sum_univ_succ]; simp only [u, Fin.cons_zero, Fin.cons_succ, zero_add]
      rw [Finset.sum_sub_distrib, t.2.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp; ring
    have hu_pole : dotV u (pole e) = 0 := by
      dsimp only [dotV]; rw [Fin.sum_univ_succ]
      simp only [u, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, hpole_succ]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, t.2.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp; ring
    have hu_e : ∀ i : Fin n, dotV u (e.1 i.castSucc) = ∑ k : Fin (n + 1), t.1 k * e.1 i.castSucc k.succ := fun i => by
      dsimp only [dotV]; rw [Fin.sum_univ_succ]
      simp only [u, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, he_sum i, mul_zero, sub_zero]
    have horth' := mul_eq_one_comm.mp (frameMat_mul_transpose e)
    have hu_exp : u = ∑ i : Fin (n + 1), dotV u (e.1 i) • e.1 i := by
      funext l
      have hsum : ∑ i : Fin (n + 2), frameMat e i l * dotV u (frameMat e i) = u l := by
        dsimp only [dotV]
        calc ∑ i, frameMat e i l * ∑ m, u m * frameMat e i m
            = ∑ i, ∑ m, frameMat e i l * (u m * frameMat e i m) :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ m, ∑ i, frameMat e i l * (u m * frameMat e i m) := Finset.sum_comm
          _ = ∑ m, u m * ∑ i, (frameMat e).transpose l i * frameMat e i m := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]; ring
          _ = ∑ m, u m * (if l = m then 1 else 0) :=
              Finset.sum_congr rfl fun m _ => congrArg _ (congrFun (congrFun horth' l) m)
          _ = u l := by simp
      rw [← hsum, Fin.sum_univ_castSucc]
      simp only [frameMat, Fin.snoc_last, Fin.snoc_castSucc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hn0 : dotV u (normalVec n) = 0 := by
        dsimp only [dotV, normalVec]; rw [← Finset.sum_mul, hu_sum, zero_mul]
      rw [hn0, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    funext k
    have hk := congrFun hu_exp k.succ
    rw [Fin.sum_univ_castSucc] at hk
    rw [show dotV u (e.1 (Fin.last n)) = 0 from hu_pole, zero_smul, add_zero] at hk
    simp only [u, Fin.cons_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    have hsum_eq : a * ∑ i : Fin n, ((2 / (1 - dotV (stereoTo e (N⁻¹ • w)) (stereoTo e (N⁻¹ • w)))) •
        stereoTo e (N⁻¹ • w)) i * e.1 i.castSucc k.succ =
        ∑ i : Fin n, dotV u (e.1 i.castSucc) * e.1 i.castSucc k.succ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz_val i, hu_e i]; field_simp [ha_pos.ne']
    change 1 / ((n + 1 : ℕ) : ℝ) + a * ∑ i : Fin n, ((2 / (1 - dotV (stereoTo e (N⁻¹ • w)) (stereoTo e (N⁻¹ • w)))) •
        stereoTo e (N⁻¹ • w)) i * e.1 i.castSucc k.succ = t.1 k
    rw [hsum_eq, ← hk]; ring
  -- Now chain the 4 elementary homotopies!
  -- First handle the trivial case `∀ t, g t = x₀`.
  by_cases hg_triv : ∀ t : Simp n, g t = x₀
  · have hL : (stereoLoop e R hR
        ⟨fun v => faceBump 0 ε hε hε1 g hg ((bdryToSphere n).symm v),
         (faceBump 0 ε hε hε1 g hg).continuous.comp (bdryToSphere n).symm.continuous⟩
        (fun y hy => hbd y hy g hg)) = cubeConst n X x₀ := by
      apply Subtype.ext; apply ContinuousMap.ext; intro x
      change faceBump 0 ε hε hε1 g hg _ = x₀
      dsimp only [faceBump, ContinuousMap.coe_mk]
      split_ifs
      · dsimp only [shrinkFace]; split_ifs
        · exact hg_triv _
        · rfl
      · rfl
    have hR' : (⟨⟨fun x => g ((simpCubeEquiv n).symm x), g.continuous.comp (simpCubeEquiv n).symm.continuous⟩,
         fun x hx => hg _ ((simpCubeEquiv_mem_bdry n _).mp (by rwa [(simpCubeEquiv n).apply_symm_apply]))⟩ :
         CubeLoop n X x₀) = cubeConst n X x₀ := by
      apply Subtype.ext; apply ContinuousMap.ext; intro x; exact hg_triv _
    rw [hL, hR']
    change (0 : PiN n X x₀) = _ • (0 : PiN n X x₀)
    simp
  push Not at hg_triv
  obtain ⟨t₀, ht₀_ne⟩ := hg_triv
  -- From `hbd`, prove `stereoInv e y` is outside the open face `Δ_0(ε)` whenever `∃ i, R ≤ |y i|`.
  have hbd_out : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
      ∀ (t : Simp n), (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).1 = stereoInv e y →
        ¬ (∀ k : Fin (n + 1), (1 - ε) / ((n + 1 : ℕ) : ℝ) < t.1 k) := by
    intro y hy t ht hlt
    let low := (1 - ε) / ((n + 1 : ℕ) : ℝ)
    let u : Simp n := ⟨fun k => (t.1 k - low) / ε,
      ⟨fun k => div_nonneg (sub_nonneg.mpr (hlt k).le) hε.le,
       by rw [← Finset.sum_div, Finset.sum_sub_distrib, t.2.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          dsimp only [low]; field_simp [hε.ne']; ring⟩⟩
    have hu_pos : ∀ k : Fin (n + 1), 0 < u.1 k := fun k => div_pos (sub_pos.mpr (hlt k)) hε
    have ht0_pos : ∀ k : Fin (n + 1), 0 < t₀.1 k := fun k => by
      by_contra hnp; push Not at hnp
      exact ht₀_ne (hg t₀ ⟨k, le_antisymm hnp (t₀.2.1 k)⟩)
    let cu : Cube n := simpCubeEquiv n u
    let c0 : Cube n := simpCubeEquiv n t₀
    have hcu_int : ∀ i : Fin n, 0 < (cu i : ℝ) ∧ (cu i : ℝ) < 1 := fun i => by
      constructor
      · by_contra h; push Not at h
        have h0 : cu i = 0 := Subtype.ext (le_antisymm h (cu i).2.1)
        obtain ⟨k, hk⟩ := (simpCubeEquiv_mem_bdry n u).mp ⟨i, Or.inl h0⟩
        linarith [hu_pos k]
      · by_contra h; push Not at h
        have h1 : cu i = 1 := Subtype.ext (le_antisymm (cu i).2.2 h)
        obtain ⟨k, hk⟩ := (simpCubeEquiv_mem_bdry n u).mp ⟨i, Or.inr h1⟩
        linarith [hu_pos k]
    have hc0_int : ∀ i : Fin n, 0 < (c0 i : ℝ) ∧ (c0 i : ℝ) < 1 := fun i => by
      constructor
      · by_contra h; push Not at h
        have h0 : c0 i = 0 := Subtype.ext (le_antisymm h (c0 i).2.1)
        obtain ⟨k, hk⟩ := (simpCubeEquiv_mem_bdry n t₀).mp ⟨i, Or.inl h0⟩
        exact ht₀_ne (hg t₀ ⟨k, hk⟩)
      · by_contra h; push Not at h
        have h1 : c0 i = 1 := Subtype.ext (le_antisymm (c0 i).2.2 h)
        obtain ⟨k, hk⟩ := (simpCubeEquiv_mem_bdry n t₀).mp ⟨i, Or.inr h1⟩
        exact ht₀_ne (hg t₀ ⟨k, hk⟩)
    -- Piecewise-linear map `φ : Cube n → Cube n` fixing `bdryCube n` and sending `cu ↦ c0`.
    let φcoord (i : Fin n) (s : unitInterval) : unitInterval :=
      clampI (if (s : ℝ) ≤ (cu i : ℝ) then ((c0 i : ℝ) / (cu i : ℝ)) * (s : ℝ)
        else (c0 i : ℝ) + ((1 - (c0 i : ℝ)) / (1 - (cu i : ℝ))) * ((s : ℝ) - (cu i : ℝ)))
    have hφ_cont : Continuous (fun q : Cube n => (fun i => φcoord i (q i) : Cube n)) :=
      continuous_pi fun i => continuous_clampI.comp <|
        Continuous.if_le
          (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i)))
          (continuous_const.add (continuous_const.mul
            ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const)))
          (continuous_subtype_val.comp (continuous_apply i)) continuous_const
          (fun q hq => by
            change (q i : ℝ) = (cu i : ℝ) at hq
            rw [hq, div_mul_cancel₀ _ (hcu_int i).1.ne']; ring)
    let φ : C(Cube n, Cube n) := ⟨fun q i => φcoord i (q i), hφ_cont⟩
    have hφ_cu : φ cu = c0 := by
      funext i; apply Subtype.ext; dsimp only [φ, φcoord, ContinuousMap.coe_mk]
      rw [if_pos le_rfl, div_mul_cancel₀ _ (hcu_int i).1.ne']
      exact clampI_of_mem (c0 i).2.1 (c0 i).2.2
    have hφ_bdry : ∀ q ∈ bdryCube n, φ q ∈ bdryCube n := by
      rintro q ⟨i, hi | hi⟩
      · refine ⟨i, Or.inl (Subtype.ext ?_)⟩
        dsimp only [φ, φcoord, ContinuousMap.coe_mk]
        rw [hi, Set.Icc.coe_zero, if_pos (hcu_int i).1.le, mul_zero]
        exact clampI_of_mem (by norm_num) (by norm_num)
      · refine ⟨i, Or.inr (Subtype.ext ?_)⟩
        dsimp only [φ, φcoord, ContinuousMap.coe_mk]
        have hgt : ¬ (1 : ℝ) ≤ (cu i : ℝ) := not_le_of_gt (hcu_int i).2
        rw [hi, Set.Icc.coe_one, if_neg hgt]
        have : (c0 i : ℝ) + (1 - (c0 i : ℝ)) / (1 - (cu i : ℝ)) * (1 - (cu i : ℝ)) = 1 := by
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hcu_int i).2.ne')]; ring
        rw [this]; exact clampI_of_mem (by norm_num) (by norm_num)
    let g' : C(Simp n, X) := g.comp ⟨fun w => (simpCubeEquiv n).symm (φ (simpCubeEquiv n w)),
      (simpCubeEquiv n).symm.continuous.comp (φ.continuous.comp (simpCubeEquiv n).continuous)⟩
    have hg' : ∀ w ∈ bdrySimp n, g' w = x₀ := fun w hw => by
      dsimp only [g', ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      exact hg _ ((simpCubeEquiv_mem_bdry n _).mp (by
        rw [(simpCubeEquiv n).apply_symm_apply]
        exact hφ_bdry _ ((simpCubeEquiv_mem_bdry n w).mpr hw)))
    have hval : faceBump 0 ε hε hε1 g' hg' ((bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩) = g t₀ := by
      have hsym : (bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩ =
          ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩ := by
        apply (bdryToSphere n).injective
        rw [(bdryToSphere n).apply_symm_apply]
        exact Subtype.ext ht.symm
      rw [hsym]
      dsimp only [faceBump, ContinuousMap.coe_mk]
      rw [dif_pos (faceMap_apply_same n 0 t)]
      have hdrop : (⟨fun i => (faceMap n 0 t).1 ((0 : Fin (n + 2)).succAbove i),
          ⟨fun i => (faceMap n 0 t).2.1 _, by
            have hs := (faceMap n 0 t).2.2
            rw [Fin.sum_univ_succAbove _ 0, faceMap_apply_same, zero_add] at hs; exact hs⟩⟩ : Simp n) = t := by
        apply Subtype.ext; funext i; exact faceMap_apply_succAbove n 0 i t
      rw [hdrop]
      dsimp only [shrinkFace]
      rw [dif_pos fun k => (hlt k).le]
      change g ((simpCubeEquiv n).symm (φ (simpCubeEquiv n u))) = g t₀
      rw [show simpCubeEquiv n u = cu from rfl, hφ_cu, (simpCubeEquiv n).symm_apply_apply]
    exact ht₀_ne (hval.symm.trans (hbd y hy g' hg'))
  -- Step 1: Shrink `ε` down to `ε₀ = min ε (a / (4 * √(n + 1)))`.
  let ε₀ : ℝ := min ε (a / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ)))
  have hε₀_pos : 0 < ε₀ := lt_min hε (by positivity)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le1 : ε₀ ≤ 1 := le_trans hε₀_le hε1
  have hL_ball : ∀ z : Fin n → ℝ,
      (∀ k : Fin (n + 1), (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L z k) → dotV z z ≤ 1 / 16 := by
    intro z hlo
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have habs : ∀ k : Fin (n + 1), |L z k - 1 / ((n + 1 : ℕ) : ℝ)| ≤ ε₀ := fun k => by
      have hlo_k : -ε₀ / ((n + 1 : ℕ) : ℝ) ≤ L z k - 1 / ((n + 1 : ℕ) : ℝ) := by
        have := hlo k; field_simp at this ⊢; linarith
      have hsum0 : ∑ l : Fin (n + 1), (L z l - 1 / ((n + 1 : ℕ) : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hL_sum z, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp; ring
      have hhi_k : L z k - 1 / ((n + 1 : ℕ) : ℝ) ≤ ε₀ := by
        have hsplit : (L z k - 1 / ((n + 1 : ℕ) : ℝ)) +
            ∑ l ∈ Finset.univ.erase k, (L z l - 1 / ((n + 1 : ℕ) : ℝ)) = 0 := by
          rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ k)]; exact hsum0
        have hrest : (n : ℝ) * (-ε₀ / ((n + 1 : ℕ) : ℝ)) ≤
            ∑ l ∈ Finset.univ.erase k, (L z l - 1 / ((n + 1 : ℕ) : ℝ)) := by
          calc _ = ∑ _l ∈ Finset.univ.erase k, (-ε₀ / ((n + 1 : ℕ) : ℝ)) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_fin, nsmul_eq_mul]; simp
            _ ≤ _ := Finset.sum_le_sum fun l _ => by have := hlo l; field_simp at this ⊢; linarith
        have hmul : (n : ℝ) * ε₀ / ((n + 1 : ℕ) : ℝ) ≤ ε₀ := by
          rw [div_le_iff₀ hpos]; nlinarith [show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by push_cast; linarith]
        have hneg_eq : (n : ℝ) * (-ε₀ / ((n + 1 : ℕ) : ℝ)) = -((n : ℝ) * ε₀ / ((n + 1 : ℕ) : ℝ)) := by ring
        have : L z k - 1 / ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * ε₀ / ((n + 1 : ℕ) : ℝ) := by linarith
        linarith
      rw [abs_le]; constructor
      · have : -ε₀ ≤ -ε₀ / ((n + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hpos]; nlinarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n]
        linarith
      · exact hhi_k
    have hsq_le : a ^ 2 * dotV z z ≤ ((n + 1 : ℕ) : ℝ) * ε₀ ^ 2 := by
      rw [← hL_dist z]
      calc ∑ k : Fin (n + 1), (L z k - 1 / ((n + 1 : ℕ) : ℝ)) ^ 2
          ≤ ∑ _k : Fin (n + 1), ε₀ ^ 2 := Finset.sum_le_sum fun k _ => by
            nlinarith [sq_abs (L z k - 1 / ((n + 1 : ℕ) : ℝ)), habs k, abs_nonneg (L z k - 1 / ((n + 1 : ℕ) : ℝ))]
        _ = ((n + 1 : ℕ) : ℝ) * ε₀ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hε₀_bd : ε₀ ^ 2 ≤ a ^ 2 / (16 * ((n + 1 : ℕ) : ℝ)) := by
      have hle : ε₀ ≤ a / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ)) := min_le_right _ _
      calc ε₀ ^ 2 ≤ (a / (4 * Real.sqrt ((n + 1 : ℕ) : ℝ))) ^ 2 := by nlinarith
        _ = a ^ 2 / (16 * ((n + 1 : ℕ) : ℝ)) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hpos_a2 : 0 < a ^ 2 := by positivity
    have hstep : ((n + 1 : ℕ) : ℝ) * ε₀ ^ 2 ≤ a ^ 2 / 16 := by
      calc ((n + 1 : ℕ) : ℝ) * ε₀ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * (a ^ 2 / (16 * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hε₀_bd (by positivity)
        _ = a ^ 2 / 16 := by field_simp
    nlinarith
  have hbd_eps : ∀ (ε' : ℝ) (hε' : 0 < ε') (hε'e : ε' ≤ ε) (y : Fin n → ℝ),
      (∃ i : Fin n, R ≤ |y i|) →
      faceBump 0 ε' hε' (le_trans hε'e hε1) g hg
        ((bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩) = x₀ := by
    intro ε' hε' hε'e y hy
    set x := (bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩
    dsimp only [faceBump, ContinuousMap.coe_mk]
    split_ifs with hx0
    · let t : Simp n := ⟨fun i => x.1.1 ((0 : Fin (n + 2)).succAbove i),
        ⟨fun _ => x.1.2.1 _, by have hs := x.1.2.2; rw [Fin.sum_univ_succAbove _ 0, hx0, zero_add] at hs; exact hs⟩⟩
      have htx : faceMap n 0 t = x.1 := by
        apply Subtype.ext; funext k; refine Fin.succAboveCases 0 ?_ ?_ k
        · rw [faceMap_apply_same, hx0]
        · intro i; exact faceMap_apply_succAbove n 0 i t
      have hnot := hbd_out y hy t (by
        have h1 : (⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩ : bdrySimp (n + 1)) = x := Subtype.ext htx
        rw [h1, (bdryToSphere n).apply_symm_apply])
      dsimp only [shrinkFace]
      split_ifs with hall
      · by_contra hne
        apply hnot; intro k
        have hlo_t : (1 - ε') / ((n + 1 : ℕ) : ℝ) < t.1 k := by
          by_contra hle; push Not at hle
          have heq : t.1 k = (1 - ε') / ((n + 1 : ℕ) : ℝ) := le_antisymm hle (hall k)
          exact hne (hg _ ⟨k, by change (t.1 k - (1 - ε') / ((n + 1 : ℕ) : ℝ)) / ε' = 0; rw [heq, sub_self, zero_div]⟩)
        have hmono : (1 - ε) / ((n + 1 : ℕ) : ℝ) ≤ (1 - ε') / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      · rfl
    · rfl
  -- Helper for `faceBump 0 ε₀` as a map `ℝⁿ → X`!
  let fε₀ : C(Fin n → ℝ, X) :=
    ⟨fun y => faceBump 0 ε₀ hε₀_pos hε₀_le1 g hg ((bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩),
     (faceBump 0 ε₀ hε₀_pos hε₀_le1 g hg).continuous.comp
       ((bdryToSphere n).symm.continuous.comp
         (Continuous.subtype_mk (continuous_stereoInv.comp (continuous_const.prodMk continuous_id)) _))⟩
  have hfε₀_bdry : ∀ y, (∃ i : Fin n, R ≤ |y i|) → fε₀ y = x₀ := hbd_eps ε₀ hε₀_pos hε₀_le
  -- Homotopy 1: `ε → ε₀` on radius `R`.
  let H1_fn (p : unitInterval × (Fin n → ℝ)) : X :=
    let ε' := (1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * ε₀
    have hε'_pos : 0 < ε' := by nlinarith [p.1.2.1, p.1.2.2]
    have hε'_le1 : ε' ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
    faceBump 0 ε' hε'_pos hε'_le1 g hg ((bdryToSphere n).symm ⟨stereoInv e p.2, stereoInv_mem_SV e p.2⟩)
  have hH1_cont : Continuous H1_fn := by
    let F : Set (unitInterval × (Fin n → ℝ)) :=
      {p | ((bdryToSphere n).symm ⟨stereoInv e p.2, stereoInv_mem_SV e p.2⟩).1.1 0 = 0}
    let G : Set (unitInterval × (Fin n → ℝ)) :=
      {p | ∃ k : Fin (n + 2), k ≠ 0 ∧
        ((bdryToSphere n).symm ⟨stereoInv e p.2, stereoInv_mem_SV e p.2⟩).1.1 k = 0}
    let xof (p : unitInterval × (Fin n → ℝ)) : bdrySimp (n + 1) :=
      (bdryToSphere n).symm ⟨stereoInv e p.2, stereoInv_mem_SV e p.2⟩
    have hxof_c : Continuous xof := (bdryToSphere n).symm.continuous.comp
      (Continuous.subtype_mk (continuous_stereoInv.comp (continuous_const.prodMk continuous_snd)) _)
    have hFc : IsClosed F := isClosed_eq ((continuous_apply 0).comp (continuous_subtype_val.comp (continuous_subtype_val.comp hxof_c))) continuous_const
    have hGc : IsClosed G := by
      have : G = ⋃ (k : {k : Fin (n + 2) // k ≠ 0}), {p | (xof p).1.1 k.1 = 0} := by ext p; simp [G, xof]
      rw [this]
      exact isClosed_iUnion_of_finite fun k =>
        isClosed_eq ((continuous_apply k.1).comp (continuous_subtype_val.comp (continuous_subtype_val.comp hxof_c))) continuous_const
    have hcov : F ∪ G = Set.univ := Set.eq_univ_of_forall fun p => by
      rcases (xof p).2 with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl hk
      · exact Or.inr ⟨k, hk0, hk⟩
    have hcontF : ContinuousOn H1_fn F := by
      rw [continuousOn_iff_continuous_domRestrict]
      let εp (p : F) : {r : ℝ // ε₀ ≤ r} :=
        ⟨(1 - (p.1.1 : ℝ)) * ε + (p.1.1 : ℝ) * ε₀, by nlinarith [p.1.1.2.1, p.1.1.2.2]⟩
      let liftF (p : F) : Simp n :=
        ⟨fun i => (xof p.1).1.1 ((0 : Fin (n + 2)).succAbove i),
         ⟨fun _ => (xof p.1).1.2.1 _, by
           have hs := (xof p.1).1.2.2; rw [Fin.sum_univ_succAbove _ 0, p.2, zero_add] at hs; exact hs⟩⟩
      have heq : F.domRestrict H1_fn = fun p : F =>
          shrinkFace g hg (εp p).1 (lt_of_lt_of_le hε₀_pos (εp p).2) (liftF p) := by
        funext p; rw [Set.domRestrict_apply]; dsimp only [H1_fn, faceBump, ContinuousMap.coe_mk]
        exact dif_pos p.2
      rw [heq]
      exact (continuous_shrinkFace_family g hg ε₀ hε₀_pos).comp
        ((Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).mul continuous_const).add
              ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul continuous_const)) _).prodMk
          (Continuous.subtype_mk (continuous_pi fun i =>
            (continuous_apply ((0 : Fin (n + 2)).succAbove i)).comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp (hxof_c.comp continuous_subtype_val)))) _))
    have hcontG : ContinuousOn H1_fn G :=
      continuous_const.continuousOn.congr fun p ⟨k, hk0, hk⟩ => by
        dsimp only [H1_fn, faceBump, ContinuousMap.coe_mk]
        split_ifs with hx0
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk0
          have h0 : (xof p).1.1 ((0 : Fin (n + 2)).succAbove i) = 0 := by rw [hi, hk]
          dsimp only [shrinkFace]; split_ifs with hall
          · have hlow_nn : 0 ≤ (1 - ((1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * ε₀)) / ((n + 1 : ℕ) : ℝ) :=
              div_nonneg (by nlinarith [p.1.2.1, p.1.2.2]) (by positivity)
            have hlow_0 : (1 - ((1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * ε₀)) / ((n + 1 : ℕ) : ℝ) = 0 :=
              le_antisymm (by linarith [hall i]) hlow_nn
            exact hg _ ⟨i, by
              change ((xof p).1.1 ((0 : Fin (n + 2)).succAbove i) -
                (1 - ((1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * ε₀)) / ((n + 1 : ℕ) : ℝ)) /
                ((1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * ε₀) = 0
              rw [h0, hlow_0, sub_zero, zero_div]⟩
          · rfl
        · rfl
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have : H1_fn ⁻¹' s = (F ∩ H1_fn ⁻¹' s) ∪ (G ∩ H1_fn ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [this]
    exact (hcontF.preimage_isClosed_of_isClosed hFc hs).union (hcontG.preimage_isClosed_of_isClosed hGc hs)
  have hrel1 : CubeRel
      (stereoLoop e R hR
        ⟨fun v => faceBump 0 ε hε hε1 g hg ((bdryToSphere n).symm v),
         (faceBump 0 ε hε hε1 g hg).continuous.comp (bdryToSphere n).symm.continuous⟩
        (fun y hy => hbd y hy g hg))
      (ofSupport R hR fε₀ hfε₀_bdry) :=
    ofSupport_rel_of_homotopy R hR _ _ _ hfε₀_bdry ⟨H1_fn, hH1_cont⟩
      (fun y => by
        dsimp only [H1_fn, fε₀, ContinuousMap.coe_mk, Set.Icc.coe_zero]
        have : (1 - (0 : ℝ)) * ε + (0 : ℝ) * ε₀ = ε := by ring
        simp only [this])
      (fun y => by
        dsimp only [H1_fn, fε₀, ContinuousMap.coe_mk, Set.Icc.coe_one]
        have : (1 - (1 : ℝ)) * ε + (1 : ℝ) * ε₀ = ε₀ := by ring
        simp only [this])
      (fun τ y hy => hbd_eps _ (by nlinarith [τ.2.1, τ.2.2]) (by nlinarith [τ.2.1, τ.2.2]) y hy)
  -- Key characterization of `fε₀ y`: agrees with `L ((2 / (1 - dotV y y)) • y)` and vanishes for `dotV y y ≥ 1/4`!
  have hfε₀_eq : ∀ y : Fin n → ℝ,
      fε₀ y = if h : dotV y y < 1 / 4 ∧ ∀ k : Fin (n + 1), (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L ((2 / (1 - dotV y y)) • y) k then
        g ⟨fun k => (L ((2 / (1 - dotV y y)) • y) k - (1 - ε₀) / ((n + 1 : ℕ) : ℝ)) / ε₀,
           ⟨fun k => div_nonneg (sub_nonneg.mpr (h.2 k)) hε₀_pos.le,
            by rw [← Finset.sum_div, Finset.sum_sub_distrib, hL_sum _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
               field_simp [hε₀_pos.ne']; ring⟩⟩
      else x₀ := by
    intro y
    set x := (bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩
    have hxy : (bdryToSphere n x).1 = stereoInv e y := congrArg Subtype.val ((bdryToSphere n).apply_symm_apply _)
    by_cases hx0 : x.1.1 0 = 0
    · let t : Simp n := ⟨fun i => x.1.1 ((0 : Fin (n + 2)).succAbove i),
        ⟨fun _ => x.1.2.1 _, by have hs := x.1.2.2; rw [Fin.sum_univ_succAbove _ 0, hx0, zero_add] at hs; exact hs⟩⟩
      have htx : faceMap n 0 t = x.1 := by
        apply Subtype.ext; funext k; refine Fin.succAboveCases 0 ?_ ?_ k
        · rw [faceMap_apply_same, hx0]
        · intro i; exact faceMap_apply_succAbove n 0 i t
      have hst := hface_stereo t
      dsimp only at hst
      have hy_eq : stereoTo e (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).1 = y := by
        have h1 : (⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩ : bdrySimp (n + 1)) = x := Subtype.ext htx
        rw [h1, hxy, stereoTo_stereoInv]
      rw [hy_eq] at hst
      have hLHS : fε₀ y = shrinkFace g hg ε₀ hε₀_pos t := by
        change faceBump 0 ε₀ hε₀_pos hε₀_le1 g hg x = _
        dsimp only [faceBump, ContinuousMap.coe_mk]; rw [dif_pos hx0]
      rw [hLHS]; dsimp only [shrinkFace]
      by_cases hall : ∀ k : Fin (n + 1), (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ t.1 k
      · have hdot_le : dotV y y ≤ 1 / 16 := by
          have h1 := hL_ball ((2 / (1 - dotV y y)) • y) (by rwa [hst.2])
          rw [dotV_smul_left, dotV_smul_right] at h1
          have hpos : 0 < 1 - dotV y y := by linarith [hst.1]
          have hle1 : (1 - dotV y y) ^ 2 ≤ 1 := by nlinarith [dotV_self_nonneg y]
          have h4 : 4 * dotV y y ≤ (1 / 16 : ℝ) * (1 - dotV y y) ^ 2 := by
            have hmul : (2 / (1 - dotV y y)) * ((2 / (1 - dotV y y)) * dotV y y) =
                4 * dotV y y / (1 - dotV y y) ^ 2 := by field_simp [hpos.ne']; ring
            exact (div_le_iff₀ (pow_pos hpos 2)).mp (by linarith [h1, hmul])
          have h5 : (1 / 16 : ℝ) * (1 - dotV y y) ^ 2 ≤ 1 / 16 := by linarith
          linarith
        have hcond : dotV y y < 1 / 4 ∧ ∀ k, (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L ((2 / (1 - dotV y y)) • y) k :=
          ⟨by linarith, by rwa [hst.2]⟩
        rw [dif_pos hall, dif_pos hcond]
        refine congrArg g (Subtype.ext (funext fun k => ?_))
        change (t.1 k - (1 - ε₀) / ((n + 1 : ℕ) : ℝ)) / ε₀ =
          (L ((2 / (1 - dotV y y)) • y) k - (1 - ε₀) / ((n + 1 : ℕ) : ℝ)) / ε₀
        rw [hst.2]
      · have hcond : ¬ (dotV y y < 1 / 4 ∧ ∀ k, (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L ((2 / (1 - dotV y y)) • y) k) := by
          intro h; apply hall; intro k; rw [← hst.2]; exact h.2 k
        rw [dif_neg hall, dif_neg hcond]
    · have hLHS : fε₀ y = x₀ := by
        change faceBump 0 ε₀ hε₀_pos hε₀_le1 g hg x = x₀
        dsimp only [faceBump, ContinuousMap.coe_mk]; rw [dif_neg hx0]
      rw [hLHS]
      by_cases hcond : dotV y y < 1 / 4 ∧ ∀ k, (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L ((2 / (1 - dotV y y)) • y) k
      · rw [dif_pos hcond]
        -- Impossible! Because `L ((2 / (1 - dotV y y)) • y)` gives a point on face `0` whose `stereoInv` IS `stereoInv e y`!
        exfalso
        let t : Simp n := ⟨L ((2 / (1 - dotV y y)) • y),
          ⟨fun k => le_trans (div_nonneg (by linarith) (by positivity)) (hcond.2 k), hL_sum _⟩⟩
        have hinv_t : (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).1 = stereoInv e y := by
          -- Wait: recover `stereoTo e (bdryToSphere n (faceMap n 0 t)) = y` using `hscale`!
          have hst := hface_stereo t
          have hne_z : ∀ k, (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ t.1 k := hcond.2
          have hLinj : Function.Injective L := fun z₁ z₂ hz => by
            have := hL_dist (z₁ - z₂)
            have h0 : ∀ k, L (z₁ - z₂) k - 1 / ((n + 1 : ℕ) : ℝ) = 0 := fun k => by
              have hk := congrFun hz k; dsimp only [L, Pi.sub_apply] at hk ⊢
              simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
            simp only [h0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero] at this
            have hdz : dotV (z₁ - z₂) (z₁ - z₂) = 0 := (mul_eq_zero.mp this.symm).resolve_left (by positivity)
            exact sub_eq_zero.mp ((nrmV_eq_zero_iff _).mp (by rw [nrmV, hdz, Real.sqrt_zero]))
          have hy_t : stereoTo e (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).1 = y :=
            proj_ball_inj hst.1 (by linarith [hcond.1]) (hLinj hst.2)
          let v := (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).1
          have hv_ne : v ≠ pole e := fun hpole => by
            have hw_0 : ((faceMap n 0 t).1 - baryCoord n) 0 = -1 / ((n + 2 : ℕ) : ℝ) := by
              change (faceMap n 0 t).1 0 - 1 / ((n + 2 : ℕ) : ℝ) = _; rw [faceMap_apply_same]; ring
            have hpos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
            have hw0_pos : 0 < nrmV ((faceMap n 0 t).1 - baryCoord n) :=
              lt_of_le_of_ne (nrmV_nonneg _) (Ne.symm fun hz => by
                have h0 := congrFun ((nrmV_eq_zero_iff _).mp hz) 0
                rw [hw_0, Pi.zero_apply] at h0
                linarith [show -1 / ((n + 2 : ℕ) : ℝ) = -(1 / ((n + 2 : ℕ) : ℝ)) by ring])
            have h0v : v 0 < 0 := by
              change (nrmV ((faceMap n 0 t).1 - baryCoord n))⁻¹ * ((faceMap n 0 t).1 - baryCoord n) 0 < 0
              rw [hw_0]
              exact mul_neg_of_pos_of_neg (inv_pos.mpr hw0_pos) (by linarith [show -1 / ((n + 2 : ℕ) : ℝ) = -(1 / ((n + 2 : ℕ) : ℝ)) by ring])
            have h0p : 0 < pole e 0 := by rw [hpole_0]; exact mul_pos (by positivity) ha_pos
            have heq0 : v 0 = pole e 0 := congrFun hpole 0
            linarith
          rw [← hy_t]
          exact (stereoInv_stereoTo_SV e
            (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).2.1
            (bdryToSphere n ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩).2.2 hv_ne).symm
        have heqx : x = ⟨faceMap n 0 t, faceMap_mem_bdrySimp n 0 t⟩ := by
          apply (bdryToSphere n).injective; exact Subtype.ext (hxy.trans hinv_t.symm)
        exact hx0 (by rw [heqx]; exact faceMap_apply_same n 0 t)
      · rw [dif_neg hcond]
  -- Step 2: Change radius to `max R 1`, shrink to `1`, and deform `2/(1 - ‖y‖²)` to `2`!
  have hfε₀_1 : ∀ y : Fin n → ℝ, (∃ i : Fin n, (1 : ℝ) ≤ |y i|) → fε₀ y = x₀ := by
    intro y ⟨i, hi⟩
    rw [hfε₀_eq]; refine dif_neg fun h => ?_
    have hsq : 1 ≤ dotV y y := by
      have h1 : 1 ≤ y i * y i := by
        have hab : 1 ≤ |y i| ^ 2 := by nlinarith [hi]
        rw [sq_abs, sq] at hab; exact hab
      exact le_trans h1 (Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i))
    linarith [h.1]
  let R1 := max R 1
  have hR1_pos : 0 < R1 := lt_of_lt_of_le (by norm_num) (le_max_right R 1)
  have hfε₀_R1 : ∀ y, (∃ i : Fin n, R1 ≤ |y i|) → fε₀ y = x₀ := fun y ⟨i, hi⟩ =>
    hfε₀_1 y ⟨i, le_trans (le_max_right R 1) hi⟩
  have hrel_rad : CubeRel (ofSupport R hR fε₀ hfε₀_bdry) (ofSupport 1 (by norm_num) fε₀ hfε₀_1) :=
    (cubeSetoid n X x₀).trans
      (ofSupport_mono_radius hR (le_max_left R 1) fε₀ hfε₀_bdry)
      ((cubeSetoid n X x₀).symm (ofSupport_mono_radius (by norm_num) (le_max_right R 1) fε₀ hfε₀_1))
  let scale (τ : unitInterval) (y : Fin n → ℝ) : ℝ :=
    (1 - (τ : ℝ)) * (2 / max (1 / 2) (1 - dotV y y)) + (τ : ℝ) * 2
  have hscale_c : Continuous (fun p : unitInterval × (Fin n → ℝ) => scale p.1 p.2) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.div (continuous_const.max (continuous_const.sub
        (continuous_dotV.comp (continuous_snd.prodMk continuous_snd))))
        (fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))))).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  let H2_fn (p : unitInterval × (Fin n → ℝ)) : X :=
    if h : ∀ k : Fin (n + 1), (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L (scale p.1 p.2 • p.2) k then
      g ⟨fun k => (L (scale p.1 p.2 • p.2) k - (1 - ε₀) / ((n + 1 : ℕ) : ℝ)) / ε₀,
         ⟨fun k => div_nonneg (sub_nonneg.mpr (h k)) hε₀_pos.le,
          by rw [← Finset.sum_div, Finset.sum_sub_distrib, hL_sum _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
             field_simp [hε₀_pos.ne']; ring⟩⟩
    else x₀
  have hH2_cont : Continuous H2_fn := by
    let low := (1 - ε₀) / ((n + 1 : ℕ) : ℝ)
    let m (p : unitInterval × (Fin n → ℝ)) : ℝ :=
      Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ fun k : Fin (n + 1) => L (scale p.1 p.2 • p.2) k
    have hL_c : ∀ k : Fin (n + 1), Continuous (fun p : unitInterval × (Fin n → ℝ) => L (scale p.1 p.2 • p.2) k) :=
      fun k => continuous_const.add (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
        (hscale_c.mul ((continuous_apply i).comp continuous_snd)).mul continuous_const))
    have hm_c : Continuous m := Continuous.finset_inf'_apply ⟨0, Finset.mem_univ 0⟩ fun k _ => hL_c k
    let A := {p : unitInterval × (Fin n → ℝ) | low ≤ m p}
    let B := {p : unitInterval × (Fin n → ℝ) | m p ≤ low}
    have hAc : IsClosed A := isClosed_le continuous_const hm_c
    have hBc : IsClosed B := isClosed_le hm_c continuous_const
    have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun p => le_total low (m p)
    have hcontA : ContinuousOn H2_fn A := by
      rw [continuousOn_iff_continuous_domRestrict]
      let liftA (p : A) : Simp n :=
        ⟨fun k => (L (scale p.1.1 p.1.2 • p.1.2) k - low) / ε₀,
         ⟨fun k => div_nonneg (sub_nonneg.mpr (le_trans p.2 (Finset.inf'_le _ (Finset.mem_univ k)))) hε₀_pos.le,
          by rw [← Finset.sum_div, Finset.sum_sub_distrib, hL_sum _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
             dsimp [low]; field_simp [hε₀_pos.ne']; ring⟩⟩
      have heq : A.domRestrict H2_fn = fun p : A => g (liftA p) := by
        funext p; rw [Set.domRestrict_apply]; dsimp only [H2_fn]
        exact dif_pos fun k => le_trans p.2 (Finset.inf'_le _ (Finset.mem_univ k))
      rw [heq]
      exact g.continuous.comp (Continuous.subtype_mk (continuous_pi fun k =>
        ((hL_c k).comp continuous_subtype_val |>.sub continuous_const).div_const _) _)
    have hcontB : ContinuousOn H2_fn B :=
      continuous_const.continuousOn.congr fun p hp => by
        dsimp only [H2_fn]; split_ifs with hall
        · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (n + 1) => L (scale p.1 p.2 • p.2) k)
          have heq : L (scale p.1 p.2 • p.2) k = low := le_antisymm (hk ▸ hp) (hall k)
          exact hg _ ⟨k, by dsimp; rw [heq, sub_self, zero_div]⟩
        · rfl
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have : H2_fn ⁻¹' s = (A ∩ H2_fn ⁻¹' s) ∪ (B ∩ H2_fn ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [this]
    exact (hcontA.preimage_isClosed_of_isClosed hAc hs).union (hcontB.preimage_isClosed_of_isClosed hBc hs)
  have hH2_bd : ∀ τ y, (∃ i : Fin n, (1 : ℝ) ≤ |y i|) → H2_fn (τ, y) = x₀ := by
    intro τ y ⟨i, hi⟩
    have hsq : 1 ≤ dotV y y := by
      have h1 : 1 ≤ y i * y i := by
        have hab : 1 ≤ |y i| ^ 2 := by nlinarith [hi]
        rw [sq_abs, sq] at hab; exact hab
      exact le_trans h1 (Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i))
    have hsc : 2 ≤ scale τ y := by
      dsimp only [scale]
      have hm_le : max (1 / 2 : ℝ) (1 - dotV y y) ≤ 1 := max_le (by norm_num) (by linarith [dotV_self_nonneg y])
      have hm_pos : 0 < max (1 / 2 : ℝ) (1 - dotV y y) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hdiv : 2 ≤ 2 / max (1 / 2 : ℝ) (1 - dotV y y) := by rw [le_div_iff₀ hm_pos]; linarith
      nlinarith [τ.2.1, τ.2.2]
    dsimp only [H2_fn]; refine dif_neg fun hall => ?_
    have hle := hL_ball (scale τ y • y) hall
    rw [dotV_smul_left, dotV_smul_right] at hle
    have hsc_ge : 2 ≤ scale τ y := by
      dsimp only [scale]
      have hmax_le : max (1 / 2 : ℝ) (1 - dotV y y) ≤ 1 := max_le (by norm_num) (by linarith [dotV_self_nonneg y])
      have hmax_pos : 0 < max (1 / 2 : ℝ) (1 - dotV y y) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hdiv_ge : 2 ≤ 2 / max (1 / 2 : ℝ) (1 - dotV y y) := by
        rw [le_div_iff₀ hmax_pos]; linarith
      have ht0 : 0 ≤ (τ : ℝ) := τ.2.1
      have ht1 : (τ : ℝ) ≤ 1 := τ.2.2
      nlinarith
    have hsq_ge : 1 ≤ dotV y y := by
      have hab : 1 ≤ |y i| ^ 2 := by nlinarith [hi]
      rw [sq_abs, sq] at hab
      exact le_trans hab (Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i))
    have hprod_ge : 4 ≤ scale τ y * (scale τ y * dotV y y) := by
      have h1 : 2 ≤ scale τ y * dotV y y := by nlinarith
      nlinarith
    linarith
  let f2 : C(Fin n → ℝ, X) := ⟨fun y => H2_fn (1, y), hH2_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hf2_1 : ∀ y, (∃ i : Fin n, (1 : ℝ) ≤ |y i|) → f2 y = x₀ := hH2_bd 1
  have hrel2 : CubeRel (ofSupport 1 (by norm_num) fε₀ hfε₀_1) (ofSupport 1 (by norm_num) f2 hf2_1) :=
    ofSupport_rel_of_homotopy 1 (by norm_num) fε₀ f2 hfε₀_1 hf2_1 ⟨H2_fn, hH2_cont⟩
      (fun y => by
        rw [hfε₀_eq]; dsimp only [H2_fn]
        by_cases hd : dotV y y < 1 / 4
        · have hsc : scale 0 y = 2 / (1 - dotV y y) := by
            dsimp only [scale, Set.Icc.coe_zero]
            rw [max_eq_right (by linarith)]; ring
          change (if h : ∀ k : Fin (n + 1), (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L (scale 0 y • y) k then _ else x₀) = _
          rw [hsc]
          by_cases hall : ∀ k : Fin (n + 1), (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L ((2 / (1 - dotV y y)) • y) k
          · rw [dif_pos hall, dif_pos ⟨hd, hall⟩]
          · rw [dif_neg hall, dif_neg (fun h => hall h.2)]
        · rw [dif_neg (fun h => hd h.1)]
          refine dif_neg fun hall => ?_
          have hsc : 2 ≤ scale 0 y := by
            dsimp only [scale, Set.Icc.coe_zero]
            have hm_le : max (1 / 2 : ℝ) (1 - dotV y y) ≤ 1 := max_le (by norm_num) (by linarith [dotV_self_nonneg y])
            have hm_pos : 0 < max (1 / 2 : ℝ) (1 - dotV y y) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
            rw [sub_zero, one_mul, zero_mul, add_zero, le_div_iff₀ hm_pos]; linarith
          have hle := hL_ball (scale 0 y • y) hall
          rw [dotV_smul_left, dotV_smul_right] at hle
          have hsc_ge : 2 ≤ scale 0 y := by
            dsimp only [scale, Set.Icc.coe_zero]
            have hmax_le : max (1 / 2 : ℝ) (1 - dotV y y) ≤ 1 := max_le (by norm_num) (by linarith [dotV_self_nonneg y])
            have hmax_pos : 0 < max (1 / 2 : ℝ) (1 - dotV y y) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
            have hdiv_ge : 2 ≤ 2 / max (1 / 2 : ℝ) (1 - dotV y y) := by rw [le_div_iff₀ hmax_pos]; linarith
            linarith
          have hdot_ge : 1 / 4 ≤ dotV y y := not_lt.mp hd
          have h1 : 1 / 2 ≤ scale 0 y * dotV y y := by nlinarith
          have hprod_ge : 1 ≤ scale 0 y * (scale 0 y * dotV y y) := by nlinarith
          linarith)
      (fun _ => rfl) hH2_bd
  -- Step 3: Express `f2 y = fS (((2*a)/ε₀) • M.mulVec y)` and deform `(2a/ε₀) • M` to `1` or `refl0Mat n`!
  let toSimpFn : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun v =>
    Fin.snoc (fun i : Fin n => 1 / ((n + 1 : ℕ) : ℝ) + v i)
      (1 - ∑ i : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + v i))
  let fS : (Fin n → ℝ) → X := fun v =>
    if h : gaugeS n v ≤ 1 then
      g ⟨toSimpFn v, by
        have ⟨hnn, hsum⟩ := (gaugeS_le_one_iff n v).mp h
        refine ⟨fun k => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) k
          · simp only [toSimpFn, Fin.snoc_last]; linarith
          · simp only [toSimpFn, Fin.snoc_castSucc]; exact hnn i
        · rw [Fin.sum_univ_castSucc]; simp [toSimpFn]⟩
    else x₀
  have hfSc : Continuous fS := by
    let A := {v : Fin n → ℝ | gaugeS n v ≤ 1}
    let B := {v : Fin n → ℝ | 1 ≤ gaugeS n v}
    have hAc : IsClosed A := isClosed_le (gaugeS_cont n) continuous_const
    have hBc : IsClosed B := isClosed_le continuous_const (gaugeS_cont n)
    have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun v => le_total (gaugeS n v) 1
    have hcontA : ContinuousOn fS A := by
      rw [continuousOn_iff_continuous_domRestrict]
      let liftA (v : A) : Simp n :=
        ⟨toSimpFn v.1, by
          have ⟨hnn, hsum⟩ := (gaugeS_le_one_iff n v.1).mp v.2
          refine ⟨fun k => ?_, ?_⟩
          · refine Fin.lastCases ?_ (fun i => ?_) k
            · simp only [toSimpFn, Fin.snoc_last]; linarith
            · simp only [toSimpFn, Fin.snoc_castSucc]; exact hnn i
          · rw [Fin.sum_univ_castSucc]; simp [toSimpFn]⟩
      have heq : A.domRestrict fS = fun v : A => g (liftA v) := by
        funext v; rw [Set.domRestrict_apply]; exact dif_pos v.2
      rw [heq]
      refine g.continuous.comp (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [toSimpFn, Fin.snoc_last]
        exact continuous_const.sub (continuous_finsetSum _ fun i _ =>
          continuous_const.add ((continuous_apply i).comp continuous_subtype_val))
      · simp only [toSimpFn, Fin.snoc_castSucc]
        exact continuous_const.add ((continuous_apply i).comp continuous_subtype_val)
    have hcontB : ContinuousOn fS B :=
      continuous_const.continuousOn.congr fun v hv => by
        dsimp only [fS]; split_ifs with hle
        · have ⟨_, _, hbd'⟩ := (gaugeS_eq_one_iff n v).mp (le_antisymm hle hv)
          refine hg _ ?_
          rcases hbd' with ⟨i, hi⟩ | hsum
          · exact ⟨i.castSucc, by dsimp only [toSimpFn]; rw [Fin.snoc_castSucc]; exact hi⟩
          · exact ⟨Fin.last n, by dsimp only [toSimpFn]; rw [Fin.snoc_last]; linarith⟩
        · rfl
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have : fS ⁻¹' s = (A ∩ fS ⁻¹' s) ∪ (B ∩ fS ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [this]
    exact (hcontA.preimage_isClosed_of_isClosed hAc hs).union (hcontB.preimage_isClosed_of_isClosed hBc hs)
  let R_S : ℝ := max 2 (((n + 1 : ℕ) : ℝ) * ((n : ℝ) / 2))
  have hRS_pos : 0 < R_S := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hfSb : ∀ v : Fin n → ℝ, (∃ i : Fin n, R_S ≤ |v i|) → fS v = x₀ := by
    intro v ⟨i, hi⟩
    have hCge : 2 * R_S ≤ gaugeC n v := by
      have := Finset.le_sup' (fun j => |v j|) (Finset.mem_univ i)
      unfold gaugeC; linarith
    have hSgt : 1 < gaugeS n v := by linarith [(gaugeS_le_const_mul_gaugeC n v).2, le_max_left 2 (((n + 1 : ℕ) : ℝ) * ((n : ℝ) / 2))]
    dsimp only [fS]; exact dif_neg (not_le_of_gt hSgt)
  let A_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun _ => 2 * a / ε₀) * M
  have hcoord : ∀ y : Fin n → ℝ,
      (fun k : Fin (n + 1) => (L ((2 : ℝ) • y) k - (1 - ε₀) / ((n + 1 : ℕ) : ℝ)) / ε₀) =
        toSimpFn (A_mat.mulVec y) := fun y => by
    have hinit : ∀ i : Fin n,
        (L ((2 : ℝ) • y) i.castSucc - (1 - ε₀) / ((n + 1 : ℕ) : ℝ)) / ε₀ =
          1 / ((n + 1 : ℕ) : ℝ) + (A_mat.mulVec y) i := fun i => by
      dsimp only [L, A_mat, Matrix.mulVec, dotProduct, M, M₀, Pi.smul_apply, smul_eq_mul]
      have hmul_eq : (∑ j : Fin n, ((Matrix.diagonal fun _ : Fin n => 2 * a / ε₀) *
            Matrix.transpose fun r s : Fin n => e.1 r.castSucc s.castSucc.succ) i j * y j) =
          a * (∑ j : Fin n, 2 * y j * e.1 j.castSucc i.castSucc.succ) / ε₀ := by
        rw [show a * (∑ j : Fin n, 2 * y j * e.1 j.castSucc i.castSucc.succ) / ε₀ =
            ∑ j : Fin n, (a / ε₀) * (2 * y j * e.1 j.castSucc i.castSucc.succ) by
          rw [← Finset.mul_sum]; ring]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.diagonal_mul]; dsimp only [Matrix.transpose, Matrix.of_apply]; ring
      rw [hmul_eq]; field_simp [hε₀_pos.ne']; ring
    funext k; refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [toSimpFn, Fin.snoc_last]
      have hs : ∑ l : Fin (n + 1), (L ((2 : ℝ) • y) l - (1 - ε₀) / ((n + 1 : ℕ) : ℝ)) / ε₀ = 1 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, hL_sum _, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hε₀_pos.ne']; ring
      rw [Fin.sum_univ_castSucc] at hs
      have heq := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hinit i
      linarith
    · simp only [toSimpFn, Fin.snoc_castSucc]; exact hinit i
  have hf2_eq_fS : ∀ y : Fin n → ℝ, f2 y = fS (A_mat.mulVec y) := fun y => by
    dsimp only [f2, H2_fn, fS, ContinuousMap.coe_mk]
    have hsc1 : scale 1 y = 2 := by dsimp only [scale, Set.Icc.coe_one]; ring
    rw [hsc1]
    have hiff : (∀ k : Fin (n + 1), (1 - ε₀) / ((n + 1 : ℕ) : ℝ) ≤ L ((2 : ℝ) • y) k) ↔
        gaugeS n (A_mat.mulVec y) ≤ 1 := by
      rw [gaugeS_le_one_iff]
      have hc := hcoord y
      constructor
      · intro hall; refine ⟨fun i => ?_, ?_⟩
        · have hi := congrFun hc i.castSucc; simp only [toSimpFn, Fin.snoc_castSucc] at hi
          rw [← hi]; exact div_nonneg (sub_nonneg.mpr (hall i.castSucc)) hε₀_pos.le
        · have hl := congrFun hc (Fin.last n); simp only [toSimpFn, Fin.snoc_last] at hl
          have hnn : 0 ≤ (L ((2 : ℝ) • y) (Fin.last n) - (1 - ε₀) / ((n + 1 : ℕ) : ℝ)) / ε₀ :=
            div_nonneg (sub_nonneg.mpr (hall (Fin.last n))) hε₀_pos.le
          linarith
      · rintro ⟨hnn, hsum⟩ k
        have hk := congrFun hc k
        have hpos_v : 0 ≤ toSimpFn (A_mat.mulVec y) k := by
          refine Fin.lastCases ?_ (fun i => ?_) k
          · simp only [toSimpFn, Fin.snoc_last]; linarith
          · simp only [toSimpFn, Fin.snoc_castSucc]; exact hnn i
        rw [← hk] at hpos_v
        exact sub_nonneg.mp ((div_nonneg_iff.mp hpos_v).resolve_right (fun h => by linarith) |>.1)
    by_cases h : gaugeS n (A_mat.mulVec y) ≤ 1
    · rw [dif_pos (hiff.mpr h), dif_pos h]
      congr 1; exact Subtype.ext (hcoord y)
    · rw [dif_neg (mt hiff.mp h), dif_neg h]
  let hD := GLPath.diagPos (fun _ : Fin n => 2 * a / ε₀) (fun _ => by positivity)
  have hrel_to_std : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (γ : GLPath n A_mat B),
      ∃ (R' : ℝ) (hR' : max 1 R_S ≤ R'),
        ∀ (hB : ∀ y, (∃ i : Fin n, R' ≤ |y i|) → fS (B.mulVec y) = x₀),
          CubeRel (ofSupport 1 (by norm_num) f2 hf2_1)
            (ofSupport R' (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR'))
              ⟨fun y => fS (B.mulVec y),
               hfSc.comp (continuous_pi fun i =>
                 continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))⟩ hB) := by
    intro B γ
    obtain ⟨R0, hR0, hhom⟩ := cube_linear_homotopy (by omega) γ R_S hRS_pos ⟨fS, hfSc⟩ hfSb
    let R' := max (max 1 R_S) R0
    have hR'_ge : max 1 R_S ≤ R' := le_max_left _ _
    have hR'_pos : 0 < R' := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR'_ge)
    refine ⟨R', hR'_ge, fun hB => ?_⟩
    have hf2_R' : ∀ y, (∃ i : Fin n, R' ≤ |y i|) → fS (A_mat.mulVec y) = x₀ := fun y ⟨i, hi⟩ => by
      rw [← hf2_eq_fS]; exact hf2_1 y ⟨i, le_trans (le_trans (le_max_left _ _) hR'_ge) hi⟩
    have h1 := ofSupport_mono_radius (by norm_num) (le_trans (le_max_left 1 R_S) hR'_ge) f2 hf2_1
    have h2 : ofSupport R' hR'_pos f2 (fun y ⟨i, hi⟩ => hf2_1 y ⟨i, le_trans (le_trans (le_max_left _ _) hR'_ge) hi⟩) =
        ofSupport R' hR'_pos ⟨fun y => fS (A_mat.mulVec y),
          hfSc.comp (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))⟩ hf2_R' := by
      apply Subtype.ext; apply ContinuousMap.ext; intro x; exact hf2_eq_fS _
    exact (cubeSetoid n X x₀).trans h1 (h2 ▸ hhom R' (le_max_right _ _) hf2_R' hB)
  by_cases hpos_det : Nonempty (GLPath n M 1)
  · rw [if_pos hpos_det, one_smul]
    obtain ⟨p⟩ := hpos_det
    have hγ := GLPath.mul hD p; rw [Matrix.mul_one] at hγ
    obtain ⟨R', hR', hrel3⟩ := hrel_to_std 1 hγ
    have hfS_R' : ∀ y, (∃ i : Fin n, R' ≤ |y i|) → fS ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec y) = x₀ :=
      fun y ⟨i, hi⟩ => by rw [Matrix.one_mulVec]; exact hfSb y ⟨i, le_trans (le_trans (le_max_right _ _) hR') hi⟩
    have hrel4 : CubeRel (ofSupport R' (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR')) ⟨fS, hfSc⟩
        (fun y ⟨i, hi⟩ => hfSb y ⟨i, le_trans (le_trans (le_max_right _ _) hR') hi⟩))
        (⟨⟨fun x => g ((simpCubeEquiv n).symm x), g.continuous.comp (simpCubeEquiv n).symm.continuous⟩,
          fun x hx => hg _ ((simpCubeEquiv_mem_bdry n _).mp (by rwa [(simpCubeEquiv n).apply_symm_apply]))⟩ : CubeLoop n X x₀) :=
      gaugeS_loop_eq_simpCube (by omega) g hg R' (le_trans (le_max_right _ _) hR') hfSc _
    have h4eq : ofSupport R' (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR'))
        ⟨fun y => fS ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec y),
          hfSc.comp (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))⟩ hfS_R' =
        ofSupport R' (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR')) ⟨fS, hfSc⟩
        (fun y ⟨i, hi⟩ => hfSb y ⟨i, le_trans (le_trans (le_max_right _ _) hR') hi⟩) := by
      apply Subtype.ext; apply ContinuousMap.ext; intro x; simp [Matrix.one_mulVec]
    exact piMk_eq_iff.mpr ((cubeSetoid n X x₀).trans hrel1 ((cubeSetoid n X x₀).trans hrel_rad
      ((cubeSetoid n X x₀).trans hrel2 ((cubeSetoid n X x₀).trans (hrel3 hfS_R') (h4eq ▸ hrel4)))))
  · rw [if_neg hpos_det, neg_one_smul]
    obtain ⟨p⟩ := hgl.resolve_left hpos_det
    have hγ := GLPath.mul hD p; rw [Matrix.one_mul] at hγ
    obtain ⟨R', hR', hrel3⟩ := hrel_to_std (refl0Mat n) hγ
    have hrefl_abs : ∀ (y : Fin n → ℝ) (i : Fin n), |(refl0Mat n).mulVec y i| = |y i| := fun y i => by
      rw [refl0Mat, Matrix.mulVec_diagonal]; split_ifs <;> simp
    have hfS_R' : ∀ y, (∃ i : Fin n, R' ≤ |y i|) → fS ((refl0Mat n).mulVec y) = x₀ :=
      fun y ⟨i, hi⟩ => hfSb _ ⟨i, by rw [hrefl_abs]; exact le_trans (le_trans (le_max_right _ _) hR') hi⟩
    have hstep4 := gaugeS_loop_eq_simpCube (by omega) g hg R' (le_trans (le_max_right _ _) hR') hfSc
      (fun y ⟨i, hi⟩ => hfSb y ⟨i, le_trans (le_trans (le_max_right _ _) hR') hi⟩)
    -- Flipping coordinate `0` on `fS` corresponds to `cubeInvAt ⟨0, _⟩` on the cube!
    let fSloop := ofSupport R' (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR')) ⟨fS, hfSc⟩
      (fun y ⟨i, hi⟩ => hfSb y ⟨i, le_trans (le_trans (le_max_right _ _) hR') hi⟩)
    have hflip_eq : ofSupport R' (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hR'))
        ⟨fun y => fS ((refl0Mat n).mulVec y),
          hfSc.comp (continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j))⟩ hfS_R' =
        cubeInvAt ⟨0, by omega⟩ fSloop := by
      apply Subtype.ext; apply ContinuousMap.ext; intro x
      dsimp only [ofSupport, cubeInvAt, fSloop, updCube, ContinuousMap.coe_mk]
      congr 1; funext i
      change (refl0Mat n).mulVec (cubeToBox n R' x) i =
        cubeToBox n R' (Function.update x ⟨0, by omega⟩ (unitInterval.symm (x ⟨0, by omega⟩))) i
      dsimp only [refl0Mat, cubeToBox]
      rw [Matrix.mulVec_diagonal]
      by_cases hi : i.1 = 0
      · have heq : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [if_pos hi, heq, Function.update_self, unitInterval.coe_symm_eq]; dsimp only [cubeToBox]; ring
      · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
        rw [if_neg hi, one_mul, Function.update_of_ne hne]; rfl
    have hinv_neg : piMk (cubeInvAt ⟨0, by omega⟩ fSloop) = -piMk fSloop := by
      have hsum : piMk fSloop + piMk (cubeInvAt ⟨0, by omega⟩ fSloop) = 0 := by
        change piMk (cubeMulAt ⟨0, by omega⟩ fSloop (cubeInvAt ⟨0, by omega⟩ fSloop)) = piMk (cubeConst n X x₀)
        exact piMk_eq_iff.mpr (cubeRel_mulAt_inv ⟨0, by omega⟩ fSloop)
      exact eq_neg_of_add_eq_zero_right hsum
    have h0 := piMk_eq_iff.mpr ((cubeSetoid n X x₀).trans hrel1 ((cubeSetoid n X x₀).trans hrel_rad
      ((cubeSetoid n X x₀).trans hrel2 (hrel3 hfS_R'))))
    rw [h0, hflip_eq, hinv_neg, piMk_eq_iff.mpr hstep4]

end GLAndBumpZero

/-! ### Section 4d: `stdFrame`, `bump_sign`, and `simplex_boundary_sum_eq_zero` -/

section SimplicialBoundaryFinal

variable {X : Type} [TopologicalSpace X]

/-- Existence of `stdFrame n` with `pole = -faceCenter n 0` and pairwise distinct coordinate `0`
    of `stereoTo e (faceCenter n j)` for all `j : Fin (n + 2)`. -/
lemma exists_stdFrame (n : ℕ) (hn : 2 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    ∃ e : Frame n,
      pole e = -faceCenter n 0 ∧
      (∀ j : Fin (n + 2), pole e ≠ faceCenter n j) ∧
      (∀ j k : Fin (n + 2), j ≠ k →
        stereoTo e (faceCenter n j) ⟨0, by omega⟩ ≠ stereoTo e (faceCenter n k) ⟨0, by omega⟩) := by
  letI : NeZero n := ⟨by omega⟩
  let p : Fin (n + 2) → ℝ := -faceCenter n 0
  have hp_sum : ∑ k, p k = 0 := by simp [p, Finset.sum_neg_distrib, (faceCenter_mem_SV n 0).1]
  have hp_unit : dotV p p = 1 := by
    rw [dotV_neg_left, dotV_neg_right, neg_neg, (faceCenter_mem_SV n 0).2]
  have hp_ne : ∀ j : Fin (n + 2), p ≠ faceCenter n j := faceCenter_ne_neg_zero n (by omega)
  -- First pick any frame `e₀` with pole `p`.
  obtain ⟨e₀, he0_p⟩ := exists_frame_with_pole p hp_sum hp_unit
  -- For `j ≠ k`, `c j := stereoTo e₀ (faceCenter n j)` are pairwise distinct!
  let c (j : Fin (n + 2)) : Fin n → ℝ := stereoTo e₀ (faceCenter n j)
  have hc_ne : ∀ j k : Fin (n + 2), j ≠ k → c j ≠ c k := by
    intro j k hjk heq
    have hinv : stereoInv e₀ (c j) = stereoInv e₀ (c k) := congrArg (stereoInv e₀) heq
    have hround : ∀ (v : Fin (n + 2) → ℝ), (∑ l, v l = 0) → dotV v v = 1 → v ≠ pole e₀ →
        stereoInv e₀ (stereoTo e₀ v) = v := fun _ hs hu hn => stereoInv_stereoTo_SV e₀ hs hu hn
    have hqeq : faceCenter n j = faceCenter n k := by
      rw [← hround (faceCenter n j) (faceCenter_mem_SV n j).1 (faceCenter_mem_SV n j).2 (he0_p ▸ hp_ne j).symm,
          ← hround (faceCenter n k) (faceCenter_mem_SV n k).1 (faceCenter_mem_SV n k).2 (he0_p ▸ hp_ne k).symm]
      exact hinv
    have hfeq : faceBary n j = faceBary n k := by
      have := congrArg (bdryToSphere n).symm (Subtype.ext hqeq :
        bdryToSphere n ⟨faceBary n j, faceBary_mem_bdry n j⟩ =
        bdryToSphere n ⟨faceBary n k, faceBary_mem_bdry n k⟩)
      exact congrArg Subtype.val ((bdryToSphere n).symm_apply_apply _ ▸ (bdryToSphere n).symm_apply_apply _ ▸ this)
    have := congrFun (congrArg Subtype.val hfeq) j
    simp only [faceBary, ↓reduceIte] at this
    by_cases h : j = k
    · exact hjk h
    · have h1 : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      rw [if_neg h] at this; linarith
  -- Choose `t : ℝ` avoiding the finite union of zero sets of the nonzero polynomials `∑_i (c j - c k) i * t^i`.
  let d (jk : {jk : Fin (n + 2) × Fin (n + 2) // jk.1 ≠ jk.2}) : Fin n → ℝ := c jk.1.1 - c jk.1.2
  let poly (jk : {jk : Fin (n + 2) × Fin (n + 2) // jk.1 ≠ jk.2}) : Polynomial ℝ :=
    ∑ i : Fin n, Polynomial.C (d jk i) * Polynomial.X ^ i.1
  have hpoly_ne : ∀ jk, poly jk ≠ 0 := fun jk h0 => by
    apply hc_ne jk.1.1 jk.1.2 jk.2
    apply sub_eq_zero.mp; funext i
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff i.1) h0
    simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
    have hsum_eq : ∑ a : Fin n, (if i.1 = a.1 then d jk a else 0) = d jk i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha; simp [show i.1 ≠ a.1 from fun h => ha (Fin.ext h.symm)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    exact hsum_eq.symm.trans hcoeff
  classical
  let bad : Finset ℝ := Finset.univ.biUnion fun jk => (poly jk).roots.toFinset
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
    obtain ⟨t, _, ht⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finset bad
    exact ⟨t, ht⟩
  have ht_ne : ∀ j k : Fin (n + 2), j ≠ k → ∑ i : Fin n, (c j i - c k i) * t ^ i.1 ≠ 0 := by
    intro j k hjk heq
    let jk : {jk : Fin (n + 2) × Fin (n + 2) // jk.1 ≠ jk.2} := ⟨(j, k), hjk⟩
    have hroot : (poly jk).IsRoot t := by
      change (poly jk).eval t = 0
      simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact heq
    have hmem : t ∈ bad := Finset.mem_biUnion.mpr
      ⟨jk, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpoly_ne jk)).mpr hroot)⟩
    exact ht hmem
  -- Normalize `u_raw := ∑_i t^i • e₀.1 i.castSucc` and build `e` with `pole e = p` and `e.1 0 = u`!
  let u_raw : Fin (n + 2) → ℝ := ∑ i : Fin n, (t ^ i.1) • e₀.1 i.castSucc
  have hu_raw_ne : u_raw ≠ 0 := by
    intro h0
    have hdot0 : dotV u_raw (e₀.1 ⟨0, by omega⟩) = 0 := by rw [h0]; simp [dotV]
    have hdot1 : dotV u_raw (e₀.1 ⟨0, by omega⟩) = 1 := by
      dsimp only [u_raw]; rw [dotV_sum_left, Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [dotV_smul_left, e₀.2.2]
        simp only [show (⟨0, by omega⟩ : Fin n).castSucc = ⟨0, by omega⟩ from rfl, ↓reduceIte, pow_zero, one_mul]
      · intro i _ hi
        rw [dotV_smul_left, e₀.2.2, if_neg (by intro h; exact hi (Fin.ext (by simpa using congrArg Fin.val h))), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    linarith
  have hnr_pos : 0 < nrmV u_raw := lt_of_le_of_ne (nrmV_nonneg _) (Ne.symm fun h => hu_raw_ne ((nrmV_eq_zero_iff _).mp h))
  let u : Fin (n + 2) → ℝ := (nrmV u_raw)⁻¹ • u_raw
  have hu_sum : ∑ k, u k = 0 := by
    simp only [u, u_raw, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [← Finset.mul_sum, e₀.2.1 i.castSucc, mul_zero]
  have hu_unit : dotV u u = 1 := by
    rw [dotV_smul_left, dotV_smul_right, ← nrmV_sq]; field_simp
  have hup : dotV u p = 0 := by
    rw [dotV_smul_left, ← he0_p]; dsimp [u_raw]; rw [dotV_sum_left]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [dotV_smul_left]; dsimp [pole]; rw [e₀.2.2, if_neg (Fin.castSucc_ne_last i), mul_zero]
  obtain ⟨e, he_p, he_0⟩ := exists_frame_with_pole_and_first p u hp_sum hp_unit hu_sum hu_unit hup
  refine ⟨e, he_p, fun j => he_p ▸ hp_ne j, fun j k hjk heq => ?_⟩
  apply ht_ne j k hjk
  have hcalc : ∀ l : Fin (n + 2),
      stereoTo e (faceCenter n l) ⟨0, by omega⟩ = (nrmV u_raw)⁻¹ * ∑ i : Fin n, c l i * t ^ i.1 := by
    intro l
    dsimp only [stereoTo, c]
    rw [he_p, ← he0_p, show (⟨0, by omega⟩ : Fin n).castSucc = ⟨0, by omega⟩ from rfl, he_0]
    dsimp only [u, u_raw]
    rw [dotV_smul_right, dotV_sum_right, mul_div_assoc]
    congr 1; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotV_smul_right]; ring
  rw [hcalc j, hcalc k] at heq
  have := mul_left_cancel₀ (inv_ne_zero hnr_pos.ne') heq
  have hsub : ∑ i : Fin n, (c j i - c k i) * t ^ i.1 =
      (∑ i : Fin n, c j i * t ^ i.1) - ∑ i : Fin n, c k i * t ^ i.1 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsub, this, sub_self]

set_option maxHeartbeats 1600000 in
/-- **Main Simplicial Boundary Identity (`n ≥ 2`)**: for any `G : C(Simp (n + 1), X)` vanishing
    on the `(n - 1)`-skeleton, `∑ j, (-1)^j • [G ∘ faceMap n j] = 0` in `PiN n X x₀`. -/
lemma simplex_boundary_sum_eq_zero (n : ℕ) (hn : 2 ≤ n) (x₀ : X)
    (G : C(Simp (n + 1), X))
    (hskel : ∀ t : Simp (n + 1), (∃ i j : Fin (n + 2), i ≠ j ∧ t.1 i = 0 ∧ t.1 j = 0) → G t = x₀) :
    letI : NeZero n := ⟨by omega⟩
    letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ j.1) •
      piMk (⟨⟨fun x => G (faceMap n j ((simpCubeEquiv n).symm x)),
              G.continuous.comp ((faceMap n j).continuous.comp (simpCubeEquiv n).symm.continuous)⟩,
             fun x hx => by
               have hb : (simpCubeEquiv n).symm x ∈ bdrySimp n := by
                 rw [← simpCubeEquiv_mem_bdry n, (simpCubeEquiv n).apply_symm_apply]; exact hx
               rcases hb with ⟨i, hi⟩
               refine hskel _ ⟨j, j.succAbove i, (Fin.succAbove_ne j i).symm,
                 faceMap_apply_same n j _, ?_⟩
               rw [faceMap_apply_succAbove]; exact hi⟩ : CubeLoop n X x₀) = 0 := by
  letI : NeZero n := ⟨by omega⟩
  letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn X x₀
  -- Step 1: Obtain `stdFrame n` with `pole = -faceCenter n 0` and distinct `c_j 0`.
  obtain ⟨e, he_p, he_ne, hc_sep⟩ := exists_stdFrame n hn
  let c (j : Fin (n + 2)) : Fin n → ℝ := stereoTo e (faceCenter n j)
  -- Step 2: Uniform separation parameters `δ > 0` (from `pole e`) and `r > 0` (between `c_j 0`).
  let pairs := Finset.univ.filter (fun jk : Fin (n + 2) × Fin (n + 2) => jk.1 ≠ jk.2)
  have hpairs_ne : pairs.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_ne_one⟩⟩
  let sep0 : ℝ := pairs.inf' hpairs_ne (fun jk => |c jk.1 ⟨0, by omega⟩ - c jk.2 ⟨0, by omega⟩|)
  have hsep0_pos : 0 < sep0 := by
    dsimp only [sep0]
    exact (Finset.lt_inf'_iff hpairs_ne).mpr fun jk hjk =>
      abs_pos.mpr (sub_ne_zero.mpr (hc_sep jk.1 jk.2 (Finset.mem_filter.mp hjk).2))
  let r : ℝ := sep0 / 4
  have hr_pos : 0 < r := by positivity
  have hsep : ∀ j k : Fin (n + 2), j ≠ k → 2 * r ≤ |c j ⟨0, by omega⟩ - c k ⟨0, by omega⟩| := by
    intro j k hjk
    have hle : sep0 ≤ |c j ⟨0, by omega⟩ - c k ⟨0, by omega⟩| :=
      Finset.inf'_le (f := fun jk : Fin (n + 2) × Fin (n + 2) => |c jk.1 ⟨0, by omega⟩ - c jk.2 ⟨0, by omega⟩|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, k), hjk⟩)
    have hr_def : r = sep0 / 4 := rfl
    linarith
  let δ : ℝ := (Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun j : Fin (n + 2) => nrmV (pole e - faceCenter n j))) / 2
  have hδ_pos : 0 < δ := by
    refine div_pos ((Finset.lt_inf'_iff _).mpr fun j _ => ?_) (by norm_num)
    exact lt_of_le_of_ne (nrmV_nonneg _) (Ne.symm fun h => he_ne j (sub_eq_zero.mp ((nrmV_eq_zero_iff _).mp h)))
  let R : ℝ := max (2 / δ) (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j : Fin (n + 2) =>
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin n => |c j i| + r)))
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbd : ∀ j i, |c j i| + r ≤ R := fun j i =>
    le_trans (le_trans (Finset.le_sup' (fun i : Fin n => |c j i| + r) (Finset.mem_univ i))
      (Finset.le_sup' (fun j : Fin (n + 2) => Finset.univ.sup' _ (fun i : Fin n => |c j i| + r)) (Finset.mem_univ j)))
      (le_max_right _ _)
  -- Step 3: For each face `j`, pick `ε_j ∈ (0, 1]` small enough that `Δ_j(ε)` maps inside `Q(c_j, r)`
  -- and inside `B(faceCenter n j, δ)`!
  -- By continuity at `faceBary n j`, taking `ε := min_j ε_j` works simultaneously for all faces.
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (j : Fin (n + 2)) (x : bdrySimp (n + 1)),
        x.1.1 j = 0 →
        (∀ k : Fin (n + 2), k ≠ j → (1 - ε) / ((n + 1 : ℕ) : ℝ) ≤ x.1.1 k) →
        nrmV ((bdryToSphere n x).1 - faceCenter n j) < δ ∧
        supDist (stereoTo e (bdryToSphere n x).1) (c j) < r := by
    have hcont_at : ∀ j : Fin (n + 2), ∃ η : ℝ, 0 < η ∧
        ∀ x : bdrySimp (n + 1),
          (∀ k : Fin (n + 2), |x.1.1 k - (faceBary n j).1 k| < η) →
          nrmV ((bdryToSphere n x).1 - faceCenter n j) < δ ∧
          supDist (stereoTo e (bdryToSphere n x).1) (c j) < r := by
      intro j
      let xj : bdrySimp (n + 1) := ⟨faceBary n j, faceBary_mem_bdry n j⟩
      have hc1 : Continuous (fun x : bdrySimp (n + 1) => nrmV ((bdryToSphere n x).1 - faceCenter n j)) :=
        continuous_nrmV.comp ((continuous_subtype_val.comp (bdryToSphere n).continuous).sub continuous_const)
      have hden_ne : 1 - dotV (bdryToSphere n xj).1 (pole e) ≠ 0 := by
        have hsq := nrmV_sq_sub_of_unit (faceCenter_mem_SV n j).2 (pole_mem_SV e).2
        have hne : nrmV (faceCenter n j - pole e) ≠ 0 := fun h => he_ne j (sub_eq_zero.mp ((nrmV_eq_zero_iff _).mp h)).symm
        have : 0 < nrmV (faceCenter n j - pole e) ^ 2 := by positivity
        dsimp [faceCenter, xj] at *; linarith
      have h1 : ∀ᶠ x in nhds xj, nrmV ((bdryToSphere n x).1 - faceCenter n j) < δ :=
        (isOpen_lt hc1 continuous_const).mem_nhds (by
          show nrmV (faceCenter n j - faceCenter n j) < δ
          rw [sub_self, (nrmV_eq_zero_iff _).mpr rfl]; exact hδ_pos)
      have h2 : ∀ᶠ x in nhds xj, supDist (stereoTo e (bdryToSphere n x).1) (c j) < r := by
        have hdot_c : ∀ u : Fin (n + 2) → ℝ, ContinuousAt (fun x : bdrySimp (n + 1) => dotV (bdryToSphere n x).1 u) xj :=
          fun u => (continuous_dotV.comp ((continuous_subtype_val.comp (bdryToSphere n).continuous).prodMk continuous_const)).continuousAt
        have hall : ∀ i : Fin n, ∀ᶠ x in nhds xj, |stereoTo e (bdryToSphere n x).1 i - c j i| < r := fun i => by
          have hc_i : ContinuousAt (fun x : bdrySimp (n + 1) => |stereoTo e (bdryToSphere n x).1 i - c j i|) xj :=
            (((hdot_c (e.1 i.castSucc)).div ((continuousAt_const (y := (1 : ℝ))).sub (hdot_c (pole e))) hden_ne).sub
              (continuousAt_const (y := c j i))).abs
          exact hc_i.eventually (gt_mem_nhds (by show |c j i - c j i| < r; simp [hr_pos]))
        filter_upwards [Filter.eventually_all.mpr hall] with x hx
        exact (Finset.sup'_lt_iff _).mpr fun i _ => hx i
      have hboth := Metric.eventually_nhds_iff.mp (h1.and h2)
      obtain ⟨η, hη, hprop⟩ := hboth
      refine ⟨η, hη, fun x hx => hprop ?_⟩
      change dist x.1.1 (faceBary n j) < η
      rw [dist_pi_lt_iff hη]; exact hx
    choose η hη_pos hη_prop using hcont_at
    let η0 := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ η
    have hη0_pos : 0 < η0 := (Finset.lt_inf'_iff _).mpr fun j _ => hη_pos j
    let ε := min 1 (η0 / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    refine ⟨ε, hε_pos, hε_le1, fun j x hxj hlow => hη_prop j x fun k => ?_⟩
    have hηj : η0 ≤ η j := Finset.inf'_le _ (Finset.mem_univ j)
    have hε_le_η : ε ≤ η0 / 2 := min_le_right _ _
    by_cases hkj : k = j
    · subst hkj; simp only [faceBary, ↓reduceIte, hxj, sub_self, abs_zero]; linarith
    · have hlo := hlow k hkj
      have hhi : x.1.1 k ≤ 1 - ((n : ℕ) : ℝ) * ((1 - ε) / ((n + 1 : ℕ) : ℝ)) := by
        have hsum := x.1.2.2
        rw [Fin.sum_univ_succAbove _ j, hxj, zero_add] at hsum
        obtain ⟨ik, hik⟩ := Fin.exists_succAbove_eq hkj
        have hrest : ((n : ℕ) : ℝ) * ((1 - ε) / ((n + 1 : ℕ) : ℝ)) ≤
            ∑ a ∈ Finset.univ.erase ik, x.1.1 (j.succAbove a) := by
          calc _ = ∑ _a ∈ Finset.univ.erase ik, ((1 - ε) / ((n + 1 : ℕ) : ℝ)) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ik),
                  Finset.card_fin, nsmul_eq_mul]; simp
            _ ≤ _ := Finset.sum_le_sum fun a _ => hlow (j.succAbove a) (Fin.succAbove_ne j a)
        have hsp : ∑ a : Fin (n + 1), x.1.1 (j.succAbove a) =
            x.1.1 k + ∑ a ∈ Finset.univ.erase ik, x.1.1 (j.succAbove a) := by
          have := Finset.sum_erase_add Finset.univ (fun a : Fin (n + 1) => x.1.1 (j.succAbove a)) (Finset.mem_univ ik)
          rw [hik] at this; linarith
        linarith
      have hbary : (faceBary n j).1 k = 1 / ((n + 1 : ℕ) : ℝ) := by simp [faceBary, hkj]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hab : |x.1.1 k - (faceBary n j).1 k| ≤ ε := by
        rw [hbary, abs_le]
        constructor
        · have : (1 - ε) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = -ε / ((n + 1 : ℕ) : ℝ) := by ring
          have : -ε ≤ -ε / ((n + 1 : ℕ) : ℝ) := by
            rw [le_div_iff₀ hpos]; nlinarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n]
          linarith
        · have : 1 - (n : ℝ) * ((1 - ε) / ((n + 1 : ℕ) : ℝ)) - 1 / ((n + 1 : ℕ) : ℝ) =
              (n : ℝ) * ε / ((n + 1 : ℕ) : ℝ) := by field_simp; push_cast; ring
          have : (n : ℝ) * ε / ((n + 1 : ℕ) : ℝ) ≤ ε := by
            rw [div_le_iff₀ hpos]; nlinarith [show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by push_cast; linarith]
          linarith
      linarith
  obtain ⟨ε, hε_pos, hε_le1, hε_bd⟩ := hε_exists
  -- Step 4: Shrinking homotopy on `bdrySimp (n + 1)` from `G|_{bdry}` (at `s = 0`) to `G_ε` (at `s = 1`),
  -- extended to `Simp (n + 1)` by `retractBox (n + 1)`, and contracted to `pole e`!
  let g (j : Fin (n + 2)) : C(Simp n, X) := G.comp (faceMap n j)
  have hg : ∀ (j : Fin (n + 2)) (t : Simp n), t ∈ bdrySimp n → g j t = x₀ := fun j t ⟨i, hi⟩ =>
    hskel _ ⟨j, j.succAbove i, (Fin.succAbove_ne j i).symm,
      faceMap_apply_same n j t, by rw [faceMap_apply_succAbove, hi]⟩
  have h2δ : ∀ j : Fin (n + 2), 2 * δ ≤ nrmV (pole e - faceCenter n j) := fun j => by
    dsimp only [δ]; linarith [Finset.inf'_le (fun l : Fin (n + 2) => nrmV (pole e - faceCenter n l)) (Finset.mem_univ j)]
  have hR_2δ : 2 / δ ≤ R := le_max_left _ _
  have hδ_le1 : δ ≤ 1 := by
    have hle := h2δ 0
    have hsq : nrmV (pole e - faceCenter n 0) ^ 2 ≤ 4 := by
      rw [nrmV_sq_sub_of_unit (pole_mem_SV e).2 (faceCenter_mem_SV n 0).2]
      have := nrmV_sq_sub_of_unit (pole_mem_SV e).2
        (show dotV (-faceCenter n 0) (-faceCenter n 0) = 1 by rw [dotV_neg_left, dotV_neg_right, neg_neg, (faceCenter_mem_SV n 0).2])
      rw [dotV_neg_right] at this; nlinarith [sq_nonneg (nrmV (pole e - (-faceCenter n 0)))]
    nlinarith [nrmV_nonneg (pole e - faceCenter n 0)]
  -- Shared norm helpers (eliminates repeated triangle-inequality / outside-box proofs).
  have hcs_dot : ∀ (u v : Fin (n + 2) → ℝ), dotV u v ≤ nrmV u * nrmV v := fun u v => by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hd : dotV u v ^ 2 ≤ nrmV u ^ 2 * nrmV v ^ 2 := by
      rw [nrmV_sq, nrmV_sq]; dsimp only [dotV]; simp_rw [← sq]; exact hsq
    have hnn : 0 ≤ nrmV u * nrmV v := mul_nonneg (nrmV_nonneg u) (nrmV_nonneg v)
    nlinarith [sq_nonneg (nrmV u * nrmV v - dotV u v)]
  have htri_nrm : ∀ (u v w : Fin (n + 2) → ℝ), nrmV (u - w) ≤ nrmV (v - u) + nrmV (v - w) := fun u v w => by
    have hsym : nrmV (u - v) = nrmV (v - u) := by
      unfold nrmV; congr 1
      rw [show u - v = -(v - u) by abel, dotV_neg_left, dotV_neg_right, neg_neg]
    have hcs := hcs_dot (u - v) (v - w)
    have hsq : nrmV (u - w) ^ 2 ≤ (nrmV (u - v) + nrmV (v - w)) ^ 2 := by
      rw [show u - w = (u - v) + (v - w) by abel, nrmV_sq, dotV_add_left, dotV_add_right, dotV_add_right,
        dotV_comm (v - w)]
      nlinarith [nrmV_sq (u - v), nrmV_sq (v - w)]
    nlinarith [nrmV_nonneg (u - w), nrmV_nonneg (u - v), nrmV_nonneg (v - w)]
  have hdist_out : ∀ (fr : Frame n) (y : Fin n → ℝ), (∃ i : Fin n, R ≤ |y i|) →
      nrmV (stereoInv fr y - pole fr) ≤ δ := fun fr y ⟨i, hi⟩ => by
    have hsq : nrmV (stereoInv fr y - pole fr) ^ 2 ≤ δ ^ 2 := by
      rw [stereoInv_dist_pole_sq]
      have hR2 : 4 / δ ^ 2 ≤ y i * y i := by
        have h1 : 2 / δ ≤ |y i| := le_trans hR_2δ hi
        have h2 : (2 / δ) ^ 2 ≤ |y i| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [sq_abs, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq] at h2
        simpa only [sq] using h2
      have hy_ge : 4 / δ ^ 2 ≤ 1 + dotV y y := by
        have := Finset.single_le_sum (fun m _ => mul_self_nonneg (y m)) (Finset.mem_univ i)
        dsimp [dotV]; linarith
      rw [div_le_iff₀ (by linarith [dotV_self_nonneg y])]
      calc (4 : ℝ) = δ ^ 2 * (4 / δ ^ 2) := by field_simp
        _ ≤ δ ^ 2 * (1 + dotV y y) := mul_le_mul_of_nonneg_left hy_ge (sq_nonneg δ)
    nlinarith [nrmV_nonneg (stereoInv fr y - pole fr)]
  have hbd_face_e : ∀ (l : Fin (n + 2)) (f : C(Simp n, X)) (hf : ∀ t ∈ bdrySimp n, f t = x₀)
      (y : Fin n → ℝ), (∃ i : Fin n, R ≤ |y i|) →
      faceBump l ε hε_pos hε_le1 f hf ((bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩) = x₀ :=
    fun l f hf y hy =>
      faceBumpSV_eq_base_outside l ε hε_pos hε_le1 δ
        (fun x hx hlo => (hε_bd l x hx hlo).1) f hf _
        (by linarith [h2δ l, htri_nrm (pole e) (stereoInv e y) (faceCenter n l), hdist_out e y hy])
  -- Step 4a: Adjacent-swap sign relation:
  -- `[stereoLoop e (faceBump j.succ ε (g k))] = -[stereoLoop e (faceBump j.castSucc ε (g k))]`!
  have hface_swap : ∀ (j : Fin (n + 1)) (f : C(Simp n, X)) (hf : ∀ t ∈ bdrySimp n, f t = x₀),
      piMk (stereoLoop e R hR_pos
        ⟨fun v => faceBump j.succ ε hε_pos hε_le1 f hf ((bdryToSphere n).symm v),
         (faceBump j.succ ε hε_pos hε_le1 f hf).continuous.comp (bdryToSphere n).symm.continuous⟩
        (hbd_face_e j.succ f hf)) =
      -piMk (stereoLoop e R hR_pos
        ⟨fun v => faceBump j.castSucc ε hε_pos hε_le1 f hf ((bdryToSphere n).symm v),
         (faceBump j.castSucc ε hε_pos hε_le1 f hf).continuous.comp (bdryToSphere n).symm.continuous⟩
        (hbd_face_e j.castSucc f hf)) := by
    intro j f hf
    let bJ (l : Fin (n + 2)) : C(SV n, X) :=
      ⟨fun v => faceBump l ε hε_pos hε_le1 f hf ((bdryToSphere n).symm v),
       (faceBump l ε hε_pos hε_le1 f hf).continuous.comp (bdryToSphere n).symm.continuous⟩
    let T := Equiv.swap j.castSucc j.succ
    let eT := permFrame T e
    let eR := refl0Frame eT
    have hT_fc : permVec T (faceCenter n j.castSucc) = faceCenter n j.succ := by
      dsimp only [faceCenter]
      rw [permVec_bdryToSphere]
      have hb_eq : (⟨⟨permVec T (faceBary n j.castSucc).1,
            ⟨fun _ => (faceBary n j.castSucc).2.1 _,
             by dsimp only [permVec]; rw [Equiv.sum_comp T.symm]; exact (faceBary n j.castSucc).2.2⟩⟩,
            ⟨T j.castSucc, by simp [permVec, faceBary]⟩⟩ : bdrySimp (n + 1)) =
          ⟨faceBary n j.succ, faceBary_mem_bdry n j.succ⟩ := by
        apply Subtype.ext; apply Subtype.ext
        funext k; dsimp only [permVec, faceBary, T]; rw [Equiv.symm_swap]
        by_cases h1 : k = j.succ
        · subst h1; simp [Equiv.swap_apply_right]
        · by_cases h2 : k = j.castSucc
          · subst h2
            rw [Equiv.swap_apply_left]; simp [Fin.ext_iff]
          · rw [Equiv.swap_apply_of_ne_of_ne h2 h1, if_neg h2, if_neg h1]
      exact congrArg Subtype.val (congrArg (bdryToSphere n) hb_eq)
    have hT_dist : 2 * δ ≤ nrmV (pole eR - faceCenter n j.succ) := by
      have hp_eq : pole eR = permVec T (pole e) := by
        dsimp only [eR, eT, pole, refl0Frame, permFrame]
        rw [if_neg (by dsimp [Fin.last]; omega : (Fin.last n).1 ≠ 0)]
      rw [hp_eq, ← hT_fc, show permVec T (pole e) - permVec T (faceCenter n j.castSucc) =
          permVec T (pole e - faceCenter n j.castSucc) from funext fun k => by simp [permVec]]
      rw [show nrmV (permVec T (pole e - faceCenter n j.castSucc)) = nrmV (pole e - faceCenter n j.castSucc) by
        unfold nrmV; rw [dotV_permVec]]
      exact h2δ j.castSucc
    have hor_eR : orient eR = orient e := by
      rw [orient_refl0Frame, orient_permFrame_swap, neg_neg]
    obtain ⟨γ, hγ0, hγ1, hγd⟩ := connect_frames_avoiding eR e (faceCenter n j.succ)
      (faceCenter_mem_SV n j.succ).1 (faceCenter_mem_SV n j.succ).2 (2 * δ) (by linarith) hor_eR
      hT_dist (h2δ j.succ)
    have hrel_γ := stereo_rel_of_frame_path_SV γ δ hδ_pos R hR_2δ (bJ j.succ) fun s v hv =>
      faceBumpSV_eq_base_outside j.succ ε hε_pos hε_le1 δ
        (fun x hx hlo => (hε_bd j.succ x hx hlo).1) f hf v
        (by linarith [hγd s, htri_nrm (pole (γ s)) v.1 (faceCenter n j.succ)])
    have hbd_T : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
        bJ j.succ ⟨stereoInv eT y, stereoInv_mem_SV eT y⟩ = x₀ := fun y hy =>
      faceBumpSV_eq_base_outside j.succ ε hε_pos hε_le1 δ
        (fun x hx hlo => (hε_bd j.succ x hx hlo).1) f hf _
        (by
          have hT_p : pole eT = pole eR := by
            dsimp only [eR, pole, refl0Frame]; rw [if_neg (by dsimp [Fin.last]; omega : (Fin.last n).1 ≠ 0)]
          rw [← hT_p] at hT_dist
          linarith [hT_dist, htri_nrm (pole eT) (stereoInv eT y) (faceCenter n j.succ), hdist_out eT y hy])
    have heq_perm : stereoLoop eT R hR_pos (bJ j.succ) hbd_T =
        stereoLoop e R hR_pos (bJ j.castSucc) (hbd_face_e j.castSucc f hf) := by
      apply Subtype.ext; apply ContinuousMap.ext; intro x
      dsimp only [stereoLoop, ofSupport, bJ, ContinuousMap.coe_mk]
      set y := cubeToBox n R x
      set x0 := (bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩
      have hT_eq : (bdryToSphere n).symm ⟨stereoInv eT y, stereoInv_mem_SV eT y⟩ =
          ⟨⟨permVec T x0.1.1,
            ⟨fun _ => x0.1.2.1 _, by dsimp only [permVec]; rw [Equiv.sum_comp T.symm]; exact x0.1.2.2⟩⟩,
            let ⟨l, hl⟩ := x0.2; ⟨T l, by simp [permVec, hl]⟩⟩ := by
        apply (bdryToSphere n).injective
        rw [(bdryToSphere n).apply_symm_apply]
        apply Subtype.ext
        rw [← permVec_bdryToSphere T x0, congrArg Subtype.val ((bdryToSphere n).apply_symm_apply _)]
        exact stereoInv_permFrame T e y
      rw [hT_eq]
      exact faceBump_perm_swap j ε hε_pos hε_le1 f hf x0
    have hstep1 := piMk_eq_iff.mpr hrel_γ
    have hstep2 := piMk_refl0Frame_SV hn eT R hR_pos (bJ j.succ) hbd_T
    have hbd_γ1 : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
        bJ j.succ ⟨stereoInv (γ 1) y, stereoInv_mem_SV (γ 1) y⟩ = x₀ := fun y hy => by
      have : (⟨stereoInv (γ 1) y, stereoInv_mem_SV (γ 1) y⟩ : SV n) =
          ⟨stereoInv e y, stereoInv_mem_SV e y⟩ := Subtype.ext (by rw [hγ1])
      rw [this]; exact hbd_face_e j.succ f hf y hy
    have hbd_γ0 : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
        bJ j.succ ⟨stereoInv (γ 0) y, stereoInv_mem_SV (γ 0) y⟩ = x₀ := fun y hy => by
      have : (⟨stereoInv (γ 0) y, stereoInv_mem_SV (γ 0) y⟩ : SV n) =
          ⟨stereoInv eR y, stereoInv_mem_SV eR y⟩ := Subtype.ext (by rw [hγ0])
      rw [this]
      exact faceBumpSV_eq_base_outside j.succ ε hε_pos hε_le1 δ
        (fun x hx hlo => (hε_bd j.succ x hx hlo).1) f hf _
        (by linarith [hT_dist, htri_nrm (pole eR) (stereoInv eR y) (faceCenter n j.succ), hdist_out eR y hy])
    have hbd_eR : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
        bJ j.succ ⟨stereoInv eR y, stereoInv_mem_SV eR y⟩ = x₀ := fun y hy =>
      faceBumpSV_eq_base_outside j.succ ε hε_pos hε_le1 δ
        (fun x hx hlo => (hε_bd j.succ x hx hlo).1) f hf _
        (by linarith [hT_dist, htri_nrm (pole eR) (stereoInv eR y) (faceCenter n j.succ), hdist_out eR y hy])
    have h1eq : piMk (stereoLoop e R hR_pos (bJ j.succ) (hbd_face_e j.succ f hf)) =
        piMk (stereoLoop (γ 1) R hR_pos (bJ j.succ) hbd_γ1) := by
      congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x
      dsimp only [stereoLoop, ofSupport, ContinuousMap.coe_mk]; rw [hγ1]
    have h0eq : piMk (stereoLoop (γ 0) R hR_pos (bJ j.succ) hbd_γ0) =
        piMk (stereoLoop eR R hR_pos (bJ j.succ) hbd_eR) := by
      congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro x
      dsimp only [stereoLoop, ofSupport, ContinuousMap.coe_mk]; rw [hγ0]
    rw [h1eq, ← hstep1, h0eq, hstep2, heq_perm]
  -- By induction on `j.1`, every face bump `j` equals `(-1)^j • [stereoLoop e (faceBump 0 ε f)]`!
  have hface_sign : ∀ (j : Fin (n + 2)) (f : C(Simp n, X)) (hf : ∀ t ∈ bdrySimp n, f t = x₀),
      piMk (stereoLoop e R hR_pos
        ⟨fun v => faceBump j ε hε_pos hε_le1 f hf ((bdryToSphere n).symm v),
         (faceBump j ε hε_pos hε_le1 f hf).continuous.comp (bdryToSphere n).symm.continuous⟩
        (hbd_face_e j f hf)) =
      ((-1 : ℤ) ^ j.1) • piMk (stereoLoop e R hR_pos
        ⟨fun v => faceBump 0 ε hε_pos hε_le1 f hf ((bdryToSphere n).symm v),
         (faceBump 0 ε hε_pos hε_le1 f hf).continuous.comp (bdryToSphere n).symm.continuous⟩
        (hbd_face_e 0 f hf)) := by
    intro j f hf
    induction j using Fin.induction with
    | zero => simp
    | succ k ih =>
      exact (hface_swap k f hf).trans (by
        rw [ih, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_comm, mul_smul, neg_one_smul])
  -- Step 4b: Construct the shrinking homotopy `H_bd` on `I × bdrySimp (n + 1)` from `G|_{bdry}` to `G_ε`.
  let dropF (j : Fin (n + 2)) (x : bdrySimp (n + 1)) (hx : x.1.1 j = 0) : Simp n :=
    ⟨fun i => x.1.1 (j.succAbove i),
     ⟨fun _ => x.1.2.1 _, by have hs := x.1.2.2; rw [Fin.sum_univ_succAbove _ j, hx, zero_add] at hs; exact hs⟩⟩
  let H_bd_fn (p : unitInterval × bdrySimp (n + 1)) : X :=
    let j := Classical.choose p.2.2
    let ετ := (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * ε
    have hετ_pos : 0 < ετ := by nlinarith [p.1.2.1, p.1.2.2]
    shrinkFace (g j) (hg j) ετ hετ_pos (dropF j p.2 (Classical.choose_spec p.2.2))
  have hH_bd_face : ∀ (j : Fin (n + 2)) (τ : unitInterval) (x : bdrySimp (n + 1)) (hx : x.1.1 j = 0),
      H_bd_fn (τ, x) = shrinkFace (g j) (hg j) ((1 - (τ : ℝ)) * 1 + (τ : ℝ) * ε)
        (by nlinarith [τ.2.1, τ.2.2]) (dropF j x hx) := by
    intro j τ x hx
    dsimp only [H_bd_fn]
    set j' := Classical.choose x.2
    have hx' : x.1.1 j' = 0 := Classical.choose_spec x.2
    by_cases hjj : j' = j
    · subst hjj; rfl
    · have h1 : ∃ i, (dropF j' x hx').1 i = 0 := by
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hjj)
        exact ⟨i, by dsimp [dropF]; rw [hi, hx]⟩
      have h2 : ∃ i, (dropF j x hx).1 i = 0 := by
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjj
        exact ⟨i, by dsimp [dropF]; rw [hi, hx']⟩
      have hετ_le1 : (1 - (τ : ℝ)) * 1 + (τ : ℝ) * ε ≤ 1 := by nlinarith [τ.2.1, τ.2.2]
      have hz : ∀ (l : Fin (n + 2)) (hl : x.1.1 l = 0), (∃ i, (dropF l x hl).1 i = 0) →
          shrinkFace (g l) (hg l) ((1 - (τ : ℝ)) * 1 + (τ : ℝ) * ε) (by nlinarith [τ.2.1, τ.2.2]) (dropF l x hl) = x₀ := by
        intro l hl ⟨i, hi⟩
        dsimp only [shrinkFace]; split_ifs with hall
        · have hlow_nn : 0 ≤ (1 - ((1 - (τ : ℝ)) * 1 + (τ : ℝ) * ε)) / ((n + 1 : ℕ) : ℝ) :=
            div_nonneg (by linarith) (by positivity)
          have hlow0 : (1 - ((1 - (τ : ℝ)) * 1 + (τ : ℝ) * ε)) / ((n + 1 : ℕ) : ℝ) = 0 :=
            le_antisymm (by linarith [hall i]) hlow_nn
          exact hg l _ ⟨i, by dsimp; rw [hi, hlow0, sub_zero, zero_div]⟩
        · rfl
      rw [hz j' hx' h1, hz j hx h2]
  have hH_bd_cont : Continuous H_bd_fn := by
    let F (j : Fin (n + 2)) : Set (unitInterval × bdrySimp (n + 1)) := {p | p.2.1.1 j = 0}
    have hFc : ∀ j, IsClosed (F j) := fun j =>
      isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) continuous_const
    have hcov : ⋃ j : Fin (n + 2), F j = Set.univ := Set.eq_univ_of_forall fun p =>
      let ⟨j, hj⟩ := p.2.2; Set.mem_iUnion.mpr ⟨j, hj⟩
    have hcontF : ∀ j, ContinuousOn H_bd_fn (F j) := fun j => by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (F j).domRestrict H_bd_fn = fun p : F j =>
          shrinkFace (g j) (hg j) ((1 - (p.1.1 : ℝ)) * 1 + (p.1.1 : ℝ) * ε)
            (lt_of_lt_of_le hε_pos (by nlinarith [p.1.1.2.1, p.1.1.2.2]))
            (dropF j p.1.2 p.2) := by
        funext p; rw [Set.domRestrict_apply]; exact hH_bd_face j p.1.1 p.1.2 p.2
      rw [heq]
      exact (continuous_shrinkFace_family (g j) (hg j) ε hε_pos).comp
        ((Continuous.subtype_mk
            (((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).mul (continuous_const (y := (1 : ℝ)))
              |>.add ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul (continuous_const (y := ε))))
            (fun p => by
              have h0 : 0 ≤ (p.1.1 : ℝ) := p.1.1.2.1
              have h1 : (p.1.1 : ℝ) ≤ 1 := p.1.1.2.2
              exact le_trans (by linarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 1 - ε)])
                (le_of_eq (by ring : (1 - (p.1.1 : ℝ)) * (1 - ε) + ε = (1 - (p.1.1 : ℝ)) * 1 + (p.1.1 : ℝ) * ε)))).prodMk
          (continuous_induced_rng.mpr (continuous_pi fun i =>
            (continuous_apply (j.succAbove i)).comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))))
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    rw [show H_bd_fn ⁻¹' s = ⋃ j : Fin (n + 2), F j ∩ H_bd_fn ⁻¹' s by
      rw [← Set.iUnion_inter, hcov, Set.univ_inter]]
    exact isClosed_iUnion_of_finite fun j => (hcontF j).preimage_isClosed_of_isClosed (hFc j) hs
  -- `H_bd` at `τ = 0` equals `G x.1`; at `τ = 1`, define `Gε : C(SV n, X)`.
  have hH_bd_0 : ∀ x : bdrySimp (n + 1), H_bd_fn (0, x) = G x.1 := fun x => by
    obtain ⟨j, hj⟩ := x.2
    rw [hH_bd_face j 0 x hj]
    dsimp only [shrinkFace, Set.Icc.coe_zero]
    have h1 : (1 - (0 : ℝ)) * 1 + (0 : ℝ) * ε = 1 := by ring
    have hlow : (1 - ((1 - (0 : ℝ)) * 1 + (0 : ℝ) * ε)) / ((n + 1 : ℕ) : ℝ) = 0 := by rw [h1]; simp
    have hcond : ∀ k : Fin (n + 1), (1 - ((1 - (0 : ℝ)) * 1 + (0 : ℝ) * ε)) / ((n + 1 : ℕ) : ℝ) ≤ (dropF j x hj).1 k := by
      intro k; rw [hlow]; exact (dropF j x hj).2.1 k
    rw [dif_pos hcond]
    let t0 : Simp n := ⟨fun k => ((dropF j x hj).1 k - (1 - ((1 - (0 : ℝ)) * 1 + (0 : ℝ) * ε)) / ((n + 1 : ℕ) : ℝ)) /
        ((1 - (0 : ℝ)) * 1 + (0 : ℝ) * ε),
      ⟨fun k => div_nonneg (sub_nonneg.mpr (hcond k)) (by linarith [h1]),
       by rw [← Finset.sum_div, Finset.sum_sub_distrib, (dropF j x hj).2.2,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hlow, h1]; ring⟩⟩
    have ht_eq : t0 = dropF j x hj := by
      apply Subtype.ext; funext k; dsimp only [t0]; rw [hlow, h1]; ring
    change G (faceMap n j t0) = G x.1
    rw [ht_eq]
    change G (faceMap n j (dropF j x hj)) = G x.1
    congr 1; apply Subtype.ext; funext l
    refine Fin.succAboveCases j ?_ ?_ l
    · rw [faceMap_apply_same, hj]
    · intro i; exact faceMap_apply_succAbove n j i _
  let Gε : C(SV n, X) :=
    ⟨fun v => H_bd_fn (1, (bdryToSphere n).symm v),
     hH_bd_cont.comp (continuous_const.prodMk (bdryToSphere n).symm.continuous)⟩
  have hGε_eq_bump : ∀ (j : Fin (n + 2)) (v : SV n),
      ((bdryToSphere n).symm v).1.1 j = 0 →
      Gε v = faceBump j ε hε_pos hε_le1 (g j) (hg j) ((bdryToSphere n).symm v) := fun j v hj => by
    change H_bd_fn (1, (bdryToSphere n).symm v) = _
    rw [hH_bd_face j 1 _ hj]
    dsimp only [faceBump, ContinuousMap.coe_mk, Set.Icc.coe_one]
    rw [dif_pos hj]
    have h1 : (1 - (1 : ℝ)) * 1 + (1 : ℝ) * ε = ε := by ring
    congr 1
  -- Step 4c: Extend `Gε` continuously to `Simp (n + 1)` via `retractBox (n + 1)`!
  let hornFn (p : boxHorn (n + 1)) : X :=
    if h0 : p.1.1 = 0 then G p.1.2
    else H_bd_fn (p.1.1, ⟨p.1.2, p.2.resolve_left h0⟩)
  have hhorn_cont : Continuous hornFn := by
    let A : Set (boxHorn (n + 1)) := {p | p.1.1 = 0}
    let B : Set (boxHorn (n + 1)) := {p | p.1.2 ∈ bdrySimp (n + 1)}
    have hAc : IsClosed A := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    have hBc : IsClosed B := by
      have : B = ⋃ j : Fin (n + 2), {p : boxHorn (n + 1) | p.1.2.1 j = 0} := by ext p; simp [B, bdrySimp]
      rw [this]
      exact isClosed_iUnion_of_finite fun j =>
        isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) continuous_const
    have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun p => p.2
    have hcontA : ContinuousOn hornFn A :=
      (G.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr fun p hp => by
        dsimp only [hornFn]; exact dif_pos hp
    have hcontB : ContinuousOn hornFn B := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : B.domRestrict hornFn = fun p : B => H_bd_fn (p.1.1.1, ⟨p.1.1.2, p.2⟩) := by
        funext p; rw [Set.domRestrict_apply]; dsimp only [hornFn]
        split_ifs with h0
        · rw [h0, hH_bd_0]
        · rfl
      rw [heq]
      exact hH_bd_cont.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          (continuous_induced_rng.mpr (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))))
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    rw [show hornFn ⁻¹' s = (A ∩ hornFn ⁻¹' s) ∪ (B ∩ hornFn ⁻¹' s) by
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]]
    exact (hcontA.preimage_isClosed_of_isClosed hAc hs).union (hcontB.preimage_isClosed_of_isClosed hBc hs)
  let Fext : C(Simp (n + 1), X) :=
    ⟨fun t => hornFn (retractBox (n + 1) (1, t)),
     hhorn_cont.comp ((retractBox (n + 1)).continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hFext_bdry : ∀ v : SV n, Fext ((bdryToSphere n).symm v).1 = Gε v := fun v => by
    change hornFn (retractBox (n + 1) (1, ((bdryToSphere n).symm v).1)) = H_bd_fn (1, (bdryToSphere n).symm v)
    rw [show retractBox (n + 1) (1, ((bdryToSphere n).symm v).1) =
      ⟨(1, ((bdryToSphere n).symm v).1), Or.inr ((bdryToSphere n).symm v).2⟩ from
      Subtype.ext (retractBox_eq_self (n + 1) (Or.inr ((bdryToSphere n).symm v).2))]
    dsimp only [hornFn]; exact dif_neg one_ne_zero
  -- Step 4d: `Gε` vanishes on `B(pole e, δ)` (so outside box `R`!).
  have hGε_cap : ∀ v : SV n, nrmV (v.1 - pole e) ≤ δ → Gε v = x₀ := fun v hv => by
    obtain ⟨j, hj⟩ := ((bdryToSphere n).symm v).2
    rw [hGε_eq_bump j v hj]
    exact faceBumpSV_eq_base_outside j ε hε_pos hε_le1 δ
      (fun x hx hlo => (hε_bd j x hx hlo).1) (g j) (hg j) v
      (by linarith [h2δ j, htri_nrm (pole e) v.1 (faceCenter n j)])
  have hGε_bd : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) →
      Gε ⟨stereoInv e y, stereoInv_mem_SV e y⟩ = x₀ := fun y hy =>
    hGε_cap _ (hdist_out e y hy)
  -- Step 4e: `[stereoLoop e Gε] = 0` via the 1-line `chord / max ‖chord‖ (1 - r_y)` ball homotopy!
  have hGε_zero : piMk (stereoLoop e R hR_pos Gε hGε_bd) = 0 := by
    let ballToSimp (w : Fin (n + 2) → ℝ) : Simp (n + 1) :=
      if h : (∑ k, w k = 0) ∧ 0 < nrmV w ∧ nrmV w ≤ 1 then
        let u : SV n := ⟨(nrmV w)⁻¹ • w,
          ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.1, mul_zero],
           by rw [dotV_smul_left, dotV_smul_right, ← nrmV_sq]; field_simp [h.2.1.ne']⟩⟩
        let x := ((bdryToSphere n).symm u).1
        ⟨fun k => (1 - nrmV w) * baryCoord n k + nrmV w * x.1 k,
         ⟨fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr h.2.2) (by dsimp [baryCoord]; positivity))
            (mul_nonneg h.2.1.le (x.2.1 k)),
          by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.2.2,
               show ∑ _k : Fin (n + 2), baryCoord n _k = 1 by
                 dsimp [baryCoord]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp]
             ring⟩⟩
      else ⟨baryCoord n, ⟨fun _ => by dsimp [baryCoord]; positivity,
        by dsimp [baryCoord]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp⟩⟩
    let Bset : Set (Fin (n + 2) → ℝ) := {w | ∑ k, w k = 0 ∧ nrmV w ≤ 1}
    have hball_cont : Continuous (Bset.domRestrict ballToSimp) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨w, hw_sum, hw_le⟩
      by_cases hw0 : nrmV w = 0
      · refine continuousAt_def.mpr fun U hU => ?_
        have hval0 : ballToSimp w = ⟨baryCoord n, ⟨fun _ => by dsimp [baryCoord]; positivity,
            by dsimp [baryCoord]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp⟩⟩ := by
          dsimp only [ballToSimp]; rw [dif_neg (fun h => h.2.1.ne' hw0)]
        rw [Set.domRestrict_apply, hval0] at hU
        obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hU
        have hmem : {q : Bset | nrmV q.1 < η / 2} ∈ nhds (⟨w, hw_sum, hw_le⟩ : Bset) :=
          (isOpen_lt (continuous_nrmV.comp continuous_subtype_val) continuous_const).mem_nhds
            (by change nrmV w < η / 2; linarith)
        filter_upwards [hmem] with q hq
        apply hball
        change dist (ballToSimp q.1).1 (baryCoord n) < η
        rw [dist_pi_lt_iff hη]; intro k
        dsimp only [ballToSimp]
        split_ifs with hcond
        · let uq : SV n := ⟨(nrmV q.1)⁻¹ • q.1,
            ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hcond.1, mul_zero],
             by rw [dotV_smul_left, dotV_smul_right, ← nrmV_sq]; field_simp [hcond.2.1.ne']⟩⟩
          change dist ((1 - nrmV q.1) * baryCoord n k + nrmV q.1 * ((bdryToSphere n).symm uq).1.1 k) (baryCoord n k) < η
          rw [Real.dist_eq]
          have hx0 : 0 ≤ ((bdryToSphere n).symm uq).1.1 k := ((bdryToSphere n).symm uq).1.2.1 k
          have hx1 : ((bdryToSphere n).symm uq).1.1 k ≤ 1 :=
            le_trans (Finset.single_le_sum (fun m _ => ((bdryToSphere n).symm uq).1.2.1 m) (Finset.mem_univ k))
              ((bdryToSphere n).symm uq).1.2.2.le
          have hb0 : 0 ≤ baryCoord n k := by dsimp [baryCoord]; positivity
          have hb1 : baryCoord n k ≤ 1 := by
            dsimp [baryCoord]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos (n + 1)
          have hdiff : |(1 - nrmV q.1) * baryCoord n k + nrmV q.1 * ((bdryToSphere n).symm uq).1.1 k - baryCoord n k| =
              nrmV q.1 * |((bdryToSphere n).symm uq).1.1 k - baryCoord n k| := by
            rw [show (1 - nrmV q.1) * baryCoord n k + nrmV q.1 * ((bdryToSphere n).symm uq).1.1 k - baryCoord n k =
              nrmV q.1 * (((bdryToSphere n).symm uq).1.1 k - baryCoord n k) by ring, abs_mul, abs_of_pos hcond.2.1]
          rw [hdiff]
          have hbd1 : |((bdryToSphere n).symm uq).1.1 k - baryCoord n k| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          nlinarith [hcond.2.1, hq]
        · change dist (baryCoord n k) (baryCoord n k) < η; rw [dist_self]; exact hη
      · have hwpos : 0 < nrmV w := lt_of_le_of_ne (nrmV_nonneg w) (Ne.symm hw0)
        have hopen : {q : Bset | 0 < nrmV q.1} ∈ nhds (⟨w, hw_sum, hw_le⟩ : Bset) :=
          (isOpen_lt continuous_const (continuous_nrmV.comp continuous_subtype_val)).mem_nhds hwpos
        have hu_c : ContinuousAt (fun q : Bset => ((nrmV q.1)⁻¹ • q.1 : Fin (n + 2) → ℝ)) ⟨w, hw_sum, hw_le⟩ :=
          (((continuous_nrmV.comp continuous_subtype_val).continuousAt (x := (⟨w, hw_sum, hw_le⟩ : Bset))).inv₀ hw0).smul
            continuous_subtype_val.continuousAt
        have hunit_fn : ∀ q : Bset, 0 < nrmV q.1 →
            (∑ k, ((nrmV q.1)⁻¹ • q.1) k = 0) ∧ dotV ((nrmV q.1)⁻¹ • q.1) ((nrmV q.1)⁻¹ • q.1) = 1 :=
          fun q hqp => ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, q.2.1, mul_zero],
            by rw [dotV_smul_left, dotV_smul_right, ← nrmV_sq]; field_simp [hqp.ne']⟩
        let uOf (q : Bset) : SV n :=
          if hq : 0 < nrmV q.1 then ⟨(nrmV q.1)⁻¹ • q.1, hunit_fn q hq⟩
          else ⟨pole e, pole_mem_SV e⟩
        have huOf_c : ContinuousAt uOf ⟨w, hw_sum, hw_le⟩ :=
          Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hu_c.congr (by
            filter_upwards [hopen] with q hq
            have hqp : 0 < nrmV q.1 := hq
            change (nrmV q.1)⁻¹ • q.1 = (uOf q).1
            dsimp only [uOf]; rw [dif_pos hqp]))
        have hrhs_c : ContinuousAt (fun q : Bset =>
            (⟨fun k => (1 - nrmV q.1) * baryCoord n k + nrmV q.1 * ((bdryToSphere n).symm (uOf q)).1.1 k,
              ⟨fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr q.2.2) (by dsimp [baryCoord]; positivity))
                 (mul_nonneg (nrmV_nonneg q.1) (((bdryToSphere n).symm (uOf q)).1.2.1 k)),
               by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                    ((bdryToSphere n).symm (uOf q)).1.2.2,
                    show ∑ _k : Fin (n + 2), baryCoord n _k = 1 by
                      dsimp [baryCoord]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp]
                  ring⟩⟩ : Simp (n + 1))) ⟨w, hw_sum, hw_le⟩ :=
          Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_pi.mpr fun k =>
            (((continuousAt_const (y := (1 : ℝ))).sub (continuous_nrmV.comp continuous_subtype_val).continuousAt).mul
                (continuousAt_const (y := baryCoord n k))).add
              ((continuous_nrmV.comp continuous_subtype_val).continuousAt.mul
                (((continuous_apply k).comp (continuous_subtype_val.comp (continuous_subtype_val.comp (bdryToSphere n).symm.continuous))).continuousAt.comp huOf_c)))
        refine hrhs_c.congr ?_
        filter_upwards [hopen] with q hq
        have hqp : 0 < nrmV q.1 := hq
        have hcond : (∑ k, q.1 k = 0) ∧ 0 < nrmV q.1 ∧ nrmV q.1 ≤ 1 := ⟨q.2.1, hqp, q.2.2⟩
        apply Subtype.ext; funext k
        rw [Set.domRestrict_apply]; dsimp only [ballToSimp]
        rw [dif_pos hcond]
        dsimp only [uOf]; rw [dif_pos hqp]
    -- The magic 1-line homotopy `chord / max ‖chord‖ (1 - r_y)`!
    let rBox (x : Cube n) : ℝ :=
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i : Fin n => |2 * (x i : ℝ) - 1|
    have hrBox_le1 : ∀ x : Cube n, rBox x ≤ 1 := fun x =>
      Finset.sup'_le _ _ fun i _ => by rw [abs_le]; constructor <;> linarith [(x i).2.1, (x i).2.2]
    have hrBox_nn : ∀ x : Cube n, 0 ≤ rBox x := fun x =>
      le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin n => |2 * (x i : ℝ) - 1|) (Finset.mem_univ ⟨0, by omega⟩))
    have hrBox_c : Continuous rBox :=
      Continuous.finset_sup'_apply ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ =>
        ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const).abs
    let chord (p : unitInterval × Cube n) : Fin (n + 2) → ℝ :=
      (1 - (p.1 : ℝ)) • stereoInv e (cubeToBox n R p.2) + (p.1 : ℝ) • pole e
    have hchord_c : Continuous chord :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_stereoInv.comp (continuous_const.prodMk ((continuous_cubeToBox n R).comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    have hchord_sum : ∀ p : unitInterval × Cube n, ∑ k, chord p k = 0 := fun p => by
      simp only [chord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        (stereoInv_mem_SV e _).1, (pole_mem_SV e).1, mul_zero, add_zero]
    have hchord_le1 : ∀ p : unitInterval × Cube n, nrmV (chord p) ≤ 1 := fun p => by
      have hsq : nrmV (chord p) ^ 2 ≤ 1 := by
        have hdot_le : dotV (stereoInv e (cubeToBox n R p.2)) (pole e) ≤ 1 := by
          have := nrmV_sq_sub_of_unit (stereoInv_mem_SV e (cubeToBox n R p.2)).2 (pole_mem_SV e).2
          nlinarith [sq_nonneg (nrmV (stereoInv e (cubeToBox n R p.2) - pole e))]
        have h1 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have h2 : (p.1 : ℝ) ≤ 1 := p.1.2.2
        have hterm : 2 * (1 - (p.1 : ℝ)) * (p.1 : ℝ) * dotV (stereoInv e (cubeToBox n R p.2)) (pole e) ≤
            2 * (1 - (p.1 : ℝ)) * (p.1 : ℝ) := by
          have hnn : 0 ≤ 2 * (1 - (p.1 : ℝ)) * (p.1 : ℝ) :=
            mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h2)) h1
          exact le_trans (mul_le_mul_of_nonneg_left hdot_le hnn) (le_of_eq (mul_one _))
        have hcomb : nrmV (chord p) ^ 2 = (1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2 +
            2 * (1 - (p.1 : ℝ)) * (p.1 : ℝ) * dotV (stereoInv e (cubeToBox n R p.2)) (pole e) := by
          rw [nrmV_sq]; dsimp only [chord]
          simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
            (stereoInv_mem_SV e _).2, (pole_mem_SV e).2, dotV_comm (pole e)]
          ring
        have hsum1 : (1 - (p.1 : ℝ)) ^ 2 + (p.1 : ℝ) ^ 2 + 2 * (1 - (p.1 : ℝ)) * (p.1 : ℝ) = 1 := by ring
        linarith
      nlinarith [nrmV_nonneg (chord p)]
    let denom (p : unitInterval × Cube n) : ℝ := max (nrmV (chord p)) (1 - rBox p.2)
    have hdenom_pos : ∀ p : unitInterval × Cube n, 0 < denom p := fun p => by
      by_cases h1 : rBox p.2 < 1
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · have hreq : rBox p.2 = 1 := le_antisymm (hrBox_le1 p.2) (not_lt.mp h1)
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i : Fin n => |2 * (p.2 i : ℝ) - 1|)
        have hRi : R ≤ |cubeToBox n R p.2 i| := by
          dsimp only [cubeToBox]; rw [abs_mul, abs_of_pos hR_pos, show |2 * (p.2 i : ℝ) - 1| = 1 from hi.symm.trans hreq, mul_one]
        have hdist : nrmV (stereoInv e (cubeToBox n R p.2) - pole e) ≤ δ :=
          hdist_out e (cubeToBox n R p.2) ⟨i, hRi⟩
        have hdot_ge : 1 - δ ^ 2 / 2 ≤ dotV (stereoInv e (cubeToBox n R p.2)) (pole e) := by
          have := nrmV_sq_sub_of_unit (stereoInv_mem_SV e (cubeToBox n R p.2)).2 (pole_mem_SV e).2
          nlinarith [nrmV_nonneg (stereoInv e (cubeToBox n R p.2) - pole e)]
        have hdp : 1 - δ ^ 2 / 2 ≤ dotV (chord p) (pole e) := by
          dsimp only [chord]; rw [dotV_add_left, dotV_smul_left, dotV_smul_left, (pole_mem_SV e).2, mul_one]
          nlinarith [p.1.2.1, p.1.2.2]
        have hcs := hcs_dot (chord p) (pole e)
        have hnp : nrmV (pole e) = 1 := by unfold nrmV; rw [(pole_mem_SV e).2, Real.sqrt_one]
        rw [hnp, mul_one] at hcs
        have hpos : 0 < nrmV (chord p) := by nlinarith [hδ_le1]
        exact lt_of_lt_of_le hpos (le_max_left _ _)
    let wMap (p : unitInterval × Cube n) : Bset :=
      ⟨(denom p)⁻¹ • chord p,
       ⟨by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hchord_sum p, mul_zero],
        by have hsq : nrmV ((denom p)⁻¹ • chord p) = (denom p)⁻¹ * nrmV (chord p) := by
             unfold nrmV; rw [dotV_smul_left, dotV_smul_right, ← mul_assoc, ← sq,
               Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (hdenom_pos p).le)]
           rw [hsq, inv_mul_le_iff₀ (hdenom_pos p), mul_one]; exact le_max_left _ _⟩⟩
    have hwMap_c : Continuous wMap :=
      continuous_induced_rng.mpr
        ((((continuous_nrmV.comp hchord_c).max (continuous_const.sub (hrBox_c.comp continuous_snd))).inv₀
          (fun p => (hdenom_pos p).ne')).smul hchord_c)
    exact piMk_eq_iff.mpr
      ⟨⟨fun p => Fext (Bset.domRestrict ballToSimp (wMap p)),
        Fext.continuous.comp (hball_cont.comp hwMap_c)⟩,
       fun x => by
         have h0 : chord (0, x) = stereoInv e (cubeToBox n R x) := by simp [chord]
         have hn0 : nrmV (chord (0, x)) = 1 := by
           rw [h0]; unfold nrmV; rw [(stereoInv_mem_SV e _).2, Real.sqrt_one]
         have hd0 : denom (0, x) = 1 := by
           dsimp only [denom]; rw [hn0]; exact max_eq_left (by linarith [hrBox_nn x])
         have hw0 : (wMap (0, x)).1 = stereoInv e (cubeToBox n R x) := by
           dsimp only [wMap]; rw [hd0, inv_one, one_smul, h0]
         have hbs : ballToSimp (wMap (0, x)).1 = ((bdryToSphere n).symm ⟨stereoInv e (cubeToBox n R x), stereoInv_mem_SV e _⟩).1 := by
           dsimp only [ballToSimp]; rw [hw0]
           have hcond : (∑ k, stereoInv e (cubeToBox n R x) k = 0) ∧
               0 < nrmV (stereoInv e (cubeToBox n R x)) ∧ nrmV (stereoInv e (cubeToBox n R x)) ≤ 1 := by
             have h1s : nrmV (stereoInv e (cubeToBox n R x)) = 1 := by
               unfold nrmV; rw [(stereoInv_mem_SV e _).2, Real.sqrt_one]
             exact ⟨(stereoInv_mem_SV e _).1, h1s ▸ zero_lt_one, h1s ▸ le_rfl⟩
           rw [dif_pos hcond]; apply Subtype.ext; funext k
           have h1 : nrmV (stereoInv e (cubeToBox n R x)) = 1 := by
             unfold nrmV; rw [(stereoInv_mem_SV e _).2, Real.sqrt_one]
           simp only [h1, sub_self, zero_mul, zero_add, one_mul, inv_one, one_smul]
         change Fext (ballToSimp (wMap (0, x)).1) = _
         rw [hbs, hFext_bdry]; rfl,
       fun x => by
         have h1 : chord (1, x) = pole e := by simp [chord]
         have hn1 : nrmV (chord (1, x)) = 1 := by
           rw [h1]; unfold nrmV; rw [(pole_mem_SV e).2, Real.sqrt_one]
         have hd1 : denom (1, x) = 1 := by
           dsimp only [denom]; rw [hn1]; exact max_eq_left (by linarith [hrBox_nn x])
         have hw1 : (wMap (1, x)).1 = pole e := by
           dsimp only [wMap]; rw [hd1, inv_one, one_smul, h1]
         have hbs : ballToSimp (wMap (1, x)).1 = ((bdryToSphere n).symm ⟨pole e, pole_mem_SV e⟩).1 := by
           dsimp only [ballToSimp]; rw [hw1]
           have hcond : (∑ k, pole e k = 0) ∧ 0 < nrmV (pole e) ∧ nrmV (pole e) ≤ 1 := by
             have h1p : nrmV (pole e) = 1 := by unfold nrmV; rw [(pole_mem_SV e).2, Real.sqrt_one]
             exact ⟨(pole_mem_SV e).1, h1p ▸ zero_lt_one, h1p ▸ le_rfl⟩
           rw [dif_pos hcond]; apply Subtype.ext; funext k
           have h1p : nrmV (pole e) = 1 := by unfold nrmV; rw [(pole_mem_SV e).2, Real.sqrt_one]
           simp only [h1p, sub_self, zero_mul, zero_add, one_mul, inv_one, one_smul]
         change Fext (ballToSimp (wMap (1, x)).1) = x₀
         rw [hbs, hFext_bdry]
         exact hGε_cap ⟨pole e, pole_mem_SV e⟩ (by rw [sub_self, (nrmV_eq_zero_iff _).mpr rfl]; exact hδ_pos.le),
       fun τ x hx => by
         have hreq : rBox x = 1 := le_antisymm (hrBox_le1 x) (by
           rcases hx with ⟨i, hi | hi⟩
           · exact le_trans (by rw [hi, Set.Icc.coe_zero]; norm_num)
               (Finset.le_sup' (fun j : Fin n => |2 * (x j : ℝ) - 1|) (Finset.mem_univ i))
           · exact le_trans (by rw [hi, Set.Icc.coe_one]; norm_num)
               (Finset.le_sup' (fun j : Fin n => |2 * (x j : ℝ) - 1|) (Finset.mem_univ i)))
         have hRi : ∃ i : Fin n, R ≤ |cubeToBox n R x i| := by
           rcases hx with ⟨i, hi | hi⟩
           · exact ⟨i, by dsimp [cubeToBox]; rw [hi, Set.Icc.coe_zero]; simp [abs_of_pos hR_pos]⟩
           · exact ⟨i, by dsimp [cubeToBox]; rw [hi, Set.Icc.coe_one]; norm_num; exact (abs_of_pos hR_pos).symm.le⟩
         obtain ⟨i, hi⟩ := hRi
         have hdist : nrmV (stereoInv e (cubeToBox n R x) - pole e) ≤ δ :=
           hdist_out e (cubeToBox n R x) ⟨i, hi⟩
         have hd_eq : denom (τ, x) = nrmV (chord (τ, x)) := by
           dsimp only [denom]; rw [hreq, sub_self]; exact max_eq_left (nrmV_nonneg _)
         have hnp : nrmV (chord (τ, x)) > 0 := by
           have := hdenom_pos (τ, x); rwa [hd_eq] at this
         have hwn1 : nrmV (wMap (τ, x)).1 = 1 := by
           dsimp only [wMap]; rw [hd_eq]
           have hsq1 : nrmV ((nrmV (chord (τ, x)))⁻¹ • chord (τ, x)) ^ 2 = 1 := by
             rw [nrmV_sq, dotV_smul_left, dotV_smul_right, ← mul_assoc, ← nrmV_sq]; field_simp [hnp.ne']
           nlinarith [nrmV_nonneg ((nrmV (chord (τ, x)))⁻¹ • chord (τ, x))]
         have hcap : nrmV ((wMap (τ, x)).1 - pole e) ≤ δ := by
           have hdot_v : 1 - δ ^ 2 / 2 ≤ dotV (stereoInv e (cubeToBox n R x)) (pole e) := by
             have := nrmV_sq_sub_of_unit (stereoInv_mem_SV e (cubeToBox n R x)).2 (pole_mem_SV e).2
             nlinarith [nrmV_nonneg (stereoInv e (cubeToBox n R x) - pole e)]
           have hdot_c : 1 - δ ^ 2 / 2 ≤ dotV (chord (τ, x)) (pole e) := by
             dsimp only [chord]; rw [dotV_add_left, dotV_smul_left, dotV_smul_left, (pole_mem_SV e).2, mul_one]
             have ht0 : 0 ≤ (τ : ℝ) := τ.2.1
             have ht1 : (τ : ℝ) ≤ 1 := τ.2.2
             have h1 := mul_le_mul_of_nonneg_left hdot_v (sub_nonneg.mpr ht1)
             have h2 : (τ : ℝ) * (1 - δ ^ 2 / 2) ≤ (τ : ℝ) * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg δ]) ht0
             linarith
           have hdot_w : 1 - δ ^ 2 / 2 ≤ dotV (wMap (τ, x)).1 (pole e) := by
             dsimp only [wMap]; rw [hd_eq, dotV_smul_left]
             have hinv_ge1 : 1 ≤ (nrmV (chord (τ, x)))⁻¹ := one_le_inv₀ hnp |>.mpr (hchord_le1 (τ, x))
             have hnn : 0 ≤ 1 - δ ^ 2 / 2 := by nlinarith [hδ_le1]
             exact le_trans (by linarith : 1 - δ ^ 2 / 2 ≤ 1 * (1 - δ ^ 2 / 2))
               (mul_le_mul hinv_ge1 hdot_c hnn (by linarith))
           have hsq_w : nrmV ((wMap (τ, x)).1 - pole e) ^ 2 ≤ δ ^ 2 := by
             have hu_w : dotV (wMap (τ, x)).1 (wMap (τ, x)).1 = 1 := by
               have := congrArg (· ^ 2) hwn1; rwa [nrmV_sq, one_pow] at this
             rw [nrmV_sq_sub_of_unit hu_w (pole_mem_SV e).2]; linarith
           nlinarith [nrmV_nonneg ((wMap (τ, x)).1 - pole e)]
         have hbs : ballToSimp (wMap (τ, x)).1 = ((bdryToSphere n).symm ⟨(wMap (τ, x)).1,
             ⟨(wMap (τ, x)).2.1, by have := congrArg (· ^ 2) hwn1; rwa [nrmV_sq, one_pow] at this⟩⟩).1 := by
           dsimp only [ballToSimp]
           rw [dif_pos ⟨(wMap (τ, x)).2.1, by linarith, hwn1.le⟩]
           apply Subtype.ext; funext k; simp only [hwn1, sub_self, zero_mul, zero_add, one_mul, inv_one, one_smul]
         change Fext (ballToSimp (wMap (τ, x)).1) = x₀
         rw [hbs, hFext_bdry]
         exact hGε_cap _ hcap⟩
  -- Step 4f: Decompose `[stereoLoop e Gε] = ∑ j, [stereoLoop e (faceBump j ε (g j) (hg j))]` via `disjoint_cubes_sum`!
  let bJ_g (j : Fin (n + 2)) : C(SV n, X) :=
    ⟨fun v => faceBump j ε hε_pos hε_le1 (g j) (hg j) ((bdryToSphere n).symm v),
     (faceBump j ε hε_pos hε_le1 (g j) (hg j)).continuous.comp (bdryToSphere n).symm.continuous⟩
  have hbd_g : ∀ (j : Fin (n + 2)) (y : Fin n → ℝ), (∃ i : Fin n, R ≤ |y i|) →
      bJ_g j ⟨stereoInv e y, stereoInv_mem_SV e y⟩ = x₀ := fun j => hbd_face_e j (g j) (hg j)
  have hbump_out_Q : ∀ (j : Fin (n + 2)) (y : Fin n → ℝ), r ≤ supDist y (c j) →
      bJ_g j ⟨stereoInv e y, stereoInv_mem_SV e y⟩ = x₀ := fun j y hy => by
    set x := (bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩
    change (if hx : x.1.1 j = 0 then shrinkFace (g j) (hg j) ε hε_pos _ else x₀) = x₀
    split_ifs with hx
    · dsimp only [shrinkFace]; split_ifs with hall
      · have hlt := (hε_bd j x hx fun k hkj => by
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hkj; rw [← hi]; exact hall i).2
        have hvx : (bdryToSphere n x).1 = stereoInv e y := congrArg Subtype.val ((bdryToSphere n).apply_symm_apply _)
        rw [hvx, stereoTo_stereoInv] at hlt; linarith
      · rfl
    · rfl
  let subLoop (j : Fin (n + 2)) : CubeLoop n X x₀ :=
    ⟨⟨fun x => bJ_g j ⟨stereoInv e (fun i => c j i + r * (2 * (x i : ℝ) - 1)), stereoInv_mem_SV e _⟩,
      (bJ_g j).continuous.comp (Continuous.subtype_mk
        (continuous_stereoInv.comp (continuous_const.prodMk
          (continuous_pi fun i => continuous_const.add
            (continuous_const.mul ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const))))) _)⟩,
     fun x hx => hbump_out_Q j _ (by
       rcases hx with ⟨i, hi | hi⟩
       · refine le_trans ?_ (Finset.le_sup' (fun k => |(c j k + r * (2 * (x k : ℝ) - 1)) - c j k|) (Finset.mem_univ i))
         rw [hi, Set.Icc.coe_zero]; norm_num; rw [abs_of_pos hr_pos]
       · refine le_trans ?_ (Finset.le_sup' (fun k => |(c j k + r * (2 * (x k : ℝ) - 1)) - c j k|) (Finset.mem_univ i))
         rw [hi, Set.Icc.coe_one]; norm_num; rw [abs_of_pos hr_pos])⟩
  have hsub_eq_stereo : ∀ j : Fin (n + 2),
      piMk (subLoop j) = piMk (stereoLoop e R hR_pos (bJ_g j) (hbd_g j)) := fun j =>
    piMk_eq_iff.mpr
      ⟨⟨fun p => bJ_g j ⟨stereoInv e (fun i => (1 - (p.1 : ℝ)) * (c j i + r * (2 * (p.2 i : ℝ) - 1)) +
            (p.1 : ℝ) * cubeToBox n R p.2 i), stereoInv_mem_SV e _⟩,
        (bJ_g j).continuous.comp (Continuous.subtype_mk
          (continuous_stereoInv.comp (continuous_const.prodMk (continuous_pi fun i =>
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_const.add (continuous_const.mul
                ((continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub continuous_const)))).add
            ((continuous_subtype_val.comp continuous_fst).mul
              ((continuous_apply i).comp ((continuous_cubeToBox n R).comp continuous_snd)))))) _)⟩,
       fun x => by
         change bJ_g j ⟨stereoInv e _, _⟩ = bJ_g j ⟨stereoInv e _, _⟩
         congr 1; apply Subtype.ext; dsimp only; congr 1; funext i; simp,
       fun x => by
         change bJ_g j ⟨stereoInv e _, _⟩ = bJ_g j ⟨stereoInv e _, _⟩
         congr 1; apply Subtype.ext; dsimp only; congr 1; funext i; simp,
       fun τ x hx => hbump_out_Q j _ (by
         have hbi := hbd j
         rcases hx with ⟨i, hi | hi⟩
         · refine le_trans ?_ (Finset.le_sup' (fun k => |((1 - (τ : ℝ)) * (c j k + r * (2 * (x k : ℝ) - 1)) +
             (τ : ℝ) * cubeToBox n R x k) - c j k|) (Finset.mem_univ i))
           have hx0 : (x i : ℝ) = 0 := congrArg Subtype.val hi
           have hbox0 : cubeToBox n R x i = -R := by dsimp [cubeToBox]; rw [hx0]; ring
           have h1 : c j i + r * (2 * (x i : ℝ) - 1) = c j i - r := by rw [hx0]; ring
           have hle : (1 - (τ : ℝ)) * (c j i - r) + (τ : ℝ) * (-R) - c j i ≤ -r := by
             have hci := (abs_le.mp (by linarith [hbi i] : |c j i| ≤ R - r)).1
             nlinarith [τ.2.1, τ.2.2]
           rw [h1, hbox0, abs_of_nonpos (by linarith)]; linarith
         · refine le_trans ?_ (Finset.le_sup' (fun k => |((1 - (τ : ℝ)) * (c j k + r * (2 * (x k : ℝ) - 1)) +
             (τ : ℝ) * cubeToBox n R x k) - c j k|) (Finset.mem_univ i))
           have hx1 : (x i : ℝ) = 1 := congrArg Subtype.val hi
           have hbox1 : cubeToBox n R x i = R := by dsimp [cubeToBox]; rw [hx1]; ring
           have h1 : c j i + r * (2 * (x i : ℝ) - 1) = c j i + r := by rw [hx1]; ring
           have hge : r ≤ (1 - (τ : ℝ)) * (c j i + r) + (τ : ℝ) * R - c j i := by
             have hci := (abs_le.mp (by linarith [hbi i] : |c j i| ≤ R - r)).2
             nlinarith [τ.2.1, τ.2.2]
           rw [h1, hbox1, abs_of_nonneg (by linarith)]; exact hge)⟩
  have hsum_eq : piMk (stereoLoop e R hR_pos Gε hGε_bd) =
      ∑ j : Fin (n + 2), piMk (stereoLoop e R hR_pos (bJ_g j) (hbd_g j)) := by
    have hds := disjoint_cubes_sum hn r hr_pos c subLoop R hR_pos hsep hbd
    have hpw : ∀ y : Fin n → ℝ, placeCubesFun r c subLoop y = Gε ⟨stereoInv e y, stereoInv_mem_SV e y⟩ := fun y => by
      have hplace_eq : ∀ {m : ℕ} (cm : Fin m → Fin n → ℝ) (gm : Fin m → CubeLoop n X x₀),
          (∀ j k : Fin m, j ≠ k → 2 * r ≤ supDist (cm j) (cm k)) →
          (∀ j : Fin m, supDist y (cm j) < r → placeCubesFun r cm gm y =
            (gm j).1 (fun i => clampI ((y i - cm j i + r) / (2 * r)))) := by
        intro m
        induction m with
        | zero => intro _ _ _ j; exact Fin.elim0 j
        | succ m ih =>
          intro cm gm hsep' j hj
          dsimp only [placeCubesFun]
          split_ifs with h0
          · have hj0 : j = 0 := by
              by_contra hne
              have := hsep' 0 j (Ne.symm hne)
              have htri : supDist (cm 0) (cm j) ≤ supDist y (cm 0) + supDist y (cm j) := by
                refine (supDist_le_iff _ _ _).mpr fun i => ?_
                have h1 := Finset.le_sup' (fun k => |y k - cm 0 k|) (Finset.mem_univ i)
                have h2 := Finset.le_sup' (fun k => |y k - cm j k|) (Finset.mem_univ i)
                rw [abs_sub_comm (y i) (cm 0 i)] at h1
                exact le_trans (abs_sub_le _ _ _) (add_le_add h1 h2)
              linarith
            subst hj0; rfl
          · cases j using Fin.cases with
            | zero => exact (h0 hj.le).elim
            | succ j' =>
              exact ih (fun a => cm a.succ) (fun a => gm a.succ)
                (fun a b hab => hsep' a.succ b.succ (Fin.succ_injective _ |>.ne hab)) j' hj
      have hclamp_eq : ∀ (j : Fin (n + 2)), supDist y (c j) ≤ r →
          (fun i => c j i + r * (2 * (clampI ((y i - c j i + r) / (2 * r)) : ℝ) - 1)) = y := fun j hj => by
        funext i
        have hi : |y i - c j i| ≤ r := le_trans (Finset.le_sup' (fun k => |y k - c j k|) (Finset.mem_univ i)) hj
        have ⟨hl, hr'⟩ := abs_le.mp hi
        have hmem0 : 0 ≤ (y i - c j i + r) / (2 * r) := div_nonneg (by linarith) (by positivity)
        have hmem1 : (y i - c j i + r) / (2 * r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hcl : (clampI ((y i - c j i + r) / (2 * r)) : ℝ) = (y i - c j i + r) / (2 * r) := by
          dsimp only [clampI]; rw [min_eq_right hmem1, max_eq_right hmem0]
        rw [hcl]; field_simp [hr_pos.ne']; ring
      have hGε_at : ∀ j : Fin (n + 2), supDist y (c j) < r →
          Gε ⟨stereoInv e y, stereoInv_mem_SV e y⟩ = bJ_g j ⟨stereoInv e y, stereoInv_mem_SV e y⟩ := fun j hj => by
        set x := (bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩
        obtain ⟨l, hl⟩ := x.2
        rw [hGε_eq_bump l _ hl]
        by_cases hlj : l = j
        · subst hlj; rfl
        · have huniq : r ≤ supDist y (c l) := by
            have hsep_jl : 2 * r ≤ |c j ⟨0, by omega⟩ - c l ⟨0, by omega⟩| := hsep j l (Ne.symm hlj)
            have h1 : |y ⟨0, by omega⟩ - c j ⟨0, by omega⟩| ≤ supDist y (c j) :=
              Finset.le_sup' (fun i => |y i - c j i|) (Finset.mem_univ ⟨0, by omega⟩)
            have h2 : |y ⟨0, by omega⟩ - c l ⟨0, by omega⟩| ≤ supDist y (c l) :=
              Finset.le_sup' (fun i => |y i - c l i|) (Finset.mem_univ ⟨0, by omega⟩)
            have htri : |c j ⟨0, by omega⟩ - c l ⟨0, by omega⟩| ≤
                |y ⟨0, by omega⟩ - c j ⟨0, by omega⟩| + |y ⟨0, by omega⟩ - c l ⟨0, by omega⟩| := by
              rw [abs_sub_comm (y ⟨0, by omega⟩) (c j ⟨0, by omega⟩)]; exact abs_sub_le _ _ _
            have hj' : |y ⟨0, by omega⟩ - c j ⟨0, by omega⟩| < r := lt_of_le_of_lt h1 hj
            linarith [hsep_jl, h2, htri, hj']
          change bJ_g l ⟨stereoInv e y, stereoInv_mem_SV e y⟩ = _
          rw [hbump_out_Q l y huniq]
          change x₀ = (if hxj : x.1.1 j = 0 then shrinkFace (g j) (hg j) ε hε_pos _ else x₀)
          split_ifs with hxj
          · dsimp only [shrinkFace]; split_ifs with hall
            · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hlj
              have h0 : x.1.1 (j.succAbove i) = 0 := by rw [hi, hl]
              have hlow_nn : 0 ≤ (1 - ε) / ((n + 1 : ℕ) : ℝ) := div_nonneg (by linarith) (by positivity)
              have hlow0 : (1 - ε) / ((n + 1 : ℕ) : ℝ) = 0 := le_antisymm (by linarith [hall i]) hlow_nn
              exact (hg j _ ⟨i, by dsimp; rw [h0, hlow0, sub_zero, zero_div]⟩).symm
            · rfl
          · rfl
      by_cases h : ∃ j : Fin (n + 2), supDist y (c j) < r
      · obtain ⟨j, hj⟩ := h
        rw [hplace_eq c subLoop (fun a b hab => le_trans (hsep a b hab)
              (Finset.le_sup' (fun i => |c a i - c b i|) (Finset.mem_univ ⟨0, by omega⟩))) j hj]
        dsimp only [subLoop, ContinuousMap.coe_mk]
        rw [hclamp_eq j hj.le, hGε_at j hj]
      · push Not at h
        rw [placeCubesFun_eq_base_of_outside r c subLoop y h]
        symm
        obtain ⟨l, hl⟩ := ((bdryToSphere n).symm ⟨stereoInv e y, stereoInv_mem_SV e y⟩).2
        rw [hGε_eq_bump l _ hl]
        exact hbump_out_Q l y (h l)
    have hsep_sup : ∀ j k : Fin (n + 2), j ≠ k → 2 * r ≤ supDist (c j) (c k) := fun j k h => by
      change 2 * r ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin n => |c j i - c k i|)
      exact le_trans (hsep j k h)
        (Finset.le_sup' (f := fun i : Fin n => |c j i - c k i|) (Finset.mem_univ ⟨0, by omega⟩))
    let placedMap : C(Fin n → ℝ, X) :=
      ⟨placeCubesFun r c subLoop, continuous_placeCubesFun r c subLoop hsep_sup⟩
    have hplaced_bd : ∀ y : Fin n → ℝ, (∃ i : Fin n, R ≤ |y i|) → placedMap y = x₀ :=
      fun _ hy => placeCubes_eq_outside_radius r R c subLoop hbd hy
    have hloop_eq : stereoLoop e R hR_pos Gε hGε_bd = ofSupport R hR_pos placedMap hplaced_bd := by
      apply Subtype.ext; apply ContinuousMap.ext; intro x
      change Gε ⟨stereoInv e (cubeToBox n R x), _⟩ = placeCubesFun r c subLoop (cubeToBox n R x)
      exact (hpw _).symm
    rw [hloop_eq]
    have hds' : piMk (ofSupport R hR_pos placedMap hplaced_bd) = ∑ j : Fin (n + 2), piMk (subLoop j) := hds
    rw [hds']
    exact Finset.sum_congr rfl fun j _ => hsub_eq_stereo j
  -- Step 4g: Pull out the universal sign `s ∈ {1, -1}` from `bumpLoop_zero_eq_pm_simpCube`!
  obtain ⟨s, hs_pm, hs_eq⟩ := bumpLoop_zero_eq_pm_simpCube hn e he_p
  have htotal : s • ∑ j : Fin (n + 2), ((-1 : ℤ) ^ j.1) •
      piMk (⟨⟨fun x => g j ((simpCubeEquiv n).symm x), (g j).continuous.comp (simpCubeEquiv n).symm.continuous⟩,
             fun x hx => hg j _ ((simpCubeEquiv_mem_bdry n _).mp (by rwa [(simpCubeEquiv n).apply_symm_apply]))⟩ :
            CubeLoop n X x₀) = 0 := by
    rw [Finset.smul_sum]
    have hrew : ∀ j : Fin (n + 2),
        s • ((-1 : ℤ) ^ j.1) •
          piMk (⟨⟨fun x => g j ((simpCubeEquiv n).symm x), (g j).continuous.comp (simpCubeEquiv n).symm.continuous⟩,
                 fun x hx => hg j _ ((simpCubeEquiv_mem_bdry n _).mp (by rwa [(simpCubeEquiv n).apply_symm_apply]))⟩ :
                CubeLoop n X x₀) =
        piMk (stereoLoop e R hR_pos (bJ_g j) (hbd_g j)) := fun j => by
      rw [hface_sign j (g j) (hg j),
          hs_eq ε hε_pos hε_le1 R hR_pos (fun y hy f hf => hbd_face_e 0 f hf y hy) (g j) (hg j),
          smul_comm]
    rw [Finset.sum_congr rfl fun j _ => hrew j, ← hsum_eq, hGε_zero]
  rcases hs_pm with rfl | rfl
  · rw [one_smul] at htotal; exact htotal
  · rw [neg_one_smul] at htotal; exact neg_eq_zero.mp htotal

end SimplicialBoundaryFinal

/-! ### Section 5: Unpacking Mathlib's `singularHomologyFunctor` -/

section SingularHomologyUnpack

open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

/-- The `Cofan` identifying `∐_{σ : TopCat.toSSet.obj X _⦋k⦌} ℤ` with `C(Simp k, X) →₀ ℤ`. -/
noncomputable def singularChainIso (X : Type) [TopologicalSpace X] (k : ℕ) :
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)).X k ≅ ModuleCat.of ℤ (C(Simp k, X) →₀ ℤ) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let I : Type := S.obj (Opposite.op ⦋k⦌)
  let eIdx : I ≃ C(Simp k, X) :=
    TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋k⦌)
  let cfn : Cofan (fun _ : I => ModuleCat.of ℤ ℤ) :=
    Cofan.mk (ModuleCat.of ℤ (C(Simp k, X) →₀ ℤ))
      (fun σ => ModuleCat.ofHom (Finsupp.lsingle (eIdx σ)))
  have hcolim : IsColimit cfn :=
    Cofan.IsColimit.mk _
      (fun s => ModuleCat.ofHom (Finsupp.linearCombination ℤ (fun f : C(Simp k, X) =>
        (s.inj (eIdx.symm f)).hom (1 : ℤ))))
      (fun s σ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro a
        change Finsupp.linearCombination ℤ _ (Finsupp.single (eIdx σ) a) = (s.inj σ).hom a
        rw [Finsupp.linearCombination_single, eIdx.symm_apply_apply]
        have hsm := (s.inj σ).hom.map_smul a (1 : ℤ)
        rw [smul_eq_mul, mul_one] at hsm
        exact hsm.symm)
      (fun s m hm => by
        apply ModuleCat.hom_ext
        refine Finsupp.lhom_ext fun f a => ?_
        have h1 := congrArg (fun g => g.hom a) (hm (eIdx.symm f))
        change m.hom (Finsupp.single (eIdx (eIdx.symm f)) a) = (s.inj (eIdx.symm f)).hom a at h1
        rw [eIdx.apply_symm_apply] at h1
        change m.hom (Finsupp.single f a) =
          Finsupp.linearCombination ℤ (fun f => (s.inj (eIdx.symm f)).hom 1) (Finsupp.single f a)
        rw [h1, Finsupp.linearCombination_single]
        have hsm := (s.inj (eIdx.symm f)).hom.map_smul a (1 : ℤ)
        rw [smul_eq_mul, mul_one] at hsm
        exact hsm)
  exact colimit.isoColimitCocone ⟨cfn, hcolim⟩

/-- Equivalence between `∐_{σ : TopCat.toSSet.obj (TopCat.of X) _⦋k⦌} ℤ` and `C(Simp k, X) →₀ ℤ`. -/
noncomputable def singularChainEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)).X k) : Type) ≃ₗ[ℤ] (C(Simp k, X) →₀ ℤ) :=
  LinearEquiv.ofLinearMap (singularChainIso X k).hom.hom (singularChainIso X k).inv.hom
    (by apply LinearMap.ext; intro x; exact congrArg (fun g => g.hom x) (singularChainIso X k).inv_hom_id)
    (by apply LinearMap.ext; intro x; exact congrArg (fun g => g.hom x) (singularChainIso X k).hom_inv_id)

lemma singularChainIso_ι (X : Type) [TopologicalSpace X] (k : ℕ)
    (τ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋k⦌)) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) τ ≫ (singularChainIso X k).hom =
      ModuleCat.ofHom (Finsupp.lsingle (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋k⦌) τ)) := by
  unfold singularChainIso SSet.ιChainComplex
  exact colimit.isoColimitCocone_ι_hom _ (Discrete.mk τ)

/-- The singular boundary map `∂_k : (C(Simp (k+1), X) →₀ ℤ) →ₗ[ℤ] (C(Simp k, X) →₀ ℤ)`. -/
noncomputable def simpBdry (X : Type) [TopologicalSpace X] (k : ℕ) :
    (C(Simp (k + 1), X) →₀ ℤ) →ₗ[ℤ] (C(Simp k, X) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun σ : C(Simp (k + 1), X) =>
    ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • Finsupp.single (σ.comp (faceMap k j)) (1 : ℤ)

lemma simpBdry_single (X : Type) [TopologicalSpace X] (k : ℕ) (σ : C(Simp (k + 1), X)) (a : ℤ) :
    simpBdry X k (Finsupp.single σ a) =
      a • ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • Finsupp.single (σ.comp (faceMap k j)) (1 : ℤ) := by
  simp [simpBdry]

lemma singularChainEquiv_d (X : Type) [TopologicalSpace X] (k : ℕ) (c : C(Simp (k + 1), X) →₀ ℤ) :
    singularChainEquiv X k
      ((((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)).d (k + 1) k).hom) ((singularChainEquiv X (k + 1)).symm c)) =
    simpBdry X k c := by
  let C := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)
  let L : (C(Simp (k + 1), X) →₀ ℤ) →ₗ[ℤ] (C(Simp k, X) →₀ ℤ) :=
    (singularChainEquiv X k).toLinearMap.comp
      ((C.d (k + 1) k).hom.comp (singularChainEquiv X (k + 1)).symm.toLinearMap)
  change L c = simpBdry X k c
  suffices h : L = simpBdry X k by exact congrFun (congrArg DFunLike.coe h) c
  refine Finsupp.lhom_ext fun σ a => ?_
  have h1 : ∀ (x : ℤ), x • L (Finsupp.single σ 1) = L (Finsupp.single σ x) := fun x => by
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← h1 a, simpBdry_single]
  congr 1
  let S := TopCat.toSSet.obj (TopCat.of X)
  let σ' : S.obj (Opposite.op ⦋k + 1⦌) :=
    (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋k + 1⦌)).symm σ
  have hι_eq : ∀ (n : ℕ) (τ : S.obj (Opposite.op ⦋n⦌)),
      (singularChainEquiv X n) ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) τ).hom (1 : ℤ)) =
      Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) τ) (1 : ℤ) := by
    intro n τ
    have := congrArg (fun g => g.hom (1 : ℤ)) (singularChainIso_ι X n τ)
    change (singularChainIso X n).hom.hom ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) τ).hom 1) =
      Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) τ) (1 : ℤ) at this
    exact this
  have hsymm : (singularChainEquiv X (k + 1)).symm (Finsupp.single σ 1) =
      (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ').hom (1 : ℤ) := by
    apply (singularChainEquiv X (k + 1)).injective
    rw [LinearEquiv.apply_symm_apply, hι_eq]
    simp [σ']
  change (singularChainEquiv X k) ((C.d (k + 1) k).hom ((singularChainEquiv X (k + 1)).symm (Finsupp.single σ 1))) = _
  rw [hsymm]
  have hsum_eq : (singularChainEquiv X k) ((C.d (k + 1) k).hom ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ').hom 1)) =
      ∑ j : Fin (k + 2), (singularChainEquiv X k) ((((-1 : ℤ) ^ j.1) •
        (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) (S.δ j σ') : ModuleCat.of ℤ ℤ ⟶ C.X k)).hom 1) := by
    have hcomp : S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ' ≫ (S.chainComplex (ModuleCat.of ℤ ℤ)).d (k + 1) k =
        ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • S.ιChainComplex (R := ModuleCat.of ℤ ℤ) (S.δ j σ') :=
      S.ιChainComplex_d (R := ModuleCat.of ℤ ℤ) σ'
    have happ : (C.d (k + 1) k).hom ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ').hom 1) =
        ∑ j : Fin (k + 2), (((-1 : ℤ) ^ j.1) •
          (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) (S.δ j σ') : ModuleCat.of ℤ ℤ ⟶ C.X k)).hom 1 := by
      have h1 := congrArg (fun g : (ModuleCat.of ℤ ℤ) ⟶ C.X k => g.hom (1 : ℤ)) hcomp
      change (C.d (k + 1) k).hom ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ').hom 1) =
        (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
          (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) (S.δ j σ') : ModuleCat.of ℤ ℤ ⟶ C.X k)).hom 1 at h1
      rw [h1, ModuleCat.hom_sum, LinearMap.sum_apply]
    rw [happ]
    exact map_sum (singularChainEquiv X k) _ _
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (singularChainEquiv X k) ((((-1 : ℤ) ^ j.1) •
    (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) (S.δ j σ') : ModuleCat.of ℤ ℤ ⟶ C.X k)).hom 1) = _
  rw [ModuleCat.hom_zsmul]
  let w : C.X k := (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) (S.δ j σ') : ModuleCat.of ℤ ℤ ⟶ C.X k).hom 1
  have hsm : (singularChainEquiv X k) (((-1 : ℤ) ^ j.1) • w) =
      ((-1 : ℤ) ^ j.1) • (singularChainEquiv X k) w :=
    map_zsmul (singularChainEquiv X k) ((-1 : ℤ) ^ j.1) w
  refine hsm.trans ?_
  rw [hι_eq]
  congr 2
  apply ContinuousMap.ext; intro t
  change σ (SimplexCategory.toTop.{0}.map (SimplexCategory.δ j) (ULift.up t) |>.down) = σ (faceMap k j t)
  congr 1; apply Subtype.ext; funext l
  change (FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ j) t.1) l = (faceMap k j t).1 l
  rw [FunOnFinite.linearMap_apply_apply]
  refine Fin.succAboveCases j ?_ ?_ l
  · rw [faceMap_apply_same]
    refine Finset.sum_eq_zero fun a ha => ?_
    have := (Finset.mem_filter.mp ha).2
    exact (Fin.succAbove_ne j a this).elim
  · intro i
    rw [faceMap_apply_succAbove]
    refine (Finset.sum_eq_single i (fun a ha hne => ?_) (fun h => ?_))
    · have := (Finset.mem_filter.mp ha).2
      exact (hne (Fin.succAbove_right_injective this)).elim
    · exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)).elim

/-- From `IsZero (graphHomology H (n + 1))`, any `f : C(Simp (n + 1), X)` vanishing on `bdrySimp (n + 1)`
    satisfies `f - const x₀ = simpBdry X (n + 1) c` for some `(n + 2)`-chain `c`. -/
lemma exists_bounding_chain {X : Type} [TopologicalSpace X] (x₀ : X) (n : ℕ)
    (hzero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)))
    (f : C(Simp (n + 1), X)) (hf : ∀ t ∈ bdrySimp (n + 1), f t = x₀) :
    ∃ c : C(Simp (n + 2), X) →₀ ℤ,
      simpBdry X (n + 1) c = Finsupp.single f 1 - Finsupp.single (ContinuousMap.const _ x₀) 1 := by
  let C := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)
  have hexact : C.ExactAt (n + 1) := (HomologicalComplex.exactAt_iff_isZero_homology C (n + 1)).mpr hzero
  let z : C(Simp (n + 1), X) →₀ ℤ :=
    Finsupp.single f 1 - Finsupp.single (ContinuousMap.const _ x₀) 1
  have hcycle : simpBdry X n z = 0 := by
    dsimp only [z]
    rw [map_sub, simpBdry_single, simpBdry_single, one_smul, one_smul]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ => ?_)
    have hcomp : f.comp (faceMap n j) = ContinuousMap.const _ x₀ := by
      apply ContinuousMap.ext; intro t; exact hf _ (faceMap_mem_bdrySimp n j t)
    rw [hcomp]; rfl
  have hdz : (C.d (n + 1) n).hom ((singularChainEquiv X (n + 1)).symm z) = 0 := by
    apply (singularChainEquiv X n).injective
    rw [map_zero, singularChainEquiv_d X n z, hcycle]
  have hex' : (C.sc' (n + 2) (n + 1) n).Exact :=
    (HomologicalComplex.exactAt_iff' C (n + 2) (n + 1) n (by simp) (by simp)).mp hexact
  have hex := (ShortComplex.moduleCat_exact_iff (C.sc' (n + 2) (n + 1) n)).mp hex'
  obtain ⟨y, hy⟩ := hex ((singularChainEquiv X (n + 1)).symm z) hdz
  let yC : C.X (n + 2) := y
  refine ⟨singularChainEquiv X (n + 2) yC, ?_⟩
  rw [← singularChainEquiv_d X (n + 1),
      show (singularChainEquiv X (n + 1 + 1)).symm ((singularChainEquiv X (n + 2)) yC) = yC from
        (singularChainEquiv X (n + 2)).symm_apply_apply yC,
      show (C.d (n + 1 + 1) (n + 1)).hom yC = (singularChainEquiv X (n + 1)).symm z from hy,
      LinearEquiv.apply_symm_apply]

end SingularHomologyUnpack

/-! ### Section 6: Finite skeletal homotopy extension, Hurewicz vanishing, and Whitehead contractibility -/

section HurewiczWhitehead

open CategoryTheory Limits AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- Pasting lemma for a finite closed cover of `boxHorn (k + 1)` by `{0} × Simp (k + 1)`
    and `I × F_j` (`j : Fin (k + 2)`), producing a continuous map `boxHorn (k + 1) → X`. -/
lemma glue_boxHorn (k : ℕ) (τ : C(Simp (k + 1), X))
    (g : Fin (k + 2) → C(Box k, X))
    (hg0 : ∀ j t, g j (0, t) = τ (faceMap k j t))
    (hg_compat : ∀ (i j : Fin (k + 2)) (s : unitInterval) (t₁ t₂ : Simp k),
      faceMap k i t₁ = faceMap k j t₂ → g i (s, t₁) = g j (s, t₂)) :
    ∃ h : C(boxHorn (k + 1), X),
      (∀ t (ht : ((0 : unitInterval), t) ∈ boxHorn (k + 1)), h ⟨(0, t), ht⟩ = τ t) ∧
      (∀ j s t (ht : (s, faceMap k j t) ∈ boxHorn (k + 1)), h ⟨(s, faceMap k j t), ht⟩ = g j (s, t)) := by
  let S_bot : Set (boxHorn (k + 1)) := {p | p.1.1 = 0}
  let S_face (j : Fin (k + 2)) : Set (boxHorn (k + 1)) := {p | p.1.2.1 j = 0}
  let dropFace (j : Fin (k + 2)) (p : S_face j) : Box k :=
    (p.1.1.1, ⟨fun i => p.1.1.2.1 (j.succAbove i),
      ⟨fun _ => p.1.1.2.2.1 _,
       by
         have hs := p.1.1.2.2.2
         rw [Fin.sum_univ_succAbove _ j, p.2, zero_add] at hs
         exact hs⟩⟩)
  have hface_eq : ∀ j (p : S_face j), faceMap k j (dropFace j p).2 = p.1.1.2 := fun j p => by
    apply Subtype.ext; funext l
    refine Fin.succAboveCases j ?_ ?_ l
    · rw [faceMap_apply_same, p.2]
    · intro i; exact faceMap_apply_succAbove k j i _
  have hdrop_cont : ∀ j, Continuous (dropFace j) := fun j =>
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      (continuous_induced_rng.mpr (continuous_pi fun i =>
        ((continuous_apply (j.succAbove i)).comp
          (continuous_subtype_val.comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_subtype_val))))))
  let val (p : boxHorn (k + 1)) : X :=
    if h0 : p.1.1 = 0 then τ p.1.2
    else
      let j : Fin (k + 2) := Classical.choose (p.2.resolve_left h0)
      have hj : p.1.2.1 j = 0 := Classical.choose_spec (p.2.resolve_left h0)
      g j (dropFace j ⟨p, hj⟩)
  have hval_bot : ∀ p : boxHorn (k + 1), p.1.1 = 0 → val p = τ p.1.2 := fun p h0 => by
    dsimp only [val]; rw [dif_pos h0]
  have hval_face : ∀ (j : Fin (k + 2)) (p : boxHorn (k + 1)) (hj : p.1.2.1 j = 0),
      val p = g j (dropFace j ⟨p, hj⟩) := by
    intro j p hj
    dsimp only [val]
    split_ifs with h0
    · rw [show dropFace j ⟨p, hj⟩ = (0, (dropFace j ⟨p, hj⟩).2) from Prod.ext h0 rfl, hg0, hface_eq]
    · let j' := Classical.choose (p.2.resolve_left h0)
      have hj' : p.1.2.1 j' = 0 := Classical.choose_spec (p.2.resolve_left h0)
      exact hg_compat j' j p.1.1 _ _ ((hface_eq j' ⟨p, hj'⟩).trans (hface_eq j ⟨p, hj⟩).symm)
  have hcont : Continuous val := by
    let idx := Option (Fin (k + 2))
    let A : idx → Set (boxHorn (k + 1))
      | none => S_bot
      | some j => S_face j
    have hclosed : ∀ a : idx, IsClosed (A a) := fun a => by
      cases a with
      | none => exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
      | some j => exact isClosed_eq ((continuous_apply j).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) continuous_const
    have hcov : ⋃ a : idx, A a = Set.univ := Set.eq_univ_of_forall fun p => by
      rcases p.2 with h0 | ⟨j, hj⟩
      · exact Set.mem_iUnion.mpr ⟨none, h0⟩
      · exact Set.mem_iUnion.mpr ⟨some j, hj⟩
    have hcont_on : ∀ a : idx, ContinuousOn val (A a) := fun a => by
      cases a with
      | none =>
        exact (τ.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
          fun p hp => hval_bot p hp
      | some j =>
        rw [continuousOn_iff_continuous_restrict]
        have heq : (A (some j)).domRestrict val = fun p : S_face j => g j (dropFace j p) := by
          funext p; rw [Set.domRestrict_apply]; exact hval_face j p.1 p.2
        rw [heq]
        exact (g j).continuous.comp (hdrop_cont j)
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have hrew : val ⁻¹' s = ⋃ a : idx, A a ∩ val ⁻¹' s := by
      rw [← Set.iUnion_inter, hcov, Set.univ_inter]
    rw [hrew]
    exact isClosed_iUnion_of_finite fun a => (hcont_on a).preimage_isClosed_of_isClosed (hclosed a) hs
  refine ⟨⟨val, hcont⟩,
    fun t ht => hval_bot ⟨(0, t), ht⟩ rfl,
    fun j s t ht => ?_⟩
  change val ⟨(s, faceMap k j t), ht⟩ = g j (s, t)
  rw [hval_face j ⟨(s, faceMap k j t), ht⟩ (faceMap_apply_same k j t)]
  congr 1; apply Prod.ext
  · rfl
  · apply Subtype.ext; funext i; exact faceMap_apply_succAbove k j i t

/-- Extend `hHorn : C(boxHorn n, X)` to `C(boxBdry n, X)` by setting `x₀` on the top face `{1} × Simp n`. -/
lemma glue_boxBdry_top (n : ℕ) (x₀ : X) (hHorn : C(boxHorn n, X))
    (htop : ∀ (t : Simp n) (ht : ((1 : unitInterval), t) ∈ boxHorn n), hHorn ⟨(1, t), ht⟩ = x₀) :
    ∃ h : C(boxBdry n, X),
      (∀ (p : Box n) (hp : p ∈ boxHorn n), h ⟨p, hp.elim Or.inl (Or.inr ∘ Or.inr)⟩ = hHorn ⟨p, hp⟩) ∧
      (∀ (t : Simp n) (ht : ((1 : unitInterval), t) ∈ boxBdry n), h ⟨(1, t), ht⟩ = x₀) := by
  let A : Set (boxBdry n) := {p | p.1 ∈ boxHorn n}
  let B : Set (boxBdry n) := {p | p.1.1 = 1}
  have hAc : IsClosed A := by
    have : A = {p : boxBdry n | p.1.1 = 0} ∪ ⋃ j : Fin (n + 1), {p : boxBdry n | p.1.2.1 j = 0} := by
      ext p; simp [A, boxHorn, bdrySimp]
    rw [this]
    exact (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).union
      (isClosed_iUnion_of_finite fun j =>
        isClosed_eq ((continuous_apply j).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) continuous_const)
  have hBc : IsClosed B := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  classical
  let fn (p : boxBdry n) : X :=
    if h : p.1 ∈ boxHorn n then hHorn ⟨p.1, h⟩ else x₀
  have hcont : Continuous fn := by
    have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun p => by
      rcases p.2 with h0 | h1 | hb
      · exact Or.inl (Or.inl h0)
      · exact Or.inr h1
      · exact Or.inl (Or.inr hb)
    have hcontA : ContinuousOn fn A := by
      rw [continuousOn_iff_continuous_restrict]
      have heq : A.domRestrict fn = fun p : A => hHorn ⟨p.1.1, p.2⟩ := by
        funext p; rw [Set.domRestrict_apply]
        change (if h : p.1.1 ∈ boxHorn n then hHorn ⟨p.1.1, h⟩ else x₀) = hHorn ⟨p.1.1, p.2⟩
        exact dif_pos p.2
      rw [heq]
      exact hHorn.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _)
    have hcontB : ContinuousOn fn B :=
      continuous_const.continuousOn.congr fun p hp => by
        dsimp only [fn]
        by_cases hH : p.1 ∈ boxHorn n
        · rw [dif_pos hH]
          have heq : p.1 = (1, p.1.2) := Prod.ext hp rfl
          exact (congrArg hHorn (Subtype.ext heq)).trans (htop p.1.2 (heq ▸ hH))
        · rw [dif_neg hH]
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have hrew : fn ⁻¹' s = (A ∩ fn ⁻¹' s) ∪ (B ∩ fn ⁻¹' s) := by
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [hrew]
    exact (hcontA.preimage_isClosed_of_isClosed hAc hs).union (hcontB.preimage_isClosed_of_isClosed hBc hs)
  refine ⟨⟨fn, hcont⟩,
    fun p hp => by
      change (if h : p ∈ boxHorn n then hHorn ⟨p, h⟩ else x₀) = hHorn ⟨p, hp⟩
      exact dif_pos hp,
    fun t ht => by
      change (if h : ((1 : unitInterval), t) ∈ boxHorn n then hHorn ⟨(1, t), h⟩ else x₀) = x₀
      by_cases hH : ((1 : unitInterval), t) ∈ boxHorn n
      · rw [dif_pos hH]; exact htop t hH
      · exact dif_neg hH⟩

/-- **Abstract Finite Skeletal Homotopy Extension Lemma** up to dimension `D`. -/
lemma skeletal_homotopy [PathConnectedSpace X] (x₀ : X) (r D : ℕ)
    (htriv : ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ f : CubeLoop k X x₀, CubeRel f (cubeConst k X x₀))
    (S : ∀ k : ℕ, Finset C(Simp k, X))
    (hclosed : ∀ k (τ : C(Simp (k + 1), X)), τ ∈ S (k + 1) →
      ∀ j : Fin (k + 2), τ.comp (faceMap k j) ∈ S k) :
    ∃ H : ∀ (k : ℕ), k ≤ D → ∀ τ : C(Simp k, X), τ ∈ S k → C(Box k, X),
      (∀ k hk τ hτ t, H k hk τ hτ (0, t) = τ t) ∧
      (∀ k (hk : k + 1 ≤ D) τ hτ j s t,
        H (k + 1) hk τ hτ (s, faceMap k j t) =
        H k (by omega) (τ.comp (faceMap k j)) (hclosed k τ hτ j) (s, t)) ∧
      (∀ k hk, k ≤ r → ∀ τ hτ t, H k hk τ hτ (1, t) = x₀) ∧
      (∀ k hk (hc : ContinuousMap.const (Simp k) x₀ ∈ S k) s t,
        H k hk (ContinuousMap.const _ x₀) hc (s, t) = x₀) := by
  classical
  induction D with
  | zero =>
    let t0 : Simp 0 := ⟨fun _ => 1, ⟨fun _ => by norm_num, by simp⟩⟩
    let H0 (τ : C(Simp 0, X)) : C(Box 0, X) :=
      if τ = ContinuousMap.const _ x₀ then ContinuousMap.const _ x₀
      else
        let p : Path (τ t0) x₀ := PathConnectedSpace.somePath (τ t0) x₀
        ⟨fun q => p q.1, p.continuous.comp continuous_fst⟩
    refine ⟨fun m hm τ _ => by cases Nat.le_zero.mp hm; exact H0 τ,
      ?_, ?_, ?_, ?_⟩
    · intro m hm τ _ t; cases Nat.le_zero.mp hm
      dsimp only [H0]; split_ifs with h
      · rw [h]; rfl
      · have hteq : t = t0 := by
          apply Subtype.ext; funext i
          have := t.2.2; simp at this; rw [Fin.eq_zero i]; exact this
        rw [hteq]; exact (PathConnectedSpace.somePath (τ t0) x₀).source
    · intro m hm; omega
    · intro m hm _ τ _ t; cases Nat.le_zero.mp hm
      dsimp only [H0]; split_ifs
      · rfl
      · exact (PathConnectedSpace.somePath (τ t0) x₀).target
    · intro m hm _ s t; cases Nat.le_zero.mp hm
      dsimp only [H0]; rw [if_pos rfl]; rfl
  | succ D ih =>
    obtain ⟨H, h0, hface, h1, hconst⟩ := ih
    -- Extend every `τ ∈ S (D + 1)` using `glue_boxHorn` + either `ext_boxBdry_of_piN_eq_zero` or `retractBox`.
    have hext : ∀ (τ : C(Simp (D + 1), X)) (hτ : τ ∈ S (D + 1)),
        ∃ E : C(Box (D + 1), X),
          (∀ t, E (0, t) = τ t) ∧
          (∀ j s t, E (s, faceMap D j t) = H D le_rfl (τ.comp (faceMap D j)) (hclosed D τ hτ j) (s, t)) ∧
          (D + 1 ≤ r → ∀ t, E (1, t) = x₀) ∧
          (τ = ContinuousMap.const _ x₀ → ∀ s t, E (s, t) = x₀) := by
      intro τ hτ
      by_cases hτc : τ = ContinuousMap.const _ x₀
      · subst hτc
        refine ⟨ContinuousMap.const _ x₀, fun _ => rfl, fun j s t => ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
        have hcomp : (ContinuousMap.const (Simp (D + 1)) x₀).comp (faceMap D j) = ContinuousMap.const _ x₀ := rfl
        have hval := hconst D le_rfl (hcomp ▸ hclosed D _ hτ j) s t
        have hcongr : ∀ (τ₁ τ₂ : C(Simp D, X)) (h₁ : τ₁ ∈ S D) (h₂ : τ₂ ∈ S D),
            τ₁ = τ₂ → H D le_rfl τ₁ h₁ (s, t) = H D le_rfl τ₂ h₂ (s, t) := by
          rintro _ _ _ _ rfl; rfl
        exact (hcongr _ _ _ _ hcomp).trans hval |>.symm
      · have hg_compat : ∀ (i j : Fin (D + 2)) (s : unitInterval) (t₁ t₂ : Simp D),
            faceMap D i t₁ = faceMap D j t₂ →
            H D le_rfl (τ.comp (faceMap D i)) (hclosed D τ hτ i) (s, t₁) =
            H D le_rfl (τ.comp (faceMap D j)) (hclosed D τ hτ j) (s, t₂) := by
          intro i j s t₁ t₂ heq
          by_cases hij : i = j
          · subst hij; rw [(faceMap_eq_iff D i t₁ t₂).mp heq]
          · obtain ⟨hb1, hb2⟩ := faceMap_overlap D hij heq
            cases D with
            | zero =>
              rcases hb1 with ⟨a, ha⟩
              have hsum := t₁.2.2; simp at hsum; rw [Fin.eq_zero a] at ha; linarith
            | succ d =>
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · let i' : Fin (d + 2) := ⟨i.1, by omega⟩
                let j' : Fin (d + 2) := ⟨j.1 - 1, by omega⟩
                have ht₁_j : t₁.1 j' = 0 := by
                  have h1' : i.succAbove j' = j := by
                    apply Fin.ext; rw [succAbove_val]; dsimp [j']; split_ifs <;> omega
                  have := congrFun (congrArg Subtype.val heq) j
                  rw [← h1', faceMap_apply_succAbove, faceMap_apply_same] at this; exact this
                have ht₂_i : t₂.1 i' = 0 := by
                  have h2' : j.succAbove i' = i := by
                    apply Fin.ext; rw [succAbove_val]; dsimp [i']; split_ifs <;> omega
                  have := congrFun (congrArg Subtype.val heq) i
                  rw [← h2', faceMap_apply_same, faceMap_apply_succAbove] at this; exact this.symm
                let u₁ : Simp d := ⟨fun a => t₁.1 (j'.succAbove a), ⟨fun _ => t₁.2.1 _, by
                  have := t₁.2.2; rw [Fin.sum_univ_succAbove _ j', ht₁_j, zero_add] at this; exact this⟩⟩
                let u₂ : Simp d := ⟨fun a => t₂.1 (i'.succAbove a), ⟨fun _ => t₂.2.1 _, by
                  have := t₂.2.2; rw [Fin.sum_univ_succAbove _ i', ht₂_i, zero_add] at this; exact this⟩⟩
                have hu1 : faceMap d j' u₁ = t₁ := by
                  apply Subtype.ext; funext a; refine Fin.succAboveCases j' ?_ ?_ a
                  · rw [faceMap_apply_same, ht₁_j]
                  · intro b; exact faceMap_apply_succAbove d j' b u₁
                have hu2 : faceMap d i' u₂ = t₂ := by
                  apply Subtype.ext; funext a; refine Fin.succAboveCases i' ?_ ?_ a
                  · rw [faceMap_apply_same, ht₂_i]
                  · intro b; exact faceMap_apply_succAbove d i' b u₂
                have hcomm : faceMap (d + 1) i (faceMap d j' u₁) = faceMap (d + 1) j (faceMap d i' u₁) :=
                  (faceMap_comp_comm d hlt u₁).symm
                have hu_eq : u₁ = u₂ := by
                  have h1' : faceMap (d + 1) j (faceMap d i' u₁) = faceMap (d + 1) j (faceMap d i' u₂) := by
                    rw [← hcomm, hu1, heq, ← hu2]
                  exact (faceMap_eq_iff d i' u₁ u₂).mp ((faceMap_eq_iff (d + 1) j _ _).mp h1')
                rw [← hu1, ← hu2, ← hu_eq,
                  hface d le_rfl _ _ j' s u₁, hface d le_rfl _ _ i' s u₁]
                have hf_eq : (τ.comp (faceMap (d + 1) i)).comp (faceMap d j') =
                    (τ.comp (faceMap (d + 1) j)).comp (faceMap d i') := by
                  ext w; exact congrArg τ (faceMap_comp_comm d hlt w).symm
                have hcongr : ∀ (τ₁ τ₂ : C(Simp d, X)) (h₁ : τ₁ ∈ S d) (h₂ : τ₂ ∈ S d),
                    τ₁ = τ₂ → H d (by omega) τ₁ h₁ (s, u₁) = H d (by omega) τ₂ h₂ (s, u₁) := by
                  rintro _ _ _ _ rfl; rfl
                exact hcongr _ _ _ _ hf_eq
              · let j' : Fin (d + 2) := ⟨j.1, by omega⟩
                let i' : Fin (d + 2) := ⟨i.1 - 1, by omega⟩
                have ht₂_i : t₂.1 i' = 0 := by
                  have h1' : j.succAbove i' = i := by
                    apply Fin.ext; rw [succAbove_val]; dsimp [i']; split_ifs <;> omega
                  have := congrFun (congrArg Subtype.val heq) i
                  rw [← h1', faceMap_apply_same, faceMap_apply_succAbove] at this; exact this.symm
                have ht₁_j : t₁.1 j' = 0 := by
                  have h2' : i.succAbove j' = j := by
                    apply Fin.ext; rw [succAbove_val]; dsimp [j']; split_ifs <;> omega
                  have := congrFun (congrArg Subtype.val heq) j
                  rw [← h2', faceMap_apply_succAbove, faceMap_apply_same] at this; exact this
                let u₁ : Simp d := ⟨fun a => t₁.1 (j'.succAbove a), ⟨fun _ => t₁.2.1 _, by
                  have := t₁.2.2; rw [Fin.sum_univ_succAbove _ j', ht₁_j, zero_add] at this; exact this⟩⟩
                let u₂ : Simp d := ⟨fun a => t₂.1 (i'.succAbove a), ⟨fun _ => t₂.2.1 _, by
                  have := t₂.2.2; rw [Fin.sum_univ_succAbove _ i', ht₂_i, zero_add] at this; exact this⟩⟩
                have hu1 : faceMap d j' u₁ = t₁ := by
                  apply Subtype.ext; funext a; refine Fin.succAboveCases j' ?_ ?_ a
                  · rw [faceMap_apply_same, ht₁_j]
                  · intro b; exact faceMap_apply_succAbove d j' b u₁
                have hu2 : faceMap d i' u₂ = t₂ := by
                  apply Subtype.ext; funext a; refine Fin.succAboveCases i' ?_ ?_ a
                  · rw [faceMap_apply_same, ht₂_i]
                  · intro b; exact faceMap_apply_succAbove d i' b u₂
                have hcomm := faceMap_comp_comm d hgt u₁
                have hu_eq : u₁ = u₂ := by
                  have h1' : faceMap (d + 1) j (faceMap d i' u₁) = faceMap (d + 1) j (faceMap d i' u₂) := by
                    rw [← hcomm, hu1, heq, ← hu2]
                  exact (faceMap_eq_iff d i' u₁ u₂).mp ((faceMap_eq_iff (d + 1) j _ _).mp h1')
                rw [← hu1, ← hu2, ← hu_eq,
                  hface d le_rfl _ _ j' s u₁, hface d le_rfl _ _ i' s u₁]
                have hf_eq : (τ.comp (faceMap (d + 1) i)).comp (faceMap d j') =
                    (τ.comp (faceMap (d + 1) j)).comp (faceMap d i') := by
                  ext w; exact congrArg τ (faceMap_comp_comm d hgt w)
                have hcongr : ∀ (τ₁ τ₂ : C(Simp d, X)) (h₁ : τ₁ ∈ S d) (h₂ : τ₂ ∈ S d),
                    τ₁ = τ₂ → H d (by omega) τ₁ h₁ (s, u₁) = H d (by omega) τ₂ h₂ (s, u₁) := by
                  rintro _ _ _ _ rfl; rfl
                exact hcongr _ _ _ _ hf_eq
        obtain ⟨hHorn, hh0, hhface⟩ := glue_boxHorn D τ
          (fun j => H D le_rfl (τ.comp (faceMap D j)) (hclosed D τ hτ j))
          (fun j t => h0 D le_rfl _ _ t)
          hg_compat
        by_cases hle : D + 1 ≤ r
        · have htop : ∀ (t : Simp (D + 1)) (ht : ((1 : unitInterval), t) ∈ boxHorn (D + 1)),
              hHorn ⟨(1, t), ht⟩ = x₀ := fun t ht => by
            rcases ht with h10 | hb
            · exfalso; have := congrArg Subtype.val h10; norm_num at this
            · obtain ⟨j, u, rfl⟩ := faceMap_surj_bdrySimp D hb
              rw [hhface j 1 u (Or.inr (faceMap_mem_bdrySimp D j u))]
              exact h1 D le_rfl (by omega) _ _ u
          obtain ⟨hBdry, hBH, hBt⟩ := glue_boxBdry_top (D + 1) x₀ hHorn htop
          obtain ⟨E, hEB⟩ := ext_boxBdry_of_piN_eq_zero (D + 1) x₀
            (htriv (D + 1) (by omega) hle) hBdry hBt
          refine ⟨E,
            fun t => (hEB (0, t) (Or.inl rfl)).trans ((hBH (0, t) (Or.inl rfl)).trans (hh0 t (Or.inl rfl))),
            fun j s t => (hEB (s, faceMap D j t) (Or.inr (Or.inr (faceMap_mem_bdrySimp D j t)))).trans
              ((hBH (s, faceMap D j t) (Or.inr (faceMap_mem_bdrySimp D j t))).trans
                (hhface j s t (Or.inr (faceMap_mem_bdrySimp D j t)))),
            fun _ t => (hEB (1, t) (Or.inr (Or.inl rfl))).trans (hBt t (Or.inr (Or.inl rfl))),
            fun h => (hτc h).elim⟩
        · let E : C(Box (D + 1), X) := hHorn.comp (retractBox (D + 1))
          refine ⟨E,
            fun t => by
              dsimp [E]
              rw [show retractBox (D + 1) (0, t) = ⟨(0, t), Or.inl rfl⟩ from
                Subtype.ext (retractBox_eq_self (D + 1) (Or.inl rfl))]
              exact hh0 t (Or.inl rfl),
            fun j s t => by
              dsimp [E]
              rw [show retractBox (D + 1) (s, faceMap D j t) = ⟨(s, faceMap D j t), Or.inr (faceMap_mem_bdrySimp D j t)⟩ from
                Subtype.ext (retractBox_eq_self (D + 1) (Or.inr (faceMap_mem_bdrySimp D j t)))]
              exact hhface j s t (Or.inr (faceMap_mem_bdrySimp D j t)),
            fun h => (hle h).elim,
            fun h => (hτc h).elim⟩
    -- Assemble `H'` on levels `m ≤ D + 1`.
    let H' : ∀ (m : ℕ), m ≤ D + 1 → ∀ τ : C(Simp m, X), τ ∈ S m → C(Box m, X) :=
      fun m hm τ hτ =>
        if h : m ≤ D then H m h τ hτ
        else
          have hmeq : m = D + 1 := by omega
          hmeq ▸ Classical.choose (hext (hmeq ▸ τ) (by subst hmeq; exact hτ))
    refine ⟨H', ?_, ?_, ?_, ?_⟩
    · intro m hm τ hτ t
      dsimp only [H']
      by_cases h : m ≤ D
      · rw [dif_pos h]; exact h0 m h τ hτ t
      · rw [dif_neg h]
        have hmeq : m = D + 1 := by omega
        subst hmeq
        exact (Classical.choose_spec (hext τ hτ)).1 t
    · intro m hm τ hτ j s t
      dsimp only [H']
      by_cases h : m + 1 ≤ D
      · rw [dif_pos h, dif_pos (by omega)]; exact hface m h τ hτ j s t
      · rw [dif_neg h, dif_pos (by omega)]
        have hmeq : m = D := by omega
        subst hmeq
        exact (Classical.choose_spec (hext τ hτ)).2.1 j s t
    · intro m hm hr τ hτ t
      dsimp only [H']
      by_cases h : m ≤ D
      · rw [dif_pos h]; exact h1 m h hr τ hτ t
      · rw [dif_neg h]
        have hmeq : m = D + 1 := by omega
        subst hmeq
        exact (Classical.choose_spec (hext τ hτ)).2.2.1 hr t
    · intro m hm hc s t
      dsimp only [H']
      by_cases h : m ≤ D
      · rw [dif_pos h]; exact hconst m h hc s t
      · rw [dif_neg h]
        have hmeq : m = D + 1 := by omega
        subst hmeq
        exact (Classical.choose_spec (hext _ hc)).2.2.2 rfl s t

end HurewiczWhitehead

/-! ### Section 6b: Hurewicz vanishing, Whitehead contractibility, and `OMA.solution` -/

section MainTheorem

open CategoryTheory Limits AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- Downward face closure from dimension `d` to all dimensions `k : ℕ`. -/
private noncomputable def faceBelow : (d : ℕ) → Finset C(Simp d, X) → ∀ k : ℕ, Finset C(Simp k, X)
  | 0, acc, k => if h : k = 0 then h ▸ acc else ∅
  | d + 1, acc, k =>
    if h : k = d + 1 then h ▸ acc
    else
      letI := Classical.propDecidable
      faceBelow d (acc.biUnion fun τ => Finset.univ.image fun j : Fin (d + 2) => τ.comp (faceMap d j)) k

private lemma faceBelow_self (d : ℕ) (acc : Finset C(Simp d, X)) : faceBelow d acc d = acc := by
  cases d <;> simp [faceBelow]

private lemma faceBelow_gt (d : ℕ) (acc : Finset C(Simp d, X)) (l : ℕ) (hl : d < l) :
    faceBelow d acc l = ∅ := by
  induction d with
  | zero => simp [faceBelow, show l ≠ 0 by omega]
  | succ d' ihd =>
    simp [faceBelow, show l ≠ d' + 1 by omega]
    exact ihd _ (by omega)

private lemma faceBelow_closed (d : ℕ) (acc : Finset C(Simp d, X)) (k : ℕ) (hk : k + 1 ≤ d)
    (τ : C(Simp (k + 1), X)) (hτ : τ ∈ faceBelow d acc (k + 1))
    (j : Fin (k + 2)) : τ.comp (faceMap k j) ∈ faceBelow d acc k := by
  classical
  induction d with
  | zero => omega
  | succ d' ihd =>
    by_cases heq : k = d'
    · subst heq
      have hτ' : τ ∈ acc := by simpa [faceBelow] using hτ
      simp only [faceBelow, show ¬ (k = k + 1) by omega, ↓reduceDIte, faceBelow_self]
      exact Finset.mem_biUnion.mpr ⟨τ, hτ', Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    · have h1 : τ ∈ faceBelow d' (acc.biUnion fun σ => Finset.univ.image fun l => σ.comp (faceMap d' l)) (k + 1) := by
        rw [faceBelow, dif_neg (by omega : ¬ (k + 1 = d' + 1))] at hτ; exact hτ
      rw [faceBelow, dif_neg (by omega : ¬ (k = d' + 1))]
      exact ihd _ (by omega) h1

/-- Auxiliary: `simpCubeEquiv`-transported `PiN` vanishing from `IsZero` homology. -/
lemma hurewicz_vanishing [SimplyConnectedSpace X] (x₀ : X)
    (hzero : ∀ n : ℕ, 0 < n → IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) :
    ∀ (n : ℕ), 1 ≤ n → ∀ f : CubeLoop n X x₀, CubeRel f (cubeConst n X x₀) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn f
    by_cases hn1 : n = 1
    · subst hn1; exact piN_one_eq_zero_of_simplyConnected x₀ f
    have hn2 : 2 ≤ n := by omega
    letI : NeZero n := ⟨by omega⟩
    letI : AddCommGroup (PiN n X x₀) := piNAddCommGroup n hn2 X x₀
    let fS : C(Simp n, X) := f.1.comp ⟨simpCubeEquiv n, (simpCubeEquiv n).continuous⟩
    have hfS_bdry : ∀ t ∈ bdrySimp n, fS t = x₀ := fun t ht =>
      f.2 _ ((simpCubeEquiv_mem_bdry n t).mpr ht)
    cases n with
    | zero => omega
    | succ m =>
      have hm1 : 1 ≤ m := by omega
      obtain ⟨c, hc⟩ := exists_bounding_chain x₀ m (hzero (m + 1) (by omega)) fS hfS_bdry
      have hclose : ∃ S : ∀ k : ℕ, Finset C(Simp k, X),
          (∀ k (τ : C(Simp (k + 1), X)), τ ∈ S (k + 1) →
            ∀ j : Fin (k + 2), τ.comp (faceMap k j) ∈ S k) ∧
          (∀ σ ∈ c.support, σ ∈ S (m + 2)) ∧
          fS ∈ S (m + 1) ∧ ContinuousMap.const (Simp (m + 1)) x₀ ∈ S (m + 1) := by
        let top : Finset C(Simp (m + 2), X) := c.support
        let mid : Finset C(Simp (m + 1), X) :=
          {fS, ContinuousMap.const _ x₀} ∪
          top.biUnion fun σ => Finset.univ.image fun j : Fin (m + 3) => σ.comp (faceMap (m + 1) j)
        let S : ∀ k : ℕ, Finset C(Simp k, X) := fun k =>
          if h : k = m + 2 then h ▸ top else faceBelow (m + 1) mid k
        refine ⟨S, fun k τ hτ j => ?_, fun σ hσ => by dsimp only [S]; rw [dif_pos rfl]; exact hσ, ?_, ?_⟩
        · by_cases hk : k = m + 1
          · subst hk
            have hτ' : τ ∈ top := by simpa [S] using hτ
            simp only [S, show ¬ (m + 1 = m + 2) by omega, ↓reduceDIte, faceBelow_self]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨τ, hτ', Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
          · have hk' : k + 1 ≤ m + 1 := by
              by_contra hgt; have : k + 1 = m + 2 := by
                by_contra hne
                have : S (k + 1) = ∅ := by
                  simp only [S, dif_neg hne]
                  exact faceBelow_gt (m + 1) mid (k + 1) (by omega)
                rw [this] at hτ; exact (Finset.notMem_empty _ hτ).elim
              omega
            have hτ' : τ ∈ faceBelow (m + 1) mid (k + 1) := by
              dsimp only [S] at hτ; rw [dif_neg (by omega : ¬ (k + 1 = m + 2))] at hτ; exact hτ
            simp only [S, dif_neg (show ¬ (k = m + 2) by omega)]
            exact faceBelow_closed (m + 1) mid k hk' τ hτ' j
        · simp [S, faceBelow_self, mid]
        · simp [S, faceBelow_self, mid]
      obtain ⟨S, hclosed, htop_mem, hfS_mem, hconst_mem⟩ := hclose
      obtain ⟨H, h0, hface, h1, hconst⟩ := skeletal_homotopy x₀ m (m + 2)
        (fun k hk1 hkm => ih k (by omega) hk1) S hclosed
      let toCubeLoop (τ : C(Simp (m + 1), X)) (hτ : τ ∈ S (m + 1)) : CubeLoop (m + 1) X x₀ :=
        ⟨⟨fun x => H (m + 1) (by omega) τ hτ (1, (simpCubeEquiv (m + 1)).symm x),
          (H (m + 1) (by omega) τ hτ).continuous.comp
            (continuous_const.prodMk (simpCubeEquiv (m + 1)).symm.continuous)⟩,
         fun x hx => by
           have hb : (simpCubeEquiv (m + 1)).symm x ∈ bdrySimp (m + 1) := by
             rw [← simpCubeEquiv_mem_bdry (m + 1), (simpCubeEquiv (m + 1)).apply_symm_apply]; exact hx
           obtain ⟨j, u, hu⟩ := faceMap_surj_bdrySimp m hb
           dsimp only [ContinuousMap.coe_mk]
           rw [← hu, hface m (by omega) τ hτ j 1 u]
           exact h1 m (by omega) le_rfl _ _ u⟩
      -- Sum `simplex_boundary_sum_eq_zero` over `σ ∈ c.support` with coefficients `c σ`!
      have hsum_zero : ∑ σ ∈ c.support, (c σ) •
          ∑ j : Fin (m + 3), ((-1 : ℤ) ^ j.1) •
            (if hσ : σ ∈ c.support then
              piMk (toCubeLoop (σ.comp (faceMap (m + 1) j)) (hclosed (m + 1) σ (htop_mem σ hσ) j))
            else 0) = 0 :=
        Finset.sum_eq_zero fun σ hσ => by
          simp_rw [dif_pos hσ]
          have hσm := htop_mem σ hσ
          let G : C(Simp (m + 2), X) :=
            ⟨fun t => H (m + 2) le_rfl σ hσm (1, t),
             (H (m + 2) le_rfl σ hσm).continuous.comp (continuous_const.prodMk continuous_id)⟩
          have hG_skel : ∀ t : Simp (m + 2), (∃ i j : Fin (m + 3), i ≠ j ∧ t.1 i = 0 ∧ t.1 j = 0) →
              G t = x₀ := fun t ⟨i, j, hij, hi, hj⟩ => by
            let u : Simp (m + 1) := ⟨fun a => t.1 (j.succAbove a), ⟨fun _ => t.2.1 _, by
              have := t.2.2; rw [Fin.sum_univ_succAbove _ j, hj, zero_add] at this; exact this⟩⟩
            have hu : faceMap (m + 1) j u = t := by
              apply Subtype.ext; funext a; refine Fin.succAboveCases j ?_ ?_ a
              · rw [faceMap_apply_same, hj]
              · intro b; exact faceMap_apply_succAbove (m + 1) j b u
            obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
            have hu_b : u ∈ bdrySimp (m + 1) := ⟨i', by dsimp [u]; rw [hi', hi]⟩
            obtain ⟨l, w, hw⟩ := faceMap_surj_bdrySimp m hu_b
            dsimp only [G, ContinuousMap.coe_mk]
            rw [← hu, hface (m + 1) le_rfl σ hσm j 1 u, ← hw, hface m (by omega) _ _ l 1 w]
            exact h1 m (by omega) le_rfl _ _ w
          have hbd := simplex_boundary_sum_eq_zero (m + 1) hn2 x₀ G hG_skel
          have hsum_eq : (∑ j : Fin (m + 3), ((-1 : ℤ) ^ j.1) •
              piMk (toCubeLoop (σ.comp (faceMap (m + 1) j)) (hclosed (m + 1) σ (htop_mem σ hσ) j))) =
              ∑ j : Fin (m + 3), ((-1 : ℤ) ^ j.1) •
                piMk (⟨⟨fun x => G (faceMap (m + 1) j ((simpCubeEquiv (m + 1)).symm x)),
                        G.continuous.comp ((faceMap (m + 1) j).continuous.comp (simpCubeEquiv (m + 1)).symm.continuous)⟩,
                       fun x hx => by
                         have hb : (simpCubeEquiv (m + 1)).symm x ∈ bdrySimp (m + 1) := by
                           rw [← simpCubeEquiv_mem_bdry (m + 1), (simpCubeEquiv (m + 1)).apply_symm_apply]; exact hx
                         rcases hb with ⟨i, hi⟩
                         exact hG_skel _ ⟨j, j.succAbove i, (Fin.succAbove_ne j i).symm,
                           faceMap_apply_same (m + 1) j _, by rw [faceMap_apply_succAbove, hi]⟩⟩ : CubeLoop (m + 1) X x₀) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 2; apply Subtype.ext; apply ContinuousMap.ext; intro x
            exact (hface (m + 1) le_rfl σ hσm j 1 _).symm
          rw [hsum_eq, hbd, smul_zero]
      -- Wait: by linearity, LHS equals `∑ τ ∈ S (m + 1), (simpBdry X (m + 1) c τ) • piMk (toCubeLoop τ _)`,
      -- which by `hc` equals `piMk (toCubeLoop fS hfS_mem) - piMk (toCubeLoop (const x₀) hconst_mem)`!
      let cls (τ : C(Simp (m + 1), X)) : PiN (m + 1) X x₀ :=
        if h : τ ∈ S (m + 1) then piMk (toCubeLoop τ h) else 0
      have hlin : (∑ σ ∈ c.support, (c σ) •
            ∑ j : Fin (m + 3), ((-1 : ℤ) ^ j.1) • cls (σ.comp (faceMap (m + 1) j))) =
          cls fS - cls (ContinuousMap.const _ x₀) := by
        let φ : (C(Simp (m + 1), X) →₀ ℤ) →ₗ[ℤ] PiN (m + 1) X x₀ :=
          Finsupp.linearCombination ℤ cls
        have hLHS : φ (simpBdry X (m + 1) c) =
            ∑ σ ∈ c.support, (c σ) • ∑ j : Fin (m + 3), ((-1 : ℤ) ^ j.1) • cls (σ.comp (faceMap (m + 1) j)) := by
          have hs : simpBdry X (m + 1) c =
              c.sum fun σ a => a • ∑ j : Fin (m + 3), ((-1 : ℤ) ^ j.1) •
                Finsupp.single (σ.comp (faceMap (m + 1) j)) (1 : ℤ) := by
            unfold simpBdry; rw [Finsupp.linearCombination_apply]
          rw [hs, Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [map_zsmul, map_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_zsmul, Finsupp.linearCombination_single, one_smul]
        rw [← hLHS, hc, map_sub, Finsupp.linearCombination_single, one_smul,
          Finsupp.linearCombination_single, one_smul]
      have hcls_eq : cls fS - cls (ContinuousMap.const _ x₀) = 0 := by
        rw [← hlin]
        refine (Finset.sum_congr rfl fun σ hσ => ?_).trans hsum_zero
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; dsimp only [cls]
        rw [dif_pos (hclosed (m + 1) σ (htop_mem σ hσ) j), dif_pos hσ]
      have hconst0 : cls (ContinuousMap.const _ x₀) = 0 := by
        dsimp only [cls]; rw [dif_pos hconst_mem]
        change piMk (toCubeLoop _ hconst_mem) = piMk (cubeConst (m + 1) X x₀)
        congr 1; apply Subtype.ext; ext x
        exact hconst (m + 1) (by omega) hconst_mem 1 _
      have hfS0 : piMk (toCubeLoop fS hfS_mem) = piMk (cubeConst (m + 1) X x₀) := by
        have := sub_eq_zero.mp hcls_eq
        rw [hconst0] at this
        dsimp only [cls] at this; rwa [dif_pos hfS_mem] at this
      -- Relate `f` to `toCubeLoop fS hfS_mem` via `H (m + 1) fS` (fixing `bdryCube` at `x₀`!).
      have hf_rel : CubeRel f (toCubeLoop fS hfS_mem) :=
        ⟨⟨fun p => H (m + 1) (by omega) fS hfS_mem (p.1, (simpCubeEquiv (m + 1)).symm p.2),
          (H (m + 1) (by omega) fS hfS_mem).continuous.comp
            (continuous_fst.prodMk ((simpCubeEquiv (m + 1)).symm.continuous.comp continuous_snd))⟩,
         fun x => by
           dsimp only [ContinuousMap.coe_mk]
           rw [h0 (m + 1) (by omega) fS hfS_mem _]
           change f.1 ((simpCubeEquiv (m + 1)) ((simpCubeEquiv (m + 1)).symm x)) = f.1 x
           rw [(simpCubeEquiv (m + 1)).apply_symm_apply],
         fun _ => rfl,
         fun s x hx => by
           have hb : (simpCubeEquiv (m + 1)).symm x ∈ bdrySimp (m + 1) := by
             rw [← simpCubeEquiv_mem_bdry (m + 1), (simpCubeEquiv (m + 1)).apply_symm_apply]; exact hx
           obtain ⟨j, u, hu⟩ := faceMap_surj_bdrySimp m hb
           dsimp only [ContinuousMap.coe_mk]
           rw [← hu, hface m (by omega) fS hfS_mem j s u]
           have hcomp : fS.comp (faceMap m j) = ContinuousMap.const _ x₀ := by
             ext w; exact hfS_bdry _ (faceMap_mem_bdrySimp m j w)
           have hval := hconst m (by omega) (hcomp ▸ hclosed m fS hfS_mem j) s u
           have hcongr : ∀ (τ₁ τ₂ : C(Simp m, X)) (h₁ : τ₁ ∈ S m) (h₂ : τ₂ ∈ S m),
               τ₁ = τ₂ → H m (by omega) τ₁ h₁ (s, u) = H m (by omega) τ₂ h₂ (s, u) := by
             rintro _ _ _ _ rfl; rfl
           exact (hcongr _ _ _ _ hcomp).trans hval⟩
      exact (cubeSetoid (m + 1) X x₀).trans hf_rel (piMk_eq_iff.mp hfS0)

/-- **Whitehead contractibility** for a finite clique realization with all `π_k = 0` (`k ≥ 1`). -/
lemma whitehead_contractible {W : Type} [Fintype W] (H : SimpleGraph W)
    [SimplyConnectedSpace ↥(cliqueRealization H)]
    (htriv : ∀ (x₀ : ↥(cliqueRealization H)) (k : ℕ), 1 ≤ k →
      ∀ f : CubeLoop k ↥(cliqueRealization H) x₀, CubeRel f (cubeConst k _ x₀)) :
    ContractibleSpace ↥(cliqueRealization H) := by
  classical
  let X := ↥(cliqueRealization H)
  let x₀ : X := Classical.arbitrary X
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  -- Enumerate the vertices of a finite set `s : Finset W` in increasing `eW`-order.
  let verts (s : Finset W) : Fin s.card ↪o Fin (Fintype.card W) :=
    (s.image eW).orderEmbOfFin (by rw [Finset.card_image_of_injective _ eW.injective])
  let vertOf (s : Finset W) (i : Fin s.card) : W := eW.symm (verts s i)
  have hvert_mem : ∀ s i, vertOf s i ∈ s := fun s i => by
    have hmem : verts s i ∈ s.image eW := Finset.orderEmbOfFin_mem _ _ i
    obtain ⟨w, hw, hew⟩ := Finset.mem_image.mp hmem
    change eW.symm (verts s i) ∈ s; rw [← hew, eW.symm_apply_apply]; exact hw
  have hvert_inj : ∀ s, Function.Injective (vertOf s) := fun s i j h =>
    (verts s).injective (eW.symm.injective h)
  have hvert_surj : ∀ s w, w ∈ s → ∃ i : Fin s.card, vertOf s i = w := fun s w hw => by
    have hmem : eW w ∈ s.image eW := Finset.mem_image.mpr ⟨w, hw, rfl⟩
    have hrng : eW w ∈ Set.range (verts s) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    rcases hrng with ⟨i, hi⟩
    exact ⟨i, by change eW.symm (verts s i) = w; rw [hi, eW.symm_apply_apply]⟩
  -- Canonical simplex map `Simp k → X` for a clique `s` of cardinality `k + 1`.
  let mkSimp (k : ℕ) (s : Finset W) (hcard : s.card = k + 1) (hcl : H.IsClique (s : Set W)) :
      C(Simp k, X) :=
    ⟨fun t => ⟨fun w => if hw : w ∈ s then
          t.1 (Fin.cast hcard (Classical.choose (hvert_surj s w hw))) else 0,
       ⟨⟨fun w => by
           dsimp only
           by_cases hw : w ∈ s
           · rw [dif_pos hw]; exact t.2.1 _
           · rw [dif_neg hw],
         by
           rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
           have h0 : ∑ w ∈ Finset.univ.filter (fun w => w ∉ s),
               (if hw : w ∈ s then t.1 (Fin.cast hcard (Classical.choose (hvert_surj s w hw))) else 0) = 0 :=
             Finset.sum_eq_zero fun w hw => dif_neg (Finset.mem_filter.mp hw).2
           rw [h0, add_zero]
           have h1 : Finset.univ.filter (· ∈ s) = s := by ext w; simp
           rw [h1]
           have hsum : ∑ w ∈ s, (if hw : w ∈ s then t.1 (Fin.cast hcard (Classical.choose (hvert_surj s w hw))) else 0) =
               ∑ i : Fin (k + 1), t.1 i := by
             refine Finset.sum_bij (fun w hw => Fin.cast hcard (Classical.choose (hvert_surj s w hw)))
               (fun _ _ => Finset.mem_univ _)
               (fun w₁ hw₁ w₂ hw₂ h => by
                 have h' : Classical.choose (hvert_surj s w₁ hw₁) = Classical.choose (hvert_surj s w₂ hw₂) :=
                   Fin.ext (by simpa using congrArg Fin.val h)
                 have := congrArg (vertOf s) h'
                 rw [Classical.choose_spec (hvert_surj s w₁ hw₁),
                     Classical.choose_spec (hvert_surj s w₂ hw₂)] at this
                 exact this)
               (fun i _ => ⟨vertOf s (Fin.cast hcard.symm i), hvert_mem s (Fin.cast hcard.symm i), by
                 have hi : Classical.choose (hvert_surj s (vertOf s (Fin.cast hcard.symm i)) (hvert_mem s (Fin.cast hcard.symm i))) =
                     Fin.cast hcard.symm i :=
                   hvert_inj s (Classical.choose_spec (hvert_surj s (vertOf s (Fin.cast hcard.symm i)) (hvert_mem s (Fin.cast hcard.symm i))))
                 exact Fin.ext (by simpa using congrArg Fin.val hi)⟩)
               (fun w hw => dif_pos hw)
           rw [hsum, t.2.2]⟩,
        fun v w hvw hv hw => by
          dsimp only at hv hw
          have hvs : v ∈ s := by by_contra h; rw [dif_neg h] at hv; linarith
          have hws : w ∈ s := by by_contra h; rw [dif_neg h] at hw; linarith
          exact hcl hvs hws hvw⟩⟩,
     Continuous.subtype_mk (continuous_pi fun w => by
       by_cases hw : w ∈ s
       · have heq : (fun t : Simp k => if hw : w ∈ s then t.1 (Fin.cast hcard (Classical.choose (hvert_surj s w hw))) else 0) =
             fun t : Simp k => t.1 (Fin.cast hcard (Classical.choose (hvert_surj s w hw))) :=
           funext fun _ => dif_pos hw
         rw [heq]; exact (continuous_apply _).comp continuous_subtype_val
       · have heq : (fun t : Simp k => if hw : w ∈ s then t.1 (Fin.cast hcard (Classical.choose (hvert_surj s w hw))) else 0) =
             fun _ => 0 :=
           funext fun _ => dif_neg hw
         rw [heq]; exact continuous_const) _⟩
  let S (k : ℕ) : Finset C(Simp k, X) :=
    Finset.univ.biUnion fun s : Finset W =>
      if h : s.card = k + 1 ∧ H.IsClique (s : Set W) then {mkSimp k s h.1 h.2} else ∅
  have hclosed : ∀ k (τ : C(Simp (k + 1), X)), τ ∈ S (k + 1) →
      ∀ j : Fin (k + 2), τ.comp (faceMap k j) ∈ S k := by
    intro k τ hτ j
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and] at hτ ⊢
    rcases hτ with ⟨s, hs⟩
    split_ifs at hs with h
    · rw [Finset.mem_singleton] at hs; subst hs
      let vj := vertOf s (Fin.cast h.1.symm j)
      have hvj_mem : vj ∈ s := hvert_mem s _
      let s' := s.erase vj
      have hs'_card : s'.card = k + 1 := by
        rw [Finset.card_erase_of_mem hvj_mem, h.1]; omega
      have hs'_cl : H.IsClique (s' : Set W) := fun u hu v hv hne =>
        h.2 (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) hne
      refine ⟨s', ?_⟩
      rw [dif_pos ⟨hs'_card, hs'_cl⟩, Finset.mem_singleton]
      -- Check `mkSimp (k+1) s ∘ faceMap k j = mkSimp k (s.erase vj)` pointwise!
      ext t w
      change (if hw : w ∈ s then (faceMap k j t).1 (Fin.cast h.1 (Classical.choose (hvert_surj s w hw))) else 0) =
             (if hw : w ∈ s' then t.1 (Fin.cast hs'_card (Classical.choose (hvert_surj s' w hw))) else 0)
      by_cases hw : w ∈ s'
      · rw [dif_pos (Finset.mem_of_mem_erase hw), dif_pos hw]
        have hws : w ∈ s := Finset.mem_of_mem_erase hw
        have hwne : w ≠ vj := (Finset.mem_erase.mp hw).1
        -- Order embedding of `s'.image eW` equals `verts s ∘ j.succAbove`!
        have hcomp : ∀ i : Fin (k + 1),
            vertOf s' (Fin.cast hs'_card.symm i) = vertOf s (Fin.cast h.1.symm (j.succAbove i)) := fun i => by
          change eW.symm (verts s' (Fin.cast hs'_card.symm i)) = eW.symm (verts s (Fin.cast h.1.symm (j.succAbove i)))
          congr 1
          have hset : (s'.image eW) = (s.image eW).erase (verts s (Fin.cast h.1.symm j)) := by
            ext x; simp only [s', vj, Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨u, ⟨huv, hus⟩, rfl⟩
              exact ⟨fun h => huv (by
                have := congrArg eW.symm h; rw [eW.symm_apply_apply] at this; exact this), u, hus, rfl⟩
            · rintro ⟨hxe, u, hus, rfl⟩
              exact ⟨u, ⟨fun hu => hxe (by rw [hu]; change eW (eW.symm (verts s (Fin.cast h.1.symm j))) = _; exact eW.apply_symm_apply _), hus⟩, rfl⟩
          -- Uniqueness of strictly monotone enumeration of the same finite set!
          have hf1 : StrictMono (fun a : Fin (k + 1) => verts s' (Fin.cast hs'_card.symm a)) :=
            fun a b hab => (verts s').strictMono (by simpa using hab)
          have hf2 : StrictMono (fun a : Fin (k + 1) => verts s (Fin.cast h.1.symm (j.succAbove a))) :=
            fun a b hab => (verts s).strictMono (by exact Fin.succAbove_lt_succAbove_iff.mpr hab)
          have hrng : Set.range (fun a : Fin (k + 1) => verts s' (Fin.cast hs'_card.symm a)) =
              Set.range (fun a : Fin (k + 1) => verts s (Fin.cast h.1.symm (j.succAbove a))) := by
            ext x; constructor
            · rintro ⟨a, rfl⟩
              have hmem : verts s' (Fin.cast hs'_card.symm a) ∈ (s.image eW).erase (verts s (Fin.cast h.1.symm j)) := by
                rw [← hset]; exact Finset.orderEmbOfFin_mem _ _ _
              obtain ⟨hxne, hxmem⟩ := Finset.mem_erase.mp hmem
              have hr : verts s' (Fin.cast hs'_card.symm a) ∈ Set.range (verts s) := by
                rw [Finset.range_orderEmbOfFin]; exact hxmem
              rcases hr with ⟨b, hb⟩
              have hbj : (Fin.cast h.1 b : Fin (k + 2)) ≠ j := fun heq => hxne (by
                rw [← hb]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val heq))
              obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hbj
              exact ⟨a', by dsimp only; rw [← hb]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val ha')⟩
            · rintro ⟨a, rfl⟩
              have hmem : verts s (Fin.cast h.1.symm (j.succAbove a)) ∈ s'.image eW := by
                rw [hset, Finset.mem_erase]
                refine ⟨fun heq => ?_, Finset.orderEmbOfFin_mem _ _ _⟩
                have := (verts s).injective heq
                exact Fin.succAbove_ne j a (Fin.ext (by simpa using congrArg Fin.val this))
              have hr : verts s (Fin.cast h.1.symm (j.succAbove a)) ∈ Set.range (verts s') := by
                rw [Finset.range_orderEmbOfFin]; exact hmem
              rcases hr with ⟨b, hb⟩
              exact ⟨Fin.cast hs'_card b, by simpa using hb⟩
          exact congrFun (StrictMono.range_inj hf1 hf2 |>.mp hrng) i
        set i := Fin.cast hs'_card (Classical.choose (hvert_surj s' w hw))
        have hidx : Fin.cast h.1 (Classical.choose (hvert_surj s w hws)) = j.succAbove i := by
          have := hcomp i
          rw [show Fin.cast hs'_card.symm i = Classical.choose (hvert_surj s' w hw) from Fin.ext rfl,
              Classical.choose_spec (hvert_surj s' w hw)] at this
          have hi' : Classical.choose (hvert_surj s w hws) = Fin.cast h.1.symm (j.succAbove i) :=
            hvert_inj s (by rw [Classical.choose_spec (hvert_surj s w hws)]; exact this)
          exact Fin.ext (by have := congrArg Fin.val hi'; simpa [Fin.val_cast] using this)
        rw [hidx, faceMap_apply_succAbove]
      · rw [dif_neg hw]
        by_cases hws : w ∈ s
        · rw [dif_pos hws]
          have hweq : w = vj := by
            by_contra hne; exact hw (Finset.mem_erase.mpr ⟨hne, hws⟩)
          have hidx : Fin.cast h.1 (Classical.choose (hvert_surj s w hws)) = j := by
            have hi' : Classical.choose (hvert_surj s w hws) = Fin.cast h.1.symm j :=
              hvert_inj s (by rw [Classical.choose_spec (hvert_surj s w hws), hweq])
            exact Fin.ext (by have := congrArg Fin.val hi'; simpa [Fin.val_cast] using this)
          rw [hidx, faceMap_apply_same]
        · rw [dif_neg hws]
    · exact (Finset.notMem_empty _ hs).elim
  obtain ⟨Ht, h0, hface, h1, _⟩ := skeletal_homotopy x₀ (Fintype.card W) (Fintype.card W)
    (fun k hk _ => htriv x₀ k hk) S hclosed
  -- Coordinate restriction of `x : X` to a clique `s`.
  let rest (s : Finset W) (_hs : ∀ w, w ∉ s → (0 : ℝ) = 0) (k : ℕ) (hcard : s.card = k + 1)
      (x : X) (hx : ∀ w, w ∉ s → x.1 w = 0) : Simp k :=
    ⟨fun i => x.1 (vertOf s (Fin.cast hcard.symm i)),
     ⟨fun _ => x.2.1.1 _,
      by
        have hsum := x.2.1.2
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)] at hsum
        have h0s : ∑ w ∈ Finset.univ.filter (fun w => w ∉ s), x.1 w = 0 :=
          Finset.sum_eq_zero fun w hw => hx w (Finset.mem_filter.mp hw).2
        rw [h0s, add_zero, show Finset.univ.filter (· ∈ s) = s by ext w; simp] at hsum
        rw [← hsum]
        refine Finset.sum_bij (fun i _ => vertOf s (Fin.cast hcard.symm i))
          (fun _ _ => hvert_mem s _)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val (hvert_inj s h)))
          (fun w hw => ⟨Fin.cast hcard (Classical.choose (hvert_surj s w hw)), Finset.mem_univ _, by
            rw [show Fin.cast hcard.symm (Fin.cast hcard (Classical.choose (hvert_surj s w hw))) =
              Classical.choose (hvert_surj s w hw) from Fin.ext rfl]
            exact Classical.choose_spec (hvert_surj s w hw)⟩)
          (fun _ _ => rfl)⟩⟩
  have hmem_S : ∀ (k : ℕ) (s : Finset W) (hcard : s.card = k + 1) (hcl : H.IsClique (s : Set W)),
      mkSimp k s hcard hcl ∈ S k := fun k s hcard hcl => by
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨s, by rw [dif_pos ⟨hcard, hcl⟩, Finset.mem_singleton]⟩
  -- Compatibility under inclusion of cliques `s' ⊆ s`!
  have hcompat_sub : ∀ (d : ℕ) (s' s : Finset W) (hcl : H.IsClique (s : Set W))
      (hsub : s' ⊆ s) (hd : s.card - s'.card = d) (hs'_ne : s'.Nonempty)
      (p : unitInterval × X) (hp : ∀ w, w ∉ s' → p.2.1 w = 0),
      Ht (s'.card - 1) (by have := Finset.card_le_univ s'; omega)
        (mkSimp (s'.card - 1) s' (Nat.sub_add_cancel hs'_ne.card_pos).symm
          (fun u hu v hv hne => hcl (hsub hu) (hsub hv) hne))
        (hmem_S _ s' _ (fun u hu v hv hne => hcl (hsub hu) (hsub hv) hne))
        (p.1, rest s' (fun _ _ => rfl) (s'.card - 1) (Nat.sub_add_cancel hs'_ne.card_pos).symm p.2 hp) =
      Ht (s.card - 1) (by have := Finset.card_le_univ s; omega)
        (mkSimp (s.card - 1) s (Nat.sub_add_cancel (hs'_ne.mono hsub).card_pos).symm hcl)
        (hmem_S _ s _ hcl)
        (p.1, rest s (fun _ _ => rfl) (s.card - 1) (Nat.sub_add_cancel (hs'_ne.mono hsub).card_pos).symm p.2
          (fun w hw => hp w fun h => hw (hsub h))) := by
    intro d
    induction d with
    | zero =>
      intro s' s hcl hsub hd _ _ _
      have heq : s' = s := Finset.eq_of_subset_of_card_le hsub (by omega)
      subst heq; rfl
    | succ d' ihd =>
      intro s' s hcl hsub hd hs'_ne p hp
      obtain ⟨w, hws, hws'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : s'.card < s.card)
      let s1 := s.erase w
      have hsub1 : s' ⊆ s1 := fun u hu => Finset.mem_erase.mpr ⟨fun heq => hws' (heq ▸ hu), hsub hu⟩
      have h1_card : s1.card = s.card - 1 := Finset.card_erase_of_mem hws
      have hs_ge2 : 2 ≤ s.card := by have := hs'_ne.card_pos; omega
      have hstep := ihd s' s1 (fun u hu v hv hne => hcl (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) hne)
        hsub1 (by omega) hs'_ne p hp
      rw [hstep]
      -- One step: `s1 = s.erase w` is a single face `j` of `s`!
      obtain ⟨i, hi⟩ := hvert_surj s w hws
      let k := s.card - 2
      have hsk : s.card = k + 2 := by omega
      have hs1k : s1.card = k + 1 := by omega
      let j : Fin (k + 2) := Fin.cast hsk i
      have hface_id : (mkSimp (k + 1) s hsk hcl).comp (faceMap k j) =
          mkSimp k s1 hs1k (fun u hu v hv hne => hcl (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) hne) := by
        -- Same `face_id` check as in `hclosed`: `s.erase (vertOf s (Fin.cast hsk.symm j)) = s1`.
        have hvj : vertOf s (Fin.cast hsk.symm j) = w := by
          have : Fin.cast hsk.symm j = i := Fin.ext rfl
          rw [this, hi]
        ext t u
        change (if hu : u ∈ s then (faceMap k j t).1 (Fin.cast hsk (Classical.choose (hvert_surj s u hu))) else 0) =
               (if hu : u ∈ s1 then t.1 (Fin.cast hs1k (Classical.choose (hvert_surj s1 u hu))) else 0)
        by_cases hu : u ∈ s1
        · rw [dif_pos (Finset.mem_of_mem_erase hu), dif_pos hu]
          have hus : u ∈ s := Finset.mem_of_mem_erase hu
          have hcomp : ∀ a : Fin (k + 1),
              vertOf s1 (Fin.cast hs1k.symm a) = vertOf s (Fin.cast hsk.symm (j.succAbove a)) := fun a => by
            change eW.symm (verts s1 (Fin.cast hs1k.symm a)) = eW.symm (verts s (Fin.cast hsk.symm (j.succAbove a)))
            congr 1
            have hset : (s1.image eW) = (s.image eW).erase (verts s (Fin.cast hsk.symm j)) := by
              ext x; simp only [s1, Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨z, ⟨hzw, hzs⟩, rfl⟩
                exact ⟨fun h => hzw (by have := congrArg eW.symm h; rw [eW.symm_apply_apply] at this; exact this.trans hvj), z, hzs, rfl⟩
              · rintro ⟨hxe, z, hzs, rfl⟩
                exact ⟨z, ⟨fun hz => hxe (by rw [hz, ← hvj]; change eW (eW.symm (verts s (Fin.cast hsk.symm j))) = _; exact eW.apply_symm_apply _), hzs⟩, rfl⟩
            have hf1 : StrictMono (fun a : Fin (k + 1) => verts s1 (Fin.cast hs1k.symm a)) :=
              fun a b hab => (verts s1).strictMono (by simpa using hab)
            have hf2 : StrictMono (fun a : Fin (k + 1) => verts s (Fin.cast hsk.symm (j.succAbove a))) :=
              fun a b hab => (verts s).strictMono (by exact Fin.succAbove_lt_succAbove_iff.mpr hab)
            have hrng : Set.range (fun a : Fin (k + 1) => verts s1 (Fin.cast hs1k.symm a)) =
                Set.range (fun a : Fin (k + 1) => verts s (Fin.cast hsk.symm (j.succAbove a))) := by
              ext x; constructor
              · rintro ⟨a, rfl⟩
                have hmem : verts s1 (Fin.cast hs1k.symm a) ∈ (s.image eW).erase (verts s (Fin.cast hsk.symm j)) := by
                  rw [← hset]; exact Finset.orderEmbOfFin_mem _ _ _
                obtain ⟨hxne, hxmem⟩ := Finset.mem_erase.mp hmem
                have hr : verts s1 (Fin.cast hs1k.symm a) ∈ Set.range (verts s) := by
                  rw [Finset.range_orderEmbOfFin]; exact hxmem
                rcases hr with ⟨b, hb⟩
                have hbj : (Fin.cast hsk b : Fin (k + 2)) ≠ j := fun heq => hxne (by
                  rw [← hb]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val heq))
                obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hbj
                exact ⟨a', by dsimp only; rw [← hb]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val ha')⟩
              · rintro ⟨a, rfl⟩
                have hmem : verts s (Fin.cast hsk.symm (j.succAbove a)) ∈ s1.image eW := by
                  rw [hset, Finset.mem_erase]
                  refine ⟨fun heq => Fin.succAbove_ne j a (by
                    have := (verts s).injective heq; exact Fin.ext (by simpa using congrArg Fin.val this)), Finset.orderEmbOfFin_mem _ _ _⟩
                have hr : verts s (Fin.cast hsk.symm (j.succAbove a)) ∈ Set.range (verts s1) := by
                  rw [Finset.range_orderEmbOfFin]; exact hmem
                rcases hr with ⟨b, hb⟩
                exact ⟨Fin.cast hs1k b, by simpa using hb⟩
            exact congrFun (StrictMono.range_inj hf1 hf2 |>.mp hrng) a
          set a := Fin.cast hs1k (Classical.choose (hvert_surj s1 u hu))
          have hidx : Fin.cast hsk (Classical.choose (hvert_surj s u hus)) = j.succAbove a := by
            have := hcomp a
            rw [show Fin.cast hs1k.symm a = Classical.choose (hvert_surj s1 u hu) from Fin.ext rfl,
                Classical.choose_spec (hvert_surj s1 u hu)] at this
            have hi' : Classical.choose (hvert_surj s u hus) = Fin.cast hsk.symm (j.succAbove a) :=
              hvert_inj s (by rw [Classical.choose_spec (hvert_surj s u hus)]; exact this)
            exact Fin.ext (by have := congrArg Fin.val hi'; simpa [Fin.val_cast] using this)
          rw [hidx, faceMap_apply_succAbove]
        · rw [dif_neg hu]
          by_cases hus : u ∈ s
          · rw [dif_pos hus]
            have huw : u = w := by by_contra hne; exact hu (Finset.mem_erase.mpr ⟨hne, hus⟩)
            have hidx : Fin.cast hsk (Classical.choose (hvert_surj s u hus)) = j := by
              have hi' : Classical.choose (hvert_surj s u hus) = Fin.cast hsk.symm j :=
                hvert_inj s (by rw [Classical.choose_spec (hvert_surj s u hus), huw, ← hi]; rfl)
              exact Fin.ext (by have := congrArg Fin.val hi'; simpa [Fin.val_cast] using this)
            rw [hidx, faceMap_apply_same]
          · rw [dif_neg hus]
      have hf := hface k (by have := Finset.card_le_univ s; omega)
        (mkSimp (k + 1) s hsk hcl) (hmem_S _ s _ hcl) j p.1
        (rest s1 (fun _ _ => rfl) k hs1k p.2 (fun u hu => hp u fun h => hu (hsub1 h)))
      have hrest_face : faceMap k j (rest s1 (fun _ _ => rfl) k hs1k p.2 (fun u hu => hp u fun h => hu (hsub1 h))) =
          rest s (fun _ _ => rfl) (k + 1) hsk p.2 (fun u hu => hp u fun h => hu (hsub h)) := by
        apply Subtype.ext; funext l
        refine Fin.succAboveCases j ?_ ?_ l
        · rw [faceMap_apply_same]
          dsimp only [rest]
          have : vertOf s (Fin.cast hsk.symm j) = w := by
            have : Fin.cast hsk.symm j = i := Fin.ext rfl
            rw [this, hi]
          rw [this, hp w hws']
        · intro a
          rw [faceMap_apply_succAbove]
          dsimp only [rest]
          have hcomp : vertOf s1 (Fin.cast hs1k.symm a) = vertOf s (Fin.cast hsk.symm (j.succAbove a)) := by
            change eW.symm (verts s1 (Fin.cast hs1k.symm a)) = eW.symm (verts s (Fin.cast hsk.symm (j.succAbove a)))
            congr 1
            have hvj : vertOf s (Fin.cast hsk.symm j) = w := by
              have : Fin.cast hsk.symm j = i := Fin.ext rfl
              rw [this, hi]
            have hset : (s1.image eW) = (s.image eW).erase (verts s (Fin.cast hsk.symm j)) := by
              ext x; simp only [s1, Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨z, ⟨hzw, hzs⟩, rfl⟩
                exact ⟨fun h => hzw (by have := congrArg eW.symm h; rw [eW.symm_apply_apply] at this; exact this.trans hvj), z, hzs, rfl⟩
              · rintro ⟨hxe, z, hzs, rfl⟩
                exact ⟨z, ⟨fun hz => hxe (by rw [hz, ← hvj]; change eW (eW.symm (verts s (Fin.cast hsk.symm j))) = _; exact eW.apply_symm_apply _), hzs⟩, rfl⟩
            have hf1 : StrictMono (fun a : Fin (k + 1) => verts s1 (Fin.cast hs1k.symm a)) :=
              fun a b hab => (verts s1).strictMono (by simpa using hab)
            have hf2 : StrictMono (fun a : Fin (k + 1) => verts s (Fin.cast hsk.symm (j.succAbove a))) :=
              fun a b hab => (verts s).strictMono (by exact Fin.succAbove_lt_succAbove_iff.mpr hab)
            have hrng : Set.range (fun a : Fin (k + 1) => verts s1 (Fin.cast hs1k.symm a)) =
                Set.range (fun a : Fin (k + 1) => verts s (Fin.cast hsk.symm (j.succAbove a))) := by
              ext x; constructor
              · rintro ⟨a', rfl⟩
                have hmem : verts s1 (Fin.cast hs1k.symm a') ∈ (s.image eW).erase (verts s (Fin.cast hsk.symm j)) := by
                  rw [← hset]; exact Finset.orderEmbOfFin_mem _ _ _
                obtain ⟨hxne, hxmem⟩ := Finset.mem_erase.mp hmem
                have hr : verts s1 (Fin.cast hs1k.symm a') ∈ Set.range (verts s) := by
                  rw [Finset.range_orderEmbOfFin]; exact hxmem
                rcases hr with ⟨b, hb⟩
                have hbj : (Fin.cast hsk b : Fin (k + 2)) ≠ j := fun heq => hxne (by
                  rw [← hb]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val heq))
                obtain ⟨a'', ha''⟩ := Fin.exists_succAbove_eq hbj
                exact ⟨a'', by dsimp only; rw [← hb]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val ha'')⟩
              · rintro ⟨a', rfl⟩
                have hmem : verts s (Fin.cast hsk.symm (j.succAbove a')) ∈ s1.image eW := by
                  rw [hset, Finset.mem_erase]
                  refine ⟨fun heq => Fin.succAbove_ne j a' (by
                    have := (verts s).injective heq; exact Fin.ext (by simpa using congrArg Fin.val this)), Finset.orderEmbOfFin_mem _ _ _⟩
                have hr : verts s (Fin.cast hsk.symm (j.succAbove a')) ∈ Set.range (verts s1) := by
                  rw [Finset.range_orderEmbOfFin]; exact hmem
                rcases hr with ⟨b, hb⟩
                exact ⟨Fin.cast hs1k b, by simpa using hb⟩
            exact congrFun (StrictMono.range_inj hf1 hf2 |>.mp hrng) a
          rw [hcomp]
      rw [hrest_face] at hf
      have hcongr : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ Fintype.card W) (hk₂ : k₂ ≤ Fintype.card W)
          (hkeq : k₁ = k₂) (τ₁ : C(Simp k₁, X)) (τ₂ : C(Simp k₂, X))
          (hτ₁ : τ₁ ∈ S k₁) (hτ₂ : τ₂ ∈ S k₂) (hteq : hkeq ▸ τ₁ = τ₂) (u₁ : Simp k₁) (u₂ : Simp k₂)
          (hueq : hkeq ▸ u₁ = u₂),
          Ht k₁ hk₁ τ₁ hτ₁ (p.1, u₁) = Ht k₂ hk₂ τ₂ hτ₂ (p.1, u₂) := by
        rintro _ _ _ _ rfl _ _ _ _ rfl _ _ rfl; rfl
      have h1_eq : s1.card - 1 = k := by omega
      have h2_eq : s.card - 1 = k + 1 := by omega
      have hs1cl : H.IsClique (s1 : Set W) :=
        fun u hu v hv hne => hcl (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) hne
      have hL : Ht (s1.card - 1) (by have := Finset.card_le_univ s1; omega)
          (mkSimp (s1.card - 1) s1 (Nat.sub_add_cancel (hs'_ne.mono hsub1).card_pos).symm hs1cl) (hmem_S _ s1 _ hs1cl)
          (p.1, rest s1 (fun _ _ => rfl) (s1.card - 1) (Nat.sub_add_cancel (hs'_ne.mono hsub1).card_pos).symm p.2
            (fun u hu => hp u fun h => hu (hsub1 h))) =
          Ht k (by have := Finset.card_le_univ s; omega)
            ((mkSimp (k + 1) s hsk hcl).comp (faceMap k j)) (hclosed k _ (hmem_S _ s _ hcl) j)
            (p.1, rest s1 (fun _ _ => rfl) k hs1k p.2 (fun u hu => hp u fun h => hu (hsub1 h))) := by
        have hmk : ∀ (m₁ m₂ : ℕ) (hm₁ : s1.card = m₁ + 1) (hm₂ : s1.card = m₂ + 1)
            (h1m : m₁ ≤ Fintype.card W) (h2m : m₂ ≤ Fintype.card W),
            Ht m₁ h1m (mkSimp m₁ s1 hm₁ hs1cl) (hmem_S m₁ s1 hm₁ hs1cl)
              (p.1, rest s1 (fun _ _ => rfl) m₁ hm₁ p.2 (fun u hu => hp u fun h => hu (hsub1 h))) =
            Ht m₂ h2m (mkSimp m₂ s1 hm₂ hs1cl) (hmem_S m₂ s1 hm₂ hs1cl)
              (p.1, rest s1 (fun _ _ => rfl) m₂ hm₂ p.2 (fun u hu => hp u fun h => hu (hsub1 h))) := by
          intro m₁ m₂ hm₁ hm₂ _ _
          have heq : m₁ = m₂ := by omega
          subst heq; rfl
        have hswap_face : ∀ (τ₁ τ₂ : C(Simp k, X)) (h₁ : τ₁ ∈ S k) (h₂ : τ₂ ∈ S k), τ₁ = τ₂ →
            Ht k (by have := Finset.card_le_univ s1; omega) τ₁ h₁
              (p.1, rest s1 (fun _ _ => rfl) k hs1k p.2 (fun u hu => hp u fun h => hu (hsub1 h))) =
            Ht k (by have := Finset.card_le_univ s; omega) τ₂ h₂
              (p.1, rest s1 (fun _ _ => rfl) k hs1k p.2 (fun u hu => hp u fun h => hu (hsub1 h))) := by
          rintro _ _ _ _ rfl; rfl
        exact (hmk (s1.card - 1) k _ hs1k _ _).trans (hswap_face _ _ _ _ hface_id.symm)
      have hR : Ht (s.card - 1) (by have := Finset.card_le_univ s; omega)
          (mkSimp (s.card - 1) s (Nat.sub_add_cancel (hs'_ne.mono hsub).card_pos).symm hcl) (hmem_S _ s _ hcl)
          (p.1, rest s (fun _ _ => rfl) (s.card - 1) (Nat.sub_add_cancel (hs'_ne.mono hsub).card_pos).symm p.2
            (fun u hu => hp u fun h => hu (hsub h))) =
          Ht (k + 1) (by have := Finset.card_le_univ s; omega)
            (mkSimp (k + 1) s hsk hcl) (hmem_S _ s _ hcl)
            (p.1, rest s (fun _ _ => rfl) (k + 1) hsk p.2 (fun u hu => hp u fun h => hu (hsub h))) := by
        have hmk : ∀ (m₁ m₂ : ℕ) (hm₁ : s.card = m₁ + 1) (hm₂ : s.card = m₂ + 1)
            (h1m : m₁ ≤ Fintype.card W) (h2m : m₂ ≤ Fintype.card W),
            Ht m₁ h1m (mkSimp m₁ s hm₁ hcl) (hmem_S m₁ s hm₁ hcl)
              (p.1, rest s (fun _ _ => rfl) m₁ hm₁ p.2 (fun u hu => hp u fun h => hu (hsub h))) =
            Ht m₂ h2m (mkSimp m₂ s hm₂ hcl) (hmem_S m₂ s hm₂ hcl)
              (p.1, rest s (fun _ _ => rfl) m₂ hm₂ p.2 (fun u hu => hp u fun h => hu (hsub h))) := by
          intro m₁ m₂ hm₁ hm₂ _ _
          have heq : m₁ = m₂ := by omega
          subst heq; rfl
        exact hmk (s.card - 1) (k + 1) _ hsk _ _
      exact hL.trans (hf.symm.trans hR.symm)
  -- Assemble the global contraction `Φ : C(unitInterval × X, X)`!
  let supp (x : X) : Finset W := Finset.univ.filter (fun w => 0 < x.1 w)
  have hsupp_ne : ∀ x : X, (supp x).Nonempty := fun x => by
    by_contra he; simp only [Finset.not_nonempty_iff_eq_empty] at he
    have hall : ∀ w : W, x.1 w = 0 := fun w => by
      have hnot : w ∉ supp x := by rw [he]; simp
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (x.2.1.1 w)
    have hsum := x.2.1.2; simp [hall] at hsum
  have hsupp_cl : ∀ x : X, H.IsClique ((supp x) : Set W) := fun x v hv w hw hvw => by
    exact x.2.2 v w hvw (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2
  have hsupp_zero : ∀ x : X, ∀ w, w ∉ supp x → x.1 w = 0 := fun x w hw => by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw
    exact le_antisymm hw (x.2.1.1 w)
  let Φfun (p : unitInterval × X) : X :=
    let s := supp p.2
    Ht (s.card - 1) (by have := Finset.card_le_univ s; omega)
      (mkSimp (s.card - 1) s (Nat.sub_add_cancel (hsupp_ne p.2).card_pos).symm (hsupp_cl p.2))
      (hmem_S _ s _ (hsupp_cl p.2))
      (p.1, rest s (fun _ _ => rfl) (s.card - 1) (Nat.sub_add_cancel (hsupp_ne p.2).card_pos).symm p.2
        (hsupp_zero p.2))
  have hΦ_cont : Continuous Φfun := by
    let idx := {s : Finset W // s.Nonempty ∧ H.IsClique (s : Set W)}
    let C (a : idx) : Set (unitInterval × X) := {p | ∀ w, w ∉ a.1 → p.2.1 w = 0}
    have hclosed_C : ∀ a : idx, IsClosed (C a) := fun a => by
      have hclosed_C_eq : C a = ⋂ w : {w : W // w ∉ a.1}, {p : unitInterval × X | p.2.1 w.1 = 0} := by
        ext p; simp [C]
      rw [hclosed_C_eq]
      exact isClosed_iInter fun w =>
        isClosed_eq ((continuous_apply w.1).comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have hcov : ⋃ a : idx, C a = Set.univ := Set.eq_univ_of_forall fun p =>
      Set.mem_iUnion.mpr ⟨⟨supp p.2, hsupp_ne p.2, hsupp_cl p.2⟩, hsupp_zero p.2⟩
    have hcont_C : ∀ a : idx, ContinuousOn Φfun (C a) := fun a => by
      rw [continuousOn_iff_continuous_domRestrict]
      let hcard := (Nat.sub_add_cancel a.2.1.card_pos).symm
      have heq : (C a).domRestrict Φfun = fun p : C a =>
          Ht (a.1.card - 1) (by have := Finset.card_le_univ a.1; omega)
            (mkSimp (a.1.card - 1) a.1 hcard a.2.2) (hmem_S _ a.1 _ a.2.2)
            (p.1.1, rest a.1 (fun _ _ => rfl) (a.1.card - 1) hcard p.1.2 p.2) := by
        funext p; rw [Set.domRestrict_apply]
        have hsub : supp p.1.2 ⊆ a.1 := fun w hw => by
          by_contra hnot
          have := p.2 w hnot
          linarith [(Finset.mem_filter.mp hw).2]
        exact hcompat_sub (a.1.card - (supp p.1.2).card) (supp p.1.2) a.1 a.2.2 hsub rfl
          (hsupp_ne p.1.2) p.1 (hsupp_zero p.1.2)
      rw [heq]
      exact (Ht (a.1.card - 1) _ _ _).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_induced_rng.mpr (continuous_pi fun i =>
            (continuous_apply (vertOf a.1 (Fin.cast hcard.symm i))).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    have hrew : Φfun ⁻¹' s = ⋃ a : idx, C a ∩ Φfun ⁻¹' s := by
      rw [← Set.iUnion_inter, hcov, Set.univ_inter]
    rw [hrew]
    exact isClosed_iUnion_of_finite fun a => (hcont_C a).preimage_isClosed_of_isClosed (hclosed_C a) hs
  have hΦ0 : ∀ x : X, Φfun (0, x) = x := fun x => by
    dsimp only [Φfun]
    rw [h0]
    apply Subtype.ext; funext w
    change (if hw : w ∈ supp x then x.1 (vertOf (supp x) _) else 0) = x.1 w
    split_ifs with hw
    · have := Classical.choose_spec (hvert_surj (supp x) w hw)
      exact congrArg x.1 this
    · exact (hsupp_zero x w hw).symm
  have hΦ1 : ∀ x : X, Φfun (1, x) = x₀ := fun x => by
    dsimp only [Φfun]
    exact h1 _ _ (by have := Finset.card_le_univ (supp x); omega) _ _ _
  have hhom : ContinuousMap.Homotopic (ContinuousMap.id X) (ContinuousMap.const X x₀) :=
    ⟨{ toFun := Φfun
       continuous_toFun := hΦ_cont
       map_zero_left := hΦ0
       map_one_left := hΦ1 }⟩
  exact (contractible_iff_id_nullhomotopic X).mpr ⟨x₀, hhom⟩

end MainTheorem

end MO361723H3

/-- Verified solution to `OMA.R_mo_361723_R1.H3`: a simply connected acyclic finite clique
    realization is contractible (Hurewicz vanishing + Whitehead skeletal contraction). -/
theorem OMA.solution : OMA.R_mo_361723_R1.H3 := by
  intro W _ H hsc hzero
  haveI : SimplyConnectedSpace ↥(OMA.S_mo_361723.cliqueRealization H) := hsc
  exact MO361723H3.whitehead_contractible H (fun x₀ k hk f =>
    MO361723H3.hurewicz_vanishing x₀ hzero k hk f)
