import OMAReductions.R_mo_365710_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_365710

namespace OMA.P_mo_365710_R1_H2

section PBW

variable (K : Type) [Field K] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤]

/-- Dimension of the finite-dimensional Lie algebra. -/
noncomputable abbrev dimL : ℕ := Module.finrank K 𝔤

/-- Fixed finite basis of the Lie algebra. -/
noncomputable abbrev lBasis : Module.Basis (Fin (dimL K 𝔤)) K 𝔤 := Module.finBasis K 𝔤

/-- Structure constants of the Lie algebra in lBasis. -/
noncomputable def sc (i j k : Fin (dimL K 𝔤)) : K :=
  (lBasis K 𝔤).repr ⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆ k

private lemma bracket_eq_sum (i j : Fin (dimL K 𝔤)) :
    ⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆ = ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • lBasis K 𝔤 k := by
  exact ((lBasis K 𝔤).sum_repr ⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆).symm

private lemma sc_self (i k : Fin (dimL K 𝔤)) : sc K 𝔤 i i k = 0 := by
  simp [sc]

private lemma sc_skew (i j k : Fin (dimL K 𝔤)) : sc K 𝔤 i j k = -sc K 𝔤 j i k := by
  rw [sc, ← lie_skew (lBasis K 𝔤 i) (lBasis K 𝔤 j), map_neg, Finsupp.neg_apply, sc]

private lemma sc_jacobi (i j k l : Fin (dimL K 𝔤)) :
    ∑ m : Fin (dimL K 𝔤),
      (sc K 𝔤 i j m * sc K 𝔤 m k l +
       sc K 𝔤 j k m * sc K 𝔤 m i l +
       sc K 𝔤 k i m * sc K 𝔤 m j l) = 0 := by
  have hjac : ⁅⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆, lBasis K 𝔤 k⁆ +
      ⁅⁅lBasis K 𝔤 j, lBasis K 𝔤 k⁆, lBasis K 𝔤 i⁆ +
      ⁅⁅lBasis K 𝔤 k, lBasis K 𝔤 i⁆, lBasis K 𝔤 j⁆ = 0 := by
    have h0 := lie_jacobi (lBasis K 𝔤 i) (lBasis K 𝔤 j) (lBasis K 𝔤 k)
    have h1 : ⁅lBasis K 𝔤 i, ⁅lBasis K 𝔤 j, lBasis K 𝔤 k⁆⁆ =
        -⁅⁅lBasis K 𝔤 j, lBasis K 𝔤 k⁆, lBasis K 𝔤 i⁆ := by rw [lie_skew]
    have h2 : ⁅lBasis K 𝔤 j, ⁅lBasis K 𝔤 k, lBasis K 𝔤 i⁆⁆ =
        -⁅⁅lBasis K 𝔤 k, lBasis K 𝔤 i⁆, lBasis K 𝔤 j⁆ := by rw [lie_skew]
    have h3 : ⁅lBasis K 𝔤 k, ⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆⁆ =
        -⁅⁅lBasis K 𝔤 i, lBasis K 𝔤 j⁆, lBasis K 𝔤 k⁆ := by rw [lie_skew]
    rw [h1, h2, h3] at h0
    have hneg := congrArg Neg.neg h0
    simpa [add_comm, add_left_comm, add_assoc] using hneg
  have hterm : ∀ a b d : Fin (dimL K 𝔤),
      (lBasis K 𝔤).repr ⁅⁅lBasis K 𝔤 a, lBasis K 𝔤 b⁆, lBasis K 𝔤 d⁆ l =
      ∑ m : Fin (dimL K 𝔤), sc K 𝔤 a b m * sc K 𝔤 m d l := by
    intro a b d
    rw [bracket_eq_sum K 𝔤 a b, sum_lie, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rfl
  have hrep := congrArg (fun x => (lBasis K 𝔤).repr x l) hjac
  rw [map_add, map_add, map_zero, Finsupp.add_apply, Finsupp.add_apply, Finsupp.zero_apply,
    hterm i j k, hterm j k i, hterm k i j] at hrep
  simpa [Finset.sum_add_distrib] using hrep

/-! ### Birkhoff-Witt Lie algebra action on MvPolynomial -/

/-- Total degree of a finitely supported exponent vector. -/
def mdeg {N : ℕ} (α : Fin N →₀ ℕ) : ℕ := ∑ i : Fin N, α i

/-- Polynomial has total degree at most d. -/
def hasDegLe {N : ℕ} (d : ℕ) (p : MvPolynomial (Fin N) K) : Prop :=
  ∀ β ∈ p.support, mdeg β ≤ d

private lemma hasDegLe_mono {N d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {p : MvPolynomial (Fin N) K}
    (hp : hasDegLe K d₁ p) : hasDegLe K d₂ p :=
  fun β hβ => le_trans (hp β hβ) h

private lemma hasDegLe_zero {N d : ℕ} : hasDegLe K d (0 : MvPolynomial (Fin N) K) := by
  intro β hβ; simp at hβ

private lemma hasDegLe_add {N d : ℕ} {p q : MvPolynomial (Fin N) K}
    (hp : hasDegLe K d p) (hq : hasDegLe K d q) : hasDegLe K d (p + q) := by
  intro β hβ
  rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h | h
  · exact hp β h
  · exact hq β h

private lemma hasDegLe_sub {N d : ℕ} {p q : MvPolynomial (Fin N) K}
    (hp : hasDegLe K d p) (hq : hasDegLe K d q) : hasDegLe K d (p - q) := by
  intro β hβ
  rcases Finset.mem_union.mp (Finsupp.support_sub hβ) with h | h
  · exact hp β h
  · exact hq β h

private lemma hasDegLe_smul {N d : ℕ} (a : K) {p : MvPolynomial (Fin N) K}
    (hp : hasDegLe K d p) : hasDegLe K d (a • p) :=
  fun β hβ => hp β (Finsupp.support_smul hβ)

private lemma hasDegLe_sum {N d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) K)
    (hf : ∀ x ∈ s, hasDegLe K d (f x)) : hasDegLe K d (∑ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simp [hasDegLe_zero]
  | @insert x s' hx ih =>
    rw [Finset.sum_insert hx]
    exact hasDegLe_add K (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

private lemma hasDegLe_monomial {N d : ℕ} {α : Fin N →₀ ℕ} (a : K) (h : mdeg α ≤ d) :
    hasDegLe K d (MvPolynomial.monomial α a) := by
  intro β hβ
  have hba : β = α := by
    have hmem : β ∈ (Finsupp.single α a).support := hβ
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
  exact hba ▸ h

/-- Minimum index in the support of a nonzero exponent vector. -/
noncomputable def minSupp {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) : Fin N :=
  α.support.min' (Finsupp.support_nonempty_iff.mpr h)

private lemma minSupp_mem {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) :
    minSupp α h ∈ α.support :=
  Finset.min'_mem _ _

private lemma minSupp_pos {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) :
    0 < α (minSupp α h) :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (minSupp_mem α h))

private lemma minSupp_le {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) (j : Fin N) (hj : α j ≠ 0) :
    minSupp α h ≤ j :=
  Finset.min'_le _ j (Finsupp.mem_support_iff.mpr hj)

private lemma eq_zero_of_lt_minSupp {N : ℕ} (α : Fin N →₀ ℕ) (h : α ≠ 0) (j : Fin N)
    (hj : j < minSupp α h) : α j = 0 := by
  by_contra hne
  exact not_le_of_gt hj (minSupp_le α h j hne)

private lemma mdeg_add_single {N : ℕ} (α : Fin N →₀ ℕ) (i : Fin N) :
    mdeg (α + Finsupp.single i 1) = mdeg α + 1 := by
  simp [mdeg, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]

private lemma mdeg_sub_single {N : ℕ} (α : Fin N →₀ ℕ) (i : Fin N) (hi : 0 < α i) :
    mdeg (α - Finsupp.single i 1) + 1 = mdeg α := by
  have h : α = (α - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; omega
    · omega
  conv_rhs => rw [h]
  rw [mdeg_add_single]

private lemma add_single_sub_single {N : ℕ} (α : Fin N →₀ ℕ) (i : Fin N) (hi : 0 < α i) :
    α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
  ext j
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with hji
  · subst hji; omega
  · omega

private lemma minSupp_add_single_of_le {N : ℕ} (α : Fin N →₀ ℕ) (j : Fin N)
    (hj : ∀ t : Fin N, t < j → α t = 0) :
    ∃ hne : α + Finsupp.single j 1 ≠ 0, minSupp (α + Finsupp.single j 1) hne = j := by
  have hne : α + Finsupp.single j 1 ≠ 0 := by
    intro h0
    have := congrArg (fun f : Fin N →₀ ℕ => f j) h0
    simp at this
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · apply minSupp_le
    simp
  · by_contra hlt
    push Not at hlt
    have hpos := minSupp_pos (α + Finsupp.single j 1) hne
    have h1 := hj (minSupp (α + Finsupp.single j 1) hne) hlt
    have hne' : minSupp (α + Finsupp.single j 1) hne ≠ j := ne_of_lt hlt
    simp [Finsupp.add_apply, h1, Finsupp.single_eq_of_ne hne'] at hpos

/-- Birkhoff-Witt action on monomials, defined by structural recursion on degree bound d. -/
noncomputable def actMon :
    ∀ _d : ℕ, Fin (dimL K 𝔤) → (Fin (dimL K 𝔤) →₀ ℕ) → MvPolynomial (Fin (dimL K 𝔤)) K
  | 0, i, α => MvPolynomial.monomial (α + Finsupp.single i 1) 1
  | d + 1, i, α =>
    if h : α ≠ 0 then
      let j := minSupp α h
      if j < i then
        let α' := α - Finsupp.single j 1
        let q := actMon d i α'
        let R := q - MvPolynomial.monomial (α' + Finsupp.single i 1) 1
        MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
          (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon d j β) +
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon d k α'
      else MvPolynomial.monomial (α + Finsupp.single i 1) 1
    else MvPolynomial.monomial (α + Finsupp.single i 1) 1

private lemma actMon_sub_deg :
    ∀ (d : ℕ) (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ), mdeg α ≤ d →
      hasDegLe K (mdeg α)
        (actMon K 𝔤 d i α - MvPolynomial.monomial (α + Finsupp.single i 1) 1) ∧
      hasDegLe K (mdeg α + 1) (actMon K 𝔤 d i α)
  | 0, i, α, _ => by
    simp only [actMon, sub_self]
    exact ⟨hasDegLe_zero K, hasDegLe_monomial K 1 (by rw [mdeg_add_single])⟩
  | d + 1, i, α, hα => by
    have hlead : hasDegLe K (mdeg α + 1) (MvPolynomial.monomial (α + Finsupp.single i 1) 1) :=
      hasDegLe_monomial K 1 (by rw [mdeg_add_single])
    unfold actMon
    dsimp only
    split_ifs with h hlt
    · let j := minSupp α h
      let α' := α - Finsupp.single j 1
      let q := actMon K 𝔤 d i α'
      let R := q - MvPolynomial.monomial (α' + Finsupp.single i 1) 1
      have hα'_deg : mdeg α' + 1 = mdeg α := mdeg_sub_single α j (minSupp_pos α h)
      have hα'_le : mdeg α' ≤ d := by omega
      have hR_deg : hasDegLe K (mdeg α') R := (actMon_sub_deg d i α' hα'_le).1
      have hsum1 : hasDegLe K (mdeg α)
          (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) := by
        apply hasDegLe_sum
        intro β hβ
        have hβ_le : mdeg β ≤ mdeg α' := hR_deg β hβ
        apply hasDegLe_smul
        exact hasDegLe_mono K (by omega) (actMon_sub_deg d j β (le_trans hβ_le hα'_le)).2
      have hsum2 : hasDegLe K (mdeg α)
          (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α') := by
        apply hasDegLe_sum
        intro k _
        apply hasDegLe_smul
        exact hasDegLe_mono K (by omega) (actMon_sub_deg d k α' hα'_le).2
      have hrem : hasDegLe K (mdeg α)
          ((∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α') :=
        hasDegLe_add K hsum1 hsum2
      refine ⟨?_, ?_⟩
      · have heq : (MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
            (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α') -
            MvPolynomial.monomial (α + Finsupp.single i 1) 1 =
            (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α' := by abel
        change hasDegLe K (mdeg α)
          ((MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
            (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α') -
            MvPolynomial.monomial (α + Finsupp.single i 1) 1)
        rw [heq]
        exact hrem
      · change hasDegLe K (mdeg α + 1)
          (MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
            (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 d j β) +
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α')
        rw [add_assoc]
        exact hasDegLe_add K hlead (hasDegLe_mono K (Nat.le_succ _) hrem)
    · simp only [sub_self]
      exact ⟨hasDegLe_zero K, hlead⟩
    · simp only [sub_self]
      exact ⟨hasDegLe_zero K, hlead⟩

private lemma actMon_succ_eq :
    ∀ (d : ℕ) (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ), mdeg α ≤ d →
      actMon K 𝔤 (d + 1) i α = actMon K 𝔤 d i α
  | 0, i, α, hα => by
    have hα0 : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [mdeg] at hα
      simp; omega
    simp [actMon, hα0]
  | d + 1, i, α, hα => by
    conv_lhs => unfold actMon
    conv_rhs => unfold actMon
    dsimp only
    split_ifs with h hlt
    · let j := minSupp α h
      let α' := α - Finsupp.single j 1
      have hα'_deg : mdeg α' + 1 = mdeg α := mdeg_sub_single α j (minSupp_pos α h)
      have hα'_le : mdeg α' ≤ d := by omega
      have hq : actMon K 𝔤 (d + 1) i α' = actMon K 𝔤 d i α' := actMon_succ_eq d i α' hα'_le
      have hR_deg : hasDegLe K (mdeg α')
          (actMon K 𝔤 d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) :=
        (actMon_sub_deg K 𝔤 d i α' hα'_le).1
      change MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
          (∑ β ∈ (actMon K 𝔤 (d + 1) i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1).support,
            MvPolynomial.coeff β (actMon K 𝔤 (d + 1) i α' -
              MvPolynomial.monomial (α' + Finsupp.single i 1) 1) • actMon K 𝔤 (d + 1) j β) +
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 (d + 1) k α' =
        MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
          (∑ β ∈ (actMon K 𝔤 d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1).support,
            MvPolynomial.coeff β (actMon K 𝔤 d i α' -
              MvPolynomial.monomial (α' + Finsupp.single i 1) 1) • actMon K 𝔤 d j β) +
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 d k α'
      rw [hq]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro β hβ
        rw [actMon_succ_eq d j β (le_trans (hR_deg β hβ) hα'_le)]
      · apply Finset.sum_congr rfl
        intro k _
        rw [actMon_succ_eq d k α' hα'_le]
    · rfl
    · rfl

private lemma actMon_eq_of_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (i : Fin (dimL K 𝔤))
    (α : Fin (dimL K 𝔤) →₀ ℕ) (hα : mdeg α ≤ d₁) :
    actMon K 𝔤 d₂ i α = actMon K 𝔤 d₁ i α := by
  induction h with
  | refl => rfl
  | @step m hle ih =>
    rw [actMon_succ_eq K 𝔤 m i α (le_trans hα hle), ih]

/-- K-linear operator corresponding to basis element e_i on MvPolynomial (Fin N) K. -/
noncomputable def bwOp (i : Fin (dimL K 𝔤)) : Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K) :=
  { toFun := fun p => ∑ α ∈ p.support, MvPolynomial.coeff α p • actMon K 𝔤 (mdeg α) i α
    map_add' := fun p q => by
      have h1 : ∑ α ∈ (p + q).support,
          MvPolynomial.coeff α (p + q) • actMon K 𝔤 (mdeg α) i α =
          ∑ α ∈ p.support ∪ q.support,
            MvPolynomial.coeff α (p + q) • actMon K 𝔤 (mdeg α) i α := by
        apply Finset.sum_subset MvPolynomial.support_add
        intro α _ hnot
        have h0 : MvPolynomial.coeff α (p + q) = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      have h2 : ∑ α ∈ p.support, MvPolynomial.coeff α p • actMon K 𝔤 (mdeg α) i α =
          ∑ α ∈ p.support ∪ q.support, MvPolynomial.coeff α p • actMon K 𝔤 (mdeg α) i α := by
        apply Finset.sum_subset Finset.subset_union_left
        intro α _ hnot
        have h0 : MvPolynomial.coeff α p = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      have h3 : ∑ α ∈ q.support, MvPolynomial.coeff α q • actMon K 𝔤 (mdeg α) i α =
          ∑ α ∈ p.support ∪ q.support, MvPolynomial.coeff α q • actMon K 𝔤 (mdeg α) i α := by
        apply Finset.sum_subset Finset.subset_union_right
        intro α _ hnot
        have h0 : MvPolynomial.coeff α q = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      rw [h1, h2, h3, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro α _
      rw [MvPolynomial.coeff_add, add_smul]
    map_smul' := fun c p => by
      simp only [RingHom.id_apply]
      have hsub : (c • p).support ⊆ p.support := Finsupp.support_smul
      have h1 : ∑ α ∈ (c • p).support,
          MvPolynomial.coeff α (c • p) • actMon K 𝔤 (mdeg α) i α =
          ∑ α ∈ p.support, MvPolynomial.coeff α (c • p) • actMon K 𝔤 (mdeg α) i α := by
        apply Finset.sum_subset hsub
        intro α _ hnot
        have h0 : MvPolynomial.coeff α (c • p) = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      rw [h1, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul] }

private lemma bwOp_monomial (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ) :
    bwOp K 𝔤 i (MvPolynomial.monomial α 1) = actMon K 𝔤 (mdeg α) i α := by
  classical
  change ∑ β ∈ (MvPolynomial.monomial α (1 : K)).support,
    MvPolynomial.coeff β (MvPolynomial.monomial α 1) • actMon K 𝔤 (mdeg β) i β = _
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl, one_smul]

private lemma bwOp_apply_eq_sum (i : Fin (dimL K 𝔤)) (p : MvPolynomial (Fin (dimL K 𝔤)) K) :
    bwOp K 𝔤 i p = ∑ α ∈ p.support, MvPolynomial.coeff α p • bwOp K 𝔤 i (MvPolynomial.monomial α 1) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  have h1 : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
      MvPolynomial.coeff α p • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]

private lemma bwOp_monomial_le (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ)
    (h : ∀ t : Fin (dimL K 𝔤), t < i → α t = 0) :
    bwOp K 𝔤 i (MvPolynomial.monomial α 1) = MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
  rw [bwOp_monomial]
  cases hm : mdeg α with
  | zero => simp [actMon]
  | succ d =>
    unfold actMon
    dsimp only
    split_ifs with hne hlt
    · exfalso
      have hpos := minSupp_pos α hne
      have h0 := h (minSupp α hne) hlt
      omega
    · rfl
    · rfl

private lemma bwOp_monomial_gt (i : Fin (dimL K 𝔤)) (α : Fin (dimL K 𝔤) →₀ ℕ)
    (h : α ≠ 0) (hlt : minSupp α h < i) :
    bwOp K 𝔤 i (MvPolynomial.monomial α 1) =
      bwOp K 𝔤 (minSupp α h) (bwOp K 𝔤 i (MvPolynomial.monomial (α - Finsupp.single (minSupp α h) 1) 1)) +
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i (minSupp α h) k •
        bwOp K 𝔤 k (MvPolynomial.monomial (α - Finsupp.single (minSupp α h) 1) 1) := by
  let j := minSupp α h
  let α' := α - Finsupp.single j 1
  have hα'_deg : mdeg α' + 1 = mdeg α := mdeg_sub_single α j (minSupp_pos α h)
  rw [bwOp_monomial, ← hα'_deg]
  unfold actMon
  dsimp only
  rw [dif_pos h, if_pos hlt]
  have hq : actMon K 𝔤 (mdeg α') i α' = bwOp K 𝔤 i (MvPolynomial.monomial α' 1) :=
    (bwOp_monomial K 𝔤 i α').symm
  let R := actMon K 𝔤 (mdeg α') i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1
  have hR_deg : hasDegLe K (mdeg α') R := (actMon_sub_deg K 𝔤 (mdeg α') i α' le_rfl).1
  have hlead_op : bwOp K 𝔤 j (MvPolynomial.monomial (α' + Finsupp.single i 1) 1) =
      MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
    rw [bwOp_monomial_le K 𝔤 j (α' + Finsupp.single i 1)]
    · congr 1
      rw [add_right_comm, add_single_sub_single α j (minSupp_pos α h)]
    · intro t ht
      have ht_α : α t = 0 := eq_zero_of_lt_minSupp α h t ht
      have hti : t ≠ i := ne_of_lt (lt_trans ht hlt)
      simp [α', Finsupp.add_apply, Finsupp.tsub_apply, ht_α, Finsupp.single_eq_of_ne hti]
  have hsplit : bwOp K 𝔤 i (MvPolynomial.monomial α' 1) =
      MvPolynomial.monomial (α' + Finsupp.single i 1) 1 + R := by
    dsimp only [R]; rw [← hq]; abel
  have hR_op : bwOp K 𝔤 j R = ∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 (mdeg α') j β := by
    rw [bwOp_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [bwOp_monomial, actMon_eq_of_le K 𝔤 (hR_deg β hβ) j β le_rfl]
  have hsum_k : (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 (mdeg α') k α') =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α' 1) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [bwOp_monomial]
  change MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
      (∑ β ∈ R.support, MvPolynomial.coeff β R • actMon K 𝔤 (mdeg α') j β) +
      (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • actMon K 𝔤 (mdeg α') k α') =
    bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)) +
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α' 1)
  rw [hsplit, map_add, hlead_op, hR_op, hsum_k]

private lemma bwOp_comm_monomial :
    ∀ (d : ℕ) (α : Fin (dimL K 𝔤) →₀ ℕ), mdeg α ≤ d → ∀ (i j : Fin (dimL K 𝔤)),
      bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) -
        bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1) := by
  have hcase1 : ∀ (α : Fin (dimL K 𝔤) →₀ ℕ) (i j : Fin (dimL K 𝔤)),
      j < i → (∀ t : Fin (dimL K 𝔤), t < j → α t = 0) →
      bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) -
        bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1) := by
    intro α i j hji hle
    rw [bwOp_monomial_le K 𝔤 j α hle]
    rcases minSupp_add_single_of_le α j hle with ⟨hne, hmin⟩
    have hlt : minSupp (α + Finsupp.single j 1) hne < i := hmin.symm ▸ hji
    rw [bwOp_monomial_gt K 𝔤 i (α + Finsupp.single j 1) hne hlt]
    have hsub : α + Finsupp.single j 1 - Finsupp.single (minSupp (α + Finsupp.single j 1) hne) 1 = α := by
      rw [hmin]
      ext t; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    rw [hsub, hmin]
    abel
  intro d
  induction d with
  | zero =>
    intro α hα i j
    have hα0 : α = 0 := by
      ext t
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      simp only [mdeg] at hα
      simp; omega
    subst hα0
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact hcase1 0 i j hji (fun _ _ => rfl)
    · simp [sc_self]
    · have h := hcase1 0 j i hij (fun _ _ => rfl)
      have hneg := congrArg Neg.neg h
      have hsc : -(∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • bwOp K 𝔤 k (MvPolynomial.monomial 0 1)) =
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial 0 1) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [sc_skew K 𝔤 i j k, neg_smul]
      rw [neg_sub, hsc] at hneg
      exact hneg
  | succ d ih =>
    have ih_poly : ∀ (p : MvPolynomial (Fin (dimL K 𝔤)) K), hasDegLe K d p →
        ∀ (a b : Fin (dimL K 𝔤)),
          bwOp K 𝔤 a (bwOp K 𝔤 b p) - bwOp K 𝔤 b (bwOp K 𝔤 a p) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 a b k • bwOp K 𝔤 k p := by
      intro p hp a b
      conv_lhs => rw [MvPolynomial.as_sum p]
      conv_rhs => rw [MvPolynomial.as_sum p]
      simp only [map_sum]
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ β ∈ p.support,
          bwOp K 𝔤 a (bwOp K 𝔤 b (MvPolynomial.monomial β (MvPolynomial.coeff β p))) -
            bwOp K 𝔤 b (bwOp K 𝔤 a (MvPolynomial.monomial β (MvPolynomial.coeff β p))) =
          MvPolynomial.coeff β p •
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 a b k • bwOp K 𝔤 k (MvPolynomial.monomial β 1) := by
        intro β hβ
        have hm : MvPolynomial.monomial β (MvPolynomial.coeff β p) =
            MvPolynomial.coeff β p • MvPolynomial.monomial β 1 := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hm, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ih β (hp β hβ) a b]
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro β _
      have hm : MvPolynomial.monomial β (MvPolynomial.coeff β p) =
          MvPolynomial.coeff β p • MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, smul_comm]
    have hlt_case : ∀ (α : Fin (dimL K 𝔤) →₀ ℕ), mdeg α ≤ d + 1 →
        ∀ (i j : Fin (dimL K 𝔤)), j < i →
          bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) -
            bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1) := by
      intro α hα i j hji
      by_cases hle : ∀ t : Fin (dimL K 𝔤), t < j → α t = 0
      · exact hcase1 α i j hji hle
      · push Not at hle
        rcases hle with ⟨t₀, ht₀_lt, ht₀_ne⟩
        have hne : α ≠ 0 := fun h0 => ht₀_ne (by simp [h0])
        let m := minSupp α hne
        have hm_lt_j : m < j := lt_of_le_of_lt (minSupp_le α hne t₀ ht₀_ne) ht₀_lt
        have hm_lt_i : m < i := lt_trans hm_lt_j hji
        let α' := α - Finsupp.single m 1
        have hα'_deg : mdeg α' + 1 = mdeg α := mdeg_sub_single α m (minSupp_pos α hne)
        have hα'_le : mdeg α' ≤ d := by omega
        have hm_le_α' : ∀ t : Fin (dimL K 𝔤), t < m → α' t = 0 := by
          intro t ht
          have h0 := eq_zero_of_lt_minSupp α hne t ht
          simp [α', Finsupp.tsub_apply, h0]
        -- Helper: for any a, b > m, commute op a past op m on (op b (monomial α' 1))
        have hstep_ab : ∀ (a b : Fin (dimL K 𝔤)), m < a → m < b →
            bwOp K 𝔤 a (bwOp K 𝔤 m (bwOp K 𝔤 b (MvPolynomial.monomial α' 1))) -
              bwOp K 𝔤 m (bwOp K 𝔤 a (bwOp K 𝔤 b (MvPolynomial.monomial α' 1))) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 a m k • bwOp K 𝔤 k (bwOp K 𝔤 b (MvPolynomial.monomial α' 1)) := by
          intro a b hma hmb
          let R := bwOp K 𝔤 b (MvPolynomial.monomial α' 1) -
            MvPolynomial.monomial (α' + Finsupp.single b 1) 1
          have hR_deg : hasDegLe K d R := by
            dsimp only [R]
            rw [bwOp_monomial]
            exact hasDegLe_mono K hα'_le (actMon_sub_deg K 𝔤 (mdeg α') b α' le_rfl).1
          have hsplit : bwOp K 𝔤 b (MvPolynomial.monomial α' 1) =
              MvPolynomial.monomial (α' + Finsupp.single b 1) 1 + R := by dsimp only [R]; abel
          have hlead_c : bwOp K 𝔤 a (bwOp K 𝔤 m (MvPolynomial.monomial (α' + Finsupp.single b 1) 1)) -
              bwOp K 𝔤 m (bwOp K 𝔤 a (MvPolynomial.monomial (α' + Finsupp.single b 1) 1)) =
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 a m k •
                bwOp K 𝔤 k (MvPolynomial.monomial (α' + Finsupp.single b 1) 1) := by
            apply hcase1 (α' + Finsupp.single b 1) a m hma
            intro t ht
            have htb : t ≠ b := ne_of_lt (lt_trans ht hmb)
            simp [Finsupp.add_apply, hm_le_α' t ht, Finsupp.single_eq_of_ne htb]
          have hR_c := ih_poly R hR_deg a m
          rw [hsplit]
          simp only [map_add, smul_add, Finset.sum_add_distrib]
          rw [← hlead_c, ← hR_c]
          abel
        -- Expand op i (op j (monomial α 1)) using bwOp_monomial_gt
        have h_jα : bwOp K 𝔤 j (MvPolynomial.monomial α 1) =
            bwOp K 𝔤 m (bwOp K 𝔤 j (MvPolynomial.monomial α' 1)) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (MvPolynomial.monomial α' 1) :=
          bwOp_monomial_gt K 𝔤 j α hne hm_lt_j
        have h_iα : bwOp K 𝔤 i (MvPolynomial.monomial α 1) =
            bwOp K 𝔤 m (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (MvPolynomial.monomial α' 1) :=
          bwOp_monomial_gt K 𝔤 i α hne hm_lt_i
        have h_ij := hstep_ab i j hm_lt_i hm_lt_j
        have h_ji := hstep_ab j i hm_lt_j hm_lt_i
        have h_ih_ij := ih α' hα'_le i j
        have h_m_eq : bwOp K 𝔤 m (MvPolynomial.monomial α' 1) = MvPolynomial.monomial α 1 := by
          rw [bwOp_monomial_le K 𝔤 m α' hm_le_α', add_single_sub_single α m (minSupp_pos α hne)]
        -- Compute LHS step by step!
        have hL1 : bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) =
            bwOp K 𝔤 m (bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) +
              (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 i (bwOp K 𝔤 k (MvPolynomial.monomial α' 1)) := by
          rw [h_jα, map_add, map_sum]
          have h1 : bwOp K 𝔤 i (bwOp K 𝔤 m (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) =
              bwOp K 𝔤 m (bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) +
                ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (bwOp K 𝔤 j (MvPolynomial.monomial α' 1)) := by
            rw [← h_ij]; abel
          rw [h1]
          congr 1
          apply Finset.sum_congr rfl
          intro k _; rw [map_smul]
        have hL2 : bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
            bwOp K 𝔤 m (bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) +
              (∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 j (bwOp K 𝔤 k (MvPolynomial.monomial α' 1)) := by
          rw [h_iα, map_add, map_sum]
          have h1 : bwOp K 𝔤 j (bwOp K 𝔤 m (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) =
              bwOp K 𝔤 m (bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) +
                ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)) := by
            rw [← h_ji]; abel
          rw [h1]
          congr 1
          apply Finset.sum_congr rfl
          intro k _; rw [map_smul]
        have hdiff_m : bwOp K 𝔤 m (bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) -
            bwOp K 𝔤 m (bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k •
              bwOp K 𝔤 m (bwOp K 𝔤 k (MvPolynomial.monomial α' 1)) := by
          rw [← map_sub, h_ih_ij, map_sum]
          apply Finset.sum_congr rfl
          intro k _; rw [map_smul]
        have hdiff_im : (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) -
            (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 j (bwOp K 𝔤 k (MvPolynomial.monomial α' 1))) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k •
              ∑ l : Fin (dimL K 𝔤), sc K 𝔤 k j l • bwOp K 𝔤 l (MvPolynomial.monomial α' 1) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [← smul_sub, ih α' hα'_le k j]
        have hdiff_jm : (∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 i (bwOp K 𝔤 k (MvPolynomial.monomial α' 1))) -
            (∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (bwOp K 𝔤 i (MvPolynomial.monomial α' 1))) =
            ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k •
              ∑ l : Fin (dimL K 𝔤), sc K 𝔤 i k l • bwOp K 𝔤 l (MvPolynomial.monomial α' 1) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [← smul_sub, ih α' hα'_le i k]
        -- Also express RHS using ih on (k, m) and h_m_eq!
        have hR_exp : (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1)) =
            (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 m (bwOp K 𝔤 k (MvPolynomial.monomial α' 1))) +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k •
                ∑ l : Fin (dimL K 𝔤), sc K 𝔤 k m l • bwOp K 𝔤 l (MvPolynomial.monomial α' 1) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [← smul_add, ← h_m_eq]
          congr 1
          have hkm := ih α' hα'_le k m
          rw [← hkm]; abel
        have hcomb : bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α 1)) -
            bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α 1)) =
            (bwOp K 𝔤 m (bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) -
              bwOp K 𝔤 m (bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)))) +
            ((∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 k (bwOp K 𝔤 j (MvPolynomial.monomial α' 1))) -
              (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i m k • bwOp K 𝔤 j (bwOp K 𝔤 k (MvPolynomial.monomial α' 1)))) +
            ((∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 i (bwOp K 𝔤 k (MvPolynomial.monomial α' 1))) -
              (∑ k : Fin (dimL K 𝔤), sc K 𝔤 j m k • bwOp K 𝔤 k (bwOp K 𝔤 i (MvPolynomial.monomial α' 1)))) := by
          rw [hL1, hL2]; abel
        rw [hcomb, hdiff_m, hdiff_im, hdiff_jm, hR_exp, add_assoc]
        congr 1
        -- Now prove the double sum identity from sc_jacobi!
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k l => (sc K 𝔤 i m k * sc K 𝔤 k j l) • bwOp K 𝔤 l (MvPolynomial.monomial α' 1))]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k l => (sc K 𝔤 j m k * sc K 𝔤 i k l) • bwOp K 𝔤 l (MvPolynomial.monomial α' 1))]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun k l => (sc K 𝔤 i j k * sc K 𝔤 k m l) • bwOp K 𝔤 l (MvPolynomial.monomial α' 1))]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]
        congr 1
        have hjac := sc_jacobi K 𝔤 i j m l
        have hterm_eq : ∀ k : Fin (dimL K 𝔤),
            sc K 𝔤 i j k * sc K 𝔤 k m l -
              (sc K 𝔤 i m k * sc K 𝔤 k j l + sc K 𝔤 j m k * sc K 𝔤 i k l) =
            sc K 𝔤 i j k * sc K 𝔤 k m l + sc K 𝔤 j m k * sc K 𝔤 k i l + sc K 𝔤 m i k * sc K 𝔤 k j l := by
          intro k
          rw [sc_skew K 𝔤 m i k, sc_skew K 𝔤 k i l]
          ring
        have hsub0 : ∑ k : Fin (dimL K 𝔤), (sc K 𝔤 i j k * sc K 𝔤 k m l -
            (sc K 𝔤 i m k * sc K 𝔤 k j l + sc K 𝔤 j m k * sc K 𝔤 i k l)) = 0 := by
          rw [Finset.sum_congr rfl fun k _ => hterm_eq k]
          exact hjac
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsub0
        exact (sub_eq_zero.mp hsub0).symm
    intro α hα i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact hlt_case α hα i j hji
    · simp [sc_self]
    · have h := hlt_case α hα j i hij
      have hneg := congrArg Neg.neg h
      have hsc : -(∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • bwOp K 𝔤 k (MvPolynomial.monomial α 1)) =
          ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • bwOp K 𝔤 k (MvPolynomial.monomial α 1) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [sc_skew K 𝔤 i j k, neg_smul]
      rw [neg_sub, hsc] at hneg
      exact hneg

/-- The Birkhoff-Witt Lie algebra morphism 𝔤 →ₗ⁅K⁆ End_K(MvPolynomial (Fin N) K). -/
noncomputable def bwLieHom :
    letI : LieRing (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) := LieRing.ofAssociativeRing
    letI : LieAlgebra K (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) :=
      LieAlgebra.ofAssociativeAlgebra
    𝔤 →ₗ⁅K⁆ Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K) :=
  letI : LieRing (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) :=
    LieAlgebra.ofAssociativeAlgebra
  { toLinearMap := (lBasis K 𝔤).constr K (bwOp K 𝔤)
    map_lie' := fun {x y} => by
      change ((lBasis K 𝔤).constr K (bwOp K 𝔤)) ⁅x, y⁆ =
        ⁅((lBasis K 𝔤).constr K (bwOp K 𝔤)) x, ((lBasis K 𝔤).constr K (bwOp K 𝔤)) y⁆
      have hx : x = ∑ i : Fin (dimL K 𝔤), (lBasis K 𝔤).repr x i • lBasis K 𝔤 i :=
        ((lBasis K 𝔤).sum_repr x).symm
      have hy : y = ∑ j : Fin (dimL K 𝔤), (lBasis K 𝔤).repr y j • lBasis K 𝔤 j :=
        ((lBasis K 𝔤).sum_repr y).symm
      rw [hx, hy]
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
        Module.Basis.constr_basis]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [bracket_eq_sum K 𝔤 i j, map_sum]
      apply LinearMap.ext
      intro p
      rw [MvPolynomial.as_sum p]
      simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
        Module.Basis.constr_basis]
      apply Finset.sum_congr rfl
      intro α _
      change (∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k •
          bwOp K 𝔤 k (MvPolynomial.monomial α (MvPolynomial.coeff α p))) =
        bwOp K 𝔤 i (bwOp K 𝔤 j (MvPolynomial.monomial α (MvPolynomial.coeff α p))) -
          bwOp K 𝔤 j (bwOp K 𝔤 i (MvPolynomial.monomial α (MvPolynomial.coeff α p)))
      have hm : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
          MvPolynomial.coeff α p • MvPolynomial.monomial α 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm]
      simp only [map_smul]
      rw [← smul_sub, bwOp_comm_monomial K 𝔤 (mdeg α) α le_rfl i j, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_comm] }

/-- Lifted algebra representation U(𝔤) →ₐ[K] End_K(MvPolynomial (Fin N) K). -/
noncomputable def bwRep :
    UniversalEnvelopingAlgebra K 𝔤 →ₐ[K] Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K) :=
  letI : LieRing (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) :=
    LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift K (bwLieHom K 𝔤)

/-- Basis generator u_i = ι(e_i) in U(𝔤). -/
noncomputable def ug (i : Fin (dimL K 𝔤)) : UniversalEnvelopingAlgebra K 𝔤 :=
  UniversalEnvelopingAlgebra.ι K (lBasis K 𝔤 i)

private lemma bwRep_ug (i : Fin (dimL K 𝔤)) : bwRep K 𝔤 (ug K 𝔤 i) = bwOp K 𝔤 i := by
  let _ : LieRing (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Module.End K (MvPolynomial (Fin (dimL K 𝔤)) K)) :=
    LieAlgebra.ofAssociativeAlgebra
  change (UniversalEnvelopingAlgebra.lift K (bwLieHom K 𝔤))
    (UniversalEnvelopingAlgebra.ι K (lBasis K 𝔤 i)) = bwOp K 𝔤 i
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change ((lBasis K 𝔤).constr K (bwOp K 𝔤)) (lBasis K 𝔤 i) = bwOp K 𝔤 i
  exact Module.Basis.constr_basis (lBasis K 𝔤) K (bwOp K 𝔤) i

private lemma ug_comm (i j : Fin (dimL K 𝔤)) :
    ug K 𝔤 i * ug K 𝔤 j - ug K 𝔤 j * ug K 𝔤 i =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • ug K 𝔤 k := by
  let _ : LieRing (UniversalEnvelopingAlgebra K 𝔤) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (UniversalEnvelopingAlgebra K 𝔤) := LieAlgebra.ofAssociativeAlgebra
  have h := (UniversalEnvelopingAlgebra.ι K (L := 𝔤)).map_lie (lBasis K 𝔤 i) (lBasis K 𝔤 j)
  rw [bracket_eq_sum K 𝔤 i j, map_sum] at h
  have h2 : ∑ k : Fin (dimL K 𝔤), (UniversalEnvelopingAlgebra.ι K) (sc K 𝔤 i j k • lBasis K 𝔤 k) =
      ∑ k : Fin (dimL K 𝔤), sc K 𝔤 i j k • ug K 𝔤 k := by
    apply Finset.sum_congr rfl; intro k _; simp [ug]
  rw [h2] at h
  exact h.symm

/-! ### Ordered PBW monomials, linear independence, filtration, domain, Ore -/

/-- Ordered PBW monomial u_0^{α_0} * ... * u_{k-1}^{α_{k-1}}. -/
noncomputable def umonAux (α : Fin (dimL K 𝔤) → ℕ) :
    ∀ k ≤ dimL K 𝔤, UniversalEnvelopingAlgebra K 𝔤
  | 0, _ => 1
  | k + 1, hk =>
      umonAux α k (Nat.le_of_succ_le hk) * ug K 𝔤 ⟨k, hk⟩ ^ α ⟨k, hk⟩

/-- Ordered PBW monomial u^α in U(𝔤). -/
noncomputable def umon (α : Fin (dimL K 𝔤) → ℕ) : UniversalEnvelopingAlgebra K 𝔤 :=
  umonAux K 𝔤 α (dimL K 𝔤) le_rfl

private lemma bwRep_ug_pow_monomial_le (i : Fin (dimL K 𝔤)) (m : ℕ)
    (α : Fin (dimL K 𝔤) →₀ ℕ) (h : ∀ t : Fin (dimL K 𝔤), t < i → α t = 0) :
    bwRep K 𝔤 (ug K 𝔤 i ^ m) (MvPolynomial.monomial α 1) =
      MvPolynomial.monomial (α + Finsupp.single i m) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, bwRep_ug, bwOp_monomial_le]
    · congr 1; rw [add_assoc, ← Finsupp.single_add]
    · intro t ht
      simp [Finsupp.add_apply, h t ht, Finsupp.single_eq_of_ne (ne_of_lt ht)]

private lemma bwRep_umonAux (α : Fin (dimL K 𝔤) → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ dimL K 𝔤) (γ : Fin (dimL K 𝔤) →₀ ℕ),
      (∀ t : Fin (dimL K 𝔤), t.1 < k → γ t = 0) →
      bwRep K 𝔤 (umonAux K 𝔤 α k hk) (MvPolynomial.monomial γ 1) =
        MvPolynomial.monomial
          (γ + ∑ j ∈ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < k),
            Finsupp.single j (α j)) 1
  | 0, _, γ, _ => by simp [umonAux]
  | k + 1, hk, γ, hγ => by
    rw [umonAux, map_mul, Module.End.mul_apply]
    have hγ' : ∀ t : Fin (dimL K 𝔤), t < ⟨k, hk⟩ → γ t = 0 :=
      fun t ht => hγ t (Nat.lt_succ_of_lt ht)
    rw [bwRep_ug_pow_monomial_le K 𝔤 ⟨k, hk⟩ (α ⟨k, hk⟩) γ hγ']
    have hγ_next : ∀ t : Fin (dimL K 𝔤), t.1 < k →
        (γ + Finsupp.single (⟨k, hk⟩ : Fin (dimL K 𝔤)) (α ⟨k, hk⟩)) t = 0 := by
      intro t ht
      have hne : t ≠ ⟨k, hk⟩ := fun h => Nat.ne_of_lt ht (congrArg Fin.val h)
      simp [Finsupp.add_apply, hγ t (Nat.lt_succ_of_lt ht), Finsupp.single_eq_of_ne hne]
    rw [bwRep_umonAux α k (Nat.le_of_succ_le hk) _ hγ_next]
    congr 1
    have hfilt : Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin (dimL K 𝔤)) ∉ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < k) := by
      simp
    rw [hfilt, Finset.sum_insert hnot, add_assoc]

private lemma bwRep_umon_one (α : Fin (dimL K 𝔤) → ℕ) :
    bwRep K 𝔤 (umon K 𝔤 α) 1 = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  have h1 : (1 : MvPolynomial (Fin (dimL K 𝔤)) K) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, umon, bwRep_umonAux K 𝔤 α (dimL K 𝔤) le_rfl 0 (fun _ _ => rfl), zero_add]
  have hfilt : Finset.univ.filter (fun j : Fin (dimL K 𝔤) => j.1 < dimL K 𝔤) = Finset.univ := by
    ext j; simp
  rw [hfilt]
  apply congrArg (fun x => MvPolynomial.monomial x (1 : K))
  ext j
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma linearIndependent_umon :
    LinearIndependent K (umon K 𝔤) := by
  rw [linearIndependent_iff]
  intro l hl
  ext α
  have h1 : bwRep K 𝔤 (Finsupp.linearCombination K (umon K 𝔤) l) 1 = 0 := by
    rw [hl, map_zero, LinearMap.zero_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply] at h1
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α)) h1
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  have hterm : ∀ β ∈ l.support,
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm α) (bwRep K 𝔤 (l β • umon K 𝔤 β) 1) =
      if β = α then l α else 0 := by
    intro β _
    rw [map_smul, LinearMap.smul_apply, bwRep_umon_one, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases hba : β = α
    · subst hba; simp
    · have hne : Finsupp.equivFunOnFinite.symm β ≠ Finsupp.equivFunOnFinite.symm α :=
        fun h => hba (Finsupp.equivFunOnFinite.symm.injective h)
      simp [hba, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  by_cases hmem : α ∈ l.support
  · simpa [hmem] using hcoeff
  · exact Finsupp.notMem_support_iff.mp hmem

/-- Total degree of a PBW exponent vector. -/
def udeg {N : ℕ} (α : Fin N → ℕ) : ℕ := ∑ i : Fin N, α i

/-- Filtration submodule U_d spanned by PBW monomials of degree ≤ d. -/
noncomputable def uFilt (d : ℕ) : Submodule K (UniversalEnvelopingAlgebra K 𝔤) :=
  Submodule.span K { a | ∃ α, udeg α ≤ d ∧ a = umon K 𝔤 α }

private lemma umon_mem_uFilt {α : Fin (dimL K 𝔤) → ℕ} {d : ℕ} (h : udeg α ≤ d) :
    umon K 𝔤 α ∈ uFilt K 𝔤 d :=
  Submodule.subset_span ⟨α, h, rfl⟩

private lemma uFilt_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    uFilt K 𝔤 d₁ ≤ uFilt K 𝔤 d₂ := by
  apply Submodule.span_mono
  rintro a ⟨α, hdeg, rfl⟩
  exact ⟨α, le_trans hdeg h, rfl⟩

private lemma umonAux_zero : ∀ (k : ℕ) (hk : k ≤ dimL K 𝔤), umonAux K 𝔤 0 k hk = 1
  | 0, _ => rfl
  | k + 1, hk => by simp [umonAux, umonAux_zero k (Nat.le_of_succ_le hk)]

private lemma umon_zero : umon K 𝔤 0 = 1 := umonAux_zero K 𝔤 (dimL K 𝔤) le_rfl

private lemma one_mem_uFilt (d : ℕ) : (1 : UniversalEnvelopingAlgebra K 𝔤) ∈ uFilt K 𝔤 d := by
  rw [← umon_zero K 𝔤]
  exact umon_mem_uFilt K 𝔤 (by simp [udeg])

private lemma umonAux_single (i : Fin (dimL K 𝔤)) :
    ∀ (k : ℕ) (hk : k ≤ dimL K 𝔤),
      umonAux K 𝔤 (Pi.single i 1) k hk = if i.1 < k then ug K 𝔤 i else 1
  | 0, _ => by simp [umonAux]
  | k + 1, hk => by
    rw [umonAux, umonAux_single i k (Nat.le_of_succ_le hk)]
    by_cases h : i = ⟨k, hk⟩
    · subst h; simp
    · have hne : (⟨k, hk⟩ : Fin (dimL K 𝔤)) ≠ i := fun h' => h h'.symm
      have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by
        have h1 : i.1 ≠ k := fun h' => h (Fin.ext h')
        omega
      simp [Pi.single_eq_of_ne hne, hlt]

private lemma umon_single (i : Fin (dimL K 𝔤)) : umon K 𝔤 (Pi.single i 1) = ug K 𝔤 i := by
  simpa [umon, i.2] using umonAux_single K 𝔤 i (dimL K 𝔤) le_rfl

private lemma ug_mem_uFilt (i : Fin (dimL K 𝔤)) : ug K 𝔤 i ∈ uFilt K 𝔤 1 := by
  rw [← umon_single K 𝔤 i]
  exact umon_mem_uFilt K 𝔤 (by simp [udeg])

private lemma umonAux_mul_ug_of_ge (α : Fin (dimL K 𝔤) → ℕ) (i : Fin (dimL K 𝔤)) :
    ∀ (k : ℕ) (hk : k ≤ dimL K 𝔤),
      (∀ j : Fin (dimL K 𝔤), i.1 < j.1 → j.1 < k → α j = 0) →
      umonAux K 𝔤 α k hk * ug K 𝔤 i =
        if i.1 < k then umonAux K 𝔤 (α + Pi.single i 1) k hk
        else umonAux K 𝔤 α k hk * ug K 𝔤 i
  | 0, _, _ => by simp [umonAux]
  | k + 1, hk, hzero => by
    by_cases hlt : i.1 < k + 1
    · rw [if_pos hlt]
      by_cases heq : i = ⟨k, hk⟩
      · subst heq
        simp only [umonAux, Pi.add_apply, Pi.single_eq_same, pow_succ, mul_assoc]
        congr 1
        have hcongr : ∀ (m : ℕ) (hm : m ≤ dimL K 𝔤), m ≤ k →
            umonAux K 𝔤 (α + Pi.single ⟨k, hk⟩ 1) m hm = umonAux K 𝔤 α m hm := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro hm hmk
            have hne : (⟨m, hm⟩ : Fin (dimL K 𝔤)) ≠ ⟨k, hk⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [umonAux, Pi.single_eq_of_ne hne, ihm (Nat.le_of_succ_le hm) (by omega)]
        rw [hcongr k (Nat.le_of_succ_le hk) le_rfl]
      · have hik : i.1 < k := by
          have : i.1 ≠ k := fun h => heq (Fin.ext h)
          omega
        have hαk : α ⟨k, hk⟩ = 0 := hzero ⟨k, hk⟩ hik (Nat.lt_succ_self k)
        have hne : (⟨k, hk⟩ : Fin (dimL K 𝔤)) ≠ i := fun h => heq h.symm
        simp only [umonAux, hαk, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero, pow_zero, mul_one]
        have ih := umonAux_mul_ug_of_ge α i k (Nat.le_of_succ_le hk)
          (fun j hj1 hj2 => hzero j hj1 (Nat.lt_succ_of_lt hj2))
        simpa [hik] using ih
    · rw [if_neg hlt]

private lemma udeg_add {N : ℕ} (α β : Fin N → ℕ) : udeg (α + β) = udeg α + udeg β := by
  simp [udeg, Pi.add_apply, Finset.sum_add_distrib]

/-- Commuting ug i to the right of a PBW monomial umon α produces umon (α + single i 1) plus lower degree. -/
private lemma umon_mul_ug_sub_mem :
    ∀ (d : ℕ) (α : Fin (dimL K 𝔤) → ℕ), udeg α ≤ d → ∀ (i : Fin (dimL K 𝔤)),
      umon K 𝔤 α * ug K 𝔤 i - umon K 𝔤 (α + Pi.single i 1) ∈ uFilt K 𝔤 d := by
  intro d
  induction d with
  | zero =>
    intro α hα i
    have hα0 : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [udeg] at hα; simp only [Pi.zero_apply]; omega
    subst hα0
    rw [umon_zero, one_mul, zero_add, umon_single, sub_self]
    exact zero_mem _
  | succ d ih =>
    -- First show right multiplication by ug j sends uFilt d into uFilt (d + 1)
    have hmul_uFilt_d : ∀ (a : UniversalEnvelopingAlgebra K 𝔤) (j : Fin (dimL K 𝔤)),
        a ∈ uFilt K 𝔤 d → a * ug K 𝔤 j ∈ uFilt K 𝔤 (d + 1) := by
      intro a j ha
      induction ha using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨β, hβ, rfl⟩
        have hsub := ih β hβ j
        have hlead : umon K 𝔤 (β + Pi.single j 1) ∈ uFilt K 𝔤 (d + 1) := by
          apply umon_mem_uFilt
          have hs1 : udeg (Pi.single j 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
          rw [udeg_add, hs1]; omega
        have : umon K 𝔤 β * ug K 𝔤 j =
            (umon K 𝔤 β * ug K 𝔤 j - umon K 𝔤 (β + Pi.single j 1)) +
              umon K 𝔤 (β + Pi.single j 1) := by abel
        rw [this]
        exact add_mem (uFilt_mono K 𝔤 (Nat.le_succ d) hsub) hlead
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    -- Now prove the claim for all α with udeg α ≤ d + 1 by downward induction on i (or induction on max index > i)!
    have haux : ∀ (s : ℕ) (α : Fin (dimL K 𝔤) → ℕ), udeg α ≤ d + 1 →
        ∀ (i : Fin (dimL K 𝔤)),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => i.1 < j.1), α j) = s →
          umon K 𝔤 α * ug K 𝔤 i - umon K 𝔤 (α + Pi.single i 1) ∈ uFilt K 𝔤 (d + 1) := by
      intro s
      induction s with
      | zero =>
        intro α _ i hs
        have hzero : ∀ j : Fin (dimL K 𝔤), i.1 < j.1 → j.1 < dimL K 𝔤 → α j = 0 := by
          intro j hj _
          have hmem : j ∈ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => i.1 < j.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) hmem
          omega
        have heq := umonAux_mul_ug_of_ge K 𝔤 α i (dimL K 𝔤) le_rfl hzero
        rw [if_pos i.2] at heq
        change umonAux K 𝔤 α (dimL K 𝔤) le_rfl * ug K 𝔤 i -
            umonAux K 𝔤 (α + Pi.single i 1) (dimL K 𝔤) le_rfl ∈ uFilt K 𝔤 (d + 1)
        rw [heq, sub_self]
        exact zero_mem _
      | succ s ihs =>
        intro α hα i hs
        -- Pick the LARGEST index j > i with α j > 0!
        let T := Finset.univ.filter (fun j : Fin (dimL K 𝔤) => i.1 < j.1 ∧ 0 < α j)
        have hT : T.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (dimL K 𝔤) => i.1 < j.1), α j = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            by_contra hne
            have hmem : j ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, Nat.pos_of_ne_zero hne⟩
            rw [hemp] at hmem; simp at hmem
          omega
        let j := T.max' hT
        have hj_mem : j ∈ T := Finset.max'_mem T hT
        have hj_gt : i.1 < j.1 := (Finset.mem_filter.mp hj_mem).2.1
        have hj_pos : 0 < α j := (Finset.mem_filter.mp hj_mem).2.2
        have hgt_j_zero : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 → α t = 0 := by
          intro t ht _
          by_contra hne
          have htm : t ∈ T := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_trans hj_gt ht, Nat.pos_of_ne_zero hne⟩
          have hle := Finset.le_max' T t htm
          exact not_le_of_gt ht hle
        let α' : Fin (dimL K 𝔤) → ℕ := Function.update α j (α j - 1)
        have hα_eq : α' + Pi.single j 1 = α := by
          ext t
          by_cases ht : t = j
          · subst ht; simp [α']; omega
          · simp [α', Function.update_of_ne ht, Pi.single_eq_of_ne ht]
        have hα'_deg : udeg α' ≤ d := by
          have h1 : udeg α = udeg α' + 1 := by
            conv_lhs => rw [← hα_eq]
            rw [udeg_add]; simp [udeg]
          omega
        have hα'_gt_j : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 → α' t = 0 := by
          intro t ht htr
          have hne : t ≠ j := fun h => Nat.ne_of_gt ht (congrArg Fin.val h)
          simp [α', Function.update_of_ne hne, hgt_j_zero t ht htr]
        have hsplit_α : umon K 𝔤 α = umon K 𝔤 α' * ug K 𝔤 j := by
          have := umonAux_mul_ug_of_ge K 𝔤 α' j (dimL K 𝔤) le_rfl hα'_gt_j
          rw [if_pos j.2, hα_eq] at this
          exact this.symm
        have hsplit_αi : umon K 𝔤 (α + Pi.single i 1) =
            umon K 𝔤 (α' + Pi.single i 1) * ug K 𝔤 j := by
          have hzero' : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 →
              ((α' + Pi.single i 1 : Fin (dimL K 𝔤) → ℕ) t) = 0 := by
            intro t ht htr
            have hti : t ≠ i := fun h => by
              have := congrArg Fin.val h; omega
            simp [Pi.add_apply, hα'_gt_j t ht htr, Pi.single_eq_of_ne hti]
          have := umonAux_mul_ug_of_ge K 𝔤 (α' + Pi.single i 1) j (dimL K 𝔤) le_rfl hzero'
          rw [if_pos j.2, add_right_comm, hα_eq] at this
          exact this.symm
        have hcomm_ji : ug K 𝔤 j * ug K 𝔤 i =
            ug K 𝔤 i * ug K 𝔤 j + ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • ug K 𝔤 k := by
          rw [← ug_comm K 𝔤 j i]; abel
        -- Rewrite umon α * ug i - umon (α + single i 1):
        have hterm1 : (umon K 𝔤 α' * ug K 𝔤 i - umon K 𝔤 (α' + Pi.single i 1)) * ug K 𝔤 j ∈
            uFilt K 𝔤 (d + 1) :=
          hmul_uFilt_d _ j (ih α' hα'_deg i)
        have hterm2 : ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • (umon K 𝔤 α' * ug K 𝔤 k) ∈
            uFilt K 𝔤 (d + 1) := by
          apply Submodule.sum_mem
          intro k _
          apply Submodule.smul_mem
          exact hmul_uFilt_d (umon K 𝔤 α') k (umon_mem_uFilt K 𝔤 hα'_deg)
        have hid : umon K 𝔤 α * ug K 𝔤 i - umon K 𝔤 (α + Pi.single i 1) =
            (umon K 𝔤 α' * ug K 𝔤 i - umon K 𝔤 (α' + Pi.single i 1)) * ug K 𝔤 j +
              ∑ k : Fin (dimL K 𝔤), sc K 𝔤 j i k • (umon K 𝔤 α' * ug K 𝔤 k) := by
          rw [hsplit_α, hsplit_αi, mul_assoc, hcomm_ji, mul_add, Finset.mul_sum]
          have hsmul : ∀ k : Fin (dimL K 𝔤),
              umon K 𝔤 α' * (sc K 𝔤 j i k • ug K 𝔤 k) =
                sc K 𝔤 j i k • (umon K 𝔤 α' * ug K 𝔤 k) := fun k => by rw [mul_smul_comm]
          rw [Finset.sum_congr rfl fun k _ => hsmul k, sub_mul, ← mul_assoc]
          abel
        rw [hid]
        exact add_mem hterm1 hterm2
    intro α hα i
    exact haux _ α hα i rfl

private lemma uFilt_mul_ug_mem {d : ℕ} {a : UniversalEnvelopingAlgebra K 𝔤}
    (ha : a ∈ uFilt K 𝔤 d) (i : Fin (dimL K 𝔤)) : a * ug K 𝔤 i ∈ uFilt K 𝔤 (d + 1) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, hα, rfl⟩
    have hsub := umon_mul_ug_sub_mem K 𝔤 d α hα i
    have hlead : umon K 𝔤 (α + Pi.single i 1) ∈ uFilt K 𝔤 (d + 1) := by
      apply umon_mem_uFilt
      have hs1 : udeg (Pi.single i 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
      rw [udeg_add, hs1]; omega
    have : umon K 𝔤 α * ug K 𝔤 i =
        (umon K 𝔤 α * ug K 𝔤 i - umon K 𝔤 (α + Pi.single i 1)) +
          umon K 𝔤 (α + Pi.single i 1) := by abel
    rw [this]
    exact add_mem (uFilt_mono K 𝔤 (Nat.le_succ d) hsub) hlead
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma umon_mul_sub_mem (α β : Fin (dimL K 𝔤) → ℕ) :
    umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) ∈ uFilt K 𝔤 (udeg α + udeg β - 1) ∧
    (udeg α + udeg β = 0 → umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) = 0) := by
  have haux : ∀ (m : ℕ) (β : Fin (dimL K 𝔤) → ℕ), udeg β = m →
      umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) ∈ uFilt K 𝔤 (udeg α + m - 1) ∧
      (udeg α + m = 0 → umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) = 0) := by
    intro m
    induction m with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := by
        ext j
        have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [udeg] at hβ; simp only [Pi.zero_apply]; omega
      subst hβ0
      simp [umon_zero]
    | succ m ih =>
      intro β hβ
      let T := Finset.univ.filter (fun j : Fin (dimL K 𝔤) => 0 < β j)
      have hT : T.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : udeg β = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          by_contra hne
          have hmem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
          rw [hemp] at hmem; simp at hmem
        omega
      let j := T.max' hT
      have hj_pos : 0 < β j := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
      let β' := Function.update β j (β j - 1)
      have hβ_eq : β' + Pi.single j 1 = β := by
        ext t
        by_cases ht : t = j
        · subst ht; simp [β']; omega
        · simp [β', Function.update_of_ne ht, Pi.single_eq_of_ne ht]
      have hβ'_deg : udeg β' = m := by
        have h1 : udeg β = udeg β' + 1 := by
          conv_lhs => rw [← hβ_eq]
          have hs1 : udeg (Pi.single j 1 : Fin (dimL K 𝔤) → ℕ) = 1 := by simp [udeg]
          rw [udeg_add, hs1]
        omega
      have hβ'_gt_j : ∀ t : Fin (dimL K 𝔤), j.1 < t.1 → t.1 < dimL K 𝔤 → β' t = 0 := by
        intro t ht _
        have hne : t ≠ j := fun h => Nat.ne_of_gt ht (congrArg Fin.val h)
        dsimp only [β']
        rw [Function.update_of_ne hne]
        by_contra hne0
        have htm : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩
        exact not_le_of_gt ht (Finset.le_max' T t htm)
      have hsplit_β : umon K 𝔤 β = umon K 𝔤 β' * ug K 𝔤 j := by
        have := umonAux_mul_ug_of_ge K 𝔤 β' j (dimL K 𝔤) le_rfl hβ'_gt_j
        rw [if_pos j.2, hβ_eq] at this
        exact this.symm
      rcases ih β' hβ'_deg with ⟨hmem', hzero'⟩
      have h1 : (umon K 𝔤 α * umon K 𝔤 β' - umon K 𝔤 (α + β')) * ug K 𝔤 j ∈
          uFilt K 𝔤 (udeg α + (m + 1) - 1) := by
        by_cases hz : udeg α + m = 0
        · rw [hzero' hz, zero_mul]; exact zero_mem _
        · have := uFilt_mul_ug_mem K 𝔤 hmem' j
          exact uFilt_mono K 𝔤 (by omega) this
      have h2 : umon K 𝔤 (α + β') * ug K 𝔤 j - umon K 𝔤 (α + β) ∈
          uFilt K 𝔤 (udeg α + (m + 1) - 1) := by
        have hdeg : udeg (α + β') ≤ udeg α + m := by rw [udeg_add, hβ'_deg]
        have hsub := umon_mul_ug_sub_mem K 𝔤 (udeg α + m) (α + β') hdeg j
        have hadd : α + β' + Pi.single j 1 = α + β := by rw [add_assoc, hβ_eq]
        rw [hadd] at hsub
        exact uFilt_mono K 𝔤 (by omega) hsub
      have hid : umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β) =
          (umon K 𝔤 α * umon K 𝔤 β' - umon K 𝔤 (α + β')) * ug K 𝔤 j +
            (umon K 𝔤 (α + β') * ug K 𝔤 j - umon K 𝔤 (α + β)) := by
        rw [hsplit_β, sub_mul, mul_assoc]; abel
      refine ⟨?_, fun h0 => by omega⟩
      rw [hid]
      exact add_mem h1 h2
  exact haux (udeg β) β rfl

private lemma uFilt_mul_mem {d₁ d₂ : ℕ} {a b : UniversalEnvelopingAlgebra K 𝔤}
    (ha : a ∈ uFilt K 𝔤 d₁) (hb : b ∈ uFilt K 𝔤 d₂) : a * b ∈ uFilt K 𝔤 (d₁ + d₂) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, hα, rfl⟩
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨β, hβ, rfl⟩
      have hsub := (umon_mul_sub_mem K 𝔤 α β).1
      have hlead : umon K 𝔤 (α + β) ∈ uFilt K 𝔤 (d₁ + d₂) := by
        apply umon_mem_uFilt; rw [udeg_add]; omega
      have : umon K 𝔤 α * umon K 𝔤 β =
          (umon K 𝔤 α * umon K 𝔤 β - umon K 𝔤 (α + β)) + umon K 𝔤 (α + β) := by abel
      rw [this]
      exact add_mem (uFilt_mono K 𝔤 (by omega) hsub) hlead
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact add_mem hy₁ hy₂
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact add_mem hx₁ hx₂
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private lemma exists_mem_uFilt (a : UniversalEnvelopingAlgebra K 𝔤) : ∃ d : ℕ, a ∈ uFilt K 𝔤 d := by
  let S : Subalgebra K (UniversalEnvelopingAlgebra K 𝔤) :=
    { carrier := { x | ∃ d, x ∈ uFilt K 𝔤 d }
      mul_mem' := fun ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ => ⟨d₁ + d₂, uFilt_mul_mem K 𝔤 h₁ h₂⟩
      one_mem' := ⟨0, one_mem_uFilt K 𝔤 0⟩
      add_mem' := fun ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ =>
        ⟨max d₁ d₂, add_mem (uFilt_mono K 𝔤 (le_max_left _ _) h₁)
          (uFilt_mono K 𝔤 (le_max_right _ _) h₂)⟩
      zero_mem' := ⟨0, zero_mem _⟩
      algebraMap_mem' := fun c => ⟨0, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (one_mem_uFilt K 𝔤 0)⟩ }
  have hmem : ∀ z : TensorAlgebra K 𝔤, UniversalEnvelopingAlgebra.mkAlgHom K 𝔤 z ∈ S := by
    intro z
    induction z using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact S.algebraMap_mem c
    | ι x =>
      change UniversalEnvelopingAlgebra.ι K x ∈ S
      have hx : x = ∑ i : Fin (dimL K 𝔤), (lBasis K 𝔤).repr x i • lBasis K 𝔤 i :=
        ((lBasis K 𝔤).sum_repr x).symm
      rw [hx, map_sum]
      refine ⟨1, Submodule.sum_mem _ fun i _ => ?_⟩
      rw [map_smul]
      exact Submodule.smul_mem _ _ (ug_mem_uFilt K 𝔤 i)
    | add x y hx hy =>
      rw [map_add]; exact S.add_mem hx hy
    | mul x y hx hy =>
      rw [map_mul]; exact S.mul_mem hx hy
  rcases Quotient.exists_rep a with ⟨z, rfl⟩
  exact hmem z

private lemma span_umon_eq_top :
    Submodule.span K (Set.range (umon K 𝔤)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rcases exists_mem_uFilt K 𝔤 a with ⟨d, hd⟩
  have hle : uFilt K 𝔤 d ≤ Submodule.span K (Set.range (umon K 𝔤)) := by
    apply Submodule.span_mono
    rintro x ⟨α, _, rfl⟩
    exact ⟨α, rfl⟩
  exact hle hd

/-- The PBW basis of U(𝔤). -/
noncomputable def pbwBasis :
    Module.Basis (Fin (dimL K 𝔤) → ℕ) K (UniversalEnvelopingAlgebra K 𝔤) :=
  Module.Basis.mk (linearIndependent_umon K 𝔤) (le_of_eq (span_umon_eq_top K 𝔤).symm)

private lemma pbwBasis_apply (α : Fin (dimL K 𝔤) → ℕ) :
    pbwBasis K 𝔤 α = umon K 𝔤 α := by
  simp [pbwBasis]

private lemma pbwBasis_repr_mem_uFilt {a : UniversalEnvelopingAlgebra K 𝔤} {d : ℕ}
    (ha : a ∈ uFilt K 𝔤 d) {α : Fin (dimL K 𝔤) → ℕ} (hα : d < udeg α) :
    (pbwBasis K 𝔤).repr a α = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨β, hβ, rfl⟩
    rw [← pbwBasis_apply K 𝔤 β, Module.Basis.repr_self, Finsupp.single_apply]
    have hne : β ≠ α := fun h => by subst h; omega
    exact if_neg hne
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

/-! ### Domain property via degree-lex order -/

private def fnLt {N : ℕ} (f g : Fin N → ℕ) : Prop :=
  ∃ i : Fin N, (∀ j : Fin N, j < i → f j = g j) ∧ f i < g i

private def uLt {N : ℕ} (f g : Fin N → ℕ) : Prop :=
  udeg f < udeg g ∨ (udeg f = udeg g ∧ fnLt f g)

private lemma fnLt_irrefl {N : ℕ} (f : Fin N → ℕ) : ¬ fnLt f f := by
  rintro ⟨i, _, hi⟩; exact Nat.lt_irrefl _ hi

private lemma fnLt_trans {N : ℕ} {f g h : Fin N → ℕ} (h1 : fnLt f g) (h2 : fnLt g h) :
    fnLt f h := by
  rcases h1 with ⟨i₁, hi₁, hlt₁⟩
  rcases h2 with ⟨i₂, hi₂, hlt₂⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · refine ⟨i₁, fun j hj => (hi₁ j hj).trans (hi₂ j (lt_trans hj hlt)), ?_⟩
    rw [← hi₂ i₁ hlt]; exact hlt₁
  · exact ⟨i₁, fun j hj => (hi₁ j hj).trans (hi₂ j hj), lt_trans hlt₁ hlt₂⟩
  · refine ⟨i₂, fun j hj => (hi₁ j (lt_trans hj hgt)).trans (hi₂ j hj), ?_⟩
    rw [hi₁ i₂ hgt]; exact hlt₂

private lemma fnLt_trichotomy {N : ℕ} (f g : Fin N → ℕ) : fnLt f g ∨ f = g ∨ fnLt g f := by
  by_cases h : f = g
  · exact Or.inr (Or.inl h)
  · have hex : ∃ i : Fin N, f i ≠ g i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    let s : Finset (Fin N) := Finset.univ.filter (fun i => f i ≠ g i)
    have hs : s.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := s.min' hs
    have hi₀_ne : f i₀ ≠ g i₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hbefore : ∀ j : Fin N, j < i₀ → f j = g j := by
      intro j hj
      by_contra hne
      exact not_le_of_gt hj (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl ⟨i₀, hbefore, hlt⟩
    · exact Or.inr (Or.inr ⟨i₀, fun j hj => (hbefore j hj).symm, hgt⟩)

private lemma uLt_irrefl {N : ℕ} (f : Fin N → ℕ) : ¬ uLt f f := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.lt_irrefl _ h
  · exact fnLt_irrefl f h

private lemma uLt_trans {N : ℕ} {f g h : Fin N → ℕ} (h1 : uLt f g) (h2 : uLt g h) : uLt f h := by
  rcases h1 with hd1 | ⟨hd1, hf1⟩
  · rcases h2 with hd2 | ⟨hd2, _⟩
    · exact Or.inl (lt_trans hd1 hd2)
    · exact Or.inl (hd2 ▸ hd1)
  · rcases h2 with hd2 | ⟨hd2, hf2⟩
    · exact Or.inl (hd1.symm ▸ hd2)
    · exact Or.inr ⟨hd1.trans hd2, fnLt_trans hf1 hf2⟩

private lemma uLt_trichotomy {N : ℕ} (f g : Fin N → ℕ) : uLt f g ∨ f = g ∨ uLt g f := by
  rcases lt_trichotomy (udeg f) (udeg g) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases fnLt_trichotomy f g with h1 | h2 | h3
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma uLt_add_left {N : ℕ} (t : Fin N → ℕ) {f g : Fin N → ℕ} (h : uLt f g) :
    uLt (t + f) (t + g) := by
  rcases h with hd | ⟨hd, ⟨i, hi, hlt⟩⟩
  · left; rw [udeg_add, udeg_add]; omega
  · right; refine ⟨by rw [udeg_add, udeg_add, hd], ⟨i, fun j hj => by simp [hi j hj], by simp; omega⟩⟩

private lemma uLt_add_right {N : ℕ} (t : Fin N → ℕ) {f g : Fin N → ℕ} (h : uLt f g) :
    uLt (f + t) (g + t) := by
  rcases h with hd | ⟨hd, ⟨i, hi, hlt⟩⟩
  · left; rw [udeg_add, udeg_add]; omega
  · right; refine ⟨by rw [udeg_add, udeg_add, hd], ⟨i, fun j hj => by simp [hi j hj], by simp; omega⟩⟩

private lemma exists_max_uLt {N : ℕ} (s : Finset (Fin N → ℕ)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ p ∈ s, p = m ∨ uLt p m := by
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s' ha ih =>
    by_cases hs' : s'.Nonempty
    · rcases ih hs' with ⟨m, hm, hmax⟩
      rcases uLt_trichotomy a m with hlt | heq | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Or.inr hlt
        · exact hmax p hp'
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Or.inl heq
        · exact hmax p hp'
      · refine ⟨a, Finset.mem_insert_self _ _, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Or.inl rfl
        · rcases hmax p hp' with rfl | hpm
          · exact Or.inr hgt
          · exact Or.inr (uLt_trans hpm hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      exact ⟨a, Finset.mem_singleton_self a, fun p hp => Or.inl (Finset.mem_singleton.mp hp)⟩

private lemma nontrivial_uea : Nontrivial (UniversalEnvelopingAlgebra K 𝔤) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congrArg (fun x => (pbwBasis K 𝔤).repr x 0) h
  rw [← umon_zero K 𝔤, ← pbwBasis_apply K 𝔤 0, Module.Basis.repr_self, Finsupp.single_eq_same,
    LinearEquiv.map_zero, Finsupp.zero_apply] at h1
  exact one_ne_zero h1

private lemma noZeroDivisors_uea : NoZeroDivisors (UniversalEnvelopingAlgebra K 𝔤) := by
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  push Not at hne
  rcases hne with ⟨ha, hb⟩
  have hsa : ((pbwBasis K 𝔤).repr a).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => ha ((pbwBasis K 𝔤).repr.injective (by simp [h])))
  have hsb : ((pbwBasis K 𝔤).repr b).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hb ((pbwBasis K 𝔤).repr.injective (by simp [h])))
  rcases exists_max_uLt _ hsa with ⟨p₁, hp₁, hmax₁⟩
  rcases exists_max_uLt _ hsb with ⟨p₂, hp₂, hmax₂⟩
  let top := p₁ + p₂
  have ha_exp : a = ∑ p ∈ ((pbwBasis K 𝔤).repr a).support,
      ((pbwBasis K 𝔤).repr a p) • umon K 𝔤 p := by
    have := ((pbwBasis K 𝔤).linearCombination_repr a).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    simpa [pbwBasis_apply] using this
  have hb_exp : b = ∑ q ∈ ((pbwBasis K 𝔤).repr b).support,
      ((pbwBasis K 𝔤).repr b q) • umon K 𝔤 q := by
    have := ((pbwBasis K 𝔤).linearCombination_repr b).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    simpa [pbwBasis_apply] using this
  have hcoeff : (pbwBasis K 𝔤).repr (a * b) top = 0 := by rw [hab, map_zero, Finsupp.zero_apply]
  rw [ha_exp, hb_exp, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply] at hcoeff
  have hinner : ∀ p ∈ ((pbwBasis K 𝔤).repr a).support,
      (pbwBasis K 𝔤).repr ((((pbwBasis K 𝔤).repr a p) • umon K 𝔤 p) *
        ∑ q ∈ ((pbwBasis K 𝔤).repr b).support, ((pbwBasis K 𝔤).repr b q) • umon K 𝔤 q) top =
      if p = p₁ then ((pbwBasis K 𝔤).repr a p₁) * ((pbwBasis K 𝔤).repr b p₂) else 0 := by
    intro p hp
    rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    have hq_term : ∀ q ∈ ((pbwBasis K 𝔤).repr b).support,
        (pbwBasis K 𝔤).repr ((((pbwBasis K 𝔤).repr a p) • umon K 𝔤 p) *
          (((pbwBasis K 𝔤).repr b q) • umon K 𝔤 q)) top =
        if p = p₁ ∧ q = p₂ then ((pbwBasis K 𝔤).repr a p₁) * ((pbwBasis K 𝔤).repr b p₂) else 0 := by
      intro q hq
      rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hrem_zero : (pbwBasis K 𝔤).repr (umon K 𝔤 p * umon K 𝔤 q - umon K 𝔤 (p + q)) top = 0 := by
        rcases umon_mul_sub_mem K 𝔤 p q with ⟨hmem, hzero⟩
        by_cases hd0 : udeg p + udeg q = 0
        · rw [hzero hd0, map_zero, Finsupp.zero_apply]
        · apply pbwBasis_repr_mem_uFilt K 𝔤 hmem
          have hd_le1 : udeg p ≤ udeg p₁ := by
            rcases hmax₁ p hp with rfl | hlt
            · exact le_rfl
            · rcases hlt with hd | ⟨hd, _⟩
              · exact le_of_lt hd
              · exact le_of_eq hd
          have hd_le2 : udeg q ≤ udeg p₂ := by
            rcases hmax₂ q hq with rfl | hlt
            · exact le_rfl
            · rcases hlt with hd | ⟨hd, _⟩
              · exact le_of_lt hd
              · exact le_of_eq hd
          have htop : udeg top = udeg p₁ + udeg p₂ := udeg_add p₁ p₂
          omega
      have hsplit : (pbwBasis K 𝔤).repr (umon K 𝔤 p * umon K 𝔤 q) top =
          (pbwBasis K 𝔤).repr (umon K 𝔤 (p + q)) top := by
        have := congrArg (fun x => x + (pbwBasis K 𝔤).repr (umon K 𝔤 (p + q)) top) hrem_zero
        simpa [map_sub] using this
      rw [hsplit, ← pbwBasis_apply K 𝔤 (p + q), Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hboth : p = p₁ ∧ q = p₂
      · rcases hboth with ⟨rfl, rfl⟩; simp [top]
      · rw [if_neg hboth]
        have hlt_sum : uLt (p + q) top := by
          rcases hmax₁ p hp with hp_eq | hlt1
          · rcases hmax₂ q hq with hq_eq | hlt2
            · exact absurd ⟨hp_eq, hq_eq⟩ hboth
            · rw [hp_eq]; exact uLt_add_left p₁ hlt2
          · rcases hmax₂ q hq with hq_eq | hlt2
            · rw [hq_eq]; exact uLt_add_right p₂ hlt1
            · exact uLt_trans (uLt_add_right q hlt1) (uLt_add_left p₁ hlt2)
        have hne_top : p + q ≠ top := fun h => uLt_irrefl top (h ▸ hlt_sum)
        simp [hne_top]
    rw [Finset.sum_congr rfl hq_term]
    by_cases hp1 : p = p₁
    · rw [hp1]; simp [Finset.sum_ite_eq', hp₂]
    · simp [hp1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos hp₁] at hcoeff
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₁) (Finsupp.mem_support_iff.mp hp₂) hcoeff

/-! ### Polynomial growth and right Ore condition -/

private def degBox (N k : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N => Finset.range (k + 1)).filter (fun f => ∑ i, f i ≤ k)

private lemma mem_degBox {N k : ℕ} {f : Fin N → ℕ} : f ∈ degBox N k ↔ ∑ i, f i ≤ k := by
  simp only [degBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi := Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma sum_range_add_choose (N : ℕ) :
    ∀ k : ℕ, ∑ t ∈ Finset.range (k + 1), (t + N).choose N = (k + 1 + N).choose (N + 1)
  | 0 => by simp [Nat.add_comm 1 N]
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_choose N k]
    have h1 : k + 1 + 1 + N = (k + 1 + N) + 1 := by omega
    rw [h1, Nat.choose_succ_succ]; ring

private lemma card_degBox : ∀ N k : ℕ, (degBox N k).card = (k + N).choose N
  | 0, k => by
    have h : degBox 0 k = {Fin.elim0} := by
      ext f
      simp only [mem_degBox, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ => by simp⟩
    rw [h]; simp
  | N + 1, k => by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
        (fun j => (degBox N (k - j)).image (Fin.cons (α := fun _ => ℕ) j)) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf₁ hf₂
      simp only [Finset.mem_image] at hf₁ hf₂
      rcases hf₁ with ⟨g₁, _, rfl⟩
      rcases hf₂ with ⟨g₂, _, hEq⟩
      have h0 := congrFun hEq 0
      simp at h0
      exact hne h0.symm
    have hunion : degBox (N + 1) k =
        (Finset.range (k + 1)).biUnion
          (fun j => (degBox N (k - j)).image (Fin.cons (α := fun _ => ℕ) j)) := by
      ext f
      simp only [mem_degBox, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hf
        rw [Fin.sum_univ_succ] at hf
        refine ⟨f 0, by omega, fun i => f i.succ, ?_, ?_⟩
        · dsimp only; omega
        · ext i; cases i using Fin.cases <;> rfl
      · rintro ⟨j, hj, g, hg, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    have hbij : (degBox (N + 1) k).card =
        ∑ j ∈ Finset.range (k + 1), (degBox N (k - j)).card := by
      rw [hunion, Finset.card_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.card_image_of_injective
      intro g₁ g₂ h; funext i; simpa using congrFun h i.succ
    have hcard : ∀ j ∈ Finset.range (k + 1), (degBox N (k - j)).card = ((k - j) + N).choose N :=
      fun j _ => card_degBox N (k - j)
    rw [hbij, Finset.sum_congr rfl hcard]
    have hrev : ∑ j ∈ Finset.range (k + 1), (k - j + N).choose N =
        ∑ t ∈ Finset.range (k + 1), (t + N).choose N := by
      have := Finset.sum_range_reflect (fun t => (t + N).choose N) (k + 1)
      simpa [Nat.add_sub_add_right] using this
    rw [hrev, sum_range_add_choose]
    congr 1; omega

private lemma descFactorial_le_pow : ∀ (a N : ℕ), a.descFactorial N ≤ a ^ N
  | _, 0 => by simp
  | a, N + 1 => by
    rw [Nat.descFactorial_succ, pow_succ]
    calc (a - N) * a.descFactorial N
        ≤ a * a ^ N := Nat.mul_le_mul (Nat.sub_le _ _) (descFactorial_le_pow a N)
      _ = a ^ N * a := mul_comm _ _

private lemma descFactorial_mono_left {a b : ℕ} (h : a ≤ b) :
    ∀ N : ℕ, a.descFactorial N ≤ b.descFactorial N
  | 0 => by simp
  | N + 1 => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h N) (descFactorial_mono_left h N)

private lemma pow_le_descFactorial_add : ∀ (t N : ℕ), t ^ N ≤ (t + N).descFactorial N
  | _, 0 => by simp
  | t, N + 1 => by
    rw [Nat.descFactorial_succ, pow_succ]
    have h1 : t + (N + 1) - N = t + 1 := by omega
    rw [h1]
    have h2 : (t + N).descFactorial N ≤ (t + (N + 1)).descFactorial N :=
      descFactorial_mono_left (by omega) N
    calc t ^ N * t
        ≤ (t + N).descFactorial N * (t + 1) :=
          Nat.mul_le_mul (pow_le_descFactorial_add t N) (by omega)
      _ ≤ (t + (N + 1)).descFactorial N * (t + 1) :=
          Nat.mul_le_mul_right _ h2
      _ = (t + 1) * (t + (N + 1)).descFactorial N := mul_comm _ _

private lemma exists_choose_lt_two_mul (N m : ℕ) :
    ∃ k : ℕ, (k + m + N).choose N < 2 * (k + N).choose N := by
  let c : ℕ := m + N
  let k : ℕ := 2 * N * c + 1
  refine ⟨k, ?_⟩
  have hfac_pos : 0 < N.factorial := Nat.factorial_pos N
  suffices h : (k + m + N).descFactorial N < 2 * (k + N).descFactorial N by
    have h1 : (k + m + N).descFactorial N = N.factorial * (k + m + N).choose N :=
      Nat.descFactorial_eq_factorial_mul_choose _ _
    have h2 : (k + N).descFactorial N = N.factorial * (k + N).choose N :=
      Nat.descFactorial_eq_factorial_mul_choose _ _
    nlinarith
  have hupper : (k + m + N).descFactorial N ≤ (k + c) ^ N := by
    have : k + m + N = k + c := by omega
    rw [this]; exact descFactorial_le_pow (k + c) N
  have hlower : k ^ N ≤ (k + N).descFactorial N := pow_le_descFactorial_add k N
  suffices hpow : (k + c) ^ N < 2 * k ^ N by omega
  have hpowR : ((k + c : ℝ) ^ N) < 2 * (k : ℝ) ^ N := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hdiv : ((k + c : ℝ) / (k : ℝ)) ^ N < 2 := by
      have h1 : (k + c : ℝ) / (k : ℝ) = 1 + (c : ℝ) / (k : ℝ) := by field_simp
      rw [h1]
      have hle_exp : (1 + (c : ℝ) / (k : ℝ)) ^ N ≤ Real.exp ((N : ℝ) * ((c : ℝ) / (k : ℝ))) := by
        calc (1 + (c : ℝ) / (k : ℝ)) ^ N
            ≤ (Real.exp ((c : ℝ) / (k : ℝ))) ^ N := by
              gcongr; linarith [Real.add_one_le_exp ((c : ℝ) / (k : ℝ))]
          _ = Real.exp ((N : ℝ) * ((c : ℝ) / (k : ℝ))) := by rw [← Real.exp_nat_mul]
      have harg : (N : ℝ) * ((c : ℝ) / (k : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
        have : (k : ℝ) = 2 * (N : ℝ) * (c : ℝ) + 1 := by push_cast [k]; ring
        nlinarith
      have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          have h21 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h21]; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact lt_of_le_of_lt (le_trans hle_exp (Real.exp_le_exp.mpr harg)) hexp_half
    rw [div_pow, div_lt_iff₀ (pow_pos hk_pos N)] at hdiv
    exact hdiv
  exact_mod_cast hpowR

private lemma right_ore_uea (a b : UniversalEnvelopingAlgebra K 𝔤) (hb : b ≠ 0) :
    ∃ c d : UniversalEnvelopingAlgebra K 𝔤, d ≠ 0 ∧ a * d = b * c := by
  have _ : Nontrivial (UniversalEnvelopingAlgebra K 𝔤) := nontrivial_uea K 𝔤
  have _ : NoZeroDivisors (UniversalEnvelopingAlgebra K 𝔤) := noZeroDivisors_uea K 𝔤
  by_cases ha : a = 0
  · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
  · rcases exists_mem_uFilt K 𝔤 a with ⟨ma, hma⟩
    rcases exists_mem_uFilt K 𝔤 b with ⟨mb, hmb⟩
    let m := max ma mb
    have ha_m : a ∈ uFilt K 𝔤 m := uFilt_mono K 𝔤 (le_max_left _ _) hma
    have hb_m : b ∈ uFilt K 𝔤 m := uFilt_mono K 𝔤 (le_max_right _ _) hmb
    rcases exists_choose_lt_two_mul (dimL K 𝔤) m with ⟨k, hk⟩
    let evalK : (degBox (dimL K 𝔤) k → K) →ₗ[K] UniversalEnvelopingAlgebra K 𝔤 :=
      { toFun := fun v => ∑ p : degBox (dimL K 𝔤) k, v p • umon K 𝔤 p.1
        map_add' := fun v w => by
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _
          exact add_smul (v p) (w p) (umon K 𝔤 p.1)
        map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
    have hevalK_mem : ∀ v, evalK v ∈ uFilt K 𝔤 k := fun v => by
      apply Submodule.sum_mem
      intro p _
      apply Submodule.smul_mem
      apply umon_mem_uFilt
      exact (mem_degBox).mp p.2
    have hevalK_inj : Function.Injective evalK := by
      intro v₁ v₂ hv
      funext p
      have hrepr : (pbwBasis K 𝔤).repr (∑ q : degBox (dimL K 𝔤) k, v₁ q • umon K 𝔤 q.1) p.1 =
          (pbwBasis K 𝔤).repr (∑ q : degBox (dimL K 𝔤) k, v₂ q • umon K 𝔤 q.1) p.1 :=
        congrArg (fun x => (pbwBasis K 𝔤).repr x p.1) hv
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hrepr
      have hside : ∀ (v : degBox (dimL K 𝔤) k → K),
          ∑ q : degBox (dimL K 𝔤) k, v q * (pbwBasis K 𝔤).repr (umon K 𝔤 q.1) p.1 = v p := by
        intro v
        have hterm : ∀ q : degBox (dimL K 𝔤) k,
            v q * (pbwBasis K 𝔤).repr (umon K 𝔤 q.1) p.1 = if q = p then v p else 0 := by
          intro q
          rw [← pbwBasis_apply K 𝔤 q.1, Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hqp : q = p
          · subst hqp; simp
          · have hne : q.1 ≠ p.1 := fun h => hqp (Subtype.ext h)
            simp [hqp, hne]
        simp [hterm]
      rw [hside v₁, hside v₂] at hrepr
      exact hrepr
    let Phi : (degBox (dimL K 𝔤) k → K) × (degBox (dimL K 𝔤) k → K) →ₗ[K]
        (degBox (dimL K 𝔤) (k + m) → K) :=
      { toFun := fun vw q => (pbwBasis K 𝔤).repr (a * evalK vw.2 - b * evalK vw.1) q.1
        map_add' := fun vw₁ vw₂ => by
          ext q
          simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, Pi.add_apply]
          have : a * evalK vw₁.2 + a * evalK vw₂.2 - (b * evalK vw₁.1 + b * evalK vw₂.1) =
              (a * evalK vw₁.2 - b * evalK vw₁.1) + (a * evalK vw₂.2 - b * evalK vw₂.1) := by abel
          rw [this, map_add, Finsupp.add_apply]
        map_smul' := fun c vw => by
          ext q
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul_comm,
            RingHom.id_apply, Pi.smul_apply]
          have hsub : c • (a * evalK vw.2) - c • (b * evalK vw.1) =
              c • (a * evalK vw.2 - b * evalK vw.1) := (smul_sub c _ _).symm
          rw [hsub, map_smul, Finsupp.smul_apply] }
    have hfin : Module.finrank K (degBox (dimL K 𝔤) (k + m) → K) <
        Module.finrank K ((degBox (dimL K 𝔤) k → K) × (degBox (dimL K 𝔤) k → K)) := by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_coe, Fintype.card_coe, card_degBox, card_degBox]
      omega
    have hnotinj : ¬ Function.Injective Phi := fun hinj =>
      not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨⟨v, w⟩, hPhi0, hvw_ne⟩
    have hmem : a * evalK w - b * evalK v ∈ uFilt K 𝔤 (k + m) := by
      rw [add_comm]
      exact sub_mem (uFilt_mul_mem K 𝔤 ha_m (hevalK_mem w)) (uFilt_mul_mem K 𝔤 hb_m (hevalK_mem v))
    have hdiff0 : a * evalK w - b * evalK v = 0 := by
      apply (pbwBasis K 𝔤).repr.injective
      ext p
      rw [map_zero, Finsupp.zero_apply]
      by_cases hdeg : udeg p ≤ k + m
      · have hqmem : p ∈ degBox (dimL K 𝔤) (k + m) := (mem_degBox).mpr hdeg
        have hq := congrFun hPhi0 ⟨p, hqmem⟩
        simpa [Phi] using hq
      · exact pbwBasis_repr_mem_uFilt K 𝔤 hmem (Nat.lt_of_not_le hdeg)
    have heq : a * evalK w = b * evalK v := sub_eq_zero.mp hdiff0
    have hw_ne : evalK w ≠ 0 := by
      intro hw0
      have hv0 : evalK v = 0 := by
        rw [hw0, mul_zero] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left hb
      exact hvw_ne (Prod.ext (hevalK_inj (by simpa using hv0)) (hevalK_inj (by simpa using hw0)))
    exact ⟨evalK v, evalK w, hw_ne, heq⟩

private lemma oreSet_op_uea :
    Nonempty (OreLocalization.OreSet (nonZeroDivisors (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ)) := by
  have _ : Nontrivial (UniversalEnvelopingAlgebra K 𝔤) := nontrivial_uea K 𝔤
  have _ : NoZeroDivisors (UniversalEnvelopingAlgebra K 𝔤) := noZeroDivisors_uea K 𝔤
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro a_op s_op
  have hs_ne : s_op.1.unop ≠ 0 := fun h => by
    have : s_op.1 = 0 := by rw [← MulOpposite.op_unop s_op.1, h]; rfl
    exact nonZeroDivisors.coe_ne_zero s_op this
  rcases right_ore_uea K 𝔤 a_op.unop s_op.1.unop hs_ne with ⟨c, d, hd_ne, hEq⟩
  have hd_mem : MulOpposite.op d ∈ nonZeroDivisors (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hd_ne (MulOpposite.op_injective h))
  refine ⟨MulOpposite.op c, ⟨MulOpposite.op d, hd_mem⟩, ?_⟩
  apply MulOpposite.unop_injective
  simpa [MulOpposite.unop_mul] using hEq

theorem exists_fraction_uea :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D)
      (f : UniversalEnvelopingAlgebra K 𝔤 →ₐ[K] D),
      IsFractionEmbedding f.toRingHom := by
  have _ : Nontrivial (UniversalEnvelopingAlgebra K 𝔤) := nontrivial_uea K 𝔤
  have _ : NoZeroDivisors (UniversalEnvelopingAlgebra K 𝔤) := noZeroDivisors_uea K 𝔤
  obtain ⟨instOre⟩ := oreSet_op_uea K 𝔤
  let _ : OreLocalization.OreSet (nonZeroDivisors (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ) := instOre
  let D_op := OreLocalization
    (nonZeroDivisors (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ) (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ
  let D := D_opᵐᵒᵖ
  let f : UniversalEnvelopingAlgebra K 𝔤 →ₐ[K] D :=
    { toFun := fun a => MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op a))
      map_one' := by
        change MulOpposite.op (OreLocalization.numeratorRingHom
          (1 : (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ)) = 1
        rw [map_one, MulOpposite.op_one]
      map_mul' := fun a b => by
        change MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op (a * b))) = _
        rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b => by
        change MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op (a + b))) = _
        rw [MulOpposite.op_add, map_add, MulOpposite.op_add]
      commutes' := fun c => by
        change MulOpposite.op (OreLocalization.numeratorRingHom
          (algebraMap K (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ c)) = algebraMap K D c
        rfl }
  refine ⟨D, inferInstance, inferInstance, f, ?_, ?_⟩
  · intro a₁ a₂ h
    have h1 := MulOpposite.op_injective h
    have h2 := OreLocalization.numeratorHom_inj
      (S := nonZeroDivisors (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ)
      (fun x hx => (mem_nonZeroDivisors_iff.mp hx).1) h1
    exact MulOpposite.op_injective h2
  · intro x
    induction x using MulOpposite.rec' with | h y =>
    induction y using OreLocalization.ind with | _ a_op b_op =>
    refine ⟨a_op.unop, b_op.1.unop, ?_, ?_⟩
    · intro hb0
      have : b_op.1 = 0 := by rw [← MulOpposite.op_unop b_op.1, hb0]; rfl
      exact nonZeroDivisors.coe_ne_zero b_op this
    · have hfrac : (a_op /ₒ b_op : D_op) =
          (OreLocalization.numeratorRingHom b_op.1)⁻¹ *
            OreLocalization.numeratorRingHom a_op := by
        have hmul : OreLocalization.numeratorRingHom b_op.1 * (a_op /ₒ b_op : D_op) =
            OreLocalization.numeratorRingHom a_op := by
          simp only [OreLocalization.numeratorRingHom_apply]
          rw [OreLocalization.oreDiv_mul_char b_op.1 a_op 1 b_op 1 1 (by simp)]
          simp
        have hb_ne : (OreLocalization.numeratorRingHom b_op.1 : D_op) ≠ 0 := by
          intro h0
          have h1 := OreLocalization.numeratorHom_inj
            (S := nonZeroDivisors (UniversalEnvelopingAlgebra K 𝔤)ᵐᵒᵖ)
            (fun x hx => (mem_nonZeroDivisors_iff.mp hx).1)
            (show OreLocalization.numeratorHom b_op.1 = OreLocalization.numeratorHom 0 by
              simpa [OreLocalization.numeratorRingHom_apply] using h0)
          exact nonZeroDivisors.coe_ne_zero b_op h1
        rw [← hmul, inv_mul_cancel_left₀ hb_ne]
      have hf_a : f a_op.unop = MulOpposite.op (OreLocalization.numeratorRingHom a_op) := by
        simp [f]
      have hf_b : f b_op.1.unop = MulOpposite.op (OreLocalization.numeratorRingHom b_op.1) := by
        simp [f]
      change MulOpposite.op (a_op /ₒ b_op) = f a_op.unop * (f b_op.1.unop)⁻¹
      rw [hf_a, hf_b, ← MulOpposite.op_inv, ← MulOpposite.op_mul, hfrac]

end PBW

theorem prove_H2 : OMA.R_mo_365710_R1.H2 := by
  intro K _ _ _ n _
  exact exists_fraction_uea K (LieAlgebra.Symplectic.sp (Fin n) K)

end OMA.P_mo_365710_R1_H2

theorem OMA.solution : OMA.R_mo_365710_R1.H2 := OMA.P_mo_365710_R1_H2.prove_H2
