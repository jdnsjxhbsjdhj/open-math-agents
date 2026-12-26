import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365710_R1_H3_R1_H4_R1_H1

/-! ### Part 1: Weighted degree and Birkhoff-Witt operators on MvPolynomial (Fin 6) K

PBW generator ordering on `Fin 6`:
  `0 : C` (weight 1)
  `1 : F` (weight 1)
  `2 : E` (weight 1)
  `3 : H` (weight 1)
  `4 : V` (weight 2)
  `5 : U` (weight 2)
-/

def wt (i : Fin 6) : ℕ := if 4 ≤ i.val then 2 else 1

private lemma fin6_mk0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
private lemma fin6_mk1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
private lemma fin6_mk2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
private lemma fin6_mk3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
private lemma fin6_mk4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
private lemma fin6_mk5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

private lemma wt_0 : wt 0 = 1 := rfl
private lemma wt_1 : wt 1 = 1 := rfl
private lemma wt_2 : wt 2 = 1 := rfl
private lemma wt_3 : wt 3 = 1 := rfl
private lemma wt_4 : wt 4 = 2 := rfl
private lemma wt_5 : wt 5 = 2 := rfl

private lemma wt_pos (i : Fin 6) : 1 ≤ wt i := by
  fin_cases i <;> decide

def wdeg (α : Fin 6 →₀ ℕ) : ℕ := ∑ i : Fin 6, wt i * α i

private lemma wdeg_zero : wdeg 0 = 0 := by
  simp [wdeg]

private lemma wdeg_add (α β : Fin 6 →₀ ℕ) : wdeg (α + β) = wdeg α + wdeg β := by
  simp only [wdeg, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma wdeg_single (i : Fin 6) (n : ℕ) : wdeg (Finsupp.single i n) = wt i * n := by
  simp [wdeg, Finsupp.single_apply]

private lemma wdeg_add_single (α : Fin 6 →₀ ℕ) (i : Fin 6) :
    wdeg (α + Finsupp.single i 1) = wdeg α + wt i := by
  rw [wdeg_add, wdeg_single, mul_one]

private lemma add_single_sub_single (α : Fin 6 →₀ ℕ) (i : Fin 6) (hi : 0 < α i) :
    α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
  ext j
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hji : i = j
  · subst hji; simp; omega
  · simp [hji]

private lemma wdeg_sub_single (α : Fin 6 →₀ ℕ) (i : Fin 6) (hi : 0 < α i) :
    wdeg (α - Finsupp.single i 1) + wt i = wdeg α := by
  rw [← wdeg_add_single, add_single_sub_single α i hi]

private lemma wdeg_eq_zero_iff (α : Fin 6 →₀ ℕ) : wdeg α = 0 ↔ α = 0 := by
  constructor
  · intro h
    ext i
    have hi : wt i * α i = 0 := by
      have hle : wt i * α i ≤ ∑ j : Fin 6, wt j * α j :=
        Finset.single_le_sum (f := fun j => wt j * α j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      unfold wdeg at h
      omega
    have hpos : 0 < wt i := wt_pos i
    exact (Nat.mul_eq_zero.mp hi).resolve_left (by omega)
  · rintro rfl; exact wdeg_zero

section BW

variable (K : Type) [Field K]

abbrev Poly6 := MvPolynomial (Fin 6) K

def hasWdegLe (d : ℕ) (p : Poly6 K) : Prop :=
  ∀ α ∈ p.support, wdeg α ≤ d

private lemma hasWdegLe_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {p : Poly6 K}
    (hp : hasWdegLe K d₁ p) : hasWdegLe K d₂ p :=
  fun α hα => le_trans (hp α hα) h

private lemma hasWdegLe_zero {d : ℕ} : hasWdegLe K d (0 : Poly6 K) := by
  intro _ hα; simp at hα

private lemma hasWdegLe_add {d : ℕ} {p q : Poly6 K}
    (hp : hasWdegLe K d p) (hq : hasWdegLe K d q) : hasWdegLe K d (p + q) := by
  intro α hα
  rcases Finset.mem_union.mp (Finsupp.support_add hα) with h | h
  · exact hp α h
  · exact hq α h

private lemma hasWdegLe_neg {d : ℕ} {p : Poly6 K}
    (hp : hasWdegLe K d p) : hasWdegLe K d (-p) := by
  intro α hα
  exact hp α (by simpa using hα)

private lemma hasWdegLe_sub {d : ℕ} {p q : Poly6 K}
    (hp : hasWdegLe K d p) (hq : hasWdegLe K d q) : hasWdegLe K d (p - q) := by
  intro α hα
  rcases Finset.mem_union.mp (Finsupp.support_sub hα) with h | h
  · exact hp α h
  · exact hq α h

private lemma hasWdegLe_smul {d : ℕ} (a : K) {p : Poly6 K}
    (hp : hasWdegLe K d p) : hasWdegLe K d (a • p) :=
  fun α hα => hp α (Finsupp.support_smul hα)

private lemma hasWdegLe_sum {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Poly6 K) (hf : ∀ x ∈ s, hasWdegLe K d (f x)) :
    hasWdegLe K d (∑ x ∈ s, f x) := by
  induction s using Finset.induction with
  | empty => simp [hasWdegLe_zero]
  | @insert x s' hx ih =>
    rw [Finset.sum_insert hx]
    exact hasWdegLe_add K (hf x (Finset.mem_insert_self _ _))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

private lemma hasWdegLe_monomial {d : ℕ} {α : Fin 6 →₀ ℕ} (a : K) (h : wdeg α ≤ d) :
    hasWdegLe K d (MvPolynomial.monomial α a) := by
  intro β hβ
  have hba : β = α := Finset.mem_singleton.mp (Finsupp.support_single_subset hβ)
  exact hba ▸ h

private lemma exists_hasWdegLe (p : Poly6 K) : ∃ d : ℕ, hasWdegLe K d p :=
  ⟨p.support.sup wdeg, fun α hα => Finset.le_sup (f := wdeg) hα⟩

noncomputable def minSupp (α : Fin 6 →₀ ℕ) (h : α ≠ 0) : Fin 6 :=
  α.support.min' (Finsupp.support_nonempty_iff.mpr h)

private lemma minSupp_mem (α : Fin 6 →₀ ℕ) (h : α ≠ 0) :
    minSupp α h ∈ α.support :=
  Finset.min'_mem _ _

private lemma minSupp_pos (α : Fin 6 →₀ ℕ) (h : α ≠ 0) :
    0 < α (minSupp α h) :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (minSupp_mem α h))

private lemma minSupp_le (α : Fin 6 →₀ ℕ) (h : α ≠ 0) (j : Fin 6) (hj : α j ≠ 0) :
    minSupp α h ≤ j :=
  Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hj)

private lemma eq_zero_of_lt_minSupp (α : Fin 6 →₀ ℕ) (h : α ≠ 0) (j : Fin 6)
    (hj : j < minSupp α h) : α j = 0 := by
  by_contra hne
  exact not_le_of_gt hj (minSupp_le α h j hne)

private lemma le_of_sub_single_ne_zero (α : Fin 6 →₀ ℕ) (h : α ≠ 0) (t : Fin 6)
    (ht : t < minSupp α h) : (α - Finsupp.single (minSupp α h) 1 : Fin 6 →₀ ℕ) t = 0 := by
  simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt ht), Nat.sub_zero]
  exact eq_zero_of_lt_minSupp α h t ht

/-- Linear extension of a monomial action `f : (Fin 6 →₀ ℕ) → Poly6 K`. -/
noncomputable def linExt (f : (Fin 6 →₀ ℕ) → Poly6 K) (p : Poly6 K) : Poly6 K :=
  ∑ α ∈ p.support, MvPolynomial.coeff α p • f α

/-- Commutator action `[g_i, g_j]` applied to monomial `α'` using stage `prev`. -/
noncomputable def commAct (prev : Fin 6 → (Fin 6 →₀ ℕ) → Poly6 K)
    (i j : Fin 6) (α' : Fin 6 →₀ ℕ) : Poly6 K :=
  if i = 2 ∧ j = 1 then prev 3 α'
  else if i = 3 ∧ j = 1 then (-2 : K) • prev 1 α'
  else if i = 3 ∧ j = 2 then (2 : K) • prev 2 α'
  else if i = 4 ∧ j = 2 then -prev 5 α'
  else if i = 4 ∧ j = 3 then prev 4 α'
  else if i = 5 ∧ j = 1 then -prev 4 α'
  else if i = 5 ∧ j = 3 then -prev 5 α'
  else if i = 5 ∧ j = 4 then (4 : K) • linExt K (prev 1) (prev 2 α') +
      linExt K (prev 3) (prev 3 α') + (2 : K) • prev 3 α' - prev 0 α'
  else 0

/-- Stage-`d` Birkhoff-Witt monomial action. Valid for all `(i, α)` with `wdeg α + wt i ≤ d`. -/
noncomputable def actMon : ℕ → Fin 6 → (Fin 6 →₀ ℕ) → Poly6 K
  | 0, i, α => MvPolynomial.monomial (α + Finsupp.single i 1) 1
  | d + 1, i, α =>
    if h0 : α = 0 then
      MvPolynomial.monomial (α + Finsupp.single i 1) 1
    else
      let j := minSupp α h0
      if j < i then
        let α' := α - Finsupp.single j 1
        let rem := actMon d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1
        MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
          linExt K (actMon d j) rem +
          commAct K (actMon d) i j α'
      else
        MvPolynomial.monomial (α + Finsupp.single i 1) 1

private lemma hasWdegLe_linExt {d₁ d₂ : ℕ} {f : (Fin 6 →₀ ℕ) → Poly6 K} {p : Poly6 K}
    (hp : hasWdegLe K d₁ p) (hf : ∀ α, wdeg α ≤ d₁ → hasWdegLe K d₂ (f α)) :
    hasWdegLe K d₂ (linExt K f p) := by
  apply hasWdegLe_sum
  intro α hα
  exact hasWdegLe_smul K _ (hf α (hp α hα))

private lemma commAct_deg {d : ℕ} {prev : Fin 6 → (Fin 6 →₀ ℕ) → Poly6 K}
    (hprev : ∀ (i : Fin 6) (β : Fin 6 →₀ ℕ), wdeg β + wt i ≤ d →
      hasWdegLe K (wdeg β + wt i) (prev i β))
    (i j : Fin 6) (hji : j < i) (α' : Fin 6 →₀ ℕ) (hd : wdeg α' + wt j + wt i ≤ d + 1) :
    hasWdegLe K (wdeg α' + wt j + wt i - 1) (commAct K prev i j α') := by
  fin_cases i <;> fin_cases j <;>
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5,
      wt_0, wt_1, wt_2, wt_3, wt_4, wt_5] at hji hd ⊢ <;>
    try (exfalso; revert hji; decide)
  all_goals simp only [commAct, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
  all_goals try exact hasWdegLe_zero K
  · exact hasWdegLe_mono K (by rw [wt_3]; omega) (hprev 3 α' (by rw [wt_3]; omega))
  · exact hasWdegLe_smul K _ (hasWdegLe_mono K (by rw [wt_1]; omega) (hprev 1 α' (by rw [wt_1]; omega)))
  · exact hasWdegLe_smul K _ (hasWdegLe_mono K (by rw [wt_2]; omega) (hprev 2 α' (by rw [wt_2]; omega)))
  · exact hasWdegLe_neg K (hasWdegLe_mono K (by rw [wt_5]; omega) (hprev 5 α' (by rw [wt_5]; omega)))
  · exact hasWdegLe_mono K (by rw [wt_4]; omega) (hprev 4 α' (by rw [wt_4]; omega))
  · exact hasWdegLe_neg K (hasWdegLe_mono K (by rw [wt_4]; omega) (hprev 4 α' (by rw [wt_4]; omega)))
  · exact hasWdegLe_neg K (hasWdegLe_mono K (by rw [wt_5]; omega) (hprev 5 α' (by rw [wt_5]; omega)))
  · have h2 : hasWdegLe K (wdeg α' + 1) (prev 2 α') := hprev 2 α' (by rw [wt_2]; omega)
    have h3 : hasWdegLe K (wdeg α' + 1) (prev 3 α') := hprev 3 α' (by rw [wt_3]; omega)
    have h0' : hasWdegLe K (wdeg α' + 1) (prev 0 α') := hprev 0 α' (by rw [wt_0]; omega)
    have h12 : hasWdegLe K (wdeg α' + 2 + 2 - 1) (linExt K (prev 1) (prev 2 α')) := by
      apply hasWdegLe_linExt K h2
      intro β hβ
      exact hasWdegLe_mono K (by rw [wt_1]; omega) (hprev 1 β (by rw [wt_1]; omega))
    have h33 : hasWdegLe K (wdeg α' + 2 + 2 - 1) (linExt K (prev 3) (prev 3 α')) := by
      apply hasWdegLe_linExt K h3
      intro β hβ
      exact hasWdegLe_mono K (by rw [wt_3]; omega) (hprev 3 β (by rw [wt_3]; omega))
    exact hasWdegLe_sub K
      (hasWdegLe_add K (hasWdegLe_add K (hasWdegLe_smul K _ h12) h33)
        (hasWdegLe_smul K _ (hasWdegLe_mono K (by omega) h3)))
      (hasWdegLe_mono K (by omega) h0')

private lemma actMon_sub_deg :
    ∀ (d : ℕ) (i : Fin 6) (α : Fin 6 →₀ ℕ),
      wdeg α + wt i ≤ d →
      hasWdegLe K (wdeg α + wt i - 1)
        (actMon K d i α - MvPolynomial.monomial (α + Finsupp.single i 1) 1) ∧
      hasWdegLe K (wdeg α + wt i) (actMon K d i α) := by
  intro d
  induction d with
  | zero =>
    intro i α h
    have hpos := wt_pos i
    omega
  | succ d ih =>
    intro i α h
    have hmon : hasWdegLe K (wdeg α + wt i) (MvPolynomial.monomial (α + Finsupp.single i 1) 1) :=
      hasWdegLe_monomial K 1 (by rw [wdeg_add_single])
    unfold actMon
    by_cases h0 : α = 0
    · rw [dif_pos h0]
      exact ⟨by simpa using hasWdegLe_zero K, hmon⟩
    · rw [dif_neg h0]
      dsimp only
      by_cases hji : minSupp α h0 < i
      · rw [if_pos hji]
        set j := minSupp α h0
        set α' := α - Finsupp.single j 1
        have hjpos : 0 < α j := minSupp_pos α h0
        have hwα' : wdeg α' + wt j = wdeg α := wdeg_sub_single α j hjpos
        have hwtj : 1 ≤ wt j := wt_pos j
        have hwti : 1 ≤ wt i := wt_pos i
        have hα'_le : wdeg α' + wt i ≤ d := by omega
        have hrem_deg : hasWdegLe K (wdeg α' + wt i - 1)
            (actMon K d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) :=
          (ih i α' hα'_le).1
        have hlin_deg : hasWdegLe K (wdeg α + wt i - 1)
            (linExt K (actMon K d j)
              (actMon K d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1)) := by
          apply hasWdegLe_linExt K hrem_deg
          intro β hβ
          have hβ_le : wdeg β + wt j ≤ d := by omega
          exact hasWdegLe_mono K (by omega) (ih j β hβ_le).2
        have hcomm_deg : hasWdegLe K (wdeg α + wt i - 1) (commAct K (actMon K d) i j α') := by
          rw [← hwα']
          exact commAct_deg K (fun k β hβ => (ih k β hβ).2) i j hji α' (by omega)
        have hdiff_eq :
            MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
              linExt K (actMon K d j)
                (actMon K d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) +
              commAct K (actMon K d) i j α' -
              MvPolynomial.monomial (α + Finsupp.single i 1) 1 =
            linExt K (actMon K d j)
                (actMon K d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) +
              commAct K (actMon K d) i j α' := by abel
        have hsub : hasWdegLe K (wdeg α + wt i - 1)
            (MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
              linExt K (actMon K d j)
                (actMon K d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) +
              commAct K (actMon K d) i j α' -
              MvPolynomial.monomial (α + Finsupp.single i 1) 1) := by
          rw [hdiff_eq]
          exact hasWdegLe_add K hlin_deg hcomm_deg
        refine ⟨hsub, ?_⟩
        have htot : hasWdegLe K (wdeg α + wt i)
            (linExt K (actMon K d j)
                (actMon K d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) +
              commAct K (actMon K d) i j α') :=
          hasWdegLe_mono K (by omega) (hasWdegLe_add K hlin_deg hcomm_deg)
        have hadd := hasWdegLe_add K hmon htot
        simpa [add_assoc] using hadd
      · rw [if_neg hji]
        exact ⟨by simpa using hasWdegLe_zero K, hmon⟩

private lemma linExt_congr {f g : (Fin 6 →₀ ℕ) → Poly6 K} {p : Poly6 K}
    (h : ∀ α ∈ p.support, f α = g α) : linExt K f p = linExt K g p := by
  unfold linExt
  apply Finset.sum_congr rfl
  intro α hα
  rw [h α hα]

private lemma commAct_congr {d : ℕ} {f g : Fin 6 → (Fin 6 →₀ ℕ) → Poly6 K}
    (hdeg : ∀ (i : Fin 6) (β : Fin 6 →₀ ℕ), wdeg β + wt i ≤ d →
      hasWdegLe K (wdeg β + wt i) (g i β))
    (heq : ∀ (i : Fin 6) (β : Fin 6 →₀ ℕ), wdeg β + wt i ≤ d → f i β = g i β)
    (i j : Fin 6) (hji : j < i) (α' : Fin 6 →₀ ℕ) (hd : wdeg α' + wt j + wt i ≤ d + 1) :
    commAct K f i j α' = commAct K g i j α' := by
  fin_cases i <;> fin_cases j <;>
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5,
      wt_0, wt_1, wt_2, wt_3, wt_4, wt_5] at hji hd ⊢ <;>
    try (exfalso; revert hji; decide)
  all_goals simp only [commAct, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
  all_goals try rfl
  · exact heq 3 α' (by rw [wt_3]; omega)
  · rw [heq 1 α' (by rw [wt_1]; omega)]
  · rw [heq 2 α' (by rw [wt_2]; omega)]
  · rw [heq 5 α' (by rw [wt_5]; omega)]
  · exact heq 4 α' (by rw [wt_4]; omega)
  · rw [heq 4 α' (by rw [wt_4]; omega)]
  · rw [heq 5 α' (by rw [wt_5]; omega)]
  · have h2eq : f 2 α' = g 2 α' := heq 2 α' (by rw [wt_2]; omega)
    have h3eq : f 3 α' = g 3 α' := heq 3 α' (by rw [wt_3]; omega)
    have h0eq : f 0 α' = g 0 α' := heq 0 α' (by rw [wt_0]; omega)
    have h2deg : hasWdegLe K (wdeg α' + 1) (g 2 α') := hdeg 2 α' (by rw [wt_2]; omega)
    have h3deg : hasWdegLe K (wdeg α' + 1) (g 3 α') := hdeg 3 α' (by rw [wt_3]; omega)
    rw [h2eq, h3eq, h0eq]
    have h12 : linExt K (f 1) (g 2 α') = linExt K (g 1) (g 2 α') := by
      apply linExt_congr
      intro β hβ
      exact heq 1 β (by have := h2deg β hβ; rw [wt_1]; omega)
    have h33 : linExt K (f 3) (g 3 α') = linExt K (g 3) (g 3 α') := by
      apply linExt_congr
      intro β hβ
      exact heq 3 β (by have := h3deg β hβ; rw [wt_3]; omega)
    rw [h12, h33]

private lemma actMon_succ_eq :
    ∀ (d : ℕ) (i : Fin 6) (α : Fin 6 →₀ ℕ),
      wdeg α + wt i ≤ d →
      actMon K (d + 1) i α = actMon K d i α := by
  intro d
  induction d with
  | zero =>
    intro i α h
    have := wt_pos i
    omega
  | succ d ih =>
    intro i α h
    unfold actMon
    by_cases h0 : α = 0
    · rw [dif_pos h0, dif_pos h0]
    · rw [dif_neg h0, dif_neg h0]
      dsimp only
      by_cases hji : minSupp α h0 < i
      · rw [if_pos hji, if_pos hji]
        set j := minSupp α h0
        set α' := α - Finsupp.single j 1
        have hjpos : 0 < α j := minSupp_pos α h0
        have hwα' : wdeg α' + wt j = wdeg α := wdeg_sub_single α j hjpos
        have hwtj : 1 ≤ wt j := wt_pos j
        have hwti : 1 ≤ wt i := wt_pos i
        have hα'_le : wdeg α' + wt i ≤ d := by omega
        have hq : actMon K (d + 1) i α' = actMon K d i α' := ih i α' hα'_le
        have hrem_deg : hasWdegLe K (wdeg α' + wt i - 1)
            (actMon K d i α' - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) :=
          (actMon_sub_deg K d i α' hα'_le).1
        rw [hq]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
        · apply linExt_congr
          intro β hβ
          have hβ_le : wdeg β + wt j ≤ d := by
            have := hrem_deg β hβ
            omega
          exact ih j β hβ_le
        · exact commAct_congr K
            (fun k β hβ => (actMon_sub_deg K d k β hβ).2)
            (fun k β hβ => ih k β hβ)
            i j hji α' (by omega)
      · rw [if_neg hji, if_neg hji]

private lemma actMon_eq_of_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (i : Fin 6) (α : Fin 6 →₀ ℕ)
    (hα : wdeg α + wt i ≤ d₁) : actMon K d₂ i α = actMon K d₁ i α := by
  induction h with
  | refl => rfl
  | @step m hle ih =>
    rw [actMon_succ_eq K m i α (le_trans hα hle), ih]

/-- K-linear Birkhoff-Witt operator for generator `i : Fin 6` on `Poly6 K`. -/
noncomputable def bwOp (i : Fin 6) : Module.End K (Poly6 K) :=
  { toFun := fun p => ∑ α ∈ p.support, MvPolynomial.coeff α p • actMon K (wdeg α + wt i) i α
    map_add' := fun p q => by
      have hsub : ∀ (r : Poly6 K) (s : Finset (Fin 6 →₀ ℕ)), r.support ⊆ s →
          ∑ α ∈ r.support, MvPolynomial.coeff α r • actMon K (wdeg α + wt i) i α =
          ∑ α ∈ s, MvPolynomial.coeff α r • actMon K (wdeg α + wt i) i α := by
        intro r s hs
        apply Finset.sum_subset hs
        intro α _ hnot
        have h0 : MvPolynomial.coeff α r = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      rw [hsub (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
        hsub p (p.support ∪ q.support) Finset.subset_union_left,
        hsub q (p.support ∪ q.support) Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro α _
      rw [MvPolynomial.coeff_add, add_smul]
    map_smul' := fun c p => by
      simp only [RingHom.id_apply]
      have h1 : ∑ α ∈ (c • p).support,
          MvPolynomial.coeff α (c • p) • actMon K (wdeg α + wt i) i α =
          ∑ α ∈ p.support, MvPolynomial.coeff α (c • p) • actMon K (wdeg α + wt i) i α := by
        apply Finset.sum_subset Finsupp.support_smul
        intro α _ hnot
        have h0 : MvPolynomial.coeff α (c • p) = 0 := MvPolynomial.notMem_support_iff.mp hnot
        rw [h0, zero_smul]
      rw [h1, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul] }

private lemma bwOp_monomial (i : Fin 6) (α : Fin 6 →₀ ℕ) :
    bwOp K i (MvPolynomial.monomial α 1) = actMon K (wdeg α + wt i) i α := by
  classical
  change ∑ β ∈ (MvPolynomial.monomial α (1 : K)).support,
    MvPolynomial.coeff β (MvPolynomial.monomial α 1) • actMon K (wdeg β + wt i) i β = _
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl, one_smul]

private lemma bwOp_apply_eq_sum (i : Fin 6) (p : Poly6 K) :
    bwOp K i p = ∑ α ∈ p.support, MvPolynomial.coeff α p • bwOp K i (MvPolynomial.monomial α 1) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  have h1 : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
      MvPolynomial.coeff α p • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]

private lemma bwOp_sub_hasWdegLe (i : Fin 6) (α : Fin 6 →₀ ℕ) :
    hasWdegLe K (wdeg α + wt i - 1)
      (bwOp K i (MvPolynomial.monomial α 1) - MvPolynomial.monomial (α + Finsupp.single i 1) 1) := by
  rw [bwOp_monomial]
  exact (actMon_sub_deg K (wdeg α + wt i) i α le_rfl).1

private lemma bwOp_hasWdegLe_monomial (i : Fin 6) (α : Fin 6 →₀ ℕ) :
    hasWdegLe K (wdeg α + wt i) (bwOp K i (MvPolynomial.monomial α 1)) := by
  rw [bwOp_monomial]
  exact (actMon_sub_deg K (wdeg α + wt i) i α le_rfl).2

private lemma bwOp_hasWdegLe (i : Fin 6) {d : ℕ} {p : Poly6 K} (hp : hasWdegLe K d p) :
    hasWdegLe K (d + wt i) (bwOp K i p) := by
  rw [bwOp_apply_eq_sum]
  apply hasWdegLe_sum
  intro α hα
  exact hasWdegLe_smul K _ (hasWdegLe_mono K (by have := hp α hα; omega)
    (bwOp_hasWdegLe_monomial K i α))

private lemma bwOp_monomial_le (i : Fin 6) (α : Fin 6 →₀ ℕ)
    (h : ∀ t : Fin 6, t < i → α t = 0) :
    bwOp K i (MvPolynomial.monomial α 1) = MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
  rw [bwOp_monomial]
  have hpos : 1 ≤ wdeg α + wt i := by have := wt_pos i; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wdeg α + wt i ≠ 0)
  rw [hd]
  unfold actMon
  by_cases h0 : α = 0
  · rw [dif_pos h0]
  · rw [dif_neg h0]
    dsimp only
    rw [if_neg]
    intro hji
    have hpos_m : 0 < α (minSupp α h0) := minSupp_pos α h0
    have hzero := h (minSupp α h0) hji
    omega

/-- Explicit commutator operator `[bwOp i, bwOp j]` for `j < i`. -/
noncomputable def bwComm (i j : Fin 6) : Module.End K (Poly6 K) :=
  if i = 2 ∧ j = 1 then bwOp K 3
  else if i = 3 ∧ j = 1 then (-2 : K) • bwOp K 1
  else if i = 3 ∧ j = 2 then (2 : K) • bwOp K 2
  else if i = 4 ∧ j = 2 then -bwOp K 5
  else if i = 4 ∧ j = 3 then bwOp K 4
  else if i = 5 ∧ j = 1 then -bwOp K 4
  else if i = 5 ∧ j = 3 then -bwOp K 5
  else if i = 5 ∧ j = 4 then (4 : K) • (bwOp K 1 * bwOp K 2) +
      bwOp K 3 * bwOp K 3 + (2 : K) • bwOp K 3 - bwOp K 0
  else 0

private lemma linExt_actMon_eq_bwOp {d d' : ℕ} (i : Fin 6) {p : Poly6 K}
    (hp : hasWdegLe K d p) (hd : d + wt i ≤ d') :
    linExt K (actMon K d' i) p = bwOp K i p := by
  rw [bwOp_apply_eq_sum]
  unfold linExt
  apply Finset.sum_congr rfl
  intro α hα
  rw [bwOp_monomial, actMon_eq_of_le K (d₁ := wdeg α + wt i) (d₂ := d')
    (by have := hp α hα; omega) i α le_rfl]

private lemma commAct_eq_bwComm {d : ℕ} (i j : Fin 6) (hji : j < i) (α' : Fin 6 →₀ ℕ)
    (hd : wdeg α' + wt j + wt i ≤ d + 1) :
    commAct K (actMon K d) i j α' = bwComm K i j (MvPolynomial.monomial α' 1) := by
  fin_cases i <;> fin_cases j <;>
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5,
      wt_0, wt_1, wt_2, wt_3, wt_4, wt_5] at hji hd ⊢ <;>
    try (exfalso; revert hji; decide)
  all_goals simp only [commAct, bwComm, Fin.reduceEq, and_self, and_false, false_and,
    ite_true, ite_false, LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply]
  all_goals try rfl
  · rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_3]; omega) 3 α' le_rfl]
  · rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_1]; omega) 1 α' le_rfl]
  · rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_2]; omega) 2 α' le_rfl]
  · rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_5]; omega) 5 α' le_rfl]
  · rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_4]; omega) 4 α' le_rfl]
  · rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_4]; omega) 4 α' le_rfl]
  · rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_5]; omega) 5 α' le_rfl]
  · have h2 : actMon K d 2 α' = bwOp K 2 (MvPolynomial.monomial α' 1) := by
      rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_2]; omega) 2 α' le_rfl]
    have h3 : actMon K d 3 α' = bwOp K 3 (MvPolynomial.monomial α' 1) := by
      rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_3]; omega) 3 α' le_rfl]
    have h0' : actMon K d 0 α' = bwOp K 0 (MvPolynomial.monomial α' 1) := by
      rw [bwOp_monomial, actMon_eq_of_le K (by rw [wt_0]; omega) 0 α' le_rfl]
    rw [h2, h3, h0']
    rw [linExt_actMon_eq_bwOp K 1 (bwOp_hasWdegLe_monomial K 2 α') (by rw [wt_2, wt_1]; omega),
        linExt_actMon_eq_bwOp K 3 (bwOp_hasWdegLe_monomial K 3 α') (by rw [wt_3]; omega)]

private lemma bwOp_monomial_gt (i : Fin 6) (α : Fin 6 →₀ ℕ) (h0 : α ≠ 0)
    (hji : minSupp α h0 < i) :
    bwOp K i (MvPolynomial.monomial α 1) =
      bwOp K (minSupp α h0) (bwOp K i (MvPolynomial.monomial (α - Finsupp.single (minSupp α h0) 1) 1)) +
      bwComm K i (minSupp α h0) (MvPolynomial.monomial (α - Finsupp.single (minSupp α h0) 1) 1) := by
  set j := minSupp α h0
  set α' := α - Finsupp.single j 1
  have hjpos : 0 < α j := minSupp_pos α h0
  have hwα' : wdeg α' + wt j = wdeg α := wdeg_sub_single α j hjpos
  have hwtj : 1 ≤ wt j := wt_pos j
  have hwti : 1 ≤ wt i := wt_pos i
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wdeg α + wt i ≠ 0)
  have hα'_le : wdeg α' + wt i ≤ d := by omega
  have hα'_act : actMon K d i α' = bwOp K i (MvPolynomial.monomial α' 1) := by
    rw [bwOp_monomial, actMon_eq_of_le K hα'_le i α' le_rfl]
  have hrem_deg : hasWdegLe K (wdeg α' + wt i - 1)
      (bwOp K i (MvPolynomial.monomial α' 1) - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) :=
    bwOp_sub_hasWdegLe K i α'
  have hlin : linExt K (actMon K d j)
      (bwOp K i (MvPolynomial.monomial α' 1) - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) =
      bwOp K j (bwOp K i (MvPolynomial.monomial α' 1) - MvPolynomial.monomial (α' + Finsupp.single i 1) 1) :=
    linExt_actMon_eq_bwOp K j hrem_deg (by omega)
  have hj_lead : bwOp K j (MvPolynomial.monomial (α' + Finsupp.single i 1) 1) =
      MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
    rw [bwOp_monomial_le K j (α' + Finsupp.single i 1)]
    · refine congrArg (fun β => MvPolynomial.monomial β (1 : K)) ?_
      calc α' + Finsupp.single i 1 + Finsupp.single j 1
          = (α' + Finsupp.single j 1) + Finsupp.single i 1 := by abel
        _ = α + Finsupp.single i 1 := by rw [add_single_sub_single α j hjpos]
    · intro t ht
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (ne_of_gt (lt_trans ht hji)),
        add_zero]
      exact le_of_sub_single_ne_zero α h0 t ht
  have hcomm : commAct K (actMon K d) i j α' = bwComm K i j (MvPolynomial.monomial α' 1) :=
    commAct_eq_bwComm K i j hji α' (by omega)
  rw [bwOp_monomial, hd]
  unfold actMon
  rw [dif_neg h0]
  dsimp only
  rw [if_pos hji, hα'_act, hlin, hcomm, map_sub, hj_lead]
  abel

/-! ### Part 2: Commutation relations of `bwOp` and algebra representation `bwRep` -/

private lemma minSupp_add_single_of_le (α : Fin 6 →₀ ℕ) (j : Fin 6)
    (h : ∀ t : Fin 6, t < j → α t = 0) :
    minSupp (α + Finsupp.single j 1) (by
      intro h0
      have := congrArg (fun f => f j) h0
      simp at this) = j := by
  have hne : α + Finsupp.single j 1 ≠ 0 := by
    intro h0
    have := congrArg (fun f => f j) h0
    simp at this
  apply le_antisymm
  · apply minSupp_le
    simp
  · by_contra hlt
    push Not at hlt
    have hpos := minSupp_pos (α + Finsupp.single j 1) hne
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (ne_of_gt hlt), add_zero] at hpos
    have hz := h _ hlt
    omega

private lemma bwOp_jacobi (i j k : Fin 6) (hji : j < i) (hkj : k < j)
    (d₀ : ℕ) (p' : Poly6 K) (hp'_deg : hasWdegLe K d₀ p')
    (hc : ∀ (a b : Fin 6) (d : ℕ) (p : Poly6 K),
      b < a → hasWdegLe K d p → d + wt a + wt b < d₀ + wt k + wt i + wt j →
      bwOp K a (bwOp K b p) = bwOp K b (bwOp K a p) + bwComm K a b p) :
    bwOp K k (bwComm K i j p') +
      (bwComm K i k (bwOp K j p') - bwOp K j (bwComm K i k p')) +
      (bwOp K i (bwComm K j k p') - bwComm K j k (bwOp K i p')) =
    bwComm K i j (bwOp K k p') := by
  have hc_sub : ∀ (a b : Fin 6) (d : ℕ) (p : Poly6 K),
      b < a → hasWdegLe K d p → d + wt a + wt b < d₀ + wt k + wt i + wt j →
      bwOp K a (bwOp K b p) - bwOp K b (bwOp K a p) = bwComm K a b p := fun a b d p hba hp hlt =>
    sub_eq_of_eq_add' (hc a b d p hba hp hlt)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5,
      wt_0, wt_1, wt_2, wt_3, wt_4, wt_5] at hji hkj hc hc_sub ⊢ <;>
    try (exfalso; revert hji hkj; decide)
  all_goals simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
    LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_zero, map_neg,
    map_smul, map_add, map_sub]
  -- 1. (i=2, j=1, k=0)
  · have h30 := hc_sub 3 0 d₀ p' (by decide) hp'_deg (by rw [wt_3, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h30
    rw [sub_eq_zero.mp h30]; abel
  -- 2. (i=3, j=1, k=0)
  · have h10 := hc_sub 1 0 d₀ p' (by decide) hp'_deg (by rw [wt_1, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h10
    rw [sub_eq_zero.mp h10]; abel
  -- 3. (i=3, j=2, k=0)
  · have h20 := hc_sub 2 0 d₀ p' (by decide) hp'_deg (by rw [wt_2, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h20
    rw [sub_eq_zero.mp h20]; abel
  -- 4. (i=3, j=2, k=1): (H, E, F)
  · have h21 := hc 2 1 d₀ p' (by decide) hp'_deg (by rw [wt_2, wt_1]; omega)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h21
    rw [h21]; module
  -- 5. (i=4, j=1, k=0)
  · abel
  -- 6. (i=4, j=2, k=0)
  · have h50 := hc_sub 5 0 d₀ p' (by decide) hp'_deg (by rw [wt_5, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h50
    rw [sub_eq_zero.mp h50]; abel
  -- 7. (i=4, j=2, k=1): (V, E, F)
  · have h51 := hc 5 1 d₀ p' (by decide) hp'_deg (by rw [wt_5, wt_1]; omega)
    have h43 := hc 4 3 d₀ p' (by decide) hp'_deg (by rw [wt_4, wt_3]; omega)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      LinearMap.neg_apply] at h51 h43
    rw [h51, h43]; abel
  -- 8. (i=4, j=3, k=0)
  · have h40 := hc_sub 4 0 d₀ p' (by decide) hp'_deg (by rw [wt_4, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h40
    rw [sub_eq_zero.mp h40]; abel
  -- 9. (i=4, j=3, k=1): (V, H, F)
  · have h41 := hc_sub 4 1 d₀ p' (by decide) hp'_deg (by rw [wt_4, wt_1]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h41
    rw [sub_eq_zero.mp h41]; module
  -- 10. (i=4, j=3, k=2): (V, H, E)
  · have h42 := hc 4 2 d₀ p' (by decide) hp'_deg (by rw [wt_4, wt_2]; omega)
    have h53 := hc 5 3 d₀ p' (by decide) hp'_deg (by rw [wt_5, wt_3]; omega)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      LinearMap.neg_apply] at h42 h53
    rw [h42, h53]; module
  -- 11. (i=5, j=1, k=0)
  · have h40 := hc_sub 4 0 d₀ p' (by decide) hp'_deg (by rw [wt_4, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h40
    rw [sub_eq_zero.mp h40]; abel
  -- 12. (i=5, j=2, k=0)
  · abel
  -- 13. (i=5, j=2, k=1): (U, E, F)
  · have h42 := hc 4 2 d₀ p' (by decide) hp'_deg (by rw [wt_4, wt_2]; omega)
    have h53 := hc 5 3 d₀ p' (by decide) hp'_deg (by rw [wt_5, wt_3]; omega)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      LinearMap.neg_apply] at h42 h53
    rw [h42, h53]; abel
  -- 14. (i=5, j=3, k=0)
  · have h50 := hc_sub 5 0 d₀ p' (by decide) hp'_deg (by rw [wt_5, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h50
    rw [sub_eq_zero.mp h50]; abel
  -- 15. (i=5, j=3, k=1): (U, H, F)
  · have h51 := hc 5 1 d₀ p' (by decide) hp'_deg (by rw [wt_5, wt_1]; omega)
    have h43 := hc 4 3 d₀ p' (by decide) hp'_deg (by rw [wt_4, wt_3]; omega)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      LinearMap.neg_apply] at h51 h43
    rw [h51, h43]; module
  -- 16. (i=5, j=3, k=2): (U, H, E)
  · have h52 := hc_sub 5 2 d₀ p' (by decide) hp'_deg (by rw [wt_5, wt_2]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h52
    rw [sub_eq_zero.mp h52]; module
  -- 17. (i=5, j=4, k=0): (U, V, C)
  · have h20 := hc_sub 2 0 d₀ p' (by decide) hp'_deg (by rw [wt_2, wt_0]; omega)
    have h10 := hc_sub 1 0 (d₀ + 1) (bwOp K 2 p') (by decide)
      (bwOp_hasWdegLe K 2 hp'_deg) (by rw [wt_1, wt_0]; omega)
    have h30 := hc_sub 3 0 d₀ p' (by decide) hp'_deg (by rw [wt_3, wt_0]; omega)
    have h30' := hc_sub 3 0 (d₀ + 1) (bwOp K 3 p') (by decide)
      (bwOp_hasWdegLe K 3 hp'_deg) (by rw [wt_3, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false, LinearMap.zero_apply] at h20 h10 h30 h30'
    rw [sub_eq_zero.mp h20, sub_eq_zero.mp h10, sub_eq_zero.mp h30, sub_eq_zero.mp h30']
    abel
  -- 18. (i=5, j=4, k=1): (U, V, F)
  · have h21 := hc 2 1 d₀ p' (by decide) hp'_deg (by rw [wt_2, wt_1]; omega)
    have h31 := hc 3 1 d₀ p' (by decide) hp'_deg (by rw [wt_3, wt_1]; omega)
    have h31' := hc 3 1 (d₀ + 1) (bwOp K 3 p') (by decide)
      (bwOp_hasWdegLe K 3 hp'_deg) (by rw [wt_3, wt_1]; omega)
    have h10 := hc_sub 1 0 d₀ p' (by decide) hp'_deg (by rw [wt_1, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      LinearMap.zero_apply, LinearMap.smul_apply] at h21 h31 h31' h10
    have h10' : bwOp K 1 (bwOp K 0 p') = bwOp K 0 (bwOp K 1 p') := sub_eq_zero.mp h10
    rw [h21, h31, h10']
    simp only [map_add, map_smul]
    rw [h31', h31]
    module
  -- 19. (i=5, j=4, k=2): (U, V, E)
  · have h21 := hc 2 1 (d₀ + 1) (bwOp K 2 p') (by decide)
      (bwOp_hasWdegLe K 2 hp'_deg) (by rw [wt_2, wt_1]; omega)
    have h32 := hc 3 2 d₀ p' (by decide) hp'_deg (by rw [wt_3, wt_2]; omega)
    have h32' := hc 3 2 (d₀ + 1) (bwOp K 3 p') (by decide)
      (bwOp_hasWdegLe K 3 hp'_deg) (by rw [wt_3, wt_2]; omega)
    have h20 := hc_sub 2 0 d₀ p' (by decide) hp'_deg (by rw [wt_2, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      LinearMap.zero_apply, LinearMap.smul_apply] at h21 h32 h32' h20
    have h20' : bwOp K 2 (bwOp K 0 p') = bwOp K 0 (bwOp K 2 p') := sub_eq_zero.mp h20
    rw [h21, h32, h20']
    simp only [map_add, map_smul]
    rw [h32', h32]
    module
  -- 20. (i=5, j=4, k=3): (U, V, H)
  · have h32 := hc 3 2 d₀ p' (by decide) hp'_deg (by rw [wt_3, wt_2]; omega)
    have h31 := hc 3 1 (d₀ + 1) (bwOp K 2 p') (by decide)
      (bwOp_hasWdegLe K 2 hp'_deg) (by rw [wt_3, wt_1]; omega)
    have h30 := hc_sub 3 0 d₀ p' (by decide) hp'_deg (by rw [wt_3, wt_0]; omega)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      LinearMap.zero_apply, LinearMap.smul_apply] at h32 h31 h30
    have h30' : bwOp K 3 (bwOp K 0 p') = bwOp K 0 (bwOp K 3 p') := sub_eq_zero.mp h30
    rw [h31, h32, h30']
    simp only [map_add, map_smul]
    module

private lemma bwOp_comm_monomial :
    ∀ (N : ℕ) (i j : Fin 6) (α : Fin 6 →₀ ℕ),
      j < i →
      6 * (wdeg α + wt i + wt j) + j.val ≤ N →
      bwOp K i (bwOp K j (MvPolynomial.monomial α 1)) -
        bwOp K j (bwOp K i (MvPolynomial.monomial α 1)) =
      bwComm K i j (MvPolynomial.monomial α 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro i j α hji hN
    by_cases hle : ∀ t : Fin 6, t < j → α t = 0
    · have hne : α + Finsupp.single j 1 ≠ 0 := by
        intro h0
        have := congrArg (fun f => f j) h0
        simp at this
      have hms : minSupp (α + Finsupp.single j 1) hne = j :=
        minSupp_add_single_of_le α j hle
      have hsub : α + Finsupp.single j 1 - Finsupp.single j 1 = α := by
        ext t
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases h : j = t <;> simp [h]
      rw [bwOp_monomial_le K j α hle]
      rw [bwOp_monomial_gt K i (α + Finsupp.single j 1) hne (by rw [hms]; exact hji)]
      rw [hms, hsub]
      abel
    · push Not at hle
      have h0 : α ≠ 0 := by
        rcases hle with ⟨t, _, ht⟩
        intro hzero; rw [hzero] at ht; simp at ht
      set k := minSupp α h0
      have hkj : k < j := by
        rcases hle with ⟨t, htj, htne⟩
        exact lt_of_le_of_lt (minSupp_le α h0 t htne) htj
      have hki : k < i := lt_trans hkj hji
      set α' := α - Finsupp.single k 1
      set p' : Poly6 K := MvPolynomial.monomial α' 1
      have hkpos : 0 < α k := minSupp_pos α h0
      have hwα' : wdeg α' + wt k = wdeg α := wdeg_sub_single α k hkpos
      have hwtk : 1 ≤ wt k := wt_pos k
      have hwti : 1 ≤ wt i := wt_pos i
      have hwtj : 1 ≤ wt j := wt_pos j
      have hp'_deg : hasWdegLe K (wdeg α') p' := hasWdegLe_monomial K 1 le_rfl
      have hα_eq : MvPolynomial.monomial α 1 = bwOp K k p' := by
        rw [bwOp_monomial_le K k α' (fun t ht => le_of_sub_single_ne_zero α h0 t ht)]
        rw [add_single_sub_single α k hkpos]
      have ih_poly : ∀ (a b : Fin 6) (d : ℕ) (p : Poly6 K),
          b < a → hasWdegLe K d p → 6 * (d + wt a + wt b) + b.val < N →
          bwOp K a (bwOp K b p) - bwOp K b (bwOp K a p) = bwComm K a b p := by
        intro a b d p hba hp hN'
        rw [MvPolynomial.as_sum p]
        simp only [map_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro β hβ
        have h1 : MvPolynomial.monomial β (MvPolynomial.coeff β p) =
            MvPolynomial.coeff β p • MvPolynomial.monomial β 1 := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
        congr 1
        exact ih _ hN' a b β hba (by have := hp β hβ; omega)
      have hjk : bwOp K j (bwOp K k p') = bwOp K k (bwOp K j p') + bwComm K j k p' := by
        have := ih_poly j k (wdeg α') p' hkj hp'_deg (by have := k.isLt; omega)
        exact eq_add_of_sub_eq' this
      have hik : bwOp K i (bwOp K k p') = bwOp K k (bwOp K i p') + bwComm K i k p' := by
        have := ih_poly i k (wdeg α') p' hki hp'_deg (by have := k.isLt; omega)
        exact eq_add_of_sub_eq' this
      have hik_j : bwOp K i (bwOp K k (bwOp K j p')) =
          bwOp K k (bwOp K i (bwOp K j p')) + bwComm K i k (bwOp K j p') := by
        have := ih_poly i k (wdeg α' + wt j) (bwOp K j p') hki (bwOp_hasWdegLe K j hp'_deg)
          (by have : k.val < j.val := hkj; omega)
        exact eq_add_of_sub_eq' this
      have hjk_i : bwOp K j (bwOp K k (bwOp K i p')) =
          bwOp K k (bwOp K j (bwOp K i p')) + bwComm K j k (bwOp K i p') := by
        have := ih_poly j k (wdeg α' + wt i) (bwOp K i p') hkj (bwOp_hasWdegLe K i hp'_deg)
          (by have : k.val < j.val := hkj; omega)
        exact eq_add_of_sub_eq' this
      have hij : bwOp K i (bwOp K j p') - bwOp K j (bwOp K i p') = bwComm K i j p' :=
        ih_poly i j (wdeg α') p' hji hp'_deg (by omega)
      rw [hα_eq, hjk, map_add, hik_j, hik, map_add, hjk_i]
      have hstep :
          bwOp K k (bwOp K i (bwOp K j p')) + bwComm K i k (bwOp K j p') +
            bwOp K i (bwComm K j k p') -
          (bwOp K k (bwOp K j (bwOp K i p')) + bwComm K j k (bwOp K i p') +
            bwOp K j (bwComm K i k p')) =
          bwOp K k (bwComm K i j p') +
            (bwComm K i k (bwOp K j p') - bwOp K j (bwComm K i k p')) +
            (bwOp K i (bwComm K j k p') - bwComm K j k (bwOp K i p')) := by
        rw [← hij, map_sub]
        abel
      rw [hstep]
      exact bwOp_jacobi K i j k hji hkj (wdeg α') p' hp'_deg (fun a b d p hba hp hlt => by
        have := ih_poly a b d p hba hp (by have := b.isLt; omega)
        exact eq_add_of_sub_eq' this)

private lemma bwOp_comm (i j : Fin 6) (hji : j < i) :
    bwOp K i * bwOp K j - bwOp K j * bwOp K i = bwComm K i j := by
  apply LinearMap.ext
  intro p
  rw [MvPolynomial.as_sum p]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  have h1 : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
      MvPolynomial.coeff α p • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
  congr 1
  exact bwOp_comm_monomial K _ i j α hji le_rfl

private lemma bwOp_mul_eq (i j : Fin 6) (hji : j < i) :
    bwOp K i * bwOp K j = bwOp K j * bwOp K i + bwComm K i j :=
  eq_add_of_sub_eq' (bwOp_comm K i j hji)

/-! ### Part 3: PBW Basis, Weighted Filtration, Leading Terms, Domain, Right Ore, and DM -/

/-- Exact relation `rM` from `OMA.R_mo_365710_R1_H3_R1_H4_R1.H1`. -/
def rM : FreeAlgebra K (Fin 6) → FreeAlgebra K (Fin 6) → Prop :=
  let ιM := FreeAlgebra.ι K (X := Fin 6)
  fun a b =>
    (∃ i : Fin 6, a = ιM 5 * ιM i ∧ b = ιM i * ιM 5) ∨
    (a = ιM 2 * ιM 0 ∧ b = ιM 0 * ιM 2 + 2 * ιM 0) ∨
    (a = ιM 2 * ιM 1 ∧ b = ιM 1 * ιM 2 - 2 * ιM 1) ∨
    (a = ιM 0 * ιM 1 ∧ b = ιM 1 * ιM 0 + ιM 2) ∨
    (a = ιM 2 * ιM 3 ∧ b = ιM 3 * ιM 2 + ιM 3) ∨
    (a = ιM 2 * ιM 4 ∧ b = ιM 4 * ιM 2 - ιM 4) ∨
    (a = ιM 0 * ιM 3 ∧ b = ιM 3 * ιM 0) ∨
    (a = ιM 0 * ιM 4 ∧ b = ιM 4 * ιM 0 + ιM 3) ∨
    (a = ιM 1 * ιM 3 ∧ b = ιM 3 * ιM 1 + ιM 4) ∨
    (a = ιM 1 * ιM 4 ∧ b = ιM 4 * ιM 1) ∨
    (a = ιM 3 * ιM 4 ∧ b = ιM 4 * ιM 3 + 2 * (ιM 0 * ιM 1 + ιM 1 * ιM 0) + ιM 2 * ιM 2 - ιM 5)

abbrev AlgM := (ringConGen (rM K)).Quotient

private lemma algM_smul_eq (c : K) (a : AlgM K) : c • a = algebraMap K (AlgM K) c * a := by
  rcases Quotient.exists_rep a with ⟨p, rfl⟩
  change RingCon.mk' (ringConGen (rM K)) (c • p) =
    RingCon.mk' (ringConGen (rM K)) (algebraMap K (FreeAlgebra K (Fin 6)) c * p)
  rw [Algebra.smul_def]

private lemma algM_add_smul (c₁ c₂ : K) (a : AlgM K) : (c₁ + c₂) • a = c₁ • a + c₂ • a := by
  simp only [algM_smul_eq, map_add, add_mul]

private lemma algM_zero_smul (a : AlgM K) : (0 : K) • a = 0 := by
  simp only [algM_smul_eq, map_zero, zero_mul]

private lemma algM_neg_smul (c : K) (a : AlgM K) : (-c) • a = -(c • a) := by
  rw [algM_smul_eq, algM_smul_eq, map_neg]
  exact neg_mul (algebraMap K (AlgM K) c) a

private lemma algM_nat_smul (n : ℕ) (a : AlgM K) : (n : K) • a = (n : AlgM K) * a := by
  simp only [algM_smul_eq, map_natCast]

/-- Map from `rM` generator index `(0:E, 1:F, 2:H, 3:U, 4:V, 5:C)` to PBW index `(0:C, 1:F, 2:E, 3:H, 4:V, 5:U)`. -/
def pbwIdx : Fin 6 → Fin 6
  | 0 => 2
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 4
  | 5 => 0

/-- Inverse map from PBW index `(0:C, 1:F, 2:E, 3:H, 4:V, 5:U)` to `rM` index `(0:E, 1:F, 2:H, 3:U, 4:V, 5:C)`. -/
def rmIdx : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 4
  | 5 => 3

private lemma pbwIdx_rmIdx (i : Fin 6) : pbwIdx (rmIdx i) = i := by
  fin_cases i <;> rfl

noncomputable def bwFreeHom : FreeAlgebra K (Fin 6) →ₐ[K] Module.End K (Poly6 K) :=
  FreeAlgebra.lift K (fun idx : Fin 6 => bwOp K (pbwIdx idx))

private lemma bwFreeHom_ker : ringConGen (rM K) ≤ RingCon.ker (bwFreeHom K).toRingHom := by
  rw [RingCon.ringConGen_le]
  intro a b hr
  change bwFreeHom K a = bwFreeHom K b
  have hι : ∀ idx : Fin 6, bwFreeHom K (FreeAlgebra.ι K idx) = bwOp K (pbwIdx idx) := fun idx =>
    FreeAlgebra.lift_ι_apply _ idx
  have h2_smul : ∀ (T : Module.End K (Poly6 K)), (2 : Module.End K (Poly6 K)) * T = (2 : K) • T := by
    intro T; ext p; simp [two_mul, two_smul]
  rcases hr with ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- C * g_i = g_i * C
    simp only [map_mul, hι, pbwIdx]
    fin_cases i
    · have h := bwOp_comm K 2 0 (by decide); simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false] at h; exact (sub_eq_zero.mp h).symm
    · have h := bwOp_comm K 1 0 (by decide); simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false] at h; exact (sub_eq_zero.mp h).symm
    · have h := bwOp_comm K 3 0 (by decide); simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false] at h; exact (sub_eq_zero.mp h).symm
    · have h := bwOp_comm K 5 0 (by decide); simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false] at h; exact (sub_eq_zero.mp h).symm
    · have h := bwOp_comm K 4 0 (by decide); simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false] at h; exact (sub_eq_zero.mp h).symm
    · rfl
  · -- H * E = E * H + 2 * E
    simp only [map_mul, map_add, map_ofNat, hι, pbwIdx, h2_smul]
    have h := bwOp_mul_eq K 3 2 (by decide)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
    exact h
  · -- H * F = F * H - 2 * F
    simp only [map_mul, map_sub, map_ofNat, hι, pbwIdx, h2_smul]
    have h := bwOp_mul_eq K 3 1 (by decide)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
    rw [h]; module
  · -- E * F = F * E + H
    simp only [map_mul, map_add, hι, pbwIdx]
    have h := bwOp_mul_eq K 2 1 (by decide)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
    exact h
  · -- H * U = U * H + U
    simp only [map_mul, map_add, hι, pbwIdx]
    have h := bwOp_comm K 5 3 (by decide)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
    have h' := congrArg Neg.neg h
    simp only [neg_sub, neg_neg] at h'
    exact eq_add_of_sub_eq' h'
  · -- H * V = V * H - V
    simp only [map_mul, map_sub, hι, pbwIdx]
    have h := bwOp_mul_eq K 4 3 (by decide)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
    exact eq_sub_of_add_eq h.symm
  · -- E * U = U * E
    simp only [map_mul, hι, pbwIdx]
    have h := bwOp_comm K 5 2 (by decide)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false] at h
    exact (sub_eq_zero.mp h).symm
  · -- E * V = V * E + U
    simp only [map_mul, map_add, hι, pbwIdx]
    have h := bwOp_comm K 4 2 (by decide)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
    have h' := congrArg Neg.neg h
    simp only [neg_sub, neg_neg] at h'
    exact eq_add_of_sub_eq' h'
  · -- F * U = U * F + V
    simp only [map_mul, map_add, hι, pbwIdx]
    have h := bwOp_comm K 5 1 (by decide)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
    have h' := congrArg Neg.neg h
    simp only [neg_sub, neg_neg] at h'
    exact eq_add_of_sub_eq' h'
  · -- F * V = V * F
    simp only [map_mul, hι, pbwIdx]
    have h := bwOp_comm K 4 1 (by decide)
    simp only [bwComm, Fin.reduceEq, and_false, false_and, ite_false] at h
    exact (sub_eq_zero.mp h).symm
  · -- U * V = V * U + 2 * (E * F + F * E) + H * H - C
    simp only [map_mul, map_add, map_sub, map_ofNat, hι, pbwIdx, h2_smul]
    have h54 := bwOp_mul_eq K 5 4 (by decide)
    have h21 := bwOp_mul_eq K 2 1 (by decide)
    simp only [bwComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h54 h21
    rw [h54, h21]
    module

/-- Birkhoff-Witt algebra representation `AlgM K →ₐ[K] End_K(Poly6 K)`. -/
noncomputable def bwRep : AlgM K →ₐ[K] Module.End K (Poly6 K) :=
  (ringConGen (rM K)).liftₐ (bwFreeHom K) (bwFreeHom_ker K)

/-- Evaluation map `ev a = bwRep a 1 : Poly6 K`. -/
noncomputable def ev : AlgM K →ₗ[K] Poly6 K :=
  { toFun := fun a => bwRep K a 1
    map_add' := fun a b => by rw [map_add, LinearMap.add_apply]
    map_smul' := fun c a => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }

/-- Generators of `AlgM K` in PBW order `(0:C, 1:F, 2:E, 3:H, 4:V, 5:U)`. -/
noncomputable def mgen (i : Fin 6) : AlgM K :=
  RingCon.mk' (ringConGen (rM K)) (FreeAlgebra.ι K (rmIdx i))

private lemma bwRep_mgen (i : Fin 6) : bwRep K (mgen K i) = bwOp K i := by
  change (ringConGen (rM K)).liftₐ (bwFreeHom K) (bwFreeHom_ker K)
    (RingCon.mk' (ringConGen (rM K)) (FreeAlgebra.ι K (rmIdx i))) = bwOp K i
  change bwFreeHom K (FreeAlgebra.ι K (rmIdx i)) = bwOp K i
  rw [bwFreeHom, FreeAlgebra.lift_ι_apply, pbwIdx_rmIdx]

/-- Ordered PBW monomial `C^{α 0} F^{α 1} E^{α 2} H^{α 3} V^{α 4} U^{α 5}` in `AlgM K`. -/
noncomputable def mmon (α : Fin 6 →₀ ℕ) : AlgM K :=
  mgen K 0 ^ α 0 * mgen K 1 ^ α 1 * mgen K 2 ^ α 2 *
    mgen K 3 ^ α 3 * mgen K 4 ^ α 4 * mgen K 5 ^ α 5

private lemma bwOp_pow_monomial_le (i : Fin 6) (n : ℕ) (α : Fin 6 →₀ ℕ)
    (h : ∀ t : Fin 6, t < i → α t = 0) :
    ((bwOp K i) ^ n) (MvPolynomial.monomial α 1) =
      MvPolynomial.monomial (α + Finsupp.single i n) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, bwOp_monomial_le]
    · refine congrArg (fun β => MvPolynomial.monomial β (1 : K)) ?_
      rw [add_assoc, ← Finsupp.single_add]
    · intro t ht
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (ne_of_gt ht), add_zero]
      exact h t ht

private lemma ev_mmon (α : Fin 6 →₀ ℕ) : ev K (mmon K α) = MvPolynomial.monomial α 1 := by
  change bwRep K (mmon K α) 1 = MvPolynomial.monomial α 1
  have hone : (1 : Poly6 K) = MvPolynomial.monomial 0 1 := by
    rw [MvPolynomial.monomial_zero']
    simp
  rw [mmon, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_pow, map_pow, map_pow, map_pow, map_pow, map_pow,
    bwRep_mgen, bwRep_mgen, bwRep_mgen, bwRep_mgen, bwRep_mgen, bwRep_mgen]
  simp only [Module.End.mul_apply, hone]
  rw [bwOp_pow_monomial_le K 5 (α 5) 0 (fun t _ => by simp)]
  rw [bwOp_pow_monomial_le K 4 (α 4) _ (fun t ht => by
    simp only [zero_add, Finsupp.single_apply, if_neg (ne_of_gt (lt_trans ht (by decide : (4 : Fin 6) < 5)))] )]
  rw [bwOp_pow_monomial_le K 3 (α 3) _ (fun t ht => by
    simp only [zero_add, Finsupp.add_apply, Finsupp.single_apply]
    rw [if_neg (ne_of_gt (lt_trans ht (by decide : (3 : Fin 6) < 5))),
        if_neg (ne_of_gt (lt_trans ht (by decide : (3 : Fin 6) < 4)))]; rfl)]
  rw [bwOp_pow_monomial_le K 2 (α 2) _ (fun t ht => by
    simp only [zero_add, Finsupp.add_apply, Finsupp.single_apply]
    rw [if_neg (ne_of_gt (lt_trans ht (by decide : (2 : Fin 6) < 5))),
        if_neg (ne_of_gt (lt_trans ht (by decide : (2 : Fin 6) < 4))),
        if_neg (ne_of_gt (lt_trans ht (by decide : (2 : Fin 6) < 3)))]; rfl)]
  rw [bwOp_pow_monomial_le K 1 (α 1) _ (fun t ht => by
    simp only [zero_add, Finsupp.add_apply, Finsupp.single_apply]
    rw [if_neg (ne_of_gt (lt_trans ht (by decide : (1 : Fin 6) < 5))),
        if_neg (ne_of_gt (lt_trans ht (by decide : (1 : Fin 6) < 4))),
        if_neg (ne_of_gt (lt_trans ht (by decide : (1 : Fin 6) < 3))),
        if_neg (ne_of_gt (lt_trans ht (by decide : (1 : Fin 6) < 2)))]; rfl)]
  rw [bwOp_pow_monomial_le K 0 (α 0) _ (fun t ht => by omega)]
  refine congrArg (fun β => MvPolynomial.monomial β (1 : K)) ?_
  ext i
  fin_cases i <;> simp

private lemma mgen_mul_mmon_of_le (i : Fin 6) (α : Fin 6 →₀ ℕ)
    (h : ∀ t : Fin 6, t < i → α t = 0) :
    mgen K i * mmon K α = mmon K (α + Finsupp.single i 1) := by
  fin_cases i <;> simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5] at h ⊢
  · simp [mmon, pow_succ', mul_assoc]
  · have h0 : α 0 = 0 := h 0 (by decide)
    simp [mmon, h0, pow_succ', mul_assoc]
  · have h0 : α 0 = 0 := h 0 (by decide)
    have h1 : α 1 = 0 := h 1 (by decide)
    simp [mmon, h0, h1, pow_succ', mul_assoc]
  · have h0 : α 0 = 0 := h 0 (by decide)
    have h1 : α 1 = 0 := h 1 (by decide)
    have h2 : α 2 = 0 := h 2 (by decide)
    simp [mmon, h0, h1, h2, pow_succ', mul_assoc]
  · have h0 : α 0 = 0 := h 0 (by decide)
    have h1 : α 1 = 0 := h 1 (by decide)
    have h2 : α 2 = 0 := h 2 (by decide)
    have h3 : α 3 = 0 := h 3 (by decide)
    simp [mmon, h0, h1, h2, h3, pow_succ', mul_assoc]
  · have h0 : α 0 = 0 := h 0 (by decide)
    have h1 : α 1 = 0 := h 1 (by decide)
    have h2 : α 2 = 0 := h 2 (by decide)
    have h3 : α 3 = 0 := h 3 (by decide)
    have h4 : α 4 = 0 := h 4 (by decide)
    simp [mmon, h0, h1, h2, h3, h4, pow_succ', mul_assoc]

/-- Commutator elements in `AlgM K` matching `bwComm`. -/
noncomputable def mComm (i j : Fin 6) : AlgM K :=
  if i = 2 ∧ j = 1 then mgen K 3
  else if i = 3 ∧ j = 1 then (-2 : K) • mgen K 1
  else if i = 3 ∧ j = 2 then (2 : K) • mgen K 2
  else if i = 4 ∧ j = 2 then -mgen K 5
  else if i = 4 ∧ j = 3 then mgen K 4
  else if i = 5 ∧ j = 1 then -mgen K 4
  else if i = 5 ∧ j = 3 then -mgen K 5
  else if i = 5 ∧ j = 4 then (4 : K) • (mgen K 1 * mgen K 2) +
      mgen K 3 * mgen K 3 + (2 : K) • mgen K 3 - mgen K 0
  else 0

private lemma mgen_rel {a b : FreeAlgebra K (Fin 6)} (hr : rM K a b) :
    RingCon.mk' (ringConGen (rM K)) a = RingCon.mk' (ringConGen (rM K)) b :=
  Quotient.sound' (RingConGen.Rel.of _ _ hr)

private lemma mgen_mul_eq (i j : Fin 6) (hji : j < i) :
    mgen K i * mgen K j = mgen K j * mgen K i + mComm K i j := by
  have h2_smul : ∀ x : AlgM K, (2 : AlgM K) * x = (2 : K) • x := fun x => by
    rw [algM_smul_eq, map_ofNat]
  have hrel_C : ∀ idx : Fin 6, mgen K 0 * RingCon.mk' (ringConGen (rM K)) (FreeAlgebra.ι K idx) =
      RingCon.mk' (ringConGen (rM K)) (FreeAlgebra.ι K idx) * mgen K 0 := fun idx => by
    simpa only [mgen, rmIdx, map_mul] using mgen_rel K (Or.inl ⟨idx, rfl, rfl⟩)
  have hHE : mgen K 3 * mgen K 2 = mgen K 2 * mgen K 3 + (2 : K) • mgen K 2 := by
    simpa only [mgen, rmIdx, map_mul, map_add, map_ofNat, h2_smul] using
      mgen_rel K (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hHF : mgen K 3 * mgen K 1 = mgen K 1 * mgen K 3 + (-2 : K) • mgen K 1 := by
    have h := mgen_rel K (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    simp only [map_mul, map_sub, map_ofNat] at h
    change mgen K 3 * mgen K 1 = mgen K 1 * mgen K 3 - 2 * mgen K 1 at h
    rw [h, h2_smul, show (-2 : K) = -(2 : K) by ring, algM_neg_smul, sub_eq_add_neg]
  have hEF : mgen K 2 * mgen K 1 = mgen K 1 * mgen K 2 + mgen K 3 := by
    simpa only [mgen, rmIdx, map_mul, map_add] using
      mgen_rel K (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hHU : mgen K 3 * mgen K 5 = mgen K 5 * mgen K 3 + mgen K 5 := by
    simpa only [mgen, rmIdx, map_mul, map_add] using
      mgen_rel K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hHV : mgen K 3 * mgen K 4 = mgen K 4 * mgen K 3 - mgen K 4 := by
    simpa only [mgen, rmIdx, map_mul, map_sub] using
      mgen_rel K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hEU : mgen K 2 * mgen K 5 = mgen K 5 * mgen K 2 := by
    simpa only [mgen, rmIdx, map_mul] using
      mgen_rel K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  have hEV : mgen K 2 * mgen K 4 = mgen K 4 * mgen K 2 + mgen K 5 := by
    simpa only [mgen, rmIdx, map_mul, map_add] using
      mgen_rel K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  have hFU : mgen K 1 * mgen K 5 = mgen K 5 * mgen K 1 + mgen K 4 := by
    simpa only [mgen, rmIdx, map_mul, map_add] using
      mgen_rel K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
  have hFV : mgen K 1 * mgen K 4 = mgen K 4 * mgen K 1 := by
    simpa only [mgen, rmIdx, map_mul] using
      mgen_rel K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
  have hUV : mgen K 5 * mgen K 4 = mgen K 4 * mgen K 5 +
      2 * (mgen K 2 * mgen K 1 + mgen K 1 * mgen K 2) + mgen K 3 * mgen K 3 - mgen K 0 := by
    simpa only [mgen, rmIdx, map_mul, map_add, map_sub, map_ofNat] using
      mgen_rel K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))
  fin_cases i <;> fin_cases j <;>
    simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5] at hji ⊢ <;>
    try (exfalso; revert hji; decide)
  all_goals simp only [mComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
  · rw [add_zero]; exact (hrel_C 1).symm
  · rw [add_zero]; exact (hrel_C 0).symm
  · exact hEF
  · rw [add_zero]; exact (hrel_C 2).symm
  · exact hHF
  · exact hHE
  · rw [add_zero]; exact (hrel_C 4).symm
  · rw [add_zero]; exact hFV.symm
  · rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq hEV.symm
  · exact eq_add_of_sub_eq hHV.symm
  · rw [add_zero]; exact (hrel_C 3).symm
  · rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq hFU.symm
  · rw [add_zero]; exact hEU.symm
  · rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq hHU.symm
  · rw [hUV, hEF]
    have h4 : (4 : K) • (mgen K 1 * mgen K 2) = 4 * (mgen K 1 * mgen K 2) := by
      rw [algM_smul_eq, map_ofNat]
    have h2 : (2 : K) • mgen K 3 = 2 * mgen K 3 := by
      rw [algM_smul_eq, map_ofNat]
    rw [h4, h2]
    noncomm_ring

/-- Weighted filtration submodule `mFilt d` spanned by `mmon α` with `wdeg α ≤ d`. -/
noncomputable def mFilt (d : ℕ) : Submodule K (AlgM K) :=
  Submodule.span K { a : AlgM K | ∃ α : Fin 6 →₀ ℕ, wdeg α ≤ d ∧ a = mmon K α }

private lemma mmon_mem_mFilt {α : Fin 6 →₀ ℕ} {d : ℕ} (h : wdeg α ≤ d) :
    mmon K α ∈ mFilt K d :=
  Submodule.subset_span ⟨α, h, rfl⟩

private lemma mFilt_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : mFilt K d₁ ≤ mFilt K d₂ := by
  apply Submodule.span_mono
  rintro a ⟨α, hα, rfl⟩
  exact ⟨α, le_trans hα h, rfl⟩

private lemma mgen_mul_mmon_mem_mFilt :
    ∀ (N : ℕ) (i : Fin 6) (α : Fin 6 →₀ ℕ),
      6 * (wdeg α + wt i) + i.val ≤ N →
      mgen K i * mmon K α ∈ mFilt K (wdeg α + wt i) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro i α hN
    have ih_filt : ∀ (a : Fin 6) (d : ℕ) (x : AlgM K),
        x ∈ mFilt K d → 6 * (d + wt a) + a.val < N →
        mgen K a * x ∈ mFilt K (d + wt a) := by
      intro a d x hx hlt
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨β, hβ, rfl⟩
        exact mFilt_mono K (by omega) (ih _ hlt a β (by omega))
      | zero => simp
      | add y z _ _ ihy ihz =>
        rw [mul_add]; exact Submodule.add_mem _ ihy ihz
      | smul c y _ ihy =>
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihy
    by_cases hle : ∀ t : Fin 6, t < i → α t = 0
    · rw [mgen_mul_mmon_of_le K i α hle]
      exact mmon_mem_mFilt K (by rw [wdeg_add_single])
    · push Not at hle
      have h0 : α ≠ 0 := by
        rcases hle with ⟨t, _, ht⟩
        intro hz; rw [hz] at ht; simp at ht
      set j := minSupp α h0
      have hji : j < i := by
        rcases hle with ⟨t, hti, htne⟩
        exact lt_of_le_of_lt (minSupp_le α h0 t htne) hti
      set α' := α - Finsupp.single j 1
      have hjpos : 0 < α j := minSupp_pos α h0
      have hwα' : wdeg α' + wt j = wdeg α := wdeg_sub_single α j hjpos
      have hwtj : 1 ≤ wt j := wt_pos j
      have hwti : 1 ≤ wt i := wt_pos i
      have hα_eq : mmon K α = mgen K j * mmon K α' := by
        rw [mgen_mul_mmon_of_le K j α' (fun t ht => le_of_sub_single_ne_zero α h0 t ht)]
        rw [add_single_sub_single α j hjpos]
      rw [hα_eq, ← mul_assoc, mgen_mul_eq K i j hji, add_mul, mul_assoc]
      apply Submodule.add_mem
      · have h1 : mgen K i * mmon K α' ∈ mFilt K (wdeg α' + wt i) :=
          ih _ (by omega) i α' le_rfl
        have h2 : mgen K j * (mgen K i * mmon K α') ∈ mFilt K (wdeg α' + wt i + wt j) :=
          ih_filt j (wdeg α' + wt i) _ h1 (by have : j.val < i.val := hji; omega)
        exact mFilt_mono K (by omega) h2
      · have hcomm_mem : ∀ (a b : Fin 6), b < a →
            wdeg α' + wt b + wt a ≤ wdeg α + wt i →
            6 * (wdeg α' + wt b + wt a) + a.val ≤ N →
            mComm K a b * mmon K α' ∈ mFilt K (wdeg α' + wt b + wt a) := by
          intro a b hba hle_w hle_N
          fin_cases a <;> fin_cases b <;>
            simp only [fin6_mk0, fin6_mk1, fin6_mk2, fin6_mk3, fin6_mk4, fin6_mk5,
              wt_0, wt_1, wt_2, wt_3, wt_4, wt_5] at hba hle_w hle_N ⊢ <;>
            try (exfalso; revert hba; decide)
          all_goals simp only [mComm, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
          all_goals try simp
          · exact mFilt_mono K (by rw [wt_3]; omega)
              (ih _ (by rw [wt_3]; omega) 3 α' le_rfl)
          · rw [smul_mul_assoc]
            exact Submodule.smul_mem _ _ (mFilt_mono K (by rw [wt_1]; omega)
              (ih _ (by rw [wt_1]; omega) 1 α' le_rfl))
          · rw [smul_mul_assoc]
            exact Submodule.smul_mem _ _ (mFilt_mono K (by rw [wt_2]; omega)
              (ih _ (by rw [wt_2]; omega) 2 α' le_rfl))
          · rw [neg_mul (mgen K 5) (mmon K α')]
            exact Submodule.neg_mem _ (mFilt_mono K (by rw [wt_5]; omega)
              (ih _ (by rw [wt_5]; omega) 5 α' le_rfl))
          · exact mFilt_mono K (by rw [wt_4]; omega)
              (ih _ (by rw [wt_4]; omega) 4 α' le_rfl)
          · rw [neg_mul (mgen K 4) (mmon K α')]
            exact Submodule.neg_mem _ (mFilt_mono K (by rw [wt_4]; omega)
              (ih _ (by rw [wt_4]; omega) 4 α' le_rfl))
          · rw [neg_mul (mgen K 5) (mmon K α')]
            exact Submodule.neg_mem _ (mFilt_mono K (by rw [wt_5]; omega)
              (ih _ (by rw [wt_5]; omega) 5 α' le_rfl))
          · -- (5, 4)
            have hm2 : mgen K 2 * mmon K α' ∈ mFilt K (wdeg α' + 1) :=
              ih _ (by rw [wt_2]; omega) 2 α' le_rfl
            have hm12 : mgen K 1 * (mgen K 2 * mmon K α') ∈ mFilt K (wdeg α' + 1 + 1) :=
              ih_filt 1 (wdeg α' + 1) _ hm2 (by rw [wt_1]; omega)
            have hm3 : mgen K 3 * mmon K α' ∈ mFilt K (wdeg α' + 1) :=
              ih _ (by rw [wt_3]; omega) 3 α' le_rfl
            have hm33 : mgen K 3 * (mgen K 3 * mmon K α') ∈ mFilt K (wdeg α' + 1 + 1) :=
              ih_filt 3 (wdeg α' + 1) _ hm3 (by rw [wt_3]; omega)
            have hm0 : mgen K 0 * mmon K α' ∈ mFilt K (wdeg α' + 1) :=
              ih _ (by rw [wt_0]; omega) 0 α' le_rfl
            rw [sub_mul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]
            exact Submodule.sub_mem _
              (Submodule.add_mem _
                (Submodule.add_mem _
                  (Submodule.smul_mem _ _ (mFilt_mono K (by omega) hm12))
                  (mFilt_mono K (by omega) hm33))
                (Submodule.smul_mem _ _ (mFilt_mono K (by omega) hm3)))
              (mFilt_mono K (by omega) hm0)
        exact mFilt_mono K (by omega) (hcomm_mem i j hji (by omega) (by omega))

private lemma mgen_mul_mFilt_mem (i : Fin 6) {d : ℕ} {x : AlgM K} (hx : x ∈ mFilt K d) :
    mgen K i * x ∈ mFilt K (d + wt i) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨α, hα, rfl⟩
    exact mFilt_mono K (by omega) (mgen_mul_mmon_mem_mFilt K _ i α le_rfl)
  | zero => simp
  | add y z _ _ ihy ihz =>
    rw [mul_add]; exact Submodule.add_mem _ ihy ihz
  | smul c y _ ihy =>
    rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihy

private lemma mmon_mul_mFilt_mem (α : Fin 6 →₀ ℕ) {d : ℕ} {x : AlgM K} (hx : x ∈ mFilt K d) :
    mmon K α * x ∈ mFilt K (wdeg α + d) := by
  have hpow : ∀ (i : Fin 6) (n : ℕ) (d' : ℕ) (y : AlgM K),
      y ∈ mFilt K d' → mgen K i ^ n * y ∈ mFilt K (wt i * n + d') := by
    intro i n
    induction n with
    | zero => intro d' y hy; simpa using hy
    | succ n ih =>
      intro d' y hy
      rw [pow_succ', mul_assoc]
      have h1 := mgen_mul_mFilt_mem K i (ih d' y hy)
      have hle : wt i * n + d' + wt i ≤ wt i * (n + 1) + d' := by
        have : wt i * (n + 1) + d' = wt i * n + d' + wt i := by ring
        omega
      exact mFilt_mono K hle h1
  have h6 : mmon K α * x ∈ mFilt K
      (wt 0 * α 0 + (wt 1 * α 1 + (wt 2 * α 2 + (wt 3 * α 3 + (wt 4 * α 4 + (wt 5 * α 5 + d)))))) := by
    simp only [mmon, mul_assoc]
    exact hpow 0 _ _ _ (hpow 1 _ _ _ (hpow 2 _ _ _ (hpow 3 _ _ _ (hpow 4 _ _ _ (hpow 5 _ _ _ hx)))))
  have hsum : wdeg α = wt 0 * α 0 + wt 1 * α 1 + wt 2 * α 2 + wt 3 * α 3 + wt 4 * α 4 + wt 5 * α 5 := by
    simp only [wdeg, Fin.sum_univ_six]
  exact mFilt_mono K (by omega) h6

private lemma mFilt_mul_mem {d₁ d₂ : ℕ} {a b : AlgM K}
    (ha : a ∈ mFilt K d₁) (hb : b ∈ mFilt K d₂) : a * b ∈ mFilt K (d₁ + d₂) := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨α, hα, rfl⟩
    exact mFilt_mono K (by omega) (mmon_mul_mFilt_mem K α hb)
  | zero => simp
  | add y z _ _ ihy ihz =>
    rw [add_mul]; exact Submodule.add_mem _ ihy ihz
  | smul c y _ ihy =>
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihy

private lemma exists_mem_mFilt (a : AlgM K) : ∃ d : ℕ, a ∈ mFilt K d := by
  rcases Quotient.exists_rep a with ⟨p, rfl⟩
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    refine ⟨0, ?_⟩
    change RingCon.mk' (ringConGen (rM K)) (algebraMap K (FreeAlgebra K (Fin 6)) c) ∈ mFilt K 0
    have h1 : RingCon.mk' (ringConGen (rM K)) (algebraMap K (FreeAlgebra K (Fin 6)) c) =
        c • mmon K 0 := by
      have h0 : mmon K 0 = 1 := by simp [mmon]
      rw [h0, algM_smul_eq, mul_one]; rfl
    rw [h1]
    exact Submodule.smul_mem _ c (mmon_mem_mFilt K (by simp [wdeg_zero]))
  | grade1 idx =>
    refine ⟨wt (pbwIdx idx), ?_⟩
    change RingCon.mk' (ringConGen (rM K)) (FreeAlgebra.ι K idx) ∈ mFilt K (wt (pbwIdx idx))
    have h1 : RingCon.mk' (ringConGen (rM K)) (FreeAlgebra.ι K idx) = mgen K (pbwIdx idx) := by
      have hidx : rmIdx (pbwIdx idx) = idx := by fin_cases idx <;> rfl
      simp [mgen, hidx]
    rw [h1]
    have h2 : mgen K (pbwIdx idx) = mgen K (pbwIdx idx) * mmon K 0 := by
      simp [mmon]
    rw [h2]
    have h3 := mgen_mul_mFilt_mem K (pbwIdx idx) (mmon_mem_mFilt K (α := 0) (d := 0) (by simp [wdeg_zero]))
    simpa using h3
  | add p q hp hq =>
    rcases hp with ⟨d₁, hd₁⟩
    rcases hq with ⟨d₂, hd₂⟩
    refine ⟨max d₁ d₂, ?_⟩
    change RingCon.mk' (ringConGen (rM K)) (p + q) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ (mFilt_mono K (le_max_left _ _) hd₁)
      (mFilt_mono K (le_max_right _ _) hd₂)
  | mul p q hp hq =>
    rcases hp with ⟨d₁, hd₁⟩
    rcases hq with ⟨d₂, hd₂⟩
    refine ⟨d₁ + d₂, ?_⟩
    change RingCon.mk' (ringConGen (rM K)) (p * q) ∈ _
    rw [map_mul]
    exact mFilt_mul_mem K hd₁ hd₂

private lemma eq_sum_mmon (a : AlgM K) :
    a = ∑ α ∈ (ev K a).support, MvPolynomial.coeff α (ev K a) • mmon K α := by
  rcases exists_mem_mFilt K a with ⟨d, hd⟩
  have hex : ∃ (s : Finset (Fin 6 →₀ ℕ)) (c : (Fin 6 →₀ ℕ) → K),
      a = ∑ α ∈ s, c α • mmon K α := by
    induction hd using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨α, _, rfl⟩
      exact ⟨{α}, fun _ => 1, by simp⟩
    | zero => exact ⟨∅, fun _ => 0, by simp⟩
    | add y z _ _ ihy ihz =>
      classical
      rcases ihy with ⟨sy, cy, rfl⟩
      rcases ihz with ⟨sz, cz, rfl⟩
      refine ⟨sy ∪ sz, fun α => (if α ∈ sy then cy α else 0) + (if α ∈ sz then cz α else 0), ?_⟩
      have hsplit : ∑ α ∈ sy ∪ sz,
          ((if α ∈ sy then cy α else 0) + (if α ∈ sz then cz α else 0)) • mmon K α =
          (∑ α ∈ sy ∪ sz, (if α ∈ sy then cy α else 0) • mmon K α) +
          (∑ α ∈ sy ∪ sz, (if α ∈ sz then cz α else 0) • mmon K α) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun α _ => algM_add_smul K _ _ _)
      rw [hsplit]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun α _ h => by simp [h, algM_zero_smul])]
        exact Finset.sum_congr rfl (fun α h => by simp [h])
      · rw [← Finset.sum_subset Finset.subset_union_right (fun α _ h => by simp [h, algM_zero_smul])]
        exact Finset.sum_congr rfl (fun α h => by simp [h])
    | smul r y _ ihy =>
      rcases ihy with ⟨sy, cy, rfl⟩
      exact ⟨sy, fun α => r * cy α, by rw [Finset.smul_sum]; simp [smul_smul]⟩
  rcases hex with ⟨s, c, ha_eq⟩
  have hev : ev K a = ∑ α ∈ s, MvPolynomial.monomial α (c α) := by
    rw [ha_eq, map_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [map_smul, ev_mmon, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hcoeff : ∀ α, MvPolynomial.coeff α (ev K a) = if α ∈ s then c α else 0 := by
    intro α
    rw [hev, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hαs : α ∈ s
    · rw [if_pos hαs, Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; simp [hβα]
      · intro h; exact absurd hαs h
    · rw [if_neg hαs, Finset.sum_eq_zero]
      intro β hβs
      have : β ≠ α := fun h => hαs (h ▸ hβs)
      simp [this]
  have hsupp : (ev K a).support ⊆ s := by
    intro α hα
    by_contra hnot
    have := hcoeff α
    rw [if_neg hnot] at this
    exact (MvPolynomial.mem_support_iff.mp hα) this
  calc a = ∑ α ∈ s, c α • mmon K α := ha_eq
    _ = ∑ α ∈ (ev K a).support, c α • mmon K α := by
      symm
      apply Finset.sum_subset hsupp
      intro α hαs hnot
      have h0 : MvPolynomial.coeff α (ev K a) = 0 := MvPolynomial.notMem_support_iff.mp hnot
      rw [hcoeff α, if_pos hαs] at h0
      rw [h0, algM_zero_smul]
    _ = ∑ α ∈ (ev K a).support, MvPolynomial.coeff α (ev K a) • mmon K α := by
      apply Finset.sum_congr rfl
      intro α hα
      rw [hcoeff α, if_pos (hsupp hα)]

private lemma ev_injective : Function.Injective (ev K) := by
  intro a b hab
  rw [eq_sum_mmon K a, eq_sum_mmon K b, hab]

private lemma ev_one : ev K 1 = 1 := by
  change (bwRep K 1) 1 = 1
  rw [map_one (f := bwRep K)]
  rfl

private lemma ev_mgen (i : Fin 6) : ev K (mgen K i) = MvPolynomial.X i := by
  have h : mgen K i = mmon K (Finsupp.single i 1) := by
    have := mgen_mul_mmon_of_le K i 0 (fun t _ => rfl)
    simp only [mmon, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one, zero_add] at this
    exact this
  rw [h, ev_mmon, MvPolynomial.X]

/-! ### Homogeneous top-degree part and multiplicativity -/

/-- Weighted-degree-`d` homogeneous component of a polynomial in `Poly6 K`. -/
noncomputable def homogPart (p : Poly6 K) (d : ℕ) : Poly6 K :=
  ∑ α ∈ p.support.filter (fun α => wdeg α = d), MvPolynomial.monomial α (MvPolynomial.coeff α p)

private lemma coeff_homogPart (p : Poly6 K) (d : ℕ) (α : Fin 6 →₀ ℕ) :
    MvPolynomial.coeff α (homogPart K p d) = if wdeg α = d then MvPolynomial.coeff α p else 0 := by
  unfold homogPart
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : α ∈ p.support.filter (fun β => wdeg β = d)
  · have hw : wdeg α = d := (Finset.mem_filter.mp h).2
    rw [if_pos hw, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [hβα]
    · intro hnot; exact absurd h hnot
  · rw [Finset.sum_eq_zero]
    · by_cases hw : wdeg α = d
      · rw [if_pos hw]
        have hnot : α ∉ p.support := fun hs => h (Finset.mem_filter.mpr ⟨hs, hw⟩)
        exact (MvPolynomial.notMem_support_iff.mp hnot).symm
      · rw [if_neg hw]
    · intro β hβ
      have hβα : β ≠ α := fun heq => h (heq ▸ hβ)
      simp [hβα]

private lemma homogPart_zero (d : ℕ) : homogPart K (0 : Poly6 K) d = 0 := by
  ext α; simp [coeff_homogPart]

private lemma homogPart_add (p q : Poly6 K) (d : ℕ) :
    homogPart K (p + q) d = homogPart K p d + homogPart K q d := by
  ext α
  simp only [MvPolynomial.coeff_add, coeff_homogPart]
  split_ifs <;> simp

private lemma homogPart_neg (p : Poly6 K) (d : ℕ) :
    homogPart K (-p) d = -homogPart K p d := by
  ext α
  simp only [MvPolynomial.coeff_neg, coeff_homogPart]
  split_ifs <;> simp

private lemma homogPart_sub (p q : Poly6 K) (d : ℕ) :
    homogPart K (p - q) d = homogPart K p d - homogPart K q d := by
  rw [sub_eq_add_neg, homogPart_add, homogPart_neg, ← sub_eq_add_neg]

private lemma homogPart_smul (c : K) (p : Poly6 K) (d : ℕ) :
    homogPart K (c • p) d = c • homogPart K p d := by
  ext α
  simp only [MvPolynomial.coeff_smul, coeff_homogPart, smul_eq_mul]
  split_ifs <;> simp

private lemma homogPart_sum {ι : Type*} (s : Finset ι) (f : ι → Poly6 K) (d : ℕ) :
    homogPart K (∑ x ∈ s, f x) d = ∑ x ∈ s, homogPart K (f x) d := by
  classical
  induction s using Finset.induction with
  | empty => simp [homogPart_zero]
  | @insert x s' hx ih => rw [Finset.sum_insert hx, homogPart_add, ih, Finset.sum_insert hx]

private lemma homogPart_eq_zero_of_lt {d₁ d₂ : ℕ} {p : Poly6 K}
    (hp : hasWdegLe K d₁ p) (hlt : d₁ < d₂) : homogPart K p d₂ = 0 := by
  ext α
  rw [coeff_homogPart, MvPolynomial.coeff_zero]
  split_ifs with hw
  · by_contra hne
    have hmem : α ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have := hp α hmem
    omega
  · rfl

private lemma homogPart_monomial (α : Fin 6 →₀ ℕ) (c : K) (d : ℕ) :
    homogPart K (MvPolynomial.monomial α c) d =
      if wdeg α = d then MvPolynomial.monomial α c else 0 := by
  ext β
  rw [coeff_homogPart]
  split_ifs with h1 h2 h2
  · rfl
  · simp [MvPolynomial.coeff_monomial]; intro heq; subst heq; exact absurd h1 h2
  · simp [MvPolynomial.coeff_monomial]; intro heq; subst heq; exact absurd h2 h1
  · simp

private lemma homogPart_bwOp (i : Fin 6) {d : ℕ} {p : Poly6 K} (hp : hasWdegLe K d p) :
    homogPart K (bwOp K i p) (d + wt i) = MvPolynomial.X i * homogPart K p d := by
  rw [bwOp_apply_eq_sum, homogPart_sum]
  conv_rhs => rw [MvPolynomial.as_sum p, homogPart_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  have hmon : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
      MvPolynomial.coeff α p • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, homogPart_smul, homogPart_smul, mul_smul_comm]
  congr 1
  have hsplit : bwOp K i (MvPolynomial.monomial α 1) =
      MvPolynomial.monomial (α + Finsupp.single i 1) 1 +
        (bwOp K i (MvPolynomial.monomial α 1) - MvPolynomial.monomial (α + Finsupp.single i 1) 1) := by
    abel
  rw [hsplit, homogPart_add]
  have hrem0 : homogPart K
      (bwOp K i (MvPolynomial.monomial α 1) - MvPolynomial.monomial (α + Finsupp.single i 1) 1)
      (d + wt i) = 0 := by
    apply homogPart_eq_zero_of_lt K (bwOp_sub_hasWdegLe K i α)
    have := hp α hα
    have := wt_pos i
    omega
  rw [hrem0, add_zero, homogPart_monomial, homogPart_monomial, wdeg_add_single]
  by_cases hw : wdeg α = d
  · rw [if_pos (by omega), if_pos hw, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
  · rw [if_neg (by omega), if_neg hw, mul_zero]

private lemma bwOp_pow_hasWdegLe (i : Fin 6) (n d : ℕ) {p : Poly6 K} (hp : hasWdegLe K d p) :
    hasWdegLe K (d + wt i * n) (((bwOp K i) ^ n) p) ∧
    homogPart K (((bwOp K i) ^ n) p) (d + wt i * n) =
      MvPolynomial.X i ^ n * homogPart K p d := by
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ']
    have h1 := bwOp_hasWdegLe K i ih.1
    have h2 := homogPart_bwOp K i ih.1
    have hdeg_eq : d + wt i * n + wt i = d + wt i * (n + 1) := by ring
    rw [hdeg_eq] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, ih.2, mul_assoc]

private lemma bwRep_mmon_hasWdegLe (α : Fin 6 →₀ ℕ) {d : ℕ} {p : Poly6 K} (hp : hasWdegLe K d p) :
    hasWdegLe K (wdeg α + d) (bwRep K (mmon K α) p) ∧
    homogPart K (bwRep K (mmon K α) p) (wdeg α + d) =
      MvPolynomial.monomial α 1 * homogPart K p d := by
  rw [mmon, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_pow, map_pow, map_pow, map_pow, map_pow, map_pow,
    bwRep_mgen, bwRep_mgen, bwRep_mgen, bwRep_mgen, bwRep_mgen, bwRep_mgen]
  simp only [Module.End.mul_apply]
  have h5 := bwOp_pow_hasWdegLe K 5 (α 5) d hp
  have h4 := bwOp_pow_hasWdegLe K 4 (α 4) _ h5.1
  have h3 := bwOp_pow_hasWdegLe K 3 (α 3) _ h4.1
  have h2 := bwOp_pow_hasWdegLe K 2 (α 2) _ h3.1
  have h1 := bwOp_pow_hasWdegLe K 1 (α 1) _ h2.1
  have h0 := bwOp_pow_hasWdegLe K 0 (α 0) _ h1.1
  have hsum : d + wt 5 * α 5 + wt 4 * α 4 + wt 3 * α 3 + wt 2 * α 2 + wt 1 * α 1 + wt 0 * α 0 =
      wdeg α + d := by
    simp only [wdeg, Fin.sum_univ_six]; omega
  rw [hsum] at h0
  refine ⟨h0.1, ?_⟩
  rw [h0.2, h1.2, h2.2, h3.2, h4.2, h5.2]
  have hmon_prod : MvPolynomial.X 0 ^ α 0 * (MvPolynomial.X 1 ^ α 1 * (MvPolynomial.X 2 ^ α 2 *
      (MvPolynomial.X 3 ^ α 3 * (MvPolynomial.X 4 ^ α 4 * MvPolynomial.X 5 ^ α 5)))) =
      MvPolynomial.monomial α (1 : K) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    refine congrArg (fun β => MvPolynomial.monomial β (1 : K)) ?_
    ext i; fin_cases i <;> simp
  simp only [← mul_assoc]
  rw [← hmon_prod]
  simp only [mul_assoc]

private lemma ev_mul_hasWdegLe {d₁ d₂ : ℕ} {a b : AlgM K}
    (ha : hasWdegLe K d₁ (ev K a)) (hb : hasWdegLe K d₂ (ev K b)) :
    hasWdegLe K (d₁ + d₂) (ev K (a * b)) ∧
    homogPart K (ev K (a * b)) (d₁ + d₂) =
      homogPart K (ev K a) d₁ * homogPart K (ev K b) d₂ := by
  have hev_ab : ev K (a * b) =
      ∑ α ∈ (ev K a).support, MvPolynomial.coeff α (ev K a) • bwRep K (mmon K α) (ev K b) := by
    have h1 : ev K (a * b) = bwRep K a (ev K b) := by
      change bwRep K (a * b) 1 = bwRep K a (bwRep K b 1)
      rw [map_mul, Module.End.mul_apply]
    rw [h1]
    conv_lhs => rw [eq_sum_mmon K a]
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [hev_ab]
  refine ⟨?_, ?_⟩
  · apply hasWdegLe_sum
    intro α hα
    exact hasWdegLe_smul K _ (hasWdegLe_mono K (by have := ha α hα; omega)
      (bwRep_mmon_hasWdegLe K α hb).1)
  · rw [homogPart_sum]
    conv_rhs => rw [MvPolynomial.as_sum (ev K a), homogPart_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α hα
    have hmon : MvPolynomial.monomial α (MvPolynomial.coeff α (ev K a)) =
        MvPolynomial.coeff α (ev K a) • MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [homogPart_smul, hmon, homogPart_smul, smul_mul_assoc]
    congr 1
    rw [homogPart_monomial]
    by_cases hw : wdeg α = d₁
    · rw [if_pos hw, ← hw]
      exact (bwRep_mmon_hasWdegLe K α hb).2
    · rw [if_neg hw, zero_mul]
      have hlt : wdeg α + d₂ < d₁ + d₂ := by have := ha α hα; omega
      exact homogPart_eq_zero_of_lt K (bwRep_mmon_hasWdegLe K α hb).1 hlt

private lemma exists_maxWdeg_homogPart {p : Poly6 K} (hp : p ≠ 0) :
    ∃ d : ℕ, hasWdegLe K d p ∧ homogPart K p d ≠ 0 := by
  have hne : p.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hp (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨α₀, hα₀, hmax⟩ := Finset.exists_max_image p.support wdeg hne
  refine ⟨wdeg α₀, fun α hα => hmax α hα, ?_⟩
  intro h0
  have hc := congrArg (MvPolynomial.coeff α₀) h0
  rw [coeff_homogPart, if_pos rfl, MvPolynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hα₀) hc

private lemma nontrivial_algM : Nontrivial (AlgM K) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congrArg (ev K) h
  rw [ev_one, map_zero] at h1
  exact one_ne_zero h1

private lemma noZeroDivisors_algM : NoZeroDivisors (AlgM K) := by
  refine ⟨fun {a b} hab => ?_⟩
  by_contra h
  push Not at h
  rcases h with ⟨ha, hb⟩
  have ha' : ev K a ≠ 0 := fun h0 => ha (ev_injective K (by rw [h0, map_zero]))
  have hb' : ev K b ≠ 0 := fun h0 => hb (ev_injective K (by rw [h0, map_zero]))
  rcases exists_maxWdeg_homogPart K ha' with ⟨d₁, hd₁, htop₁⟩
  rcases exists_maxWdeg_homogPart K hb' with ⟨d₂, hd₂, htop₂⟩
  have hprod := (ev_mul_hasWdegLe K hd₁ hd₂).2
  rw [hab, map_zero, homogPart_zero] at hprod
  exact mul_ne_zero htop₁ htop₂ hprod.symm

/-! ### Polynomial growth, right Ore condition, and Ore division ring `DM` -/

private def wdegFun (f : Fin 6 → ℕ) : ℕ := ∑ i : Fin 6, wt i * f i

private def wBox (k : ℕ) : Finset (Fin 6 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 6 => Finset.range (k + 1))).filter (fun f => wdegFun f ≤ k)

private lemma mem_wBox {k : ℕ} {f : Fin 6 → ℕ} : f ∈ wBox k ↔ wdegFun f ≤ k := by
  simp only [wBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have hle : wt i * f i ≤ wdegFun f :=
      Finset.single_le_sum (f := fun j => wt j * f j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hwt := wt_pos i
    have hfi : f i ≤ wt i * f i := Nat.le_mul_of_pos_left (f i) hwt
    omega

private lemma card_wBox_le (N : ℕ) : (wBox N).card ≤ (N + 1) ^ 6 := by
  calc (wBox N).card
      ≤ (Fintype.piFinset (fun _ : Fin 6 => Finset.range (N + 1))).card := Finset.card_filter_le _ _
    _ = ∏ _ : Fin 6, (Finset.range (N + 1)).card := Fintype.card_piFinset _
    _ = (N + 1) ^ 6 := by simp

private lemma one_le_card_wBox_zero : 1 ≤ (wBox 0).card := by
  have h0 : (0 : Fin 6 → ℕ) ∈ wBox 0 := by rw [mem_wBox]; simp [wdegFun]
  exact Finset.card_pos.mpr ⟨0, h0⟩

private lemma sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h4 : n < 4
    · have : n = 3 := by omega
      subst this; decide
    · have h2n : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left h2n _
        _ = 2 * n ^ 2 := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 2 ^ (n + 1) := by rw [pow_succ']

private lemma exists_wBox_lt_two_mul (m : ℕ) :
    ∃ k : ℕ, (wBox (k + m)).card < 2 * (wBox k).card := by
  by_contra h
  push Not at h
  have hgrow : ∀ t : ℕ, 2 ^ t ≤ (wBox (t * m)).card := by
    intro t
    induction t with
    | zero => simpa using one_le_card_wBox_zero
    | succ t ih =>
      have hstep := h (t * m)
      have hmul : (t + 1) * m = t * m + m := by ring
      rw [hmul, pow_succ']
      omega
  let a : ℕ := 6 * m + 2
  let k : ℕ := a + 4
  have hsq : k ^ 2 ≤ 2 ^ k := sq_le_two_pow k (by omega)
  have hlt1 : 6 * k * m + 1 < 2 ^ k := by
    have h1 : 6 * k * m + 1 < a * k := by dsimp [a, k]; nlinarith
    have h2 : a * k < k ^ 2 := by dsimp [a, k]; nlinarith
    omega
  have hpow : (6 * k * m + 1) ^ 6 < 2 ^ (6 * k) := by
    calc (6 * k * m + 1) ^ 6
        < (2 ^ k) ^ 6 := Nat.pow_lt_pow_left hlt1 (by omega)
      _ = 2 ^ (6 * k) := by rw [← pow_mul, mul_comm]
  have hbound := le_trans (hgrow (6 * k)) (card_wBox_le (6 * k * m))
  omega

private lemma right_ore_algM (a b : AlgM K) (hb : b ≠ 0) :
    ∃ u v : AlgM K, v ≠ 0 ∧ a * v = b * u := by
  have _ : Nontrivial (AlgM K) := nontrivial_algM K
  have _ : NoZeroDivisors (AlgM K) := noZeroDivisors_algM K
  by_cases ha : a = 0
  · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
  · rcases exists_hasWdegLe K (ev K a) with ⟨ma, hma⟩
    rcases exists_hasWdegLe K (ev K b) with ⟨mb, hmb⟩
    let m := max ma mb
    have ha_m : hasWdegLe K m (ev K a) := hasWdegLe_mono K (le_max_left _ _) hma
    have hb_m : hasWdegLe K m (ev K b) := hasWdegLe_mono K (le_max_right _ _) hmb
    rcases exists_wBox_lt_two_mul m with ⟨k, hk⟩
    let toFinsupp : (Fin 6 → ℕ) → (Fin 6 →₀ ℕ) := Finsupp.equivFunOnFinite.symm
    have hwdeg_eq : ∀ f : Fin 6 → ℕ, wdeg (toFinsupp f) = wdegFun f := fun f => by
      simp [wdeg, wdegFun, toFinsupp]
    let evalK : (wBox k → K) →ₗ[K] AlgM K :=
      { toFun := fun v => ∑ p : wBox k, v p • mmon K (toFinsupp p.1)
        map_add' := fun v w => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun p _ => algM_add_smul K (v p) (w p) _)
        map_smul' := fun c v => by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          rw [algM_smul_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by simp only [algM_smul_eq, map_mul, mul_assoc]) }
    have hevalK_apply : ∀ v, evalK v = ∑ p : wBox k, v p • mmon K (toFinsupp p.1) := fun _ => rfl
    have hevalK_deg : ∀ v, hasWdegLe K k (ev K (evalK v)) := fun v => by
      rw [hevalK_apply, map_sum]
      apply hasWdegLe_sum
      intro p _
      rw [map_smul, ev_mmon]
      exact hasWdegLe_smul K _ (hasWdegLe_monomial K 1 (by rw [hwdeg_eq]; exact mem_wBox.mp p.2))
    have hevalK_inj : Function.Injective evalK := by
      intro v₁ v₂ hv
      funext p
      have hev := congrArg (fun x => MvPolynomial.coeff (toFinsupp p.1) (ev K x)) hv
      have hside : ∀ (v : wBox k → K),
          MvPolynomial.coeff (toFinsupp p.1) (ev K (evalK v)) = v p := by
        intro v
        rw [hevalK_apply, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single p]
        · rw [map_smul, ev_mmon, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
            if_pos rfl, smul_eq_mul, mul_one]
        · intro q _ hqp
          have hne : toFinsupp q.1 ≠ toFinsupp p.1 := fun h =>
            hqp (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
          rw [map_smul, ev_mmon, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
            if_neg hne, smul_eq_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hside v₁, hside v₂] at hev
      exact hev
    let Phi : (wBox k → K) × (wBox k → K) →ₗ[K] (wBox (k + m) → K) :=
      { toFun := fun vw q => MvPolynomial.coeff (toFinsupp q.1) (ev K (a * evalK vw.2 - b * evalK vw.1))
        map_add' := fun vw₁ vw₂ => by
          ext q
          simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, Pi.add_apply]
          have h : a * evalK vw₁.2 + a * evalK vw₂.2 - (b * evalK vw₁.1 + b * evalK vw₂.1) =
              (a * evalK vw₁.2 - b * evalK vw₁.1) + (a * evalK vw₂.2 - b * evalK vw₂.1) := by abel
          rw [h, map_add, MvPolynomial.coeff_add]
        map_smul' := fun c vw => by
          ext q
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul_comm,
            RingHom.id_apply, Pi.smul_apply]
          have h : c • (a * evalK vw.2) - c • (b * evalK vw.1) =
              c • (a * evalK vw.2 - b * evalK vw.1) := (smul_sub c _ _).symm
          rw [h, map_smul, MvPolynomial.coeff_smul, smul_eq_mul] }
    have hfin : Module.finrank K (wBox (k + m) → K) <
        Module.finrank K ((wBox k → K) × (wBox k → K)) := by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_coe, Fintype.card_coe]
      omega
    have hnotinj : ¬ Function.Injective Phi := fun hinj =>
      not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨⟨u_vec, v_vec⟩, hPhi0, huv_ne⟩
    have hdeg_diff : hasWdegLe K (k + m) (ev K (a * evalK v_vec - b * evalK u_vec)) := by
      rw [map_sub, add_comm]
      exact hasWdegLe_sub K
        (ev_mul_hasWdegLe K ha_m (hevalK_deg v_vec)).1
        (ev_mul_hasWdegLe K hb_m (hevalK_deg u_vec)).1
    have hdiff0 : a * evalK v_vec - b * evalK u_vec = 0 := by
      apply ev_injective K
      rw [map_zero]
      ext α
      rw [MvPolynomial.coeff_zero]
      by_cases hα : wdeg α ≤ k + m
      · let f : Fin 6 → ℕ := Finsupp.equivFunOnFinite α
        have hf : f ∈ wBox (k + m) := by
          rw [mem_wBox]; simpa [wdegFun, wdeg, f] using hα
        have hq := congrFun hPhi0 ⟨f, hf⟩
        have htf : toFinsupp f = α := Finsupp.equivFunOnFinite.symm_apply_apply α
        simpa [Phi, htf] using hq
      · by_contra hne
        exact hα (hdeg_diff α (MvPolynomial.mem_support_iff.mpr hne))
    have heq : a * evalK v_vec = b * evalK u_vec := sub_eq_zero.mp hdiff0
    have hv_ne : evalK v_vec ≠ 0 := by
      intro hv0
      have hu0 : evalK u_vec = 0 := by
        rw [hv0, mul_zero] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left hb
      exact huv_ne (Prod.ext (hevalK_inj (by simpa using hu0)) (hevalK_inj (by simpa using hv0)))
    exact ⟨evalK u_vec, evalK v_vec, hv_ne, heq⟩

private lemma oreSet_op_algM :
    Nonempty (OreLocalization.OreSet (nonZeroDivisors (AlgM K)ᵐᵒᵖ)) := by
  have _ : Nontrivial (AlgM K) := nontrivial_algM K
  have _ : NoZeroDivisors (AlgM K) := noZeroDivisors_algM K
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro a_op s_op
  have hs_ne : s_op.1.unop ≠ 0 := fun h => by
    have : s_op.1 = 0 := by rw [← MulOpposite.op_unop s_op.1, h]; rfl
    exact nonZeroDivisors.coe_ne_zero s_op this
  rcases right_ore_algM K a_op.unop s_op.1.unop hs_ne with ⟨u, v, hv_ne, hEq⟩
  have hv_mem : MulOpposite.op v ∈ nonZeroDivisors (AlgM K)ᵐᵒᵖ :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hv_ne (MulOpposite.op_injective h))
  refine ⟨MulOpposite.op u, ⟨MulOpposite.op v, hv_mem⟩, ?_⟩
  apply MulOpposite.unop_injective
  simpa [MulOpposite.unop_mul] using hEq

/-! ### Part 4: Leading-symbol calculus `HasSymAt`, non-vanishing, and algebraic independence -/

abbrev Frac6 := FractionRing (Poly6 K)

section SymCalculus

variable {K}
variable {DM : Type} [DivisionRing DM] [Algebra K DM]
variable (ι : AlgM K →ₐ[K] DM)

/-- `HasSymAt ι x d p` asserts that `x : DM` has a fraction representation `ι a * (ι b)⁻¹`
of weighted degree bound `d : ℤ` and degree-`d` leading symbol `p : Frac6 K`. -/
def HasSymAt (x : DM) (d : ℤ) (p : Frac6 K) : Prop :=
  ∃ (a b : AlgM K) (da db : ℕ), b ≠ 0 ∧ x = ι a * (ι b)⁻¹ ∧
    hasWdegLe K da (ev K a) ∧ hasWdegLe K db (ev K b) ∧
    homogPart K (ev K b) db ≠ 0 ∧
    (da : ℤ) - (db : ℤ) = d ∧
    p = algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K a) da) *
        (algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K b) db))⁻¹

private lemma map_ne_zero_poly {q : Poly6 K} (hq : q ≠ 0) :
    algebraMap (Poly6 K) (Frac6 K) q ≠ 0 := by
  intro h0
  apply hq
  exact IsFractionRing.injective (Poly6 K) (Frac6 K) (by rw [h0, map_zero])

private lemma hasSymAt_ne_zero (hι_inj : Function.Injective ι) {x : DM} {d : ℤ} {p : Frac6 K}
    (hx : HasSymAt ι x d p) (hp : p ≠ 0) : x ≠ 0 := by
  rcases hx with ⟨a, b, da, db, hb, hxeq, _, _, _, _, hpeq⟩
  intro hx0
  have hb0 : ι b ≠ 0 := fun h => hb (hι_inj (by rw [h, map_zero]))
  have ha0 : ι a = 0 := by
    have h1 : ι a * (ι b)⁻¹ = 0 := hxeq.symm.trans hx0
    exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hb0)
  have ha : a = 0 := hι_inj (by rw [ha0, map_zero])
  rw [ha, map_zero, homogPart_zero, map_zero, zero_mul] at hpeq
  exact hp hpeq

private lemma hasSymAt_of_M (a : AlgM K) (d : ℕ) (ha : hasWdegLe K d (ev K a)) :
    HasSymAt ι (ι a) (d : ℤ) (algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K a) d)) := by
  have _ : Nontrivial (AlgM K) := nontrivial_algM K
  refine ⟨a, 1, d, 0, one_ne_zero, by simp, ha, ?_, ?_, by omega, ?_⟩
  · rw [ev_one]; exact hasWdegLe_monomial K 1 (by simp [wdeg_zero])
  · rw [ev_one]
    have h1 : (1 : Poly6 K) = MvPolynomial.monomial 0 1 := by simp [MvPolynomial.monomial_zero']
    rw [h1, homogPart_monomial, if_pos wdeg_zero, ← h1]
    exact one_ne_zero
  · rw [ev_one]
    have h1 : (1 : Poly6 K) = MvPolynomial.monomial 0 1 := by simp [MvPolynomial.monomial_zero']
    rw [h1, homogPart_monomial, if_pos wdeg_zero, ← h1, map_one, inv_one, mul_one]

private lemma hasSymAt_zero (d : ℤ) : HasSymAt ι 0 d 0 := by
  have _ : Nontrivial (AlgM K) := nontrivial_algM K
  have _ : NoZeroDivisors (AlgM K) := noZeroDivisors_algM K
  let db : ℕ := (-d).toNat
  let da : ℕ := (d + (db : ℤ)).toNat
  have hsub : (da : ℤ) - (db : ℤ) = d := by omega
  let b : AlgM K := mgen K 2 ^ db
  have hb_ev : ev K b = MvPolynomial.X 2 ^ db := by
    have hbm : b = mmon K (Finsupp.single 2 db) := by
      simp [b, mmon, Finsupp.single_apply]
    rw [hbm, ev_mmon, MvPolynomial.X_pow_eq_monomial]
  have hb_ne : b ≠ 0 := by
    intro h0
    have := congrArg (ev K) h0
    rw [hb_ev, map_zero] at this
    exact pow_ne_zero db (MvPolynomial.X_ne_zero (R := K) 2) this
  have hb_deg : hasWdegLe K db (ev K b) := by
    rw [hb_ev, MvPolynomial.X_pow_eq_monomial]
    exact hasWdegLe_monomial K 1 (by rw [wdeg_single]; simp [wt])
  have hb_top : homogPart K (ev K b) db ≠ 0 := by
    rw [hb_ev, MvPolynomial.X_pow_eq_monomial, homogPart_monomial,
      if_pos (by rw [wdeg_single]; simp [wt]), ← MvPolynomial.X_pow_eq_monomial]
    exact pow_ne_zero db (MvPolynomial.X_ne_zero (R := K) 2)
  refine ⟨0, b, da, db, hb_ne, by simp, by rw [map_zero]; exact hasWdegLe_zero K, hb_deg, hb_top,
    hsub, by simp [homogPart_zero]⟩

private lemma hasSymAt_raise {x : DM} {d₁ d₂ : ℤ} {p : Frac6 K}
    (hx : HasSymAt ι x d₁ p) (hlt : d₁ < d₂) : HasSymAt ι x d₂ 0 := by
  rcases hx with ⟨a, b, da, db, hb, hxeq, ha_deg, hb_deg, hb_top, hd, _⟩
  let k : ℕ := (d₂ - d₁).toNat
  have hk_pos : 0 < k := by omega
  have hda : da < da + k := by omega
  refine ⟨a, b, da + k, db, hb, hxeq, hasWdegLe_mono K (by omega) ha_deg, hb_deg, hb_top,
    by omega, ?_⟩
  rw [homogPart_eq_zero_of_lt K ha_deg hda, map_zero, zero_mul]

private lemma hasSymAt_neg {x : DM} {d : ℤ} {p : Frac6 K}
    (hx : HasSymAt ι x d p) : HasSymAt ι (-x) d (-p) := by
  rcases hx with ⟨a, b, da, db, hb, hxeq, ha_deg, hb_deg, hb_top, hd, hpeq⟩
  refine ⟨-a, b, da, db, hb, by rw [hxeq, map_neg, neg_mul],
    by rw [map_neg]; exact hasWdegLe_neg K ha_deg, hb_deg, hb_top, hd, ?_⟩
  rw [map_neg, homogPart_neg, map_neg, neg_mul, hpeq]

private lemma hasSymAt_add (hι_inj : Function.Injective ι) {x y : DM} {d : ℤ} {p₁ p₂ : Frac6 K}
    (hx : HasSymAt ι x d p₁) (hy : HasSymAt ι y d p₂) :
    HasSymAt ι (x + y) d (p₁ + p₂) := by
  have _ : Nontrivial (AlgM K) := nontrivial_algM K
  have _ : NoZeroDivisors (AlgM K) := noZeroDivisors_algM K
  rcases hx with ⟨a₁, b₁, da₁, db₁, hb₁, hx_eq, ha₁_deg, hb₁_deg, hb₁_top, hd₁, hp₁⟩
  rcases hy with ⟨a₂, b₂, da₂, db₂, hb₂, hy_eq, ha₂_deg, hb₂_deg, hb₂_top, hd₂, hp₂⟩
  rcases right_ore_algM K b₂ b₁ hb₁ with ⟨u, v, hv, hbv⟩
  have hu : u ≠ 0 := by
    intro hu0; rw [hu0, mul_zero] at hbv
    exact (mul_eq_zero.mp hbv).elim hb₂ hv
  have hu_ev : ev K u ≠ 0 := fun h => hu (ev_injective K (by rw [h, map_zero]))
  have hv_ev : ev K v ≠ 0 := fun h => hv (ev_injective K (by rw [h, map_zero]))
  rcases exists_maxWdeg_homogPart K hu_ev with ⟨du, hu_deg, hu_top⟩
  rcases exists_maxWdeg_homogPart K hv_ev with ⟨dv, hv_deg, hv_top⟩
  have h1 := ev_mul_hasWdegLe K hb₁_deg hu_deg
  have h2 := ev_mul_hasWdegLe K hb₂_deg hv_deg
  have h1_top : homogPart K (ev K (b₁ * u)) (db₁ + du) ≠ 0 := by
    rw [h1.2]; exact mul_ne_zero hb₁_top hu_top
  have h2_top : homogPart K (ev K (b₂ * v)) (db₂ + dv) ≠ 0 := by
    rw [h2.2]; exact mul_ne_zero hb₂_top hv_top
  have hdb_eq : db₁ + du = db₂ + dv := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hbv] at h1_top
      exact h2_top (homogPart_eq_zero_of_lt K (hbv ▸ h1.1) hlt)
    · rw [hbv] at h2_top
      exact h1_top (homogPart_eq_zero_of_lt K (hbv.symm ▸ h2.1) hgt)
  have hda_eq : da₁ + du = da₂ + dv := by omega
  have hbv_top : homogPart K (ev K b₁) db₁ * homogPart K (ev K u) du =
      homogPart K (ev K b₂) db₂ * homogPart K (ev K v) dv := by
    rw [← h1.2, ← h2.2, hbv, hdb_eq]
  have hb₁_ne : ι b₁ ≠ 0 := fun h => hb₁ (hι_inj (by rw [h, map_zero]))
  have hb₂_ne : ι b₂ ≠ 0 := fun h => hb₂ (hι_inj (by rw [h, map_zero]))
  have hu_ne : ι u ≠ 0 := fun h => hu (hι_inj (by rw [h, map_zero]))
  have hv_ne : ι v ≠ 0 := fun h => hv (hι_inj (by rw [h, map_zero]))
  have hbv_ι : ι b₂ * ι v = ι b₁ * ι u := by simpa only [map_mul] using congrArg ι hbv
  have hxy : x + y = ι (a₁ * u + a₂ * v) * (ι (b₂ * v))⁻¹ := by
    rw [hx_eq, hy_eq, map_add, map_mul, map_mul, map_mul, add_mul]
    have ht1 : ι a₁ * (ι b₁)⁻¹ = ι a₁ * ι u * (ι b₂ * ι v)⁻¹ := by
      rw [hbv_ι, mul_inv_rev, ← mul_assoc (ι a₁ * ι u), mul_assoc (ι a₁) (ι u),
        mul_inv_cancel₀ hu_ne, mul_one]
    have ht2 : ι a₂ * (ι b₂)⁻¹ = ι a₂ * ι v * (ι b₂ * ι v)⁻¹ := by
      rw [mul_inv_rev, ← mul_assoc (ι a₂ * ι v), mul_assoc (ι a₂) (ι v),
        mul_inv_cancel₀ hv_ne, mul_one]
    rw [ht1, ht2]
  have ha₁u := ev_mul_hasWdegLe K ha₁_deg hu_deg
  have ha₂v := ev_mul_hasWdegLe K ha₂_deg hv_deg
  refine ⟨a₁ * u + a₂ * v, b₂ * v, da₁ + du, db₂ + dv, mul_ne_zero hb₂ hv, hxy, ?_, h2.1, h2_top,
    by omega, ?_⟩
  · rw [map_add]
    exact hasWdegLe_add K ha₁u.1 (hda_eq ▸ ha₂v.1)
  · rw [map_add, homogPart_add, ha₁u.2, hda_eq, ha₂v.2, h2.2, map_add, map_mul, map_mul,
      map_mul, add_mul]
    have hbv_F : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K b₂) db₂) *
        algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K v) dv) =
        algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K b₁) db₁) *
        algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K u) du) := by
      rw [← map_mul, ← map_mul, hbv_top]
    have hF_u : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K u) du) ≠ 0 :=
      map_ne_zero_poly hu_top
    have hF_v : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K v) dv) ≠ 0 :=
      map_ne_zero_poly hv_top
    have hFb₁ : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K b₁) db₁) ≠ 0 :=
      map_ne_zero_poly hb₁_top
    have hFb₂ : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K b₂) db₂) ≠ 0 :=
      map_ne_zero_poly hb₂_top
    rw [hp₁, hp₂]
    congr 1
    · rw [hbv_F]
      field_simp
    · field_simp

private lemma hasSymAt_sub (hι_inj : Function.Injective ι) {x y : DM} {d : ℤ} {p₁ p₂ : Frac6 K}
    (hx : HasSymAt ι x d p₁) (hy : HasSymAt ι y d p₂) :
    HasSymAt ι (x - y) d (p₁ - p₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hasSymAt_add ι hι_inj hx (hasSymAt_neg ι hy)

private lemma hasSymAt_mul (hι_inj : Function.Injective ι) {x y : DM} {d₁ d₂ : ℤ} {p₁ p₂ : Frac6 K}
    (hx : HasSymAt ι x d₁ p₁) (hy : HasSymAt ι y d₂ p₂) :
    HasSymAt ι (x * y) (d₁ + d₂) (p₁ * p₂) := by
  have _ : Nontrivial (AlgM K) := nontrivial_algM K
  have _ : NoZeroDivisors (AlgM K) := noZeroDivisors_algM K
  rcases hx with ⟨a₁, b₁, da₁, db₁, hb₁, hx_eq, ha₁_deg, hb₁_deg, hb₁_top, hd₁, hp₁⟩
  rcases hy with ⟨a₂, b₂, da₂, db₂, hb₂, hy_eq, ha₂_deg, hb₂_deg, hb₂_top, hd₂, hp₂⟩
  rcases right_ore_algM K a₂ b₁ hb₁ with ⟨u, v, hv, hav⟩
  by_cases hu : u = 0
  · rw [hu, mul_zero] at hav
    have ha₂ : a₂ = 0 := (mul_eq_zero.mp hav).resolve_right hv
    have hy0 : y = 0 := by rw [hy_eq, ha₂, map_zero, zero_mul]
    have hp₂0 : p₂ = 0 := by rw [hp₂, ha₂, map_zero, homogPart_zero, map_zero, zero_mul]
    rw [hy0, mul_zero, hp₂0, mul_zero]
    exact hasSymAt_zero ι (d₁ + d₂)
  · have hu_ev : ev K u ≠ 0 := fun h => hu (ev_injective K (by rw [h, map_zero]))
    have hv_ev : ev K v ≠ 0 := fun h => hv (ev_injective K (by rw [h, map_zero]))
    rcases exists_maxWdeg_homogPart K hu_ev with ⟨du, hu_deg, hu_top⟩
    rcases exists_maxWdeg_homogPart K hv_ev with ⟨dv, hv_deg, hv_top⟩
    have hb₁u := ev_mul_hasWdegLe K hb₁_deg hu_deg
    have ha₂v := ev_mul_hasWdegLe K ha₂_deg hv_deg
    have hb₁u_top : homogPart K (ev K (b₁ * u)) (db₁ + du) ≠ 0 := by
      rw [hb₁u.2]; exact mul_ne_zero hb₁_top hu_top
    have hdu_le : db₁ + du ≤ da₂ + dv := by
      by_contra hlt
      push Not at hlt
      have := homogPart_eq_zero_of_lt K (hav ▸ ha₂v.1) hlt
      exact hb₁u_top this
    let du' : ℕ := da₂ + dv - db₁
    have hdu_le' : du ≤ du' := by omega
    have hdb_eq : db₁ + du' = da₂ + dv := by omega
    have hu_deg' : hasWdegLe K du' (ev K u) := hasWdegLe_mono K hdu_le' hu_deg
    have hb₁u' := ev_mul_hasWdegLe K hb₁_deg hu_deg'
    have hcross : homogPart K (ev K b₁) db₁ * homogPart K (ev K u) du' =
        homogPart K (ev K a₂) da₂ * homogPart K (ev K v) dv := by
      rw [← hb₁u'.2, ← ha₂v.2, hav, hdb_eq]
    have ha₁u' := ev_mul_hasWdegLe K ha₁_deg hu_deg'
    have hb₂v := ev_mul_hasWdegLe K hb₂_deg hv_deg
    have hb₂v_top : homogPart K (ev K (b₂ * v)) (db₂ + dv) ≠ 0 := by
      rw [hb₂v.2]; exact mul_ne_zero hb₂_top hv_top
    have hb₁_ne : ι b₁ ≠ 0 := fun h => hb₁ (hι_inj (by rw [h, map_zero]))
    have hv_ne : ι v ≠ 0 := fun h => hv (hι_inj (by rw [h, map_zero]))
    have hav_ι : ι a₂ * ι v = ι b₁ * ι u := by simpa only [map_mul] using congrArg ι hav
    have hxy : x * y = ι (a₁ * u) * (ι (b₂ * v))⁻¹ := by
      rw [hx_eq, hy_eq, map_mul, map_mul, mul_inv_rev]
      have hmid : (ι b₁)⁻¹ * ι a₂ = ι u * (ι v)⁻¹ := by
        calc (ι b₁)⁻¹ * ι a₂
            = (ι b₁)⁻¹ * (ι a₂ * ι v) * (ι v)⁻¹ := by
              rw [mul_assoc, mul_assoc (ι a₂), mul_inv_cancel₀ hv_ne, mul_one]
          _ = (ι b₁)⁻¹ * (ι b₁ * ι u) * (ι v)⁻¹ := by rw [hav_ι]
          _ = ι u * (ι v)⁻¹ := by rw [← mul_assoc (ι b₁)⁻¹, inv_mul_cancel₀ hb₁_ne, one_mul]
      calc ι a₁ * (ι b₁)⁻¹ * (ι a₂ * (ι b₂)⁻¹)
          = ι a₁ * ((ι b₁)⁻¹ * ι a₂) * (ι b₂)⁻¹ := by simp only [mul_assoc]
        _ = ι a₁ * (ι u * (ι v)⁻¹) * (ι b₂)⁻¹ := by rw [hmid]
        _ = ι a₁ * ι u * ((ι v)⁻¹ * (ι b₂)⁻¹) := by simp only [mul_assoc]
    refine ⟨a₁ * u, b₂ * v, da₁ + du', db₂ + dv, mul_ne_zero hb₂ hv, hxy, ha₁u'.1, hb₂v.1,
      hb₂v_top, by omega, ?_⟩
    rw [ha₁u'.2, hb₂v.2, map_mul, map_mul, hp₁, hp₂]
    have hFb₁ : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K b₁) db₁) ≠ 0 :=
      map_ne_zero_poly hb₁_top
    have hFb₂ : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K b₂) db₂) ≠ 0 :=
      map_ne_zero_poly hb₂_top
    have hFv : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K v) dv) ≠ 0 :=
      map_ne_zero_poly hv_top
    have hcrossF : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K b₁) db₁) *
        algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K u) du') =
        algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K a₂) da₂) *
        algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K v) dv) := by
      rw [← map_mul, ← map_mul, hcross]
    field_simp
    linear_combination -algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K a₁) da₁) * hcrossF

private lemma hasSymAt_inv {x : DM} {d : ℤ} {p : Frac6 K}
    (hx : HasSymAt ι x d p) (hp : p ≠ 0) :
    HasSymAt ι x⁻¹ (-d) p⁻¹ := by
  rcases hx with ⟨a, b, da, db, hb, hxeq, ha_deg, hb_deg, hb_top, hd, hpeq⟩
  have ha_top : homogPart K (ev K a) da ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hpeq
    exact hp hpeq
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, homogPart_zero] at ha_top
    exact ha_top rfl
  refine ⟨b, a, db, da, ha_ne, by rw [hxeq, mul_inv_rev, inv_inv], hb_deg, ha_deg, ha_top,
    by omega, by rw [hpeq, mul_inv_rev, inv_inv, mul_comm]⟩

private lemma hasSymAt_ofNat_mul (hι_inj : Function.Injective ι) {x : DM} {d : ℤ} {p : Frac6 K} (n : ℕ)
    (hx : HasSymAt ι x d p) :
    HasSymAt ι ((n : DM) * x) d ((n : Frac6 K) * p) := by
  have hev : ev K (n : AlgM K) = MvPolynomial.monomial 0 (n : K) := by
    rw [show (n : AlgM K) = (n : K) • (1 : AlgM K) by rw [algM_nat_smul, mul_one]]
    rw [map_smul, ev_one, MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.C_apply]
  have hn : HasSymAt ι (ι (n : AlgM K)) (0 : ℤ)
      (algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K (n : AlgM K)) 0)) := by
    apply hasSymAt_of_M ι
    rw [hev]
    exact hasWdegLe_monomial K _ (by simp [wdeg_zero])
  have hev_top : algebraMap (Poly6 K) (Frac6 K) (homogPart K (ev K (n : AlgM K)) 0) = (n : Frac6 K) := by
    rw [hev, homogPart_monomial, if_pos wdeg_zero, ← MvPolynomial.C_apply, map_natCast, map_natCast]
  rw [hev_top, map_natCast] at hn
  simpa using hasSymAt_mul ι hι_inj hn hx

end SymCalculus

/-! ### Putting everything together for H1 -/

private lemma exists_fraction_algM :
    ∃ (DM : Type) (_ : DivisionRing DM) (_ : Algebra K DM) (ι : AlgM K →ₐ[K] DM),
      Function.Injective ι.toRingHom ∧
      (∀ x : DM, ∃ a b : AlgM K, b ≠ 0 ∧ x = ι a * (ι b)⁻¹) := by
  have _ : Nontrivial (AlgM K) := nontrivial_algM K
  have _ : NoZeroDivisors (AlgM K) := noZeroDivisors_algM K
  obtain ⟨instOre⟩ := oreSet_op_algM K
  let _ : OreLocalization.OreSet (nonZeroDivisors (AlgM K)ᵐᵒᵖ) := instOre
  let D_op := OreLocalization (nonZeroDivisors (AlgM K)ᵐᵒᵖ) (AlgM K)ᵐᵒᵖ
  let DM := D_opᵐᵒᵖ
  let ι : AlgM K →ₐ[K] DM :=
    { toFun := fun a => MulOpposite.op (OreLocalization.numeratorRingHom (MulOpposite.op a))
      map_one' := by
        change MulOpposite.op (OreLocalization.numeratorRingHom (1 : (AlgM K)ᵐᵒᵖ)) = 1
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
          (algebraMap K (AlgM K)ᵐᵒᵖ c)) = algebraMap K DM c
        rfl }
  refine ⟨DM, inferInstance, inferInstance, ι, ?_, ?_⟩
  · intro a₁ a₂ h
    have h1 := MulOpposite.op_injective h
    have h2 := OreLocalization.numeratorHom_inj
      (S := nonZeroDivisors (AlgM K)ᵐᵒᵖ)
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
            (S := nonZeroDivisors (AlgM K)ᵐᵒᵖ)
            (fun x hx => (mem_nonZeroDivisors_iff.mp hx).1)
            (show OreLocalization.numeratorHom b_op.1 = OreLocalization.numeratorHom 0 by
              simpa [OreLocalization.numeratorRingHom_apply] using h0)
          exact nonZeroDivisors.coe_ne_zero b_op h1
        rw [← hmul, inv_mul_cancel_left₀ hb_ne]
      have hf_a : ι a_op.unop = MulOpposite.op (OreLocalization.numeratorRingHom a_op) := by
        simp [ι]
      have hf_b : ι b_op.1.unop = MulOpposite.op (OreLocalization.numeratorRingHom b_op.1) := by
        simp [ι]
      change MulOpposite.op (a_op /ₒ b_op) = ι a_op.unop * (ι b_op.1.unop)⁻¹
      rw [hf_a, hf_b, ← MulOpposite.op_inv, ← MulOpposite.op_mul, hfrac]

private lemma ev_pow_hasWdegLe {d : ℕ} {a : AlgM K} (ha : hasWdegLe K d (ev K a)) (n : ℕ) :
    hasWdegLe K (d * n) (ev K (a ^ n)) ∧
    homogPart K (ev K (a ^ n)) (d * n) = homogPart K (ev K a) d ^ n := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero, ev_one]
    have h1 : (1 : Poly6 K) = MvPolynomial.monomial 0 1 := by simp [MvPolynomial.monomial_zero']
    refine ⟨by rw [h1]; exact hasWdegLe_monomial K 1 (by simp [wdeg_zero]), ?_⟩
    rw [h1, homogPart_monomial, if_pos wdeg_zero, ← h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h := ev_mul_hasWdegLe K ih.1 ha
    have hmul : d * n + d = d * (n + 1) := by ring
    rw [hmul] at h
    exact ⟨h.1, by rw [h.2, ih.2]⟩

private lemma poly_eval_CZ_ne_zero [CharZero K]
    (ZM : AlgM K)
    (hZ_deg : hasWdegLe K 5 (ev K ZM))
    (hZ_top : homogPart K (ev K ZM) 5 =
      4 * MvPolynomial.X 1 * MvPolynomial.X 5 ^ 2 -
      4 * MvPolynomial.X 3 * MvPolynomial.X 5 * MvPolynomial.X 4 -
      4 * MvPolynomial.X 2 * MvPolynomial.X 4 ^ 2)
    (p : MvPolynomial (Fin 2) K) (hp : p ≠ 0) :
    ∑ d ∈ p.support, MvPolynomial.coeff d p • (mgen K 0 ^ (d 0) * ZM ^ (d 1)) ≠ 0 := by
  have hne : p.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hp (MvPolynomial.support_eq_empty.mp h)
  let degCZ : (Fin 2 →₀ ℕ) → ℕ := fun d => d 0 + 5 * d 1
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_max_image p.support degCZ hne
  let D : ℕ := degCZ d₀
  have hC_deg : hasWdegLe K 1 (ev K (mgen K 0)) := by
    rw [ev_mgen, MvPolynomial.X]
    exact hasWdegLe_monomial K 1 (by rw [wdeg_single]; decide)
  have hC_top : homogPart K (ev K (mgen K 0)) 1 = MvPolynomial.X 0 := by
    rw [ev_mgen, MvPolynomial.X, homogPart_monomial, if_pos (by rw [wdeg_single]; decide)]
  intro hsum0
  have hhom : homogPart K (ev K (∑ d ∈ p.support,
      MvPolynomial.coeff d p • (mgen K 0 ^ (d 0) * ZM ^ (d 1)))) D = 0 := by
    rw [hsum0, map_zero, homogPart_zero]
  rw [map_sum, homogPart_sum] at hhom
  have hterm : ∀ d ∈ p.support,
      homogPart K (ev K (MvPolynomial.coeff d p • (mgen K 0 ^ (d 0) * ZM ^ (d 1)))) D =
      if degCZ d = D then
        MvPolynomial.coeff d p •
          (MvPolynomial.X 0 ^ (d 0) * (homogPart K (ev K ZM) 5) ^ (d 1))
      else 0 := by
    intro d hd
    rw [map_smul, homogPart_smul]
    have hCp := ev_pow_hasWdegLe K hC_deg (d 0)
    have hZp := ev_pow_hasWdegLe K hZ_deg (d 1)
    have hmul := ev_mul_hasWdegLe K hCp.1 hZp.1
    have hdeg_eq : 1 * d 0 + 5 * d 1 = degCZ d := by simp [degCZ]
    rw [hdeg_eq] at hmul
    by_cases heq : degCZ d = D
    · rw [if_pos heq, ← heq, hmul.2, hCp.2, hZp.2, hC_top]
    · rw [if_neg heq]
      have hlt : degCZ d < D := lt_of_le_of_ne (hd₀_max d hd) heq
      rw [homogPart_eq_zero_of_lt K hmul.1 hlt, smul_zero]
  have hsum_eq :
      ∑ d ∈ p.support, (if degCZ d = D then
        MvPolynomial.coeff d p •
          (MvPolynomial.X 0 ^ (d 0) * (homogPart K (ev K ZM) 5) ^ (d 1))
      else 0) = 0 := by
    calc ∑ d ∈ p.support, (if degCZ d = D then
          MvPolynomial.coeff d p •
            (MvPolynomial.X 0 ^ (d 0) * (homogPart K (ev K ZM) 5) ^ (d 1))
        else 0)
        = ∑ d ∈ p.support, homogPart K (ev K (MvPolynomial.coeff d p •
            (mgen K 0 ^ (d 0) * ZM ^ (d 1)))) D :=
          Finset.sum_congr rfl (fun d hd => (hterm d hd).symm)
      _ = 0 := hhom
  -- Evaluate at (X 0, X 1, 0, 0, 0, 1) in MvPolynomial (Fin 2) K
  let eval2 : Poly6 K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval (fun i : Fin 6 =>
      if i = 0 then MvPolynomial.X 0
      else if i = 1 then MvPolynomial.X 1
      else if i = 5 then 1
      else 0)
  have hZ_eval : eval2 (homogPart K (ev K ZM) 5) = 4 * MvPolynomial.X 1 := by
    rw [hZ_top]
    simp only [map_sub, map_mul, map_pow, map_ofNat, eval2, MvPolynomial.aeval_X, Fin.reduceEq,
      ite_true, ite_false]
    ring
  have hX0_eval : eval2 (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [eval2]
  have h0_eval := congrArg (fun q => MvPolynomial.coeff d₀ (eval2 q)) hsum_eq
  rw [map_zero, MvPolynomial.coeff_zero, map_sum, MvPolynomial.coeff_sum] at h0_eval
  have hsingle : ∀ d ∈ p.support,
      MvPolynomial.coeff d₀ (eval2 (if degCZ d = D then
        MvPolynomial.coeff d p •
          (MvPolynomial.X 0 ^ (d 0) * (homogPart K (ev K ZM) 5) ^ (d 1))
      else 0)) =
      if d = d₀ then MvPolynomial.coeff d₀ p * (4 : K) ^ (d₀ 1) else 0 := by
    intro d _
    by_cases hdeg : degCZ d = D
    · rw [if_pos hdeg, map_smul, map_mul, map_pow, map_pow, hX0_eval, hZ_eval, mul_pow]
      have hmon : MvPolynomial.X 0 ^ (d 0) * ((4 : MvPolynomial (Fin 2) K) ^ (d 1) *
          MvPolynomial.X 1 ^ (d 1)) =
          (4 : K) ^ (d 1) • MvPolynomial.monomial d (1 : K) := by
        have h4 : (4 : MvPolynomial (Fin 2) K) ^ (d 1) = MvPolynomial.C ((4 : K) ^ (d 1)) := by
          rw [map_pow, map_ofNat]
        rw [h4, mul_left_comm, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        congr 1
        refine congrArg (fun β => MvPolynomial.monomial β (1 : K)) ?_
        ext i; fin_cases i <;> simp
      rw [hmon, smul_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases hdd : d = d₀
      · subst hdd; simp
      · simp [hdd]
    · rw [if_neg hdeg, map_zero, MvPolynomial.coeff_zero]
      have hne' : d ≠ d₀ := fun h => hdeg (by rw [h])
      rw [if_neg hne']
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' p.support d₀, if_pos hd₀_mem] at h0_eval
  have hc0 : MvPolynomial.coeff d₀ p ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀_mem
  have h4ne : (4 : K) ^ (d₀ 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hc0 h4ne h0_eval

theorem prove_H1_local [CharZero K] :
    ∃ (DM : Type) (_ : DivisionRing DM) (_ : Algebra K DM) (ι : AlgM K →ₐ[K] DM),
      (Function.Injective ι.toRingHom ∧ ∀ x : DM, ∃ a b : AlgM K, b ≠ 0 ∧ x = ι a * (ι b)⁻¹) ∧
      let g := fun i => ι (RingCon.mk' (ringConGen (rM K)) (FreeAlgebra.ι K i))
      let E := g 0; let F := g 1; let H := g 2; let U := g 3; let V := g 4; let C := g 5
      let Ω := 2 * (E * F + F * E) + H * H
      let s := U⁻¹ * (2 * E * V + U * H - U)
      let A := Ω - s * s + 1
      let Z := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V - Ω * Ω + 2 * C * Ω + Ω + C
      let Q := Z + Ω * Ω - 2 * C * Ω + Ω - 3 * C - 2 * (Ω - C) * s
      E ≠ 0 ∧ U ≠ 0 ∧ A ≠ 0 ∧ Q ≠ 0 ∧
      ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 →
        ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1) ≠ 0 := by
  rcases exists_fraction_algM K with ⟨DM, instDiv, instAlg, ι, hι_inj, hι_frac⟩
  let _ : DivisionRing DM := instDiv
  let _ : Algebra K DM := instAlg
  refine ⟨DM, instDiv, instAlg, ι, ⟨hι_inj, hι_frac⟩, ?_⟩
  set g := fun i => ι (RingCon.mk' (ringConGen (rM K)) (FreeAlgebra.ι K i))
  set E := g 0; set F := g 1; set H := g 2; set U := g 3; set V := g 4; set C := g 5
  set Ω := 2 * (E * F + F * E) + H * H
  set s := U⁻¹ * (2 * E * V + U * H - U)
  set A := Ω - s * s + 1
  set Z := 4 * F * U * U - 2 * H * (U * V + V * U) - 4 * E * V * V - Ω * Ω + 2 * C * Ω + Ω + C
  set Q := Z + Ω * Ω - 2 * C * Ω + Ω - 3 * C - 2 * (Ω - C) * s
  -- Link g i to ι (mgen K _)
  have hC_eq : C = ι (mgen K 0) := rfl
  have hF_eq : F = ι (mgen K 1) := rfl
  have hE_eq : E = ι (mgen K 2) := rfl
  have hH_eq : H = ι (mgen K 3) := rfl
  have hV_eq : V = ι (mgen K 4) := rfl
  have hU_eq : U = ι (mgen K 5) := rfl
  -- Basic HasSymAt for the 6 generators
  let aF : Poly6 K →+* Frac6 K := algebraMap (Poly6 K) (Frac6 K)
  have hsym_gen : ∀ i : Fin 6, HasSymAt ι (ι (mgen K i)) (wt i : ℤ) (aF (MvPolynomial.X i)) := by
    intro i
    have hdeg : hasWdegLe K (wt i) (ev K (mgen K i)) := by
      rw [ev_mgen, MvPolynomial.X]
      exact hasWdegLe_monomial K 1 (by rw [wdeg_single, mul_one])
    have htop : homogPart K (ev K (mgen K i)) (wt i) = MvPolynomial.X i := by
      rw [ev_mgen, MvPolynomial.X, homogPart_monomial, if_pos (by rw [wdeg_single, mul_one])]
    simpa [htop, aF] using hasSymAt_of_M ι (mgen K i) (wt i) hdeg
  have hsym_C : HasSymAt ι C 1 (aF (MvPolynomial.X 0)) := by simpa [hC_eq, wt] using hsym_gen 0
  have hsym_F : HasSymAt ι F 1 (aF (MvPolynomial.X 1)) := by simpa [hF_eq, wt] using hsym_gen 1
  have hsym_E : HasSymAt ι E 1 (aF (MvPolynomial.X 2)) := by simpa [hE_eq, wt] using hsym_gen 2
  have hsym_H : HasSymAt ι H 1 (aF (MvPolynomial.X 3)) := by simpa [hH_eq, wt] using hsym_gen 3
  have hsym_V : HasSymAt ι V 2 (aF (MvPolynomial.X 4)) := by simpa [hV_eq, wt] using hsym_gen 4
  have hsym_U : HasSymAt ι U 2 (aF (MvPolynomial.X 5)) := by simpa [hU_eq, wt] using hsym_gen 5
  have hsym_1 : HasSymAt ι (1 : DM) 0 (1 : Frac6 K) := by
    have h := hasSymAt_of_M ι (1 : AlgM K) 0 (by rw [ev_one]; exact hasWdegLe_monomial K 1 (by simp [wdeg_zero]))
    have htop : homogPart K (ev K (1 : AlgM K)) 0 = 1 := by
      rw [ev_one]
      have h1 : (1 : Poly6 K) = MvPolynomial.monomial 0 1 := by simp [MvPolynomial.monomial_zero']
      rw [h1, homogPart_monomial, if_pos wdeg_zero, ← h1]
    simpa [htop] using h
  -- 1. E ≠ 0 and U ≠ 0
  have hE_ne : E ≠ 0 := hasSymAt_ne_zero ι hι_inj hsym_E (map_ne_zero_poly (MvPolynomial.X_ne_zero 2))
  have hU_ne : U ≠ 0 := hasSymAt_ne_zero ι hι_inj hsym_U (map_ne_zero_poly (MvPolynomial.X_ne_zero 5))
  -- 2. HasSymAt for Ω, s, A
  have hsym_EF := hasSymAt_mul ι hι_inj hsym_E hsym_F
  have hsym_FE := hasSymAt_mul ι hι_inj hsym_F hsym_E
  have hsym_HH := hasSymAt_mul ι hι_inj hsym_H hsym_H
  have hsym_Ω : HasSymAt ι Ω 2
      (aF (4 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3 ^ 2)) := by
    have h1 := hasSymAt_add ι hι_inj (hasSymAt_ofNat_mul ι hι_inj 2 (hasSymAt_add ι hι_inj hsym_EF hsym_FE)) hsym_HH
    have h1' : HasSymAt ι Ω (1 + 1)
        (2 * (aF (MvPolynomial.X 2) * aF (MvPolynomial.X 1) + aF (MvPolynomial.X 1) * aF (MvPolynomial.X 2)) +
          aF (MvPolynomial.X 3) * aF (MvPolynomial.X 3)) := h1
    have h2eq : (1 + 1 : ℤ) = 2 := by norm_num
    rw [h2eq] at h1'
    have hpeq : 2 * (aF (MvPolynomial.X 2) * aF (MvPolynomial.X 1) + aF (MvPolynomial.X 1) * aF (MvPolynomial.X 2)) +
        aF (MvPolynomial.X 3) * aF (MvPolynomial.X 3) =
        aF (4 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3 ^ 2) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    rwa [hpeq] at h1'
  have hsym_2EV : HasSymAt ι (2 * E * V) 3 (2 * aF (MvPolynomial.X 2) * aF (MvPolynomial.X 4)) := by
    have h1 := hasSymAt_mul ι hι_inj (hasSymAt_ofNat_mul ι hι_inj 2 hsym_E) hsym_V
    simpa using h1
  have hsym_UH : HasSymAt ι (U * H) 3 (aF (MvPolynomial.X 5) * aF (MvPolynomial.X 3)) :=
    hasSymAt_mul ι hι_inj hsym_U hsym_H
  have hsym_U3 : HasSymAt ι U 3 0 := hasSymAt_raise ι hsym_U (by omega)
  have hsym_Shat : HasSymAt ι (2 * E * V + U * H - U) 3
      (aF (2 * MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 5 * MvPolynomial.X 3)) := by
    have h1 := hasSymAt_sub ι hι_inj (hasSymAt_add ι hι_inj hsym_2EV hsym_UH) hsym_U3
    convert h1 using 1
    simp only [map_add, map_mul, map_ofNat]
    ring
  have hsym_Uinv : HasSymAt ι U⁻¹ (-2) (aF (MvPolynomial.X 5))⁻¹ :=
    hasSymAt_inv ι hsym_U (map_ne_zero_poly (MvPolynomial.X_ne_zero 5))
  have hsym_s : HasSymAt ι s 1
      ((aF (MvPolynomial.X 5))⁻¹ *
        aF (2 * MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 5 * MvPolynomial.X 3)) := by
    simpa [s] using hasSymAt_mul ι hι_inj hsym_Uinv hsym_Shat
  have hsym_ss := hasSymAt_mul ι hι_inj hsym_s hsym_s
  have hsym_1_2 : HasSymAt ι (1 : DM) 2 0 := hasSymAt_raise ι hsym_1 (by omega)
  have hsym_A := hasSymAt_add ι hι_inj (hasSymAt_sub ι hι_inj hsym_Ω hsym_ss) hsym_1_2
  have hA_ne : A ≠ 0 := by
    apply hasSymAt_ne_zero ι hι_inj hsym_A
    intro h0
    have hX5 : aF (MvPolynomial.X 5) ≠ 0 := map_ne_zero_poly (MvPolynomial.X_ne_zero 5)
    have hmul0 := congrArg (fun z => z * (aF (MvPolynomial.X 5) * aF (MvPolynomial.X 5))) h0
    simp only [add_zero, sub_mul, zero_mul] at hmul0
    have hnum : aF ((4 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3 ^ 2) *
        MvPolynomial.X 5 ^ 2 -
        (2 * MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 5 * MvPolynomial.X 3) ^ 2) = 0 := by
      have hsimp : ((aF (MvPolynomial.X 5))⁻¹ *
          aF (2 * MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 5 * MvPolynomial.X 3) *
          ((aF (MvPolynomial.X 5))⁻¹ *
          aF (2 * MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 5 * MvPolynomial.X 3))) *
          (aF (MvPolynomial.X 5) * aF (MvPolynomial.X 5)) =
          aF (2 * MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 5 * MvPolynomial.X 3) ^ 2 := by
        field_simp
      rw [hsimp] at hmul0
      simpa only [map_sub, map_mul, map_pow, pow_two] using hmul0
    have hpoly0 : (4 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3 ^ 2) *
        MvPolynomial.X 5 ^ 2 -
        (2 * MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 5 * MvPolynomial.X 3) ^ 2 = (0 : Poly6 K) :=
      IsFractionRing.injective (Poly6 K) (Frac6 K) (by rw [hnum, map_zero])
    -- Evaluate at (0, 1, 1, 0, 0, 1): gives 4 * 1 * 1 * 1 - 0 = 4 ≠ 0
    have heval := congrArg (MvPolynomial.eval (fun i : Fin 6 =>
      if i = 1 ∨ i = 2 ∨ i = 5 then (1 : K) else 0)) hpoly0
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, MvPolynomial.eval_X,
      Fin.reduceEq, or_self, or_false, false_or, ite_true, ite_false] at heval
    norm_num at heval
  -- 3. Z in AlgM K: degree 5 and leading term
  let ΩM : AlgM K := 2 * (mgen K 2 * mgen K 1 + mgen K 1 * mgen K 2) + mgen K 3 * mgen K 3
  let ZM : AlgM K := 4 * mgen K 1 * mgen K 5 * mgen K 5 -
      2 * mgen K 3 * (mgen K 5 * mgen K 4 + mgen K 4 * mgen K 5) -
      4 * mgen K 2 * mgen K 4 * mgen K 4 - ΩM * ΩM + 2 * mgen K 0 * ΩM + ΩM + mgen K 0
  have hZM_eq : ι ZM = Z := by
    simp only [ZM, ΩM, Z, Ω, map_add, map_sub, map_mul, map_ofNat,
      hC_eq, hF_eq, hE_eq, hH_eq, hV_eq, hU_eq]
  have hdeg_gen : ∀ i : Fin 6, hasWdegLe K (wt i) (ev K (mgen K i)) ∧
      homogPart K (ev K (mgen K i)) (wt i) = MvPolynomial.X i := fun i => by
    rw [ev_mgen, MvPolynomial.X]
    exact ⟨hasWdegLe_monomial K 1 (by rw [wdeg_single, mul_one]),
      by rw [homogPart_monomial, if_pos (by rw [wdeg_single, mul_one])]⟩
  have hdeg_ofNat_mul : ∀ (n : ℕ) (d : ℕ) (a : AlgM K), hasWdegLe K d (ev K a) →
      hasWdegLe K d (ev K ((n : AlgM K) * a)) ∧
      homogPart K (ev K ((n : AlgM K) * a)) d = (n : Poly6 K) * homogPart K (ev K a) d := by
    intro n d a ha
    have heq : (n : AlgM K) * a = (n : K) • a := (algM_nat_smul K n a).symm
    rw [heq, map_smul, homogPart_smul]
    refine ⟨hasWdegLe_smul K (n : K) ha, ?_⟩
    rw [MvPolynomial.smul_eq_C_mul, map_natCast]
  have hΩM_deg : hasWdegLe K 2 (ev K ΩM) := by
    have h21 := (ev_mul_hasWdegLe K (hdeg_gen 2).1 (hdeg_gen 1).1).1
    have h12 := (ev_mul_hasWdegLe K (hdeg_gen 1).1 (hdeg_gen 2).1).1
    have h33 := (ev_mul_hasWdegLe K (hdeg_gen 3).1 (hdeg_gen 3).1).1
    dsimp only [ΩM]; rw [map_add]
    exact hasWdegLe_add K (hdeg_ofNat_mul 2 2 _ (by rw [map_add]; exact hasWdegLe_add K h21 h12)).1 h33
  have h4FUU := ev_mul_hasWdegLe K
    (ev_mul_hasWdegLe K (hdeg_ofNat_mul 4 1 _ (hdeg_gen 1).1).1 (hdeg_gen 5).1).1 (hdeg_gen 5).1
  have h4FUU_top : homogPart K (ev K (4 * mgen K 1 * mgen K 5 * mgen K 5)) 5 =
      4 * MvPolynomial.X 1 * MvPolynomial.X 5 ^ 2 := by
    have h1 := (ev_mul_hasWdegLe K (hdeg_ofNat_mul 4 1 _ (hdeg_gen 1).1).1 (hdeg_gen 5).1).2
    have h2 := h4FUU.2
    have h4F := (hdeg_ofNat_mul 4 1 _ (hdeg_gen 1).1).2
    have hg1 := (hdeg_gen 1).2; rw [wt_1] at hg1
    have hg5 := (hdeg_gen 5).2; rw [wt_5] at hg5
    simp only [wt_5] at h1 h2 h4F
    norm_num at h1 h2 h4F
    rw [h2, h1, h4F, hg1, hg5]; ring
  have hUVVU_deg : hasWdegLe K 4 (ev K (mgen K 5 * mgen K 4 + mgen K 4 * mgen K 5)) := by
    rw [map_add]
    exact hasWdegLe_add K (ev_mul_hasWdegLe K (hdeg_gen 5).1 (hdeg_gen 4).1).1
      (ev_mul_hasWdegLe K (hdeg_gen 4).1 (hdeg_gen 5).1).1
  have h2HUV := ev_mul_hasWdegLe K (hdeg_ofNat_mul 2 1 _ (hdeg_gen 3).1).1 hUVVU_deg
  have h2HUV_top : homogPart K (ev K (2 * mgen K 3 * (mgen K 5 * mgen K 4 + mgen K 4 * mgen K 5))) 5 =
      4 * MvPolynomial.X 3 * MvPolynomial.X 5 * MvPolynomial.X 4 := by
    have h2H := (hdeg_ofNat_mul 2 1 _ (hdeg_gen 3).1).2
    have h54 := (ev_mul_hasWdegLe K (hdeg_gen 5).1 (hdeg_gen 4).1).2
    have h45 := (ev_mul_hasWdegLe K (hdeg_gen 4).1 (hdeg_gen 5).1).2
    have hmul := h2HUV.2
    have hg3 := (hdeg_gen 3).2; rw [wt_3] at hg3
    have hg4 := (hdeg_gen 4).2; rw [wt_4] at hg4
    have hg5 := (hdeg_gen 5).2; rw [wt_5] at hg5
    simp only [wt_4, wt_5] at h2H h54 h45 hmul
    norm_num at h2H h54 h45 hmul
    rw [hmul, h2H, homogPart_add, h54, h45, hg3, hg5, hg4]
    ring
  have h4EVV := ev_mul_hasWdegLe K
    (ev_mul_hasWdegLe K (hdeg_ofNat_mul 4 1 _ (hdeg_gen 2).1).1 (hdeg_gen 4).1).1 (hdeg_gen 4).1
  have h4EVV_top : homogPart K (ev K (4 * mgen K 2 * mgen K 4 * mgen K 4)) 5 =
      4 * MvPolynomial.X 2 * MvPolynomial.X 4 ^ 2 := by
    have h1 := (ev_mul_hasWdegLe K (hdeg_ofNat_mul 4 1 _ (hdeg_gen 2).1).1 (hdeg_gen 4).1).2
    have h2 := h4EVV.2
    have h4E := (hdeg_ofNat_mul 4 1 _ (hdeg_gen 2).1).2
    have hg2 := (hdeg_gen 2).2; rw [wt_2] at hg2
    have hg4 := (hdeg_gen 4).2; rw [wt_4] at hg4
    simp only [wt_4] at h1 h2 h4E
    norm_num at h1 h2 h4E
    rw [h2, h1, h4E, hg2, hg4]; ring
  have hZ_rem_deg : hasWdegLe K 4 (ev K (-(ΩM * ΩM) + 2 * mgen K 0 * ΩM + ΩM + mgen K 0)) := by
    have hΩ2 := (ev_mul_hasWdegLe K hΩM_deg hΩM_deg).1
    have h2CΩ := (ev_mul_hasWdegLe K (hdeg_ofNat_mul 2 1 _ (hdeg_gen 0).1).1 hΩM_deg).1
    simp only [map_add, map_neg]
    exact hasWdegLe_add K (hasWdegLe_add K (hasWdegLe_add K (hasWdegLe_neg K hΩ2)
      (hasWdegLe_mono K (by omega) h2CΩ))
      (hasWdegLe_mono K (by omega) hΩM_deg))
      (hasWdegLe_mono K (by rw [wt_0]; omega) (hdeg_gen 0).1)
  have hZM_split : ZM = (4 * mgen K 1 * mgen K 5 * mgen K 5 -
      2 * mgen K 3 * (mgen K 5 * mgen K 4 + mgen K 4 * mgen K 5) -
      4 * mgen K 2 * mgen K 4 * mgen K 4) +
      (-(ΩM * ΩM) + 2 * mgen K 0 * ΩM + ΩM + mgen K 0) := by
    dsimp only [ZM]; abel
  have hZM_deg : hasWdegLe K 5 (ev K ZM) := by
    rw [hZM_split, map_add, map_sub, map_sub]
    exact hasWdegLe_add K (hasWdegLe_sub K (hasWdegLe_sub K h4FUU.1 h2HUV.1) h4EVV.1)
      (hasWdegLe_mono K (by omega) hZ_rem_deg)
  have hZM_top : homogPart K (ev K ZM) 5 =
      4 * MvPolynomial.X 1 * MvPolynomial.X 5 ^ 2 -
      4 * MvPolynomial.X 3 * MvPolynomial.X 5 * MvPolynomial.X 4 -
      4 * MvPolynomial.X 2 * MvPolynomial.X 4 ^ 2 := by
    rw [hZM_split, map_add, homogPart_add, homogPart_eq_zero_of_lt K hZ_rem_deg (by omega),
      add_zero, map_sub, map_sub, homogPart_sub, homogPart_sub, h4FUU_top, h2HUV_top, h4EVV_top]
  -- 4. Q ≠ 0
  have hsym_Z : HasSymAt ι Z 5
      (aF (4 * MvPolynomial.X 1 * MvPolynomial.X 5 ^ 2 -
        4 * MvPolynomial.X 3 * MvPolynomial.X 5 * MvPolynomial.X 4 -
        4 * MvPolynomial.X 2 * MvPolynomial.X 4 ^ 2)) := by
    rw [← hZM_eq, ← hZM_top]
    exact hasSymAt_of_M ι ZM 5 hZM_deg
  have hsym_ΩΩ5 : HasSymAt ι (Ω * Ω) 5 0 :=
    hasSymAt_raise ι (hasSymAt_mul ι hι_inj hsym_Ω hsym_Ω) (by omega)
  have hsym_2CΩ5 : HasSymAt ι (2 * C * Ω) 5 0 :=
    hasSymAt_raise ι (hasSymAt_mul ι hι_inj (hasSymAt_ofNat_mul ι hι_inj 2 hsym_C) hsym_Ω) (by omega)
  have hsym_Ω5 : HasSymAt ι Ω 5 0 := hasSymAt_raise ι hsym_Ω (by omega)
  have hsym_3C5 : HasSymAt ι (3 * C) 5 0 :=
    hasSymAt_raise ι (hasSymAt_ofNat_mul ι hι_inj 3 hsym_C) (by omega)
  have hsym_C2 : HasSymAt ι C 2 0 := hasSymAt_raise ι hsym_C (by omega)
  have hsym_2ΩCs5 : HasSymAt ι (2 * (Ω - C) * s) 5 0 :=
    hasSymAt_raise ι (hasSymAt_mul ι hι_inj
      (hasSymAt_ofNat_mul ι hι_inj 2 (hasSymAt_sub ι hι_inj hsym_Ω hsym_C2)) hsym_s) (by omega)
  have hsym_Q : HasSymAt ι Q 5
      (aF (4 * MvPolynomial.X 1 * MvPolynomial.X 5 ^ 2 -
        4 * MvPolynomial.X 3 * MvPolynomial.X 5 * MvPolynomial.X 4 -
        4 * MvPolynomial.X 2 * MvPolynomial.X 4 ^ 2)) := by
    have h1 := hasSymAt_sub ι hι_inj
      (hasSymAt_sub ι hι_inj
        (hasSymAt_add ι hι_inj
          (hasSymAt_sub ι hι_inj (hasSymAt_add ι hι_inj hsym_Z hsym_ΩΩ5) hsym_2CΩ5)
          hsym_Ω5)
        hsym_3C5)
      hsym_2ΩCs5
    simpa [Q] using h1
  have hQ_ne : Q ≠ 0 := by
    apply hasSymAt_ne_zero ι hι_inj hsym_Q
    apply map_ne_zero_poly
    intro h0
    have heval := congrArg (MvPolynomial.eval (fun i : Fin 6 =>
      if i = 1 ∨ i = 5 then (1 : K) else 0)) h0
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, MvPolynomial.eval_X,
      Fin.reduceEq, or_self, or_false, false_or, ite_true, ite_false] at heval
    norm_num at heval
  -- 5. Algebraic independence of C and Z
  refine ⟨hE_ne, hU_ne, hA_ne, hQ_ne, fun p hp => ?_⟩
  have hsum_map :
      ∑ d ∈ p.support, algebraMap K DM (MvPolynomial.coeff d p) * C ^ (d 0) * Z ^ (d 1) =
      ι (∑ d ∈ p.support, MvPolynomial.coeff d p • (mgen K 0 ^ (d 0) * ZM ^ (d 1))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [map_smul, map_mul, map_pow, map_pow, hZM_eq, ← hC_eq, Algebra.smul_def, mul_assoc]
  rw [hsum_map]
  intro h0
  exact poly_eval_CZ_ne_zero K ZM hZM_deg hZM_top p hp
    (hι_inj (show ι.toRingHom _ = ι.toRingHom 0 by simpa using h0))

end BW

end OMA.P_mo_365710_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_365710_R1_H3_R1_H4_R1.H1 := by
  intro K _ _ _
  exact OMA.P_mo_365710_R1_H3_R1_H4_R1_H1.prove_H1_local K
