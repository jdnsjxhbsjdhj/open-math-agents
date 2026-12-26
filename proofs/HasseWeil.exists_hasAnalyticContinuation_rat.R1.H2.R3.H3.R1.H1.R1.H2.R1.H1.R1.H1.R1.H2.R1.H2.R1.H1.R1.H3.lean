import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace LastCommutator

open scoped commutatorElement

/-- The last derived subgroup with nontrivial projective image is normal.
Its commutators are scalar and have determinant one, hence are signs. -/
theorem exists_normal (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ))
    [hsolv : Group.IsSolvable Γ]
    (hΓ : ∃ a : Γ, ¬ ∃ z : ℂ, a.val.val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ H : Subgroup Γ, H.Normal ∧
      (∃ a : Γ, a ∈ H ∧ ¬ ∃ z : ℂ, a.val.val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ∀ a ∈ H, ∀ b ∈ H, a.val.val * b.val.val = b.val.val * a.val.val ∨
        a.val.val * b.val.val = -(b.val.val * a.val.val) := by
  let P (n : ℕ) := ∀ a ∈ derivedSeries Γ n,
    ∃ z : ℂ, a.val.val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hstart : ¬ P 0 := by
    obtain ⟨a, ha⟩ := hΓ
    exact fun h => ha (h a (by simp))
  have hstop : ∃ n, P n := by
    obtain ⟨n, hn⟩ := id hsolv
    refine ⟨n, ?_⟩
    intro a ha
    rw [hn, Subgroup.mem_bot] at ha
    subst a
    exact ⟨1, (one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)).symm⟩
  obtain ⟨n, hn, hs⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hstart hstop
  refine ⟨derivedSeries Γ n, derivedSeries_normal Γ n, ?_, ?_⟩
  · by_contra h
    exact hn fun a ha => Classical.byContradiction fun h' => h ⟨a, ha, h'⟩
  · intro a ha b hb
    have hc : ⁅a, b⁆ ∈ derivedSeries Γ (n + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator ha hb
    obtain ⟨z, hz⟩ := hs ⁅a, b⁆ hc
    have hab : a * b = ⁅a, b⁆ * (b * a) := by
      rw [commutatorElement_def, ← mul_assoc, inv_mul_cancel_right, inv_mul_cancel_right]
    have he := congrArg (fun g : Γ => g.val.val) hab
    change a.val.val * b.val.val = (⁅a, b⁆ : Γ).val.val * (b.val.val * a.val.val) at he
    rw [hz, smul_mul_assoc, one_mul] at he
    have hd := congrArg Matrix.det he
    rw [Matrix.det_mul_comm, Matrix.det_smul, Fintype.card_fin] at hd
    have hne : (b.val.val * a.val.val).det ≠ 0 :=
      Matrix.GeneralLinearGroup.det_ne_zero (b.val * a.val)
    have hz₂ : z ^ 2 = (1 : ℂ) ^ 2 := by
      apply mul_right_cancel₀ hne
      rw [one_pow, one_mul]
      exact hd.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz₂ with h | h
    · left
      rwa [h, one_smul] at he
    · right
      rwa [h, neg_one_smul] at he

end LastCommutator

namespace LinePair

private lemma coordinates {u v : Fin 2 → ℂ} (h : LinearIndependent ℂ ![u, v])
    (w : Fin 2 → ℂ) : ∃ x y : ℂ, x • u + y • v = w := by
  have ht := h.span_eq_top_of_card_eq_finrank (Module.finrank_fintype_fun_eq_card ℂ).symm
  rw [Matrix.range_cons_cons_empty] at ht
  apply Submodule.mem_span_pair.mp
  rw [ht]
  exact Submodule.mem_top

private lemma scalar_of_pair {A : Matrix (Fin 2) (Fin 2) ℂ} {u v : Fin 2 → ℂ} {z : ℂ}
    (h : LinearIndependent ℂ ![u, v]) (hu : A.mulVec u = z • u) (hv : A.mulVec v = z • v) :
    A = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x, y, hxy⟩ := coordinates h (Pi.single i 1)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← hxy, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, smul_add, smul_comm x z, smul_comm y z]

private lemma two_lines {A : Matrix (Fin 2) (Fin 2) ℂ} {u v w : Fin 2 → ℂ} {r s t : ℂ}
    (h : LinearIndependent ℂ ![u, v]) (hu : A.mulVec u = r • u) (hv : A.mulVec v = s • v)
    (hrs : r ≠ s) (hw : A.mulVec w = t • w) :
    (∃ z : ℂ, w = z • u) ∨ (∃ z : ℂ, w = z • v) := by
  obtain ⟨x, y, hxy⟩ := coordinates h w
  by_cases hx : x = 0
  · exact Or.inr ⟨y, by simpa [hx] using hxy.symm⟩
  by_cases hy : y = 0
  · exact Or.inl ⟨x, by simpa [hy] using hxy.symm⟩
  rw [← hxy, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, smul_add] at hw
  simp only [smul_smul] at hw
  obtain ⟨hx', hy'⟩ := h.eq_of_pair hw
  have hr : r = t := mul_left_cancel₀ hx (hx'.trans (mul_comm t x))
  have hs : s = t := mul_left_cancel₀ hy (hy'.trans (mul_comm t y))
  exact (hrs (hr.trans hs.symm)).elim

/-- A nonscalar element of a normal abelian subgroup determines the pair of lines.
Irreducibility supplies a second eigenline even without assuming the group finite. -/
theorem monomial (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ))
    (H : Subgroup Γ) [hH : H.Normal]
    (ha : ∃ a ∈ H, ¬ ∃ z : ℂ, a.val.val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hc : ∀ a ∈ H, ∀ b ∈ H, a.val.val * b.val.val = b.val.val * a.val.val)
    (hirr : ∀ w ≠ (0 : Fin 2 → ℂ), ∃ g : Γ, ∀ z : ℂ, g.val.val.mulVec w ≠ z • w) :
    ∃ u v : Fin 2 → ℂ, LinearIndependent ℂ ![u, v] ∧ ∀ g : Γ,
      ((∃ z : ℂ, g.val.val.mulVec u = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec u = z • v)) ∧
      ((∃ z : ℂ, g.val.val.mulVec v = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec v = z • v)) := by
  obtain ⟨a, ha, hns⟩ := ha
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue (Matrix.toLin' a.val.val)
  obtain ⟨u, hu⟩ := hr.exists_hasEigenvector
  have hu₀ : u ≠ 0 := hu.2
  have hur : a.val.val.mulVec u = r • u := hu.apply_eq_smul
  have common (b : Γ) (hb : b ∈ H) : ∃ z : ℂ, b.val.val.mulVec u = z • u := by
    have he : a.val.val.mulVec (b.val.val.mulVec u) = r • b.val.val.mulVec u := by
      rw [Matrix.mulVec_mulVec, hc a ha b hb, ← Matrix.mulVec_mulVec, hur, Matrix.mulVec_smul]
    by_contra hn
    apply hns
    refine ⟨r, scalar_of_pair ?_ hur he⟩
    exact (LinearIndependent.pair_iff' hu₀).mpr fun z hz => hn ⟨z, hz.symm⟩
  have orbit (g : Γ) :
      ∃ z : ℂ, a.val.val.mulVec (g.val.val.mulVec u) = z • g.val.val.mulVec u := by
    obtain ⟨z, hz⟩ := common _ (hH.conj_mem' a ha g)
    have he : a.val.val * g.val.val = g.val.val * (g⁻¹ * a * g).val.val := by
      change (a * g).val.val = (g * (g⁻¹ * a * g)).val.val
      rw [← mul_assoc, mul_inv_cancel_left]
    exact ⟨z, by
      rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]⟩
  obtain ⟨g₀, hg₀⟩ := hirr u hu₀
  let v := g₀.val.val.mulVec u
  have huv : LinearIndependent ℂ ![u, v] :=
    (LinearIndependent.pair_iff' hu₀).mpr fun z hz => hg₀ z hz.symm
  obtain ⟨s, hs⟩ := orbit g₀
  have hvs : a.val.val.mulVec v = s • v := hs
  have hrs : r ≠ s := fun h => hns ⟨s, scalar_of_pair huv (by rw [hur, h]) hvs⟩
  have pair (g : Γ) :
      (∃ z : ℂ, g.val.val.mulVec u = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec u = z • v) := by
    obtain ⟨_, hw⟩ := orbit g
    exact two_lines huv hur hvs hrs hw
  refine ⟨u, v, huv, fun g => ⟨pair g, ?_⟩⟩
  unfold v
  simp only [Matrix.mulVec_mulVec]
  exact pair (g * g₀)

end LinePair

/-!
# Two anticommuting axes

Conjugation by the second axis negates the first axis and its product
with any common centraliser element. Both traces vanish. The polarised
Cayley–Hamilton identity in dimension two then determines the centraliser.
-/

namespace TwoAxes

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private lemma trace_zero {P B : M} (hb : IsUnit B) (h : P * B = -(B * P)) :
    P.trace = 0 := by
  obtain ⟨u, rfl⟩ := hb
  have ht := Matrix.trace_units_conj' u P
  rw [mul_assoc, h, mul_neg, ← mul_assoc, Units.inv_mul, one_mul, Matrix.trace_neg] at ht
  have h2 : (2 : ℂ) * P.trace = 0 := by
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact ht
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma polar {A C : M} (h : A.trace = 0) (ht : (C * A).trace = 0) :
    A * C + C * A = C.trace • A := by
  rw [Matrix.trace_fin_two] at h
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at ht
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  have two (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · linear_combination ht - C 1 1 * h
  · linear_combination C 0 1 * h
  · linear_combination C 1 0 * h
  · linear_combination ht - C 0 0 * h

theorem central {A B C : M} (ha : IsUnit A) (hb : IsUnit B)
    (hab : A * B = -(B * A)) (hca : C * A = A * C) (hcb : C * B = B * C) :
    ∃ z : ℂ, C = z • (1 : M) := by
  have ht : (C * A).trace = 0 := by
    apply trace_zero hb
    rw [mul_assoc, hab, mul_neg, ← mul_assoc, hcb, mul_assoc]
  have hp := polar (trace_zero hb hab) ht
  rw [← hca, ← two_smul ℂ] at hp
  have hs : (2 : ℂ) • C = C.trace • (1 : M) := by
    apply ha.mul_right_cancel
    rw [Matrix.smul_mul, Matrix.smul_mul, one_mul, hp]
  refine ⟨(2 : ℂ)⁻¹ * C.trace, ?_⟩
  rw [mul_smul, ← hs, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

-- If C and X have the same sign against A, the quotient T commutes with A.
private lemma commute_factor {A C X T : M} (hx : IsUnit X) (ht : T * X = C)
    (hs : (C * A = A * C ∧ A * X = X * A) ∨
      (C * A = -(A * C) ∧ A * X = -(X * A))) :
    T * A = A * T := by
  apply hx.mul_right_cancel
  rw [mul_assoc, mul_assoc A T X, ht]
  rcases hs with ⟨hc, he⟩ | ⟨hc, he⟩
  · rw [he, ← mul_assoc, ht, hc]
  · rw [he, mul_neg, ← mul_assoc, ht, hc, neg_neg]

private lemma factor {A B C X : M} (ha : IsUnit A) (hb : IsUnit B)
    (hab : A * B = -(B * A)) (hx : IsUnit X)
    (hca : (C * A = A * C ∧ A * X = X * A) ∨
      (C * A = -(A * C) ∧ A * X = -(X * A)))
    (hcb : (C * B = B * C ∧ B * X = X * B) ∨
      (C * B = -(B * C) ∧ B * X = -(X * B))) :
    ∃ z : ℂ, C = z • X := by
  obtain ⟨u, rfl⟩ := hx
  let T := C * (↑u⁻¹ : M)
  have ht : T * (u : M) = C := by
    unfold T
    rw [mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨z, hz⟩ := central ha hb hab (commute_factor u.isUnit ht hca)
    (commute_factor u.isUnit ht hcb)
  refine ⟨z, ?_⟩
  calc
    C = T * (u : M) := ht.symm
    _ = z • (u : M) := by rw [hz, Matrix.smul_mul, one_mul]

theorem axes {A B C : M} (ha : IsUnit A) (hb : IsUnit B) (hab : A * B = -(B * A))
    (hca : C * A = A * C ∨ C * A = -(A * C))
    (hcb : C * B = B * C ∨ C * B = -(B * C)) :
    ∃ z : ℂ, C = z • (1 : M) ∨ C = z • A ∨ C = z • B ∨ C = z • (A * B) := by
  have hba : B * A = -(A * B) := by rw [hab, neg_neg]
  rcases hca with hc | hc <;> rcases hcb with hd | hd
  · obtain ⟨z, hz⟩ := central ha hb hab hc hd
    exact ⟨z, .inl hz⟩
  · obtain ⟨z, hz⟩ := factor ha hb hab ha (.inl ⟨hc, rfl⟩) (.inr ⟨hd, hba⟩)
    exact ⟨z, .inr (.inl hz)⟩
  · obtain ⟨z, hz⟩ := factor ha hb hab hb (.inr ⟨hc, hab⟩) (.inl ⟨hd, rfl⟩)
    exact ⟨z, .inr (.inr (.inl hz))⟩
  · have ha' : A * (A * B) = -(A * B * A) := by
      rw [mul_assoc A B A, hba, mul_neg, neg_neg]
    have hb' : B * (A * B) = -(A * B * B) := by
      rw [← mul_assoc B A B, hba, neg_mul]
    obtain ⟨z, hz⟩ := factor ha hb hab (ha.mul hb) (.inr ⟨hc, ha'⟩) (.inr ⟨hd, hb'⟩)
    exact ⟨z, .inr (.inr (.inr hz))⟩

end TwoAxes

namespace ProjectivePair

open TwoAxes
open scoped Classical

private lemma excludes_scalar {P Q : M} (hp : IsUnit P) (hq : IsUnit Q)
    (h : P * Q = -(Q * P)) : ¬ ∃ z : ℂ, P = z • (1 : M) := by
  rintro ⟨z, hz⟩
  have he : P * Q = Q * P := by rw [hz, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  rw [he] at h
  have hh : (2 : ℂ) • (Q * P) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (hq.mul hp).ne_zero ((smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp hh)

private lemma moved_axis {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)}
    {H : Subgroup Γ} [hH : H.Normal] {a b : Γ} (ha : a ∈ H) (hb : b ∈ H)
    (hab : a.val.val * b.val.val = -(b.val.val * a.val.val))
    (hc : ∀ x ∈ H, ∀ y ∈ H, x.val.val * y.val.val = y.val.val * x.val.val ∨
      x.val.val * y.val.val = -(y.val.val * x.val.val))
    (g : Γ) (X : M)
    (hX : X ∈ ({a.val.val, b.val.val, a.val.val * b.val.val} : Set M)) :
    ∃ Y ∈ ({a.val.val, b.val.val, a.val.val * b.val.val} : Set M),
      ∃ z : ℂ, g.val.val * X = z • (Y * g.val.val) := by
  let A : M := a.val.val
  let B : M := b.val.val
  have hA : IsUnit A := a.val.isUnit
  have hB : IsUnit B := b.val.isUnit
  have hba : B * A = -(A * B) := by
    change A * B = -(B * A) at hab
    rw [hab, neg_neg]
  obtain ⟨x,hx,rfl, hns⟩ : ∃ x : Γ, x ∈ H ∧ X = x.val.val ∧
      ¬ ∃ z : ℂ, x.val.val = z • (1 : M) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with h | h | h
    · exact ⟨a, ha, h, excludes_scalar hA hB hab⟩
    · exact ⟨b, hb, h, excludes_scalar hB hA hba⟩
    · have hm : A * B * A = -(A * (A * B)) := by rw [mul_assoc A B A, hba, mul_neg]
      exact ⟨a*b, H.mul_mem ha hb, h, excludes_scalar (hA.mul hB) hA hm⟩
  let c : Γ := g * x * g⁻¹
  have hcH : c ∈ H := hH.conj_mem _ hx _
  have he : g.val.val * x.val.val = c.val.val * g.val.val :=
    congrArg (fun t : Γ => t.val.val) (show g * x = c * g by simp [c])
  obtain ⟨z, hz⟩ := axes hA hB hab (hc c hcH a ha) (hc c hcH b hb)
  rw [he]
  rcases hz with h | h | h | h
  · exfalso
    apply hns
    refine ⟨z, g.val.isUnit.mul_right_inj.mp ?_⟩
    rw [he, h, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  · exact ⟨A, by simp [A], z, by rw [h, Matrix.smul_mul]⟩
  · exact ⟨B, by simp [B], z, by rw [h, Matrix.smul_mul]⟩
  · exact ⟨A*B, by simp [A,B], z, by rw [h, Matrix.smul_mul]⟩

end ProjectivePair

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro Γ hs hirr
  have hn : ∃ a : Γ, ¬ ∃ z : ℂ, a.val.val = z • (1 : TwoAxes.M) := by
    obtain ⟨a, ha⟩ := hirr 1 one_ne_zero
    refine ⟨a, ?_⟩
    rintro ⟨z, hz⟩
    apply ha z
    rw [hz, Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨H, hH, ha, hc⟩ := LastCommutator.exists_normal Γ hn
  by_cases h : ∀ a ∈ H, ∀ b ∈ H, a.val.val * b.val.val = b.val.val * a.val.val
  · exact Or.inl (LinePair.monomial Γ H ha h hirr)
  · push Not at h
    obtain ⟨a,ha',b,hb,hne⟩ := h
    have he := (hc a ha' b hb).resolve_left hne
    exact Or.inr ⟨a.val.val, b.val.val, a.val.isUnit, b.val.isUnit, he,
      ProjectivePair.moved_axis ha' hb he hc⟩
