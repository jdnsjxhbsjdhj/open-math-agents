import OMAStatements.S_mo_91563
import Mathlib

namespace Aux91563

open CategoryTheory Simplicial SSet MonoidalCategory Limits MorphismProperty
open OMA.S_mo_91563
universe u

/-- fill an inner horn relative to an inner fibration, simplexwise -/
theorem relFill {E Y : SSet.{u}} (p : E ⟶ Y) (hp : innerFibrations p) {n : ℕ} (i : Fin (n + 3)) (h0 : 0 < i) (h1 : i < Fin.last (n + 2))
    (f : ∀ j : Fin (n + 3), j ≠ i → E _⦋n + 1⦌)
    (hf : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      E.δ (k.pred (Fin.ne_zero_of_lt hjk)) (f j hj) = E.δ (j.castPred (Fin.ne_last_of_lt hjk)) (f k hk))
    (y : Y _⦋n + 2⦌) (hy : ∀ j hj, Y.δ j y = p.app _ (f j hj)) :
    ∃ e : E _⦋n + 2⦌, (∀ j hj, E.δ j e = f j hj) ∧ p.app _ e = y := by
  have hc : horn.IsCompatible (i := i) (fun j hj => yonedaEquiv.symm (f j hj)) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hf j k hj hk hjk]
  have sq : CommSq hc.desc Λ[n + 2, i].ι p (yonedaEquiv.symm y) := by
    constructor
    apply horn.hom_ext'
    intro j hj
    rw [horn.IsCompatible.ι_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hy j hj, yonedaEquiv_symm_comp]
  have := hp _ (horn_ι_mem_innerHornInclusions h0 h1)
  have hl := (HasLiftingProperty.sq_hasLift (i := Λ[n + 2, i].ι) (p := p) sq)
  refine ⟨yonedaEquiv sq.lift, fun j hj => ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι i j hj, Category.assoc, sq.fac_left, horn.IsCompatible.ι_desc, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

theorem fill21 {E Y : SSet.{u}} (p : E ⟶ Y) (hp : innerFibrations p) (f0 f2 : E _⦋1⦌) (h : E.δ 1 f0 = E.δ 0 f2)
    (y : Y _⦋2⦌) (h0 : Y.δ 0 y = p.app _ f0) (h2 : Y.δ 2 y = p.app _ f2) :
    ∃ e : E _⦋2⦌, E.δ 0 e = f0 ∧ E.δ 2 e = f2 ∧ p.app _ e = y := by
  obtain ⟨e, he, hpe⟩ := relFill p hp (n := 0) 1 (by decide) (by decide) (fun j hj => if j = 0 then f0 else f2)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> first | (exact absurd rfl hj) | (exact absurd rfl hk) | (exact absurd hjk (by decide)) | (exact h)) y
    (by
      intro j hj
      fin_cases j <;> first | (exact absurd rfl hj) | (exact h0) | (exact h2))
  exact ⟨e, he 0 (by decide), he 2 (by decide), hpe⟩

theorem fill32 {E Y : SSet.{u}} (p : E ⟶ Y) (hp : innerFibrations p) (f0 f1 f3 : E _⦋2⦌)
    (h01 : E.δ 0 f0 = E.δ 0 f1) (h03 : E.δ 2 f0 = E.δ 0 f3) (h13 : E.δ 2 f1 = E.δ 1 f3)
    (y : Y _⦋3⦌) (h0 : Y.δ 0 y = p.app _ f0) (h1 : Y.δ 1 y = p.app _ f1) (h3 : Y.δ 3 y = p.app _ f3) :
    ∃ e : E _⦋3⦌, E.δ 0 e = f0 ∧ E.δ 1 e = f1 ∧ E.δ 3 e = f3 ∧ p.app _ e = y := by
  obtain ⟨e, he, hpe⟩ := relFill p hp (n := 1) 2 (by decide) (by decide) (fun j hj => if j = 0 then f0 else if j = 1 then f1 else f3)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> first | (exact absurd rfl hj) | (exact absurd rfl hk) | (exact absurd hjk (by decide)) | (exact h01) | (exact h03) | (exact h13)) y
    (by
      intro j hj
      fin_cases j <;> first | (exact absurd rfl hj) | (exact h0) | (exact h1) | (exact h3))
  exact ⟨e, he 0 (by decide), he 1 (by decide), he 3 (by decide), hpe⟩

theorem fill42 {E Y : SSet.{u}} (p : E ⟶ Y) (hp : innerFibrations p) (f0 f1 f3 f4 : E _⦋3⦌)
    (h01 : E.δ 0 f0 = E.δ 0 f1) (h03 : E.δ 2 f0 = E.δ 0 f3) (h04 : E.δ 3 f0 = E.δ 0 f4)
    (h13 : E.δ 2 f1 = E.δ 1 f3) (h14 : E.δ 3 f1 = E.δ 1 f4) (h34 : E.δ 3 f3 = E.δ 3 f4)
    (y : Y _⦋4⦌) (h0 : Y.δ 0 y = p.app _ f0) (h1 : Y.δ 1 y = p.app _ f1) (h3 : Y.δ 3 y = p.app _ f3) (h4 : Y.δ 4 y = p.app _ f4) :
    ∃ e : E _⦋4⦌, E.δ 0 e = f0 ∧ E.δ 1 e = f1 ∧ E.δ 3 e = f3 ∧ E.δ 4 e = f4 ∧ p.app _ e = y := by
  obtain ⟨e, he, hpe⟩ := relFill p hp (n := 2) 2 (by decide) (by decide)
    (fun j hj => if j = 0 then f0 else if j = 1 then f1 else if j = 3 then f3 else f4)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> first | (exact absurd rfl hj) | (exact absurd rfl hk) | (exact absurd hjk (by decide)) | (exact h01) | (exact h03) | (exact h04) | (exact h13) | (exact h14) | (exact h34)) y
    (by
      intro j hj
      fin_cases j <;> first | (exact absurd rfl hj) | (exact h0) | (exact h1) | (exact h3) | (exact h4))
  exact ⟨e, he 0 (by decide), he 1 (by decide), he 3 (by decide), he 4 (by decide), hpe⟩

theorem fill41 {E Y : SSet.{u}} (p : E ⟶ Y) (hp : innerFibrations p) (f0 f2 f3 f4 : E _⦋3⦌)
    (h02 : E.δ 1 f0 = E.δ 0 f2) (h03 : E.δ 2 f0 = E.δ 0 f3) (h04 : E.δ 3 f0 = E.δ 0 f4)
    (h23 : E.δ 2 f2 = E.δ 2 f3) (h24 : E.δ 3 f2 = E.δ 2 f4) (h34 : E.δ 3 f3 = E.δ 3 f4)
    (y : Y _⦋4⦌) (h0 : Y.δ 0 y = p.app _ f0) (h2 : Y.δ 2 y = p.app _ f2) (h3 : Y.δ 3 y = p.app _ f3) (h4 : Y.δ 4 y = p.app _ f4) :
    ∃ e : E _⦋4⦌, E.δ 0 e = f0 ∧ E.δ 2 e = f2 ∧ E.δ 3 e = f3 ∧ E.δ 4 e = f4 ∧ p.app _ e = y := by
  obtain ⟨e, he, hpe⟩ := relFill p hp (n := 2) 1 (by decide) (by decide)
    (fun j hj => if j = 0 then f0 else if j = 2 then f2 else if j = 3 then f3 else f4)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> first | (exact absurd rfl hj) | (exact absurd rfl hk) | (exact absurd hjk (by decide)) | (exact h02) | (exact h03) | (exact h04) | (exact h23) | (exact h24) | (exact h34)) y
    (by
      intro j hj
      fin_cases j <;> first | (exact absurd rfl hj) | (exact h0) | (exact h2) | (exact h3) | (exact h4))
  exact ⟨e, he 0 (by decide), he 2 (by decide), he 3 (by decide), he 4 (by decide), hpe⟩

theorem ptSub (n : SimplexCategoryᵒᵖ) (a b : (⊤_ SSet.{u}).obj n) : a = b := by
  have : IsTerminal ((⊤_ SSet.{u}).obj n) := (terminalIsTerminal (C := SSet.{u})).isTerminalObj ((CategoryTheory.evaluation _ _).obj n) _
  exact ((Types.isTerminalEquivUnique _) this).instSubsingleton.elim a b

/-- in a quasicategory, a 2-simplex with d1 and d2 constant is a face of a good 3-simplex -/
theorem core (Y : SSet.{u}) [Quasicategory Y] (y : Y _⦋0⦌) (E : Y _⦋2⦌) (E1 : Y.δ 1 E = Y.σ 0 y) (E2 : Y.δ 2 E = Y.σ 0 y) :
    ∃ (R : Y _⦋2⦌) (r : Y _⦋3⦌), Y.δ 0 R = Y.σ 0 y ∧ Y.δ 2 R = Y.σ 0 y ∧ Y.δ 0 r = R ∧ Y.δ 1 r = Y.σ 0 (Y.σ 0 y) ∧ Y.δ 2 r = E ∧
      Y.δ 3 r = Y.σ 0 (Y.σ 0 y) := by
  have hp : innerFibrations (terminal.from Y) := mem_innerFibrations _
  have S0 : ∀ {n} (x : Y _⦋n⦌), Y.δ 0 (Y.σ 0 x) = x := fun x => Y.δ_comp_σ_self_apply 0 x
  have S1 : ∀ {n} (x : Y _⦋n⦌), Y.δ 1 (Y.σ 0 x) = x := fun x => Y.δ_comp_σ_succ_apply 0 x
  have S2 : ∀ (x : Y _⦋1⦌), Y.δ 2 (Y.σ 0 x) = Y.σ 0 (Y.δ 1 x) := fun x => Y.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x
  have S2' : ∀ (x : Y _⦋2⦌), Y.δ 2 (Y.σ 0 x) = Y.σ 0 (Y.δ 1 x) := fun x => Y.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x
  have S3' : ∀ (x : Y _⦋2⦌), Y.δ 3 (Y.σ 0 x) = Y.σ 0 (Y.δ 2 x) := fun x => Y.δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) x
  have T : ∀ (x : Y _⦋3⦌), Y.δ 0 (Y.δ 2 x) = Y.δ 1 (Y.δ 0 x) ∧ Y.δ 1 (Y.δ 2 x) = Y.δ 1 (Y.δ 1 x) ∧ Y.δ 2 (Y.δ 2 x) = Y.δ 2 (Y.δ 3 x) := fun x =>
    ⟨Y.δ_comp_δ_apply (i := 0) (j := 1) (by decide) x, Y.δ_comp_δ_apply (i := 1) (j := 1) (by decide) x,
      (Y.δ_comp_δ_apply (i := 2) (j := 2) (by decide) x).symm⟩
  have T1 : ∀ (x : Y _⦋4⦌), Y.δ 0 (Y.δ 1 x) = Y.δ 0 (Y.δ 0 x) ∧ Y.δ 1 (Y.δ 1 x) = Y.δ 1 (Y.δ 2 x) ∧ Y.δ 2 (Y.δ 1 x) = Y.δ 1 (Y.δ 3 x) ∧
      Y.δ 3 (Y.δ 1 x) = Y.δ 1 (Y.δ 4 x) := fun x =>
    ⟨Y.δ_comp_δ_apply (i := 0) (j := 0) (by decide) x, (Y.δ_comp_δ_apply (i := 1) (j := 1) (by decide) x).symm,
      (Y.δ_comp_δ_apply (i := 1) (j := 2) (by decide) x).symm, (Y.δ_comp_δ_apply (i := 1) (j := 3) (by decide) x).symm⟩
  have T2 : ∀ (x : Y _⦋4⦌), Y.δ 0 (Y.δ 2 x) = Y.δ 1 (Y.δ 0 x) ∧ Y.δ 1 (Y.δ 2 x) = Y.δ 1 (Y.δ 1 x) ∧ Y.δ 2 (Y.δ 2 x) = Y.δ 2 (Y.δ 3 x) ∧
      Y.δ 3 (Y.δ 2 x) = Y.δ 2 (Y.δ 4 x) := fun x =>
    ⟨Y.δ_comp_δ_apply (i := 0) (j := 1) (by decide) x, Y.δ_comp_δ_apply (i := 1) (j := 1) (by decide) x,
      (Y.δ_comp_δ_apply (i := 2) (j := 2) (by decide) x).symm, (Y.δ_comp_δ_apply (i := 2) (j := 3) (by decide) x).symm⟩
  have pt3 : Nonempty ((⊤_ SSet.{u}) _⦋3⦌) := ⟨(terminal.from Y).app _ (Y.σ 0 E)⟩
  have pt4 : Nonempty ((⊤_ SSet.{u}) _⦋4⦌) := ⟨(terminal.from Y).app _ (Y.σ 0 (Y.σ 0 E))⟩
  obtain ⟨t3⟩ := pt3
  obtain ⟨t4⟩ := pt4
  set c1 := Y.σ 0 y with hc1
  set c2 := Y.σ 0 c1 with hc2
  set c3 := Y.σ 0 c2 with hc3
  set e := Y.δ 0 E with he
  have ee : Y.δ 1 e = y := by
    have : Y.δ 1 (Y.δ 0 E) = Y.δ 0 (Y.δ 2 E) := (Y.δ_comp_δ_apply (i := 0) (j := 1) (by decide) E).symm
    rw [he, this, E2, S0]
  -- rho
  obtain ⟨ρ, ρ0, ρ1, ρ3, -⟩ := fill32 (terminal.from Y) hp E (Y.σ 0 e) c2 (by rw [S0]) (by rw [E2, hc2, S0]) (by rw [S2, ee, hc2, S1]) t3
    (ptSub _ _ _) (ptSub _ _ _) (ptSub _ _ _)
  obtain ⟨R0, R1, R2⟩ := T ρ
  set R := Y.δ 2 ρ with hR
  rw [ρ0, E1] at R0
  rw [ρ1, S1] at R1
  rw [ρ3, hc2, S2, hc1, S1] at R2
  obtain ⟨ρ', a0, a1, a3, -⟩ := fill32 (terminal.from Y) hp R c2 c2 (by rw [R0, hc2, S0]) (by rw [R2, hc2, S0])
    (by rw [hc2, S2, S1, hc1, S1]) t3
    (ptSub _ _ _) (ptSub _ _ _) (ptSub _ _ _)
  obtain ⟨b0, b1, b2⟩ := T ρ'
  set R' := Y.δ 2 ρ' with hR'
  rw [a0, R1] at b0
  rw [a1, hc2, S1] at b1
  rw [a3, hc2, S2, hc1, S1] at b2
  have c22 : Y.δ 2 c2 = c1 := by rw [hc2, S2, hc1, S1]
  have c21 : Y.δ 1 c2 = c1 := by rw [hc2, S1]
  have c30 : Y.δ 0 c3 = c2 := by rw [hc3, S0]
  have c31 : Y.δ 1 c3 = c2 := by rw [hc3, S1]
  have c32 : Y.δ 2 c3 = c2 := by rw [hc3, S2', c21]
  have c33 : Y.δ 3 c3 = c2 := by rw [hc3, S3', c22]
  obtain ⟨ω, w0, w1, w3, w4, -⟩ := fill42 (terminal.from Y) hp ρ (Y.σ 0 E) ρ' c3 (by rw [ρ0, S0]) (by rw [a0])
    (by rw [ρ3, c30]) (by rw [S2', E1, a1]) (by rw [S3', E2, c31]) (by rw [a3, c33]) t4
    (ptSub _ _ _) (ptSub _ _ _) (ptSub _ _ _) (ptSub _ _ _)
  obtain ⟨H0, H1, H2, H3⟩ := T2 ω
  set H := Y.δ 2 ω with hH
  rw [w0, ρ1] at H0
  rw [w1, S1] at H1
  rw [w3] at H2
  rw [w4, c32] at H3
  obtain ⟨ω', v0, v2, v3, v4, -⟩ := fill41 (terminal.from Y) hp (Y.σ 0 R) ρ' H c3 (by rw [S1, a0]) (by rw [S2', R1, H0])
    (by rw [S3', R2, c30]) (by rw [H2]) (by rw [a3, c32]) (by rw [H3, c33]) t4
    (ptSub _ _ _) (ptSub _ _ _) (ptSub _ _ _) (ptSub _ _ _)
  obtain ⟨r0, r1, r2, r3⟩ := T1 ω'
  rw [v0, S0] at r0
  rw [v2, a1] at r1
  rw [v3, H1] at r2
  rw [v4, c31] at r3
  exact ⟨R, _, R0, R2, r0, r1, r2, r3⟩

/-- a 2-simplex with constant d1 and d2 lifts along inner fibrations over quasicategories -/
theorem coreLift {X Y : SSet.{u}} [Quasicategory Y] (p : X ⟶ Y) (hp : innerFibrations p) (x : X _⦋0⦌) (E : Y _⦋2⦌)
    (E1 : Y.δ 1 E = Y.σ 0 (p.app _ x)) (E2 : Y.δ 2 E = Y.σ 0 (p.app _ x)) :
    ∃ E' : X _⦋2⦌, X.δ 1 E' = X.σ 0 x ∧ X.δ 2 E' = X.σ 0 x ∧ p.app _ E' = E := by
  obtain ⟨R, r, hR0, hR2, r0, r1, r2, r3⟩ := core Y _ E E1 E2
  have S0 : ∀ {n} (x : X _⦋n⦌), X.δ 0 (X.σ 0 x) = x := fun x => X.δ_comp_σ_self_apply 0 x
  have S1 : ∀ {n} (x : X _⦋n⦌), X.δ 1 (X.σ 0 x) = x := fun x => X.δ_comp_σ_succ_apply 0 x
  have S2 : ∀ (x : X _⦋1⦌), X.δ 2 (X.σ 0 x) = X.σ 0 (X.δ 1 x) := fun x => X.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x
  have N : ∀ {n} (z : X _⦋n⦌), p.app _ (X.σ 0 z) = Y.σ 0 (p.app _ z) := fun z => σ_naturality_apply p 0 z
  obtain ⟨R', q0, q2, q⟩ := fill21 p hp (X.σ 0 x) (X.σ 0 x) (by rw [S0, S1]) R (by rw [hR0, N]) (by rw [hR2, N])
  obtain ⟨r', s0, s1, s3, s⟩ := fill32 p hp R' (X.σ 0 (X.σ 0 x)) (X.σ 0 (X.σ 0 x)) (by rw [q0, S0]) (by rw [q2, S0]) (by rw [S2, S1, S1]) r
    (by rw [r0, q]) (by rw [r1, N, N]) (by rw [r3, N, N])
  refine ⟨X.δ 2 r', ?_, ?_, ?_⟩
  · rw [show X.δ 1 (X.δ 2 r') = X.δ 1 (X.δ 1 r') from X.δ_comp_δ_apply (i := 1) (j := 1) (by decide) r', s1, S1]
  · rw [show X.δ 2 (X.δ 2 r') = X.δ 2 (X.δ 3 r') from (X.δ_comp_δ_apply (i := 2) (j := 2) (by decide) r').symm, s3, S2, S1]
  · rw [← r2, ← s]; exact δ_naturality_apply p 2 r'


open Opposite in
/-- the inclusion of the horn is collapsed to a point -/
noncomputable def B : SSet.{u} := pushout (Λ[2, 0].ι : (Λ[2, 0] : SSet.{u}) ⟶ Δ[2]) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Λ[2, 0] : SSet.{u}) ⟶ Δ[0])

noncomputable def q : (Δ[2] : SSet.{u}) ⟶ B.{u} := pushout.inl _ _
noncomputable def b0 : (Δ[0] : SSet.{u}) ⟶ B.{u} := pushout.inr _ _

theorem po : IsPushout (Λ[2, 0].ι : (Λ[2, 0] : SSet.{u}) ⟶ Δ[2]) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Λ[2, 0] : SSet.{u}) ⟶ Δ[0])
    q b0 := IsPushout.of_hasPushout _ _

theorem poN (n : SimplexCategoryᵒᵖ) : IsPushout ((Λ[2, 0].ι : (Λ[2, 0] : SSet.{u}) ⟶ Δ[2]).app n)
    ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Λ[2, 0] : SSet.{u}) ⟶ Δ[0]).app n) (q.app n) (b0.app n) :=
  po.{u}.map ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n)

theorem d0sub (n : SimplexCategoryᵒᵖ) (a b : (Δ[0] : SSet.{u}).obj n) : a = b := by
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n =>
  apply SSet.stdSimplex.ext
  intro i
  exact Subsingleton.elim (α := Fin 1) _ _

/-- a simplex of B is constant if it comes from the point -/
def K {n : SimplexCategoryᵒᵖ} (b : B.{u}.obj n) : Prop := ∃ t, b0.app n t = b

theorem K_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) {b : B.{u}.obj n} (h : K b) : K (B.map f b) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨(Δ[0] : SSet.{u}).map f t, NatTrans.naturality_apply b0 f t⟩

theorem K_q {n : SimplexCategoryᵒᵖ} (x : (Δ[2] : SSet.{u}).obj n) : K (q.app n x) ↔ x ∈ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).obj n := by
  constructor
  · rintro ⟨t, ht⟩
    have := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (poN n).isColimit (fun a b h => Subtype.ext h) x t).1 ht.symm
    obtain ⟨s, hs, -⟩ := this
    rw [← hs]; exact s.2
  · intro hx
    refine ⟨_, (ConcreteCategory.congr_hom (poN n).w ⟨x, hx⟩).symm⟩

theorem B_cases {n : SimplexCategoryᵒᵖ} (b : B.{u}.obj n) : (∃ x, q.app n x = b) ∨ K b :=
  Types.eq_or_eq_of_isPushout (poN n) b

theorem horn_iff {m : ℕ} (x : (Δ[2] : SSet.{u}) _⦋m⦌) : x ∈ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).obj (Opposite.op ⦋m⦌) ↔
    ¬ ((∃ a, x a = 1) ∧ ∃ b, x b = 2) := by
  rw [mem_horn_iff, not_iff_not, Set.eq_univ_iff_forall]
  constructor
  · intro h
    constructor
    · rcases h 1 with ⟨a, ha⟩ | h
      · exact ⟨a, ha⟩
      · exact absurd h (by decide)
    · rcases h 2 with ⟨a, ha⟩ | h
      · exact ⟨a, ha⟩
      · exact absurd h (by decide)
  · rintro ⟨⟨a, ha⟩, b, hb⟩ j
    fin_cases j
    · right; rfl
    · left; exact ⟨a, ha⟩
    · left; exact ⟨b, hb⟩

/-- a simplex with constant spine is constant -/
theorem K_spine {m : ℕ} (b : B.{u} _⦋m⦌) (h : ∀ k : Fin m, K (B.map (SimplexCategory.mkOfSucc k).op b)) : K b := by
  rcases B_cases b with ⟨x, rfl⟩ | hb
  · rw [K_q, horn_iff]
    rintro ⟨⟨a, ha⟩, c, hc⟩
    have key : ∀ k : Fin m, x k.castSucc ≤ 1 → x k.succ ≤ 1 := by
      intro k hk
      have hh := h k
      rw [← NatTrans.naturality_apply, K_q, horn_iff] at hh
      by_contra h2
      have h2' : x k.succ = 2 := by
        have := x k.succ
        revert h2; generalize x k.succ = z; revert z; decide
      by_cases h1 : x k.castSucc = 1
      · exact hh ⟨⟨0, h1⟩, 1, h2'⟩
      · have h0 : x k.castSucc = 0 := by
          revert h1 hk; generalize x k.castSucc = z; revert z; decide
        have : x a ≤ x k.castSucc ∨ x k.succ ≤ x a := by
          rcases le_or_gt a k.castSucc with g | g
          · exact Or.inl (stdSimplex.monotone_apply x g)
          · exact Or.inr (stdSimplex.monotone_apply x (Fin.castSucc_lt_iff_succ_le.1 g))
        rw [ha, h0, h2'] at this
        revert this; decide
    have all : ∀ k : Fin (m + 1), a ≤ k → x k ≤ 1 := by
      intro k
      induction k using Fin.induction with
      | zero => intro hk; rw [← Fin.le_zero_iff.1 hk, ha]
      | succ k ih =>
        intro hk
        rcases hk.eq_or_lt with g | g
        · rw [← g, ha]
        · exact key k (ih (Fin.le_castSucc_iff.2 g))
    rcases le_or_gt a c with g | g
    · have := all c g; rw [hc] at this; revert this; decide
    · have : x c ≤ x a := stdSimplex.monotone_apply x g.le
      rw [hc, ha] at this; revert this; decide
  · exact hb

/-- in a 2-simplex with constant d1 the edge d2 is constant -/
theorem K_tri (b : B.{u} _⦋2⦌) (h : K (B.δ 1 b)) : K (B.δ 2 b) := by
  rcases B_cases b with ⟨x, rfl⟩ | hb
  · rw [← δ_naturality_apply] at h ⊢
    rw [K_q, horn_iff] at h ⊢
    rintro ⟨⟨a, ha⟩, c, hc⟩
    apply h
    rw [stdSimplex.δ_apply] at ha hc
    have m01 : x 0 ≤ x 1 := stdSimplex.monotone_apply x (by decide)
    have m12 : x 1 ≤ x 2 := stdSimplex.monotone_apply x (by decide)
    have : x 0 = 1 ∧ x 1 = 2 := by
      fin_cases a <;> fin_cases c <;> simp [Fin.succAbove] at ha hc <;> revert m01 <;> simp_all
    obtain ⟨g0, g1⟩ := this
    have g2 : x 2 = 2 := by
      rw [g1] at m12; revert m12; generalize x 2 = z; revert z; decide
    exact ⟨⟨0, g0⟩, 1, g2⟩
  · exact K_map _ hb

theorem K_zero (b : B.{u} _⦋0⦌) : K b := K_spine b fun k => k.elim0

theorem K_sigma (b : B.{u} _⦋0⦌) : K (B.σ 0 b) := K_map _ (K_zero b)

/-- the edges of J x X go to constant edges -/
theorem K_J (g : coherentIso.{u} ⟶ B.{u}) (e : coherentIso.{u} _⦋1⦌) : K (g.app _ e) := by
  let v := Codiscrete.equivFun e
  let t : coherentIso.{u} _⦋2⦌ := Codiscrete.equivFun.symm ![v 0, v 1, v 0]
  have h2 : coherentIso.δ 2 t = e := by
    apply Codiscrete.equivFun.injective
    funext k; fin_cases k <;> rfl
  have h1 : coherentIso.δ 1 t = coherentIso.σ 0 (Codiscrete.equivFun.symm ![v 0]) := by
    apply Codiscrete.equivFun.injective
    funext k; fin_cases k <;> rfl
  rw [← h2, δ_naturality_apply]
  apply K_tri
  rw [← δ_naturality_apply, h1, σ_naturality_apply]
  exact K_sigma _

theorem K_XJ (X : SSet.{u}) (g : X ⊗ coherentIso.{u} ⟶ B.{u}) (ε : coherentIso.{u} _⦋0⦌)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n), K (g.app n (x, coherentIso.{u}.map (n.unop.const _ 0).op ε))) (n : SimplexCategoryᵒᵖ)
    (z : (X ⊗ coherentIso.{u}).obj n) : K (g.app n z) := by
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n =>
  apply K_spine
  intro k
  rw [← NatTrans.naturality_apply]
  generalize (X ⊗ coherentIso.{u}).map (SimplexCategory.mkOfSucc k).op z = w
  obtain ⟨x, e⟩ := w
  let v := Codiscrete.equivFun e
  let c := Codiscrete.equivFun ε 0
  have hdeg : ∀ (y : X _⦋0⦌) (e' : coherentIso.{u} _⦋1⦌), K (g.app _ (X.σ 0 y, e')) := by
    intro y e'
    have h1 := K_J (CartesianMonoidalCategory.lift (SSet.const y) (𝟙 _) ≫ g) e'
    have h2 : (CartesianMonoidalCategory.lift (SSet.const y) (𝟙 coherentIso.{u})).app _ e' = (X.σ 0 y, e') := by
      apply Prod.ext
      · change X.map _ y = X.map _ y
        congr 3
        refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ ?_)
        ext a
        exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      · rfl
    rw [← h2]; exact h1
  let j : coherentIso.{u} _⦋3⦌ := Codiscrete.equivFun.symm ![v 0, c, c, v 1]
  let w' : (X ⊗ coherentIso.{u}) _⦋3⦌ := (X.σ 2 (X.σ 0 x), j)
  have hw : (X ⊗ coherentIso.{u}).δ 1 ((X ⊗ coherentIso.{u}).δ 1 w') = (x, e) := by
    apply Prod.ext
    · change X.δ 1 (X.δ 1 (X.σ 2 (X.σ 0 x))) = x
      rw [show X.δ 1 (X.σ 2 (X.σ 0 x)) = X.σ 1 (X.δ 1 (X.σ 0 x)) from X.δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _]
      rw [show X.δ 1 (X.σ 0 x) = x from X.δ_comp_σ_succ_apply 0 x]
      exact X.δ_comp_σ_self_apply 1 x
    · apply Codiscrete.equivFun.injective
      funext k; fin_cases k <;> rfl
  rw [← hw, δ_naturality_apply, δ_naturality_apply]
  refine K_map _ (K_map _ (K_spine _ ?_))
  intro k
  rw [← NatTrans.naturality_apply]
  have hX : ∀ (f : ⦋1⦌ ⟶ ⦋3⦌), X.map f.op (X.σ 2 (X.σ 0 x)) = X.map (f ≫ SimplexCategory.σ 2 ≫ SimplexCategory.σ 0).op x := by
    intro f
    simp only [SimplicialObject.σ, op_comp, Functor.map_comp]
    rfl
  have e0 : (X ⊗ coherentIso.{u}).map (SimplexCategory.mkOfSucc 0).op w' =
      (X.σ 0 (X.δ 1 x), coherentIso.{u}.map (SimplexCategory.mkOfSucc 0).op j) := by
    apply Prod.ext
    · refine (hX _).trans ?_
      change _ = X.map _ (X.map _ x)
      rw [← FunctorToTypes.map_comp_apply, ← op_comp]
      congr 3
      decide
    · rfl
  have e1 : (X ⊗ coherentIso.{u}).map (SimplexCategory.mkOfSucc 1).op w' =
      (x, coherentIso.{u}.map ((⦋1⦌ : SimplexCategory).const _ 0).op ε) := by
    apply Prod.ext
    · refine (hX _).trans ?_
      conv_rhs => rw [← FunctorToTypes.map_id_apply X x]
      congr 3
      rw [← op_id]
      congr 1
      decide
    · apply Codiscrete.equivFun.injective
      funext k; fin_cases k <;> rfl
  have e2 : (X ⊗ coherentIso.{u}).map (SimplexCategory.mkOfSucc 2).op w' =
      (X.σ 0 (X.δ 0 x), coherentIso.{u}.map (SimplexCategory.mkOfSucc 2).op j) := by
    apply Prod.ext
    · refine (hX _).trans ?_
      change _ = X.map _ (X.map _ x)
      rw [← FunctorToTypes.map_comp_apply, ← op_comp]
      congr 3
      decide
    · rfl
  have k0 := hdeg (X.δ 1 x) (coherentIso.{u}.map (SimplexCategory.mkOfSucc 0).op j)
  have k1 := h _ x
  have k2 := hdeg (X.δ 0 x) (coherentIso.{u}.map (SimplexCategory.mkOfSucc 2).op j)
  rw [← e0] at k0
  rw [← e2] at k2
  fin_cases k
  · exact k0
  · exact e1 ▸ k1
  · exact k2

theorem K_unique {A : SSet.{u}} (g : A ⟶ B.{u}) (h : ∀ n x, K (g.app n x)) (a : A ⟶ Δ[0]) : a ≫ b0 = g := by
  ext n x
  obtain ⟨t, ht⟩ := h n x
  change b0.app n (a.app n x) = g.app n x
  rw [← ht, d0sub n (a.app n x) t]

/-- the inclusion of the point has the right lifting property against all proposed generators -/
theorem b0_rlp : proposedGenerators.{u}.rlp b0.{u} := by
  intro A C i hi
  constructor
  intro t g sq
  have hw : ∀ n x, K (g.app n (i.app n x)) := by
    intro n x
    refine ⟨t.app n x, ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) x
  have main : ∀ n x, K (g.app n x) := by
    rcases hi with hi | hi
    · obtain @⟨n, i, h0, hn⟩ := hi
      have hid : K (g.app _ (yonedaEquiv (𝟙 (Δ[n + 2] : SSet.{u})))) := by
        apply K_spine
        intro k
        rw [← NatTrans.naturality_apply]
        have := hw _ (horn.primitiveEdge h0 hn k)
        convert this using 2
        apply SSet.stdSimplex.ext
        intro a; fin_cases a <;> rfl
      intro m x
      have : x = (Δ[n + 2] : SSet.{u}).map (stdSimplex.objEquiv x).op (yonedaEquiv (𝟙 (Δ[n + 2] : SSet.{u}))) := by
        apply SSet.stdSimplex.ext
        intro a
        rfl
      rw [this, NatTrans.naturality_apply]
      exact K_map _ hid
    · obtain ⟨X, ε⟩ := hi
      apply K_XJ X g ε
      intro n x
      exact hw n (x, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : X ⟶ Δ[0]).app n x)
  refine ⟨⟨⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩⟩⟩
  · ext n x
  · exact K_unique g main _

theorem b0_not_iso : ¬ IsIso b0.{u} := by
  intro h
  have : K (q.{u}.app _ (stdSimplex.edge 2 1 2 (by decide))) := by
    refine ⟨(inv b0.{u}).app _ (q.{u}.app _ (stdSimplex.edge 2 1 2 (by decide))), ?_⟩
    change ((inv b0.{u}) ≫ b0.{u}).app _ _ = _
    rw [IsIso.inv_hom_id]; rfl
  rw [K_q, horn_iff] at this
  exact this ⟨⟨0, rfl⟩, 1, rfl⟩

/-- the inclusion of the point lifts against inner fibrations over quasicategories -/
theorem b0_llp {X Y : SSet.{u}} [Quasicategory Y] (p : X ⟶ Y) (hp : innerFibrations p) : HasLiftingProperty b0.{u} p := by
  constructor
  intro t g sq
  let x : X _⦋0⦌ := yonedaEquiv t
  let E : Y _⦋2⦌ := yonedaEquiv (q ≫ g)
  have tc : t = SSet.const x := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_const]
  have face : ∀ j : Fin 3, j ≠ 0 → stdSimplex.δ j ≫ q.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ b0 := by
    intro j hj
    have hj' : j ≠ 0 := hj
    rw [← horn.ι_ι 0 j hj', Category.assoc, po.w, ← Category.assoc]
    rfl
  have faceE : ∀ j : Fin 3, j ≠ 0 → Y.δ j E = Y.σ 0 (p.app _ x) := by
    intro j hj
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, face j hj, Category.assoc, ← sq.w, tc]
    change (SSet.const x ≫ p).app _ _ = _
    rw [const_comp]
    change Y.map _ _ = Y.map _ _
    congr 3
    refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ ?_)
    ext a
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  obtain ⟨E', h1, h2, h3⟩ := coreLift p hp x E (faceE 1 (by decide)) (faceE 2 (by decide))
  have w : (Λ[2, 0].ι : (Λ[2, 0] : SSet.{u}) ⟶ Δ[2]) ≫ yonedaEquiv.symm E' = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ t := by
    apply horn.hom_ext'
    intro j hj
    rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    have : X.δ j E' = X.σ 0 x := by
      fin_cases j
      · exact absurd rfl hj
      · exact h1
      · exact h2
    rw [this, tc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change X.map _ _ = X.map _ _
    congr 3
    refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ ?_)
    ext a
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨⟨⟨po.desc (yonedaEquiv.symm E') t w, po.inr_desc _ _ _, ?_⟩⟩⟩
  apply po.hom_ext
  · rw [po.inl_desc_assoc, yonedaEquiv_symm_comp, h3]
    exact Equiv.symm_apply_apply _ _
  · rw [po.inr_desc_assoc, sq.w]

theorem b0_mono : Mono b0.{u} := by
  have : ∀ n, Mono (b0.{u}.app n) := fun n => by
    rw [mono_iff_injective]; intro a b _; exact d0sub n a b
  exact NatTrans.mono_of_mono_app _

theorem b0_joyal : joyalAcyclicCofibrations b0.{u} := by
  refine ⟨b0_mono, ?_⟩
  intro Q _ A C m hm
  have hm' : Mono m := hm
  let sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj b0.{u} (terminal.from Q) := Functor.PullbackObjObj.ofIsTerminal
    MonoidalClosed.internalHom b0 (terminal.from Q) terminalIsTerminal
  change HasLiftingProperty m sq₁₃.π
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) b0.{u} m
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show CategoryTheory.Arrow.mk sq₁₂.ι ≅ CategoryTheory.Arrow.mk sq₁₂.flipTensor.ι from CategoryTheory.Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' : MonoidalClosed.internalHom.PullbackObjObj m (terminal.from Q) := Functor.PullbackObjObj.ofIsTerminal
    MonoidalClosed.internalHom m (terminal.from Q) terminalIsTerminal
  rw [MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  change HasLiftingProperty b0 ((MonoidalClosed.pre m).app Q)
  exact b0_llp _ (mem_innerFibrations _)

theorem final : ∃ (B : SSet.{u}) (i : Δ[0] ⟶ B),
    joyalAcyclicCofibrations i ∧
    (∀ ⦃X Y : SSet.{u}⦄ (p : X ⟶ Y), Quasicategory Y → innerFibrations p → HasLiftingProperty i p) ∧
    ¬ innerAnodyneExtensions i ∧
    ¬ proposedGenerators.{u}.rlp.llp i ∧
    proposedGenerators.{u}.rlp i ∧ ¬ joyalAcyclicCofibrations.{u}.rlp i := by
  have key : ∀ W : MorphismProperty SSet.{u}, W b0 → ¬ W.rlp b0 := by
    intro W h1 h2
    have := h2 _ h1
    have sq : CommSq (𝟙 (Δ[0] : SSet.{u})) b0.{u} b0 (𝟙 _) := ⟨by simp⟩
    apply b0_not_iso
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have h1 : ¬ proposedGenerators.{u}.rlp.llp b0.{u} := by
    intro h
    have := h _ b0_rlp
    have sq : CommSq (𝟙 (Δ[0] : SSet.{u})) b0.{u} b0 (𝟙 _) := ⟨by simp⟩
    exact b0_not_iso ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨B, b0, b0_joyal, fun X Y p _ hp => b0_llp p hp, ?_, h1, b0_rlp, key _ b0_joyal⟩
  intro h
  apply h1
  intro X Y p hp
  apply h
  intro _ _ f hf
  exact hp _ (Or.inl hf)

end Aux91563

theorem OMA.solution : type_of% @OMA.S_mo_91563.main := Aux91563.final
