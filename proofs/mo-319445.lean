import OMAStatements.S_mo_319445
import Mathlib.Init

/-!
# Proof of MathOverflow 319445: $\alpha$-Mahlo vs. Weakly Compact ($\Pi^1_1$-Indescribable) Cardinals

Complete formal proof of `OMA.S_mo_319445.main` using only `Mathlib.Init`:
1. Club filter closure under binary and diagonal intersections on any `UncountableRegular`;
2. Exact first-order reflection formulas for regularity, clubness, stationarity, and
   diagonal stationary reflection, proving $\Pi^1_1$-indescribability implies Mahlo,
   stationary reflection under `mahloOp`, all finite $n$-Mahlo levels, and diagonal
   hyper-Mahlo reflection;
3. Well-founded induction on `OrdIndex` showing every level of a transfinite Mahlo tower
   lies in any greatly Mahlo normal filter and is stationary;
4. Strict separation: the least $(n+1)$-Mahlo cardinal below a $\Pi^1_1$-indescribable
   cardinal is not $\Pi^1_1$-indescribable;
5. Constructive non-vacuity of `UncountableRegular` via $\omega_1$ (quotient of countable
   well-orders on `Nat` modulo order isomorphism).
-/

namespace OMA.P_mo_319445

open Classical
open OMA.S_mo_319445

/-! ## Section 1: Basic Order Theory & Club Filter -/

private theorem lt_of_lt_of_le (K : UncountableRegular) {α β γ : K.Idx}
    (h1 : K.lt α β) (h2 : K.lt β γ ∨ β = γ) : K.lt α γ := by
  rcases h2 with h2 | rfl
  · exact K.lt_trans h1 h2
  · exact h1

private theorem lt_of_le_of_lt (K : UncountableRegular) {α β γ : K.Idx}
    (h1 : K.lt α β ∨ α = β) (h2 : K.lt β γ) : K.lt α γ := by
  rcases h1 with h1 | rfl
  · exact K.lt_trans h1 h2
  · exact h2

private theorem lt_zero_of_lt (K : UncountableRegular) {α β : K.Idx} (h : K.lt α β) :
    K.lt K.zero β := by
  rcases K.zero_le α with rfl | hz
  · exact h
  · exact K.lt_trans hz h

private theorem wf_min {X : Type} {r : X → X → Prop} (hwf : WellFounded r)
    {P : X → Prop} (hne : ∃ x, P x) : ∃ m, P m ∧ ∀ y, r y m → ¬ P y := by
  apply Classical.byContradiction
  intro hno
  have hnone : ∀ x, ¬ P x := by
    intro x
    exact hwf.induction (C := fun z => ¬ P z) x fun z ih hPz =>
      hno ⟨z, hPz, fun y hy hPy => ih y hy hPy⟩
  rcases hne with ⟨x, hx⟩
  exact hnone x hx

private theorem sup_strict_seq (K : UncountableRegular) (f : Nat → K.Idx)
    (hinc : ∀ n, K.lt (f n) (f (n + 1))) :
    ∃ s, IsLimit K s ∧ (∀ n, K.lt (f n) s) ∧ (∀ α, K.lt α s → ∃ n, K.lt α (f n)) := by
  have hmono : ∀ m n, m < n → K.lt (f m) (f n) := by
    intro m n hmn
    induction n with
    | zero => cases hmn
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact K.lt_trans (ih hlt) (hinc k)
      · exact hinc m
  rcases K.omega_bounded f with ⟨b, hb⟩
  rcases K.has_sup (fun x => ∃ n, f n = x) ⟨f 0, 0, rfl⟩
    ⟨b, fun x ⟨n, hn⟩ => hn ▸ hb n⟩ with ⟨s, hs_ub, hs_lub⟩
  have hlt_s : ∀ n, K.lt (f n) s := fun n =>
    lt_of_lt_of_le K (hinc n) (hs_ub (f (n + 1)) ⟨n + 1, rfl⟩)
  have hbelow : ∀ α, K.lt α s → ∃ n, K.lt α (f n) := by
    intro α hα
    apply Classical.byContradiction
    intro hno
    have hub : ∀ x, (∃ n, f n = x) → K.lt x α ∨ x = α := by
      rintro x ⟨n, rfl⟩
      rcases K.lt_trichotomous (f n) α with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact hno ⟨n, h⟩
    have hle := hs_lub α hub
    exact K.lt_irrefl s (lt_of_le_of_lt K hle hα)
  have hlim : IsLimit K s := by
    refine ⟨lt_zero_of_lt K (hlt_s 0), fun α hα => ?_⟩
    rcases hbelow α hα with ⟨n, hn⟩
    exact ⟨f n, hn, hlt_s n⟩
  exact ⟨s, hlim, hlt_s, hbelow⟩

private theorem club_inter (K : UncountableRegular) (C₁ C₂ : K.Idx → Prop)
    (hC₁ : IsClub K C₁) (hC₂ : IsClub K C₂) :
    IsClub K (fun x => C₁ x ∧ C₂ x) := by
  constructor
  · intro α
    let step : K.Idx → K.Idx × K.Idx := fun x =>
      let y := Classical.choose (hC₁.1 x)
      let z := Classical.choose (hC₂.1 y)
      (y, z)
    have hstep1 : ∀ x, K.lt x (step x).1 ∧ C₁ (step x).1 :=
      fun x => Classical.choose_spec (hC₁.1 x)
    have hstep2 : ∀ x, K.lt (step x).1 (step x).2 ∧ C₂ (step x).2 :=
      fun x => Classical.choose_spec (hC₂.1 (step x).1)
    let seq : Nat → K.Idx × K.Idx := Nat.rec (step α) (fun _ p => step p.2)
    have hseq1 : ∀ n, C₁ (seq n).1 := by
      intro n; cases n with
      | zero => exact (hstep1 α).2
      | succ k => exact (hstep1 (seq k).2).2
    have hseq2 : ∀ n, K.lt (seq n).1 (seq n).2 ∧ C₂ (seq n).2 := by
      intro n; cases n with
      | zero => exact hstep2 α
      | succ k => exact hstep2 (seq k).2
    have hinc : ∀ n, K.lt (seq n).1 (seq (n + 1)).1 := fun n =>
      K.lt_trans (hseq2 n).1 (hstep1 (seq n).2).1
    rcases sup_strict_seq K (fun n => (seq n).1) hinc with ⟨s, hlim, hlt_s, hbelow⟩
    have hαs : K.lt α s := K.lt_trans (hstep1 α).1 (hlt_s 0)
    have hCs1 : C₁ s := hC₁.2 s hlim fun γ hγ => by
      rcases hbelow γ hγ with ⟨n, hn⟩
      exact ⟨(seq n).1, hn, hlt_s n, hseq1 n⟩
    have hCs2 : C₂ s := hC₂.2 s hlim fun γ hγ => by
      rcases hbelow γ hγ with ⟨n, hn⟩
      exact ⟨(seq n).2, K.lt_trans hn (hseq2 n).1,
        K.lt_trans (hstep1 (seq n).2).1 (hlt_s (n + 1)), (hseq2 n).2⟩
    exact ⟨s, hαs, hCs1, hCs2⟩
  · intro lam hlim hcof
    refine ⟨hC₁.2 lam hlim fun α hα => ?_, hC₂.2 lam hlim fun α hα => ?_⟩
    · rcases hcof α hα with ⟨β, h1, h2, h3, _⟩
      exact ⟨β, h1, h2, h3⟩
    · rcases hcof α hα with ⟨β, h1, h2, _, h4⟩
      exact ⟨β, h1, h2, h4⟩

private theorem bounded_inter_unbounded (K : UncountableRegular)
    (A : K.Idx → K.Idx → Prop) (hA : ∀ α, IsClub K (A α)) (δ α : K.Idx) :
    ∃ β, K.lt α β ∧ ∀ ξ, K.lt ξ δ → A ξ β := by
  let nextStep : K.Idx → K.Idx := fun x =>
    let f : K.Idx → K.Idx := fun ξ => Classical.choose ((hA ξ).1 x)
    let b := Classical.choose (K.regular δ f)
    let sx := Classical.choose (K.no_max x)
    if K.lt b sx then sx else b
  have hnext_gt : ∀ x, K.lt x (nextStep x) := by
    intro x
    dsimp [nextStep]
    split
    · exact Classical.choose_spec (K.no_max x)
    · rename_i hnot
      have hsx := Classical.choose_spec (K.no_max x)
      rcases K.lt_trichotomous (Classical.choose (K.regular δ fun ξ => Classical.choose ((hA ξ).1 x)))
          (Classical.choose (K.no_max x)) with h | h | h
      · exact False.elim (hnot h)
      · exact h ▸ hsx
      · exact K.lt_trans hsx h
  have hnext_A : ∀ x ξ, K.lt ξ δ → ∃ y, K.lt x y ∧ K.lt y (nextStep x) ∧ A ξ y := by
    intro x ξ hξ
    let f : K.Idx → K.Idx := fun η => Classical.choose ((hA η).1 x)
    have hf : K.lt x (f ξ) ∧ A ξ (f ξ) := Classical.choose_spec ((hA ξ).1 x)
    have hb : K.lt (f ξ) (Classical.choose (K.regular δ f)) :=
      Classical.choose_spec (K.regular δ f) ξ hξ
    refine ⟨f ξ, hf.1, ?_, hf.2⟩
    dsimp [nextStep]
    split
    · rename_i hlt
      exact K.lt_trans hb hlt
    · exact hb
  let g : Nat → K.Idx := Nat.rec α (fun _ x => nextStep x)
  have hinc : ∀ n, K.lt (g n) (g (n + 1)) := fun n => hnext_gt (g n)
  rcases sup_strict_seq K g hinc with ⟨s, hlim, hlt_s, hbelow⟩
  refine ⟨s, hlt_s 0, fun ξ hξ => (hA ξ).2 s hlim fun γ hγ => ?_⟩
  rcases hbelow γ hγ with ⟨n, hn⟩
  rcases hnext_A (g n) ξ hξ with ⟨y, h1, h2, h3⟩
  exact ⟨y, K.lt_trans hn h1, K.lt_trans h2 (hlt_s (n + 1)), h3⟩

private theorem diagInter_isClub (K : UncountableRegular)
    (A : K.Idx → K.Idx → Prop) (hA : ∀ α, IsClub K (A α)) :
    IsClub K (DiagInter K A) := by
  constructor
  · intro α
    let step : K.Idx → K.Idx := fun x =>
      Classical.choose (bounded_inter_unbounded K A hA x x)
    have hstep : ∀ x, K.lt x (step x) ∧ ∀ ξ, K.lt ξ x → A ξ (step x) :=
      fun x => Classical.choose_spec (bounded_inter_unbounded K A hA x x)
    let h : Nat → K.Idx := Nat.rec α (fun _ x => step x)
    have hinc : ∀ n, K.lt (h n) (h (n + 1)) := fun n => (hstep (h n)).1
    have hmono_le : ∀ m n, m ≤ n → K.lt (h m) (h n) ∨ h m = h n := by
      intro m n hmn
      induction n with
      | zero =>
        have : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst this; exact Or.inr rfl
      | succ k ih =>
        rcases Nat.le_succ_iff.mp hmn with hle | rfl
        · exact Or.inl (lt_of_le_of_lt K (ih hle) (hinc k))
        · exact Or.inr rfl
    rcases sup_strict_seq K h hinc with ⟨s, hlim, hlt_s, hbelow⟩
    refine ⟨s, hlt_s 0, fun ξ hξ => ?_⟩
    rcases hbelow ξ hξ with ⟨n0, hn0⟩
    refine (hA ξ).2 s hlim fun γ hγ => ?_
    rcases hbelow γ hγ with ⟨n1, hn1⟩
    let m := max n0 n1
    have hξm : K.lt ξ (h m) := lt_of_lt_of_le K hn0 (hmono_le n0 m (Nat.le_max_left n0 n1))
    have hγm : K.lt γ (h m) := lt_of_lt_of_le K hn1 (hmono_le n1 m (Nat.le_max_right n0 n1))
    exact ⟨h (m + 1), K.lt_trans hγm (hinc m), hlt_s (m + 1), (hstep (h m)).2 ξ hξm⟩
  · intro lam hlim hcof ξ hξ
    refine (hA ξ).2 lam hlim fun α hα => ?_
    rcases K.lt_trichotomous α ξ with h | rfl | h
    · rcases hcof ξ hξ with ⟨β, h1, h2, h3⟩
      exact ⟨β, K.lt_trans h h1, h2, h3 ξ h1⟩
    · rcases hcof α hα with ⟨β, h1, h2, h3⟩
      exact ⟨β, h1, h2, h3 α h1⟩
    · rcases hcof α hα with ⟨β, h1, h2, h3⟩
      exact ⟨β, h1, h2, h3 ξ (K.lt_trans h h1)⟩

/-! ## Section 2: First-Order Reflection Formulas & $\Pi^1_1$-Indescribability -/

private def foNot (φ : FOFormula) : FOFormula := .imp φ .bot
private def foAnd (φ ψ : FOFormula) : FOFormula := foNot (.imp φ (foNot ψ))
private def foEx (i : Nat) (φ : FOFormula) : FOFormula := foNot (.all i (foNot φ))

private theorem evalFO_and (K : UncountableRegular) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (φ ψ : FOFormula) (env : Nat → K.Idx) :
    EvalFO K U1 U2 R (foAnd φ ψ) env ↔
      EvalFO K U1 U2 R φ env ∧ EvalFO K U1 U2 R ψ env := by
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction fun hn => h fun hp => False.elim (hn hp)
    · exact Classical.byContradiction fun hn => h fun _ hq => hn hq
  · rintro ⟨h1, h2⟩ himp
    exact himp h1 h2

private theorem evalFO_ex (K : UncountableRegular) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (i : Nat) (φ : FOFormula) (env : Nat → K.Idx) :
    EvalFO K U1 U2 R (foEx i φ) env ↔ ∃ x, EvalFO K U1 U2 R φ (envUpdate env i x) := by
  constructor
  · intro h
    exact Classical.byContradiction fun hne => h fun x hx => hne ⟨x, hx⟩
  · rintro ⟨x, hx⟩ hall
    exact hall x hx

private theorem evalFOIn_and (K : UncountableRegular) (lam : K.Idx) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (φ ψ : FOFormula) (env : Nat → K.Idx) :
    EvalFOIn K lam U1 U2 R (foAnd φ ψ) env ↔
      EvalFOIn K lam U1 U2 R φ env ∧ EvalFOIn K lam U1 U2 R ψ env := by
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction fun hn => h fun hp => False.elim (hn hp)
    · exact Classical.byContradiction fun hn => h fun _ hq => hn hq
  · rintro ⟨h1, h2⟩ himp
    exact himp h1 h2

private theorem evalFOIn_ex (K : UncountableRegular) (lam : K.Idx) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (i : Nat) (φ : FOFormula) (env : Nat → K.Idx) :
    EvalFOIn K lam U1 U2 R (foEx i φ) env ↔
      ∃ x, K.lt x lam ∧ EvalFOIn K lam U1 U2 R φ (envUpdate env i x) := by
  constructor
  · intro h
    exact Classical.byContradiction fun hne => h fun x hxl hx => hne ⟨x, hxl, hx⟩
  · rintro ⟨x, hxl, hx⟩ hall
    exact hall x hxl hx

/-- Formula stating there is no maximum element. -/
private def foNoMax : FOFormula :=
  .all 0 (foEx 1 (.lt 0 1))

/-- Formula expressing regularity: no maximum and every functional relation on `< x₀` is bounded. -/
private def foReg : FOFormula :=
  foAnd foNoMax
    (.all 0
      (.imp (.all 1 (.imp (.lt 1 0) (foEx 2 (.r2 1 2))))
        (.imp (.all 1 (.all 2 (.all 3 (.imp (.r2 1 2) (.imp (.r2 1 3) (.eq 2 3))))))
          (foEx 4 (.all 1 (.imp (.lt 1 0) (.all 2 (.imp (.r2 1 2) (.lt 2 4)))))))))

/-- Formula expressing that variable `1` is a limit ordinal (using bound variables `2, 3, 4`). -/
private def foIsLimit1 : FOFormula :=
  foAnd (foEx 2 (.lt 2 1))
    (.all 2 (.imp (.lt 2 1) (foEx 3 (foAnd (.lt 2 3) (.lt 3 1)))))

/-- Formula expressing that `{x | R (env 0) x}` is a club (using bound variables `1, 2, 3, 4`). -/
private def foClubRow0 : FOFormula :=
  foAnd
    (.all 1 (foEx 2 (foAnd (.lt 1 2) (.r2 0 2))))
    (.all 1 (.imp foIsLimit1
      (.imp (.all 2 (.imp (.lt 2 1) (foEx 3 (foAnd (.lt 2 3) (foAnd (.lt 3 1) (.r2 0 3))))))
        (.r2 0 1))))

/-- Formula expressing that `U1` is unbounded. -/
private def foUnboundedU1 : FOFormula :=
  .all 0 (foEx 1 (foAnd (.lt 0 1) (.u1 1)))

private theorem evalFO_reg (K : UncountableRegular) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (env : Nat → K.Idx) :
    EvalFO K U1 U2 R foReg env := by
  rw [foReg, evalFO_and]
  constructor
  · intro x
    rw [evalFO_ex]
    rcases K.no_max x with ⟨y, hy⟩
    exact ⟨y, hy⟩
  · intro δ htot hfun
    let f : K.Idx → K.Idx := fun γ =>
      if h : K.lt γ δ then Classical.choose ((evalFO_ex K U1 U2 R 2 (.r2 1 2) _).mp (htot γ h))
      else K.zero
    rcases K.regular δ f with ⟨b, hb⟩
    rw [evalFO_ex]
    refine ⟨b, fun γ hγ y hry => ?_⟩
    have hγ' : K.lt γ δ := hγ
    have hry' : R γ y := hry
    have hfγ : R γ (f γ) := by
      dsimp [f]
      rw [dif_pos hγ']
      exact Classical.choose_spec ((evalFO_ex K U1 U2 R 2 (.r2 1 2) _).mp (htot γ hγ'))
    have hyf : y = f γ := hfun γ y (f γ) hry' hfγ
    exact hyf ▸ hb γ hγ'

private theorem isReg_of_evalFOIn_reg (K : UncountableRegular) (lam : K.Idx)
    (h0 : K.lt K.zero lam) (U1 : K.Idx → Prop) (U2 : K.Idx → K.Idx → Prop)
    (env : Nat → K.Idx)
    (hreg : ∀ R : K.Idx → K.Idx → Prop, EvalFOIn K lam U1 U2 R foReg env) :
    IsReg K lam := by
  have hlim : IsLimit K lam := by
    refine ⟨h0, fun α hα => ?_⟩
    have h1 := ((evalFOIn_and K lam U1 U2 (fun _ _ => False) foNoMax _ env).mp
      (hreg (fun _ _ => False))).1 α hα
    rw [evalFOIn_ex] at h1
    rcases h1 with ⟨β, hβl, hαβ⟩
    exact ⟨β, hαβ, hβl⟩
  refine ⟨hlim, fun δ hδ f hf => ?_⟩
  let R : K.Idx → K.Idx → Prop := fun γ y => K.lt γ δ ∧ y = f γ
  have h2 := ((evalFOIn_and K lam U1 U2 R foNoMax _ env).mp (hreg R)).2 δ hδ
  have htot : ∀ γ, K.lt γ lam → K.lt γ δ →
      EvalFOIn K lam U1 U2 R (foEx 2 (.r2 1 2))
        (envUpdate (envUpdate env 0 δ) 1 γ) := by
    intro γ _ hγδ
    rw [evalFOIn_ex]
    exact ⟨f γ, hf γ hγδ, hγδ, rfl⟩
  have hfun : ∀ γ, K.lt γ lam → ∀ y1, K.lt y1 lam → ∀ y2, K.lt y2 lam →
      R γ y1 → R γ y2 → y1 = y2 := by
    intro _ _ _ _ _ _ h1 h2
    exact h1.2.trans h2.2.symm
  have hres := h2 htot hfun
  rw [evalFOIn_ex] at hres
  rcases hres with ⟨b, hbl, hb⟩
  refine ⟨b, hbl, fun γ hγδ => ?_⟩
  exact hb γ (K.lt_trans hγδ hδ) hγδ (f γ) (hf γ hγδ) ⟨hγδ, rfl⟩

private theorem evalFOIn_reg_of_isReg (K : UncountableRegular) (lam : K.Idx)
    (hreg : IsReg K lam) (U1 : K.Idx → Prop) (U2 R : K.Idx → K.Idx → Prop)
    (env : Nat → K.Idx) :
    EvalFOIn K lam U1 U2 R foReg env := by
  rw [foReg, evalFOIn_and]
  constructor
  · intro x hx
    rw [evalFOIn_ex]
    rcases hreg.1.2 x hx with ⟨y, hxy, hyl⟩
    exact ⟨y, hyl, hxy⟩
  · intro δ hδ htot hfun
    let f : K.Idx → K.Idx := fun γ =>
      if h : K.lt γ δ then
        Classical.choose ((evalFOIn_ex K lam U1 U2 R 2 (.r2 1 2) _).mp
          (htot γ (K.lt_trans h hδ) h))
      else K.zero
    have hf_lt : ∀ γ, K.lt γ δ → K.lt (f γ) lam := by
      intro γ hγ
      dsimp [f]; rw [dif_pos hγ]
      exact (Classical.choose_spec ((evalFOIn_ex K lam U1 U2 R 2 (.r2 1 2) _).mp
        (htot γ (K.lt_trans hγ hδ) hγ))).1
    have hf_R : ∀ γ, K.lt γ δ → R γ (f γ) := by
      intro γ hγ
      dsimp [f]; rw [dif_pos hγ]
      exact (Classical.choose_spec ((evalFOIn_ex K lam U1 U2 R 2 (.r2 1 2) _).mp
        (htot γ (K.lt_trans hγ hδ) hγ))).2
    rcases hreg.2 δ hδ f hf_lt with ⟨b, hbl, hb⟩
    rw [evalFOIn_ex]
    refine ⟨b, hbl, fun γ hγl hγδ y hyl hry => ?_⟩
    have hyf : y = f γ := hfun γ hγl y hyl (f γ) (hf_lt γ hγδ) hry (hf_R γ hγδ)
    exact hyf ▸ hb γ hγδ

private theorem evalFO_isLimit1 (K : UncountableRegular) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (env : Nat → K.Idx) :
    EvalFO K U1 U2 R foIsLimit1 env ↔ IsLimit K (env 1) := by
  rw [foIsLimit1, evalFO_and, evalFO_ex]
  constructor
  · rintro ⟨⟨x, hx⟩, h2⟩
    refine ⟨lt_zero_of_lt K hx, fun α hα => ?_⟩
    have h3 := (evalFO_ex K U1 U2 R 3 _ _).mp (h2 α hα)
    rcases h3 with ⟨β, hβ⟩
    rw [evalFO_and] at hβ
    exact ⟨β, hβ.1, hβ.2⟩
  · rintro ⟨h0, h2⟩
    refine ⟨⟨K.zero, h0⟩, fun α hα => ?_⟩
    rw [evalFO_ex]
    rcases h2 α hα with ⟨β, h1, h3⟩
    exact ⟨β, (evalFO_and K U1 U2 R (.lt 2 3) (.lt 3 1) _).mpr ⟨h1, h3⟩⟩

private theorem evalFOIn_isLimit1 (K : UncountableRegular) (lam : K.Idx) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (env : Nat → K.Idx) (h1 : K.lt (env 1) lam) :
    EvalFOIn K lam U1 U2 R foIsLimit1 env ↔ IsLimit K (env 1) := by
  rw [foIsLimit1, evalFOIn_and, evalFOIn_ex]
  constructor
  · rintro ⟨⟨x, _, hx⟩, h2⟩
    refine ⟨lt_zero_of_lt K hx, fun α hα => ?_⟩
    have h3 := (evalFOIn_ex K lam U1 U2 R 3 _ _).mp (h2 α (K.lt_trans hα h1) hα)
    rcases h3 with ⟨β, _, hβ⟩
    rw [evalFOIn_and] at hβ
    exact ⟨β, hβ.1, hβ.2⟩
  · rintro ⟨h0, h2⟩
    refine ⟨⟨K.zero, K.lt_trans h0 h1, h0⟩, fun α _ hα => ?_⟩
    rw [evalFOIn_ex]
    rcases h2 α hα with ⟨β, hαβ, hβ1⟩
    exact ⟨β, K.lt_trans hβ1 h1,
      (evalFOIn_and K lam U1 U2 R (.lt 2 3) (.lt 3 1) _).mpr ⟨hαβ, hβ1⟩⟩

private theorem evalFO_clubRow0 (K : UncountableRegular) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (env : Nat → K.Idx) :
    EvalFO K U1 U2 R foClubRow0 env ↔ IsClub K (fun x => R (env 0) x) := by
  rw [foClubRow0, evalFO_and]
  constructor
  · rintro ⟨hub, hcl⟩
    refine ⟨fun α => ?_, fun μ hμ hcof => ?_⟩
    · rcases (evalFO_ex K U1 U2 R 2 _ _).mp (hub α) with ⟨β, hβ⟩
      rw [evalFO_and] at hβ
      exact ⟨β, hβ.1, hβ.2⟩
    · refine hcl μ ((evalFO_isLimit1 K U1 U2 R _).mpr hμ) fun α hα => ?_
      rw [evalFO_ex]
      rcases hcof α hα with ⟨β, h1, h2, h3⟩
      refine ⟨β, (evalFO_and K U1 U2 R _ _ _).mpr ⟨h1, ?_⟩⟩
      exact (evalFO_and K U1 U2 R _ _ _).mpr ⟨h2, h3⟩
  · rintro ⟨hub, hcl⟩
    refine ⟨fun α => ?_, fun μ hμ hcof => ?_⟩
    · rw [evalFO_ex]
      rcases hub α with ⟨β, h1, h2⟩
      exact ⟨β, (evalFO_and K U1 U2 R _ _ _).mpr ⟨h1, h2⟩⟩
    · refine hcl μ ((evalFO_isLimit1 K U1 U2 R _).mp hμ) fun α hα => ?_
      rcases (evalFO_ex K U1 U2 R 3 _ _).mp (hcof α hα) with ⟨β, hβ⟩
      rw [evalFO_and] at hβ
      rcases hβ with ⟨h1, h2⟩
      rw [evalFO_and] at h2
      exact ⟨β, h1, h2.1, h2.2⟩

private theorem evalFOIn_clubRow0 (K : UncountableRegular) (lam : K.Idx) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (env : Nat → K.Idx) :
    EvalFOIn K lam U1 U2 R foClubRow0 env ↔ IsClubIn K lam (fun x => R (env 0) x) := by
  rw [foClubRow0, evalFOIn_and]
  constructor
  · rintro ⟨hub, hcl⟩
    refine ⟨fun α hα => ?_, fun μ hμl hμ hcof => ?_⟩
    · rcases (evalFOIn_ex K lam U1 U2 R 2 _ _).mp (hub α hα) with ⟨β, hβl, hβ⟩
      rw [evalFOIn_and] at hβ
      exact ⟨β, hβ.1, hβl, hβ.2⟩
    · refine hcl μ hμl ((evalFOIn_isLimit1 K lam U1 U2 R _ hμl).mpr hμ) fun α _ hα => ?_
      rw [evalFOIn_ex]
      rcases hcof α hα with ⟨β, h1, h2, h3⟩
      refine ⟨β, K.lt_trans h2 hμl, (evalFOIn_and K lam U1 U2 R _ _ _).mpr ⟨h1, ?_⟩⟩
      exact (evalFOIn_and K lam U1 U2 R _ _ _).mpr ⟨h2, h3⟩
  · rintro ⟨hub, hcl⟩
    refine ⟨fun α hα => ?_, fun μ hμl hμ hcof => ?_⟩
    · rw [evalFOIn_ex]
      rcases hub α hα with ⟨β, h1, h2, h3⟩
      exact ⟨β, h2, (evalFOIn_and K lam U1 U2 R _ _ _).mpr ⟨h1, h3⟩⟩
    · refine hcl μ hμl ((evalFOIn_isLimit1 K lam U1 U2 R _ hμl).mp hμ) fun α hα => ?_
      rcases (evalFOIn_ex K lam U1 U2 R 3 _ _).mp (hcof α (K.lt_trans hα hμl) hα) with ⟨β, _, hβ⟩
      rw [evalFOIn_and] at hβ
      rcases hβ with ⟨h1, h2⟩
      rw [evalFOIn_and] at h2
      exact ⟨β, h1, h2.1, h2.2⟩

private theorem evalFO_unboundedU1 (K : UncountableRegular) (U1 : K.Idx → Prop)
    (U2 R : K.Idx → K.Idx → Prop) (env : Nat → K.Idx) :
    EvalFO K U1 U2 R foUnboundedU1 env ↔ IsUnbounded K U1 := by
  constructor
  · intro h α
    rcases (evalFO_ex K U1 U2 R 1 _ _).mp (h α) with ⟨β, hβ⟩
    rw [evalFO_and] at hβ
    exact ⟨β, hβ.1, hβ.2⟩
  · intro h α
    rw [evalFO_ex]
    rcases h α with ⟨β, h1, h2⟩
    exact ⟨β, (evalFO_and K U1 U2 R _ _ _).mpr ⟨h1, h2⟩⟩

private theorem pi11_diag_mahlo (K : UncountableRegular) (hK : IsPi11Indescribable K)
    (A : K.Idx → K.Idx → Prop) (hA : ∀ α, IsStationary K (A α)) :
    IsStationary K (DiagInter K (fun α => mahloOp K (A α))) := by
  intro C₀ hC₀
  let φ : FOFormula :=
    foAnd foReg (foAnd foUnboundedU1
      (.all 0 (.imp foClubRow0 (foEx 1 (foAnd (.r2 0 1) (.u2 0 1))))))
  have hholds : ∀ R : K.Idx → K.Idx → Prop, EvalFO K C₀ A R φ (fun _ => K.zero) := by
    intro R
    rw [evalFO_and]
    refine ⟨evalFO_reg K C₀ A R _, ?_⟩
    rw [evalFO_and]
    refine ⟨(evalFO_unboundedU1 K C₀ A R _).mpr hC₀.1, fun α hcl => ?_⟩
    have hcl' : IsClub K (fun x => R α x) :=
      (evalFO_clubRow0 K C₀ A R (envUpdate (fun _ => K.zero) 0 α)).mp hcl
    rcases hA α (fun x => R α x) hcl' with ⟨β, hRβ, hAβ⟩
    rw [evalFO_ex]
    exact ⟨β, (evalFO_and K C₀ A R _ _ _).mpr ⟨hRβ, hAβ⟩⟩
  rcases hK φ C₀ A hholds with ⟨lam, h0, href⟩
  have hreg : IsReg K lam :=
    isReg_of_evalFOIn_reg K lam h0 C₀ A (fun _ => K.zero) fun R =>
      ((evalFOIn_and K lam C₀ A R _ _ _).mp (href R)).1
  have hC0_lam : C₀ lam := by
    have hunb := ((evalFOIn_and K lam C₀ A (fun _ _ => False) _ _ _).mp
      ((evalFOIn_and K lam C₀ A (fun _ _ => False) _ _ _).mp
        (href (fun _ _ => False))).2).1
    refine hC₀.2 lam hreg.1 fun α hα => ?_
    rcases (evalFOIn_ex K lam C₀ A (fun _ _ => False) 1 _ _).mp (hunb α hα) with ⟨β, hβl, hβ⟩
    rw [evalFOIn_and] at hβ
    exact ⟨β, hβ.1, hβl, hβ.2⟩
  refine ⟨lam, hC0_lam, fun α hα => ⟨hreg, fun C hC => ?_⟩⟩
  let R : K.Idx → K.Idx → Prop := fun _ x => C x
  have hstat := ((evalFOIn_and K lam C₀ A R _ _ _).mp
    ((evalFOIn_and K lam C₀ A R _ _ _).mp (href R)).2).2 α hα
  have hcl : EvalFOIn K lam C₀ A R foClubRow0 (envUpdate (fun _ => K.zero) 0 α) :=
    (evalFOIn_clubRow0 K lam C₀ A R (envUpdate (fun _ => K.zero) 0 α)).mpr hC
  rcases (evalFOIn_ex K lam C₀ A R 1 _ _).mp (hstat hcl) with ⟨β, hβl, hβ⟩
  rw [evalFOIn_and] at hβ
  exact ⟨β, hβl, hβ.1, hβ.2⟩

private theorem pi11_mahloOp (K : UncountableRegular) (hK : IsPi11Indescribable K)
    (S : K.Idx → Prop) (hS : IsStationary K S) :
    IsStationary K (mahloOp K S) := by
  have hdiag := pi11_diag_mahlo K hK (fun _ => S) (fun _ => hS)
  intro C hC
  let C' : K.Idx → Prop := fun x => C x ∧ K.lt K.zero x
  have hC' : IsClub K C' := club_inter K C (fun x => K.lt K.zero x) hC
    ⟨fun α => by
       rcases K.no_max α with ⟨β, hβ⟩
       exact ⟨β, hβ, lt_zero_of_lt K hβ⟩,
     fun lam hlim _ => hlim.1⟩
  rcases hdiag C' hC' with ⟨lam, ⟨hClam, h0lam⟩, hMlam⟩
  exact ⟨lam, hClam, hMlam K.zero h0lam⟩

private theorem pi11_isReg_stationary (K : UncountableRegular) (hK : IsPi11Indescribable K) :
    IsStationary K (IsReg K) := by
  have hTrue : IsStationary K (fun _ => True) := fun C hC => by
    rcases hC.1 K.zero with ⟨β, _, hCβ⟩
    exact ⟨β, hCβ, trivial⟩
  have hM := pi11_mahloOp K hK (fun _ => True) hTrue
  intro C hC
  rcases hM C hC with ⟨lam, hClam, hReg, _⟩
  exact ⟨lam, hClam, hReg⟩

private theorem pi11_mahloIter (K : UncountableRegular) (hK : IsPi11Indescribable K) :
    ∀ n : Nat, IsStationary K (mahloIter K n (IsReg K))
  | 0 => pi11_isReg_stationary K hK
  | n + 1 => pi11_mahloOp K hK (mahloIter K n (IsReg K)) (pi11_mahloIter K hK n)

/-! ## Section 3: Greatly Mahlo Filter & Transfinite Towers -/

private theorem greatlyMahlo_stationary (K : UncountableRegular) (F : (K.Idx → Prop) → Prop)
    (hF : IsGreatlyMahloFilter K F) (A : K.Idx → Prop) (hA : F A) :
    IsStationary K A := fun C hC =>
  hF.nonempty (fun α => C α ∧ A α) (hF.inter_mem C A (hF.club_mem C hC) hA)

private theorem mahloTower_mem (K : UncountableRegular) (F : (K.Idx → Prop) → Prop)
    (hF : IsGreatlyMahloFilter K F) (O : OrdIndex) (M : O.A → K.Idx → Prop)
    (hM : IsMahloTower K O M) (a : O.A) :
    F (M a) ∧ IsStationary K (M a) := by
  have hFa : F (M a) := O.wf.induction a fun x ih => by
    rcases hM x with hbase | ⟨b, hba, hsucc⟩ | ⟨f, hf, hdiag⟩
    · exact hF.upward (IsReg K) (M x) hF.reg_mem hbase
    · exact hF.upward (mahloOp K (M b)) (M x) (hF.mahlo_mem (M b) (ih b hba)) hsucc
    · exact hF.upward (DiagInter K (fun ξ => M (f ξ))) (M x)
        (hF.diagInter_mem (fun ξ => M (f ξ)) fun ξ => ih (f ξ) (hf ξ)) hdiag
  exact ⟨hFa, greatlyMahlo_stationary K F hF (M a) hFa⟩

/-! ## Section 4: Strict Separation Above Every Finite Mahlo Level -/

private theorem strict_separation (K : UncountableRegular) (hK : IsPi11Indescribable K)
    (n : Nat) :
    ∃ lam0 : K.Idx, mahloIter K (n + 1) (IsReg K) lam0 ∧ ¬ IsPi11IndescribableIn K lam0 := by
  have hstat := pi11_mahloIter K hK (n + 1)
  have hne : ∃ x, mahloIter K (n + 1) (IsReg K) x := by
    have hclub : IsClub K (fun _ => True) :=
      ⟨fun α => by rcases K.no_max α with ⟨β, hβ⟩; exact ⟨β, hβ, trivial⟩,
       fun _ _ _ => trivial⟩
    rcases hstat (fun _ => True) hclub with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  rcases wf_min K.wf hne with ⟨lam0, hM0, hmin⟩
  refine ⟨lam0, hM0, fun hpi => ?_⟩
  let S := mahloIter K n (IsReg K)
  let φ : FOFormula :=
    foAnd foReg (.imp foClubRow0 (foEx 1 (foAnd (.r2 0 1) (.u1 1))))
  have hholds : ∀ R : K.Idx → K.Idx → Prop,
      EvalFOIn K lam0 S (fun _ _ => False) R φ (fun _ => K.zero) := by
    intro R
    rw [evalFOIn_and]
    refine ⟨evalFOIn_reg_of_isReg K lam0 hM0.1 S _ R _, fun hcl => ?_⟩
    have hcl' : IsClubIn K lam0 (fun x => R K.zero x) :=
      (evalFOIn_clubRow0 K lam0 S (fun _ _ => False) R (fun _ => K.zero)).mp hcl
    rcases hM0.2 (fun x => R K.zero x) hcl' with ⟨α, hαl, hRα, hSα⟩
    rw [evalFOIn_ex]
    exact ⟨α, hαl, (evalFOIn_and K lam0 S (fun _ _ => False) R _ _ _).mpr ⟨hRα, hSα⟩⟩
  rcases hpi φ S (fun _ _ => False) hholds with ⟨μ, h0μ, hμlam0, href⟩
  have hregμ : IsReg K μ :=
    isReg_of_evalFOIn_reg K μ h0μ S (fun _ _ => False) (fun _ => K.zero) fun R =>
      ((evalFOIn_and K μ S (fun _ _ => False) R _ _ _).mp (href R)).1
  have hstatμ : IsStationaryIn K μ S := by
    intro C hC
    let R : K.Idx → K.Idx → Prop := fun _ x => C x
    have h1 := ((evalFOIn_and K μ S (fun _ _ => False) R _ _ _).mp (href R)).2
    have hcl : EvalFOIn K μ S (fun _ _ => False) R foClubRow0 (fun _ => K.zero) :=
      (evalFOIn_clubRow0 K μ S (fun _ _ => False) R (fun _ => K.zero)).mpr hC
    rcases (evalFOIn_ex K μ S (fun _ _ => False) R 1 _ _).mp (h1 hcl) with ⟨α, hαμ, hα⟩
    rw [evalFOIn_and] at hα
    exact ⟨α, hαμ, hα.1, hα.2⟩
  exact hmin μ hμlam0 ⟨hregμ, hstatμ⟩

/-! ## Section 5: Constructive Non-Vacuity via $\omega_1$ -/

private structure CWO where
  dom : Nat → Prop
  r : Nat → Nat → Prop
  r_dom : ∀ {a b}, r a b → dom a ∧ dom b
  irrefl : ∀ a, ¬ r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
  total : ∀ a b, dom a → dom b → r a b ∨ a = b ∨ r b a
  wf : WellFounded r

private def cwoInitSeg (A : CWO) (a0 : Nat) : CWO where
  dom := fun x => A.r x a0
  r := fun x y => A.r x a0 ∧ A.r y a0 ∧ A.r x y
  r_dom := fun h => ⟨h.1, h.2.1⟩
  irrefl := fun x h => A.irrefl x h.2.2
  trans := fun h1 h2 => ⟨h1.1, h2.2.1, A.trans h1.2.2 h2.2.2⟩
  total := fun x y hx hy => by
    rcases A.total x y (A.r_dom hx).1 (A.r_dom hy).1 with h | h | h
    · exact Or.inl ⟨hx, hy, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hy, hx, h⟩)
  wf := Subrelation.wf (fun h => h.2.2) A.wf

private def CWOIso (A B : CWO) : Prop :=
  ∃ f : Nat → Nat,
    (∀ a, A.dom a → B.dom (f a)) ∧
    (∀ b, B.dom b → ∃ a, A.dom a ∧ f a = b) ∧
    (∀ a1 a2, A.dom a1 → A.dom a2 → (A.r a1 a2 ↔ B.r (f a1) (f a2)))

private def CWOLt (A B : CWO) : Prop :=
  ∃ b0, B.dom b0 ∧ CWOIso A (cwoInitSeg B b0)

private theorem cwoIso_refl (A : CWO) : CWOIso A A :=
  ⟨id, fun _ h => h, fun b hb => ⟨b, hb, rfl⟩, fun _ _ _ _ => Iff.rfl⟩

private theorem cwoIso_symm {A B : CWO} (h : CWOIso A B) : CWOIso B A := by
  rcases h with ⟨f, hdom, hsurj, hord⟩
  let g : Nat → Nat := fun b =>
    if hb : B.dom b then Classical.choose (hsurj b hb) else 0
  have hg_dom : ∀ b, B.dom b → A.dom (g b) := fun b hb => by
    dsimp [g]; rw [dif_pos hb]; exact (Classical.choose_spec (hsurj b hb)).1
  have hfg : ∀ b, B.dom b → f (g b) = b := fun b hb => by
    dsimp [g]; rw [dif_pos hb]; exact (Classical.choose_spec (hsurj b hb)).2
  have hfinj : ∀ a1 a2, A.dom a1 → A.dom a2 → f a1 = f a2 → a1 = a2 := by
    intro a1 a2 h1 h2 heq
    rcases A.total a1 a2 h1 h2 with h | h | h
    · exact False.elim (B.irrefl (f a1) (heq ▸ (hord a1 a2 h1 h2).mp h))
    · exact h
    · exact False.elim (B.irrefl (f a1) (heq ▸ (hord a2 a1 h2 h1).mp h))
  refine ⟨g, hg_dom, fun a ha => ⟨f a, hdom a ha, hfinj (g (f a)) a (hg_dom (f a) (hdom a ha)) ha
    (hfg (f a) (hdom a ha))⟩, fun b1 b2 h1 h2 => ?_⟩
  have h1' := hg_dom b1 h1
  have h2' := hg_dom b2 h2
  have := hord (g b1) (g b2) h1' h2'
  rw [hfg b1 h1, hfg b2 h2] at this
  exact this.symm

private theorem cwoIso_trans {A B C : CWO} (h1 : CWOIso A B) (h2 : CWOIso B C) :
    CWOIso A C := by
  rcases h1 with ⟨f, hfd, hfs, hfo⟩
  rcases h2 with ⟨g, hgd, hgs, hgo⟩
  refine ⟨fun a => g (f a), fun a ha => hgd (f a) (hfd a ha), fun c hc => ?_, fun a1 a2 h1 h2 => ?_⟩
  · rcases hgs c hc with ⟨b, hb, rfl⟩
    rcases hfs b hb with ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · exact (hfo a1 a2 h1 h2).trans (hgo (f a1) (f a2) (hfd a1 h1) (hfd a2 h2))

private theorem cwo_not_lt_of_mono (A : CWO) (f : Nat → Nat)
    (hdom : ∀ a, A.dom a → A.dom (f a))
    (hmono : ∀ a1 a2, A.r a1 a2 → A.r (f a1) (f a2)) (a : Nat) :
    A.dom a → ¬ A.r (f a) a :=
  A.wf.induction (C := fun x => A.dom x → ¬ A.r (f x) x) a fun x ih hx hlt =>
    ih (f x) hlt (hdom x hx) (hmono (f x) x hlt)

private theorem cwo_not_lt_self (A : CWO) : ¬ CWOLt A A := by
  rintro ⟨a0, ha0, f, hfd, _, hfo⟩
  have hdom : ∀ a, A.dom a → A.dom (f a) := fun a ha => (A.r_dom (hfd a ha)).1
  have hmono : ∀ a1 a2, A.r a1 a2 → A.r (f a1) (f a2) := fun a1 a2 h =>
    ((hfo a1 a2 (A.r_dom h).1 (A.r_dom h).2).mp h).2.2
  exact cwo_not_lt_of_mono A f hdom hmono a0 ha0 (hfd a0 ha0)

private theorem cwoInitSeg_iso_initSeg (A : CWO) {a b : Nat} (hab : A.r a b) :
    CWOIso (cwoInitSeg A a) (cwoInitSeg (cwoInitSeg A b) a) :=
  ⟨id, fun _ hx => ⟨A.trans hx hab, hab, hx⟩, fun _ hx => ⟨_, hx.2.2, rfl⟩,
   fun _ _ _ _ => ⟨fun h => ⟨⟨A.trans h.1 hab, hab, h.1⟩, ⟨A.trans h.2.1 hab, hab, h.2.1⟩,
     ⟨A.trans h.1 hab, A.trans h.2.1 hab, h.2.2⟩⟩, fun h => ⟨h.1.2.2, h.2.1.2.2, h.2.2.2.2⟩⟩⟩

private theorem cwoIso_restrict {A B : CWO} {f : Nat → Nat}
    (hfs : ∀ b, B.dom b → ∃ a, A.dom a ∧ f a = b)
    (hfo : ∀ a1 a2, A.dom a1 → A.dom a2 → (A.r a1 a2 ↔ B.r (f a1) (f a2)))
    (a0 : Nat) (ha0 : A.dom a0) :
    CWOIso (cwoInitSeg A a0) (cwoInitSeg B (f a0)) := by
  refine ⟨f, fun x hx => (hfo x a0 (A.r_dom hx).1 ha0).mp hx, fun y hy => ?_, fun x1 x2 h1 h2 => ?_⟩
  · rcases hfs y (B.r_dom hy).1 with ⟨x, hx, rfl⟩
    exact ⟨x, (hfo x a0 hx ha0).mpr hy, rfl⟩
  · constructor
    · intro h
      exact ⟨(hfo x1 a0 (A.r_dom h1).1 ha0).mp h1, (hfo x2 a0 (A.r_dom h2).1 ha0).mp h2,
        (hfo x1 x2 (A.r_dom h1).1 (A.r_dom h2).1).mp h.2.2⟩
    · intro h
      exact ⟨h1, h2, (hfo x1 x2 (A.r_dom h1).1 (A.r_dom h2).1).mpr h.2.2⟩

private theorem cwoInitSeg_inj (A : CWO) {a1 a2 : Nat} (h1 : A.dom a1) (h2 : A.dom a2)
    (hiso : CWOIso (cwoInitSeg A a1) (cwoInitSeg A a2)) : a1 = a2 := by
  rcases A.total a1 a2 h1 h2 with h | h | h
  · exfalso
    have hlt : CWOLt (cwoInitSeg A a2) (cwoInitSeg A a2) :=
      ⟨a1, h, cwoIso_trans (cwoIso_symm hiso) (cwoInitSeg_iso_initSeg A h)⟩
    exact cwo_not_lt_self (cwoInitSeg A a2) hlt
  · exact h
  · exfalso
    have hlt : CWOLt (cwoInitSeg A a1) (cwoInitSeg A a1) :=
      ⟨a2, h, cwoIso_trans hiso (cwoInitSeg_iso_initSeg A h)⟩
    exact cwo_not_lt_self (cwoInitSeg A a1) hlt

private theorem cwo_compare (A B : CWO) : CWOLt A B ∨ CWOIso A B ∨ CWOLt B A := by
  let G : Nat → Nat → Prop := fun a b => A.dom a ∧ B.dom b ∧ CWOIso (cwoInitSeg A a) (cwoInitSeg B b)
  have hG_fun : ∀ a b1 b2, G a b1 → G a b2 → b1 = b2 := fun _ _ _ h1 h2 =>
    cwoInitSeg_inj B h1.2.1 h2.2.1 (cwoIso_trans (cwoIso_symm h1.2.2) h2.2.2)
  have hG_inj : ∀ a1 a2 b, G a1 b → G a2 b → a1 = a2 := fun _ _ _ h1 h2 =>
    cwoInitSeg_inj A h1.1 h2.1 (cwoIso_trans h1.2.2 (cwoIso_symm h2.2.2))
  have hG_downA : ∀ a b a', G a b → A.r a' a → ∃ b', B.r b' b ∧ G a' b' := by
    rintro a b a' ⟨_, hb, f, hfd, hfs, hfo⟩ ha'
    have hfa' : B.r (f a') b := hfd a' ha'
    have hiso1 : CWOIso (cwoInitSeg (cwoInitSeg A a) a') (cwoInitSeg (cwoInitSeg B b) (f a')) :=
      cwoIso_restrict hfs hfo a' ha'
    have hiso2 : CWOIso (cwoInitSeg A a') (cwoInitSeg B (f a')) :=
      cwoIso_trans (cwoInitSeg_iso_initSeg A ha')
        (cwoIso_trans hiso1 (cwoIso_symm (cwoInitSeg_iso_initSeg B hfa')))
    exact ⟨f a', hfa', (A.r_dom ha').1, (B.r_dom hfa').1, hiso2⟩
  have hG_downB : ∀ a b b', G a b → B.r b' b → ∃ a', A.r a' a ∧ G a' b' := by
    rintro a b b' ⟨ha, _, hiso⟩ hb'
    rcases cwoIso_symm hiso with ⟨f, hfd, hfs, hfo⟩
    have hfb' : A.r (f b') a := hfd b' hb'
    have hiso1 : CWOIso (cwoInitSeg (cwoInitSeg B b) b') (cwoInitSeg (cwoInitSeg A a) (f b')) :=
      cwoIso_restrict hfs hfo b' hb'
    have hiso2 : CWOIso (cwoInitSeg A (f b')) (cwoInitSeg B b') :=
      cwoIso_symm (cwoIso_trans (cwoInitSeg_iso_initSeg B hb')
        (cwoIso_trans hiso1 (cwoIso_symm (cwoInitSeg_iso_initSeg A hfb'))))
    exact ⟨f b', hfb', (A.r_dom hfb').1, (B.r_dom hb').1, hiso2⟩
  have hG_ord : ∀ a1 b1 a2 b2, G a1 b1 → G a2 b2 → (A.r a1 a2 ↔ B.r b1 b2) := by
    intro a1 b1 a2 b2 h1 h2
    constructor
    · intro ha
      rcases hG_downA a2 b2 a1 h2 ha with ⟨b', hb', hGb'⟩
      have heq : b1 = b' := hG_fun a1 b1 b' h1 hGb'
      exact heq ▸ hb'
    · intro hb
      rcases hG_downB a2 b2 b1 h2 hb with ⟨a', ha', hGa'⟩
      have heq : a1 = a' := hG_inj a1 a' b1 h1 hGa'
      exact heq ▸ ha'
  by_cases hA_all : ∀ a, A.dom a → ∃ b, G a b
  · let f : Nat → Nat := fun a => if ha : A.dom a then Classical.choose (hA_all a ha) else 0
    have hfG : ∀ a, A.dom a → G a (f a) := fun a ha => by
      dsimp [f]; rw [dif_pos ha]; exact Classical.choose_spec (hA_all a ha)
    by_cases hB_all : ∀ b, B.dom b → ∃ a, G a b
    · right; left
      refine ⟨f, fun a ha => (hfG a ha).2.1, fun b hb => ?_, fun a1 a2 h1 h2 =>
        hG_ord a1 (f a1) a2 (f a2) (hfG a1 h1) (hfG a2 h2)⟩
      rcases hB_all b hb with ⟨a, ha⟩
      exact ⟨a, ha.1, hG_fun a (f a) b (hfG a ha.1) ha⟩
    · left
      have hne : ∃ b, B.dom b ∧ ¬ ∃ a, G a b :=
        Classical.byContradiction fun hno => hB_all fun b hb =>
          Classical.byContradiction fun hno2 => hno ⟨b, hb, hno2⟩
      rcases wf_min B.wf hne with ⟨b0, ⟨hb0, hno0⟩, hmin⟩
      refine ⟨b0, hb0, f, fun a ha => ?_, fun b hb => ?_, fun a1 a2 h1 h2 => ?_⟩
      · rcases B.total (f a) b0 (hfG a ha).2.1 hb0 with h | h | h
        · exact h
        · exfalso; exact hno0 ⟨a, h ▸ hfG a ha⟩
        · exfalso
          rcases hG_downB a (f a) b0 (hfG a ha) h with ⟨a', _, hGa'⟩
          exact hno0 ⟨a', hGa'⟩
      · have hex : ∃ a, G a b := Classical.byContradiction fun hno2 =>
          hmin b hb ⟨(B.r_dom hb).1, hno2⟩
        rcases hex with ⟨a, ha⟩
        exact ⟨a, ha.1, hG_fun a (f a) b (hfG a ha.1) ha⟩
      · constructor
        · intro h
          have hfa1 : B.r (f a1) b0 := by
            rcases B.total (f a1) b0 (hfG a1 h1).2.1 hb0 with hlt | heq | hgt
            · exact hlt
            · exact False.elim (hno0 ⟨a1, heq ▸ hfG a1 h1⟩)
            · exfalso
              rcases hG_downB a1 (f a1) b0 (hfG a1 h1) hgt with ⟨a', _, hGa'⟩
              exact hno0 ⟨a', hGa'⟩
          have hfa2 : B.r (f a2) b0 := by
            rcases B.total (f a2) b0 (hfG a2 h2).2.1 hb0 with hlt | heq | hgt
            · exact hlt
            · exact False.elim (hno0 ⟨a2, heq ▸ hfG a2 h2⟩)
            · exfalso
              rcases hG_downB a2 (f a2) b0 (hfG a2 h2) hgt with ⟨a', _, hGa'⟩
              exact hno0 ⟨a', hGa'⟩
          exact ⟨hfa1, hfa2, (hG_ord a1 (f a1) a2 (f a2) (hfG a1 h1) (hfG a2 h2)).mp h⟩
        · intro h
          exact (hG_ord a1 (f a1) a2 (f a2) (hfG a1 h1) (hfG a2 h2)).mpr h.2.2
  · right; right
    have hne : ∃ a, A.dom a ∧ ¬ ∃ b, G a b :=
      Classical.byContradiction fun hno => hA_all fun a ha =>
        Classical.byContradiction fun hno2 => hno ⟨a, ha, hno2⟩
    rcases wf_min A.wf hne with ⟨a0, ⟨ha0, hno0⟩, hmin⟩
    have hB_cov : ∀ b, B.dom b → ∃ a, A.r a a0 ∧ G a b := by
      apply Classical.byContradiction
      intro hnoB
      have hneB : ∃ b, B.dom b ∧ ¬ ∃ a, A.r a a0 ∧ G a b :=
        Classical.byContradiction fun hno => hnoB fun b hb =>
          Classical.byContradiction fun hno2 => hno ⟨b, hb, hno2⟩
      rcases wf_min B.wf hneB with ⟨b0, ⟨hb0, hnoB0⟩, hminB⟩
      have hbelowA : ∀ a, A.r a a0 → ∃ b, B.r b b0 ∧ G a b := by
        intro a ha
        have hex : ∃ b, G a b := Classical.byContradiction fun hno2 =>
          hmin a ha ⟨(A.r_dom ha).1, hno2⟩
        rcases hex with ⟨b, hb⟩
        rcases B.total b b0 hb.2.1 hb0 with hlt | heq | hgt
        · exact ⟨b, hlt, hb⟩
        · exfalso; exact hnoB0 ⟨a, ha, heq ▸ hb⟩
        · exfalso
          rcases hG_downB a b b0 hb hgt with ⟨a', ha', hGa'⟩
          exact hnoB0 ⟨a', A.trans ha' ha, hGa'⟩
      let f : Nat → Nat := fun a => if ha : A.r a a0 then Classical.choose (hbelowA a ha) else 0
      have hf : ∀ a, (ha : A.r a a0) → B.r (f a) b0 ∧ G a (f a) := fun a ha => by
        dsimp [f]; rw [dif_pos ha]; exact Classical.choose_spec (hbelowA a ha)
      have hiso0 : CWOIso (cwoInitSeg A a0) (cwoInitSeg B b0) := by
        refine ⟨f, fun a ha => (hf a ha).1, fun b hb => ?_, fun a1 a2 h1 h2 => ?_⟩
        · have hex : ∃ a, A.r a a0 ∧ G a b := Classical.byContradiction fun hno2 =>
            hminB b hb ⟨(B.r_dom hb).1, hno2⟩
          rcases hex with ⟨a, ha, hGab⟩
          exact ⟨a, ha, hG_fun a (f a) b (hf a ha).2 hGab⟩
        · constructor
          · intro h
            exact ⟨(hf a1 h1).1, (hf a2 h2).1,
              (hG_ord a1 (f a1) a2 (f a2) (hf a1 h1).2 (hf a2 h2).2).mp h.2.2⟩
          · intro h
            exact ⟨h1, h2, (hG_ord a1 (f a1) a2 (f a2) (hf a1 h1).2 (hf a2 h2).2).mpr h.2.2⟩
      exact hno0 ⟨b0, ha0, hb0, hiso0⟩
    let g : Nat → Nat := fun b => if hb : B.dom b then Classical.choose (hB_cov b hb) else 0
    have hg : ∀ b, (hb : B.dom b) → A.r (g b) a0 ∧ G (g b) b := fun b hb => by
      dsimp [g]; rw [dif_pos hb]; exact Classical.choose_spec (hB_cov b hb)
    refine ⟨a0, ha0, g, fun b hb => (hg b hb).1, fun a ha => ?_, fun b1 b2 h1 h2 => ?_⟩
    · have hex : ∃ b, G a b := Classical.byContradiction fun hno2 =>
        hmin a ha ⟨(A.r_dom ha).1, hno2⟩
      rcases hex with ⟨b, hGab⟩
      exact ⟨b, hGab.2.1, hG_inj (g b) a b (hg b hGab.2.1).2 hGab⟩
    · constructor
      · intro h
        exact ⟨(hg b1 h1).1, (hg b2 h2).1,
          (hG_ord (g b1) b1 (g b2) b2 (hg b1 h1).2 (hg b2 h2).2).mpr h⟩
      · intro h
        exact (hG_ord (g b1) b1 (g b2) b2 (hg b1 h1).2 (hg b2 h2).2).mp h.2.2

private theorem cwoLt_trans {A B C : CWO} (h1 : CWOLt A B) (h2 : CWOLt B C) : CWOLt A C := by
  rcases h1 with ⟨b0, hb0, hiso1⟩
  rcases h2 with ⟨c0, hc0, f, hfd, hfs, hfo⟩
  have hfc : C.r (f b0) c0 := hfd b0 hb0
  have hiso2 : CWOIso (cwoInitSeg B b0) (cwoInitSeg (cwoInitSeg C c0) (f b0)) :=
    cwoIso_restrict hfs hfo b0 hb0
  have hiso3 : CWOIso A (cwoInitSeg C (f b0)) :=
    cwoIso_trans hiso1 (cwoIso_trans hiso2 (cwoIso_symm (cwoInitSeg_iso_initSeg C hfc)))
  exact ⟨f b0, (C.r_dom hfc).1, hiso3⟩

private theorem cwoLt_respects {A1 A2 B1 B2 : CWO}
    (hA : CWOIso A1 A2) (hB : CWOIso B1 B2) (hlt : CWOLt A1 B1) : CWOLt A2 B2 := by
  rcases hlt with ⟨b0, hb0, hiso⟩
  rcases hB with ⟨f, hfd, hfs, hfo⟩
  exact ⟨f b0, hfd b0 hb0,
    cwoIso_trans (cwoIso_symm hA) (cwoIso_trans hiso (cwoIso_restrict hfs hfo b0 hb0))⟩

private theorem cwoLt_wf : WellFounded CWOLt := by
  have hacc_seg : ∀ (A : CWO) (a : Nat), ∀ B, CWOIso B (cwoInitSeg A a) → Acc CWOLt B := by
    intro A a
    exact A.wf.induction (C := fun x => ∀ B, CWOIso B (cwoInitSeg A x) → Acc CWOLt B) a
      fun x ih B hiso => by
        refine Acc.intro B fun C hCB => ?_
        rcases cwoLt_respects (cwoIso_refl C) hiso hCB with ⟨y, hy, hCiso⟩
        exact ih y hy C (cwoIso_trans hCiso (cwoIso_symm (cwoInitSeg_iso_initSeg A hy)))
  exact ⟨fun A => Acc.intro A fun B ⟨a0, _, hiso⟩ => hacc_seg A a0 B hiso⟩

private theorem cwo_le_of_emb {A B : CWO} (h : Nat → Nat)
    (hdom : ∀ a, A.dom a → B.dom (h a))
    (hmono : ∀ a1 a2, A.r a1 a2 → B.r (h a1) (h a2)) :
    CWOLt A B ∨ CWOIso A B := by
  rcases cwo_compare A B with hlt | hiso | hgt
  · exact Or.inl hlt
  · exact Or.inr hiso
  · exfalso
    rcases hgt with ⟨a0, ha0, g, hgd, _, hgo⟩
    have hcomp_dom : ∀ a, A.dom a → A.dom (g (h a)) := fun a ha =>
      (A.r_dom (hgd (h a) (hdom a ha))).1
    have hcomp_mono : ∀ a1 a2, A.r a1 a2 → A.r (g (h a1)) (g (h a2)) := fun a1 a2 hr =>
      ((hgo (h a1) (h a2) (hdom a1 (A.r_dom hr).1) (hdom a2 (A.r_dom hr).2)).mp
        (hmono a1 a2 hr)).2.2
    exact cwo_not_lt_of_mono A (fun a => g (h a)) hcomp_dom hcomp_mono a0 ha0
      (hgd (h a0) (hdom a0 ha0))

private def cwoZero : CWO where
  dom := fun _ => False
  r := fun _ _ => False
  r_dom := fun h => False.elim h
  irrefl := fun _ h => h
  trans := fun h _ => False.elim h
  total := fun _ _ h _ => False.elim h
  wf := ⟨fun a => Acc.intro a fun _ h => False.elim h⟩

private def cwoSucc (A : CWO) : CWO where
  dom := fun n => match n with | 0 => True | k + 1 => A.dom k
  r := fun m n => match m, n with
    | k + 1, 0 => A.dom k
    | k + 1, l + 1 => A.r k l
    | _, _ => False
  r_dom := by
    intro a b h
    cases a with
    | zero => cases b <;> exact False.elim h
    | succ k =>
      cases b with
      | zero => exact ⟨h, trivial⟩
      | succ l => exact A.r_dom h
  irrefl := by
    intro a h; cases a with
    | zero => exact h
    | succ k => exact A.irrefl k h
  trans := by
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;> simp_all only
    · exact (A.r_dom h1).1
    · exact A.trans h1 h2
  total := by
    intro a b ha hb
    cases a with
    | zero =>
      cases b with
      | zero => exact Or.inr (Or.inl rfl)
      | succ l => exact Or.inr (Or.inr hb)
    | succ k =>
      cases b with
      | zero => exact Or.inl ha
      | succ l =>
        rcases A.total k l ha hb with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
  wf := by
    have hsucc : ∀ k, Acc (fun m n => match m, n with
        | a + 1, 0 => A.dom a
        | a + 1, b + 1 => A.r a b
        | _, _ => False) (k + 1) := fun k =>
      A.wf.induction k fun x ih => Acc.intro (x + 1) fun y hy => by
        cases y with
        | zero => exact False.elim hy
        | succ z => exact ih z hy
    refine ⟨fun n => ?_⟩
    cases n with
    | zero =>
      exact Acc.intro 0 fun y hy => by
        cases y with
        | zero => exact False.elim hy
        | succ z => exact hsucc z
    | succ k => exact hsucc k

private theorem cwoLt_succ (A : CWO) : CWOLt A (cwoSucc A) :=
  ⟨0, trivial, fun k => k + 1, fun _ ha => ha,
   fun b hb => by
     cases b with
     | zero => exact False.elim hb
     | succ k => exact ⟨k, hb, rfl⟩,
   fun a1 a2 h1 h2 => ⟨fun h => ⟨h1, h2, h⟩, fun h => h.2.2⟩⟩

private def natEncode (i j : Nat) : Nat := (2 ^ i) * (2 * j + 1)

private theorem natEncode_inj {i1 j1 i2 j2 : Nat}
    (h : natEncode i1 j1 = natEncode i2 j2) : i1 = i2 ∧ j1 = j2 := by
  have hodd_ne_even : ∀ k a b, (2 ^ (k + 1)) * (2 * a + 1) ≠ 2 * b + 1 := by
    intro k a b heq
    have hmul : (2 ^ (k + 1)) * (2 * a + 1) = 2 * (2 ^ k * (2 * a + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hmul] at heq
    omega
  have hi : i1 = i2 := by
    rcases Nat.lt_trichotomy i1 i2 with hlt | heq | hgt
    · exfalso
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h' : 2 ^ i1 * (2 * j1 + 1) = 2 ^ i1 * (2 ^ (k + 1) * (2 * j2 + 1)) := by
        calc 2 ^ i1 * (2 * j1 + 1)
            = 2 ^ (i1 + k + 1) * (2 * j2 + 1) := h
          _ = 2 ^ (i1 + (k + 1)) * (2 * j2 + 1) := by rw [Nat.add_assoc]
          _ = (2 ^ i1 * 2 ^ (k + 1)) * (2 * j2 + 1) := by rw [Nat.pow_add]
          _ = 2 ^ i1 * (2 ^ (k + 1) * (2 * j2 + 1)) := by rw [Nat.mul_assoc]
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i1) h'
      exact hodd_ne_even k j2 j1 hcancel.symm
    · exact heq
    · exfalso
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have h' : 2 ^ i2 * (2 ^ (k + 1) * (2 * j1 + 1)) = 2 ^ i2 * (2 * j2 + 1) := by
        calc 2 ^ i2 * (2 ^ (k + 1) * (2 * j1 + 1))
            = (2 ^ i2 * 2 ^ (k + 1)) * (2 * j1 + 1) := by rw [← Nat.mul_assoc]
          _ = 2 ^ (i2 + (k + 1)) * (2 * j1 + 1) := by rw [← Nat.pow_add]
          _ = 2 ^ (i2 + k + 1) * (2 * j1 + 1) := by rw [← Nat.add_assoc]
          _ = 2 ^ i2 * (2 * j2 + 1) := h
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i2) h'
      exact hodd_ne_even k j1 j2 hcancel
  subst hi
  have hpos : 0 < 2 ^ i1 := Nat.two_pow_pos i1
  have hj := Nat.eq_of_mul_eq_mul_left hpos h
  exact ⟨rfl, by omega⟩

private def cwoCountableSum (F : Nat → CWO) : CWO where
  dom := fun n => ∃ i j, n = natEncode i j ∧ (F i).dom j
  r := fun m n =>
    ∃ i1 j1 i2 j2,
      m = natEncode i1 j1 ∧ n = natEncode i2 j2 ∧
      (F i1).dom j1 ∧ (F i2).dom j2 ∧
      (i1 < i2 ∨ (i1 = i2 ∧ (F i1).r j1 j2))
  r_dom := by
    rintro m n ⟨i1, j1, i2, j2, hm, hn, h1, h2, _⟩
    exact ⟨⟨i1, j1, hm, h1⟩, ⟨i2, j2, hn, h2⟩⟩
  irrefl := by
    rintro m ⟨i1, j1, i2, j2, hm1, hm2, _, _, hord⟩
    rcases natEncode_inj (hm1.symm.trans hm2) with ⟨rfl, rfl⟩
    rcases hord with hlt | ⟨_, hr⟩
    · exact Nat.lt_irrefl i1 hlt
    · exact (F i1).irrefl j1 hr
  trans := by
    rintro a b c ⟨i1, j1, i2, j2, ha, hb1, hd1, hd2, h12⟩
      ⟨i2', j2', i3, j3, hb2, hc, _, hd3, h23⟩
    rcases natEncode_inj (hb1.symm.trans hb2) with ⟨rfl, rfl⟩
    refine ⟨i1, j1, i3, j3, ha, hc, hd1, hd3, ?_⟩
    rcases h12 with hlt1 | ⟨rfl, hr1⟩
    · rcases h23 with hlt2 | ⟨rfl, _⟩
      · exact Or.inl (Nat.lt_trans hlt1 hlt2)
      · exact Or.inl hlt1
    · rcases h23 with hlt2 | ⟨rfl, hr2⟩
      · exact Or.inl hlt2
      · exact Or.inr ⟨rfl, (F i1).trans hr1 hr2⟩
  total := by
    rintro a b ⟨i1, j1, rfl, hd1⟩ ⟨i2, j2, rfl, hd2⟩
    rcases Nat.lt_trichotomy i1 i2 with hlt | rfl | hgt
    · exact Or.inl ⟨i1, j1, i2, j2, rfl, rfl, hd1, hd2, Or.inl hlt⟩
    · rcases (F i1).total j1 j2 hd1 hd2 with hr | rfl | hr
      · exact Or.inl ⟨i1, j1, i1, j2, rfl, rfl, hd1, hd2, Or.inr ⟨rfl, hr⟩⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i1, j2, i1, j1, rfl, rfl, hd2, hd1, Or.inr ⟨rfl, hr⟩⟩)
    · exact Or.inr (Or.inr ⟨i2, j2, i1, j1, rfl, rfl, hd2, hd1, Or.inl hgt⟩)
  wf := by
    let rel : Nat → Nat → Prop := fun m n =>
      ∃ i1 j1 i2 j2,
        m = natEncode i1 j1 ∧ n = natEncode i2 j2 ∧
        (F i1).dom j1 ∧ (F i2).dom j2 ∧
        (i1 < i2 ∨ (i1 = i2 ∧ (F i1).r j1 j2))
    have hacc_ij : ∀ i, ∀ j, Acc rel (natEncode i j) := by
      intro i
      exact Nat.strongRecOn i fun i ih_i j =>
        (F i).wf.induction j fun j ih_j =>
          Acc.intro (natEncode i j) fun m hm => by
            rcases hm with ⟨i1, j1, i2, j2, rfl, h2, _, _, hord⟩
            rcases natEncode_inj h2 with ⟨rfl, rfl⟩
            rcases hord with hlt | ⟨rfl, hr⟩
            · exact ih_i i1 hlt j1
            · exact ih_j j1 hr
    refine ⟨fun n => Acc.intro n fun m hm => ?_⟩
    rcases hm with ⟨i1, j1, _, _, rfl, _, _, _, _⟩
    exact hacc_ij i1 j1

private theorem cwo_le_countableSum (F : Nat → CWO) (i : Nat) :
    CWOLt (F i) (cwoCountableSum F) ∨ CWOIso (F i) (cwoCountableSum F) :=
  cwo_le_of_emb (fun j => natEncode i j)
    (fun j hj => ⟨i, j, rfl, hj⟩)
    (fun j1 j2 hr => ⟨i, j1, i, j2, rfl, rfl, ((F i).r_dom hr).1, ((F i).r_dom hr).2,
      Or.inr ⟨rfl, hr⟩⟩)

private def cwoSetoid : Setoid CWO where
  r := CWOIso
  iseqv := ⟨cwoIso_refl, cwoIso_symm, cwoIso_trans⟩

private def Omega1Idx : Type := Quotient cwoSetoid

private def omega1Lt : Omega1Idx → Omega1Idx → Prop :=
  Quotient.lift₂ CWOLt fun _ _ _ _ h1 h2 =>
    propext ⟨cwoLt_respects h1 h2, cwoLt_respects (cwoIso_symm h1) (cwoIso_symm h2)⟩

private noncomputable def quotOut (x : Omega1Idx) : CWO :=
  Classical.choose (Quotient.exists_rep x)

private theorem quotOut_eq (x : Omega1Idx) : Quotient.mk cwoSetoid (quotOut x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

private theorem omega1Lt_trichotomous (x y : Omega1Idx) :
    omega1Lt x y ∨ x = y ∨ omega1Lt y x := by
  induction x using Quotient.ind with
  | _ A =>
    induction y using Quotient.ind with
    | _ B =>
      rcases cwo_compare A B with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Quotient.sound h))
      · exact Or.inr (Or.inr h)

private theorem omega1Lt_wf : WellFounded omega1Lt := by
  refine ⟨fun x => ?_⟩
  induction x using Quotient.ind with
  | _ A =>
    exact cwoLt_wf.induction (C := fun B => Acc omega1Lt (Quotient.mk cwoSetoid B)) A
      fun B ih => Acc.intro (Quotient.mk cwoSetoid B) fun y hy => by
        induction y using Quotient.ind with
        | _ C => exact ih C hy

private def omega1 : UncountableRegular where
  Idx := Omega1Idx
  lt := omega1Lt
  zero := Quotient.mk cwoSetoid cwoZero
  lt_irrefl := fun x => by
    induction x using Quotient.ind with
    | _ A => exact cwo_not_lt_self A
  lt_trans := fun {x y z} => by
    induction x using Quotient.ind with
    | _ A =>
      induction y using Quotient.ind with
      | _ B =>
        induction z using Quotient.ind with
        | _ C => exact cwoLt_trans
  lt_trichotomous := omega1Lt_trichotomous
  wf := omega1Lt_wf
  zero_le := fun x => by
    induction x using Quotient.ind with
    | _ A =>
      by_cases hne : ∃ a, A.dom a
      · right
        rcases wf_min A.wf hne with ⟨a0, ha0, hmin⟩
        refine ⟨a0, ha0, id, fun _ h => False.elim h,
          fun b hb => False.elim (hmin b hb (A.r_dom hb).1),
          fun _ _ h _ => False.elim h⟩
      · left
        exact Quotient.sound ⟨id, fun a ha => False.elim (hne ⟨a, ha⟩),
          fun _ h => False.elim h, fun a _ ha _ => False.elim (hne ⟨a, ha⟩)⟩
  no_max := fun x => by
    induction x using Quotient.ind with
    | _ A => exact ⟨Quotient.mk cwoSetoid (cwoSucc A), cwoLt_succ A⟩
  has_sup := fun P _ ⟨b, hb⟩ => by
    let UB : Omega1Idx → Prop := fun u => ∀ x, P x → omega1Lt x u ∨ x = u
    have hne_ub : ∃ u, UB u := ⟨b, fun x hx => Or.inl (hb x hx)⟩
    rcases wf_min omega1Lt_wf hne_ub with ⟨s, hs, hmin⟩
    refine ⟨s, hs, fun u hu => ?_⟩
    rcases omega1Lt_trichotomous s u with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hmin u h hu)
  omega_bounded := fun f => by
    let F : Nat → CWO := fun n => quotOut (f n)
    refine ⟨Quotient.mk cwoSetoid (cwoSucc (cwoCountableSum F)), fun n => ?_⟩
    have hrep : f n = Quotient.mk cwoSetoid (F n) := (quotOut_eq (f n)).symm
    rw [hrep]
    rcases cwo_le_countableSum F n with hlt | hiso
    · exact cwoLt_trans hlt (cwoLt_succ (cwoCountableSum F))
    · exact cwoLt_respects (cwoIso_symm hiso) (cwoIso_refl _) (cwoLt_succ (cwoCountableSum F))
  regular := fun δ f => by
    let D : CWO := quotOut δ
    have hD : δ = Quotient.mk cwoSetoid D := (quotOut_eq δ).symm
    let G : Nat → CWO := fun n =>
      if D.dom n then quotOut (f (Quotient.mk cwoSetoid (cwoInitSeg D n))) else cwoZero
    refine ⟨Quotient.mk cwoSetoid (cwoSucc (cwoCountableSum G)), fun γ hγ => ?_⟩
    rw [hD] at hγ
    have hγ' : CWOLt (quotOut γ) D := by
      have := hγ
      rw [← quotOut_eq γ] at this
      exact this
    rcases hγ' with ⟨n, hn, hiso⟩
    have hγ_eq : γ = Quotient.mk cwoSetoid (cwoInitSeg D n) :=
      (quotOut_eq γ).symm.trans (Quotient.sound hiso)
    have hG_eq : f γ = Quotient.mk cwoSetoid (G n) := by
      rw [hγ_eq]
      dsimp [G]
      rw [if_pos hn]
      exact (quotOut_eq _).symm
    rw [hG_eq]
    rcases cwo_le_countableSum G n with hlt | hisoG
    · exact cwoLt_trans hlt (cwoLt_succ (cwoCountableSum G))
    · exact cwoLt_respects (cwoIso_symm hisoG) (cwoIso_refl _) (cwoLt_succ (cwoCountableSum G))

/-! ## Section 6: Assembly of `main` -/

private theorem main_proof : type_of% @OMA.S_mo_319445.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K
    exact ⟨club_inter K, diagInter_isClub K⟩
  · intro K hK
    exact ⟨pi11_isReg_stationary K hK, pi11_mahloOp K hK⟩
  · intro K hK
    exact ⟨pi11_mahloIter K hK, pi11_diag_mahlo K hK⟩
  · intro K F hF O M hM a
    exact mahloTower_mem K F hF O M hM a
  · intro K hK n
    exact strict_separation K hK n
  · exact ⟨omega1⟩

end OMA.P_mo_319445

theorem OMA.solution : type_of% @OMA.S_mo_319445.main := OMA.P_mo_319445.main_proof
