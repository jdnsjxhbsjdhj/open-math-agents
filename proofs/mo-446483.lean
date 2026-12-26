import OMAStatements.S_mo_446483

/-!
# Proof of `OMA.S_mo_446483.main` (MathOverflow 446483)

We construct an explicit first-order sentence `targetSentence` in `setPredLang` (`{∈, A}`)
and prove in ZFC (using only standard Lean axioms) that `openGamePayoff omega2 targetSentence`
is not determined.

## Overview of the Proof

1. **Ordinal & Cardinal preliminaries**: properties of `ω`, `ω₁`, `ω₂`, limit-of-limit
   ordinals, `IsEvenOrdinal`, and the unique decomposition `β = l + n` (`l` zero or limit).
2. **Relative constructible hierarchy `L_α[A]`**: transitivity, monotonicity, `rank < α`,
   membership of all ordinals `< κ`, closure under Kuratowski pairs and finite subsets at
   limit levels `κ`.
3. **First-order sentence `targetSentence`**: using a clean free-variable combinator layer
   over `FirstOrder.Language.Formula`, we express that `dom(A) = γ + ω + ω + ω` for a
   limit-of-limit ordinal `γ < ω₂`, and that:
   * during `[γ, γ + ω)`, the two players produce a valid play of the binary-coded
     perfect-set game whose resulting real `y_γ` belongs to the set `X_γ` of reals encoded
     by Player 1's moves on limit blocks before `γ`;
   * letting `z_γ` be the real written by Player 2 during `[γ + ω, γ + ω + ω)` (coding a
     Player 1 strategy `σ_{z_γ}` in the perfect-set game) and `b_γ` be the real written by
     Player 1 during `[γ + ω + ω, γ + ω + ω + ω)`, either `σ_{z_γ}` stalls against `b_γ`
     or its output real does not belong to `X_γ`.
4. **Perfect-set game lemmas & Bernstein set**:
   * Every always-valid Player 1 strategy in the perfect-set game has output set of
     cardinality `2^ℵ₀`.
   * Every set of reals for which Player 2 has a winning strategy in the perfect-set game
     is countable.
   * By transfinite recursion of length `(2^ℵ₀).ord`, there is a Bernstein-type subset
     `B ⊆ 2^ℕ` of size `2^ℵ₀ ≥ ℵ₁` containing the range of no always-valid Player 1 strategy.
5. **Undeterminacy**:
   * Given any Player 1 strategy `σ`, at each limit-of-limit `γ < ω₂` Player 2 either beats
     the induced strategy `σ_p` during `[γ, γ + ω)` (if it is not winning for `X_γ`) or writes
     the code of `σ_p` during `[γ + ω, γ + ω + ω)` (if it is winning for `X_γ`), preventing
     Player 1 from winning at every `α < ω₂`.
   * Given any Player 2 strategy `τ`, Player 1 encodes an uncountable subset `X ⊆ B` before
     `ω₁`, defeats `τ`'s induced strategy on `[ω₁, ω₁ + ω)` (possible since `X` is uncountable),
     and then writes a counterexample `b` against `τ`'s strategy code `z` during
     `[ω₁ + ω + ω, ω₁ + ω + ω + ω)` (possible since `X ⊆ B`), winning at `ω₁ + ω + ω + ω < ω₂`.
-/

namespace MO446483Proof

open OMA.S_mo_446483 FirstOrder

/-! ### Section 1: Ordinal and Cardinal Preliminaries -/

noncomputable def omega1 : Ordinal.{0} := (Cardinal.aleph 1).ord

private lemma aleph0_le_aleph1 : Cardinal.aleph0 ≤ Cardinal.aleph (1 : Ordinal.{0}) :=
  le_of_lt (Cardinal.aleph0_lt_aleph.2 zero_lt_one)

private lemma aleph0_le_aleph2 : Cardinal.aleph0 ≤ Cardinal.aleph (2 : Ordinal.{0}) :=
  le_of_lt (Cardinal.aleph0_lt_aleph.2 (by norm_num))

private lemma aleph1_lt_aleph2 :
    Cardinal.aleph (1 : Ordinal.{0}) < Cardinal.aleph (2 : Ordinal.{0}) :=
  Cardinal.aleph_lt_aleph.2 (by norm_num)

private lemma isSuccLimit_omega1 : Order.IsSuccLimit omega1 :=
  Cardinal.isSuccLimit_ord aleph0_le_aleph1

private lemma isSuccLimit_omega2 : Order.IsSuccLimit omega2 :=
  Cardinal.isSuccLimit_ord aleph0_le_aleph2

private lemma omega0_lt_omega1 : Ordinal.omega0 < omega1 := by
  rw [omega1, Cardinal.lt_ord, Ordinal.card_omega0]
  exact Cardinal.aleph0_lt_aleph.2 zero_lt_one

private lemma omega1_lt_omega2 : omega1 < omega2 :=
  Cardinal.ord_lt_ord.2 aleph1_lt_aleph2

private lemma omega0_lt_omega2 : Ordinal.omega0 < omega2 :=
  lt_trans omega0_lt_omega1 omega1_lt_omega2

private lemma add_lt_omega1 {α β : Ordinal.{0}} (hα : α < omega1) (hβ : β < omega1) :
    α + β < omega1 :=
  Ordinal.isPrincipal_add_ord aleph0_le_aleph1 hα hβ

private lemma add_lt_omega2 {α β : Ordinal.{0}} (hα : α < omega2) (hβ : β < omega2) :
    α + β < omega2 :=
  Ordinal.isPrincipal_add_ord aleph0_le_aleph2 hα hβ

private lemma mul_lt_omega1 {α β : Ordinal.{0}} (hα : α < omega1) (hβ : β < omega1) :
    α * β < omega1 :=
  Ordinal.isPrincipal_mul_ord aleph0_le_aleph1 hα hβ

private lemma nat_lt_omega0 (n : ℕ) : (n : Ordinal.{0}) < Ordinal.omega0 :=
  Ordinal.natCast_lt_omega0 n

private lemma add_nat_lt_of_lt_limit {κ α : Ordinal.{0}} (hκ : Order.IsSuccLimit κ)
    (hα : α < κ) (n : ℕ) : α + (n : Ordinal.{0}) < κ := by
  induction n with
  | zero => simpa using hα
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact hκ.succ_lt ih

private lemma add_omega0_lt_omega2 {α : Ordinal.{0}} (hα : α < omega2) :
    α + Ordinal.omega0 < omega2 :=
  add_lt_omega2 hα omega0_lt_omega2

/-- `γ` is a nonzero limit of limit ordinals. -/
def IsLimOfLim (γ : Ordinal.{0}) : Prop :=
  0 < γ ∧ ∀ β < γ, ∃ l < γ, β < l ∧ Order.IsSuccLimit l

private lemma isLimOfLim_isSuccLimit {γ : Ordinal.{0}} (h : IsLimOfLim γ) :
    Order.IsSuccLimit γ := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt h.1, ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro β hβ
  obtain ⟨l, hlγ, hβl, hl⟩ := h.2 β hβ
  exact lt_trans (hl.succ_lt hβl) hlγ

private lemma isSuccLimit_add_omega0 (γ : Ordinal.{0}) :
    Order.IsSuccLimit (γ + Ordinal.omega0) :=
  Ordinal.isSuccLimit_add γ Ordinal.isSuccLimit_omega0

private lemma isLimOfLim_omega1 : IsLimOfLim omega1 := by
  refine ⟨lt_trans Ordinal.omega0_pos omega0_lt_omega1, fun β hβ => ?_⟩
  refine ⟨β + Ordinal.omega0, add_lt_omega1 hβ omega0_lt_omega1, ?_, isSuccLimit_add_omega0 β⟩
  exact lt_add_of_pos_right β Ordinal.omega0_pos

private lemma nextLim_iff {γ l : Ordinal.{0}} :
    (Order.IsSuccLimit l ∧ γ < l ∧ ∀ y, Order.IsSuccLimit y → γ < y → ¬ y < l) ↔
      l = γ + Ordinal.omega0 := by
  constructor
  · rintro ⟨hl, hγl, hmin⟩
    have hle : γ + Ordinal.omega0 ≤ l := by
      rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
      intro a ha
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
      exact le_of_lt (add_nat_lt_of_lt_limit hl hγl n)
    have hge : ¬ γ + Ordinal.omega0 < l :=
      hmin (γ + Ordinal.omega0) (isSuccLimit_add_omega0 γ)
        (lt_add_of_pos_right γ Ordinal.omega0_pos)
    exact le_antisymm (not_lt.1 hge) hle
  · rintro rfl
    refine ⟨isSuccLimit_add_omega0 γ, lt_add_of_pos_right γ Ordinal.omega0_pos, ?_⟩
    intro y hy hγy
    rw [not_lt, Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
    intro a ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact le_of_lt (add_nat_lt_of_lt_limit hy hγy n)

private lemma not_isLimOfLim_add_omega0 (γ : Ordinal.{0}) :
    ¬ IsLimOfLim (γ + Ordinal.omega0) := by
  intro h
  obtain ⟨l, hlt, hγl, hl⟩ := h.2 γ (lt_add_of_pos_right γ Ordinal.omega0_pos)
  exact ((nextLim_iff.2 rfl).2.2 l hl hγl) hlt

private lemma limOfLim_add_omega0_lt {γ₁ γ₂ : Ordinal.{0}}
    (h₂ : IsLimOfLim γ₂) (hlt : γ₁ < γ₂) :
    γ₁ + Ordinal.omega0 < γ₂ := by
  obtain ⟨l, hlγ₂, hγ₁l, hl⟩ := h₂.2 γ₁ hlt
  have hle : γ₁ + Ordinal.omega0 ≤ l := by
    rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
    intro a ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact le_of_lt (add_nat_lt_of_lt_limit hl hγ₁l n)
  exact lt_of_le_of_lt hle hlγ₂

private lemma limOfLim_add_three_omega0_lt {γ₁ γ₂ : Ordinal.{0}}
    (h₂ : IsLimOfLim γ₂) (hlt : γ₁ < γ₂) :
    γ₁ + Ordinal.omega0 + Ordinal.omega0 + Ordinal.omega0 < γ₂ :=
  limOfLim_add_omega0_lt h₂ (limOfLim_add_omega0_lt h₂ (limOfLim_add_omega0_lt h₂ hlt))

private lemma isLimOfLim_add_omega0_inj {γ₁ γ₂ : Ordinal.{0}}
    (h₁ : IsLimOfLim γ₁) (h₂ : IsLimOfLim γ₂)
    (heq : γ₁ + Ordinal.omega0 = γ₂ + Ordinal.omega0) : γ₁ = γ₂ := by
  rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
  · have h := limOfLim_add_omega0_lt h₂ hlt
    exact (not_lt.2 (le_of_lt (lt_add_of_pos_right γ₂ Ordinal.omega0_pos)) (heq ▸ h)).elim
  · rfl
  · have h := limOfLim_add_omega0_lt h₁ hgt
    exact (not_lt.2 (le_of_lt (lt_add_of_pos_right γ₁ Ordinal.omega0_pos)) (heq.symm ▸ h)).elim

private lemma omega0_dvd_of_isSuccPrelimit {l : Ordinal.{0}} (hl : Order.IsSuccPrelimit l) :
    Ordinal.omega0 ∣ l :=
  Ordinal.isSuccPrelimit_iff_omega0_dvd.1 hl

private lemma mod_omega0_add_nat {l : Ordinal.{0}} (hl : Order.IsSuccPrelimit l) (n : ℕ) :
    (l + (n : Ordinal.{0})) % Ordinal.omega0 = (n : Ordinal.{0}) := by
  obtain ⟨q, rfl⟩ := omega0_dvd_of_isSuccPrelimit hl
  rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (nat_lt_omega0 n)]

private lemma div_omega0_add_nat {l : Ordinal.{0}} (hl : Order.IsSuccPrelimit l) (n : ℕ) :
    (l + (n : Ordinal.{0})) / Ordinal.omega0 = l / Ordinal.omega0 := by
  obtain ⟨q, rfl⟩ := omega0_dvd_of_isSuccPrelimit hl
  rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
      Ordinal.div_eq_zero_of_lt (nat_lt_omega0 n), add_zero,
      Ordinal.mul_div_cancel _ Ordinal.omega0_ne_zero]

private lemma isEvenOrdinal_add_nat_iff {l : Ordinal.{0}} (hl : Order.IsSuccPrelimit l) (n : ℕ) :
    IsEvenOrdinal (l + (n : Ordinal.{0})) ↔ Even n := by
  unfold IsEvenOrdinal
  rw [mod_omega0_add_nat hl n]
  constructor
  · rintro ⟨m, hm, hme⟩
    have hmn : m = n := Nat.cast_injective hm.symm
    exact hmn ▸ hme
  · intro hn
    exact ⟨n, rfl, hn⟩

private lemma ordinal_decomp_omega0 (β : Ordinal.{0}) :
    ∃ (l : Ordinal.{0}) (n : ℕ), Order.IsSuccPrelimit l ∧ β = l + (n : Ordinal.{0}) := by
  have hlt : β % Ordinal.omega0 < Ordinal.omega0 := Ordinal.mod_lt β Ordinal.omega0_ne_zero
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hlt
  refine ⟨Ordinal.omega0 * (β / Ordinal.omega0), n, ?_, ?_⟩
  · exact Ordinal.isSuccPrelimit_iff_omega0_dvd.2 (dvd_mul_right _ _)
  · rw [← hn, Ordinal.div_add_mod]

private lemma ordinal_decomp_unique {l₁ l₂ : Ordinal.{0}} {n₁ n₂ : ℕ}
    (hl₁ : Order.IsSuccPrelimit l₁) (hl₂ : Order.IsSuccPrelimit l₂)
    (heq : l₁ + (n₁ : Ordinal.{0}) = l₂ + (n₂ : Ordinal.{0})) :
    l₁ = l₂ ∧ n₁ = n₂ := by
  have hmod : (n₁ : Ordinal.{0}) = (n₂ : Ordinal.{0}) := by
    rw [← mod_omega0_add_nat hl₁ n₁, heq, mod_omega0_add_nat hl₂ n₂]
  have hn : n₁ = n₂ := Nat.cast_injective hmod
  subst hn
  have hdiv : l₁ / Ordinal.omega0 = l₂ / Ordinal.omega0 := by
    rw [← div_omega0_add_nat hl₁ n₁, heq, div_omega0_add_nat hl₂ n₁]
  obtain ⟨q₁, rfl⟩ := omega0_dvd_of_isSuccPrelimit hl₁
  obtain ⟨q₂, rfl⟩ := omega0_dvd_of_isSuccPrelimit hl₂
  simp only [Ordinal.mul_div_cancel _ Ordinal.omega0_ne_zero] at hdiv
  exact ⟨congrArg (Ordinal.omega0 * ·) hdiv, rfl⟩

private lemma isSuccPrelimit_of_isSuccLimit {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) :
    Order.IsSuccPrelimit l :=
  hl.isSuccPrelimit

/-! ### Section 2: First-Order Formula Combinators -/

abbrev F (n : ℕ) := setPredLang.Formula (Fin n)

private def tv {n : ℕ} (i : Fin n) : setPredLang.Term (Fin n) :=
  Language.Term.var i

private def fEq {n : ℕ} (i j : Fin n) : F n :=
  (tv i).equal (tv j)

private def fMem {n : ℕ} (i j : Fin n) : F n :=
  Language.Relations.formula SetPredRel.mem ![tv i, tv j]

private def fPred {n : ℕ} (i : Fin n) : F n :=
  Language.Relations.formula SetPredRel.pred ![tv i]

private def exLast {n : ℕ} (φ : F (n + 1)) : F n :=
  (Language.BoundedFormula.relabel
    (Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i => Sum.inl i)) φ).ex

private def allLast {n : ℕ} (φ : F (n + 1)) : F n :=
  (Language.BoundedFormula.relabel
    (Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i => Sum.inl i)) φ).all

private def toSentence (φ : F 0) : setPredLang.Sentence :=
  φ.relabel Fin.elim0

section CombinatorSemantics

variable {M : Type*} [setPredLang.Structure M]

@[simp]
private lemma realize_fEq {n : ℕ} (i j : Fin n) (v : Fin n → M) :
    (fEq i j).Realize v ↔ v i = v j := by
  simp [fEq, tv]

private lemma snoc_apply_fin {α : Type*} {n : ℕ} (v : Fin n → α) (x : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) v x i = if h : i.1 < n then v ⟨i.1, h⟩ else x := by
  by_cases h : i.1 < n
  · rw [dif_pos h]
    simpa using Fin.snoc_castSucc (α := fun _ => α) x v ⟨i.1, h⟩
  · rw [dif_neg h]
    have hi : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hi, Fin.snoc_last]

private lemma fin_mk_0 {n : ℕ} (h : 0 < n + 1) : (⟨0, h⟩ : Fin (n + 1)) = 0 := rfl
private lemma fin_mk_1 {n : ℕ} (h : 1 < n + 2) : (⟨1, h⟩ : Fin (n + 2)) = 1 := rfl
private lemma fin_mk_2 {n : ℕ} (h : 2 < n + 3) : (⟨2, h⟩ : Fin (n + 3)) = 2 := rfl
private lemma fin_mk_3 {n : ℕ} (h : 3 < n + 4) : (⟨3, h⟩ : Fin (n + 4)) = 3 := rfl
private lemma fin_mk_4 {n : ℕ} (h : 4 < n + 5) : (⟨4, h⟩ : Fin (n + 5)) = 4 := rfl
private lemma fin_mk_5 {n : ℕ} (h : 5 < n + 6) : (⟨5, h⟩ : Fin (n + 6)) = 5 := rfl
private lemma fin_mk_6 {n : ℕ} (h : 6 < n + 7) : (⟨6, h⟩ : Fin (n + 7)) = 6 := rfl
private lemma fin_mk_7 {n : ℕ} (h : 7 < n + 8) : (⟨7, h⟩ : Fin (n + 8)) = 7 := rfl
private lemma fin_mk_8 {n : ℕ} (h : 8 < n + 9) : (⟨8, h⟩ : Fin (n + 9)) = 8 := rfl
private lemma fin_mk_9 {n : ℕ} (h : 9 < n + 10) : (⟨9, h⟩ : Fin (n + 10)) = 9 := rfl
private lemma fin_mk_10 {n : ℕ} (h : 10 < n + 11) : (⟨10, h⟩ : Fin (n + 11)) = 10 := rfl

private lemma ord_add_lt_add_left {b c : Ordinal.{0}} (h : b < c) (a : Ordinal.{0}) :
    a + b < a + c :=
  (add_lt_add_iff_left a).2 h

@[simp]
private lemma realize_fMem {M A : ZFSet.{0}} {n : ℕ} (i j : Fin n)
    (v : Fin n → { x : ZFSet.{0} // x ∈ M }) :
    @Language.Formula.Realize setPredLang { x : ZFSet.{0} // x ∈ M } (zfStruct M A) _ (fMem i j) v ↔
      (v i : ZFSet.{0}) ∈ (v j : ZFSet.{0}) :=
  Iff.rfl

@[simp]
private lemma realize_fPred {M A : ZFSet.{0}} {n : ℕ} (i : Fin n)
    (v : Fin n → { x : ZFSet.{0} // x ∈ M }) :
    @Language.Formula.Realize setPredLang { x : ZFSet.{0} // x ∈ M } (zfStruct M A) _ (fPred i) v ↔
      (v i : ZFSet.{0}) ∈ A :=
  Iff.rfl

@[simp]
private lemma realize_exLast {n : ℕ} (φ : F (n + 1)) (v : Fin n → M) :
    (exLast φ).Realize v ↔ ∃ a : M, φ.Realize (Fin.snoc v a) := by
  simp only [exLast, Language.Formula.Realize, Language.BoundedFormula.realize_ex,
    Language.BoundedFormula.realize_relabel]
  refine exists_congr fun a => ?_
  have hcomp :
      (Sum.elim v (Fin.snoc (default : Fin 0 → M) a) ∘
        Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i : Fin n => Sum.inl i)) =
      Fin.snoc v a := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc]
    · intro j; simp [Fin.snoc]
  have hnil : (Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1) = (default : Fin 0 → M) := by
    funext i; exact Fin.elim0 i
  change Language.BoundedFormula.Realize φ
      (Sum.elim v (Fin.snoc (default : Fin 0 → M) a) ∘
        Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i : Fin n => Sum.inl i))
      (Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1) ↔
    Language.BoundedFormula.Realize φ (Fin.snoc v a) default
  rw [hcomp, hnil]

@[simp]
private lemma realize_allLast {n : ℕ} (φ : F (n + 1)) (v : Fin n → M) :
    (allLast φ).Realize v ↔ ∀ a : M, φ.Realize (Fin.snoc v a) := by
  simp only [allLast, Language.Formula.Realize, Language.BoundedFormula.realize_all,
    Language.BoundedFormula.realize_relabel]
  refine forall_congr' fun a => ?_
  have hcomp :
      (Sum.elim v (Fin.snoc (default : Fin 0 → M) a) ∘
        Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i : Fin n => Sum.inl i)) =
      Fin.snoc v a := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc]
    · intro j; simp [Fin.snoc]
  have hnil : (Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1) = (default : Fin 0 → M) := by
    funext i; exact Fin.elim0 i
  change Language.BoundedFormula.Realize φ
      (Sum.elim v (Fin.snoc (default : Fin 0 → M) a) ∘
        Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i : Fin n => Sum.inl i))
      (Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1) ↔
    Language.BoundedFormula.Realize φ (Fin.snoc v a) default
  rw [hcomp, hnil]

@[simp]
private lemma realize_toSentence (M : Type*) [setPredLang.Structure M] (φ : F 0) :
    (toSentence φ).Realize M ↔ φ.Realize (Fin.elim0 : Fin 0 → M) := by
  simp only [toSentence, Language.Sentence.Realize, Language.Formula.realize_relabel]
  have h : ((default : Empty → M) ∘ Fin.elim0) = (Fin.elim0 : Fin 0 → M) := by
    funext i; exact Fin.elim0 i
  rw [h]

end CombinatorSemantics

/-! ### Section 3: Basic Formulas and Properties of `constructible A α` -/

/-- `x₀` is transitive. -/
private def fIsTrans : F 1 :=
  allLast (fMem 1 0 ⟹ allLast (fMem 2 1 ⟹ fMem 2 0))

/-- `x₀` is a von Neumann ordinal (`ZFSet.IsOrdinal`). -/
private def fIsOrd : F 1 :=
  fIsTrans ⊓
    allLast (fMem 1 0 ⟹
      allLast (fMem 2 1 ⟹
        allLast (fMem 3 2 ⟹ fMem 3 1)))

private lemma realize_fIsTrans {M A : ZFSet.{0}} (hM : M.IsTransitive)
    (v : Fin 1 → { x : ZFSet.{0} // x ∈ M }) :
    @Language.Formula.Realize setPredLang { x : ZFSet.{0} // x ∈ M } (zfStruct M A) _ fIsTrans v ↔
      (v 0 : ZFSet.{0}).IsTransitive := by
  letI := zfStruct M A
  simp only [fIsTrans, realize_allLast, Language.Formula.realize_imp, realize_fMem]
  constructor
  · intro h y hy z hz
    have hyM : y ∈ M := hM.mem_trans hy (v 0).2
    have hzM : z ∈ M := hM.mem_trans hz hyM
    exact h ⟨y, hyM⟩ hy ⟨z, hzM⟩ hz
  · intro h y hy z hz
    exact h y.1 hy hz

private lemma realize_fIsOrd {M A : ZFSet.{0}} (hM : M.IsTransitive)
    (v : Fin 1 → { x : ZFSet.{0} // x ∈ M }) :
    @Language.Formula.Realize setPredLang { x : ZFSet.{0} // x ∈ M } (zfStruct M A) _ fIsOrd v ↔
      (v 0 : ZFSet.{0}).IsOrdinal := by
  letI := zfStruct M A
  simp only [fIsOrd, Language.Formula.realize_inf, realize_fIsTrans hM,
    realize_allLast, Language.Formula.realize_imp, realize_fMem]
  constructor
  · rintro ⟨ht, hm⟩
    refine ⟨ht, fun {y z w} hyz hzw hwx => ?_⟩
    have hwM : w ∈ M := hM.mem_trans hwx (v 0).2
    have hzM : z ∈ M := hM.mem_trans hzw hwM
    have hyM : y ∈ M := hM.mem_trans hyz hzM
    exact hm ⟨w, hwM⟩ hwx ⟨z, hzM⟩ hzw ⟨y, hyM⟩ hyz
  · intro h
    exact ⟨h.isTransitive, fun w hwx z hzw y hyz => h.mem_trans' hyz hzw hwx⟩

private lemma defPowerset_subset_powerset (M A : ZFSet.{0}) :
    defPowerset M A ⊆ M.powerset := by
  intro S hS
  exact (ZFSet.mem_sep.1 hS).1

private lemma mem_defPowerset_of_mem {M A x : ZFSet.{0}} (hM : M.IsTransitive) (hx : x ∈ M) :
    x ∈ defPowerset M A := by
  rw [defPowerset, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨hM.subset_of_mem hx, ?_⟩
  · letI := zfStruct M A
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    refine ⟨Language.Relations.formula SetPredRel.mem
      ![Language.Term.var (Sum.inr (0 : Fin 1)),
        Language.Term.var (Sum.inl (⟨⟨x, hx⟩, Set.mem_univ _⟩))], ?_⟩
    ext v
    simp only [Set.mem_setOf_eq, Language.Formula.realize_rel]
    rfl

private lemma defPowerset_isTransitive {M A : ZFSet.{0}} (hM : M.IsTransitive) :
    (defPowerset M A).IsTransitive := by
  intro S hS y hy
  have hSM : S ⊆ M := ZFSet.mem_powerset.1 (defPowerset_subset_powerset M A hS)
  exact mem_defPowerset_of_mem hM (hSM hy)

private lemma constructible_zero (A : ZFSet.{0}) : constructible A 0 = ∅ := by
  simp [constructible]

private lemma constructible_add_one (A : ZFSet.{0}) (α : Ordinal.{0}) :
    constructible A (α + 1) = defPowerset (constructible A α) A := by
  simp [constructible, Ordinal.limitRecOn_add_one]

private lemma constructible_limit (A : ZFSet.{0}) {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) :
    constructible A l = ZFSet.iUnion (fun β : Set.Iio l => constructible A β.1) := by
  simp [constructible, Ordinal.limitRecOn_limit _ _ _ _ hl]

private lemma constructible_isTransitive (A : ZFSet.{0}) (α : Ordinal.{0}) :
    (constructible A α).IsTransitive := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · rw [constructible_zero]; exact ZFSet.isTransitive_empty
  · intro β ih
    rw [constructible_add_one]
    exact defPowerset_isTransitive ih
  · intro l hl ih
    rw [constructible_limit A hl]
    exact ZFSet.IsTransitive.iUnion (fun β => ih β.1 β.2)

private lemma constructible_mono (A : ZFSet.{0}) {α β : Ordinal.{0}} (h : α ≤ β) :
    constructible A α ⊆ constructible A β := by
  revert h
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro h
    have h0 : α = 0 := le_antisymm h (bot_le)
    subst h0; exact subset_rfl
  | add_one γ ih =>
    intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · have hle : α ≤ γ := Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using hlt)
      intro x hx
      rw [constructible_add_one]
      exact mem_defPowerset_of_mem (constructible_isTransitive A γ) (ih hle hx)
    · exact subset_rfl
  | limit l hl ih =>
    intro h
    rcases lt_or_eq_of_le h with hlt | rfl
    · intro x hx
      rw [constructible_limit A hl, ZFSet.mem_iUnion]
      exact ⟨⟨α, hlt⟩, hx⟩
    · exact subset_rfl

private lemma rank_lt_of_mem_constructible {A : ZFSet.{0}} {α : Ordinal.{0}} :
    ∀ {x : ZFSet.{0}}, x ∈ constructible A α → x.rank < α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro x hx
    rw [constructible_zero] at hx
    exact (ZFSet.notMem_empty x hx).elim
  | add_one γ ih =>
    intro x hx
    rw [constructible_add_one] at hx
    have hxsub : x ⊆ constructible A γ := ZFSet.mem_powerset.1 (defPowerset_subset_powerset _ _ hx)
    have hle : x.rank ≤ γ := ZFSet.rank_le_iff.2 (fun y hy => ih (hxsub hy))
    exact Order.lt_succ_of_le hle
  | limit l hl ih =>
    intro x hx
    rw [constructible_limit A hl, ZFSet.mem_iUnion] at hx
    obtain ⟨⟨β, hβl⟩, hxβ⟩ := hx
    exact lt_trans (ih β hβl hxβ) hβl

private lemma toZFSet_mem_constructible_succ (A : ZFSet.{0}) (α : Ordinal.{0}) :
    α.toZFSet ∈ constructible A (α + 1) := by
  induction α using Ordinal.induction with
  | h α ih =>
    rw [constructible_add_one, defPowerset, ZFSet.mem_sep, ZFSet.mem_powerset]
    have hsub : α.toZFSet ⊆ constructible A α := by
      intro x hx
      obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      have hsucc : β + 1 ≤ α := Order.succ_le_of_lt hβα
      exact constructible_mono A hsucc (ih β hβα)
    refine ⟨hsub, ?_⟩
    letI := zfStruct (constructible A α) A
    have hdef :
        (Set.univ : Set { x : ZFSet.{0} // x ∈ constructible A α }).Definable setPredLang
          { v : Fin 1 → { x : ZFSet.{0} // x ∈ constructible A α } |
            (v 0 : ZFSet.{0}) ∈ α.toZFSet } := by
      rw [Set.definable_iff_exists_formula_sum]
      refine ⟨fIsOrd.relabel Sum.inr, ?_⟩
      ext v
      simp only [Set.mem_setOf_eq, Language.Formula.realize_relabel]
      have hcomp :
          (Sum.elim (fun y : (Set.univ : Set { x : ZFSet.{0} // x ∈ constructible A α }) => y.1) v ∘
            Sum.inr) = v := rfl
      rw [hcomp, realize_fIsOrd (constructible_isTransitive A α)]
      constructor
      · intro hmem
        obtain ⟨β, _, hβ⟩ := Ordinal.mem_toZFSet_iff.1 hmem
        exact hβ ▸ ZFSet.isOrdinal_toZFSet β
      · intro hord
        have hrank : (v 0 : ZFSet.{0}).rank < α := rank_lt_of_mem_constructible (v 0).2
        rw [Ordinal.mem_toZFSet_iff]
        exact ⟨(v 0 : ZFSet.{0}).rank, hrank, hord.toZFSet_rank_eq⟩
    exact hdef

private lemma toZFSet_mem_constructible {A : ZFSet.{0}} {β α : Ordinal.{0}} (h : β < α) :
    β.toZFSet ∈ constructible A α :=
  constructible_mono A (Order.succ_le_of_lt h) (toZFSet_mem_constructible_succ A β)

private lemma empty_mem_defPowerset (M A : ZFSet.{0}) : (∅ : ZFSet.{0}) ∈ defPowerset M A := by
  rw [defPowerset, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨ZFSet.empty_subset M, ?_⟩
  letI := zfStruct M A
  have h : { x : { y : ZFSet.{0} // y ∈ M } | (x : ZFSet.{0}) ∈ (∅ : ZFSet.{0}) } = ∅ := by
    ext x; simp
  rw [h]
  exact Set.definable_empty

private lemma insert_mem_defPowerset {M A a S : ZFSet.{0}}
    (ha : a ∈ M) (hS : S ∈ defPowerset M A) :
    insert a S ∈ defPowerset M A := by
  rw [defPowerset, ZFSet.mem_sep, ZFSet.mem_powerset] at hS ⊢
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases ZFSet.mem_insert_iff.1 hx with rfl | hxS
    · exact ha
    · exact hS.1 hxS
  · letI := zfStruct M A
    have hsing :
        (Set.univ : Set { y : ZFSet.{0} // y ∈ M }).Definable₁ setPredLang ({⟨a, ha⟩} : Set _) :=
      Set.Definable.singleton_of_mem setPredLang (a := (⟨a, ha⟩ : { y : ZFSet.{0} // y ∈ M }))
        (Set.mem_univ _)
    have hunion :
        (Set.univ : Set { y : ZFSet.{0} // y ∈ M }).Definable₁ setPredLang
          ({⟨a, ha⟩} ∪ { x : { y : ZFSet.{0} // y ∈ M } | (x : ZFSet.{0}) ∈ S }) :=
      Set.Definable.union hsing hS.2
    convert hunion using 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, ZFSet.mem_insert_iff,
      Subtype.ext_iff]

private lemma singleton_mem_defPowerset {M A a : ZFSet.{0}} (ha : a ∈ M) :
    ({a} : ZFSet.{0}) ∈ defPowerset M A :=
  insert_mem_defPowerset ha (empty_mem_defPowerset M A)

private lemma upair_mem_defPowerset {M A a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) :
    ({a, b} : ZFSet.{0}) ∈ defPowerset M A :=
  insert_mem_defPowerset ha (singleton_mem_defPowerset hb)

private lemma mem_constructible_limit_iff {A : ZFSet.{0}} {l : Ordinal.{0}}
    (hl : Order.IsSuccLimit l) {x : ZFSet.{0}} :
    x ∈ constructible A l ↔ ∃ β < l, x ∈ constructible A β := by
  rw [constructible_limit A hl, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨β, hβ⟩, hx⟩ => ⟨β, hβ, hx⟩, fun ⟨β, hβ, hx⟩ => ⟨⟨β, hβ⟩, hx⟩⟩

private lemma singleton_mem_constructible_limit {A : ZFSet.{0}} {l : Ordinal.{0}}
    (hl : Order.IsSuccLimit l) {a : ZFSet.{0}} (ha : a ∈ constructible A l) :
    ({a} : ZFSet.{0}) ∈ constructible A l := by
  obtain ⟨β, hβ, haβ⟩ := (mem_constructible_limit_iff hl).1 ha
  exact (mem_constructible_limit_iff hl).2
    ⟨β + 1, hl.succ_lt hβ, by rw [constructible_add_one]; exact singleton_mem_defPowerset haβ⟩

private lemma upair_mem_constructible_limit {A : ZFSet.{0}} {l : Ordinal.{0}}
    (hl : Order.IsSuccLimit l) {a b : ZFSet.{0}}
    (ha : a ∈ constructible A l) (hb : b ∈ constructible A l) :
    ({a, b} : ZFSet.{0}) ∈ constructible A l := by
  obtain ⟨β₁, hβ₁, ha₁⟩ := (mem_constructible_limit_iff hl).1 ha
  obtain ⟨β₂, hβ₂, hb₂⟩ := (mem_constructible_limit_iff hl).1 hb
  let β := max β₁ β₂
  have hβ : β < l := max_lt hβ₁ hβ₂
  have haβ : a ∈ constructible A β := constructible_mono A (le_max_left _ _) ha₁
  have hbβ : b ∈ constructible A β := constructible_mono A (le_max_right _ _) hb₂
  exact (mem_constructible_limit_iff hl).2
    ⟨β + 1, hl.succ_lt hβ, by rw [constructible_add_one]; exact upair_mem_defPowerset haβ hbβ⟩

private lemma pair_mem_constructible_limit {A : ZFSet.{0}} {l : Ordinal.{0}}
    (hl : Order.IsSuccLimit l) {a b : ZFSet.{0}}
    (ha : a ∈ constructible A l) (hb : b ∈ constructible A l) :
    ZFSet.pair a b ∈ constructible A l :=
  upair_mem_constructible_limit hl
    (singleton_mem_constructible_limit hl ha)
    (upair_mem_constructible_limit hl ha hb)

private lemma list_to_zfset_mem_constructible_limit {A : ZFSet.{0}} {l : Ordinal.{0}}
    (hl : Order.IsSuccLimit l) (xs : List ZFSet.{0})
    (hxs : ∀ x ∈ xs, x ∈ constructible A l) :
    ∃ S ∈ constructible A l, ∀ x : ZFSet.{0}, x ∈ S ↔ x ∈ xs := by
  have hbound : ∃ β < l, ∀ x ∈ xs, x ∈ constructible A β := by
    induction xs with
    | nil => exact ⟨0, hl.pos, fun _ h => by simp at h⟩
    | cons a t ih =>
      obtain ⟨β₁, hβ₁, ha₁⟩ := (mem_constructible_limit_iff hl).1 (hxs a (by simp))
      obtain ⟨β₂, hβ₂, ht₂⟩ := ih (fun x hx => hxs x (by simp [hx]))
      refine ⟨max β₁ β₂, max_lt hβ₁ hβ₂, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact constructible_mono A (le_max_left _ _) ha₁
      · exact constructible_mono A (le_max_right _ _) (ht₂ x hxt)
  obtain ⟨β, hβ, hsub⟩ := hbound
  have hbuild : ∀ ys : List ZFSet.{0}, (∀ x ∈ ys, x ∈ constructible A β) →
      ∃ S ∈ defPowerset (constructible A β) A, ∀ x : ZFSet.{0}, x ∈ S ↔ x ∈ ys := by
    intro ys
    induction ys with
    | nil =>
      intro _
      exact ⟨∅, empty_mem_defPowerset _ _, fun x => by simp⟩
    | cons a t ih =>
      intro hys
      obtain ⟨S, hS, hSmem⟩ := ih (fun x hx => hys x (by simp [hx]))
      refine ⟨insert a S, insert_mem_defPowerset (hys a (by simp)) hS, fun x => ?_⟩
      simp [ZFSet.mem_insert_iff, hSmem]
  obtain ⟨S, hS, hSmem⟩ := hbuild xs hsub
  refine ⟨S, (mem_constructible_limit_iff hl).2 ⟨β + 1, hl.succ_lt hβ, ?_⟩, hSmem⟩
  rw [constructible_add_one]
  exact hS

/-! ### Section 4: First-Order Sentence `targetSentence` and Semantic Characterization -/

private def fIsEmpty : F 1 :=
  allLast (fMem 1 0).not

private def fIsSucc : F 2 :=
  allLast (fMem 2 1 ⇔ (fMem 2 0 ⊔ fEq 2 0))

private def fIsOne : F 1 :=
  exLast (fIsEmpty.relabel ![1] ⊓ fIsSucc.relabel ![1, 0])

private def fIsLim : F 1 :=
  fIsOrd ⊓ exLast (fMem 1 0) ⊓ allLast (fMem 1 0 ⟹ exLast (fMem 2 0 ⊓ fMem 1 2))

private def fIsOmega : F 1 :=
  fIsLim ⊓ allLast (fIsLim.relabel ![1] ⟹ (fMem 1 0).not)

private def fIsLimOfLim : F 1 :=
  fIsOrd ⊓ exLast (fMem 1 0) ⊓
    allLast (fMem 1 0 ⟹ exLast (fMem 2 0 ⊓ fMem 1 2 ⊓ fIsLim.relabel ![2]))

private def fIsNextLim : F 2 :=
  fIsLim.relabel ![1] ⊓ fMem 0 1 ⊓
    allLast (fIsLim.relabel ![2] ⟹ fMem 0 2 ⟹ (fMem 2 1).not)

private def fIsSingleton : F 2 :=
  allLast (fMem 2 1 ⇔ fEq 2 0)

private def fIsUPair : F 3 :=
  allLast (fMem 3 2 ⇔ (fEq 3 0 ⊔ fEq 3 1))

private def fIsPair : F 3 :=
  exLast (exLast
    (fIsSingleton.relabel ![0, 3] ⊓
     fIsUPair.relabel ![0, 1, 4] ⊓
     fIsUPair.relabel ![3, 4, 2]))

private def fPairMem : F 3 :=
  exLast (fIsPair.relabel ![0, 1, 3] ⊓ fMem 3 2)

private def fBit0 : F 1 :=
  exLast (exLast (fIsEmpty.relabel ![1] ⊓ fIsPair.relabel ![0, 1, 2] ⊓ fPred 2))

private def fBit1 : F 1 :=
  exLast (exLast (fIsOne.relabel ![1] ⊓ fIsPair.relabel ![0, 1, 2] ⊓ fPred 2))

private def fIsDom : F 1 :=
  fIsOrd ⊓ allLast (fMem 1 0 ⇔ (fBit0.relabel ![1] ⊔ fBit1.relabel ![1]))

/-- `fOrdAddNat(γ, n, β)` holds (for `γ` ordinal, `n < ω`) iff `β = γ + n`. -/
private def fOrdAddNat : F 3 :=
  exLast (
    -- 3 = witness finite function f
    exLast (fIsEmpty.relabel ![4] ⊓ fPairMem.relabel ![4, 0, 3]) ⊓
    fPairMem.relabel ![1, 2, 3] ⊓
    allLast (
      (fMem 4 1 ⊔ fEq 4 1) ⟹
        allLast (allLast (fPairMem.relabel ![4, 5, 3] ⟹ fPairMem.relabel ![4, 6, 3] ⟹ fEq 5 6))) ⊓
    allLast (
      fMem 4 1 ⟹
        allLast (fPairMem.relabel ![4, 5, 3] ⟹
          exLast (exLast (
            fIsSucc.relabel ![4, 6] ⊓
            fIsSucc.relabel ![5, 7] ⊓
            fPairMem.relabel ![6, 7, 3])))))

private def fDouble : F 2 :=
  fOrdAddNat.relabel ![0, 0, 1]

private def fQuad : F 2 :=
  exLast (fDouble.relabel ![0, 2] ⊓ fDouble.relabel ![2, 1])

/-- `encPrefix b k`: bijection code of the first `k` bits of `b : ℕ → Bool`. -/
def encPrefix (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * encPrefix b k + if b k then 2 else 1

/-- `fEnc(γ₂, k, e)` holds (for `k < ω`, `γ₂ + ω ≤ α`) iff `e = encPrefix (fun i => r(γ₂ + 2i)) k`. -/
private def fEnc : F 3 :=
  exLast (
    -- 3 = witness finite function f
    exLast (fIsEmpty.relabel ![4] ⊓ fPairMem.relabel ![4, 4, 3]) ⊓
    fPairMem.relabel ![1, 2, 3] ⊓
    allLast (
      (fMem 4 1 ⊔ fEq 4 1) ⟹
        allLast (allLast (fPairMem.relabel ![4, 5, 3] ⟹ fPairMem.relabel ![4, 6, 3] ⟹ fEq 5 6))) ⊓
    allLast (
      fMem 4 1 ⟹
        allLast (fPairMem.relabel ![4, 5, 3] ⟹
          exLast (exLast (exLast (exLast (exLast (exLast (exLast (
            -- 4=i, 5=u, 6=i+1, 7=2u, 8=2u+1, 9=2u+2, 10=2i, 11=γ₂+2i, 12=v
            fIsSucc.relabel ![4, 6] ⊓
            fDouble.relabel ![5, 7] ⊓
            fIsSucc.relabel ![7, 8] ⊓
            fIsSucc.relabel ![8, 9] ⊓
            fDouble.relabel ![4, 10] ⊓
            fOrdAddNat.relabel ![0, 10, 11] ⊓
            fPairMem.relabel ![6, 12, 3] ⊓
            ((fBit0.relabel ![11] ⊓ fEq 12 8) ⊔ (fBit1.relabel ![11] ⊓ fEq 12 9))))))))))))

/-- `fPlayBit1(γ, m)`: output bit `m` of the perfect-set game in `[γ, γ + ω)` is `true`. -/
private def fPlayBit1 : F 2 :=
  exLast (exLast (exLast (exLast (
    -- 2 = 4m, 3 = γ + 4m, 4 = γ + 4m + 1, 5 = γ + 4m + 2
    fQuad.relabel ![1, 2] ⊓
    fOrdAddNat.relabel ![0, 2, 3] ⊓
    fIsSucc.relabel ![3, 4] ⊓
    fIsSucc.relabel ![4, 5] ⊓
    ((fBit0.relabel ![3] ⊓ fBit1.relabel ![5]) ⊔ (fBit1.relabel ![3] ⊓ fBit1.relabel ![4]))))))

/-- `fSimA1(γ₁, γ₂, k)`: simulated P1 move `a_k = z_γ(enc(b_γ ↾ k))` is `true`. -/
private def fSimA1 : F 3 :=
  exLast (exLast (exLast (exLast (
    -- 3 = e, 4 = 2e, 5 = 2e + 1, 6 = γ₁ + 2e + 1
    fEnc.relabel ![1, 2, 3] ⊓
    fDouble.relabel ![3, 4] ⊓
    fIsSucc.relabel ![4, 5] ⊓
    fOrdAddNat.relabel ![0, 5, 6] ⊓
    fBit1.relabel ![6]))))

/-- `fSimY1(γ₁, γ₂, m)`: simulated output bit `y*(m)` is `true`. -/
private def fSimY1 : F 3 :=
  exLast (exLast (exLast (exLast (
    -- 3 = 2m, 4 = 2m + 1, 5 = 4m, 6 = γ₂ + 4m
    fDouble.relabel ![2, 3] ⊓
    fIsSucc.relabel ![3, 4] ⊓
    fQuad.relabel ![2, 5] ⊓
    fOrdAddNat.relabel ![1, 5, 6] ⊓
    (((fSimA1.relabel ![0, 1, 3]).not ⊓ fSimA1.relabel ![0, 1, 4]) ⊔
     (fSimA1.relabel ![0, 1, 3] ⊓ fBit1.relabel ![6]))))))

/-- `fBlockBit1(l, m)`: Player 1's bit `r(l + 2m)` is `true`. -/
private def fBlockBit1 : F 2 :=
  exLast (exLast (fDouble.relabel ![1, 2] ⊓ fOrdAddNat.relabel ![0, 2, 3] ⊓ fBit1.relabel ![3]))

/-- The core body with variables `0 = ω, 1 = α, 2 = γ, 3 = γ₁, 4 = γ₂`. -/
private def fMainBody : F 5 :=
  fIsOmega.relabel ![0] ⊓
  fIsDom.relabel ![1] ⊓
  fIsLimOfLim.relabel ![2] ⊓
  fIsNextLim.relabel ![2, 3] ⊓
  fIsNextLim.relabel ![3, 4] ⊓
  fIsNextLim.relabel ![4, 1] ⊓
  -- Condition 1: infinitely many control bits `r(γ + 4m) = true`
  allLast (
    fMem 5 0 ⟹
      exLast (fMem 6 0 ⊓ (fMem 5 6 ⊔ fEq 5 6) ⊓
        exLast (exLast (fQuad.relabel ![6, 7] ⊓ fOrdAddNat.relabel ![2, 7, 8] ⊓ fBit1.relabel ![8])))) ⊓
  -- Condition 2: `y_γ ∈ X_γ`
  exLast (
    fMem 5 2 ⊓ fIsLim.relabel ![5] ⊓
      allLast (fMem 6 0 ⟹ (fPlayBit1.relabel ![2, 6] ⇔ fBlockBit1.relabel ![5, 6]))) ⊓
  -- Condition 3: either simulated play stalls or `y* ∉ X_γ`
  (exLast (
    fMem 5 0 ⊓
      allLast (fMem 6 0 ⟹ (fMem 5 6 ⊔ fEq 5 6) ⟹
        exLast (fDouble.relabel ![6, 7] ⊓ (fSimA1.relabel ![3, 4, 7]).not))) ⊔
   allLast (
    fMem 5 2 ⟹ fIsLim.relabel ![5] ⟹
      exLast (fMem 6 0 ⊓ (fSimY1.relabel ![3, 4, 6] ⇔ fBlockBit1.relabel ![5, 6]).not)))

/-- The target sentence `φ` in `setPredLang`. -/
def targetSentence : setPredLang.Sentence :=
  toSentence (exLast (exLast (exLast (exLast (exLast fMainBody)))))

/-! #### Semantics of all sub-formulas on `L_{ω₂}[r ↾ α]` -/

section FormulaSemantics

variable (r : Set.Iio omega2 → Bool) (α : Ordinal.{0}) (hα : α < omega2)

private noncomputable abbrev A_of := encodePrefix omega2 r α
private noncomputable abbrev M_of := constructible (A_of r α) omega2
private noncomputable abbrev El := { x : ZFSet.{0} // x ∈ M_of r α }

private lemma M_trans : (M_of r α).IsTransitive :=
  constructible_isTransitive _ _

private lemma ord_mem_M {β : Ordinal.{0}} (hβ : β < omega2) : β.toZFSet ∈ M_of r α :=
  toZFSet_mem_constructible hβ

private noncomputable def mkOrd (β : Ordinal.{0}) (hβ : β < omega2) : El r α :=
  ⟨β.toZFSet, ord_mem_M r α hβ⟩

private lemma mkOrd_val (β : Ordinal.{0}) (hβ : β < omega2) :
    (mkOrd r α β hβ : ZFSet.{0}) = β.toZFSet := rfl

private lemma isOrdinal_M_iff (x : El r α) :
    x.1.IsOrdinal ↔ ∃ (β : Ordinal.{0}) (_ : β < omega2), x.1 = β.toZFSet := by
  constructor
  · intro h
    exact ⟨x.1.rank, rank_lt_of_mem_constructible x.2, h.toZFSet_rank_eq.symm⟩
  · rintro ⟨β, _, hβ⟩
    exact hβ ▸ ZFSet.isOrdinal_toZFSet β

private lemma realize_fIsEmpty (v : Fin 1 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsEmpty v ↔
      (v 0 : ZFSet.{0}) = ∅ := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsEmpty, realize_allLast, Language.Formula.realize_not, realize_fMem]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · intro h
    ext y
    simp only [ZFSet.notMem_empty, iff_false]
    intro hy
    exact h ⟨y, (M_trans r α).mem_trans hy (v 0).2⟩ hy
  · intro h y hy
    rw [h] at hy
    exact ZFSet.notMem_empty y.1 hy

private lemma realize_fIsSucc (v : Fin 2 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsSucc v ↔
      (v 1 : ZFSet.{0}) = insert (v 0 : ZFSet.{0}) (v 0 : ZFSet.{0}) := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsSucc, realize_allLast, Language.Formula.realize_iff,
    Language.Formula.realize_sup, realize_fMem, realize_fEq]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_insert_iff, or_comm]
    constructor
    · intro hz
      have hzM : z ∈ M_of r α := (M_trans r α).mem_trans hz (v 1).2
      have h' := (h ⟨z, hzM⟩).1 hz
      simpa only [Subtype.ext_iff] using h'
    · rintro (hz | rfl)
      · have hzM : z ∈ M_of r α := (M_trans r α).mem_trans hz (v 0).2
        exact (h ⟨z, hzM⟩).2 (Or.inl hz)
      · exact (h (v 0)).2 (Or.inr rfl)
  · intro h z
    rw [h, ZFSet.mem_insert_iff, or_comm]
    simp only [Subtype.ext_iff]

private lemma realize_fIsOne (v : Fin 1 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsOne v ↔
      (v 0 : ZFSet.{0}) = (1 : Ordinal.{0}).toZFSet := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsOne, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_relabel]
  have h1 : (1 : Ordinal.{0}).toZFSet = insert (∅ : ZFSet.{0}) ∅ := by
    have : (1 : Ordinal.{0}) = 0 + 1 := by simp
    rw [this, Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
  constructor
  · rintro ⟨z, hz0, hz1⟩
    rw [realize_fIsEmpty] at hz0
    rw [realize_fIsSucc] at hz1
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hz0 hz1)
    rw [hz1, hz0, h1]
  · intro hv
    refine ⟨mkOrd r α 0 (lt_trans Ordinal.omega0_pos omega0_lt_omega2), ?_, ?_⟩
    · rw [realize_fIsEmpty]
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      exact Ordinal.toZFSet_zero
    · rw [realize_fIsSucc]
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      rw [hv, h1, Ordinal.toZFSet_zero]

private lemma realize_fIsLim (v : Fin 1 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsLim v ↔
      ∃ (β : Ordinal.{0}) (_ : β < omega2), (v 0 : ZFSet.{0}) = β.toZFSet ∧ Order.IsSuccLimit β := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsLim, Language.Formula.realize_inf, realize_fIsOrd (M_trans r α),
    realize_exLast, realize_allLast, Language.Formula.realize_imp, realize_fMem]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · rintro ⟨⟨hord, ⟨y, hy⟩⟩, hnolast⟩
    obtain ⟨β, hβlt, hβeq⟩ := (isOrdinal_M_iff r α (v 0)).1 hord
    refine ⟨β, hβlt, hβeq, ?_⟩
    rw [Order.isSuccLimit_iff]
    refine ⟨?_, ?_⟩
    · intro hmin
      have hβ0 : β = 0 := hmin.eq_bot
      rw [hβeq, hβ0, Ordinal.toZFSet_zero] at hy
      exact ZFSet.notMem_empty _ hy
    · rw [Order.isSuccPrelimit_iff_succ_lt]
      intro δ hδ
      have hδM : δ.toZFSet ∈ M_of r α := ord_mem_M r α (lt_trans hδ hβlt)
      have hδmem : δ.toZFSet ∈ (v 0 : ZFSet.{0}) := by
        rw [hβeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 hδ
      obtain ⟨z, hz0, hδz⟩ := hnolast ⟨δ.toZFSet, hδM⟩ hδmem
      rw [hβeq, Ordinal.mem_toZFSet_iff] at hz0
      obtain ⟨γ, hγβ, hγeq⟩ := hz0
      rw [← hγeq, Ordinal.toZFSet_mem_toZFSet_iff] at hδz
      exact lt_of_le_of_lt (Order.succ_le_of_lt hδz) hγβ
  · rintro ⟨β, hβlt, hβeq, hβlim⟩
    refine ⟨⟨hβeq ▸ ZFSet.isOrdinal_toZFSet β, ?_⟩, ?_⟩
    · refine ⟨mkOrd r α 0 (lt_trans Ordinal.omega0_pos omega0_lt_omega2), ?_⟩
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      rw [hβeq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 hβlim.pos
    · intro y hy
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hy)
      rw [hβeq] at hy
      obtain ⟨δ, hδβ, hδeq⟩ := Ordinal.mem_toZFSet_iff.1 hy
      have hsucc : δ + 1 < β := by simpa [Order.succ_eq_add_one] using hβlim.succ_lt hδβ
      refine ⟨mkOrd r α (δ + 1) (lt_trans hsucc hβlt), ?_, ?_⟩
      · simp only [mkOrd, hβeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.2 hsucc
      · simp only [mkOrd, ← hδeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ δ)

private lemma realize_fIsOmega (v : Fin 1 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsOmega v ↔
      (v 0 : ZFSet.{0}) = Ordinal.omega0.toZFSet := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsOmega, Language.Formula.realize_inf, realize_fIsLim r α,
    realize_allLast, Language.Formula.realize_imp, Language.Formula.realize_not,
    Language.Formula.realize_relabel, realize_fMem]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · rintro ⟨⟨β, hβlt, hβeq, hβlim⟩, hmin⟩
    have hle : Ordinal.omega0 ≤ β := Ordinal.omega0_le_of_isSuccLimit hβlim
    have hnotlt : ¬ Ordinal.omega0 < β := by
      intro hlt
      have hω := hmin (mkOrd r α Ordinal.omega0 omega0_lt_omega2)
      have h2 := hω ⟨Ordinal.omega0, omega0_lt_omega2, rfl, Ordinal.isSuccLimit_omega0⟩
      rw [mkOrd_val, hβeq, Ordinal.toZFSet_mem_toZFSet_iff] at h2
      exact h2 hlt
    rw [hβeq, le_antisymm (not_lt.1 hnotlt) hle]
  · intro hv
    refine ⟨⟨Ordinal.omega0, omega0_lt_omega2, hv, Ordinal.isSuccLimit_omega0⟩, ?_⟩
    intro y hy
    obtain ⟨δ, _, hδeq, hδlim⟩ := hy
    rw [hv, hδeq, Ordinal.toZFSet_mem_toZFSet_iff, not_lt]
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    exact Ordinal.omega0_le_of_isSuccLimit hδlim

private lemma realize_fIsLimOfLim (v : Fin 1 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsLimOfLim v ↔
      ∃ (γ : Ordinal.{0}) (_ : γ < omega2), (v 0 : ZFSet.{0}) = γ.toZFSet ∧ IsLimOfLim γ := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsLimOfLim, Language.Formula.realize_inf, realize_fIsOrd (M_trans r α),
    realize_exLast, realize_allLast, Language.Formula.realize_imp,
    Language.Formula.realize_relabel, realize_fMem]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · rintro ⟨⟨hord, ⟨y, hy⟩⟩, hall⟩
    obtain ⟨γ, hγlt, hγeq⟩ := (isOrdinal_M_iff r α (v 0)).1 hord
    refine ⟨γ, hγlt, hγeq, ?_, ?_⟩
    · by_contra h0
      have hγ0 : γ = 0 := le_antisymm (not_lt.1 h0) bot_le
      rw [hγeq, hγ0, Ordinal.toZFSet_zero] at hy
      exact ZFSet.notMem_empty _ hy
    · intro β hβγ
      have hβmem : β.toZFSet ∈ (v 0 : ZFSet.{0}) := by
        rw [hγeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 hβγ
      obtain ⟨z, ⟨hzγ, hβz⟩, hzlim⟩ := hall (mkOrd r α β (lt_trans hβγ hγlt)) hβmem
      rw [realize_fIsLim r α] at hzlim
      obtain ⟨l, _, hleq, hllim⟩ := hzlim
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hzγ hβz hleq)
      rw [hγeq, hleq, Ordinal.toZFSet_mem_toZFSet_iff] at hzγ
      rw [hleq, Ordinal.toZFSet_mem_toZFSet_iff] at hβz
      exact ⟨l, hzγ, hβz, hllim⟩
  · rintro ⟨γ, hγlt, hγeq, hpos, hlim⟩
    refine ⟨⟨hγeq ▸ ZFSet.isOrdinal_toZFSet γ, ?_⟩, ?_⟩
    · refine ⟨mkOrd r α 0 (lt_trans hpos hγlt), ?_⟩
      rw [mkOrd_val, hγeq, Ordinal.toZFSet_mem_toZFSet_iff]; exact hpos
    · intro y hy
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hy)
      rw [hγeq] at hy
      obtain ⟨β, hβγ, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 hy
      obtain ⟨l, hlγ, hβl, hllim⟩ := hlim β hβγ
      refine ⟨mkOrd r α l (lt_trans hlγ hγlt), ⟨?_, ?_⟩, ?_⟩
      · simp [mkOrd, hγeq, hlγ]
      · simp [mkOrd, ← hβeq, hβl]
      · rw [realize_fIsLim r α]
        exact ⟨l, lt_trans hlγ hγlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hllim⟩

private lemma realize_fIsNextLim (v : Fin 2 → El r α)
    {γ : Ordinal.{0}} (hγlt : γ < omega2) (hγeq : (v 0 : ZFSet.{0}) = γ.toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsNextLim v ↔
      (v 1 : ZFSet.{0}) = (γ + Ordinal.omega0).toZFSet := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsNextLim, Language.Formula.realize_inf, Language.Formula.realize_relabel,
    realize_fIsLim r α, realize_fMem, realize_allLast, Language.Formula.realize_imp,
    Language.Formula.realize_not]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · rintro ⟨⟨⟨l, hllt, hleq, hllim⟩, hγl⟩, hmin⟩
    rw [hγeq, hleq, Ordinal.toZFSet_mem_toZFSet_iff] at hγl
    have hle : γ + Ordinal.omega0 ≤ l := by
      rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
      intro a ha
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
      exact le_of_lt (add_nat_lt_of_lt_limit hllim hγl n)
    have hnotlt : ¬ γ + Ordinal.omega0 < l := by
      intro hlt
      have h1 := hmin (mkOrd r α (γ + Ordinal.omega0) (add_omega0_lt_omega2 hγlt))
        ⟨γ + Ordinal.omega0, add_omega0_lt_omega2 hγlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), isSuccLimit_add_omega0 γ⟩
      have h2 : (v 0 : ZFSet.{0}) ∈ (mkOrd r α (γ + Ordinal.omega0) (add_omega0_lt_omega2 hγlt) : ZFSet.{0}) := by
        simp [mkOrd, hγeq, lt_add_of_pos_right γ Ordinal.omega0_pos]
      have h3 := h1 (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact h2)
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at h3)
      rw [hleq, Ordinal.toZFSet_mem_toZFSet_iff] at h3
      exact h3 hlt
    rw [hleq, le_antisymm (not_lt.1 hnotlt) hle]
  · intro hv1
    refine ⟨⟨⟨γ + Ordinal.omega0, add_omega0_lt_omega2 hγlt, by simpa using hv1,
      isSuccLimit_add_omega0 γ⟩, ?_⟩, ?_⟩
    · rw [hγeq, hv1, Ordinal.toZFSet_mem_toZFSet_iff]
      exact lt_add_of_pos_right γ Ordinal.omega0_pos
    · intro y hy hγy
      obtain ⟨δ, _, hδeq, hδlim⟩ := hy
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hγy hδeq ⊢)
      rw [hγeq, hδeq, Ordinal.toZFSet_mem_toZFSet_iff] at hγy
      rw [hv1, hδeq, Ordinal.toZFSet_mem_toZFSet_iff]
      exact (nextLim_iff.2 rfl).2.2 δ hδlim hγy

private lemma realize_fIsSingleton (v : Fin 2 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsSingleton v ↔
      (v 1 : ZFSet.{0}) = {(v 0 : ZFSet.{0})} := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsSingleton, realize_allLast, Language.Formula.realize_iff,
    realize_fMem, realize_fEq]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_singleton]
    constructor
    · intro hz
      have hzM : z ∈ M_of r α := (M_trans r α).mem_trans hz (v 1).2
      simpa [Subtype.ext_iff] using (h ⟨z, hzM⟩).1 hz
    · rintro rfl
      exact (h (v 0)).2 rfl
  · intro h z
    rw [h, ZFSet.mem_singleton]
    simp only [Subtype.ext_iff]

private lemma realize_fIsUPair (v : Fin 3 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsUPair v ↔
      (v 2 : ZFSet.{0}) = {(v 0 : ZFSet.{0}), (v 1 : ZFSet.{0})} := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsUPair, realize_allLast, Language.Formula.realize_iff,
    Language.Formula.realize_sup, realize_fMem, realize_fEq]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      have hzM : z ∈ M_of r α := (M_trans r α).mem_trans hz (v 2).2
      simpa [Subtype.ext_iff] using (h ⟨z, hzM⟩).1 hz
    · rintro (rfl | rfl)
      · exact (h (v 0)).2 (Or.inl rfl)
      · exact (h (v 1)).2 (Or.inr rfl)
  · intro h z
    rw [h, ZFSet.mem_pair]
    simp only [Subtype.ext_iff]

private lemma realize_fIsPair (v : Fin 3 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsPair v ↔
      (v 2 : ZFSet.{0}) = ZFSet.pair (v 0 : ZFSet.{0}) (v 1 : ZFSet.{0}) := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsPair, realize_exLast, Language.Formula.realize_inf, Language.Formula.realize_relabel]
  constructor
  · rintro ⟨s, u, ⟨hs, hu⟩, hp⟩
    rw [realize_fIsSingleton r α] at hs
    rw [realize_fIsUPair r α] at hu hp
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hs hu hp)
    rw [hp, hs, hu, ZFSet.pair]
  · intro hp
    refine ⟨⟨{(v 0 : ZFSet.{0})}, singleton_mem_constructible_limit isSuccLimit_omega2 (v 0).2⟩,
      ⟨{(v 0 : ZFSet.{0}), (v 1 : ZFSet.{0})},
        upair_mem_constructible_limit isSuccLimit_omega2 (v 0).2 (v 1).2⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [realize_fIsSingleton r α]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fIsUPair r α]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fIsUPair r α]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); simp [hp, ZFSet.pair]

private lemma realize_fPairMem (v : Fin 3 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fPairMem v ↔
      ZFSet.pair (v 0 : ZFSet.{0}) (v 1 : ZFSet.{0}) ∈ (v 2 : ZFSet.{0}) := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fPairMem, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_relabel, realize_fIsPair r α, realize_fMem]
  constructor
  · rintro ⟨p, hp, hpm⟩
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hp hpm)
    exact hp ▸ hpm
  · intro h
    refine ⟨⟨ZFSet.pair (v 0 : ZFSet.{0}) (v 1 : ZFSet.{0}),
      pair_mem_constructible_limit isSuccLimit_omega2 (v 0).2 (v 1).2⟩, ?_, ?_⟩
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact h

private lemma mem_encodePrefix_iff (hα : α < omega2) {z : ZFSet.{0}} :
    z ∈ A_of r α ↔
      ∃ (β : Ordinal.{0}) (hβ : β < α),
        z = ZFSet.pair β.toZFSet
          (if r ⟨β, lt_trans hβ hα⟩ then (1 : Ordinal.{0}).toZFSet else (0 : Ordinal.{0}).toZFSet) := by
  simp only [A_of, encodePrefix, ZFSet.mem_pairSep, Ordinal.mem_toZFSet_iff, ZFSet.mem_pair]
  constructor
  · rintro ⟨x, ⟨β, hβα, rfl⟩, b, _, rfl, hx, rfl⟩
    have hrank : β.toZFSet.rank = β := Ordinal.rank_toZFSet β
    refine ⟨β, hβα, ?_⟩
    congr 2
    have h1 : (⟨β.toZFSet.rank, hx⟩ : Set.Iio omega2) = ⟨β, lt_trans hβα hα⟩ :=
      Subtype.ext hrank
    rw [h1]
  · rintro ⟨β, hβα, rfl⟩
    refine ⟨β.toZFSet, ⟨β, hβα, rfl⟩,
      if r ⟨β, lt_trans hβα hα⟩ then (1 : Ordinal.{0}).toZFSet else (0 : Ordinal.{0}).toZFSet,
      ?_, rfl, ?_, ?_⟩
    · cases r ⟨β, lt_trans hβα hα⟩ <;> simp
    · simpa [Ordinal.rank_toZFSet] using lt_trans hβα hα
    · congr 1
      have h1 : (⟨β.toZFSet.rank, by simpa [Ordinal.rank_toZFSet] using lt_trans hβα hα⟩ :
          Set.Iio omega2) = ⟨β, lt_trans hβα hα⟩ := Subtype.ext (Ordinal.rank_toZFSet β)
      rw [h1]

private lemma zero_toZFSet_ne_one_toZFSet :
    (0 : Ordinal.{0}).toZFSet ≠ (1 : Ordinal.{0}).toZFSet := fun h =>
  zero_ne_one (Ordinal.toZFSet_injective h)

private lemma realize_fBit0 (hα : α < omega2) (v : Fin 1 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fBit0 v ↔
      ∃ (β : Ordinal.{0}) (hβ : β < α), (v 0 : ZFSet.{0}) = β.toZFSet ∧
        r ⟨β, lt_trans hβ hα⟩ = false := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fBit0, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_relabel, realize_fIsEmpty r α, realize_fIsPair r α, realize_fPred]
  constructor
  · rintro ⟨z, p, ⟨hz, hp⟩, hpred⟩
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hz hp hpred)
    rw [hp, hz, ← Ordinal.toZFSet_zero, mem_encodePrefix_iff r α hα] at hpred
    obtain ⟨β, hβα, heq⟩ := hpred
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective heq
    refine ⟨β, hβα, h1, ?_⟩
    cases hr : r ⟨β, lt_trans hβα hα⟩
    · rfl
    · rw [hr] at h2; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at h2)
      exact (zero_toZFSet_ne_one_toZFSet h2).elim
  · rintro ⟨β, hβα, hv, hr⟩
    have hzM : (0 : Ordinal.{0}).toZFSet ∈ M_of r α :=
      ord_mem_M r α (lt_trans Ordinal.omega0_pos omega0_lt_omega2)
    refine ⟨⟨(0 : Ordinal.{0}).toZFSet, hzM⟩,
      ⟨ZFSet.pair (v 0 : ZFSet.{0}) (0 : Ordinal.{0}).toZFSet,
        pair_mem_constructible_limit isSuccLimit_omega2 (v 0).2 hzM⟩, ⟨?_, ?_⟩, ?_⟩
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact Ordinal.toZFSet_zero
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · simp only [Fin.snoc]
      rw [mem_encodePrefix_iff r α hα]
      exact ⟨β, hβα, by simp [hv, hr]⟩

private lemma realize_fBit1 (hα : α < omega2) (v : Fin 1 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fBit1 v ↔
      ∃ (β : Ordinal.{0}) (hβ : β < α), (v 0 : ZFSet.{0}) = β.toZFSet ∧
        r ⟨β, lt_trans hβ hα⟩ = true := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fBit1, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_relabel, realize_fIsOne r α, realize_fIsPair r α, realize_fPred]
  constructor
  · rintro ⟨o, p, ⟨ho, hp⟩, hpred⟩
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at ho hp hpred)
    rw [hp, ho, mem_encodePrefix_iff r α hα] at hpred
    obtain ⟨β, hβα, heq⟩ := hpred
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective heq
    refine ⟨β, hβα, h1, ?_⟩
    cases hr : r ⟨β, lt_trans hβα hα⟩
    · rw [hr] at h2; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at h2)
      exact (zero_toZFSet_ne_one_toZFSet h2.symm).elim
    · rfl
  · rintro ⟨β, hβα, hv, hr⟩
    have hoM : (1 : Ordinal.{0}).toZFSet ∈ M_of r α :=
      ord_mem_M r α (lt_trans (by simpa using nat_lt_omega0 1) omega0_lt_omega2)
    refine ⟨⟨(1 : Ordinal.{0}).toZFSet, hoM⟩,
      ⟨ZFSet.pair (v 0 : ZFSet.{0}) (1 : Ordinal.{0}).toZFSet,
        pair_mem_constructible_limit isSuccLimit_omega2 (v 0).2 hoM⟩, ⟨?_, ?_⟩, ?_⟩
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · simp only [Fin.snoc]
      rw [mem_encodePrefix_iff r α hα]
      exact ⟨β, hβα, by simp [hv, hr]⟩

private lemma realize_fIsDom (hα : α < omega2) (v : Fin 1 → El r α) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fIsDom v ↔
      (v 0 : ZFSet.{0}) = α.toZFSet := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fIsDom, Language.Formula.realize_inf, realize_fIsOrd (M_trans r α),
    realize_allLast, Language.Formula.realize_iff, Language.Formula.realize_sup,
    Language.Formula.realize_relabel, realize_fMem, realize_fBit0 r α hα, realize_fBit1 r α hα]
  (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
  constructor
  · rintro ⟨hord, hdom⟩
    obtain ⟨δ, hδlt, hδeq⟩ := (isOrdinal_M_iff r α (v 0)).1 hord
    suffices h : δ = α by rw [hδeq, h]
    apply le_antisymm
    · rw [← not_lt]
      intro hαδ
      have hmem : α.toZFSet ∈ (v 0 : ZFSet.{0}) := by
        rw [hδeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 hαδ
      rcases (hdom (mkOrd r α α hα)).1 (by simpa [mkOrd] using hmem) with
        ⟨β, hβα, heq, _⟩ | ⟨β, hβα, heq, _⟩
      all_goals
        simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.snoc_last, mkOrd] at heq
        have := Ordinal.toZFSet_injective heq
        exact (ne_of_lt hβα) this.symm
    · rw [← not_lt]
      intro hδα
      have hbit : (∃ β, ∃ hβ : β < α, δ.toZFSet = β.toZFSet ∧ r ⟨β, lt_trans hβ hα⟩ = false) ∨
          (∃ β, ∃ hβ : β < α, δ.toZFSet = β.toZFSet ∧ r ⟨β, lt_trans hβ hα⟩ = true) := by
        cases hr : r ⟨δ, lt_trans hδα hα⟩
        · exact Or.inl ⟨δ, hδα, rfl, hr⟩
        · exact Or.inr ⟨δ, hδα, rfl, hr⟩
      have hmem := (hdom (mkOrd r α δ hδlt)).2 (by simpa [mkOrd] using hbit)
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hmem)
      rw [hδeq, Ordinal.toZFSet_mem_toZFSet_iff] at hmem
      exact lt_irrefl δ hmem
  · intro hv
    refine ⟨hv ▸ ZFSet.isOrdinal_toZFSet α, fun x => ?_⟩
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    rw [hv]
    constructor
    · intro hx
      obtain ⟨β, hβα, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 hx
      cases hr : r ⟨β, lt_trans hβα hα⟩
      · exact Or.inl ⟨β, hβα, hβeq.symm, hr⟩
      · exact Or.inr ⟨β, hβα, hβeq.symm, hr⟩
    · rintro (⟨β, hβα, hβeq, _⟩ | ⟨β, hβα, hβeq, _⟩)
      all_goals
        rw [hβeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 hβα

private lemma realize_fOrdAddNat (v : Fin 3 → El r α)
    {γ : Ordinal.{0}} (hγlt : γ < omega2) (hγeq : (v 0 : ZFSet.{0}) = γ.toZFSet)
    {n : ℕ} (hneq : (v 1 : ZFSet.{0}) = (n : Ordinal.{0}).toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fOrdAddNat v ↔
      (v 2 : ZFSet.{0}) = (γ + (n : Ordinal.{0})).toZFSet := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fOrdAddNat, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_relabel, realize_allLast, Language.Formula.realize_imp,
    Language.Formula.realize_sup, realize_fIsEmpty r α, realize_fPairMem r α,
    realize_fMem, realize_fEq, realize_fIsSucc r α]
  constructor
  · rintro ⟨f, ⟨⟨⟨z0, hz0, hz0f⟩, hnf⟩, huniq⟩, hstep⟩
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hz0 hz0f hnf huniq hstep)
    have h0f : ZFSet.pair (0 : Ordinal.{0}).toZFSet γ.toZFSet ∈ f.1 := by
      rw [Ordinal.toZFSet_zero, ← hz0, ← hγeq]; exact hz0f
    have hind : ∀ k : ℕ, k ≤ n →
        ZFSet.pair (k : Ordinal.{0}).toZFSet (γ + (k : Ordinal.{0})).toZFSet ∈ f.1 := by
      intro k
      induction k with
      | zero => intro _; simpa using h0f
      | succ j ih =>
        intro hj
        have hjn : j < n := Nat.lt_of_succ_le hj
        have hjf := ih (le_of_lt hjn)
        have hjlt : (j : Ordinal.{0}) < omega2 := lt_trans (nat_lt_omega0 j) omega0_lt_omega2
        have hγjlt : γ + (j : Ordinal.{0}) < omega2 :=
          add_nat_lt_of_lt_limit isSuccLimit_omega2 hγlt j
        have hjmem : (j : Ordinal.{0}).toZFSet ∈ (v 1 : ZFSet.{0}) := by
          rw [hneq, Ordinal.toZFSet_mem_toZFSet_iff]
          exact Nat.cast_lt.2 hjn
        obtain ⟨j', d', ⟨hj'eq, hd'eq⟩, hj'f⟩ :=
          hstep (mkOrd r α j hjlt) (by simpa [mkOrd] using hjmem)
            (mkOrd r α (γ + j) hγjlt) (by simpa [mkOrd] using hjf)
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hj'eq hd'eq hj'f)
        have hj' : j'.1 = ((j + 1 : ℕ) : Ordinal.{0}).toZFSet := by
          rw [hj'eq, Nat.cast_succ, Ordinal.toZFSet_add_one]
        have hd' : d'.1 = (γ + ((j + 1 : ℕ) : Ordinal.{0})).toZFSet := by
          rw [hd'eq, Nat.cast_succ, ← add_assoc, Ordinal.toZFSet_add_one]
        rw [hj', hd'] at hj'f
        exact hj'f
    have hnf' := hind n (le_refl n)
    have hnlt : (n : Ordinal.{0}) < omega2 := lt_trans (nat_lt_omega0 n) omega0_lt_omega2
    have hγnlt : γ + (n : Ordinal.{0}) < omega2 :=
      add_nat_lt_of_lt_limit isSuccLimit_omega2 hγlt n
    have heq := huniq (mkOrd r α n hnlt) (Or.inr (Subtype.ext (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hneq.symm)))
      (v 2) (mkOrd r α (γ + n) hγnlt)
      (by simpa [mkOrd, hneq] using hnf) (by simpa [mkOrd] using hnf')
    exact congrArg Subtype.val heq
  · intro hv2
    let xs : List ZFSet.{0} :=
      (List.range (n + 1)).map fun (k : ℕ) =>
        ZFSet.pair (k : Ordinal.{0}).toZFSet (γ + (k : Ordinal.{0})).toZFSet
    have hxs : ∀ x ∈ xs, x ∈ M_of r α := by
      intro x hx
      rcases List.mem_map.1 hx with ⟨k, _, rfl⟩
      exact pair_mem_constructible_limit isSuccLimit_omega2
        (ord_mem_M r α (lt_trans (nat_lt_omega0 k) omega0_lt_omega2))
        (ord_mem_M r α (add_nat_lt_of_lt_limit isSuccLimit_omega2 hγlt k))
    obtain ⟨S, hSM, hSmem⟩ := list_to_zfset_mem_constructible_limit isSuccLimit_omega2 xs hxs
    refine ⟨⟨S, hSM⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · refine ⟨mkOrd r α 0 (lt_trans Ordinal.omega0_pos omega0_lt_omega2), ?_, ?_⟩
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact Ordinal.toZFSet_zero
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
        rw [hγeq, hSmem]
        exact List.mem_map.2 ⟨0, List.mem_range.2 (Nat.zero_lt_succ n), by simp⟩
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      rw [hneq, hv2, hSmem]
      exact List.mem_map.2 ⟨n, List.mem_range.2 (Nat.lt_succ_self n), rfl⟩
    · intro i _ d₁ d₂ h1 h2
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at h1 h2)
      rw [hSmem] at h1 h2
      rcases List.mem_map.1 h1 with ⟨k₁, _, hk₁⟩
      rcases List.mem_map.1 h2 with ⟨k₂, _, hk₂⟩
      obtain ⟨ha₁, hb₁⟩ := ZFSet.pair_injective hk₁
      obtain ⟨ha₂, hb₂⟩ := ZFSet.pair_injective hk₂
      have hk : k₁ = k₂ := Nat.cast_injective (Ordinal.toZFSet_injective (ha₁.trans ha₂.symm))
      subst hk
      exact Subtype.ext (hb₁.symm.trans hb₂)
    · intro i hi d hd
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hi hd)
      rw [hSmem] at hd
      rcases List.mem_map.1 hd with ⟨k, hk, hkeq⟩
      obtain ⟨hi_eq, hd_eq⟩ := ZFSet.pair_injective hkeq
      rw [hneq, ← hi_eq, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt] at hi
      refine ⟨mkOrd r α ((k + 1 : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 (k + 1)) omega0_lt_omega2),
        mkOrd r α (γ + ((k + 1 : ℕ) : Ordinal.{0}))
          (add_nat_lt_of_lt_limit isSuccLimit_omega2 hγlt (k + 1)), ⟨?_, ?_⟩, ?_⟩
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [← hi_eq, Nat.cast_succ, Ordinal.toZFSet_add_one]
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [← hd_eq, Nat.cast_succ, ← add_assoc, Ordinal.toZFSet_add_one]
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
        rw [hSmem]
        exact List.mem_map.2 ⟨k + 1, List.mem_range.2 (Nat.succ_lt_succ hi), rfl⟩

private lemma realize_fDouble (v : Fin 2 → El r α)
    {n : ℕ} (hneq : (v 0 : ZFSet.{0}) = (n : Ordinal.{0}).toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fDouble v ↔
      (v 1 : ZFSet.{0}) = ((2 * n : ℕ) : Ordinal.{0}).toZFSet := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fDouble, Language.Formula.realize_relabel]
  rw [realize_fOrdAddNat r α _ (lt_trans (nat_lt_omega0 n) omega0_lt_omega2) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hneq)
    (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hneq)]
  simp [two_mul]

private lemma realize_fQuad (v : Fin 2 → El r α)
    {n : ℕ} (hneq : (v 0 : ZFSet.{0}) = (n : Ordinal.{0}).toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fQuad v ↔
      (v 1 : ZFSet.{0}) = ((4 * n : ℕ) : Ordinal.{0}).toZFSet := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [fQuad, realize_exLast, Language.Formula.realize_inf, Language.Formula.realize_relabel]
  constructor
  · rintro ⟨d, hd1, hd2⟩
    rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hneq)] at hd1
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hd1)
    rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hd1)] at hd2
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hd2)
    simpa [show 2 * (2 * n) = 4 * n by omega] using hd2
  · intro hv1
    refine ⟨mkOrd r α ((2 * n : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 (2 * n)) omega0_lt_omega2), ?_, ?_⟩
    · rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hneq)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      simpa [show 2 * (2 * n) = 4 * n by omega] using hv1

private lemma realize_fEnc (hα : α < omega2) (v : Fin 3 → El r α)
    {γ₂ : Ordinal.{0}} (hγ₂ : γ₂ + Ordinal.omega0 ≤ α)
    (hγ₂eq : (v 0 : ZFSet.{0}) = γ₂.toZFSet)
    {k : ℕ} (hkeq : (v 1 : ZFSet.{0}) = (k : Ordinal.{0}).toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fEnc v ↔
      (v 2 : ZFSet.{0}) =
        (encPrefix (fun i => r ⟨γ₂ + ((2 * i : ℕ) : Ordinal.{0}),
          Set.mem_Iio.2 (lt_trans (lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 (2 * i)) γ₂) hγ₂) hα)⟩)
          k : Ordinal.{0}).toZFSet := by
  letI := zfStruct (M_of r α) (A_of r α)
  have hγ₂lt : γ₂ < omega2 :=
    lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₂ Ordinal.omega0_pos) hγ₂) hα
  let b : ℕ → Bool := fun i =>
    r ⟨γ₂ + ((2 * i : ℕ) : Ordinal.{0}),
      Set.mem_Iio.2 (lt_trans (lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 (2 * i)) γ₂) hγ₂) hα)⟩
  simp only [fEnc, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_relabel, realize_allLast, Language.Formula.realize_imp,
    Language.Formula.realize_sup, realize_fIsEmpty r α, realize_fPairMem r α,
    realize_fMem, realize_fEq, realize_fIsSucc r α]
  constructor
  · rintro ⟨f, ⟨⟨⟨z0, hz0, hz0f⟩, hkf⟩, huniq⟩, hstep⟩
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hz0 hz0f hkf huniq hstep)
    have h0f : ZFSet.pair (0 : Ordinal.{0}).toZFSet (0 : Ordinal.{0}).toZFSet ∈ f.1 := by
      simpa [hz0] using hz0f
    have hind : ∀ j : ℕ, j ≤ k →
        ZFSet.pair (j : Ordinal.{0}).toZFSet (encPrefix b j : Ordinal.{0}).toZFSet ∈ f.1 := by
      intro j
      induction j with
      | zero => intro _; simpa [encPrefix] using h0f
      | succ i ih =>
        intro hi
        have hik : i < k := Nat.lt_of_succ_le hi
        have hif := ih (le_of_lt hik)
        have hilt : (i : Ordinal.{0}) < omega2 := lt_trans (nat_lt_omega0 i) omega0_lt_omega2
        have hel : (encPrefix b i : Ordinal.{0}) < omega2 :=
          lt_trans (nat_lt_omega0 _) omega0_lt_omega2
        have himem : (i : Ordinal.{0}).toZFSet ∈ (v 1 : ZFSet.{0}) := by
          rw [hkeq, Ordinal.toZFSet_mem_toZFSet_iff]
          exact Nat.cast_lt.2 hik
        obtain ⟨i1, d, d1, d2, twoi, idx, w,
          ⟨⟨⟨⟨⟨⟨⟨hi1, hd⟩, hd1⟩, hd2⟩, htwoi⟩, hidx⟩, hwf⟩, hbit⟩⟩ :=
          hstep (mkOrd r α i hilt) (by simpa [mkOrd] using himem)
            (mkOrd r α (encPrefix b i) hel) (by simpa [mkOrd] using hif)
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hi1 hd1 hd2 hwf)
        have hi1' : i1.1 = ((i + 1 : ℕ) : Ordinal.{0}).toZFSet := by
          rw [hi1, Nat.cast_succ, Ordinal.toZFSet_add_one]
        rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)] at hd
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hd)
        have hd1' : d1.1 = ((2 * encPrefix b i + 1 : ℕ) : Ordinal.{0}).toZFSet := by
          rw [hd1, hd, Nat.cast_succ, Ordinal.toZFSet_add_one]
        have hd2' : d2.1 = ((2 * encPrefix b i + 2 : ℕ) : Ordinal.{0}).toZFSet := by
          rw [hd2, hd1', show ((2 * encPrefix b i + 2 : ℕ) : Ordinal.{0}) = ((2 * encPrefix b i + 1 : ℕ) : Ordinal.{0}) + 1 by norm_cast, Ordinal.toZFSet_add_one]
        rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)] at htwoi
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at htwoi)
        rw [realize_fOrdAddNat r α _ hγ₂lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact htwoi)] at hidx
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hidx)
        rcases hbit with ⟨hb0, hweq⟩ | ⟨hb1, hweq⟩
        · rw [realize_fBit0 r α hα] at hb0
          obtain ⟨β, hβα, hβeq, hbr⟩ := hb0
          (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]
            at hβeq hweq)
          have hβ : β = γ₂ + ((2 * i : ℕ) : Ordinal.{0}) :=
            (Ordinal.toZFSet_injective (hidx.symm.trans hβeq)).symm
          have hbi : b i = false := by
            simp only [b]
            convert hbr using 2
            exact Subtype.ext hβ.symm
          have hw : w.1 = (encPrefix b (i + 1) : Ordinal.{0}).toZFSet := by
            rw [congrArg Subtype.val hweq, hd1', encPrefix, hbi]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
          rw [hi1', hw] at hwf
          exact hwf
        · rw [realize_fBit1 r α hα] at hb1
          obtain ⟨β, hβα, hβeq, hbr⟩ := hb1
          (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]
            at hβeq hweq)
          have hβ : β = γ₂ + ((2 * i : ℕ) : Ordinal.{0}) :=
            (Ordinal.toZFSet_injective (hidx.symm.trans hβeq)).symm
          have hbi : b i = true := by
            simp only [b]
            convert hbr using 2
            exact Subtype.ext hβ.symm
          have hw : w.1 = (encPrefix b (i + 1) : Ordinal.{0}).toZFSet := by
            rw [congrArg Subtype.val hweq, hd2', encPrefix, hbi]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
          rw [hi1', hw] at hwf
          exact hwf
    have hkf' := hind k (le_refl k)
    have hklt : (k : Ordinal.{0}) < omega2 := lt_trans (nat_lt_omega0 k) omega0_lt_omega2
    have heklt : (encPrefix b k : Ordinal.{0}) < omega2 :=
      lt_trans (nat_lt_omega0 _) omega0_lt_omega2
    have heq := huniq (mkOrd r α k hklt) (Or.inr (Subtype.ext (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hkeq.symm)))
      (v 2) (mkOrd r α (encPrefix b k) heklt)
      (by simpa [mkOrd, hkeq] using hkf) (by simpa [mkOrd] using hkf')
    exact congrArg Subtype.val heq
  · intro hv2
    let xs : List ZFSet.{0} :=
      (List.range (k + 1)).map fun (j : ℕ) =>
        ZFSet.pair (j : Ordinal.{0}).toZFSet (encPrefix b j : Ordinal.{0}).toZFSet
    have hxs : ∀ x ∈ xs, x ∈ M_of r α := by
      intro x hx
      rcases List.mem_map.1 hx with ⟨j, _, rfl⟩
      exact pair_mem_constructible_limit isSuccLimit_omega2
        (ord_mem_M r α (lt_trans (nat_lt_omega0 j) omega0_lt_omega2))
        (ord_mem_M r α (lt_trans (nat_lt_omega0 _) omega0_lt_omega2))
    obtain ⟨S, hSM, hSmem⟩ := list_to_zfset_mem_constructible_limit isSuccLimit_omega2 xs hxs
    refine ⟨⟨S, hSM⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · refine ⟨mkOrd r α 0 (lt_trans Ordinal.omega0_pos omega0_lt_omega2), ?_, ?_⟩
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact Ordinal.toZFSet_zero
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
        rw [hSmem]
        exact List.mem_map.2 ⟨0, List.mem_range.2 (Nat.zero_lt_succ k), by simp [encPrefix]⟩
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      rw [hkeq, hv2, hSmem]
      exact List.mem_map.2 ⟨k, List.mem_range.2 (Nat.lt_succ_self k), rfl⟩
    · intro i _ u₁ u₂ h1 h2
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at h1 h2)
      rw [hSmem] at h1 h2
      rcases List.mem_map.1 h1 with ⟨j₁, _, hj₁⟩
      rcases List.mem_map.1 h2 with ⟨j₂, _, hj₂⟩
      obtain ⟨ha₁, hb₁⟩ := ZFSet.pair_injective hj₁
      obtain ⟨ha₂, hb₂⟩ := ZFSet.pair_injective hj₂
      have hj : j₁ = j₂ := Nat.cast_injective (Ordinal.toZFSet_injective (ha₁.trans ha₂.symm))
      subst hj
      exact Subtype.ext (hb₁.symm.trans hb₂)
    · intro i hi u hu
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hi hu)
      rw [hSmem] at hu
      rcases List.mem_map.1 hu with ⟨j, _, hjeq⟩
      obtain ⟨hi_eq, hu_eq⟩ := ZFSet.pair_injective hjeq
      rw [hkeq, ← hi_eq, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt] at hi
      let e := encPrefix b j
      have hidxlt : γ₂ + ((2 * j : ℕ) : Ordinal.{0}) < α :=
        lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 (2 * j)) γ₂) hγ₂
      refine ⟨
        mkOrd r α ((j + 1 : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
        mkOrd r α ((2 * e : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
        mkOrd r α ((2 * e + 1 : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
        mkOrd r α ((2 * e + 2 : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
        mkOrd r α ((2 * j : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
        mkOrd r α (γ₂ + ((2 * j : ℕ) : Ordinal.{0})) (lt_trans hidxlt hα),
        mkOrd r α (encPrefix b (j + 1)) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
        ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [← hi_eq, Nat.cast_succ, Ordinal.toZFSet_add_one]
      · rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hu_eq.symm)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rfl
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [show ((2 * e + 2 : ℕ) : Ordinal.{0}) = ((2 * e + 1 : ℕ) : Ordinal.{0}) + 1 by norm_cast, Ordinal.toZFSet_add_one]
      · rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hi_eq.symm)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      · rw [realize_fOrdAddNat r α _ hγ₂lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
        rw [hSmem]
        exact List.mem_map.2 ⟨j + 1, List.mem_range.2 (Nat.succ_lt_succ hi), rfl⟩
      · cases hbj : b j
        · left
          refine ⟨?_, ?_⟩
          · rw [realize_fBit0 r α hα]
            exact ⟨γ₂ + ((2 * j : ℕ) : Ordinal.{0}), hidxlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hbj⟩
          · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); apply Subtype.ext
            simp [mkOrd, encPrefix, hbj, e]
        · right
          refine ⟨?_, ?_⟩
          · rw [realize_fBit1 r α hα]
            exact ⟨γ₂ + ((2 * j : ℕ) : Ordinal.{0}), hidxlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hbj⟩
          · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); apply Subtype.ext
            simp [mkOrd, encPrefix, hbj, e]

/-- Extract the real written by Player 1 on even positions of block `[l, l + ω)`. -/
def p1BlockReal (r : Set.Iio omega2 → Bool) (l : Ordinal.{0}) (hl : l < omega2) : ℕ → Bool :=
  fun m => r ⟨l + ((2 * m : ℕ) : Ordinal.{0}),
    add_nat_lt_of_lt_limit isSuccLimit_omega2 hl (2 * m)⟩

/-- Extract the real written by Player 2 on odd positions of block `[l, l + ω)`. -/
def p2BlockReal (r : Set.Iio omega2 → Bool) (l : Ordinal.{0}) (hl : l < omega2) : ℕ → Bool :=
  fun n => r ⟨l + ((2 * n + 1 : ℕ) : Ordinal.{0}),
    add_nat_lt_of_lt_limit isSuccLimit_omega2 hl (2 * n + 1)⟩

/-- The set of reals encoded by Player 1 on limit blocks before `γ`. -/
def encodedSet (r : Set.Iio omega2 → Bool) (γ : Ordinal.{0}) (hγ : γ < omega2) : Set (ℕ → Bool) :=
  { x | ∃ (l : Ordinal.{0}) (hl : l < γ), Order.IsSuccLimit l ∧
      x = p1BlockReal r l (lt_trans hl hγ) }

/-- Validity of the perfect-set game play in `[γ, γ + ω)`. -/
def playValid (r : Set.Iio omega2 → Bool) (γ : Ordinal.{0}) (hγ : γ < omega2) : Prop :=
  ∀ N : ℕ, ∃ m ≥ N,
    r ⟨γ + ((4 * m : ℕ) : Ordinal.{0}), add_nat_lt_of_lt_limit isSuccLimit_omega2 hγ (4 * m)⟩ = true

/-- Output real of the perfect-set game play in `[γ, γ + ω)`. -/
def playReal (r : Set.Iio omega2 → Bool) (γ : Ordinal.{0}) (hγ : γ < omega2) : ℕ → Bool :=
  fun m =>
    if r ⟨γ + ((4 * m : ℕ) : Ordinal.{0}), add_nat_lt_of_lt_limit isSuccLimit_omega2 hγ (4 * m)⟩
    then r ⟨γ + ((4 * m + 1 : ℕ) : Ordinal.{0}), add_nat_lt_of_lt_limit isSuccLimit_omega2 hγ (4 * m + 1)⟩
    else r ⟨γ + ((4 * m + 2 : ℕ) : Ordinal.{0}), add_nat_lt_of_lt_limit isSuccLimit_omega2 hγ (4 * m + 2)⟩

/-- Simulated Player 1 move at step `k` for strategy code `z` against Player 2 bit-stream `b`. -/
def simMoveA (z b : ℕ → Bool) (k : ℕ) : Bool :=
  z (encPrefix b k)

/-- Validity of simulated play of `z` against `b`. -/
def simValid (z b : ℕ → Bool) : Prop :=
  ∀ N : ℕ, ∃ m ≥ N, simMoveA z b (2 * m) = true

/-- Output real of simulated play of `z` against `b`. -/
def simReal (z b : ℕ → Bool) : ℕ → Bool :=
  fun m =>
    if simMoveA z b (2 * m) then b (2 * m) else simMoveA z b (2 * m + 1)

/-- The winning condition at a limit-of-limit stage `γ < ω₂`. -/
def WinAt (r : Set.Iio omega2 → Bool) (γ : Ordinal.{0}) (hγ : γ < omega2) : Prop :=
  playValid r γ hγ ∧
  playReal r γ hγ ∈ encodedSet r γ hγ ∧
  let z := p2BlockReal r (γ + Ordinal.omega0) (add_omega0_lt_omega2 hγ)
  let b := p1BlockReal r (γ + Ordinal.omega0 + Ordinal.omega0)
    (add_omega0_lt_omega2 (add_omega0_lt_omega2 hγ))
  (¬ simValid z b ∨ simReal z b ∉ encodedSet r γ hγ)

private lemma realize_fBlockBit1 (hα : α < omega2) (v : Fin 2 → El r α)
    {l : Ordinal.{0}} (hl : l + Ordinal.omega0 ≤ α) (hleq : (v 0 : ZFSet.{0}) = l.toZFSet)
    {m : ℕ} (hmeq : (v 1 : ZFSet.{0}) = (m : Ordinal.{0}).toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fBlockBit1 v ↔
      p1BlockReal r l
        (lt_trans (lt_of_lt_of_le (lt_add_of_pos_right l Ordinal.omega0_pos) hl) hα) m = true := by
  letI := zfStruct (M_of r α) (A_of r α)
  have hllt : l < omega2 :=
    lt_trans (lt_of_lt_of_le (lt_add_of_pos_right l Ordinal.omega0_pos) hl) hα
  have hidxlt : l + ((2 * m : ℕ) : Ordinal.{0}) < α :=
    lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 (2 * m)) l) hl
  simp only [fBlockBit1, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_relabel, realize_fBit1 r α hα]
  constructor
  · rintro ⟨dm, idx, ⟨hdm, hidx⟩, ⟨β, hβα, hβeq, hbr⟩⟩
    rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq)] at hdm
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hdm)
    rw [realize_fOrdAddNat r α _ hllt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hleq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hdm)] at hidx
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hidx hβeq)
    have hβ : β = l + ((2 * m : ℕ) : Ordinal.{0}) :=
      (Ordinal.toZFSet_injective (hidx.symm.trans hβeq)).symm
    simp only [p1BlockReal]
    convert hbr using 2
    exact Subtype.ext hβ.symm
  · intro hr
    refine ⟨mkOrd r α ((2 * m : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
      mkOrd r α (l + ((2 * m : ℕ) : Ordinal.{0})) (lt_trans hidxlt hα), ⟨?_, ?_⟩, ?_⟩
    · rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fOrdAddNat r α _ hllt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hleq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · exact ⟨l + ((2 * m : ℕ) : Ordinal.{0}), hidxlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hr⟩

private lemma realize_fPlayBit1 (hα : α < omega2) (v : Fin 2 → El r α)
    {γ : Ordinal.{0}} (hγ : γ + Ordinal.omega0 ≤ α) (hγeq : (v 0 : ZFSet.{0}) = γ.toZFSet)
    {m : ℕ} (hmeq : (v 1 : ZFSet.{0}) = (m : Ordinal.{0}).toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fPlayBit1 v ↔
      playReal r γ
        (lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ Ordinal.omega0_pos) hγ) hα) m = true := by
  letI := zfStruct (M_of r α) (A_of r α)
  have hγlt : γ < omega2 :=
    lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ Ordinal.omega0_pos) hγ) hα
  have h0lt : γ + ((4 * m : ℕ) : Ordinal.{0}) < α :=
    lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 _) γ) hγ
  have h1lt : γ + ((4 * m + 1 : ℕ) : Ordinal.{0}) < α :=
    lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 _) γ) hγ
  have h2lt : γ + ((4 * m + 2 : ℕ) : Ordinal.{0}) < α :=
    lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 _) γ) hγ
  simp only [fPlayBit1, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_sup, Language.Formula.realize_relabel,
    realize_fIsSucc r α, realize_fBit0 r α hα, realize_fBit1 r α hα]
  constructor
  · rintro ⟨q, p0, p1, p2, ⟨⟨⟨hq, hp0⟩, hp1⟩, hp2⟩, hbit⟩
    rw [realize_fQuad r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq)] at hq
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hq)
    rw [realize_fOrdAddNat r α _ hγlt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγeq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hq)] at hp0
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hp0 hp1 hp2)
    have hp1' : p1.1 = (γ + ((4 * m + 1 : ℕ) : Ordinal.{0})).toZFSet := by
      rw [hp1, hp0, Nat.cast_succ, ← add_assoc, Ordinal.toZFSet_add_one]
    have hp2' : p2.1 = (γ + ((4 * m + 2 : ℕ) : Ordinal.{0})).toZFSet := by
      rw [hp2, hp1', show ((4 * m + 2 : ℕ) : Ordinal.{0}) = ((4 * m + 1 : ℕ) : Ordinal.{0}) + 1 by norm_cast, ← add_assoc, Ordinal.toZFSet_add_one]
    rcases hbit with ⟨⟨β0, _, hβ0, hr0⟩, ⟨β2, _, hβ2, hr2⟩⟩ | ⟨⟨β0, _, hβ0, hr0⟩, ⟨β1, _, hβ1, hr1⟩⟩
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hβ0 hβ2)
      have e0 : β0 = γ + ((4 * m : ℕ) : Ordinal.{0}) :=
        (Ordinal.toZFSet_injective (hp0.symm.trans hβ0)).symm
      have e2 : β2 = γ + ((4 * m + 2 : ℕ) : Ordinal.{0}) :=
        (Ordinal.toZFSet_injective (hp2'.symm.trans hβ2)).symm
      have hr0' : r ⟨γ + ((4 * m : ℕ) : Ordinal.{0}), lt_trans h0lt hα⟩ = false := by
        convert hr0 using 2; exact Subtype.ext e0.symm
      have hr2' : r ⟨γ + ((4 * m + 2 : ℕ) : Ordinal.{0}), lt_trans h2lt hα⟩ = true := by
        convert hr2 using 2; exact Subtype.ext e2.symm
      simp only [playReal]
      rw [hr0']
      exact hr2'
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hβ0 hβ1)
      have e0 : β0 = γ + ((4 * m : ℕ) : Ordinal.{0}) :=
        (Ordinal.toZFSet_injective (hp0.symm.trans hβ0)).symm
      have e1 : β1 = γ + ((4 * m + 1 : ℕ) : Ordinal.{0}) :=
        (Ordinal.toZFSet_injective (hp1'.symm.trans hβ1)).symm
      have hr0' : r ⟨γ + ((4 * m : ℕ) : Ordinal.{0}), lt_trans h0lt hα⟩ = true := by
        convert hr0 using 2; exact Subtype.ext e0.symm
      have hr1' : r ⟨γ + ((4 * m + 1 : ℕ) : Ordinal.{0}), lt_trans h1lt hα⟩ = true := by
        convert hr1 using 2; exact Subtype.ext e1.symm
      simp only [playReal]
      rw [hr0']
      exact hr1'
  · intro hy
    refine ⟨
      mkOrd r α ((4 * m : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
      mkOrd r α (γ + ((4 * m : ℕ) : Ordinal.{0})) (lt_trans h0lt hα),
      mkOrd r α (γ + ((4 * m + 1 : ℕ) : Ordinal.{0})) (lt_trans h1lt hα),
      mkOrd r α (γ + ((4 * m + 2 : ℕ) : Ordinal.{0})) (lt_trans h2lt hα),
      ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [realize_fQuad r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fOrdAddNat r α _ hγlt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγeq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [Nat.cast_succ, ← add_assoc, Ordinal.toZFSet_add_one]
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [show ((4 * m + 2 : ℕ) : Ordinal.{0}) = ((4 * m + 1 : ℕ) : Ordinal.{0}) + 1 by norm_cast, ← add_assoc, Ordinal.toZFSet_add_one]
    · simp only [playReal] at hy
      cases hctrl : r ⟨γ + ((4 * m : ℕ) : Ordinal.{0}), lt_trans h0lt hα⟩
      · rw [hctrl] at hy; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hy)
        left
        exact ⟨⟨γ + ((4 * m : ℕ) : Ordinal.{0}), h0lt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hctrl⟩,
          ⟨γ + ((4 * m + 2 : ℕ) : Ordinal.{0}), h2lt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hy⟩⟩
      · rw [hctrl] at hy; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hy)
        right
        exact ⟨⟨γ + ((4 * m : ℕ) : Ordinal.{0}), h0lt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hctrl⟩,
          ⟨γ + ((4 * m + 1 : ℕ) : Ordinal.{0}), h1lt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hy⟩⟩

private lemma realize_fSimA1 (hα : α < omega2) (v : Fin 3 → El r α)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : γ₁ + Ordinal.omega0 ≤ α) (hγ₂ : γ₂ + Ordinal.omega0 ≤ α)
    (hγ₁eq : (v 0 : ZFSet.{0}) = γ₁.toZFSet) (hγ₂eq : (v 1 : ZFSet.{0}) = γ₂.toZFSet)
    {k : ℕ} (hkeq : (v 2 : ZFSet.{0}) = (k : Ordinal.{0}).toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fSimA1 v ↔
      simMoveA
        (p2BlockReal r γ₁
          (lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₁ Ordinal.omega0_pos) hγ₁) hα))
        (p1BlockReal r γ₂
          (lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₂ Ordinal.omega0_pos) hγ₂) hα))
        k = true := by
  letI := zfStruct (M_of r α) (A_of r α)
  have hγ₁lt : γ₁ < omega2 :=
    lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₁ Ordinal.omega0_pos) hγ₁) hα
  have hγ₂lt : γ₂ < omega2 :=
    lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₂ Ordinal.omega0_pos) hγ₂) hα
  let b := p1BlockReal r γ₂ hγ₂lt
  let e := encPrefix b k
  simp only [fSimA1, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_relabel, realize_fIsSucc r α, realize_fBit1 r α hα]
  constructor
  · rintro ⟨ev, dv, d1v, idxv, ⟨⟨⟨⟨hev, hdv⟩, hd1v⟩, hidxv⟩, ⟨β, _, hβeq, hbr⟩⟩⟩
    rw [realize_fEnc r α hα _ hγ₂ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hkeq)] at hev
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hev)
    rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hev)] at hdv
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hdv hd1v)
    have hd1v' : d1v.1 = ((2 * e + 1 : ℕ) : Ordinal.{0}).toZFSet := by
      rw [hd1v, hdv, Nat.cast_succ, Ordinal.toZFSet_add_one]; rfl
    rw [realize_fOrdAddNat r α _ hγ₁lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₁eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hd1v')] at hidxv
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hidxv hβeq)
    have hβ : β = γ₁ + ((2 * e + 1 : ℕ) : Ordinal.{0}) :=
      (Ordinal.toZFSet_injective (hidxv.symm.trans hβeq)).symm
    simp only [simMoveA, p2BlockReal]
    convert hbr using 2
    exact Subtype.ext hβ.symm
  · intro ha
    have hidxlt : γ₁ + ((2 * e + 1 : ℕ) : Ordinal.{0}) < α :=
      lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 _) γ₁) hγ₁
    refine ⟨
      mkOrd r α e (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
      mkOrd r α ((2 * e : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
      mkOrd r α ((2 * e + 1 : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
      mkOrd r α (γ₁ + ((2 * e + 1 : ℕ) : Ordinal.{0})) (lt_trans hidxlt hα),
      ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [realize_fEnc r α hα _ hγ₂ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hkeq)]
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rfl
    · rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
    · rw [realize_fOrdAddNat r α _ hγ₁lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₁eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · exact ⟨γ₁ + ((2 * e + 1 : ℕ) : Ordinal.{0}), hidxlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), ha⟩

private lemma realize_fSimY1 (hα : α < omega2) (v : Fin 3 → El r α)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : γ₁ + Ordinal.omega0 ≤ α) (hγ₂ : γ₂ + Ordinal.omega0 ≤ α)
    (hγ₁eq : (v 0 : ZFSet.{0}) = γ₁.toZFSet) (hγ₂eq : (v 1 : ZFSet.{0}) = γ₂.toZFSet)
    {m : ℕ} (hmeq : (v 2 : ZFSet.{0}) = (m : Ordinal.{0}).toZFSet) :
    @Language.Formula.Realize setPredLang (El r α) (zfStruct (M_of r α) (A_of r α)) _ fSimY1 v ↔
      simReal
        (p2BlockReal r γ₁
          (lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₁ Ordinal.omega0_pos) hγ₁) hα))
        (p1BlockReal r γ₂
          (lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₂ Ordinal.omega0_pos) hγ₂) hα))
        m = true := by
  letI := zfStruct (M_of r α) (A_of r α)
  have hγ₁lt : γ₁ < omega2 :=
    lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₁ Ordinal.omega0_pos) hγ₁) hα
  have hγ₂lt : γ₂ < omega2 :=
    lt_trans (lt_of_lt_of_le (lt_add_of_pos_right γ₂ Ordinal.omega0_pos) hγ₂) hα
  let z := p2BlockReal r γ₁ hγ₁lt
  let b := p1BlockReal r γ₂ hγ₂lt
  simp only [fSimY1, realize_exLast, Language.Formula.realize_inf,
    Language.Formula.realize_sup, Language.Formula.realize_not,
    Language.Formula.realize_relabel, realize_fIsSucc r α, realize_fBit1 r α hα]
  constructor
  · rintro ⟨twoM, twoM1, fourM, idxB, ⟨⟨⟨⟨h2m, h2m1⟩, h4m⟩, hidxB⟩, hdisj⟩⟩
    rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq)] at h2m
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at h2m h2m1)
    have h2m1' : twoM1.1 = ((2 * m + 1 : ℕ) : Ordinal.{0}).toZFSet := by
      rw [h2m1, h2m, Nat.cast_succ, Ordinal.toZFSet_add_one]
    rw [realize_fQuad r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq)] at h4m
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at h4m)
    rw [realize_fOrdAddNat r α _ hγ₂lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact h4m)] at hidxB
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hidxB)
    rcases hdisj with ⟨ha0, ha1⟩ | ⟨ha0, hb1⟩
    · rw [realize_fSimA1 r α hα _ hγ₁ hγ₂ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₁eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq)
        (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact h2m)] at ha0
      rw [realize_fSimA1 r α hα _ hγ₁ hγ₂ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₁eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq)
        (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact h2m1')] at ha1
      have ha0f : simMoveA z b (2 * m) = false := Bool.eq_false_iff.2 ha0
      simp only [simReal, z, b] at ha0f ha1 ⊢
      rw [ha0f]; exact ha1
    · rw [realize_fSimA1 r α hα _ hγ₁ hγ₂ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₁eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq)
        (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact h2m)] at ha0
      obtain ⟨β, _, hβeq, hbr⟩ := hb1
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hβeq)
      have hβ : β = γ₂ + ((4 * m : ℕ) : Ordinal.{0}) :=
        (Ordinal.toZFSet_injective (hidxB.symm.trans hβeq)).symm
      have hb2m : b (2 * m) = true := by
        simp only [b, p1BlockReal]
        convert hbr using 2
        exact Subtype.ext (by dsimp only; rw [hβ, show 2 * (2 * m) = 4 * m by omega])
      simp only [simReal, z, b] at ha0 hb2m ⊢
      rw [ha0]; exact hb2m
  · intro hy
    have hidxlt : γ₂ + ((4 * m : ℕ) : Ordinal.{0}) < α :=
      lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 _) γ₂) hγ₂
    refine ⟨
      mkOrd r α ((2 * m : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
      mkOrd r α ((2 * m + 1 : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
      mkOrd r α ((4 * m : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
      mkOrd r α (γ₂ + ((4 * m : ℕ) : Ordinal.{0})) (lt_trans hidxlt hα),
      ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
    · rw [realize_fQuad r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fOrdAddNat r α _ hγ₂lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · simp only [simReal] at hy
      cases ha : simMoveA z b (2 * m)
      · rw [ha] at hy; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hy)
        left
        refine ⟨?_, ?_⟩
        · rw [realize_fSimA1 r α hα _ hγ₁ hγ₂ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₁eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq)
            (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]
          simp [z, b, ha]
        · rw [realize_fSimA1 r α hα _ hγ₁ hγ₂ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₁eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq)
            (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]
          exact hy
      · rw [ha] at hy
        simp only [ite_true] at hy
        right
        refine ⟨?_, ?_⟩
        · rw [realize_fSimA1 r α hα _ hγ₁ hγ₂ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₁eq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγ₂eq)
            (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]
          exact ha
        · refine ⟨γ₂ + ((4 * m : ℕ) : Ordinal.{0}), hidxlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), ?_⟩
          simp only [b, p1BlockReal] at hy
          convert hy using 2
          exact Subtype.ext (by dsimp only; rw [show 2 * (2 * m) = 4 * m by omega])

private lemma realize_targetSentence_iff (hα : α < omega2) :
    (letI := zfStruct (M_of r α) (A_of r α)
     targetSentence.Realize (El r α)) ↔
    ∃ (γ : Ordinal.{0}) (hγ : γ < omega2),
      IsLimOfLim γ ∧ α = γ + Ordinal.omega0 + Ordinal.omega0 + Ordinal.omega0 ∧ WinAt r γ hγ := by
  letI := zfStruct (M_of r α) (A_of r α)
  simp only [targetSentence, realize_toSentence, realize_exLast]
  constructor
  · rintro ⟨ωv, αv, γv, γ1v, γ2v, h⟩
    simp only [fMainBody, Language.Formula.realize_inf, Language.Formula.realize_relabel] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hω, hdom⟩, hγll⟩, hnext1⟩, hnext2⟩, hnext3⟩, hvalid⟩, hyin⟩, hcond3⟩
    rw [realize_fIsOmega r α] at hω
    rw [realize_fIsDom r α hα] at hdom
    rw [realize_fIsLimOfLim r α] at hγll
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]
      at hω hdom hγll)
    obtain ⟨γ, hγlt, hγeq, hγisll⟩ := hγll
    rw [realize_fIsNextLim r α _ hγlt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγeq)] at hnext1
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hnext1)
    have hγ1lt : γ + Ordinal.omega0 < omega2 := add_omega0_lt_omega2 hγlt
    rw [realize_fIsNextLim r α _ hγ1lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hnext1)] at hnext2
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hnext2)
    have hγ2lt : γ + Ordinal.omega0 + Ordinal.omega0 < omega2 := add_omega0_lt_omega2 hγ1lt
    rw [realize_fIsNextLim r α _ hγ2lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hnext2)] at hnext3
    (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hnext3)
    have hαeq : α = γ + Ordinal.omega0 + Ordinal.omega0 + Ordinal.omega0 :=
      Ordinal.toZFSet_injective (hdom.symm.trans hnext3)
    have hγ_le : γ + Ordinal.omega0 ≤ α := by
      rw [hαeq]
      exact le_trans (le_self_add) (le_self_add)
    have hγ1_le : γ + Ordinal.omega0 + Ordinal.omega0 ≤ α := by
      rw [hαeq]; exact le_self_add
    have hγ2_le : γ + Ordinal.omega0 + Ordinal.omega0 + Ordinal.omega0 ≤ α := le_of_eq hαeq.symm
    refine ⟨γ, hγlt, hγisll, hαeq, ?_, ?_, ?_⟩
    · -- playValid
      intro N
      simp only [realize_allLast, Language.Formula.realize_imp, realize_exLast,
        Language.Formula.realize_inf, Language.Formula.realize_sup,
        Language.Formula.realize_relabel, realize_fMem, realize_fEq, realize_fBit1 r α hα] at hvalid
      have hNmem : (N : Ordinal.{0}).toZFSet ∈ ωv.1 := by
        rw [hω, Ordinal.toZFSet_mem_toZFSet_iff]; exact nat_lt_omega0 N
      obtain ⟨mv, ⟨hmω, hNm⟩, qv, p0v, ⟨hq, hp0⟩, ⟨β, _, hβeq, hbr⟩⟩ :=
        hvalid (mkOrd r α N (lt_trans (nat_lt_omega0 N) omega0_lt_omega2)) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hNmem)
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hmω hNm)
      rw [hω] at hmω
      obtain ⟨m, hmlt, hmeq⟩ := Ordinal.mem_toZFSet_iff.1 hmω
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hmlt
      have hge : N ≤ m := by
        rcases hNm with hlt | heq
        · rw [← hmeq, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt] at hlt; exact le_of_lt hlt
        · have := congrArg Subtype.val heq
          rw [mkOrd_val, ← hmeq] at this
          exact le_of_eq (Nat.cast_injective (Ordinal.toZFSet_injective this))
      rw [realize_fQuad r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq.symm)] at hq
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hq)
      rw [realize_fOrdAddNat r α _ hγlt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγeq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hq)] at hp0
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hp0 hβeq)
      have hβ : β = γ + ((4 * m : ℕ) : Ordinal.{0}) :=
        (Ordinal.toZFSet_injective (hp0.symm.trans hβeq)).symm
      refine ⟨m, hge, ?_⟩
      convert hbr using 2
      exact Subtype.ext hβ.symm
    · -- playReal ∈ encodedSet
      simp only [realize_exLast, Language.Formula.realize_inf, Language.Formula.realize_relabel,
        realize_fMem, realize_fIsLim r α, realize_allLast, Language.Formula.realize_imp,
        Language.Formula.realize_iff] at hyin
      obtain ⟨lv, ⟨hlγ, ⟨l, _, hleq, hllim⟩⟩, hall⟩ := hyin
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hlγ hleq)
      rw [hγeq] at hlγ
      rw [hleq, Ordinal.toZFSet_mem_toZFSet_iff] at hlγ
      have hl_le : l + Ordinal.omega0 ≤ α := by
        have : l + Ordinal.omega0 ≤ γ := by
          rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
          intro a ha
          obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
          exact le_of_lt (add_nat_lt_of_lt_limit (isLimOfLim_isSuccLimit hγisll) hlγ n)
        exact le_trans this (le_trans (le_self_add) hγ_le)
      refine ⟨l, hlγ, hllim, ?_⟩
      funext m
      have hmmem : (m : Ordinal.{0}).toZFSet ∈ ωv.1 := by
        rw [hω, Ordinal.toZFSet_mem_toZFSet_iff]; exact nat_lt_omega0 m
      have hiff := hall (mkOrd r α m (lt_trans (nat_lt_omega0 m) omega0_lt_omega2))
        (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmmem)
      rw [realize_fPlayBit1 r α hα _ hγ_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hγeq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl),
          realize_fBlockBit1 r α hα _ hl_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hleq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)] at hiff
      exact Bool.eq_iff_iff.2 hiff
    · -- Condition 3
      simp only [Language.Formula.realize_sup, realize_exLast, realize_allLast,
        Language.Formula.realize_inf, Language.Formula.realize_imp,
        Language.Formula.realize_not, Language.Formula.realize_iff,
        Language.Formula.realize_relabel, realize_fMem, realize_fEq,
        realize_fIsLim r α] at hcond3
      rcases hcond3 with ⟨Nv, hNω, hstall⟩ | hnotin
      · left
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hNω)
        rw [hω] at hNω
        obtain ⟨N, hNlt, hNeq⟩ := Ordinal.mem_toZFSet_iff.1 hNω
        obtain ⟨N, rfl⟩ := Ordinal.lt_omega0.1 hNlt
        intro hsv
        obtain ⟨m, hmN, ham⟩ := hsv N
        have hmmem : (m : Ordinal.{0}).toZFSet ∈ ωv.1 := by
          rw [hω, Ordinal.toZFSet_mem_toZFSet_iff]; exact nat_lt_omega0 m
        have hNm : (Nv.1 ∈ (m : Ordinal.{0}).toZFSet) ∨ Nv = mkOrd r α m (lt_trans (nat_lt_omega0 m) omega0_lt_omega2) := by
          rcases lt_or_eq_of_le hmN with hlt | rfl
          · left; rw [← hNeq, Ordinal.toZFSet_mem_toZFSet_iff]; exact Nat.cast_lt.2 hlt
          · right; exact Subtype.ext (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hNeq.symm)
        obtain ⟨dm, hdm, hnotA⟩ :=
          hstall (mkOrd r α m (lt_trans (nat_lt_omega0 m) omega0_lt_omega2))
            (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmmem) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hNm)
        rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)] at hdm
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hdm)
        rw [realize_fSimA1 r α hα _ hγ1_le hγ2_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hnext1) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hnext2)
          (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hdm)] at hnotA
        exact hnotA ham
      · right
        rintro ⟨l, hlγ, hllim, hsim_eq⟩
        have hl_le : l + Ordinal.omega0 ≤ α := by
          have : l + Ordinal.omega0 ≤ γ := by
            rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
            intro a ha
            obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
            exact le_of_lt (add_nat_lt_of_lt_limit (isLimOfLim_isSuccLimit hγisll) hlγ n)
          exact le_trans this (le_trans (le_self_add) hγ_le)
        obtain ⟨mv, hmω, hneq⟩ :=
          hnotin (mkOrd r α l (lt_trans hlγ hγlt))
            (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [hγeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 hlγ)
            ⟨l, lt_trans hlγ hγlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hllim⟩
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hmω)
        rw [hω] at hmω
        obtain ⟨m, hmlt, hmeq⟩ := Ordinal.mem_toZFSet_iff.1 hmω
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hmlt
        rw [realize_fSimY1 r α hα _ hγ1_le hγ2_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hnext1) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hnext2)
            (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq.symm),
            realize_fBlockBit1 r α hα _ hl_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq.symm)] at hneq
        exact hneq (by rw [congrFun hsim_eq m])
  · rintro ⟨γ, hγlt, hγisll, hαeq, hvalid, hyin, hcond3⟩
    have hγ1lt : γ + Ordinal.omega0 < omega2 := add_omega0_lt_omega2 hγlt
    have hγ2lt : γ + Ordinal.omega0 + Ordinal.omega0 < omega2 := add_omega0_lt_omega2 hγ1lt
    have hγ_le : γ + Ordinal.omega0 ≤ α := by
      rw [hαeq]; exact le_trans (le_self_add) (le_self_add)
    have hγ1_le : γ + Ordinal.omega0 + Ordinal.omega0 ≤ α := by
      rw [hαeq]; exact le_self_add
    have hγ2_le : γ + Ordinal.omega0 + Ordinal.omega0 + Ordinal.omega0 ≤ α := le_of_eq hαeq.symm
    refine ⟨
      mkOrd r α Ordinal.omega0 omega0_lt_omega2,
      mkOrd r α α hα,
      mkOrd r α γ hγlt,
      mkOrd r α (γ + Ordinal.omega0) hγ1lt,
      mkOrd r α (γ + Ordinal.omega0 + Ordinal.omega0) hγ2lt, ?_⟩
    simp only [fMainBody, Language.Formula.realize_inf, Language.Formula.realize_relabel]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [realize_fIsOmega r α]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fIsDom r α hα]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fIsLimOfLim r α]; exact ⟨γ, hγlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hγisll⟩
    · rw [realize_fIsNextLim r α _ hγlt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fIsNextLim r α _ hγ1lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
    · rw [realize_fIsNextLim r α _ hγ2lt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact congrArg Ordinal.toZFSet hαeq
    · -- Condition 1
      simp only [realize_allLast, Language.Formula.realize_imp, realize_exLast,
        Language.Formula.realize_inf, Language.Formula.realize_sup,
        Language.Formula.realize_relabel, realize_fMem, realize_fEq, realize_fBit1 r α hα]
      intro Nv hNω
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hNω)
      obtain ⟨N, hNlt, hNeq⟩ := Ordinal.mem_toZFSet_iff.1 hNω
      obtain ⟨N, rfl⟩ := Ordinal.lt_omega0.1 hNlt
      obtain ⟨m, hmN, hrm⟩ := hvalid N
      have hidxlt : γ + ((4 * m : ℕ) : Ordinal.{0}) < α :=
        lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 _) γ) hγ_le
      refine ⟨mkOrd r α m (lt_trans (nat_lt_omega0 m) omega0_lt_omega2), ⟨?_, ?_⟩,
        mkOrd r α ((4 * m : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2),
        mkOrd r α (γ + ((4 * m : ℕ) : Ordinal.{0})) (lt_trans hidxlt hα),
        ⟨?_, ?_⟩, ?_⟩
      · (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact Ordinal.toZFSet_mem_toZFSet_iff.2 (nat_lt_omega0 m)
      · rcases lt_or_eq_of_le hmN with hlt | rfl
        · left; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); rw [← hNeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 hlt)
        · right; exact Subtype.ext (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hNeq.symm)
      · rw [realize_fQuad r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      · rw [realize_fOrdAddNat r α _ hγlt (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
      · exact ⟨γ + ((4 * m : ℕ) : Ordinal.{0}), hidxlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hrm⟩
    · -- Condition 2
      obtain ⟨l, hlγ, hllim, hyeq⟩ := hyin
      have hl_le : l + Ordinal.omega0 ≤ α := by
        have : l + Ordinal.omega0 ≤ γ := by
          rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
          intro a ha
          obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
          exact le_of_lt (add_nat_lt_of_lt_limit (isLimOfLim_isSuccLimit hγisll) hlγ n)
        exact le_trans this (le_trans (le_self_add) hγ_le)
      simp only [realize_exLast, Language.Formula.realize_inf, Language.Formula.realize_relabel,
        realize_fMem, realize_fIsLim r α, realize_allLast, Language.Formula.realize_imp,
        Language.Formula.realize_iff]
      refine ⟨mkOrd r α l (lt_trans hlγ hγlt), ⟨by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact Ordinal.toZFSet_mem_toZFSet_iff.2 hlγ,
        ⟨l, lt_trans hlγ hγlt, by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]), hllim⟩⟩, ?_⟩
      intro mv hmω
      (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hmω)
      obtain ⟨m, hmlt, hmeq⟩ := Ordinal.mem_toZFSet_iff.1 hmω
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hmlt
      rw [realize_fPlayBit1 r α hα _ hγ_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq.symm),
          realize_fBlockBit1 r α hα _ hl_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq.symm)]
      rw [congrFun hyeq m]
    · -- Condition 3
      simp only [Language.Formula.realize_sup, realize_exLast, realize_allLast,
        Language.Formula.realize_inf, Language.Formula.realize_imp,
        Language.Formula.realize_not, Language.Formula.realize_iff,
        Language.Formula.realize_relabel, realize_fMem, realize_fEq,
        realize_fIsLim r α]
      rcases hcond3 with hstall | hnotin
      · left
        simp only [simValid, not_forall, not_exists, not_and] at hstall
        obtain ⟨N, hN⟩ := hstall
        refine ⟨mkOrd r α N (lt_trans (nat_lt_omega0 N) omega0_lt_omega2),
          by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact Ordinal.toZFSet_mem_toZFSet_iff.2 (nat_lt_omega0 N), ?_⟩
        intro mv hmω hNm
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hmω hNm)
        obtain ⟨m, hmlt, hmeq⟩ := Ordinal.mem_toZFSet_iff.1 hmω
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hmlt
        have hge : N ≤ m := by
          rcases hNm with hlt | heq
          · rw [← hmeq, Ordinal.toZFSet_mem_toZFSet_iff, Nat.cast_lt] at hlt; exact le_of_lt hlt
          · have := congrArg Subtype.val heq
            rw [mkOrd_val, ← hmeq] at this
            exact le_of_eq (Nat.cast_injective (Ordinal.toZFSet_injective this))
        refine ⟨mkOrd r α ((2 * m : ℕ) : Ordinal.{0}) (lt_trans (nat_lt_omega0 _) omega0_lt_omega2), ?_, ?_⟩
        · rw [realize_fDouble r α _ (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hmeq.symm)]; (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true])
        · rw [realize_fSimA1 r α hα _ hγ1_le hγ2_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)
            (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]
          exact hN m hge
      · right
        intro lv hlγ hllim
        obtain ⟨l, _, hleq, hllim'⟩ := hllim
        (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true] at hlγ hleq)
        rw [hleq, Ordinal.toZFSet_mem_toZFSet_iff] at hlγ
        have hne :
            simReal (p2BlockReal r (γ + Ordinal.omega0) hγ1lt)
              (p1BlockReal r (γ + Ordinal.omega0 + Ordinal.omega0) hγ2lt) ≠
            p1BlockReal r l (lt_trans hlγ hγlt) := fun heq =>
          hnotin ⟨l, hlγ, hllim', heq⟩
        have hdiff : ∃ m : ℕ,
            simReal (p2BlockReal r (γ + Ordinal.omega0) hγ1lt)
              (p1BlockReal r (γ + Ordinal.omega0 + Ordinal.omega0) hγ2lt) m ≠
            p1BlockReal r l (lt_trans hlγ hγlt) m := by
          by_contra hall
          push_neg at hall
          exact hne (funext hall)
        obtain ⟨m, hm⟩ := hdiff
        have hl_le : l + Ordinal.omega0 ≤ α := by
          have : l + Ordinal.omega0 ≤ γ := by
            rw [Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
            intro a ha
            obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
            exact le_of_lt (add_nat_lt_of_lt_limit (isLimOfLim_isSuccLimit hγisll) hlγ n)
          exact le_trans this (le_trans (le_self_add) hγ_le)
        refine ⟨mkOrd r α m (lt_trans (nat_lt_omega0 m) omega0_lt_omega2),
          by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact Ordinal.toZFSet_mem_toZFSet_iff.2 (nat_lt_omega0 m), ?_⟩
        rw [realize_fSimY1 r α hα _ hγ1_le hγ2_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)
            (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl),
            realize_fBlockBit1 r α hα _ hl_le (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); exact hleq) (by (try simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, snoc_apply_fin, mkOrd_val, fin_mk_0, fin_mk_1, fin_mk_2, fin_mk_3, fin_mk_4, fin_mk_5, fin_mk_6, fin_mk_7, fin_mk_8, fin_mk_9, fin_mk_10, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Fin.val_mk, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, ite_true, ite_false, Bool.false_eq_true]); try rfl)]
        intro hiff
        exact hm (Bool.eq_iff_iff.2 hiff)

end FormulaSemantics

private lemma mem_openGamePayoff_targetSentence (r : Set.Iio omega2 → Bool) :
    r ∈ openGamePayoff omega2 targetSentence ↔
      ∃ (γ : Ordinal.{0}) (hγ : γ < omega2), IsLimOfLim γ ∧ WinAt r γ hγ := by
  constructor
  · rintro ⟨α, hα, hreal⟩
    obtain ⟨γ, hγ, hγll, _, hwin⟩ := (realize_targetSentence_iff r α hα).1 hreal
    exact ⟨γ, hγ, hγll, hwin⟩
  · rintro ⟨γ, hγ, hγll, hwin⟩
    have hα : γ + Ordinal.omega0 + Ordinal.omega0 + Ordinal.omega0 < omega2 :=
      add_omega0_lt_omega2 (add_omega0_lt_omega2 (add_omega0_lt_omega2 hγ))
    refine ⟨γ + Ordinal.omega0 + Ordinal.omega0 + Ordinal.omega0, hα, ?_⟩
    exact (realize_targetSentence_iff r _ hα).2 ⟨γ, hγ, hγll, rfl, hwin⟩

/-! ### Section 5: Pure Perfect-Set Game Lemmas and Bernstein Set -/

/-- Coding of finite Boolean tuples `Fin n → Bool` into `ℕ`, matching `encPrefix`. -/
def encCode : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => 2 * encCode k (fun i => f i.castSucc) + if f (Fin.last k) then 2 else 1

private lemma encCode_eq_encPrefix (b : ℕ → Bool) (n : ℕ) :
    encCode n (fun i => b i.1) = encPrefix b n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [encCode, encPrefix, Fin.val_castSucc, Fin.val_last]
    rw [ih]

private lemma encCode_injective :
    Function.Injective (fun p : Σ n : ℕ, Fin n → Bool => encCode p.1 p.2) := by
  intro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ heq
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero =>
      congr 1; funext i; exact Fin.elim0 i
    | succ k₂ =>
      simp only [encCode] at heq
      split_ifs at heq <;> omega
  | succ k₁ ih =>
    cases n₂ with
    | zero =>
      simp only [encCode] at heq
      split_ifs at heq <;> omega
    | succ k₂ =>
      simp only [encCode] at heq
      have hlast : f₁ (Fin.last k₁) = f₂ (Fin.last k₂) := by
        cases h1 : f₁ (Fin.last k₁) <;> cases h2 : f₂ (Fin.last k₂) <;>
          simp [h1, h2] at heq ⊢ <;> omega
      have hprev : encCode k₁ (fun i : Fin k₁ => f₁ i.castSucc) =
          encCode k₂ (fun i : Fin k₂ => f₂ i.castSucc) := by
        cases h1 : f₁ (Fin.last k₁) <;> cases h2 : f₂ (Fin.last k₂) <;>
          simp [h1, h2] at hlast heq <;> omega
      have hsub := ih (fun i : Fin k₁ => f₁ i.castSucc) (n₂ := k₂)
        (fun i : Fin k₂ => f₂ i.castSucc) hprev
      obtain ⟨rfl, hfeq⟩ := Sigma.mk.inj_iff.1 hsub
      have hfeq' : (fun i : Fin k₁ => f₁ i.castSucc) = (fun i : Fin k₁ => f₂ i.castSucc) :=
        eq_of_heq hfeq
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      refine Fin.lastCases hlast (fun j => congrFun hfeq' j) i

/-- Encode a reduced Player 1 strategy `σ : ∀ k, (Fin k → Bool) → Bool` into a real `z : ℕ → Bool`. -/
noncomputable def codeStrategy (σ : ∀ k : ℕ, (Fin k → Bool) → Bool) : ℕ → Bool :=
  fun m => by
    classical
    exact if h : ∃ p : Σ k : ℕ, Fin k → Bool, encCode p.1 p.2 = m then
      let p := Classical.choose h
      σ p.1 p.2
    else false

private lemma codeStrategy_spec (σ : ∀ k : ℕ, (Fin k → Bool) → Bool) (b : ℕ → Bool) (k : ℕ) :
    simMoveA (codeStrategy σ) b k = σ k (fun i => b i.1) := by
  classical
  unfold simMoveA codeStrategy
  have hex : ∃ p : Σ n : ℕ, Fin n → Bool, encCode p.1 p.2 = encPrefix b k :=
    ⟨⟨k, fun i => b i.1⟩, encCode_eq_encPrefix b k⟩
  rw [dif_pos hex]
  have heq : Classical.choose hex = ⟨k, fun i => b i.1⟩ :=
    encCode_injective ((Classical.choose_spec hex).trans (encCode_eq_encPrefix b k).symm)
  generalize Classical.choose hex = p at heq ⊢
  subst heq
  rfl

/-- Feed a stream of bits `c : ℕ → Bool` into the prompt positions (`a_{2m} = true`) of `z`. -/
def feedBits (z c : ℕ → Bool) : ℕ → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec =>
    if _ : k % 2 = 0 then
      let bprev : ℕ → Bool := fun j => if hj : j < k then rec j hj else false
      if simMoveA z bprev k then
        let cnt := ((Finset.range (k / 2)).filter fun m =>
          simMoveA z bprev (2 * m) = true).card
        c cnt
      else false
    else false

private lemma encPrefix_congr {b₁ b₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, b₁ j = b₂ j) : encPrefix b₁ k = encPrefix b₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [encPrefix]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma simMoveA_congr {z b₁ b₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, b₁ j = b₂ j) : simMoveA z b₁ k = simMoveA z b₂ k :=
  congrArg z (encPrefix_congr h)

private lemma feedBits_even (z c : ℕ → Bool) (m : ℕ) :
    feedBits z c (2 * m) =
      if simMoveA z (feedBits z c) (2 * m) then
        c (((Finset.range m).filter fun j => simMoveA z (feedBits z c) (2 * j) = true).card)
      else false := by
  conv_lhs => unfold feedBits
  rw [WellFounded.fix_eq]
  have hmod : (2 * m) % 2 = 0 := by omega
  rw [dif_pos hmod]
  have hagree : ∀ j < 2 * m,
      (if hj : j < 2 * m then feedBits z c j else false) = feedBits z c j := fun j hj =>
    dif_pos hj
  change (if simMoveA z (fun j => if hj : j < 2 * m then feedBits z c j else false) (2 * m) = true then
      c ((Finset.range (2 * m / 2)).filter fun j =>
        simMoveA z (fun i => if hi : i < 2 * m then feedBits z c i else false) (2 * j) = true).card
    else false) = _
  have hmove : simMoveA z (fun j => if hj : j < 2 * m then feedBits z c j else false) (2 * m) =
      simMoveA z (feedBits z c) (2 * m) := simMoveA_congr hagree
  rw [hmove]
  split_ifs with h
  · congr 2
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    refine Finset.filter_congr fun j hj => ?_
    have hjlt : j < m := Finset.mem_range.1 hj
    rw [simMoveA_congr (fun i hi => hagree i (by omega))]
  · rfl

private lemma feedBits_odd (z c : ℕ → Bool) (m : ℕ) :
    feedBits z c (2 * m + 1) = false := by
  conv_lhs => unfold feedBits
  rw [WellFounded.fix_eq]
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [dif_neg hmod]

/-- Lemma A: If `z` is valid against every `b`, then `c ↦ simReal z (feedBits z c)` is injective. -/
private lemma simReal_feedBits_injective {z : ℕ → Bool} (hvalid : ∀ b, simValid z b) :
    Function.Injective (fun c : ℕ → Bool => simReal z (feedBits z c)) := by
  intro c₁ c₂ hEq
  by_contra hne
  have hdiff : ∃ j : ℕ, c₁ j ≠ c₂ j := by
    by_contra hall; push_neg at hall; exact hne (funext hall)
  classical
  let j₀ := Nat.find hdiff
  have hj₀ : c₁ j₀ ≠ c₂ j₀ := Nat.find_spec hdiff
  have hj₀min : ∀ j < j₀, c₁ j = c₂ j := fun j hj => not_not.1 (Nat.find_min hdiff hj)
  -- Find the first macro-step `m` with `a_{2m} = true` and `j₀` earlier prompts
  have hprompt_count : ∀ N : ℕ, ∃ m : ℕ,
      simMoveA z (feedBits z c₁) (2 * m) = true ∧
      ((Finset.range m).filter fun i => simMoveA z (feedBits z c₁) (2 * i) = true).card = N := by
    intro N
    induction N with
    | zero =>
      obtain ⟨m₀, _, hm₀⟩ := hvalid (feedBits z c₁) 0
      have hEx : ∃ m, simMoveA z (feedBits z c₁) (2 * m) = true := ⟨m₀, hm₀⟩
      let m := Nat.find hEx
      have hm : simMoveA z (feedBits z c₁) (2 * m) = true := Nat.find_spec hEx
      refine ⟨m, hm, ?_⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      exact Nat.find_min hEx (Finset.mem_range.1 hi)
    | succ N ih =>
      obtain ⟨m₁, hm₁, hcard₁⟩ := ih
      obtain ⟨m₂, hm₂ge, hm₂⟩ := hvalid (feedBits z c₁) (m₁ + 1)
      let P : ℕ → Prop := fun m => m₁ < m ∧ simMoveA z (feedBits z c₁) (2 * m) = true
      have hP : ∃ m, P m := ⟨m₂, Nat.lt_of_succ_le hm₂ge, hm₂⟩
      let m := Nat.find hP
      have hm : P m := Nat.find_spec hP
      refine ⟨m, hm.2, ?_⟩
      have hset :
          (Finset.range m).filter (fun i => simMoveA z (feedBits z c₁) (2 * i) = true) =
          insert m₁ ((Finset.range m₁).filter (fun i => simMoveA z (feedBits z c₁) (2 * i) = true)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨him, hi⟩
          rcases lt_trichotomy i m₁ with hlt | rfl | hgt
          · exact Or.inr ⟨hlt, hi⟩
          · exact Or.inl rfl
          · exact (Nat.find_min hP him ⟨hgt, hi⟩).elim
        · rintro (rfl | ⟨hlt, hi⟩)
          · exact ⟨hm.1, hm₁⟩
          · exact ⟨lt_trans hlt hm.1, hi⟩
      rw [hset, Finset.card_insert_of_notMem, hcard₁]
      simp
  obtain ⟨m, hm_true, hcard⟩ := hprompt_count j₀
  -- Show `feedBits z c₁ k = feedBits z c₂ k` for all `k < 2 * m`
  have hagree : ∀ k < 2 * m, feedBits z c₁ k = feedBits z c₂ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [show i + i = 2 * i by omega] at hk ⊢
        rw [feedBits_even, feedBits_even]
        have hprev : ∀ j < 2 * i, feedBits z c₁ j = feedBits z c₂ j :=
          fun j hj => ih j (by omega) (lt_trans hj hk)
        have hmove : simMoveA z (feedBits z c₁) (2 * i) = simMoveA z (feedBits z c₂) (2 * i) :=
          simMoveA_congr hprev
        rw [hmove]
        split_ifs with ha
        · have hflt :
              (Finset.range i).filter (fun r => simMoveA z (feedBits z c₁) (2 * r) = true) =
              (Finset.range i).filter (fun r => simMoveA z (feedBits z c₂) (2 * r) = true) :=
            Finset.filter_congr fun r hr => by
              rw [simMoveA_congr (fun j hj => hprev j (by have := Finset.mem_range.1 hr; omega))]
          rw [← hflt]
          have hsub :
              (Finset.range i).filter (fun r => simMoveA z (feedBits z c₁) (2 * r) = true) ⊂
              (Finset.range m).filter (fun r => simMoveA z (feedBits z c₁) (2 * r) = true) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset_filter _ (Finset.range_mono (by omega)), ?_⟩
            intro heq
            have hi_in : i ∈ (Finset.range m).filter (fun r => simMoveA z (feedBits z c₁) (2 * r) = true) :=
              Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hmove.symm ▸ ha⟩
            rw [← heq] at hi_in
            exact lt_irrefl i (Finset.mem_range.1 (Finset.mem_filter.1 hi_in).1)
          have hcard_lt := Finset.card_lt_card hsub
          rw [hcard] at hcard_lt
          exact hj₀min _ hcard_lt
        · rfl
      · rw [feedBits_odd, feedBits_odd]
  have hmove_m : simMoveA z (feedBits z c₁) (2 * m) = simMoveA z (feedBits z c₂) (2 * m) :=
    simMoveA_congr hagree
  have hflt_m :
      (Finset.range m).filter (fun r => simMoveA z (feedBits z c₁) (2 * r) = true) =
      (Finset.range m).filter (fun r => simMoveA z (feedBits z c₂) (2 * r) = true) :=
    Finset.filter_congr fun r hr => by
      rw [simMoveA_congr (fun j hj => hagree j (by have := Finset.mem_range.1 hr; omega))]
  have h1 : simReal z (feedBits z c₁) m = c₁ j₀ := by
    simp only [simReal, hm_true, ite_true, feedBits_even, hcard]
  have h2 : simReal z (feedBits z c₂) m = c₂ j₀ := by
    have hm_true2 : simMoveA z (feedBits z c₂) (2 * m) = true := hmove_m.symm.trans hm_true
    simp only [simReal, hm_true2, ite_true, feedBits_even, ← hflt_m, hcard]
  exact hj₀ (h1.symm.trans ((congrFun hEq m).trans h2))

/-- Range of valid simulated plays of `z`. -/
def simRange (z : ℕ → Bool) : Set (ℕ → Bool) :=
  { y | ∃ b : ℕ → Bool, simValid z b ∧ simReal z b = y }

private lemma card_simRange_eq {z : ℕ → Bool} (hvalid : ∀ b, simValid z b) :
    Cardinal.mk (simRange z) = Cardinal.mk (ℕ → Bool) := by
  apply le_antisymm
  · exact Cardinal.mk_subtype_le _
  · let f : (ℕ → Bool) → simRange z :=
      fun c => ⟨simReal z (feedBits z c), ⟨feedBits z c, hvalid _, rfl⟩⟩
    have hf : Function.Injective f := fun c₁ c₂ h =>
      simReal_feedBits_injective hvalid (congrArg Subtype.val h)
    exact Cardinal.mk_le_of_injective hf

/-- A length-`ω` Player 2 strategy in the binary alternating game. -/
abbrev OmegaP2Strat := ∀ k : ℕ, (Fin (2 * k + 1) → Bool) → Bool

/-- Given a Player 1 move sequence `a : ℕ → Bool` and a Player 2 strategy `τ : OmegaP2Strat`,
build the alternating play `playOmega a τ : ℕ → Bool` where even indices are `a` and odd
indices are given by `τ`. -/
def playOmega (a : ℕ → Bool) (τ : OmegaP2Strat) : ℕ → Bool :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    if hmod : n % 2 = 0 then a (n / 2)
    else
      τ (n / 2) (fun i => rec i.1 (by
        change i.1 < n
        have hodd : 2 * (n / 2) + 1 = n := by omega
        have hi := i.2
        omega))

private lemma playOmega_even (a : ℕ → Bool) (τ : OmegaP2Strat) (k : ℕ) :
    playOmega a τ (2 * k) = a k := by
  conv_lhs => unfold playOmega
  rw [WellFounded.fix_eq]
  have hmod : (2 * k) % 2 = 0 := by omega
  rw [dif_pos hmod]
  simp

private lemma playOmega_odd (a : ℕ → Bool) (τ : OmegaP2Strat) (k : ℕ) :
    playOmega a τ (2 * k + 1) = τ k (fun i => playOmega a τ i.1) := by
  conv_lhs => unfold playOmega
  rw [WellFounded.fix_eq]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  rw [dif_neg hmod]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  dsimp only
  generalize (2 * k + 1) / 2 = m at hdiv ⊢
  subst hdiv
  rfl

private lemma playOmega_congr {a₁ a₂ : ℕ → Bool} {τ : OmegaP2Strat} {N : ℕ}
    (h : ∀ k < N, a₁ k = a₂ k) : ∀ n < 2 * N, playOmega a₁ τ n = playOmega a₂ τ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega] at hn ⊢
      rw [playOmega_even, playOmega_even]
      exact h k (by omega)
    · rw [playOmega_odd, playOmega_odd]
      congr 1
      funext i
      exact ih i.1 (by omega) (by omega)

/-- Output real of `playOmega a τ` under the perfect-set game protocol. -/
def playOmegaOut (a : ℕ → Bool) (τ : OmegaP2Strat) : ℕ → Bool :=
  fun m => if a (2 * m) then playOmega a τ (4 * m + 1) else a (2 * m + 1)

/-- Validity of `a` in the perfect-set game protocol: infinitely many `a (2m) = true`. -/
def playOmegaValid (a : ℕ → Bool) : Prop :=
  ∀ N : ℕ, ∃ m ≥ N, a (2 * m) = true

/-- Lemma B: If `τ : OmegaP2Strat` beats every valid Player 1 play for `X`, then `X` is countable. -/
private lemma countable_of_p2_wins {X : Set (ℕ → Bool)} {τ : OmegaP2Strat}
    (hwin : ∀ a : ℕ → Bool, playOmegaValid a → playOmegaOut a τ ∉ X) :
    X.Countable := by
  classical
  -- A finite prefix of `a` of length `2 * m` is `u : Fin (2 * m) → Bool`.
  -- Given `u : Fin (2 * m) → Bool` and `y : ℕ → Bool`, extend `u` by forcing `y(m), ..., y(m+t-1)`
  -- via `(false, y(m+j))` and then playing `true` at macro-step `m + t`.
  let extendA : (m : ℕ) → (Fin (2 * m) → Bool) → (ℕ → Bool) → ℕ → ℕ → Bool :=
    fun m u y t k =>
      if hk : k < 2 * m then u ⟨k, hk⟩
      else if k < 2 * (m + t) then
        if k % 2 = 0 then false else y (k / 2)
      else if k = 2 * (m + t) then true
      else false
  -- Call `(m, u)` a *good prefix* for `y` if `playOmegaOut` matches `y` on `< m`.
  let Good (y : ℕ → Bool) (p : Σ m : ℕ, Fin (2 * m) → Bool) : Prop :=
    ∀ j < p.1,
      let a : ℕ → Bool := fun k => if hk : k < 2 * p.1 then p.2 ⟨k, hk⟩ else false
      playOmegaOut a τ j = y j
  -- Call `(m, u)` *blocked* for `y` if `Good y (m, u)` and for every `t : ℕ`,
  -- `playOmega (extendA m u y t) τ (4 * (m + t) + 1) ≠ y (m + t)`.
  let Blocked (y : ℕ → Bool) (p : Σ m : ℕ, Fin (2 * m) → Bool) : Prop :=
    Good y p ∧ ∀ t : ℕ,
      playOmega (extendA p.1 p.2 y t) τ (4 * (p.1 + t) + 1) ≠ y (p.1 + t)
  -- Step 1: Every `y ∈ X` has a blocked prefix `p`.
  have hex_blocked : ∀ y ∈ X, ∃ p : Σ m : ℕ, Fin (2 * m) → Bool, Blocked y p := by
    intro y hy
    by_contra hnone
    push_neg at hnone
    -- Every good prefix `(m, u)` can be strictly extended to a good prefix `(m', u')`
    -- with `m' > m`, agreeing with `u` on `< 2m`, and having `u' (2(m'-1)) = true`!
    have hstep : ∀ p : Σ m : ℕ, Fin (2 * m) → Bool, Good y p →
        ∃ (q : Σ m : ℕ, Fin (2 * m) → Bool) (hlt : p.1 < q.1),
          Good y q ∧
          (∀ k (hk : k < 2 * p.1), q.2 ⟨k, by omega⟩ = p.2 ⟨k, hk⟩) ∧
          q.2 ⟨2 * (q.1 - 1), by omega⟩ = true := by
      intro p hp
      have hnb : ¬ ∀ t : ℕ, playOmega (extendA p.1 p.2 y t) τ (4 * (p.1 + t) + 1) ≠ y (p.1 + t) :=
        fun hall => hnone p ⟨hp, hall⟩
      push_neg at hnb
      obtain ⟨t, ht⟩ := hnb
      let a := extendA p.1 p.2 y t
      let q : Σ m : ℕ, Fin (2 * m) → Bool := ⟨p.1 + t + 1, fun k => a k.1⟩
      refine ⟨q, by dsimp [q]; omega, ?_, ?_, ?_⟩
      · intro j hj
        dsimp only [q] at hj ⊢
        let aq : ℕ → Bool := fun k => if hk : k < 2 * (p.1 + t + 1) then a k else false
        have hcongr_a : ∀ k < 2 * (p.1 + t + 1), aq k = a k := fun k hk => dif_pos hk
        have hplay_a : ∀ n < 4 * (p.1 + t + 1), playOmega aq τ n = playOmega a τ n :=
          fun n hn => playOmega_congr (N := 2 * (p.1 + t + 1)) hcongr_a n (by omega)
        by_cases hj1 : j < p.1
        · let ap : ℕ → Bool := fun k => if hk : k < 2 * p.1 then p.2 ⟨k, hk⟩ else false
          have hagree : ∀ k < 2 * p.1, aq k = ap k := fun k hk => by
            simp only [aq, ap, a, extendA, dif_pos (show k < 2 * (p.1 + t + 1) by omega), dif_pos hk]
          have hplay := playOmega_congr (τ := τ) hagree (4 * j + 1) (by omega)
          have h0 := hagree (2 * j) (by omega)
          have h1 := hagree (2 * j + 1) (by omega)
          have := hp j hj1
          change playOmegaOut aq τ j = y j
          rw [playOmegaOut, h0, h1, hplay]
          exact this
        · by_cases hj2 : j < p.1 + t
          · have ha0 : aq (2 * j) = false := by
              simp only [aq, a, extendA, dif_pos (show 2 * j < 2 * (p.1 + t + 1) by omega),
                dif_neg (show ¬ 2 * j < 2 * p.1 by omega),
                if_pos (show 2 * j < 2 * (p.1 + t) by omega)]
              simp
            have ha1 : aq (2 * j + 1) = y j := by
              simp only [aq, a, extendA, dif_pos (show 2 * j + 1 < 2 * (p.1 + t + 1) by omega),
                dif_neg (show ¬ 2 * j + 1 < 2 * p.1 by omega),
                if_pos (show 2 * j + 1 < 2 * (p.1 + t) by omega)]
              have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
              have hdiv : (2 * j + 1) / 2 = j := by omega
              simp [hmod, hdiv]
            change playOmegaOut aq τ j = y j
            simp [playOmegaOut, ha0, ha1]
          · have hjeq : j = p.1 + t := by omega
            subst hjeq
            have ha0 : aq (2 * (p.1 + t)) = true := by
              simp [aq, a, extendA, show 2 * (p.1 + t) < 2 * (p.1 + t + 1) by omega,
                show ¬ 2 * (p.1 + t) < 2 * p.1 by omega]
            have hpl := hplay_a (4 * (p.1 + t) + 1) (by omega)
            change playOmegaOut aq τ (p.1 + t) = y (p.1 + t)
            rw [playOmegaOut, ha0, if_pos rfl, hpl]; exact ht
      · intro k hk
        simp [q, a, extendA, hk]
      · simp only [q, a, extendA, show p.1 + t + 1 - 1 = p.1 + t by omega,
          dif_neg (show ¬ 2 * (p.1 + t) < 2 * p.1 by omega),
          if_neg (show ¬ 2 * (p.1 + t) < 2 * (p.1 + t) by omega), ite_true]
    -- Build an infinite chain of good prefixes `chain : ℕ → { p // Good y p }`
    let chain : ℕ → { p : Σ m : ℕ, Fin (2 * m) → Bool // Good y p } :=
      Nat.rec
        ⟨⟨0, Fin.elim0⟩, fun j hj => (Nat.not_lt_zero j hj).elim⟩
        (fun _ prev =>
          let h := hstep prev.1 prev.2
          ⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).1⟩)
    have hchain_lt : ∀ n : ℕ, (chain n).1.1 < (chain (n + 1)).1.1 :=
      fun n => Classical.choose (Classical.choose_spec (hstep (chain n).1 (chain n).2))
    have hchain_ext : ∀ n : ℕ, ∀ k (hk : k < 2 * (chain n).1.1),
        (chain (n + 1)).1.2 ⟨k, by have := hchain_lt n; omega⟩ = (chain n).1.2 ⟨k, hk⟩ :=
      fun n => (Classical.choose_spec (Classical.choose_spec (hstep (chain n).1 (chain n).2))).2.1
    have hchain_true : ∀ n : ℕ,
        (chain (n + 1)).1.2 ⟨2 * ((chain (n + 1)).1.1 - 1),
          by have := hchain_lt n; omega⟩ = true :=
      fun n => (Classical.choose_spec (Classical.choose_spec (hstep (chain n).1 (chain n).2))).2.2
    have hchain_ge : ∀ n : ℕ, n ≤ (chain n).1.1 := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hchain_lt n))
    have hchain_mono : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → (chain n₁).1.1 ≤ (chain n₂).1.1 := by
      intro n₁ n₂ hle
      induction hle with
      | refl => exact le_refl _
      | step _ ih => exact le_trans ih (le_of_lt (hchain_lt _))
    have hchain_agree : ∀ {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (k : ℕ) (hk : k < 2 * (chain n₁).1.1),
        (chain n₂).1.2 ⟨k, lt_of_lt_of_le hk (Nat.mul_le_mul_left 2 (hchain_mono hle))⟩ =
          (chain n₁).1.2 ⟨k, hk⟩ := by
      intro n₁ n₂ hle
      induction hle with
      | refl => intro _ _; rfl
      | @step m hnm ih =>
        intro k hk
        have hkm : k < 2 * (chain m).1.1 :=
          lt_of_lt_of_le hk (Nat.mul_le_mul_left 2 (hchain_mono hnm))
        rw [hchain_ext m k hkm, ih k hk]
    let a : ℕ → Bool := fun k =>
      (chain (k + 1)).1.2 ⟨k, by have := hchain_ge (k + 1); omega⟩
    have ha_eq : ∀ n k (hk : k < 2 * (chain n).1.1), a k = (chain n).1.2 ⟨k, hk⟩ := by
      intro n k hk
      rcases le_total (k + 1) n with hle | hle
      · exact (hchain_agree hle k (by have := hchain_ge (k + 1); omega)).symm
      · exact hchain_agree hle k hk
    have hvalid_a : playOmegaValid a := by
      intro N
      refine ⟨(chain (N + 1)).1.1 - 1, ?_, ?_⟩
      · have := hchain_ge (N + 1); omega
      · rw [ha_eq (N + 1) _ (by have := hchain_lt N; omega)]
        exact hchain_true N
    have hout_a : playOmegaOut a τ = y := by
      funext j
      let n := j + 1
      have hjlt : j < (chain n).1.1 := lt_of_lt_of_le (Nat.lt_succ_self j) (hchain_ge n)
      let an : ℕ → Bool := fun k => if hk : k < 2 * (chain n).1.1 then (chain n).1.2 ⟨k, hk⟩ else false
      have hagree : ∀ k < 2 * (chain n).1.1, a k = an k := fun k hk => by
        simp only [an, dif_pos hk]
        exact ha_eq n k hk
      have hplay := playOmega_congr (τ := τ) hagree (4 * j + 1) (by omega)
      have h0 := hagree (2 * j) (by omega)
      have h1 := hagree (2 * j + 1) (by omega)
      have := (chain n).2 j hjlt
      rw [playOmegaOut, h0, h1, hplay]
      exact this
    exact hwin a hvalid_a (hout_a.symm ▸ hy)
  -- Step 2: Each prefix `p` blocks at most one `y`!
  have huniq : ∀ p y₁ y₂, Blocked y₁ p → Blocked y₂ p → y₁ = y₂ := by
    intro p y₁ y₂ ⟨hg₁, hb₁⟩ ⟨hg₂, hb₂⟩
    funext m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < p.1
      · exact (hg₁ m hm).symm.trans (hg₂ m hm)
      · let t := m - p.1
        have hmt : p.1 + t = m := by omega
        have hext : ∀ k < 2 * (p.1 + t) + 1,
            extendA p.1 p.2 y₁ t k = extendA p.1 p.2 y₂ t k := by
          intro k hk
          simp only [extendA]
          split_ifs with h1 h2 h3
          · rfl
          · rfl
          · exact ih (k / 2) (by omega)
          · rfl
          · rfl
        have hplay : playOmega (extendA p.1 p.2 y₁ t) τ (4 * (p.1 + t) + 1) =
            playOmega (extendA p.1 p.2 y₂ t) τ (4 * (p.1 + t) + 1) :=
          playOmega_congr (N := 2 * (p.1 + t) + 1)
            (fun k hk => hext k hk) (4 * (p.1 + t) + 1) (by omega)
        have h1 := hb₁ t
        have h2 := hb₂ t
        rw [hmt] at h1 h2 hplay
        rw [hplay] at h1
        cases hy1 : y₁ m <;> cases hy2 : y₂ m <;> simp_all
  -- Step 3: Inject `X` into the countable type `Σ m : ℕ, Fin (2 * m) → Bool`.
  have hcnt : Countable (Σ m : ℕ, Fin (2 * m) → Bool) := inferInstance
  let inj : X → (Σ m : ℕ, Fin (2 * m) → Bool) := fun y => Classical.choose (hex_blocked y.1 y.2)
  have hinj : Function.Injective inj := fun y₁ y₂ h => by
    apply Subtype.ext
    have h1 : Blocked y₁.1 (inj y₁) := Classical.choose_spec (hex_blocked y₁.1 y₁.2)
    have h2 : Blocked y₂.1 (inj y₂) := Classical.choose_spec (hex_blocked y₂.1 y₂.2)
    rw [h] at h1
    exact huniq _ y₁.1 y₂.1 h1 h2
  exact Set.countable_coe_iff.1 (Function.Injective.countable hinj)

/-- Lemma C: There exists an injection `f : Set.Iio omega1 → (ℕ → Bool)` whose range contains
no always-valid Player 1 strategy's output set. -/
private lemma exists_uncountable_no_perfect :
    ∃ f : Set.Iio omega1 → (ℕ → Bool),
      Function.Injective f ∧
      ∀ z : ℕ → Bool, ∃ b : ℕ → Bool, ¬ simValid z b ∨ simReal z b ∉ Set.range f := by
  classical
  let c : Cardinal.{0} := Cardinal.mk (ℕ → Bool)
  let κ : Ordinal.{0} := c.ord
  have hc_inf : Cardinal.aleph0 < c := by
    have hnat : Cardinal.mk ℕ = Cardinal.aleph0 := Cardinal.mk_nat
    have hpow : c = 2 ^ Cardinal.aleph0 := by
      simp only [c, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_bool, hnat]
    rw [hpow]
    exact Cardinal.cantor Cardinal.aleph0
  have haleph1_le : Cardinal.aleph (1 : Ordinal.{0}) ≤ c := by
    rw [Cardinal.aleph_one_le_iff]
    exact hc_inf
  -- Bijection `e : Ordinal.ToType κ ≃ (ℕ → Bool)`
  have hmk_toType : Cardinal.mk κ.ToType = c := Cardinal.mk_ord_toType c
  let e : κ.ToType ≃ (ℕ → Bool) := Classical.choice (Cardinal.eq.1 hmk_toType)
  -- Transfinite recursion on `κ.ToType` building `(u η, v η) : (ℕ → Bool) × Option (ℕ → Bool)`
  let build : κ.ToType → (ℕ → Bool) × Option (ℕ → Bool) :=
    WellFounded.fix wellFounded_lt fun η rec =>
      let prevU : Set (ℕ → Bool) := { x | ∃ ξ : κ.ToType, ∃ h : ξ < η, (rec ξ h).1 = x }
      let prevV : Set (ℕ → Bool) := { x | ∃ ξ : κ.ToType, ∃ h : ξ < η, (rec ξ h).2 = some x }
      let used : Set (ℕ → Bool) := prevU ∪ prevV
      let z := e η
      if h : (simRange z \ used).Nonempty then
        let u := if hu : (Set.univ \ used).Nonempty then Classical.choose hu else (fun _ => false)
        let v := if hv : (simRange z \ (used ∪ {u})).Nonempty then
          some (Classical.choose hv) else none
        (u, v)
      else
        let u := if hu : (Set.univ \ used).Nonempty then Classical.choose hu else (fun _ => false)
        (u, none)
  -- Helper: `#used < c` for every `η : κ.ToType`
  have hused_lt : ∀ η : κ.ToType,
      Cardinal.mk ({ x : ℕ → Bool |
        (∃ ξ : κ.ToType, ∃ _ : ξ < η, (build ξ).1 = x) ∨
        (∃ ξ : κ.ToType, ∃ _ : ξ < η, (build ξ).2 = some x) } : Set (ℕ → Bool)) < c := by
    intro η
    let S₁ : Set (ℕ → Bool) := { x | ∃ ξ : Set.Iio η, (build ξ.1).1 = x }
    let S₂ : Set (ℕ → Bool) := { x | ∃ ξ : Set.Iio η, (build ξ.1).2 = some x }
    have hlt_η : Cardinal.mk (Set.Iio η) < c := Cardinal.mk_Iio_toType_ord_lt η
    have hS₁ : Cardinal.mk S₁ ≤ Cardinal.mk (Set.Iio η) := by
      have hsub : S₁ = Set.range (fun ξ : Set.Iio η => (build ξ.1).1) := by
        ext x; simp [S₁]
      rw [hsub]
      exact Cardinal.mk_range_le
    have hS₂ : Cardinal.mk S₂ ≤ Cardinal.mk (Set.Iio η) := by
      let g : S₂ → Set.Iio η := fun x => Classical.choose x.2
      have hg : Function.Injective g := fun x₁ x₂ h => by
        apply Subtype.ext
        have h1 : (build (g x₁).1).2 = some x₁.1 := Classical.choose_spec x₁.2
        have h2 : (build (g x₂).1).2 = some x₂.1 := Classical.choose_spec x₂.2
        rw [h] at h1
        exact Option.some.inj (h1.symm.trans h2)
      exact Cardinal.mk_le_of_injective hg
    have heq : ({ x : ℕ → Bool |
        (∃ ξ : κ.ToType, ∃ _ : ξ < η, (build ξ).1 = x) ∨
        (∃ ξ : κ.ToType, ∃ _ : ξ < η, (build ξ).2 = some x) } : Set (ℕ → Bool)) = S₁ ∪ S₂ := by
      ext x; simp [S₁, S₂]
    rw [heq]
    calc Cardinal.mk ↑(S₁ ∪ S₂)
        ≤ Cardinal.mk S₁ + Cardinal.mk S₂ := Cardinal.mk_union_le S₁ S₂
      _ ≤ Cardinal.mk (Set.Iio η) + Cardinal.mk (Set.Iio η) :=
          add_le_add hS₁ hS₂
      _ < c := Cardinal.add_lt_of_lt (le_of_lt hc_inf) hlt_η hlt_η
  have hbuild_eq : ∀ η : κ.ToType,
      let used : Set (ℕ → Bool) := { x |
        (∃ ξ : κ.ToType, ∃ _ : ξ < η, (build ξ).1 = x) ∨
        (∃ ξ : κ.ToType, ∃ _ : ξ < η, (build ξ).2 = some x) }
      (build η).1 ∉ used ∧
      (∀ hvalid : ∀ b, simValid (e η) b,
        ∃ y ∈ simRange (e η), (build η).2 = some y ∧ y ∉ used ∧ y ≠ (build η).1) := by
    intro η
    let used : Set (ℕ → Bool) := { x |
      (∃ ξ : κ.ToType, ∃ _ : ξ < η, (build ξ).1 = x) ∨
      (∃ ξ : κ.ToType, ∃ _ : ξ < η, (build ξ).2 = some x) }
    have hused_c := hused_lt η
    have huniv_ne : (Set.univ \ used).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
      have hge : c ≤ Cardinal.mk used := by
        have := Cardinal.mk_le_mk_of_subset hempty
        simpa [c] using this
      exact not_lt.2 hge hused_c
    have hrec_eq : build η =
      if (simRange (e η) \ used).Nonempty then
        let u := if hu : (Set.univ \ used).Nonempty then Classical.choose hu else (fun _ => false)
        let v := if hv : (simRange (e η) \ (used ∪ {u})).Nonempty then
          some (Classical.choose hv) else none
        (u, v)
      else
        let u := if hu : (Set.univ \ used).Nonempty then Classical.choose hu else (fun _ => false)
        (u, none) := by
      conv_lhs => unfold build
      rw [WellFounded.fix_eq]
      rfl
    have hu_eq : (build η).1 = Classical.choose huniv_ne := by
      rw [hrec_eq]
      split_ifs <;> simp [dif_pos huniv_ne]
    have hu_not : (build η).1 ∉ used := by
      rw [hu_eq]
      exact (Classical.choose_spec huniv_ne).2
    refine ⟨hu_not, fun hvalid => ?_⟩
    have hcard_sr : Cardinal.mk (simRange (e η)) = c := card_simRange_eq hvalid
    have hused1_lt : Cardinal.mk (↑(used ∪ {(build η).1}) : Type) < c := by
      calc Cardinal.mk ↑(used ∪ {(build η).1})
          ≤ Cardinal.mk used + Cardinal.mk ({(build η).1} : Set (ℕ → Bool)) :=
            Cardinal.mk_union_le _ _
        _ = Cardinal.mk used + 1 := by simp
        _ < c := Cardinal.add_lt_of_lt (le_of_lt hc_inf) hused_c
            (lt_trans (Cardinal.one_lt_aleph0) hc_inf)
    have hsr_diff1 : (simRange (e η) \ (used ∪ {(build η).1})).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
      have hge : c ≤ Cardinal.mk ↑(used ∪ {(build η).1}) := by
        rw [← hcard_sr]
        exact Cardinal.mk_le_mk_of_subset hempty
      exact not_lt.2 hge hused1_lt
    have hsr_diff : (simRange (e η) \ used).Nonempty := by
      obtain ⟨y, hy1, hy2⟩ := hsr_diff1
      exact ⟨y, hy1, fun h => hy2 (Or.inl h)⟩
    have hv_eq : (build η).2 = some (Classical.choose hsr_diff1) := by
      have h2 := congrArg Prod.snd hrec_eq
      rw [if_pos hsr_diff] at h2
      dsimp only at h2
      have h1 : (if hu : (Set.univ \ used).Nonempty then Classical.choose hu else fun _ => false) =
          (build η).1 := by
        rw [dif_pos huniv_ne, hu_eq]
      rw [h2, h1, dif_pos hsr_diff1]
    obtain ⟨hy_in, hy_notin⟩ := Classical.choose_spec hsr_diff1
    refine ⟨Classical.choose hsr_diff1, hy_in, hv_eq, fun h => hy_notin (Or.inl h),
      fun h => hy_notin (Or.inr h)⟩
  -- `u := fun η => (build η).1` is injective!
  have hu_inj : Function.Injective (fun η : κ.ToType => (build η).1) := by
    intro η₁ η₂ heq
    rcases lt_trichotomy η₁ η₂ with hlt | rfl | hgt
    · exact ((hbuild_eq η₂).1 (Or.inl ⟨η₁, hlt, heq⟩)).elim
    · rfl
    · exact ((hbuild_eq η₁).1 (Or.inl ⟨η₂, hgt, heq.symm⟩)).elim
  -- Every always-valid `z` has an element of `simRange z` outside `Set.range u`!
  have hno_perf : ∀ z : ℕ → Bool,
      ∃ b : ℕ → Bool, ¬ simValid z b ∨ simReal z b ∉ Set.range (fun η : κ.ToType => (build η).1) := by
    intro z
    by_cases hvalid : ∀ b, simValid z b
    · let η := e.symm z
      have heη : e η = z := e.apply_symm_apply z
      obtain ⟨y, hy_sr, hv, hy_used, hy_ne⟩ := (hbuild_eq η).2 (heη.symm ▸ hvalid)
      rw [heη] at hy_sr
      obtain ⟨b, _, rfl⟩ := hy_sr
      refine ⟨b, Or.inr ?_⟩
      rintro ⟨ξ, hξ⟩
      rcases lt_trichotomy ξ η with hlt | rfl | hgt
      · exact hy_used (Or.inl ⟨ξ, hlt, hξ⟩)
      · exact hy_ne hξ.symm
      · exact (hbuild_eq ξ).1 (Or.inr ⟨η, hgt, by rw [hv]; exact congrArg some hξ.symm⟩)
    · push_neg at hvalid
      obtain ⟨b, hb⟩ := hvalid
      exact ⟨b, Or.inl hb⟩
  -- Embed `Set.Iio omega1` into `κ.ToType` via `omega1 ≤ κ`
  have hle_κ : omega1 ≤ κ := Cardinal.ord_le_ord.2 haleph1_le
  let emb : Set.Iio omega1 → κ.ToType :=
    fun x => Ordinal.ToType.mk ⟨x.1, lt_of_lt_of_le x.2 hle_κ⟩
  have hemb_inj : Function.Injective emb := fun x₁ x₂ h => by
    have h1 := Ordinal.ToType.mk.injective h
    exact Subtype.ext (congrArg (Subtype.val : Set.Iio κ → Ordinal.{0}) h1)
  refine ⟨fun x => (build (emb x)).1, hu_inj.comp hemb_inj, fun z => ?_⟩
  obtain ⟨b, hb | hb⟩ := hno_perf z
  · exact ⟨b, Or.inl hb⟩
  · refine ⟨b, Or.inr ?_⟩
    rintro ⟨x, hx⟩
    exact hb ⟨emb x, hx⟩

/-! ### Section 6: Undeterminacy of `openGamePayoff omega2 targetSentence` -/

/-- Recover `n : ℕ` from `(n : Ordinal.{0})`. -/
noncomputable def ordToNat (a : Ordinal.{0}) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, a = (n : Ordinal.{0}) then Classical.choose h else 0

private lemma ordToNat_natCast (n : ℕ) : ordToNat (n : Ordinal.{0}) = n := by
  classical
  unfold ordToNat
  have hex : ∃ m : ℕ, (n : Ordinal.{0}) = (m : Ordinal.{0}) := ⟨n, rfl⟩
  rw [dif_pos hex]
  exact Nat.cast_injective (Classical.choose_spec hex).symm

/-- The unique play consistent with both `σ : StrategyP1 κ` and `τ : StrategyP2 κ`. -/
noncomputable def playOfStrategies (κ : Ordinal.{0})
    (σ : StrategyP1 κ) (τ : StrategyP2 κ) : Set.Iio κ → Bool := by
  classical
  exact WellFounded.fix (InvImage.wf Subtype.val wellFounded_lt) fun β rec =>
    if h : IsEvenOrdinal β.1 then
      σ β h (fun γ => rec ⟨γ.1, Set.mem_Iio.2 (lt_trans (Set.mem_Iio.1 γ.2) (Set.mem_Iio.1 β.2))⟩ γ.2)
    else
      τ β h (fun γ => rec ⟨γ.1, Set.mem_Iio.2 (lt_trans (Set.mem_Iio.1 γ.2) (Set.mem_Iio.1 β.2))⟩ γ.2)

private lemma consistentWithP1_playOfStrategies (κ : Ordinal.{0})
    (σ : StrategyP1 κ) (τ : StrategyP2 κ) :
    ConsistentWithP1 κ σ (playOfStrategies κ σ τ) := by
  classical
  intro β hβ
  conv_lhs => unfold playOfStrategies
  rw [WellFounded.fix_eq, dif_pos hβ]
  rfl

private lemma consistentWithP2_playOfStrategies (κ : Ordinal.{0})
    (σ : StrategyP1 κ) (τ : StrategyP2 κ) :
    ConsistentWithP2 κ τ (playOfStrategies κ σ τ) := by
  classical
  intro β hβ
  conv_lhs => unfold playOfStrategies
  rw [WellFounded.fix_eq, dif_neg hβ]
  rfl

/-- Given a Player 1 strategy `σ : StrategyP1 omega2`, a limit ordinal `γ < omega2`, and a
partial play `p : Set.Iio γ → Bool`, build the induced play on `[γ, γ + ω)` against a
Player 2 bit-stream `b : ℕ → Bool`. -/
noncomputable def induceP1Play (σ : StrategyP1 omega2) (γ : Ordinal.{0})
    (hγ : γ < omega2) (p : Set.Iio γ → Bool) (b : ℕ → Bool) :
    Set.Iio (γ + Ordinal.omega0) → Bool := by
  classical
  exact WellFounded.fix (InvImage.wf Subtype.val wellFounded_lt) fun β rec =>
    if hlt : β.1 < γ then p ⟨β.1, hlt⟩
    else if hev : IsEvenOrdinal β.1 then
      σ ⟨β.1, lt_trans β.2 (add_omega0_lt_omega2 hγ)⟩ hev
        (fun δ => rec ⟨δ.1, Set.mem_Iio.2 (lt_trans (Set.mem_Iio.1 δ.2) (Set.mem_Iio.1 β.2))⟩ δ.2)
    else
      let n := ordToNat (β.1 - γ)
      b (n / 2)

private lemma induceP1Play_lt (σ : StrategyP1 omega2) (γ : Ordinal.{0}) (hγ : γ < omega2)
    (p : Set.Iio γ → Bool) (b : ℕ → Bool) {β : Ordinal.{0}} (hβ : β < γ) :
    induceP1Play σ γ hγ p b ⟨β, lt_trans hβ (lt_add_of_pos_right γ Ordinal.omega0_pos)⟩ =
      p ⟨β, hβ⟩ := by
  classical
  conv_lhs => unfold induceP1Play
  rw [WellFounded.fix_eq, dif_pos hβ]

private lemma induceP1Play_even (σ : StrategyP1 omega2) (γ : Ordinal.{0})
    (hγlim : Order.IsSuccLimit γ) (hγ : γ < omega2) (p : Set.Iio γ → Bool)
    (b : ℕ → Bool) (k : ℕ) :
    induceP1Play σ γ hγ p b
      ⟨γ + ((2 * k : ℕ) : Ordinal.{0}), ord_add_lt_add_left (nat_lt_omega0 _) γ⟩ =
    σ ⟨γ + ((2 * k : ℕ) : Ordinal.{0}), add_nat_lt_of_lt_limit isSuccLimit_omega2 hγ (2 * k)⟩
      ((isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit hγlim) (2 * k)).2 ⟨k, by omega⟩)
      (fun δ => induceP1Play σ γ hγ p b
        ⟨δ.1, lt_trans δ.2 (ord_add_lt_add_left (nat_lt_omega0 _) γ)⟩) := by
  classical
  conv_lhs => unfold induceP1Play
  rw [WellFounded.fix_eq]
  have hnotlt : ¬ γ + ((2 * k : ℕ) : Ordinal.{0}) < γ := not_lt.2 (le_self_add)
  have hev : IsEvenOrdinal (γ + ((2 * k : ℕ) : Ordinal.{0})) :=
    (isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit hγlim) (2 * k)).2 ⟨k, by omega⟩
  rw [dif_neg hnotlt, dif_pos hev]
  rfl

private lemma induceP1Play_odd (σ : StrategyP1 omega2) (γ : Ordinal.{0})
    (hγlim : Order.IsSuccLimit γ) (hγ : γ < omega2) (p : Set.Iio γ → Bool)
    (b : ℕ → Bool) (k : ℕ) :
    induceP1Play σ γ hγ p b
      ⟨γ + ((2 * k + 1 : ℕ) : Ordinal.{0}), ord_add_lt_add_left (nat_lt_omega0 _) γ⟩ =
    b k := by
  classical
  conv_lhs => unfold induceP1Play
  rw [WellFounded.fix_eq]
  have hnotlt : ¬ γ + ((2 * k + 1 : ℕ) : Ordinal.{0}) < γ := not_lt.2 (le_self_add)
  have hnotev : ¬ IsEvenOrdinal (γ + ((2 * k + 1 : ℕ) : Ordinal.{0})) := by
    rw [isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit hγlim)]
    exact Nat.not_even_iff_odd.2 ⟨k, rfl⟩
  rw [dif_neg hnotlt, dif_neg hnotev]
  have hsub : ordToNat (γ + ((2 * k + 1 : ℕ) : Ordinal.{0}) - γ) = 2 * k + 1 := by
    rw [Ordinal.add_sub_cancel, ordToNat_natCast]
  dsimp only
  rw [hsub, show (2 * k + 1) / 2 = k by omega]

private lemma induceP1Play_agree_prefix (σ : StrategyP1 omega2) (γ : Ordinal.{0})
    (hγlim : Order.IsSuccLimit γ) (hγ : γ < omega2) (p : Set.Iio γ → Bool)
    {b₁ b₂ : ℕ → Bool} {k : ℕ} (hb : ∀ j < k, b₁ j = b₂ j) :
    ∀ δ : Ordinal.{0}, (hδ : δ < γ + ((2 * k : ℕ) : Ordinal.{0})) →
      induceP1Play σ γ hγ p b₁ ⟨δ, lt_trans hδ (ord_add_lt_add_left (nat_lt_omega0 _) γ)⟩ =
      induceP1Play σ γ hγ p b₂ ⟨δ, lt_trans hδ (ord_add_lt_add_left (nat_lt_omega0 _) γ)⟩ := by
  intro δ
  induction δ using Ordinal.induction with
  | h δ ih =>
    intro hδ
    by_cases hlt : δ < γ
    · rw [induceP1Play_lt σ γ hγ p b₁ hlt, induceP1Play_lt σ γ hγ p b₂ hlt]
    · have hle : γ ≤ δ := not_lt.1 hlt
      have hsub_lt : δ - γ < ((2 * k : ℕ) : Ordinal.{0}) := by
        rw [Ordinal.sub_lt_of_le hle]; exact hδ
      obtain ⟨m, hm_eq⟩ := Ordinal.lt_omega0.1 (lt_trans hsub_lt (nat_lt_omega0 _))
      have hδeq : δ = γ + (m : Ordinal.{0}) := by
        rw [← hm_eq, Ordinal.add_sub_cancel_of_le hle]
      subst hδeq
      have hm : m < 2 * k := by
        rw [add_lt_add_iff_left] at hδ; exact Nat.cast_lt.1 hδ
      rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · revert hδ ih
        rw [show j + j = 2 * j by omega]
        intro ih hδ
        rw [induceP1Play_even σ γ hγlim hγ p b₁ j, induceP1Play_even σ γ hγlim hγ p b₂ j]
        congr 1; funext x
        exact ih x.1 x.2 (lt_trans x.2 hδ)
      · rw [induceP1Play_odd σ γ hγlim hγ p b₁ j, induceP1Play_odd σ γ hγlim hγ p b₂ j]
        exact hb j (by omega)

/-- Reduced Player 1 strategy on `[γ, γ + ω)` induced by `σ` and history `p : Set.Iio γ → Bool`. -/
noncomputable def induceP1Reduced (σ : StrategyP1 omega2) (γ : Ordinal.{0})
    (hγ : γ < omega2) (p : Set.Iio γ → Bool) (k : ℕ) (u : Fin k → Bool) : Bool :=
  induceP1Play σ γ hγ p (fun j => if hj : j < k then u ⟨j, hj⟩ else false)
    ⟨γ + ((2 * k : ℕ) : Ordinal.{0}), ord_add_lt_add_left (nat_lt_omega0 _) γ⟩

private lemma induceP1Reduced_eq (σ : StrategyP1 omega2) (γ : Ordinal.{0})
    (hγlim : Order.IsSuccLimit γ) (hγ : γ < omega2) (p : Set.Iio γ → Bool)
    (b : ℕ → Bool) (k : ℕ) :
    induceP1Reduced σ γ hγ p k (fun i => b i.1) =
    induceP1Play σ γ hγ p b
      ⟨γ + ((2 * k : ℕ) : Ordinal.{0}), ord_add_lt_add_left (nat_lt_omega0 _) γ⟩ := by
  unfold induceP1Reduced
  rw [induceP1Play_even σ γ hγlim hγ p _ k, induceP1Play_even σ γ hγlim hγ p b k]
  congr 1; funext δ
  exact induceP1Play_agree_prefix σ γ hγlim hγ p
    (b₁ := fun j => if hj : j < k then b j else false) (b₂ := b)
    (fun j hj => dif_pos hj) δ.1 δ.2

private lemma consistent_eq_induceP1Play (σ : StrategyP1 omega2) (γ : Ordinal.{0})
    (hγlim : Order.IsSuccLimit γ) (hγ : γ < omega2) (r : Set.Iio omega2 → Bool)
    (hcons : ConsistentWithP1 omega2 σ r) (b : ℕ → Bool)
    (hb : ∀ k : ℕ, r ⟨γ + ((2 * k + 1 : ℕ) : Ordinal.{0}),
      add_nat_lt_of_lt_limit isSuccLimit_omega2 hγ (2 * k + 1)⟩ = b k) :
    ∀ δ : Ordinal.{0}, (hδ : δ < γ + Ordinal.omega0) →
      r ⟨δ, lt_trans hδ (add_omega0_lt_omega2 hγ)⟩ =
      induceP1Play σ γ hγ (fun x => r ⟨x.1, lt_trans x.2 hγ⟩) b ⟨δ, hδ⟩ := by
  intro δ
  induction δ using Ordinal.induction with
  | h δ ih =>
    intro hδ
    by_cases hlt : δ < γ
    · rw [induceP1Play_lt σ γ hγ _ b hlt]
    · have hle : γ ≤ δ := not_lt.1 hlt
      have hsub_lt : δ - γ < Ordinal.omega0 := by
        rw [Ordinal.sub_lt_of_le hle]; exact hδ
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hsub_lt
      have hδeq : δ = γ + (m : Ordinal.{0}) := by
        rw [← hm, Ordinal.add_sub_cancel_of_le hle]
      subst hδeq
      rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · revert hδ ih
        rw [show j + j = 2 * j by omega]
        intro ih hδ
        rw [induceP1Play_even σ γ hγlim hγ _ b j]
        have hev : IsEvenOrdinal (γ + ((2 * j : ℕ) : Ordinal.{0})) :=
          (isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit hγlim) (2 * j)).2 ⟨j, by omega⟩
        rw [hcons ⟨γ + ((2 * j : ℕ) : Ordinal.{0}), Set.mem_Iio.2 (lt_trans hδ (add_omega0_lt_omega2 hγ))⟩ hev]
        congr 1; funext x
        exact ih x.1 x.2 (lt_trans x.2 hδ)
      · rw [induceP1Play_odd σ γ hγlim hγ _ b j]
        exact hb j

/-- Encoded set of reals from a partial play `p : Set.Iio γ → Bool` at a limit ordinal `γ`. -/
def encodedSetPartial (γ : Ordinal.{0}) (hγlim : Order.IsSuccLimit γ)
    (p : Set.Iio γ → Bool) : Set (ℕ → Bool) :=
  { x | ∃ (l : Ordinal.{0}) (hl : l < γ), Order.IsSuccLimit l ∧
      x = fun m => p ⟨l + ((2 * m : ℕ) : Ordinal.{0}),
        add_nat_lt_of_lt_limit hγlim hl (2 * m)⟩ }

private lemma encodedSetPartial_eq_encodedSet (r : Set.Iio omega2 → Bool)
    (γ : Ordinal.{0}) (hγlim : Order.IsSuccLimit γ) (hγ : γ < omega2) :
    encodedSetPartial γ hγlim (fun x => r ⟨x.1, lt_trans x.2 hγ⟩) = encodedSet r γ hγ := by
  ext x
  rfl

/-- No Player 1 strategy wins `openGamePayoff omega2 targetSentence`. -/
private lemma not_isWinningP1 (σ : StrategyP1 omega2) :
    ¬ IsWinningP1 omega2 (openGamePayoff omega2 targetSentence) σ := by
  classical
  intro hwin
  -- Define Player 2's counter-strategy `τ`
  let τ : StrategyP2 omega2 := fun β hβ hist =>
    let dec := ordinal_decomp_omega0 β.1
    let l := Classical.choose dec
    let n := Classical.choose (Classical.choose_spec dec)
    let k := n / 2
    if hll : IsLimOfLim l then
      if hl_le : l ≤ β.1 then
        let p : Set.Iio l → Bool := fun x => hist ⟨x.1, lt_of_lt_of_le x.2 hl_le⟩
        let hlt : l < omega2 := lt_of_le_of_lt hl_le β.2
        let hlim : Order.IsSuccLimit l := isLimOfLim_isSuccLimit hll
        let z := codeStrategy (induceP1Reduced σ l hlt p)
        let X := encodedSetPartial l hlim p
        if hex : ∃ b : ℕ → Bool, ¬ (simValid z b ∧ simReal z b ∈ X) then
          Classical.choose hex k
        else false
      else false
    else if hexγ : ∃ γ : Ordinal.{0}, IsLimOfLim γ ∧ l = γ + Ordinal.omega0 then
      let γ := Classical.choose hexγ
      if hγ_le : γ ≤ β.1 then
        let p : Set.Iio γ → Bool := fun x => hist ⟨x.1, lt_of_lt_of_le x.2 hγ_le⟩
        let hγlt : γ < omega2 := lt_of_le_of_lt hγ_le β.2
        codeStrategy (induceP1Reduced σ γ hγlt p) k
      else false
    else false
  let r := playOfStrategies omega2 σ τ
  have hcons1 : ConsistentWithP1 omega2 σ r := consistentWithP1_playOfStrategies omega2 σ τ
  have hcons2 : ConsistentWithP2 omega2 τ r := consistentWithP2_playOfStrategies omega2 σ τ
  have hmem := hwin r hcons1
  rw [mem_openGamePayoff_targetSentence] at hmem
  obtain ⟨γ, hγlt, hγll, hplayValid, hplayIn, hcond3⟩ := hmem
  have hγlim : Order.IsSuccLimit γ := isLimOfLim_isSuccLimit hγll
  let p : Set.Iio γ → Bool := fun x => r ⟨x.1, lt_trans x.2 hγlt⟩
  let z_strat := codeStrategy (induceP1Reduced σ γ hγlt p)
  let X := encodedSetPartial γ hγlim p
  have hXeq : X = encodedSet r γ hγlt := encodedSetPartial_eq_encodedSet r γ hγlim hγlt
  -- Helper: evaluate `τ` at `γ + (2k + 1)`
  have hτ_case1 : ∀ k : ℕ,
      r ⟨γ + ((2 * k + 1 : ℕ) : Ordinal.{0}),
        add_nat_lt_of_lt_limit isSuccLimit_omega2 hγlt (2 * k + 1)⟩ =
      (if hex : ∃ b : ℕ → Bool, ¬ (simValid z_strat b ∧ simReal z_strat b ∈ X) then
        Classical.choose hex k else false) := by
    intro k
    have hβodd : ¬ IsEvenOrdinal (γ + ((2 * k + 1 : ℕ) : Ordinal.{0})) := by
      rw [isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit hγlim)]
      exact Nat.not_even_iff_odd.2 ⟨k, rfl⟩
    rw [hcons2 ⟨γ + ((2 * k + 1 : ℕ) : Ordinal.{0}), Set.mem_Iio.2 (add_nat_lt_of_lt_limit isSuccLimit_omega2 hγlt (2 * k + 1))⟩ hβodd]
    dsimp only [τ]
    have hdec_spec := Classical.choose_spec (Classical.choose_spec
      (ordinal_decomp_omega0 (γ + ((2 * k + 1 : ℕ) : Ordinal.{0}))))
    obtain ⟨hl_eq, hn_eq⟩ := ordinal_decomp_unique hdec_spec.1
      (isSuccPrelimit_of_isSuccLimit hγlim) hdec_spec.2.symm
    have hk_eq : Classical.choose (Classical.choose_spec
        (ordinal_decomp_omega0 (γ + ((2 * k + 1 : ℕ) : Ordinal.{0})))) / 2 = k := by
      rw [hn_eq]; omega
    rw [hk_eq]
    have hll' : IsLimOfLim (Classical.choose
        (ordinal_decomp_omega0 (γ + ((2 * k + 1 : ℕ) : Ordinal.{0})))) := hl_eq.symm ▸ hγll
    have hle' : Classical.choose
        (ordinal_decomp_omega0 (γ + ((2 * k + 1 : ℕ) : Ordinal.{0}))) ≤
        γ + ((2 * k + 1 : ℕ) : Ordinal.{0}) := hl_eq.symm ▸ le_self_add
    rw [dif_pos hll', dif_pos hle']
    generalize hl_gen : Classical.choose
        (ordinal_decomp_omega0 (γ + ((2 * k + 1 : ℕ) : Ordinal.{0}))) = l' at hl_eq hll' hle' ⊢
    subst hl_eq
    rfl
  -- Helper: evaluate `τ` at `γ + ω + (2k + 1)`
  have hτ_case2 : ∀ k : ℕ,
      r ⟨γ + Ordinal.omega0 + ((2 * k + 1 : ℕ) : Ordinal.{0}),
        add_nat_lt_of_lt_limit isSuccLimit_omega2 (add_omega0_lt_omega2 hγlt) (2 * k + 1)⟩ =
      z_strat k := by
    intro k
    have hγ1lim : Order.IsSuccLimit (γ + Ordinal.omega0) := isSuccLimit_add_omega0 γ
    have hβodd : ¬ IsEvenOrdinal (γ + Ordinal.omega0 + ((2 * k + 1 : ℕ) : Ordinal.{0})) := by
      rw [isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit hγ1lim)]
      exact Nat.not_even_iff_odd.2 ⟨k, rfl⟩
    rw [hcons2 ⟨γ + Ordinal.omega0 + ((2 * k + 1 : ℕ) : Ordinal.{0}), Set.mem_Iio.2 (add_nat_lt_of_lt_limit isSuccLimit_omega2 (add_omega0_lt_omega2 hγlt) (2 * k + 1))⟩ hβodd]
    dsimp only [τ]
    have hdec_spec := Classical.choose_spec (Classical.choose_spec
      (ordinal_decomp_omega0 (γ + Ordinal.omega0 + ((2 * k + 1 : ℕ) : Ordinal.{0}))))
    obtain ⟨hl_eq, hn_eq⟩ := ordinal_decomp_unique hdec_spec.1
      (isSuccPrelimit_of_isSuccLimit hγ1lim) hdec_spec.2.symm
    have hk_eq : Classical.choose (Classical.choose_spec
        (ordinal_decomp_omega0 (γ + Ordinal.omega0 + ((2 * k + 1 : ℕ) : Ordinal.{0})))) / 2 = k := by
      rw [hn_eq]; omega
    rw [hk_eq]
    have hnotll : ¬ IsLimOfLim (Classical.choose
        (ordinal_decomp_omega0 (γ + Ordinal.omega0 + ((2 * k + 1 : ℕ) : Ordinal.{0})))) :=
      hl_eq.symm ▸ not_isLimOfLim_add_omega0 γ
    have hexγ : ∃ γ' : Ordinal.{0}, IsLimOfLim γ' ∧
        Classical.choose (ordinal_decomp_omega0
          (γ + Ordinal.omega0 + ((2 * k + 1 : ℕ) : Ordinal.{0}))) = γ' + Ordinal.omega0 :=
      ⟨γ, hγll, hl_eq⟩
    rw [dif_neg hnotll, dif_pos hexγ]
    have hγ'_eq : Classical.choose hexγ = γ :=
      isLimOfLim_add_omega0_inj (Classical.choose_spec hexγ).1 hγll
        ((Classical.choose_spec hexγ).2.symm.trans hl_eq)
    have hγ'le : Classical.choose hexγ ≤ γ + Ordinal.omega0 + ((2 * k + 1 : ℕ) : Ordinal.{0}) := by
      rw [hγ'_eq]
      exact le_trans (le_self_add) (le_self_add)
    rw [dif_pos hγ'le]
    revert hγ'le
    rw [hγ'_eq]
    intro _
    rfl
  -- Split on whether `z_strat` fails against some `b` or wins against all `b`
  by_cases hex : ∃ b : ℕ → Bool, ¬ (simValid z_strat b ∧ simReal z_strat b ∈ X)
  · -- Case 1a: Player 2 played `b := Classical.choose hex` during `[γ, γ + ω)`
    let b := Classical.choose hex
    have hb_fail : ¬ (simValid z_strat b ∧ simReal z_strat b ∈ X) := Classical.choose_spec hex
    have hr_odd : ∀ k : ℕ,
        r ⟨γ + ((2 * k + 1 : ℕ) : Ordinal.{0}),
          add_nat_lt_of_lt_limit isSuccLimit_omega2 hγlt (2 * k + 1)⟩ = b k := by
      intro k
      rw [hτ_case1 k, dif_pos hex]
    have hmatch := consistent_eq_induceP1Play σ γ hγlim hγlt r hcons1 b hr_odd
    have hr_even : ∀ k : ℕ,
        r ⟨γ + ((2 * k : ℕ) : Ordinal.{0}),
          add_nat_lt_of_lt_limit isSuccLimit_omega2 hγlt (2 * k)⟩ = simMoveA z_strat b k := by
      intro k
      rw [codeStrategy_spec, induceP1Reduced_eq σ γ hγlim hγlt p b k]
      exact hmatch (γ + ((2 * k : ℕ) : Ordinal.{0})) (ord_add_lt_add_left (nat_lt_omega0 _) γ)
    have hsv : simValid z_strat b := by
      intro N
      obtain ⟨m, hmN, hrm⟩ := hplayValid N
      refine ⟨m, hmN, ?_⟩
      have := hr_even (2 * m)
      rw [show 2 * (2 * m) = 4 * m by omega] at this
      exact this.symm.trans hrm
    have hsr : simReal z_strat b = playReal r γ hγlt := by
      funext m
      simp only [simReal, playReal]
      have h0 := hr_even (2 * m)
      have h1 := hr_even (2 * m + 1)
      have hb2m := hr_odd (2 * m)
      rw [show 2 * (2 * m) = 4 * m by omega] at h0
      rw [show 2 * (2 * m + 1) = 4 * m + 2 by omega] at h1
      rw [show 2 * (2 * m) + 1 = 4 * m + 1 by omega] at hb2m
      rw [← h0, ← h1, ← hb2m]
    exact hb_fail ⟨hsv, hsr ▸ (hXeq.symm ▸ hplayIn)⟩
  · -- Case 1b: `z_strat` wins against EVERY `b`, and Player 2 wrote `z_strat` in `[γ + ω, γ + 2ω)`
    push_neg at hex
    have hz_eq : p2BlockReal r (γ + Ordinal.omega0) (add_omega0_lt_omega2 hγlt) = z_strat := by
      funext k
      exact hτ_case2 k
    let b := p1BlockReal r (γ + Ordinal.omega0 + Ordinal.omega0)
      (add_omega0_lt_omega2 (add_omega0_lt_omega2 hγlt))
    obtain ⟨hsv, hsr⟩ := hex b
    rw [hz_eq] at hcond3
    rcases hcond3 with hnotv | hnotin
    · exact hnotv hsv
    · exact hnotin (hXeq ▸ hsr)

/-- Given a Player 2 strategy `τ : StrategyP2 omega2` and a partial play `p : Set.Iio omega1 → Bool`,
extract the induced length-`ω` Player 2 strategy on `[omega1, omega1 + ω)`. -/
noncomputable def induceP2OmegaStrat (τ : StrategyP2 omega2) (p : Set.Iio omega1 → Bool) :
    OmegaP2Strat :=
  fun k u =>
    let hist : Set.Iio (omega1 + ((2 * k + 1 : ℕ) : Ordinal.{0})) → Bool := fun δ =>
      if hlt : δ.1 < omega1 then p ⟨δ.1, hlt⟩
      else
        let m := ordToNat (δ.1 - omega1)
        if hm : m < 2 * k + 1 then u ⟨m, hm⟩ else false
    have hβodd : ¬ IsEvenOrdinal (omega1 + ((2 * k + 1 : ℕ) : Ordinal.{0})) := by
      rw [isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit isSuccLimit_omega1)]
      exact Nat.not_even_iff_odd.2 ⟨k, rfl⟩
    τ ⟨omega1 + ((2 * k + 1 : ℕ) : Ordinal.{0}),
        add_nat_lt_of_lt_limit isSuccLimit_omega2 omega1_lt_omega2 (2 * k + 1)⟩
      hβodd hist

private lemma consistent_eq_playOmega (τ : StrategyP2 omega2) (r : Set.Iio omega2 → Bool)
    (hcons : ConsistentWithP2 omega2 τ r) (a : ℕ → Bool)
    (ha : ∀ k : ℕ, r ⟨omega1 + ((2 * k : ℕ) : Ordinal.{0}),
      add_nat_lt_of_lt_limit isSuccLimit_omega2 omega1_lt_omega2 (2 * k)⟩ = a k) :
    ∀ n : ℕ,
      r ⟨omega1 + (n : Ordinal.{0}),
        add_nat_lt_of_lt_limit isSuccLimit_omega2 omega1_lt_omega2 n⟩ =
      playOmega a (induceP2OmegaStrat τ (fun x => r ⟨x.1, lt_trans x.2 omega1_lt_omega2⟩)) n := by
  let p : Set.Iio omega1 → Bool := fun x => r ⟨x.1, lt_trans x.2 omega1_lt_omega2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, playOmega_even]
      exact ha k
    · rw [playOmega_odd]
      have hβodd : ¬ IsEvenOrdinal (omega1 + ((2 * k + 1 : ℕ) : Ordinal.{0})) := by
        rw [isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit isSuccLimit_omega1)]
        exact Nat.not_even_iff_odd.2 ⟨k, rfl⟩
      rw [hcons ⟨omega1 + ((2 * k + 1 : ℕ) : Ordinal.{0}), Set.mem_Iio.2 (add_nat_lt_of_lt_limit isSuccLimit_omega2 omega1_lt_omega2 (2 * k + 1))⟩ hβodd]
      dsimp only [induceP2OmegaStrat]
      congr 1
      funext δ
      by_cases hlt : δ.1 < omega1
      · rw [dif_pos hlt]
      · rw [dif_neg hlt]
        have hle : omega1 ≤ δ.1 := not_lt.1 hlt
        have hsub : δ.1 - omega1 < ((2 * k + 1 : ℕ) : Ordinal.{0}) := by
          rw [Ordinal.sub_lt_of_le hle]; exact δ.2
        obtain ⟨m, hm_eq⟩ := Ordinal.lt_omega0.1 (lt_trans hsub (nat_lt_omega0 _))
        have htoNat : ordToNat (δ.1 - omega1) = m := by
          rw [hm_eq, ordToNat_natCast]
        have hm_lt : m < 2 * k + 1 := by
          rw [hm_eq, Nat.cast_lt] at hsub; exact hsub
        have hδ_eq : δ.1 = omega1 + (m : Ordinal.{0}) := by
          rw [← hm_eq, Ordinal.add_sub_cancel_of_le hle]
        rw [htoNat, dif_pos hm_lt]
        have := ih m hm_lt
        convert this using 2
        exact Subtype.ext hδ_eq

/-- No Player 2 strategy wins `openGamePayoff omega2 targetSentence`. -/
private lemma not_isWinningP2 (τ : StrategyP2 omega2) :
    ¬ IsWinningP2 omega2 (openGamePayoff omega2 targetSentence) τ := by
  classical
  intro hwin
  obtain ⟨f, hf_inj, hf_noperf⟩ := exists_uncountable_no_perfect
  -- Define Player 1's counter-strategy `σ`
  let σ : StrategyP1 omega2 := fun β _ hist =>
    let dec := ordinal_decomp_omega0 β.1
    let l := Classical.choose dec
    let n := Classical.choose (Classical.choose_spec dec)
    let k := n / 2
    if hl1 : l < omega1 then
      f ⟨l, hl1⟩ k
    else if hlo1 : l = omega1 then
      if hle1 : omega1 ≤ β.1 then
        let p : Set.Iio omega1 → Bool := fun x => hist ⟨x.1, lt_of_lt_of_le x.2 hle1⟩
        let X := encodedSetPartial omega1 isSuccLimit_omega1 p
        let τ_p := induceP2OmegaStrat τ p
        if hex : ∃ a : ℕ → Bool, playOmegaValid a ∧ playOmegaOut a τ_p ∈ X then
          Classical.choose hex k
        else false
      else false
    else if hlo2 : l = omega1 + Ordinal.omega0 + Ordinal.omega0 then
      if hle2 : omega1 + Ordinal.omega0 + Ordinal.omega0 ≤ β.1 then
        let z : ℕ → Bool := fun j =>
          hist ⟨omega1 + Ordinal.omega0 + ((2 * j + 1 : ℕ) : Ordinal.{0}),
            lt_of_lt_of_le (ord_add_lt_add_left (nat_lt_omega0 _) _) hle2⟩
        Classical.choose (hf_noperf z) k
      else false
    else false
  let r := playOfStrategies omega2 σ τ
  have hcons1 : ConsistentWithP1 omega2 σ r := consistentWithP1_playOfStrategies omega2 σ τ
  have hcons2 : ConsistentWithP2 omega2 τ r := consistentWithP2_playOfStrategies omega2 σ τ
  -- Step 1: For every limit ordinal `l < omega1`, `p1BlockReal r l _ = f ⟨l, _⟩`
  have hblock_eq : ∀ (l : Ordinal.{0}) (hl1 : l < omega1), Order.IsSuccLimit l →
      p1BlockReal r l (lt_trans hl1 omega1_lt_omega2) = f ⟨l, hl1⟩ := by
    intro l hl1 hllim
    funext k
    simp only [p1BlockReal]
    have hev : IsEvenOrdinal (l + ((2 * k : ℕ) : Ordinal.{0})) :=
      (isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit hllim) (2 * k)).2 ⟨k, by omega⟩
    rw [hcons1 ⟨l + ((2 * k : ℕ) : Ordinal.{0}), Set.mem_Iio.2 (add_nat_lt_of_lt_limit isSuccLimit_omega2 (lt_trans hl1 omega1_lt_omega2) (2 * k))⟩ hev]
    dsimp only [σ]
    have hdec_spec := Classical.choose_spec (Classical.choose_spec
      (ordinal_decomp_omega0 (l + ((2 * k : ℕ) : Ordinal.{0}))))
    obtain ⟨hl_eq, hn_eq⟩ := ordinal_decomp_unique hdec_spec.1
      (isSuccPrelimit_of_isSuccLimit hllim) hdec_spec.2.symm
    have hk_eq : Classical.choose (Classical.choose_spec
        (ordinal_decomp_omega0 (l + ((2 * k : ℕ) : Ordinal.{0})))) / 2 = k := by
      rw [hn_eq]; omega
    rw [hk_eq]
    have hl1' : Classical.choose (ordinal_decomp_omega0 (l + ((2 * k : ℕ) : Ordinal.{0}))) < omega1 :=
      hl_eq.symm ▸ hl1
    rw [dif_pos hl1']
    congr 1
    exact Subtype.ext hl_eq
  -- Step 2: `X := encodedSet r omega1 omega1_lt_omega2` is uncountable and `⊆ Set.range f`
  let X := encodedSet r omega1 omega1_lt_omega2
  have hX_sub : X ⊆ Set.range f := by
    rintro x ⟨l, hl1, hllim, rfl⟩
    exact ⟨⟨l, hl1⟩, (hblock_eq l hl1 hllim).symm⟩
  have hX_uncount : ¬ X.Countable := by
    intro hcnt
    -- Inject `Set.Iio omega1` into `X` via `ξ ↦ f ⟨ω * (ξ + 1), _⟩`
    have hlim_lt : ∀ ξ : Set.Iio omega1, Ordinal.omega0 * (ξ.1 + 1) < omega1 := fun ξ =>
      mul_lt_omega1 omega0_lt_omega1 (isSuccLimit_omega1.succ_lt ξ.2)
    have hlim_is : ∀ ξ : Set.Iio omega1, Order.IsSuccLimit (Ordinal.omega0 * (ξ.1 + 1)) := fun ξ =>
      Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0
        (lt_of_le_of_lt bot_le (Order.lt_succ ξ.1))
    let g : Set.Iio omega1 → X := fun ξ =>
      ⟨f ⟨Ordinal.omega0 * (ξ.1 + 1), hlim_lt ξ⟩,
        ⟨Ordinal.omega0 * (ξ.1 + 1), hlim_lt ξ, hlim_is ξ,
          (hblock_eq _ (hlim_lt ξ) (hlim_is ξ)).symm⟩⟩
    have hg_inj : Function.Injective g := fun ξ₁ ξ₂ h => by
      have h1 : Ordinal.omega0 * (ξ₁.1 + 1) = Ordinal.omega0 * (ξ₂.1 + 1) :=
        congrArg Subtype.val (hf_inj (congrArg Subtype.val h))
      have h2 : ξ₁.1 + 1 = ξ₂.1 + 1 := by
        rw [← Ordinal.mul_div_cancel (ξ₁.1 + 1) Ordinal.omega0_ne_zero, h1,
            Ordinal.mul_div_cancel (ξ₂.1 + 1) Ordinal.omega0_ne_zero]
      rw [← Nat.cast_one] at h2
      exact Subtype.ext ((Ordinal.add_right_cancel 1).1 h2)
    haveI : Countable X := Set.countable_coe_iff.2 hcnt
    have hcnt_Iio : Countable (Set.Iio omega1) := Function.Injective.countable hg_inj
    have hmk_le : Cardinal.mk (Set.Iio omega1) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hmk_eq : Cardinal.mk (Set.Iio omega1) = Cardinal.lift.{1, 0} (Cardinal.aleph 1) := by
      rw [Cardinal.mk_Iio_ordinal, omega1, Cardinal.card_ord]
    rw [hmk_eq] at hmk_le
    have hle1 : Cardinal.aleph (1 : Ordinal.{0}) ≤ Cardinal.aleph0 := by
      rw [← Cardinal.lift_le.{1, 0}]
      simpa using hmk_le
    exact not_lt.2 hle1 (Cardinal.aleph0_lt_aleph.2 zero_lt_one)
  -- Step 3: Player 1 beats `τ` in `[omega1, omega1 + ω)`
  let p : Set.Iio omega1 → Bool := fun x => r ⟨x.1, lt_trans x.2 omega1_lt_omega2⟩
  let τ_p := induceP2OmegaStrat τ p
  have hX_eq : encodedSetPartial omega1 isSuccLimit_omega1 p = X :=
    encodedSetPartial_eq_encodedSet r omega1 isSuccLimit_omega1 omega1_lt_omega2
  have hex_a : ∃ a : ℕ → Bool, playOmegaValid a ∧ playOmegaOut a τ_p ∈ encodedSetPartial omega1 isSuccLimit_omega1 p := by
    by_contra hnone
    push_neg at hnone
    have hcnt := countable_of_p2_wins (X := X) (τ := τ_p) (fun a ha => hX_eq ▸ hnone a ha)
    exact hX_uncount hcnt
  let a := Classical.choose hex_a
  have ha_valid : playOmegaValid a := (Classical.choose_spec hex_a).1
  have ha_in : playOmegaOut a τ_p ∈ X := hX_eq ▸ (Classical.choose_spec hex_a).2
  have hr_even_o1 : ∀ k : ℕ,
      r ⟨omega1 + ((2 * k : ℕ) : Ordinal.{0}),
        add_nat_lt_of_lt_limit isSuccLimit_omega2 omega1_lt_omega2 (2 * k)⟩ = a k := by
    intro k
    have hev : IsEvenOrdinal (omega1 + ((2 * k : ℕ) : Ordinal.{0})) :=
      (isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit isSuccLimit_omega1) (2 * k)).2 ⟨k, by omega⟩
    rw [hcons1 ⟨omega1 + ((2 * k : ℕ) : Ordinal.{0}), Set.mem_Iio.2 (add_nat_lt_of_lt_limit isSuccLimit_omega2 omega1_lt_omega2 (2 * k))⟩ hev]
    dsimp only [σ]
    have hdec_spec := Classical.choose_spec (Classical.choose_spec
      (ordinal_decomp_omega0 (omega1 + ((2 * k : ℕ) : Ordinal.{0}))))
    obtain ⟨hl_eq, hn_eq⟩ := ordinal_decomp_unique hdec_spec.1
      (isSuccPrelimit_of_isSuccLimit isSuccLimit_omega1) hdec_spec.2.symm
    have hk_eq : Classical.choose (Classical.choose_spec
        (ordinal_decomp_omega0 (omega1 + ((2 * k : ℕ) : Ordinal.{0})))) / 2 = k := by
      rw [hn_eq]; omega
    rw [hk_eq]
    have hnotlt : ¬ Classical.choose (ordinal_decomp_omega0 (omega1 + ((2 * k : ℕ) : Ordinal.{0}))) < omega1 :=
      hl_eq.symm ▸ lt_irrefl omega1
    have hle1 : omega1 ≤ omega1 + ((2 * k : ℕ) : Ordinal.{0}) := le_self_add
    rw [dif_neg hnotlt, dif_pos hl_eq, dif_pos hle1]
    exact dif_pos hex_a
  have hmatch_o1 := consistent_eq_playOmega τ r hcons2 a hr_even_o1
  have hplayValid : playValid r omega1 omega1_lt_omega2 := by
    intro N
    obtain ⟨m, hmN, ham⟩ := ha_valid N
    refine ⟨m, hmN, ?_⟩
    have := hr_even_o1 (2 * m)
    rw [show 2 * (2 * m) = 4 * m by omega] at this
    exact this.trans ham
  have hplayReal : playReal r omega1 omega1_lt_omega2 = playOmegaOut a τ_p := by
    funext m
    simp only [playReal, playOmegaOut]
    have h0 := hr_even_o1 (2 * m)
    have h2 := hr_even_o1 (2 * m + 1)
    have h1 := hmatch_o1 (4 * m + 1)
    rw [show 2 * (2 * m) = 4 * m by omega] at h0
    rw [show 2 * (2 * m + 1) = 4 * m + 2 by omega] at h2
    rw [h0, h2, h1]
  have hplayIn : playReal r omega1 omega1_lt_omega2 ∈ X := hplayReal ▸ ha_in
  -- Step 4: Player 1 writes a counterexample `b` during `[omega1 + 2ω, omega1 + 3ω)`
  let z := p2BlockReal r (omega1 + Ordinal.omega0) (add_omega0_lt_omega2 omega1_lt_omega2)
  let b := Classical.choose (hf_noperf z)
  have hb_spec : ¬ simValid z b ∨ simReal z b ∉ Set.range f := Classical.choose_spec (hf_noperf z)
  have hb_eq :
      p1BlockReal r (omega1 + Ordinal.omega0 + Ordinal.omega0)
        (add_omega0_lt_omega2 (add_omega0_lt_omega2 omega1_lt_omega2)) = b := by
    funext k
    simp only [p1BlockReal]
    have hlim2 : Order.IsSuccLimit (omega1 + Ordinal.omega0 + Ordinal.omega0) :=
      isSuccLimit_add_omega0 _
    have hev : IsEvenOrdinal (omega1 + Ordinal.omega0 + Ordinal.omega0 + ((2 * k : ℕ) : Ordinal.{0})) :=
      (isEvenOrdinal_add_nat_iff (isSuccPrelimit_of_isSuccLimit hlim2) (2 * k)).2 ⟨k, by omega⟩
    rw [hcons1 ⟨omega1 + Ordinal.omega0 + Ordinal.omega0 + ((2 * k : ℕ) : Ordinal.{0}), Set.mem_Iio.2 (add_nat_lt_of_lt_limit isSuccLimit_omega2 (add_omega0_lt_omega2 (add_omega0_lt_omega2 omega1_lt_omega2)) (2 * k))⟩ hev]
    dsimp only [σ]
    have hdec_spec := Classical.choose_spec (Classical.choose_spec
      (ordinal_decomp_omega0 (omega1 + Ordinal.omega0 + Ordinal.omega0 + ((2 * k : ℕ) : Ordinal.{0}))))
    obtain ⟨hl_eq, hn_eq⟩ := ordinal_decomp_unique hdec_spec.1
      (isSuccPrelimit_of_isSuccLimit hlim2) hdec_spec.2.symm
    have hk_eq : Classical.choose (Classical.choose_spec
        (ordinal_decomp_omega0 (omega1 + Ordinal.omega0 + Ordinal.omega0 + ((2 * k : ℕ) : Ordinal.{0})))) / 2 = k := by
      rw [hn_eq]; omega
    rw [hk_eq]
    have hgt1 : omega1 < omega1 + Ordinal.omega0 + Ordinal.omega0 :=
      lt_trans (lt_add_of_pos_right omega1 Ordinal.omega0_pos)
        (lt_add_of_pos_right _ Ordinal.omega0_pos)
    have hnotlt : ¬ Classical.choose (ordinal_decomp_omega0
        (omega1 + Ordinal.omega0 + Ordinal.omega0 + ((2 * k : ℕ) : Ordinal.{0}))) < omega1 :=
      hl_eq.symm ▸ not_lt.2 (le_of_lt hgt1)
    have hne1 : Classical.choose (ordinal_decomp_omega0
        (omega1 + Ordinal.omega0 + Ordinal.omega0 + ((2 * k : ℕ) : Ordinal.{0}))) ≠ omega1 :=
      hl_eq.symm ▸ ne_of_gt hgt1
    have hle2 : omega1 + Ordinal.omega0 + Ordinal.omega0 ≤
        omega1 + Ordinal.omega0 + Ordinal.omega0 + ((2 * k : ℕ) : Ordinal.{0}) :=
      le_self_add
    rw [dif_neg hnotlt, dif_neg hne1, dif_pos hl_eq, dif_pos hle2]
    rfl
  -- Conclude `r ∈ openGamePayoff omega2 targetSentence`, contradicting `hwin`
  have hmem : r ∈ openGamePayoff omega2 targetSentence := by
    rw [mem_openGamePayoff_targetSentence]
    refine ⟨omega1, omega1_lt_omega2, isLimOfLim_omega1, hplayValid, hplayIn, ?_⟩
    rw [hb_eq]
    rcases hb_spec with hnotv | hnotf
    · exact Or.inl hnotv
    · exact Or.inr (fun hx => hnotf (hX_sub hx))
  exact hwin r hcons2 hmem

private lemma solution_aux :
    ∃ φ : setPredLang.Sentence, ¬ IsDetermined omega2 (openGamePayoff omega2 φ) :=
  ⟨targetSentence, fun hdet =>
    hdet.elim (fun ⟨σ, hσ⟩ => not_isWinningP1 σ hσ) (fun ⟨τ, hτ⟩ => not_isWinningP2 τ hτ)⟩

end MO446483Proof

theorem OMA.solution : type_of% @OMA.S_mo_446483.main :=
  MO446483Proof.solution_aux

