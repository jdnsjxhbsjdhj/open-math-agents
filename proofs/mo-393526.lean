import OMAStatements.S_mo_393526
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finsupp.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open CategoryTheory Limits Opposite Cardinal
open OMA.S_mo_393526

namespace MO393526

universe u u₁ v₁

/-! ### Section 1: PCA combinatory completeness, numerals, arithmetic, and Kleene's first PCA -/

section PCAArith

variable {A : Type u} (P : PCA A)

private lemma app₂_det {e a b r₁ r₂ : A} (h₁ : P.App₂ e a b r₁) (h₂ : P.App₂ e a b r₂) :
    r₁ = r₂ := by
  rcases h₁ with ⟨ea₁, ha₁, hb₁⟩
  rcases h₂ with ⟨ea₂, ha₂, hb₂⟩
  cases ha₁.symm.trans ha₂
  exact Option.some.inj (hb₁.symm.trans hb₂)

private noncomputable def falseC : A := (P.k1 P.idC.1).1

private lemma trueC_app₂ (a b : A) : P.App₂ P.k a b a :=
  ⟨(P.k1 a).1, (P.k1 a).2.1, (P.k1 a).2.2 b⟩

private lemma falseC_app₂ (a b : A) : P.App₂ (falseC P) a b b :=
  ⟨P.idC.1, (P.k1 P.idC.1).2.2 a, P.idC.2 b⟩

private lemma k_ne_falseC : P.k ≠ falseC P := by
  intro h
  have h₁ : P.App₂ P.k P.k P.s P.k := trueC_app₂ P P.k P.s
  have h₂ : P.App₂ P.k P.k P.s P.s := h ▸ falseC_app₂ P P.k P.s
  exact P.k_ne_s (app₂_det P h₁ h₂)

private noncomputable def num : ℕ → A
  | 0 => P.idC.1
  | n + 1 => P.pair (falseC P) (num n)

private noncomputable def isZeroC : A := P.fstC.1

private noncomputable def predC : A := P.sndC.1

private noncomputable def succC : A := (P.mkPairC (P.k1 (falseC P)).1 P.idC.1).1

private lemma isZeroC_zero : P.app (isZeroC P) (num P 0) = some P.k :=
  (P.s2 P.idC.1 (P.k1 P.k).1).2.2.2 (P.idC.2 P.idC.1) ((P.k1 P.k).2.2 P.idC.1) (P.idC.2 P.k)

private lemma isZeroC_succ (n : ℕ) : P.app (isZeroC P) (num P (n + 1)) = some (falseC P) :=
  P.fstC.2 (falseC P) (num P n)

private lemma predC_succ (n : ℕ) : P.app (predC P) (num P (n + 1)) = some (num P n) :=
  P.sndC.2 (falseC P) (num P n)

private lemma succC_num (n : ℕ) : P.app (succC P) (num P n) = some (num P (n + 1)) :=
  (P.mkPairC (P.k1 (falseC P)).1 P.idC.1).2 ((P.k1 (falseC P)).2.2 (num P n)) (P.idC.2 (num P n))

private lemma num_injective : Function.Injective (num P) := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n =>
      have h₀ := isZeroC_zero P
      rw [h, isZeroC_succ] at h₀
      exact absurd (Option.some.inj h₀).symm (k_ne_falseC P)
  | succ m ih =>
    intro n h
    cases n with
    | zero =>
      have h₀ := isZeroC_succ P m
      rw [h, isZeroC_zero] at h₀
      exact absurd (Option.some.inj h₀) (k_ne_falseC P)
    | succ n =>
      have h₁ := predC_succ P m
      rw [h, predC_succ] at h₁
      exact congrArg Nat.succ (ih (Option.some.inj h₁).symm)

private inductive PTerm (A : Type u) : ℕ → Type u
  | var {n : ℕ} : Fin n → PTerm A n
  | cst {n : ℕ} : A → PTerm A n
  | app {n : ℕ} : PTerm A n → PTerm A n → PTerm A n

private def PTerm.eval {n : ℕ} : PTerm A n → (Fin n → A) → Option A
  | .var i, ρ => some (ρ i)
  | .cst a, _ => some a
  | .app t₁ t₂, ρ => (t₁.eval ρ).bind (fun u => (t₂.eval ρ).bind (fun v => P.app u v))

private lemma PTerm.eval_cst {n : ℕ} (a : A) (ρ : Fin n → A) :
    (PTerm.cst a).eval P ρ = some a := rfl

private lemma PTerm.eval_var {n : ℕ} (i : Fin n) (ρ : Fin n → A) :
    (PTerm.var i).eval P ρ = some (ρ i) := rfl

private lemma PTerm.eval_app_of_some {n : ℕ} {t₁ t₂ : PTerm A n} {ρ : Fin n → A} {u v r : A}
    (h₁ : t₁.eval P ρ = some u) (h₂ : t₂.eval P ρ = some v) (h₃ : P.app u v = some r) :
    (PTerm.app t₁ t₂).eval P ρ = some r := by
  simp [PTerm.eval, h₁, h₂, h₃]

private noncomputable def PTerm.lam {n : ℕ} : PTerm A (n + 1) → PTerm A n
  | .var i =>
    if h : i.1 < n then .app (.cst P.k) (.var ⟨i.1, h⟩) else .cst P.idC.1
  | .cst a => .app (.cst P.k) (.cst a)
  | .app t₁ t₂ => .app (.app (.cst P.s) t₁.lam) t₂.lam

private lemma PTerm.lam_total {n : ℕ} :
    ∀ (t : PTerm A (n + 1)) (ρ : Fin n → A), ∃ e : A, (t.lam P).eval P ρ = some e
  | .var i, ρ => by
    simp only [PTerm.lam]
    split_ifs with h
    · exact ⟨(P.k1 (ρ ⟨i.1, h⟩)).1, PTerm.eval_app_of_some P
        (PTerm.eval_cst P _ _) (PTerm.eval_var P _ _) (P.k1 (ρ ⟨i.1, h⟩)).2.1⟩
    · exact ⟨P.idC.1, rfl⟩
  | .cst a, ρ =>
    ⟨(P.k1 a).1,
      PTerm.eval_app_of_some P (PTerm.eval_cst P _ ρ) (PTerm.eval_cst P _ ρ) (P.k1 a).2.1⟩
  | .app t₁ t₂, ρ => by
    obtain ⟨e₁, he₁⟩ := PTerm.lam_total t₁ ρ
    obtain ⟨e₂, he₂⟩ := PTerm.lam_total t₂ ρ
    obtain ⟨sa, sab, hsa, hsab⟩ := P.s_total e₁ e₂
    exact ⟨sab, PTerm.eval_app_of_some P
      (PTerm.eval_app_of_some P (PTerm.eval_cst P _ ρ) he₁ hsa) he₂ hsab⟩

private lemma PTerm.lam_spec {n : ℕ} :
    ∀ (t : PTerm A (n + 1)) (ρ : Fin n → A) (x e r : A),
      (t.lam P).eval P ρ = some e → t.eval P (Fin.snoc ρ x) = some r → P.app e x = some r
  | .var i, ρ, x, e, r, he, hr => by
    simp only [PTerm.lam] at he
    have hri : (Fin.snoc ρ x : Fin (n + 1) → A) i = r := Option.some.inj hr
    split_ifs at he with h
    · have hka : P.app P.k (ρ ⟨i.1, h⟩) = some e := by simpa [PTerm.eval] using he
      cases Option.some.inj (hka.symm.trans (P.k1 (ρ ⟨i.1, h⟩)).2.1)
      have hic : i = (⟨i.1, h⟩ : Fin n).castSucc := rfl
      rw [hic, Fin.snoc_castSucc] at hri
      rw [← hri]
      exact (P.k1 (ρ ⟨i.1, h⟩)).2.2 x
    · cases Option.some.inj he
      have hi : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      rw [hi, Fin.snoc_last] at hri
      rw [← hri]
      exact P.idC.2 x
  | .cst a, _, x, e, r, he, hr => by
    cases Option.some.inj hr
    have hka : P.app P.k a = some e := by simpa [PTerm.lam, PTerm.eval] using he
    cases Option.some.inj (hka.symm.trans (P.k1 a).2.1)
    exact (P.k1 a).2.2 x
  | .app t₁ t₂, ρ, x, e, r, he, hr => by
    simp only [PTerm.lam, PTerm.eval, Option.bind_eq_some_iff, Option.some.injEq] at he hr
    rcases he with ⟨sa, ⟨_, rfl, e₁, he₁, hsa⟩, e₂, he₂, hsab⟩
    rcases hr with ⟨u, hu, v, hv, hrv⟩
    exact (P.s_app hsa hsab).mpr ⟨_, _, PTerm.lam_spec t₁ ρ x e₁ u he₁ hu,
      PTerm.lam_spec t₂ ρ x e₂ v he₂ hv, hrv⟩

private def PTerm.weaken {n : ℕ} : PTerm A n → PTerm A (n + 1)
  | .var i => .var i.castSucc
  | .cst a => .cst a
  | .app t₁ t₂ => .app t₁.weaken t₂.weaken

private lemma PTerm.eval_weaken {n : ℕ} :
    ∀ (t : PTerm A n) (ρ : Fin n → A) (x : A), (t.weaken).eval P (Fin.snoc ρ x) = t.eval P ρ
  | .var _, _, _ => by simp [PTerm.weaken, PTerm.eval]
  | .cst _, _, _ => by simp [PTerm.weaken, PTerm.eval]
  | .app t₁ t₂, ρ, x => by
    simp [PTerm.weaken, PTerm.eval, PTerm.eval_weaken t₁, PTerm.eval_weaken t₂]

private noncomputable def ifZeroTerm {n : ℕ} (tn t₀ ts : PTerm A n) : PTerm A n :=
  .app (.app (.app (.app (.cst (isZeroC P)) tn) (t₀.weaken.lam P)) (ts.weaken.lam P))
    (.cst P.idC.1)

private lemma eval_ifZeroTerm_zero {n : ℕ} {tn t₀ ts : PTerm A n} {ρ : Fin n → A} {r : A}
    (hn : tn.eval P ρ = some (num P 0)) (h₀ : t₀.eval P ρ = some r) :
    (ifZeroTerm P tn t₀ ts).eval P ρ = some r := by
  obtain ⟨e₀, he₀⟩ := PTerm.lam_total P t₀.weaken ρ
  obtain ⟨es, hes⟩ := PTerm.lam_total P ts.weaken ρ
  obtain ⟨ke₀, hke₀₁, hke₀₂⟩ := trueC_app₂ P e₀ es
  have hbr : P.app e₀ P.idC.1 = some r :=
    PTerm.lam_spec P t₀.weaken ρ P.idC.1 e₀ r he₀ (by rwa [PTerm.eval_weaken])
  exact PTerm.eval_app_of_some P
    (PTerm.eval_app_of_some P
      (PTerm.eval_app_of_some P
        (PTerm.eval_app_of_some P (PTerm.eval_cst P _ ρ) hn (isZeroC_zero P)) he₀ hke₀₁)
      hes hke₀₂) (PTerm.eval_cst P _ ρ) hbr

private lemma eval_ifZeroTerm_succ {n : ℕ} {tn t₀ ts : PTerm A n} {ρ : Fin n → A} {m : ℕ} {r : A}
    (hn : tn.eval P ρ = some (num P (m + 1))) (hs : ts.eval P ρ = some r) :
    (ifZeroTerm P tn t₀ ts).eval P ρ = some r := by
  obtain ⟨e₀, he₀⟩ := PTerm.lam_total P t₀.weaken ρ
  obtain ⟨es, hes⟩ := PTerm.lam_total P ts.weaken ρ
  obtain ⟨fe₀, hfe₀₁, hfe₀₂⟩ := falseC_app₂ P e₀ es
  have hbr : P.app es P.idC.1 = some r :=
    PTerm.lam_spec P ts.weaken ρ P.idC.1 es r hes (by rwa [PTerm.eval_weaken])
  exact PTerm.eval_app_of_some P
    (PTerm.eval_app_of_some P
      (PTerm.eval_app_of_some P
        (PTerm.eval_app_of_some P (PTerm.eval_cst P _ ρ) hn (isZeroC_succ P m)) he₀ hfe₀₁)
      hes hfe₀₂) (PTerm.eval_cst P _ ρ) hbr

/-- Strict recursion combinator `fixC P f`: always defined, satisfying `fixC f y ≃ f (fixC f) y`. -/
private noncomputable def fixSelfTerm : PTerm A 2 :=
  .app (.app (.var 0) (.var 0)) (.var 1)

private noncomputable def fixStep (f : A) : A :=
  (PTerm.lam_total P (.app (.cst f) ((fixSelfTerm (A := A)).lam P)) Fin.elim0).choose

private noncomputable def fixC (f : A) : A :=
  (PTerm.lam_total P (fixSelfTerm (A := A)) (Fin.snoc Fin.elim0 (fixStep P f))).choose

private lemma fixC_app {f g y r : A} (hf : P.app f (fixC P f) = some g)
    (hg : P.app g y = some r) : P.app (fixC P f) y = some r := by
  let w := fixStep P f
  have hw : (((PTerm.app (.cst f) ((fixSelfTerm (A := A)).lam P)).lam P).eval P Fin.elim0) =
      some w :=
    (PTerm.lam_total P (.app (.cst f) ((fixSelfTerm (A := A)).lam P)) Fin.elim0).choose_spec
  have hd : ((fixSelfTerm (A := A)).lam P).eval P (Fin.snoc Fin.elim0 w) = some (fixC P f) :=
    (PTerm.lam_total P (fixSelfTerm (A := A)) (Fin.snoc Fin.elim0 w)).choose_spec
  have hww : P.app w w = some g :=
    PTerm.lam_spec P (.app (.cst f) ((fixSelfTerm (A := A)).lam P)) Fin.elim0 w w g hw
      (PTerm.eval_app_of_some P (PTerm.eval_cst P _ _) hd hf)
  exact PTerm.lam_spec P (fixSelfTerm (A := A)) (Fin.snoc Fin.elim0 w) y (fixC P f) r hd
    (PTerm.eval_app_of_some P
      (PTerm.eval_app_of_some P (PTerm.eval_var P 0 _) (PTerm.eval_var P 0 _) hww)
      (PTerm.eval_var P 1 _) hg)

/-- Binary helper compiling a 3-variable body `t : PTerm A 3` (`rec, n, m`) into a fixed point. -/
private noncomputable def compileRec₂ (body : PTerm A 3) : A :=
  fixC P (PTerm.lam_total P ((body.lam P).lam P) Fin.elim0).choose

private lemma compileRec₂_app₂ (body : PTerm A 3) {x y r : A}
    (hb : body.eval P (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (compileRec₂ P body)) x) y) =
      some r) :
    P.App₂ (compileRec₂ P body) x y r := by
  let c := compileRec₂ P body
  let f := (PTerm.lam_total P ((body.lam P).lam P) Fin.elim0).choose
  have hf : (((body.lam P).lam P).lam P).eval P Fin.elim0 = some f :=
    (PTerm.lam_total P ((body.lam P).lam P) Fin.elim0).choose_spec
  let ρ₁ : Fin 1 → A := Fin.snoc Fin.elim0 c
  let ρ₂ : Fin 2 → A := Fin.snoc ρ₁ x
  obtain ⟨g, hg⟩ := PTerm.lam_total P (body.lam P) ρ₁
  obtain ⟨h, hh⟩ := PTerm.lam_total P body ρ₂
  have hfc : P.app f c = some g := PTerm.lam_spec P _ Fin.elim0 c f g hf hg
  have hgx : P.app g x = some h := PTerm.lam_spec P _ ρ₁ x g h hg hh
  have hcx : P.app c x = some h := fixC_app P hfc hgx
  exact ⟨h, hcx, PTerm.lam_spec P body ρ₂ y h r hh hb⟩

private noncomputable def addBody : PTerm A 3 :=
  ifZeroTerm P (.var 1) (.var 2)
    (.app (.cst (succC P)) (.app (.app (.var 0) (.app (.cst (predC P)) (.var 1))) (.var 2)))

private noncomputable def addC : A := compileRec₂ P (addBody P)

private lemma addC_num (n m : ℕ) : P.App₂ (addC P) (num P n) (num P m) (num P (n + m)) := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact compileRec₂_app₂ P (addBody P)
      (eval_ifZeroTerm_zero P (PTerm.eval_var P 1 _) (PTerm.eval_var P 2 _))
  | succ n ih =>
    rw [Nat.succ_add]
    rcases ih with ⟨an, han, hanm⟩
    exact compileRec₂_app₂ P (addBody P) (eval_ifZeroTerm_succ P (PTerm.eval_var P 1 _)
      (PTerm.eval_app_of_some P (PTerm.eval_cst P _ _)
        (PTerm.eval_app_of_some P
          (PTerm.eval_app_of_some P (PTerm.eval_var P 0 _)
            (PTerm.eval_app_of_some P (PTerm.eval_cst P _ _) (PTerm.eval_var P 1 _)
              (predC_succ P n)) han)
          (PTerm.eval_var P 2 _) hanm)
        (succC_num P (n + m))))

private noncomputable def mulBody : PTerm A 3 :=
  ifZeroTerm P (.var 1) (.cst (num P 0))
    (.app (.app (.cst (addC P)) (.var 2))
      (.app (.app (.var 0) (.app (.cst (predC P)) (.var 1))) (.var 2)))

private noncomputable def mulC : A := compileRec₂ P (mulBody P)

private lemma mulC_num (n m : ℕ) : P.App₂ (mulC P) (num P n) (num P m) (num P (n * m)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact compileRec₂_app₂ P (mulBody P)
      (eval_ifZeroTerm_zero P (PTerm.eval_var P 1 _) (PTerm.eval_cst P _ _))
  | succ n ih =>
    have heq : (n + 1) * m = m + n * m := by rw [Nat.succ_mul, Nat.add_comm]
    rw [heq]
    rcases ih with ⟨mn, hmn, hmnm⟩
    rcases addC_num P m (n * m) with ⟨am, ham, hamn⟩
    exact compileRec₂_app₂ P (mulBody P) (eval_ifZeroTerm_succ P (PTerm.eval_var P 1 _)
      (PTerm.eval_app_of_some P
        (PTerm.eval_app_of_some P (PTerm.eval_cst P _ _) (PTerm.eval_var P 2 _) ham)
        (PTerm.eval_app_of_some P
          (PTerm.eval_app_of_some P (PTerm.eval_var P 0 _)
            (PTerm.eval_app_of_some P (PTerm.eval_cst P _ _) (PTerm.eval_var P 1 _)
              (predC_succ P n)) hmn)
          (PTerm.eval_var P 2 _) hmnm)
        hamn))

end PCAArith

section KleenePCA

open Nat.Partrec

private noncomputable def kleeneApp (a b : ℕ) : Option ℕ := by
  classical
  exact if h : ((Code.ofNatCode a).eval b).Dom then some (((Code.ofNatCode a).eval b).get h)
    else none

private lemma kleeneApp_eq_some {a b r : ℕ} :
    kleeneApp a b = some r ↔ r ∈ (Code.ofNatCode a).eval b := by
  classical
  unfold kleeneApp
  split_ifs with h
  · simp only [Option.some.injEq, Part.mem_eq]
    exact ⟨fun hr => ⟨h, hr⟩, fun ⟨_, hr⟩ => hr⟩
  · simp only [false_iff, Part.mem_eq]
    exact fun ⟨hd, _⟩ => h hd

private lemma partrec_kleeneS :
    Nat.Partrec (fun p : ℕ =>
      let ab := p.unpair.1
      let c := p.unpair.2
      ((Code.ofNatCode ab.unpair.1).eval c).bind fun ac =>
        ((Code.ofNatCode ab.unpair.2).eval c).bind fun bc =>
          (Code.ofNatCode ac).eval bc) := by
  have hev : Partrec₂ (fun a x : ℕ => (Code.ofNatCode a).eval x) :=
    Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd
  have h_a : Computable (fun p : ℕ => p.unpair.1.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
  have h_b : Computable (fun p : ℕ => p.unpair.1.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
  have h_c : Computable (fun p : ℕ => p.unpair.2) :=
    Computable.snd.comp Computable.unpair
  have h_ac : _root_.Partrec (fun p : ℕ => (Code.ofNatCode p.unpair.1.unpair.1).eval p.unpair.2) :=
    hev.comp h_a h_c
  have h_bc : _root_.Partrec (fun p : ℕ => (Code.ofNatCode p.unpair.1.unpair.2).eval p.unpair.2) :=
    hev.comp h_b h_c
  have h_all : _root_.Partrec (fun p : ℕ =>
      ((Code.ofNatCode p.unpair.1.unpair.1).eval p.unpair.2).bind fun ac =>
        ((Code.ofNatCode p.unpair.1.unpair.2).eval p.unpair.2).bind fun bc =>
          (Code.ofNatCode ac).eval bc) :=
    h_ac.bind (Partrec.bind (h_bc.comp Computable.fst)
      (hev.comp (Computable.snd.comp Computable.fst) Computable.snd))
  exact Partrec.nat_iff.mp h_all

/-- Kleene's first algebra `K₁` on `ℕ`, encoding partial recursive application. -/
private noncomputable def kleeneNatPCA : PCA ℕ := by
  have hofenc : ∀ c : Code, Code.ofNatCode (Code.encodeCode c) = c := fun c => by
    rw [← Code.ofNatCode_eq, ← Code.encodeCode_eq, Denumerable.ofNat_encode]
  have hk_pr : Nat.Partrec (fun a : ℕ => Part.some (Code.encodeCode (Code.const a))) := by
    have hc : Computable (fun a : ℕ => Code.encodeCode (Code.const a)) :=
      ((Computable.encode (α := Code)).comp Code.primrec_const.to_comp).of_eq fun a =>
        congrFun Code.encodeCode_eq (Code.const a)
    exact Partrec.nat_iff.mp hc.partrec
  let ck : Code := (Code.exists_code.mp hk_pr).choose
  have hck : ck.eval = fun a : ℕ => Part.some (Code.encodeCode (Code.const a)) :=
    (Code.exists_code.mp hk_pr).choose_spec
  let cg : Code := (Code.exists_code.mp partrec_kleeneS).choose
  have hcg : cg.eval = _ := (Code.exists_code.mp partrec_kleeneS).choose_spec
  have cur_code : ∀ d : Code, ∃ cd : Code,
      cd.eval = fun a : ℕ => Part.some (Code.encodeCode (d.curry a)) := fun d => by
    have hc : Computable (fun a : ℕ => Code.encodeCode (d.curry a)) :=
      ((Computable.encode (α := Code)).comp
        (Code.primrec₂_curry.to_comp.comp (Computable.const d) Computable.id)).of_eq fun a =>
        congrFun Code.encodeCode_eq (d.curry a)
    exact Code.exists_code.mp (Partrec.nat_iff.mp hc.partrec)
  let cs₁ : Code := (cur_code cg).choose
  have hcs₁ : cs₁.eval = fun p : ℕ => Part.some (Code.encodeCode (cg.curry p)) :=
    (cur_code cg).choose_spec
  let cs₀ : Code := (cur_code cs₁).choose
  have hcs₀ : cs₀.eval = fun a : ℕ => Part.some (Code.encodeCode (cs₁.curry a)) :=
    (cur_code cs₁).choose_spec
  have hk_app : ∀ a : ℕ, ∃ ka : ℕ,
      kleeneApp (Code.encodeCode ck) a = some ka ∧ ∀ b : ℕ, kleeneApp ka b = some a := by
    intro a
    refine ⟨Code.encodeCode (Code.const a), ?_, fun b => ?_⟩
    · rw [kleeneApp_eq_some, hofenc, hck]; exact Part.mem_some _
    · rw [kleeneApp_eq_some, hofenc, Code.eval_const]; exact Part.mem_some _
  have hs_tot : ∀ a b : ℕ,
      kleeneApp (Code.encodeCode cs₀) a = some (Code.encodeCode (cs₁.curry a)) ∧
      kleeneApp (Code.encodeCode (cs₁.curry a)) b =
        some (Code.encodeCode (cg.curry (Nat.pair a b))) := by
    intro a b
    constructor
    · rw [kleeneApp_eq_some, hofenc, hcs₀]; exact Part.mem_some _
    · rw [kleeneApp_eq_some, hofenc, Code.eval_curry, hcs₁]; exact Part.mem_some _
  refine
    { app := kleeneApp
      k := Code.encodeCode ck
      s := Code.encodeCode cs₀
      k_ne_s := ?_
      k_app := hk_app
      s_total := fun a b => ⟨_, _, (hs_tot a b).1, (hs_tot a b).2⟩
      s_app := ?_ }
  · intro heq
    obtain ⟨ka, hka₁, hka₂⟩ := hk_app 0
    have hs := hs_tot 0 0
    rw [← heq] at hs
    cases Option.some.inj (hka₁.symm.trans hs.1)
    have h0 : Code.encodeCode (cg.curry (Nat.pair 0 0)) = 0 :=
      Option.some.inj (hs.2.symm.trans (hka₂ 0))
    have hc : cg.curry (Nat.pair 0 0) = Code.zero := by
      have h1 := congrArg Code.ofNatCode h0
      rw [hofenc] at h1
      exact h1.trans (by simp [Code.ofNatCode])
    simp [Code.curry] at hc
  · intro a b c sa sab r hsa hsab
    have hs := hs_tot a b
    cases Option.some.inj (hsa.symm.trans hs.1)
    cases Option.some.inj (hsab.symm.trans hs.2)
    simp only [kleeneApp_eq_some, hofenc, Code.eval_curry, hcg, Nat.unpair_pair, Part.mem_bind_iff]
    exact ⟨fun ⟨ac, hac, bc, hbc, hr⟩ => ⟨ac, bc, hac, hbc, hr⟩,
      fun ⟨ac, bc, hac, hbc, hr⟩ => ⟨ac, hac, bc, hbc, hr⟩⟩

/-- Universe-lifted Kleene first algebra `PCA (ULift.{u} ℕ)`. -/
private noncomputable def kleenePCA : PCA (ULift.{u} ℕ) where
  app a b := (kleeneNatPCA.app a.down b.down).map ULift.up
  k := ULift.up kleeneNatPCA.k
  s := ULift.up kleeneNatPCA.s
  k_ne_s h := kleeneNatPCA.k_ne_s (congrArg ULift.down h)
  k_app a :=
    let ⟨ka, h₁, h₂⟩ := kleeneNatPCA.k_app a.down
    ⟨ULift.up ka, by simp [h₁], fun b => by simp [h₂ b.down]⟩
  s_total a b :=
    let ⟨sa, sab, h₁, h₂⟩ := kleeneNatPCA.s_total a.down b.down
    ⟨ULift.up sa, ULift.up sab, by simp [h₁], by simp [h₂]⟩
  s_app {a b c sa sab r} hsa hsab := by
    simp only [Option.map_eq_some_iff] at hsa hsab ⊢
    rcases hsa with ⟨_, hsa, rfl⟩
    rcases hsab with ⟨_, hsab, rfl⟩
    constructor
    · rintro ⟨r₀, hr, rfl⟩
      obtain ⟨ac, bc, hac, hbc, hr'⟩ := (kleeneNatPCA.s_app hsa hsab).mp hr
      exact ⟨⟨ac⟩, ⟨bc⟩, ⟨ac, hac, rfl⟩, ⟨bc, hbc, rfl⟩, r₀, hr', rfl⟩
    · rintro ⟨_, _, ⟨ac, hac, rfl⟩, ⟨bc, hbc, rfl⟩, r₀, hr, rfl⟩
      exact ⟨r₀, (kleeneNatPCA.s_app hsa hsab).mpr ⟨ac, bc, hac, hbc, hr⟩, rfl⟩

end KleenePCA

/-! ### Section 2: Erdos-Rado stepping-up theorem and same-universe cardinality coloring -/

section ErdosRado

private noncomputable def expIter : ℕ → Cardinal.{u} → Cardinal.{u}
  | 0, κ => κ
  | m + 1, κ => (2 : Cardinal.{u}) ^ expIter m κ

private lemma expIter_add (a b : ℕ) (κ : Cardinal.{u}) :
    expIter (a + b) κ = expIter a (expIter b κ) := by
  induction a with
  | zero => simp [expIter]
  | succ a ih => simp [Nat.succ_add, expIter, ih]

private lemma le_expIter (m : ℕ) (κ : Cardinal.{u}) : κ ≤ expIter m κ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (Cardinal.cantor (expIter m κ)).le

private lemma aleph0_le_expIter {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (m : ℕ) :
    ℵ₀ ≤ expIter m μ :=
  hμ.trans (le_expIter m μ)

private lemma card_small_subsets_le {α : Type u} (S : Set α) {τ : Cardinal.{u}}
    (hτ : ℵ₀ ≤ τ) (hS : #S ≤ (2 : Cardinal.{u}) ^ τ) :
    #{T : Set α // T ⊆ S ∧ #T ≤ τ} ≤ (2 : Cardinal.{u}) ^ τ := by
  have h2τ : ℵ₀ ≤ (2 : Cardinal.{u}) ^ τ := hτ.trans (Cardinal.cantor τ).le
  have hinj : ∃ φ : {T : Set α // T ⊆ S ∧ #T ≤ τ} → (τ.out → Option S), Function.Injective φ := by
    classical
    have hmap : ∀ T : {T : Set α // T ⊆ S ∧ #T ≤ τ},
        ∃ g : τ.out → Option S, ∀ a : α,
          a ∈ T.1 ↔ ∃ (i : τ.out) (s : S), g i = some s ∧ s.1 = a := by
      rintro ⟨T, hTS, hT⟩
      have hle : #T ≤ #(τ.out) := by simpa using hT
      obtain ⟨S', hS'⟩ := Cardinal.le_mk_iff_exists_set.mp hle
      have ⟨j⟩ := Cardinal.eq.mp hS'.symm
      obtain ⟨f, hf⟩ : ∃ f : T → τ.out, Function.Injective f :=
        ⟨fun t => (j t).1, fun _ _ h => j.injective (Subtype.ext h)⟩
      refine ⟨fun i => if h : ∃ t : T, f t = i then some ⟨h.choose.1, hTS h.choose.2⟩ else none,
        fun a => ⟨fun ha => ?_, ?_⟩⟩
      · have hex : ∃ t : T, f t = f ⟨a, ha⟩ := ⟨⟨a, ha⟩, rfl⟩
        refine ⟨f ⟨a, ha⟩, ⟨a, hTS ha⟩, ?_, rfl⟩
        simp only [dif_pos hex, Option.some.injEq, Subtype.mk.injEq]
        exact congrArg Subtype.val (hf hex.choose_spec)
      · rintro ⟨i, s, hgi, rfl⟩
        dsimp only at hgi
        split_ifs at hgi with hex
        cases Option.some.inj hgi
        exact hex.choose.2
    refine ⟨fun T => (hmap T).choose, fun T₁ T₂ h => Subtype.ext (Set.ext fun a => ?_)⟩
    have heq : (hmap T₁).choose = (hmap T₂).choose := h
    rw [(hmap T₁).choose_spec a, (hmap T₂).choose_spec a, heq]
  rcases hinj with ⟨φ, hφ⟩
  calc #{T : Set α // T ⊆ S ∧ #T ≤ τ}
      ≤ #(τ.out → Option S) := Cardinal.mk_le_of_injective hφ
    _ = (#S + 1) ^ τ := by simp [Cardinal.mk_option]
    _ ≤ ((2 : Cardinal.{u}) ^ τ + 1) ^ τ :=
        Cardinal.power_le_power_right (add_le_add_left hS 1)
    _ = ((2 : Cardinal.{u}) ^ τ) ^ τ := by rw [Cardinal.add_one_eq h2τ]
    _ = (2 : Cardinal.{u}) ^ (τ * τ) := by rw [← Cardinal.power_mul]
    _ = (2 : Cardinal.{u}) ^ τ := by rw [Cardinal.mul_eq_self hτ]

private lemma power_nat_le_self {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) :
    ∀ m : ℕ, τ ^ (m : Cardinal.{u}) ≤ τ
  | 0 => by
    rw [Nat.cast_zero, Cardinal.power_zero]
    exact Cardinal.one_le_aleph0.trans hτ
  | m + 1 => by
    rw [Nat.cast_succ, Cardinal.power_add, Cardinal.power_one]
    exact (mul_le_mul' (power_nat_le_self hτ m) le_rfl).trans (Cardinal.mul_eq_self hτ).le

private lemma card_finsets_of_card_le {α : Type u} (B : Set α) (m : ℕ) {τ : Cardinal.{u}}
    (hτ : ℵ₀ ≤ τ) (hB : #B ≤ τ) :
    #{F : Finset α // (↑F : Set α) ⊆ B ∧ F.card = m} ≤ τ := by
  let D := {F : Finset α // (↑F : Set α) ⊆ B ∧ F.card = m}
  have hemb : ∀ d : D, ∃ f : Fin m → B, ∀ a : α, a ∈ d.1 ↔ ∃ i : Fin m, (f i).1 = a := by
    rintro ⟨F, hFB, hFc⟩
    have hc : Fintype.card F = m := by simpa using hFc
    let e : Fin m ≃ F := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨fun i => ⟨(e i).1, hFB (e i).2⟩, fun a => ⟨fun ha => ⟨e.symm ⟨a, ha⟩, by simp⟩, ?_⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  have hinj : Function.Injective (fun d : D => (hemb d).choose) := by
    intro d₁ d₂ h
    have heq : (hemb d₁).choose = (hemb d₂).choose := h
    apply Subtype.ext
    ext a
    rw [(hemb d₁).choose_spec a, (hemb d₂).choose_spec a, heq]
  calc #D ≤ #(Fin m → B) := Cardinal.mk_le_of_injective hinj
    _ = #B ^ (m : Cardinal.{u}) := by simp
    _ ≤ τ ^ (m : Cardinal.{u}) := Cardinal.power_le_power_right hB
    _ ≤ τ := power_nat_le_self hτ m

private lemma card_finset_colorings_le {α β : Type u} (B : Set α) (m : ℕ) {τ : Cardinal.{u}}
    (hτ : ℵ₀ ≤ τ) (hB : #B ≤ τ) (hβ : #β ≤ (2 : Cardinal.{u}) ^ τ) :
    #({F : Finset α // (↑F : Set α) ⊆ B ∧ F.card = m} → β) ≤ (2 : Cardinal.{u}) ^ τ := by
  have hD : #{F : Finset α // (↑F : Set α) ⊆ B ∧ F.card = m} ≤ τ :=
    card_finsets_of_card_le B m hτ hB
  have h2 : (2 : Cardinal.{u}) ≠ 0 := two_ne_zero
  calc #({F : Finset α // (↑F : Set α) ⊆ B ∧ F.card = m} → β)
      = #β ^ #{F : Finset α // (↑F : Set α) ⊆ B ∧ F.card = m} := by simp
    _ ≤ ((2 : Cardinal.{u}) ^ τ) ^ #{F : Finset α // (↑F : Set α) ⊆ B ∧ F.card = m} :=
        Cardinal.power_le_power_right hβ
    _ = (2 : Cardinal.{u}) ^ (τ * #{F : Finset α // (↑F : Set α) ⊆ B ∧ F.card = m}) := by
        rw [← Cardinal.power_mul]
    _ ≤ (2 : Cardinal.{u}) ^ (τ * τ) :=
        Cardinal.power_le_power_left h2 (mul_le_mul' le_rfl hD)
    _ = (2 : Cardinal.{u}) ^ τ := by rw [Cardinal.mul_eq_self hτ]

private abbrev StepIdx {α : Type u} (β : Type u) (r : ℕ) (τ : Cardinal.{u}) (S : Set α) :
    Type u :=
  Σ B : {T : Set α // T ⊆ S ∧ #T ≤ τ},
    ({F : Finset α // (↑F : Set α) ⊆ B.1 ∧ F.card = r + 1} → β)

private def StepGood {α β : Type u} [DecidableEq α] {r : ℕ} {τ : Cardinal.{u}} {S : Set α}
    (col : Finset α → β) (p : StepIdx β r τ S) (z : α) : Prop :=
  z ∉ p.1.1 ∧ ∀ F : {F : Finset α // (↑F : Set α) ⊆ p.1.1 ∧ F.card = r + 1},
    col (insert z F.1) = p.2 F

private def stepSet {α β : Type u} [DecidableEq α] (r : ℕ) (τ : Cardinal.{u})
    (col : Finset α → β) (S : Set α) : Set α :=
  S ∪ ⋃ p : StepIdx β r τ S, {z : α | ∃ h : ∃ w : α, StepGood col p w, z = h.choose}

private lemma card_stepSet_le {α β : Type u} [DecidableEq α] (r : ℕ) {τ : Cardinal.{u}}
    (hτ : ℵ₀ ≤ τ) (hβ : #β ≤ (2 : Cardinal.{u}) ^ τ) (col : Finset α → β) {S : Set α}
    (hS : #S ≤ (2 : Cardinal.{u}) ^ τ) :
    #(stepSet r τ col S) ≤ (2 : Cardinal.{u}) ^ τ := by
  have h2τ : ℵ₀ ≤ (2 : Cardinal.{u}) ^ τ := hτ.trans (Cardinal.cantor τ).le
  have hIdx : #(StepIdx β r τ S) ≤ (2 : Cardinal.{u}) ^ τ := by
    rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun B : {T : Set α // T ⊆ S ∧ #T ≤ τ} =>
            #({F : Finset α // (↑F : Set α) ⊆ B.1 ∧ F.card = r + 1} → β))
        ≤ Cardinal.sum (fun _ : {T : Set α // T ⊆ S ∧ #T ≤ τ} => (2 : Cardinal.{u}) ^ τ) :=
          Cardinal.sum_le_sum _ _ fun B => card_finset_colorings_le B.1 (r + 1) hτ B.2.2 hβ
      _ = #{T : Set α // T ⊆ S ∧ #T ≤ τ} * (2 : Cardinal.{u}) ^ τ := Cardinal.sum_const' _ _
      _ ≤ (2 : Cardinal.{u}) ^ τ * (2 : Cardinal.{u}) ^ τ :=
          mul_le_mul' (card_small_subsets_le S hτ hS) le_rfl
      _ = (2 : Cardinal.{u}) ^ τ := Cardinal.mul_eq_self h2τ
  have hU : #(⋃ p : StepIdx β r τ S,
      {z : α | ∃ h : ∃ w : α, StepGood col p w, z = h.choose}) ≤ (2 : Cardinal.{u}) ^ τ := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    have hci : ⨆ p : StepIdx β r τ S,
        #({z : α | ∃ h : ∃ w : α, StepGood col p w, z = h.choose} : Set α) ≤ 1 := by
      refine ciSup_le' fun p => ?_
      have : Subsingleton {z : α | ∃ h : ∃ w : α, StepGood col p w, z = h.choose} :=
        ⟨fun ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ => Subtype.ext (h₁.trans h₂.symm)⟩
      exact Cardinal.mk_le_one_iff_set_subsingleton.mpr fun _ ⟨_, h₁⟩ _ ⟨_, h₂⟩ => h₁.trans h₂.symm
    calc #(StepIdx β r τ S) * _
        ≤ (2 : Cardinal.{u}) ^ τ * 1 := mul_le_mul' hIdx hci
      _ = (2 : Cardinal.{u}) ^ τ := mul_one _
  calc #(stepSet r τ col S)
      ≤ #S + #(⋃ p : StepIdx β r τ S,
          {z : α | ∃ h : ∃ w : α, StepGood col p w, z = h.choose}) := Cardinal.mk_union_le _ _
    _ ≤ (2 : Cardinal.{u}) ^ τ + (2 : Cardinal.{u}) ^ τ := add_le_add hS hU
    _ = (2 : Cardinal.{u}) ^ τ := Cardinal.add_eq_self h2τ

private structure RamOrd (τ : Cardinal.{u}) : Type u where
  val : (Order.succ τ).out

private noncomputable def ramOrdRel (τ : Cardinal.{u}) : RamOrd τ → RamOrd τ → Prop :=
  fun x y => (Cardinal.exists_ord_eq (Order.succ τ).out).choose x.val y.val

private lemma ramOrdRel_isWellOrder (τ : Cardinal.{u}) : IsWellOrder (RamOrd τ) (ramOrdRel τ) := by
  let e : RamOrd τ ≃ (Order.succ τ).out := ⟨RamOrd.val, RamOrd.mk, fun _ => rfl, fun _ => rfl⟩
  let r := (Cardinal.exists_ord_eq (Order.succ τ).out).choose
  have : IsWellOrder (Order.succ τ).out r :=
    (Cardinal.exists_ord_eq (Order.succ τ).out).choose_spec.1
  exact RelIso.IsWellOrder.preimage r e

private noncomputable instance instLinearOrderRamOrd (τ : Cardinal.{u}) :
    LinearOrder (RamOrd τ) := by
  classical
  haveI := ramOrdRel_isWellOrder τ
  exact linearOrderOfSTO (ramOrdRel τ)

private instance instWellFoundedLTRamOrd (τ : Cardinal.{u}) : WellFoundedLT (RamOrd τ) :=
  ⟨(ramOrdRel_isWellOrder τ).wf⟩

private lemma card_ramOrd (τ : Cardinal.{u}) : #(RamOrd τ) = Order.succ τ := by
  have he : RamOrd τ ≃ (Order.succ τ).out := ⟨RamOrd.val, RamOrd.mk, fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr he, Cardinal.mk_out]

private lemma card_iio_ramOrd {τ : Cardinal.{u}} (ξ : RamOrd τ) :
    #{ζ : RamOrd τ // ζ < ξ} ≤ τ := by
  let r := (Cardinal.exists_ord_eq (Order.succ τ).out).choose
  have : IsWellOrder (Order.succ τ).out r :=
    (Cardinal.exists_ord_eq (Order.succ τ).out).choose_spec.1
  have hr : Ordinal.type r = (Order.succ τ).ord :=
    (Cardinal.exists_ord_eq (Order.succ τ).out).choose_spec.2.symm.trans
      (congrArg Cardinal.ord (Cardinal.mk_out (Order.succ τ)))
  have hlt : Ordinal.typein r ξ.val < (Order.succ τ).ord := by
    rw [← hr]
    exact Ordinal.typein_lt_type r ξ.val
  have he : {ζ : RamOrd τ // ζ < ξ} ≃ {y : (Order.succ τ).out // r y ξ.val} :=
    ⟨fun z => ⟨z.1.val, z.2⟩, fun y => ⟨⟨y.1⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hsw : IsWellOrder {y : (Order.succ τ).out // r y ξ.val} (Subrel r {y | r y ξ.val}) :=
    RelEmbedding.isWellOrder (Subrel.relEmbedding r {y | r y ξ.val})
  have hc : #{y : (Order.succ τ).out // r y ξ.val} = (Ordinal.typein r ξ.val).card :=
    (@Ordinal.card_type _ (Subrel r {y | r y ξ.val}) hsw).symm
  rw [Cardinal.mk_congr he, hc]
  exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hlt)

private noncomputable def ramSet {α β : Type u} [DecidableEq α] (r : ℕ) (τ : Cardinal.{u})
    (col : Finset α → β) : RamOrd τ → Set α :=
  WellFoundedLT.fix fun ξ rec =>
    ⋃ ζ : {ζ : RamOrd τ // ζ < ξ}, stepSet r τ col (rec ζ.1 ζ.2)

private lemma ramSet_eq {α β : Type u} [DecidableEq α] (r : ℕ) (τ : Cardinal.{u})
    (col : Finset α → β) (ξ : RamOrd τ) :
    ramSet r τ col ξ = ⋃ ζ : {ζ : RamOrd τ // ζ < ξ}, stepSet r τ col (ramSet r τ col ζ.1) :=
  WellFoundedLT.fix_eq _ ξ

private lemma stepSet_subset_ramSet {α β : Type u} [DecidableEq α] (r : ℕ) (τ : Cardinal.{u})
    (col : Finset α → β) {ζ ξ : RamOrd τ} (h : ζ < ξ) :
    stepSet r τ col (ramSet r τ col ζ) ⊆ ramSet r τ col ξ := by
  conv_rhs => rw [ramSet_eq]
  exact Set.subset_iUnion (fun i : {i : RamOrd τ // i < ξ} =>
    stepSet r τ col (ramSet r τ col i.1)) ⟨ζ, h⟩

private noncomputable def ramSetTop {α β : Type u} [DecidableEq α] (r : ℕ) (τ : Cardinal.{u})
    (col : Finset α → β) : Set α :=
  ⋃ ξ : RamOrd τ, stepSet r τ col (ramSet r τ col ξ)

private lemma card_ramSet_le {α β : Type u} [DecidableEq α] (r : ℕ) {τ : Cardinal.{u}}
    (hτ : ℵ₀ ≤ τ) (hβ : #β ≤ (2 : Cardinal.{u}) ^ τ) (col : Finset α → β) (ξ : RamOrd τ) :
    #(ramSet r τ col ξ) ≤ (2 : Cardinal.{u}) ^ τ := by
  refine (ramOrdRel_isWellOrder τ).wf.induction (C := fun z => #(ramSet r τ col z) ≤ _)
    ξ fun ξ ih => ?_
  have h2τ : ℵ₀ ≤ (2 : Cardinal.{u}) ^ τ := hτ.trans (Cardinal.cantor τ).le
  have hξc : #{ζ : RamOrd τ // ζ < ξ} ≤ (2 : Cardinal.{u}) ^ τ :=
    (card_iio_ramOrd ξ).trans (Cardinal.cantor τ).le
  rw [ramSet_eq]
  refine (Cardinal.mk_iUnion_le _).trans ?_
  have hsup : ⨆ ζ : {ζ : RamOrd τ // ζ < ξ},
      #(stepSet r τ col (ramSet r τ col ζ.1)) ≤ (2 : Cardinal.{u}) ^ τ :=
    ciSup_le' fun ζ => card_stepSet_le r hτ hβ col (ih ζ.1 ζ.2)
  calc #{ζ : RamOrd τ // ζ < ξ} * _
      ≤ (2 : Cardinal.{u}) ^ τ * (2 : Cardinal.{u}) ^ τ := mul_le_mul' hξc hsup
    _ = (2 : Cardinal.{u}) ^ τ := Cardinal.mul_eq_self h2τ

private lemma card_ramSetTop_le {α β : Type u} [DecidableEq α] (r : ℕ) {τ : Cardinal.{u}}
    (hτ : ℵ₀ ≤ τ) (hβ : #β ≤ (2 : Cardinal.{u}) ^ τ) (col : Finset α → β) :
    #(ramSetTop r τ col) ≤ (2 : Cardinal.{u}) ^ τ := by
  have h2τ : ℵ₀ ≤ (2 : Cardinal.{u}) ^ τ := hτ.trans (Cardinal.cantor τ).le
  have hWc : #(RamOrd τ) ≤ (2 : Cardinal.{u}) ^ τ := by
    rw [card_ramOrd]
    exact Order.succ_le_of_lt (Cardinal.cantor τ)
  refine (Cardinal.mk_iUnion_le _).trans ?_
  have hsup : ⨆ ξ : RamOrd τ, #(stepSet r τ col (ramSet r τ col ξ)) ≤ (2 : Cardinal.{u}) ^ τ :=
    ciSup_le' fun ξ => card_stepSet_le r hτ hβ col (card_ramSet_le r hτ hβ col ξ)
  calc #(RamOrd τ) * _
      ≤ (2 : Cardinal.{u}) ^ τ * (2 : Cardinal.{u}) ^ τ := mul_le_mul' hWc hsup
    _ = (2 : Cardinal.{u}) ^ τ := Cardinal.mul_eq_self h2τ

private noncomputable def ramSeq {α β : Type u} [DecidableEq α] (r : ℕ) (τ : Cardinal.{u})
    (col : Finset α → β) (zStar : α) (hz : zStar ∉ ramSetTop r τ col) :
    RamOrd τ → α :=
  WellFoundedLT.fix fun ξ rec => by
    classical
    let B : Set α := Set.range fun ζ : {ζ : RamOrd τ // ζ < ξ} => rec ζ.1 ζ.2
    have hBc : #B ≤ τ := Cardinal.mk_range_le.trans (card_iio_ramOrd ξ)
    exact if hB : B ⊆ ramSet r τ col ξ then
      let p : StepIdx β r τ (ramSet r τ col ξ) :=
        ⟨⟨B, hB, hBc⟩, fun F => col (insert zStar F.1)⟩
      have hgood : ∃ w : α, StepGood col p w :=
        ⟨zStar, fun hmem => hz (Set.mem_iUnion.mpr ⟨ξ, Set.mem_union_left _ (hB hmem)⟩),
          fun _ => rfl⟩
      hgood.choose
    else zStar

private lemma erdos_rado_step :
    ∀ (r : ℕ) {α β : Type u} {μ : Cardinal.{u}},
      ℵ₀ ≤ μ → #β ≤ μ → Order.succ (expIter r μ) ≤ #α →
      ∀ col : Finset α → β,
        ∃ (H : Set α) (c : β), Order.succ μ ≤ #H ∧
          ∀ F : Finset α, (↑F : Set α) ⊆ H → F.card = r + 1 → col F = c
  | 0, α, β, μ, hμ, hβ, hα, col => by
    classical
    by_contra hno
    have hfib : ∀ c : β, #({x : α | col {x} = c} : Set α) ≤ μ := fun c => by
      by_contra hgt
      exact hno ⟨{x : α | col {x} = c}, c, Order.succ_le_of_lt (lt_of_not_ge hgt),
        fun F hF hFc => by
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hFc
          exact hF (Finset.mem_singleton_self x)⟩
    have heqv : α ≃ Σ c : β, ({x : α | col {x} = c} : Set α) :=
      { toFun := fun x => ⟨col {x}, ⟨x, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _, h⟩ => Sigma.ext h (by subst h; rfl) }
    have hle : #α ≤ μ := by
      rw [Cardinal.mk_congr heqv, Cardinal.mk_sigma]
      calc Cardinal.sum (fun c : β => #({x : α | col {x} = c} : Set α))
          ≤ Cardinal.sum (fun _ : β => μ) := Cardinal.sum_le_sum _ _ hfib
        _ = #β * μ := Cardinal.sum_const' _ _
        _ ≤ μ * μ := mul_le_mul' hβ le_rfl
        _ = μ := Cardinal.mul_eq_self hμ
    exact not_le_of_gt (Order.lt_succ μ) (hα.trans hle)
  | r + 1, α, β, μ, hμ, hβ, hα, col => by
    classical
    let τ : Cardinal.{u} := expIter r μ
    have hτ : ℵ₀ ≤ τ := aleph0_le_expIter hμ r
    have hβ2 : #β ≤ (2 : Cardinal.{u}) ^ τ :=
      hβ.trans ((le_expIter r μ).trans (Cardinal.cantor τ).le)
    have hramγ : #(ramSetTop r τ col) ≤ (2 : Cardinal.{u}) ^ τ :=
      card_ramSetTop_le r hτ hβ2 col
    have hexZ : ∃ z : α, z ∉ ramSetTop r τ col := by
      by_contra hall
      have huniv : ramSetTop r τ col = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun z => Classical.not_not.mp fun hz => hall ⟨z, hz⟩
      have hαle : #α ≤ (2 : Cardinal.{u}) ^ τ := by
        simpa [huniv] using hramγ
      exact not_le_of_gt (Order.lt_succ ((2 : Cardinal.{u}) ^ τ)) (hα.trans hαle)
    rcases hexZ with ⟨zStar, hzStar⟩
    let Idx : Type u := RamOrd τ
    let seq : Idx → α := ramSeq r τ col zStar hzStar
    let preB : Idx → Set α := fun ξ => Set.range fun ζ : {ζ : Idx // ζ < ξ} => seq ζ.1
    have hseq_prop : ∀ ξ : Idx,
        seq ξ ∈ stepSet r τ col (ramSet r τ col ξ) ∧
        seq ξ ∉ preB ξ ∧
        ∀ F : Finset α, (↑F : Set α) ⊆ preB ξ → F.card = r + 1 →
          col (insert (seq ξ) F) = col (insert zStar F) := by
      intro ξ
      refine (ramOrdRel_isWellOrder τ).wf.induction
        (C := fun z => seq z ∈ stepSet r τ col (ramSet r τ col z) ∧ seq z ∉ preB z ∧
          ∀ F : Finset α, (↑F : Set α) ⊆ preB z → F.card = r + 1 →
            col (insert (seq z) F) = col (insert zStar F)) ξ fun ξ ih => ?_
      have hB : preB ξ ⊆ ramSet r τ col ξ := by
        rintro _ ⟨ζ, rfl⟩
        exact stepSet_subset_ramSet r τ col ζ.2 (ih ζ.1 ζ.2).1
      have hBc : #(preB ξ) ≤ τ := Cardinal.mk_range_le.trans (card_iio_ramOrd ξ)
      let p : StepIdx β r τ (ramSet r τ col ξ) :=
        ⟨⟨preB ξ, hB, hBc⟩, fun F => col (insert zStar F.1)⟩
      have hgood : ∃ w : α, StepGood col p w :=
        ⟨zStar, fun hmem => hzStar (Set.mem_iUnion.mpr ⟨ξ, Set.mem_union_left _ (hB hmem)⟩),
          fun _ => rfl⟩
      have hfix : seq ξ = hgood.choose := by
        have h0 : ramSeq r τ col zStar hzStar ξ = hgood.choose := by
          unfold ramSeq
          rw [WellFoundedLT.fix_eq]
          exact dif_pos hB
        exact h0
      have hspec : StepGood col p (seq ξ) := hfix ▸ hgood.choose_spec
      refine ⟨Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨p, hgood, hfix⟩), hspec.1,
        fun F hFB hFc => hspec.2 ⟨F, hFB, hFc⟩⟩
    have hseq_inj : Function.Injective seq := by
      intro ξ₁ ξ₂ heq
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | he | hgt
      · exact absurd (heq ▸ (⟨⟨ξ₁, hlt⟩, rfl⟩ : seq ξ₁ ∈ preB ξ₂)) (hseq_prop ξ₂).2.1
      · exact he
      · exact absurd (heq.symm ▸ (⟨⟨ξ₂, hgt⟩, rfl⟩ : seq ξ₂ ∈ preB ξ₁)) (hseq_prop ξ₁).2.1
    have hIdxc : Order.succ (expIter r μ) ≤ #Idx := (card_ramOrd τ).ge
    obtain ⟨H', c, hH'c, hH'col⟩ :=
      erdos_rado_step r hμ hβ hIdxc (fun G : Finset Idx => col (insert zStar (G.image seq)))
    refine ⟨seq '' H', c, ?_, fun F hF hFc => ?_⟩
    · rwa [Cardinal.mk_image_eq hseq_inj]
    · have hmem : ∀ a ∈ F, ∃ ξ : Idx, ξ ∈ H' ∧ seq ξ = a := fun a ha => hF ha
      let K : Finset Idx := F.attach.image fun a => (hmem a.1 a.2).choose
      have hKH : (↑K : Set Idx) ⊆ H' := by
        intro ξ hξ
        rcases Finset.mem_image.mp hξ with ⟨a, _, rfl⟩
        exact (hmem a.1 a.2).choose_spec.1
      have hKF : K.image seq = F := by
        ext a
        simp only [K, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        refine ⟨?_, fun ha => ⟨_, ⟨a, ha, rfl⟩, (hmem a ha).choose_spec.2⟩⟩
        rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        rwa [(hmem b hb).choose_spec.2]
      have hKc : K.card = r + 2 := by
        rw [← Finset.card_image_of_injective K hseq_inj, hKF, hFc]
      have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
      let ξm : Idx := K.max' hKne
      have hξm : ξm ∈ K := Finset.max'_mem K hKne
      let G : Finset Idx := K.erase ξm
      have hGH : (↑G : Set Idx) ⊆ H' := fun ζ hζ => hKH (Finset.mem_of_mem_erase hζ)
      have hGc : G.card = r + 1 := by
        rw [Finset.card_erase_of_mem hξm, hKc]; rfl
      have hF_eq : F = insert (seq ξm) (G.image seq) := by
        rw [← hKF, ← Finset.image_insert, Finset.insert_erase hξm]
      have hGB : (↑(G.image seq) : Set α) ⊆ preB ξm := by
        intro a ha
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨ζ, hζ, rfl⟩
        have hlt : ζ < ξm :=
          lt_of_le_of_ne (Finset.le_max' K ζ (Finset.mem_of_mem_erase hζ))
            (Finset.ne_of_mem_erase hζ)
        exact ⟨⟨ζ, hlt⟩, rfl⟩
      have hGic : (G.image seq).card = r + 1 := by
        rw [Finset.card_image_of_injective G hseq_inj, hGc]
      rw [hF_eq, (hseq_prop ξm).2.2 (G.image seq) hGB hGic]
      exact hH'col G hGH hGc

private def towerIdx : ℕ → ℕ
  | 0 => 0
  | m + 1 => m + 1 + towerIdx m

private lemma erdos_rado_all_cards :
    ∀ (m : ℕ) {α β : Type u} {μ : Cardinal.{u}},
      ℵ₀ ≤ μ → #β ≤ μ → expIter (towerIdx m) μ ≤ #α →
      ∀ col : Finset α → β,
        ∃ (H : Set α) (c : ℕ → β), μ ≤ #H ∧
          ∀ k ≤ m, ∀ F : Finset α, (↑F : Set α) ⊆ H → F.card = k → col F = c k
  | 0, α, _, μ, _, _, hα, col =>
    ⟨Set.univ, fun _ => col ∅, by simpa [towerIdx, expIter] using hα,
      fun k hk F _ hFc => by
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        rw [Finset.card_eq_zero.mp (hFc.trans hk0)]⟩
  | m + 1, α, β, μ, hμ, hβ, hα, col => by
    classical
    let μ' : Cardinal.{u} := expIter (towerIdx m) μ
    have hμ' : ℵ₀ ≤ μ' := aleph0_le_expIter hμ (towerIdx m)
    have hβ' : #β ≤ μ' := hβ.trans (le_expIter (towerIdx m) μ)
    have hα' : Order.succ (expIter m μ') ≤ #α := by
      have hlt : expIter m μ' < expIter (towerIdx (m + 1)) μ := by
        simpa [towerIdx, expIter_add, expIter] using Cardinal.cantor (expIter m μ')
      exact (Order.succ_le_of_lt hlt).trans hα
    obtain ⟨H₁, cm, hH₁c, hH₁col⟩ := erdos_rado_step m hμ' hβ' hα' col
    have hH₁le : expIter (towerIdx m) μ ≤ #H₁ := (Order.le_succ μ').trans hH₁c
    let emb : H₁ ↪ α := Function.Embedding.subtype _
    obtain ⟨H₂, c₀, hH₂c, hH₂col⟩ :=
      erdos_rado_all_cards m hμ hβ hH₁le (fun G : Finset H₁ => col (G.map emb))
    refine ⟨Subtype.val '' H₂, fun k => if k = m + 1 then cm else c₀ k, ?_,
      fun k hk F hF hFc => ?_⟩
    · rwa [Cardinal.mk_image_eq Subtype.val_injective]
    · by_cases hkm : k = m + 1
      · subst hkm
        simp only [↓reduceIte]
        refine hH₁col F (fun a ha => ?_) hFc
        rcases hF ha with ⟨x, _, rfl⟩
        exact x.2
      · simp only [hkm, ↓reduceIte]
        have hkle : k ≤ m := by omega
        have hFH₁ : ∀ a ∈ F, a ∈ H₁ := fun a ha => by
          rcases hF ha with ⟨x, _, rfl⟩
          exact x.2
        let G : Finset H₁ := F.attach.map
          ⟨fun a => ⟨a.1, hFH₁ a.1 a.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
        have hGF : G.map emb = F := by
          ext a
          constructor
          · intro ha
            rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
            rcases Finset.mem_map.mp hx with ⟨b, _, hb⟩
            have hba : b.1 = emb x := congrArg Subtype.val hb
            exact hba ▸ b.2
          · intro ha
            exact Finset.mem_map.mpr ⟨⟨a, hFH₁ a ha⟩,
              Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        have hGH₂ : (↑G : Set H₁) ⊆ H₂ := by
          intro x hx
          have hxF : x.1 ∈ F := by
            rw [← hGF]
            exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
          rcases hF hxF with ⟨x', hx', heq⟩
          cases Subtype.ext heq
          exact hx'
        have hGc : G.card = k := by rw [← Finset.card_map emb, hGF, hFc]
        rw [← hGF]
        exact hH₂col k hkle G hGH₂ hGc

private def iterPow (Y : Type u) : ℕ → Type u
  | 0 => ULift.{u} ℕ ⊕ Y
  | n + 1 => Set (iterPow Y n)

private lemma card_iterPow (Y : Type u) (n : ℕ) :
    #(iterPow Y n) = expIter n #(ULift.{u} ℕ ⊕ Y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterPow, expIter, Cardinal.mk_set, ih]

/-- Same-universe index type admitting arbitrarily high iterated-powerset subsets over `Y`. -/
private def IdxType (Y : Type u) : Type u :=
  Σ n : ULift.{u} ℕ, iterPow Y n.down

private noncomputable instance instLinearOrderIdxType (Y : Type u) : LinearOrder (IdxType Y) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

private lemma exists_card_monochromatic_emb (Y : Type u) (m : ℕ)
    (col : (IdxType Y →₀ ℤ) → Y) :
    ∃ (γ : Fin m ↪o IdxType Y) (yk : ℕ → Y),
      ∀ S : Finset (Fin m), col (∑ t ∈ S, Finsupp.single (γ t) (1 : ℤ)) = yk S.card := by
  classical
  let μ : Cardinal.{u} := #(ULift.{u} ℕ ⊕ Y)
  have hμ : ℵ₀ ≤ μ := by
    have h₁ : ℵ₀ ≤ #(ULift.{u} ℕ) := by simp
    exact h₁.trans (Cardinal.mk_le_of_injective Sum.inl_injective)
  have hY : #Y ≤ μ := Cardinal.mk_le_of_injective Sum.inr_injective
  let N₀ : ℕ := towerIdx m
  let α : Type u := iterPow Y N₀
  let ι : α ↪ IdxType Y :=
    ⟨fun a => ⟨ULift.up N₀, a⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  have hα : expIter N₀ μ ≤ #α := (card_iterPow Y N₀).ge
  obtain ⟨H, yk, hHc, hHcol⟩ := erdos_rado_all_cards m hμ hY hα
    (fun F : Finset α => col (∑ a ∈ F, Finsupp.single (ι a) (1 : ℤ)))
  have hHinf : H.Infinite := by
    rw [← Set.infinite_coe_iff, Cardinal.infinite_iff]
    exact hμ.trans hHc
  obtain ⟨F₀, hF₀H, hF₀c⟩ := hHinf.exists_subset_card_eq m
  let E : Finset (IdxType Y) := F₀.map ι
  have hEc : E.card = m := by rw [Finset.card_map, hF₀c]
  let γ : Fin m ↪o IdxType Y := E.orderEmbOfFin hEc
  refine ⟨γ, yk, fun S => ?_⟩
  have hmem : ∀ t ∈ S, ∃ a ∈ F₀, ι a = γ t := fun t _ =>
    Finset.mem_map.mp (Finset.orderEmbOfFin_mem E hEc t)
  let F : Finset α := S.attach.map
    ⟨fun t => (hmem t.1 t.2).choose, fun t₁ t₂ h => Subtype.ext <| γ.injective <| by
      have he : (hmem t₁.1 t₁.2).choose = (hmem t₂.1 t₂.2).choose := h
      rw [← (hmem t₁.1 t₁.2).choose_spec.2, ← (hmem t₂.1 t₂.2).choose_spec.2, he]⟩
  have hFH : (↑F : Set α) ⊆ H := by
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨t, _, rfl⟩
    exact hF₀H (hmem t.1 t.2).choose_spec.1
  have hFc : F.card = S.card := by simp [F]
  have hsum : ∑ t ∈ S, Finsupp.single (γ t) (1 : ℤ) =
      ∑ a ∈ F, Finsupp.single (ι a) (1 : ℤ) := by
    simp only [F, Finset.sum_map]
    conv_lhs => rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun t _ => ?_
    change Finsupp.single (γ t.1) 1 = Finsupp.single (ι (hmem t.1 t.2).choose) 1
    rw [(hmem t.1 t.2).choose_spec.2]
  rw [hsum]
  exact hHcol S.card (S.card_le_univ.trans (by simp)) F hFH hFc

end ErdosRado

/-! ### Section 3: Discrete l1 norm, symplectic 1-form, and Hamming-square holonomy bound -/

section Symplectic

private def l1Norm {I : Type u} (w : I →₀ ℤ) : ℕ :=
  w.sum fun _ z => z.natAbs

private lemma l1Norm_zero {I : Type u} : l1Norm (0 : I →₀ ℤ) = 0 := Finsupp.sum_zero_index

private lemma l1Norm_neg {I : Type u} (w : I →₀ ℤ) : l1Norm (-w) = l1Norm w := by
  unfold l1Norm
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  exact Finsupp.sum_congr fun _ _ => Int.natAbs_neg _

private lemma l1Norm_add_le {I : Type u} (w₁ w₂ : I →₀ ℤ) :
    l1Norm (w₁ + w₂) ≤ l1Norm w₁ + l1Norm w₂ := by
  classical
  unfold l1Norm
  have hsub₁ : (w₁ + w₂).support ⊆ w₁.support ∪ w₂.support := Finsupp.support_add
  calc ∑ i ∈ (w₁ + w₂).support, (w₁ i + w₂ i).natAbs
      ≤ ∑ i ∈ w₁.support ∪ w₂.support, (w₁ i + w₂ i).natAbs :=
        Finset.sum_le_sum_of_subset hsub₁
    _ ≤ ∑ i ∈ w₁.support ∪ w₂.support, ((w₁ i).natAbs + (w₂ i).natAbs) :=
        Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
    _ = (∑ i ∈ w₁.support ∪ w₂.support, (w₁ i).natAbs) +
          ∑ i ∈ w₁.support ∪ w₂.support, (w₂ i).natAbs := Finset.sum_add_distrib
    _ = w₁.sum (fun _ z => z.natAbs) + w₂.sum (fun _ z => z.natAbs) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left
            fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]).symm
        · exact (Finset.sum_subset Finset.subset_union_right
            fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]).symm

private lemma l1Norm_sub_comm {I : Type u} (v₁ v₂ : I →₀ ℤ) :
    l1Norm (v₁ - v₂) = l1Norm (v₂ - v₁) := by
  rw [← neg_sub, l1Norm_neg]

private lemma l1Norm_sub_triangle {I : Type u} (v₁ v₂ v₃ : I →₀ ℤ) :
    l1Norm (v₃ - v₁) ≤ l1Norm (v₂ - v₁) + l1Norm (v₃ - v₂) := by
  have heq : v₃ - v₁ = (v₂ - v₁) + (v₃ - v₂) := by abel
  rw [heq]
  exact l1Norm_add_le _ _

private lemma l1Norm_single {I : Type u} (i : I) (z : ℤ) :
    l1Norm (Finsupp.single i z) = z.natAbs :=
  Finsupp.sum_single_index rfl

private def ltBilin {I : Type u} [LinearOrder I] (x y : I →₀ ℤ) : ℤ :=
  x.sum fun i a => y.sum fun j b => if i < j then a * b else 0

private lemma ltBilin_zero_right {I : Type u} [LinearOrder I] (x : I →₀ ℤ) :
    ltBilin x 0 = 0 := by
  simp [ltBilin]

private lemma ltBilin_add_left {I : Type u} [LinearOrder I] (x₁ x₂ y : I →₀ ℤ) :
    ltBilin (x₁ + x₂) y = ltBilin x₁ y + ltBilin x₂ y := by
  classical
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun i a₁ a₂ => ?_)
  unfold Finsupp.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  split_ifs
  · ring
  · simp

private lemma ltBilin_add_right {I : Type u} [LinearOrder I] (x y₁ y₂ : I →₀ ℤ) :
    ltBilin x (y₁ + y₂) = ltBilin x y₁ + ltBilin x y₂ := by
  classical
  unfold ltBilin Finsupp.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (y₁ + y₂).sum (fun j b => if i < j then x i * b else 0) =
    y₁.sum (fun j b => if i < j then x i * b else 0) +
      y₂.sum (fun j b => if i < j then x i * b else 0)
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun j b₁ b₂ => ?_)
  split_ifs
  · ring
  · simp

private lemma ltBilin_neg_right {I : Type u} [LinearOrder I] (x y : I →₀ ℤ) :
    ltBilin x (-y) = -ltBilin x y := by
  have h : ltBilin x y + ltBilin x (-y) = 0 := by
    rw [← ltBilin_add_right, add_neg_cancel, ltBilin_zero_right]
  linarith

private lemma ltBilin_single {I : Type u} [LinearOrder I] (i j : I) (a b : ℤ) :
    ltBilin (Finsupp.single i a) (Finsupp.single j b) = if i < j then a * b else 0 := by
  unfold ltBilin
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma ltBilin_sum_single_right {I : Type u} [LinearOrder I] {κ : Type*} (S : Finset κ)
    (g : κ → I) (j : I) :
    ltBilin (∑ t ∈ S, Finsupp.single (g t) (1 : ℤ)) (Finsupp.single j (1 : ℤ)) =
      ((S.filter fun t => g t < j).card : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ltBilin]
  | insert t₀ S ht₀ ih =>
    rw [Finset.sum_insert ht₀, ltBilin_add_left, ih, ltBilin_single, Finset.filter_insert]
    split_ifs <;> simp [ht₀, add_comm]

private lemma finset_natAbs_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_ltBilin_le {I : Type u} [LinearOrder I] (x y : I →₀ ℤ) :
    (ltBilin x y).natAbs ≤ l1Norm x * l1Norm y := by
  unfold ltBilin l1Norm Finsupp.sum
  calc (∑ i ∈ x.support, ∑ j ∈ y.support, if i < j then x i * y j else 0).natAbs
      ≤ ∑ i ∈ x.support, (∑ j ∈ y.support, if i < j then x i * y j else 0).natAbs :=
        finset_natAbs_sum_le _ _
    _ ≤ ∑ i ∈ x.support, ∑ j ∈ y.support, (if i < j then x i * y j else 0 : ℤ).natAbs :=
        Finset.sum_le_sum fun _ _ => finset_natAbs_sum_le _ _
    _ ≤ ∑ i ∈ x.support, ∑ j ∈ y.support, (x i).natAbs * (y j).natAbs :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs
          · rw [Int.natAbs_mul]
          · simp
    _ = (∑ i ∈ x.support, (x i).natAbs) * ∑ j ∈ y.support, (y j).natAbs := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- Discrete symplectic 1-form `sympForm u v = ∑_{i < j} u_i (v_j - u_j)`. -/
private noncomputable def sympForm {I : Type u} [LinearOrder I] (u v : I →₀ ℤ) : ℤ :=
  ltBilin u (v - u)

private lemma sympForm_self {I : Type u} [LinearOrder I] (u : I →₀ ℤ) : sympForm u u = 0 := by
  simp [sympForm, ltBilin_zero_right]

private lemma sympForm_cocycle_le {I : Type u} [LinearOrder I] (v₁ v₂ v₃ : I →₀ ℤ) :
    (sympForm v₁ v₂ + sympForm v₂ v₃ - sympForm v₁ v₃).natAbs ≤
      l1Norm (v₂ - v₁) * l1Norm (v₃ - v₂) := by
  have heq : sympForm v₁ v₂ + sympForm v₂ v₃ - sympForm v₁ v₃ = ltBilin (v₂ - v₁) (v₃ - v₂) := by
    unfold sympForm
    have hv₂ : v₂ = v₁ + (v₂ - v₁) := by abel
    have h₁₃ : v₃ - v₁ = (v₂ - v₁) + (v₃ - v₂) := by abel
    conv_lhs =>
      rw [h₁₃, ltBilin_add_right]
      arg 1; arg 2; arg 1; rw [hv₂]
    rw [ltBilin_add_left]
    ring
  rw [heq]
  exact natAbs_ltBilin_le _ _

/-- Quasi-trivialization of `sympForm` on `IdxType Y →₀ ℤ` is impossible for every type `Y`. -/
private lemma not_quasi_trivial_sympForm (Y : Type u) (y : (IdxType Y →₀ ℤ) → Y)
    (R : Y → Y → Prop) (f : (IdxType Y →₀ ℤ) → ℤ) (μ : Y → Y → ℤ) (M M' : ℕ)
    (hR : ∀ v₁ v₂ : IdxType Y →₀ ℤ, l1Norm (v₂ - v₁) ≤ 1 → R (y v₁) (y v₂))
    (hstep : ∀ v₁ v₂ : IdxType Y →₀ ℤ, l1Norm (v₂ - v₁) ≤ 1 →
      (sympForm v₁ v₂ - (f v₂ - f v₁) - μ (y v₁) (y v₂)).natAbs ≤ M)
    (hanti : ∀ t₁ t₂ : Y, R t₁ t₂ → R t₂ t₁ → (μ t₁ t₂ + μ t₂ t₁).natAbs ≤ M') :
    False := by
  classical
  let N : ℕ := 4 * M + 2 * M' + 1
  obtain ⟨γ, yk, hyk⟩ := exists_card_monochromatic_emb Y (2 * N) y
  let setA : ℕ → Finset (Fin (2 * N)) := fun r => Finset.univ.filter fun t => t.1 < r
  let setB : ℕ → Finset (Fin (2 * N)) := fun r =>
    Finset.univ.filter fun t => N ≤ t.1 ∧ t.1 < N + r
  let vecOf : Finset (Fin (2 * N)) → (IdxType Y →₀ ℤ) := fun S =>
    ∑ t ∈ S, Finsupp.single (γ t) (1 : ℤ)
  let vecA : ℕ → (IdxType Y →₀ ℤ) := fun r => vecOf (setA r)
  let vecB : ℕ → (IdxType Y →₀ ℤ) := fun r => vecOf (setB r)
  have hcardA : ∀ r ≤ N, (setA r).card = r := fun r hr => by
    have heq : setA r = (Finset.range r).attach.map
        ⟨fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩,
          fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
      ext t
      simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun ht => ⟨t.1, ht, rfl⟩, fun ⟨k, hk, hkt⟩ => hkt ▸ hk⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcardB : ∀ r ≤ N, (setB r).card = r := fun r hr => by
    let embB : {k : ℕ // k ∈ Finset.range r} ↪ Fin (2 * N) :=
      { toFun := fun k => ⟨N + k.1, by have := Finset.mem_range.mp k.2; omega⟩
        inj' := fun k₁ k₂ h => Subtype.ext (by
          have h' : N + k₁.1 = N + k₂.1 := congrArg Fin.val h; omega) }
    have heq : setB r = (Finset.range r).attach.map embB := by
      ext t
      simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun ht => ⟨t.1 - N, by omega, Fin.ext (by
          have he : (embB ⟨t.1 - N, Finset.mem_range.mpr (by omega)⟩).1 = N + (t.1 - N) := rfl
          exact he.trans (Nat.add_sub_of_le ht.1))⟩,
        fun ⟨k, hk, hkt⟩ => by
          have he : (embB ⟨k, Finset.mem_range.mpr hk⟩).1 = N + k := rfl
          have ht : t.1 = N + k := (congrArg Fin.val hkt).symm.trans he
          omega⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hdisj : ∀ r₁ ≤ N, ∀ r₂, Disjoint (setA r₁) (setB r₂) := fun r₁ hr₁ r₂ =>
    Finset.disjoint_left.mpr fun t ht₁ ht₂ => by
      have h₁ := (Finset.mem_filter.mp ht₁).2
      have h₂ := (Finset.mem_filter.mp ht₂).2
      omega
  have hinsA : ∀ (r : ℕ) (hr : r < N),
      setA (r + 1) = insert ⟨r, by omega⟩ (setA r) ∧ (⟨r, by omega⟩ : Fin (2 * N)) ∉ setA r := by
    intro r hr
    refine ⟨?_, by simp [setA]⟩
    ext t
    simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hinsB : ∀ (r : ℕ) (hr : r < N),
      setB (r + 1) = insert ⟨N + r, by omega⟩ (setB r) ∧
        (⟨N + r, by omega⟩ : Fin (2 * N)) ∉ setB r := by
    intro r hr
    refine ⟨?_, by simp [setB]⟩
    ext t
    simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hstepA : ∀ (r : ℕ) (hr : r < N),
      vecA (r + 1) - vecA r = Finsupp.single (γ ⟨r, by omega⟩) (1 : ℤ) := fun r hr => by
    obtain ⟨heq, hnot⟩ := hinsA r hr
    dsimp only [vecA, vecOf]
    rw [heq, Finset.sum_insert hnot, add_sub_cancel_right]
  have hstepB : ∀ (r : ℕ) (hr : r < N),
      vecB (r + 1) - vecB r = Finsupp.single (γ ⟨N + r, by omega⟩) (1 : ℤ) := fun r hr => by
    obtain ⟨heq, hnot⟩ := hinsB r hr
    dsimp only [vecB, vecOf]
    rw [heq, Finset.sum_insert hnot, add_sub_cancel_right]
  have hyA : ∀ r ≤ N, y (vecA r) = yk r := fun r hr => by rw [hyk, hcardA r hr]
  have hyB : ∀ r ≤ N, y (vecB r) = yk r := fun r hr => by rw [hyk, hcardB r hr]
  have hyAB : ∀ r₁ ≤ N, ∀ r₂ ≤ N, y (vecA r₁ + vecB r₂) = yk (r₁ + r₂) :=
    fun r₁ hr₁ r₂ hr₂ => by
      have hu : vecA r₁ + vecB r₂ = vecOf (setA r₁ ∪ setB r₂) :=
        (Finset.sum_union (hdisj r₁ hr₁ r₂)).symm
      rw [hu, hyk, Finset.card_union_of_disjoint (hdisj r₁ hr₁ r₂), hcardA r₁ hr₁, hcardB r₂ hr₂]
  have hl1A : ∀ r < N, l1Norm (vecA (r + 1) - vecA r) ≤ 1 := fun r hr => by
    rw [hstepA r hr, l1Norm_single]; exact le_rfl
  have hl1B : ∀ r < N, l1Norm (vecB (r + 1) - vecB r) ≤ 1 := fun r hr => by
    rw [hstepB r hr, l1Norm_single]; exact le_rfl
  -- Evaluate sympForm on each of the four sides
  have hc1 : ∀ r < N, sympForm (vecA r) (vecA (r + 1)) = (r : ℤ) := fun r hr => by
    unfold sympForm
    rw [hstepA r hr, ltBilin_sum_single_right]
    have hf : (setA r).filter (fun t => γ t < γ ⟨r, by omega⟩) = setA r :=
      Finset.filter_true_of_mem fun t ht => γ.strictMono (Finset.mem_filter.mp ht).2
    rw [hf, hcardA r hr.le]
  have hc2 : ∀ r < N, sympForm (vecA N + vecB r) (vecA N + vecB (r + 1)) = (N + r : ℤ) :=
    fun r hr => by
      unfold sympForm
      have hsub : (vecA N + vecB (r + 1)) - (vecA N + vecB r) = vecB (r + 1) - vecB r := by abel
      have hu : vecA N + vecB r = vecOf (setA N ∪ setB r) :=
        (Finset.sum_union (hdisj N le_rfl r)).symm
      rw [hsub, hstepB r hr, hu, ltBilin_sum_single_right]
      have hf : (setA N ∪ setB r).filter (fun t => γ t < γ ⟨N + r, by omega⟩) = setA N ∪ setB r :=
        Finset.filter_true_of_mem fun t ht => by
          apply γ.strictMono
          change t.1 < N + r
          rcases Finset.mem_union.mp ht with h₁ | h₂
          · have := (Finset.mem_filter.mp h₁).2; omega
          · exact (Finset.mem_filter.mp h₂).2.2
      rw [hf, Finset.card_union_of_disjoint (hdisj N le_rfl r), hcardA N le_rfl,
        hcardB r hr.le, Nat.cast_add]
  have hc3 : ∀ r < N, sympForm (vecA (r + 1) + vecB N) (vecA r + vecB N) = -(r : ℤ) :=
    fun r hr => by
      unfold sympForm
      have hsub : (vecA r + vecB N) - (vecA (r + 1) + vecB N) = -(vecA (r + 1) - vecA r) := by
        abel
      have hu : vecA (r + 1) + vecB N = vecOf (setA (r + 1) ∪ setB N) :=
        (Finset.sum_union (hdisj (r + 1) hr N)).symm
      rw [hsub, hstepA r hr, ltBilin_neg_right, hu, ltBilin_sum_single_right]
      have hf : (setA (r + 1) ∪ setB N).filter (fun t => γ t < γ ⟨r, by omega⟩) = setA r := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_union, setA, setB, Finset.mem_univ, true_and,
          OrderEmbedding.lt_iff_lt, Fin.lt_def]
        omega
      rw [hf, hcardA r hr.le]
  have hc4 : ∀ r < N, sympForm (vecB (r + 1)) (vecB r) = -(r : ℤ) := fun r hr => by
    unfold sympForm
    have hsub : vecB r - vecB (r + 1) = -(vecB (r + 1) - vecB r) := by abel
    rw [hsub, hstepB r hr, ltBilin_neg_right, ltBilin_sum_single_right]
    have hf : (setB (r + 1)).filter (fun t => γ t < γ ⟨N + r, by omega⟩) = setB r := by
      ext t
      simp only [Finset.mem_filter, setB, Finset.mem_univ, true_and,
        OrderEmbedding.lt_iff_lt, Fin.lt_def]
      omega
    rw [hf, hcardB r hr.le]
  let err : (IdxType Y →₀ ℤ) → (IdxType Y →₀ ℤ) → ℤ := fun v₁ v₂ =>
    sympForm v₁ v₂ - (f v₂ - f v₁) - μ (y v₁) (y v₂)
  have hbound : ∀ r ∈ Finset.range N,
      (err (vecA r) (vecA (r + 1)) + err (vecA N + vecB r) (vecA N + vecB (r + 1)) +
        err (vecA (r + 1) + vecB N) (vecA r + vecB N) + err (vecB (r + 1)) (vecB r) +
        (μ (yk r) (yk (r + 1)) + μ (yk (r + 1)) (yk r)) +
        (μ (yk (N + r)) (yk (N + r + 1)) + μ (yk (N + r + 1)) (yk (N + r)))).natAbs ≤
          4 * M + 2 * M' := by
    intro r hr'
    have hr : r < N := Finset.mem_range.mp hr'
    have h1 := hstep (vecA r) (vecA (r + 1)) (hl1A r hr)
    have hl2 : l1Norm ((vecA N + vecB (r + 1)) - (vecA N + vecB r)) ≤ 1 := by
      have hs : (vecA N + vecB (r + 1)) - (vecA N + vecB r) = vecB (r + 1) - vecB r := by abel
      rw [hs]; exact hl1B r hr
    have h2 := hstep (vecA N + vecB r) (vecA N + vecB (r + 1)) hl2
    have hl3 : l1Norm ((vecA r + vecB N) - (vecA (r + 1) + vecB N)) ≤ 1 := by
      have hs : (vecA r + vecB N) - (vecA (r + 1) + vecB N) = vecA r - vecA (r + 1) := by abel
      rw [hs, l1Norm_sub_comm]; exact hl1A r hr
    have h3 := hstep (vecA (r + 1) + vecB N) (vecA r + vecB N) hl3
    have hl4 : l1Norm (vecB r - vecB (r + 1)) ≤ 1 := by
      rw [l1Norm_sub_comm]; exact hl1B r hr
    have h4 := hstep (vecB (r + 1)) (vecB r) hl4
    have hμ1 : (μ (yk r) (yk (r + 1)) + μ (yk (r + 1)) (yk r)).natAbs ≤ M' := by
      apply hanti
      · rw [← hyA r hr.le, ← hyA (r + 1) hr]; exact hR _ _ (hl1A r hr)
      · rw [← hyA (r + 1) hr, ← hyA r hr.le]
        exact hR _ _ (by rw [l1Norm_sub_comm]; exact hl1A r hr)
    have hμ2 : (μ (yk (N + r)) (yk (N + (r + 1))) +
        μ (yk (N + (r + 1))) (yk (N + r))).natAbs ≤ M' := by
      apply hanti
      · rw [← hyAB N le_rfl r hr.le, ← hyAB N le_rfl (r + 1) hr]; exact hR _ _ hl2
      · rw [← hyAB N le_rfl (r + 1) hr, ← hyAB N le_rfl r hr.le]
        exact hR _ _ (by rw [l1Norm_sub_comm]; exact hl2)
    rw [← Nat.add_assoc N r 1] at hμ2
    have htri := fun a b : ℤ => Int.natAbs_add_le a b
    linarith [htri (err (vecA r) (vecA (r + 1)) + err (vecA N + vecB r) (vecA N + vecB (r + 1)) +
        err (vecA (r + 1) + vecB N) (vecA r + vecB N) + err (vecB (r + 1)) (vecB r) +
        (μ (yk r) (yk (r + 1)) + μ (yk (r + 1)) (yk r)))
        (μ (yk (N + r)) (yk (N + r + 1)) + μ (yk (N + r + 1)) (yk (N + r))),
      htri (err (vecA r) (vecA (r + 1)) + err (vecA N + vecB r) (vecA N + vecB (r + 1)) +
        err (vecA (r + 1) + vecB N) (vecA r + vecB N) + err (vecB (r + 1)) (vecB r))
        (μ (yk r) (yk (r + 1)) + μ (yk (r + 1)) (yk r)),
      htri (err (vecA r) (vecA (r + 1)) + err (vecA N + vecB r) (vecA N + vecB (r + 1)) +
        err (vecA (r + 1) + vecB N) (vecA r + vecB N)) (err (vecB (r + 1)) (vecB r)),
      htri (err (vecA r) (vecA (r + 1)) + err (vecA N + vecB r) (vecA N + vecB (r + 1)))
        (err (vecA (r + 1) + vecB N) (vecA r + vecB N)),
      htri (err (vecA r) (vecA (r + 1))) (err (vecA N + vecB r) (vecA N + vecB (r + 1)))]
  have htel : ∀ g : ℕ → ℤ, ∑ r ∈ Finset.range N, (g (r + 1) - g r) = g N - g 0 :=
    fun g => Finset.sum_range_sub g N
  have hterm : ∀ r ∈ Finset.range N,
      err (vecA r) (vecA (r + 1)) + err (vecA N + vecB r) (vecA N + vecB (r + 1)) +
        err (vecA (r + 1) + vecB N) (vecA r + vecB N) + err (vecB (r + 1)) (vecB r) +
        (μ (yk r) (yk (r + 1)) + μ (yk (r + 1)) (yk r)) +
        (μ (yk (N + r)) (yk (N + r + 1)) + μ (yk (N + r + 1)) (yk (N + r))) =
      (N : ℤ) - ((f (vecA (r + 1)) - f (vecA r)) +
        (f (vecA N + vecB (r + 1)) - f (vecA N + vecB r)) +
        (f (vecA r + vecB N) - f (vecA (r + 1) + vecB N)) +
        (f (vecB r) - f (vecB (r + 1)))) := by
    intro r hr'
    have hr : r < N := Finset.mem_range.mp hr'
    dsimp only [err]
    rw [hc1 r hr, hc2 r hr, hc3 r hr, hc4 r hr, hyA r hr.le, hyA (r + 1) hr,
      hyAB N le_rfl r hr.le, hyAB N le_rfl (r + 1) hr,
      hyAB (r + 1) hr N le_rfl, hyAB r hr.le N le_rfl,
      hyB (r + 1) hr, hyB r hr.le, Nat.add_comm (r + 1) N, Nat.add_comm r N, ← Nat.add_assoc N r 1]
    ring
  have hA0 : vecA 0 = 0 := by
    have : setA 0 = ∅ := by ext t; simp [setA]
    simp [vecA, vecOf, this]
  have hB0 : vecB 0 = 0 := by
    have : setB 0 = ∅ := by ext t; simp [setB]
    simp [vecB, vecOf, this]
  have hsum : ∑ r ∈ Finset.range N,
      (err (vecA r) (vecA (r + 1)) + err (vecA N + vecB r) (vecA N + vecB (r + 1)) +
        err (vecA (r + 1) + vecB N) (vecA r + vecB N) + err (vecB (r + 1)) (vecB r) +
        (μ (yk r) (yk (r + 1)) + μ (yk (r + 1)) (yk r)) +
        (μ (yk (N + r)) (yk (N + r + 1)) + μ (yk (N + r + 1)) (yk (N + r)))) =
      (N : ℤ) * (N : ℤ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [htel (fun r => f (vecA r)), htel (fun r => f (vecA N + vecB r)),
      Finset.sum_range_sub' (fun r => f (vecA r + vecB N)) N,
      Finset.sum_range_sub' (fun r => f (vecB r)) N,
      hA0, hB0, add_zero, zero_add]
    ring
  have hN2 : N * N ≤ N * (4 * M + 2 * M') := by
    have habs : ((N : ℤ) * (N : ℤ)).natAbs = N * N := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [← habs, ← hsum]
    refine (finset_natAbs_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.range N, _
        ≤ ∑ _ ∈ Finset.range N, (4 * M + 2 * M') := Finset.sum_le_sum hbound
      _ = N * (4 * M + 2 * M') := by simp
  have hlt : N * (4 * M + 2 * M') < N * N :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact absurd hN2 (not_le_of_gt hlt)

end Symplectic

/-! ### Section 4: Realizability combinators, the groupoid `BG`, and canonical symplectic descent -/

section Realizability

variable {A : Type u} (P : PCA A)

/-- Uniform realizability of a postcondition `Q i r` from an input realizer `f i`. -/
private def Tracks {ι : Type u} (f : ι → A) (Q : ι → A → Prop) : Prop :=
  ∃ e : A, ∀ i : ι, ∃ r : A, P.app e (f i) = some r ∧ Q i r

private lemma tracks_id {ι : Type u} (f : ι → A) : Tracks P f (fun i r => r = f i) :=
  ⟨P.idC.1, fun i => ⟨f i, P.idC.2 (f i), rfl⟩⟩

private lemma tracks_const {ι : Type u} (f : ι → A) (c : A) : Tracks P f (fun _ r => r = c) :=
  ⟨(P.k1 c).1, fun i => ⟨c, (P.k1 c).2.2 (f i), rfl⟩⟩

private lemma tracks_mono {ι : Type u} {f : ι → A} {Q₁ Q₂ : ι → A → Prop}
    (h : Tracks P f Q₁) (himp : ∀ i r, Q₁ i r → Q₂ i r) : Tracks P f Q₂ :=
  let ⟨e, he⟩ := h
  ⟨e, fun i => let ⟨r, hr₁, hr₂⟩ := he i; ⟨r, hr₁, himp i r hr₂⟩⟩

private lemma tracks_fst {ι : Type u} {f : ι → A} {Q : ι → A → Prop} {g₁ g₂ : ι → A}
    (h : Tracks P f (fun i r => r = P.pair (g₁ i) (g₂ i))) (hQ : ∀ i, Q i (g₁ i)) :
    Tracks P f Q :=
  let ⟨e, he⟩ := h
  ⟨(P.compC P.fstC.1 e).1, fun i =>
    let ⟨_, hr₁, hr₂⟩ := he i
    ⟨g₁ i, (P.compC P.fstC.1 e).2 hr₁ (hr₂ ▸ P.fstC.2 (g₁ i) (g₂ i)), hQ i⟩⟩

private lemma tracks_snd {ι : Type u} {f : ι → A} {Q : ι → A → Prop} {g₁ g₂ : ι → A}
    (h : Tracks P f (fun i r => r = P.pair (g₁ i) (g₂ i))) (hQ : ∀ i, Q i (g₂ i)) :
    Tracks P f Q :=
  let ⟨e, he⟩ := h
  ⟨(P.compC P.sndC.1 e).1, fun i =>
    let ⟨_, hr₁, hr₂⟩ := he i
    ⟨g₂ i, (P.compC P.sndC.1 e).2 hr₁ (hr₂ ▸ P.sndC.2 (g₁ i) (g₂ i)), hQ i⟩⟩

private lemma tracks_pair {ι : Type u} {f : ι → A} {Q₁ Q₂ : ι → A → Prop}
    (h₁ : Tracks P f Q₁) (h₂ : Tracks P f Q₂) :
    Tracks P f (fun i r => ∃ a b, Q₁ i a ∧ Q₂ i b ∧ r = P.pair a b) :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂
  ⟨(P.mkPairC e₁ e₂).1, fun i =>
    let ⟨a, ha₁, ha₂⟩ := he₁ i; let ⟨b, hb₁, hb₂⟩ := he₂ i
    ⟨P.pair a b, (P.mkPairC e₁ e₂).2 ha₁ hb₁, a, b, ha₂, hb₂, rfl⟩⟩

private lemma tracks_app₁ {ι : Type u} {f : ι → A} {Q₁ Q₂ : ι → A → Prop}
    (h₁ : Tracks P f Q₁)
    (he : ∃ e : A, ∀ i a, Q₁ i a → ∃ b, P.app e a = some b ∧ Q₂ i b) :
    Tracks P f Q₂ :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := he
  ⟨(P.compC e₂ e₁).1, fun i =>
    let ⟨a, ha₁, ha₂⟩ := he₁ i; let ⟨b, hb₁, hb₂⟩ := he₂ i a ha₂
    ⟨b, (P.compC e₂ e₁).2 ha₁ hb₁, hb₂⟩⟩

private lemma tracks_app₂ {ι : Type u} {f : ι → A} {Q₁ Q₂ Q₃ : ι → A → Prop}
    (h₁ : Tracks P f Q₁) (h₂ : Tracks P f Q₂)
    (he : ∃ e : A, ∀ i a b, Q₁ i a → Q₂ i b → ∃ c, P.App₂ e a b c ∧ Q₃ i c) :
    Tracks P f Q₃ :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; let ⟨e₃, he₃⟩ := he
  ⟨(P.app₂C e₃ e₁ e₂).1, fun i =>
    let ⟨a, ha₁, ha₂⟩ := he₁ i; let ⟨b, hb₁, hb₂⟩ := he₂ i
    let ⟨c, hc₁, hc₂⟩ := he₃ i a b ha₂ hb₂
    ⟨c, (P.app₂C e₃ e₁ e₂).2 ha₁ hb₁ hc₁, hc₂⟩⟩

private lemma tracks_curry {ι : Type u} {f₁ f₂ : ι → A} {Q : ι → A → Prop}
    (h : Tracks P (fun i => P.pair (f₁ i) (f₂ i)) Q) :
    ∃ e : A, ∀ i : ι, ∃ r : A, P.App₂ e (f₁ i) (f₂ i) r ∧ Q i r :=
  let ⟨e, he⟩ := h
  ⟨(P.curryC e).1, fun i => let ⟨r, hr₁, hr₂⟩ := he i; ⟨r, (P.curryC e).2 hr₁, hr₂⟩⟩

private lemma tracks_of_le {X Y : RTObj P} {F G : FuncRel X Y} (h : F.Le G)
    {ι : Type u} {f : ι → A} {x : ι → X.carrier} {y : ι → Y.carrier}
    (hf : Tracks P f (fun i r => r ∈ F.rel (x i) (y i))) :
    Tracks P f (fun i r => r ∈ G.rel (x i) (y i)) :=
  tracks_app₁ P hf (let ⟨e, he⟩ := h; ⟨e, fun _ _ ha => he ha⟩)

private lemma tracks_sym {X : RTObj P} {ι : Type u} {f : ι → A} {x y : ι → X.carrier}
    (hf : Tracks P f (fun i r => r ∈ X.eqv (x i) (y i))) :
    Tracks P f (fun i r => r ∈ X.eqv (y i) (x i)) :=
  tracks_app₁ P hf (let ⟨e, he⟩ := X.sym; ⟨e, fun _ _ ha => he ha⟩)

private lemma tracks_trans {X : RTObj P} {ι : Type u} {f : ι → A} {x y z : ι → X.carrier}
    (h₁ : Tracks P f (fun i r => r ∈ X.eqv (x i) (y i)))
    (h₂ : Tracks P f (fun i r => r ∈ X.eqv (y i) (z i))) :
    Tracks P f (fun i r => r ∈ X.eqv (x i) (z i)) :=
  tracks_app₂ P h₁ h₂ (let ⟨e, he⟩ := X.trans; ⟨e, fun _ _ _ ha hb => he ha hb⟩)

private lemma tracks_sl {X Y : RTObj P} (F : FuncRel X Y) {ι : Type u} {f : ι → A}
    {x : ι → X.carrier} {y : ι → Y.carrier}
    (h : Tracks P f (fun i r => r ∈ F.rel (x i) (y i))) :
    Tracks P f (fun i r => r ∈ X.eqv (x i) (x i)) :=
  tracks_app₁ P h (let ⟨e, he⟩ := F.strict_left; ⟨e, fun _ _ ha => he ha⟩)

private lemma tracks_sr {X Y : RTObj P} (F : FuncRel X Y) {ι : Type u} {f : ι → A}
    {x : ι → X.carrier} {y : ι → Y.carrier}
    (h : Tracks P f (fun i r => r ∈ F.rel (x i) (y i))) :
    Tracks P f (fun i r => r ∈ Y.eqv (y i) (y i)) :=
  tracks_app₁ P h (let ⟨e, he⟩ := F.strict_right; ⟨e, fun _ _ ha => he ha⟩)

private lemma tracks_el {X Y : RTObj P} (F : FuncRel X Y) {ι : Type u} {f : ι → A}
    {x' x : ι → X.carrier} {y : ι → Y.carrier}
    (h₁ : Tracks P f (fun i r => r ∈ X.eqv (x' i) (x i)))
    (h₂ : Tracks P f (fun i r => r ∈ F.rel (x i) (y i))) :
    Tracks P f (fun i r => r ∈ F.rel (x' i) (y i)) :=
  tracks_app₂ P h₁ h₂ (let ⟨e, he⟩ := F.ext_left; ⟨e, fun _ _ _ ha hb => he ha hb⟩)

private lemma tracks_er {X Y : RTObj P} (F : FuncRel X Y) {ι : Type u} {f : ι → A}
    {x : ι → X.carrier} {y y' : ι → Y.carrier}
    (h₁ : Tracks P f (fun i r => r ∈ F.rel (x i) (y i)))
    (h₂ : Tracks P f (fun i r => r ∈ Y.eqv (y i) (y' i))) :
    Tracks P f (fun i r => r ∈ F.rel (x i) (y' i)) :=
  tracks_app₂ P h₁ h₂ (let ⟨e, he⟩ := F.ext_right; ⟨e, fun _ _ _ ha hb => he ha hb⟩)

private lemma tracks_sv {X Y : RTObj P} (F : FuncRel X Y) {ι : Type u} {f : ι → A}
    {x : ι → X.carrier} {y y' : ι → Y.carrier}
    (h₁ : Tracks P f (fun i r => r ∈ F.rel (x i) (y i)))
    (h₂ : Tracks P f (fun i r => r ∈ F.rel (x i) (y' i))) :
    Tracks P f (fun i r => r ∈ Y.eqv (y i) (y' i)) :=
  tracks_app₂ P h₁ h₂ (let ⟨e, he⟩ := F.single_val; ⟨e, fun _ _ _ ha hb => he ha hb⟩)

private lemma tracks_tot {X Y : RTObj P} (F : FuncRel X Y) {ι : Type u} {f : ι → A}
    {x : ι → X.carrier} (h : Tracks P f (fun i r => r ∈ X.eqv (x i) (x i))) :
    Tracks P f (fun i r => ∃ y : Y.carrier, r ∈ F.rel (x i) y) :=
  let ⟨e₁, he₁⟩ := h; let ⟨e₂, he₂⟩ := F.total
  ⟨(P.compC e₂ e₁).1, fun i =>
    let ⟨_, ha₁, ha₂⟩ := he₁ i; let ⟨y, b, hb₁, hb₂⟩ := he₂ ha₂
    ⟨b, (P.compC e₂ e₁).2 ha₁ hb₁, y, hb₂⟩⟩

private lemma tracks_exists {ι : Type u} {κ : ι → Type u} {f : ι → A}
    {Q : ∀ i, κ i → A → Prop} {R : ι → A → Prop}
    (h : Tracks P f (fun i r => ∃ k : κ i, Q i k r))
    (hk : Tracks P (fun p : Σ' (i : ι) (k : κ i) (r : A), Q i k r => p.2.2.1)
      (fun p s => R p.1 s)) :
    Tracks P f R :=
  let ⟨e₁, he₁⟩ := h; let ⟨e₂, he₂⟩ := hk
  ⟨(P.compC e₂ e₁).1, fun i =>
    let ⟨r, hr₁, k, hr₂⟩ := he₁ i
    let ⟨s, hs₁, hs₂⟩ := he₂ ⟨i, k, r, hr₂⟩
    ⟨s, (P.compC e₂ e₁).2 hr₁ hs₁, hs₂⟩⟩

private lemma le_of_tracks {X Y : RTObj P} {F G : FuncRel X Y}
    (h : Tracks P (fun p : Σ' (x : X.carrier) (y : Y.carrier) (a : A), a ∈ F.rel x y => p.2.2.1)
      (fun p r => r ∈ G.rel p.1 p.2.1)) : F.Le G :=
  let ⟨e, he⟩ := h
  ⟨e, fun {x y a} ha => he ⟨x, y, a, ha⟩⟩

/-- For functional relations, one-sided entailment `F.Le G` implies equality of morphisms. -/
private lemma rtMor_eq_of_le {X Y : RTObj P} {F G : FuncRel X Y} (h : F.Le G) :
    (Quotient.mk (FuncRel.setoid X Y) F : (⟨X⟩ : RealizabilityTopos P) ⟶ ⟨Y⟩) =
      Quotient.mk (FuncRel.setoid X Y) G := by
  refine Quotient.sound ⟨h, le_of_tracks P ?_⟩
  have hb := tracks_id P
    (fun p : Σ' (x : X.carrier) (y : Y.carrier) (b : A), b ∈ G.rel x y => p.2.2.1)
  have hgb := tracks_mono P hb fun p _ hr => hr ▸ p.2.2.2
  have htot := tracks_tot P F (tracks_sl P G hgb)
  have hpair := tracks_pair P htot hgb
  refine tracks_exists P (κ := fun _ => Y.carrier)
    (Q := fun p y' r => ∃ a b, a ∈ F.rel p.1 y' ∧ b ∈ G.rel p.1 p.2.1 ∧ r = P.pair a b)
    (tracks_mono P hpair fun _ _ ⟨a, b, ⟨y', ha⟩, hb', hr⟩ =>
      ⟨y', a, b, ha, hb', hr⟩) ?_
  let Dom := Σ' (p : Σ' (x : X.carrier) (y : Y.carrier) (b : A), b ∈ G.rel x y)
    (y' : Y.carrier) (r : A), ∃ a b, a ∈ F.rel p.1 y' ∧ b ∈ G.rel p.1 p.2.1 ∧ r = P.pair a b
  have ha : Tracks P (fun q : Dom => q.2.2.1) (fun q r => r ∈ F.rel q.1.1 q.2.1) :=
    tracks_fst P (g₁ := fun q : Dom => q.2.2.2.choose)
      (g₂ := fun q : Dom => q.2.2.2.choose_spec.choose)
      (tracks_mono P (tracks_id P _) fun q _ hr =>
        hr.trans q.2.2.2.choose_spec.choose_spec.2.2)
      (fun q => q.2.2.2.choose_spec.choose_spec.1)
  have hb' : Tracks P (fun q : Dom => q.2.2.1) (fun q r => r ∈ G.rel q.1.1 q.1.2.1) :=
    tracks_snd P (g₁ := fun q : Dom => q.2.2.2.choose)
      (g₂ := fun q : Dom => q.2.2.2.choose_spec.choose)
      (tracks_mono P (tracks_id P _) fun q _ hr =>
        hr.trans q.2.2.2.choose_spec.choose_spec.2.2)
      (fun q => q.2.2.2.choose_spec.choose_spec.2.1)
  exact tracks_er P F ha (tracks_sv P G (tracks_of_le P h ha) hb')

private noncomputable def rtMk {X Y : RTObj P} (F : FuncRel X Y) :
    (⟨X⟩ : RealizabilityTopos P) ⟶ ⟨Y⟩ :=
  Quotient.mk (FuncRel.setoid X Y) F

private lemma rtMk_comp {X Y Z : RTObj P} (F : FuncRel X Y) (G : FuncRel Y Z) :
    rtMk P F ≫ rtMk P G = rtMk P (F.comp G) := rfl

private lemma rtMk_le {X Y : RTObj P} {F G : FuncRel X Y} (h : rtMk P F = rtMk P G) :
    F.Le G :=
  (Quotient.exact h).1

/-- Functional relation induced by a tracked map between objects with `num P 0 ∈ eqv x x`. -/
private noncomputable def ofTracked {X Y : RTObj P} (hX : ∀ x, num P 0 ∈ X.eqv x x)
    (hY : ∀ y, num P 0 ∈ Y.eqv y y) (φ : X.carrier → Y.carrier)
    (hφ : ∃ e : A, ∀ {x₁ x₂ : X.carrier} {a : A}, a ∈ X.eqv x₁ x₂ →
      ∃ b : A, P.app e a = some b ∧ b ∈ Y.eqv (φ x₁) (φ x₂)) : FuncRel X Y where
  rel x y := Y.eqv (φ x) y
  strict_left := ⟨(P.k1 (num P 0)).1, fun {x _ a} _ => ⟨num P 0, (P.k1 _).2.2 a, hX x⟩⟩
  strict_right :=
    let ⟨e, he⟩ := (FuncRel.id Y).strict_right; ⟨e, fun ha => he ha⟩
  ext_left := by
    let Idx := Σ' (x' x : X.carrier) (y : Y.carrier) (a b : A),
      a ∈ X.eqv x' x ∧ b ∈ Y.eqv (φ x) y
    have htr : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r ∈ Y.eqv (φ i.1) i.2.2.1) := by
      have ha : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
          (fun i r => r ∈ X.eqv i.1 i.2.1) :=
        tracks_fst P (tracks_id P _) fun i => i.2.2.2.2.2.1
      have hb : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
          (fun i r => r ∈ Y.eqv (φ i.2.1) i.2.2.1) :=
        tracks_snd P (tracks_id P _) fun i => i.2.2.2.2.2.2
      exact tracks_trans P
        (tracks_app₁ P ha (let ⟨e, he⟩ := hφ; ⟨e, fun _ _ h => he h⟩)) hb
    rcases tracks_curry P htr with ⟨e, he⟩
    exact ⟨e, fun {x' x y a b} ha hb => he ⟨x', x, y, a, b, ha, hb⟩⟩
  ext_right := let ⟨e, he⟩ := Y.trans; ⟨e, fun ha hb => he ha hb⟩
  single_val := let ⟨e, he⟩ := (FuncRel.id Y).single_val; ⟨e, fun ha hb => he ha hb⟩
  total := ⟨(P.k1 (num P 0)).1, fun {x a} _ => ⟨φ x, num P 0, (P.k1 _).2.2 a, hY (φ x)⟩⟩

private noncomputable def trackedMor {X Y : RTObj P} (hX : ∀ x, num P 0 ∈ X.eqv x x)
    (hY : ∀ y, num P 0 ∈ Y.eqv y y) (φ : X.carrier → Y.carrier)
    (hφ : ∃ e : A, ∀ {x₁ x₂ : X.carrier} {a : A}, a ∈ X.eqv x₁ x₂ →
      ∃ b : A, P.app e a = some b ∧ b ∈ Y.eqv (φ x₁) (φ x₂)) :
    (⟨X⟩ : RealizabilityTopos P) ⟶ ⟨Y⟩ :=
  rtMk P (ofTracked P hX hY φ hφ)

private lemma trackedMor_comp {X Y Z : RTObj P} (hX : ∀ x, num P 0 ∈ X.eqv x x)
    (hY : ∀ y, num P 0 ∈ Y.eqv y y) (hZ : ∀ z, num P 0 ∈ Z.eqv z z)
    (φ : X.carrier → Y.carrier) (ψ : Y.carrier → Z.carrier)
    (hφ : ∃ e : A, ∀ {x₁ x₂ a}, a ∈ X.eqv x₁ x₂ →
      ∃ b, P.app e a = some b ∧ b ∈ Y.eqv (φ x₁) (φ x₂))
    (hψ : ∃ e : A, ∀ {y₁ y₂ a}, a ∈ Y.eqv y₁ y₂ →
      ∃ b, P.app e a = some b ∧ b ∈ Z.eqv (ψ y₁) (ψ y₂)) :
    trackedMor P hX hY φ hφ ≫ trackedMor P hY hZ ψ hψ =
      trackedMor P hX hZ (ψ ∘ φ)
        (let ⟨e₁, he₁⟩ := hφ; let ⟨e₂, he₂⟩ := hψ
          ⟨(P.compC e₂ e₁).1, fun ha =>
            let ⟨_, hb₁, hb₂⟩ := he₁ ha; let ⟨c, hc₁, hc₂⟩ := he₂ hb₂
            ⟨c, (P.compC e₂ e₁).2 hb₁ hc₁, hc₂⟩⟩) := by
  symm
  refine rtMor_eq_of_le P ⟨(P.mkPairC (P.k1 (num P 0)).1 P.idC.1).1, fun {x z c} hc =>
    ⟨P.pair (num P 0) c, (P.mkPairC _ _).2 ((P.k1 _).2.2 c) (P.idC.2 c),
      φ x, num P 0, c, hY (φ x), hc, rfl⟩⟩

private lemma trackedMor_eq {X Y : RTObj P} (hX : ∀ x, num P 0 ∈ X.eqv x x)
    (hY : ∀ y, num P 0 ∈ Y.eqv y y) (φ₁ φ₂ : X.carrier → Y.carrier)
    (hφ₁ : ∃ e : A, ∀ {x₁ x₂ a}, a ∈ X.eqv x₁ x₂ →
      ∃ b, P.app e a = some b ∧ b ∈ Y.eqv (φ₁ x₁) (φ₁ x₂))
    (hφ₂ : ∃ e : A, ∀ {x₁ x₂ a}, a ∈ X.eqv x₁ x₂ →
      ∃ b, P.app e a = some b ∧ b ∈ Y.eqv (φ₂ x₁) (φ₂ x₂))
    {u : A} (hu : ∀ x : X.carrier, u ∈ Y.eqv (φ₂ x) (φ₁ x)) :
    trackedMor P hX hY φ₁ hφ₁ = trackedMor P hX hY φ₂ hφ₂ :=
  rtMor_eq_of_le P (le_of_tracks P
    (tracks_trans P (tracks_mono P (tracks_const P _ u) fun p _ hr => hr ▸ hu p.1)
      (tracks_mono P (tracks_id P _) fun p _ hr => hr ▸ p.2.2.2)))

private lemma trackedMor_id {X : RTObj P} (hX : ∀ x, num P 0 ∈ X.eqv x x) :
    trackedMor P hX hX id ⟨P.idC.1, fun ha => ⟨_, P.idC.2 _, ha⟩⟩ =
      𝟙 (⟨X⟩ : RealizabilityTopos P) :=
  rtMor_eq_of_le P ⟨P.idC.1, fun ha => ⟨_, P.idC.2 _, ha⟩⟩

/-- Discrete object on any type `α : Type u`, with `eqv x y = {num P 0 | x = y}`. -/
private noncomputable def discObj (α : Type u) : RTObj P where
  carrier := α
  eqv x y := {a : A | x = y ∧ a = num P 0}
  sym := ⟨P.idC.1, fun ⟨h₁, h₂⟩ => ⟨_, P.idC.2 _, h₁.symm, h₂⟩⟩
  trans := ⟨(P.k1 (P.k1 (num P 0)).1).1, fun {_ _ _ a b} ⟨h₁, _⟩ ⟨h₂, _⟩ =>
    ⟨num P 0, ⟨_, (P.k1 _).2.2 a, (P.k1 _).2.2 b⟩, h₁.trans h₂, rfl⟩⟩

private lemma discObj_refl {α : Type u} (x : α) : num P 0 ∈ (discObj P α).eqv x x := ⟨rfl, rfl⟩

private noncomputable def discMapRel {α : Type u} {Y : RTObj P} (hY : ∀ y, num P 0 ∈ Y.eqv y y)
    (φ : α → Y.carrier) : FuncRel (discObj P α) Y :=
  ofTracked P (discObj_refl P) hY φ
    ⟨P.idC.1, fun {x₁ _ _} ⟨h₁, h₂⟩ => ⟨num P 0, h₂ ▸ P.idC.2 _, h₁ ▸ hY (φ x₁)⟩⟩

private noncomputable def discMap {α : Type u} {Y : RTObj P} (hY : ∀ y, num P 0 ∈ Y.eqv y y)
    (φ : α → Y.carrier) : (⟨discObj P α⟩ : RealizabilityTopos P) ⟶ ⟨Y⟩ :=
  rtMk P (discMapRel P hY φ)

/-- The terminal object `1` in `RealizabilityTopos P`. -/
private noncomputable def unitObj : RTObj P := discObj P (ULift.{u} PUnit)

private noncomputable def toUnitRel (X : RTObj P) : FuncRel X (unitObj P) where
  rel x _ := {a : A | a ∈ X.eqv x x}
  strict_left := ⟨P.idC.1, fun ha => ⟨_, P.idC.2 _, ha⟩⟩
  strict_right := ⟨(P.k1 (num P 0)).1, fun _ => ⟨num P 0, (P.k1 _).2.2 _, rfl, rfl⟩⟩
  ext_left :=
    let ⟨es, hs⟩ := X.sym; let ⟨et, ht⟩ := X.trans
    let h := (P.app₂C et P.fstC.1 (P.compC es P.fstC.1).1).1
    ⟨(P.curryC h).1, fun {_ _ _ a b} ha _ =>
      let ⟨_, ha₁, ha₂⟩ := hs ha; let ⟨c, hc₁, hc₂⟩ := ht ha ha₂
      ⟨c, (P.curryC h).2 ((P.app₂C et _ _).2 (P.fstC.2 a b)
        ((P.compC es P.fstC.1).2 (P.fstC.2 a b) ha₁) hc₁), hc₂⟩⟩
  ext_right :=
    let h := P.fstC.1
    ⟨(P.curryC h).1, fun {_ _ _ a b} ha _ => ⟨a, (P.curryC h).2 (P.fstC.2 a b), ha⟩⟩
  single_val :=
    let h := (P.k1 (num P 0)).1
    ⟨(P.curryC h).1, fun {_ _ _ a b} _ _ =>
      ⟨num P 0, (P.curryC h).2 ((P.k1 _).2.2 (P.pair a b)), Subsingleton.elim _ _, rfl⟩⟩
  total := ⟨P.idC.1, fun ha => ⟨⟨PUnit.unit⟩, _, P.idC.2 _, ha⟩⟩

private noncomputable def toUnit (X : RealizabilityTopos P) : X ⟶ ⟨unitObj P⟩ :=
  Quotient.mk (FuncRel.setoid X.obj (unitObj P)) (toUnitRel P X.obj)

private lemma toUnit_unique {X : RealizabilityTopos P} (f g : X ⟶ ⟨unitObj P⟩) : f = g := by
  rcases X with ⟨X₀⟩
  have h : ∀ k : (⟨X₀⟩ : RealizabilityTopos P) ⟶ ⟨unitObj P⟩, k = toUnit P ⟨X₀⟩ :=
    Quotient.ind fun F => rtMor_eq_of_le P F.strict_left
  exact (h f).trans (h g).symm

/-- The non-`¬¬`-separated coarse-metric integer object `G = (ℤ, {num d | |m - n| ≤ d})`. -/
private noncomputable def grpObj : RTObj P where
  carrier := ULift.{u} ℤ
  eqv m n := {a : A | ∃ d : ℕ, (m.down - n.down).natAbs ≤ d ∧ a = num P d}
  sym := ⟨P.idC.1, fun {m n _} ⟨d, hd, ha⟩ =>
    ⟨num P d, ha ▸ P.idC.2 _, d, by
      have : (n.down - m.down).natAbs = (m.down - n.down).natAbs := by
        rw [← neg_sub, Int.natAbs_neg]
      omega, rfl⟩⟩
  trans := ⟨addC P, fun {m n q _ _} ⟨d₁, hd₁, ha₁⟩ ⟨d₂, hd₂, ha₂⟩ =>
    ⟨num P (d₁ + d₂), ha₁ ▸ ha₂ ▸ addC_num P d₁ d₂, d₁ + d₂, by
      have heq : m.down - q.down = (m.down - n.down) + (n.down - q.down) := by ring
      rw [heq]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hd₁ hd₂), rfl⟩⟩

private lemma grpObj_refl (m : ULift.{u} ℤ) : num P 0 ∈ (grpObj P).eqv m m :=
  ⟨0, by simp, rfl⟩

/-- The product object `G × G` in `RealizabilityTopos P`. -/
private noncomputable def grpPairObj : RTObj P where
  carrier := ULift.{u} ℤ × ULift.{u} ℤ
  eqv p q := {a : A | ∃ d : ℕ, (p.1.down - q.1.down).natAbs ≤ d ∧
    (p.2.down - q.2.down).natAbs ≤ d ∧ a = num P d}
  sym := ⟨P.idC.1, fun {p q _} ⟨d, hd₁, hd₂, ha⟩ =>
    ⟨num P d, ha ▸ P.idC.2 _, d,
      by rwa [← neg_sub p.1.down, Int.natAbs_neg],
      by rwa [← neg_sub p.2.down, Int.natAbs_neg], rfl⟩⟩
  trans := ⟨addC P, fun {p q s _ _} ⟨d₁, h₁₁, h₁₂, ha₁⟩ ⟨d₂, h₂₁, h₂₂, ha₂⟩ =>
    ⟨num P (d₁ + d₂), ha₁ ▸ ha₂ ▸ addC_num P d₁ d₂, d₁ + d₂,
      by
        have h : p.1.down - s.1.down = (p.1.down - q.1.down) + (q.1.down - s.1.down) := by ring
        rw [h]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁₁ h₂₁),
      by
        have h : p.2.down - s.2.down = (p.2.down - q.2.down) + (q.2.down - s.2.down) := by ring
        rw [h]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁₂ h₂₂), rfl⟩⟩

private lemma grpPairObj_refl (p : ULift.{u} ℤ × ULift.{u} ℤ) :
    num P 0 ∈ (grpPairObj P).eqv p p := ⟨0, by simp, by simp, rfl⟩

private noncomputable def grpFst : (⟨grpPairObj P⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ :=
  trackedMor P (grpPairObj_refl P) (grpObj_refl P) Prod.fst
    ⟨P.idC.1, fun ⟨d, hd₁, _, ha⟩ => ⟨num P d, ha ▸ P.idC.2 _, d, hd₁, rfl⟩⟩

private noncomputable def grpSnd : (⟨grpPairObj P⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ :=
  trackedMor P (grpPairObj_refl P) (grpObj_refl P) Prod.snd
    ⟨P.idC.1, fun ⟨d, _, hd₂, ha⟩ => ⟨num P d, ha ▸ P.idC.2 _, d, hd₂, rfl⟩⟩

private noncomputable def grpAddRel : FuncRel (grpPairObj P) (grpObj P) :=
  ofTracked P (X := grpPairObj P) (Y := grpObj P) (grpPairObj_refl P) (grpObj_refl P)
    (fun p => ⟨p.1.down + p.2.down⟩)
    ⟨(P.app₂C (addC P) P.idC.1 P.idC.1).1, fun {p q _} ⟨d, hd₁, hd₂, ha⟩ =>
      ⟨num P (d + d), ha ▸ (P.app₂C (addC P) P.idC.1 P.idC.1).2 (P.idC.2 _) (P.idC.2 _)
        (addC_num P d d), d + d, by
          have h : (p.1.down + p.2.down) - (q.1.down + q.2.down) =
              (p.1.down - q.1.down) + (p.2.down - q.2.down) := by ring
          dsimp only; rw [h]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hd₁ hd₂), rfl⟩⟩

private noncomputable def grpAdd : (⟨grpPairObj P⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ :=
  rtMk P (grpAddRel P)

private noncomputable def grpZero : (⟨unitObj P⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ :=
  discMap P (grpObj_refl P) (fun _ => ⟨0⟩)

private noncomputable def grpPairLiftRel {T : RTObj P} (F₁ F₂ : FuncRel T (grpObj P)) :
    FuncRel T (grpPairObj P) where
  rel t p := {w : A | ∃ a₁ a₂, a₁ ∈ F₁.rel t p.1 ∧ a₂ ∈ F₂.rel t p.2 ∧ w = P.pair a₁ a₂}
  strict_left :=
    let ⟨e, he⟩ := F₁.strict_left
    ⟨(P.compC e P.fstC.1).1, fun ⟨a₁, a₂, ha₁, _, hw⟩ =>
      let ⟨r, hr₁, hr₂⟩ := he ha₁
      ⟨r, hw ▸ (P.compC e P.fstC.1).2 (P.fstC.2 a₁ a₂) hr₁, hr₂⟩⟩
  strict_right := ⟨(P.k1 (num P 0)).1, fun { _ p w} _ =>
    ⟨num P 0, (P.k1 _).2.2 w, grpPairObj_refl P p⟩⟩
  ext_left := by
    let Idx := Σ' (t' t : T.carrier) (p : (grpPairObj P).carrier) (a w : A),
      a ∈ T.eqv t' t ∧ ∃ a₁ a₂, a₁ ∈ F₁.rel t p.1 ∧ a₂ ∈ F₂.rel t p.2 ∧ w = P.pair a₁ a₂
    have ht : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r ∈ T.eqv i.1 i.2.1) := tracks_fst P (tracks_id P _) fun i => i.2.2.2.2.2.1
    have hw : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r = P.pair i.2.2.2.2.2.2.choose i.2.2.2.2.2.2.choose_spec.choose) :=
      tracks_snd P (tracks_id P _) fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.2.2
    have h₁ := tracks_el P F₁ ht
      (tracks_fst P hw fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.1)
    have h₂ := tracks_el P F₂ ht
      (tracks_snd P hw fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.2.1)
    rcases tracks_curry P (tracks_pair P h₁ h₂) with ⟨e, he⟩
    exact ⟨e, fun {t' t p a w} ha hw' => he ⟨t', t, p, a, w, ha, hw'⟩⟩
  ext_right := by
    let Idx := Σ' (t : T.carrier) (p q : (grpPairObj P).carrier) (w b : A),
      (∃ a₁ a₂, a₁ ∈ F₁.rel t p.1 ∧ a₂ ∈ F₂.rel t p.2 ∧ w = P.pair a₁ a₂) ∧
        b ∈ (grpPairObj P).eqv p q
    have hw : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r = P.pair i.2.2.2.2.2.1.choose i.2.2.2.2.2.1.choose_spec.choose) :=
      tracks_fst P (tracks_id P _) fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.2.2
    have hb₁ : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r ∈ (grpObj P).eqv i.2.1.1 i.2.2.1.1) :=
      tracks_snd P (tracks_id P _) fun i =>
        let ⟨d, hd₁, _, ha⟩ := i.2.2.2.2.2.2; ⟨d, hd₁, ha⟩
    have hb₂ : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r ∈ (grpObj P).eqv i.2.1.2 i.2.2.1.2) :=
      tracks_snd P (tracks_id P _) fun i =>
        let ⟨d, _, hd₂, ha⟩ := i.2.2.2.2.2.2; ⟨d, hd₂, ha⟩
    have h₁ := tracks_er P F₁
      (tracks_fst P hw fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.1) hb₁
    have h₂ := tracks_er P F₂
      (tracks_snd P hw fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.2.1) hb₂
    rcases tracks_curry P (tracks_pair P h₁ h₂) with ⟨e, he⟩
    exact ⟨e, fun {t p q w b} hw' hb' => he ⟨t, p, q, w, b, hw', hb'⟩⟩
  single_val := by
    let Idx := Σ' (t : T.carrier) (p q : (grpPairObj P).carrier) (w₁ w₂ : A),
      (∃ a₁ a₂, a₁ ∈ F₁.rel t p.1 ∧ a₂ ∈ F₂.rel t p.2 ∧ w₁ = P.pair a₁ a₂) ∧
        (∃ b₁ b₂, b₁ ∈ F₁.rel t q.1 ∧ b₂ ∈ F₂.rel t q.2 ∧ w₂ = P.pair b₁ b₂)
    have hw₁ : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r = P.pair i.2.2.2.2.2.1.choose i.2.2.2.2.2.1.choose_spec.choose) :=
      tracks_fst P (tracks_id P _) fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.2.2
    have hw₂ : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r = P.pair i.2.2.2.2.2.2.choose i.2.2.2.2.2.2.choose_spec.choose) :=
      tracks_snd P (tracks_id P _) fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.2.2
    have hd₁ := tracks_sv P F₁
      (tracks_fst P hw₁ fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.1)
      (tracks_fst P hw₂ fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.1)
    have hd₂ := tracks_sv P F₂
      (tracks_snd P hw₁ fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.2.1)
      (tracks_snd P hw₂ fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.2.1)
    have hsum : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i r => r ∈ (grpPairObj P).eqv i.2.1 i.2.2.1) :=
      tracks_app₂ P hd₁ hd₂ ⟨addC P, fun _ _ _ ⟨c₁, hc₁, ha₁⟩ ⟨c₂, hc₂, ha₂⟩ =>
        ⟨num P (c₁ + c₂), ha₁ ▸ ha₂ ▸ addC_num P c₁ c₂, c₁ + c₂,
          by omega, by omega, rfl⟩⟩
    rcases tracks_curry P hsum with ⟨e, he⟩
    exact ⟨e, fun {t p q w₁ w₂} h₁ h₂ => he ⟨t, p, q, w₁, w₂, h₁, h₂⟩⟩
  total :=
    let ⟨e₁, he₁⟩ := F₁.total; let ⟨e₂, he₂⟩ := F₂.total
    ⟨(P.mkPairC e₁ e₂).1, fun ha =>
      let ⟨m₁, a₁, ha₁₁, ha₁₂⟩ := he₁ ha; let ⟨m₂, a₂, ha₂₁, ha₂₂⟩ := he₂ ha
      ⟨(m₁, m₂), P.pair a₁ a₂, (P.mkPairC e₁ e₂).2 ha₁₁ ha₂₁, a₁, a₂, ha₁₂, ha₂₂, rfl⟩⟩

private lemma grpPairLift_fst {T : RTObj P} (F₁ F₂ : FuncRel T (grpObj P)) :
    rtMk P (grpPairLiftRel P F₁ F₂) ≫ grpFst P = rtMk P F₁ := by
  refine rtMor_eq_of_le P (le_of_tracks P ?_)
  let Idx := Σ' (t : T.carrier) (n : (grpObj P).carrier) (w : A),
    ∃ (p : (grpPairObj P).carrier) (u b : A),
      (∃ a₁ a₂, a₁ ∈ F₁.rel t p.1 ∧ a₂ ∈ F₂.rel t p.2 ∧ u = P.pair a₁ a₂) ∧
        b ∈ (grpObj P).eqv p.1 n ∧ w = P.pair u b
  have hw : Tracks P (fun i : Idx => i.2.2.1)
      (fun i r => r = P.pair i.2.2.2.choose_spec.choose
        i.2.2.2.choose_spec.choose_spec.choose) :=
    tracks_mono P (tracks_id P _) fun i _ hr =>
      hr.trans i.2.2.2.choose_spec.choose_spec.choose_spec.2.2
  have hu : Tracks P (fun i : Idx => i.2.2.1)
      (fun i r => r = P.pair i.2.2.2.choose_spec.choose_spec.choose_spec.1.choose
        i.2.2.2.choose_spec.choose_spec.choose_spec.1.choose_spec.choose) :=
    tracks_fst P hw fun i =>
      i.2.2.2.choose_spec.choose_spec.choose_spec.1.choose_spec.choose_spec.2.2
  exact tracks_er P F₁
    (tracks_fst P hu fun i =>
      i.2.2.2.choose_spec.choose_spec.choose_spec.1.choose_spec.choose_spec.1)
    (tracks_snd P hw fun i => i.2.2.2.choose_spec.choose_spec.choose_spec.2.1)

private lemma grpPairLift_snd {T : RTObj P} (F₁ F₂ : FuncRel T (grpObj P)) :
    rtMk P (grpPairLiftRel P F₁ F₂) ≫ grpSnd P = rtMk P F₂ := by
  refine rtMor_eq_of_le P (le_of_tracks P ?_)
  let Idx := Σ' (t : T.carrier) (n : (grpObj P).carrier) (w : A),
    ∃ (p : (grpPairObj P).carrier) (u b : A),
      (∃ a₁ a₂, a₁ ∈ F₁.rel t p.1 ∧ a₂ ∈ F₂.rel t p.2 ∧ u = P.pair a₁ a₂) ∧
        b ∈ (grpObj P).eqv p.2 n ∧ w = P.pair u b
  have hw : Tracks P (fun i : Idx => i.2.2.1)
      (fun i r => r = P.pair i.2.2.2.choose_spec.choose
        i.2.2.2.choose_spec.choose_spec.choose) :=
    tracks_mono P (tracks_id P _) fun i _ hr =>
      hr.trans i.2.2.2.choose_spec.choose_spec.choose_spec.2.2
  have hu : Tracks P (fun i : Idx => i.2.2.1)
      (fun i r => r = P.pair i.2.2.2.choose_spec.choose_spec.choose_spec.1.choose
        i.2.2.2.choose_spec.choose_spec.choose_spec.1.choose_spec.choose) :=
    tracks_fst P hw fun i =>
      i.2.2.2.choose_spec.choose_spec.choose_spec.1.choose_spec.choose_spec.2.2
  exact tracks_er P F₂
    (tracks_snd P hu fun i =>
      i.2.2.2.choose_spec.choose_spec.choose_spec.1.choose_spec.choose_spec.2.1)
    (tracks_snd P hw fun i => i.2.2.2.choose_spec.choose_spec.choose_spec.2.1)

private lemma grpPairLift_uniq {T : RTObj P} (F₁ F₂ : FuncRel T (grpObj P))
    (M : FuncRel T (grpPairObj P))
    (hm₁ : rtMk P M ≫ grpFst P = rtMk P F₁) (hm₂ : rtMk P M ≫ grpSnd P = rtMk P F₂) :
    rtMk P M = rtMk P (grpPairLiftRel P F₁ F₂) := by
  have h₁ := (Quotient.exact hm₁).1
  have h₂ := (Quotient.exact hm₂).1
  refine rtMor_eq_of_le P (le_of_tracks P ?_)
  let Idx := Σ' (t : T.carrier) (p : (grpPairObj P).carrier) (c : A), c ∈ M.rel t p
  have hpair := tracks_pair P (tracks_id P (fun i : Idx => i.2.2.1))
    (tracks_const P _ (num P 0))
  have ha₁ := tracks_of_le P h₁ (tracks_mono P hpair fun i _ ⟨c, z, hc, hz, hr⟩ =>
    ⟨i.2.1, c, z, hc ▸ i.2.2.2, hz ▸ grpObj_refl P i.2.1.1, hr⟩)
  have ha₂ := tracks_of_le P h₂ (tracks_mono P hpair fun i _ ⟨c, z, hc, hz, hr⟩ =>
    ⟨i.2.1, c, z, hc ▸ i.2.2.2, hz ▸ grpObj_refl P i.2.1.2, hr⟩)
  exact tracks_pair P ha₁ ha₂

private noncomputable def grpPairLiftMor {T : RealizabilityTopos P}
    (f₁ f₂ : T ⟶ ⟨grpObj P⟩) : T ⟶ ⟨grpPairObj P⟩ :=
  Quotient.liftOn₂ f₁ f₂ (fun F₁ F₂ => rtMk P (grpPairLiftRel P F₁ F₂))
    fun _ _ _ _ h₁ h₂ => rtMor_eq_of_le P (by
      rcases h₁.1 with ⟨e₁, he₁⟩; rcases h₂.1 with ⟨e₂, he₂⟩
      exact ⟨(P.mkPairC (P.compC e₁ P.fstC.1).1 (P.compC e₂ P.sndC.1).1).1,
        fun ⟨a₁, a₂, ha₁, ha₂, hw⟩ =>
          let ⟨b₁, hb₁₁, hb₁₂⟩ := he₁ ha₁; let ⟨b₂, hb₂₁, hb₂₂⟩ := he₂ ha₂
          ⟨P.pair b₁ b₂, hw ▸ (P.mkPairC _ _).2
            ((P.compC e₁ P.fstC.1).2 (P.fstC.2 a₁ a₂) hb₁₁)
            ((P.compC e₂ P.sndC.1).2 (P.sndC.2 a₁ a₂) hb₂₁),
            b₁, b₂, hb₁₂, hb₂₂, rfl⟩⟩)

private lemma grpPair_isPullback :
    IsPullback (grpFst P) (grpSnd P) (toUnit P ⟨grpObj P⟩) (toUnit P ⟨grpObj P⟩) where
  w := toUnit_unique P _ _
  isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s => grpPairLiftMor P s.fst s.snd)
    (fun s => by
      let f₁ : (⟨s.pt.obj⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ := s.fst
      let f₂ : (⟨s.pt.obj⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ := s.snd
      change grpPairLiftMor P f₁ f₂ ≫ grpFst P = f₁
      exact Quotient.inductionOn₂ f₁ f₂ (grpPairLift_fst P))
    (fun s => by
      let f₁ : (⟨s.pt.obj⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ := s.fst
      let f₂ : (⟨s.pt.obj⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ := s.snd
      change grpPairLiftMor P f₁ f₂ ≫ grpSnd P = f₂
      exact Quotient.inductionOn₂ f₁ f₂ (grpPairLift_snd P))
    (fun s m hm₁ hm₂ => by
      let f₁ : (⟨s.pt.obj⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ := s.fst
      let f₂ : (⟨s.pt.obj⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ := s.snd
      let m' : (⟨s.pt.obj⟩ : RealizabilityTopos P) ⟶ ⟨grpPairObj P⟩ := m
      have hm₁' : m' ≫ grpFst P = f₁ := hm₁
      have hm₂' : m' ≫ grpSnd P = f₂ := hm₂
      change m' = grpPairLiftMor P f₁ f₂
      exact Quotient.inductionOn₃ f₁ f₂ m' (fun F₁ F₂ M hm₁'' hm₂'' =>
        grpPairLift_uniq P F₁ F₂ M hm₁'' hm₂'') hm₁' hm₂')⟩

private lemma grpPairLift_eq {T : RTObj P} (F₁ F₂ : FuncRel T (grpObj P)) :
    (grpPair_isPullback P).lift (rtMk P F₁) (rtMk P F₂) (toUnit_unique P _ _) =
      rtMk P (grpPairLiftRel P F₁ F₂) :=
  (grpPair_isPullback P).hom_ext
    ((IsPullback.lift_fst _ _ _ _).trans (grpPairLift_fst P F₁ F₂).symm)
    ((IsPullback.lift_snd _ _ _ _).trans (grpPairLift_snd P F₁ F₂).symm)

private lemma grpPair_add_eq {T : RealizabilityTopos P} (f₁ f₂ : T ⟶ ⟨grpObj P⟩)
    (p : T ⟶ ⟨grpPairObj P⟩) (hp₁ : p ≫ grpFst P = f₁) (hp₂ : p ≫ grpSnd P = f₂) :
    p ≫ grpAdd P =
      (grpPair_isPullback P).lift f₁ f₂ (toUnit_unique P _ _) ≫ grpAdd P := by
  congr 1
  exact (grpPair_isPullback P).hom_ext (by simp [hp₁]) (by simp [hp₂])

/-- The one-object internal category `BG` with morphism object `grpObj P`. -/
private noncomputable def bgCat : InternalCategory (RealizabilityTopos P) where
  obj := ⟨unitObj P⟩
  hom := ⟨grpObj P⟩
  dom := toUnit P ⟨grpObj P⟩
  cod := toUnit P ⟨grpObj P⟩
  idMor := grpZero P
  compObj := ⟨grpPairObj P⟩
  fst := grpFst P
  snd := grpSnd P
  comp := grpAdd P
  composable := grpPair_isPullback P
  id_dom := toUnit_unique P _ _
  id_cod := toUnit_unique P _ _
  comp_dom := toUnit_unique P _ _
  comp_cod := toUnit_unique P _ _
  id_comp {T} f p hp₁ hp₂ := by
    rw [grpPair_add_eq P _ _ p hp₁ hp₂]
    rcases T with ⟨T₀⟩
    induction f using Quotient.ind with | _ F =>
    let F' : FuncRel T₀ (grpObj P) := F
    have hz : rtMk P F' ≫ toUnit P ⟨grpObj P⟩ ≫ grpZero P =
        rtMk P ((toUnitRel P T₀).comp
          (discMapRel P (Y := grpObj P) (grpObj_refl P) (fun _ : ULift.{u} PUnit => ⟨0⟩))) := by
      rw [← Category.assoc, toUnit_unique P (rtMk P F' ≫ toUnit P ⟨grpObj P⟩) (toUnit P ⟨T₀⟩)]
      rfl
    have hlft : (grpPair_isPullback P).lift (rtMk P F' ≫ toUnit P ⟨grpObj P⟩ ≫ grpZero P)
        (rtMk P F') (toUnit_unique P _ _) =
        rtMk P (grpPairLiftRel P ((toUnitRel P T₀).comp
          (discMapRel P (Y := grpObj P) (grpObj_refl P) (fun _ : ULift.{u} PUnit => ⟨0⟩))) F') := by
      rw [← grpPairLift_eq]
      exact (grpPair_isPullback P).hom_ext (by simp [hz]) (by simp)
    change (grpPair_isPullback P).lift (rtMk P F' ≫ toUnit P ⟨grpObj P⟩ ≫ grpZero P)
        (rtMk P F') (toUnit_unique P _ _) ≫ grpAdd P = rtMk P F'
    rw [hlft, grpAdd, rtMk_comp]
    symm
    refine rtMor_eq_of_le P (le_of_tracks P ?_)
    let Idx := Σ' (t : T₀.carrier) (m : ULift.{u} ℤ) (a : A), a ∈ F.rel t m
    have ha := tracks_id P (fun i : Idx => i.2.2.1)
    have h0 := tracks_pair P (tracks_sl P F (tracks_mono P ha fun i _ h => h ▸ i.2.2.2))
      (tracks_const P _ (num P 0))
    have h12 := tracks_pair P h0 ha
    refine tracks_mono P (tracks_pair P h12 (tracks_const P _ (num P 0))) ?_
    rintro i _ ⟨w, z, ⟨a₁, a₂, ⟨u, v, hu, hv, ha₁⟩, ha₂, hw⟩, hz, rfl⟩
    refine ⟨(⟨0⟩, i.2.1), w, z, ⟨a₁, a₂, ⟨⟨PUnit.unit⟩, u, v, hu, hv ▸ grpObj_refl P ⟨0⟩, ha₁⟩,
      ha₂ ▸ i.2.2.2, hw⟩, hz ▸ ⟨0, by simp, rfl⟩, rfl⟩
  comp_id {T} f p hp₁ hp₂ := by
    rw [grpPair_add_eq P _ _ p hp₁ hp₂]
    rcases T with ⟨T₀⟩
    induction f using Quotient.ind with | _ F =>
    let F' : FuncRel T₀ (grpObj P) := F
    have hz : rtMk P F' ≫ toUnit P ⟨grpObj P⟩ ≫ grpZero P =
        rtMk P ((toUnitRel P T₀).comp
          (discMapRel P (Y := grpObj P) (grpObj_refl P) (fun _ : ULift.{u} PUnit => ⟨0⟩))) := by
      rw [← Category.assoc, toUnit_unique P (rtMk P F' ≫ toUnit P ⟨grpObj P⟩) (toUnit P ⟨T₀⟩)]
      rfl
    have hlft : (grpPair_isPullback P).lift (rtMk P F')
        (rtMk P F' ≫ toUnit P ⟨grpObj P⟩ ≫ grpZero P) (toUnit_unique P _ _) =
        rtMk P (grpPairLiftRel P F' ((toUnitRel P T₀).comp
          (discMapRel P (Y := grpObj P) (grpObj_refl P) (fun _ : ULift.{u} PUnit => ⟨0⟩)))) := by
      rw [← grpPairLift_eq]
      exact (grpPair_isPullback P).hom_ext (by simp) (by simp [hz])
    change (grpPair_isPullback P).lift (rtMk P F')
        (rtMk P F' ≫ toUnit P ⟨grpObj P⟩ ≫ grpZero P) (toUnit_unique P _ _) ≫ grpAdd P = rtMk P F'
    rw [hlft, grpAdd, rtMk_comp]
    symm
    refine rtMor_eq_of_le P (le_of_tracks P ?_)
    let Idx := Σ' (t : T₀.carrier) (m : ULift.{u} ℤ) (a : A), a ∈ F.rel t m
    have ha := tracks_id P (fun i : Idx => i.2.2.1)
    have h0 := tracks_pair P (tracks_sl P F (tracks_mono P ha fun i _ h => h ▸ i.2.2.2))
      (tracks_const P _ (num P 0))
    have h12 := tracks_pair P ha h0
    refine tracks_mono P (tracks_pair P h12 (tracks_const P _ (num P 0))) ?_
    rintro i _ ⟨w, z, ⟨a₁, a₂, ha₁, ⟨u, v, hu, hv, ha₂⟩, hw⟩, hz, rfl⟩
    refine ⟨(i.2.1, ⟨0⟩), w, z, ⟨a₁, a₂, ha₁ ▸ i.2.2.2,
      ⟨⟨PUnit.unit⟩, u, v, hu, hv ▸ grpObj_refl P ⟨0⟩, ha₂⟩, hw⟩, hz ▸ ⟨0, by simp, rfl⟩, rfl⟩
  assoc {T} f g h fg gh fgh₁ fgh₂ hfg₁ hfg₂ hgh₁ hgh₂ h₁₁ h₁₂ h₂₁ h₂₂ := by
    rw [grpPair_add_eq P _ _ fgh₁ h₁₁ h₁₂, grpPair_add_eq P _ _ fgh₂ h₂₁ h₂₂,
      grpPair_add_eq P _ _ fg hfg₁ hfg₂, grpPair_add_eq P _ _ gh hgh₁ hgh₂]
    rcases T with ⟨T₀⟩
    induction f using Quotient.ind with | _ F₁ =>
    induction g using Quotient.ind with | _ F₂ =>
    induction h using Quotient.ind with | _ F₃ =>
    change (grpPair_isPullback P).lift
        ((grpPair_isPullback P).lift (rtMk P F₁) (rtMk P F₂) _ ≫ grpAdd P) (rtMk P F₃) _ ≫
        grpAdd P =
      (grpPair_isPullback P).lift (rtMk P F₁)
        ((grpPair_isPullback P).lift (rtMk P F₂) (rtMk P F₃) _ ≫ grpAdd P) _ ≫ grpAdd P
    simp only [grpPairLift_eq, grpAdd, rtMk_comp]
    refine rtMor_eq_of_le P (le_of_tracks P ?_)
    let AddRel := grpAddRel P
    let Idx := Σ' (t : T₀.carrier) (m : ULift.{u} ℤ) (r : A),
      r ∈ ((grpPairLiftRel P ((grpPairLiftRel P F₁ F₂).comp AddRel) F₃).comp AddRel).rel t m
    refine tracks_exists P
      (κ := fun _ => ULift.{u} ℤ × ULift.{u} ℤ × ULift.{u} ℤ × ULift.{u} ℤ × ULift.{u} ℤ)
      (Q := fun i k r => ∃ a₁ a₂ a₃ d₁₂ d, a₁ ∈ F₁.rel i.1 k.1 ∧ a₂ ∈ F₂.rel i.1 k.2.1 ∧
        a₃ ∈ F₃.rel i.1 k.2.2.1 ∧ d₁₂ ∈ (grpObj P).eqv ⟨k.1.down + k.2.1.down⟩ k.2.2.2.1 ∧
        d ∈ (grpObj P).eqv ⟨k.2.2.2.1.down + k.2.2.1.down⟩ i.2.1 ∧
        r = P.pair (P.pair (P.pair (P.pair a₁ a₂) d₁₂) a₃) d)
      (tracks_mono P (tracks_id P (fun i : Idx => i.2.2.1)) fun i r hr => by
        rcases hr ▸ i.2.2.2 with ⟨⟨m₁₂, m₃⟩, u, d,
          ⟨v, a₃, ⟨⟨m₁, m₂⟩, w, d₁₂, ⟨a₁, a₂, ha₁, ha₂, rfl⟩, hd₁₂, rfl⟩, ha₃, rfl⟩, hd, rfl⟩
        exact ⟨(m₁, m₂, m₃, m₁₂, ⟨m₂.down + m₃.down⟩),
          a₁, a₂, a₃, d₁₂, d, ha₁, ha₂, ha₃, hd₁₂, hd, rfl⟩) ?_
    refine tracks_mono P (by
      let Dom := Σ' (i : Idx)
        (k : ULift.{u} ℤ × ULift.{u} ℤ × ULift.{u} ℤ × ULift.{u} ℤ × ULift.{u} ℤ) (r : A),
        ∃ a₁ a₂ a₃ d₁₂ d, a₁ ∈ F₁.rel i.1 k.1 ∧ a₂ ∈ F₂.rel i.1 k.2.1 ∧
          a₃ ∈ F₃.rel i.1 k.2.2.1 ∧ d₁₂ ∈ (grpObj P).eqv ⟨k.1.down + k.2.1.down⟩ k.2.2.2.1 ∧
          d ∈ (grpObj P).eqv ⟨k.2.2.2.1.down + k.2.2.1.down⟩ i.2.1 ∧
          r = P.pair (P.pair (P.pair (P.pair a₁ a₂) d₁₂) a₃) d
      have h0 := tracks_id P (fun q : Dom => q.2.2.1)
      have ch := fun q : Dom => q.2.2.2
      let A₁ := fun q : Dom => (ch q).choose
      let A₂ := fun q : Dom => (ch q).choose_spec.choose
      let A₃ := fun q : Dom => (ch q).choose_spec.choose_spec.choose
      let D₁₂ := fun q : Dom => (ch q).choose_spec.choose_spec.choose_spec.choose
      let D₀ := fun q : Dom => (ch q).choose_spec.choose_spec.choose_spec.choose_spec.choose
      have hspec := fun q : Dom =>
        (ch q).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      have htop : Tracks P (fun q : Dom => q.2.2.1)
          (fun q r => r = P.pair (P.pair (P.pair (P.pair (A₁ q) (A₂ q)) (D₁₂ q)) (A₃ q)) (D₀ q)) :=
        tracks_mono P h0 fun q _ hr => hr.trans (hspec q).2.2.2.2.2
      have hL : Tracks P (fun q : Dom => q.2.2.1)
          (fun q r => r = P.pair (P.pair (P.pair (A₁ q) (A₂ q)) (D₁₂ q)) (A₃ q)) :=
        tracks_fst P htop fun _ => rfl
      have hD₀ : Tracks P (fun q : Dom => q.2.2.1)
          (fun q r => r ∈ (grpObj P).eqv ⟨q.2.1.2.2.2.1.down + q.2.1.2.2.1.down⟩ q.1.2.1) :=
        tracks_snd P htop fun q => (hspec q).2.2.2.2.1
      have hLL : Tracks P (fun q : Dom => q.2.2.1)
          (fun q r => r = P.pair (P.pair (A₁ q) (A₂ q)) (D₁₂ q)) :=
        tracks_fst P hL fun _ => rfl
      have hA₃ : Tracks P (fun q : Dom => q.2.2.1) (fun q r => r ∈ F₃.rel q.1.1 q.2.1.2.2.1) :=
        tracks_snd P hL fun q => (hspec q).2.2.1
      have hD₁₂ : Tracks P (fun q : Dom => q.2.2.1)
          (fun q r => r ∈ (grpObj P).eqv ⟨q.2.1.1.down + q.2.1.2.1.down⟩ q.2.1.2.2.2.1) :=
        tracks_snd P hLL fun q => (hspec q).2.2.2.1
      have hA₁₂ : Tracks P (fun q : Dom => q.2.2.1)
          (fun q r => r = P.pair (A₁ q) (A₂ q)) := tracks_fst P hLL fun _ => rfl
      have hA₁ : Tracks P (fun q : Dom => q.2.2.1) (fun q r => r ∈ F₁.rel q.1.1 q.2.1.1) :=
        tracks_fst P hA₁₂ fun q => (hspec q).1
      have hA₂ : Tracks P (fun q : Dom => q.2.2.1) (fun q r => r ∈ F₂.rel q.1.1 q.2.1.2.1) :=
        tracks_snd P hA₁₂ fun q => (hspec q).2.1
      have hDtot : Tracks P (fun q : Dom => q.2.2.1)
          (fun q r => r ∈ (grpObj P).eqv ⟨q.2.1.1.down + (q.2.1.2.1.down + q.2.1.2.2.1.down)⟩
            q.1.2.1) :=
        tracks_app₂ P hD₁₂ hD₀ ⟨addC P, fun q _ _ ⟨c₁, hc₁, ha₁⟩ ⟨c₂, hc₂, ha₂⟩ =>
          ⟨num P (c₁ + c₂), ha₁ ▸ ha₂ ▸ addC_num P c₁ c₂, c₁ + c₂, by
            have he : (q.2.1.1.down + (q.2.1.2.1.down + q.2.1.2.2.1.down)) - q.1.2.1.down =
                ((q.2.1.1.down + q.2.1.2.1.down) - q.2.1.2.2.2.1.down) +
                  ((q.2.1.2.2.2.1.down + q.2.1.2.2.1.down) - q.1.2.1.down) := by ring
            dsimp only at hc₁ hc₂ ⊢; rw [he]
            exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hc₁ hc₂), rfl⟩⟩
      exact tracks_pair P
        (tracks_pair P hA₁ (tracks_pair P (tracks_pair P hA₂ hA₃) (tracks_const P _ (num P 0))))
        hDtot) ?_
    rintro q _ ⟨u, d, ⟨a₁, v, ha₁, ⟨w, z, ⟨a₂, a₃, ha₂, ha₃, rfl⟩, rfl, rfl⟩, rfl⟩, hd, rfl⟩
    exact ⟨(q.2.1.1, ⟨q.2.1.2.1.down + q.2.1.2.2.1.down⟩), _, d,
      ⟨a₁, _, ha₁, ⟨(q.2.1.2.1, q.2.1.2.2.1), _, num P 0,
        ⟨a₂, a₃, ha₂, ha₃, rfl⟩, grpObj_refl P _, rfl⟩, rfl⟩, hd, rfl⟩

/-- The coarse `l1`-metric space `X = (I →₀ ℤ, {num d | l1Norm (v - u) ≤ d})`. -/
private noncomputable def spaceObj (I : Type u) : RTObj P where
  carrier := I →₀ ℤ
  eqv v₁ v₂ := {a : A | ∃ d : ℕ, l1Norm (v₂ - v₁) ≤ d ∧ a = num P d}
  sym := ⟨P.idC.1, fun {v₁ v₂ _} ⟨d, hd, ha⟩ =>
    ⟨num P d, ha ▸ P.idC.2 _, d, by rwa [l1Norm_sub_comm], rfl⟩⟩
  trans := ⟨addC P, fun {v₁ v₂ v₃ _ _} ⟨d₁, hd₁, ha₁⟩ ⟨d₂, hd₂, ha₂⟩ =>
    ⟨num P (d₁ + d₂), ha₁ ▸ ha₂ ▸ addC_num P d₁ d₂, d₁ + d₂,
      (l1Norm_sub_triangle v₁ v₂ v₃).trans (Nat.add_le_add hd₁ hd₂), rfl⟩⟩

private lemma spaceObj_refl {I : Type u} (v : I →₀ ℤ) : num P 0 ∈ (spaceObj P I).eqv v v :=
  ⟨0, by rw [sub_self, l1Norm_zero], rfl⟩

/-- Discrete cover `Q = discObj P (I →₀ ℤ)` and canonical covering map `q : Q ⟶ X`. -/
private noncomputable def coverObj (I : Type u) : RTObj P := discObj P (I →₀ ℤ)

private noncomputable def coverMor (I : Type u) :
    (⟨coverObj P I⟩ : RealizabilityTopos P) ⟶ ⟨spaceObj P I⟩ :=
  discMap P (spaceObj_refl P) id

/-- A functional relation `Q : FuncRel Y X` is realizably surjective if a single combinator lifts
every existence realizer of `x : X` to a witness of `Q.rel y x` for some `y : Y`. -/
private def IsRealSurj {Y X : RTObj P} (Q : FuncRel Y X) : Prop :=
  ∃ es : A, ∀ {x : X.carrier} {a : A}, a ∈ X.eqv x x →
    ∃ (y : Y.carrier) (b : A), P.app es a = some b ∧ b ∈ Q.rel y x

/-- Partitioned-assembly object on a type `α` with realizing sets `S x ⊆ A`. -/
private noncomputable def partObj (α : Type u) (S : α → Set A) : RTObj P where
  carrier := α
  eqv x y := {r : A | x = y ∧ r ∈ S x}
  sym := ⟨P.idC.1, fun ⟨h, hr⟩ => ⟨_, P.idC.2 _, h.symm, h ▸ hr⟩⟩
  trans := ⟨P.k, fun ⟨h₁, hr⟩ ⟨h₂, _⟩ => ⟨_, trueC_app₂ P _ _, h₁.trans h₂, hr⟩⟩

/-- General functional relation induced by any tracked map `φ : X.carrier → Y.carrier`. -/
private noncomputable def genTrackedRel {X Y : RTObj P} (φ : X.carrier → Y.carrier)
    (hφ : ∃ e : A, ∀ {x₁ x₂ : X.carrier} {a : A}, a ∈ X.eqv x₁ x₂ →
      ∃ b : A, P.app e a = some b ∧ b ∈ Y.eqv (φ x₁) (φ x₂)) : FuncRel X Y where
  rel x y := {r : A | ∃ a b, a ∈ X.eqv x x ∧ b ∈ Y.eqv (φ x) y ∧ r = P.pair a b}
  strict_left := ⟨(P.compC P.fstC.1 P.idC.1).1, fun ⟨a, b, ha, _, hr⟩ =>
    ⟨a, hr ▸ (P.compC P.fstC.1 P.idC.1).2 (P.idC.2 _) (P.fstC.2 a b), ha⟩⟩
  strict_right := by
    rcases (FuncRel.id Y).strict_right with ⟨e, he⟩
    exact ⟨(P.compC e P.sndC.1).1, fun ⟨a, b, _, hb, hr⟩ =>
      let ⟨c, hc₁, hc₂⟩ := he hb
      ⟨c, hr ▸ (P.compC e P.sndC.1).2 (P.sndC.2 a b) hc₁, hc₂⟩⟩
  ext_left := by
    let Idx := Σ' (x' x : X.carrier) (y : Y.carrier) (u r : A),
      u ∈ X.eqv x' x ∧ ∃ a b, a ∈ X.eqv x x ∧ b ∈ Y.eqv (φ x) y ∧ r = P.pair a b
    have hu : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i s => s ∈ X.eqv i.1 i.2.1) := tracks_fst P (tracks_id P _) fun i => i.2.2.2.2.2.1
    have hb : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i s => s ∈ Y.eqv (φ i.2.1) i.2.2.1) :=
      tracks_snd P (tracks_snd P (tracks_id P _)
        fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.2.2)
        fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.2.1
    have ha' := tracks_trans P hu (tracks_sym P hu)
    have hb' := tracks_trans P
      (tracks_app₁ P hu (let ⟨e, he⟩ := hφ; ⟨e, fun _ _ h => he h⟩)) hb
    rcases tracks_curry P (tracks_pair P ha' hb') with ⟨e, he⟩
    exact ⟨e, fun {x' x y u r} hu' hr' => he ⟨x', x, y, u, r, hu', hr'⟩⟩
  ext_right := by
    let Idx := Σ' (x : X.carrier) (y y' : Y.carrier) (r v : A),
      (∃ a b, a ∈ X.eqv x x ∧ b ∈ Y.eqv (φ x) y ∧ r = P.pair a b) ∧ v ∈ Y.eqv y y'
    have hr : Tracks P (fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
        (fun i s => s = P.pair i.2.2.2.2.2.1.choose i.2.2.2.2.2.1.choose_spec.choose) :=
      tracks_fst P (tracks_id P _) fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.2.2
    have ha := tracks_fst P hr fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.1
    have hb := tracks_trans P
      (tracks_snd P hr fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.2.1)
      (tracks_snd P (tracks_id P _) fun i => i.2.2.2.2.2.2)
    rcases tracks_curry P (tracks_pair P ha hb) with ⟨e, he⟩
    exact ⟨e, fun {x y y' r v} hr' hv' => he ⟨x, y, y', r, v, hr', hv'⟩⟩
  single_val := by
    let Idx := Σ' (x : X.carrier) (y₁ y₂ : Y.carrier) (r₁ r₂ : A),
      (∃ a b, a ∈ X.eqv x x ∧ b ∈ Y.eqv (φ x) y₁ ∧ r₁ = P.pair a b) ∧
        (∃ a b, a ∈ X.eqv x x ∧ b ∈ Y.eqv (φ x) y₂ ∧ r₂ = P.pair a b)
    have hb₁ := tracks_snd P (f := fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
      (tracks_fst P (tracks_id P _) fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.2.2)
      fun i => i.2.2.2.2.2.1.choose_spec.choose_spec.2.1
    have hb₂ := tracks_snd P (f := fun i : Idx => P.pair i.2.2.2.1 i.2.2.2.2.1)
      (tracks_snd P (tracks_id P _) fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.2.2)
      fun i => i.2.2.2.2.2.2.choose_spec.choose_spec.2.1
    rcases tracks_curry P (tracks_trans P (tracks_sym P hb₁) hb₂) with ⟨e, he⟩
    exact ⟨e, fun {x y₁ y₂ r₁ r₂} h₁ h₂ => he ⟨x, y₁, y₂, r₁, r₂, h₁, h₂⟩⟩
  total :=
    let ⟨e, he⟩ := hφ
    ⟨(P.mkPairC P.idC.1 e).1, fun {x a} ha =>
      let ⟨b, hb₁, hb₂⟩ := he ha
      ⟨φ x, P.pair a b, (P.mkPairC P.idC.1 e).2 (P.idC.2 a) hb₁, a, b, ha, hb₂, rfl⟩⟩

/-- Every realizably surjective morphism in `RealizabilityTopos P` is an effective epimorphism. -/
private lemma effectiveEpi_of_surj {Y X : RTObj P} {Q : FuncRel Y X} (hsurj : IsRealSurj P Q) :
    EffectiveEpi (rtMk P Q) := by
  let K : RTObj P := partObj P (Y.carrier × Y.carrier × X.carrier) (fun p =>
    {r : A | ∃ b₁ b₂, b₁ ∈ Q.rel p.1 p.2.2 ∧ b₂ ∈ Q.rel p.2.1 p.2.2 ∧ r = P.pair b₁ b₂})
  rcases Q.strict_left with ⟨esl, hesl⟩
  let K₁ : FuncRel K Y := genTrackedRel P (X := K) (Y := Y) (fun p => p.1)
    ⟨(P.compC esl P.fstC.1).1, by
      rintro p q _ ⟨rfl, b₁, b₂, hb₁, _, rfl⟩
      obtain ⟨a, ha₁, ha₂⟩ := hesl hb₁
      exact ⟨a, (P.compC esl P.fstC.1).2 (P.fstC.2 b₁ b₂) ha₁, ha₂⟩⟩
  let K₂ : FuncRel K Y := genTrackedRel P (X := K) (Y := Y) (fun p => p.2.1)
    ⟨(P.compC esl P.sndC.1).1, by
      rintro p q _ ⟨rfl, b₁, b₂, _, hb₂, rfl⟩
      obtain ⟨a, ha₁, ha₂⟩ := hesl hb₂
      exact ⟨a, (P.compC esl P.sndC.1).2 (P.sndC.2 b₁ b₂) ha₁, ha₂⟩⟩
  have hkcomm : rtMk P K₁ ≫ rtMk P Q = rtMk P K₂ ≫ rtMk P Q := by
    refine rtMor_eq_of_le P (le_of_tracks P ?_)
    let Idx := Σ' (p : K.carrier) (x' : X.carrier) (r : A), r ∈ (K₁.comp Q).rel p x'
    refine tracks_exists P (κ := fun _ => Y.carrier × A × A × A × A)
      (Q := fun i k r => k.2.1 ∈ Q.rel i.1.1 i.1.2.2 ∧ k.2.2.1 ∈ Q.rel i.1.2.1 i.1.2.2 ∧
        k.2.2.2.1 ∈ Y.eqv i.1.1 k.1 ∧ k.2.2.2.2 ∈ Q.rel k.1 i.2.1 ∧
        r = P.pair (P.pair (P.pair k.2.1 k.2.2.1) k.2.2.2.1) k.2.2.2.2)
      (tracks_mono P (tracks_id P (fun i : Idx => i.2.2.1)) fun i r hr => by
        rcases hr ▸ i.2.2.2 with
          ⟨y, _, c, ⟨_, ay, ⟨_, b₁, b₂, hb₁, hb₂, rfl⟩, hay, rfl⟩, hc, rfl⟩
        exact ⟨(y, b₁, b₂, ay, c), hb₁, hb₂, hay, hc, rfl⟩) ?_
    let Dom := Σ' (i : Idx) (k : Y.carrier × A × A × A × A) (r : A),
      k.2.1 ∈ Q.rel i.1.1 i.1.2.2 ∧ k.2.2.1 ∈ Q.rel i.1.2.1 i.1.2.2 ∧
        k.2.2.2.1 ∈ Y.eqv i.1.1 k.1 ∧ k.2.2.2.2 ∈ Q.rel k.1 i.2.1 ∧
        r = P.pair (P.pair (P.pair k.2.1 k.2.2.1) k.2.2.2.1) k.2.2.2.2
    have htop : Tracks P (fun d : Dom => d.2.2.1)
        (fun d s => s = P.pair (P.pair (P.pair d.2.1.2.1 d.2.1.2.2.1) d.2.1.2.2.2.1)
          d.2.1.2.2.2.2) := tracks_mono P (tracks_id P _) fun d _ h => h.trans d.2.2.2.2.2.2.2
    have hfst : Tracks P (fun d : Dom => d.2.2.1)
        (fun d s => s = P.pair (P.pair d.2.1.2.1 d.2.1.2.2.1) d.2.1.2.2.2.1) :=
      tracks_fst P htop fun _ => rfl
    have hbb : Tracks P (fun d : Dom => d.2.2.1)
        (fun d s => s = P.pair d.2.1.2.1 d.2.1.2.2.1) := tracks_fst P hfst fun _ => rfl
    have hb₁ : Tracks P (fun d : Dom => d.2.2.1) (fun d s => s ∈ Q.rel d.1.1.1 d.1.1.2.2) :=
      tracks_fst P hbb fun d => d.2.2.2.1
    have hb₂ : Tracks P (fun d : Dom => d.2.2.1) (fun d s => s ∈ Q.rel d.1.1.2.1 d.1.1.2.2) :=
      tracks_snd P hbb fun d => d.2.2.2.2.1
    have hay : Tracks P (fun d : Dom => d.2.2.1) (fun d s => s ∈ Y.eqv d.1.1.1 d.2.1.1) :=
      tracks_snd P hfst fun d => d.2.2.2.2.2.1
    have hc : Tracks P (fun d : Dom => d.2.2.1) (fun d s => s ∈ Q.rel d.2.1.1 d.1.2.1) :=
      tracks_snd P htop fun d => d.2.2.2.2.2.2.1
    have hq₂ := tracks_er P Q hb₂ (tracks_sv P Q hb₁ (tracks_el P Q hay hc))
    have hkeq : Tracks P (fun d : Dom => d.2.2.1) (fun d s => s ∈ K.eqv d.1.1 d.1.1) :=
      tracks_mono P hbb fun d _ h => ⟨rfl, _, _, d.2.2.2.1, d.2.2.2.2.1, h⟩
    exact tracks_mono P (tracks_pair P (tracks_pair P hkeq (tracks_sl P Q hb₂)) hq₂)
      fun d _ ⟨u, v, hu, hv, h⟩ => ⟨d.1.1.2.1, u, v, hu, hv, h⟩
  have mkDesc : ∀ {V : RTObj P} (E : FuncRel Y V),
      rtMk P K₁ ≫ rtMk P E = rtMk P K₂ ≫ rtMk P E →
      ∃ D : FuncRel X V, rtMk P Q ≫ rtMk P D = rtMk P E := fun {V} E hke => by
    have hkle : (K₁.comp E).Le (K₂.comp E) := (Quotient.exact hke).1
    have htrans : ∃ etr : A, ∀ {y₁ y₂ : Y.carrier} {x : X.carrier} {v : V.carrier} {b₁ b₂ c : A},
        b₁ ∈ Q.rel y₁ x → b₂ ∈ Q.rel y₂ x → c ∈ E.rel y₁ v →
        ∃ c' : A, P.app etr (P.pair (P.pair b₁ b₂) c) = some c' ∧ c' ∈ E.rel y₂ v := by
      let Idx := Σ' (y₁ y₂ : Y.carrier) (x : X.carrier) (v : V.carrier) (b₁ b₂ c : A),
        b₁ ∈ Q.rel y₁ x ∧ b₂ ∈ Q.rel y₂ x ∧ c ∈ E.rel y₁ v
      let inp : Idx → A := fun i => P.pair (P.pair i.2.2.2.2.1 i.2.2.2.2.2.1) i.2.2.2.2.2.2.1
      have hbb : Tracks P inp (fun i s => s = P.pair i.2.2.2.2.1 i.2.2.2.2.2.1) :=
        tracks_fst P (tracks_id P inp) fun _ => rfl
      have hb₁ : Tracks P inp (fun i s => s ∈ Q.rel i.1 i.2.2.1) :=
        tracks_fst P hbb fun i => i.2.2.2.2.2.2.2.1
      have hkeq : Tracks P inp
          (fun i s => s ∈ K.eqv (i.1, i.2.1, i.2.2.1) (i.1, i.2.1, i.2.2.1)) :=
        tracks_mono P hbb fun i _ h =>
          ⟨rfl, _, _, i.2.2.2.2.2.2.2.1, i.2.2.2.2.2.2.2.2.1, h⟩
      have hc : Tracks P inp (fun i s => s ∈ E.rel i.1 i.2.2.2.1) :=
        tracks_snd P (tracks_id P inp) fun i => i.2.2.2.2.2.2.2.2.2
      have hlhs : Tracks P inp
          (fun i s => s ∈ (K₁.comp E).rel (i.1, i.2.1, i.2.2.1) i.2.2.2.1) :=
        tracks_mono P (tracks_pair P (tracks_pair P hkeq (tracks_sl P Q hb₁)) hc)
          fun i _ ⟨u, c', hu, hc', h⟩ => ⟨i.1, u, c', hu, hc', h⟩
      have hres : Tracks P inp (fun i s => s ∈ E.rel i.2.1 i.2.2.2.1) :=
        tracks_exists P (κ := fun _ => Y.carrier × A × A × A)
          (Q := fun i k s => k.2.2.1 ∈ Y.eqv i.2.1 k.1 ∧ k.2.2.2 ∈ E.rel k.1 i.2.2.2.1 ∧
            s = P.pair (P.pair k.2.1 k.2.2.1) k.2.2.2)
          (tracks_mono P (tracks_of_le P hkle hlhs)
            fun _ _ ⟨y', _, c', ⟨a₀, ay, _, hay, h₁⟩, hc', h₂⟩ =>
              ⟨(y', a₀, ay, c'), hay, hc', by rw [h₂, h₁]⟩)
          (by
            let Dom := Σ' (i : Idx) (k : Y.carrier × A × A × A) (s : A),
              k.2.2.1 ∈ Y.eqv i.2.1 k.1 ∧ k.2.2.2 ∈ E.rel k.1 i.2.2.2.1 ∧
                s = P.pair (P.pair k.2.1 k.2.2.1) k.2.2.2
            have htop : Tracks P (fun d : Dom => d.2.2.1)
                (fun d s => s = P.pair (P.pair d.2.1.2.1 d.2.1.2.2.1) d.2.1.2.2.2) :=
              tracks_mono P (tracks_id P _) fun d _ h => h.trans d.2.2.2.2.2
            exact tracks_el P E
              (tracks_snd P (tracks_fst P htop fun _ => rfl) fun d => d.2.2.2.1)
              (tracks_snd P htop fun d => d.2.2.2.2.1))
      rcases hres with ⟨etr, hetr⟩
      exact ⟨etr, fun {y₁ y₂ x v b₁ b₂ c} h₁ h₂ h₃ =>
        hetr ⟨y₁, y₂, x, v, b₁, b₂, c, h₁, h₂, h₃⟩⟩
    rcases htrans with ⟨etr, hetr⟩
    let D : FuncRel X V :=
      { rel := fun x v => {r : A | ∃ y b c, b ∈ Q.rel y x ∧ c ∈ E.rel y v ∧ r = P.pair b c}
        strict_left :=
          let ⟨e, he⟩ := Q.strict_right
          ⟨(P.compC e P.fstC.1).1, fun ⟨_, b, c, hb, _, hr⟩ =>
            let ⟨a, h₁, h₂⟩ := he hb
            ⟨a, hr ▸ (P.compC e P.fstC.1).2 (P.fstC.2 b c) h₁, h₂⟩⟩
        strict_right :=
          let ⟨e, he⟩ := E.strict_right
          ⟨(P.compC e P.sndC.1).1, fun ⟨_, b, c, _, hc, hr⟩ =>
            let ⟨a, h₁, h₂⟩ := he hc
            ⟨a, hr ▸ (P.compC e P.sndC.1).2 (P.sndC.2 b c) h₁, h₂⟩⟩
        ext_left := by
          rcases Q.ext_right with ⟨eqr, heqr⟩; rcases X.sym with ⟨exs, hexs⟩
          let b1 := (P.compC P.fstC.1 P.sndC.1).1
          let c1 := (P.compC P.sndC.1 P.sndC.1).1
          let h := (P.mkPairC (P.app₂C eqr b1 (P.compC exs P.fstC.1).1).1 c1).1
          refine ⟨(P.curryC h).1, fun {_ _ _ u _} hu ⟨y, b, c, hb, hc, hr⟩ => ?_⟩
          obtain ⟨u', hu₁, hu₂⟩ := hexs hu
          obtain ⟨b', hb₁, hb₂⟩ := heqr hb hu₂
          exact ⟨P.pair b' c, (P.curryC h).2 (hr ▸ (P.mkPairC _ c1).2
            ((P.app₂C eqr b1 _).2
              ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 u _) (P.fstC.2 b c))
              ((P.compC exs P.fstC.1).2 (P.fstC.2 u _) hu₁) hb₁)
            ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 u _) (P.sndC.2 b c))),
            y, b', c, hb₂, hc, rfl⟩
        ext_right := by
          rcases E.ext_right with ⟨eer, heer⟩
          let b1 := (P.compC P.fstC.1 P.fstC.1).1
          let c1 := (P.compC P.sndC.1 P.fstC.1).1
          let h := (P.mkPairC b1 (P.app₂C eer c1 P.sndC.1).1).1
          refine ⟨(P.curryC h).1, fun {_ _ _ _ u} ⟨y, b, c, hb, hc, hr⟩ hu => ?_⟩
          obtain ⟨c', hc₁, hc₂⟩ := heer hc hu
          exact ⟨P.pair b c', (P.curryC h).2 (hr ▸ (P.mkPairC b1 _).2
            ((P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 _ u) (P.fstC.2 b c))
            ((P.app₂C eer c1 P.sndC.1).2
              ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 _ u) (P.sndC.2 b c))
              (P.sndC.2 _ u) hc₁)), y, b, c', hb, hc₂, rfl⟩
        single_val := by
          rcases E.single_val with ⟨esv, hesv⟩
          let b1 := (P.compC P.fstC.1 P.fstC.1).1
          let c1 := (P.compC P.sndC.1 P.fstC.1).1
          let b2 := (P.compC P.fstC.1 P.sndC.1).1
          let c2 := (P.compC P.sndC.1 P.sndC.1).1
          let h := (P.app₂C esv (P.compC etr (P.mkPairC (P.mkPairC b1 b2).1 c1).1).1 c2).1
          refine ⟨(P.curryC h).1,
            fun {_ _ _ _ _} ⟨y₁, b₁, c₁, hb₁, hc₁, hr₁⟩ ⟨y₂, b₂, c₂, hb₂, hc₂, hr₂⟩ => ?_⟩
          obtain ⟨c₁', htr₁, htr₂⟩ := hetr hb₁ hb₂ hc₁
          obtain ⟨v, hv₁, hv₂⟩ := hesv htr₂ hc₂
          let p₁ := P.pair b₁ c₁; let p₂ := P.pair b₂ c₂
          exact ⟨v, (P.curryC h).2 (hr₁ ▸ hr₂ ▸ (P.app₂C esv _ c2).2
            ((P.compC etr _).2 ((P.mkPairC _ c1).2
              ((P.mkPairC b1 b2).2
                ((P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 p₁ p₂) (P.fstC.2 b₁ c₁))
                ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 p₁ p₂) (P.fstC.2 b₂ c₂)))
              ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 p₁ p₂) (P.sndC.2 b₁ c₁))) htr₁)
            ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 p₁ p₂) (P.sndC.2 b₂ c₂)) hv₁), hv₂⟩
        total := by
          rcases hsurj with ⟨es, hes⟩; rcases E.total with ⟨et, het⟩
          let e := (P.mkPairC es (P.compC et (P.compC esl es).1).1).1
          refine ⟨e, fun {x a} ha => ?_⟩
          obtain ⟨y, b, hb₁, hb₂⟩ := hes ha
          obtain ⟨ay, hay₁, hay₂⟩ := hesl hb₂
          obtain ⟨v, c, hc₁, hc₂⟩ := het hay₂
          exact ⟨v, P.pair b c, (P.mkPairC es _).2 hb₁
            ((P.compC et _).2 ((P.compC esl es).2 hb₁ hay₁) hc₁), y, b, c, hb₂, hc₂, rfl⟩ }
    refine ⟨D, (rtMor_eq_of_le P ?_).symm⟩
    rcases E.strict_left with ⟨eesl, heesl⟩; rcases Q.total with ⟨eqt, heqt⟩
    let b0 := (P.compC eqt eesl).1
    exact ⟨(P.mkPairC b0 (P.mkPairC b0 P.idC.1).1).1, fun {y v c} hc =>
      let ⟨ay, h₁, h₂⟩ := heesl hc
      let ⟨x, b, h₃, h₄⟩ := heqt h₂
      let hb : P.app b0 c = some b := (P.compC eqt eesl).2 h₁ h₃
      ⟨P.pair b (P.pair b c), (P.mkPairC b0 _).2 hb ((P.mkPairC b0 P.idC.1).2 hb (P.idC.2 c)),
        x, b, P.pair b c, h₄, ⟨y, b, c, h₄, hc, rfl⟩, rfl⟩⟩
  have hepi : ∀ {W : RealizabilityTopos P} (m₁ m₂ : (⟨X⟩ : RealizabilityTopos P) ⟶ W),
      rtMk P Q ≫ m₁ = rtMk P Q ≫ m₂ → m₁ = m₂ := by
    intro ⟨V⟩ m₁ m₂ hm
    induction m₁ using Quotient.ind with | _ M₁ =>
    induction m₂ using Quotient.ind with | _ M₂ =>
    rcases (Quotient.exact hm).1 with ⟨ele, hele⟩
    rcases hsurj with ⟨es, hes⟩; rcases M₁.strict_left with ⟨emsl, hemsl⟩
    rcases Q.single_val with ⟨eqsv, heqsv⟩; rcases M₂.ext_left with ⟨emel, hemel⟩
    let b0 := (P.compC es emsl).1
    let r0 := (P.compC ele (P.mkPairC b0 P.idC.1).1).1
    exact rtMor_eq_of_le P
      ⟨(P.app₂C emel (P.app₂C eqsv b0 (P.compC P.fstC.1 r0).1).1
        (P.compC P.sndC.1 r0).1).1, fun {x v c} hc => by
          obtain ⟨ax, ha₁, ha₂⟩ := hemsl hc
          obtain ⟨y, b, hb₁, hb₂⟩ := hes ha₂
          have hb : P.app b0 c = some b := (P.compC es emsl).2 ha₁ hb₁
          obtain ⟨_, hr₁, x', b', c', hb', hc', rfl⟩ := hele ⟨x, b, c, hb₂, hc, rfl⟩
          have hr : P.app r0 c = some (P.pair b' c') :=
            (P.compC ele _).2 ((P.mkPairC b0 P.idC.1).2 hb (P.idC.2 c)) hr₁
          obtain ⟨xx, hxx₁, hxx₂⟩ := heqsv hb₂ hb'
          obtain ⟨c'', hc₁, hc₂⟩ := hemel hxx₂ hc'
          exact ⟨c'', (P.app₂C emel _ _).2
            ((P.app₂C eqsv b0 _).2 hb ((P.compC P.fstC.1 r0).2 hr (P.fstC.2 b' c')) hxx₁)
            ((P.compC P.sndC.1 r0).2 hr (P.sndC.2 b' c')) hc₁, hc₂⟩⟩
  have hdesc_ex : ∀ {W : RealizabilityTopos P} (e : (⟨Y⟩ : RealizabilityTopos P) ⟶ W),
      (∀ {Z : RealizabilityTopos P} (g₁ g₂ : Z ⟶ ⟨Y⟩), g₁ ≫ rtMk P Q = g₂ ≫ rtMk P Q →
        g₁ ≫ e = g₂ ≫ e) →
      ∃ m : (⟨X⟩ : RealizabilityTopos P) ⟶ W, rtMk P Q ≫ m = e := by
    intro ⟨V⟩ e he
    induction e using Quotient.ind with | _ E =>
    obtain ⟨D, hD⟩ := mkDesc E (he (rtMk P K₁) (rtMk P K₂) hkcomm)
    exact ⟨rtMk P D, hD⟩
  exact ⟨⟨{
    desc := fun e he => (hdesc_ex e he).choose
    fac := fun e he => (hdesc_ex e he).choose_spec
    uniq := fun e he m hm => hepi m _ (hm.trans (hdesc_ex e he).choose_spec.symm) }⟩⟩

/-- Conversely, every effective epimorphism in `RealizabilityTopos P` is realizably surjective,
via factorization through its image object. -/
private lemma surj_of_effectiveEpi {Z Y : RTObj P} {G : FuncRel Z Y}
    [EffectiveEpi (rtMk P G)] : IsRealSurj P G := by
  let Im : RTObj P :=
    { carrier := Z.carrier
      eqv := fun z₁ z₂ =>
        {r : A | ∃ y b₁ b₂, b₁ ∈ G.rel z₁ y ∧ b₂ ∈ G.rel z₂ y ∧ r = P.pair b₁ b₂}
      sym := ⟨(P.mkPairC P.sndC.1 P.fstC.1).1, fun ⟨y, b₁, b₂, h₁, h₂, hr⟩ =>
        ⟨P.pair b₂ b₁, hr ▸ (P.mkPairC P.sndC.1 P.fstC.1).2 (P.sndC.2 b₁ b₂) (P.fstC.2 b₁ b₂),
          y, b₂, b₁, h₂, h₁, rfl⟩⟩
      trans := by
        rcases G.single_val with ⟨esv, hesv⟩; rcases G.ext_right with ⟨eer, heer⟩
        let b1 := (P.compC P.fstC.1 P.fstC.1).1
        let b2 := (P.compC P.sndC.1 P.fstC.1).1
        let b2' := (P.compC P.fstC.1 P.sndC.1).1
        let b3 := (P.compC P.sndC.1 P.sndC.1).1
        let h := (P.mkPairC (P.app₂C eer b1 (P.app₂C esv b2 b2').1).1 b3).1
        refine ⟨(P.curryC h).1,
          fun {_ _ _ _ _} ⟨y₁, c₁, c₂, h₁, h₂, hr₁⟩ ⟨y₂, c₂', c₃, h₂', h₃, hr₂⟩ => ?_⟩
        obtain ⟨yy, hy₁, hy₂⟩ := hesv h₂ h₂'
        obtain ⟨c₁', hc₁, hc₂⟩ := heer h₁ hy₂
        let p₁ := P.pair c₁ c₂; let p₂ := P.pair c₂' c₃
        exact ⟨P.pair c₁' c₃, (P.curryC h).2 (hr₁ ▸ hr₂ ▸ (P.mkPairC _ b3).2
          ((P.app₂C eer b1 _).2
            ((P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 p₁ p₂) (P.fstC.2 c₁ c₂))
            ((P.app₂C esv b2 b2').2
              ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 p₁ p₂) (P.sndC.2 c₁ c₂))
              ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 p₁ p₂) (P.fstC.2 c₂' c₃)) hy₁) hc₁)
          ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 p₁ p₂) (P.sndC.2 c₂' c₃))),
          y₂, c₁', c₃, hc₂, h₃, rfl⟩ }
  let EG : FuncRel Z Im :=
    { rel := Im.eqv
      strict_left :=
        let ⟨e, he⟩ := G.strict_left
        ⟨(P.compC e P.fstC.1).1, fun ⟨_, b₁, b₂, h₁, _, hr⟩ =>
          let ⟨a, ha₁, ha₂⟩ := he h₁
          ⟨a, hr ▸ (P.compC e P.fstC.1).2 (P.fstC.2 b₁ b₂) ha₁, ha₂⟩⟩
      strict_right := (FuncRel.id Im).strict_right
      ext_left := by
        rcases G.ext_left with ⟨eel, heel⟩
        let h := (P.mkPairC (P.app₂C eel P.fstC.1 (P.compC P.fstC.1 P.sndC.1).1).1
          (P.compC P.sndC.1 P.sndC.1).1).1
        refine ⟨(P.curryC h).1, fun {_ _ _ u _} hu ⟨y, b₁, b₂, h₁, h₂, hr⟩ => ?_⟩
        obtain ⟨b₁', hb₁, hb₂⟩ := heel hu h₁
        exact ⟨P.pair b₁' b₂, (P.curryC h).2 (hr ▸ (P.mkPairC _ _).2
          ((P.app₂C eel P.fstC.1 _).2 (P.fstC.2 u _)
            ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 u _) (P.fstC.2 b₁ b₂)) hb₁)
          ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 u _) (P.sndC.2 b₁ b₂))),
          y, b₁', b₂, hb₂, h₂, rfl⟩
      ext_right := Im.trans
      single_val := (FuncRel.id Im).single_val
      total :=
        let ⟨et, het⟩ := G.total
        ⟨(P.mkPairC et et).1, fun {z a} ha =>
          let ⟨y, b, hb₁, hb₂⟩ := het ha
          ⟨z, P.pair b b, (P.mkPairC et et).2 hb₁ hb₁, y, b, b, hb₂, hb₂, rfl⟩⟩ }
  let MG : FuncRel Im Y :=
    { rel := G.rel
      strict_left := ⟨(P.mkPairC P.idC.1 P.idC.1).1, fun {_ _ b} hb =>
        ⟨P.pair b b, (P.mkPairC P.idC.1 P.idC.1).2 (P.idC.2 b) (P.idC.2 b),
          _, b, b, hb, hb, rfl⟩⟩
      strict_right := G.strict_right
      ext_left := by
        rcases G.single_val with ⟨esv, hesv⟩; rcases G.ext_right with ⟨eer, heer⟩
        let h := (P.app₂C eer (P.compC P.fstC.1 P.fstC.1).1
          (P.app₂C esv (P.compC P.sndC.1 P.fstC.1).1 P.sndC.1).1).1
        refine ⟨(P.curryC h).1, fun {_ _ _ _ b} ⟨_, b₁, b₂, h₁, h₂, hr⟩ hb => ?_⟩
        obtain ⟨yy, hy₁, hy₂⟩ := hesv h₂ hb
        obtain ⟨b', hb₁, hb₂⟩ := heer h₁ hy₂
        let p := P.pair b₁ b₂
        exact ⟨b', (P.curryC h).2 (hr ▸ (P.app₂C eer _ _).2
          ((P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 p b) (P.fstC.2 b₁ b₂))
          ((P.app₂C esv _ P.sndC.1).2
            ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 p b) (P.sndC.2 b₁ b₂))
            (P.sndC.2 p b) hy₁) hb₁), hb₂⟩
      ext_right := G.ext_right
      single_val := G.single_val
      total := ⟨P.fstC.1, fun ⟨y, b₁, b₂, h₁, _, hr⟩ => ⟨y, b₁, hr ▸ P.fstC.2 b₁ b₂, h₁⟩⟩ }
  have hfac : rtMk P EG ≫ rtMk P MG = rtMk P G :=
    (rtMor_eq_of_le P (show G.Le (EG.comp MG) from
      ⟨(P.mkPairC (P.mkPairC P.idC.1 P.idC.1).1 P.idC.1).1, fun {z y b} hb =>
        ⟨P.pair (P.pair b b) b, (P.mkPairC _ P.idC.1).2
          ((P.mkPairC P.idC.1 P.idC.1).2 (P.idC.2 b) (P.idC.2 b)) (P.idC.2 b),
          z, P.pair b b, b, ⟨y, b, b, hb, hb, rfl⟩, hb, rfl⟩⟩)).symm
  have hmono : ∀ {W : RealizabilityTopos P} (h₁ h₂ : W ⟶ ⟨Im⟩),
      h₁ ≫ rtMk P MG = h₂ ≫ rtMk P MG → h₁ = h₂ := by
    intro ⟨W₀⟩ h₁ h₂ hm
    induction h₁ using Quotient.ind with | _ H₁ =>
    induction h₂ using Quotient.ind with | _ H₂ =>
    rcases (Quotient.exact hm).1 with ⟨ele, hele⟩
    rcases H₁.strict_right with ⟨esr, hesr⟩; rcases H₂.ext_right with ⟨eer, heer⟩
    let c1 := (P.compC P.fstC.1 esr).1
    let r0 := (P.compC ele (P.mkPairC P.idC.1 c1).1).1
    exact rtMor_eq_of_le P
      ⟨(P.app₂C eer (P.compC P.fstC.1 r0).1
        (P.mkPairC (P.compC P.sndC.1 r0).1 c1).1).1, fun {w z a} ha => by
        obtain ⟨_, hs₁, y, b₁, b₂, hb₁, _, rfl⟩ := hesr ha
        have hc : P.app c1 a = some b₁ := (P.compC P.fstC.1 esr).2 hs₁ (P.fstC.2 b₁ b₂)
        obtain ⟨_, hr₁, z', a₂, b', ha₂, hb', rfl⟩ := hele ⟨z, a, b₁, ha, hb₁, rfl⟩
        have hr : P.app r0 a = some (P.pair a₂ b') :=
          (P.compC ele _).2 ((P.mkPairC P.idC.1 c1).2 (P.idC.2 a) hc) hr₁
        obtain ⟨a', ha₁', ha₂'⟩ := heer ha₂ ⟨y, b', b₁, hb', hb₁, rfl⟩
        exact ⟨a', (P.app₂C eer _ _).2 ((P.compC P.fstC.1 r0).2 hr (P.fstC.2 a₂ b'))
          ((P.mkPairC _ c1).2 ((P.compC P.sndC.1 r0).2 hr (P.sndC.2 a₂ b')) hc) ha₁', ha₂'⟩⟩
  have hcoeq : ∀ {W : RealizabilityTopos P} (k₁ k₂ : W ⟶ ⟨Z⟩),
      k₁ ≫ rtMk P G = k₂ ≫ rtMk P G → k₁ ≫ rtMk P EG = k₂ ≫ rtMk P EG := fun k₁ k₂ hk =>
    hmono _ _ (by rw [Category.assoc, Category.assoc, hfac]; exact hk)
  let s : (⟨Y⟩ : RealizabilityTopos P) ⟶ ⟨Im⟩ := EffectiveEpi.desc (rtMk P G) (rtMk P EG) hcoeq
  let yObj : RealizabilityTopos P := ⟨Y⟩
  have hsec : s ≫ rtMk P MG = 𝟙 yObj :=
    (EffectiveEpi.uniq (rtMk P G) (rtMk P G) (fun _ _ h => h) (s ≫ rtMk P MG)
      (by rw [← Category.assoc, EffectiveEpi.fac, hfac])).trans
      (EffectiveEpi.uniq (rtMk P G) (rtMk P G) (fun _ _ h => h) (𝟙 yObj)
        (Category.comp_id _)).symm
  obtain ⟨S, hs_eq⟩ : ∃ S : FuncRel Y Im, rtMk P S = s := Quotient.inductionOn s fun S => ⟨S, rfl⟩
  rw [← hs_eq] at hsec
  rcases (Quotient.exact hsec.symm).1 with ⟨ele, hele⟩
  exact ⟨(P.compC P.sndC.1 ele).1, fun {y a} ha => by
    obtain ⟨_, h₁, z, u, b, _, hb, rfl⟩ := hele ha
    exact ⟨z, b, (P.compC P.sndC.1 ele).2 h₁ (P.sndC.2 u b), hb⟩⟩

/-- Every realizability topos `RealizabilityTopos P` is preregular: effective epimorphisms pull
back to effective epimorphisms. -/
private lemma preregular_realizabilityTopos : Preregular (RealizabilityTopos P) where
  exists_fac := by
    intro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ f g hg
    obtain ⟨F, rfl⟩ : ∃ F : FuncRel X Y, rtMk P F = f := Quotient.inductionOn f fun F => ⟨F, rfl⟩
    obtain ⟨G, rfl⟩ : ∃ G : FuncRel Z Y, rtMk P G = g := Quotient.inductionOn g fun G => ⟨G, rfl⟩
    rcases surj_of_effectiveEpi P (G := G) with ⟨es, hes⟩
    let W : RTObj P := partObj P (X.carrier × Z.carrier × Y.carrier) (fun p =>
      {r : A | ∃ a b c, a ∈ X.eqv p.1 p.1 ∧ b ∈ F.rel p.1 p.2.2 ∧
        c ∈ G.rel p.2.1 p.2.2 ∧ r = P.pair a (P.pair b c)})
    rcases G.strict_left with ⟨egsl, hegsl⟩
    let H : FuncRel W X := genTrackedRel P (X := W) (Y := X) (fun p => p.1)
      ⟨P.fstC.1, by
        rintro p q _ ⟨rfl, a, b, c, ha, _, _, rfl⟩
        exact ⟨a, P.fstC.2 a (P.pair b c), ha⟩⟩
    let I0 : FuncRel W Z := genTrackedRel P (X := W) (Y := Z) (fun p => p.2.1)
      ⟨(P.compC egsl (P.compC P.sndC.1 P.sndC.1).1).1, by
        rintro p q _ ⟨rfl, a, b, c, _, _, hc, rfl⟩
        obtain ⟨az, h₁, h₂⟩ := hegsl hc
        exact ⟨az, (P.compC egsl _).2 ((P.compC P.sndC.1 P.sndC.1).2
          (P.sndC.2 a _) (P.sndC.2 b c)) h₁, h₂⟩⟩
    have hH_surj : IsRealSurj P H := by
      rcases F.total with ⟨eft, heft⟩; rcases F.strict_right with ⟨efsr, hefsr⟩
      let c0 := (P.compC es (P.compC efsr eft).1).1
      let w0 := (P.mkPairC P.idC.1 (P.mkPairC eft c0).1).1
      refine ⟨(P.mkPairC w0 P.idC.1).1, fun {x a} ha => ?_⟩
      obtain ⟨y, b, hb₁, hb₂⟩ := heft ha
      obtain ⟨ay, hay₁, hay₂⟩ := hefsr hb₂
      obtain ⟨z, c, hc₁, hc₂⟩ := hes hay₂
      have hw : P.app w0 a = some (P.pair a (P.pair b c)) :=
        (P.mkPairC P.idC.1 _).2 (P.idC.2 a)
          ((P.mkPairC eft c0).2 hb₁ ((P.compC es _).2 ((P.compC efsr eft).2 hb₁ hay₁) hc₁))
      exact ⟨(x, z, y), P.pair (P.pair a (P.pair b c)) a,
        (P.mkPairC w0 P.idC.1).2 hw (P.idC.2 a),
        _, a, ⟨rfl, a, b, c, ha, hb₂, hc₂, rfl⟩, ha, rfl⟩
    have hcomm : rtMk P I0 ≫ rtMk P G = rtMk P H ≫ rtMk P F := by
      refine rtMor_eq_of_le P (le_of_tracks P ?_)
      let Idx := Σ' (p : W.carrier) (y' : Y.carrier) (r : A), r ∈ (I0.comp G).rel p y'
      refine tracks_exists P (κ := fun _ => Z.carrier × A × A × A × A × A)
        (Q := fun i k r => k.2.1 ∈ X.eqv i.1.1 i.1.1 ∧ k.2.2.1 ∈ F.rel i.1.1 i.1.2.2 ∧
          k.2.2.2.1 ∈ G.rel i.1.2.1 i.1.2.2 ∧ k.2.2.2.2.1 ∈ Z.eqv i.1.2.1 k.1 ∧
          k.2.2.2.2.2 ∈ G.rel k.1 i.2.1 ∧
          r = P.pair (P.pair (P.pair k.2.1 (P.pair k.2.2.1 k.2.2.2.1)) k.2.2.2.2.1) k.2.2.2.2.2)
        (tracks_mono P (tracks_id P (fun i : Idx => i.2.2.1)) fun i r hr => by
          rcases hr ▸ i.2.2.2 with
            ⟨z', _, d, ⟨_, az, ⟨_, a, b, c, ha, hb, hc, rfl⟩, haz, rfl⟩, hd, rfl⟩
          exact ⟨(z', a, b, c, az, d), ha, hb, hc, haz, hd, rfl⟩) ?_
      let Dom := Σ' (i : Idx) (k : Z.carrier × A × A × A × A × A) (r : A),
        k.2.1 ∈ X.eqv i.1.1 i.1.1 ∧ k.2.2.1 ∈ F.rel i.1.1 i.1.2.2 ∧
          k.2.2.2.1 ∈ G.rel i.1.2.1 i.1.2.2 ∧ k.2.2.2.2.1 ∈ Z.eqv i.1.2.1 k.1 ∧
          k.2.2.2.2.2 ∈ G.rel k.1 i.2.1 ∧
          r = P.pair (P.pair (P.pair k.2.1 (P.pair k.2.2.1 k.2.2.2.1)) k.2.2.2.2.1) k.2.2.2.2.2
      have htop : Tracks P (fun q : Dom => q.2.2.1)
          (fun q s => s = P.pair (P.pair (P.pair q.2.1.2.1 (P.pair q.2.1.2.2.1 q.2.1.2.2.2.1))
            q.2.1.2.2.2.2.1) q.2.1.2.2.2.2.2) :=
        tracks_mono P (tracks_id P _) fun q _ h => h.trans q.2.2.2.2.2.2.2.2
      have h1 : Tracks P (fun q : Dom => q.2.2.1)
          (fun q s => s = P.pair (P.pair q.2.1.2.1 (P.pair q.2.1.2.2.1 q.2.1.2.2.2.1))
            q.2.1.2.2.2.2.1) := tracks_fst P htop fun _ => rfl
      have hw : Tracks P (fun q : Dom => q.2.2.1)
          (fun q s => s = P.pair q.2.1.2.1 (P.pair q.2.1.2.2.1 q.2.1.2.2.2.1)) :=
        tracks_fst P h1 fun _ => rfl
      have hbc : Tracks P (fun q : Dom => q.2.2.1)
          (fun q s => s = P.pair q.2.1.2.2.1 q.2.1.2.2.2.1) := tracks_snd P hw fun _ => rfl
      have ha : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ X.eqv q.1.1.1 q.1.1.1) :=
        tracks_fst P hw fun q => q.2.2.2.1
      have hb : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ F.rel q.1.1.1 q.1.1.2.2) :=
        tracks_fst P hbc fun q => q.2.2.2.2.1
      have hc : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ G.rel q.1.1.2.1 q.1.1.2.2) :=
        tracks_snd P hbc fun q => q.2.2.2.2.2.1
      have haz : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ Z.eqv q.1.1.2.1 q.2.1.1) :=
        tracks_snd P h1 fun q => q.2.2.2.2.2.2.1
      have hd : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ G.rel q.2.1.1 q.1.2.1) :=
        tracks_snd P htop fun q => q.2.2.2.2.2.2.2.1
      have hyy := tracks_sv P G hc (tracks_el P G haz hd)
      have hweq : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ W.eqv q.1.1 q.1.1) :=
        tracks_mono P hw fun q _ h =>
          ⟨rfl, _, _, _, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, h⟩
      exact tracks_mono P (tracks_pair P (tracks_pair P hweq ha) (tracks_er P F hb hyy))
        fun q _ ⟨u, v, hu, hv, h⟩ => ⟨q.1.1.1, u, v, hu, hv, h⟩
    exact ⟨⟨W⟩, rtMk P H, effectiveEpi_of_surj P hH_surj, rtMk P I0, hcomm⟩

/-- The discrete covering morphism `coverMor P I : Q ⟶ X` covers `X` in the regular topology. -/
private lemma coverMor_mem_regular (I : Type u) [Preregular (RealizabilityTopos P)] :
    Sieve.ofArrows (fun _ : Unit => (⟨coverObj P I⟩ : RealizabilityTopos P))
      (fun _ => coverMor P I) ∈
      (regularTopology (RealizabilityTopos P)) ⟨spaceObj P I⟩ :=
  Coverage.Saturate.of _ _ ⟨⟨coverObj P I⟩, coverMor P I, rfl,
    effectiveEpi_of_surj P ⟨(P.k1 (num P 0)).1, fun {v a} _ =>
      ⟨v, num P 0, (P.k1 (num P 0)).2.2 a, spaceObj_refl P v⟩⟩⟩

/-- Holonomy morphism `Y ⟶ G` attached to any pair `f₁, f₂ : Y ⟶ Q` with `f₁ ≫ q = f₂ ≫ q`. -/
private noncomputable def holRel {I : Type u} [LinearOrder I] {Y : RTObj P}
    (F₁ F₂ : FuncRel Y (coverObj P I)) : FuncRel Y (grpObj P) where
  rel y m := {r : A | ∃ v₁ v₂ a₁ a₂ b, a₁ ∈ F₁.rel y v₁ ∧ a₂ ∈ F₂.rel y v₂ ∧
    b ∈ (grpObj P).eqv ⟨sympForm v₁ v₂⟩ m ∧ r = P.pair (P.pair a₁ a₂) b}
  strict_left :=
    let ⟨e, he⟩ := F₁.strict_left
    ⟨(P.compC e (P.compC P.fstC.1 P.fstC.1).1).1,
      fun ⟨_, _, a₁, a₂, b, ha₁, _, _, hr⟩ =>
        let ⟨c, hc₁, hc₂⟩ := he ha₁
        ⟨c, hr ▸ (P.compC e _).2 ((P.compC P.fstC.1 P.fstC.1).2
          (P.fstC.2 (P.pair a₁ a₂) b) (P.fstC.2 a₁ a₂)) hc₁, hc₂⟩⟩
  strict_right := ⟨(P.k1 (num P 0)).1, fun {_ m r} _ =>
    ⟨num P 0, (P.k1 _).2.2 r, grpObj_refl P m⟩⟩
  ext_left := by
    rcases F₁.ext_left with ⟨e₁, he₁⟩; rcases F₂.ext_left with ⟨e₂, he₂⟩
    let ff1 := (P.compC P.fstC.1 (P.compC P.fstC.1 P.sndC.1).1).1
    let sf1 := (P.compC P.sndC.1 (P.compC P.fstC.1 P.sndC.1).1).1
    let h := (P.mkPairC (P.mkPairC (P.app₂C e₁ P.fstC.1 ff1).1 (P.app₂C e₂ P.fstC.1 sf1).1).1
      (P.compC P.sndC.1 P.sndC.1).1).1
    refine ⟨(P.curryC h).1, fun {_ _ _ u _} hu ⟨v₁, v₂, a₁, a₂, b, ha₁, ha₂, hb, hr⟩ => ?_⟩
    obtain ⟨a₁', h₁₁, h₁₂⟩ := he₁ hu ha₁
    obtain ⟨a₂', h₂₁, h₂₂⟩ := he₂ hu ha₂
    let p := P.pair (P.pair a₁ a₂) b
    refine ⟨P.pair (P.pair a₁' a₂') b, (P.curryC h).2 (hr ▸ (P.mkPairC _ _).2
      ((P.mkPairC _ _).2
        ((P.app₂C e₁ P.fstC.1 ff1).2 (P.fstC.2 u p)
          ((P.compC P.fstC.1 _).2 ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 u p)
            (P.fstC.2 _ b)) (P.fstC.2 a₁ a₂)) h₁₁)
        ((P.app₂C e₂ P.fstC.1 sf1).2 (P.fstC.2 u p)
          ((P.compC P.sndC.1 _).2 ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 u p)
            (P.fstC.2 _ b)) (P.sndC.2 a₁ a₂)) h₂₁))
      ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 u p) (P.sndC.2 _ b))),
      v₁, v₂, a₁', a₂', b, h₁₂, h₂₂, hb, rfl⟩
  ext_right := by
    let h := (P.mkPairC (P.compC P.fstC.1 P.fstC.1).1
      (P.app₂C (addC P) (P.compC P.sndC.1 P.fstC.1).1 P.sndC.1).1).1
    refine ⟨(P.curryC h).1,
      fun {_ m m' _ _} ⟨v₁, v₂, a₁, a₂, _, ha₁, ha₂, ⟨d₁, hd₁, hb₁⟩, hr⟩ ⟨d₂, hd₂, hb₂⟩ => ?_⟩
    subst hb₁ hb₂
    let p := P.pair (P.pair a₁ a₂) (num P d₁)
    refine ⟨P.pair (P.pair a₁ a₂) (num P (d₁ + d₂)), (P.curryC h).2 (hr ▸ (P.mkPairC _ _).2
      ((P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 p (num P d₂))
        (P.fstC.2 (P.pair a₁ a₂) (num P d₁)))
      ((P.app₂C (addC P) _ P.sndC.1).2
        ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 p (num P d₂))
          (P.sndC.2 (P.pair a₁ a₂) (num P d₁)))
        (P.sndC.2 p (num P d₂)) (addC_num P d₁ d₂))),
      v₁, v₂, a₁, a₂, num P (d₁ + d₂), ha₁, ha₂, ⟨d₁ + d₂, ?_, rfl⟩, rfl⟩
    have heq : sympForm v₁ v₂ - m'.down = (sympForm v₁ v₂ - m.down) + (m.down - m'.down) := by
      ring
    dsimp only at hd₁ hd₂ ⊢; rw [heq]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hd₁ hd₂)
  single_val := by
    rcases F₁.single_val with ⟨e₁, he₁⟩; rcases F₂.single_val with ⟨e₂, he₂⟩
    let e := (P.curryC (P.app₂C (addC P) (P.compC P.sndC.1 P.fstC.1).1
      (P.compC P.sndC.1 P.sndC.1).1).1).1
    refine ⟨e, fun {_ m₁ m₂ _ _} ⟨v₁, v₂, a₁, a₂, b₁, ha₁, ha₂, hb₁, hr₁⟩
        ⟨v₁', v₂', a₁', a₂', b₂, ha₁', ha₂', hb₂, hr₂⟩ => ?_⟩
    obtain ⟨_, _, hvv₁, _⟩ := he₁ ha₁ ha₁'
    obtain ⟨_, _, hvv₂, _⟩ := he₂ ha₂ ha₂'
    cases hvv₁; cases hvv₂
    rcases hb₁ with ⟨d₁, hd₁, rfl⟩; rcases hb₂ with ⟨d₂, hd₂, rfl⟩
    let p₁ := P.pair (P.pair a₁ a₂) (num P d₁)
    let p₂ := P.pair (P.pair a₁' a₂') (num P d₂)
    refine ⟨num P (d₁ + d₂), (P.curryC _).2 (hr₁ ▸ hr₂ ▸ (P.app₂C (addC P) _ _).2
      ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 p₁ p₂) (P.sndC.2 (P.pair a₁ a₂) (num P d₁)))
      ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 p₁ p₂) (P.sndC.2 (P.pair a₁' a₂') (num P d₂)))
      (addC_num P d₁ d₂)), d₁ + d₂, ?_, rfl⟩
    have h : m₁.down - m₂.down =
        (sympForm v₁ v₂ - m₂.down) - (sympForm v₁ v₂ - m₁.down) := by ring
    dsimp only at hd₁ hd₂ ⊢
    rw [h, Nat.add_comm d₁ d₂]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hd₂ hd₁)
  total :=
    let ⟨e₁, he₁⟩ := F₁.total; let ⟨e₂, he₂⟩ := F₂.total
    ⟨(P.mkPairC (P.mkPairC e₁ e₂).1 (P.k1 (num P 0)).1).1, fun ha =>
      let ⟨v₁, a₁, h₁₁, h₁₂⟩ := he₁ ha; let ⟨v₂, a₂, h₂₁, h₂₂⟩ := he₂ ha
      ⟨⟨sympForm v₁ v₂⟩, P.pair (P.pair a₁ a₂) (num P 0),
        (P.mkPairC _ _).2 ((P.mkPairC e₁ e₂).2 h₁₁ h₂₁) ((P.k1 _).2.2 _),
        v₁, v₂, a₁, a₂, num P 0, h₁₂, h₂₂, grpObj_refl P _, rfl⟩⟩

private noncomputable def holMor {I : Type u} [LinearOrder I] {Y : RealizabilityTopos P}
    (f₁ f₂ : Y ⟶ ⟨coverObj P I⟩) : Y ⟶ ⟨grpObj P⟩ :=
  Quotient.liftOn₂ f₁ f₂ (fun F₁ F₂ =>
      (rtMk P (X := Y.obj) (holRel P F₁ F₂) : Y ⟶ ⟨grpObj P⟩))
    fun F₁ F₂ G₁ G₂ h₁ h₂ => by
      rcases h₁.1 with ⟨e₁, he₁⟩; rcases h₂.1 with ⟨e₂, he₂⟩
      have hle : (holRel P F₁ F₂).Le (holRel P G₁ G₂) :=
        ⟨(P.mkPairC (P.mkPairC
          (P.compC e₁ (P.compC P.fstC.1 P.fstC.1).1).1
          (P.compC e₂ (P.compC P.sndC.1 P.fstC.1).1).1).1 P.sndC.1).1,
        fun ⟨v₁, v₂, a₁, a₂, b, ha₁, ha₂, hb, hr⟩ =>
          let ⟨a₁', h₁₁, h₁₂⟩ := he₁ ha₁; let ⟨a₂', h₂₁, h₂₂⟩ := he₂ ha₂
          ⟨P.pair (P.pair a₁' a₂') b, hr ▸ (P.mkPairC _ P.sndC.1).2
            ((P.mkPairC _ _).2
              ((P.compC e₁ _).2 ((P.compC P.fstC.1 P.fstC.1).2
                (P.fstC.2 _ b) (P.fstC.2 a₁ a₂)) h₁₁)
              ((P.compC e₂ _).2 ((P.compC P.sndC.1 P.fstC.1).2
                (P.fstC.2 _ b) (P.sndC.2 a₁ a₂)) h₂₁))
            (P.sndC.2 _ b), v₁, v₂, a₁', a₂', b, h₁₂, h₂₂, hb, rfl⟩⟩
      exact (rtMor_eq_of_le P (X := Y.obj) hle : (_ : Y ⟶ ⟨grpObj P⟩) = _)

private lemma holMor_precomp {I : Type u} [LinearOrder I] {Y' Y : RealizabilityTopos P}
    (g : Y' ⟶ Y) (f₁ f₂ : Y ⟶ ⟨coverObj P I⟩) :
    g ≫ holMor P f₁ f₂ = holMor P (g ≫ f₁) (g ≫ f₂) := by
  rcases Y' with ⟨Y'₀⟩; rcases Y with ⟨Y₀⟩
  induction g using Quotient.ind with | _ G =>
  induction f₁ using Quotient.ind with | _ F₁ =>
  induction f₂ using Quotient.ind with | _ F₂ =>
  refine rtMor_eq_of_le P (le_of_tracks P ?_)
  let Idx := Σ' (y' : Y'₀.carrier) (m : ULift.{u} ℤ) (r : A),
    r ∈ (G.comp (holRel P F₁ F₂)).rel y' m
  refine tracks_exists P (κ := fun _ => A × A × A × A)
    (Q := fun i k r => (∃ y v₁ v₂, k.1 ∈ G.rel i.1 y ∧ k.2.1 ∈ F₁.rel y v₁ ∧
      k.2.2.1 ∈ F₂.rel y v₂ ∧ k.2.2.2 ∈ (grpObj P).eqv ⟨sympForm v₁ v₂⟩ i.2.1) ∧
      r = P.pair k.1 (P.pair (P.pair k.2.1 k.2.2.1) k.2.2.2))
    (tracks_mono P (tracks_id P (fun i : Idx => i.2.2.1)) fun i r hr => by
      rcases hr ▸ i.2.2.2 with ⟨y, g₀, _, hg₀, ⟨v₁, v₂, a₁, a₂, b, ha₁, ha₂, hb, rfl⟩, rfl⟩
      exact ⟨(g₀, a₁, a₂, b), ⟨y, v₁, v₂, hg₀, ha₁, ha₂, hb⟩, rfl⟩) ?_
  let Dom := Σ' (i : Idx) (k : A × A × A × A) (r : A),
    (∃ y v₁ v₂, k.1 ∈ G.rel i.1 y ∧ k.2.1 ∈ F₁.rel y v₁ ∧ k.2.2.1 ∈ F₂.rel y v₂ ∧
      k.2.2.2 ∈ (grpObj P).eqv ⟨sympForm v₁ v₂⟩ i.2.1) ∧
      r = P.pair k.1 (P.pair (P.pair k.2.1 k.2.2.1) k.2.2.2)
  have htop : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => s = P.pair q.2.1.1 (P.pair (P.pair q.2.1.2.1 q.2.1.2.2.1) q.2.1.2.2.2)) :=
    tracks_mono P (tracks_id P _) fun q _ h => h.trans q.2.2.2.2
  have hrr : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => s = P.pair (P.pair q.2.1.2.1 q.2.1.2.2.1) q.2.1.2.2.2) :=
    tracks_snd P htop fun _ => rfl
  have haa : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => s = P.pair q.2.1.2.1 q.2.1.2.2.1) := tracks_fst P hrr fun _ => rfl
  have hg₀ : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s = q.2.1.1) :=
    tracks_fst P htop fun _ => rfl
  have hg₁ := tracks_pair P hg₀ (tracks_fst P haa fun _ => rfl)
  have hg₂ := tracks_pair P hg₀ (tracks_snd P haa fun _ => rfl)
  refine tracks_mono P (tracks_pair P (tracks_pair P hg₁ hg₂) (tracks_snd P hrr fun _ => rfl)) ?_
  rintro q _ ⟨_, b', ⟨_, _, ⟨g₁, a₁, hg₁', ha₁', rfl⟩, ⟨g₂, a₂, hg₂', ha₂', rfl⟩, rfl⟩, hb', rfl⟩
  subst hg₁' ha₁' hg₂' ha₂' hb'
  rcases q.2.2.2.1 with ⟨y, v₁, v₂, hgy, h₁, h₂, hb⟩
  exact ⟨v₁, v₂, _, _, q.2.1.2.2.2, ⟨y, _, _, hgy, h₁, rfl⟩, ⟨y, _, _, hgy, h₂, rfl⟩, hb, rfl⟩

private lemma holMor_self {I : Type u} [LinearOrder I] {Y : RealizabilityTopos P}
    (f : Y ⟶ ⟨coverObj P I⟩) : holMor P f f = toUnit P Y ≫ grpZero P := by
  rcases Y with ⟨Y₀⟩
  induction f using Quotient.ind with | _ F =>
  refine rtMor_eq_of_le P (le_of_tracks P ?_)
  let Idx := Σ' (y : Y₀.carrier) (m : ULift.{u} ℤ) (r : A), r ∈ (holRel P F F).rel y m
  rcases F.single_val with ⟨es, hes⟩
  refine tracks_exists P (κ := fun _ => A × A × A)
    (Q := fun i k r => (∃ v, k.1 ∈ F.rel i.1 v) ∧ k.2.2 ∈ (grpObj P).eqv ⟨0⟩ i.2.1 ∧
      r = P.pair (P.pair k.1 k.2.1) k.2.2)
    (tracks_mono P (tracks_id P (fun i : Idx => i.2.2.1)) fun i r hr => by
      rcases hr ▸ i.2.2.2 with ⟨v₁, v₂, a₁, a₂, b, ha₁, ha₂, hb, rfl⟩
      obtain ⟨_, _, hvv, _⟩ := hes ha₁ ha₂
      cases hvv
      have hs0 : sympForm (v₁ : I →₀ ℤ) v₁ = 0 := sympForm_self v₁
      have hb0 : b ∈ (grpObj P).eqv ⟨0⟩ i.2.1 := hs0 ▸ hb
      exact ⟨(a₁, a₂, b), ⟨v₁, ha₁⟩, hb0, rfl⟩) ?_
  let Dom := Σ' (i : Idx) (k : A × A × A) (r : A),
    (∃ v, k.1 ∈ F.rel i.1 v) ∧ k.2.2 ∈ (grpObj P).eqv ⟨0⟩ i.2.1 ∧
      r = P.pair (P.pair k.1 k.2.1) k.2.2
  have htop : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => s = P.pair (P.pair q.2.1.1 q.2.1.2.1) q.2.1.2.2) :=
    tracks_mono P (tracks_id P _) fun q _ h => h.trans q.2.2.2.2.2
  have ha₁ : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ Y₀.eqv q.1.1 q.1.1) :=
    tracks_app₁ P (tracks_fst P (tracks_fst P htop fun _ => rfl)
      (Q := fun q s => ∃ v, s ∈ F.rel q.1.1 v) fun q => q.2.2.2.1)
      (let ⟨e, he⟩ := F.strict_left; ⟨e, fun _ _ ⟨_, h⟩ => he h⟩)
  have hb := tracks_snd P htop fun q => q.2.2.2.2.1
  exact tracks_mono P (tracks_pair P ha₁ hb) fun _ _ ⟨u, b, hu, hb', h⟩ =>
    ⟨⟨PUnit.unit⟩, u, b, hu, hb', h⟩

private lemma holMor_cocycle {I : Type u} [LinearOrder I] {Y : RealizabilityTopos P}
    {f₁ f₂ f₃ : Y ⟶ ⟨coverObj P I⟩} (h₁₂ : f₁ ≫ coverMor P I = f₂ ≫ coverMor P I)
    (h₂₃ : f₂ ≫ coverMor P I = f₃ ≫ coverMor P I) :
    (grpPair_isPullback P).lift (holMor P f₁ f₂) (holMor P f₂ f₃) (toUnit_unique P _ _) ≫
      grpAdd P = holMor P f₁ f₃ := by
  rcases Y with ⟨Y₀⟩
  induction f₁ using Quotient.ind with | _ F₁ =>
  induction f₂ using Quotient.ind with | _ F₂ =>
  induction f₃ using Quotient.ind with | _ F₃ =>
  have l1_bound : ∀ {G₁ G₂ : FuncRel Y₀ (coverObj P I)},
      rtMk P G₁ ≫ coverMor P I = rtMk P G₂ ≫ coverMor P I →
      ∃ e : A, ∀ {y : Y₀.carrier} {v₁ v₂ : I →₀ ℤ} {a₁ a₂ : A},
        a₁ ∈ G₁.rel y v₁ → a₂ ∈ G₂.rel y v₂ →
        ∃ d : ℕ, l1Norm (v₂ - v₁) ≤ d ∧ P.app e a₁ = some (num P d) := fun {G₁ G₂} h => by
    let Qrel := discMapRel P (Y := spaceObj P I) (spaceObj_refl P) (id : (I →₀ ℤ) → (I →₀ ℤ))
    rcases (Quotient.exact h).1 with ⟨e, he⟩
    rcases G₂.single_val with ⟨es, hes⟩
    refine ⟨(P.compC P.sndC.1 (P.compC e (P.mkPairC P.idC.1 (P.k1 (num P 0)).1).1).1).1,
      fun {y v₁ v₂ a₁ a₂} ha₁ ha₂ => ?_⟩
    have hp : P.pair a₁ (num P 0) ∈ (G₁.comp Qrel).rel y v₁ :=
      ⟨v₁, a₁, num P 0, ha₁, spaceObj_refl P v₁, rfl⟩
    obtain ⟨_, hr₁, v₂', a₂', _, ha₂', ⟨d, hd, rfl⟩, rfl⟩ := he hp
    obtain ⟨_, _, hvv, _⟩ := hes ha₂ ha₂'
    cases hvv
    exact ⟨d, by rwa [l1Norm_sub_comm], (P.compC P.sndC.1 _).2
      ((P.compC e _).2 ((P.mkPairC P.idC.1 _).2 (P.idC.2 a₁) ((P.k1 _).2.2 a₁)) hr₁)
      (P.sndC.2 a₂' (num P d))⟩
  obtain ⟨e₁₂, he₁₂⟩ := l1_bound h₁₂
  obtain ⟨e₂₃, he₂₃⟩ := l1_bound h₂₃
  change (grpPair_isPullback P).lift (rtMk P (holRel P F₁ F₂)) (rtMk P (holRel P F₂ F₃)) _ ≫
      grpAdd P = rtMk P (holRel P F₁ F₃)
  rw [grpPairLift_eq]
  symm
  refine rtMor_eq_of_le P (le_of_tracks P ?_)
  let Idx := Σ' (y : Y₀.carrier) (m : ULift.{u} ℤ) (r : A), r ∈ (holRel P F₁ F₃).rel y m
  have hr : Tracks P (fun i : Idx => i.2.2.1)
      (fun i s => ∃ v₁ v₃ a₁ a₃ b, a₁ ∈ F₁.rel i.1 v₁ ∧ a₃ ∈ F₃.rel i.1 v₃ ∧
        b ∈ (grpObj P).eqv ⟨sympForm v₁ v₃⟩ i.2.1 ∧ s = P.pair (P.pair a₁ a₃) b) :=
    tracks_mono P (tracks_id P _) fun i _ h => h ▸ i.2.2.2
  have ha₁ : Tracks P (fun i : Idx => i.2.2.1) (fun i s => ∃ v₁, s ∈ F₁.rel i.1 v₁) :=
    tracks_app₁ P hr ⟨(P.compC P.fstC.1 P.fstC.1).1,
      fun _ _ ⟨v₁, _, a₁, a₃, b, h₁, _, _, h⟩ =>
        ⟨a₁, h ▸ (P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 _ b) (P.fstC.2 a₁ a₃), v₁, h₁⟩⟩
  have ha₂ : Tracks P (fun i : Idx => i.2.2.1) (fun i s => ∃ v₂, s ∈ F₂.rel i.1 v₂) :=
    tracks_tot P F₂ (tracks_app₁ P ha₁
      (let ⟨e, he⟩ := F₁.strict_left; ⟨e, fun _ _ ⟨_, h⟩ => he h⟩))
  refine tracks_exists P (κ := fun _ => (I →₀ ℤ) × (I →₀ ℤ) × (I →₀ ℤ))
    (Q := fun i v r => ∃ a₁ a₂ a₃ b, a₁ ∈ F₁.rel i.1 v.1 ∧ a₂ ∈ F₂.rel i.1 v.2.1 ∧
      a₃ ∈ F₃.rel i.1 v.2.2 ∧ b ∈ (grpObj P).eqv ⟨sympForm v.1 v.2.2⟩ i.2.1 ∧
      r = P.pair (P.pair (P.pair a₁ a₃) b) a₂)
    (tracks_mono P (tracks_pair P hr ha₂)
      fun _ _ ⟨_, a₂, ⟨v₁, v₃, a₁, a₃, b, h₁, h₃, hb, hr₁⟩, ⟨v₂, h₂⟩, hr₂⟩ =>
        ⟨(v₁, v₂, v₃), a₁, a₂, a₃, b, h₁, h₂, h₃, hb, hr₂.trans (by rw [hr₁])⟩) ?_
  let Dom := Σ' (i : Idx) (v : (I →₀ ℤ) × (I →₀ ℤ) × (I →₀ ℤ)) (r : A),
    ∃ a₁ a₂ a₃ b, a₁ ∈ F₁.rel i.1 v.1 ∧ a₂ ∈ F₂.rel i.1 v.2.1 ∧ a₃ ∈ F₃.rel i.1 v.2.2 ∧
      b ∈ (grpObj P).eqv ⟨sympForm v.1 v.2.2⟩ i.2.1 ∧
      r = P.pair (P.pair (P.pair a₁ a₃) b) a₂
  have hspec := fun q : Dom => q.2.2.2.choose_spec.choose_spec.choose_spec.choose_spec
  have htop : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => s = P.pair (P.pair
        (P.pair q.2.2.2.choose q.2.2.2.choose_spec.choose_spec.choose)
        q.2.2.2.choose_spec.choose_spec.choose_spec.choose)
        q.2.2.2.choose_spec.choose) :=
    tracks_mono P (tracks_id P _) fun q _ h => h.trans (hspec q).2.2.2.2
  have hL : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => s = P.pair
        (P.pair q.2.2.2.choose q.2.2.2.choose_spec.choose_spec.choose)
        q.2.2.2.choose_spec.choose_spec.choose_spec.choose) := tracks_fst P htop fun _ => rfl
  have hA₁ : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ F₁.rel q.1.1 q.2.1.1) :=
    tracks_fst P (tracks_fst P hL fun _ => rfl) fun q => (hspec q).1
  have hA₂ : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ F₂.rel q.1.1 q.2.1.2.1) :=
    tracks_snd P htop fun q => (hspec q).2.1
  have hA₃ : Tracks P (fun q : Dom => q.2.2.1) (fun q s => s ∈ F₃.rel q.1.1 q.2.1.2.2) :=
    tracks_snd P (tracks_fst P hL fun _ => rfl) fun q => (hspec q).2.2.1
  have hB : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => s ∈ (grpObj P).eqv ⟨sympForm q.2.1.1 q.2.1.2.2⟩ q.1.2.1) :=
    tracks_snd P hL fun q => (hspec q).2.2.2.1
  have hD₁ : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => ∃ d : ℕ, l1Norm (q.2.1.2.1 - q.2.1.1) ≤ d ∧ s = num P d) :=
    tracks_app₁ P hA₁ ⟨e₁₂, fun q _ h₁ =>
      let ⟨d, hd, he⟩ := he₁₂ h₁ (hspec q).2.1; ⟨num P d, he, d, hd, rfl⟩⟩
  have hD₂ : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => ∃ d : ℕ, l1Norm (q.2.1.2.2 - q.2.1.2.1) ≤ d ∧ s = num P d) :=
    tracks_app₁ P hA₂ ⟨e₂₃, fun q _ h₂ =>
      let ⟨d, hd, he⟩ := he₂₃ h₂ (hspec q).2.2.1; ⟨num P d, he, d, hd, rfl⟩⟩
  have hCoc : Tracks P (fun q : Dom => q.2.2.1)
      (fun q s => s ∈ (grpObj P).eqv
        ⟨sympForm q.2.1.1 q.2.1.2.1 + sympForm q.2.1.2.1 q.2.1.2.2⟩
        ⟨sympForm q.2.1.1 q.2.1.2.2⟩) :=
    tracks_app₂ P hD₁ hD₂ ⟨mulC P, fun q _ _ ⟨d₁, hd₁, he₁⟩ ⟨d₂, hd₂, he₂⟩ =>
      ⟨num P (d₁ * d₂), he₁ ▸ he₂ ▸ mulC_num P d₁ d₂, d₁ * d₂,
        (sympForm_cocycle_le q.2.1.1 q.2.1.2.1 q.2.1.2.2).trans (Nat.mul_le_mul hd₁ hd₂), rfl⟩⟩
  have hTot := tracks_trans P hCoc hB
  have hW₁ := tracks_pair P (tracks_pair P hA₁ hA₂) (tracks_const P _ (num P 0))
  have hW₂ := tracks_pair P (tracks_pair P hA₂ hA₃) (tracks_const P _ (num P 0))
  exact tracks_mono P (tracks_pair P (tracks_pair P hW₁ hW₂) hTot)
    fun q _ ⟨_, d, ⟨_, _, ⟨_, _, ⟨a₁, a₂, h₁, h₂, h₁₂⟩, hz₁, hw₁⟩,
        ⟨_, _, ⟨a₂', a₃, h₂', h₃, h₂₃⟩, hz₂, hw₂⟩, hww⟩, hd, hr'⟩ => by
      subst h₁₂ h₂₃ hz₁ hz₂ hw₁ hw₂ hww hr'
      exact ⟨(⟨sympForm q.2.1.1 q.2.1.2.1⟩, ⟨sympForm q.2.1.2.1 q.2.1.2.2⟩), _, d,
        ⟨_, _, ⟨q.2.1.1, q.2.1.2.1, a₁, a₂, num P 0, h₁, h₂, grpObj_refl P _, rfl⟩,
          ⟨q.2.1.2.1, q.2.1.2.2, a₂', a₃, num P 0, h₂', h₃, grpObj_refl P _, rfl⟩, rfl⟩,
        hd, rfl⟩

private lemma holMor_disc {I : Type u} [LinearOrder I] {α : Type u} (φ₁ φ₂ : α → I →₀ ℤ) :
    holMor P (discMap P (discObj_refl P) φ₁) (discMap P (discObj_refl P) φ₂) =
      discMap P (grpObj_refl P) (fun x : α => (⟨sympForm (φ₁ x) (φ₂ x)⟩ : ULift.{u} ℤ)) := by
  symm
  refine rtMor_eq_of_le P ⟨(P.mkPairC (P.k1 (P.pair (num P 0) (num P 0))).1 P.idC.1).1,
    fun {x _ b} hb => ⟨P.pair (P.pair (num P 0) (num P 0)) b,
      (P.mkPairC _ P.idC.1).2 ((P.k1 _).2.2 b) (P.idC.2 b),
      φ₁ x, φ₂ x, num P 0, num P 0, b, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hb, rfl⟩⟩

/-! ### Section 5: Externalization helpers, descent extraction, and unconditional disproof -/

private lemma extHom_ext {ℰ : Type u₁} [Category.{v₁} ℰ] {C : InternalCategory ℰ} {X : ℰ}
    {x y : ExtObj C X} {f g : x ⟶ y} (h : f.mor = g.mor) : f = g := by
  cases f; cases g; cases h; rfl

private lemma extHom_eqToHom_mor {ℰ : Type u₁} [Category.{v₁} ℰ] {C : InternalCategory ℰ}
    {X : ℰ} {x y : ExtObj C X} (h : x = y) : (eqToHom h).mor = x.hom ≫ C.idMor := by
  cases h; rfl

private lemma extHom_eqToHom_comp_mor {ℰ : Type u₁} [Category.{v₁} ℰ] {C : InternalCategory ℰ}
    {X : ℰ} {x' x y : ExtObj C X} (h : x' = x) (f : x ⟶ y) :
    (eqToHom h ≫ f).mor = f.mor := by
  cases h; exact congrArg ExtHom.mor (Category.id_comp f)

private lemma extHom_comp_eqToHom_mor {ℰ : Type u₁} [Category.{v₁} ℰ] {C : InternalCategory ℰ}
    {X : ℰ} {x y y' : ExtObj C X} (f : x ⟶ y) (h : y = y') :
    (f ≫ eqToHom h).mor = f.mor := by
  cases h; exact congrArg ExtHom.mor (Category.comp_id f)

private lemma mapComp'_app_eq_eqToHom {ℰ : Type u₁} [Category.{v₁} ℰ] (C : InternalCategory ℰ)
    {X Y Z : ℰ} (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X) (h : g ≫ f = gf)
    (c : ExtObj C X) :
    (((externalization C).toPseudofunctor'.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
      (by rw [← h]; rfl)).hom.toNatTrans.app c).mor = (gf ≫ c.hom) ≫ C.idMor ∧
    (((externalization C).toPseudofunctor'.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
      (by rw [← h]; rfl)).inv.toNatTrans.app c).mor = (g ≫ f ≫ c.hom) ≫ C.idMor := by
  have toNatIso_eq : ∀ {C₁ C₂ : Cat.{v₁, v₁}} {G₁ G₂ : C₁ ⟶ C₂} (he : G₁ = G₂) (x : C₁),
      (eqToIso he).hom.toNatTrans.app x =
        eqToHom (congrArg (fun H : C₁ ⟶ C₂ => H.toFunctor.obj x) he) ∧
      (eqToIso he).inv.toNatTrans.app x =
        eqToHom (congrArg (fun H : C₁ ⟶ C₂ => H.toFunctor.obj x) he.symm) := by
    rintro _ _ _ _ rfl _; exact ⟨rfl, rfl⟩
  subst h
  have hmc : (externalization C).toPseudofunctor'.mapComp' f.op.toLoc g.op.toLoc
      (f.op.toLoc ≫ g.op.toLoc) rfl =
      eqToIso ((externalization C).map_comp f.op g.op) := by
    rw [Pseudofunctor.mapComp'_eq_mapComp]
    exact Functor.toPseudofunctor'_mapComp (externalization C) f.op.toLoc g.op.toLoc
  have hni := toNatIso_eq ((externalization C).map_comp f.op g.op) c
  constructor
  · exact (congrArg (fun α => (α.hom.toNatTrans.app c).mor) hmc).trans
      ((congrArg ExtHom.mor hni.1).trans (extHom_eqToHom_mor _))
  · exact (congrArg (fun α => (α.inv.toNatTrans.app c).mor) hmc).trans
      ((congrArg ExtHom.mor hni.2).trans (extHom_eqToHom_mor _))

private lemma extHom_id_left_mor {ℰ : Type u₁} [Category.{v₁} ℰ] {C : InternalCategory ℰ}
    {X : ℰ} {x' x y : ExtObj C X} (u : x' ⟶ x) (f : x ⟶ y) (hu : u.mor = x.hom ≫ C.idMor) :
    (u ≫ f).mor = f.mor :=
  C.id_comp f.mor _
    ((C.composable.lift_fst _ _ _).trans (hu.trans
      ((congrArg (· ≫ C.idMor) f.mor_dom.symm).trans (Category.assoc f.mor C.dom C.idMor))))
    (C.composable.lift_snd _ _ _)

private lemma extHom_id_right_mor {ℰ : Type u₁} [Category.{v₁} ℰ] {C : InternalCategory ℰ}
    {X : ℰ} {x y y' : ExtObj C X} (f : x ⟶ y) (u : y ⟶ y') (hu : u.mor = y.hom ≫ C.idMor) :
    (f ≫ u).mor = f.mor :=
  C.comp_id f.mor _ (C.composable.lift_fst _ _ _)
    ((C.composable.lift_snd _ _ _).trans (hu.trans
      ((congrArg (· ≫ C.idMor) f.mor_cod.symm).trans (Category.assoc f.mor C.cod C.idMor))))

private noncomputable def bgUnit (Y : RealizabilityTopos P) : Y ⟶ (bgCat P).obj :=
  toUnit P Y

private lemma bgUnit_unique {Y : RealizabilityTopos P} (f g : Y ⟶ (bgCat P).obj) : f = g :=
  toUnit_unique P f g

/-- Pushforward symplectic descent datum for `S` along `coverMor P I : Q ⟶ X`. -/
private noncomputable def sympDescentData (I : Type u) [LinearOrder I]
    {S : InternalCategory (RealizabilityTopos P)} (F : InternalFunctor (bgCat P) S) :
    ((externalization S).toPseudofunctor').DescentData
      (fun _ : Unit => coverMor P I) where
  obj _ := ⟨bgUnit P ⟨coverObj P I⟩ ≫ F.onObj⟩
  hom Y _ _ _ f₁ f₂ _ _ :=
    let m : Y ⟶ (bgCat P).hom := holMor P f₁ f₂
    { mor := m ≫ F.onHom
      mor_dom := by
        rw [Category.assoc, F.map_dom, ← Category.assoc,
          bgUnit_unique P (m ≫ (bgCat P).dom) (f₁ ≫ bgUnit P ⟨coverObj P I⟩), Category.assoc]
        rfl
      mor_cod := by
        rw [Category.assoc, F.map_cod, ← Category.assoc,
          bgUnit_unique P (m ≫ (bgCat P).cod) (f₂ ≫ bgUnit P ⟨coverObj P I⟩), Category.assoc]
        rfl }
  pullHom_hom Y' Y g r r' hr _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
    apply extHom_ext
    let c₀ : ExtObj S ⟨coverObj P I⟩ := ⟨bgUnit P ⟨coverObj P I⟩ ≫ F.onObj⟩
    have hc₁ := mapComp'_app_eq_eqToHom S f₁ g gf₁ hgf₁ c₀
    have hc₂ := mapComp'_app_eq_eqToHom S f₂ g gf₂ hgf₂ c₀
    refine (extHom_id_left_mor _ _ (hc₁.1.trans (congrArg (· ≫ S.idMor)
      ((congrArg (· ≫ c₀.hom) hgf₁.symm).trans (Category.assoc g f₁ c₀.hom))))).trans ?_
    refine (extHom_id_right_mor _ _ hc₂.2).trans ?_
    exact (Category.assoc g (holMor P f₁ f₂ : Y ⟶ (bgCat P).hom) F.onHom).symm.trans
      (congrArg (fun k : Y' ⟶ (bgCat P).hom => k ≫ F.onHom)
        ((holMor_precomp P g f₁ f₂).trans (by rw [hgf₁, hgf₂])))
  hom_self Y _ _ g _ := by
    apply extHom_ext
    have h0 : (holMor P g g : Y ⟶ (bgCat P).hom) = bgUnit P Y ≫ (bgCat P).idMor :=
      holMor_self P g
    have h2 : bgUnit P Y = g ≫ bgUnit P ⟨coverObj P I⟩ := bgUnit_unique P _ _
    refine ((congrArg (fun k : Y ⟶ (bgCat P).hom => k ≫ F.onHom) h0).trans
      (Category.assoc (bgUnit P Y) (bgCat P).idMor F.onHom)).trans ?_
    rw [F.map_id, ← Category.assoc, h2]
    exact congrArg (· ≫ S.idMor) (Category.assoc g (bgUnit P ⟨coverObj P I⟩) F.onObj)
  hom_comp Y _ _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
    apply extHom_ext
    have h₁₂ : f₁ ≫ coverMor P I = f₂ ≫ coverMor P I := hf₁.trans hf₂.symm
    have h₂₃ : f₂ ≫ coverMor P I = f₃ ≫ coverMor P I := hf₂.trans hf₃.symm
    let u₀ : ExtObj (bgCat P) Y := ⟨toUnit P Y⟩
    let α₁₂ : u₀ ⟶ u₀ := ⟨holMor P f₁ f₂, toUnit_unique P _ _, toUnit_unique P _ _⟩
    let α₂₃ : u₀ ⟶ u₀ := ⟨holMor P f₂ f₃, toUnit_unique P _ _, toUnit_unique P _ _⟩
    have hm := congrArg ExtHom.mor ((mapExt F Y).map_comp α₁₂ α₂₃)
    have hbg : ExtHom.mor (α₁₂ ≫ α₂₃) = holMor P f₁ f₃ := holMor_cocycle P h₁₂ h₂₃
    have hmap : ExtHom.mor ((mapExt F Y).map α₁₂ ≫ (mapExt F Y).map α₂₃) =
        holMor P f₁ f₃ ≫ F.onHom := by
      rw [← hm]; exact congrArg (· ≫ F.onHom) hbg
    refine (congrArg (· ≫ S.comp) (S.composable.hom_ext ?_ ?_)).trans hmap
    · exact (S.composable.lift_fst _ _ _).trans (S.composable.lift_fst _ _ _).symm
    · exact (S.composable.lift_snd _ _ _).trans (S.composable.lift_snd _ _ _).symm

/-- Extract an integer map and fixed realizer from any morphism `⟨discObj P α⟩ ⟶ ⟨grpObj P⟩`. -/
private lemma extract_grp_fn {α : Type u}
    (m : (⟨discObj P α⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩) :
    ∃ (F : FuncRel (discObj P α) (grpObj P)) (w : A) (z : α → ℤ),
      rtMk P F = m ∧ ∀ x : α, w ∈ F.rel x ⟨z x⟩ := by
  induction m using Quotient.ind with | _ F =>
  rcases F.total with ⟨et, het⟩
  by_cases hne : Nonempty α
  · rcases hne with ⟨x₀⟩
    obtain ⟨_, w₀, hw₀, _⟩ := het (discObj_refl P x₀)
    have hall : ∀ x : α, ∃ zx : ℤ, w₀ ∈ F.rel x ⟨zx⟩ := fun x => by
      obtain ⟨⟨zx⟩, w, hw, hrel⟩ := het (discObj_refl P x)
      cases Option.some.inj (hw.symm.trans hw₀)
      exact ⟨zx, hrel⟩
    exact ⟨F, w₀, fun x => (hall x).choose, rfl, fun x => (hall x).choose_spec⟩
  · exact ⟨F, num P 0, fun _ => 0, rfl, fun x => absurd ⟨x⟩ hne⟩

/-- Uniform bound on `|z₁ x - z₂ x|` from equality of morphisms into `G` with fixed realizers. -/
private lemma bounded_diff_of_grp_eq {α : Type u} {F₁ F₂ : FuncRel (discObj P α) (grpObj P)}
    (heq : rtMk P F₁ = rtMk P F₂) {w₁ w₂ : A} {z₁ z₂ : α → ℤ}
    (h₁ : ∀ x : α, w₁ ∈ F₁.rel x ⟨z₁ x⟩) (h₂ : ∀ x : α, w₂ ∈ F₂.rel x ⟨z₂ x⟩) :
    ∃ K : ℕ, ∀ x : α, (z₁ x - z₂ x).natAbs ≤ K := by
  rcases (Quotient.exact heq).1 with ⟨e, he⟩
  rcases F₂.single_val with ⟨es, hes⟩
  by_cases hne : Nonempty α
  · rcases hne with ⟨x₀⟩
    obtain ⟨b₀, hb₀, hrel₀⟩ := he (h₁ x₀)
    obtain ⟨_, hc₀, K, _, rfl⟩ := hes hrel₀ (h₂ x₀)
    refine ⟨K, fun x => ?_⟩
    obtain ⟨b, hb, hrel⟩ := he (h₁ x)
    cases Option.some.inj (hb.symm.trans hb₀)
    obtain ⟨_, hc, d, hd, hnum⟩ := hes hrel (h₂ x)
    have hcd : num P K = num P d := (app₂_det P hc₀ hc).trans hnum
    cases num_injective P hcd
    exact hd
  · exact ⟨0, fun x => absurd ⟨x⟩ hne⟩

/-- No realizability topos over a PCA satisfies the axiom of stack completions (ASC) for its
regular topology. -/
theorem realizabilityTopos_not_satisfiesASC [Preregular (RealizabilityTopos P)] :
    ¬ SatisfiesASC (RealizabilityTopos P) := by
  intro hasc
  obtain ⟨S, F, hstack, hff, _⟩ := hasc (bgCat P)
  have : ((externalization S).toPseudofunctor').IsStack
      (regularTopology (RealizabilityTopos P)) := hstack
  let Y : Type u := S.obj.obj.carrier
  let I : Type u := IdxType Y
  let V : Type u := I →₀ ℤ
  let q : (⟨coverObj P I⟩ : RealizabilityTopos P) ⟶ ⟨spaceObj P I⟩ := coverMor P I
  let fCov : Unit → ((⟨coverObj P I⟩ : RealizabilityTopos P) ⟶ ⟨spaceObj P I⟩) :=
    fun _ => q
  have hcov : Sieve.ofArrows (fun _ : Unit => (⟨coverObj P I⟩ : RealizabilityTopos P))
      fCov ∈ (regularTopology (RealizabilityTopos P)) ⟨spaceObj P I⟩ :=
    coverMor_mem_regular P I
  have : (((externalization S).toPseudofunctor').toDescentData fCov).IsEquivalence :=
    ((externalization S).toPseudofunctor').isEquivalence_toDescentData fCov hcov
  let D := sympDescentData P I F
  let td := ((externalization S).toPseudofunctor').toDescentData fCov
  let gObj : ExtObj S ⟨spaceObj P I⟩ := td.objPreimage D
  let g : (⟨spaceObj P I⟩ : RealizabilityTopos P) ⟶ S.obj := gObj.hom
  let eIso : td.obj gObj ≅ D := td.objObjPreimageIso D
  let η : (⟨bgUnit P ⟨coverObj P I⟩ ≫ F.onObj⟩ : ExtObj S ⟨coverObj P I⟩) ⟶ ⟨q ≫ g⟩ :=
    eIso.inv.hom ()
  let ηi : (⟨q ≫ g⟩ : ExtObj S ⟨coverObj P I⟩) ⟶ ⟨bgUnit P ⟨coverObj P I⟩ ≫ F.onObj⟩ :=
    eIso.hom.hom ()
  have hηi_η : ExtHom.mor (ηi ≫ η) = (q ≫ g) ≫ S.idMor :=
    congrArg (fun φ => ExtHom.mor (φ.hom ())) eIso.hom_inv_id
  have hdesc_comm : ∀ {T : RealizabilityTopos P} (s₁ s₂ : T ⟶ ⟨coverObj P I⟩)
      (hs : s₁ ≫ q = s₂ ≫ q),
      S.composable.lift (s₁ ≫ η.mor) (s₂ ≫ ηi.mor) (by
        rw [Category.assoc, η.mor_cod, Category.assoc, ηi.mor_dom,
          ← Category.assoc s₁, ← Category.assoc s₂, hs]) ≫ S.comp =
      holMor P s₁ s₂ ≫ F.onHom := by
    intro T s₁ s₂ hs
    have hcomm := eIso.inv.comm (i₁ := ()) (i₂ := ())
      (s₁ ≫ q) s₁ s₂ rfl hs.symm
    have hcomm' := congrArg
      (· ≫ ((externalization S).toPseudofunctor'.map s₂.op.toLoc).toFunctor.map ηi) hcomm
    have hη_ηi : η ≫ ηi = 𝟙 _ := congrArg (fun φ => φ.hom ()) eIso.inv_hom_id
    have hcancel :
        ((externalization S).toPseudofunctor'.map s₂.op.toLoc).toFunctor.map η ≫
          ((externalization S).toPseudofunctor'.map s₂.op.toLoc).toFunctor.map ηi = 𝟙 _ :=
      (((externalization S).toPseudofunctor'.map s₂.op.toLoc).toFunctor.map_comp η ηi).symm.trans
        ((congrArg _ hη_ηi).trans (CategoryTheory.Functor.map_id _ _))
    have hcomm'' := hcomm'.trans ((Category.assoc _ _ _).trans
      ((congrArg _ hcancel).trans (Category.comp_id _)))
    have hof : ExtHom.mor ((td.obj gObj).hom (i₁ := ()) (i₂ := ())
        (s₁ ≫ q) s₁ s₂ rfl hs.symm) = (s₁ ≫ q ≫ g) ≫ S.idMor := by
      have hc₁ := mapComp'_app_eq_eqToHom S q s₁ (s₁ ≫ q) rfl gObj
      have hc₂ := mapComp'_app_eq_eqToHom S q s₂ (s₁ ≫ q) hs.symm gObj
      exact (extHom_id_left_mor _ _
          (hc₁.2.trans (congrArg (· ≫ S.idMor) (Category.assoc s₁ q g).symm))).trans
        (hc₂.1.trans (congrArg (· ≫ S.idMor) (Category.assoc s₁ q g)))
    have hw_sc : (s₁ ≫ η.mor) ≫ S.cod = (s₂ ≫ ηi.mor) ≫ S.dom := by
      rw [Category.assoc, η.mor_cod, Category.assoc, ηi.mor_dom,
        ← Category.assoc s₁, ← Category.assoc s₂, hs]
    have hlhs : ExtHom.mor
        ((((externalization S).toPseudofunctor'.map s₁.op.toLoc).toFunctor.map η ≫
          (td.obj gObj).hom (i₁ := ()) (i₂ := ()) (s₁ ≫ q) s₁ s₂ rfl hs.symm) ≫
          ((externalization S).toPseudofunctor'.map s₂.op.toLoc).toFunctor.map ηi) =
        S.composable.lift (s₁ ≫ η.mor) (s₂ ≫ ηi.mor) hw_sc ≫ S.comp := by
      have hmid : ExtHom.mor
          (((externalization S).toPseudofunctor'.map s₁.op.toLoc).toFunctor.map η ≫
            (td.obj gObj).hom (i₁ := ()) (i₂ := ())
              (s₁ ≫ q) s₁ s₂ rfl hs.symm) = s₁ ≫ η.mor :=
        extHom_id_right_mor _ _ hof
      refine congrArg (· ≫ S.comp) (S.composable.hom_ext ?_ ?_)
      · exact (S.composable.lift_fst _ _ _).trans
          (hmid.trans (S.composable.lift_fst _ _ _).symm)
      · exact (S.composable.lift_snd _ _ _).trans (S.composable.lift_snd _ _ _).symm
    exact hlhs.symm.trans (congrArg ExtHom.mor hcomm'')
  -- Extract uniform point map `y : V → Y` and fixed realizers `ey₀`, `b₁` from `g : X ⟶ S.obj`
  let Sobj : RTObj P := S.obj.obj
  let gMor : (⟨spaceObj P I⟩ : RealizabilityTopos P) ⟶ ⟨Sobj⟩ := g
  obtain ⟨Rg, hRg⟩ : ∃ Rg : FuncRel (spaceObj P I) Sobj, rtMk P Rg = gMor :=
    Quotient.inductionOn gMor fun R => ⟨R, rfl⟩
  rcases Rg.total with ⟨etg, hetg⟩
  obtain ⟨_, ag, hag₀, _⟩ := hetg (spaceObj_refl P (0 : V))
  have hy_all : ∀ v : V, ∃ t : Y, ag ∈ Rg.rel v t := fun v => by
    obtain ⟨t, a', ha', hrel⟩ := hetg (spaceObj_refl P v)
    cases Option.some.inj (ha'.symm.trans hag₀)
    exact ⟨t, hrel⟩
  let y : V → Y := fun v => (hy_all v).choose
  have hy : ∀ v : V, ag ∈ Rg.rel v (y v) := fun v => (hy_all v).choose_spec
  rcases Rg.strict_right with ⟨esrg, hesrg⟩
  obtain ⟨ey₀, hey₀_eq, _⟩ := hesrg (hy (0 : V))
  have hey₀ : ∀ v : V, ey₀ ∈ Sobj.eqv (y v) (y v) := fun v => by
    obtain ⟨e', he', hmem⟩ := hesrg (hy v)
    cases Option.some.inj (he'.symm.trans hey₀_eq)
    exact hmem
  rcases Rg.ext_left with ⟨eelg, heelg⟩
  rcases Rg.single_val with ⟨esvg, hesvg⟩
  have h1_0 : num P 1 ∈ (spaceObj P I).eqv (0 : V) (0 : V) :=
    ⟨1, by rw [sub_self, l1Norm_zero]; exact Nat.zero_le 1, rfl⟩
  obtain ⟨ag₁, hag₁, hrel₁⟩ := heelg h1_0 (hy (0 : V))
  obtain ⟨b₁, hb₁_eq, _⟩ := hesvg (hy (0 : V)) hrel₁
  have hb₁ : ∀ v₁ v₂ : V, l1Norm (v₂ - v₁) ≤ 1 → b₁ ∈ Sobj.eqv (y v₁) (y v₂) :=
    fun v₁ v₂ hl => by
      have h1 : num P 1 ∈ (spaceObj P I).eqv v₁ v₂ := ⟨1, hl, rfl⟩
      obtain ⟨a', ha', hrel'⟩ := heelg h1 (hy v₂)
      cases app₂_det P hag₁ ha'
      obtain ⟨b', hb', hmem⟩ := hesvg (hy v₁) hrel'
      cases app₂_det P hb₁_eq hb'
      exact hmem
  have disc_qg_eq : ∀ {α : Type u} (φ₁ φ₂ : α → V) (b : A),
      (∀ x : α, b ∈ Sobj.eqv (y (φ₁ x)) (y (φ₂ x))) →
      discMap P (discObj_refl P) φ₁ ≫ q ≫ g = discMap P (discObj_refl P) φ₂ ≫ q ≫ g := by
    intro α φ₁ φ₂ b hb
    change discMap P (Y := coverObj P I) (discObj_refl P) φ₁ ≫ q ≫ gMor =
      discMap P (Y := coverObj P I) (discObj_refl P) φ₂ ≫ q ≫ gMor
    rw [← hRg]
    have hcomp_eq : ∀ φ : α → V,
        (discMap P (discObj_refl P) φ ≫ q) ≫ rtMk P Rg =
          discMap P (spaceObj_refl P) φ ≫ rtMk P Rg := fun φ => by
      congr 1
      exact (trackedMor_comp P (X := discObj P α) (Y := coverObj P I) (Z := spaceObj P I)
          (discObj_refl P) (discObj_refl P) (spaceObj_refl P) φ id _ _).trans
        (trackedMor_eq P (X := discObj P α) (Y := spaceObj P I)
          (discObj_refl P) (spaceObj_refl P) (id ∘ φ) φ _ _ fun v => spaceObj_refl P (φ v))
    simp only [← Category.assoc, hcomp_eq]
    refine rtMor_eq_of_le P (le_of_tracks P ?_)
    let Idx := Σ' (x : α) (t : Sobj.carrier) (r : A),
      ∃ v d c, d ∈ (spaceObj P I).eqv (φ₁ x) v ∧ c ∈ Rg.rel v t ∧ r = P.pair d c
    have hpair : Tracks P (fun i : Idx => i.2.2.1)
        (fun i s => s = P.pair i.2.2.2.choose_spec.choose
          i.2.2.2.choose_spec.choose_spec.choose) :=
      tracks_mono P (tracks_id P _) fun i _ h =>
        h.trans i.2.2.2.choose_spec.choose_spec.choose_spec.2.2
    have hc₁ : Tracks P (fun i : Idx => i.2.2.1) (fun i s => s ∈ Rg.rel (φ₁ i.1) i.2.1) :=
      tracks_el P Rg
        (tracks_fst P hpair fun i => i.2.2.2.choose_spec.choose_spec.choose_spec.1)
        (tracks_snd P hpair fun i => i.2.2.2.choose_spec.choose_spec.choose_spec.2.1)
    have hyt : Tracks P (fun i : Idx => i.2.2.1) (fun i s => s ∈ Sobj.eqv (y (φ₁ i.1)) i.2.1) :=
      tracks_sv P Rg (tracks_mono P (tracks_const P _ ag) fun i _ h => h ▸ hy (φ₁ i.1)) hc₁
    have hyt₂ : Tracks P (fun i : Idx => i.2.2.1) (fun i s => s ∈ Sobj.eqv (y (φ₂ i.1)) i.2.1) :=
      tracks_trans P (tracks_sym P (tracks_mono P (tracks_const P _ b) fun i _ h => h ▸ hb i.1))
        hyt
    have hc₂ := tracks_er P Rg
      (tracks_mono P (tracks_const P _ ag) fun i _ h => h ▸ hy (φ₂ i.1)) hyt₂
    exact tracks_mono P (tracks_pair P (tracks_const P _ (num P 0)) hc₂)
      fun i _ ⟨z, c, hz, hc, h⟩ => ⟨φ₂ i.1, z, c, hz ▸ spaceObj_refl P (φ₂ i.1), hc, h⟩
  -- For every fixed realizer `b : A`, build the universal pair endomorphism and pull back to `G`
  let PairCar : A → Type u := fun b =>
    {p : V × V // b ∈ Sobj.eqv (y p.1) (y p.2)}
  let pairProj₁ : ∀ b : A, (⟨discObj P (PairCar b)⟩ : RealizabilityTopos P) ⟶ ⟨coverObj P I⟩ :=
    fun _ => discMap P (discObj_refl P) (fun p => p.1.1)
  let pairProj₂ : ∀ b : A, (⟨discObj P (PairCar b)⟩ : RealizabilityTopos P) ⟶ ⟨coverObj P I⟩ :=
    fun _ => discMap P (discObj_refl P) (fun p => p.1.2)
  have pairEq : ∀ b : A, pairProj₁ b ≫ q ≫ g = pairProj₂ b ≫ q ≫ g :=
    fun b => disc_qg_eq (fun p : PairCar b => p.1.1) (fun p : PairCar b => p.1.2) b fun p => p.2
  let pairObj : ∀ b : A, ExtObj S ⟨discObj P (PairCar b)⟩ :=
    fun b => ⟨bgUnit P ⟨discObj P (PairCar b)⟩ ≫ F.onObj⟩
  let pairEnd : ∀ b : A, pairObj b ⟶ pairObj b := fun b =>
    let m₁ : pairObj b ⟶ ⟨pairProj₁ b ≫ q ≫ g⟩ :=
      { mor := pairProj₁ b ≫ η.mor
        mor_dom := by
          change (pairProj₁ b ≫ η.mor) ≫ S.dom = bgUnit P ⟨discObj P (PairCar b)⟩ ≫ F.onObj
          rw [Category.assoc, η.mor_dom]
          change pairProj₁ b ≫ bgUnit P ⟨coverObj P I⟩ ≫ F.onObj = _
          rw [← Category.assoc]
          exact congrArg (· ≫ F.onObj) (bgUnit_unique P _ _)
        mor_cod := by rw [Category.assoc, η.mor_cod] }
    let m₂ : (⟨pairProj₁ b ≫ q ≫ g⟩ : ExtObj S ⟨discObj P (PairCar b)⟩) ⟶ pairObj b :=
      { mor := pairProj₂ b ≫ ηi.mor
        mor_dom := by rw [Category.assoc, ηi.mor_dom, pairEq b]
        mor_cod := by
          change (pairProj₂ b ≫ ηi.mor) ≫ S.cod = bgUnit P ⟨discObj P (PairCar b)⟩ ≫ F.onObj
          rw [Category.assoc, ηi.mor_cod]
          change pairProj₂ b ≫ bgUnit P ⟨coverObj P I⟩ ≫ F.onObj = _
          rw [← Category.assoc]
          exact congrArg (· ≫ F.onObj) (bgUnit_unique P _ _) }
    m₁ ≫ m₂
  have hζ_ex : ∀ b : A, ∃ ζ : (⟨discObj P (PairCar b)⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩,
      ζ ≫ F.onHom = (pairEnd b).mor := fun b => by
    obtain ⟨φ, hφ⟩ := (hff ⟨discObj P (PairCar b)⟩
      ⟨bgUnit P ⟨discObj P (PairCar b)⟩⟩ ⟨bgUnit P ⟨discObj P (PairCar b)⟩⟩).2 (pairEnd b)
    exact ⟨φ.mor, congrArg ExtHom.mor hφ⟩
  let ζ : ∀ b : A, (⟨discObj P (PairCar b)⟩ : RealizabilityTopos P) ⟶ ⟨grpObj P⟩ :=
    fun b => (hζ_ex b).choose
  have hζ : ∀ b : A, ζ b ≫ F.onHom = (pairEnd b).mor := fun b => (hζ_ex b).choose_spec
  let Fζ : ∀ b : A, FuncRel (discObj P (PairCar b)) (grpObj P) :=
    fun b => (extract_grp_fn P (ζ b)).choose
  let wζ : A → A := fun b => (extract_grp_fn P (ζ b)).choose_spec.choose
  let Z : ∀ b : A, PairCar b → ℤ :=
    fun b => (extract_grp_fn P (ζ b)).choose_spec.choose_spec.choose
  have hFζ : ∀ b : A, rtMk P (Fζ b) = ζ b :=
    fun b => (extract_grp_fn P (ζ b)).choose_spec.choose_spec.choose_spec.1
  have hwζ : ∀ (b : A) (p : PairCar b), wζ b ∈ (Fζ b).rel p ⟨Z b p⟩ :=
    fun b => (extract_grp_fn P (ζ b)).choose_spec.choose_spec.choose_spec.2
  have ff_inj : ∀ {T : RealizabilityTopos P} (m₁ m₂ : T ⟶ ⟨grpObj P⟩),
      m₁ ≫ F.onHom = m₂ ≫ F.onHom → m₁ = m₂ := fun {T} m₁ m₂ hm =>
    congrArg ExtHom.mor ((hff T ⟨toUnit P T⟩ ⟨toUnit P T⟩).1
      (extHom_ext (f := (mapExt F T).map ⟨m₁, toUnit_unique P _ _, toUnit_unique P _ _⟩)
        (g := (mapExt F T).map ⟨m₂, toUnit_unique P _ _, toUnit_unique P _ _⟩) hm))
  -- 1. Uniform three-point cocycle bound for `Z`
  have hZ_tri : ∀ b₁₂ b₂₃ b₁₃ : A, ∃ K : ℕ, ∀ (v₁ v₂ v₃ : V)
      (h₁₂ : b₁₂ ∈ Sobj.eqv (y v₁) (y v₂))
      (h₂₃ : b₂₃ ∈ Sobj.eqv (y v₂) (y v₃))
      (h₁₃ : b₁₃ ∈ Sobj.eqv (y v₁) (y v₃)),
      ((Z b₁₂ ⟨(v₁, v₂), h₁₂⟩ + Z b₂₃ ⟨(v₂, v₃), h₂₃⟩) - Z b₁₃ ⟨(v₁, v₃), h₁₃⟩).natAbs ≤ K := by
    intro b₁₂ b₂₃ b₁₃
    let Tri := {t : V × V × V //
      b₁₂ ∈ Sobj.eqv (y t.1) (y t.2.1) ∧
      b₂₃ ∈ Sobj.eqv (y t.2.1) (y t.2.2) ∧
      b₁₃ ∈ Sobj.eqv (y t.1) (y t.2.2)}
    let T : RealizabilityTopos P := ⟨discObj P Tri⟩
    let p₁₂ : T ⟶ ⟨discObj P (PairCar b₁₂)⟩ :=
      discMap P (discObj_refl P) fun t => ⟨(t.1.1, t.1.2.1), t.2.1⟩
    let p₂₃ : T ⟶ ⟨discObj P (PairCar b₂₃)⟩ :=
      discMap P (discObj_refl P) fun t => ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩
    let p₁₃ : T ⟶ ⟨discObj P (PairCar b₁₃)⟩ :=
      discMap P (discObj_refl P) fun t => ⟨(t.1.1, t.1.2.2), t.2.2.2⟩
    let π₁ : T ⟶ ⟨coverObj P I⟩ := discMap P (discObj_refl P) fun t => t.1.1
    let π₂ : T ⟶ ⟨coverObj P I⟩ := discMap P (discObj_refl P) fun t => t.1.2.1
    let π₃ : T ⟶ ⟨coverObj P I⟩ := discMap P (discObj_refl P) fun t => t.1.2.2
    have hπ : ∀ {β : Type u} (ψ₁ : Tri → β) (ψ₂ : β → V),
        discMap P (Y := discObj P β) (discObj_refl P) ψ₁ ≫
          discMap P (Y := coverObj P I) (discObj_refl P) ψ₂ =
          discMap P (Y := coverObj P I) (discObj_refl P) (fun t => ψ₂ (ψ₁ t)) := fun {β} ψ₁ ψ₂ =>
      (trackedMor_comp P (X := discObj P Tri) (Y := discObj P β) (Z := coverObj P I)
          (discObj_refl P) (discObj_refl P) (discObj_refl P) ψ₁ ψ₂ _ _).trans
        (trackedMor_eq P (X := discObj P Tri) (Y := coverObj P I)
          (discObj_refl P) (discObj_refl P) _ _ _ _ fun _ => ⟨rfl, rfl⟩)
    have hq₁₂ : π₁ ≫ q ≫ g = π₂ ≫ q ≫ g :=
      disc_qg_eq (fun t : Tri => t.1.1) (fun t : Tri => t.1.2.1) b₁₂ fun t => t.2.1
    have hq₂₃ : π₂ ≫ q ≫ g = π₃ ≫ q ≫ g :=
      disc_qg_eq (fun t : Tri => t.1.2.1) (fun t : Tri => t.1.2.2) b₂₃ fun t => t.2.2.1
    let s₀ : ExtObj S T := ⟨bgUnit P T ≫ F.onObj⟩
    let s₁Obj : ExtObj S T := ⟨π₁ ≫ q ≫ g⟩
    have hdom_u : ∀ π : T ⟶ ⟨coverObj P I⟩,
        (π ≫ η.mor) ≫ S.dom = bgUnit P T ≫ F.onObj := fun π =>
      (Category.assoc π η.mor S.dom).trans ((congrArg (π ≫ ·) η.mor_dom).trans
        ((Category.assoc π (bgUnit P ⟨coverObj P I⟩) F.onObj).symm.trans
          (congrArg (· ≫ F.onObj) (bgUnit_unique P _ _))))
    have hcod_u : ∀ π : T ⟶ ⟨coverObj P I⟩,
        (π ≫ ηi.mor) ≫ S.cod = bgUnit P T ≫ F.onObj := fun π =>
      (Category.assoc π ηi.mor S.cod).trans ((congrArg (π ≫ ·) ηi.mor_cod).trans
        ((Category.assoc π (bgUnit P ⟨coverObj P I⟩) F.onObj).symm.trans
          (congrArg (· ≫ F.onObj) (bgUnit_unique P _ _))))
    let a₁ : s₀ ⟶ s₁Obj := ⟨π₁ ≫ η.mor, hdom_u π₁, (Category.assoc π₁ η.mor S.cod).trans
      (congrArg (π₁ ≫ ·) η.mor_cod)⟩
    let bi₂ : s₁Obj ⟶ s₀ := ⟨π₂ ≫ ηi.mor, (Category.assoc π₂ ηi.mor S.dom).trans
      ((congrArg (π₂ ≫ ·) ηi.mor_dom).trans hq₁₂.symm), hcod_u π₂⟩
    let a₂ : s₀ ⟶ s₁Obj := ⟨π₂ ≫ η.mor, hdom_u π₂, (Category.assoc π₂ η.mor S.cod).trans
      ((congrArg (π₂ ≫ ·) η.mor_cod).trans hq₁₂.symm)⟩
    let bi₃ : s₁Obj ⟶ s₀ := ⟨π₃ ≫ ηi.mor, (Category.assoc π₃ ηi.mor S.dom).trans
      ((congrArg (π₃ ≫ ·) ηi.mor_dom).trans (hq₂₃.symm.trans hq₁₂.symm)), hcod_u π₃⟩
    have hbi₂_a₂ : bi₂ ≫ a₂ = 𝟙 s₁Obj := by
      apply extHom_ext
      have hpull : (bi₂ ≫ a₂).mor = π₂ ≫ (ηi ≫ η).mor :=
        ((congrArg (· ≫ S.comp) (S.composable.hom_ext
          ((S.composable.lift_fst _ _ _).trans
            ((Category.assoc π₂ _ S.fst).trans
              (congrArg (π₂ ≫ ·) (S.composable.lift_fst _ _ _))).symm)
          ((S.composable.lift_snd _ _ _).trans
            ((Category.assoc π₂ _ S.snd).trans
              (congrArg (π₂ ≫ ·) (S.composable.lift_snd _ _ _))).symm))).trans
          (Category.assoc π₂ _ S.comp))
      exact hpull.trans ((congrArg (π₂ ≫ ·) hηi_η).trans
        ((Category.assoc π₂ (q ≫ g) S.idMor).symm.trans
          (congrArg (· ≫ S.idMor) hq₁₂.symm)))
    have hcat : (a₁ ≫ bi₂) ≫ (a₂ ≫ bi₃) = a₁ ≫ bi₃ := by
      rw [Category.assoc, ← Category.assoc bi₂, hbi₂_a₂, Category.id_comp]
    have hpb_mor : ∀ (b : A) (p : T ⟶ ⟨discObj P (PairCar b)⟩)
        (e₁ : s₀ ⟶ s₁Obj) (e₂ : s₁Obj ⟶ s₀),
        e₁.mor = (p ≫ pairProj₁ b) ≫ η.mor → e₂.mor = (p ≫ pairProj₂ b) ≫ ηi.mor →
        p ≫ (pairEnd b).mor = (e₁ ≫ e₂).mor := fun b p e₁ e₂ he₁ he₂ =>
      (Category.assoc p _ S.comp).symm.trans
        (congrArg (· ≫ S.comp) (S.composable.hom_ext
          ((Category.assoc p _ S.fst).trans
            ((congrArg (p ≫ ·) (S.composable.lift_fst _ _ _)).trans
              ((Category.assoc p (pairProj₁ b) η.mor).symm.trans
                (he₁.symm.trans (S.composable.lift_fst _ _ _).symm))))
          ((Category.assoc p _ S.snd).trans
            ((congrArg (p ≫ ·) (S.composable.lift_snd _ _ _)).trans
              ((Category.assoc p (pairProj₂ b) ηi.mor).symm.trans
                (he₂.symm.trans (S.composable.lift_snd _ _ _).symm))))))
    have hm₁₂ : p₁₂ ≫ (pairEnd b₁₂).mor = (a₁ ≫ bi₂).mor :=
      hpb_mor b₁₂ p₁₂ a₁ bi₂
        (congrArg (· ≫ η.mor)
          (hπ (β := PairCar b₁₂) (fun t => ⟨(t.1.1, t.1.2.1), t.2.1⟩) (fun p => p.1.1)).symm)
        (congrArg (· ≫ ηi.mor)
          (hπ (β := PairCar b₁₂) (fun t => ⟨(t.1.1, t.1.2.1), t.2.1⟩) (fun p => p.1.2)).symm)
    have hm₂₃ : p₂₃ ≫ (pairEnd b₂₃).mor = (a₂ ≫ bi₃).mor :=
      hpb_mor b₂₃ p₂₃ a₂ bi₃
        (congrArg (· ≫ η.mor)
          (hπ (β := PairCar b₂₃) (fun t => ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩) (fun p => p.1.1)).symm)
        (congrArg (· ≫ ηi.mor)
          (hπ (β := PairCar b₂₃) (fun t => ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩) (fun p => p.1.2)).symm)
    have hm₁₃ : p₁₃ ≫ (pairEnd b₁₃).mor = (a₁ ≫ bi₃).mor :=
      hpb_mor b₁₃ p₁₃ a₁ bi₃
        (congrArg (· ≫ η.mor)
          (hπ (β := PairCar b₁₃) (fun t => ⟨(t.1.1, t.1.2.2), t.2.2.2⟩) (fun p => p.1.1)).symm)
        (congrArg (· ≫ ηi.mor)
          (hπ (β := PairCar b₁₃) (fun t => ⟨(t.1.1, t.1.2.2), t.2.2.2⟩) (fun p => p.1.2)).symm)
    have hsum_eq :
        (grpPair_isPullback P).lift (p₁₂ ≫ ζ b₁₂) (p₂₃ ≫ ζ b₂₃) (toUnit_unique P _ _) ≫
          grpAdd P = p₁₃ ≫ ζ b₁₃ := by
      apply ff_inj
      let uT : ExtObj (bgCat P) T := ⟨bgUnit P T⟩
      let φ₁₂ : uT ⟶ uT := ⟨p₁₂ ≫ ζ b₁₂, bgUnit_unique P _ _, bgUnit_unique P _ _⟩
      let φ₂₃ : uT ⟶ uT := ⟨p₂₃ ≫ ζ b₂₃, bgUnit_unique P _ _, bgUnit_unique P _ _⟩
      have hfc := congrArg ExtHom.mor ((mapExt F T).map_comp φ₁₂ φ₂₃)
      refine hfc.trans ?_
      have hcomp_s : (((mapExt F T).map φ₁₂) ≫ ((mapExt F T).map φ₂₃)).mor =
          ((a₁ ≫ bi₂) ≫ (a₂ ≫ bi₃)).mor := by
        refine congrArg (· ≫ S.comp) (S.composable.hom_ext ?_ ?_)
        · exact (S.composable.lift_fst _ _ _).trans
            (((Category.assoc p₁₂ (ζ b₁₂ : _ ⟶ (bgCat P).hom) F.onHom).trans
              ((congrArg (p₁₂ ≫ ·) (hζ b₁₂)).trans hm₁₂)).trans
              (S.composable.lift_fst _ _ _).symm)
        · exact (S.composable.lift_snd _ _ _).trans
            (((Category.assoc p₂₃ (ζ b₂₃ : _ ⟶ (bgCat P).hom) F.onHom).trans
              ((congrArg (p₂₃ ≫ ·) (hζ b₂₃)).trans hm₂₃)).trans
              (S.composable.lift_snd _ _ _).symm)
      refine hcomp_s.trans ((congrArg ExtHom.mor hcat).trans ?_)
      exact hm₁₃.symm.trans ((congrArg (p₁₃ ≫ ·) (hζ b₁₃).symm).trans
        (Category.assoc p₁₃ (ζ b₁₃ : _ ⟶ (bgCat P).hom) F.onHom).symm)
    simp only [← hFζ] at hsum_eq
    let R₁₂ : FuncRel (discObj P Tri) (grpObj P) :=
      (discMapRel P (Y := discObj P (PairCar b₁₂)) (discObj_refl P)
        (fun t : Tri => ⟨(t.1.1, t.1.2.1), t.2.1⟩)).comp (Fζ b₁₂)
    let R₂₃ : FuncRel (discObj P Tri) (grpObj P) :=
      (discMapRel P (Y := discObj P (PairCar b₂₃)) (discObj_refl P)
        (fun t : Tri => ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩)).comp (Fζ b₂₃)
    let R₁₃ : FuncRel (discObj P Tri) (grpObj P) :=
      (discMapRel P (Y := discObj P (PairCar b₁₃)) (discObj_refl P)
        (fun t : Tri => ⟨(t.1.1, t.1.2.2), t.2.2.2⟩)).comp (Fζ b₁₃)
    have hsum_mk : rtMk P ((grpPairLiftRel P R₁₂ R₂₃).comp (grpAddRel P)) = rtMk P R₁₃ :=
      (congrArg (· ≫ grpAdd P) (grpPairLift_eq P R₁₂ R₂₃)).symm.trans hsum_eq
    obtain ⟨K, hK⟩ := bounded_diff_of_grp_eq P hsum_mk
      (w₁ := P.pair (P.pair (P.pair (num P 0) (wζ b₁₂)) (P.pair (num P 0) (wζ b₂₃))) (num P 0))
      (w₂ := P.pair (num P 0) (wζ b₁₃))
      (z₁ := fun t : Tri => Z b₁₂ ⟨(t.1.1, t.1.2.1), t.2.1⟩ + Z b₂₃ ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩)
      (z₂ := fun t : Tri => Z b₁₃ ⟨(t.1.1, t.1.2.2), t.2.2.2⟩)
      (fun t => ⟨(⟨Z b₁₂ _⟩, ⟨Z b₂₃ _⟩), _, num P 0,
        ⟨_, _, ⟨_, num P 0, wζ b₁₂, ⟨rfl, rfl⟩, hwζ b₁₂ _, rfl⟩,
          ⟨_, num P 0, wζ b₂₃, ⟨rfl, rfl⟩, hwζ b₂₃ _, rfl⟩, rfl⟩, grpObj_refl P _, rfl⟩)
      (fun t => ⟨_, num P 0, wζ b₁₃, ⟨rfl, rfl⟩, hwζ b₁₃ _, rfl⟩)
    exact ⟨K, fun v₁ v₂ v₃ h₁₂ h₂₃ h₁₃ => hK ⟨(v₁, v₂, v₃), h₁₂, h₂₃, h₁₃⟩⟩
  -- 2. Uniform comparison `|sympForm v₁ v₂ - Z b₁ (v₁, v₂)| ≤ K_desc` on unit `l1` steps
  have hZ_desc : ∃ K : ℕ, ∀ (v₁ v₂ : V) (hl : l1Norm (v₂ - v₁) ≤ 1),
      (sympForm v₁ v₂ - Z b₁ ⟨(v₁, v₂), hb₁ v₁ v₂ hl⟩).natAbs ≤ K := by
    let Step := {p : V × V // l1Norm (p.2 - p.1) ≤ 1}
    let T : RealizabilityTopos P := ⟨discObj P Step⟩
    let s₁ : T ⟶ ⟨coverObj P I⟩ := discMap P (discObj_refl P) fun p => p.1.1
    let s₂ : T ⟶ ⟨coverObj P I⟩ := discMap P (discObj_refl P) fun p => p.1.2
    let ιP : T ⟶ ⟨discObj P (PairCar b₁)⟩ :=
      discMap P (discObj_refl P) fun p => ⟨p.1, hb₁ p.1.1 p.1.2 p.2⟩
    have hs : s₁ ≫ q = s₂ ≫ q := by
      refine (trackedMor_comp P (X := discObj P Step) (Y := coverObj P I) (Z := spaceObj P I)
        (discObj_refl P) (discObj_refl P) (spaceObj_refl P)
        (fun p : Step => p.1.1) id _ _).trans
        ((trackedMor_eq P (X := discObj P Step) (Y := spaceObj P I)
          (discObj_refl P) (spaceObj_refl P) _ (id ∘ fun p : Step => p.1.2) _ _
          (u := num P 1) fun p =>
            ⟨1, (l1Norm_sub_comm p.1.1 p.1.2).trans_le p.2, rfl⟩).trans
          (trackedMor_comp P (X := discObj P Step) (Y := coverObj P I) (Z := spaceObj P I)
            (discObj_refl P) (discObj_refl P) (spaceObj_refl P)
            (fun p : Step => p.1.2) id _ _).symm)
    have hι₁ : ιP ≫ pairProj₁ b₁ = s₁ :=
      (trackedMor_comp P (discObj_refl P) (discObj_refl P) (discObj_refl P) _ _ _ _).trans
        (trackedMor_eq P (X := discObj P Step) (Y := coverObj P I)
          (discObj_refl P) (discObj_refl P) _ _ _ _ fun _ => ⟨rfl, rfl⟩)
    have hι₂ : ιP ≫ pairProj₂ b₁ = s₂ :=
      (trackedMor_comp P (discObj_refl P) (discObj_refl P) (discObj_refl P) _ _ _ _).trans
        (trackedMor_eq P (X := discObj P Step) (Y := coverObj P I)
          (discObj_refl P) (discObj_refl P) _ _ _ _ fun _ => ⟨rfl, rfl⟩)
    have hmor_eq : discMap P (Y := grpObj P) (grpObj_refl P)
        (fun p : Step => ⟨sympForm p.1.1 p.1.2⟩) = ιP ≫ ζ b₁ := by
      rw [← holMor_disc P (fun p : Step => p.1.1) (fun p : Step => p.1.2)]
      apply ff_inj
      refine (hdesc_comm s₁ s₂ hs).symm.trans ?_
      refine ((congrArg (· ≫ S.comp) (S.composable.hom_ext ?_ ?_)).trans
        (Category.assoc ιP _ S.comp)).trans
        ((congrArg (ιP ≫ ·) (hζ b₁).symm).trans
          (Category.assoc ιP (ζ b₁ : _ ⟶ (bgCat P).hom) F.onHom).symm)
      · rw [S.composable.lift_fst, Category.assoc, S.composable.lift_fst, ← Category.assoc, hι₁]
      · rw [S.composable.lift_snd, Category.assoc, S.composable.lift_snd, ← Category.assoc, hι₂]
    rw [← hFζ] at hmor_eq
    obtain ⟨K, hK⟩ := bounded_diff_of_grp_eq P hmor_eq
      (w₁ := num P 0) (w₂ := P.pair (num P 0) (wζ b₁))
      (z₁ := fun p => sympForm p.1.1 p.1.2)
      (z₂ := fun p => Z b₁ ⟨p.1, hb₁ p.1.1 p.1.2 p.2⟩)
      (fun p => grpObj_refl P _)
      (fun p => ⟨_, num P 0, wζ b₁, ⟨rfl, rfl⟩, hwζ b₁ _, rfl⟩)
    exact ⟨K, fun v₁ v₂ hl => hK ⟨(v₁, v₂), hl⟩⟩
  -- 3. Assemble quasi-trivialization `(f, μ)` and contradict `not_quasi_trivial_sympForm`
  classical
  obtain ⟨Kself, hKself⟩ := hZ_tri ey₀ ey₀ ey₀
  obtain ⟨Kanti, hKanti⟩ := hZ_tri b₁ b₁ ey₀
  obtain ⟨K₁, hK₁⟩ := hZ_tri ey₀ b₁ b₁
  obtain ⟨K₂, hK₂⟩ := hZ_tri b₁ ey₀ b₁
  obtain ⟨Kdesc, hKdesc⟩ := hZ_desc
  let rep : ∀ t : Y, (∃ v : V, y v = t) → V := fun _ h => h.choose
  have hrep : ∀ (t : Y) (h : ∃ v : V, y v = t), y (rep t h) = t := fun _ h => h.choose_spec
  let f : V → ℤ := fun v =>
    Z ey₀ ⟨(rep (y v) ⟨v, rfl⟩, v), by rw [hrep]; exact hey₀ v⟩
  let RelY : Y → Y → Prop := fun t₁ t₂ =>
    (∃ v, y v = t₁) ∧ (∃ v, y v = t₂) ∧ b₁ ∈ Sobj.eqv (t₁) (t₂)
  let μ : Y → Y → ℤ := fun t₁ t₂ =>
    if h : RelY t₁ t₂ then
      Z b₁ ⟨(rep t₁ h.1, rep t₂ h.2.1), by rw [hrep, hrep]; exact h.2.2⟩
    else 0
  refine not_quasi_trivial_sympForm Y y RelY f μ (Kdesc + K₁ + K₂) (Kanti + Kself)
    (fun v₁ v₂ hl => ⟨⟨v₁, rfl⟩, ⟨v₂, rfl⟩, hb₁ v₁ v₂ hl⟩)
    (fun v₁ v₂ hl => ?_) (fun t₁ t₂ h₁₂ h₂₁ => ?_)
  · let r₁ := rep (y v₁) ⟨v₁, rfl⟩
    let r₂ := rep (y v₂) ⟨v₂, rfl⟩
    have hr₁ : y r₁ = y v₁ := hrep (y v₁) ⟨v₁, rfl⟩
    have hr₂ : y r₂ = y v₂ := hrep (y v₂) ⟨v₂, rfl⟩
    have hb₁₂ : b₁ ∈ Sobj.eqv (y v₁) (y v₂) := hb₁ v₁ v₂ hl
    have hrel : RelY (y v₁) (y v₂) := ⟨⟨v₁, rfl⟩, ⟨v₂, rfl⟩, hb₁₂⟩
    have hμ_eq : μ (y v₁) (y v₂) =
        Z b₁ ⟨(r₁, r₂), by rw [hr₁, hr₂]; exact hb₁₂⟩ := dif_pos hrel
    have ha := hKdesc v₁ v₂ hl
    have hb := hK₁ r₁ v₁ v₂ (by rw [hr₁]; exact hey₀ v₁) hb₁₂ (by rw [hr₁]; exact hb₁₂)
    have hc := hK₂ r₁ r₂ v₂ (by rw [hr₁, hr₂]; exact hb₁₂)
      (by rw [hr₂]; exact hey₀ v₂) (by rw [hr₁]; exact hb₁₂)
    change (f v₁ + Z b₁ ⟨(v₁, v₂), hb₁₂⟩ - _).natAbs ≤ K₁ at hb
    rw [← hμ_eq] at hc
    change (μ (y v₁) (y v₂) + f v₂ - _).natAbs ≤ K₂ at hc
    have hdecomp : sympForm v₁ v₂ - (f v₂ - f v₁) - μ (y v₁) (y v₂) =
        (sympForm v₁ v₂ - Z b₁ ⟨(v₁, v₂), hb₁₂⟩) +
          ((f v₁ + Z b₁ ⟨(v₁, v₂), hb₁₂⟩ - Z b₁ ⟨(r₁, v₂), by rw [hr₁]; exact hb₁₂⟩) -
            (μ (y v₁) (y v₂) + f v₂ - Z b₁ ⟨(r₁, v₂), by rw [hr₁]; exact hb₁₂⟩)) := by ring
    rw [hdecomp]
    have ht₁ := Int.natAbs_add_le (sympForm v₁ v₂ - Z b₁ ⟨(v₁, v₂), hb₁₂⟩)
      ((f v₁ + Z b₁ ⟨(v₁, v₂), hb₁₂⟩ - Z b₁ ⟨(r₁, v₂), by rw [hr₁]; exact hb₁₂⟩) -
        (μ (y v₁) (y v₂) + f v₂ - Z b₁ ⟨(r₁, v₂), by rw [hr₁]; exact hb₁₂⟩))
    have ht₂ := Int.natAbs_sub_le
      (f v₁ + Z b₁ ⟨(v₁, v₂), hb₁₂⟩ - Z b₁ ⟨(r₁, v₂), by rw [hr₁]; exact hb₁₂⟩)
      (μ (y v₁) (y v₂) + f v₂ - Z b₁ ⟨(r₁, v₂), by rw [hr₁]; exact hb₁₂⟩)
    omega
  · have hμ₁ : μ t₁ t₂ = Z b₁ ⟨(rep t₁ h₁₂.1, rep t₂ h₁₂.2.1),
        by rw [hrep, hrep]; exact h₁₂.2.2⟩ := dif_pos h₁₂
    have hμ₂ : μ t₂ t₁ = Z b₁ ⟨(rep t₂ h₂₁.1, rep t₁ h₂₁.2.1),
        by rw [hrep, hrep]; exact h₂₁.2.2⟩ := dif_pos h₂₁
    let r₁ := rep t₁ h₁₂.1
    let r₂ := rep t₂ h₁₂.2.1
    have hr₁ : y r₁ = t₁ := hrep t₁ h₁₂.1
    have h0 : ey₀ ∈ Sobj.eqv (y r₁) (y r₁) := hey₀ r₁
    have hs := hKself r₁ r₁ r₁ h0 h0 h0
    have hss : Z ey₀ ⟨(r₁, r₁), h0⟩ + Z ey₀ ⟨(r₁, r₁), h0⟩ - Z ey₀ ⟨(r₁, r₁), h0⟩ =
        Z ey₀ ⟨(r₁, r₁), h0⟩ := by ring
    rw [hss] at hs
    have ha := hKanti r₁ r₂ r₁
      (by rw [hr₁, hrep]; exact h₁₂.2.2) (by rw [hrep, hr₁]; exact h₂₁.2.2) h0
    rw [hμ₁, hμ₂]
    have hsum : Z b₁ ⟨(r₁, r₂), by rw [hr₁, hrep]; exact h₁₂.2.2⟩ +
        Z b₁ ⟨(r₂, r₁), by rw [hrep, hr₁]; exact h₂₁.2.2⟩ =
        (Z b₁ ⟨(r₁, r₂), by rw [hr₁, hrep]; exact h₁₂.2.2⟩ +
          Z b₁ ⟨(r₂, r₁), by rw [hrep, hr₁]; exact h₂₁.2.2⟩ - Z ey₀ ⟨(r₁, r₁), h0⟩) +
        Z ey₀ ⟨(r₁, r₁), h0⟩ := by ring
    rw [hsum]
    have ht := Int.natAbs_add_le
      (Z b₁ ⟨(r₁, r₂), by rw [hr₁, hrep]; exact h₁₂.2.2⟩ +
        Z b₁ ⟨(r₂, r₁), by rw [hrep, hr₁]; exact h₂₁.2.2⟩ - Z ey₀ ⟨(r₁, r₁), h0⟩)
      (Z ey₀ ⟨(r₁, r₁), h0⟩)
    omega

end Realizability

end MO393526

/-- Disproof of MathOverflow 393526: every realizability topos is preregular, and no realizability
topos (in particular Hyland's effective topos over Kleene's first algebra) satisfies the axiom of
stack completions (ASC) for the regular topology. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393526.main) := fun h =>
  have : Preregular (RealizabilityTopos MO393526.kleenePCA) :=
    MO393526.preregular_realizabilityTopos MO393526.kleenePCA
  MO393526.realizabilityTopos_not_satisfiesASC MO393526.kleenePCA
    (h (ULift ℕ) MO393526.kleenePCA)
