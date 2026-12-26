import OMAStatements.S_mo_377207
import Mathlib

open OMA.S_mo_377207

namespace OMA.P_mo_377207

abbrev SLinOrd := OMA.S_mo_377207.LinOrd

/-!
Proof of MathOverflow 377207 (Zero-sharp and sets of indiscernibles).
-/

lemma evalTerm_renameTerm {L : FOLang} (M : Structure L) {n m : Nat}
    (σ : Fin n → Fin m) (env : Fin m → M.Dom) (t : Term L n) :
    evalTerm M env (renameTerm σ t) = evalTerm M (fun i => env (σ i)) t := by
  induction t with
  | var i => rfl
  | app f args ih =>
    simp only [renameTerm, evalTerm]
    congr 1
    funext j
    exact ih j

/-! ### Part 1: Silver's Uncountability Criterion -/

private lemma desc_chain_of_not_wf {α : Type} {r : α → α → Prop} (hnwf : ¬ WellFounded r) :
    ∃ f : Nat → α, ∀ k : Nat, r (f (k + 1)) (f k) := by
  have hex0 : ∃ x : α, ¬ Acc r x := by
    by_contra h
    apply hnwf
    refine ⟨fun x => ?_⟩
    by_contra hnx
    exact h ⟨x, hnx⟩
  have hstep : ∀ x : { x : α // ¬ Acc r x }, ∃ y : { y : α // ¬ Acc r y }, r y.1 x.1 := by
    intro ⟨x, hnx⟩
    by_contra h
    apply hnx
    refine Acc.intro x (fun y hy => ?_)
    by_contra hny
    exact h ⟨⟨y, hny⟩, hy⟩
  let next : { x : α // ¬ Acc r x } → { x : α // ¬ Acc r x } :=
    fun x => Classical.choose (hstep x)
  let x0 : { x : α // ¬ Acc r x } :=
    ⟨Classical.choose hex0, Classical.choose_spec hex0⟩
  let seq : Nat → { x : α // ¬ Acc r x } := fun k => Nat.rec x0 (fun _ acc => next acc) k
  refine ⟨fun k => (seq k).1, fun k => ?_⟩
  exact Classical.choose_spec (hstep (seq k))

theorem part1 (L : FOLang) (B : EMBlueprint L) (I : SLinOrd)
    (hI : IsUncountableWellOrder I) (hwfI : WellFounded (emLt B I))
    (J : SLinOrd) (hJ : IsWellOrder J) : WellFounded (emLt B J) := by
  by_contra hnwfJ
  obtain ⟨p, hp⟩ := desc_chain_of_not_wf hnwfJ
  let m : Nat → Nat := fun k => Classical.choose (hp k)
  let c : ∀ k : Nat, Fin (m k) → J.Carrier :=
    fun k => Classical.choose (Classical.choose_spec (hp k))
  have hc_spec : ∀ k : Nat, ∃ (hc : IsStrictInc J (c k))
      (σ₁ : Fin (p (k + 1)).n → Fin (m k)) (σ₂ : Fin (p k).n → Fin (m k)),
      (∀ i, c k (σ₁ i) = (p (k + 1)).tuple i) ∧
      (∀ j, c k (σ₂ j) = (p k).tuple j) ∧
      B.holds (m k) (.rel L.ltRel (fun t =>
        if t.val = 0 then renameTerm σ₁ (p (k + 1)).term else renameTerm σ₂ (p k).term)) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hp k))
  let hc : ∀ k, IsStrictInc J (c k) := fun k => Classical.choose (hc_spec k)
  let σ₁ : ∀ k, Fin (p (k + 1)).n → Fin (m k) :=
    fun k => Classical.choose (Classical.choose_spec (hc_spec k))
  let σ₂ : ∀ k, Fin (p k).n → Fin (m k) :=
    fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hc_spec k)))
  have hσ₁ : ∀ k i, c k (σ₁ k i) = (p (k + 1)).tuple i :=
    fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_spec k)))).1
  have hσ₂ : ∀ k j, c k (σ₂ k j) = (p k).tuple j :=
    fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_spec k)))).2.1
  have hholds : ∀ k, B.holds (m k) (.rel L.ltRel (fun t =>
      if t.val = 0 then renameTerm (σ₁ k) (p (k + 1)).term
      else renameTerm (σ₂ k) (p k).term)) :=
    fun k => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_spec k)))).2.2
  let SDom := { x : J.Carrier // ∃ k : Nat, ∃ j : Fin (m k), c k j = x }
  let S : SLinOrd := {
    Carrier := SDom
    lt := fun x y => J.lt x.1 y.1
    irrefl := fun x => J.irrefl x.1
    trans := fun h1 h2 => J.trans h1 h2
    trichot := fun x y => by
      rcases J.trichot x.1 y.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
  }
  have hS_wo : IsWellOrder S := InvImage.wf Subtype.val hJ
  have hS_cnt : IsCountable S.Carrier := by
    let g : SDom → Nat := fun x =>
      let k := Classical.choose x.2
      let j := Classical.choose (Classical.choose_spec x.2)
      Nat.pair k j.val
    refine ⟨g, fun x y hxy => ?_⟩
    have hpair := Nat.pair_eq_pair.mp hxy
    have hk : Classical.choose x.2 = Classical.choose y.2 := hpair.1
    have hjv : (Classical.choose (Classical.choose_spec x.2)).val =
        (Classical.choose (Classical.choose_spec y.2)).val := hpair.2
    have hx := Classical.choose_spec (Classical.choose_spec x.2)
    have hy := Classical.choose_spec (Classical.choose_spec y.2)
    have hcongr : ∀ k₁ k₂ : Nat, k₁ = k₂ → ∀ (j₁ : Fin (m k₁)) (j₂ : Fin (m k₂)),
        j₁.val = j₂.val → c k₁ j₁ = c k₂ j₂ := by
      rintro k₁ _ rfl j₁ j₂ hj
      rw [Fin.ext hj]
    apply Subtype.ext
    rw [← hx, ← hy]
    exact hcongr _ _ hk _ _ hjv
  obtain ⟨e⟩ := hI.2 S hS_wo hS_cnt
  let q : Nat → PreElem L I := fun k => {
    n := (p k).n
    term := (p k).term
    tuple := fun i => e.toFun ⟨(p k).tuple i, ⟨k, σ₂ k i, hσ₂ k i⟩⟩
    hinc := fun i j hij => e.map_lt ((p k).hinc i j hij)
  }
  have hq : ∀ k : Nat, emLt B I (q (k + 1)) (q k) := by
    intro k
    refine ⟨m k, fun j => e.toFun ⟨c k j, ⟨k, j, rfl⟩⟩, fun i j hij => e.map_lt (hc k i j hij),
      σ₁ k, σ₂ k, ?_, ?_, hholds k⟩
    · intro i
      dsimp [q]
      congr 1
      exact Subtype.ext (hσ₁ k i)
    · intro j
      dsimp [q]
      congr 1
      exact Subtype.ext (hσ₂ k j)
  have hrec : ∀ x : PreElem L I, Acc (emLt B I) x → ∀ k : Nat, x ≠ q k := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro k hxk
      subst hxk
      exact ih (q (k + 1)) (hq k) (k + 1) rfl
  exact hrec (q 0) (hwfI.apply (q 0)) 0 rfl

/-! ### Part 3: Silver's Remarkability Theorem -/

theorem part3 (L : FOLang) (M : Structure L) (I : SLinOrd) (ι : I.Carrier → M.Dom)
    (hind : IsOrderIndiscernibles M I ι)
    (hγ₀ : ∃ γ₀ : I.Carrier,
      IsCountable { x : M.Dom // structLt M x (ι γ₀) } ∧
      ¬ IsCountable { δ : I.Carrier // I.lt γ₀ δ })
    (t : Term L 2)
    (hbound : ∀ γ δ, I.lt γ δ →
      structLt M (evalTerm M (fun i => if i.val = 0 then ι γ else ι δ) t) (ι γ)) :
    ∀ γ δ₁ δ₂, I.lt γ δ₁ → I.lt δ₁ δ₂ →
      evalTerm M (fun i => if i.val = 0 then ι γ else ι δ₁) t =
      evalTerm M (fun i => if i.val = 0 then ι γ else ι δ₂) t := by
  obtain ⟨γ₀, ⟨f, hf⟩, hunc⟩ := hγ₀
  let BType := { δ : I.Carrier // I.lt γ₀ δ }
  let AType := { x : M.Dom // structLt M x (ι γ₀) }
  let g : BType → AType := fun ⟨δ, hδ⟩ =>
    ⟨evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι δ) t, hbound γ₀ δ hδ⟩
  have hnot_inj : ∃ d₁ d₂ : BType, d₁ ≠ d₂ ∧ g d₁ = g d₂ := by
    by_contra h
    apply hunc
    refine ⟨fun d => f (g d), fun d₁ d₂ hd => ?_⟩
    by_contra hne
    exact h ⟨d₁, d₂, hne, hf _ _ hd⟩
  obtain ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩, hne, heq⟩ := hnot_inj
  have hne_val : d₁ ≠ d₂ := fun h => hne (Subtype.ext h)
  have heq_val : evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι d₁) t =
      evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι d₂) t :=
    congrArg Subtype.val heq
  have hex_inc : ∃ a b : I.Carrier, I.lt γ₀ a ∧ I.lt a b ∧
      evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι a) t =
      evalTerm M (fun i => if i.val = 0 then ι γ₀ else ι b) t := by
    rcases I.trichot d₁ d₂ with h | h | h
    · exact ⟨d₁, d₂, hd₁, h, heq_val⟩
    · exact False.elim (hne_val h)
    · exact ⟨d₂, d₁, hd₂, h, heq_val.symm⟩
  obtain ⟨a, b, hga, hab, heq_ab⟩ := hex_inc
  intro γ δ₁ δ₂ hg1 h12
  let σ₁ : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let σ₂ : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  let φ : Formula L 3 := .eq (renameTerm σ₁ t) (renameTerm σ₂ t)
  let tup₁ : Fin 3 → I.Carrier := fun i =>
    if i.val = 0 then γ₀ else if i.val = 1 then a else b
  let tup₂ : Fin 3 → I.Carrier := fun i =>
    if i.val = 0 then γ else if i.val = 1 then δ₁ else δ₂
  have htup₁ : IsStrictInc I tup₁ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [tup₁] <;> first | exact hga | exact hab | exact I.trans hga hab
  have htup₂ : IsStrictInc I tup₂ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [tup₂] <;> first | exact hg1 | exact h12 | exact I.trans hg1 h12
  have hsat₁ : Satisfies M (fun i => ι (tup₁ i)) φ := by
    dsimp [Satisfies, φ]
    rw [evalTerm_renameTerm, evalTerm_renameTerm]
    have henv1 : (fun i : Fin 2 => ι (tup₁ (σ₁ i))) =
        (fun i : Fin 2 => if i.val = 0 then ι γ₀ else ι a) := by
      funext i; fin_cases i <;> rfl
    have henv2 : (fun i : Fin 2 => ι (tup₁ (σ₂ i))) =
        (fun i : Fin 2 => if i.val = 0 then ι γ₀ else ι b) := by
      funext i; fin_cases i <;> rfl
    rw [henv1, henv2]
    exact heq_ab
  have hsat₂ : Satisfies M (fun i => ι (tup₂ i)) φ :=
    (hind.2 3 φ tup₁ tup₂ htup₁ htup₂).mp hsat₁
  dsimp [Satisfies, φ] at hsat₂
  rw [evalTerm_renameTerm, evalTerm_renameTerm] at hsat₂
  have henv1' : (fun i : Fin 2 => ι (tup₂ (σ₁ i))) =
      (fun i : Fin 2 => if i.val = 0 then ι γ else ι δ₁) := by
    funext i; fin_cases i <;> rfl
  have henv2' : (fun i : Fin 2 => ι (tup₂ (σ₂ i))) =
      (fun i : Fin 2 => if i.val = 0 then ι γ else ι δ₂) := by
    funext i; fin_cases i <;> rfl
  rw [henv1', henv2'] at hsat₂
  exact hsat₂

/-! ### Part 2: Counterexample on countable ω vs ω + 1 -/

inductive BinSym : Nat → Type where
  | mk : BinSym 2

def L₀ : FOLang where
  Func := BinSym
  Rel := BinSym
  ltRel := .mk

def t₀ : Term L₀ 2 :=
  .app .mk (fun i => if i.val = 0 then .var ⟨0, by omega⟩ else .var ⟨1, by omega⟩)

inductive FreeDom (A : Type) : Type where
  | gen : A → FreeDom A
  | app : FreeDom A → FreeDom A → FreeDom A

def mapFreeDom {A B : Type} (f : A → B) : FreeDom A → FreeDom B
  | .gen x => .gen (f x)
  | .app u v => .app (mapFreeDom f u) (mapFreeDom f v)

lemma mapFreeDom_comp {A B C : Type} (g : B → C) (f : A → B) (u : FreeDom A) :
    mapFreeDom g (mapFreeDom f u) = mapFreeDom (fun x => g (f x)) u := by
  induction u with
  | gen x => rfl
  | app u v ihu ihv => simp [mapFreeDom, ihu, ihv]

lemma mapFreeDom_id {A : Type} (u : FreeDom A) :
    mapFreeDom id u = u := by
  induction u with
  | gen x => rfl
  | app u v ihu ihv => simp [mapFreeDom, ihu, ihv]

def freeSize {A : Type} : FreeDom A → Nat
  | .gen _ => 1
  | .app u v => freeSize u + freeSize v + 1

lemma freeSize_mapFreeDom {A B : Type} (f : A → B) (u : FreeDom A) :
    freeSize (mapFreeDom f u) = freeSize u := by
  induction u with
  | gen x => rfl
  | app u v ihu ihv => simp [freeSize, mapFreeDom, ihu, ihv]

inductive FreeKind (A : Type) : Type where
  | t0 (sz : Nat)
  | t1 (x y : A)
  | t2 (x : A)

open Classical in
noncomputable def freeKind (I : SLinOrd) : FreeDom I.Carrier → FreeKind I.Carrier
  | .gen x => .t2 x
  | .app (.gen x) (.gen y) => if I.lt x y then .t1 x y else .t0 3
  | u => .t0 (freeSize u)

def freeKindLt (I : SLinOrd) : FreeKind I.Carrier → FreeKind I.Carrier → Prop
  | .t0 s₁, .t0 s₂ => s₁ < s₂
  | .t0 _, .t1 _ _ => True
  | .t0 _, .t2 _ => True
  | .t1 x₁ y₁, .t1 x₂ y₂ => I.lt y₁ y₂ ∨ (y₁ = y₂ ∧ I.lt x₂ x₁)
  | .t1 _ _, .t2 _ => True
  | .t2 x₁, .t2 x₂ => I.lt x₁ x₂
  | _, _ => False

noncomputable def freeLt (I : SLinOrd) (u v : FreeDom I.Carrier) : Prop :=
  freeKindLt I (freeKind I u) (freeKind I v)

private lemma strict_mono_inj_iff (A B : SLinOrd) (f : A.Carrier → B.Carrier)
    (hf : ∀ x y, A.lt x y → B.lt (f x) (f y)) :
    (∀ x y, f x = f y → x = y) ∧ (∀ x y, A.lt x y ↔ B.lt (f x) (f y)) := by
  have hinj : ∀ x y, f x = f y → x = y := by
    intro x y hxy
    rcases A.trichot x y with h | h | h
    · exact False.elim (B.irrefl (f x) (hxy ▸ hf x y h))
    · exact h
    · exact False.elim (B.irrefl (f x) (hxy ▸ hf y x h))
  refine ⟨hinj, fun x y => ⟨hf x y, fun h => ?_⟩⟩
  rcases A.trichot x y with hlt | heq | hgt
  · exact hlt
  · exact False.elim (B.irrefl (f x) (heq ▸ h))
  · exact False.elim (B.irrefl (f x) (B.trans h (hf y x hgt)))

lemma freeKind_mapFreeDom (A B : SLinOrd) (f : A.Carrier → B.Carrier)
    (hf : ∀ x y, A.lt x y → B.lt (f x) (f y)) (u : FreeDom A.Carrier) :
    freeKind B (mapFreeDom f u) = match freeKind A u with
      | .t0 s => .t0 s
      | .t1 x y => .t1 (f x) (f y)
      | .t2 x => .t2 (f x) := by
  have hiff := (strict_mono_inj_iff A B f hf).2
  cases u with
  | gen x => rfl
  | app u₁ u₂ =>
    cases u₁ with
    | gen x =>
      cases u₂ with
      | gen y =>
        dsimp [freeKind, mapFreeDom]
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 ((hiff x y).mpr h1))
        · exact False.elim (h1 ((hiff x y).mp h2))
        · rfl
      | app a b =>
        simp [freeKind, mapFreeDom, freeSize, freeSize_mapFreeDom]
    | app a b =>
      cases u₂ with
      | gen y =>
        simp [freeKind, mapFreeDom, freeSize, freeSize_mapFreeDom]
      | app c d =>
        simp [freeKind, mapFreeDom, freeSize, freeSize_mapFreeDom]

lemma freeLt_mapFreeDom (A B : SLinOrd) (f : A.Carrier → B.Carrier)
    (hf : ∀ x y, A.lt x y → B.lt (f x) (f y)) (u v : FreeDom A.Carrier) :
    freeLt B (mapFreeDom f u) (mapFreeDom f v) ↔ freeLt A u v := by
  obtain ⟨hinj, hiff⟩ := strict_mono_inj_iff A B f hf
  dsimp [freeLt]
  rw [freeKind_mapFreeDom A B f hf u, freeKind_mapFreeDom A B f hf v]
  cases freeKind A u <;> cases freeKind A v <;> simp only [freeKindLt]
  case t2.t2 x₁ x₂ => exact (hiff x₁ x₂).symm
  case t1.t1 x₁ y₁ x₂ y₂ =>
    constructor
    · rintro (h | ⟨heq, h⟩)
      · exact Or.inl ((hiff y₁ y₂).mpr h)
      · exact Or.inr ⟨hinj y₁ y₂ heq, (hiff x₂ x₁).mpr h⟩
    · rintro (h | ⟨rfl, h⟩)
      · exact Or.inl ((hiff y₁ y₂).mp h)
      · exact Or.inr ⟨rfl, (hiff x₂ x₁).mp h⟩

def FreeAlg (α : Type) (r : FreeDom α → FreeDom α → Prop) : Structure L₀ where
  Dom := FreeDom α
  interpFunc := fun f args => match f with
    | .mk => .app (args ⟨0, by omega⟩) (args ⟨1, by omega⟩)
  interpRel := fun rel args => match rel with
    | .mk => r (args ⟨0, by omega⟩) (args ⟨1, by omega⟩)

noncomputable abbrev FreeStruct (I : SLinOrd) : Structure L₀ :=
  FreeAlg I.Carrier (freeLt I)

lemma evalTerm_FreeAlg {α β : Type} (r₁ : FreeDom α → FreeDom α → Prop)
    (r₂ : FreeDom β → FreeDom β → Prop) (f : α → β)
    {n : Nat} (env : Fin n → α) (t : Term L₀ n) :
    evalTerm (FreeAlg β r₂) (fun i => .gen (f (env i))) t =
    mapFreeDom f (evalTerm (FreeAlg α r₁) (fun i => .gen (env i)) t) := by
  induction t with
  | var i => rfl
  | app g args ih =>
    cases g
    simp only [evalTerm, FreeAlg, mapFreeDom]
    exact congrArg₂ FreeDom.app (ih ⟨0, by omega⟩) (ih ⟨1, by omega⟩)

def RatOrder : SLinOrd where
  Carrier := Rat
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  trichot := lt_trichotomy

def FinOrder (m : Nat) : SLinOrd where
  Carrier := Fin m
  lt := fun i j => i.val < j.val
  irrefl := fun i => Nat.lt_irrefl i.val
  trans := fun h1 h2 => Nat.lt_trans h1 h2
  trichot := fun i j => by
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr h)

/-! #### Automorphisms of Rat -/

private def scaleAbove (p q r x : Rat) : Rat :=
  if x ≤ p then x else p + ((r - p) / (q - p)) * (x - p)

private lemma scaleAbove_le (p q r x : Rat) (hx : x ≤ p) : scaleAbove p q r x = x := by
  simp [scaleAbove, hx]

private lemma scaleAbove_gt (p q r x : Rat) (hpq : p < q) (hpr : p < r) (hx : p < x) :
    p < scaleAbove p q r x := by
  have hnle : ¬ x ≤ p := not_le.mpr hx
  simp only [scaleAbove, hnle, ↓reduceIte]
  have h1 : 0 < r - p := sub_pos.mpr hpr
  have h2 : 0 < q - p := sub_pos.mpr hpq
  have h3 : 0 < x - p := sub_pos.mpr hx
  have hpos : 0 < (r - p) / (q - p) * (x - p) := mul_pos (div_pos h1 h2) h3
  linarith

private lemma scaleAbove_mono (p q r : Rat) (hpq : p < q) (hpr : p < r) :
    ∀ x y : Rat, x < y → scaleAbove p q r x < scaleAbove p q r y := by
  intro x y hxy
  by_cases hx : x ≤ p
  · rw [scaleAbove_le p q r x hx]
    by_cases hy : y ≤ p
    · rw [scaleAbove_le p q r y hy]
      exact hxy
    · have hyp : p < y := not_le.mp hy
      exact lt_of_le_of_lt hx (scaleAbove_gt p q r y hpq hpr hyp)
  · have hxp : p < x := not_le.mp hx
    have hyp : p < y := lt_trans hxp hxy
    have hny : ¬ y ≤ p := not_le.mpr hyp
    simp only [scaleAbove, hx, hny, ↓reduceIte]
    have hk : 0 < (r - p) / (q - p) := div_pos (sub_pos.mpr hpr) (sub_pos.mpr hpq)
    have hsub : x - p < y - p := sub_lt_sub_right hxy p
    nlinarith

private lemma scaleAbove_inv (p q r x : Rat) (hpq : p < q) (hpr : p < r) :
    scaleAbove p r q (scaleAbove p q r x) = x := by
  by_cases hx : x ≤ p
  · rw [scaleAbove_le p q r x hx, scaleAbove_le p r q x hx]
  · have hxp : p < x := not_le.mp hx
    have hgt : p < scaleAbove p q r x := scaleAbove_gt p q r x hpq hpr hxp
    have hnle : ¬ scaleAbove p q r x ≤ p := not_le.mpr hgt
    simp only [scaleAbove, hx, ↓reduceIte] at hnle ⊢
    simp only [scaleAbove, hnle, ↓reduceIte]
    have hq : q - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpq)
    have hr : r - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpr)
    field_simp
    ring

private lemma scaleAbove_at (p q r : Rat) (hpq : p < q) :
    scaleAbove p q r q = r := by
  have hnle : ¬ q ≤ p := not_le.mpr hpq
  simp only [scaleAbove, hnle, ↓reduceIte]
  have hq : q - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpq)
  field_simp
  ring

private lemma exists_rat_aut_bounded :
    ∀ (n : Nat) (bound : Rat) (a b : Fin n → Rat),
      (∀ i, bound < a i) → (∀ i, bound < b i) →
      (∀ i j : Fin n, i.val < j.val → a i < a j) →
      (∀ i j : Fin n, i.val < j.val → b i < b j) →
      ∃ (g gInv : Rat → Rat),
        (∀ x y, x < y → g x < g y) ∧
        (∀ x, gInv (g x) = x) ∧
        (∀ x, g (gInv x) = x) ∧
        (∀ x, x ≤ bound → g x = x) ∧
        (∀ i, g (a i) = b i) := by
  intro n
  induction n with
  | zero =>
    intro bound a b _ _ _ _
    exact ⟨id, id, fun _ _ h => h, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro bound a b ha_gt hb_gt ha_inc hb_inc
    let a0 := a ⟨0, Nat.zero_lt_succ n⟩
    let b0 := b ⟨0, Nat.zero_lt_succ n⟩
    have ha0 : bound < a0 := ha_gt ⟨0, Nat.zero_lt_succ n⟩
    have hb0 : bound < b0 := hb_gt ⟨0, Nat.zero_lt_succ n⟩
    let g1 := scaleAbove bound a0 b0
    let g1Inv := scaleAbove bound b0 a0
    have hg1_mono : ∀ x y, x < y → g1 x < g1 y := scaleAbove_mono bound a0 b0 ha0 hb0
    have hg1_inv1 : ∀ x, g1Inv (g1 x) = x := fun x => scaleAbove_inv bound a0 b0 x ha0 hb0
    have hg1_inv2 : ∀ x, g1 (g1Inv x) = x := fun x => scaleAbove_inv bound b0 a0 x hb0 ha0
    have hg1_fix : ∀ x, x ≤ bound → g1 x = x := scaleAbove_le bound a0 b0
    have hg1_0 : g1 a0 = b0 := scaleAbove_at bound a0 b0 ha0
    let a' : Fin n → Rat := fun i => g1 (a i.succ)
    let b' : Fin n → Rat := fun i => b i.succ
    have ha'_gt : ∀ i : Fin n, b0 < a' i := by
      intro i
      rw [← hg1_0]
      exact hg1_mono _ _ (ha_inc ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_lt_succ i.val))
    have hb'_gt : ∀ i : Fin n, b0 < b' i :=
      fun i => hb_inc ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_lt_succ i.val)
    have ha'_inc : ∀ i j : Fin n, i.val < j.val → a' i < a' j :=
      fun i j hij => hg1_mono _ _ (ha_inc i.succ j.succ (Nat.succ_lt_succ hij))
    have hb'_inc : ∀ i j : Fin n, i.val < j.val → b' i < b' j :=
      fun i j hij => hb_inc i.succ j.succ (Nat.succ_lt_succ hij)
    obtain ⟨g2, g2Inv, hg2_mono, hg2_inv1, hg2_inv2, hg2_fix, hg2_map⟩ :=
      ih b0 a' b' ha'_gt hb'_gt ha'_inc hb'_inc
    refine ⟨fun x => g2 (g1 x), fun x => g1Inv (g2Inv x), ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      exact hg2_mono _ _ (hg1_mono _ _ hxy)
    · intro x
      dsimp only
      rw [hg2_inv1, hg1_inv1]
    · intro x
      dsimp only
      rw [hg1_inv2, hg2_inv2]
    · intro x hx
      dsimp only
      rw [hg1_fix x hx, hg2_fix x (le_trans hx (le_of_lt hb0))]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change g2 (g1 a0) = b0
        rw [hg1_0, hg2_fix b0 (le_refl b0)]
      · exact hg2_map j

private lemma exists_rat_aut (n : Nat) (a b : Fin n → Rat)
    (ha : IsStrictInc RatOrder a) (hb : IsStrictInc RatOrder b) :
    ∃ (g gInv : Rat → Rat),
      (∀ x y, x < y → g x < g y) ∧
      (∀ x, gInv (g x) = x) ∧
      (∀ x, g (gInv x) = x) ∧
      (∀ i, g (a i) = b i) := by
  cases n with
  | zero =>
    exact ⟨id, id, fun _ _ h => h, fun _ => rfl, fun _ => rfl, fun i => Fin.elim0 i⟩
  | succ n =>
    let bound : Rat := min (a 0) (b 0) - 1
    have ha_gt : ∀ i : Fin (n + 1), bound < a i := by
      intro i
      have h0 : bound < a 0 := by
        have hmin : min (a 0) (b 0) ≤ a 0 := min_le_left _ _
        dsimp [bound]
        linarith
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have : i = 0 := Fin.ext hi0
        rw [this]; exact h0
      · exact lt_trans h0 (ha 0 i hipos)
    have hb_gt : ∀ i : Fin (n + 1), bound < b i := by
      intro i
      have h0 : bound < b 0 := by
        have hmin : min (a 0) (b 0) ≤ b 0 := min_le_right _ _
        dsimp [bound]
        linarith
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have : i = 0 := Fin.ext hi0
        rw [this]; exact h0
      · exact lt_trans h0 (hb 0 i hipos)
    obtain ⟨g, gInv, h1, h2, h3, _, h5⟩ := exists_rat_aut_bounded (n + 1) bound a b ha_gt hb_gt ha hb
    exact ⟨g, gInv, h1, h2, h3, h5⟩

private lemma satisfies_aut {L : FOLang} (M : Structure L)
    (π πInv : M.Dom → M.Dom)
    (h1 : ∀ x, πInv (π x) = x) (h2 : ∀ x, π (πInv x) = x)
    (hfunc : ∀ {k : Nat} (f : L.Func k) (args : Fin k → M.Dom),
      M.interpFunc f (fun i => π (args i)) = π (M.interpFunc f args))
    (hrel : ∀ {k : Nat} (r : L.Rel k) (args : Fin k → M.Dom),
      M.interpRel r (fun i => π (args i)) ↔ M.interpRel r args) :
    ∀ {n : Nat} (φ : Formula L n) (env : Fin n → M.Dom),
      Satisfies M (fun i => π (env i)) φ ↔ Satisfies M env φ := by
  have hpi_inj : ∀ x y, π x = π y → x = y := by
    intro x y hxy
    calc x = πInv (π x) := (h1 x).symm
      _ = πInv (π y) := congrArg πInv hxy
      _ = y := h1 y
  have heval : ∀ {n : Nat} (env : Fin n → M.Dom) (t : Term L n),
      evalTerm M (fun i => π (env i)) t = π (evalTerm M env t) := by
    intro n env t
    induction t with
    | var i => rfl
    | app f args ih =>
      simp only [evalTerm]
      have hargs : (fun j => evalTerm M (fun i => π (env i)) (args j)) =
          (fun j => π (evalTerm M env (args j))) := funext ih
      rw [hargs, hfunc]
  intro n φ
  induction φ with
  | eq t₁ t₂ =>
    intro env
    simp only [Satisfies, heval]
    exact ⟨hpi_inj _ _, congrArg π⟩
  | rel r args =>
    intro env
    simp only [Satisfies]
    have hargs : (fun j => evalTerm M (fun i => π (env i)) (args j)) =
        (fun j => π (evalTerm M env (args j))) := funext (fun j => heval env (args j))
    rw [hargs]
    exact hrel r _
  | bot =>
    intro env
    rfl
  | imp φ ψ ih1 ih2 =>
    intro env
    simp only [Satisfies]
    rw [ih1 env, ih2 env]
  | all φ ih =>
    intro env
    simp only [Satisfies]
    have hcons : ∀ x : M.Dom,
        consEnv (π x) (fun i => π (env i)) = fun i => π (consEnv x env i) := by
      intro x
      funext i
      dsimp [consEnv]
      split_ifs <;> rfl
    constructor
    · intro hall x
      have hx := hall (π x)
      rw [hcons x] at hx
      exact (ih (consEnv x env)).mp hx
    · intro hall x
      have hx := hall (πInv x)
      have hx' := (ih (consEnv (πInv x) env)).mpr hx
      rw [← hcons (πInv x), h2 x] at hx'
      exact hx'

noncomputable def B₀ : EMBlueprint L₀ where
  witness := FreeStruct RatOrder
  indOrd := RatOrder
  seq := fun n => (n : Rat)
  seq_strict := fun i j hij => Nat.cast_lt.mpr hij
  indMap := FreeDom.gen
  isIndisc := by
    constructor
    · intro x y hxy
      exact hxy
    · intro n φ a b ha hb
      obtain ⟨g, gInv, hg_mono, hg_inv1, hg_inv2, hg_map⟩ := exists_rat_aut n a b ha hb
      let π := mapFreeDom g
      let πInv := mapFreeDom gInv
      have h1 : ∀ u, πInv (π u) = u := fun u => by
        dsimp [π, πInv]
        rw [mapFreeDom_comp]
        have : (fun x => gInv (g x)) = id := funext hg_inv1
        rw [this, mapFreeDom_id]
      have h2 : ∀ u, π (πInv u) = u := fun u => by
        dsimp [π, πInv]
        rw [mapFreeDom_comp]
        have : (fun x => g (gInv x)) = id := funext hg_inv2
        rw [this, mapFreeDom_id]
      have hfunc : ∀ {k : Nat} (f : L₀.Func k) (args : Fin k → FreeDom Rat),
          (FreeStruct RatOrder).interpFunc f (fun i => π (args i)) =
          π ((FreeStruct RatOrder).interpFunc f args) := by
        intro k f args
        cases f
        rfl
      have hrel : ∀ {k : Nat} (r : L₀.Rel k) (args : Fin k → FreeDom Rat),
          (FreeStruct RatOrder).interpRel r (fun i => π (args i)) ↔
          (FreeStruct RatOrder).interpRel r args := by
        intro k r args
        cases r
        exact freeLt_mapFreeDom RatOrder RatOrder g hg_mono _ _
      have heq_env : (fun i : Fin n => FreeDom.gen (b i)) =
          (fun i : Fin n => π (FreeDom.gen (a i))) := by
        funext i
        dsimp [π, mapFreeDom]
        rw [hg_map i]
        rfl
      rw [heq_env]
      exact (satisfies_aut (FreeStruct RatOrder) π πInv h1 h2 hfunc hrel φ (fun i => .gen (a i))).symm

/-! #### Well-foundedness of H(B₀, ω) -/

private def Lex3 (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

private lemma lex3_wf : WellFounded Lex3 := by
  refine ⟨fun ⟨a₁, a₂, a₃⟩ => ?_⟩
  induction a₁ using Nat.strong_induction_on generalizing a₂ a₃ with
  | h a₁ ih₁ =>
    induction a₂ using Nat.strong_induction_on generalizing a₃ with
    | h a₂ ih₂ =>
      induction a₃ using Nat.strong_induction_on with
      | h a₃ ih₃ =>
        refine Acc.intro (a₁, a₂, a₃) (fun p hb => ?_)
        rcases p with ⟨b₁, b₂, b₃⟩
        rcases hb with h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩
        · exact ih₁ b₁ h1 b₂ b₃
        · exact ih₂ b₂ h2 b₃
        · exact ih₃ b₃ h3

private noncomputable def natKindRank : FreeKind Nat → Nat × Nat × Nat
  | .t0 s => (0, s, 0)
  | .t1 x y => (1, y, y - x)
  | .t2 x => (2, x, 0)

private lemma freeKind_Nat_t1 {u : FreeDom Nat} {x y : Nat}
    (h : freeKind NatOrder u = .t1 x y) : x < y := by
  cases u with
  | gen _ => simp [freeKind] at h
  | app u₁ u₂ =>
    cases u₁ with
    | gen a =>
      cases u₂ with
      | gen b =>
        dsimp [freeKind] at h
        split_ifs at h with hab
        · cases h; exact hab
      | app _ _ => simp [freeKind] at h
    | app _ _ => simp [freeKind] at h

private lemma wf_freeLt_Nat : WellFounded (freeLt NatOrder) := by
  have hsub : ∀ u v : FreeDom Nat, freeLt NatOrder u v →
      Lex3 (natKindRank (freeKind NatOrder u)) (natKindRank (freeKind NatOrder v)) := by
    intro u v huv
    dsimp [freeLt] at huv
    cases hu : freeKind NatOrder u with
    | t0 s₁ =>
      rw [hu] at huv
      cases hv : freeKind NatOrder v with
      | t0 s₂ => rw [hv] at huv; exact Or.inr ⟨rfl, Or.inl huv⟩
      | t1 x₂ y₂ => exact Or.inl (by dsimp [natKindRank]; omega)
      | t2 x₂ => exact Or.inl (by dsimp [natKindRank]; omega)
    | t1 x₁ y₁ =>
      rw [hu] at huv
      have hxy := freeKind_Nat_t1 hu
      cases hv : freeKind NatOrder v with
      | t0 s₂ => rw [hv] at huv; exact False.elim huv
      | t1 x₂ y₂ =>
        rw [hv] at huv
        rcases huv with hlt | ⟨rfl, hlt⟩
        · exact Or.inr ⟨rfl, Or.inl hlt⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨rfl, by dsimp [natKindRank, NatOrder] at hxy hlt ⊢; omega⟩⟩
      | t2 x₂ => exact Or.inl (by dsimp [natKindRank]; omega)
    | t2 x₁ =>
      rw [hu] at huv
      cases hv : freeKind NatOrder v with
      | t0 s₂ => rw [hv] at huv; exact False.elim huv
      | t1 x₂ y₂ => rw [hv] at huv; exact False.elim huv
      | t2 x₂ => rw [hv] at huv; exact Or.inr ⟨rfl, Or.inl huv⟩
  exact Subrelation.wf (fun {_ _} h => hsub _ _ h)
    (InvImage.wf (fun u => natKindRank (freeKind NatOrder u)) lex3_wf)

private noncomputable def evalFree (I : SLinOrd) (p : PreElem L₀ I) : FreeDom I.Carrier :=
  evalTerm (FreeStruct I) (fun i => .gen (p.tuple i)) p.term

private lemma evalTerm_FreeAlg_rename {m : Nat} {β : Type}
    (r₂ : FreeDom β → FreeDom β → Prop)
    (r₁ : FreeDom (Fin m) → FreeDom (Fin m) → Prop)
    (f : Fin m → β) {n : Nat} (σ : Fin n → Fin m) (t : Term L₀ n) :
    evalTerm (FreeAlg β r₂) (fun i => (FreeDom.gen (f i) : (FreeAlg β r₂).Dom)) (renameTerm σ t) =
    mapFreeDom f (evalTerm (FreeAlg (Fin m) r₁) (fun i => (FreeDom.gen (σ i) : (FreeAlg (Fin m) r₁).Dom)) t) := by
  induction t with
  | var i => rfl
  | app g args ih =>
    cases g
    simp only [renameTerm, evalTerm, FreeAlg, mapFreeDom]
    exact congrArg₂ FreeDom.app (ih ⟨0, by omega⟩) (ih ⟨1, by omega⟩)

private lemma emLt_B₀_to_freeLt (I : SLinOrd) (p₁ p₂ : PreElem L₀ I)
    (h : emLt B₀ I p₁ p₂) : freeLt I (evalFree I p₁) (evalFree I p₂) := by
  obtain ⟨m, c, hc, σ₁, σ₂, hσ₁, hσ₂, hholds⟩ := h
  let seqFin : Fin m → RatOrder.Carrier := fun k => (k.val : Rat)
  have h1_eq := evalTerm_FreeAlg_rename (freeLt RatOrder) (freeLt (FinOrder m)) seqFin σ₁ p₁.term
  have h2_eq := evalTerm_FreeAlg_rename (freeLt RatOrder) (freeLt (FinOrder m)) seqFin σ₂ p₂.term
  have hsub : freeLt RatOrder
      (evalTerm (FreeAlg RatOrder.Carrier (freeLt RatOrder))
        (fun i => (FreeDom.gen (seqFin i) : (FreeAlg RatOrder.Carrier (freeLt RatOrder)).Dom))
        (renameTerm σ₁ p₁.term))
      (evalTerm (FreeAlg RatOrder.Carrier (freeLt RatOrder))
        (fun i => (FreeDom.gen (seqFin i) : (FreeAlg RatOrder.Carrier (freeLt RatOrder)).Dom))
        (renameTerm σ₂ p₂.term)) := hholds
  rw [h1_eq, h2_eq] at hsub
  have hfin : freeLt (FinOrder m)
      (evalTerm (FreeAlg (Fin m) (freeLt (FinOrder m)))
        (fun i => (FreeDom.gen (σ₁ i) : (FreeAlg (Fin m) (freeLt (FinOrder m))).Dom)) p₁.term)
      (evalTerm (FreeAlg (Fin m) (freeLt (FinOrder m)))
        (fun i => (FreeDom.gen (σ₂ i) : (FreeAlg (Fin m) (freeLt (FinOrder m))).Dom)) p₂.term) :=
    (freeLt_mapFreeDom (FinOrder m) RatOrder seqFin
      (fun i j hij => Nat.cast_lt.mpr hij) _ _).mp hsub
  have hI : freeLt I
      (mapFreeDom c (evalTerm (FreeAlg (Fin m) (freeLt (FinOrder m)))
        (fun i => (FreeDom.gen (σ₁ i) : (FreeAlg (Fin m) (freeLt (FinOrder m))).Dom)) p₁.term))
      (mapFreeDom c (evalTerm (FreeAlg (Fin m) (freeLt (FinOrder m)))
        (fun i => (FreeDom.gen (σ₂ i) : (FreeAlg (Fin m) (freeLt (FinOrder m))).Dom)) p₂.term)) :=
    (freeLt_mapFreeDom (FinOrder m) I c hc _ _).mpr hfin
  have hc1_eq : mapFreeDom c (evalTerm (FreeAlg (Fin m) (freeLt (FinOrder m)))
      (fun i => (FreeDom.gen (σ₁ i) : (FreeAlg (Fin m) (freeLt (FinOrder m))).Dom)) p₁.term) =
      evalFree I p₁ :=
    Eq.trans
      (evalTerm_FreeAlg (α := Fin m) (β := I.Carrier) (freeLt (FinOrder m)) (freeLt I) c σ₁ p₁.term).symm
      (by congr 1; funext i; exact congrArg FreeDom.gen (hσ₁ i))
  have hc2_eq : mapFreeDom c (evalTerm (FreeAlg (Fin m) (freeLt (FinOrder m)))
      (fun i => (FreeDom.gen (σ₂ i) : (FreeAlg (Fin m) (freeLt (FinOrder m))).Dom)) p₂.term) =
      evalFree I p₂ :=
    Eq.trans
      (evalTerm_FreeAlg (α := Fin m) (β := I.Carrier) (freeLt (FinOrder m)) (freeLt I) c σ₂ p₂.term).symm
      (by congr 1; funext i; exact congrArg FreeDom.gen (hσ₂ i))
  rw [hc1_eq, hc2_eq] at hI
  exact hI

theorem part2_wf_nat : WellFounded (emLt B₀ NatOrder) :=
  Subrelation.wf (fun {_ _} h => emLt_B₀_to_freeLt NatOrder _ _ h)
    (InvImage.wf (evalFree NatOrder) wf_freeLt_Nat)

theorem part2_not_wf_omegaPlusOne : ¬ WellFounded (emLt B₀ OmegaPlusOne) := by
  intro hwf
  let p : Nat → PreElem L₀ OmegaPlusOne :=
    fun k => emEval2 OmegaPlusOne t₀ (some k) none trivial
  have hdesc : ∀ k : Nat, emLt B₀ OmegaPlusOne (p (k + 1)) (p k) := by
    intro k
    let c : Fin 3 → Option Nat := fun i =>
      if i.val = 0 then some k else if i.val = 1 then some (k + 1) else none
    have hc : IsStrictInc OmegaPlusOne c := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp [c, OmegaPlusOne, omegaPlusOneLt]
    let σ₁ : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
    let σ₂ : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
    refine ⟨3, c, hc, σ₁, σ₂, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro j; fin_cases j <;> rfl
    · dsimp [EMBlueprint.holds, Satisfies, B₀, FreeStruct, t₀, renameTerm, evalTerm]
      change freeLt RatOrder
        (.app (.gen (B₀.seq 1)) (.gen (B₀.seq 2)))
        (.app (.gen (B₀.seq 0)) (.gen (B₀.seq 2)))
      have h12 : RatOrder.lt (B₀.seq 1) (B₀.seq 2) := B₀.seq_strict 1 2 (by omega)
      have h02 : RatOrder.lt (B₀.seq 0) (B₀.seq 2) := B₀.seq_strict 0 2 (by omega)
      have h01 : RatOrder.lt (B₀.seq 0) (B₀.seq 1) := B₀.seq_strict 0 1 (by omega)
      dsimp [freeLt, freeKind]
      rw [if_pos h12, if_pos h02]
      exact Or.inr ⟨rfl, h01⟩
  have hrec : ∀ x : PreElem L₀ OmegaPlusOne, Acc (emLt B₀ OmegaPlusOne) x →
      ∀ k : Nat, x ≠ p k := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro k hxk
      subst hxk
      exact ih (p (k + 1)) (hdesc k) (k + 1) rfl
  exact hrec (p 0) (hwf.apply (p 0)) 0 rfl

theorem part2_lt_indisc (γ δ : Nat) (h : NatOrder.lt γ δ) :
    emLt B₀ NatOrder (emEval2 NatOrder t₀ γ δ h) (emIndisc L₀ NatOrder γ) := by
  let c : Fin 2 → Nat := fun i => if i.val = 0 then γ else δ
  have hc : IsStrictInc NatOrder c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    exact h
  let σ₁ : Fin 2 → Fin 2 := id
  let σ₂ : Fin 1 → Fin 2 := fun _ => ⟨0, by omega⟩
  refine ⟨2, c, hc, σ₁, σ₂, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro j; fin_cases j; rfl
  · dsimp [EMBlueprint.holds, Satisfies, B₀, FreeStruct, t₀, emIndisc, renameTerm, evalTerm]
    change freeLt RatOrder
      (.app (.gen (B₀.seq 0)) (.gen (B₀.seq 1)))
      (.gen (B₀.seq 0))
    have h01 : RatOrder.lt (B₀.seq 0) (B₀.seq 1) := B₀.seq_strict 0 1 (by omega)
    dsimp [freeLt, freeKind]
    rw [if_pos h01]
    trivial

theorem part2_not_eqv (γ δ₁ δ₂ : Nat) (h₁ : NatOrder.lt γ δ₁) (h₂ : NatOrder.lt γ δ₂)
    (hlt : NatOrder.lt δ₁ δ₂) :
    ¬ emEqv B₀ NatOrder (emEval2 NatOrder t₀ γ δ₁ h₁) (emEval2 NatOrder t₀ γ δ₂ h₂) := by
  intro ⟨m, c, _, σ₁, σ₂, hσ₁, hσ₂, hholds⟩
  dsimp [emEval2] at σ₁ σ₂ hσ₁ hσ₂
  change FreeDom.app (.gen ((σ₁ ⟨0, by omega⟩).val : Rat)) (.gen ((σ₁ ⟨1, by omega⟩).val : Rat)) =
    FreeDom.app (.gen ((σ₂ ⟨0, by omega⟩).val : Rat)) (.gen ((σ₂ ⟨1, by omega⟩).val : Rat)) at hholds
  injection hholds with _ hright
  have hseq : ((σ₁ ⟨1, by omega⟩).val : Rat) = ((σ₂ ⟨1, by omega⟩).val : Rat) := by
    injection hright
  have hval : (σ₁ ⟨1, by omega⟩).val = (σ₂ ⟨1, by omega⟩).val :=
    Nat.cast_injective hseq
  have hfin : σ₁ ⟨1, by omega⟩ = σ₂ ⟨1, by omega⟩ := Fin.ext hval
  have h1' : c (σ₁ ⟨1, by omega⟩) = δ₁ := hσ₁ ⟨1, by omega⟩
  have h2' : c (σ₂ ⟨1, by omega⟩) = δ₂ := hσ₂ ⟨1, by omega⟩
  rw [hfin, h2'] at h1'
  rw [← h1'] at hlt
  exact NatOrder.irrefl δ₂ hlt

end OMA.P_mo_377207

theorem OMA.solution : type_of% @OMA.S_mo_377207.main := by
  refine ⟨OMA.P_mo_377207.part1, ?_, OMA.P_mo_377207.part3⟩
  refine ⟨OMA.P_mo_377207.L₀, OMA.P_mo_377207.B₀, OMA.P_mo_377207.t₀,
    OMA.P_mo_377207.part2_wf_nat, OMA.P_mo_377207.part2_not_wf_omegaPlusOne, ?_,
    OMA.P_mo_377207.part2_lt_indisc, OMA.P_mo_377207.part2_not_eqv⟩
  intro I hI hwfI
  have hwo : IsWellOrder OmegaPlusOne := by
    refine ⟨fun x => ?_⟩
    cases x with
    | some n =>
      induction n using Nat.strong_induction_on with
      | h n ih =>
        refine Acc.intro (some n) (fun y hy => ?_)
        cases y with
        | none => exact False.elim hy
        | some m => exact ih m hy
    | none =>
      refine Acc.intro none (fun y hy => ?_)
      cases y with
      | none => exact False.elim hy
      | some m =>
        clear hy
        induction m using Nat.strong_induction_on with
        | h m ih =>
          refine Acc.intro (some m) (fun z hz => ?_)
          cases z with
          | none => exact False.elim hz
          | some k => exact ih k hz
  exact OMA.P_mo_377207.part2_not_wf_omegaPlusOne
    (OMA.P_mo_377207.part1 OMA.P_mo_377207.L₀ OMA.P_mo_377207.B₀ I hI hwfI OmegaPlusOne hwo)
