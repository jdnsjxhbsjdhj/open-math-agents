import OMAStatements.S_mo_261950
import Mathlib

namespace OMA_Helpers
open CategoryTheory Simplicial Opposite OMA.S_mo_261950

variable {G : Type} [AddCommGroup G]

lemma dC_comp {p m m' : ℕ} (c : (⦋p⦌ ⟶ ⦋m⦌) → G) (θ : ⦋m'⦌ ⟶ ⦋m⦌) (τ : ⦋p + 1⦌ ⟶ ⦋m'⦌) :
    dC (fun σ => c (σ ≫ θ)) τ = dC c (τ ≫ θ) := by
  simp [dC, Category.assoc]

lemma dC_pull (Y : SSet.{0}) {p m : ℕ} (w : Y.obj (op ⦋p⦌) → G) (y : Y.obj (op ⦋m⦌)) :
    dC (pull Y w y) = pull Y (dY Y w) y := by
  funext τ
  simp [dC, pull, dY]

lemma pull_map (Y : SSet.{0}) {p m m' : ℕ} (w : Y.obj (op ⦋p⦌) → G) (y : Y.obj (op ⦋m⦌))
    (θ : ⦋m'⦌ ⟶ ⦋m⦌) (σ : ⦋p⦌ ⟶ ⦋m'⦌) :
    pull Y w (Y.map θ.op y) σ = pull Y w y (σ ≫ θ) := by
  simp [pull]

lemma dC_add {p m : ℕ} (c d : (⦋p⦌ ⟶ ⦋m⦌) → G) (τ) :
    dC (fun σ => c σ + d σ) τ = dC c τ + dC d τ := by
  simp [dC, Finset.sum_add_distrib]

lemma dC_sub {p m : ℕ} (c d : (⦋p⦌ ⟶ ⦋m⦌) → G) (τ) :
    dC (fun σ => c σ - d σ) τ = dC c τ - dC d τ := by
  simp [dC, Finset.sum_sub_distrib, smul_sub]

lemma act_ex {Y : SSet.{0}} {q : ℕ} {z : Y.obj (op ⦋q + 1⦌) → G} {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (x : Tw Y z m) : ∃ x' : Tw Y z m', Act θ x x' := by
  refine ⟨⟨(Y.map θ.op x.1.1, fun σ => x.1.2 (σ ≫ θ)), ?_⟩, rfl, fun _ => rfl⟩
  funext τ
  show dC (fun σ => x.1.2 (σ ≫ θ)) τ = _
  rw [dC_comp, x.2, pull_map]

/-- cone with apex the initial vertex -/
def cone {p m : ℕ} (σ : ⦋p⦌ ⟶ ⦋m⦌) : ⦋p + 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom ⟨Fin.cons (α := fun _ => Fin (m + 1)) 0 (fun a => σ.toOrderHom a), by
    intro a b hab
    induction a using Fin.cases with
    | zero => simp
    | succ a =>
      induction b using Fin.cases with
      | zero => simp at hab
      | succ b => simpa using σ.toOrderHom.monotone (by simpa using hab)⟩

lemma cone_zero {p m : ℕ} (σ : ⦋p⦌ ⟶ ⦋m⦌) : SimplexCategory.δ 0 ≫ cone σ = σ := by
  ext a : 3
  rfl

lemma cone_succ {p m : ℕ} (σ : ⦋p + 1⦌ ⟶ ⦋m⦌) (i : Fin (p + 2)) :
    SimplexCategory.δ i.succ ≫ cone σ = cone (SimplexCategory.δ i ≫ σ) := by
  ext a : 3
  induction a using Fin.cases with
  | zero =>
    show (Fin.cons (α := fun _ => Fin (m + 1)) 0 (fun a => σ.toOrderHom a) : Fin (p + 3) → _)
      (i.succ.succAbove 0) = 0
    simp
  | succ a =>
    show (Fin.cons (α := fun _ => Fin (m + 1)) 0 (fun a => σ.toOrderHom a) : Fin (p + 3) → _)
      (i.succ.succAbove a.succ) = σ.toOrderHom (i.succAbove a)
    rw [Fin.succ_succAbove_succ]
    rfl

lemma acyclic {q m : ℕ} (P : (⦋q + 1⦌ ⟶ ⦋m⦌) → G) (hP : dC P = 0) :
    dC (fun σ => P (cone σ)) = P := by
  funext τ
  have h := congrFun hP (cone τ)
  simp only [dC] at h ⊢
  rw [Fin.sum_univ_succ] at h
  simp only [cone_zero, cone_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, Pi.zero_apply] at h
  exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)).symm

/-- The monotone self-map moving r to an adjacent s and fixing everything else. -/
def push {m : ℕ} (r s : Fin (m + 1)) (h : s.val = r.val + 1 ∨ r.val = s.val + 1) :
    Fin (m + 1) →o Fin (m + 1) :=
  ⟨fun x => if x = r then s else x, by
    intro a b hab
    show (if a = r then s else a) ≤ (if b = r then s else b)
    simp only [Fin.le_def, Fin.ext_iff] at hab ⊢
    split_ifs <;> omega⟩

/-- One step of the Moore filling algorithm. -/
lemma step {q m : ℕ} (P : (⦋q + 1⦌ ⟶ ⦋m⦌) → G) (X c : (⦋q⦌ ⟶ ⦋m⦌) → G) (hc : dC c = P)
    (S : Fin (m + 1) → Prop) (r s : Fin (m + 1)) (h : s.val = r.val + 1 ∨ r.val = s.val + 1)
    (hX : ∀ τ : ⦋q + 1⦌ ⟶ ⦋m⦌, (∀ a, τ.toOrderHom a ≠ r) → dC X τ = P τ)
    (hS : ∀ j, S j → ∀ σ : ⦋q⦌ ⟶ ⦋m⦌, (∀ a, σ.toOrderHom a ≠ j) → c σ = X σ)
    (hSE : ∀ j, S j → s ≠ j) :
    ∃ c' : (⦋q⦌ ⟶ ⦋m⦌) → G, dC c' = P ∧
      ∀ j, (S j ∨ j = r) → ∀ σ : ⦋q⦌ ⟶ ⦋m⦌, (∀ a, σ.toOrderHom a ≠ j) → c' σ = X σ := by
  have hE : ∀ x, x ≠ r → push r s h x = x := fun x hx => if_neg hx
  have hE' : push r s h r = s := if_pos rfl
  have hr : ∀ x, push r s h x ≠ r := by
    intro x
    by_cases hx : x = r
    · rw [hx, hE', ne_eq, Fin.ext_iff]; omega
    · rw [hE x hx]; exact hx
  let e : ⦋m⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom (push r s h)
  refine ⟨fun σ => c σ + (X (σ ≫ e) - c (σ ≫ e)), ?_, ?_⟩
  · funext τ
    rw [dC_add c (fun σ => X (σ ≫ e) - c (σ ≫ e)),
      dC_sub (fun σ => X (σ ≫ e)) (fun σ => c (σ ≫ e)), dC_comp, dC_comp, hc,
      hX (τ ≫ e) (fun a => hr _)]
    simp
  · rintro j hj σ hσ
    by_cases hjr : j = r
    · subst hjr
      have : σ ≫ e = σ := by
        ext a : 3
        exact hE _ (hσ a)
      simp [this]
    · have hs := hj.resolve_right hjr
      have h2 : c (σ ≫ e) = X (σ ≫ e) := by
        refine hS j hs _ fun a => ?_
        show push r s h (σ.toOrderHom a) ≠ j
        by_cases h : σ.toOrderHom a = r
        · rw [h, hE']; exact hSE j hs
        · rw [hE _ h]; exact hσ a
      simp only [h2, hS j hs σ hσ, sub_self, add_zero]

lemma fill {q m : ℕ} (P : (⦋q + 1⦌ ⟶ ⦋m⦌) → G) (hP : dC P = 0) (X : (⦋q⦌ ⟶ ⦋m⦌) → G)
    (i : Fin (m + 1))
    (hX : ∀ r, r ≠ i → ∀ τ : ⦋q + 1⦌ ⟶ ⦋m⦌, (∀ a, τ.toOrderHom a ≠ r) → dC X τ = P τ) :
    ∃ c : (⦋q⦌ ⟶ ⦋m⦌) → G, dC c = P ∧
      ∀ j, j ≠ i → ∀ σ : ⦋q⦌ ⟶ ⦋m⦌, (∀ a, σ.toOrderHom a ≠ j) → c σ = X σ := by
  have hi := i.isLt
  have A : ∀ r : ℕ, r ≤ i.val → ∃ c : (⦋q⦌ ⟶ ⦋m⦌) → G, dC c = P ∧
      ∀ j : Fin (m + 1), j.val < r → ∀ σ : ⦋q⦌ ⟶ ⦋m⦌, (∀ a, σ.toOrderHom a ≠ j) → c σ = X σ := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨_, acyclic P hP, fun j hj => absurd hj (by omega)⟩
    | succ r ih =>
      intro hr
      obtain ⟨c, hc, hS⟩ := ih (by omega)
      obtain ⟨c', h1, h2⟩ := step P X c hc (fun j => j.val < r) ⟨r, by omega⟩ ⟨r + 1, by omega⟩
        (Or.inl rfl) (hX _ (by rw [ne_eq, Fin.ext_iff]; show ¬ r = _; omega)) hS
        (by intro j hj; rw [ne_eq, Fin.ext_iff]; show ¬ r + 1 = _; omega)
      refine ⟨c', h1, fun j hj => h2 j ?_⟩
      simp only [Fin.ext_iff]; omega
  have B : ∀ t : ℕ, ∃ c : (⦋q⦌ ⟶ ⦋m⦌) → G, dC c = P ∧
      ∀ j : Fin (m + 1), (j.val ≠ i.val ∧ (j.val < i.val ∨ m < j.val + t)) →
        ∀ σ : ⦋q⦌ ⟶ ⦋m⦌, (∀ a, σ.toOrderHom a ≠ j) → c σ = X σ := by
    intro t
    induction t with
    | zero =>
      obtain ⟨c, hc, hS⟩ := A i.val le_rfl
      exact ⟨c, hc, fun j hj => hS j (by omega)⟩
    | succ t ih =>
      obtain ⟨c, hc, hS⟩ := ih
      by_cases hit : i.val + t < m
      · obtain ⟨c', h1, h2⟩ := step P X c hc
          (fun j => j.val ≠ i.val ∧ (j.val < i.val ∨ m < j.val + t)) ⟨m - t, by omega⟩
          ⟨m - t - 1, by omega⟩ (Or.inr (by show m - t = m - t - 1 + 1; omega))
          (hX _ (by rw [ne_eq, Fin.ext_iff]; show ¬ m - t = _; omega)) hS
          (by intro j hj; rw [ne_eq, Fin.ext_iff]; show ¬ m - t - 1 = _; omega)
        refine ⟨c', h1, fun j hj => h2 j ?_⟩
        simp only [Fin.ext_iff]; omega
      · exact ⟨c, hc, fun j hj => hS j (by omega)⟩
  obtain ⟨c, hc, h⟩ := B (m + 1)
  exact ⟨c, hc, fun j hj => h j ⟨fun h => hj (Fin.ext h), by omega⟩⟩

/-- Glue compatible lifts on the faces satisfying S to one cochain. -/
lemma glue {Y : SSet.{0}} {q m : ℕ} {z : Y.obj (op ⦋q + 1⦌) → G} (S : Fin (m + 2) → Prop)
    (y : Y.obj (op ⦋m + 1⦌)) (h : ∀ j, S j → Tw Y z m)
    (hy : ∀ j hj, (h j hj).1.1 = Y.map (SimplexCategory.δ j).op y)
    (hc : ∀ j hj k hk (p : ℕ) (α β : ⦋p⦌ ⟶ ⦋m⦌),
          α ≫ SimplexCategory.δ j = β ≫ SimplexCategory.δ k →
          ∀ x x' : Tw Y z p, Act α (h j hj) x → Act β (h k hk) x' → x = x') :
    ∃ X : (⦋q⦌ ⟶ ⦋m + 1⦌) → G,
      (∀ j hj τ, X (τ ≫ SimplexCategory.δ j) = (h j hj).1.2 τ) ∧
      ∀ j, S j → ∀ τ : ⦋q + 1⦌ ⟶ ⦋m + 1⦌, (∀ a, τ.toOrderHom a ≠ j) → dC X τ = pull Y z y τ := by
  classical
  let X : (⦋q⦌ ⟶ ⦋m + 1⦌) → G := fun σ =>
    if H : ∃ (j : Fin (m + 2)) (_ : S j) (τ : ⦋q⦌ ⟶ ⦋m⦌), τ ≫ SimplexCategory.δ j = σ then
      (h H.choose H.choose_spec.choose).1.2 H.choose_spec.choose_spec.choose else 0
  have hX : ∀ j hj τ, X (τ ≫ SimplexCategory.δ j) = (h j hj).1.2 τ := by
    intro j hj τ
    have H : ∃ (k : Fin (m + 2)) (_ : S k) (τ' : ⦋q⦌ ⟶ ⦋m⦌),
      τ' ≫ SimplexCategory.δ k = τ ≫ SimplexCategory.δ j := ⟨j, hj, τ, rfl⟩
    have e : X (τ ≫ SimplexCategory.δ j) =
      (h H.choose H.choose_spec.choose).1.2 H.choose_spec.choose_spec.choose := dif_pos H
    rw [e]
    obtain ⟨x, hx⟩ := act_ex H.choose_spec.choose_spec.choose (h H.choose H.choose_spec.choose)
    obtain ⟨x', hx'⟩ := act_ex τ (h j hj)
    have := hc _ _ _ _ _ _ _ H.choose_spec.choose_spec.choose_spec x x' hx hx'
    subst this
    have a := hx.2 (𝟙 _)
    have b := hx'.2 (𝟙 _)
    rw [Category.id_comp] at a b
    rw [← a, ← b]
  refine ⟨X, hX, fun j hj τ hτ => ?_⟩
  rw [← SimplexCategory.factor_δ_spec τ j hτ, ← dC_comp, ← pull_map, ← hy j hj, ← (h j hj).2]
  congr 1
  funext σ
  exact hX j hj σ

lemma miss {p m : ℕ} (hpm : p < m) (σ : ⦋p⦌ ⟶ ⦋m⦌) : ∃ j, ∀ a, σ.toOrderHom a ≠ j := by
  by_contra H
  push Not at H
  have := Fintype.card_le_of_surjective (fun a : Fin (p + 1) => (σ.toOrderHom a : Fin (m + 1))) H
  simp at this
  omega

end OMA_Helpers

open CategoryTheory Simplicial Opposite OMA.S_mo_261950 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_261950.main := by
  intro G _ Y q z hz
  have hP : ∀ (m : ℕ) (y : Y.obj (op ⦋m⦌)), dC (pull Y z y) = 0 := by
    intro m y
    rw [dC_pull, hz]; rfl
  refine ⟨fun m m' θ x => act_ex θ x, fun m y => ⟨⟨(y, _), acyclic _ (hP m y)⟩, rfl⟩, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro _ m y
    haveI : Finite (⦋q⦌ ⟶ ⦋m⦌) := Finite.of_injective
      (fun σ => (fun a => σ.toOrderHom a : Fin (q + 1) → Fin (m + 1)))
      (fun a b hab => by ext x : 3; exact congrFun hab x)
    refine Finite.of_injective (fun x => x.1.1.2 : _ → ((⦋q⦌ ⟶ ⦋m⦌) → G)) ?_
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ hab
    exact Subtype.ext (Subtype.ext (Prod.ext (hx.trans hx'.symm) hab))
  · intro m i y h hy hc
    obtain ⟨X, h1, h2⟩ := glue (fun j => j ≠ i) y h hy hc
    obtain ⟨c, hc1, hc2⟩ := fill (pull Y z y) (hP _ y) X i h2
    refine ⟨⟨(y, c), hc1⟩, rfl, fun j hj => ⟨hy j hj, fun σ => ?_⟩⟩
    rw [← h1 j hj σ]
    exact (hc2 j hj (σ ≫ SimplexCategory.δ j)
      (fun a => Fin.succAbove_ne j (σ.toOrderHom a))).symm
  · intro m hm y h hy hc
    obtain ⟨X, h1, h2⟩ := glue (fun _ => True) y (fun j _ => h j) (fun j _ => hy j)
      (fun j _ k _ => hc j k)
    refine ⟨⟨(y, X), ?_⟩, ⟨rfl, fun j => ⟨hy j, fun σ => (h1 j trivial σ).symm⟩⟩, ?_⟩
    · funext τ
      obtain ⟨j, hj⟩ := miss (by omega) τ
      exact h2 j trivial τ hj
    · rintro x ⟨hx, hx2⟩
      refine Subtype.ext (Prod.ext hx ?_)
      funext σ
      obtain ⟨j, hj⟩ := miss (by omega) σ
      show x.1.2 σ = X σ
      rw [← SimplexCategory.factor_δ_spec σ j hj, h1 j trivial, (hx2 j).2]
  · constructor
    · rintro ⟨s, hs, hs2⟩
      refine ⟨fun y => (s q y).1.2 (𝟙 _), ?_⟩
      funext y
      have h := congrFun (s (q + 1) y).2 (𝟙 _)
      rw [hs] at h
      simp only [pull, op_id, FunctorToTypes.map_id_apply] at h
      rw [← h]
      simp only [dY, dC]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hs2 _ _ (SimplexCategory.δ i) y).2, Category.id_comp, Category.comp_id]
    · rintro ⟨w, rfl⟩
      exact ⟨fun m y => ⟨(y, pull Y w y), dC_pull Y w y⟩, fun _ _ => rfl,
        fun m m' θ y => ⟨rfl, fun σ => pull_map Y w y θ σ⟩⟩
  · intro w
    have k : ∀ m (y : Y.obj (op ⦋m⦌)), dC (pull Y w y) = pull Y (dY Y w) y :=
      fun m y => dC_pull Y w y
    refine ⟨fun m => ⟨fun x => ⟨(x.1.1, fun σ => x.1.2 σ + pull Y w x.1.1 σ), ?_⟩,
      fun x => ⟨(x.1.1, fun σ => x.1.2 σ - pull Y w x.1.1 σ), ?_⟩, ?_, ?_⟩, fun _ _ => rfl, ?_⟩
    · funext τ
      show dC (fun σ => x.1.2 σ + pull Y w x.1.1 σ) τ = _
      rw [dC_add, x.2, k]; rfl
    · funext τ
      show dC (fun σ => x.1.2 σ - pull Y w x.1.1 σ) τ = _
      rw [dC_sub, x.2, k]
      simp [pull]
    · intro x
      exact Subtype.ext (Prod.ext rfl (funext fun σ => add_sub_cancel_right _ _))
    · intro x
      exact Subtype.ext (Prod.ext rfl (funext fun σ => sub_add_cancel _ _))
    · rintro m m' θ x x' ⟨h1, h2⟩
      refine ⟨h1, fun σ => ?_⟩
      show x'.1.2 σ + pull Y w x'.1.1 σ = x.1.2 (σ ≫ θ) + pull Y w x.1.1 (σ ≫ θ)
      rw [h2, h1, pull_map]
