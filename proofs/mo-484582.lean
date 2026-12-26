import OMAStatements.S_mo_484582
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_484582

def renT {m m' : ℕ} (f : Fin m → Fin m') : NatTerm m → NatTerm m'
  | .var i => .var (f i)
  | .zero => .zero
  | .succ t => .succ (renT f t)
  | .add a b => .add (renT f a) (renT f b)
  | .mul a b => .mul (renT f a) (renT f b)

theorem renT_eval {m m' : ℕ} (f : Fin m → Fin m') (ρ : Fin m' → ℕ) (t : NatTerm m) :
    (renT f t).eval ρ = t.eval (fun i => ρ (f i)) := by
  induction t <;> simp_all [renT, NatTerm.eval]

def lift {m m' : ℕ} (f : Fin m → Fin m') : Fin (m + 1) → Fin (m' + 1) :=
  Fin.cons 0 (fun i => (f i).succ)

theorem cons_lift {T : Type} {m m' : ℕ} (f : Fin m → Fin m') (a : T) (ρ : Fin m' → T) :
    (fun i => (Fin.cons a ρ : Fin (m' + 1) → T) (lift f i)) = Fin.cons a (fun i => ρ (f i)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [lift]

def ren : ∀ {m k m' k' : ℕ}, (Fin m → Fin m') → (Fin k → Fin k') → L2Formula m k → L2Formula m' k'
  | _, _, _, _, f, _, .eq a b => .eq (renT f a) (renT f b)
  | _, _, _, _, f, g, .memSet t j => .memSet (renT f t) (g j)
  | _, _, _, _, f, _, .memOracle t => .memOracle (renT f t)
  | _, _, _, _, f, g, .not φ => .not (ren f g φ)
  | _, _, _, _, f, g, .and φ ψ => .and (ren f g φ) (ren f g ψ)
  | _, _, _, _, f, g, .exNat φ => .exNat (ren (lift f) g φ)
  | _, _, _, _, f, g, .exSet φ => .exSet (ren f (lift g) φ)

theorem ren_eval (S : Set (Set ℕ)) (X : Set ℕ) {m k : ℕ} (φ : L2Formula m k) :
    ∀ {m' k' : ℕ} (f : Fin m → Fin m') (g : Fin k → Fin k') (ρ : Fin m' → ℕ)
      (σ : Fin k' → Set ℕ),
    (ren f g φ).eval S X ρ σ ↔ φ.eval S X (fun i => ρ (f i)) (fun i => σ (g i)) := by
  induction φ with
  | eq a b => intros; simp [ren, L2Formula.eval, renT_eval]
  | memSet t j => intros; simp [ren, L2Formula.eval, renT_eval]
  | memOracle t => intros; simp [ren, L2Formula.eval, renT_eval]
  | not φ ih => intros; simp only [ren, L2Formula.eval, ih]
  | and φ ψ ih1 ih2 => intros; simp only [ren, L2Formula.eval, ih1, ih2]
  | exNat φ ih => intros; simp only [ren, L2Formula.eval, ih, cons_lift]
  | exSet φ ih => intros; simp only [ren, L2Formula.eval, ih, cons_lift]

def toFO : ∀ {m k : ℕ}, L2Formula m k → SetFO m k
  | _, _, .eq a b => .eqNat a b
  | _, _, .memSet t j => .memNat t j
  | _, _, .memOracle t => .memOracle t
  | _, _, .not φ => .not (toFO φ)
  | _, _, .and φ ψ => .and (toFO φ) (toFO ψ)
  | _, _, .exNat φ => .exNat (toFO φ)
  | _, _, .exSet φ => .exSet (toFO φ)

variable {U : Type} {D : Set U} {memNat : ℕ → U → Prop} {memSet : U → U → Prop} {X : Set ℕ}

theorem toFO_eval {m k : ℕ} (φ : L2Formula m k) :
    ∀ (ρ : Fin m → ℕ) (σ : Fin k → Set ℕ) (u : Fin k → U),
      (∀ j n, n ∈ σ j ↔ memNat n (u j)) →
      (φ.eval (realsOf memNat D) X ρ σ ↔ (toFO φ).eval D memNat memSet X ρ u) := by
  induction φ with
  | eq a b => intros; rfl
  | memSet t j => intro ρ σ u h; exact h _ _
  | memOracle t => intros; rfl
  | not φ ih => intro ρ σ u h; exact not_congr (ih ρ σ u h)
  | and φ ψ ih1 ih2 => intro ρ σ u h; exact and_congr (ih1 ρ σ u h) (ih2 ρ σ u h)
  | exNat φ ih => intro ρ σ u h; exact exists_congr fun n => ih _ σ u h
  | exSet φ ih =>
    intro ρ σ u h
    have key : ∀ (A : Set ℕ) (v : U), (∀ n, n ∈ A ↔ memNat n v) →
        (φ.eval (realsOf memNat D) X ρ (Fin.cons A σ) ↔
          (toFO φ).eval D memNat memSet X ρ (Fin.cons v u)) := by
      intro A v hv
      refine ih _ _ _ fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hv
      · simpa using h j
    constructor
    · rintro ⟨A, ⟨v, hv, hA⟩, H⟩
      exact ⟨v, hv, (key A v hA).1 H⟩
    · rintro ⟨v, hv, H⟩
      exact ⟨{n | memNat n v}, ⟨v, hv, fun n => Iff.rfl⟩, (key _ v fun n => Iff.rfl).2 H⟩

def toL2 (C : RealCoding D memNat memSet X) : ∀ {m k : ℕ}, SetFO m k → L2Formula m k
  | _, _, .eqNat a b => .eq a b
  | _, _, .memOracle t => .memOracle t
  | _, _, .memNat t j => .exNat (.and (.eq (.var 0) (renT Fin.succ t))
      (ren (fun _ => 0) (fun _ => j) C.φMemNat))
  | _, _, .memSet i j => ren Fin.elim0 ![i, j] C.φMemSet
  | _, _, .eqSet i j => ren Fin.elim0 ![i, j] C.φEqSet
  | _, _, .not φ => .not (toL2 C φ)
  | _, _, .and φ ψ => .and (toL2 C φ) (toL2 C ψ)
  | _, _, .exNat φ => .exNat (toL2 C φ)
  | _, _, .exSet φ => .exSet (.and (ren Fin.elim0 (fun _ => 0) C.φCode) (toL2 C φ))

theorem vec1 {T : Type} (a : T) : (fun _ : Fin 1 => a) = ![a] := by
  funext i; fin_cases i; rfl

theorem vec2 {T : Type} {k : ℕ} (r : Fin k → T) (i j : Fin k) :
    (fun a => r ((![i, j] : Fin 2 → Fin k) a)) = ![r i, r j] := by
  funext a; fin_cases a <;> rfl

theorem toL2_eval (C : RealCoding D memNat memSet X) {m k : ℕ} (φ : SetFO m k) :
    ∀ (ρ : Fin m → ℕ) (u : Fin k → U), (∀ j, u j ∈ D) →
      ((toL2 C φ).eval (realsOf memNat D) X ρ (fun j => C.rep (u j)) ↔
        φ.eval D memNat memSet X ρ u) := by
  have e0 : ∀ {m : ℕ} (ρ : Fin m → ℕ),
      (fun i : Fin 0 => ρ (Fin.elim0 i)) = Fin.elim0 := fun ρ => funext fun i => i.elim0
  induction φ with
  | eqNat a b => intros; rfl
  | memOracle t => intros; rfl
  | memNat t j =>
    intro ρ u h
    simp only [toL2, L2Formula.eval, SetFO.eval, ren_eval, renT_eval, NatTerm.eval,
      Fin.cons_zero, Fin.cons_succ, exists_eq_left]
    rw [vec1, vec1]
    exact C.φMemNat_spec _ _ (h j)
  | memSet i j =>
    intro ρ u h
    simp only [toL2, SetFO.eval, ren_eval, e0]
    rw [vec2 (fun j => C.rep (u j))]
    exact C.φMemSet_spec _ (h i) _ (h j)
  | eqSet i j =>
    intro ρ u h
    simp only [toL2, SetFO.eval, ren_eval, e0]
    rw [vec2 (fun j => C.rep (u j))]
    exact C.φEqSet_spec _ (h i) _ (h j)
  | not φ ih => intro ρ u h; exact not_congr (ih ρ u h)
  | and φ ψ ih1 ih2 => intro ρ u h; exact and_congr (ih1 ρ u h) (ih2 ρ u h)
  | exNat φ ih => intro ρ u h; exact exists_congr fun n => ih _ u h
  | exSet φ ih =>
    intro ρ u h
    have key : ∀ v ∈ D, ((toL2 C φ).eval (realsOf memNat D) X ρ
        (Fin.cons (C.rep v) (fun j => C.rep (u j))) ↔
          φ.eval D memNat memSet X ρ (Fin.cons v u)) := by
      intro v hv
      rw [← ih ρ (Fin.cons v u) (fun j => Fin.cases hv h j)]
      have : (Fin.cons (C.rep v) (fun j => C.rep (u j)) : Fin _ → Set ℕ) =
          fun j => C.rep ((Fin.cons v u : Fin _ → U) j) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
      rw [this]
    simp only [toL2, L2Formula.eval, SetFO.eval, ren_eval, e0, Fin.cons_zero]
    constructor
    · rintro ⟨A, hA, hc, H⟩
      rw [vec1] at hc
      obtain ⟨v, hv, rfl⟩ := (C.φCode_spec A hA).1 hc
      exact ⟨v, hv, (key v hv).1 H⟩
    · rintro ⟨v, hv, H⟩
      refine ⟨C.rep v, C.rep_mem v hv, ?_, (key v hv).2 H⟩
      rw [vec1]
      exact (C.φCode_spec _ (C.rep_mem v hv)).2 ⟨v, hv, rfl⟩

theorem def_eq (C : RealCoding D memNat memSet X) :
    DefRealsL2 (realsOf memNat D) X = DefRealsFO D memNat memSet X := by
  ext A
  constructor
  · rintro ⟨k, φ, σ, hσ, H⟩
    choose u hu hs using hσ
    exact ⟨k, toFO φ, u, hu, fun n => (H n).trans (toFO_eval φ _ _ _ hs)⟩
  · rintro ⟨k, φ, u, hu, H⟩
    exact ⟨k, toL2 C φ, fun j => C.rep (u j), fun j => C.rep_mem _ (hu j),
      fun n => (H n).trans (toL2_eval C φ _ _ hu).symm⟩

theorem F_zero (X : Set ℕ) : FefermanM X 0 = ∅ := by
  unfold FefermanM
  rw [WellFounded.fix_eq, if_pos rfl]

theorem F_succ (X : Set ℕ) (β : Ordinal.{0}) :
    FefermanM X (Order.succ β) = DefRealsL2 (FefermanM X β) X := by
  have h : ∃ γ : Ordinal.{0}, Order.succ β = Order.succ γ := ⟨β, rfl⟩
  have hc : Classical.choose h = β := (Order.succ_injective (Classical.choose_spec h)).symm
  have hz : Order.succ β ≠ 0 := Order.succ_ne_bot β
  refine Eq.trans ?_ (congrArg (fun γ => DefRealsL2 (FefermanM X γ) X) hc)
  unfold FefermanM
  rw [WellFounded.fix_eq, if_neg hz, dif_pos h]

theorem F_lim (X : Set ℕ) (γ : Ordinal.{0}) (h0 : γ ≠ 0) (h : ¬ ∃ β, γ = Order.succ β) :
    FefermanM X γ = ⋃ (β : Ordinal.{0}) (_ : β < γ), FefermanM X β := by
  unfold FefermanM
  rw [WellFounded.fix_eq, if_neg h0, dif_neg h]

theorem sub_def (S : Set (Set ℕ)) (X : Set ℕ) : S ⊆ DefRealsL2 S X := fun A hA =>
  ⟨1, .memSet (.var 0) 0, fun _ => A, fun _ => hA, fun _ => Iff.rfl⟩

theorem F_mono (X : Set ℕ) (α : Ordinal.{0}) : ∀ β ≤ α, FefermanM X β ⊆ FefermanM X α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro β hβ
    rcases hβ.eq_or_lt with rfl | hlt
    · exact subset_rfl
    by_cases h : ∃ γ, α = Order.succ γ
    · obtain ⟨γ, rfl⟩ := h
      rw [F_succ]
      exact (ih γ (Order.lt_succ γ) β (Order.lt_succ_iff.1 hlt)).trans (sub_def _ X)
    · rw [F_lim X α (fun h0 => by subst h0; exact not_lt_bot hlt) h]
      exact Set.subset_iUnion₂_of_subset β hlt subset_rfl

end OMA_Helpers

open OMA.S_mo_484582 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_484582.main := by
  intro X U memNat memSet L α h0 hs hl
  refine ⟨F_mono X α, fun hC => ?_⟩
  have key : ∀ β ≤ α, FefermanM X β = realsOf memNat (L β) := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβ
      by_cases hz : β = 0
      · subst hz
        rw [F_zero, h0]
        ext A
        simp [realsOf]
      by_cases h : ∃ γ, β = Order.succ γ
      · obtain ⟨γ, rfl⟩ := h
        have hlt := Order.lt_succ γ
        obtain ⟨C⟩ := hC γ (hlt.trans_le hβ)
        rw [F_succ, hs, ih γ hlt (hlt.le.trans hβ), def_eq C]
      · rw [F_lim X β hz h, hl β hz (fun γ hγ => h ⟨γ, hγ⟩)]
        ext A
        simp only [Set.mem_iUnion, realsOf, Set.mem_setOf_eq]
        constructor
        · rintro ⟨γ, hγ, hA⟩
          rw [ih γ hγ (hγ.le.trans hβ)] at hA
          obtain ⟨u, hu, H⟩ := hA
          exact ⟨u, ⟨γ, hγ, hu⟩, H⟩
        · rintro ⟨u, ⟨γ, hγ, hu⟩, H⟩
          refine ⟨γ, hγ, ?_⟩
          rw [ih γ hγ (hγ.le.trans hβ)]
          exact ⟨u, hu, H⟩
  exact ⟨key, by rw [key α le_rfl]⟩
