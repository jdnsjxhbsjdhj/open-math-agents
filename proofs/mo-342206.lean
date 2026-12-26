import OMAStatements.S_mo_342206
import Mathlib

namespace Aux342206
open OMA.S_mo_342206

section
variable {U X : Type} [CompleteLattice U] [CompleteLattice X] {l : X → U} {r : U → X}

lemma push_exists (h : GaloisConnection l r) (m n : ℕ) (φ : Fin (m + 1) →o Fin (n + 1)) :
    ∃ push : Cech r m → Cech r n, GaloisConnection push (Cech.pull r φ) := by
  have key : ∀ S : Set (Cech r n), ∀ i j, r (sInf ((fun w : Cech r n => w.1 i) '' S)) = r (sInf ((fun w : Cech r n => w.1 j) '' S)) := by
    intro S i j
    rw [h.u_sInf, h.u_sInf, iInf_image, iInf_image]
    exact iInf_congr fun w => iInf_congr fun _ => w.2 i j
  refine ⟨fun x => ⟨fun i => sInf ((fun w : Cech r n => w.1 i) '' {w | x ≤ Cech.pull r φ w}), key _⟩, fun x w => ⟨fun hw i => ?_, fun hw i => ?_⟩⟩
  · refine le_trans ?_ (hw (φ i))
    refine le_sInf ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hv i
  · exact sInf_le ⟨w, hw, rfl⟩

lemma tot_const (h : GaloisConnection l r) (x : Tot r) (n : ℕ) (i : Fin (n + 1)) : (x.1 n).1 i = l (r ((x.1 0).1 0)) := by
  set u := (x.1 0).1 0 with hu
  have h01 : ∀ (n : ℕ) (i : Fin (n + 1)), u ≤ (x.1 n).1 i := by
    intro n i
    exact (x.2 0 n ⟨fun _ => i, fun _ _ _ => le_rfl⟩).1 0
  have hrr : r u = r (l (r u)) := (h.u_l_u_eq_u u).symm
  -- the least element for the vertex 1 of the 1-simplex
  let w : Cech r 1 := ⟨![l (r u), u], by
    intro i j; fin_cases i <;> fin_cases j <;> simp [← hrr]⟩
  have h1 : x.1 1 ≤ w := (x.2 0 1 ⟨fun _ => 1, fun _ _ _ => le_rfl⟩).2 (by
    intro i
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this
    exact le_of_eq rfl)
  have h2 : u ≤ l (r u) := (h01 1 0).trans (h1 0)
  have h3 : u = l (r u) := le_antisymm h2 (h.l_u_le u)
  let c : Cech r n := ⟨fun _ => l (r u), fun _ _ => rfl⟩
  have h4 : x.1 n ≤ c := (x.2 0 n ⟨fun _ => i, fun _ _ _ => le_rfl⟩).2 (by
    intro j
    have : j = 0 := Fin.fin_one_eq_zero j
    subst this
    exact h2)
  exact le_antisymm (h4 i) (h3 ▸ h01 n i)

/-- constant family -/
def con (h : GaloisConnection l r) (y : X) : Tot r :=
  ⟨fun n => ⟨fun _ => l y, fun _ _ => rfl⟩, fun m n φ => ⟨fun _ => le_rfl, fun w hw i => by
    have h1 : l y ≤ w.1 (φ 0) := hw 0
    have h2 := (h y _).1 h1
    rw [w.2 (φ 0) i] at h2
    exact (h y _).2 h2⟩⟩

lemma inj_iff (h : GaloisConnection l r) : Function.Injective l ↔ Conservative l := by
  refine ⟨fun hl x y _ e => hl e, fun hc x y e => ?_⟩
  have h1 : l (x ⊔ y) = l x := by rw [h.l_sup, ← e, sup_idem]
  have h2 : l (x ⊔ y) = l y := by rw [h.l_sup, e, sup_idem]
  exact (hc x _ le_sup_left h1.symm).trans (hc y _ le_sup_right h2.symm).symm

lemma eff_iff (h : GaloisConnection l r) : IsEffectiveEpi l r ↔ Function.Injective l := by
  constructor
  · rintro ⟨e, he⟩ x y hxy
    apply e.injective
    apply Subtype.ext; funext n; apply Subtype.ext; funext i
    rw [he, he, hxy]
  · intro hl
    have hle : ∀ x y, l x ≤ l y → x ≤ y := by
      intro x y hxy
      have : l (x ⊔ y) = l y := by rw [h.l_sup]; exact sup_eq_right.2 hxy
      exact le_sup_left.trans (hl this).le
    refine ⟨{ toFun := con h, invFun := fun x => r ((x.1 0).1 0), left_inv := fun y => ?_, right_inv := fun x => ?_, map_rel_iff' := ?_ }, fun y n i => rfl⟩
    · exact hl (h.l_u_l_eq_l y)
    · apply Subtype.ext; funext n; apply Subtype.ext; funext i
      exact (tot_const h x n i).symm
    · intro x y
      exact ⟨fun hh => hle _ _ (hh 0 0), fun hh n i => h.monotone_l hh⟩
end

section
lemma sup_hom {B Q : Type} [Order.Frame B] [CompleteLattice Q] [CommMonoid Q] {g : B → Q} (hg : IsQuantaleHom g) (a b : B) : g (a ⊔ b) = g a ⊔ g b := by
  rw [← sSup_pair, hg.map_sSup, Set.image_pair, sSup_pair]

lemma bot_hom {B Q : Type} [Order.Frame B] [CompleteLattice Q] [CommMonoid Q] {g : B → Q} (hg : IsQuantaleHom g) : g ⊥ = ⊥ := by
  rw [← sSup_empty, hg.map_sSup, Set.image_empty, sSup_empty]

/-- lower sets included in all sets -/
def inc : FrameHom (LowerSet Bool) (Set Bool) where
  toFun s := s
  map_inf' a b := LowerSet.coe_inf a b
  map_top' := LowerSet.coe_top
  map_sSup' S := by simp [LowerSet.coe_sSup, Set.sSup_eq_sUnion, Set.sUnion_image]

lemma set_cases (s : Set Bool) : s = ⊥ ∨ s = {false} ∨ s = {true} ∨ s = ⊤ := by
  by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s
  · right; right; right; ext b; cases b <;> simp [h0, h1]
  · right; left; ext b; cases b <;> simp [h0, h1]
  · right; right; left; ext b; cases b <;> simp [h0, h1]
  · left; ext b; cases b <;> simp [h0, h1]

lemma epi (Q : Type) [CompleteLattice Q] [CommMonoid Q] [IsQuantale Q] (g h : Set Bool → Q) (hg : IsQuantaleHom g) (hh : IsQuantaleHom h)
    (e : ∀ a, g (inc a) = h (inc a)) : g = h := by
  have e0 : g {false} = h {false} := by
    have := e (LowerSet.Iic false)
    have h1 : inc (LowerSet.Iic false) = ({false} : Set Bool) := by
      ext b; cases b <;> simp [inc]
    rwa [h1] at this
  have hinf : ({false} : Set Bool) ⊓ {true} = ⊥ := by ext b; cases b <;> simp
  have hsup : ({false} : Set Bool) ⊔ {true} = ⊤ := by ext b; cases b <;> simp
  have aux : ∀ (g h : Set Bool → Q), IsQuantaleHom g → IsQuantaleHom h → g {false} = h {false} → g {true} = g {true} * h {true} := by
    intro g h hg hh e0
    calc g {true} = g {true} * (h {false} ⊔ h {true}) := by rw [← sup_hom hh, hsup, hh.map_one, mul_one]
      _ = g {true} * h {false} ⊔ g {true} * h {true} := by
        rw [← sSup_pair, mul_sSup_distrib, iSup_pair]
      _ = g {true} * h {true} := by
        rw [← e0, ← hg.map_mul, inf_comm, hinf, bot_hom hg, bot_sup_eq]
  have e1 : g {true} = h {true} := by
    rw [aux g h hg hh e0, mul_comm, ← aux h g hh hg e0.symm]
  funext s
  rcases set_cases s with rfl | rfl | rfl | rfl
  · rw [bot_hom hg, bot_hom hh]
  · exact e0
  · exact e1
  · rw [hg.map_one, hh.map_one]
end
end Aux342206

open OMA.S_mo_342206 Aux342206 in
theorem OMA.solution : type_of% @OMA.S_mo_342206.main := by
  refine ⟨?_, ?_⟩
  · intro U X _ _ l r h
    have hs : Function.Injective l ↔ Function.Surjective r := by
      constructor
      · exact fun hl y => ⟨l y, hl (h.l_u_l_eq_l y)⟩
      · intro hr x y hxy
        obtain ⟨u, rfl⟩ := hr x
        obtain ⟨v, rfl⟩ := hr y
        rw [← h.u_l_u_eq_u u, ← h.u_l_u_eq_u v, hxy]
    refine ⟨push_exists h, fun x => ⟨_, tot_const h x⟩, (eff_iff h).trans (inj_iff h), (eff_iff h).trans hs, fun hf => (eff_iff h).2 ?_⟩
    intro x y hxy
    exact le_antisymm (hf _ _ hxy.le) (hf _ _ hxy.ge)
  · refine ⟨LowerSet Bool, Set Bool, inferInstance, inferInstance, inc, ?_, ?_, fun Q _ _ _ g h hg hh e => epi Q g h hg hh e⟩
    · intro x y _ e
      exact SetLike.coe_injective e
    · intro hs
      obtain ⟨a, ha⟩ := hs {true}
      have h1 : true ∈ (a : Set Bool) := by
        have : (a : Set Bool) = {true} := ha
        rw [this]; rfl
      have h2 : false ∈ (a : Set Bool) := a.lower (Bool.false_le true) h1
      have h3 : (a : Set Bool) = {true} := ha
      rw [h3] at h2
      exact absurd h2 (by simp)
