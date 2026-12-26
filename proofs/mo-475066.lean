import OMAStatements.S_mo_475066
import Mathlib

open OMA.S_mo_475066
open CategoryTheory Limits

universe v u

namespace Aux475066
section fin
theorem ap_comp {X Y Z : FinStar} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.I) : FinStar.ap (f ≫ g) i = (FinStar.ap f i).bind (FinStar.ap g) := rfl
theorem ap_id {X : FinStar} (i : X.I) : FinStar.ap (𝟙 X) i = some i := rfl
theorem fext {X Y : FinStar} {f g : X ⟶ Y} (h : ∀ i, FinStar.ap f i = FinStar.ap g i) : f = g := funext h
theorem zero_ext {X Y : FinStar} [hY : IsEmpty Y.I] (f g : X ⟶ Y) : f = g := fext fun i => by
  rcases h : FinStar.ap f i with _ | j
  · rcases h' : FinStar.ap g i with _ | j
    · rfl
    · exact hY.elim j
  · exact hY.elim j
theorem inert_zero {X Y : FinStar} [hY : IsEmpty Y.I] (f : X ⟶ Y) : Inert f := fun j => hY.elim j

theorem iso_tot {X Y : FinStar} (e : X ≅ Y) (i : X.I) : ∃ j, FinStar.ap e.hom i = some j ∧ FinStar.ap e.inv j = some i := by
  have h : FinStar.ap (e.hom ≫ e.inv) i = some i := by rw [e.hom_inv_id]; rfl
  rw [ap_comp] at h
  rcases hj : FinStar.ap e.hom i with _ | j
  · rw [hj] at h; simp at h
  · rw [hj] at h; exact ⟨j, rfl, h⟩

theorem inert_iso {X Y : FinStar} (e : X ≅ Y) : Inert e.hom := by
  intro j
  obtain ⟨i, h1, h2⟩ := iso_tot e.symm j
  refine ⟨i, h2, fun i' h => ?_⟩
  obtain ⟨j', h3, h4⟩ := iso_tot e i'
  rw [h] at h3
  obtain rfl := Option.some.inj h3
  exact Option.some.inj (h4.symm.trans h1)

theorem inert_comp {X Y Z : FinStar} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Inert f) (hg : Inert g) : Inert (f ≫ g) := by
  intro j
  obtain ⟨y, hy, uy⟩ := hg j
  obtain ⟨x, hx, ux⟩ := hf y
  refine ⟨x, by change FinStar.ap (f ≫ g) x = _; rw [ap_comp, hx]; exact hy, fun x' h => ?_⟩
  change FinStar.ap (f ≫ g) x' = _ at h
  rw [ap_comp] at h
  rcases hj : FinStar.ap f x' with _ | y'
  · rw [hj] at h; simp at h
  · rw [hj] at h
    obtain rfl := uy y' h
    exact ux x' hj

/-- X without the element i -/
def del (X : FinStar) (i : X.I) : FinStar := ⟨{j : X.I // j ≠ i}, have := X.fin; inferInstance⟩
open Classical in
noncomputable def r (X : FinStar) (i : X.I) : X ⟶ del X i := fun j => if h : j = i then none else some ⟨j, h⟩
def s (X : FinStar) (i : X.I) : del X i ⟶ X := fun j => some j.1
theorem r_self (X : FinStar) (i : X.I) : FinStar.ap (r X i) i = none := dif_pos rfl
theorem r_ne (X : FinStar) (i j : X.I) (h : j ≠ i) : FinStar.ap (r X i) j = some ⟨j, h⟩ := dif_neg h
theorem s_ap (X : FinStar) (i : X.I) (j : (del X i).I) : FinStar.ap (s X i) j = some j.1 := rfl
theorem r_inert (X : FinStar) (i : X.I) : Inert (r X i) := by
  intro j
  refine ⟨j.1, r_ne X i j.1 j.2, fun j' h => ?_⟩
  change FinStar.ap (r X i) j' = some j at h
  by_cases h' : j' = i
  · subst h'; rw [r_self] at h; simp at h
  · rw [r_ne X i j' h'] at h; rw [← Option.some.inj h]
theorem del_card (X : FinStar) (i : X.I) (n : ℕ) (h : Nat.card X.I = n + 1) : Nat.card (del X i).I = n := by
  classical
  have := X.fin
  have := Fintype.ofFinite X.I
  change Nat.card {j : X.I // j ≠ i} = n
  rw [Nat.card_eq_fintype_card] at h ⊢
  rw [Fintype.card_subtype_compl, h]
  simp

theorem rs {X Y : FinStar} (i : X.I) (j : (del X i).I) (f : X ⟶ Y) (h : IsRho f j.1) : r X i ≫ s X i ≫ f = f := by
  apply fext
  intro k
  by_cases h' : k = i
  · subst h'
    rw [ap_comp, r_self, h.2.2 k (Ne.symm j.2)]; rfl
  · rw [ap_comp, r_ne X i k h']; rfl
theorem s_rho {X Y : FinStar} (i : X.I) (j : (del X i).I) (f : X ⟶ Y) (h : IsRho f j.1) : IsRho (s X i ≫ f) j := by
  have key : ∀ k : (del X i).I, FinStar.ap (s X i ≫ f) k = FinStar.ap f k.1 := fun k => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨k, hk, uk⟩ := h.1 y
    have hkj : k = j.1 := by
      by_contra hne
      have := h.2.2 k hne
      rw [hk] at this; simp at this
    refine ⟨j, ?_, fun k' hk' => ?_⟩
    · change FinStar.ap (s X i ≫ f) j = _; rw [key, ← hkj]; exact hk
    · exact Subtype.ext ((uk k'.1 hk').trans hkj)
  · obtain ⟨y, hy⟩ := h.2.1; exact ⟨y, hy⟩
  · intro k hk; rw [key]; exact h.2.2 k.1 fun e => hk (Subtype.ext e)

theorem sq {P X Y Y' K : FinStar} [IsEmpty K.I] (i : X.I) (e : P ≅ X) (e' : Y ≅ del X i) (f : P ⟶ Y) (f' : P ⟶ Y') (g : Y ⟶ K) (g' : Y' ⟶ K)
    (h : f ≫ e'.hom = e.hom ≫ r X i) (h' : IsRho (e.inv ≫ f') i) : SegalSquare f f' g g' := by
  have hf : f = (e.hom ≫ r X i) ≫ e'.inv := by rw [← h, Category.assoc, e'.hom_inv_id, Category.comp_id]
  have hf' : f' = e.hom ≫ e.inv ≫ f' := by rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
  refine ⟨?_, ?_, inert_zero g, inert_zero g', zero_ext _ _, ?_, ?_⟩
  · rw [hf]; exact inert_comp (inert_comp (inert_iso e) (r_inert X i)) (inert_iso e'.symm)
  · rw [hf']; exact inert_comp (inert_iso e) h'.1
  · intro k
    obtain ⟨j, hj, -⟩ := iso_tot e k
    by_cases hji : j = i
    · right
      obtain ⟨y, hy⟩ := h'.2.1
      rw [hf', ap_comp, hj, hji]
      change FinStar.ap (e.inv ≫ f') i ≠ none
      rw [hy]; simp
    · left
      obtain ⟨y, hy, -⟩ := iso_tot e'.symm ⟨j, hji⟩
      rw [hf, ap_comp, ap_comp, hj]
      change (FinStar.ap (r X i) j).bind (FinStar.ap e'.inv) ≠ none
      rw [r_ne X i j hji]
      change FinStar.ap e'.inv ⟨j, hji⟩ ≠ none
      rw [show FinStar.ap e'.inv ⟨j, hji⟩ = some y from hy]; simp
  · intro k h1 h2
    exfalso
    obtain ⟨j, hj, -⟩ := iso_tot e k
    have hji : j = i := by
      by_contra hne
      apply h2
      rw [hf', ap_comp, hj]
      exact h'.2.2 j hne
    apply h1
    rw [hf, ap_comp, ap_comp, hj, hji]
    change (FinStar.ap (r X i) i).bind (FinStar.ap e'.inv) = none
    rw [r_self]; rfl
end fin

section cocart
variable {O : Type u} [Category.{v} O] {p : O ⥤ FinStar}

theorem cc {x y w : O} {φ : x ⟶ y} {ψ : y ⟶ w} (h : Cocart p φ) (h' : Cocart p ψ) : Cocart p (φ ≫ ψ) := by
  intro z g k hk
  rw [p.map_comp, Category.assoc] at hk
  obtain ⟨a, ⟨a1, a2⟩, ua⟩ := h g _ hk
  obtain ⟨b, ⟨b1, b2⟩, ub⟩ := h' a k a1.symm
  refine ⟨b, ⟨b1, by rw [Category.assoc, b2, a2]⟩, ?_⟩
  rintro b' ⟨h1, h2⟩
  refine ub b' ⟨h1, ua _ ⟨by rw [p.map_comp, h1], by rw [← Category.assoc, h2]⟩⟩

theorem cx {x y w : O} {φ : x ⟶ y} {ψ : y ⟶ w} (h : Cocart p φ) (h' : Cocart p (φ ≫ ψ)) : Cocart p ψ := by
  intro z g k hk
  obtain ⟨a, ⟨a1, a2⟩, ua⟩ := h' (φ ≫ g) k (by rw [p.map_comp, Category.assoc, hk, p.map_comp])
  have key : ∀ b : w ⟶ z, p.map b = k → φ ≫ ψ ≫ b = φ ≫ g → ψ ≫ b = g := fun b h1 h2 =>
    (h (φ ≫ g) (p.map g) (p.map_comp _ _).symm).unique ⟨by rw [p.map_comp, h1, hk], h2⟩ ⟨rfl, rfl⟩
  refine ⟨a, ⟨a1, key a a1 (by rw [← Category.assoc, a2])⟩, ?_⟩
  rintro b ⟨h1, h2⟩
  exact ua b ⟨h1, by rw [Category.assoc, h2]⟩

theorem ci {x y : O} (φ : x ⟶ y) [IsIso φ] : Cocart p φ := by
  intro z g k hk
  refine ⟨inv φ ≫ g, ⟨by rw [p.map_comp, ← hk, ← Category.assoc, ← p.map_comp, IsIso.inv_hom_id, p.map_id, Category.id_comp], by simp⟩, ?_⟩
  rintro b ⟨-, h2⟩
  rw [← h2]; simp

theorem cu {x y y' : O} {φ : x ⟶ y} {φ' : x ⟶ y'} (h : Cocart p φ) (h' : Cocart p φ') (e : p.obj y ≅ p.obj y') (he : p.map φ ≫ e.hom = p.map φ') :
    ∃ θ : y ≅ y', φ ≫ θ.hom = φ' := by
  obtain ⟨a, ⟨a1, a2⟩, -⟩ := h φ' e.hom he
  obtain ⟨b, ⟨b1, b2⟩, -⟩ := h' φ e.inv (by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id])
  refine ⟨⟨a, b, ?_, ?_⟩, a2⟩
  · exact (h φ (𝟙 _) (Category.comp_id _)).unique ⟨by rw [p.map_comp, a1, b1, e.hom_inv_id], by rw [← Category.assoc, a2, b2]⟩ ⟨p.map_id _, Category.comp_id _⟩
  · exact (h' φ' (𝟙 _) (Category.comp_id _)).unique ⟨by rw [p.map_comp, a1, b1, e.inv_hom_id], by rw [← Category.assoc, b2, a2]⟩ ⟨p.map_id _, Category.comp_id _⟩

/-- factorization through a cocartesian map, target over zero -/
theorem cz {x y c : O} [IsEmpty (p.obj c).I] {φ : x ⟶ y} (h : Cocart p φ) (u : x ⟶ c) : ∃ v : y ⟶ c, φ ≫ v = u := by
  obtain ⟨a, ⟨-, a2⟩, -⟩ := h u (fun _ => none) (zero_ext _ _)
  exact ⟨a, a2⟩
theorem cze {x y c : O} [IsEmpty (p.obj c).I] {φ : x ⟶ y} (h : Cocart p φ) {v w : y ⟶ c} (hh : φ ≫ v = φ ≫ w) : v = w :=
  (h (φ ≫ w) (p.map w) (p.map_comp _ _).symm).unique ⟨zero_ext _ _, hh⟩ ⟨rfl, rfl⟩

theorem lemA (hp : IsGeneralizedOperad p) (c : O) [hc : IsEmpty (p.obj c).I] : ∀ (n : ℕ) (X : FinStar), Nat.card X.I = n →
    ∀ (y : X.I → O) (v : ∀ i, y i ⟶ c), (∀ i, Cocart p (v i)) → ∀ (f : ∀ i, X ⟶ p.obj (y i)), (∀ i, IsRho (f i) i) →
    ∃ (x : O) (e : p.obj x ≅ X) (u : x ⟶ c), Cocart p u ∧ ∃ φ : ∀ i, x ⟶ y i, ∀ i, Cocart p (φ i) ∧ p.map (φ i) = e.hom ≫ f i ∧ φ i ≫ v i = u := by
  intro n
  induction n with
  | zero =>
    intro X hX y v hv f hf
    have := X.fin
    have hE : IsEmpty X.I := Finite.card_eq_zero_iff.1 hX
    exact ⟨c, ⟨fun _ => none, fun _ => none, zero_ext _ _, zero_ext _ _⟩, 𝟙 c, ci _, fun i => hE.elim i, fun i => hE.elim i⟩
  | succ n ih =>
    intro X hX y v hv f hf
    have hne : Nonempty X.I := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [Nat.card_of_isEmpty] at hX; omega
    obtain ⟨i0⟩ := hne
    obtain ⟨x', e', u', hu', φ', hφ'⟩ := ih (del X i0) (del_card X i0 n hX) (fun i => y i.1) (fun i => v i.1) (fun i => hv i.1)
      (fun i => s X i0 ≫ f i.1) (fun i => s_rho i0 i _ (hf i.1))
    have hsq : SegalSquare (r X i0 ≫ e'.inv) (f i0) (p.map u') (p.map (v i0)) :=
      sq i0 (Iso.refl X) e' _ _ _ _ (by simp) (by simpa using hf i0)
    obtain ⟨x, e, φ, φ2, h1, h2, h3, h4, h5⟩ := hp.2.1 u' (v i0) hu' (hv i0) X _ _ hsq
    have hex : ∀ i, ∃ g : x ⟶ y i, Cocart p g ∧ p.map g = e.hom ≫ f i ∧ g ≫ v i = φ ≫ u' := by
      intro i
      by_cases hi : i = i0
      · subst hi; exact ⟨φ2, h2, h4, h5.symm⟩
      · obtain ⟨k1, k2, k3⟩ := hφ' ⟨i, hi⟩
        refine ⟨φ ≫ φ' ⟨i, hi⟩, cc h1 k1, ?_, by rw [Category.assoc, k3]⟩
        rw [p.map_comp, h3, k2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [rs i0 ⟨i, hi⟩ (f i) (hf i)]
    choose g hg using hex
    exact ⟨x, e, φ ≫ u', cc h1 hu', g, hg⟩

theorem lemB (hp : IsGeneralizedOperad p) (c : O) [hc : IsEmpty (p.obj c).I] : ∀ (n : ℕ) (X : FinStar), Nat.card X.I = n →
    ∀ (x : O) (e : p.obj x ≅ X) (u : x ⟶ c), Cocart p u → ∀ (y : X.I → O) (φ : ∀ i, x ⟶ y i) (v : ∀ i, y i ⟶ c),
      (∀ i, Cocart p (φ i)) → (∀ i, IsRho (e.inv ≫ p.map (φ i)) i) → (∀ i, φ i ≫ v i = u) →
      ∀ (z : O) (w : z ⟶ c) (a : ∀ i, z ⟶ y i) (h : p.obj z ⟶ p.obj x), (∀ i, a i ≫ v i = w) → (∀ i, h ≫ p.map (φ i) = p.map (a i)) →
      ∃! g : z ⟶ x, p.map g = h ∧ (∀ i, g ≫ φ i = a i) ∧ g ≫ u = w := by
  intro n
  induction n with
  | zero =>
    intro X hX x e u hu y φ v hφ hr hv z w a h ha hh
    have := X.fin
    have hE : IsEmpty X.I := Finite.card_eq_zero_iff.1 hX
    have hE' : IsEmpty (p.obj x).I := ⟨fun i => by obtain ⟨j, -⟩ := iso_tot e i; exact hE.elim j⟩
    obtain ⟨t, ⟨-, t2⟩, -⟩ := hu (𝟙 x) (fun _ => none) (zero_ext _ _)
    have t3 : t ≫ u = 𝟙 c := cze hu (by rw [← Category.assoc, t2, Category.id_comp, Category.comp_id])
    refine ⟨w ≫ t, ⟨zero_ext _ _, fun i => hE.elim i, by rw [Category.assoc, t3, Category.comp_id]⟩, ?_⟩
    rintro g ⟨-, -, h3⟩
    rw [← h3, Category.assoc, t2, Category.comp_id]
  | succ n ih =>
    intro X hX x e u hu y φ v hφ hr hv z w a h ha hh
    have hne : Nonempty X.I := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [Nat.card_of_isEmpty] at hX; omega
    obtain ⟨i0⟩ := hne
    obtain ⟨x', e', ρ, hρ, hρc⟩ := hp.1 x (del X i0) (e.hom ≫ r X i0) (inert_comp (inert_iso e) (r_inert X i0))
    have hfac : ∀ i : (del X i0).I, p.map ρ ≫ (e'.hom ≫ s X i0 ≫ e.inv ≫ p.map (φ i.1)) = p.map (φ i.1) := by
      intro i
      rw [← Category.assoc, hρ, Category.assoc, rs i0 i _ (hr i.1), ← Category.assoc, e.hom_inv_id, Category.id_comp]
    choose φ' hφ' using fun i : (del X i0).I => (hρc (φ i.1) _ (hfac i)).exists
    obtain ⟨u', hu'⟩ := cz hρc u
    have hu'c : Cocart p u' := cx hρc (by rw [hu']; exact hu)
    obtain ⟨g', ⟨g1, g2, g3⟩, ug⟩ := ih (del X i0) (del_card X i0 n hX) x' e' u' hu'c (fun i => y i.1) φ' (fun i => v i.1)
      (fun i => cx hρc (by rw [(hφ' i).2]; exact hφ i.1))
      (fun i => by rw [(hφ' i).1, Iso.inv_hom_id_assoc]; exact s_rho i0 i _ (hr i.1))
      (fun i => cze hρc (by rw [← Category.assoc, (hφ' i).2, hv, hu'])) z w (fun i => a i.1) (h ≫ p.map ρ) (fun i => ha i.1)
      (fun i => by rw [Category.assoc, ← p.map_comp, (hφ' i).2]; exact hh i.1)
    have hsq : SegalSquare (p.map ρ) (p.map (φ i0)) (p.map u') (p.map (v i0)) := sq i0 e e' _ _ _ _ hρ (hr i0)
    have hvc : Cocart p (v i0) := cx (hφ i0) (by rw [hv]; exact hu)
    obtain ⟨g, ⟨k1, k2, k3⟩, uk⟩ := hp.2.2 ρ (φ i0) u' (v i0) hρc (hφ i0) hu'c hvc (by rw [hu', hv]) hsq g' (a i0) h (by rw [g3, ha])
      g1.symm (hh i0)
    refine ⟨g, ⟨k1, fun i => ?_, by rw [← hu', ← Category.assoc, k2, g3]⟩, ?_⟩
    · by_cases hi : i = i0
      · subst hi; exact k3
      · rw [← (hφ' ⟨i, hi⟩).2, ← Category.assoc, k2]; exact g2 ⟨i, hi⟩
    · rintro b ⟨b1, b2, b3⟩
      refine uk b ⟨b1, ug _ ⟨by rw [p.map_comp, b1], fun i => ?_, by rw [Category.assoc, hu', b3]⟩, b2 i0⟩
      rw [Category.assoc, (hφ' i).2]; exact b2 i.1
end cocart

section member
variable {O : Type u} [Category.{v} O] {p : O ⥤ FinStar} (hp : IsGeneralizedOperad p) (c : O) (hc : IsEmpty (p.obj c).I)

def mk {x : O} (u : x ⟶ c) (hu : Cocart p u) : Member p c := ⟨Over.mk u, hu⟩
def mkH {x y : Member p c} (f : x.obj.left ⟶ y.obj.left) (h : f ≫ y.obj.hom = x.obj.hom) : x ⟶ y := ObjectProperty.homMk (Over.homMk f h)
theorem hE {x y : Member p c} {f g : x ⟶ y} (h : f.hom.left = g.hom.left) : f = g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)
theorem hw {x y : Member p c} (f : x ⟶ y) : f.hom.left ≫ y.obj.hom = x.obj.hom := Over.w f.hom

include hc in
theorem m1 {x y : Member p c} (f : x ⟶ y) (h : Cocart p f.hom.left) : Cocart (memberProj p c) f := by
  intro z g k hk
  obtain ⟨a, ⟨a1, a2⟩, ua⟩ := h g.hom.left k hk
  refine ⟨mkH c a (cze h (by rw [← Category.assoc, a2, hw, hw])), ⟨a1, hE c a2⟩, ?_⟩
  rintro b ⟨b1, b2⟩
  exact hE c (ua _ ⟨b1, by rw [← b2]; rfl⟩)

include hp hc in
theorem lifts (x : Member p c) (J : FinStar) (f : p.obj x.obj.left ⟶ J) (hf : Inert f) :
    ∃ (y : Member p c) (e : p.obj y.obj.left ≅ J) (φ : x ⟶ y), p.map φ.hom.left ≫ e.hom = f ∧ Cocart p φ.hom.left := by
  obtain ⟨y, e, φ, h1, h2⟩ := hp.1 _ J f hf
  obtain ⟨w, hw⟩ := cz h2 x.obj.hom
  exact ⟨mk c w (cx h2 (by rw [hw]; exact x.property)), e, mkH c φ hw, h1, h2⟩

include hp hc in
theorem m2 {x y : Member p c} (f : x ⟶ y) (h : Cocart (memberProj p c) f) (hi : Inert (p.map f.hom.left)) : Cocart p f.hom.left := by
  obtain ⟨y', e, φ, h1, h2⟩ := lifts hp c hc x _ _ hi
  obtain ⟨θ, hθ⟩ := cu (m1 c hc φ h2) h e h1
  have : IsIso θ.hom.hom.left := ⟨θ.inv.hom.left, congrArg (fun t => t.hom.left) θ.hom_inv_id, congrArg (fun t => t.hom.left) θ.inv_hom_id⟩
  have key : Cocart p (φ.hom.left ≫ θ.hom.hom.left) := cc h2 (ci _)
  have e1 : f.hom.left = φ.hom.left ≫ θ.hom.hom.left := by rw [← hθ]; rfl
  rw [e1]
  exact @key

include hp hc in
theorem memOp : IsOperad (memberProj p c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x J f hf
    obtain ⟨y, e, φ, h1, h2⟩ := lifts hp c hc x J f hf
    exact ⟨y, e, φ, h1, m1 c hc φ h2⟩
  · intro X y f hf
    obtain ⟨x, e, u, hu, φ, hφ⟩ := lemA hp c _ X rfl (fun i => (y i).obj.left) (fun i => (y i).obj.hom) (fun i => (y i).property) f hf
    exact ⟨mk c u hu, e, fun i => mkH c (φ i) (hφ i).2.2, fun i => ⟨m1 c hc _ (hφ i).1, (hφ i).2.1⟩⟩
  · intro x y φ hφ z a h hh
    obtain ⟨g, ⟨g1, g2, g3⟩, ug⟩ := lemB hp c _ (p.obj x.obj.left) rfl x.obj.left (Iso.refl _) x.obj.hom x.property (fun i => (y i).obj.left)
      (fun i => (φ i).hom.left) (fun i => (y i).obj.hom) (fun i => m2 hp c hc _ (hφ i).1 (hφ i).2.1)
      (fun i => (hφ i).2) (fun i => hw c _) z.obj.left z.obj.hom (fun i => (a i).hom.left) h (fun i => hw c _) hh
    refine ⟨mkH c g g3, ⟨g1, fun i => hE c (g2 i)⟩, ?_⟩
    rintro b ⟨b1, b2⟩
    exact hE c (ug _ ⟨b1, fun i => by rw [← b2 i]; rfl, hw c b⟩)
end member

section contr
variable {O : Type u} [Category.{v} O] {p : O ⥤ FinStar}

theorem toZero (hp : IsGeneralizedOperad p) (x : O) : ∃ (c : O) (_ : IsEmpty (p.obj c).I) (u : x ⟶ c), Cocart p u := by
  have : IsEmpty (FinStar.mk PEmpty inferInstance).I := inferInstanceAs (IsEmpty PEmpty)
  obtain ⟨y, e, φ, h1, h2⟩ := hp.1 x ⟨PEmpty, inferInstance⟩ (fun _ => none) (inert_zero _)
  exact ⟨y, ⟨fun i => by obtain ⟨j, -⟩ := iso_tot e i; exact j.elim⟩, φ, h2⟩

theorem refl (hp : IsGeneralizedOperad p) : (OverZero p).ι.IsRightAdjoint := by
  choose L hL u hu using toZero hp
  let e : ∀ (x : O) (d : (OverZero p).FullSubcategory), ((⟨L x, hL x⟩ : (OverZero p).FullSubcategory) ⟶ d) ≃ (x ⟶ (OverZero p).ι.obj d) := fun x d =>
    { toFun := fun g => u x ≫ g.hom
      invFun := fun g => ObjectProperty.homMk (@cz _ _ p _ _ _ d.property _ (hu x) g).choose
      left_inv := fun g => ObjectProperty.hom_ext _ (@cze _ _ p _ _ _ d.property _ (hu x) _ _ (@cz _ _ p _ _ _ d.property _ (hu x) (u x ≫ g.hom)).choose_spec)
      right_inv := fun g => (@cz _ _ p _ _ _ d.property _ (hu x) g).choose_spec }
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivLeft e (fun X Y Y' g h => (Category.assoc _ _ _).symm)⟩⟩

theorem contr (hp : IsGeneralizedOperad p) :
    IsOperad p ↔ (∃ c : O, OverZero p c) ∧ ∀ c d : O, OverZero p c → OverZero p d → Nonempty (Unique (c ⟶ d)) := by
  constructor
  · intro h
    constructor
    · have hE : IsEmpty (FinStar.mk PEmpty inferInstance).I := inferInstanceAs (IsEmpty PEmpty)
      obtain ⟨x, e, -⟩ := h.2.1 ⟨PEmpty, inferInstance⟩ (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
      exact ⟨x, ⟨fun i => by obtain ⟨j, -⟩ := iso_tot e i; exact j.elim⟩⟩
    · intro c d hc hd
      have hd' : IsEmpty (p.obj d).I := hd
      obtain ⟨g, -, ug⟩ := h.2.2 d (fun i => hd'.elim i) (fun i => hd'.elim i) (fun i => hd'.elim i) (z := c) (fun i => hd'.elim i) (fun _ => none) (fun i => hd'.elim i)
      exact ⟨⟨⟨g⟩, fun g' => ug g' ⟨zero_ext _ _, fun i => hd'.elim i⟩⟩⟩
  · rintro ⟨⟨c, hc⟩, hu⟩
    have hc' : IsEmpty (p.obj c).I := hc
    have ex : ∀ x : O, ∃ u : x ⟶ c, Cocart p u ∧ ∀ v : x ⟶ c, v = u := by
      intro x
      obtain ⟨d, hd, t, ht⟩ := toZero hp x
      obtain ⟨a⟩ := hu d c hd hc
      obtain ⟨b⟩ := hu c d hc hd
      obtain ⟨cc'⟩ := hu c c hc hc
      obtain ⟨dd⟩ := hu d d hd hd
      have : IsIso a.default := ⟨b.default, (dd.uniq _).trans (dd.uniq _).symm, (cc'.uniq _).trans (cc'.uniq _).symm⟩
      refine ⟨t ≫ a.default, cc ht (ci _), fun v => ?_⟩
      obtain ⟨w, rfl⟩ := cz ht v
      rw [a.uniq w]
    choose u hu1 hu2 using ex
    refine ⟨hp.1, ?_, ?_⟩
    · intro X y f hf
      obtain ⟨x, e, u, hu, φ, hφ⟩ := lemA hp c _ X rfl y (fun i => u (y i)) (fun i => hu1 (y i)) f hf
      exact ⟨x, e, φ, fun i => ⟨(hφ i).1, (hφ i).2.1⟩⟩
    · intro x y φ hφ z a h hh
      obtain ⟨g, ⟨g1, g2, g3⟩, ug⟩ := lemB hp c _ (p.obj x) rfl x (Iso.refl _) (u x) (hu1 x) y φ (fun i => u (y i)) (fun i => (hφ i).1)
        (fun i => (hφ i).2) (fun i => hu2 x _) z (u z) a h (fun i => hu2 z _) hh
      exact ⟨g, ⟨g1, g2⟩, fun b hb => ug b ⟨hb.1, hb.2, hu2 z _⟩⟩
end contr

section ex
variable (C : Type u) [Category.{v} C]
theorem pc {x y : C × FinStar} (φ : x ⟶ y) (h : IsIso φ.1) : Cocart (CategoryTheory.Prod.snd C FinStar) φ := by
  intro z g k hk
  refine ⟨(inv φ.1 ≫ g.1, k), ⟨rfl, ?_⟩, ?_⟩
  · exact Prod.ext (by simp) hk
  · rintro b ⟨b1, b2⟩
    refine Prod.ext ?_ b1
    rw [← b2]; simp
theorem pi {x y : C × FinStar} (φ : x ⟶ y) (h : Cocart (CategoryTheory.Prod.snd C FinStar) φ) : IsIso φ.1 := by
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := h (z := (x.1, y.2)) (𝟙 x.1, φ.2) (𝟙 _) (Category.comp_id _)
  have e1 : φ.1 ≫ t.1 = 𝟙 _ := congrArg Prod.fst t2
  refine ⟨t.1, e1, ?_⟩
  have := (h φ (𝟙 _) (Category.comp_id _)).unique (y₁ := ((t.1 ≫ φ.1, 𝟙 _) : y ⟶ y)) (y₂ := 𝟙 y)
    ⟨rfl, Prod.ext (by change φ.1 ≫ t.1 ≫ φ.1 = φ.1; rw [← Category.assoc, e1, Category.id_comp]) (Category.comp_id _)⟩ ⟨rfl, Category.comp_id _⟩
  exact congrArg Prod.fst this

theorem exGen : IsGeneralizedOperad (CategoryTheory.Prod.snd C FinStar) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x J f hf
    exact ⟨(x.1, J), Iso.refl _, (𝟙 _, f), Category.comp_id _, pc C _ (inferInstanceAs (IsIso (𝟙 x.1)))⟩
  · intro y y' k ψ ψ' h h' X f f' hs
    have i1 := pi C ψ h
    have i2 := pi C ψ' h'
    refine ⟨(y.1, X), Iso.refl _, (𝟙 _, f), (ψ.1 ≫ inv ψ'.1, f'), pc C _ (inferInstanceAs (IsIso (𝟙 y.1))), pc C _ (inferInstanceAs (IsIso (ψ.1 ≫ inv ψ'.1))),
      (Category.id_comp _).symm, (Category.id_comp _).symm, ?_⟩
    refine Prod.ext ?_ hs.2.2.2.2.1
    change 𝟙 _ ≫ ψ.1 = (ψ.1 ≫ inv ψ'.1) ≫ ψ'.1
    simp
  · intro x y y' k φ φ' ψ ψ' h1 h2 h3 h4 h5 hs z a a' h h6 h7 h8
    have i1 := pi C φ h1
    have i2 := pi C φ' h2
    have i3 := pi C ψ h3
    have i4 := pi C ψ' h4
    have e5 : φ.1 ≫ ψ.1 = φ'.1 ≫ ψ'.1 := congrArg Prod.fst h5
    have e6 : a.1 ≫ ψ.1 = a'.1 ≫ ψ'.1 := congrArg Prod.fst h6
    refine ⟨(a.1 ≫ inv φ.1, h), ⟨rfl, Prod.ext (by change (a.1 ≫ inv φ.1) ≫ φ.1 = a.1; simp) h7, Prod.ext ?_ h8⟩, ?_⟩
    · change (a.1 ≫ inv φ.1) ≫ φ'.1 = a'.1
      rw [← cancel_mono ψ'.1, ← e6, Category.assoc, Category.assoc, ← e5]; simp
    · rintro b ⟨b1, b2, -⟩
      refine Prod.ext ?_ b1
      rw [← b2]
      change b.1 = (b.1 ≫ φ.1) ≫ inv φ.1
      simp
end ex
end Aux475066

theorem OMA.solution : type_of% @OMA.S_mo_475066.main := by
  refine ⟨fun O _ p hp => ⟨Aux475066.refl hp, fun c hc => Aux475066.memOp hp c hc, Aux475066.contr hp⟩, fun C _ => Aux475066.exGen C⟩
