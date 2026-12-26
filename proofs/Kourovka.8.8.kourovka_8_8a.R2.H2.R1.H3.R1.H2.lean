import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H3_R1_H2

def TF (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1

def evalW {G : Type} [Group G] {H : Subgroup G} {m : ℕ}
    (l : List ((Fin m ⊕ H) × Bool)) : Monoid.Coprod (FreeGroup (Fin m)) H :=
  (l.map fun (s, b) =>
    let x : Monoid.Coprod (FreeGroup (Fin m)) H :=
      s.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
    cond b x x⁻¹).prod

def evalLetter {G : Type} [Group G] {H : Subgroup G} {m : ℕ} (X : Fin m → G)
    (a : (Fin m ⊕ H) × Bool) : G :=
  let x : G := a.1.elim X Subtype.val
  cond a.2 x x⁻¹

def evalWord {G : Type} [Group G] {H : Subgroup G} {m : ℕ} (X : Fin m → G)
    (l : List ((Fin m ⊕ H) × Bool)) : G :=
  (l.map (evalLetter X)).prod

def RHData (G : Type) [Group G] (H : Subgroup G) (m : ℕ) (X : Fin m → G)
    (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ) : Prop :=
  let W := Monoid.Coprod (FreeGroup (Fin m)) H
  let p : W →* G := Monoid.Coprod.lift (FreeGroup.lift X) H.subtype
  Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
    ∀ l : List ((Fin m ⊕ H) × Bool),
      p (evalW l) = 1 → ∃ L : List (W × W), L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ evalW l = (L.map fun (u, r) => u * r * u⁻¹).prod

noncomputable def relLen {G : Type} [Group G] (H : Subgroup G) {m : ℕ} (X : Fin m → G)
    (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List ((Fin m ⊕ H) × Bool), l.length = n ∧ evalWord X l = g}

noncomputable def relDist {G : Type} [Group G] (H : Subgroup G) {m : ℕ} (X : Fin m → G)
    (x y : G) : ℕ :=
  relLen H X (x⁻¹ * y)

def IsGeod {G : Type} (d : G → G → ℕ) (x y : G) (γ : ℕ → G) : Prop :=
  γ 0 = x ∧ γ (d x y) = y ∧ ∀ i j, i ≤ j → j ≤ d x y → d (γ i) (γ j) = j - i

def ThinTriangles {G : Type} (d : G → G → ℕ) (δ : ℕ) : Prop :=
  ∀ x y z : G, ∀ γxy γyz γzx : ℕ → G,
    IsGeod d x y γxy → IsGeod d y z γyz → IsGeod d z x γzx →
    ∀ i ≤ d x y,
      (∃ j ≤ d y z, d (γxy i) (γyz j) ≤ δ) ∨
      (∃ k ≤ d z x, d (γxy i) (γzx k) ≤ δ)

/-! Normal form for `W = FreeGroup (Fin m) * H` (non-dependent lists!) -/

section NormalForm
open scoped Classical
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ}

abbrev Sym (H : Subgroup G) (m : ℕ) := (Fin m × Bool) ⊕ {h : H // h ≠ 1}

def CanFollow : Sym H m → Sym H m → Prop
  | Sum.inl (i, b), Sum.inl (j, c) => ¬ (i = j ∧ b = !c)
  | Sum.inr _, Sum.inr _ => False
  | _, _ => True

def IsRed (l : List (Sym H m)) : Prop :=
  l.IsChain CanFollow

abbrev RList (H : Subgroup G) (m : ℕ) := {l : List (Sym H m) // IsRed l}

def symInv : Sym H m → Sym H m
  | Sum.inl (i, b) => Sum.inl (i, !b)
  | Sum.inr ⟨h, hh⟩ => Sum.inr ⟨h⁻¹, inv_ne_one.mpr hh⟩

lemma canFollow_symInv {a b : Sym H m} (h : CanFollow a b) : CanFollow (symInv b) (symInv a) := by
  rcases a with ⟨i, b₁⟩ | ⟨h₁, hh₁⟩ <;> rcases b with ⟨j, b₂⟩ | ⟨h₂, hh₂⟩
  · simp only [symInv, CanFollow] at h ⊢
    rintro ⟨rfl, hb⟩
    apply h; refine ⟨rfl, ?_⟩
    cases b₁ <;> cases b₂ <;> simp_all
  · trivial
  · trivial
  · exact h

noncomputable def consXList (i : Fin m) (b : Bool) : List (Sym H m) → List (Sym H m)
  | [] => [Sum.inl (i, b)]
  | Sum.inl (j, c) :: tl => if i = j ∧ b = !c then tl else Sum.inl (i, b) :: Sum.inl (j, c) :: tl
  | Sum.inr y :: tl => Sum.inl (i, b) :: Sum.inr y :: tl

lemma isRed_consXList (i : Fin m) (b : Bool) {l : List (Sym H m)} (hl : IsRed l) :
    IsRed (consXList i b l) := by
  cases l with
  | nil => exact List.isChain_singleton _
  | cons a tl =>
    rcases a with ⟨j, c⟩ | ⟨y, hy⟩
    · simp only [consXList]
      split_ifs with h
      · exact (List.isChain_cons.mp hl).2
      · exact List.isChain_cons_cons.mpr ⟨h, hl⟩
    · exact List.isChain_cons_cons.mpr ⟨trivial, hl⟩

lemma consXList_inv (i : Fin m) (b : Bool) {l : List (Sym H m)} (hl : IsRed l) :
    consXList i (!b) (consXList i b l) = l := by
  cases l with
  | nil => simp [consXList]
  | cons a tl =>
    rcases a with ⟨j, c⟩ | ⟨y, hy⟩
    · simp only [consXList]
      by_cases h : i = j ∧ b = !c
      · rw [if_pos h]
        rcases h with ⟨rfl, rfl⟩
        cases tl with
        | nil => simp [consXList]
        | cons a2 tl2 =>
          rcases a2 with ⟨j2, c2⟩ | ⟨y2, hy2⟩
          · have hcf : ¬ (i = j2 ∧ c = !c2) := (List.isChain_cons_cons.mp hl).1
            simp [consXList, hcf]
          · simp [consXList]
      · rw [if_neg h]
        simp [consXList]
    · simp [consXList]

noncomputable def consHList (h : H) (l : List (Sym H m)) : List (Sym H m) :=
  if hh : h = 1 then l
  else
    match l with
    | [] => [Sum.inr ⟨h, hh⟩]
    | Sum.inl x :: tl => Sum.inr ⟨h, hh⟩ :: Sum.inl x :: tl
    | Sum.inr ⟨h', _⟩ :: tl =>
      if hmul : h * h' = 1 then tl else Sum.inr ⟨h * h', hmul⟩ :: tl

lemma isRed_consHList (h : H) {l : List (Sym H m)} (hl : IsRed l) :
    IsRed (consHList h l) := by
  by_cases hh : h = 1
  · simp [consHList, hh, hl]
  cases l with
  | nil => simp only [consHList, dif_neg hh]; exact List.isChain_singleton _
  | cons a tl =>
    rcases a with ⟨j, c⟩ | ⟨h', hh'⟩
    · simp only [consHList, dif_neg hh]; exact List.isChain_cons_cons.mpr ⟨trivial, hl⟩
    · simp only [consHList, dif_neg hh]
      split_ifs with hmul
      · exact (List.isChain_cons.mp hl).2
      · cases tl with
        | nil => exact List.isChain_singleton _
        | cons a2 tl2 =>
          have ⟨hcf, htail⟩ := List.isChain_cons_cons.mp hl
          refine List.isChain_cons_cons.mpr ⟨?_, htail⟩
          rcases a2 with ⟨_, _⟩ | ⟨_, _⟩
          · trivial
          · exact False.elim hcf

lemma consHList_one (l : List (Sym H m)) : consHList (1 : H) l = l := by
  simp [consHList]

lemma consHList_mul (h₁ h₂ : H) {l : List (Sym H m)} (hl : IsRed l) :
    consHList (h₁ * h₂) l = consHList h₁ (consHList h₂ l) := by
  by_cases h2 : h₂ = 1
  · subst h2; simp [consHList]
  by_cases h1 : h₁ = 1
  · subst h1; simp [consHList]
  cases l with
  | nil =>
    by_cases h12 : h₁ * h₂ = 1 <;> simp [consHList, h1, h2, h12]
  | cons a tl =>
    rcases a with ⟨j, c⟩ | ⟨h', hh'⟩
    · by_cases h12 : h₁ * h₂ = 1 <;> simp [consHList, h1, h2, h12]
    · by_cases h2' : h₂ * h' = 1
      · have hstep2 : consHList h₂ (Sum.inr ⟨h', hh'⟩ :: tl) = tl := by simp [consHList, h2, h2']
        rw [hstep2]
        have htl_res : consHList h₁ tl = Sum.inr ⟨h₁, h1⟩ :: tl := by
          cases tl with
          | nil => simp [consHList, h1]
          | cons a2 tl2 =>
            rcases a2 with ⟨_, _⟩ | ⟨_, _⟩
            · simp [consHList, h1]
            · exact False.elim (List.isChain_cons_cons.mp hl).1
        rw [htl_res]
        by_cases h12 : h₁ * h₂ = 1
        · have heq : h' = h₁ := by
            calc h' = 1 * h' := (one_mul _).symm
              _ = (h₁ * h₂) * h' := by rw [h12]
              _ = h₁ * (h₂ * h') := mul_assoc _ _ _
              _ = h₁ := by rw [h2', mul_one]
          simp [consHList, h12, heq]
        · have hmul : h₁ * h₂ * h' = h₁ := by rw [mul_assoc, h2', mul_one]
          have hne : h₁ * h₂ * h' ≠ 1 := by rwa [hmul]
          simp [consHList, h12, hmul, h1]
      · have hstep2 : consHList h₂ (Sum.inr ⟨h', hh'⟩ :: tl) = Sum.inr ⟨h₂ * h', h2'⟩ :: tl := by
          simp [consHList, h2, h2']
        rw [hstep2]
        by_cases h12 : h₁ * h₂ = 1
        · have hmul : h₁ * (h₂ * h') = h' := by rw [← mul_assoc, h12, one_mul]
          have hne : h₁ * (h₂ * h') ≠ 1 := by rwa [hmul]
          simp [consHList, h1, h12, hmul, hh']
        · by_cases h12' : h₁ * h₂ * h' = 1
          · have h12'' : h₁ * (h₂ * h') = 1 := by rwa [← mul_assoc]
            simp [consHList, h1, h12, h12', h12'']
          · have h12'' : h₁ * (h₂ * h') ≠ 1 := by rwa [← mul_assoc]
            simp [consHList, h1, h12, h12'', mul_assoc]

noncomputable def consX (i : Fin m) (b : Bool) (r : RList H m) : RList H m :=
  ⟨consXList i b r.1, isRed_consXList i b r.2⟩

noncomputable def consH (h : H) (r : RList H m) : RList H m :=
  ⟨consHList h r.1, isRed_consHList h r.2⟩

noncomputable def permX (i : Fin m) : Equiv.Perm (RList H m) where
  toFun := consX i true
  invFun := consX i false
  left_inv r := Subtype.ext (consXList_inv i true r.2)
  right_inv r := Subtype.ext (consXList_inv i false r.2)

noncomputable def permH : H →* Equiv.Perm (RList H m) where
  toFun h :=
    { toFun := consH h
      invFun := consH h⁻¹
      left_inv := fun r => Subtype.ext (by
        change consHList h⁻¹ (consHList h r.1) = r.1
        rw [← consHList_mul h⁻¹ h r.2, inv_mul_cancel, consHList_one])
      right_inv := fun r => Subtype.ext (by
        change consHList h (consHList h⁻¹ r.1) = r.1
        rw [← consHList_mul h h⁻¹ r.2, mul_inv_cancel, consHList_one]) }
  map_one' := Equiv.ext fun r => Subtype.ext (consHList_one r.1)
  map_mul' h₁ h₂ := Equiv.ext fun r => Subtype.ext (consHList_mul h₁ h₂ r.2)

noncomputable def actW : Monoid.Coprod (FreeGroup (Fin m)) H →* Equiv.Perm (RList H m) :=
  Monoid.Coprod.lift (FreeGroup.lift permX) permH

noncomputable def nf (w : Monoid.Coprod (FreeGroup (Fin m)) H) : RList H m :=
  actW w ⟨[], List.isChain_nil⟩

def symToW : Sym H m → Monoid.Coprod (FreeGroup (Fin m)) H
  | Sum.inl (i, true) => Monoid.Coprod.inl (FreeGroup.of i)
  | Sum.inl (i, false) => (Monoid.Coprod.inl (FreeGroup.of i))⁻¹
  | Sum.inr ⟨h, _⟩ => Monoid.Coprod.inr h

def rlistToW (l : List (Sym H m)) : Monoid.Coprod (FreeGroup (Fin m)) H :=
  (l.map symToW).prod

lemma rlistToW_consXList (i : Fin m) (b : Bool) (l : List (Sym H m)) :
    rlistToW (consXList i b l) = symToW (Sum.inl (i, b)) * rlistToW l := by
  cases l with
  | nil => simp [consXList, rlistToW]
  | cons a tl =>
    rcases a with ⟨j, c⟩ | ⟨h, hh⟩
    · simp only [consXList]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        cases c <;> simp [rlistToW, symToW, mul_assoc]
      · simp [rlistToW]
    · simp [consXList, rlistToW]

lemma rlistToW_consHList (h : H) (l : List (Sym H m)) :
    rlistToW (consHList h l) = Monoid.Coprod.inr h * rlistToW l := by
  by_cases hh : h = 1
  · subst hh; simp [consHList]
  cases l with
  | nil => simp [consHList, hh, rlistToW, symToW]
  | cons a tl =>
    rcases a with ⟨j, c⟩ | ⟨h', hh'⟩
    · simp [consHList, hh, rlistToW, symToW]
    · by_cases hmul : h * h' = 1
      · simp only [consHList, dif_neg hh, dif_pos hmul, rlistToW, List.map_cons, List.prod_cons, symToW]
        rw [← mul_assoc, ← map_mul, hmul, map_one, one_mul]
      · simp only [consHList, dif_neg hh, dif_neg hmul, rlistToW, List.map_cons, List.prod_cons, symToW]
        rw [← mul_assoc, ← map_mul]

lemma rlistToW_actW (w : Monoid.Coprod (FreeGroup (Fin m)) H) (r : RList H m) :
    rlistToW (actW w r).1 = w * rlistToW r.1 := by
  induction w using Monoid.Coprod.induction_on generalizing r with
  | inl f =>
    induction f using FreeGroup.induction_on generalizing r with
    | C1 => simp [actW]
    | of i => simpa [actW, permX, consX, symToW] using rlistToW_consXList i true r.1
    | inv_of i =>
      have h1 : (actW (Monoid.Coprod.inl (FreeGroup.of i)⁻¹) r).1 = consXList i false r.1 := by
        simp [actW, permX, consX, map_inv]
      rw [h1, rlistToW_consXList, map_inv]; rfl
    | mul f₁ f₂ ih₁ ih₂ =>
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, ih₁, ih₂, mul_assoc]
  | inr h => simpa [actW, permH, consH] using rlistToW_consHList h r.1
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [map_mul, Equiv.Perm.mul_apply, ih₁, ih₂, mul_assoc]

lemma rlistToW_nf (w : Monoid.Coprod (FreeGroup (Fin m)) H) :
    rlistToW (nf w).1 = w := by
  unfold nf; rw [rlistToW_actW]; simp [rlistToW]

lemma actW_rlistToW (r : RList H m) :
    actW (rlistToW r.1) ⟨[], List.isChain_nil⟩ = r := by
  rcases r with ⟨l, hl⟩
  induction l with
  | nil => simp [rlistToW]
  | cons a tl ih =>
    have htl : IsRed tl := (List.isChain_cons.mp hl).2
    have ih' := ih htl
    simp only [rlistToW, List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply]
    change actW (symToW a) (actW (rlistToW tl) ⟨[], List.isChain_nil⟩) = _
    rw [ih']
    ext1
    rcases a with ⟨i, b⟩ | ⟨h, hh⟩
    · cases b
      · have h1 : (actW (symToW (Sum.inl (i, false))) ⟨tl, htl⟩).1 = consXList i false tl := by
          simp [actW, symToW, permX, consX, map_inv]
        rw [h1]
        cases tl with
        | nil => simp [consXList]
        | cons a2 tl2 =>
          rcases a2 with ⟨j, c⟩ | ⟨h2, hh2⟩
          · have hcf : ¬ (i = j ∧ false = !c) := (List.isChain_cons_cons.mp hl).1
            simp only [consXList]
            rw [if_neg hcf]
          · simp [consXList]
      · have h1 : (actW (symToW (Sum.inl (i, true))) ⟨tl, htl⟩).1 = consXList i true tl := by
          simp [actW, symToW, permX, consX]
        rw [h1]
        cases tl with
        | nil => simp [consXList]
        | cons a2 tl2 =>
          rcases a2 with ⟨j, c⟩ | ⟨h2, hh2⟩
          · have hcf : ¬ (i = j ∧ true = !c) := (List.isChain_cons_cons.mp hl).1
            simp only [consXList]
            rw [if_neg hcf]
          · simp [consXList]
    · have h1 : (actW (symToW (Sum.inr ⟨h, hh⟩)) ⟨tl, htl⟩).1 = consHList h tl := by
        simp [actW, symToW, permH, consH]
      rw [h1]
      cases tl with
      | nil => simp [consHList, hh]
      | cons a2 tl2 =>
        rcases a2 with ⟨j, c⟩ | ⟨h2, hh2⟩
        · simp [consHList, hh]
        · exact False.elim (List.isChain_cons_cons.mp hl).1

lemma isRed_revInv (r : RList H m) : IsRed (r.1.map symInv).reverse := by
  rcases r with ⟨l, hl⟩
  induction l with
  | nil => simp [IsRed]
  | cons a tl ih =>
    simp only [List.map_cons, List.reverse_cons, IsRed]
    cases tl with
    | nil => simp
    | cons b tl2 =>
      have ⟨hab, htl⟩ := List.isChain_cons_cons.mp hl
      have ih' := ih htl
      simp only [List.map_cons, List.reverse_cons, IsRed] at ih' ⊢
      refine ih'.append (List.isChain_singleton _) ?_
      intro x hx y hy
      have hx' : x = symInv b := (by simpa using hx : symInv b = x).symm
      have hy' : y = symInv a := (by simpa using hy : symInv a = y).symm
      rw [hx', hy']
      exact canFollow_symInv hab

lemma nf_inv (w : Monoid.Coprod (FreeGroup (Fin m)) H) :
    (nf w⁻¹).1 = ((nf w).1.map symInv).reverse := by
  have hrev : ∀ l : List (Sym H m), rlistToW (l.map symInv).reverse = (rlistToW l)⁻¹ := by
    intro l
    induction l with
    | nil => simp [rlistToW]
    | cons a tl ih =>
      simp only [List.map_cons, List.reverse_cons]
      have happ : ∀ u v : List (Sym H m), rlistToW (u ++ v) = rlistToW u * rlistToW v :=
        fun u v => by simp [rlistToW, List.prod_append]
      rw [happ, ih]
      simp only [rlistToW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        mul_inv_rev]
      congr 1
      rcases a with ⟨i, b⟩ | ⟨h, hh⟩
      · cases b <;> simp [symInv, symToW]
      · simp [symInv, symToW]
  have h1 : rlistToW ((nf w).1.map symInv).reverse = w⁻¹ := by
    rw [hrev, rlistToW_nf]
  let hr : RList H m := ⟨((nf w).1.map symInv).reverse, isRed_revInv (nf w)⟩
  have h2 := actW_rlistToW hr
  change nf (rlistToW hr.1) = hr at h2
  rw [h1] at h2
  exact congrArg Subtype.val h2

end NormalForm

/-! Discrete Stokes 1-Cochain and `4`-Quasi-Cocycle Bound -/

section Stokes
open scoped Classical
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ}

def stokesEdge (f h : G → ℤ) (u v : G) : ℤ :=
  (f u + f v) * (h v - h u)

lemma stokesEdge_antisymm (f h : G → ℤ) (u v : G) :
    stokesEdge f h v u = - stokesEdge f h u v := by
  unfold stokesEdge; ring

lemma stokesEdge_triangle_bound (f h : G → ℤ) (u v w : G)
    (hf1 : |f v - f u| ≤ 1) (hf2 : |f w - f v| ≤ 1) (hf3 : |f w - f u| ≤ 1)
    (hh1 : |h v - h u| ≤ 1) (hh2 : |h w - h v| ≤ 1) (hh3 : |h w - h u| ≤ 1) :
    |stokesEdge f h u v + stokesEdge f h v w - stokesEdge f h u w| ≤ 4 := by
  have hid : stokesEdge f h u v + stokesEdge f h v w - stokesEdge f h u w =
      (f v - f u) * (h w - h v) - (f w - f v) * (h v - h u) := by
    unfold stokesEdge; ring
  rw [hid]
  rw [abs_le] at hf1 hf2 hf3 hh1 hh2 hh3 ⊢
  constructor <;> nlinarith

def symVal (X : Fin m → G) : Sym H m → G
  | Sum.inl (i, true) => X i
  | Sum.inl (i, false) => (X i)⁻¹
  | Sum.inr ⟨h, _⟩ => (h : G)

lemma p_rlistToW (X : Fin m → G) (l : List (Sym H m)) :
    Monoid.Coprod.lift (FreeGroup.lift X) H.subtype (rlistToW l) = (l.map (symVal X)).prod := by
  simp only [rlistToW, map_list_prod, List.map_map]
  congr 1; apply List.map_congr_left
  rintro (⟨i, b⟩ | ⟨y, hy⟩) _
  · cases b <;> simp [symToW, symVal]
  · simp [symToW, symVal]

def stokesSymList (X : Fin m → G) (f h : G → ℤ) : G → List (Sym H m) → ℤ
  | _, [] => 0
  | g, a :: tl => stokesEdge f h g (g * symVal X a) + stokesSymList X f h (g * symVal X a) tl

lemma stokesSymList_append (X : Fin m → G) (f h : G → ℤ) (g : G) (l₁ l₂ : List (Sym H m)) :
    stokesSymList X f h g (l₁ ++ l₂) =
      stokesSymList X f h g l₁ +
        stokesSymList X f h (g * (l₁.map (symVal X)).prod) l₂ := by
  induction l₁ generalizing g with
  | nil => simp [stokesSymList]
  | cons a tl ih =>
    simp only [List.cons_append, stokesSymList, List.map_cons, List.prod_cons]
    rw [ih (g * symVal X a), mul_assoc, add_assoc]

lemma stokesSymList_revInv (X : Fin m → G) (f h : G → ℤ) (g : G) (l : List (Sym H m)) :
    stokesSymList X f h g (l.map symInv).reverse =
      - stokesSymList X f h (g * (l.map (symVal X)).prod⁻¹) l := by
  induction l generalizing g with
  | nil => simp [stokesSymList]
  | cons a tl ih =>
    simp only [List.map_cons, List.reverse_cons, stokesSymList_append, List.prod_cons, mul_inv_rev]
    have hprod_inv : ((tl.map symInv).reverse.map (symVal X)).prod = (tl.map (symVal X)).prod⁻¹ := by
      clear ih
      induction tl with
      | nil => simp
      | cons b tl2 ih2 =>
        simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
        rw [ih2]
        congr 1
        rcases b with ⟨i, c⟩ | ⟨y, hy⟩
        · cases c <;> simp [symInv, symVal]
        · simp [symInv, symVal]
    rw [ih g, hprod_inv]
    simp only [stokesSymList, add_zero]
    have hsym_inv : symVal X (symInv a) = (symVal X a)⁻¹ := by
      rcases a with ⟨i, c⟩ | ⟨y, hy⟩
      · cases c <;> simp [symInv, symVal]
      · simp [symInv, symVal]
    rw [hsym_inv]
    have h1 : g * ((tl.map (symVal X)).prod⁻¹ * (symVal X a)⁻¹) * symVal X a =
        g * (tl.map (symVal X)).prod⁻¹ := by group
    have h2 : stokesEdge f h (g * (tl.map (symVal X)).prod⁻¹)
        (g * (tl.map (symVal X)).prod⁻¹ * (symVal X a)⁻¹) =
        - stokesEdge f h (g * ((tl.map (symVal X)).prod⁻¹ * (symVal X a)⁻¹))
          (g * ((tl.map (symVal X)).prod⁻¹ * (symVal X a)⁻¹) * symVal X a) := by
      rw [← stokesEdge_antisymm, mul_assoc, h1]
    rw [h2, h1]
    ring

lemma stokes_consXList_eq (X : Fin m → G) (f h : G → ℤ) (g : G) (i : Fin m) (b : Bool) (l : List (Sym H m)) :
    stokesSymList X f h g (consXList i b l) =
      stokesEdge f h g (g * symVal (H := H) X (Sum.inl (i, b))) +
        stokesSymList X f h (g * symVal (H := H) X (Sum.inl (i, b))) l := by
  cases l with
  | nil => simp [consXList, stokesSymList]
  | cons a tl =>
    rcases a with ⟨j, c⟩ | ⟨y, hy⟩
    · simp only [consXList]
      split_ifs with hcancel
      · rcases hcancel with ⟨rfl, rfl⟩
        simp only [stokesSymList]
        have hmul : symVal (H := H) X (Sum.inl (i, !c)) * symVal (H := H) X (Sum.inl (i, c)) = 1 := by
          cases c <;> simp [symVal]
        have heq : g * symVal (H := H) X (Sum.inl (i, !c)) * symVal (H := H) X (Sum.inl (i, c)) = g := by
          rw [mul_assoc, hmul, mul_one]
        rw [heq, stokesEdge_antisymm f h g (g * symVal (H := H) X (Sum.inl (i, !c)))]
        ring
      · rfl
    · rfl

lemma stokes_consHList_diff (X : Fin m → G) (f h : G → ℤ)
    (hf : ∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1)
    (hh : ∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1)
    (g : G) (a : H) (l : List (Sym H m)) :
    |stokesSymList X f h g (consHList a l) -
      (stokesEdge f h g (g * (a : G)) + stokesSymList X f h (g * (a : G)) l)| ≤ 4 := by
  have hdH : ∀ (u : G) (y : H), relDist H X u (u * (y : G)) ≤ 1 := by
    intro u y
    unfold relDist relLen
    have h1 : u⁻¹ * (u * (y : G)) = evalWord X [(Sum.inr y, true)] := by
      simp [evalWord, evalLetter]
    rw [h1]
    exact Nat.sInf_le ⟨[(Sum.inr y, true)], rfl, rfl⟩
  by_cases ha : a = 1
  · subst ha
    simp only [consHList, dite_true, Subgroup.coe_one, mul_one, stokesEdge, sub_self, mul_zero,
      zero_add, sub_self, abs_zero]
    omega
  cases l with
  | nil =>
    simp [consHList, ha, stokesSymList, symVal]
  | cons x tl =>
    rcases x with ⟨j, c⟩ | ⟨y, hy⟩
    · simp [consHList, ha, stokesSymList, symVal]
    · by_cases hmul : a * y = 1
      · simp only [consHList, dif_neg ha, dif_pos hmul, stokesSymList, symVal]
        have hga : g * (a : G) * (y : G) = g := by
          rw [mul_assoc, ← Subgroup.coe_mul, hmul, Subgroup.coe_one, mul_one]
        rw [hga, stokesEdge_antisymm f h g (g * (a : G))]
        have : stokesSymList X f h g tl -
            (stokesEdge f h g (g * (a : G)) + (-stokesEdge f h g (g * (a : G)) + stokesSymList X f h g tl)) = 0 := by ring
        rw [this, abs_zero]; omega
      · simp only [consHList, dif_neg ha, dif_neg hmul, stokesSymList, symVal, Subgroup.coe_mul]
        have heq : stokesEdge f h g (g * ((a : G) * (y : G))) + stokesSymList X f h (g * ((a : G) * (y : G))) tl -
            (stokesEdge f h g (g * (a : G)) + (stokesEdge f h (g * (a : G)) (g * (a : G) * (y : G)) +
              stokesSymList X f h (g * (a : G) * (y : G)) tl)) =
            -(stokesEdge f h g (g * (a : G)) + stokesEdge f h (g * (a : G)) (g * (a : G) * (y : G)) -
              stokesEdge f h g (g * (a : G) * (y : G))) := by
          rw [mul_assoc]; ring
        rw [heq, abs_neg]
        apply stokesEdge_triangle_bound f h g (g * (a : G)) (g * (a : G) * (y : G))
        · exact hf _ _ (hdH g a)
        · exact hf _ _ (hdH (g * (a : G)) y)
        · rw [mul_assoc, ← Subgroup.coe_mul]; exact hf _ _ (hdH g (a * y))
        · exact hh _ _ (hdH g a)
        · exact hh _ _ (hdH (g * (a : G)) y)
        · rw [mul_assoc, ← Subgroup.coe_mul]; exact hh _ _ (hdH g (a * y))

/-- Key 1-triangle quasi-cocycle lemma: multiplying two reduced words in `W = F(X) * H`
changes the Stokes integral by at most `4` (at most one `H`-triangle)! -/
lemma stokes_actW_diff (X : Fin m → G) (f h : G → ℤ)
    (hf : ∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1)
    (hh : ∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1)
    (w₁ w₂ : Monoid.Coprod (FreeGroup (Fin m)) H) (g : G) :
    |stokesSymList X f h g (nf (w₁ * w₂)).1 -
      (stokesSymList X f h g (nf w₁).1 +
        stokesSymList X f h (g * Monoid.Coprod.lift (FreeGroup.lift X) H.subtype w₁) (nf w₂).1)| ≤ 4 := by
  -- Prove for general `l₁ : List (Sym H m)` (reduced) acting on `r₂ : RList H m` by induction on `l₁.length`!
  have hmain : ∀ (n : ℕ) (l₁ : List (Sym H m)), l₁.length ≤ n → IsRed l₁ →
      ∀ (r₂ : RList H m) (g : G),
        |stokesSymList X f h g (actW (rlistToW l₁) r₂).1 -
          (stokesSymList X f h g l₁ +
            stokesSymList X f h (g * (l₁.map (symVal X)).prod) r₂.1)| ≤ 4 := by
    intro n
    induction n with
    | zero =>
      intro l₁ hl1 _ r₂ g
      obtain rfl : l₁ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl1)
      simp [rlistToW, stokesSymList]
    | succ n ih =>
      intro l₁ hl1 hred1 r₂ g
      rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₁', a, rfl⟩
      · simp [rlistToW, stokesSymList]
      rw [List.concat_eq_append] at hl1 hred1 ⊢
      have hl1'_len : l₁'.length ≤ n := by simp at hl1; omega
      have hred1' : IsRed l₁' := (List.isChain_append.mp hred1).1
      have happW : rlistToW (l₁' ++ [a]) = rlistToW l₁' * symToW a := by
        simp [rlistToW, List.prod_append]
      rw [happW, map_mul, Equiv.Perm.mul_apply]
      have hprod_app : ((l₁' ++ [a]).map (symVal X)).prod =
          (l₁'.map (symVal X)).prod * symVal X a := by
        simp [List.prod_append]
      rw [stokesSymList_append, hprod_app, ← mul_assoc]
      simp only [stokesSymList, add_zero]
      -- Case split on `a` and head of `r₂`:
      rcases a with ⟨i, b⟩ | ⟨y, hy⟩
      · -- `a = inl (i, b)`: `actW (symToW a) r₂ = consX i b r₂` (exact equality, 0 error!)
        have hact_a : actW (symToW (Sum.inl (i, b))) r₂ = consX i b r₂ := by
          cases b <;> simp [actW, symToW, permX, consX, map_inv]
        rw [hact_a]
        have hih := ih l₁' hl1'_len hred1' (consX i b r₂) g
        change |stokesSymList X f h g (actW (rlistToW l₁') (consX i b r₂)).1 -
          (stokesSymList X f h g l₁' + stokesSymList X f h (g * (l₁'.map (symVal X)).prod)
            (consXList i b r₂.1))| ≤ 4 at hih
        rw [stokes_consXList_eq] at hih
        simpa [add_assoc] using hih
      · -- `a = inr ⟨y, hy⟩`: `actW (symToW a) r₂ = consH y r₂`
        have hact_a : actW (symToW (Sum.inr ⟨y, hy⟩)) r₂ = consH y r₂ := by
          simp [actW, symToW, permH, consH]
        rw [hact_a]
        rcases r₂ with ⟨l₂, hl₂⟩
        cases l₂ with
        | nil =>
          -- `consH y [] = [inr y]`, and `l₁' ++ [inr y]` is reduced so `actW (rlistToW l₁') [inr y] = l₁' ++ [inr y]`!
          have hno_cancel : (actW (rlistToW l₁') (consH y ⟨[], hl₂⟩)).1 = l₁' ++ [Sum.inr ⟨y, hy⟩] := by
            have h1 : consH y ⟨[], hl₂⟩ = ⟨[Sum.inr ⟨y, hy⟩], List.isChain_singleton _⟩ := by
              ext1; simp [consH, consHList, hy]
            have h2 := actW_rlistToW ⟨l₁' ++ [Sum.inr ⟨y, hy⟩], hred1⟩
            rw [happW, map_mul, Equiv.Perm.mul_apply] at h2
            have h3 : actW (H := H) (m := m) (symToW (Sum.inr ⟨y, hy⟩)) ⟨[], List.isChain_nil⟩ =
                (⟨[Sum.inr ⟨y, hy⟩], List.isChain_singleton _⟩ : RList H m) := by
              ext1; simp [actW, symToW, permH, consH, consHList, hy]
            rw [h3] at h2
            rw [h1, h2]
          rw [hno_cancel, stokesSymList_append]
          simp [stokesSymList]
        | cons b₂ tl₂ =>
          rcases b₂ with ⟨j, c⟩ | ⟨y₂, hy₂⟩
          · -- Head of `r₂` is `inl (j, c)`: `l₁' ++ [inr y] ++ (inl (j, c) :: tl₂)` is ALREADY REDUCED!
            have hred_all : IsRed (l₁' ++ (Sum.inr ⟨y, hy⟩ :: Sum.inl (j, c) :: tl₂)) := by
              have hch := List.isChain_append.mp hred1
              refine hch.1.append (List.isChain_cons_cons.mpr ⟨trivial, hl₂⟩) ?_
              intro u hu v hv
              have hv' : v = Sum.inr ⟨y, hy⟩ := (by simpa using hv : Sum.inr ⟨y, hy⟩ = v).symm
              rw [hv']
              exact hch.2.2 u hu (Sum.inr ⟨y, hy⟩) (by simp)
            have hno_cancel : (actW (rlistToW l₁') (consH y ⟨Sum.inl (j, c) :: tl₂, hl₂⟩)).1 =
                l₁' ++ (Sum.inr ⟨y, hy⟩ :: Sum.inl (j, c) :: tl₂) := by
              have h1 : (consH y ⟨Sum.inl (j, c) :: tl₂, hl₂⟩).1 = Sum.inr ⟨y, hy⟩ :: Sum.inl (j, c) :: tl₂ := by
                simp [consH, consHList, hy]
              have h2 := actW_rlistToW ⟨l₁' ++ (Sum.inr ⟨y, hy⟩ :: Sum.inl (j, c) :: tl₂), hred_all⟩
              have happ2 : rlistToW (l₁' ++ (Sum.inr ⟨y, hy⟩ :: Sum.inl (j, c) :: tl₂)) =
                  rlistToW l₁' * rlistToW (Sum.inr ⟨y, hy⟩ :: Sum.inl (j, c) :: tl₂) := by
                simp [rlistToW, List.prod_append]
              rw [happ2, map_mul, Equiv.Perm.mul_apply] at h2
              have h3 := actW_rlistToW ⟨Sum.inr ⟨y, hy⟩ :: Sum.inl (j, c) :: tl₂,
                List.isChain_cons_cons.mpr ⟨trivial, hl₂⟩⟩
              rw [h3] at h2
              have h4 : consH y ⟨Sum.inl (j, c) :: tl₂, hl₂⟩ =
                  ⟨Sum.inr ⟨y, hy⟩ :: Sum.inl (j, c) :: tl₂, List.isChain_cons_cons.mpr ⟨trivial, hl₂⟩⟩ :=
                Subtype.ext h1
              rw [h4, h2]
            rw [hno_cancel, stokesSymList_append]
            simp only [stokesSymList]
            rw [add_assoc, sub_self, abs_zero]
            omega
          · -- Head of `r₂` is `inr ⟨y₂, hy₂⟩`!
            by_cases hmul : y * y₂ = 1
            · -- Exact cancellation `y * y₂ = 1` (0 error!): use IH on `l₁'` and `tl₂`!
              have hcons : consH y ⟨Sum.inr ⟨y₂, hy₂⟩ :: tl₂, hl₂⟩ = ⟨tl₂, (List.isChain_cons.mp hl₂).2⟩ := by
                ext1; simp [consH, consHList, hy, hmul]
              rw [hcons]
              have hih := ih l₁' hl1'_len hred1' ⟨tl₂, (List.isChain_cons.mp hl₂).2⟩ g
              have hga : g * (l₁'.map (symVal X)).prod * (y : G) * (y₂ : G) = g * (l₁'.map (symVal X)).prod := by
                rw [mul_assoc, ← Subgroup.coe_mul, hmul, Subgroup.coe_one, mul_one]
              have hst : stokesEdge f h (g * (l₁'.map (symVal X)).prod)
                    (g * (l₁'.map (symVal X)).prod * symVal (H := H) X (Sum.inr ⟨y, hy⟩)) +
                  stokesSymList X f h (g * (l₁'.map (symVal X)).prod * symVal (H := H) X (Sum.inr ⟨y, hy⟩))
                    (Sum.inr ⟨y₂, hy₂⟩ :: tl₂) =
                  stokesSymList X f h (g * (l₁'.map (symVal X)).prod) tl₂ := by
                simp only [stokesSymList, symVal, hga]
                rw [stokesEdge_antisymm f h (g * (l₁'.map (symVal X)).prod)
                  (g * (l₁'.map (symVal X)).prod * (y : G))]
                ring
              rw [add_assoc, hst]
              exact hih
            · -- Merge `y * y₂ ≠ 1` (1 triangle, error ≤ 4!) and ZERO further cancellation with `l₁'`!
              have htl₂_red : IsRed (Sum.inr ⟨y * y₂, hmul⟩ :: tl₂) := by
                have h := (consH y ⟨Sum.inr ⟨y₂, hy₂⟩ :: tl₂, hl₂⟩).2
                have heq : (consH y ⟨Sum.inr ⟨y₂, hy₂⟩ :: tl₂, hl₂⟩).1 = Sum.inr ⟨y * y₂, hmul⟩ :: tl₂ := by
                  simp [consH, consHList, hy, hmul]
                rwa [heq] at h
              have hred_all : IsRed (l₁' ++ (Sum.inr ⟨y * y₂, hmul⟩ :: tl₂)) := by
                have hch := List.isChain_append.mp hred1
                refine hch.1.append htl₂_red ?_
                intro u hu v hv
                have hv' : v = Sum.inr ⟨y * y₂, hmul⟩ := (by simpa using hv : Sum.inr ⟨y * y₂, hmul⟩ = v).symm
                rw [hv']
                have hu_cf := hch.2.2 u hu (Sum.inr ⟨y, hy⟩) (by simp)
                rcases u with ⟨_, _⟩ | ⟨_, _⟩
                · trivial
                · exact False.elim hu_cf
              have hno_cancel : (actW (rlistToW l₁') (consH y ⟨Sum.inr ⟨y₂, hy₂⟩ :: tl₂, hl₂⟩)).1 =
                  l₁' ++ (Sum.inr ⟨y * y₂, hmul⟩ :: tl₂) := by
                have h1 : consH y ⟨Sum.inr ⟨y₂, hy₂⟩ :: tl₂, hl₂⟩ =
                    ⟨Sum.inr ⟨y * y₂, hmul⟩ :: tl₂, htl₂_red⟩ := by
                  ext1; simp [consH, consHList, hy, hmul]
                have h2 := actW_rlistToW ⟨l₁' ++ (Sum.inr ⟨y * y₂, hmul⟩ :: tl₂), hred_all⟩
                have happ2 : rlistToW (l₁' ++ (Sum.inr ⟨y * y₂, hmul⟩ :: tl₂)) =
                    rlistToW l₁' * rlistToW (Sum.inr ⟨y * y₂, hmul⟩ :: tl₂) := by
                  simp [rlistToW, List.prod_append]
                rw [happ2, map_mul, Equiv.Perm.mul_apply, actW_rlistToW ⟨_, htl₂_red⟩] at h2
                rw [h1, h2]
              rw [hno_cancel, stokesSymList_append]
              have hdiff := stokes_consHList_diff X f h hf hh (g * (l₁'.map (symVal X)).prod) y
                (Sum.inr ⟨y₂, hy₂⟩ :: tl₂)
              have hcons_eq : consHList y (Sum.inr ⟨y₂, hy₂⟩ :: tl₂) = Sum.inr ⟨y * y₂, hmul⟩ :: tl₂ := by
                simp [consHList, hy, hmul]
              rw [hcons_eq] at hdiff
              have hsub_eq : stokesSymList X f h g l₁' +
                    stokesSymList X f h (g * (l₁'.map (symVal X)).prod) (Sum.inr ⟨y * y₂, hmul⟩ :: tl₂) -
                  (stokesSymList X f h g l₁' +
                    stokesEdge f h (g * (l₁'.map (symVal X)).prod)
                      (g * (l₁'.map (symVal X)).prod * symVal (H := H) X (Sum.inr ⟨y, hy⟩)) +
                    stokesSymList X f h (g * (l₁'.map (symVal X)).prod * symVal (H := H) X (Sum.inr ⟨y, hy⟩))
                      (Sum.inr ⟨y₂, hy₂⟩ :: tl₂)) =
                  stokesSymList X f h (g * (l₁'.map (symVal X)).prod) (Sum.inr ⟨y * y₂, hmul⟩ :: tl₂) -
                    (stokesEdge f h (g * (l₁'.map (symVal X)).prod)
                      (g * (l₁'.map (symVal X)).prod * (y : G)) +
                    stokesSymList X f h (g * (l₁'.map (symVal X)).prod * (y : G))
                      (Sum.inr ⟨y₂, hy₂⟩ :: tl₂)) := by
                simp only [symVal]; ring
              rw [hsub_eq]
              exact hdiff
  have h1 := hmain (nf w₁).1.length (nf w₁).1 le_rfl (nf w₁).2 (nf w₂) g
  have hrw1 : actW (rlistToW (nf w₁).1) (nf w₂) = nf (w₁ * w₂) := by
    rw [rlistToW_nf]; unfold nf; rw [map_mul, Equiv.Perm.mul_apply]
  have hrw2 : ((nf w₁).1.map (symVal X)).prod =
      Monoid.Coprod.lift (FreeGroup.lift X) H.subtype w₁ := by
    rw [← p_rlistToW, rlistToW_nf]
  rwa [hrw1, hrw2] at h1

/-! Linear Stokes Bound on Loops -/

def stokesWord (X : Fin m → G) (f h : G → ℤ) : G → List ((Fin m ⊕ H) × Bool) → ℤ
  | _, [] => 0
  | g, a :: tl => stokesEdge f h g (g * evalLetter X a) + stokesWord X f h (g * evalLetter X a) tl

lemma stokesWord_append (X : Fin m → G) (f h : G → ℤ) (g : G)
    (l₁ l₂ : List ((Fin m ⊕ H) × Bool)) :
    stokesWord X f h g (l₁ ++ l₂) =
      stokesWord X f h g l₁ + stokesWord X f h (g * evalWord X l₁) l₂ := by
  induction l₁ generalizing g with
  | nil => simp [stokesWord, evalWord]
  | cons a tl ih =>
    simp only [List.cons_append, stokesWord, evalWord, List.map_cons, List.prod_cons]
    have hmul : g * (evalLetter X a * (tl.map (evalLetter X)).prod) =
        g * evalLetter X a * evalWord X tl := by simp [evalWord, mul_assoc]
    rw [ih (g * evalLetter X a), hmul, add_assoc]

lemma stokesWord_vs_nf (X : Fin m → G) (f h : G → ℤ)
    (hf : ∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1)
    (hh : ∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1)
    (g : G) (l : List ((Fin m ⊕ H) × Bool)) :
    |stokesWord X f h g l - stokesSymList X f h g (nf (evalW l)).1| ≤ 4 * (l.length : ℤ) := by
  induction l generalizing g with
  | nil =>
    simp [stokesWord, evalW, nf, stokesSymList]
  | cons a tl ih =>
    simp only [stokesWord, List.length_cons, Nat.cast_add, Nat.cast_one]
    let ax : Monoid.Coprod (FreeGroup (Fin m)) H :=
      a.1.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr
    let ae : Monoid.Coprod (FreeGroup (Fin m)) H := cond a.2 ax ax⁻¹
    have hew : evalW (a :: tl) = ae * evalW tl := by
      simp [evalW, ae, ax]
    rw [hew]
    have hnf_step : (nf (ae * evalW tl)).1 =
        match a with
        | (Sum.inl i, b) => consXList i b (nf (evalW tl)).1
        | (Sum.inr y, b) => consHList (cond b y y⁻¹) (nf (evalW tl)).1 := by
      unfold nf; rw [map_mul, Equiv.Perm.mul_apply]
      rcases a with ⟨i | y, b⟩
      · cases b <;> simp [ae, ax, actW, permX, consX, map_inv]
      · cases b
        · simp only [ae, ax, Sum.elim_inr, cond_false, map_inv, actW, Monoid.Coprod.lift_apply_inr, permH]
          rfl
        · simp only [ae, ax, Sum.elim_inr, cond_true, actW, Monoid.Coprod.lift_apply_inr, permH]
          rfl
    rw [hnf_step]
    have hih := ih (g * evalLetter X a)
    rcases a with ⟨i | y, b⟩
    · rw [stokes_consXList_eq]
      let ev := evalLetter (H := H) X (Sum.inl i, b)
      have hval : symVal (H := H) X (Sum.inl (i, b)) = ev := by
        cases b <;> simp [ev, symVal, evalLetter]
      rw [hval]
      have heq : stokesEdge f h g (g * ev) + stokesWord X f h (g * ev) tl -
          (stokesEdge f h g (g * ev) + stokesSymList X f h (g * ev) (nf (evalW tl)).1) =
          stokesWord X f h (g * ev) tl - stokesSymList X f h (g * ev) (nf (evalW tl)).1 := by ring
      change |stokesEdge f h g (g * ev) + stokesWord X f h (g * ev) tl -
          (stokesEdge f h g (g * ev) + stokesSymList X f h (g * ev) (nf (evalW tl)).1)| ≤ _
      rw [heq]
      change |stokesWord X f h (g * ev) tl - stokesSymList X f h (g * ev) (nf (evalW tl)).1| ≤ _ at hih
      linarith
    · have hdiff := stokes_consHList_diff X f h hf hh g (cond b y y⁻¹) (nf (evalW tl)).1
      have hval : ((cond b y y⁻¹ : H) : G) = evalLetter X (Sum.inr y, b) := by
        cases b <;> simp [evalLetter]
      rw [hval] at hdiff
      have htri := abs_add_le
        (stokesWord X f h (g * evalLetter X (Sum.inr y, b)) tl -
          stokesSymList X f h (g * evalLetter X (Sum.inr y, b)) (nf (evalW tl)).1)
        (-(stokesSymList X f h g (consHList (cond b y y⁻¹) (nf (evalW tl)).1) -
          (stokesEdge f h g (g * evalLetter X (Sum.inr y, b)) +
            stokesSymList X f h (g * evalLetter X (Sum.inr y, b)) (nf (evalW tl)).1)))
      have heq : stokesEdge f h g (g * evalLetter X (Sum.inr y, b)) +
            stokesWord X f h (g * evalLetter X (Sum.inr y, b)) tl -
          stokesSymList X f h g (consHList (cond b y y⁻¹) (nf (evalW tl)).1) =
          (stokesWord X f h (g * evalLetter X (Sum.inr y, b)) tl -
            stokesSymList X f h (g * evalLetter X (Sum.inr y, b)) (nf (evalW tl)).1) +
          (-(stokesSymList X f h g (consHList (cond b y y⁻¹) (nf (evalW tl)).1) -
            (stokesEdge f h g (g * evalLetter X (Sum.inr y, b)) +
              stokesSymList X f h (g * evalLetter X (Sum.inr y, b)) (nf (evalW tl)).1))) := by ring
      rw [heq]
      rw [abs_neg] at htri
      linarith

lemma stokesSymList_loop_bound (X : Fin m → G) (f h : G → ℤ)
    (hf : ∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1)
    (hh : ∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1)
    (g : G) (l : List (Sym H m)) (hloop : (l.map (symVal X)).prod = 1) :
    |stokesSymList X f h g l| ≤ 2 * (l.length : ℤ) ^ 2 := by
  have hstep1 : ∀ (u : G) (a : Sym H m), relDist H X u (u * symVal X a) ≤ 1 := by
    intro u a
    unfold relDist relLen
    rcases a with ⟨i, b⟩ | ⟨y, hy⟩
    · have heq : u⁻¹ * (u * symVal (H := H) X (Sum.inl (i, b))) =
          evalWord (H := H) X [(Sum.inl i, b)] := by
        cases b <;> simp [symVal, evalWord, evalLetter]
      rw [heq]; exact Nat.sInf_le ⟨[(Sum.inl i, b)], rfl, rfl⟩
    · have heq : u⁻¹ * (u * symVal (H := H) X (Sum.inr ⟨y, hy⟩)) =
          evalWord (H := H) X [(Sum.inr y, true)] := by
        simp [symVal, evalWord, evalLetter]
      rw [heq]; exact Nat.sInf_le ⟨[(Sum.inr y, true)], rfl, rfl⟩
  let f' : G → ℤ := fun v => f v - f g
  have hshift : ∀ (u : G) (ls : List (Sym H m)),
      stokesSymList X f h u ls =
        stokesSymList X f' h u ls + 2 * f g * (h (u * (ls.map (symVal X)).prod) - h u) := by
    intro u ls
    induction ls generalizing u with
    | nil => simp [stokesSymList]
    | cons a tl ih =>
      simp only [stokesSymList, List.map_cons, List.prod_cons]
      rw [ih (u * symVal X a), ← mul_assoc]
      have he : stokesEdge f h u (u * symVal X a) =
          stokesEdge f' h u (u * symVal X a) + 2 * f g * (h (u * symVal X a) - h u) := by
        simp only [stokesEdge, f']; ring
      rw [he]; ring
  rw [hshift g l, hloop, mul_one, sub_self, mul_zero, add_zero]
  have hbound : ∀ (ls : List (Sym H m)) (u : G) (k : ℕ),
      |f' u| ≤ (k : ℤ) →
      |stokesSymList X f' h u ls| ≤ (ls.length : ℤ) * (2 * (k : ℤ) + 2 * (ls.length : ℤ)) := by
    intro ls
    induction ls with
    | nil => intro u k _; simp [stokesSymList]
    | cons a tl ih =>
      intro u k hu
      simp only [stokesSymList, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hfu1 : |f' (u * symVal X a) - f' u| ≤ 1 := by
        have : f' (u * symVal X a) - f' u = f (u * symVal X a) - f u := by simp [f']
        rw [this]; exact hf _ _ (hstep1 u a)
      have hu1 : |f' (u * symVal X a)| ≤ ((k + 1 : ℕ) : ℤ) := by
        have htri := abs_add_le (f' (u * symVal X a) - f' u) (f' u)
        have hsum : f' (u * symVal X a) - f' u + f' u = f' (u * symVal X a) := by ring
        rw [hsum] at htri
        push_cast; linarith
      have hhh : |h (u * symVal X a) - h u| ≤ 1 := hh _ _ (hstep1 u a)
      have hedge : |stokesEdge f' h u (u * symVal X a)| ≤ 2 * (k : ℤ) + 1 := by
        unfold stokesEdge
        rw [abs_mul]
        have hfsum : |f' u + f' (u * symVal X a)| ≤ 2 * (k : ℤ) + 1 := by
          have := abs_add_le (f' u) (f' (u * symVal X a))
          push_cast at hu1; linarith
        nlinarith [abs_nonneg (f' u + f' (u * symVal X a)), abs_nonneg (h (u * symVal X a) - h u)]
      have htl := ih (u * symVal X a) (k + 1) hu1
      push_cast at htl
      have htri := abs_add_le (stokesEdge f' h u (u * symVal X a)) (stokesSymList X f' h (u * symVal X a) tl)
      nlinarith
  have h0 : |f' g| ≤ (0 : ℕ) := by simp [f']
  have hb := hbound l g 0 h0
  push_cast at hb
  nlinarith

lemma stokesWord_linear_bound
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hRH : RHData G H m X R C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (f h : G → ℤ),
      (∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1) →
      (∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1) →
      ∀ l : List ((Fin m ⊕ H) × Bool), evalWord X l = 1 →
        |stokesWord X f h 1 l| ≤ (K * l.length : ℕ) := by
  have hRfin : R.Finite := hRH.2.1
  let Rfs : Finset (Monoid.Coprod (FreeGroup (Fin m)) H) := hRfin.toFinset
  let M_R : ℕ := Rfs.sup fun r => (nf r).1.length
  let K : ℕ := (2 * M_R ^ 2 + 12) * C + 4
  refine ⟨K, by omega, fun f h hf hh l hl1 => ?_⟩
  have hp1 : Monoid.Coprod.lift (FreeGroup.lift X) H.subtype (evalW l) = 1 := by
    have hp : Monoid.Coprod.lift (FreeGroup.lift X) H.subtype (evalW l) = evalWord X l := by
      simp only [evalW, evalWord, map_list_prod, List.map_map]
      congr 1; apply List.map_congr_left
      rintro ⟨i | y, b⟩ _ <;> cases b <;> simp [evalLetter]
    rw [hp, hl1]
  obtain ⟨L, hLlen, hLR, hLw⟩ := hRH.2.2.2 l hp1
  have hsingle : ∀ q ∈ L, ∀ g : G,
      |stokesSymList X f h g (nf (q.1 * q.2 * q.1⁻¹)).1| ≤ 2 * (M_R : ℤ) ^ 2 + 8 := by
    intro q hq g
    rcases q with ⟨u, r⟩
    have hr1 : Monoid.Coprod.lift (FreeGroup.lift X) H.subtype r = 1 := by
      rcases hLR (u, r) hq with h1 | h2
      · exact hRH.2.2.1 r h1
      · have := hRH.2.2.1 r⁻¹ h2; rw [map_inv] at this; exact inv_eq_one.mp this
    have hrlen : (nf r).1.length ≤ M_R := by
      rcases hLR (u, r) hq with h1 | h2
      · exact Finset.le_sup (f := fun r => (nf r).1.length) (hRfin.mem_toFinset.mpr h1)
      · have hle : (nf r⁻¹).1.length ≤ M_R :=
          Finset.le_sup (f := fun r => (nf r).1.length) (hRfin.mem_toFinset.mpr h2)
        have hlen_inv : (nf r).1.length = (nf r⁻¹).1.length := by
          have := congrArg List.length (nf_inv r⁻¹)
          simpa [inv_inv] using this
        omega
    have hrloop : ((nf r).1.map (symVal X)).prod = 1 := by
      rw [← p_rlistToW, rlistToW_nf, hr1]
    have hrb := stokesSymList_loop_bound X f h hf hh
      (g * Monoid.Coprod.lift (FreeGroup.lift X) H.subtype u) (nf r).1 hrloop
    have hd1 := stokes_actW_diff X f h hf hh (u * r) u⁻¹ g
    have hd2 := stokes_actW_diff X f h hf hh u r g
    have hinv_st : stokesSymList X f h
        (g * Monoid.Coprod.lift (FreeGroup.lift X) H.subtype (u * r)) (nf u⁻¹).1 =
        - stokesSymList X f h g (nf u).1 := by
      rw [nf_inv, stokesSymList_revInv, ← p_rlistToW, rlistToW_nf, map_mul, hr1, mul_one,
        mul_inv_cancel_right]
    rw [hinv_st] at hd1
    have hM : ((nf r).1.length : ℤ) ^ 2 ≤ (M_R : ℤ) ^ 2 := by nlinarith
    rw [abs_le] at hd1 hd2 hrb ⊢
    constructor <;> nlinarith
  have hprod_bound : ∀ ls : List (Monoid.Coprod (FreeGroup (Fin m)) H × Monoid.Coprod (FreeGroup (Fin m)) H),
      (∀ q ∈ ls, ∀ g : G, |stokesSymList X f h g (nf (q.1 * q.2 * q.1⁻¹)).1| ≤ 2 * (M_R : ℤ) ^ 2 + 8) →
      ∀ g : G, |stokesSymList X f h g (nf (ls.map fun (u, r) => u * r * u⁻¹).prod).1| ≤
        (2 * (M_R : ℤ) ^ 2 + 12) * (ls.length : ℤ) := by
    intro ls
    induction ls with
    | nil => intro _ g; simp [nf, stokesSymList]
    | cons q tl ih =>
      intro hls g
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hd := stokes_actW_diff X f h hf hh (q.1 * q.2 * q.1⁻¹)
        (tl.map fun (u, r) => u * r * u⁻¹).prod g
      have hq := hls q (List.mem_cons_self ..) g
      have htl := ih (fun q' hq' => hls q' (List.mem_cons_of_mem _ hq'))
        (g * Monoid.Coprod.lift (FreeGroup.lift X) H.subtype (q.1 * q.2 * q.1⁻¹))
      rw [abs_le] at hd hq htl ⊢
      constructor <;> nlinarith
  have hLbound := hprod_bound L hsingle 1
  have hvs := stokesWord_vs_nf X f h hf hh 1 l
  rw [hLw] at hvs
  rw [abs_le] at hvs hLbound ⊢
  have hLlenZ : (L.length : ℤ) ≤ (C : ℤ) * (l.length : ℤ) := by exact_mod_cast hLlen
  push_cast [K]
  constructor <;> nlinarith

/-! From Linear Stokes Bound to `ThinTriangles` (`SubH3`) -/

section ThinTrianglesProof

lemma exists_evalW_s (w : Monoid.Coprod (FreeGroup (Fin m)) H) :
    ∃ l : List ((Fin m ⊕ H) × Bool), evalW l = w := by
  induction w using Monoid.Coprod.induction_on with
  | inl f =>
    induction f using FreeGroup.induction_on with
    | C1 => exact ⟨[], by simp [evalW]⟩
    | of i => exact ⟨[(Sum.inl i, true)], by simp [evalW]⟩
    | inv_of i => exact ⟨[(Sum.inl i, false)], by simp [evalW]⟩
    | mul f₁ f₂ h₁ h₂ =>
      obtain ⟨l₁, hl₁⟩ := h₁; obtain ⟨l₂, hl₂⟩ := h₂
      refine ⟨l₁ ++ l₂, ?_⟩
      simp only [evalW, List.map_append, List.prod_append] at hl₁ hl₂ ⊢
      rw [hl₁, hl₂, map_mul]
  | inr h => exact ⟨[(Sum.inr h, true)], by simp [evalW]⟩
  | mul w₁ w₂ h₁ h₂ =>
    obtain ⟨l₁, hl₁⟩ := h₁; obtain ⟨l₂, hl₂⟩ := h₂
    refine ⟨l₁ ++ l₂, ?_⟩
    simp only [evalW, List.map_append, List.prod_append] at hl₁ hl₂ ⊢
    rw [hl₁, hl₂]

lemma exists_evalWord_s {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype)) (g : G) :
    ∃ l : List ((Fin m ⊕ H) × Bool), evalWord X l = g := by
  obtain ⟨w, rfl⟩ := hsurj g
  obtain ⟨l, rfl⟩ := exists_evalW_s (H := H) w
  refine ⟨l, ?_⟩
  simp only [evalW, evalWord, map_list_prod, List.map_map]
  congr 1; apply List.map_congr_left
  rintro ⟨i | h, b⟩ _ <;> cases b <;> simp [evalLetter]

lemma relLen_le_s (X : Fin m → G) (l : List ((Fin m ⊕ H) × Bool)) :
    relLen H X (evalWord X l) ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, rfl⟩

lemma exists_relLen_word_s {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype)) (g : G) :
    ∃ l : List ((Fin m ⊕ H) × Bool), l.length = relLen H X g ∧ evalWord X l = g := by
  obtain ⟨l, hl⟩ := exists_evalWord_s hsurj g
  exact Nat.sInf_mem (show {n | ∃ l, l.length = n ∧ evalWord X l = g}.Nonempty from ⟨l.length, l, rfl, hl⟩)

lemma relDist_self_s (X : Fin m → G) (x : G) : relDist H X x x = 0 := by
  unfold relDist
  rw [inv_mul_cancel]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], rfl, by simp [evalWord]⟩)

lemma relDist_mul_left_s (X : Fin m → G) (z x y : G) :
    relDist H X (z * x) (z * y) = relDist H X x y := by
  unfold relDist; congr 1; group

lemma evalWord_invList_s (X : Fin m → G) (l : List ((Fin m ⊕ H) × Bool)) :
    evalWord X ((l.map fun (s, b) => (s, !b)).reverse) = (evalWord X l)⁻¹ := by
  induction l with
  | nil => simp [evalWord]
  | cons a tl ih =>
    simp only [List.map_cons, List.reverse_cons, evalWord, List.map_append, List.prod_append,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
    rw [ih]; congr 1
    rcases a with ⟨s, b⟩; cases b <;> simp [evalLetter]

lemma relDist_comm_s {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype)) (x y : G) :
    relDist H X x y = relDist H X y x := by
  have hle : ∀ a b : G, relDist H X a b ≤ relDist H X b a := by
    intro a b
    obtain ⟨l, hlen, hev⟩ := exists_relLen_word_s hsurj (b⁻¹ * a)
    have hinv : evalWord X ((l.map fun (s, b) => (s, !b)).reverse) = a⁻¹ * b := by
      rw [evalWord_invList_s, hev]; group
    have h1 := relLen_le_s X ((l.map fun (s, b) => (s, !b)).reverse)
    rw [hinv, List.length_reverse, List.length_map, hlen] at h1
    exact h1
  exact le_antisymm (hle x y) (hle y x)

lemma relDist_triangle_s {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype)) (x y z : G) :
    relDist H X x z ≤ relDist H X x y + relDist H X y z := by
  obtain ⟨l₁, hl₁, he₁⟩ := exists_relLen_word_s hsurj (x⁻¹ * y)
  obtain ⟨l₂, hl₂, he₂⟩ := exists_relLen_word_s hsurj (y⁻¹ * z)
  have hev : evalWord X (l₁ ++ l₂) = x⁻¹ * z := by
    simp only [evalWord, List.map_append, List.prod_append] at *
    rw [he₁, he₂]; group
  have h1 := relLen_le_s X (l₁ ++ l₂)
  rw [hev, List.length_append, hl₁, hl₂] at h1
  exact h1

lemma exists_geod_s {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype)) (x y : G) :
    ∃ γ : ℕ → G, IsGeod (relDist H X) x y γ := by
  obtain ⟨l, hlen, hev⟩ := exists_relLen_word_s hsurj (x⁻¹ * y)
  change l.length = relDist H X x y at hlen
  refine ⟨fun i => x * evalWord X (l.take i), ?_, ?_, ?_⟩
  · simp [evalWord]
  · dsimp only; rw [← hlen, List.take_length, hev]; group
  · intro i j hij hj
    dsimp only
    have htake : l.take j = l.take i ++ (l.drop i).take (j - i) := by
      rw [← List.take_append_drop i (l.take j)]
      congr 1
      · rw [List.take_take, Nat.min_eq_left hij]
      · rw [List.drop_take]
    have hle1 : relDist H X (x * evalWord X (l.take i)) (x * evalWord X (l.take j)) ≤ j - i := by
      rw [relDist_mul_left_s]
      have he : (evalWord X (l.take i))⁻¹ * evalWord X (l.take j) =
          evalWord X ((l.drop i).take (j - i)) := by
        rw [htake]; simp only [evalWord, List.map_append, List.prod_append]; group
      rw [relDist, he]
      exact (relLen_le_s X _).trans (by simp)
    have hle2 : relDist H X x (x * evalWord X (l.take i)) ≤ i := by
      rw [relDist, show x⁻¹ * (x * evalWord X (l.take i)) = evalWord X (l.take i) by group]
      exact (relLen_le_s X _).trans (by simp)
    have hle3 : relDist H X (x * evalWord X (l.take j)) y ≤ relDist H X x y - j := by
      have hfull : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
      have he : (x * evalWord X (l.take j))⁻¹ * y = evalWord X (l.drop j) := by
        have : evalWord X (l.take j) * evalWord X (l.drop j) = x⁻¹ * y := by
          rw [← hev]; conv_rhs => rw [hfull]
          simp [evalWord, List.prod_append]
        calc (x * evalWord X (l.take j))⁻¹ * y
            = (evalWord X (l.take j))⁻¹ * (x⁻¹ * y) := by group
          _ = (evalWord X (l.take j))⁻¹ * (evalWord X (l.take j) * evalWord X (l.drop j)) := by rw [this]
          _ = evalWord X (l.drop j) := by group
      rw [relDist, he]
      exact (relLen_le_s X _).trans (by simp [hlen])
    have ht1 := relDist_triangle_s hsurj x (x * evalWord X (l.take i)) (x * evalWord X (l.take j))
    have ht2 := relDist_triangle_s hsurj x (x * evalWord X (l.take j)) y
    omega

lemma isGeod_rev_s {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    {x y : G} {γ : ℕ → G} (hγ : IsGeod (relDist H X) x y γ) :
    IsGeod (relDist H X) y x (fun i => γ (relDist H X x y - i)) := by
  have hcomm := relDist_comm_s hsurj x y
  refine ⟨by simp [hγ.2.1], ?_, ?_⟩
  · dsimp only; rw [← hcomm, Nat.sub_self, hγ.1]
  · intro i j hij hj
    dsimp only
    rw [← hcomm] at hj
    rw [relDist_comm_s hsurj]
    have h := hγ.2.2 (relDist H X x y - j) (relDist H X x y - i) (by omega) (by omega)
    omega

lemma isGeod_sub_s {X : Fin m → G}
    {x y : G} {γ : ℕ → G} (hγ : IsGeod (relDist H X) x y γ)
    {s₁ s₂ : ℕ} (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ relDist H X x y) :
    IsGeod (relDist H X) (γ s₁) (γ s₂) (fun t => γ (s₁ + t)) := by
  have hd : relDist H X (γ s₁) (γ s₂) = s₂ - s₁ := hγ.2.2 s₁ s₂ hs12 hs2
  refine ⟨by simp, ?_, ?_⟩
  · dsimp only; rw [hd, Nat.add_sub_of_le hs12]
  · intro i j hij hj
    dsimp only
    rw [hd] at hj
    have h := hγ.2.2 (s₁ + i) (s₁ + j) (by omega) (by omega)
    omega

lemma exists_geod_word_s {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    {a b : G} {γ : ℕ → G} (hγ : IsGeod (relDist H X) a b γ) :
    ∃ l : List ((Fin m ⊕ H) × Bool),
      l.length = relDist H X a b ∧
      (∀ k ≤ relDist H X a b, a * evalWord X (l.take k) = γ k) ∧
      (∀ (f h : G → ℤ),
        stokesWord X f h a l =
          ∑ t ∈ Finset.range (relDist H X a b), stokesEdge f h (γ t) (γ (t + 1))) := by
  have hstep : ∀ t < relDist H X a b, ∃ c : (Fin m ⊕ H) × Bool, γ t * evalLetter X c = γ (t + 1) := by
    intro t ht
    have hd : relDist H X (γ t) (γ (t + 1)) = 1 := by
      have := hγ.2.2 t (t + 1) (by omega) (by omega); omega
    obtain ⟨w, hwlen, hwev⟩ := exists_relLen_word_s hsurj ((γ t)⁻¹ * γ (t + 1))
    rw [show relLen H X ((γ t)⁻¹ * γ (t + 1)) = 1 from hd] at hwlen
    rcases w with _ | ⟨c, tl⟩
    · simp at hwlen
    · cases tl with
      | nil =>
        refine ⟨c, ?_⟩
        simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hwev
        rw [hwev]; group
      | cons _ _ => simp at hwlen
  let stepC (t : ℕ) : (Fin m ⊕ H) × Bool :=
    if ht : t < relDist H X a b then Classical.choose (hstep t ht) else (Sum.inr 1, true)
  have hstepC : ∀ t < relDist H X a b, γ t * evalLetter X (stepC t) = γ (t + 1) := by
    intro t ht
    simp only [stepC, dif_pos ht]
    exact Classical.choose_spec (hstep t ht)
  let mkL (k : ℕ) : List ((Fin m ⊕ H) × Bool) := (List.range k).map stepC
  have hmkL_val : ∀ k ≤ relDist H X a b, a * evalWord X (mkL k) = γ k := by
    intro k
    induction k with
    | zero => intro _; simp [mkL, evalWord, hγ.1]
    | succ k ih =>
      intro hk
      have hsp : mkL (k + 1) = mkL k ++ [stepC k] := by simp [mkL, List.range_succ]
      rw [hsp]
      have happ : evalWord X (mkL k ++ [stepC k]) = evalWord X (mkL k) * evalLetter X (stepC k) := by
        simp [evalWord, List.prod_append]
      rw [happ, ← mul_assoc, ih (by omega), hstepC k (by omega)]
  have hmkL_take : ∀ k ≤ relDist H X a b, (mkL (relDist H X a b)).take k = mkL k := by
    intro k hk
    simp only [mkL, ← List.map_take, List.take_range, Nat.min_eq_left hk]
  have hmkL_stokes : ∀ (f h : G → ℤ) (k : ℕ), k ≤ relDist H X a b →
      stokesWord X f h a (mkL k) =
        ∑ t ∈ Finset.range k, stokesEdge f h (γ t) (γ (t + 1)) := by
    intro f h k
    induction k with
    | zero => intro _; simp [mkL, stokesWord]
    | succ k ih =>
      intro hk
      have hsp : mkL (k + 1) = mkL k ++ [stepC k] := by simp [mkL, List.range_succ]
      rw [hsp, stokesWord_append, ih (by omega), hmkL_val k (by omega), Finset.sum_range_succ]
      simp only [stokesWord, add_zero, hstepC k (by omega)]
  refine ⟨mkL (relDist H X a b), by simp [mkL], ?_, ?_⟩
  · intro k hk; rw [hmkL_take k hk, hmkL_val k hk]
  · intro f h; exact hmkL_stokes f h (relDist H X a b) le_rfl

lemma stokesWord_eq_zero_of_f_zero (X : Fin m → G) (f h : G → ℤ) (g : G)
    (l : List ((Fin m ⊕ H) × Bool))
    (hf0 : ∀ k ≤ l.length, f (g * evalWord X (l.take k)) = 0) :
    stokesWord X f h g l = 0 := by
  induction l generalizing g with
  | nil => simp [stokesWord]
  | cons a tl ih =>
    simp only [stokesWord]
    have h0 : f g = 0 := by
      have := hf0 0 (Nat.zero_le _)
      simpa [evalWord] using this
    have h1 : f (g * evalLetter X a) = 0 := by
      have := hf0 1 (by simp)
      simpa [evalWord] using this
    have hedge : stokesEdge f h g (g * evalLetter X a) = 0 := by
      simp [stokesEdge, h0, h1]
    have htl : stokesWord X f h (g * evalLetter X a) tl = 0 := by
      apply ih
      intro k hk
      have h := hf0 (k + 1) (by simp; omega)
      have heq : g * evalWord X ((a :: tl).take (k + 1)) =
          g * evalLetter X a * evalWord X (tl.take k) := by
        simp [evalWord, mul_assoc]
      rwa [heq] at h
    rw [hedge, htl, zero_add]

lemma sum_odd_int (R : ℕ) :
    ∑ j ∈ Finset.range R, (2 * (j : ℤ) + 1) = (R : ℤ) ^ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

lemma stokes_geod_bypass_bound {X : Fin m → G} {K : ℕ}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (hStokes : ∀ (f h : G → ℤ),
      (∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1) →
      (∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1) →
      ∀ l : List ((Fin m ⊕ H) × Bool), evalWord X l = 1 →
        |stokesWord X f h 1 l| ≤ (K * l.length : ℕ))
    {a b : G} {γ : ℕ → G} (hγ : IsGeod (relDist H X) a b γ)
    {i R : ℕ} (hi1 : R ≤ i) (hi2 : i + R ≤ relDist H X a b)
    (l_by : List ((Fin m ⊕ H) × Bool))
    (hby_end : b * evalWord X l_by = a)
    (hby_far : ∀ k ≤ l_by.length, R ≤ relDist H X (γ i) (b * evalWord X (l_by.take k))) :
    R ^ 2 ≤ K * (relDist H X a b + l_by.length) := by
  let L := relDist H X a b
  let p := γ i
  let f : G → ℤ := fun v => max 0 ((R : ℤ) - (relDist H X p v : ℤ))
  let h : G → ℤ := fun v => (relDist H X a v : ℤ)
  have hf_lip : ∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1 := by
    intro x y hxy
    have ht1 := relDist_triangle_s hsurj p x y
    have ht2 := relDist_triangle_s hsurj p y x
    have hc := relDist_comm_s hsurj x y
    dsimp only [f]
    rw [abs_le]
    constructor <;> omega
  have hh_lip : ∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1 := by
    intro x y hxy
    have ht1 := relDist_triangle_s hsurj a x y
    have ht2 := relDist_triangle_s hsurj a y x
    have hc := relDist_comm_s hsurj x y
    dsimp only [h]
    rw [abs_le]; omega
  let f' : G → ℤ := fun v => f (a * v)
  let h' : G → ℤ := fun v => h (a * v)
  have hf'_lip : ∀ x y : G, relDist H X x y ≤ 1 → |f' y - f' x| ≤ 1 := by
    intro x y hxy; apply hf_lip; rwa [relDist_mul_left_s]
  have hh'_lip : ∀ x y : G, relDist H X x y ≤ 1 → |h' y - h' x| ≤ 1 := by
    intro x y hxy; apply hh_lip; rwa [relDist_mul_left_s]
  have hshift : ∀ (g : G) (l : List ((Fin m ⊕ H) × Bool)),
      stokesWord X f' h' g l = stokesWord X f h (a * g) l := by
    intro g l
    induction l generalizing g with
    | nil => simp [stokesWord]
    | cons c tl ih =>
      simp only [stokesWord, ih, mul_assoc]
      rfl
  obtain ⟨l_g, hlg_len, hlg_val, hlg_st⟩ := exists_geod_word_s hsurj hγ
  have hlg_end : a * evalWord X l_g = b := by
    have h1 := hlg_val L le_rfl
    dsimp only [L] at h1
    rw [hγ.2.1] at h1
    rw [← hlg_len, List.take_length] at h1
    exact h1
  have hloop : evalWord X (l_g ++ l_by) = 1 := by
    have happ : evalWord X (l_g ++ l_by) = evalWord X l_g * evalWord X l_by := by
      simp [evalWord, List.prod_append]
    rw [happ]
    have h1 : a * (evalWord X l_g * evalWord X l_by) = a * 1 := by
      rw [← mul_assoc, hlg_end, hby_end, mul_one]
    exact mul_left_cancel h1
  have hbd := hStokes f' h' hf'_lip hh'_lip (l_g ++ l_by) hloop
  rw [hshift 1, mul_one, stokesWord_append, hlg_end] at hbd
  have hby_zero : stokesWord X f h b l_by = 0 := by
    apply stokesWord_eq_zero_of_f_zero
    intro k hk
    have hfar := hby_far k hk
    dsimp only [f, p]
    omega
  rw [hby_zero, add_zero, hlg_st] at hbd
  -- Lower bound `∑ t ∈ range L, stokesEdge f h (γ t) (γ (t + 1)) ≥ R ^ 2`
  have hge_f : ∀ t ∈ Finset.range L, f (γ t) ≤ stokesEdge f h (γ t) (γ (t + 1)) := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp ht
    have hd1 : relDist H X a (γ t) = t := by
      have := hγ.2.2 0 t (Nat.zero_le _) (by omega); rwa [hγ.1, Nat.sub_zero] at this
    have hd2 : relDist H X a (γ (t + 1)) = t + 1 := by
      have := hγ.2.2 0 (t + 1) (Nat.zero_le _) (by omega); rwa [hγ.1, Nat.sub_zero] at this
    have hdh : h (γ (t + 1)) - h (γ t) = 1 := by dsimp only [h]; rw [hd1, hd2]; omega
    have hfnn : 0 ≤ f (γ (t + 1)) := le_max_left _ _
    unfold stokesEdge; rw [hdh]; linarith
  have hsum_ge1 : ∑ t ∈ Finset.range L, f (γ t) ≤
      ∑ t ∈ Finset.range L, stokesEdge f h (γ t) (γ (t + 1)) := Finset.sum_le_sum hge_f
  let idxA : ℕ → ℕ := fun j => i + (R - 1 - j)
  let idxB : ℕ → ℕ := fun j => i - (R - j)
  let A : Finset ℕ := (Finset.range R).image idxA
  let B : Finset ℕ := (Finset.range R).image idxB
  have hA_inj : Set.InjOn idxA (Finset.range R : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only [idxA] at heq; omega
  have hB_inj : Set.InjOn idxB (Finset.range R : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only [idxB] at heq; omega
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t htA htB
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp htA
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp htB
    simp only [Finset.mem_range] at hj₁ hj₂
    dsimp only [idxA, idxB] at heq; omega
  have hAB_sub : A ∪ B ⊆ Finset.range L := by
    intro t ht
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp ht with htA | htB
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htA
      rw [Finset.mem_range] at hj; dsimp only [idxA]; omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htB
      rw [Finset.mem_range] at hj; dsimp only [idxB]; omega
  have hsum_A : ∑ t ∈ A, f (γ t) = ∑ j ∈ Finset.range R, ((j : ℤ) + 1) := by
    rw [Finset.sum_image hA_inj]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hd : relDist H X p (γ (idxA j)) = R - 1 - j := by
      have := hγ.2.2 i (idxA j) (by dsimp [idxA]; omega) (by dsimp [idxA]; omega)
      dsimp only [p, idxA] at this ⊢; omega
    dsimp only [f]; rw [hd]; omega
  have hsum_B : ∑ t ∈ B, f (γ t) = ∑ j ∈ Finset.range R, (j : ℤ) := by
    rw [Finset.sum_image hB_inj]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hd : relDist H X p (γ (idxB j)) = R - j := by
      rw [relDist_comm_s hsurj]
      have := hγ.2.2 (idxB j) i (by dsimp [idxB]; omega) (by omega)
      dsimp only [p, idxB] at this ⊢; omega
    dsimp only [f]; rw [hd]; omega
  have hsum_AB : (R : ℤ) ^ 2 ≤ ∑ t ∈ Finset.range L, f (γ t) := by
    calc (R : ℤ) ^ 2 = ∑ j ∈ Finset.range R, (2 * (j : ℤ) + 1) := (sum_odd_int R).symm
      _ = (∑ j ∈ Finset.range R, ((j : ℤ) + 1)) + ∑ j ∈ Finset.range R, (j : ℤ) := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ t ∈ A, f (γ t) + ∑ t ∈ B, f (γ t) := by rw [hsum_A, hsum_B]
      _ = ∑ t ∈ A ∪ B, f (γ t) := (Finset.sum_union hAB_disj).symm
      _ ≤ ∑ t ∈ Finset.range L, f (γ t) :=
            Finset.sum_le_sum_of_subset_of_nonneg hAB_sub (fun _ _ _ => le_max_left _ _)
  have hR2_le : (R : ℤ) ^ 2 ≤ (K * (l_g ++ l_by).length : ℕ) := by
    have hle1 : (R : ℤ) ^ 2 ≤ ∑ t ∈ Finset.range L, stokesEdge f h (γ t) (γ (t + 1)) :=
      hsum_AB.trans hsum_ge1
    have hle2 : ∑ t ∈ Finset.range L, stokesEdge f h (γ t) (γ (t + 1)) ≤
        |∑ t ∈ Finset.range L, stokesEdge f h (γ t) (γ (t + 1))| := le_abs_self _
    exact hle1.trans (hle2.trans hbd)
  rw [List.length_append, hlg_len] at hR2_le
  exact_mod_cast hR2_le

lemma concat_geod_bypass_far {X : Fin m → G} {p a b : G} {R : ℕ}
    {l₁ l₂ : List ((Fin m ⊕ H) × Bool)}
    (h1_end : a * evalWord X l₁ = b)
    (h1_far : ∀ k ≤ l₁.length, R ≤ relDist H X p (a * evalWord X (l₁.take k)))
    (h2_far : ∀ k ≤ l₂.length, R ≤ relDist H X p (b * evalWord X (l₂.take k))) :
    ∀ k ≤ (l₁ ++ l₂).length, R ≤ relDist H X p (a * evalWord X ((l₁ ++ l₂).take k)) := by
  intro k hk
  by_cases hkl : k ≤ l₁.length
  · rw [List.take_append_of_le_length hkl]
    exact h1_far k hkl
  · rw [List.take_append]
    have ht1 : l₁.take k = l₁ := List.take_of_length_le (by omega)
    rw [ht1]
    have happ : evalWord X (l₁ ++ l₂.take (k - l₁.length)) =
        evalWord X l₁ * evalWord X (l₂.take (k - l₁.length)) := by
      simp [evalWord, List.prod_append]
    rw [happ, ← mul_assoc, h1_end]
    rw [List.length_append] at hk
    exact h2_far (k - l₁.length) (by omega)

lemma stokes_quad_bound {X : Fin m → G} {K : ℕ}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (hStokes : ∀ (f h : G → ℤ),
      (∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1) →
      (∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1) →
      ∀ l : List ((Fin m ⊕ H) × Bool), evalWord X l = 1 →
        |stokesWord X f h 1 l| ≤ (K * l.length : ℕ))
    {a b c d : G} {γab γbc γcd γda : ℕ → G}
    (hab : IsGeod (relDist H X) a b γab) (hbc : IsGeod (relDist H X) b c γbc)
    (hcd : IsGeod (relDist H X) c d γcd) (hda : IsGeod (relDist H X) d a γda)
    {i R : ℕ} (hi1 : R ≤ i) (hi2 : i + R ≤ relDist H X a b)
    (hfar_bc : ∀ t ≤ relDist H X b c, R ≤ relDist H X (γab i) (γbc t))
    (hfar_cd : ∀ t ≤ relDist H X c d, R ≤ relDist H X (γab i) (γcd t))
    (hfar_da : ∀ t ≤ relDist H X d a, R ≤ relDist H X (γab i) (γda t)) :
    R ^ 2 ≤ K * (relDist H X a b + relDist H X b c + relDist H X c d + relDist H X d a) := by
  obtain ⟨l1, hl1_len, hl1_val, _⟩ := exists_geod_word_s hsurj hbc
  obtain ⟨l2, hl2_len, hl2_val, _⟩ := exists_geod_word_s hsurj hcd
  obtain ⟨l3, hl3_len, hl3_val, _⟩ := exists_geod_word_s hsurj hda
  have he1 : b * evalWord X l1 = c := by
    have h := hl1_val (relDist H X b c) le_rfl; rw [hbc.2.1] at h; rw [← hl1_len, List.take_length] at h; exact h
  have he2 : c * evalWord X l2 = d := by
    have h := hl2_val (relDist H X c d) le_rfl; rw [hcd.2.1] at h; rw [← hl2_len, List.take_length] at h; exact h
  have he3 : d * evalWord X l3 = a := by
    have h := hl3_val (relDist H X d a) le_rfl; rw [hda.2.1] at h; rw [← hl3_len, List.take_length] at h; exact h
  have he12 : b * evalWord X (l1 ++ l2) = d := by
    rw [show evalWord X (l1 ++ l2) = evalWord X l1 * evalWord X l2 by simp [evalWord, List.prod_append],
      ← mul_assoc, he1, he2]
  have he123 : b * evalWord X ((l1 ++ l2) ++ l3) = a := by
    rw [show evalWord X ((l1 ++ l2) ++ l3) = evalWord X (l1 ++ l2) * evalWord X l3 by
      simp [evalWord, List.prod_append, mul_assoc], ← mul_assoc, he12, he3]
  have hf12 := concat_geod_bypass_far he1
    (fun k hk => by rw [hl1_len] at hk; rw [hl1_val k hk]; exact hfar_bc k hk)
    (fun k hk => by rw [hl2_len] at hk; rw [hl2_val k hk]; exact hfar_cd k hk)
  have hf123 := concat_geod_bypass_far he12 hf12
    (fun k hk => by rw [hl3_len] at hk; rw [hl3_val k hk]; exact hfar_da k hk)
  have hbd := stokes_geod_bypass_bound hsurj hStokes hab hi1 hi2 ((l1 ++ l2) ++ l3) he123 hf123
  simp only [List.length_append, hl1_len, hl2_len, hl3_len] at hbd
  simpa [Nat.add_assoc] using hbd

lemma stokes_hex_bound {X : Fin m → G} {K : ℕ}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (hStokes : ∀ (f h : G → ℤ),
      (∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1) →
      (∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1) →
      ∀ l : List ((Fin m ⊕ H) × Bool), evalWord X l = 1 →
        |stokesWord X f h 1 l| ≤ (K * l.length : ℕ))
    {v1 v2 v3 v4 v5 v6 : G} {g12 g23 g34 g45 g56 g61 : ℕ → G}
    (h12 : IsGeod (relDist H X) v1 v2 g12) (h23 : IsGeod (relDist H X) v2 v3 g23)
    (h34 : IsGeod (relDist H X) v3 v4 g34) (h45 : IsGeod (relDist H X) v4 v5 g45)
    (h56 : IsGeod (relDist H X) v5 v6 g56) (h61 : IsGeod (relDist H X) v6 v1 g61)
    {i R : ℕ} (hi1 : R ≤ i) (hi2 : i + R ≤ relDist H X v1 v2)
    (hf23 : ∀ t ≤ relDist H X v2 v3, R ≤ relDist H X (g12 i) (g23 t))
    (hf34 : ∀ t ≤ relDist H X v3 v4, R ≤ relDist H X (g12 i) (g34 t))
    (hf45 : ∀ t ≤ relDist H X v4 v5, R ≤ relDist H X (g12 i) (g45 t))
    (hf56 : ∀ t ≤ relDist H X v5 v6, R ≤ relDist H X (g12 i) (g56 t))
    (hf61 : ∀ t ≤ relDist H X v6 v1, R ≤ relDist H X (g12 i) (g61 t)) :
    R ^ 2 ≤ K * (relDist H X v1 v2 + relDist H X v2 v3 + relDist H X v3 v4 +
      relDist H X v4 v5 + relDist H X v5 v6 + relDist H X v6 v1) := by
  obtain ⟨l1, hl1_len, hl1_val, _⟩ := exists_geod_word_s hsurj h23
  obtain ⟨l2, hl2_len, hl2_val, _⟩ := exists_geod_word_s hsurj h34
  obtain ⟨l3, hl3_len, hl3_val, _⟩ := exists_geod_word_s hsurj h45
  obtain ⟨l4, hl4_len, hl4_val, _⟩ := exists_geod_word_s hsurj h56
  obtain ⟨l5, hl5_len, hl5_val, _⟩ := exists_geod_word_s hsurj h61
  have happ : ∀ u v : List ((Fin m ⊕ H) × Bool), evalWord X (u ++ v) = evalWord X u * evalWord X v :=
    fun u v => by simp [evalWord, List.prod_append]
  have he1 : v2 * evalWord X l1 = v3 := by
    have h := hl1_val (relDist H X v2 v3) le_rfl; rw [h23.2.1] at h; rw [← hl1_len, List.take_length] at h; exact h
  have he2 : v3 * evalWord X l2 = v4 := by
    have h := hl2_val (relDist H X v3 v4) le_rfl; rw [h34.2.1] at h; rw [← hl2_len, List.take_length] at h; exact h
  have he3 : v4 * evalWord X l3 = v5 := by
    have h := hl3_val (relDist H X v4 v5) le_rfl; rw [h45.2.1] at h; rw [← hl3_len, List.take_length] at h; exact h
  have he4 : v5 * evalWord X l4 = v6 := by
    have h := hl4_val (relDist H X v5 v6) le_rfl; rw [h56.2.1] at h; rw [← hl4_len, List.take_length] at h; exact h
  have he5 : v6 * evalWord X l5 = v1 := by
    have h := hl5_val (relDist H X v6 v1) le_rfl; rw [h61.2.1] at h; rw [← hl5_len, List.take_length] at h; exact h
  have he12 : v2 * evalWord X (l1 ++ l2) = v4 := by rw [happ, ← mul_assoc, he1, he2]
  have he123 : v2 * evalWord X ((l1 ++ l2) ++ l3) = v5 := by rw [happ, ← mul_assoc, he12, he3]
  have he1234 : v2 * evalWord X (((l1 ++ l2) ++ l3) ++ l4) = v6 := by rw [happ, ← mul_assoc, he123, he4]
  have he12345 : v2 * evalWord X ((((l1 ++ l2) ++ l3) ++ l4) ++ l5) = v1 := by rw [happ, ← mul_assoc, he1234, he5]
  have h12f := concat_geod_bypass_far he1
    (fun k hk => by rw [hl1_len] at hk; rw [hl1_val k hk]; exact hf23 k hk)
    (fun k hk => by rw [hl2_len] at hk; rw [hl2_val k hk]; exact hf34 k hk)
  have h123f := concat_geod_bypass_far he12 h12f
    (fun k hk => by rw [hl3_len] at hk; rw [hl3_val k hk]; exact hf45 k hk)
  have h1234f := concat_geod_bypass_far he123 h123f
    (fun k hk => by rw [hl4_len] at hk; rw [hl4_val k hk]; exact hf56 k hk)
  have h12345f := concat_geod_bypass_far he1234 h1234f
    (fun k hk => by rw [hl5_len] at hk; rw [hl5_val k hk]; exact hf61 k hk)
  have hbd := stokes_geod_bypass_bound hsurj hStokes h12 hi1 hi2 ((((l1 ++ l2) ++ l3) ++ l4) ++ l5)
    he12345 h12345f
  simp only [List.length_append, hl1_len, hl2_len, hl3_len, hl4_len, hl5_len] at hbd
  simpa [Nat.add_assoc] using hbd

lemma two_geod_dist_lower {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    {x y z : G} {γ₁ γ₂ : ℕ → G}
    (h₁ : IsGeod (relDist H X) x y γ₁) (h₂ : IsGeod (relDist H X) x z γ₂)
    {t s : ℕ} (ht1 : t ≤ relDist H X x y) (ht2 : t ≤ relDist H X x z) (hs : s ≤ relDist H X x z) :
    relDist H X (γ₁ t) (γ₂ t) ≤ 2 * relDist H X (γ₁ t) (γ₂ s) := by
  have hd1 : relDist H X x (γ₁ t) = t := by
    have := h₁.2.2 0 t (Nat.zero_le _) ht1; rwa [h₁.1, Nat.sub_zero] at this
  have hd2 : relDist H X x (γ₂ s) = s := by
    have := h₂.2.2 0 s (Nat.zero_le _) hs; rwa [h₂.1, Nat.sub_zero] at this
  have htri1 := relDist_triangle_s hsurj x (γ₂ s) (γ₁ t)
  have htri2 := relDist_triangle_s hsurj x (γ₁ t) (γ₂ s)
  have htri3 := relDist_triangle_s hsurj (γ₁ t) (γ₂ s) (γ₂ t)
  have hcomm1 := relDist_comm_s hsurj (γ₁ t) (γ₂ s)
  have hcomm2 := relDist_comm_s hsurj (γ₂ s) (γ₂ t)
  rcases le_total s t with hst | hts
  · have hst' := h₂.2.2 s t hst ht2; omega
  · have hts' := h₂.2.2 t s hts hs; omega

lemma long_run_bound {X : Fin m → G} {K : ℕ}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (hStokes : ∀ (f h : G → ℤ),
      (∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1) →
      (∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1) →
      ∀ l : List ((Fin m ⊕ H) × Bool), evalWord X l = 1 →
        |stokesWord X f h 1 l| ≤ (K * l.length : ℕ))
    {x y z : G} {γ₁ γ₂ : ℕ → G}
    (h₁ : IsGeod (relDist H X) x y γ₁) (h₂ : IsGeod (relDist H X) x z γ₂)
    {M s : ℕ} (hM : 2000 ≤ M)
    (hs1 : s + 4 * M ≤ relDist H X x y) (hs2 : s + 4 * M ≤ relDist H X x z)
    (hle_s : relDist H X (γ₁ s) (γ₂ s) ≤ M)
    (hle_e : relDist H X (γ₁ (s + 4 * M)) (γ₂ (s + 4 * M)) ≤ M)
    (hmid : M / 100 ≤ relDist H X (γ₁ (s + 2 * M)) (γ₂ (s + 2 * M))) :
    M ≤ 500000 * K + 2000 := by
  let a := γ₁ s
  let b := γ₁ (s + 4 * M)
  let c := γ₂ (s + 4 * M)
  let d := γ₂ s
  have hab : IsGeod (relDist H X) a b (fun t => γ₁ (s + t)) := isGeod_sub_s h₁ (by omega) hs1
  have hcd_fwd : IsGeod (relDist H X) d c (fun t => γ₂ (s + t)) := isGeod_sub_s h₂ (by omega) hs2
  have hcd := isGeod_rev_s hsurj hcd_fwd
  obtain ⟨γbc, hbc⟩ := exists_geod_s hsurj b c
  obtain ⟨γda, hda⟩ := exists_geod_s hsurj d a
  have hd_ab : relDist H X a b = 4 * M := by
    dsimp only [a, b]; have := h₁.2.2 s (s + 4 * M) (by omega) hs1; omega
  have hd_cd : relDist H X c d = 4 * M := by
    dsimp only [c, d]; rw [relDist_comm_s hsurj]
    have := h₂.2.2 s (s + 4 * M) (by omega) hs2; omega
  have hd_dc : relDist H X d c = 4 * M := by rw [relDist_comm_s hsurj]; exact hd_cd
  have hd_bc : relDist H X b c ≤ M := hle_e
  have hd_da : relDist H X d a ≤ M := by dsimp only [d, a]; rw [relDist_comm_s hsurj]; exact hle_s
  set R := M / 200
  have hR_le : R ≤ 2 * M := by omega
  have hfar_bc : ∀ t ≤ relDist H X b c, R ≤ relDist H X (γ₁ (s + 2 * M)) (γbc t) := by
    intro t ht
    have h1 : relDist H X b (γbc t) = t := by
      have := hbc.2.2 0 t (Nat.zero_le _) ht; rwa [hbc.1, Nat.sub_zero] at this
    have h2 : relDist H X (γ₁ (s + 2 * M)) b = 2 * M := by
      dsimp only [b]; have := h₁.2.2 (s + 2 * M) (s + 4 * M) (by omega) hs1; omega
    have htri := relDist_triangle_s hsurj (γ₁ (s + 2 * M)) (γbc t) b
    have hcomm := relDist_comm_s hsurj (γbc t) b
    omega
  have hfar_da : ∀ t ≤ relDist H X d a, R ≤ relDist H X (γ₁ (s + 2 * M)) (γda t) := by
    intro t ht
    have h1 : relDist H X (γda t) a = relDist H X d a - t := by
      have := hda.2.2 t (relDist H X d a) ht le_rfl; rwa [hda.2.1] at this
    have h2 : relDist H X a (γ₁ (s + 2 * M)) = 2 * M := by
      dsimp only [a]; have := h₁.2.2 s (s + 2 * M) (by omega) (by omega); omega
    have htri := relDist_triangle_s hsurj a (γda t) (γ₁ (s + 2 * M))
    have hcomm1 := relDist_comm_s hsurj a (γda t)
    have hcomm2 := relDist_comm_s hsurj (γda t) (γ₁ (s + 2 * M))
    omega
  have hfar_cd : ∀ t ≤ relDist H X c d, R ≤ relDist H X (γ₁ (s + 2 * M)) (γ₂ (s + (relDist H X d c - t))) := by
    intro t ht
    have hlow := two_geod_dist_lower hsurj h₁ h₂ (by omega : s + 2 * M ≤ relDist H X x y)
      (by omega : s + 2 * M ≤ relDist H X x z) (by omega : s + (relDist H X d c - t) ≤ relDist H X x z)
    omega
  have hq := stokes_quad_bound hsurj hStokes hab hbc hcd hda (i := 2 * M) (R := R)
    (by omega) (by rw [hd_ab]; omega) hfar_bc hfar_cd hfar_da
  have hperim : relDist H X a b + relDist H X b c + relDist H X c d + relDist H X d a ≤ 10 * M := by
    omega
  have hR2 : R ^ 2 ≤ K * (10 * M) := hq.trans (Nat.mul_le_mul_left K hperim)
  have hR_lb : M ≤ 200 * R + 199 := by omega
  by_contra hgt
  push Not at hgt
  nlinarith

lemma bigon_dip_bound {X : Fin m → G} {K : ℕ}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (hStokes : ∀ (f h : G → ℤ),
      (∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1) →
      (∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1) →
      ∀ l : List ((Fin m ⊕ H) × Bool), evalWord X l = 1 →
        |stokesWord X f h 1 l| ≤ (K * l.length : ℕ))
    {x y z : G} {γ₁ γ₂ : ℕ → G}
    (h₁ : IsGeod (relDist H X) x y γ₁) (h₂ : IsGeod (relDist H X) x z γ₂)
    {M s₁ tstar s₂ : ℕ} (hM : 2000 ≤ M)
    (hs1 : s₁ ≤ tstar) (hs2 : tstar ≤ s₂)
    (hL1 : s₂ ≤ relDist H X x y) (hL2 : s₂ ≤ relDist H X x z)
    (hmax : ∀ t, s₁ ≤ t → t ≤ s₂ → relDist H X (γ₁ t) (γ₂ t) ≤ M)
    (hend1 : relDist H X (γ₁ s₁) (γ₂ s₁) ≤ M / 10)
    (hend2 : relDist H X (γ₁ s₂) (γ₂ s₂) ≤ M / 10)
    (hpeak : relDist H X (γ₁ tstar) (γ₂ tstar) = M) :
    M ≤ 500000 * K + 2000 := by
  let φ : ℕ → ℕ := fun t => relDist H X (γ₁ t) (γ₂ t)
  -- Find last `a₁ ≤ tstar` with `φ a₁ ≤ M / 10` and first `a₂ ≥ tstar` with `φ a₂ ≤ M / 10`
  let SL : Finset ℕ := (Finset.range (tstar + 1)).filter fun t => s₁ ≤ t ∧ φ t ≤ M / 10
  have hSLne : SL.Nonempty := ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, hend1⟩⟩
  let a₁ := SL.max' hSLne
  have ha1_mem := Finset.mem_filter.mp (Finset.max'_mem SL hSLne)
  have ha1_ge : s₁ ≤ a₁ := ha1_mem.2.1
  have ha1_le : a₁ ≤ tstar := by have := Finset.mem_range.mp ha1_mem.1; omega
  have ha1_φ : φ a₁ ≤ M / 10 := ha1_mem.2.2
  have ha1_after : ∀ t, a₁ < t → t ≤ tstar → M / 10 < φ t := by
    intro t ht1 ht2
    by_contra hle; push Not at hle
    have hmem : t ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hle⟩
    have := Finset.le_max' SL t hmem; omega
  let SR : Finset ℕ := (Finset.range (s₂ + 1)).filter fun t => tstar ≤ t ∧ φ t ≤ M / 10
  have hSRne : SR.Nonempty := ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs2, hend2⟩⟩
  let a₂ := SR.min' hSRne
  have ha2_mem := Finset.mem_filter.mp (Finset.min'_mem SR hSRne)
  have ha2_ge : tstar ≤ a₂ := ha2_mem.2.1
  have ha2_le : a₂ ≤ s₂ := by have := Finset.mem_range.mp ha2_mem.1; omega
  have ha2_φ : φ a₂ ≤ M / 10 := ha2_mem.2.2
  have ha2_before : ∀ t, tstar ≤ t → t < a₂ → M / 10 < φ t := by
    intro t ht1 ht2
    by_contra hle; push Not at hle
    have hmem : t ∈ SR := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht1, hle⟩
    have := Finset.min'_le SR t hmem; omega
  by_cases hL : a₁ + 4 * M ≤ tstar
  · exact long_run_bound hsurj hStokes h₁ h₂ hM (by omega) (by omega)
      (hmax a₁ ha1_ge (by omega)) (hmax (a₁ + 4 * M) (by omega) (by omega))
      (by have := ha1_after (a₁ + 2 * M) (by omega) (by omega); dsimp only [φ] at this; omega)
  by_cases hR : tstar + 4 * M ≤ a₂
  · exact long_run_bound hsurj hStokes h₁ h₂ hM (by omega) (by omega)
      (hmax tstar hs1 hs2) (hmax (tstar + 4 * M) (by omega) (by omega))
      (by have := ha2_before (tstar + 2 * M) (by omega) (by omega); dsimp only [φ] at this; omega)
  -- Short quadrilateral `[a₁, a₂]` of length `< 8 * M`
  let a := γ₁ a₁
  let b := γ₁ a₂
  let c := γ₂ a₂
  let d := γ₂ a₁
  have hab : IsGeod (relDist H X) a b (fun t => γ₁ (a₁ + t)) := isGeod_sub_s h₁ (by omega) (by omega)
  have hcd_fwd : IsGeod (relDist H X) d c (fun t => γ₂ (a₁ + t)) := isGeod_sub_s h₂ (by omega) (by omega)
  have hcd := isGeod_rev_s hsurj hcd_fwd
  obtain ⟨γbc, hbc⟩ := exists_geod_s hsurj b c
  obtain ⟨γda, hda⟩ := exists_geod_s hsurj d a
  have hd_ab : relDist H X a b = a₂ - a₁ := by
    dsimp only [a, b]; exact h₁.2.2 a₁ a₂ (by omega) (by omega)
  have hd_cd : relDist H X c d = a₂ - a₁ := by
    dsimp only [c, d]; rw [relDist_comm_s hsurj]
    exact h₂.2.2 a₁ a₂ (by omega) (by omega)
  have hd_dc : relDist H X d c = a₂ - a₁ := by rw [relDist_comm_s hsurj]; exact hd_cd
  have hd_bc : relDist H X b c ≤ M / 10 := ha2_φ
  have hd_da : relDist H X d a ≤ M / 10 := by dsimp only [d, a]; rw [relDist_comm_s hsurj]; exact ha1_φ
  have hdist_l : M ≤ 2 * (tstar - a₁) + φ a₁ := by
    have ht1 := relDist_triangle_s hsurj (γ₁ tstar) (γ₁ a₁) (γ₂ a₁)
    have ht2 := relDist_triangle_s hsurj (γ₁ tstar) (γ₂ a₁) (γ₂ tstar)
    have h1' : relDist H X (γ₁ tstar) (γ₁ a₁) = tstar - a₁ := by
      rw [relDist_comm_s hsurj]; exact h₁.2.2 a₁ tstar ha1_le (by omega)
    have h2' : relDist H X (γ₂ a₁) (γ₂ tstar) = tstar - a₁ := h₂.2.2 a₁ tstar ha1_le (by omega)
    dsimp only [φ] at *
    omega
  have hdist_r : M ≤ 2 * (a₂ - tstar) + φ a₂ := by
    have ht1 := relDist_triangle_s hsurj (γ₁ tstar) (γ₁ a₂) (γ₂ a₂)
    have ht2 := relDist_triangle_s hsurj (γ₁ tstar) (γ₂ a₂) (γ₂ tstar)
    have h1' : relDist H X (γ₁ tstar) (γ₁ a₂) = a₂ - tstar := h₁.2.2 tstar a₂ ha2_ge (by omega)
    have h2' : relDist H X (γ₂ a₂) (γ₂ tstar) = a₂ - tstar := by
      rw [relDist_comm_s hsurj]; exact h₂.2.2 tstar a₂ ha2_ge (by omega)
    dsimp only [φ] at *
    omega
  set R := M / 4
  have hfar_bc : ∀ t ≤ relDist H X b c, R ≤ relDist H X (γ₁ (a₁ + (tstar - a₁))) (γbc t) := by
    intro t ht
    rw [Nat.add_sub_of_le ha1_le]
    have h1' : relDist H X b (γbc t) = t := by
      have := hbc.2.2 0 t (Nat.zero_le _) ht; rwa [hbc.1, Nat.sub_zero] at this
    have h2' : relDist H X (γ₁ tstar) b = a₂ - tstar := h₁.2.2 tstar a₂ ha2_ge (by omega)
    have htri := relDist_triangle_s hsurj (γ₁ tstar) (γbc t) b
    have hcomm := relDist_comm_s hsurj (γbc t) b
    omega
  have hfar_da : ∀ t ≤ relDist H X d a, R ≤ relDist H X (γ₁ (a₁ + (tstar - a₁))) (γda t) := by
    intro t ht
    rw [Nat.add_sub_of_le ha1_le]
    have h1' : relDist H X (γda t) a = relDist H X d a - t := by
      have := hda.2.2 t (relDist H X d a) ht le_rfl; rwa [hda.2.1] at this
    have h2' : relDist H X a (γ₁ tstar) = tstar - a₁ := h₁.2.2 a₁ tstar ha1_le (by omega)
    have htri := relDist_triangle_s hsurj a (γda t) (γ₁ tstar)
    have hcomm1 := relDist_comm_s hsurj a (γda t)
    have hcomm2 := relDist_comm_s hsurj (γda t) (γ₁ tstar)
    omega
  have hfar_cd : ∀ t ≤ relDist H X c d,
      R ≤ relDist H X (γ₁ (a₁ + (tstar - a₁))) (γ₂ (a₁ + (relDist H X d c - t))) := by
    intro t ht
    rw [Nat.add_sub_of_le ha1_le]
    have hlow := two_geod_dist_lower hsurj h₁ h₂ (by omega : tstar ≤ relDist H X x y)
      (by omega : tstar ≤ relDist H X x z) (by omega : a₁ + (relDist H X d c - t) ≤ relDist H X x z)
    omega
  have hq := stokes_quad_bound hsurj hStokes hab hbc hcd hda (i := tstar - a₁) (R := R)
    (by omega) (by rw [hd_ab]; omega) hfar_bc hfar_cd hfar_da
  have hperim : relDist H X a b + relDist H X b c + relDist H X c d + relDist H X d a ≤ 18 * M := by
    omega
  have hR2 : R ^ 2 ≤ K * (18 * M) := hq.trans (Nat.mul_le_mul_left K hperim)
  have hR_lb : M ≤ 4 * R + 3 := by omega
  by_contra hgt
  push Not at hgt
  nlinarith

lemma hexagon_tripod_far {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    {x y z : G} {γxy γyz γzx : ℕ → G}
    (hxy : IsGeod (relDist H X) x y γxy) (hyz : IsGeod (relDist H X) y z γyz)
    (hzx : IsGeod (relDist H X) z x γzx)
    {M : ℕ}
    (hbig1 : M / 20 ≤ relDist H X (γxy ((relDist H X x y + relDist H X z x - relDist H X y z) / 2))
      (γzx (relDist H X z x - (relDist H X x y + relDist H X z x - relDist H X y z) / 2)) + 3)
    (hbig2 : M / 20 ≤ relDist H X (γyz (relDist H X y z - (relDist H X y z + relDist H X z x - relDist H X x y) / 2))
      (γzx ((relDist H X y z + relDist H X z x - relDist H X x y) / 2)) + 3) :
    let γ := (relDist H X y z + relDist H X z x - relDist H X x y) / 2
    (∀ s ≤ relDist H X x y, M / 40 ≤ relDist H X (γzx γ) (γxy s) + 3) ∧
    (∀ s ≤ relDist H X y z, M / 40 ≤ relDist H X (γzx γ) (γyz s) + 3) := by
  have ht1 := relDist_triangle_s hsurj x y z
  have ht2 := relDist_triangle_s hsurj y z x
  have ht3 := relDist_triangle_s hsurj z x y
  have hc1 := relDist_comm_s hsurj x y
  have hc2 := relDist_comm_s hsurj y z
  have hc3 := relDist_comm_s hsurj z x
  set α := (relDist H X x y + relDist H X z x - relDist H X y z) / 2
  set γ := (relDist H X y z + relDist H X z x - relDist H X x y) / 2
  have hxz := isGeod_rev_s hsurj hzx
  have hzy := isGeod_rev_s hsurj hyz
  constructor
  · intro s hs
    have hlow := two_geod_dist_lower hsurj hxz hxy (by omega : α ≤ relDist H X x z)
      (by omega : α ≤ relDist H X x y) hs
    have hP_near : relDist H X (γzx γ) (γzx (relDist H X z x - α)) ≤ 1 := by
      have := hzx.2.2 γ (relDist H X z x - α) (by omega) (by omega); omega
    have htri := relDist_triangle_s hsurj (γzx (relDist H X z x - α)) (γzx γ) (γxy s)
    have hcomm1 := relDist_comm_s hsurj (γzx (relDist H X z x - α)) (γzx γ)
    have hcomm2 := relDist_comm_s hsurj (γxy α) (γzx (relDist H X z x - α))
    change relDist H X (γzx (relDist H X z x - α)) (γxy α) ≤
      2 * relDist H X (γzx (relDist H X z x - α)) (γxy s) at hlow
    omega
  · intro s hs
    have hlow := two_geod_dist_lower hsurj hzx hzy (by omega : γ ≤ relDist H X z x)
      (by omega : γ ≤ relDist H X z y) (by omega : relDist H X y z - s ≤ relDist H X z y)
    change relDist H X (γzx γ) (γyz (relDist H X y z - γ)) ≤
      2 * relDist H X (γzx γ) (γyz (relDist H X y z - (relDist H X y z - s))) at hlow
    have heq : relDist H X y z - (relDist H X y z - s) = s := Nat.sub_sub_self hs
    rw [heq] at hlow
    have hcomm := relDist_comm_s hsurj (γyz (relDist H X y z - γ)) (γzx γ)
    omega

lemma hexagon_geod_far {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    {P u v : G} {g : ℕ → G} (hg : IsGeod (relDist H X) u v g) {M : ℕ}
    (hM : 2000 ≤ M) (huv : relDist H X u v ≤ M / 100)
    (hPu : M / 40 ≤ relDist H X P u + 3) :
    ∀ t ≤ relDist H X u v, M / 100 ≤ relDist H X P (g t) := by
  intro t ht
  have h1 : relDist H X u (g t) = t := by
    have := hg.2.2 0 t (Nat.zero_le _) ht; rwa [hg.1, Nat.sub_zero] at this
  have htri := relDist_triangle_s hsurj P (g t) u
  have hcomm := relDist_comm_s hsurj (g t) u
  omega

lemma hex_arith {M K d12 d23 d34 d45 d56 d61 : ℕ}
    (hM : 2000 ≤ M) (hhex : (M / 100) ^ 2 ≤ K * (d12 + d23 + d34 + d45 + d56 + d61))
    (hperim : d12 + d23 + d34 + d45 + d56 + d61 ≤ 26 * M) :
    M ≤ 500000 * K + 2000 := by
  have hR2 : (M / 100) ^ 2 ≤ K * (26 * M) := hhex.trans (Nat.mul_le_mul_left K hperim)
  have hR_lb : M ≤ 100 * (M / 100) + 99 := by omega
  by_contra hgt
  push Not at hgt
  nlinarith

lemma hexagon_bound {X : Fin m → G} {K : ℕ}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (hStokes : ∀ (f h : G → ℤ),
      (∀ x y : G, relDist H X x y ≤ 1 → |f y - f x| ≤ 1) →
      (∀ x y : G, relDist H X x y ≤ 1 → |h y - h x| ≤ 1) →
      ∀ l : List ((Fin m ⊕ H) × Bool), evalWord X l = 1 →
        |stokesWord X f h 1 l| ≤ (K * l.length : ℕ))
    {x y z : G} {γxy γyz γzx : ℕ → G}
    (hxy : IsGeod (relDist H X) x y γxy) (hyz : IsGeod (relDist H X) y z γyz)
    (hzx : IsGeod (relDist H X) z x γzx)
    {M tx ty tz α β γ : ℕ} (hM : 2000 ≤ M)
    (hα : α = (relDist H X x y + relDist H X z x - relDist H X y z) / 2)
    (hβ : β = (relDist H X x y + relDist H X y z - relDist H X z x) / 2)
    (hγ : γ = (relDist H X y z + relDist H X z x - relDist H X x y) / 2)
    (htx_le : tx ≤ α) (hty_le : ty ≤ β) (htz_le : tz ≤ γ)
    (hcx : α - tx ≤ 4 * M) (hcy : β - ty ≤ 4 * M) (hcz : γ - tz ≤ 4 * M)
    (hφx : relDist H X (γxy tx) (γzx (relDist H X z x - tx)) ≤ M / 100)
    (hφy : relDist H X (γxy (relDist H X x y - ty)) (γyz ty) ≤ M / 100)
    (hφz : relDist H X (γyz (relDist H X y z - tz)) (γzx tz) ≤ M / 100)
    (hbig1 : M / 20 ≤ relDist H X (γxy α) (γzx (relDist H X z x - α)) + 3)
    (hbig2 : M / 20 ≤ relDist H X (γyz (relDist H X y z - γ)) (γzx γ) + 3) :
    M ≤ 500000 * K + 2000 := by
  have htrip := hexagon_tripod_far hsurj hxy hyz hzx (hα ▸ hbig1) (hγ ▸ hbig2)
  have hP_xy : ∀ s ≤ relDist H X x y, M / 40 ≤ relDist H X (γzx γ) (γxy s) + 3 := by
    rw [hγ]; exact htrip.1
  have hP_yz : ∀ s ≤ relDist H X y z, M / 40 ≤ relDist H X (γzx γ) (γyz s) + 3 := by
    rw [hγ]; exact htrip.2
  have ht1 := relDist_triangle_s hsurj x y z
  have ht2 := relDist_triangle_s hsurj y z x
  have ht3 := relDist_triangle_s hsurj z x y
  have hc1 := relDist_comm_s hsurj x y
  have hc2 := relDist_comm_s hsurj y z
  have hc3 := relDist_comm_s hsurj z x
  have h12 : IsGeod (relDist H X) (γzx tz) (γzx (relDist H X z x - tx)) (fun t => γzx (tz + t)) :=
    isGeod_sub_s hzx (by omega) (by omega)
  obtain ⟨g23, h23⟩ := exists_geod_s hsurj (γzx (relDist H X z x - tx)) (γxy tx)
  have h34 : IsGeod (relDist H X) (γxy tx) (γxy (relDist H X x y - ty)) (fun t => γxy (tx + t)) :=
    isGeod_sub_s hxy (by omega) (by omega)
  obtain ⟨g45, h45⟩ := exists_geod_s hsurj (γxy (relDist H X x y - ty)) (γyz ty)
  have h56 : IsGeod (relDist H X) (γyz ty) (γyz (relDist H X y z - tz)) (fun t => γyz (ty + t)) :=
    isGeod_sub_s hyz (by omega) (by omega)
  obtain ⟨g61, h61⟩ := exists_geod_s hsurj (γyz (relDist H X y z - tz)) (γzx tz)
  have hd_12 : relDist H X (γzx tz) (γzx (relDist H X z x - tx)) = relDist H X z x - tx - tz := by
    have := hzx.2.2 tz (relDist H X z x - tx) (by omega) (by omega); omega
  have hd_34 : relDist H X (γxy tx) (γxy (relDist H X x y - ty)) = relDist H X x y - ty - tx := by
    have := hxy.2.2 tx (relDist H X x y - ty) (by omega) (by omega); omega
  have hd_56 : relDist H X (γyz ty) (γyz (relDist H X y z - tz)) = relDist H X y z - tz - ty := by
    have := hyz.2.2 ty (relDist H X y z - tz) (by omega) (by omega); omega
  have hd_23 : relDist H X (γzx (relDist H X z x - tx)) (γxy tx) ≤ M / 100 := by
    rw [relDist_comm_s hsurj]; exact hφx
  have hP_eq : γzx (tz + (γ - tz)) = γzx γ := by rw [Nat.add_sub_of_le htz_le]
  have hP_v1 : M / 100 ≤ γ - tz := by
    have hv6 := hP_yz (relDist H X y z - tz) (by omega)
    have htri := relDist_triangle_s hsurj (γzx γ) (γzx tz) (γyz (relDist H X y z - tz))
    have hc61 := relDist_comm_s hsurj (γzx tz) (γyz (relDist H X y z - tz))
    have hd1 : relDist H X (γzx γ) (γzx tz) = γ - tz := by
      rw [relDist_comm_s hsurj]; exact hzx.2.2 tz γ htz_le (by omega)
    omega
  have hP_v2 : γ - tz + M / 100 ≤ relDist H X (γzx tz) (γzx (relDist H X z x - tx)) := by
    have hv3 := hP_xy tx (by omega)
    have htri := relDist_triangle_s hsurj (γzx γ) (γzx (relDist H X z x - tx)) (γxy tx)
    have hd2 : relDist H X (γzx γ) (γzx (relDist H X z x - tx)) = relDist H X z x - tx - γ :=
      hzx.2.2 γ (relDist H X z x - tx) (by omega) (by omega)
    omega
  have hfar23 : ∀ t ≤ relDist H X (γzx (relDist H X z x - tx)) (γxy tx),
      M / 100 ≤ relDist H X (γzx (tz + (γ - tz))) (g23 t) := by
    intro t ht; rw [hP_eq]
    have hg := hexagon_geod_far hsurj (isGeod_rev_s hsurj h23) hM hφx (hP_xy tx (by omega))
      (relDist H X (γzx (relDist H X z x - tx)) (γxy tx) - t) (by rw [relDist_comm_s hsurj]; omega)
    simpa [Nat.sub_sub_self ht] using hg
  have hfar34 : ∀ t ≤ relDist H X (γxy tx) (γxy (relDist H X x y - ty)),
      M / 100 ≤ relDist H X (γzx (tz + (γ - tz))) (γxy (tx + t)) := by
    intro t ht; rw [hP_eq]; have := hP_xy (tx + t) (by omega); omega
  have hfar45 : ∀ t ≤ relDist H X (γxy (relDist H X x y - ty)) (γyz ty),
      M / 100 ≤ relDist H X (γzx (tz + (γ - tz))) (g45 t) := by
    intro t ht; rw [hP_eq]
    exact hexagon_geod_far hsurj h45 hM hφy (hP_xy (relDist H X x y - ty) (by omega)) t ht
  have hfar56 : ∀ t ≤ relDist H X (γyz ty) (γyz (relDist H X y z - tz)),
      M / 100 ≤ relDist H X (γzx (tz + (γ - tz))) (γyz (ty + t)) := by
    intro t ht; rw [hP_eq]; have := hP_yz (ty + t) (by omega); omega
  have hfar61 : ∀ t ≤ relDist H X (γyz (relDist H X y z - tz)) (γzx tz),
      M / 100 ≤ relDist H X (γzx (tz + (γ - tz))) (g61 t) := by
    intro t ht; rw [hP_eq]
    exact hexagon_geod_far hsurj h61 hM hφz (hP_yz (relDist H X y z - tz) (by omega)) t ht
  have hhex := stokes_hex_bound hsurj hStokes h12 h23 h34 h45 h56 h61
    (i := γ - tz) (R := M / 100) hP_v1 hP_v2 hfar23 hfar34 hfar45 hfar56 hfar61
  have hperim : relDist H X (γzx tz) (γzx (relDist H X z x - tx)) +
      relDist H X (γzx (relDist H X z x - tx)) (γxy tx) +
      relDist H X (γxy tx) (γxy (relDist H X x y - ty)) +
      relDist H X (γxy (relDist H X x y - ty)) (γyz ty) +
      relDist H X (γyz ty) (γyz (relDist H X y z - tz)) +
      relDist H X (γyz (relDist H X y z - tz)) (γzx tz) ≤ 26 * M := by
    omega
  exact hex_arith hM hhex hperim

theorem subH3_thinTriangles
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hRH : RHData G H m X R C) :
    ∃ δ : ℕ, ThinTriangles (relDist H X) δ := by
  have hsurj := hRH.1
  obtain ⟨K, hK1, hStokes⟩ := stokesWord_linear_bound X R C hRH
  refine ⟨500000 * K + 2000, ?_⟩
  intro x y z γxy γyz γzx hxy hyz hzx
  set dxy := relDist H X x y
  set dyz := relDist H X y z
  set dzx := relDist H X z x
  have ht1 := relDist_triangle_s hsurj x y z
  have ht2 := relDist_triangle_s hsurj y z x
  have ht3 := relDist_triangle_s hsurj z x y
  have hc1 := relDist_comm_s hsurj x y
  have hc2 := relDist_comm_s hsurj y z
  have hc3 := relDist_comm_s hsurj z x
  set α := (dxy + dzx - dyz) / 2
  set β := (dxy + dyz - dzx) / 2
  set γ := (dyz + dzx - dxy) / 2
  have hα_le : α ≤ dxy ∧ α ≤ dzx := by omega
  have hβ_le : β ≤ dxy ∧ β ≤ dyz := by omega
  have hγ_le : γ ≤ dyz ∧ γ ≤ dzx := by omega
  have hαβ : α + β ≤ dxy ∧ dxy ≤ α + β + 1 := by omega
  have hβγ : β + γ ≤ dyz ∧ dyz ≤ β + γ + 1 := by omega
  have hγα : γ + α ≤ dzx ∧ dzx ≤ γ + α + 1 := by omega
  let φx : ℕ → ℕ := fun t => relDist H X (γxy t) (γzx (dzx - t))
  let φy : ℕ → ℕ := fun t => relDist H X (γxy (dxy - t)) (γyz t)
  let φz : ℕ → ℕ := fun t => relDist H X (γyz (dyz - t)) (γzx t)
  let Mx := (Finset.range (α + 1)).sup φx
  let My := (Finset.range (β + 1)).sup φy
  let Mz := (Finset.range (γ + 1)).sup φz
  let M := max Mx (max My Mz)
  have hMx_le : ∀ t ≤ α, φx t ≤ M := fun t ht =>
    (Finset.le_sup (f := φx) (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
  have hMy_le : ∀ t ≤ β, φy t ≤ M := fun t ht =>
    (Finset.le_sup (f := φy) (Finset.mem_range.mpr (by omega))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hMz_le : ∀ t ≤ γ, φz t ≤ M := fun t ht =>
    (Finset.le_sup (f := φz) (Finset.mem_range.mpr (by omega))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hM_bound : M ≤ 500000 * K + 2000 := by
    by_cases hsmall : M < 2000
    · omega
    push Not at hsmall
    have hyx := isGeod_rev_s hsurj hxy
    have hxz := isGeod_rev_s hsurj hzx
    have hzy := isGeod_rev_s hsurj hyz
    -- First handle the case `max (φx α) (max (φy β) (φz γ)) ≤ M / 10` (bigon dip)
    by_cases hdip : max (φx α) (max (φy β) (φz γ)) ≤ M / 10
    · have hxα : φx α ≤ M / 10 := (le_max_left _ _).trans hdip
      have hyβ : φy β ≤ M / 10 := ((le_max_left _ _).trans (le_max_right _ _)).trans hdip
      have hzγ : φz γ ≤ M / 10 := ((le_max_right _ _).trans (le_max_right _ _)).trans hdip
      have hM_cases : M = Mx ∨ M = My ∨ M = Mz := by
        rcases le_total Mx (max My Mz) with h1 | h1
        · rw [show M = max My Mz from max_eq_right h1]
          rcases le_total My Mz with h2 | h2
          · exact Or.inr (Or.inr (max_eq_right h2))
          · exact Or.inr (Or.inl (max_eq_left h2))
        · exact Or.inl (max_eq_left h1)
      rcases hM_cases with hMx_eq | hMy_eq | hMz_eq
      · obtain ⟨tstar, htstar_mem, htstar_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (α + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ φx
        have htstar_le : tstar ≤ α := by have := Finset.mem_range.mp htstar_mem; omega
        exact bigon_dip_bound hsurj hStokes hxy hxz hsmall (Nat.zero_le _) htstar_le
          (by omega) (by rw [← hc3]; omega) (fun t _ ht => hMx_le t ht)
          (by simp [hxy.1, hzx.2.1, relDist_self_s]) hxα (htstar_eq.symm.trans hMx_eq.symm)
      · obtain ⟨tstar, htstar_mem, htstar_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (β + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ φy
        have htstar_le : tstar ≤ β := by have := Finset.mem_range.mp htstar_mem; omega
        exact bigon_dip_bound hsurj hStokes hyx hyz hsmall (Nat.zero_le _) htstar_le
          (by rw [← hc1]; omega) (by omega) (fun t _ ht => hMy_le t ht)
          (by simp [hxy.2.1, hyz.1, relDist_self_s]) hyβ (htstar_eq.symm.trans hMy_eq.symm)
      · obtain ⟨tstar, htstar_mem, htstar_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (γ + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ φz
        have htstar_le : tstar ≤ γ := by have := Finset.mem_range.mp htstar_mem; omega
        exact bigon_dip_bound hsurj hStokes hzy hzx hsmall (Nat.zero_le _) htstar_le
          (by rw [← hc2]; omega) (by omega) (fun t _ ht => hMz_le t ht)
          (by simp [hyz.2.1, hzx.1, relDist_self_s]) hzγ (htstar_eq.symm.trans hMz_eq.symm)
    -- Now `max (φx α) (max (φy β) (φz γ)) > M / 10`. Cut the 3 corners at `M / 100`.
    push Not at hdip
    let Sx := (Finset.range (α + 1)).filter fun t => φx t ≤ M / 100
    have hSx_ne : Sx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      by dsimp only [φx]; rw [Nat.sub_zero, hxy.1, hzx.2.1, relDist_self_s]; exact Nat.zero_le _⟩⟩
    let tx := Sx.max' hSx_ne
    have htx_m := Finset.mem_filter.mp (Finset.max'_mem Sx hSx_ne)
    have htx_le : tx ≤ α := by have := Finset.mem_range.mp htx_m.1; omega
    have htx_φ : φx tx ≤ M / 100 := htx_m.2
    have htx_gt : ∀ t, tx < t → t ≤ α → M / 100 < φx t := by
      intro t ht1 ht2; by_contra hle; push Not at hle
      have := Finset.le_max' Sx t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩); omega
    let Sy := (Finset.range (β + 1)).filter fun t => φy t ≤ M / 100
    have hSy_ne : Sy.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      by dsimp only [φy]; rw [Nat.sub_zero, hxy.2.1, hyz.1, relDist_self_s]; exact Nat.zero_le _⟩⟩
    let ty := Sy.max' hSy_ne
    have hty_m := Finset.mem_filter.mp (Finset.max'_mem Sy hSy_ne)
    have hty_le : ty ≤ β := by have := Finset.mem_range.mp hty_m.1; omega
    have hty_φ : φy ty ≤ M / 100 := hty_m.2
    have hty_gt : ∀ t, ty < t → t ≤ β → M / 100 < φy t := by
      intro t ht1 ht2; by_contra hle; push Not at hle
      have := Finset.le_max' Sy t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩); omega
    let Sz := (Finset.range (γ + 1)).filter fun t => φz t ≤ M / 100
    have hSz_ne : Sz.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      by dsimp only [φz]; rw [Nat.sub_zero, hyz.2.1, hzx.1, relDist_self_s]; exact Nat.zero_le _⟩⟩
    let tz := Sz.max' hSz_ne
    have htz_m := Finset.mem_filter.mp (Finset.max'_mem Sz hSz_ne)
    have htz_le : tz ≤ γ := by have := Finset.mem_range.mp htz_m.1; omega
    have htz_φ : φz tz ≤ M / 100 := htz_m.2
    have htz_gt : ∀ t, tz < t → t ≤ γ → M / 100 < φz t := by
      intro t ht1 ht2; by_contra hle; push Not at hle
      have := Finset.le_max' Sz t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩); omega
    by_cases hlongx : 4 * M < α - tx
    · exact long_run_bound hsurj hStokes hxy hxz hsmall (by omega) (by rw [← hc3]; omega)
        (hMx_le tx htx_le) (hMx_le (tx + 4 * M) (by omega))
        (Nat.le_of_lt (htx_gt (tx + 2 * M) (by omega) (by omega)))
    by_cases hlongy : 4 * M < β - ty
    · exact long_run_bound hsurj hStokes hyx hyz hsmall (by rw [← hc1]; omega) (by omega)
        (hMy_le ty hty_le) (hMy_le (ty + 4 * M) (by omega))
        (Nat.le_of_lt (hty_gt (ty + 2 * M) (by omega) (by omega)))
    by_cases hlongz : 4 * M < γ - tz
    · exact long_run_bound hsurj hStokes hzy hzx hsmall (by rw [← hc2]; omega) (by omega)
        (hMz_le tz htz_le) (hMz_le (tz + 4 * M) (by omega))
        (Nat.le_of_lt (htz_gt (tz + 2 * M) (by omega) (by omega)))
    -- All 3 corners have length `≤ 4 * M`. Check the 3 triangle inequalities at the tripod!
    have htri_x : φx α ≤ φy β + φz γ + 3 := by
      have d1 : relDist H X (γxy α) (γxy (dxy - β)) ≤ 1 := by
        have := hxy.2.2 α (dxy - β) (by omega) (by omega); omega
      have d2 : relDist H X (γyz β) (γyz (dyz - γ)) ≤ 1 := by
        have := hyz.2.2 β (dyz - γ) (by omega) (by omega); omega
      have d3 : relDist H X (γzx γ) (γzx (dzx - α)) ≤ 1 := by
        have := hzx.2.2 γ (dzx - α) (by omega) (by omega); omega
      have t1 := relDist_triangle_s hsurj (γxy α) (γxy (dxy - β)) (γyz β)
      have t2 := relDist_triangle_s hsurj (γxy α) (γyz β) (γyz (dyz - γ))
      have t3 := relDist_triangle_s hsurj (γxy α) (γyz (dyz - γ)) (γzx γ)
      have t4 := relDist_triangle_s hsurj (γxy α) (γzx γ) (γzx (dzx - α))
      dsimp only [φx, φy, φz] at *; omega
    have htri_y : φy β ≤ φz γ + φx α + 3 := by
      have d1 : relDist H X (γxy α) (γxy (dxy - β)) ≤ 1 := by
        have := hxy.2.2 α (dxy - β) (by omega) (by omega); omega
      have d2 : relDist H X (γyz β) (γyz (dyz - γ)) ≤ 1 := by
        have := hyz.2.2 β (dyz - γ) (by omega) (by omega); omega
      have d3 : relDist H X (γzx γ) (γzx (dzx - α)) ≤ 1 := by
        have := hzx.2.2 γ (dzx - α) (by omega) (by omega); omega
      have t1 := relDist_triangle_s hsurj (γxy (dxy - β)) (γxy α) (γzx (dzx - α))
      have t2 := relDist_triangle_s hsurj (γxy (dxy - β)) (γzx (dzx - α)) (γzx γ)
      have t3 := relDist_triangle_s hsurj (γxy (dxy - β)) (γzx γ) (γyz (dyz - γ))
      have t4 := relDist_triangle_s hsurj (γxy (dxy - β)) (γyz (dyz - γ)) (γyz β)
      have c1 := relDist_comm_s hsurj (γxy (dxy - β)) (γxy α)
      have c2 := relDist_comm_s hsurj (γzx (dzx - α)) (γzx γ)
      have c3 := relDist_comm_s hsurj (γzx γ) (γyz (dyz - γ))
      have c4 := relDist_comm_s hsurj (γyz (dyz - γ)) (γyz β)
      dsimp only [φx, φy, φz] at *; omega
    have htri_z : φz γ ≤ φx α + φy β + 3 := by
      have d1 : relDist H X (γxy α) (γxy (dxy - β)) ≤ 1 := by
        have := hxy.2.2 α (dxy - β) (by omega) (by omega); omega
      have d2 : relDist H X (γyz β) (γyz (dyz - γ)) ≤ 1 := by
        have := hyz.2.2 β (dyz - γ) (by omega) (by omega); omega
      have d3 : relDist H X (γzx γ) (γzx (dzx - α)) ≤ 1 := by
        have := hzx.2.2 γ (dzx - α) (by omega) (by omega); omega
      have t1 := relDist_triangle_s hsurj (γyz (dyz - γ)) (γyz β) (γxy (dxy - β))
      have t2 := relDist_triangle_s hsurj (γyz (dyz - γ)) (γxy (dxy - β)) (γxy α)
      have t3 := relDist_triangle_s hsurj (γyz (dyz - γ)) (γxy α) (γzx (dzx - α))
      have t4 := relDist_triangle_s hsurj (γyz (dyz - γ)) (γzx (dzx - α)) (γzx γ)
      have c1 := relDist_comm_s hsurj (γyz (dyz - γ)) (γyz β)
      have c2 := relDist_comm_s hsurj (γyz β) (γxy (dxy - β))
      have c3 := relDist_comm_s hsurj (γxy (dxy - β)) (γxy α)
      have c4 := relDist_comm_s hsurj (γzx (dzx - α)) (γzx γ)
      dsimp only [φx, φy, φz] at *; omega
    -- At least two of `(φx α, φy β, φz γ)` are `≥ M / 20 - 3`! Apply `hexagon_bound` to the matching cyclic permutation.
    have hcx : α - tx ≤ 4 * M := Nat.not_lt.mp hlongx
    have hcy : β - ty ≤ 4 * M := Nat.not_lt.mp hlongy
    have hcz : γ - tz ≤ 4 * M := Nat.not_lt.mp hlongz
    have hα_comm : (dzx + dxy - dyz) / 2 = α := by rw [Nat.add_comm]
    have hβ_comm : (dyz + dxy - dzx) / 2 = β := by rw [Nat.add_comm]
    have hγ_comm : (dzx + dyz - dxy) / 2 = γ := by rw [Nat.add_comm]
    by_cases h1 : M / 20 ≤ φx α + 3 ∧ M / 20 ≤ φz γ + 3
    · exact hexagon_bound hsurj hStokes hxy hyz hzx hsmall rfl rfl rfl htx_le hty_le htz_le
        hcx hcy hcz htx_φ hty_φ htz_φ h1.1 h1.2
    by_cases h2 : M / 20 ≤ φy β + 3 ∧ M / 20 ≤ φx α + 3
    · exact hexagon_bound hsurj hStokes hyz hzx hxy hsmall hβ_comm.symm rfl hα_comm.symm
        hty_le htz_le htx_le hcy hcz hcx
        (by dsimp only [φy] at hty_φ; rw [relDist_comm_s hsurj]; exact hty_φ)
        htz_φ
        (by dsimp only [φx] at htx_φ; rw [relDist_comm_s hsurj]; exact htx_φ)
        (by dsimp only [φy] at h2; rw [relDist_comm_s hsurj]; exact h2.1)
        (by dsimp only [φx] at h2; rw [relDist_comm_s hsurj]; exact h2.2)
    · have h3 : M / 20 ≤ φz γ + 3 ∧ M / 20 ≤ φy β + 3 := by
        clear hxy hyz hzx hyx hxz hzy hMx_le hMy_le hMz_le htx_m hty_m htz_m htx_gt hty_gt htz_gt
          htx_φ hty_φ htz_φ hlongx hlongy hlongz hcx hcy hcz hα_le hβ_le hγ_le hαβ hβγ hγα
          ht1 ht2 ht3 hc1 hc2 hc3
        omega
      exact hexagon_bound hsurj hStokes hzx hxy hyz hsmall hγ_comm.symm hα_comm.symm rfl
        htz_le htx_le hty_le hcz hcx hcy
        (by dsimp only [φz] at htz_φ; rw [relDist_comm_s hsurj]; exact htz_φ)
        (by dsimp only [φx] at htx_φ; rw [relDist_comm_s hsurj]; exact htx_φ)
        hty_φ
        (by dsimp only [φz] at h3; rw [relDist_comm_s hsurj]; exact h3.1)
        h3.2
  intro i hi
  by_cases hiα : i ≤ α
  · right
    refine ⟨dzx - i, by omega, ?_⟩
    exact (hMx_le i hiα).trans hM_bound
  · left
    refine ⟨dxy - i, by omega, ?_⟩
    have hsub : dxy - (dxy - i) = i := by omega
    have h := hMy_le (dxy - i) (by omega)
    dsimp only [φy] at h
    rw [hsub] at h
    exact h.trans hM_bound

end ThinTrianglesProof

end Stokes

/-! Finite Ω-balls and 1-Lipschitz truncated distance -/

section OmegaBalls
variable {H : Type} [Group H] [DecidableEq H]

def stepΩ (Ω : Finset H) (S : Finset H) : Finset H :=
  S ∪ (Ω.biUnion fun ω => S.image (· * ω) ∪ S.image (· * ω⁻¹))

def ballΩ (Ω : Finset H) : ℕ → H → Finset H
  | 0, a => {a}
  | k + 1, a => stepΩ Ω (ballΩ Ω k a)

lemma mem_ballΩ_zero (Ω : Finset H) (a b : H) : b ∈ ballΩ Ω 0 a ↔ b = a := by
  simp [ballΩ]

lemma self_mem_ballΩ (Ω : Finset H) (a : H) : ∀ k, a ∈ ballΩ Ω k a
  | 0 => by simp [ballΩ]
  | k + 1 => Finset.mem_union_left _ (self_mem_ballΩ Ω a k)

lemma ballΩ_mono (Ω : Finset H) (a : H) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ballΩ Ω k₁ a ⊆ ballΩ Ω k₂ a := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma mul_mem_ballΩ_succ (Ω : Finset H) (a x ω : H) (k : ℕ) (hx : x ∈ ballΩ Ω k a) (hω : ω ∈ Ω) :
    x * ω ∈ ballΩ Ω (k + 1) a ∧ x * ω⁻¹ ∈ ballΩ Ω (k + 1) a := by
  constructor
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨ω, hω, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨ω, hω, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩)

lemma card_stepΩ_le (Ω S : Finset H) : (stepΩ Ω S).card ≤ (2 * Ω.card + 1) * S.card := by
  unfold stepΩ
  have h1 := Finset.card_union_le S (Ω.biUnion fun ω => S.image (· * ω) ∪ S.image (· * ω⁻¹))
  have h2 : (Ω.biUnion fun ω => S.image (· * ω) ∪ S.image (· * ω⁻¹)).card ≤
      ∑ ω ∈ Ω, (S.image (· * ω) ∪ S.image (· * ω⁻¹)).card := Finset.card_biUnion_le
  have h3 : ∀ ω ∈ Ω, (S.image (· * ω) ∪ S.image (· * ω⁻¹)).card ≤ 2 * S.card := by
    intro ω _
    have ha := Finset.card_union_le (S.image (· * ω)) (S.image (· * ω⁻¹))
    have hb := Finset.card_image_le (s := S) (f := (· * ω))
    have hc := Finset.card_image_le (s := S) (f := (· * ω⁻¹))
    omega
  have h4 : ∑ ω ∈ Ω, (S.image (· * ω) ∪ S.image (· * ω⁻¹)).card ≤ Ω.card * (2 * S.card) := by
    calc ∑ ω ∈ Ω, (S.image (· * ω) ∪ S.image (· * ω⁻¹)).card
        ≤ ∑ _ω ∈ Ω, (2 * S.card) := Finset.sum_le_sum h3
      _ = Ω.card * (2 * S.card) := by simp
  nlinarith

lemma card_ballΩ_le (Ω : Finset H) (a : H) : ∀ k, (ballΩ Ω k a).card ≤ (2 * Ω.card + 1) ^ k
  | 0 => by simp [ballΩ]
  | k + 1 => by
    calc (ballΩ Ω (k + 1) a).card
        ≤ (2 * Ω.card + 1) * (ballΩ Ω k a).card := card_stepΩ_le Ω _
      _ ≤ (2 * Ω.card + 1) * (2 * Ω.card + 1) ^ k := Nat.mul_le_mul_left _ (card_ballΩ_le Ω a k)
      _ = (2 * Ω.card + 1) ^ (k + 1) := by rw [pow_succ']

lemma ballΩ_mul_left (Ω : Finset H) (c a : H) :
    ∀ k, ballΩ Ω k (c * a) = (ballΩ Ω k a).image (c * ·)
  | 0 => by simp [ballΩ]
  | k + 1 => by
    ext x
    simp only [ballΩ, stepΩ, ballΩ_mul_left Ω c a k, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨ω, hω, ⟨z, ⟨y, hy, rfl⟩, rfl⟩ | ⟨z, ⟨y, hy, rfl⟩, rfl⟩⟩)
      · exact ⟨y, Or.inl hy, rfl⟩
      · exact ⟨y * ω, Or.inr ⟨ω, hω, Or.inl ⟨y, hy, rfl⟩⟩, by group⟩
      · exact ⟨y * ω⁻¹, Or.inr ⟨ω, hω, Or.inr ⟨y, hy, rfl⟩⟩, by group⟩
    · rintro ⟨y, hy | ⟨ω, hω, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩⟩, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨ω, hω, Or.inl ⟨c * z, ⟨z, hz, rfl⟩, by group⟩⟩
      · exact Or.inr ⟨ω, hω, Or.inr ⟨c * z, ⟨z, hz, rfl⟩, by group⟩⟩

lemma ballΩ_add (Ω : Finset H) (a b c : H) {k₁ k₂ : ℕ}
    (h1 : b ∈ ballΩ Ω k₁ a) (h2 : c ∈ ballΩ Ω k₂ b) :
    c ∈ ballΩ Ω (k₁ + k₂) a := by
  induction k₂ generalizing c with
  | zero =>
    rw [mem_ballΩ_zero] at h2; subst h2; simpa using h1
  | succ k₂ ih =>
    simp only [ballΩ, stepΩ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at h2
    rcases h2 with h | ⟨ω, hω, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩⟩
    · exact ballΩ_mono Ω a (Nat.le_succ _) (ih c h)
    · exact (mul_mem_ballΩ_succ Ω a z ω (k₁ + k₂) (ih z hz) hω).1
    · exact (mul_mem_ballΩ_succ Ω a z ω (k₁ + k₂) (ih z hz) hω).2

lemma mem_ballΩ_symm (Ω : Finset H) (a b : H) :
    ∀ k, b ∈ ballΩ Ω k a → a ∈ ballΩ Ω k b := by
  intro k
  induction k generalizing b with
  | zero => simp [ballΩ]; rintro rfl; rfl
  | succ k ih =>
    intro hb
    simp only [ballΩ, stepΩ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hb
    rcases hb with h | ⟨ω, hω, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩⟩
    · exact ballΩ_mono Ω b (Nat.le_succ _) (ih b h)
    · have hz1 : z ∈ ballΩ Ω 1 (z * ω) := by
        simpa [mul_inv_cancel_right] using
          (mul_mem_ballΩ_succ Ω (z * ω) (z * ω) ω 0 (self_mem_ballΩ Ω _ 0) hω).2
      simpa [Nat.add_comm] using ballΩ_add Ω (z * ω) z a hz1 (ih z hz)
    · have hz1 : z ∈ ballΩ Ω 1 (z * ω⁻¹) := by
        simpa [inv_mul_cancel_right] using
          (mul_mem_ballΩ_succ Ω (z * ω⁻¹) (z * ω⁻¹) ω 0 (self_mem_ballΩ Ω _ 0) hω).1
      simpa [Nat.add_comm] using ballΩ_add Ω (z * ω⁻¹) z a hz1 (ih z hz)

noncomputable def fTrunc (Ω : Finset H) (a : H) (B : ℕ) (x : H) : ℤ :=
  if h : ∃ k ≤ B, x ∈ ballΩ Ω k a then (Nat.find h : ℤ) else (B + 1 : ℤ)

lemma fTrunc_self (Ω : Finset H) (a : H) (B : ℕ) : fTrunc Ω a B a = 0 := by
  have hex : ∃ k ≤ B, a ∈ ballΩ Ω k a := ⟨0, Nat.zero_le _, self_mem_ballΩ Ω a 0⟩
  simp only [fTrunc, dif_pos hex]
  have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex ⟨Nat.zero_le _, self_mem_ballΩ Ω a 0⟩)
  simp [h0]

lemma fTrunc_of_not_mem (Ω : Finset H) (a : H) (B : ℕ) {x : H} (hx : x ∉ ballΩ Ω B a) :
    fTrunc Ω a B x = (B + 1 : ℤ) := by
  have hnot : ¬ ∃ k ≤ B, x ∈ ballΩ Ω k a := by
    rintro ⟨k, hk, hmem⟩
    exact hx (ballΩ_mono Ω a hk hmem)
  simp [fTrunc, dif_neg hnot]

lemma fTrunc_le_of_mem (Ω : Finset H) (a : H) (B : ℕ) {x : H} (hx : x ∈ ballΩ Ω B a) :
    fTrunc Ω a B x ≤ (B : ℤ) := by
  have hex : ∃ k ≤ B, x ∈ ballΩ Ω k a := ⟨B, le_rfl, hx⟩
  simp only [fTrunc, dif_pos hex]
  exact_mod_cast (Nat.find_spec hex).1

lemma fTrunc_step_le (Ω : Finset H) (a : H) (B : ℕ) (x : H) {ω : H} (hω : ω ∈ Ω) :
    fTrunc Ω a B (x * ω) ≤ fTrunc Ω a B x + 1 ∧
    fTrunc Ω a B (x * ω⁻¹) ≤ fTrunc Ω a B x + 1 := by
  have hgen : ∀ y : H, (∀ k, x ∈ ballΩ Ω k a → y ∈ ballΩ Ω (k + 1) a) →
      fTrunc Ω a B y ≤ fTrunc Ω a B x + 1 := by
    intro y hy
    by_cases hx : ∃ k ≤ B, x ∈ ballΩ Ω k a
    · simp only [fTrunc, dif_pos hx]
      set k := Nat.find hx
      have hk : k ≤ B ∧ x ∈ ballΩ Ω k a := Nat.find_spec hx
      by_cases hkB : k + 1 ≤ B
      · have hy' : ∃ m ≤ B, y ∈ ballΩ Ω m a := ⟨k + 1, hkB, hy k hk.2⟩
        simp only [dif_pos hy']
        have hle : Nat.find hy' ≤ k + 1 := Nat.find_min' hy' ⟨hkB, hy k hk.2⟩
        omega
      · have hk_eq : k = B := by omega
        by_cases hy' : ∃ m ≤ B, y ∈ ballΩ Ω m a
        · simp only [dif_pos hy']
          have hle := (Nat.find_spec hy').1
          omega
        · simp only [dif_neg hy']
          omega
    · simp only [fTrunc, dif_neg hx]
      by_cases hy' : ∃ m ≤ B, y ∈ ballΩ Ω m a
      · simp only [dif_pos hy']
        have hle := (Nat.find_spec hy').1
        omega
      · simp only [dif_neg hy']
        omega
  exact ⟨hgen _ (fun k hk => (mul_mem_ballΩ_succ Ω a x ω k hk hω).1),
         hgen _ (fun k hk => (mul_mem_ballΩ_succ Ω a x ω k hk hω).2)⟩

lemma fTrunc_lipschitz (Ω : Finset H) (a : H) (B : ℕ) (x : H) {ω : H} (hω : ω ∈ Ω) :
    |fTrunc Ω a B (x * ω) - fTrunc Ω a B x| ≤ 1 ∧
    |fTrunc Ω a B (x * ω⁻¹) - fTrunc Ω a B x| ≤ 1 := by
  have h1 := fTrunc_step_le Ω a B x hω
  have h2 := fTrunc_step_le Ω a B (x * ω) hω
  have h3 := fTrunc_step_le Ω a B (x * ω⁻¹) hω
  rw [mul_inv_cancel_right] at h2
  rw [inv_mul_cancel_right] at h3
  constructor <;> rw [abs_le] <;> omega

end OmegaBalls

/-! Algebraic 1-Cocycle `Semidir` and `Ψ` -/

structure Semidir (G : Type) where
  coc : G → ℤ
  val : G

lemma Semidir.eq_of {G : Type} {a b : Semidir G}
    (h1 : ∀ x, a.coc x = b.coc x) (h2 : a.val = b.val) : a = b := by
  cases a; cases b; congr; exact funext h1

instance {G : Type} [Group G] : One (Semidir G) where
  one := ⟨fun _ => 0, 1⟩

instance {G : Type} [Group G] : Mul (Semidir G) where
  mul a b := ⟨fun x => a.coc x + b.coc (x * a.val), a.val * b.val⟩

instance {G : Type} [Group G] : Inv (Semidir G) where
  inv a := ⟨fun x => - a.coc (x * a.val⁻¹), a.val⁻¹⟩

instance {G : Type} [Group G] : Group (Semidir G) where
  mul_assoc a b c := by
    apply Semidir.eq_of
    · intro x
      change (a.coc x + b.coc (x * a.val)) + c.coc (x * (a.val * b.val)) =
        a.coc x + (b.coc (x * a.val) + c.coc (x * a.val * b.val))
      rw [mul_assoc, add_assoc]
    · exact mul_assoc _ _ _
  one_mul a := by
    apply Semidir.eq_of
    · intro x; change 0 + a.coc (x * 1) = a.coc x; simp
    · exact one_mul _
  mul_one a := by
    apply Semidir.eq_of
    · intro x; change a.coc x + 0 = a.coc x; simp
    · exact mul_one _
  inv_mul_cancel a := by
    apply Semidir.eq_of
    · intro x; change -a.coc (x * a.val⁻¹) + a.coc (x * a.val⁻¹) = 0; simp
    · exact inv_mul_cancel _

section Cocycle
open scoped Classical
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ}

noncomputable def psiH (rep₀ : G) (f : H → ℤ) : H →* Semidir G where
  toFun h :=
    ⟨fun x =>
      if hx : rep₀⁻¹ * x ∈ H then
        f (⟨rep₀⁻¹ * x, hx⟩ * h) - f ⟨rep₀⁻¹ * x, hx⟩
      else 0,
     (h : G)⟩
  map_one' := by
    congr 1
    · funext x
      split_ifs with hx
      · simp
      · rfl
  map_mul' h₁ h₂ := by
    congr 1
    · funext x
      have heq : rep₀⁻¹ * (x * (h₁ : G)) = (rep₀⁻¹ * x) * (h₁ : G) := by group
      by_cases hx : rep₀⁻¹ * x ∈ H
      · have hx1 : rep₀⁻¹ * (x * (h₁ : G)) ∈ H := by
          rw [heq]; exact Subgroup.mul_mem H hx h₁.2
        simp only [dif_pos hx, dif_pos hx1]
        have hsub : (⟨rep₀⁻¹ * (x * (h₁ : G)), hx1⟩ : H) = ⟨rep₀⁻¹ * x, hx⟩ * h₁ := by
          ext; exact heq
        rw [hsub, mul_assoc]
        ring
      · have hx1 : rep₀⁻¹ * (x * (h₁ : G)) ∉ H := by
          intro hmem
          apply hx
          have : rep₀⁻¹ * x = (rep₀⁻¹ * (x * (h₁ : G))) * (h₁ : G)⁻¹ := by group
          rw [this]
          exact Subgroup.mul_mem H hmem (Subgroup.inv_mem H h₁.2)
        simp [dif_neg hx, dif_neg hx1]

noncomputable def psiW (X : Fin m → G) (rep₀ : G) (f : H → ℤ) :
    Monoid.Coprod (FreeGroup (Fin m)) H →* Semidir G :=
  Monoid.Coprod.lift
    (FreeGroup.lift fun i => ⟨fun _ => 0, X i⟩)
    (psiH rep₀ f)

lemma psiW_val (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (w : Monoid.Coprod (FreeGroup (Fin m)) H) :
    (psiW X rep₀ f w).val = Monoid.Coprod.lift (FreeGroup.lift X) H.subtype w := by
  let valHom : Semidir G →* G :=
    { toFun := Semidir.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change (valHom.comp (psiW X rep₀ f)) w = _
  congr 1
  apply Monoid.Coprod.hom_ext
  · apply FreeGroup.ext_hom
    intro i; simp [valHom, psiW]
  · ext h; simp [valHom, psiW, psiH]

lemma psiW_conj_coc (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (u r : Monoid.Coprod (FreeGroup (Fin m)) H)
    (hr : Monoid.Coprod.lift (FreeGroup.lift X) H.subtype r = 1) (x : G) :
    (psiW X rep₀ f (u * r * u⁻¹)).coc x =
      (psiW X rep₀ f r).coc (x * Monoid.Coprod.lift (FreeGroup.lift X) H.subtype u) := by
  rw [map_mul, map_mul, map_inv]
  have hrval : (psiW X rep₀ f r).val = 1 := by rw [psiW_val, hr]
  have huval : (psiW X rep₀ f u).val = Monoid.Coprod.lift (FreeGroup.lift X) H.subtype u :=
    psiW_val X rep₀ f u
  change (psiW X rep₀ f u).coc x + (psiW X rep₀ f r).coc (x * (psiW X rep₀ f u).val) +
    (-(psiW X rep₀ f u).coc (x * ((psiW X rep₀ f u).val * (psiW X rep₀ f r).val) *
      (psiW X rep₀ f u).val⁻¹)) = _
  rw [hrval, mul_one, mul_assoc, mul_inv_cancel, mul_one, huval]
  ring

lemma psiW_list_conj_coc (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (L : List (Monoid.Coprod (FreeGroup (Fin m)) H × Monoid.Coprod (FreeGroup (Fin m)) H))
    (hL : ∀ q ∈ L, Monoid.Coprod.lift (FreeGroup.lift X) H.subtype q.2 = 1) :
    (psiW X rep₀ f (L.map fun (u, r) => u * r * u⁻¹).prod).coc 1 =
      (L.map fun (u, r) =>
        (psiW X rep₀ f r).coc (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype u)).sum := by
  induction L with
  | nil => simp; rfl
  | cons q tl ih =>
    rcases q with ⟨u, r⟩
    have hr : Monoid.Coprod.lift (FreeGroup.lift X) H.subtype r = 1 :=
      hL (u, r) (List.mem_cons_self ..)
    have htl : ∀ q' ∈ tl, Monoid.Coprod.lift (FreeGroup.lift X) H.subtype q'.2 = 1 :=
      fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [map_mul]
    have hval1 : (psiW X rep₀ f (u * r * u⁻¹)).val = 1 := by
      rw [psiW_val, map_mul, map_mul, map_inv, hr, mul_one, mul_inv_cancel]
    change (psiW X rep₀ f (u * r * u⁻¹)).coc 1 +
      (psiW X rep₀ f (tl.map fun (u, r) => u * r * u⁻¹).prod).coc
        (1 * (psiW X rep₀ f (u * r * u⁻¹)).val) = _
    rw [hval1, mul_one, ih htl, psiW_conj_coc X rep₀ f u r hr 1, one_mul]

noncomputable def letterCoc (rep₀ : G) (f : H → ℤ) (g : G) (a : (Fin m ⊕ H) × Bool) : ℤ :=
  match a with
  | (Sum.inl _, _) => 0
  | (Sum.inr h, b) =>
    if hg : rep₀⁻¹ * g ∈ H then
      f (⟨rep₀⁻¹ * g, hg⟩ * cond b h h⁻¹) - f ⟨rep₀⁻¹ * g, hg⟩
    else 0

noncomputable def wordCoc (X : Fin m → G) (rep₀ : G) (f : H → ℤ) :
    G → List ((Fin m ⊕ H) × Bool) → ℤ
  | _, [] => 0
  | g, a :: tl => letterCoc rep₀ f g a + wordCoc X rep₀ f (g * evalLetter X a) tl

lemma psiW_evalW_coc (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (l : List ((Fin m ⊕ H) × Bool)) (g : G) :
    (psiW X rep₀ f (evalW l)).coc g = wordCoc X rep₀ f g l := by
  induction l generalizing g with
  | nil => simp [evalW, wordCoc]; rfl
  | cons a tl ih =>
    simp only [evalW, List.map_cons, List.prod_cons, map_mul, wordCoc]
    change (psiW X rep₀ f _).coc g +
      (psiW X rep₀ f (evalW tl)).coc (g * (psiW X rep₀ f _).val) = _
    have hval : (psiW X rep₀ f
        (cond a.2 (a.1.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr)
          (a.1.elim (fun i => Monoid.Coprod.inl (FreeGroup.of i)) Monoid.Coprod.inr)⁻¹)).val =
        evalLetter X a := by
      rw [psiW_val]
      rcases a with ⟨i | h, b⟩
      · cases b <;> simp [evalLetter]
      · cases b <;> simp [evalLetter]
    rw [hval, ih]
    congr 1
    rcases a with ⟨i | h, b⟩
    · cases b
      · simp only [Sum.elim_inl, cond_false, map_inv, letterCoc]
        change -(psiW X rep₀ f (Monoid.Coprod.inl (FreeGroup.of i))).coc _ = 0
        simp [psiW]
      · simp only [Sum.elim_inl, cond_true, letterCoc]
        simp [psiW]
    · cases b
      · simp only [Sum.elim_inr, cond_false, letterCoc]
        rw [← map_inv (Monoid.Coprod.inr (M := FreeGroup (Fin m)) (N := H)) h]
        simp only [psiW, Monoid.Coprod.lift_apply_inr, psiH]
        rfl
      · simp only [Sum.elim_inr, cond_true, letterCoc, psiW, Monoid.Coprod.lift_apply_inr, psiH]
        rfl

lemma wordCoc_append (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (g : G) (l₁ l₂ : List ((Fin m ⊕ H) × Bool)) :
    wordCoc X rep₀ f g (l₁ ++ l₂) =
      wordCoc X rep₀ f g l₁ + wordCoc X rep₀ f (g * evalWord X l₁) l₂ := by
  induction l₁ generalizing g with
  | nil => simp [wordCoc, evalWord]
  | cons a tl ih =>
    simp only [List.cons_append, wordCoc, evalWord, List.map_cons, List.prod_cons]
    have hmul : g * (evalLetter X a * (tl.map (evalLetter X)).prod) =
        g * evalLetter X a * evalWord X tl := by
      simp [evalWord, mul_assoc]
    rw [ih (g * evalLetter X a), hmul, add_assoc]

lemma abs_wordCoc_le [DecidableEq H] (X : Fin m → G) (rep₀ : G) (Ω : Finset H)
    (f : H → ℤ) (hLip : ∀ x : H, ∀ ω ∈ Ω, |f (x * ω) - f x| ≤ 1 ∧ |f (x * ω⁻¹) - f x| ≤ 1)
    (g : G) (l : List ((Fin m ⊕ H) × Bool))
    (hlΩ : ∀ a ∈ l, ∀ h : H, ∀ b : Bool, a = (Sum.inr h, b) → h ∈ Ω) :
    |wordCoc X rep₀ f g l| ≤ l.length := by
  induction l generalizing g with
  | nil => simp [wordCoc]
  | cons a tl ih =>
    simp only [wordCoc, List.length_cons, Nat.cast_add, Nat.cast_one]
    have htl := ih (g * evalLetter X a) (fun x hx => hlΩ x (List.mem_cons_of_mem _ hx))
    have ha : |letterCoc rep₀ f g a| ≤ 1 := by
      rcases a with ⟨i | h, b⟩
      · simp [letterCoc]
      · have hh : h ∈ Ω := hlΩ _ (List.mem_cons_self ..) h b rfl
        simp only [letterCoc]
        split_ifs with hg
        · cases b
          · simpa using (hLip ⟨rep₀⁻¹ * g, hg⟩ h hh).2
          · simpa using (hLip ⟨rep₀⁻¹ * g, hg⟩ h hh).1
        · simp
    calc |letterCoc rep₀ f g a + wordCoc X rep₀ f (g * evalLetter X a) tl|
        ≤ |letterCoc rep₀ f g a| + |wordCoc X rep₀ f (g * evalLetter X a) tl| := abs_add_le _ _
      _ ≤ 1 + (tl.length : ℤ) := by linarith
      _ = (tl.length : ℤ) + 1 := by ring

lemma wordCoc_invList (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (g : G) (l : List ((Fin m ⊕ H) × Bool)) :
    wordCoc X rep₀ f g ((l.map fun (s, b) => (s, !b)).reverse) =
      - wordCoc X rep₀ f (g * (evalWord X l)⁻¹) l := by
  have heq : evalW ((l.map fun (s, b) => (s, !b)).reverse) = (evalW l)⁻¹ := by
    induction l with
    | nil => simp [evalW]
    | cons a tl ih =>
      simp only [List.map_cons, List.reverse_cons]
      have happ : ∀ u v : List ((Fin m ⊕ H) × Bool), evalW (u ++ v) = evalW u * evalW v :=
        fun u v => by simp [evalW, List.prod_append]
      rw [happ, ih]
      simp only [evalW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        mul_inv_rev]
      congr 1
      rcases a with ⟨s, b⟩
      cases b <;> simp
  rw [← psiW_evalW_coc, heq, map_inv]
  have hval : (psiW X rep₀ f (evalW l)).val = evalWord X l := by
    rw [psiW_val]
    simp only [evalW, evalWord, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨i | h, b⟩ _ <;> cases b <;> simp [evalLetter]
  change -(psiW X rep₀ f (evalW l)).coc (g * (psiW X rep₀ f (evalW l)).val⁻¹) = _
  rw [hval, psiW_evalW_coc]

lemma exists_evalW_coc (w : Monoid.Coprod (FreeGroup (Fin m)) H) :
    ∃ l : List ((Fin m ⊕ H) × Bool), evalW l = w := by
  induction w using Monoid.Coprod.induction_on with
  | inl f =>
    induction f using FreeGroup.induction_on with
    | C1 => exact ⟨[], by simp [evalW]⟩
    | of i => exact ⟨[(Sum.inl i, true)], by simp [evalW]⟩
    | inv_of i => exact ⟨[(Sum.inl i, false)], by simp [evalW]⟩
    | mul f₁ f₂ h₁ h₂ =>
      obtain ⟨l₁, hl₁⟩ := h₁
      obtain ⟨l₂, hl₂⟩ := h₂
      refine ⟨l₁ ++ l₂, ?_⟩
      simp only [evalW, List.map_append, List.prod_append]
      exact (congrArg₂ (· * ·) hl₁ hl₂).trans (map_mul _ _ _).symm
  | inr h => exact ⟨[(Sum.inr h, true)], by simp [evalW]⟩
  | mul w₁ w₂ h₁ h₂ =>
    obtain ⟨l₁, hl₁⟩ := h₁
    obtain ⟨l₂, hl₂⟩ := h₂
    refine ⟨l₁ ++ l₂, ?_⟩
    simp only [evalW, List.map_append, List.prod_append]
    exact congrArg₂ (· * ·) hl₁ hl₂

lemma extract_omega_MR [DecidableEq H]
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hRH : RHData G H m X R C) :
    ∃ (Ω : Finset H) (M_R : ℕ),
      ∀ (rep₀ : G) (f : H → ℤ),
        (∀ x : H, ∀ ω ∈ Ω, |f (x * ω) - f x| ≤ 1 ∧ |f (x * ω⁻¹) - f x| ≤ 1) →
        ∀ (l : List ((Fin m ⊕ H) × Bool)),
          evalWord X l = 1 →
          |wordCoc X rep₀ f 1 l| ≤ (M_R * C * l.length : ℕ) := by
  classical
  have hRfin : R.Finite := hRH.2.1
  let Rfs : Finset (Monoid.Coprod (FreeGroup (Fin m)) H) := hRfin.toFinset
  let repL (r : Monoid.Coprod (FreeGroup (Fin m)) H) : List ((Fin m ⊕ H) × Bool) :=
    Classical.choose (exists_evalW_coc r)
  have hrepL (r : Monoid.Coprod (FreeGroup (Fin m)) H) : evalW (repL r) = r :=
    Classical.choose_spec (exists_evalW_coc r)
  let hLetters (l : List ((Fin m ⊕ H) × Bool)) : Finset H :=
    (l.filterMap fun (s, _) => match s with | Sum.inr h => some h | Sum.inl _ => none).toFinset
  let Ω : Finset H := Rfs.biUnion fun r => hLetters (repL r)
  let M_R : ℕ := Rfs.sup fun r => (repL r).length
  refine ⟨Ω, M_R, ?_⟩
  intro rep₀ f hLip l hl1
  have hp1 : Monoid.Coprod.lift (FreeGroup.lift X) H.subtype (evalW l) = 1 := by
    have hp : Monoid.Coprod.lift (FreeGroup.lift X) H.subtype (evalW l) = evalWord X l := by
      simp only [evalW, evalWord, map_list_prod, List.map_map]
      congr 1; apply List.map_congr_left
      rintro ⟨i | h, b⟩ _ <;> cases b <;> simp [evalLetter]
    rw [hp, hl1]
  obtain ⟨L, hLlen, hLR, hLw⟩ := hRH.2.2.2 l hp1
  have hLq1 : ∀ q ∈ L, Monoid.Coprod.lift (FreeGroup.lift X) H.subtype q.2 = 1 := by
    intro q hq
    rcases hLR q hq with h1 | h2
    · exact hRH.2.2.1 q.2 h1
    · have h := hRH.2.2.1 q.2⁻¹ h2
      rw [map_inv] at h
      exact inv_eq_one.mp h
  have hcoc_eq : wordCoc X rep₀ f 1 l =
      (L.map fun (u, r) =>
        (psiW X rep₀ f r).coc (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype u)).sum := by
    rw [← psiW_evalW_coc, hLw, psiW_list_conj_coc X rep₀ f L hLq1]
  have hterm : ∀ q ∈ L,
      |(psiW X rep₀ f q.2).coc (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype q.1)| ≤ M_R := by
    intro q hq
    have hbound_r : ∀ r ∈ R, ∀ g : G, |(psiW X rep₀ f r).coc g| ≤ M_R := by
      intro r hr g
      have hrfs : r ∈ Rfs := hRfin.mem_toFinset.mpr hr
      rw [← hrepL r, psiW_evalW_coc]
      have hΩsub : ∀ a ∈ repL r, ∀ h : H, ∀ b : Bool, a = (Sum.inr h, b) → h ∈ Ω := by
        intro a ha h b hab
        apply Finset.mem_biUnion.mpr
        refine ⟨r, hrfs, ?_⟩
        simp only [hLetters, List.mem_toFinset, List.mem_filterMap]
        exact ⟨a, ha, by simp [hab]⟩
      have habs := abs_wordCoc_le X rep₀ Ω f hLip g (repL r) hΩsub
      have hle : (repL r).length ≤ M_R := Finset.le_sup (f := fun r => (repL r).length) hrfs
      omega
    rcases hLR q hq with h1 | h2
    · exact hbound_r q.2 h1 _
    · have hinv : q.2 = (q.2⁻¹)⁻¹ := (inv_inv q.2).symm
      rw [hinv, map_inv]
      change |-(psiW X rep₀ f q.2⁻¹).coc _| ≤ M_R
      rw [abs_neg]
      exact hbound_r q.2⁻¹ h2 _
  rw [hcoc_eq]
  have hsum_le : ∀ (ls : List (Monoid.Coprod (FreeGroup (Fin m)) H × Monoid.Coprod (FreeGroup (Fin m)) H)),
      (∀ q ∈ ls, |(psiW X rep₀ f q.2).coc (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype q.1)| ≤ M_R) →
      |(ls.map fun (u, r) =>
        (psiW X rep₀ f r).coc (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype u)).sum| ≤
      ((ls.length * M_R : ℕ) : ℤ) := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons q tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hls q (List.mem_cons_self ..)
      have h2 := ih (fun q' hq' => hls q' (List.mem_cons_of_mem _ hq'))
      have h3 := abs_add_le
        ((psiW X rep₀ f q.2).coc (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype q.1))
        ((tl.map fun (u, r) =>
          (psiW X rep₀ f r).coc (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype u)).sum)
      push_cast at h2 ⊢
      nlinarith
  have h1 := hsum_le L hterm
  have h2 : L.length * M_R ≤ M_R * C * l.length := by
    calc L.length * M_R ≤ (C * l.length) * M_R := Nat.mul_le_mul_right M_R hLlen
      _ = M_R * C * l.length := by ring
  exact h1.trans (by exact_mod_cast h2)

/-! Helper lemmas for `wordCoc` on paths, Malnormality, and `SubH1` -/

lemma wordCoc_eq_zero_of_no_coset (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (g : G) (l : List ((Fin m ⊕ H) × Bool))
    (hno : ∀ i < l.length, rep₀⁻¹ * (g * evalWord X (l.take i)) ∉ H) :
    wordCoc X rep₀ f g l = 0 := by
  induction l generalizing g with
  | nil => simp [wordCoc]
  | cons a tl ih =>
    simp only [wordCoc]
    have h0 : rep₀⁻¹ * g ∉ H := by
      have := hno 0 (Nat.zero_lt_succ _)
      simpa [evalWord] using this
    have ha0 : letterCoc rep₀ f g a = 0 := by
      rcases a with ⟨i | h, b⟩
      · rfl
      · simp [letterCoc, dif_neg h0]
    have htl : wordCoc X rep₀ f (g * evalLetter X a) tl = 0 := by
      apply ih
      intro i hi
      have h := hno (i + 1) (Nat.succ_lt_succ hi)
      have heq : g * evalWord X ((a :: tl).take (i + 1)) =
          g * evalLetter X a * evalWord X (tl.take i) := by
        simp [evalWord, mul_assoc]
      rwa [heq] at h
    rw [ha0, htl, add_zero]

lemma exists_coset_of_wordCoc_ne_zero (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (g : G) (l : List ((Fin m ⊕ H) × Bool))
    (hne : wordCoc X rep₀ f g l ≠ 0) :
    ∃ i < l.length, rep₀⁻¹ * (g * evalWord X (l.take i)) ∈ H := by
  by_contra hall
  push Not at hall
  exact hne (wordCoc_eq_zero_of_no_coset X rep₀ f g l hall)

lemma exists_endpoint_in_ball_of_wordCoc_ne_zero [DecidableEq H]
    (X : Fin m → G) (rep₀ : G) (Ω : Finset H) (a₀ : H) (B : ℕ)
    (g : G) (l : List ((Fin m ⊕ H) × Bool))
    (hne : wordCoc X rep₀ (fTrunc Ω a₀ B) g l ≠ 0) :
    ∃ i ≤ l.length, ∃ (hmem : rep₀⁻¹ * (g * evalWord X (l.take i)) ∈ H),
      (⟨rep₀⁻¹ * (g * evalWord X (l.take i)), hmem⟩ : H) ∈ ballΩ Ω B a₀ := by
  induction l generalizing g with
  | nil => simp [wordCoc] at hne
  | cons a tl ih =>
    simp only [wordCoc] at hne
    by_cases ha : letterCoc rep₀ (fTrunc Ω a₀ B) g a ≠ 0
    · rcases a with ⟨i | h, b⟩
      · simp [letterCoc] at ha
      · simp only [letterCoc] at ha
        split_ifs at ha with hg
        · by_cases h1 : (⟨rep₀⁻¹ * g, hg⟩ : H) ∈ ballΩ Ω B a₀
          · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
            · simpa [evalWord] using hg
            · simpa [evalWord] using h1
          · by_cases h2 : (⟨rep₀⁻¹ * g, hg⟩ : H) * cond b h h⁻¹ ∈ ballΩ Ω B a₀
            · have hg1 : rep₀⁻¹ * (g * evalWord X ((Sum.inr h, b) :: tl |>.take 1)) ∈ H := by
                have heq : rep₀⁻¹ * (g * evalLetter X (Sum.inr h, b)) =
                    ((⟨rep₀⁻¹ * g, hg⟩ * cond b h h⁻¹ : H) : G) := by
                  cases b <;> simp [evalLetter, mul_assoc]
                simp only [List.take_succ_cons, List.take_zero, evalWord, List.map_cons,
                  List.map_nil, List.prod_cons, List.prod_nil, mul_one, heq]
                exact Subtype.prop _
              refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), hg1, ?_⟩
              have heq_sub : (⟨rep₀⁻¹ * (g * evalWord X (((Sum.inr h, b) :: tl).take 1)), hg1⟩ : H) =
                  ⟨rep₀⁻¹ * g, hg⟩ * cond b h h⁻¹ := by
                ext
                cases b <;> simp [evalWord, evalLetter, mul_assoc]
              rwa [heq_sub]
            · exfalso
              rw [fTrunc_of_not_mem Ω a₀ B h1, fTrunc_of_not_mem Ω a₀ B h2, sub_self] at ha
              exact ha rfl
        · exact False.elim (ha rfl)
    · push Not at ha
      rw [ha, zero_add] at hne
      obtain ⟨i, hi, hmem, hball⟩ := ih (g * evalLetter X a) hne
      have heq : g * evalWord X ((a :: tl).take (i + 1)) =
          g * evalLetter X a * evalWord X (tl.take i) := by
        simp [evalWord, mul_assoc]
      refine ⟨i + 1, Nat.succ_le_succ hi, heq ▸ hmem, ?_⟩
      have hsub : (⟨rep₀⁻¹ * (g * evalWord X ((a :: tl).take (i + 1))), heq ▸ hmem⟩ : H) =
          ⟨rep₀⁻¹ * (g * evalLetter X a * evalWord X (tl.take i)), hmem⟩ :=
        Subtype.ext (congrArg (rep₀⁻¹ * ·) heq)
      rwa [hsub]

lemma malnormal_H
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hTF : TF G) (hRH : RHData G H m X R C)
    (x : G) (h₁ : H) (hh1 : (h₁ : G) ≠ 1) (hconj : x * (h₁ : G) * x⁻¹ ∈ H) :
    x ∈ H := by
  classical
  obtain ⟨Ω, M_R, hCoc⟩ := extract_omega_MR X R C hRH
  by_contra hxH
  have hsurj := hRH.1
  have hexW : ∀ g : G, ∃ l : List ((Fin m ⊕ H) × Bool), evalWord X l = g := by
    intro g
    obtain ⟨w, rfl⟩ := hsurj g
    obtain ⟨l, rfl⟩ := exists_evalW_coc w
    refine ⟨l, ?_⟩
    simp only [evalW, evalWord, map_list_prod, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨i | h, b⟩ _ <;> cases b <;> simp [evalLetter]
  -- Pick `x'` in `H * x * H` with minimal word length `L`
  let DSet : Set ℕ := {n | ∃ (hL hR : H) (l : List ((Fin m ⊕ H) × Bool)),
    l.length = n ∧ evalWord X l = (hL : G) * x * (hR : G)}
  have hDne : DSet.Nonempty := by
    obtain ⟨l, hl⟩ := hexW x
    exact ⟨l.length, 1, 1, l, rfl, by simpa using hl⟩
  obtain ⟨hL, hR, l, hlen, hev⟩ := Nat.sInf_mem hDne
  have hminL : ∀ (a b : H) (l' : List ((Fin m ⊕ H) × Bool)),
      evalWord X l' = (a : G) * x * (b : G) → l.length ≤ l'.length := by
    intro a b l' hl'
    rw [hlen]
    exact Nat.sInf_le ⟨a, b, l', rfl, hl'⟩
  let x' : G := (hL : G) * x * (hR : G)
  have hx'H : x' ∉ H := by
    intro hmem; apply hxH
    have : x = (hL : G)⁻¹ * x' * (hR : G)⁻¹ := by simp [x', mul_assoc]
    rw [this]
    exact Subgroup.mul_mem H (Subgroup.mul_mem H (Subgroup.inv_mem H hL.2) hmem)
      (Subgroup.inv_mem H hR.2)
  let h₁' : H := hR⁻¹ * h₁ * hR
  have hh1' : (h₁' : G) ≠ 1 := by
    intro h0; apply hh1
    have h0' : (hR : G)⁻¹ * (h₁ : G) * (hR : G) = 1 := by simpa [h₁'] using h0
    have := congrArg (fun z => (hR : G) * z * (hR : G)⁻¹) h0'
    simpa [mul_assoc] using this
  have hh2'_mem : x' * (h₁' : G) * x'⁻¹ ∈ H := by
    have heq : x' * (h₁' : G) * x'⁻¹ = (hL : G) * (x * (h₁ : G) * x⁻¹) * (hL : G)⁻¹ := by
      simp [x', h₁', mul_assoc]
    rw [heq]
    exact Subgroup.mul_mem H (Subgroup.mul_mem H hL.2 hconj) (Subgroup.inv_mem H hL.2)
  let h₂' : H := ⟨x' * (h₁' : G) * x'⁻¹, hh2'_mem⟩
  -- For every `k : ℕ`, consider loop `l ++ [(inr (h₁'^k), true)] ++ invList l ++ [(inr (h₂'^k), false)]`
  set B : ℕ := M_R * C * (2 * l.length + 2)
  have hin_ball : ∀ k : ℕ, h₁' ^ k ∈ ballΩ Ω B 1 := by
    intro k
    let loop : List ((Fin m ⊕ H) × Bool) :=
      l ++ [(Sum.inr (h₁' ^ k), true)] ++
        (l.map fun (s, b) => (s, !b)).reverse ++ [(Sum.inr (h₂' ^ k), false)]
    have hloop_len : loop.length = 2 * l.length + 2 := by
      simp [loop]; omega
    have hinv_ev : evalWord X ((l.map fun (s, b) => (s, !b)).reverse) = x'⁻¹ := by
      have : ∀ ls : List ((Fin m ⊕ H) × Bool),
          evalWord X ((ls.map fun (s, b) => (s, !b)).reverse) = (evalWord X ls)⁻¹ := by
        intro ls; induction ls with
        | nil => simp [evalWord]
        | cons a tl ih =>
          have happ : ∀ u v : List ((Fin m ⊕ H) × Bool), evalWord X (u ++ v) = evalWord X u * evalWord X v :=
            fun u v => by simp [evalWord, List.prod_append]
          simp only [List.map_cons, List.reverse_cons]
          rw [happ, ih]
          simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, mul_inv_rev]
          congr 1; rcases a with ⟨s, b⟩; cases b <;> simp [evalLetter]
      rw [this l, hev]
    have hloop_ev : evalWord X loop = 1 := by
      have happ : ∀ u v : List ((Fin m ⊕ H) × Bool), evalWord X (u ++ v) = evalWord X u * evalWord X v :=
        fun u v => by simp [evalWord, List.prod_append]
      dsimp only [loop]
      rw [happ, happ, happ, hev, hinv_ev]
      have hpow : x' * ((h₁' ^ k : H) : G) * x'⁻¹ = ((h₂' ^ k : H) : G) := by
        have h1 : x' * (h₁' : G) * x'⁻¹ = (h₂' : G) := rfl
        have := conj_pow (a := x') (b := (h₁' : G)) (i := k)
        simpa [h1] using this.symm
      simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalLetter, Sum.elim_inr, cond_true, cond_false]
      rw [hpow, mul_inv_cancel]
    have hbound := hCoc x' (fTrunc Ω 1 B) (fun a ω hω => fTrunc_lipschitz Ω 1 B a hω) loop hloop_ev
    rw [hloop_len] at hbound
    -- Compute `wordCoc X x' (fTrunc Ω 1 B) 1 loop`!
    -- 1) No prefix `i < l.length` of `l` lies in `x' * H`
    have hno1 : ∀ i < l.length, x'⁻¹ * (1 * evalWord X (l.take i)) ∉ H := by
      intro i hi hmem
      have htake_eq : evalWord X (l.take i) = (hL : G) * x * (hR * ⟨x'⁻¹ * (1 * evalWord X (l.take i)), hmem⟩ : H) := by
        simp [x', mul_assoc]
      have hle := hminL hL (hR * ⟨x'⁻¹ * (1 * evalWord X (l.take i)), hmem⟩) (l.take i) htake_eq
      simp only [List.length_take] at hle
      omega
    -- 2) No prefix `i < l.length` of `l` starting at `(h₂' ^ k)` lies in `x' * H`
    have hno2' : wordCoc X x' (fTrunc Ω 1 B) (x' * ((h₁' ^ k : H) : G))
        ((l.map fun (s, b) => (s, !b)).reverse) = 0 := by
      rw [wordCoc_invList, hev]
      have heq : x' * ((h₁' ^ k : H) : G) * x'⁻¹ = ((h₂' ^ k : H) : G) := by
        have h1 : x' * (h₁' : G) * x'⁻¹ = (h₂' : G) := rfl
        have := conj_pow (a := x') (b := (h₁' : G)) (i := k)
        simpa [h1] using this.symm
      rw [heq, neg_eq_zero]
      apply wordCoc_eq_zero_of_no_coset
      intro i hi hmem
      let h0 : H := ⟨x'⁻¹ * (((h₂' ^ k : H) : G) * evalWord X (l.take i)), hmem⟩
      have hev_take : evalWord X (l.take i) = (((h₂' ^ k)⁻¹ * hL : H) : G) * x * ((hR * h0 : H) : G) := by
        have h0eq : (h0 : G) = x'⁻¹ * (((h₂' ^ k : H) : G) * evalWord X (l.take i)) := rfl
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, h0eq, x']
        group
      have hle := hminL ((h₂' ^ k)⁻¹ * hL) (hR * h0) (l.take i) hev_take
      simp only [List.length_take] at hle
      omega
    have hno3 : x'⁻¹ * ((h₂' ^ k : H) : G) ∉ H := by
      intro hmem; apply hx'H
      have : x' = ((h₂' ^ k : H) : G) * (x'⁻¹ * ((h₂' ^ k : H) : G))⁻¹ := by group
      rw [this]
      exact Subgroup.mul_mem H (h₂' ^ k).2 (Subgroup.inv_mem H hmem)
    have hcoc_val : wordCoc X x' (fTrunc Ω 1 B) 1 loop = fTrunc Ω 1 B (h₁' ^ k) := by
      dsimp only [loop]
      rw [wordCoc_append, wordCoc_append, wordCoc_append]
      rw [wordCoc_eq_zero_of_no_coset X x' (fTrunc Ω 1 B) 1 l hno1]
      have hev1 : 1 * evalWord X l = x' := by rw [one_mul, hev]
      rw [hev1]
      have hstep1 : wordCoc X x' (fTrunc Ω 1 B) x' [(Sum.inr (h₁' ^ k), true)] = fTrunc Ω 1 B (h₁' ^ k) := by
        simp only [wordCoc, letterCoc, add_zero, cond_true]
        have hx1 : x'⁻¹ * x' ∈ H := by rw [inv_mul_cancel]; exact Subgroup.one_mem H
        rw [dif_pos hx1]
        have hsub1 : (⟨x'⁻¹ * x', hx1⟩ : H) = 1 := by ext; simp
        rw [hsub1, one_mul, fTrunc_self, sub_zero]
      rw [hstep1]
      have happ2 : 1 * evalWord X (l ++ [(Sum.inr (h₁' ^ k), true)]) = x' * ((h₁' ^ k : H) : G) := by
        have happ : ∀ u v : List ((Fin m ⊕ H) × Bool), evalWord X (u ++ v) = evalWord X u * evalWord X v :=
          fun u v => by simp [evalWord, List.prod_append]
        rw [one_mul, happ, hev]
        simp [evalWord, evalLetter, x']
      rw [happ2, hno2']
      have happ3 : 1 * evalWord X (l ++ [(Sum.inr (h₁' ^ k), true)] ++ (l.map fun (s, b) => (s, !b)).reverse) =
          ((h₂' ^ k : H) : G) := by
        have happ : ∀ u v : List ((Fin m ⊕ H) × Bool), evalWord X (u ++ v) = evalWord X u * evalWord X v :=
          fun u v => by simp [evalWord, List.prod_append]
        rw [one_mul, happ, happ, hev, hinv_ev]
        simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          evalLetter, Sum.elim_inr, cond_true]
        have h1 : x' * (h₁' : G) * x'⁻¹ = (h₂' : G) := rfl
        have := conj_pow (a := x') (b := (h₁' : G)) (i := k)
        simpa [h1] using this.symm
      rw [happ3]
      have hstep3 : wordCoc X x' (fTrunc Ω 1 B) ((h₂' ^ k : H) : G) [(Sum.inr (h₂' ^ k), false)] = 0 := by
        simp only [wordCoc, letterCoc, add_zero]
        rw [dif_neg hno3]
      rw [hstep3]
      omega
    rw [hcoc_val] at hbound
    by_contra hnot
    rw [fTrunc_of_not_mem Ω 1 B hnot] at hbound
    have hnonneg : (0 : ℤ) ≤ (B + 1 : ℤ) := by omega
    rw [abs_of_nonneg hnonneg] at hbound
    omega
  -- Contradiction: `h₁'^0, ..., h₁'^(card)` are distinct elements in `ballΩ Ω B 1`!
  set N := (ballΩ Ω B 1).card
  let fp : Fin (N + 1) → H := fun j => h₁' ^ (j : ℕ)
  have hfinj : Function.Injective fp := by
    intro i j hij
    by_contra hne
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h1 : (h₁' : G) ^ ((j : ℕ) - (i : ℕ)) = 1 := by
        have hmul : (h₁' : G) ^ (i : ℕ) * (h₁' : G) ^ ((j : ℕ) - (i : ℕ)) = (h₁' : G) ^ (i : ℕ) * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
          exact congrArg Subtype.val hij.symm
        exact mul_left_cancel hmul
      exact hh1' (hTF (h₁' : G) _ (by omega) h1)
    · have h1 : (h₁' : G) ^ ((i : ℕ) - (j : ℕ)) = 1 := by
        have hmul : (h₁' : G) ^ (j : ℕ) * (h₁' : G) ^ ((i : ℕ) - (j : ℕ)) = (h₁' : G) ^ (j : ℕ) * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]
          exact congrArg Subtype.val hij
        exact mul_left_cancel hmul
      exact hh1' (hTF (h₁' : G) _ (by omega) h1)
  have himg : Finset.univ.image fp ⊆ ballΩ Ω B 1 := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact hin_ball j
  have hcard : N + 1 ≤ N := by
    calc N + 1 = (Finset.univ : Finset (Fin (N + 1))).card := by simp
      _ = (Finset.univ.image fp).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (ballΩ Ω B 1).card := Finset.card_le_card himg
  omega

/-! SubH1: Uniform Centralizer Ball Bound -/

lemma wordCoc_eq_zero_of_no_H_coset (X : Fin m → G) (rep₀ : G) (f : H → ℤ)
    (g : G) (l : List ((Fin m ⊕ H) × Bool))
    (hno : ∀ (i : ℕ) (hi : i < l.length) (h : H) (b : Bool),
      l[i] = (Sum.inr h, b) → rep₀⁻¹ * (g * evalWord X (l.take i)) ∉ H) :
    wordCoc X rep₀ f g l = 0 := by
  induction l generalizing g with
  | nil => simp [wordCoc]
  | cons a tl ih =>
    simp only [wordCoc]
    have ha0 : letterCoc rep₀ f g a = 0 := by
      rcases a with ⟨i | h, b⟩
      · rfl
      · have h0 : rep₀⁻¹ * g ∉ H := by
          have := hno 0 (Nat.zero_lt_succ _) h b rfl
          simpa [evalWord] using this
        simp [letterCoc, dif_neg h0]
    have htl : wordCoc X rep₀ f (g * evalLetter X a) tl = 0 := by
      apply ih
      intro i hi h b hget
      have h' := hno (i + 1) (Nat.succ_lt_succ hi) h b hget
      have heq : g * evalWord X ((a :: tl).take (i + 1)) =
          g * evalLetter X a * evalWord X (tl.take i) := by
        simp [evalWord, mul_assoc]
      rwa [heq] at h'
    rw [ha0, htl, add_zero]

lemma geodesic_wordCoc_at_H_step (X : Fin m → G) (f : H → ℤ)
    (l : List ((Fin m ⊕ H) × Bool))
    (hgeod : ∀ l' : List ((Fin m ⊕ H) × Bool), evalWord X l' = evalWord X l → l.length ≤ l'.length)
    {j : ℕ} (hj : j < l.length) (h : H) (b : Bool) (hlj : l[j] = (Sum.inr h, b)) :
    wordCoc X (evalWord X (l.take j)) f 1 l = f (cond b h h⁻¹) - f 1 := by
  set p₀ := evalWord X (l.take j)
  have happ : ∀ u v : List ((Fin m ⊕ H) × Bool), evalWord X (u ++ v) = evalWord X u * evalWord X v :=
    fun u v => by simp [evalWord, List.prod_append]
  have hsplit : l = l.take j ++ [l[j]] ++ l.drop (j + 1) := by
    have h1 := List.take_append_drop j l
    have h2 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  have hno_left : ∀ (i : ℕ) (hi : i < (l.take j).length) (h₁ : H) (b₁ : Bool),
      (l.take j)[i] = (Sum.inr h₁, b₁) → p₀⁻¹ * (1 * evalWord X ((l.take j).take i)) ∉ H := by
    intro i hi _ _ _ hmem
    have hij : i < j := by simp only [List.length_take] at hi; omega
    have htake : (l.take j).take i = l.take i := by rw [List.take_take, Nat.min_eq_left hij.le]
    rw [htake, one_mul] at hmem
    -- Replace `l[i..j]` (length `j - i + 1 ≥ 2`) by ONE `H`-letter!
    let h_mid_val : G := (evalWord X (l.take i))⁻¹ * evalWord X (l.take (j + 1))
    have hh_mid : h_mid_val ∈ H := by
      have h1 : evalWord X (l.take (j + 1)) = p₀ * (cond b h h⁻¹ : H) := by
        have htk : l.take (j + 1) = l.take j ++ [l[j]] := by
          rw [List.take_succ_eq_append_getElem hj]
        rw [htk, happ, hlj]
        cases b <;> simp [p₀, evalWord, evalLetter]
      have h2 : h_mid_val = (p₀⁻¹ * evalWord X (l.take i))⁻¹ * (cond b h h⁻¹ : H) := by
        dsimp only [h_mid_val]; rw [h1]; group
      rw [h2]
      exact Subgroup.mul_mem H (Subgroup.inv_mem H hmem) (cond b h h⁻¹).2
    let l' : List ((Fin m ⊕ H) × Bool) :=
      l.take i ++ [(Sum.inr ⟨h_mid_val, hh_mid⟩, true)] ++ l.drop (j + 1)
    have hl'_ev : evalWord X l' = evalWord X l := by
      dsimp only [l']
      rw [happ, happ]
      have hfull : evalWord X l = evalWord X (l.take (j + 1)) * evalWord X (l.drop (j + 1)) := by
        rw [← happ, List.take_append_drop]
      rw [hfull]
      simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalLetter, Sum.elim_inr, cond_true, h_mid_val]
      group
    have hle := hgeod l' hl'_ev
    have hl'_len : l'.length = i + 1 + (l.length - (j + 1)) := by
      simp [l', List.length_take, List.length_drop]; omega
    omega
  have hno_right : ∀ (i : ℕ) (hi : i < (l.drop (j + 1)).length) (h₁ : H) (b₁ : Bool),
      (l.drop (j + 1))[i] = (Sum.inr h₁, b₁) →
      p₀⁻¹ * (p₀ * (cond b h h⁻¹ : H) * evalWord X ((l.drop (j + 1)).take i)) ∉ H := by
    intro i hi h₁ b₁ hget hmem
    set k := j + 1 + i
    have hk : k < l.length := by simp only [List.length_drop] at hi; omega
    have hlk : l[k] = (Sum.inr h₁, b₁) := by
      rw [List.getElem_drop] at hget; exact hget
    have heq_k : evalWord X (l.take k) =
        p₀ * (cond b h h⁻¹ : H) * evalWord X ((l.drop (j + 1)).take i) := by
      have htk : l.take k = l.take (j + 1) ++ (l.drop (j + 1)).take i := by
        have h1 : l.take k = (l.take k).take (j + 1) ++ (l.take k).drop (j + 1) :=
          (List.take_append_drop (j + 1) _).symm
        rw [List.take_take, Nat.min_eq_left (by omega : j + 1 ≤ k), List.drop_take] at h1
        have hsub : k - (j + 1) = i := by omega
        rwa [hsub] at h1
      rw [htk, happ]
      congr 1
      have htk1 : l.take (j + 1) = l.take j ++ [l[j]] := List.take_succ_eq_append_getElem hj
      rw [htk1, happ, hlj]
      cases b <;> simp [p₀, evalWord, evalLetter]
    rw [← heq_k] at hmem
    -- Replace `l[j..k]` (length `k - j + 1 ≥ 2`) by ONE `H`-letter!
    let h_mid_val : G := p₀⁻¹ * evalWord X (l.take (k + 1))
    have hh_mid : h_mid_val ∈ H := by
      have h1 : evalWord X (l.take (k + 1)) = evalWord X (l.take k) * (cond b₁ h₁ h₁⁻¹ : H) := by
        have htk : l.take (k + 1) = l.take k ++ [l[k]] := List.take_succ_eq_append_getElem hk
        rw [htk, happ, hlk]
        cases b₁ <;> simp [evalWord, evalLetter]
      have h2 : h_mid_val = (p₀⁻¹ * evalWord X (l.take k)) * (cond b₁ h₁ h₁⁻¹ : H) := by
        dsimp only [h_mid_val]; rw [h1]; group
      rw [h2]
      exact Subgroup.mul_mem H hmem (cond b₁ h₁ h₁⁻¹).2
    let l' : List ((Fin m ⊕ H) × Bool) :=
      l.take j ++ [(Sum.inr ⟨h_mid_val, hh_mid⟩, true)] ++ l.drop (k + 1)
    have hl'_ev : evalWord X l' = evalWord X l := by
      dsimp only [l']
      rw [happ, happ]
      have hfull : evalWord X l = evalWord X (l.take (k + 1)) * evalWord X (l.drop (k + 1)) := by
        rw [← happ, List.take_append_drop]
      rw [hfull]
      simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        evalLetter, Sum.elim_inr, cond_true, h_mid_val, p₀]
      group
    have hle := hgeod l' hl'_ev
    have hl'_len : l'.length = j + 1 + (l.length - (k + 1)) := by
      simp [l', List.length_take, List.length_drop]; omega
    omega
  conv_lhs => rw [hsplit]
  rw [wordCoc_append, wordCoc_append]
  rw [wordCoc_eq_zero_of_no_H_coset X p₀ f 1 (l.take j) hno_left]
  rw [one_mul]
  have hmid : wordCoc X p₀ f p₀ [l[j]] = f (cond b h h⁻¹) - f 1 := by
    rw [hlj]
    simp only [wordCoc, letterCoc, add_zero]
    have hp1 : p₀⁻¹ * p₀ ∈ H := by rw [inv_mul_cancel]; exact Subgroup.one_mem H
    rw [dif_pos hp1]
    have h1 : (⟨p₀⁻¹ * p₀, hp1⟩ : H) = 1 := by ext; simp
    rw [h1, one_mul]
  rw [hmid]
  have hev_mid : evalWord X (l.take j ++ [l[j]]) = p₀ * (cond b h h⁻¹ : H) := by
    rw [happ, hlj]
    cases b <;> simp [p₀, evalWord, evalLetter]
  rw [hev_mid, one_mul, wordCoc_eq_zero_of_no_H_coset X p₀ f _ (l.drop (j + 1)) hno_right]
  omega

theorem subH1_centralizer_ball_bound
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hTF : TF G) (hRH : RHData G H m X R C)
    (Rb Lmax : ℕ) :
    ∃ N : ℕ, ∀ g' : G, g' ≠ 1 → (∀ h ∈ H, ¬ IsConj g' h) →
      (∃ K : ℕ, 2 * Rb + 1 < relDist H X 1 (g' ^ K) ∧ relDist H X 1 (g' ^ K) ≤ Lmax) →
      ∃ S : Finset G, S.card ≤ N ∧ ∀ v : G, v * g' = g' * v → relDist H X 1 v ≤ Rb → v ∈ S := by
  classical
  obtain ⟨Ω, M_R, hCoc⟩ := extract_omega_MR X R C hRH
  have hsurj := hRH.1
  have happ : ∀ u v : List ((Fin m ⊕ H) × Bool), evalWord X (u ++ v) = evalWord X u * evalWord X v :=
    fun u v => by simp [evalWord, List.prod_append]
  have hexW : ∀ g : G, ∃ l : List ((Fin m ⊕ H) × Bool), evalWord X l = g := by
    intro g
    obtain ⟨w, rfl⟩ := hsurj g
    obtain ⟨l, rfl⟩ := exists_evalW_coc w
    refine ⟨l, ?_⟩
    simp only [evalW, evalWord, map_list_prod, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨i | h, b⟩ _ <;> cases b <;> simp [evalLetter]
  have hrelSpec : ∀ g : G, ∃ l : List ((Fin m ⊕ H) × Bool),
      l.length = relLen H X g ∧ evalWord X l = g := by
    intro g
    obtain ⟨l, hl⟩ := hexW g
    exact Nat.sInf_mem (show {n | ∃ l, l.length = n ∧ evalWord X l = g}.Nonempty from ⟨l.length, l, rfl, hl⟩)
  have hrelLe : ∀ l : List ((Fin m ⊕ H) × Bool), relLen H X (evalWord X l) ≤ l.length :=
    fun l => Nat.sInf_le ⟨l, rfl, rfl⟩
  set A : ℕ := M_R * C * (2 * Rb + 2 * Lmax)
  set Bsize : ℕ := (2 * Ω.card + 1) ^ A
  let boundF : ℕ → ℕ := Nat.rec 1 fun _ acc =>
    acc + (2 * m + Bsize) * acc + (Lmax + 1) * Bsize
  let boundE : ℕ → ℕ := Nat.rec 0 fun j acc =>
    acc + boundF j * (Lmax + 1)
  refine ⟨boundF Rb + boundE Rb, ?_⟩
  intro g' hg'1 hg'lox ⟨K, hKgt, hKle⟩
  obtain ⟨PK, hPKlen, hPKev⟩ := hrelSpec (g' ^ K)
  have hPKlen_eq : PK.length = relDist H X 1 (g' ^ K) := by
    simpa [relDist] using hPKlen
  let VP : Finset G := (Finset.range (PK.length + 1)).image (fun i => evalWord X (PK.take i))
  have hVP_card : VP.card ≤ Lmax + 1 := by
    calc VP.card ≤ (Finset.range (PK.length + 1)).card := Finset.card_image_le
      _ = PK.length + 1 := Finset.card_range _
      _ ≤ Lmax + 1 := by omega
  let CentBall : Set G := {v : G | v * g' = g' * v ∧ relDist H X 1 v ≤ Rb}
  -- Choose canonical geodesic `l_v` for every `v : G`
  let lgeod (v : G) : List ((Fin m ⊕ H) × Bool) := Classical.choose (hrelSpec v)
  have hlgeod_len (v : G) : (lgeod v).length = relDist H X 1 v := by
    simpa [relDist] using (Classical.choose_spec (hrelSpec v)).1
  have hlgeod_ev (v : G) : evalWord X (lgeod v) = v := (Classical.choose_spec (hrelSpec v)).2
  -- Key uniqueness from Malnormality: for fixed `(p₀, q₀)`, at most one `v ∈ CentBall` has `p₀⁻¹ * (v * q₀) ∈ H`
  have huniq : ∀ p₀ q₀ v₁ v₂ : G,
      v₁ * g' = g' * v₁ → v₂ * g' = g' * v₂ →
      p₀⁻¹ * (v₁ * q₀) ∈ H → p₀⁻¹ * (v₂ * q₀) ∈ H → v₁ = v₂ := by
    intro p₀ q₀ v₁ v₂ hc1 hc2 hm1 hm2
    by_contra hne
    let h₁ : H := ⟨p₀⁻¹ * (v₁ * q₀), hm1⟩
    let h₂ : H := ⟨p₀⁻¹ * (v₂ * q₀), hm2⟩
    let d_el : G := v₁ * v₂⁻¹
    have hd_ne : d_el ≠ 1 := fun h0 => hne (mul_inv_eq_one.mp h0)
    have hd_conj : p₀⁻¹ * d_el * p₀ ∈ H := by
      have heq : p₀⁻¹ * d_el * p₀ = ((h₁ * h₂⁻¹ : H) : G) := by
        simp only [d_el, Subgroup.coe_mul, Subgroup.coe_inv, h₁, h₂]; group
      rw [heq]; exact (h₁ * h₂⁻¹).2
    let h_d : H := ⟨p₀⁻¹ * d_el * p₀, hd_conj⟩
    have hhd_ne : (h_d : G) ≠ 1 := by
      intro h0; apply hd_ne
      have := congrArg (fun z => p₀ * z * p₀⁻¹) h0
      simpa [h_d, mul_assoc] using this
    have hd_comm : d_el * g' = g' * d_el := by
      have h2inv : v₂⁻¹ * g' = g' * v₂⁻¹ := by
        calc v₂⁻¹ * g' = v₂⁻¹ * (g' * v₂) * v₂⁻¹ := by group
          _ = v₂⁻¹ * (v₂ * g') * v₂⁻¹ := by rw [← hc2]
          _ = g' * v₂⁻¹ := by group
      dsimp only [d_el]
      rw [mul_assoc, h2inv, ← mul_assoc, hc1, mul_assoc]
    have hconj_in_H : (p₀⁻¹ * g' * p₀) * (h_d : G) * (p₀⁻¹ * g' * p₀)⁻¹ ∈ H := by
      have heq : (p₀⁻¹ * g' * p₀) * (h_d : G) * (p₀⁻¹ * g' * p₀)⁻¹ = (h_d : G) := by
        dsimp only [h_d]
        calc (p₀⁻¹ * g' * p₀) * (p₀⁻¹ * d_el * p₀) * (p₀⁻¹ * g' * p₀)⁻¹
            = p₀⁻¹ * (g' * d_el) * g'⁻¹ * p₀ := by group
          _ = p₀⁻¹ * (d_el * g') * g'⁻¹ * p₀ := by rw [← hd_comm]
          _ = p₀⁻¹ * d_el * p₀ := by group
      rw [heq]; exact h_d.2
    have hg'_in_H : p₀⁻¹ * g' * p₀ ∈ H :=
      malnormal_H X R C hTF hRH (p₀⁻¹ * g' * p₀) h_d hhd_ne hconj_in_H
    exact hg'lox (p₀⁻¹ * g' * p₀) hg'_in_H (isConj_iff.mpr ⟨p₀⁻¹, by simp⟩)
  -- Inductive step constructing `(F_j, E_j)` with `F_j.card ≤ boundF j`, `E_j.card ≤ boundE j`
  have hind : ∀ j : ℕ, ∃ (Fj Ej : Finset G),
      Fj.card ≤ boundF j ∧ Ej.card ≤ boundE j ∧
      ∀ v : G, v * g' = g' * v → relDist H X 1 v ≤ Rb →
        v ∈ Ej ∨ evalWord X ((lgeod v).take j) ∈ Fj := by
    intro j
    induction j with
    | zero =>
      refine ⟨{1}, ∅, by simp [boundF], by simp [boundE], fun v _ _ => Or.inr ?_⟩
      simp [evalWord]
    | succ j ih =>
      obtain ⟨Fj, Ej, hFj_card, hEj_card, hinv⟩ := ih
      let B1 : Finset H := ballΩ Ω A 1
      have hB1_card : B1.card ≤ Bsize := card_ballΩ_le Ω 1 A
      -- Next prefix set `F_{j+1}`
      let stepX : Finset G :=
        Fj.biUnion fun p₀ => (Finset.univ : Finset (Fin m)).image (fun i => p₀ * X i) ∪
          (Finset.univ : Finset (Fin m)).image (fun i => p₀ * (X i)⁻¹)
      let stepShortH : Finset G :=
        Fj.biUnion fun p₀ => B1.image (fun w : H => p₀ * (w : G))
      let stepPK : Finset G :=
        VP.biUnion fun z => B1.image (fun w : H => z * (w : G))
      let Fj1 : Finset G := Fj ∪ stepX ∪ stepShortH ∪ stepPK
      -- Next exceptional set `E_{j+1}`
      let newE : Finset G :=
        (Fj ×ˢ VP).biUnion fun pq =>
          if h : ∃ v : G, v * g' = g' * v ∧ relDist H X 1 v ≤ Rb ∧ pq.1⁻¹ * (v * pq.2) ∈ H then
            {Classical.choose h}
          else ∅
      let Ej1 : Finset G := Ej ∪ newE
      refine ⟨Fj1, Ej1, ?_, ?_, ?_⟩
      · -- Cardinality bound for `Fj1`
        have hstepX : stepX.card ≤ 2 * m * Fj.card := by
          calc stepX.card
              ≤ ∑ p₀ ∈ Fj, ((Finset.univ : Finset (Fin m)).image (fun i => p₀ * X i) ∪
                  (Finset.univ : Finset (Fin m)).image (fun i => p₀ * (X i)⁻¹)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _p₀ ∈ Fj, (2 * m) := Finset.sum_le_sum fun p₀ _ => by
                have h1 := Finset.card_union_le
                  ((Finset.univ : Finset (Fin m)).image (fun i => p₀ * X i))
                  ((Finset.univ : Finset (Fin m)).image (fun i => p₀ * (X i)⁻¹))
                have h2 : ((Finset.univ : Finset (Fin m)).image (fun i => p₀ * X i)).card ≤ m :=
                  Finset.card_image_le.trans (by simp)
                have h3 : ((Finset.univ : Finset (Fin m)).image (fun i => p₀ * (X i)⁻¹)).card ≤ m :=
                  Finset.card_image_le.trans (by simp)
                omega
            _ = Fj.card * (2 * m) := by simp
            _ = 2 * m * Fj.card := by ring
        have hstepH : stepShortH.card ≤ Bsize * Fj.card := by
          calc stepShortH.card
              ≤ ∑ p₀ ∈ Fj, (B1.image (fun w : H => p₀ * (w : G))).card := Finset.card_biUnion_le
            _ ≤ ∑ _p₀ ∈ Fj, Bsize := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans hB1_card
            _ = Fj.card * Bsize := by simp
            _ = Bsize * Fj.card := by ring
        have hstepP : stepPK.card ≤ (Lmax + 1) * Bsize := by
          calc stepPK.card
              ≤ ∑ z ∈ VP, (B1.image (fun w : H => z * (w : G))).card := Finset.card_biUnion_le
            _ ≤ ∑ _z ∈ VP, Bsize := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans hB1_card
            _ = VP.card * Bsize := by simp
            _ ≤ (Lmax + 1) * Bsize := Nat.mul_le_mul_right Bsize hVP_card
        have hu1 := Finset.card_union_le (Fj ∪ stepX ∪ stepShortH) stepPK
        have hu2 := Finset.card_union_le (Fj ∪ stepX) stepShortH
        have hu3 := Finset.card_union_le Fj stepX
        change Fj1.card ≤ boundF j + (2 * m + Bsize) * boundF j + (Lmax + 1) * Bsize
        nlinarith
      · -- Cardinality bound for `Ej1`
        have hnewE : newE.card ≤ boundF j * (Lmax + 1) := by
          calc newE.card
              ≤ ∑ pq ∈ (Fj ×ˢ VP), (if h : ∃ v : G, v * g' = g' * v ∧ relDist H X 1 v ≤ Rb ∧
                  pq.1⁻¹ * (v * pq.2) ∈ H then ({Classical.choose h} : Finset G) else ∅).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _pq ∈ (Fj ×ˢ VP), 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
            _ = (Fj ×ˢ VP).card := by simp
            _ = Fj.card * VP.card := Finset.card_product _ _
            _ ≤ boundF j * (Lmax + 1) := Nat.mul_le_mul hFj_card hVP_card
        have hu := Finset.card_union_le Ej newE
        change (Ej ∪ newE).card ≤ boundE j + boundF j * (Lmax + 1)
        omega
      · -- Inductive invariant for `(Fj1, Ej1)`
        intro v hvcomm hvdist
        rcases hinv v hvcomm hvdist with hvE | hvF
        · exact Or.inl (Finset.mem_union_left _ hvE)
        set lv := lgeod v
        by_cases hjlen : lv.length ≤ j
        · right
          have htk : lv.take (j + 1) = lv.take j := by
            rw [List.take_of_length_le (by omega), List.take_of_length_le hjlen]
          rw [htk]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvF))
        push Not at hjlen
        set p₀ := evalWord X (lv.take j)
        have htk1 : evalWord X (lv.take (j + 1)) = p₀ * evalLetter X lv[j] := by
          rw [List.take_succ_eq_append_getElem hjlen, happ]
          simp [p₀, evalWord]
        rcases hget : lv[j] with ⟨i | h, b⟩
        · right
          rw [htk1, hget]
          apply Finset.mem_union_left _
          apply Finset.mem_union_left _
          apply Finset.mem_union_right _
          refine Finset.mem_biUnion.mpr ⟨p₀, hvF, ?_⟩
          cases b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · let h' : H := cond b h h⁻¹
          have htk_eq : evalWord X (lv.take (j + 1)) = p₀ * (h' : G) := by
            rw [htk1, hget]
            cases b <;> simp [h', evalLetter]
          by_cases hshort : h' ∈ B1
          · right
            rw [htk_eq]
            apply Finset.mem_union_left _
            apply Finset.mem_union_right _
            exact Finset.mem_biUnion.mpr ⟨p₀, hvF, Finset.mem_image.mpr ⟨h', hshort, rfl⟩⟩
          -- Long `H`-step `h' ∉ ballΩ Ω A 1`: apply `hCoc` to quadrilateral `Q = lv ++ PK ++ inv lv ++ inv PK`!
          have hinv_ev : ∀ ls : List ((Fin m ⊕ H) × Bool),
              evalWord X ((ls.map fun (s, b) => (s, !b)).reverse) = (evalWord X ls)⁻¹ := by
            intro ls; induction ls with
            | nil => simp [evalWord]
            | cons a tl ih =>
              simp only [List.map_cons, List.reverse_cons]
              rw [happ, ih]
              simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                mul_one, mul_inv_rev]
              congr 1; rcases a with ⟨s, b⟩; cases b <;> simp [evalLetter]
          let Q : List ((Fin m ⊕ H) × Bool) :=
            lv ++ PK ++ (lv.map fun (s, b) => (s, !b)).reverse ++ (PK.map fun (s, b) => (s, !b)).reverse
          have hcommK : v * g' ^ K = g' ^ K * v := by
            have hcp : ∀ k : ℕ, v * g' ^ k = g' ^ k * v := by
              intro k; induction k with
              | zero => simp
              | succ k ihk => rw [pow_succ, ← mul_assoc, ihk, mul_assoc, hvcomm, ← mul_assoc]
            exact hcp K
          have hQ_ev : evalWord X Q = 1 := by
            dsimp only [Q]
            rw [happ, happ, happ, hlgeod_ev v, hPKev, hinv_ev lv, hinv_ev PK, hlgeod_ev v, hPKev]
            rw [hcommK]; group
          have hQ_len : Q.length ≤ 2 * Rb + 2 * Lmax := by
            have h1 : lv.length ≤ Rb := by rw [hlgeod_len v]; exact hvdist
            have h2 : PK.length ≤ Lmax := by rw [hPKlen_eq]; exact hKle
            simp only [Q, List.length_append, List.length_reverse, List.length_map]
            omega
          have hbound := hCoc p₀ (fTrunc Ω h' A) (fun a ω hω => fTrunc_lipschitz Ω h' A a hω) Q hQ_ev
          have hQ_abs : |wordCoc X p₀ (fTrunc Ω h' A) 1 Q| ≤ (A : ℤ) := by
            have hmul : M_R * C * Q.length ≤ A := Nat.mul_le_mul_left (M_R * C) hQ_len
            exact hbound.trans (by exact_mod_cast hmul)
          -- Compute the 4 pieces of `wordCoc` on `Q`
          have hgeod_lv : ∀ l' : List ((Fin m ⊕ H) × Bool), evalWord X l' = evalWord X lv → lv.length ≤ l'.length := by
            intro l' hl'
            rw [hlgeod_len v, relDist, inv_one, one_mul, ← hlgeod_ev v, ← hl']
            exact hrelLe l'
          have hcoc1 : wordCoc X p₀ (fTrunc Ω h' A) 1 lv = -(A + 1 : ℤ) := by
            have h := geodesic_wordCoc_at_H_step X (fTrunc Ω h' A) lv hgeod_lv hjlen h b hget
            change wordCoc X p₀ (fTrunc Ω h' A) 1 lv = fTrunc Ω h' A h' - fTrunc Ω h' A 1 at h
            rw [h, fTrunc_self]
            have h1not : (1 : H) ∉ ballΩ Ω A h' := fun hm => hshort (mem_ballΩ_symm Ω h' 1 A hm)
            rw [fTrunc_of_not_mem Ω h' A h1not]
            ring
          -- Piece 3: `inv lv` starting at `v * g'^K` never visits `p₀ * H`
          have hcoc3 : wordCoc X p₀ (fTrunc Ω h' A) (v * g' ^ K)
              ((lv.map fun (s, b) => (s, !b)).reverse) = 0 := by
            rw [wordCoc_invList, hlgeod_ev v]
            have heq : v * g' ^ K * v⁻¹ = g' ^ K := by rw [hcommK]; group
            rw [heq, neg_eq_zero]
            apply wordCoc_eq_zero_of_no_coset
            intro idx hidx hmem
            -- `p₀⁻¹ * (g'^K * eval (lv.take idx)) ∈ H` implies `relDist 1 (g'^K) ≤ 2*Rb + 1`!
            have h1 : relLen H X (g' ^ K) ≤ 2 * Rb + 1 := by
              let h_cos : H := ⟨p₀⁻¹ * (g' ^ K * evalWord X (lv.take idx)), hmem⟩
              let w_short : List ((Fin m ⊕ H) × Bool) :=
                lv.take j ++ [(Sum.inr h_cos, true)] ++ ((lv.take idx).map fun (s, b) => (s, !b)).reverse
              have hw_ev : evalWord X w_short = g' ^ K := by
                dsimp only [w_short]
                rw [happ, happ, hinv_ev]
                simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                  mul_one, evalLetter, Sum.elim_inr, cond_true, h_cos]
                change p₀ * (p₀⁻¹ * (g' ^ K * evalWord X (lv.take idx))) * (evalWord X (lv.take idx))⁻¹ = g' ^ K
                group
              have hw_le := hrelLe w_short
              rw [hw_ev] at hw_le
              have hw_len : w_short.length ≤ 2 * Rb + 1 := by
                have hlvRb : lv.length ≤ Rb := by rw [hlgeod_len v]; exact hvdist
                simp only [w_short, List.length_append, List.length_take, List.length_reverse,
                  List.length_map, List.length_singleton]
                omega
              omega
            have hgt : 2 * Rb + 1 < relLen H X (g' ^ K) := by simpa [relDist] using hKgt
            omega
          have hQ_split : wordCoc X p₀ (fTrunc Ω h' A) 1 Q =
              -(A + 1 : ℤ) + wordCoc X p₀ (fTrunc Ω h' A) v PK + 0 +
                (- wordCoc X p₀ (fTrunc Ω h' A) 1 PK) := by
            dsimp only [Q]
            rw [wordCoc_append, wordCoc_append, wordCoc_append]
            rw [hcoc1, one_mul, hlgeod_ev v]
            have h12 : evalWord X (lv ++ PK) = v * g' ^ K := by rw [happ, hlgeod_ev v, hPKev]
            rw [h12, one_mul, hcoc3]
            have h123 : evalWord X (lv ++ PK ++ (lv.map fun (s, b) => (s, !b)).reverse) = g' ^ K := by
              rw [happ, h12, hinv_ev lv, hlgeod_ev v, hcommK]; group
            rw [one_mul, h123, wordCoc_invList, hPKev, mul_inv_cancel]
          rw [hQ_split] at hQ_abs
          by_cases hP2 : wordCoc X p₀ (fTrunc Ω h' A) v PK ≠ 0
          · -- Subcase 1: `v * PK` visits `p₀ * H` -> `v ∈ Ej1`!
            left
            obtain ⟨idx, hidx, hmem⟩ := exists_coset_of_wordCoc_ne_zero X p₀ (fTrunc Ω h' A) v PK hP2
            let q₀ : G := evalWord X (PK.take idx)
            have hq₀VP : q₀ ∈ VP :=
              Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr (by omega), rfl⟩
            apply Finset.mem_union_right _
            refine Finset.mem_biUnion.mpr ⟨(p₀, q₀), Finset.mem_product.mpr ⟨hvF, hq₀VP⟩, ?_⟩
            have hex : ∃ w : G, w * g' = g' * w ∧ relDist H X 1 w ≤ Rb ∧ p₀⁻¹ * (w * q₀) ∈ H :=
              ⟨v, hvcomm, hvdist, hmem⟩
            rw [dif_pos hex, Finset.mem_singleton]
            have hspec := Classical.choose_spec hex
            exact huniq p₀ q₀ v (Classical.choose hex) hvcomm hspec.1 hmem hspec.2.2
          · -- Subcase 2: `wordCoc 1 PK ≠ 0` -> endpoint of `PK` in `ballΩ Ω A h'` -> `p₀ * h' ∈ stepPK`!
            push Not at hP2
            have hP4 : wordCoc X p₀ (fTrunc Ω h' A) 1 PK ≠ 0 := by
              intro h0
              rw [hP2, h0] at hQ_abs
              have hle : |( -(A + 1 : ℤ) + 0 + 0 + -0 )| = (A + 1 : ℤ) := by
                have : ( -(A + 1 : ℤ) + 0 + 0 + -0 ) = -(A + 1 : ℤ) := by ring
                rw [this, abs_neg, abs_of_nonneg (by omega)]
              rw [hle] at hQ_abs
              omega
            obtain ⟨idx, hidx, hmem, hball⟩ :=
              exists_endpoint_in_ball_of_wordCoc_ne_zero X p₀ Ω h' A 1 PK hP4
            right
            rw [htk_eq]
            apply Finset.mem_union_right _
            let z : G := evalWord X (PK.take idx)
            have hzVP : z ∈ VP :=
              Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr (by omega), rfl⟩
            have hmem' : p₀⁻¹ * z ∈ H := by simpa [z] using hmem
            have hball' : (⟨p₀⁻¹ * z, hmem'⟩ : H) ∈ ballΩ Ω A h' := by simpa [z] using hball
            have hsym : h' ∈ ballΩ Ω A ⟨p₀⁻¹ * z, hmem'⟩ := mem_ballΩ_symm Ω h' _ A hball'
            have hshift : (⟨p₀⁻¹ * z, hmem'⟩ : H)⁻¹ * h' ∈ B1 := by
              have hmul := ballΩ_mul_left Ω (⟨p₀⁻¹ * z, hmem'⟩ : H)⁻¹ ⟨p₀⁻¹ * z, hmem'⟩ A
              rw [inv_mul_cancel] at hmul
              have : (⟨p₀⁻¹ * z, hmem'⟩ : H)⁻¹ * h' ∈ ballΩ Ω A 1 := by
                rw [hmul]
                exact Finset.mem_image.mpr ⟨h', hsym, rfl⟩
              exact this
            refine Finset.mem_biUnion.mpr ⟨z, hzVP, Finset.mem_image.mpr ⟨_, hshift, ?_⟩⟩
            simp only [Subgroup.coe_mul, Subgroup.coe_inv]
            group
  obtain ⟨FRb, ERb, hFcard, hEcard, hinvRb⟩ := hind Rb
  refine ⟨FRb ∪ ERb, (Finset.card_union_le FRb ERb).trans (by omega), ?_⟩
  intro v hvcomm hvdist
  rcases hinvRb v hvcomm hvdist with hvE | hvF
  · exact Finset.mem_union_right _ hvE
  · have htake : (lgeod v).take Rb = lgeod v :=
      List.take_of_length_le (by rw [hlgeod_len v]; exact hvdist)
    rw [htake, hlgeod_ev v] at hvF
    exact Finset.mem_union_left _ hvF

/-! SubH2: Fineness of Coned-Off Graph `Γ̂` and Bounded Orbit Dichotomy -/

section SubH2

abbrev ConeV (G : Type) [Group G] (H : Subgroup G) := G ⊕ (G ⧸ H)

def ConeAdj (H : Subgroup G) (X : Fin m → G) : ConeV G H → ConeV G H → Prop
  | Sum.inl g₁, Sum.inl g₂ => ∃ i : Fin m, g₂ = g₁ * X i ∨ g₂ = g₁ * (X i)⁻¹
  | Sum.inl g, Sum.inr c => (g : G ⧸ H) = c
  | Sum.inr c, Sum.inl g => (g : G ⧸ H) = c
  | Sum.inr _, Sum.inr _ => False

lemma coneAdj_symm {X : Fin m → G} {u v : ConeV G H} (h : ConeAdj H X u v) :
    ConeAdj H X v u := by
  rcases u with g₁ | c₁ <;> rcases v with g₂ | c₂
  · obtain ⟨i, rfl | rfl⟩ := h
    · exact ⟨i, Or.inr (by group)⟩
    · exact ⟨i, Or.inl (by group)⟩
  · exact h
  · exact h
  · exact h

def coneAct (g : G) : ConeV G H → ConeV G H
  | Sum.inl x => Sum.inl (g * x)
  | Sum.inr c => Sum.inr (g • c)

lemma coneAct_mul (g₁ g₂ : G) (v : ConeV G H) :
    coneAct (H := H) (g₁ * g₂) v = coneAct g₁ (coneAct g₂ v) := by
  rcases v with x | c
  · simp [coneAct, mul_assoc]
  · simp [coneAct, mul_smul]

lemma coneAct_one (v : ConeV G H) : coneAct (H := H) 1 v = v := by
  rcases v with x | c <;> simp [coneAct]

lemma coneAct_inj (g : G) : Function.Injective (coneAct (H := H) g) := by
  intro u v huv
  have h := congrArg (coneAct g⁻¹) huv
  rwa [← coneAct_mul, ← coneAct_mul, inv_mul_cancel, coneAct_one, coneAct_one] at h

lemma coneAdj_act {X : Fin m → G} (g : G) {u v : ConeV G H} (h : ConeAdj H X u v) :
    ConeAdj H X (coneAct g u) (coneAct g v) := by
  rcases u with g₁ | c₁ <;> rcases v with g₂ | c₂
  · obtain ⟨i, rfl | rfl⟩ := h
    · exact ⟨i, Or.inl (by simp [mul_assoc])⟩
    · exact ⟨i, Or.inr (by simp [mul_assoc])⟩
  · simp only [ConeAdj, coneAct] at h ⊢
    rw [← h]; rfl
  · simp only [ConeAdj, coneAct] at h ⊢
    rw [← h]; rfl
  · exact h

lemma coneAdj_inl_finite (X : Fin m → G) (g : G) :
    {v : ConeV G H | ConeAdj H X (Sum.inl g) v}.Finite := by
  classical
  let S : Finset (ConeV G H) :=
    (Finset.univ.image fun i : Fin m => Sum.inl (g * X i)) ∪
    (Finset.univ.image fun i : Fin m => Sum.inl (g * (X i)⁻¹)) ∪
    {Sum.inr (g : G ⧸ H)}
  refine S.finite_toSet.subset ?_
  intro v hv
  rcases v with g₂ | c
  · obtain ⟨i, rfl | rfl⟩ := hv
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  · rw [← hv]
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self _))

lemma exists_simple_walk_from {V : Type*} {adj : V → V → Prop}
    {w : V} {rest : List V} (hch : (w :: rest).IsChain adj) :
    ∃ Q : List V, Q.IsChain adj ∧ Q.Nodup ∧ Q.length ≤ (w :: rest).length ∧
      Q.head? = some w ∧ Q.getLast? = (w :: rest).getLast? ∧ (∀ x ∈ Q, x ∈ w :: rest) := by
  classical
  suffices ∀ (n : ℕ) (w : V) (rest : List V), rest.length ≤ n → (w :: rest).IsChain adj →
      ∃ Q : List V, Q.IsChain adj ∧ Q.Nodup ∧ Q.length ≤ (w :: rest).length ∧
        Q.head? = some w ∧ Q.getLast? = (w :: rest).getLast? ∧ (∀ x ∈ Q, x ∈ w :: rest) from
    this rest.length w rest le_rfl hch
  intro n
  induction n with
  | zero =>
    intro w rest hlen _
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨[w], List.isChain_singleton _, List.nodup_singleton _, le_rfl, rfl, rfl, fun _ h => h⟩
  | succ n ih =>
    intro w rest hlen hch
    by_cases hw : w ∈ rest
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hw
      have hch2 : (w :: l₂).IsChain adj := (List.isChain_append.mp (List.isChain_cons.mp hch).2).2.1
      have hlen2 : l₂.length ≤ n := by simp at hlen; omega
      obtain ⟨Q, hQch, hQnd, hQlen, hQhd, hQlst, hQsub⟩ := ih w l₂ hlen2 hch2
      refine ⟨Q, hQch, hQnd, hQlen.trans (by simp; omega), hQhd, ?_, ?_⟩
      · rw [hQlst, ← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      · intro x hx
        have := hQsub x hx
        simp only [List.mem_cons, List.mem_append] at this ⊢
        rcases this with rfl | hx2
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hx2))
    · cases rest with
      | nil =>
        exact ⟨[w], List.isChain_singleton _, List.nodup_singleton _, le_rfl, rfl, rfl, fun _ h => h⟩
      | cons u tl2 =>
        have ⟨hwu, htl2⟩ := List.isChain_cons_cons.mp hch
        have hlen2 : tl2.length ≤ n := by simp at hlen; omega
        obtain ⟨Q, hQch, hQnd, hQlen, hQhd, hQlst, hQsub⟩ := ih u tl2 hlen2 htl2
        have hwQ : w ∉ Q := fun h => hw (hQsub w h)
        refine ⟨w :: Q, ?_, List.nodup_cons.mpr ⟨hwQ, hQnd⟩, by simp; omega, rfl, ?_, ?_⟩
        · rcases Q with _ | ⟨q₀, qtl⟩
          · simp at hQhd
          · have hq0 : q₀ = u := by simpa using hQhd
            subst q₀
            exact List.isChain_cons_cons.mpr ⟨hwu, hQch⟩
        · rcases Q with _ | ⟨q₀, qtl⟩
          · simp at hQhd
          · simp only [List.getLast?_cons_cons] at hQlst ⊢
            rw [hQlst]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxQ
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hQsub x hxQ)

lemma exists_simple_walk_preserving_first_edge {V : Type*} {adj : V → V → Prop}
    {v₀ v₁ : V} {tl : List V}
    (hchain : (v₀ :: v₁ :: tl).IsChain adj) (hnot : v₀ ∉ v₁ :: tl) :
    ∃ P : List V, P.IsChain adj ∧ P.Nodup ∧ P.length ≤ (v₀ :: v₁ :: tl).length ∧
      (∃ rest, P = v₀ :: v₁ :: rest) ∧ P.getLast? = (v₀ :: v₁ :: tl).getLast? := by
  have ⟨hv01, htl_ch⟩ := List.isChain_cons_cons.mp hchain
  obtain ⟨Q, hQch, hQnd, hQlen, hQhd, hQlst, hQsub⟩ := exists_simple_walk_from htl_ch
  have hv0Q : v₀ ∉ Q := fun h => hnot (hQsub v₀ h)
  rcases Q with _ | ⟨q₀, qtl⟩
  · simp at hQhd
  have hq0 : q₀ = v₁ := by simpa using hQhd
  subst q₀
  refine ⟨v₀ :: v₁ :: qtl, List.isChain_cons_cons.mpr ⟨hv01, hQch⟩,
    List.nodup_cons.mpr ⟨hv0Q, hQnd⟩, by simp at hQlen ⊢; omega, ⟨qtl, rfl⟩, ?_⟩
  simp only [List.getLast?_cons_cons]
  rw [hQlst]

def SimplePaths {V : Type*} (adj : V → V → Prop) (a b : V) (N : ℕ) : Set (List V) :=
  {P : List V | P.length ≤ N ∧ P.IsChain adj ∧ P.Nodup ∧ P.head? = some a ∧ P.getLast? = some b}

lemma two_vertex_finite_of_edge_finite {V : Type*} {adj : V → V → Prop}
    (hsymm : ∀ {u v}, adj u v → adj v u)
    (hedge : ∀ a b : V, adj a b → ∀ N : ℕ, (SimplePaths adj a b N).Finite)
    {L : List V} (hLch : L.IsChain adj) {a b : V} (ha : L.head? = some a) (hb : L.getLast? = some b) :
    ∀ N : ℕ, (SimplePaths adj a b N).Finite := by
  classical
  induction L generalizing a with
  | nil => simp at ha
  | cons x tl ih =>
    have hx : x = a := by simpa using ha
    subst x
    cases tl with
    | nil =>
      have hab : a = b := by simpa using hb
      subst b
      intro N
      refine (Set.finite_singleton [a]).subset ?_
      intro P hP
      rcases P with _ | ⟨p₀, ptl⟩
      · simp [SimplePaths] at hP
      have hp0 : p₀ = a := by simpa [SimplePaths] using hP.2.2.2.1
      subst p₀
      cases ptl with
      | nil => rfl
      | cons p₁ ptl2 =>
        exfalso
        have hlast := hP.2.2.2.2
        have ha_mem : a ∈ p₁ :: ptl2 := by
          have hmem : a ∈ (p₁ :: ptl2).getLast? := by simpa using hlast
          exact List.mem_of_mem_getLast? hmem
        exact (List.nodup_cons.mp hP.2.2.1).1 ha_mem
    | cons c rest =>
      have ⟨hac, hrest⟩ := List.isChain_cons_cons.mp hLch
      have hb' : (c :: rest).getLast? = some b := by simpa using hb
      have ih_c : ∀ M, (SimplePaths adj c b M).Finite := ih hrest rfl hb'
      intro N
      let S1 : Set (List V) := (fun p : List V × List V => p.1 ++ p.2.tail) ''
        (SimplePaths adj a c N ×ˢ SimplePaths adj c b N)
      let S2 : Set (List V) := List.tail '' SimplePaths adj c b (N + 1)
      have hfin : (S1 ∪ S2).Finite :=
        (((hedge a c hac N).prod (ih_c N)).image _).union ((ih_c (N + 1)).image _)
      refine hfin.subset ?_
      intro P hP
      by_cases hc : c ∈ P
      · left
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
        refine ⟨(l₁ ++ [c], c :: l₂), ⟨?_, ?_⟩, by simp⟩
        · refine ⟨by have hlen := hP.1; simp at hlen ⊢; omega, ?_, ?_, ?_, by simp⟩
          · have hsp := List.isChain_append.mp hP.2.1
            refine hsp.1.append (List.isChain_singleton _) ?_
            intro u hu v hv
            have hv' : v = c := (by simpa using hv : c = v).symm
            rw [hv']
            exact hsp.2.2 u hu c (by simp)
          · have hnd := hP.2.2.1
            rw [List.nodup_append] at hnd
            rw [List.nodup_append]
            refine ⟨hnd.1, List.nodup_singleton _, fun u hu v hv => ?_⟩
            have hv' : v = c := by simpa using hv
            rw [hv']
            exact hnd.2.2 u hu c (List.mem_cons_self ..)
          · have hhd := hP.2.2.2.1
            cases l₁ <;> simpa using hhd
        · refine ⟨by have hlen := hP.1; simp at hlen ⊢; omega, (List.isChain_append.mp hP.2.1).2.1,
            (List.nodup_append.mp hP.2.2.1).2.1, rfl, ?_⟩
          have hlst := hP.2.2.2.2
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c l₂)] at hlst
          exact hlst
      · right
        refine ⟨c :: P, ?_, rfl⟩
        refine ⟨by simp; exact hP.1, ?_, List.nodup_cons.mpr ⟨hc, hP.2.2.1⟩, rfl, ?_⟩
        · rcases P with _ | ⟨p₀, ptl⟩
          · simp [SimplePaths] at hP
          have hp0 : p₀ = a := by simpa [SimplePaths] using hP.2.2.2.1
          subst p₀
          exact List.isChain_cons_cons.mpr ⟨hsymm hac, hP.2.1⟩
        · rcases P with _ | ⟨p₀, ptl⟩
          · simp [SimplePaths] at hP
          simpa using hP.2.2.2.2

lemma wordCoc_shift (X : Fin m → G) (rep₀ : G) (f : H → ℤ) (g₁ g : G)
    (l : List ((Fin m ⊕ H) × Bool)) :
    wordCoc X (g₁ * rep₀) f (g₁ * g) l = wordCoc X rep₀ f g l := by
  induction l generalizing g with
  | nil => simp [wordCoc]
  | cons a tl ih =>
    simp only [wordCoc]
    have hstep : letterCoc (g₁ * rep₀) f (g₁ * g) a = letterCoc rep₀ f g a := by
      rcases a with ⟨i | h, b⟩
      · rfl
      · simp only [letterCoc]
        have heq : (g₁ * rep₀)⁻¹ * (g₁ * g) = rep₀⁻¹ * g := by group
        simp only [heq]
    rw [hstep, mul_assoc, ih (g * evalLetter X a)]

lemma single_H_step_in_ballΩ [DecidableEq H]
    (X : Fin m → G) (Ω : Finset H) (M_R C : ℕ)
    (hCoc : ∀ (rep₀ : G) (f : H → ℤ),
      (∀ x : H, ∀ ω ∈ Ω, |f (x * ω) - f x| ≤ 1 ∧ |f (x * ω⁻¹) - f x| ≤ 1) →
      ∀ (l : List ((Fin m ⊕ H) × Bool)), evalWord X l = 1 →
        |wordCoc X rep₀ f 1 l| ≤ (M_R * C * l.length : ℕ))
    (g₁ : G) (L : List ((Fin m ⊕ H) × Bool)) (hL1 : evalWord X L = 1)
    {Mlen i : ℕ} (hMlen : L.length ≤ Mlen) (hi : i < L.length)
    (h : H) (hLi : L[i] = (Sum.inr h, true))
    (huniq : ∀ (j : ℕ) (hj : j < L.length) (h' : H) (b' : Bool), j ≠ i → L[j] = (Sum.inr h', b') →
      ((g₁ * evalWord X (L.take j) : G) : G ⧸ H) ≠ ((g₁ * evalWord X (L.take i) : G) : G ⧸ H)) :
    h ∈ ballΩ Ω (M_R * C * Mlen) 1 := by
  set A := M_R * C * Mlen
  set u := g₁ * evalWord X (L.take i)
  have hbd0 := hCoc (g₁⁻¹ * u) (fTrunc Ω 1 A) (fun a ω hω => fTrunc_lipschitz Ω 1 A a hω) L hL1
  have hsh : wordCoc X u (fTrunc Ω 1 A) g₁ L = wordCoc X (g₁⁻¹ * u) (fTrunc Ω 1 A) 1 L := by
    have := wordCoc_shift X (g₁⁻¹ * u) (fTrunc Ω 1 A) g₁ 1 L
    simpa [mul_assoc] using this
  rw [← hsh] at hbd0
  have hsplit : L = L.take i ++ [L[i]] ++ L.drop (i + 1) := by
    have h1 := List.take_append_drop i L
    have h2 : L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  have hno_left : ∀ (j : ℕ) (hj : j < (L.take i).length) (h' : H) (b' : Bool),
      (L.take i)[j] = (Sum.inr h', b') → u⁻¹ * (g₁ * evalWord X ((L.take i).take j)) ∉ H := by
    intro j hj h' b' hget hmem
    have hji : j < i := by simp only [List.length_take] at hj; omega
    have htk : (L.take i).take j = L.take j := by rw [List.take_take, Nat.min_eq_left hji.le]
    rw [htk] at hmem
    have hLj : L[j] = (Sum.inr h', b') := by simpa [List.getElem_take] using hget
    apply huniq j (by omega) h' b' (by omega) hLj
    exact (QuotientGroup.eq).mpr (by simpa [u] using Subgroup.inv_mem H hmem)
  have hno_right : ∀ (j : ℕ) (hj : j < (L.drop (i + 1)).length) (h' : H) (b' : Bool),
      (L.drop (i + 1))[j] = (Sum.inr h', b') →
      u⁻¹ * (u * (h : G) * evalWord X ((L.drop (i + 1)).take j)) ∉ H := by
    intro j hj h' b' hget hmem
    set k := i + 1 + j
    have hk : k < L.length := by simp only [List.length_drop] at hj; omega
    have hLk : L[k] = (Sum.inr h', b') := by rw [List.getElem_drop] at hget; exact hget
    have happ : ∀ a b : List ((Fin m ⊕ H) × Bool), evalWord X (a ++ b) = evalWord X a * evalWord X b :=
      fun a b => by simp [evalWord, List.prod_append]
    have htk : L.take k = L.take (i + 1) ++ (L.drop (i + 1)).take j := by
      have h1 : L.take k = (L.take k).take (i + 1) ++ (L.take k).drop (i + 1) :=
        (List.take_append_drop (i + 1) _).symm
      rw [List.take_take, Nat.min_eq_left (by omega : i + 1 ≤ k), List.drop_take] at h1
      have hsub : k - (i + 1) = j := by omega
      rwa [hsub] at h1
    have htk1 : L.take (i + 1) = L.take i ++ [L[i]] := List.take_succ_eq_append_getElem hi
    have hev_k : g₁ * evalWord X (L.take k) = u * (h : G) * evalWord X ((L.drop (i + 1)).take j) := by
      rw [htk, happ, htk1, happ, hLi]
      simp [u, evalWord, evalLetter, mul_assoc]
    rw [← hev_k] at hmem
    apply huniq k hk h' b' (by omega) hLk
    exact (QuotientGroup.eq).mpr (by simpa [u] using Subgroup.inv_mem H hmem)
  have hcoc_eq : wordCoc X u (fTrunc Ω 1 A) g₁ L = fTrunc Ω 1 A h := by
    conv_lhs => rw [hsplit]
    rw [wordCoc_append, wordCoc_append]
    rw [wordCoc_eq_zero_of_no_H_coset X u (fTrunc Ω 1 A) g₁ (L.take i) hno_left]
    have hmid : wordCoc X u (fTrunc Ω 1 A) u [L[i]] = fTrunc Ω 1 A h := by
      rw [hLi]
      simp only [wordCoc, letterCoc, add_zero, cond_true]
      have hu1 : u⁻¹ * u ∈ H := by rw [inv_mul_cancel]; exact Subgroup.one_mem H
      rw [dif_pos hu1]
      have hsub : (⟨u⁻¹ * u, hu1⟩ : H) = 1 := by ext; simp
      rw [hsub, one_mul, fTrunc_self, sub_zero]
    have happ : ∀ a b : List ((Fin m ⊕ H) × Bool), evalWord X (a ++ b) = evalWord X a * evalWord X b :=
      fun a b => by simp [evalWord, List.prod_append]
    have hev_mid : g₁ * evalWord X (L.take i ++ [L[i]]) = u * (h : G) := by
      rw [happ, hLi]; simp [u, evalWord, evalLetter, mul_assoc]
    change 0 + wordCoc X u (fTrunc Ω 1 A) u [L[i]] +
      wordCoc X u (fTrunc Ω 1 A) (g₁ * evalWord X (L.take i ++ [L[i]])) (L.drop (i + 1)) = _
    rw [hmid, hev_mid, wordCoc_eq_zero_of_no_H_coset X u (fTrunc Ω 1 A) (u * (h : G)) (L.drop (i + 1)) hno_right]
    omega
  rw [hcoc_eq] at hbd0
  have hleA : |fTrunc Ω 1 A h| ≤ (A : ℤ) :=
    hbd0.trans (by exact_mod_cast Nat.mul_le_mul_left (M_R * C) hMlen)
  by_contra hnot
  rw [fTrunc_of_not_mem Ω 1 A hnot] at hleA
  rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (A + 1 : ℤ))] at hleA
  omega

lemma exists_word_of_coneWalk (X : Fin m → G) :
    ∀ (n : ℕ) (P : List (ConeV G H)) (g₁ g₂ : G),
      P.length ≤ n → P.IsChain (ConeAdj H X) → P.Nodup →
      P.head? = some (Sum.inl g₁) → P.getLast? = some (Sum.inl g₂) →
      ∃ l : List ((Fin m ⊕ H) × Bool),
        l.length ≤ P.length ∧ g₁ * evalWord X l = g₂ ∧
        (∀ (i : ℕ) (hi : i < l.length) (h : H) (b : Bool), l[i] = (Sum.inr h, b) →
          b = true ∧ Sum.inr ((g₁ * evalWord X (l.take i) : G) : G ⧸ H) ∈ P ∧
          ∀ (j : ℕ) (hj : j < l.length) (h' : H) (b' : Bool), j ≠ i → l[j] = (Sum.inr h', b') →
            ((g₁ * evalWord X (l.take j) : G) : G ⧸ H) ≠ ((g₁ * evalWord X (l.take i) : G) : G ⧸ H)) ∧
        (∀ (u v : G) (c : G ⧸ H) (p₁ p₂ : List (ConeV G H)),
          P = p₁ ++ [Sum.inl u, Sum.inr c, Sum.inl v] ++ p₂ →
          ∃ (i : ℕ) (hi : i < l.length) (h : H), l[i] = (Sum.inr h, true) ∧
            g₁ * evalWord X (l.take i) = u ∧ u * (h : G) = v) := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hlen _ _ hhd _
    obtain rfl : P = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    simp at hhd
  | succ n ih =>
    intro P g₁ g₂ hlen hch hnd hhd hlst
    rcases P with _ | ⟨v₀, rest⟩
    · simp at hhd
    have hv0 : v₀ = Sum.inl g₁ := by simpa using hhd
    subst v₀
    rcases rest with _ | ⟨v₁, rest1⟩
    · have hg : g₁ = g₂ := by simpa using hlst
      subst g₂
      refine ⟨[], by simp, by simp [evalWord], ?_, ?_⟩
      · intro i hi; simp at hi
      · intro u v c p₁ p₂ heq
        have := congrArg List.length heq; simp at this; omega
    · have ⟨h01, hrest_ch⟩ := List.isChain_cons_cons.mp hch
      have ⟨hv0_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases v₁ with g' | c₀
      · -- X-step: `inl g₁ → inl g'`
        obtain ⟨idx, hdir⟩ := h01
        let bstep : Bool := by
          classical exact if g' = g₁ * X idx then true else false
        have hbstep : g₁ * evalLetter (H := H) X (Sum.inl idx, bstep) = g' := by
          classical
          dsimp only [bstep]
          split_ifs with h
          · simp [evalLetter, h]
          · rcases hdir with h1 | h2
            · exact False.elim (h h1)
            · simp [evalLetter, h2]
        have hlst' : (Sum.inl g' :: rest1).getLast? = some (Sum.inl g₂) := by simpa using hlst
        obtain ⟨lr, hlr_len, hlr_ev, hlr_H, hlr_sub⟩ :=
          ih (Sum.inl g' :: rest1) g' g₂ (by simp at hlen ⊢; omega) hrest_ch hrest_nd rfl hlst'
        refine ⟨(Sum.inl idx, bstep) :: lr, by simp at hlr_len ⊢; omega, ?_, ?_, ?_⟩
        · simp only [evalWord, List.map_cons, List.prod_cons, ← mul_assoc, hbstep]; exact hlr_ev
        · intro i hi h b hget
          cases i with
          | zero => simp at hget
          | succ i' =>
            have hi' : i' < lr.length := by simp at hi; omega
            have hget' : lr[i'] = (Sum.inr h, b) := hget
            obtain ⟨hb, hmem, hdist⟩ := hlr_H i' hi' h b hget'
            have hev_i : g₁ * evalWord X (((Sum.inl idx, bstep) :: lr).take (i' + 1)) =
                g' * evalWord X (lr.take i') := by
              simp only [List.take_succ_cons, evalWord, List.map_cons, List.prod_cons, ← mul_assoc, hbstep]
            refine ⟨hb, ?_, ?_⟩
            · rw [hev_i]; exact List.mem_cons_of_mem _ hmem
            · intro j hj h' b' hne hjget
              cases j with
              | zero => simp at hjget
              | succ j' =>
                have hev_j : g₁ * evalWord X (((Sum.inl idx, bstep) :: lr).take (j' + 1)) =
                    g' * evalWord X (lr.take j') := by
                  simp only [List.take_succ_cons, evalWord, List.map_cons, List.prod_cons, ← mul_assoc, hbstep]
                rw [hev_i, hev_j]
                exact hdist j' (by simp at hj; omega) h' b' (by omega) hjget
        · intro u v c p₁ p₂ heq
          cases p₁ with
          | nil => simp at heq
          | cons p0 p1' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨_, htail⟩ := heq
            obtain ⟨i', hi', h, hget', hev', huv⟩ := hlr_sub u v c p1' p₂ htail
            refine ⟨i' + 1, by simp; omega, h, hget', ?_, huv⟩
            simp only [List.take_succ_cons, evalWord, List.map_cons, List.prod_cons, ← mul_assoc, hbstep]
            exact hev'
      · -- H-step: `inl g₁ → inr c₀ → inl g' :: rest2`
        rcases rest1 with _ | ⟨v₂, rest2⟩
        · simp at hlst
        have ⟨h12, hrest2_ch⟩ := List.isChain_cons_cons.mp hrest_ch
        have ⟨hc0_not, hrest2_nd⟩ := List.nodup_cons.mp hrest_nd
        rcases v₂ with g' | c₁
        · have hc1 : (g₁ : G ⧸ H) = c₀ := h01
          have hc2 : (g' : G ⧸ H) = c₀ := h12
          have hmemH : g₁⁻¹ * g' ∈ H := (QuotientGroup.eq).mp (hc1.trans hc2.symm)
          let h₀ : H := ⟨g₁⁻¹ * g', hmemH⟩
          have hh0 : g₁ * (h₀ : G) = g' := by simp [h₀]
          have hlst' : (Sum.inl g' :: rest2).getLast? = some (Sum.inl g₂) := by simpa using hlst
          obtain ⟨lr, hlr_len, hlr_ev, hlr_H, hlr_sub⟩ :=
            ih (Sum.inl g' :: rest2) g' g₂ (by simp at hlen ⊢; omega) hrest2_ch hrest2_nd rfl hlst'
          refine ⟨(Sum.inr h₀, true) :: lr, by simp at hlr_len ⊢; omega, ?_, ?_, ?_⟩
          · simp only [evalWord, List.map_cons, List.prod_cons, evalLetter, Sum.elim_inr, cond_true,
              ← mul_assoc, hh0]
            exact hlr_ev
          · intro i hi h b hget
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, Prod.mk.injEq, Sum.inr.injEq] at hget
              refine ⟨hget.2.symm, ?_, ?_⟩
              · simp only [List.take_zero, evalWord, List.map_nil, List.prod_nil, mul_one, hc1]
                exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              · intro j hj h' b' hne hjget
                cases j with
                | zero => exact False.elim (hne rfl)
                | succ j' =>
                  have hev_j : g₁ * evalWord X (((Sum.inr h₀, true) :: lr).take (j' + 1)) =
                      g' * evalWord X (lr.take j') := by
                    simp only [List.take_succ_cons, evalWord, List.map_cons, List.prod_cons,
                      evalLetter, Sum.elim_inr, cond_true, ← mul_assoc, hh0]
                  have hev_0 : g₁ * evalWord X (((Sum.inr h₀, true) :: lr).take 0) = g₁ := by
                    simp [evalWord]
                  rw [hev_j, hev_0, hc1]
                  have hmem_j := (hlr_H j' (by simp at hj; omega) h' b' hjget).2.1
                  intro heq_c
                  rw [heq_c] at hmem_j
                  exact hc0_not hmem_j
            | succ i' =>
              have hi' : i' < lr.length := by simp at hi; omega
              obtain ⟨hb, hmem, hdist⟩ := hlr_H i' hi' h b hget
              have hev_i : g₁ * evalWord X (((Sum.inr h₀, true) :: lr).take (i' + 1)) =
                  g' * evalWord X (lr.take i') := by
                simp only [List.take_succ_cons, evalWord, List.map_cons, List.prod_cons,
                  evalLetter, Sum.elim_inr, cond_true, ← mul_assoc, hh0]
              refine ⟨hb, ?_, ?_⟩
              · rw [hev_i]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
              · intro j hj h' b' hne hjget
                cases j with
                | zero =>
                  have hev_0 : g₁ * evalWord X (((Sum.inr h₀, true) :: lr).take 0) = g₁ := by
                    simp [evalWord]
                  rw [hev_i, hev_0, hc1]
                  intro heq_c
                  rw [← heq_c] at hmem
                  exact hc0_not hmem
                | succ j' =>
                  have hev_j : g₁ * evalWord X (((Sum.inr h₀, true) :: lr).take (j' + 1)) =
                      g' * evalWord X (lr.take j') := by
                    simp only [List.take_succ_cons, evalWord, List.map_cons, List.prod_cons,
                      evalLetter, Sum.elim_inr, cond_true, ← mul_assoc, hh0]
                  rw [hev_i, hev_j]
                  exact hdist j' (by simp at hj; omega) h' b' (by omega) hjget
          · intro u v c p₁ p₂ heq
            cases p₁ with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq, Sum.inl.injEq,
                Sum.inr.injEq] at heq
              obtain ⟨rfl, rfl, rfl, _⟩ := heq
              exact ⟨0, Nat.zero_lt_succ _, h₀, rfl, by simp [evalWord], hh0⟩
            | cons p0 p1' =>
              cases p1' with
              | nil => simp at heq
              | cons p1 p1'' =>
                simp only [List.cons_append, List.cons.injEq] at heq
                obtain ⟨_, _, htail⟩ := heq
                obtain ⟨i', hi', h, hget', hev', huv⟩ := hlr_sub u v c p1'' p₂ htail
                refine ⟨i' + 1, by simp; omega, h, hget', ?_, huv⟩
                simp only [List.take_succ_cons, evalWord, List.map_cons, List.prod_cons,
                  evalLetter, Sum.elim_inr, cond_true, ← mul_assoc, hh0]
                exact hev'
        · exact False.elim h12

lemma finite_bounded_BWalks (X : Fin m → G) (Bfin : Finset H) :
    ∀ (k : ℕ) (g₁ : G),
      {P : List (ConeV G H) | P.length ≤ k ∧ P.IsChain (ConeAdj H X) ∧ P.head? = some (Sum.inl g₁) ∧
        ∀ (u v : G) (c : G ⧸ H) (p₁ p₂ : List (ConeV G H)),
          P = p₁ ++ [Sum.inl u, Sum.inr c, Sum.inl v] ++ p₂ → ∃ h ∈ Bfin, v = u * (h : G)}.Finite := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g₁
    cases k with
    | zero =>
      refine (Set.finite_empty).subset ?_
      intro P hP
      obtain rfl : P = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hP.1)
      simp at hP
    | succ k' =>
      let xNbrs : Finset G :=
        (Finset.univ.image fun i : Fin m => g₁ * X i) ∪
        (Finset.univ.image fun i : Fin m => g₁ * (X i)⁻¹)
      let S1 : Set (List (ConeV G H)) := {[Sum.inl g₁], [Sum.inl g₁, Sum.inr (g₁ : G ⧸ H)]}
      let S2 : Set (List (ConeV G H)) :=
        ⋃ g₂ ∈ (xNbrs : Set G), (fun Q => Sum.inl g₁ :: Q) ''
          {Q | Q.length ≤ k' ∧ Q.IsChain (ConeAdj H X) ∧ Q.head? = some (Sum.inl g₂) ∧
            ∀ u v c p₁ p₂, Q = p₁ ++ [Sum.inl u, Sum.inr c, Sum.inl v] ++ p₂ → ∃ h ∈ Bfin, v = u * (h : G)}
      let S3 : Set (List (ConeV G H)) :=
        ⋃ h ∈ (Bfin : Set H), (fun Q => Sum.inl g₁ :: Sum.inr (g₁ : G ⧸ H) :: Q) ''
          {Q | Q.length ≤ k' ∧ Q.IsChain (ConeAdj H X) ∧ Q.head? = some (Sum.inl (g₁ * (h : G))) ∧
            ∀ u v c p₁ p₂, Q = p₁ ++ [Sum.inl u, Sum.inr c, Sum.inl v] ++ p₂ → ∃ h' ∈ Bfin, v = u * (h' : G)}
      have hfin1 : S1.Finite := Set.toFinite S1
      have hfin2 : S2.Finite :=
        xNbrs.finite_toSet.biUnion fun g₂ _ => (ih k' (Nat.lt_succ_self k') g₂).image _
      have hfin3 : S3.Finite :=
        Bfin.finite_toSet.biUnion fun h _ => (ih k' (Nat.lt_succ_self k') (g₁ * (h : G))).image _
      refine ((hfin1.union hfin2).union hfin3).subset ?_
      intro P ⟨hlen, hch, hhd, hB⟩
      rcases P with _ | ⟨v₀, rest⟩
      · simp at hhd
      have hv0 : v₀ = Sum.inl g₁ := by simpa using hhd
      subst v₀
      rcases rest with _ | ⟨v₁, rest1⟩
      · exact Or.inl (Or.inl (Or.inl rfl))
      have ⟨h01, hrest_ch⟩ := List.isChain_cons_cons.mp hch
      rcases v₁ with g₂ | c₀
      · left; right
        have hg₂ : g₂ ∈ xNbrs := by
          obtain ⟨i, rfl | rfl⟩ := h01
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        refine Set.mem_iUnion₂.mpr ⟨g₂, hg₂, Sum.inl g₂ :: rest1, ⟨by simp at hlen ⊢; omega, hrest_ch, rfl, ?_⟩, rfl⟩
        intro u v c p₁ p₂ heq
        exact hB u v c (Sum.inl g₁ :: p₁) p₂ (by simp [heq])
      · have hc0 : (g₁ : G ⧸ H) = c₀ := h01
        subst hc0
        rcases rest1 with _ | ⟨v₂, rest2⟩
        · exact Or.inl (Or.inl (Or.inr rfl))
        have ⟨h12, hrest2_ch⟩ := List.isChain_cons_cons.mp hrest_ch
        rcases v₂ with g₂ | c₁
        · right
          obtain ⟨h, hhB, rfl⟩ := hB g₁ g₂ (g₁ : G ⧸ H) [] rest2 (by simp)
          refine Set.mem_iUnion₂.mpr ⟨h, hhB, Sum.inl (g₁ * (h : G)) :: rest2,
            ⟨by simp at hlen ⊢; omega, hrest2_ch, rfl, ?_⟩, rfl⟩
          intro u v c p₁ p₂ heq
          exact hB u v c (Sum.inl g₁ :: Sum.inr (g₁ : G ⧸ H) :: p₁) p₂ (by simp [heq])
        · exact False.elim h12

lemma cone_edge_fineness
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hRH : RHData G H m X R C) :
    ∀ a b : ConeV G H, ConeAdj H X a b → ∀ N : ℕ, (SimplePaths (ConeAdj H X) a b N).Finite := by
  classical
  obtain ⟨Ω, M_R, hCoc⟩ := extract_omega_MR X R C hRH
  have hrev : ∀ a b N, (SimplePaths (ConeAdj H X) b a N).Finite → (SimplePaths (ConeAdj H X) a b N).Finite := by
    intro a b N hfin
    refine (hfin.image List.reverse).subset ?_
    intro P hP
    refine ⟨P.reverse, ⟨by simpa using hP.1, ?_, List.nodup_reverse.mpr hP.2.2.1, ?_, ?_⟩, List.reverse_reverse P⟩
    · exact List.isChain_reverse.mpr (hP.2.1.imp fun _ _ h => coneAdj_symm h)
    · rw [List.head?_reverse]; exact hP.2.2.2.2
    · rw [List.getLast?_reverse]; exact hP.2.2.2.1
  have hinl : ∀ (g₁ : G) (b : ConeV G H), ConeAdj H X (Sum.inl g₁) b →
      ∀ N : ℕ, (SimplePaths (ConeAdj H X) (Sum.inl g₁) b N).Finite := by
    intro g₁ b hadj N
    let Bfin : Finset H := ballΩ Ω (M_R * C * (N + 1)) 1
    refine (finite_bounded_BWalks X Bfin N g₁).subset ?_
    intro P ⟨hlen, hch, hnd, hhd, hlst⟩
    refine ⟨hlen, hch, hhd, ?_⟩
    intro u v c p₁ p₂ heq
    rcases b with g₂ | c_end
    · obtain ⟨l, hllen, hlev, hlH, hlsub⟩ :=
        exists_word_of_coneWalk X P.length P g₁ g₂ le_rfl hch hnd hhd hlst
      obtain ⟨idx, hdir⟩ := hadj
      let b0 : Bool := if g₂ = g₁ * X idx then true else false
      have hb0 : g₁ * evalLetter (H := H) X (Sum.inl idx, b0) = g₂ := by
        dsimp only [b0]; split_ifs with h
        · simp [evalLetter, h]
        · rcases hdir with h1 | h2
          · exact False.elim (h h1)
          · simp [evalLetter, h2]
      let L := l ++ [(Sum.inl idx, !b0)]
      have hL1 : evalWord X L = 1 := by
        have happ : evalWord X L = evalWord X l * evalLetter (H := H) X (Sum.inl idx, !b0) := by
          simp [L, evalWord, List.prod_append]
        have hinv : evalLetter (H := H) X (Sum.inl idx, !b0) = (evalLetter (H := H) X (Sum.inl idx, b0))⁻¹ := by
          cases b0 <;> simp [evalLetter]
        rw [happ, hinv]
        have h1 : g₁ * (evalWord X l * (evalLetter (H := H) X (Sum.inl idx, b0))⁻¹) = g₁ * 1 := by
          rw [← mul_assoc, hlev, ← hb0]; group
        exact mul_left_cancel h1
      obtain ⟨i, hi, h, hli, hevi, huv⟩ := hlsub u v c p₁ p₂ heq
      refine ⟨h, ?_, huv.symm⟩
      apply single_H_step_in_ballΩ X Ω M_R C hCoc g₁ L hL1 (i := i) (by simp [L]; omega) (by simp [L]; omega) h
        (by dsimp only [L]; rw [List.getElem_append_left hi]; exact hli)
      intro j hj h' b' hne hjget
      have hjl : j < l.length := by
        by_contra hge
        have hjeq : j = l.length := by simp [L] at hj; omega
        subst hjeq
        simp [L] at hjget
      have htk_i : L.take i = l.take i := List.take_append_of_le_length hi.le
      have htk_j : L.take j = l.take j := List.take_append_of_le_length hjl.le
      rw [htk_i, htk_j]
      have hlj : l[j] = (Sum.inr h', b') := by simpa [L, List.getElem_append_left hjl] using hjget
      exact (hlH i hi h true hli).2.2 j hjl h' b' hne hlj
    · -- `b = Sum.inr c_end` with `(g₁ : G ⧸ H) = c_end`
      have hPne : P ≠ [] := by intro h0; subst h0; simp at hhd
      have hPsplit : P = P.dropLast ++ [Sum.inr c_end] := by
        have h1 := List.dropLast_append_getLast hPne
        have h2 : P.getLast hPne = Sum.inr c_end := by
          have := List.getLast?_eq_some_getLast hPne; rw [hlst] at this; exact Option.some.inj this.symm
        rw [h2] at h1; exact h1.symm
      set P0 := P.dropLast
      have hP0_ch : P0.IsChain (ConeAdj H X) := (List.isChain_append.mp (hPsplit ▸ hch)).1
      have hP0_nd : P0.Nodup := (List.nodup_append.mp (hPsplit ▸ hnd)).1
      have hc_not_P0 : Sum.inr c_end ∉ P0 := fun hm =>
        (List.nodup_append.mp (hPsplit ▸ hnd)).2.2 (Sum.inr c_end) hm (Sum.inr c_end) (List.mem_cons_self ..) rfl
      have hP0_ne : P0 ≠ [] := by
        intro h0
        rw [h0, List.nil_append] at hPsplit
        rw [hPsplit] at hhd; simp at hhd
      have hP0_hd : P0.head? = some (Sum.inl g₁) := by
        rw [hPsplit, List.head?_append_of_ne_nil _ hP0_ne] at hhd; exact hhd
      have hP0_last_adj : ConeAdj H X (P0.getLast hP0_ne) (Sum.inr c_end) := by
        have hsp := List.isChain_append.mp (hPsplit ▸ hch)
        exact hsp.2.2 (P0.getLast hP0_ne) (List.getLast?_eq_some_getLast hP0_ne)
          (Sum.inr c_end) rfl
      rcases hlast_eq : P0.getLast hP0_ne with g₂ | c₂
      · have hP0_lst : P0.getLast? = some (Sum.inl g₂) := by
          rw [List.getLast?_eq_some_getLast hP0_ne, hlast_eq]
        have hg2c : (g₂ : G ⧸ H) = c_end := by rwa [hlast_eq] at hP0_last_adj
        have hg1c : (g₁ : G ⧸ H) = c_end := hadj
        have hcloseH : g₂⁻¹ * g₁ ∈ H := (QuotientGroup.eq).mp (hg2c.trans hg1c.symm)
        let h_cl : H := ⟨g₂⁻¹ * g₁, hcloseH⟩
        obtain ⟨l, hllen, hlev, hlH, hlsub⟩ :=
          exists_word_of_coneWalk X P0.length P0 g₁ g₂ le_rfl hP0_ch hP0_nd hP0_hd hP0_lst
        -- Show `[inl u, inr c, inl v]` occurs inside `P0` (cannot end at `inr c_end`!)
        have heq_P0 : ∃ p₂', P0 = p₁ ++ [Sum.inl u, Sum.inr c, Sum.inl v] ++ p₂' := by
          have hp2_ne : p₂ ≠ [] := by
            intro h0; subst h0
            have hgl : P.getLast? = some (Sum.inl v) := by
              rw [heq, List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
            rw [hlst] at hgl; simp at hgl
          refine ⟨p₂.dropLast, ?_⟩
          have h1 : P = (p₁ ++ [Sum.inl u, Sum.inr c, Sum.inl v] ++ p₂.dropLast) ++ [p₂.getLast hp2_ne] := by
            rw [heq]; simp only [List.append_assoc, List.dropLast_append_getLast hp2_ne]
          have h2 : (P0 ++ [Sum.inr c_end]).dropLast = P0 := List.dropLast_concat
          rw [← h2, ← hPsplit, h1, List.dropLast_concat]
        obtain ⟨p₂', heq0⟩ := heq_P0
        obtain ⟨i, hi, h, hli, hevi, huv⟩ := hlsub u v c p₁ p₂' heq0
        let L := l ++ [(Sum.inr h_cl, true)]
        have hL1 : evalWord X L = 1 := by
          have happ : evalWord X L = evalWord X l * (h_cl : G) := by
            simp [L, evalWord, List.prod_append, evalLetter]
          rw [happ]
          have h1 : g₁ * (evalWord X l * (h_cl : G)) = g₁ * 1 := by
            rw [← mul_assoc, hlev]; simp [h_cl]
          exact mul_left_cancel h1
        have hP0_len : P0.length < P.length := by rw [hPsplit]; simp
        refine ⟨h, ?_, huv.symm⟩
        apply single_H_step_in_ballΩ X Ω M_R C hCoc g₁ L hL1 (i := i) (by simp [L]; omega) (by simp [L]; omega) h
          (by dsimp only [L]; rw [List.getElem_append_left hi]; exact hli)
        intro j hj h' b' hne hjget
        have htk_i : L.take i = l.take i := List.take_append_of_le_length hi.le
        rw [htk_i]
        by_cases hjl : j < l.length
        · have htk_j : L.take j = l.take j := List.take_append_of_le_length hjl.le
          rw [htk_j]
          have hlj : l[j] = (Sum.inr h', b') := by simpa [L, List.getElem_append_left hjl] using hjget
          exact (hlH i hi h true hli).2.2 j hjl h' b' hne hlj
        · have hjeq : j = l.length := by simp [L] at hj; omega
          subst hjeq
          have htk_j : L.take l.length = l := by simp [L]
          rw [htk_j, hlev, hg2c]
          intro heq_c
          have hmem := (hlH i hi h true hli).2.1
          rw [← heq_c] at hmem
          exact hc_not_P0 hmem
      · rw [hlast_eq] at hP0_last_adj; exact False.elim hP0_last_adj
  intro a b hadj N
  rcases a with g₁ | c₁
  · exact hinl g₁ b hadj N
  · rcases b with g₂ | c₂
    · exact hrev (Sum.inr c₁) (Sum.inl g₂) N (hinl g₂ (Sum.inr c₁) (coneAdj_symm hadj) N)
    · exact False.elim hadj

lemma exists_coneWalk_of_word (X : Fin m → G) (g₁ : G) (l : List ((Fin m ⊕ H) × Bool)) :
    ∃ W : List (ConeV G H), W.IsChain (ConeAdj H X) ∧ W.length ≤ 2 * l.length + 1 ∧
      W.head? = some (Sum.inl g₁) ∧ W.getLast? = some (Sum.inl (g₁ * evalWord X l)) := by
  induction l generalizing g₁ with
  | nil => exact ⟨[Sum.inl g₁], List.isChain_singleton _, by simp, rfl, by simp [evalWord]⟩
  | cons a tl ih =>
    obtain ⟨W, hWch, hWlen, hWhd, hWlst⟩ := ih (g₁ * evalLetter X a)
    rcases W with _ | ⟨w₀, wtl⟩
    · simp at hWhd
    have hw0 : w₀ = Sum.inl (g₁ * evalLetter X a) := by simpa using hWhd
    subst w₀
    have hmul : g₁ * evalWord X (a :: tl) = g₁ * evalLetter X a * evalWord X tl := by
      simp [evalWord, mul_assoc]
    rw [hmul]
    rcases a with ⟨i | h, b⟩
    · refine ⟨Sum.inl g₁ :: Sum.inl (g₁ * evalLetter X (Sum.inl i, b)) :: wtl,
        List.isChain_cons_cons.mpr ⟨?_, hWch⟩, by simp at hWlen ⊢; omega, rfl, by simpa using hWlst⟩
      cases b
      · exact ⟨i, Or.inr (by simp [evalLetter])⟩
      · exact ⟨i, Or.inl (by simp [evalLetter])⟩
    · refine ⟨Sum.inl g₁ :: Sum.inr (g₁ : G ⧸ H) :: Sum.inl (g₁ * evalLetter X (Sum.inr h, b)) :: wtl,
        List.isChain_cons_cons.mpr ⟨rfl, List.isChain_cons_cons.mpr ⟨?_, hWch⟩⟩,
        by simp at hWlen ⊢; omega, rfl, by simpa using hWlst⟩
      change ((g₁ * evalLetter X (Sum.inr h, b) : G) : G ⧸ H) = (g₁ : G ⧸ H)
      apply (QuotientGroup.eq).mpr
      have he : (g₁ * evalLetter X (Sum.inr h, b))⁻¹ * g₁ = (evalLetter X (Sum.inr h, b))⁻¹ := by group
      rw [he]
      cases b
      · simpa [evalLetter] using h.2
      · simpa [evalLetter] using Subgroup.inv_mem H h.2

lemma cone_two_vertex_finite
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hRH : RHData G H m X R C) :
    ∀ a b : ConeV G H, ∀ N : ℕ, (SimplePaths (ConeAdj H X) a b N).Finite := by
  have hsurj := hRH.1
  have hexW : ∀ g : G, ∃ l : List ((Fin m ⊕ H) × Bool), evalWord X l = g := by
    intro g
    obtain ⟨w, rfl⟩ := hsurj g
    obtain ⟨l, rfl⟩ := exists_evalW_coc w
    refine ⟨l, ?_⟩
    simp only [evalW, evalWord, map_list_prod, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨i | h, b⟩ _ <;> cases b <;> simp [evalLetter]
  have hconn : ∀ a b : ConeV G H, ∃ L : List (ConeV G H),
      L.IsChain (ConeAdj H X) ∧ L.head? = some a ∧ L.getLast? = some b := by
    have hinl_conn : ∀ g₁ g₂ : G, ∃ L : List (ConeV G H),
        L.IsChain (ConeAdj H X) ∧ L.head? = some (Sum.inl g₁) ∧ L.getLast? = some (Sum.inl g₂) := by
      intro g₁ g₂
      obtain ⟨l, hl⟩ := hexW (g₁⁻¹ * g₂)
      obtain ⟨W, hWch, _, hWhd, hWlst⟩ := exists_coneWalk_of_word X g₁ l
      rw [hl, mul_inv_cancel_left] at hWlst
      exact ⟨W, hWch, hWhd, hWlst⟩
    have to_inl : ∀ v : ConeV G H, ∃ g : G, ConeAdj H X v (Sum.inl g) ∨ v = Sum.inl g := by
      intro v
      rcases v with g | c
      · exact ⟨g, Or.inr rfl⟩
      · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
        exact ⟨g, Or.inl rfl⟩
    intro a b
    obtain ⟨g₁, hg₁⟩ := to_inl a
    obtain ⟨g₂, hg₂⟩ := to_inl b
    obtain ⟨W, hWch, hWhd, hWlst⟩ := hinl_conn g₁ g₂
    have h1 : ∃ W₁ : List (ConeV G H), W₁.IsChain (ConeAdj H X) ∧
        W₁.head? = some a ∧ W₁.getLast? = some (Sum.inl g₂) := by
      rcases hg₁ with hadj | rfl
      · rcases W with _ | ⟨w₀, wtl⟩
        · simp at hWhd
        have hw0 : w₀ = Sum.inl g₁ := by simpa using hWhd
        subst w₀
        exact ⟨a :: Sum.inl g₁ :: wtl, List.isChain_cons_cons.mpr ⟨hadj, hWch⟩, rfl, by simpa using hWlst⟩
      · exact ⟨W, hWch, hWhd, hWlst⟩
    obtain ⟨W₁, hW1ch, hW1hd, hW1lst⟩ := h1
    rcases hg₂ with hadj | rfl
    · refine ⟨W₁ ++ [b], ?_, ?_, by simp⟩
      · refine hW1ch.append (List.isChain_singleton _) ?_
        intro u hu v hv
        have hu' : u = Sum.inl g₂ := by rw [hW1lst] at hu; exact Option.some.inj hu.symm
        have hv' : v = b := (by simpa using hv : b = v).symm
        rw [hu', hv']; exact coneAdj_symm hadj
      · cases W₁ with
        | nil => simp at hW1hd
        | cons _ _ => simpa using hW1hd
    · exact ⟨W₁, hW1ch, hW1hd, hW1lst⟩
  intro a b N
  obtain ⟨L, hLch, hLhd, hLlst⟩ := hconn a b
  exact two_vertex_finite_of_edge_finite coneAdj_symm (cone_edge_fineness X R C hRH) hLch hLhd hLlst N

theorem subH2_unbounded_orbit
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hTF : TF G) (hRH : RHData G H m X R C)
    (g' : G) (hg'1 : g' ≠ 1) (hg'lox : ∀ h ∈ H, ¬ IsConj g' h) (Rb : ℕ) :
    ∃ k : ℕ, Rb < relDist H X 1 (g' ^ k) := by
  classical
  have htwo := cone_two_vertex_finite X R C hRH
  have hsurj := hRH.1
  have hexW : ∀ g : G, ∃ l : List ((Fin m ⊕ H) × Bool), evalWord X l = g := by
    intro g
    obtain ⟨w, rfl⟩ := hsurj g
    obtain ⟨l, rfl⟩ := exists_evalW_coc w
    refine ⟨l, ?_⟩
    simp only [evalW, evalWord, map_list_prod, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨i | h, b⟩ _ <;> cases b <;> simp [evalLetter]
  have hpow_inj : Function.Injective (fun k : ℕ => g' ^ k) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : g' ^ (j - i) = 1 := by
        have hmul : g' ^ i * g' ^ (j - i) = g' ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]; exact hij.symm
        exact mul_left_cancel hmul
      exact hg'1 (hTF g' (j - i) (by omega) h1)
    · have h1 : g' ^ (i - j) = 1 := by
        have hmul : g' ^ j * g' ^ (i - j) = g' ^ j * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]; exact hij
        exact mul_left_cancel hmul
      exact hg'1 (hTF g' (i - j) (by omega) h1)
  -- No positive power `g'^d` fixes any coset `c : G ⧸ H`
  have hno_fix : ∀ (d : ℕ), d ≠ 0 → ∀ c : G ⧸ H, (g' ^ d) • c ≠ c := by
    intro d hd c hfix
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    have hmem : x⁻¹ * (g' ^ d * x) ∈ H := (QuotientGroup.eq).mp hfix.symm
    let z : G := x⁻¹ * g' * x
    have hz_pow : z ^ d = x⁻¹ * (g' ^ d * x) := by
      have := conj_pow (a := x⁻¹) (b := g') (i := d)
      simpa [z, mul_assoc] using this
    have hzd_mem : z ^ d ∈ H := hz_pow ▸ hmem
    have hzd_ne : z ^ d ≠ 1 := by
      intro h0
      have hz1 : z = 1 := hTF z d hd h0
      apply hg'1
      have := congrArg (fun u => x * u * x⁻¹) hz1
      simpa [z, mul_assoc] using this
    have hconj_zd : z * z ^ d * z⁻¹ ∈ H := by
      have heq : z * z ^ d * z⁻¹ = z ^ d := by rw [← pow_succ', pow_succ, mul_inv_cancel_right]
      rw [heq]; exact hzd_mem
    have hzH : z ∈ H := malnormal_H X R C hTF hRH z ⟨z ^ d, hzd_mem⟩ hzd_ne hconj_zd
    exact hg'lox z hzH (isConj_iff.mpr ⟨x⁻¹, by simp [z]⟩)
  by_contra hbdd
  push Not at hbdd
  -- Build a simple path `P0 k` from `Sum.inl 1` to `Sum.inl (g' ^ k)` of length `≤ 2 * Rb + 1`
  have hexP0 : ∀ k : ℕ, ∃ P : List (ConeV G H),
      P.length ≤ 2 * Rb + 1 ∧ P.IsChain (ConeAdj H X) ∧ P.Nodup ∧
      P.head? = some (Sum.inl 1) ∧ P.getLast? = some (Sum.inl (g' ^ k)) := by
    intro k
    obtain ⟨l, hl⟩ := hexW (g' ^ k)
    obtain ⟨l0, hl0len, hl0ev⟩ :=
      Nat.sInf_mem (show {n | ∃ l, l.length = n ∧ evalWord X l = g' ^ k}.Nonempty from ⟨l.length, l, rfl, hl⟩)
    have hle : l0.length ≤ Rb := by
      have hk := hbdd k
      change relLen H X (1⁻¹ * g' ^ k) ≤ Rb at hk
      rw [inv_one, one_mul] at hk
      change l0.length = relLen H X (g' ^ k) at hl0len
      omega
    obtain ⟨W, hWch, hWlen, hWhd, hWlst⟩ := exists_coneWalk_of_word X 1 l0
    rw [one_mul, hl0ev] at hWlst
    rcases W with _ | ⟨w₀, wtl⟩
    · simp at hWhd
    have hw0 : w₀ = Sum.inl 1 := by simpa using hWhd
    subst w₀
    obtain ⟨Q, hQch, hQnd, hQlen, hQhd, hQlst, _⟩ := exists_simple_walk_from hWch
    exact ⟨Q, by omega, hQch, hQnd, hQhd, hQlst.trans hWlst⟩
  -- Pigeonhole induction: find a coset `c` and infinite set of distinct second vertices `u`
  have hbranch : ∀ (n : ℕ) (I : Set ℕ) (v : ConeV G H) (Q : ℕ → List (ConeV G H)),
      I.Infinite →
      (∀ k ∈ I, (Q k).length ≤ n ∧ (Q k).IsChain (ConeAdj H X) ∧ (Q k).Nodup ∧
        (Q k).head? = some v ∧ (Q k).getLast? = some (Sum.inl (g' ^ k))) →
      ∃ (c : G ⧸ H) (U : Set (ConeV G H)), U.Infinite ∧
        ∀ u ∈ U, ∃ (k : ℕ) (rest : List (ConeV G H)),
          (Sum.inr c :: u :: rest).length ≤ n ∧
          (Sum.inr c :: u :: rest).IsChain (ConeAdj H X) ∧
          (Sum.inr c :: u :: rest).Nodup ∧
          (Sum.inr c :: u :: rest).getLast? = some (Sum.inl (g' ^ k)) := by
    intro n
    induction n with
    | zero =>
      intro I v Q hIinf hQ
      obtain ⟨k, hk⟩ := hIinf.nonempty
      have hnil : Q k = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hQ k hk).1)
      have hhd := (hQ k hk).2.2.2.1; rw [hnil] at hhd; simp at hhd
    | succ n ih =>
      intro I v Q hIinf hQ
      let I_eq : Set ℕ := {k ∈ I | Q k = [v]}
      have hI_eq_fin : I_eq.Finite := by
        apply Set.Subsingleton.finite
        intro k₁ hk₁ k₂ hk₂
        have h1 := (hQ k₁ hk₁.1).2.2.2.2
        have h2 := (hQ k₂ hk₂.1).2.2.2.2
        rw [hk₁.2] at h1; rw [hk₂.2] at h2
        have hv1 : Sum.inl (g' ^ k₁) = v := by simpa using h1.symm
        have hv2 : Sum.inl (g' ^ k₂) = v := by simpa using h2.symm
        exact hpow_inj (Sum.inl.inj (hv1.trans hv2.symm))
      let I' : Set ℕ := I \ I_eq
      have hI'_inf : I'.Infinite := hIinf.diff hI_eq_fin
      have hQ2 : ∀ k ∈ I', ∃ u rest, Q k = v :: u :: rest := by
        intro k hk
        rcases hQk : Q k with _ | ⟨q₀, tl⟩
        · have := (hQ k hk.1).2.2.2.1; rw [hQk] at this; simp at this
        · have hq0 : q₀ = v := by
            have := (hQ k hk.1).2.2.2.1; rw [hQk] at this; simpa using this
          subst q₀
          rcases tl with _ | ⟨u, rest⟩
          · exact False.elim (hk.2 ⟨hk.1, hQk⟩)
          · exact ⟨u, rest, rfl⟩
      let nxt : ℕ → ConeV G H := fun k =>
        if hk : k ∈ I' then Classical.choose (hQ2 k hk) else v
      have hnxt_eq : ∀ k ∈ I', ∃ rest, Q k = v :: nxt k :: rest := by
        intro k hk
        simp only [nxt, dif_pos hk]
        exact Classical.choose_spec (hQ2 k hk)
      -- Helper: if `nxt '' I'` is finite, pigeonhole gives infinite fiber and we apply `ih`!
      have hfin_step : (nxt '' I').Finite →
          ∃ (c : G ⧸ H) (U : Set (ConeV G H)), U.Infinite ∧
            ∀ u ∈ U, ∃ (k : ℕ) (rest : List (ConeV G H)),
              (Sum.inr c :: u :: rest).length ≤ n + 1 ∧
              (Sum.inr c :: u :: rest).IsChain (ConeAdj H X) ∧
              (Sum.inr c :: u :: rest).Nodup ∧
              (Sum.inr c :: u :: rest).getLast? = some (Sum.inl (g' ^ k)) := by
        intro hfin_img
        have hex_fiber : ∃ u₀ ∈ nxt '' I', {k ∈ I' | nxt k = u₀}.Infinite := by
          by_contra hall
          push Not at hall
          have hsub : I' ⊆ ⋃ u₀ ∈ nxt '' I', {k ∈ I' | nxt k = u₀} := by
            intro k hk
            exact Set.mem_iUnion₂.mpr ⟨nxt k, ⟨k, hk, rfl⟩, ⟨hk, rfl⟩⟩
          exact hI'_inf ((hfin_img.biUnion fun u₀ hu₀ => hall u₀ hu₀).subset hsub)
        obtain ⟨u₀, _, hfib_inf⟩ := hex_fiber
        obtain ⟨c, U, hUinf, hU⟩ := ih {k ∈ I' | nxt k = u₀} u₀ (fun k => (Q k).tail) hfib_inf (by
          intro k ⟨hkI', hknxt⟩
          obtain ⟨rest, hQeq⟩ := hnxt_eq k hkI'
          rw [hknxt] at hQeq
          have hspec := hQ k hkI'.1
          rw [hQeq] at hspec ⊢
          refine ⟨by simp at hspec ⊢; omega, (List.isChain_cons_cons.mp hspec.2.1).2,
            (List.nodup_cons.mp hspec.2.2.1).2, rfl, by simpa using hspec.2.2.2.2⟩)
        refine ⟨c, U, hUinf, fun u hu => ?_⟩
        obtain ⟨k, rest, hlen, hch, hnd, hlst⟩ := hU u hu
        exact ⟨k, rest, by omega, hch, hnd, hlst⟩
      rcases v with x | c
      · apply hfin_step
        refine (coneAdj_inl_finite X x).subset ?_
        rintro _ ⟨k, hkI', rfl⟩
        obtain ⟨rest, hQeq⟩ := hnxt_eq k hkI'
        have hch := (hQ k hkI'.1).2.1
        rw [hQeq] at hch
        exact (List.isChain_cons_cons.mp hch).1
      · by_cases hinf_img : (nxt '' I').Infinite
        · refine ⟨c, nxt '' I', hinf_img, ?_⟩
          rintro u ⟨k, hkI', rfl⟩
          obtain ⟨rest, hQeq⟩ := hnxt_eq k hkI'
          have hspec := hQ k hkI'.1
          rw [hQeq] at hspec
          exact ⟨k, rest, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2⟩
        · exact hfin_step (Set.not_infinite.mp hinf_img)
  obtain ⟨c, U, hUinf, hU⟩ := hbranch (2 * Rb + 1) Set.univ (Sum.inl 1)
    (fun k => Classical.choose (hexP0 k)) Set.infinite_univ
    (fun k _ => Classical.choose_spec (hexP0 k))
  -- Fixed walk `Wg` from `Sum.inl 1` to `Sum.inl g'`
  obtain ⟨lg, hlg⟩ := hexW g'
  obtain ⟨Wg, hWg_ch, _, hWg_hd, hWg_lst⟩ := exists_coneWalk_of_word X 1 lg
  rw [one_mul, hlg] at hWg_lst
  -- Pick `(k u, rest u)` for every `u ∈ U`
  let ku (u : ConeV G H) : ℕ := if hu : u ∈ U then Classical.choose (hU u hu) else 0
  let restu (u : ConeV G H) : List (ConeV G H) :=
    if hu : u ∈ U then Classical.choose (Classical.choose_spec (hU u hu)) else []
  have hQu : ∀ u ∈ U,
      (Sum.inr c :: u :: restu u).length ≤ 2 * Rb + 1 ∧
      (Sum.inr c :: u :: restu u).IsChain (ConeAdj H X) ∧
      (Sum.inr c :: u :: restu u).Nodup ∧
      (Sum.inr c :: u :: restu u).getLast? = some (Sum.inl (g' ^ ku u)) := by
    intro u hu
    simp only [ku, restu, dif_pos hu]
    exact Classical.choose_spec (Classical.choose_spec (hU u hu))
  -- For each `w ∈ Wg`, at most one `k : ℕ` satisfies `coneAct (g' ^ k) w = Sum.inr c`
  have hbadK_fin : {k : ℕ | Sum.inr c ∈ Wg.map (coneAct (g' ^ k))}.Finite := by
    have hsub : {k : ℕ | Sum.inr c ∈ Wg.map (coneAct (g' ^ k))} ⊆
        ⋃ w ∈ (Wg.toFinset : Set (ConeV G H)), {k : ℕ | coneAct (g' ^ k) w = Sum.inr c} := by
      intro k hk
      obtain ⟨w, hwWg, hweq⟩ := List.mem_map.mp hk
      exact Set.mem_iUnion₂.mpr ⟨w, List.mem_toFinset.mpr hwWg, hweq⟩
    refine (Wg.toFinset.finite_toSet.biUnion fun w _ => ?_).subset hsub
    apply Set.Subsingleton.finite
    intro k₁ hk₁ k₂ hk₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : coneAct (g' ^ (k₂ - k₁)) (Sum.inr c) = Sum.inr c :=
        calc coneAct (g' ^ (k₂ - k₁)) (Sum.inr c)
            = coneAct (g' ^ (k₂ - k₁)) (coneAct (g' ^ k₁) w) := by rw [hk₁]
          _ = coneAct (g' ^ k₂) w := by rw [← coneAct_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
          _ = Sum.inr c := hk₂
      exact hno_fix (k₂ - k₁) (by omega) c (Sum.inr.inj h1)
    · have h1 : coneAct (g' ^ (k₁ - k₂)) (Sum.inr c) = Sum.inr c :=
        calc coneAct (g' ^ (k₁ - k₂)) (Sum.inr c)
            = coneAct (g' ^ (k₁ - k₂)) (coneAct (g' ^ k₂) w) := by rw [hk₂]
          _ = coneAct (g' ^ k₁) w := by rw [← coneAct_mul, ← pow_add, Nat.sub_add_cancel hgt.le]
          _ = Sum.inr c := hk₁
      exact hno_fix (k₁ - k₂) (by omega) c (Sum.inr.inj h1)
  -- For each fixed `k`, `{u ∈ U | ku u = k}` is finite (maps injectively into `SimplePaths (inr c) (inl (g'^k))`)
  have hfiber_fin : ∀ k : ℕ, {u ∈ U | ku u = k}.Finite := by
    intro k
    let f : ConeV G H → List (ConeV G H) := fun u => Sum.inr c :: u :: restu u
    have hfin_img : (f '' {u ∈ U | ku u = k}).Finite := by
      refine (htwo (Sum.inr c) (Sum.inl (g' ^ k)) (2 * Rb + 1)).subset ?_
      rintro _ ⟨u, ⟨huU, rfl⟩, rfl⟩
      have hsp := hQu u huU
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, rfl, hsp.2.2.2⟩
    refine Set.Finite.of_finite_image hfin_img ?_
    intro u₁ _ u₂ _ heq
    exact (List.cons.inj (List.cons.inj heq).2).1
  let Ubad : Set (ConeV G H) := {u ∈ U | Sum.inr c ∈ Wg.map (coneAct (g' ^ ku u))}
  have hUbad_fin : Ubad.Finite := by
    have hsub : Ubad ⊆ ⋃ k ∈ {k : ℕ | Sum.inr c ∈ Wg.map (coneAct (g' ^ k))}, {u ∈ U | ku u = k} :=
      fun u hu => Set.mem_iUnion₂.mpr ⟨ku u, hu.2, ⟨hu.1, rfl⟩⟩
    exact (hbadK_fin.biUnion fun k _ => hfiber_fin k).subset hsub
  let U' : Set (ConeV G H) := U \ Ubad
  have hU'_inf : U'.Infinite := hUinf.diff hUbad_fin
  -- Split `U'` by whether `Sum.inr (g'⁻¹ • c)` lies in `Sum.inr c :: u :: restu u`
  let U1 : Set (ConeV G H) := {u ∈ U' | Sum.inr (g'⁻¹ • c) ∈ Sum.inr c :: u :: restu u}
  let U2 : Set (ConeV G H) := {u ∈ U' | Sum.inr (g'⁻¹ • c) ∉ Sum.inr c :: u :: restu u}
  have hU12 : U' = U1 ∪ U2 := by
    ext u; simp only [U1, U2, Set.mem_union, Set.mem_setOf_eq]; tauto
  have hcinv_ne : g'⁻¹ • c ≠ c := by
    intro h0
    have h1 : g' • (g'⁻¹ • c) = g' • c := congrArg (g' • ·) h0
    rw [← mul_smul, mul_inv_cancel, one_smul] at h1
    exact hno_fix 1 one_ne_zero c (by simpa using h1.symm)
  by_cases hU1_inf : U1.Infinite
  · -- Case 1: infinitely many `u ∈ U1` give distinct simple paths `Sum.inr c → Sum.inr (g'⁻¹ • c)`
    have hex1 : ∀ u ∈ U1, ∃ P ∈ SimplePaths (ConeAdj H X) (Sum.inr c) (Sum.inr (g'⁻¹ • c)) (2 * Rb + 1),
        ∃ rest, P = Sum.inr c :: u :: rest := by
      intro u hu
      have hsp := hQu u hu.1.1
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hu.2
      have hl1_ne : l₁ ≠ [] := by
        intro h0; subst h0
        simp only [List.nil_append, List.cons.injEq, Sum.inr.injEq] at heq
        exact hcinv_ne heq.1.symm
      rcases hl1 : l₁ with _ | ⟨a0, l1'⟩
      · exact False.elim (hl1_ne hl1)
      rw [hl1, List.cons_append] at heq
      have ha0 : a0 = Sum.inr c := (List.cons.inj heq).1.symm
      subst a0
      have htl_eq : u :: restu u = l1' ++ Sum.inr (g'⁻¹ • c) :: l₂ := (List.cons.inj heq).2
      refine ⟨Sum.inr c :: l1' ++ [Sum.inr (g'⁻¹ • c)], ⟨?_, ?_, ?_, rfl, ?_⟩, ?_⟩
      · have hlen := hsp.1; rw [heq] at hlen; simp at hlen ⊢; omega
      · have hch := hsp.2.1; rw [heq] at hch
        have hsp' := List.isChain_append.mp (show ((Sum.inr c :: l1') ++ (Sum.inr (g'⁻¹ • c) :: l₂)).IsChain (ConeAdj H X) from hch)
        refine hsp'.1.append (List.isChain_singleton _) ?_
        intro x hx y hy
        have hy' : y = Sum.inr (g'⁻¹ • c) := (by simpa using hy : Sum.inr (g'⁻¹ • c) = y).symm
        rw [hy']; exact hsp'.2.2 x hx (Sum.inr (g'⁻¹ • c)) rfl
      · have hnd := hsp.2.2.1; rw [heq] at hnd
        have hnd' := List.nodup_append.mp (show ((Sum.inr c :: l1') ++ (Sum.inr (g'⁻¹ • c) :: l₂)).Nodup from hnd)
        rw [List.nodup_append]
        refine ⟨hnd'.1, List.nodup_singleton _, fun x hx y hy => ?_⟩
        have hy' : y = Sum.inr (g'⁻¹ • c) := by simpa using hy
        rw [hy']; exact hnd'.2.2 x hx (Sum.inr (g'⁻¹ • c)) (List.mem_cons_self ..)
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      · cases l1' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at htl_eq
          exact ⟨[], by simp [htl_eq.1]⟩
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at htl_eq
          exact ⟨bs ++ [Sum.inr (g'⁻¹ • c)], by simp [htl_eq.1]⟩
    let pick1 : ConeV G H → List (ConeV G H) := fun u =>
      if hu : u ∈ U1 then Classical.choose (hex1 u hu) else []
    have hfin1 : (pick1 '' U1).Finite := by
      refine (htwo (Sum.inr c) (Sum.inr (g'⁻¹ • c)) (2 * Rb + 1)).subset ?_
      rintro _ ⟨u, hu, rfl⟩
      simp only [pick1, dif_pos hu]
      exact (Classical.choose_spec (hex1 u hu)).1
    have hinj1 : Set.InjOn pick1 U1 := by
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [pick1, dif_pos hu₁, dif_pos hu₂] at heq
      obtain ⟨r₁, hr₁⟩ := (Classical.choose_spec (hex1 u₁ hu₁)).2
      obtain ⟨r₂, hr₂⟩ := (Classical.choose_spec (hex1 u₂ hu₂)).2
      rw [hr₁, hr₂] at heq
      exact (List.cons.inj (List.cons.inj heq).2).1
    exact hU1_inf (Set.Finite.of_finite_image hfin1 hinj1)
  · -- Case 2: infinitely many `u ∈ U2` give distinct simple paths `Sum.inr c → Sum.inr (g' • c)`
    have hU2_inf : U2.Infinite := by
      by_contra h2fin
      rw [hU12] at hU'_inf
      exact hU'_inf ((Set.not_infinite.mp hU1_inf).union (Set.not_infinite.mp h2fin))
    let Nbig := 4 * Rb + 2 + Wg.length
    have hex2 : ∀ u ∈ U2, ∃ P ∈ SimplePaths (ConeAdj H X) (Sum.inr c) (Sum.inr (g' • c)) Nbig,
        ∃ rest, P = Sum.inr c :: u :: rest := by
      intro u hu
      have huU : u ∈ U := hu.1.1
      have hnotWg : Sum.inr c ∉ Wg.map (coneAct (g' ^ ku u)) := fun hm => hu.1.2 ⟨huU, hm⟩
      have hnotInv : Sum.inr (g'⁻¹ • c) ∉ Sum.inr c :: u :: restu u := hu.2
      have hsp := hQu u huU
      let Q1 := Sum.inr c :: u :: restu u
      let Q2 := Wg.map (coneAct (g' ^ ku u))
      let Q3 := (Q1.map (coneAct g')).reverse
      -- Check chains, heads, lasts of `Q1`, `Q2`, `Q3`
      have hQ2_ch : Q2.IsChain (ConeAdj H X) := by
        dsimp only [Q2]
        rw [List.isChain_map]
        exact hWg_ch.imp fun _ _ h => coneAdj_act _ h
      have hQ2_hd : Q2.head? = some (Sum.inl (g' ^ ku u)) := by
        dsimp only [Q2]
        rw [List.head?_map, hWg_hd]; simp [coneAct]
      have hQ2_lst : Q2.getLast? = some (Sum.inl (g' ^ (ku u + 1))) := by
        dsimp only [Q2]
        rw [List.getLast?_map, hWg_lst]; simp [coneAct, pow_succ]
      have hQ3_ch : Q3.IsChain (ConeAdj H X) := by
        dsimp only [Q3]
        apply List.isChain_reverse.mpr
        rw [List.isChain_map]
        exact hsp.2.1.imp fun _ _ h => coneAdj_symm (coneAdj_act g' h)
      have hQ3_hd : Q3.head? = some (Sum.inl (g' ^ (ku u + 1))) := by
        dsimp only [Q3]
        rw [List.head?_reverse, List.getLast?_map, hsp.2.2.2]; simp [coneAct, pow_succ']
      have hQ3_lst : Q3.getLast? = some (Sum.inr (g' • c)) := by
        dsimp only [Q3]
        rw [List.getLast?_reverse, List.head?_map]; simp [Q1, coneAct]
      -- Glue `Q1 ++ Q2.tail ++ Q3.tail`
      have hglue : ∀ {A B : List (ConeV G H)} {z : ConeV G H},
          A.IsChain (ConeAdj H X) → B.IsChain (ConeAdj H X) →
          A.getLast? = some z → B.head? = some z →
          (A ++ B.tail).IsChain (ConeAdj H X) ∧ (A ++ B.tail).getLast? = B.getLast? := by
        intro A B z hA hB hAl hBh
        rcases B with _ | ⟨b0, btl⟩
        · simp at hBh
        have hb0 : b0 = z := by simpa using hBh
        subst b0
        constructor
        · rcases btl with _ | ⟨b1, btl'⟩
          · simpa using hA
          · have ⟨hzb1, hbtl'⟩ := List.isChain_cons_cons.mp hB
            refine hA.append hbtl' ?_
            intro x hx y hy
            have hx' : x = z := by rw [hAl] at hx; exact Option.some.inj hx.symm
            have hy' : y = b1 := (by simpa using hy : b1 = y).symm
            rw [hx', hy']; exact hzb1
        · rcases btl with _ | ⟨b1, btl'⟩
          · simpa using hAl
          · simp only [List.tail_cons, List.getLast?_cons_cons]
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      obtain ⟨h12_ch, h12_lst⟩ := hglue hsp.2.1 hQ2_ch hsp.2.2.2 hQ2_hd
      obtain ⟨h123_ch, h123_lst⟩ := hglue h12_ch hQ3_ch (h12_lst.trans hQ2_lst) hQ3_hd
      have hW_eq : (Q1 ++ Q2.tail) ++ Q3.tail = Sum.inr c :: u :: ((restu u ++ Q2.tail) ++ Q3.tail) := by
        simp [Q1, List.cons_append]
      rw [hW_eq] at h123_ch h123_lst
      have hc_not_Q3 : Sum.inr c ∉ Q3 := by
        intro hm
        rw [List.mem_reverse] at hm
        obtain ⟨y, hyQ1, hyeq⟩ := List.mem_map.mp hm
        have hy_eq : y = Sum.inr (g'⁻¹ • c) := by
          apply coneAct_inj g'
          rw [hyeq]; simp [coneAct, ← mul_smul]
        rw [hy_eq] at hyQ1
        exact hnotInv hyQ1
      have hc_not_tl : Sum.inr c ∉ u :: ((restu u ++ Q2.tail) ++ Q3.tail) := by
        intro hm
        simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | ((h1 | h2) | h3)
        · exact (List.nodup_cons.mp hsp.2.2.1).1 (List.mem_cons_self ..)
        · exact (List.nodup_cons.mp hsp.2.2.1).1 (List.mem_cons_of_mem _ h1)
        · exact hnotWg (List.mem_of_mem_tail h2)
        · exact hc_not_Q3 (List.mem_of_mem_tail h3)
      obtain ⟨P, hPch, hPnd, hPlen, ⟨restP, rfl⟩, hPlst⟩ :=
        exists_simple_walk_preserving_first_edge h123_ch hc_not_tl
      refine ⟨Sum.inr c :: u :: restP, ⟨?_, hPch, hPnd, rfl, hPlst.trans (h123_lst.trans hQ3_lst)⟩, ⟨restP, rfl⟩⟩
      have hQ1len : Q1.length ≤ 2 * Rb + 1 := hsp.1
      have hQ2len : Q2.tail.length ≤ Wg.length := by simp [Q2]
      have hQ3len : Q3.tail.length ≤ 2 * Rb + 1 := by
        have : Q3.length = Q1.length := by simp [Q3]
        simp only [List.length_tail]; omega
      simp only [List.length_cons, List.length_append] at hPlen hQ1len ⊢
      dsimp only [Q1, Nbig] at hQ1len ⊢; simp only [List.length_cons] at hQ1len; omega
    let pick2 : ConeV G H → List (ConeV G H) := fun u =>
      if hu : u ∈ U2 then Classical.choose (hex2 u hu) else []
    have hfin2 : (pick2 '' U2).Finite := by
      refine (htwo (Sum.inr c) (Sum.inr (g' • c)) Nbig).subset ?_
      rintro _ ⟨u, hu, rfl⟩
      simp only [pick2, dif_pos hu]
      exact (Classical.choose_spec (hex2 u hu)).1
    have hinj2 : Set.InjOn pick2 U2 := by
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [pick2, dif_pos hu₁, dif_pos hu₂] at heq
      obtain ⟨r₁, hr₁⟩ := (Classical.choose_spec (hex2 u₁ hu₁)).2
      obtain ⟨r₂, hr₂⟩ := (Classical.choose_spec (hex2 u₂ hu₂)).2
      rw [hr₁, hr₂] at heq
      exact (List.cons.inj (List.cons.inj heq).2).1
    exact hU2_inf (Set.Finite.of_finite_image hfin2 hinj2)

end SubH2

end Cocycle

lemma evalWord_nil {G : Type} [Group G] {H : Subgroup G} {m : ℕ} (X : Fin m → G) :
    evalWord (H := H) X [] = 1 := by
  simp [evalWord]

lemma evalWord_append {G : Type} [Group G] {H : Subgroup G} {m : ℕ} (X : Fin m → G)
    (l₁ l₂ : List ((Fin m ⊕ H) × Bool)) :
    evalWord X (l₁ ++ l₂) = evalWord X l₁ * evalWord X l₂ := by
  simp [evalWord, List.prod_append]

def invList {G : Type} [Group G] {H : Subgroup G} {m : ℕ}
    (l : List ((Fin m ⊕ H) × Bool)) : List ((Fin m ⊕ H) × Bool) :=
  (l.map fun (s, b) => (s, !b)).reverse

lemma evalWord_invList {G : Type} [Group G] {H : Subgroup G} {m : ℕ} (X : Fin m → G)
    (l : List ((Fin m ⊕ H) × Bool)) :
    evalWord X (invList l) = (evalWord X l)⁻¹ := by
  induction l with
  | nil => simp [invList, evalWord]
  | cons a tl ih =>
    have hsplit : invList (a :: tl) = invList tl ++ [(a.1, !a.2)] := by
      simp [invList]
    rw [hsplit, evalWord_append, ih]
    simp only [evalWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mul_inv_rev]
    congr 1
    rcases a with ⟨s, b⟩
    cases b <;> simp [evalLetter]

lemma evalW_append {G : Type} [Group G] {H : Subgroup G} {m : ℕ}
    (l₁ l₂ : List ((Fin m ⊕ H) × Bool)) :
    evalW (H := H) (l₁ ++ l₂) = evalW l₁ * evalW l₂ := by
  simp [evalW, List.prod_append]

lemma exists_evalW {G : Type} [Group G] {H : Subgroup G} {m : ℕ}
    (w : Monoid.Coprod (FreeGroup (Fin m)) H) :
    ∃ l : List ((Fin m ⊕ H) × Bool), evalW l = w := by
  induction w using Monoid.Coprod.induction_on with
  | inl f =>
    induction f using FreeGroup.induction_on with
    | C1 => exact ⟨[], by simp [evalW]⟩
    | of i => exact ⟨[(Sum.inl i, true)], by simp [evalW]⟩
    | inv_of i => exact ⟨[(Sum.inl i, false)], by simp [evalW]⟩
    | mul f₁ f₂ h₁ h₂ =>
      obtain ⟨l₁, hl₁⟩ := h₁
      obtain ⟨l₂, hl₂⟩ := h₂
      refine ⟨l₁ ++ l₂, ?_⟩
      rw [evalW_append, hl₁, hl₂, map_mul]
  | inr h => exact ⟨[(Sum.inr h, true)], by simp [evalW]⟩
  | mul w₁ w₂ h₁ h₂ =>
    obtain ⟨l₁, hl₁⟩ := h₁
    obtain ⟨l₂, hl₂⟩ := h₂
    exact ⟨l₁ ++ l₂, by rw [evalW_append, hl₁, hl₂]⟩

lemma p_evalW {G : Type} [Group G] {H : Subgroup G} {m : ℕ} (X : Fin m → G)
    (l : List ((Fin m ⊕ H) × Bool)) :
    Monoid.Coprod.lift (FreeGroup.lift X) H.subtype (evalW l) = evalWord X l := by
  simp only [evalW, evalWord, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i | h, b⟩ _
  · cases b <;> simp [evalLetter]
  · cases b <;> simp [evalLetter]

lemma exists_evalWord {G : Type} [Group G] {H : Subgroup G} {m : ℕ} {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype)) (g : G) :
    ∃ l : List ((Fin m ⊕ H) × Bool), evalWord X l = g := by
  obtain ⟨w, rfl⟩ := hsurj g
  obtain ⟨l, rfl⟩ := exists_evalW w
  exact ⟨l, (p_evalW X l).symm⟩

section MetricProps
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ} {X : Fin m → G}

lemma relLen_spec (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (g : G) :
    ∃ l : List ((Fin m ⊕ H) × Bool), l.length = relLen H X g ∧ evalWord X l = g := by
  have hne : {n : ℕ | ∃ l : List ((Fin m ⊕ H) × Bool), l.length = n ∧ evalWord X l = g}.Nonempty := by
    obtain ⟨l, hl⟩ := exists_evalWord hsurj g
    exact ⟨l.length, l, rfl, hl⟩
  exact Nat.sInf_mem hne

lemma relLen_le_length (l : List ((Fin m ⊕ H) × Bool)) :
    relLen H X (evalWord X l) ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, rfl⟩

lemma relLen_one : relLen H X (1 : G) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [evalWord_nil] using relLen_le_length (H := H) (X := X) [])

lemma relLen_eq_zero_iff (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (g : G) : relLen H X g = 0 ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨l, hlen, hev⟩ := relLen_spec hsurj g
    rw [h] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen] at hev
    simpa [evalWord_nil] using hev.symm
  · rintro rfl; exact relLen_one

lemma relLen_inv (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (g : G) : relLen H X g⁻¹ = relLen H X g := by
  have hle : ∀ a : G, relLen H X a⁻¹ ≤ relLen H X a := by
    intro a
    obtain ⟨l, hlen, hev⟩ := relLen_spec hsurj a
    have h1 := relLen_le_length (H := H) (X := X) (invList l)
    rw [evalWord_invList, hev] at h1
    simpa [invList, hlen] using h1
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

lemma relLen_mul_le (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (x y : G) : relLen H X (x * y) ≤ relLen H X x + relLen H X y := by
  obtain ⟨l₁, hl₁, he₁⟩ := relLen_spec hsurj x
  obtain ⟨l₂, hl₂, he₂⟩ := relLen_spec hsurj y
  have h := relLen_le_length (H := H) (X := X) (l₁ ++ l₂)
  rw [evalWord_append, he₁, he₂, List.length_append, hl₁, hl₂] at h
  exact h

lemma relDist_self (x : G) : relDist H X x x = 0 := by
  simp [relDist, relLen_one]

lemma relDist_comm (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (x y : G) : relDist H X x y = relDist H X y x := by
  unfold relDist
  rw [← relLen_inv hsurj]
  simp [mul_inv_rev]

lemma relDist_triangle (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (x y z : G) : relDist H X x z ≤ relDist H X x y + relDist H X y z := by
  unfold relDist
  have : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by group
  rw [this]
  exact relLen_mul_le hsurj _ _

lemma relDist_mul_left (z x y : G) : relDist H X (z * x) (z * y) = relDist H X x y := by
  unfold relDist
  congr 1
  group

lemma exists_geod (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (x y : G) : ∃ γ : ℕ → G, IsGeod (relDist H X) x y γ := by
  obtain ⟨l, hlen, hev⟩ := relLen_spec hsurj (x⁻¹ * y)
  let γ : ℕ → G := fun i => x * evalWord X (l.take i)
  refine ⟨γ, ?_, ?_, ?_⟩
  · simp [γ, evalWord_nil]
  · simp only [γ, relDist, ← hlen, List.take_length, hev, mul_inv_cancel_left]
  · intro i j hij hj
    have hle : relDist H X (γ i) (γ j) ≤ j - i := by
      have hsplit : l.take j = l.take i ++ (l.drop i).take (j - i) := by
        have h1 : l.take j = (l.take j).take i ++ (l.take j).drop i := (List.take_append_drop i _).symm
        rw [List.take_take, Nat.min_eq_left hij, List.drop_take] at h1
        exact h1
      have hprod : (γ i)⁻¹ * γ j = evalWord X ((l.drop i).take (j - i)) := by
        dsimp only [γ]
        rw [hsplit, evalWord_append]
        group
      unfold relDist
      rw [hprod]
      exact (relLen_le_length _).trans (by simp)
    have hle1 : relDist H X x (γ i) ≤ i := by
      unfold relDist
      have : x⁻¹ * γ i = evalWord X (l.take i) := by simp [γ]
      rw [this]
      exact (relLen_le_length _).trans (by simp)
    have hle2 : relDist H X (γ j) y ≤ relDist H X x y - j := by
      have hsplit : evalWord X l = evalWord X (l.take j) * evalWord X (l.drop j) := by
        rw [← evalWord_append, List.take_append_drop]
      have hprod : (γ j)⁻¹ * y = evalWord X (l.drop j) := by
        have hy : y = x * evalWord X l := by rw [hev]; group
        dsimp only [γ]
        rw [hy, hsplit]
        group
      unfold relDist
      rw [hprod]
      exact (relLen_le_length _).trans (by simp [hlen])
    have htri1 := relDist_triangle hsurj x (γ i) (γ j)
    have htri2 := relDist_triangle hsurj x (γ j) y
    omega

lemma isGeod_rev (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    {x y : G} {γ : ℕ → G} (hγ : IsGeod (relDist H X) x y γ) :
    IsGeod (relDist H X) y x (fun i => γ (relDist H X x y - i)) := by
  have hcomm := relDist_comm hsurj x y
  refine ⟨by simp [hγ.2.1], ?_, ?_⟩
  · dsimp only; rw [← hcomm, Nat.sub_self]; exact hγ.1
  · intro i j hij hj
    rw [← hcomm] at hj
    dsimp only
    rw [relDist_comm hsurj]
    have h := hγ.2.2 (relDist H X x y - j) (relDist H X x y - i) (by omega) (by omega)
    omega

lemma isGeod_mul_left (z : G) {x y : G} {γ : ℕ → G} (hγ : IsGeod (relDist H X) x y γ) :
    IsGeod (relDist H X) (z * x) (z * y) (fun i => z * γ i) := by
  refine ⟨by simp [hγ.1], by simp [relDist_mul_left, hγ.2.1], ?_⟩
  intro i j hij hj
  rw [relDist_mul_left] at hj ⊢
  exact hγ.2.2 i j hij hj

end MetricProps

/-! Hyperbolic Metric Geometry from ThinTriangles -/

section HypGeom
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ} {X : Fin m → G}
variable (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))

noncomputable def g2 (H : Subgroup G) (X : Fin m → G) (x y w : G) : ℕ :=
  relDist H X x w + relDist H X y w - relDist H X x y

include hsurj in
lemma g2_comm (x y w : G) : g2 H X x y w = g2 H X y x w := by
  unfold g2
  rw [relDist_comm hsurj x y, add_comm]

lemma g2_mul_left (z x y w : G) : g2 H X (z * x) (z * y) (z * w) = g2 H X x y w := by
  simp [g2, relDist_mul_left]

include hsurj in
lemma g2_add_symm (x y w : G) : g2 H X x y w + g2 H X x w y = 2 * relDist H X y w := by
  unfold g2
  have h1 := relDist_triangle hsurj x w y
  have h2 := relDist_triangle hsurj x y w
  have hc := relDist_comm hsurj y w
  omega

include hsurj in
lemma thin_tripod {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {x y z : G} {γxy γyz : ℕ → G}
    (hxy : IsGeod (relDist H X) x y γxy) (hyz : IsGeod (relDist H X) y z γyz)
    {s : ℕ} (hs1 : s ≤ relDist H X x y) (hs2 : s ≤ relDist H X y z)
    (hs3 : 2 * s ≤ g2 H X x z y) :
    relDist H X (γxy (relDist H X x y - s)) (γyz s) ≤ 4 * δ + 2 := by
  have hlt : ∀ t : ℕ, t ≤ relDist H X x y → t ≤ relDist H X y z →
      2 * t + 2 * δ < g2 H X x z y →
      relDist H X (γxy (relDist H X x y - t)) (γyz t) ≤ 2 * δ := by
    intro t ht1 ht2 ht3
    obtain ⟨γzx, hzx⟩ := exists_geod hsurj z x
    have hspec := hthin x y z γxy γyz γzx hxy hyz hzx (relDist H X x y - t) (by omega)
    rcases hspec with ⟨j, hj, hdj⟩ | ⟨k, hk, hdk⟩
    · have h1 := hxy.2.2 (relDist H X x y - t) (relDist H X x y) (by omega) le_rfl
      rw [hxy.2.1] at h1
      have h2 := hyz.2.2 0 j (Nat.zero_le _) hj
      rw [hyz.1] at h2
      have h3 := hyz.2.2 (min j t) (max j t) (min_le_max) (max_le hj ht2)
      have htri1 := relDist_triangle hsurj y (γxy (relDist H X x y - t)) (γyz j)
      have htri2 := relDist_triangle hsurj y (γyz j) (γxy (relDist H X x y - t))
      have htri3 := relDist_triangle hsurj (γxy (relDist H X x y - t)) (γyz j) (γyz t)
      have hc1 := relDist_comm hsurj (γxy (relDist H X x y - t)) y
      have hc2 := relDist_comm hsurj (γxy (relDist H X x y - t)) (γyz j)
      have hjt : relDist H X (γyz j) (γyz t) ≤ δ := by
        rcases le_total j t with hle | hle
        · have := hyz.2.2 j t hle ht2; omega
        · rw [relDist_comm hsurj]; have := hyz.2.2 t j hle hj; omega
      omega
    · exfalso
      have h1 := hxy.2.2 0 (relDist H X x y - t) (Nat.zero_le _) (by omega)
      rw [hxy.1] at h1
      have h2 := hxy.2.2 (relDist H X x y - t) (relDist H X x y) (by omega) le_rfl
      rw [hxy.2.1] at h2
      have h3 := hzx.2.2 0 k (Nat.zero_le _) hk
      rw [hzx.1] at h3
      have h4 := hzx.2.2 k (relDist H X z x) hk le_rfl
      rw [hzx.2.1] at h4
      have ht1' := relDist_triangle hsurj x (γxy (relDist H X x y - t)) (γzx k)
      have ht2' := relDist_triangle hsurj (γzx k) (γxy (relDist H X x y - t)) z
      have ht3' := relDist_triangle hsurj y (γxy (relDist H X x y - t)) z
      have ht4' := relDist_triangle hsurj x (γzx k) (γxy (relDist H X x y - t))
      have ht5' := relDist_triangle hsurj z (γzx k) (γxy (relDist H X x y - t))
      have hc1 := relDist_comm hsurj z x
      have hc2 := relDist_comm hsurj x (γzx k)
      have hc3 := relDist_comm hsurj (γxy (relDist H X x y - t)) (γzx k)
      have hc4 := relDist_comm hsurj (γxy (relDist H X x y - t)) y
      have hc5 := relDist_comm hsurj z (γxy (relDist H X x y - t))
      unfold g2 at ht3
      have htri_xyz := relDist_triangle hsurj x y z
      have hc_zy := relDist_comm hsurj z y
      omega
  by_cases hsmall : s ≤ δ + 1
  · have h1 := hxy.2.2 (relDist H X x y - s) (relDist H X x y) (by omega) le_rfl
    rw [hxy.2.1] at h1
    have h2 := hyz.2.2 0 s (Nat.zero_le _) hs2
    rw [hyz.1] at h2
    have htri := relDist_triangle hsurj (γxy (relDist H X x y - s)) y (γyz s)
    omega
  · let s' := s - (δ + 1)
    have hbase := hlt s' (by omega) (by omega) (by omega)
    have h1 := hxy.2.2 (relDist H X x y - s) (relDist H X x y - s') (by omega) (by omega)
    have h2 := hyz.2.2 s' s (by omega) hs2
    have htri1 := relDist_triangle hsurj (γxy (relDist H X x y - s)) (γxy (relDist H X x y - s')) (γyz s')
    have htri2 := relDist_triangle hsurj (γxy (relDist H X x y - s)) (γyz s') (γyz s)
    omega

include hsurj in
lemma four_point {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ) (w x y z : G) :
    min (g2 H X x y w) (g2 H X y z w) ≤ g2 H X x z w + (8 * δ + 5) := by
  let s := min (g2 H X x y w) (g2 H X y z w) / 2
  obtain ⟨γwx, hwx⟩ := exists_geod hsurj w x
  obtain ⟨γwy, hwy⟩ := exists_geod hsurj w y
  obtain ⟨γwz, hwz⟩ := exists_geod hsurj w z
  have hxw := isGeod_rev hsurj hwx
  have hyw := isGeod_rev hsurj hwy
  have hwx_eq := relDist_comm hsurj x w
  have hwy_eq := relDist_comm hsurj y w
  have hwz_eq := relDist_comm hsurj z w
  have ht_xy := relDist_triangle hsurj x y w
  have ht_yx := relDist_triangle hsurj y x w
  have ht_yz := relDist_triangle hsurj y z w
  have ht_zy := relDist_triangle hsurj z y w
  have hc_xy := relDist_comm hsurj x y
  have hc_yz := relDist_comm hsurj y z
  have hsx : s ≤ relDist H X x w := by unfold s g2; omega
  have hsy : s ≤ relDist H X w y := by unfold s g2; omega
  have hsz : s ≤ relDist H X w z := by unfold s g2; omega
  have hp1 := thin_tripod hsurj hthin hxw hwy hsx hsy (by unfold s; omega)
  have hp2 := thin_tripod hsurj hthin hyw hwz (by omega) hsz (by unfold s; omega)
  have hsim1 : relDist H X x w - (relDist H X x w - s) = s := by omega
  have hsim2 : relDist H X y w - (relDist H X y w - s) = s := by omega
  rw [← hwx_eq, hsim1] at hp1
  rw [← hwy_eq, hsim2] at hp2
  have hxz_mid := relDist_triangle hsurj (γwx s) (γwy s) (γwz s)
  have hdx := hwx.2.2 s (relDist H X w x) (by omega) le_rfl
  rw [hwx.2.1] at hdx
  have hdz := hwz.2.2 s (relDist H X w z) (by omega) le_rfl
  rw [hwz.2.1] at hdz
  have htri1 := relDist_triangle hsurj x (γwx s) (γwz s)
  have htri2 := relDist_triangle hsurj x (γwz s) z
  have hs_def : min (g2 H X x y w) (g2 H X y z w) ≤ 2 * s + 1 := by dsimp only [s]; omega
  have hcx := relDist_comm hsurj x (γwx s)
  unfold g2 at hs_def ⊢
  have htri_xz := relDist_triangle hsurj x w z
  omega

include hsurj in
lemma minimal_step_angle {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {u : G} (hmin : ∀ v : G, relDist H X 1 u ≤ relDist H X v (u * v))
    (hL : 4 * δ + 4 ≤ relDist H X 1 u) :
    g2 H X 1 (u ^ 2) u ≤ 4 * δ + 3 := by
  set L := relDist H X 1 u
  set δt := 4 * δ + 2
  set s := min (g2 H X 1 (u ^ 2) u / 2) (L / 2)
  obtain ⟨γ, hγ⟩ := exists_geod hsurj 1 u
  have huγ : IsGeod (relDist H X) u (u ^ 2) (fun i => u * γ i) := by
    have h := isGeod_mul_left u hγ
    simpa [pow_two] using h
  have hL2 : relDist H X u (u ^ 2) = L := by
    have h := relDist_mul_left (H := H) (X := X) u 1 u
    simpa [pow_two, L] using h
  have htp := thin_tripod hsurj hthin hγ huγ (s := s) (by omega) (by rw [hL2]; omega) (by omega)
  change relDist H X (γ (L - s)) (u * γ s) ≤ δt at htp
  have hxz : relDist H X (γ s) (γ (L - s)) = L - 2 * s := by
    have h := hγ.2.2 s (L - s) (by omega) (by omega)
    omega
  have hmin_x := hmin (γ s)
  have htri := relDist_triangle hsurj (γ s) (γ (L - s)) (u * γ s)
  have h2s : 2 * s ≤ δt := by omega
  have hne : s ≠ L / 2 := by omega
  have hs_eq : s = g2 H X 1 (u ^ 2) u / 2 := by
    dsimp only [s]
    omega
  omega

include hsurj in
lemma pow_progress {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {u : G} (hmin : ∀ v : G, relDist H X 1 u ≤ relDist H X v (u * v))
    (hL : 24 * δ + 20 ≤ relDist H X 1 u) :
    (∀ k : ℕ, 1 ≤ k → g2 H X 1 (u ^ (k + 1)) (u ^ k) ≤ 12 * δ + 8) ∧
    (∀ k : ℕ, 2 * k ≤ relDist H X 1 (u ^ k)) := by
  set L := relDist H X 1 u
  have hang := minimal_step_angle hsurj hthin hmin (by omega)
  have hg2 : ∀ k : ℕ, 1 ≤ k → g2 H X 1 (u ^ (k + 1)) (u ^ k) ≤ 12 * δ + 8 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa using hang.trans (by omega)
      · have ih' := ih (by omega)
        have hstep := g2_add_symm hsurj 1 (u ^ k) (u ^ (k + 1))
        have hdu : relDist H X (u ^ k) (u ^ (k + 1)) = L := by
          have := relDist_mul_left (H := H) (X := X) (u ^ k) 1 u
          simpa [pow_succ, L] using this
        have h4 := four_point hsurj hthin (u ^ (k + 1)) (u ^ k) 1 (u ^ (k + 2))
        have h12 : g2 H X (u ^ k) (u ^ (k + 2)) (u ^ (k + 1)) = g2 H X 1 (u ^ 2) u := by
          have := g2_mul_left (H := H) (X := X) (u ^ k) 1 (u ^ 2) u
          simpa [pow_succ, pow_two, mul_assoc] using this
        have hc1 := g2_comm hsurj (u ^ k) 1 (u ^ (k + 1))
        have hc2 : g2 H X 1 (u ^ (k + 1 + 1)) (u ^ (k + 1)) =
            g2 H X (u ^ (k + 2)) 1 (u ^ (k + 1)) := g2_comm hsurj _ _ _
        have hc3 := g2_comm hsurj (u ^ (k + 2)) 1 (u ^ (k + 1))
        omega
  refine ⟨hg2, ?_⟩
  intro k
  induction k with
  | zero => simp [relDist_self]
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp; omega
    · have hgk := hg2 k (by omega)
      have hdu : relDist H X (u ^ k) (u ^ (k + 1)) = L := by
        have := relDist_mul_left (H := H) (X := X) (u ^ k) 1 u
        simpa [pow_succ, L] using this
      have hdu' := relDist_comm hsurj (u ^ k) (u ^ (k + 1))
      unfold g2 at hgk
      have htri := relDist_triangle hsurj 1 (u ^ k) (u ^ (k + 1))
      omega

include hsurj in
lemma axis_g2_bound {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {u : G} (hmin : ∀ v : G, relDist H X 1 u ≤ relDist H X v (u * v))
    (hL : 24 * δ + 20 ≤ relDist H X 1 u)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    g2 H X 1 (u ^ n) (u ^ k) ≤ 20 * δ + 13 := by
  have hmin_inv : ∀ v : G, relDist H X 1 u⁻¹ ≤ relDist H X v (u⁻¹ * v) := by
    intro v
    have h1 : relDist H X 1 u⁻¹ = relDist H X 1 u := by
      unfold relDist; simp [relLen_inv hsurj]
    have h2 : relDist H X v (u⁻¹ * v) = relDist H X (u⁻¹ * v) (u * (u⁻¹ * v)) := by
      rw [relDist_comm hsurj, mul_inv_cancel_left]
    rw [h1, h2]
    exact hmin (u⁻¹ * v)
  have hL_inv : 24 * δ + 20 ≤ relDist H X 1 u⁻¹ := by
    have h1 : relDist H X 1 u⁻¹ = relDist H X 1 u := by
      unfold relDist; simp [relLen_inv hsurj]
    omega
  have hfwd := (pow_progress hsurj hthin hmin hL).1
  have hbwd := (pow_progress hsurj hthin hmin_inv hL_inv).1
  have h4 := four_point hsurj hthin (u ^ k) 1 (u ^ n) (u ^ (k + 1))
  have hf := hfwd k hk
  have hb_step : g2 H X (u ^ n) (u ^ k) (u ^ (k + 1)) ≤ 12 * δ + 8 := by
    have hnk : n - k ≥ 1 := by omega
    by_cases h1 : n - k = 1
    · have hne : n = k + 1 := by omega
      subst hne
      unfold g2
      rw [relDist_self, relDist_comm hsurj (u ^ (k + 1)) (u ^ k)]
      omega
    · have hb := hbwd (n - k - 1) (by omega)
      have heq : g2 H X (u ^ n) (u ^ k) (u ^ (k + 1)) =
          g2 H X 1 ((u⁻¹) ^ (n - k)) ((u⁻¹) ^ (n - k - 1)) := by
        have hmul := g2_mul_left (H := H) (X := X) (u ^ n) 1 ((u⁻¹) ^ (n - k)) ((u⁻¹) ^ (n - k - 1))
        rw [← hmul]
        have he1 : u ^ n * 1 = u ^ n := mul_one _
        have he2 : u ^ n * (u⁻¹) ^ (n - k) = u ^ k := by
          rw [inv_pow]
          have hadd : n = k + (n - k) := by omega
          conv_lhs => rw [hadd, pow_add]
          rw [Nat.add_sub_cancel_left, mul_inv_cancel_right]
        have he3 : u ^ n * (u⁻¹) ^ (n - k - 1) = u ^ (k + 1) := by
          rw [inv_pow]
          have hadd : n = (k + 1) + (n - k - 1) := by omega
          conv_lhs => rw [hadd, pow_add]
          have hsub : k + 1 + (n - k - 1) - k - 1 = n - k - 1 := by omega
          rw [hsub, mul_inv_cancel_right]
        rw [he1, he2, he3]
      rw [heq]
      have : n - k = (n - k - 1) + 1 := by omega
      rw [this]
      exact hb
  have hsym := g2_add_symm hsurj (u ^ n) (u ^ k) (u ^ (k + 1))
  have hdu : relDist H X (u ^ k) (u ^ (k + 1)) = relDist H X 1 u := by
    have := relDist_mul_left (H := H) (X := X) (u ^ k) 1 u
    simpa [pow_succ] using this
  have hc := g2_comm hsurj (u ^ n) (u ^ (k + 1)) (u ^ k)
  omega

include hsurj in
lemma circumcenter_dichotomy {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    (u : G) (K : ℕ) (hK : 1 ≤ K) :
    (∀ v : G, 24 * δ + 20 ≤ relDist H X v (u ^ K * v)) ∨
    (∃ c : G, ∀ k ≤ K, relDist H X c (u ^ k * c) ≤ 52 * δ + 41) := by
  classical
  by_cases hall : ∀ v : G, 24 * δ + 20 ≤ relDist H X v (u ^ K * v)
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    let F : Finset G := Finset.univ.image (fun j : Fin K => (u ^ (j : ℕ)) * v₀)
    have hFne : F.Nonempty := ⟨v₀, Finset.mem_image.mpr ⟨⟨0, hK⟩, Finset.mem_univ _, by simp⟩⟩
    let rad (w : G) : ℕ := F.sup (fun x => relDist H X w x)
    have hne_rad : {r : ℕ | ∃ w : G, rad w = r}.Nonempty := ⟨rad v₀, v₀, rfl⟩
    obtain ⟨c, hc⟩ := Nat.sInf_mem hne_rad
    have hmin_rad : ∀ w : G, rad c ≤ rad w := fun w => hc ▸ Nat.sInf_le ⟨w, rfl⟩
    refine ⟨c, fun k hk => ?_⟩
    set L := relDist H X c (u ^ k * c)
    obtain ⟨γ, hγ⟩ := exists_geod hsurj c (u ^ k * c)
    let m := γ (L / 2)
    have hrad_m : ∀ x ∈ F, relDist H X m x + L / 2 ≤ rad c + (24 * δ + 20) + 2 * δ := by
      intro x hx
      have hcx : relDist H X c x ≤ rad c := Finset.le_sup (f := fun y => relDist H X c y) hx
      have hukx : relDist H X (u ^ k * c) x ≤ rad c + (24 * δ + 20) := by
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hx
        dsimp only
        by_cases hkj : k ≤ j
        · have hj' : j - k < K := by omega
          have hmem : u ^ (j - k) * v₀ ∈ F :=
            Finset.mem_image.mpr ⟨⟨j - k, hj'⟩, Finset.mem_univ _, rfl⟩
          have hle : relDist H X c (u ^ (j - k) * v₀) ≤ rad c :=
            Finset.le_sup (f := fun y => relDist H X c y) hmem
          have heq : relDist H X (u ^ k * c) (u ^ j * v₀) = relDist H X c (u ^ (j - k) * v₀) := by
            have := relDist_mul_left (H := H) (X := X) (u ^ k) c (u ^ (j - k) * v₀)
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkj] at this
            exact this
          omega
        · have hj' : j + K - k < K := by omega
          have hmem : u ^ (j + K - k) * v₀ ∈ F :=
            Finset.mem_image.mpr ⟨⟨j + K - k, hj'⟩, Finset.mem_univ _, rfl⟩
          have hle : relDist H X c (u ^ (j + K - k) * v₀) ≤ rad c :=
            Finset.le_sup (f := fun y => relDist H X c y) hmem
          have heq1 : relDist H X (u ^ k * c) (u ^ (j + K) * v₀) =
              relDist H X c (u ^ (j + K - k) * v₀) := by
            have := relDist_mul_left (H := H) (X := X) (u ^ k) c (u ^ (j + K - k) * v₀)
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)] at this
            exact this
          have heq2 : relDist H X (u ^ (j + K) * v₀) (u ^ j * v₀) = relDist H X v₀ (u ^ K * v₀) := by
            rw [relDist_comm hsurj]
            have := relDist_mul_left (H := H) (X := X) (u ^ j) v₀ (u ^ K * v₀)
            rw [← mul_assoc, ← pow_add] at this
            exact this
          have htri := relDist_triangle hsurj (u ^ k * c) (u ^ (j + K) * v₀) (u ^ j * v₀)
          omega
      obtain ⟨γ1, hγ1⟩ := exists_geod hsurj (u ^ k * c) x
      obtain ⟨γ2, hγ2⟩ := exists_geod hsurj x c
      have hsp := hthin c (u ^ k * c) x γ γ1 γ2 hγ hγ1 hγ2 (L / 2) (Nat.div_le_self L 2)
      have hdm1 : relDist H X c m = L / 2 := by
        have := hγ.2.2 0 (L / 2) (Nat.zero_le _) (Nat.div_le_self L 2)
        simpa [hγ.1, m] using this
      have hdm2 : relDist H X m (u ^ k * c) = L - L / 2 := by
        have := hγ.2.2 (L / 2) L (Nat.div_le_self L 2) le_rfl
        simpa [hγ.2.1, m, L] using this
      rcases hsp with ⟨j, hj, hdj⟩ | ⟨j, hj, hdj⟩
      · change relDist H X m (γ1 j) ≤ δ at hdj
        have h1 := hγ1.2.2 0 j (Nat.zero_le _) hj
        rw [hγ1.1] at h1
        have h2 := hγ1.2.2 j (relDist H X (u ^ k * c) x) hj le_rfl
        rw [hγ1.2.1] at h2
        have ht1 := relDist_triangle hsurj (u ^ k * c) (γ1 j) m
        have ht2 := relDist_triangle hsurj m (γ1 j) x
        have hc1 := relDist_comm hsurj (u ^ k * c) m
        have hc2 := relDist_comm hsurj (γ1 j) m
        omega
      · change relDist H X m (γ2 j) ≤ δ at hdj
        have h1 := hγ2.2.2 0 j (Nat.zero_le _) hj
        rw [hγ2.1] at h1
        have h2 := hγ2.2.2 j (relDist H X x c) hj le_rfl
        rw [hγ2.2.1] at h2
        have ht1 := relDist_triangle hsurj c (γ2 j) m
        have ht2 := relDist_triangle hsurj m (γ2 j) x
        have hc1 := relDist_comm hsurj c (γ2 j)
        have hc2 := relDist_comm hsurj (γ2 j) m
        have hc3 := relDist_comm hsurj x c
        have hc4 := relDist_comm hsurj (γ2 j) x
        omega
    obtain ⟨x₀, hx₀F, hx₀eq⟩ := Finset.exists_mem_eq_sup F hFne (fun x => relDist H X m x)
    have hx₀_le := hrad_m x₀ hx₀F
    have hm := hmin_rad m
    have hradm_eq : rad m = relDist H X m x₀ := hx₀eq
    change L ≤ 52 * δ + 41
    omega

include hsurj in
lemma near_geod_of_g2 {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {a b x : G} {γab : ℕ → G} (hγab : IsGeod (relDist H X) a b γab)
    (hg2 : g2 H X a b x ≤ 20 * δ + 13) :
    ∃ i ≤ relDist H X a b, relDist H X x (γab i) ≤ 12 * δ + 8 := by
  by_cases ha : relDist H X a x ≤ 11 * δ + 8
  · exact ⟨0, Nat.zero_le _, by rw [hγab.1, relDist_comm hsurj]; omega⟩
  by_cases hb : relDist H X x b ≤ 11 * δ + 8
  · exact ⟨relDist H X a b, le_rfl, by rw [hγab.2.1]; omega⟩
  obtain ⟨γax, hγax⟩ := exists_geod hsurj a x
  obtain ⟨γxb, hγxb⟩ := exists_geod hsurj x b
  set s := 11 * δ + 8
  have hs_le : s ≤ relDist H X a x := by omega
  have hsp := hthin a x b γax γxb (fun i => γab (relDist H X a b - i))
    hγax hγxb (isGeod_rev hsurj hγab) (relDist H X a x - s) (by omega)
  rcases hsp with ⟨j, hj, hdj⟩ | ⟨k, hk, hdk⟩
  · exfalso
    have h1 := hγax.2.2 0 (relDist H X a x - s) (Nat.zero_le _) (by omega)
    rw [hγax.1] at h1
    have h2 := hγax.2.2 (relDist H X a x - s) (relDist H X a x) (by omega) le_rfl
    rw [hγax.2.1] at h2
    have h3 := hγxb.2.2 0 j (Nat.zero_le _) hj
    rw [hγxb.1] at h3
    have h4 := hγxb.2.2 j (relDist H X x b) hj le_rfl
    rw [hγxb.2.1] at h4
    have ht1 := relDist_triangle hsurj a (γax (relDist H X a x - s)) (γxb j)
    have ht2 := relDist_triangle hsurj a (γxb j) b
    have ht3 := relDist_triangle hsurj (γax (relDist H X a x - s)) (γxb j) x
    have hc1 := relDist_comm hsurj (γxb j) x
    have hc2 := relDist_comm hsurj b x
    unfold g2 at hg2
    have htri_abx := relDist_triangle hsurj a x b
    omega
  · refine ⟨relDist H X a b - k, by omega, ?_⟩
    have hpx := hγax.2.2 (relDist H X a x - s) (relDist H X a x) (by omega) le_rfl
    rw [hγax.2.1] at hpx
    have htri := relDist_triangle hsurj x (γax (relDist H X a x - s))
      (γab (relDist H X a b - k))
    have hc := relDist_comm hsurj x (γax (relDist H X a x - s))
    omega

lemma discrete_ivt {N B : ℕ} (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hstep : ∀ t < N, f t ≤ f (t + 1) + B ∧ f (t + 1) ≤ f t + B)
    {j : ℕ} (hj : j ≤ f N) :
    ∃ t ≤ N, j ≤ f t + B ∧ f t ≤ j + B := by
  induction N with
  | zero => exact ⟨0, le_rfl, by omega, by omega⟩
  | succ N ih =>
    by_cases hle : j ≤ f N
    · obtain ⟨t, ht, h1, h2⟩ := ih (fun t h => hstep t (by omega)) hle
      exact ⟨t, by omega, h1, h2⟩
    · have hs := hstep N (by omega)
      exact ⟨N + 1, le_rfl, by omega, by omega⟩

include hsurj in
lemma centralizer_near_axis {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {g₁ : G} (hmin : ∀ v : G, relDist H X 1 g₁ ≤ relDist H X v (g₁ * v))
    (hL : 24 * δ + 20 ≤ relDist H X 1 g₁)
    (u : G) (hcomm : u * g₁ = g₁ * u) :
    ∃ k : ℤ, relDist H X 1 (g₁ ^ (-k) * u) ≤ relDist H X 1 g₁ + 50 * δ + 32 := by
  have hprog := pow_progress hsurj hthin hmin hL
  set L := relDist H X 1 g₁
  set n : ℕ := relDist H X 1 u + 15 * δ + 15
  have hn1 : 1 ≤ n := by omega
  have hdn : 2 * n ≤ relDist H X 1 (g₁ ^ n) := hprog.2 n
  have hcomm_n : ∀ m : ℕ, u * g₁ ^ m = g₁ ^ m * u := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]
  have hcomm_z : ∀ k : ℤ, u * g₁ ^ k = g₁ ^ k * u := by
    intro k
    cases k with
    | ofNat m => simpa using hcomm_n m
    | negSucc m =>
      have h := hcomm_n (m + 1)
      calc u * g₁ ^ (Int.negSucc m)
          = (g₁ ^ (m + 1))⁻¹ * (g₁ ^ (m + 1) * u) * (g₁ ^ (m + 1))⁻¹ := by
              rw [zpow_negSucc]; group
        _ = (g₁ ^ (m + 1))⁻¹ * (u * g₁ ^ (m + 1)) * (g₁ ^ (m + 1))⁻¹ := by rw [h]
        _ = g₁ ^ (Int.negSucc m) * u := by rw [zpow_negSucc]; group
  let a := g₁ ^ (-(n : ℤ))
  let b := g₁ ^ (n : ℤ)
  have h_g2_mid : g2 H X a b 1 ≤ 20 * δ + 13 := by
    have hax := axis_g2_bound hsurj hthin hmin hL hn1 (by omega : n < 2 * n)
    have hmul := g2_mul_left (H := H) (X := X) a 1 (g₁ ^ (2 * n)) (g₁ ^ n)
    rw [← hmul] at hax
    have he1 : a * 1 = a := mul_one _
    have he2 : a * g₁ ^ (2 * n) = b := by
      dsimp only [a, b]
      rw [← zpow_natCast, ← zpow_add]; congr 1; omega
    have he3 : a * g₁ ^ n = 1 := by
      dsimp only [a]
      rw [← zpow_natCast, ← zpow_add]; simp
    rwa [he1, he2, he3] at hax
  obtain ⟨γab, hγab⟩ := exists_geod hsurj a b
  obtain ⟨γuab, hγuab⟩ := exists_geod hsurj (u * a) (u * b)
  obtain ⟨i, hi, hiu⟩ := near_geod_of_g2 hsurj hthin (x := u) hγuab
    (by
      have h := g2_mul_left (H := H) (X := X) u a b 1
      rw [mul_one] at h
      rw [h]; exact h_g2_mid)
  obtain ⟨γ_ua_b, hγ_ua_b⟩ := exists_geod hsurj (u * a) b
  obtain ⟨γ_ub_b, hγ_ub_b⟩ := exists_geod hsurj (u * b) b
  obtain ⟨γ_a_ua, hγ_a_ua⟩ := exists_geod hsurj a (u * a)
  have hdu_a : relDist H X a (u * a) = relDist H X 1 u := by
    have h := relDist_mul_left (H := H) (X := X) a 1 u
    rw [mul_one, ← hcomm_z] at h
    exact h
  have hdu_b : relDist H X (u * b) b = relDist H X 1 u := by
    rw [relDist_comm hsurj]
    have h := relDist_mul_left (H := H) (X := X) b 1 u
    rw [mul_one, ← hcomm_z] at h
    exact h
  have hdua : relDist H X u (u * a) = relDist H X 1 (g₁ ^ n) := by
    have h := relDist_mul_left (H := H) (X := X) u 1 a
    rw [mul_one] at h
    rw [h]
    unfold relDist a; simp [relLen_inv hsurj]
  have hdub : relDist H X u (u * b) = relDist H X 1 (g₁ ^ n) := by
    have h := relDist_mul_left (H := H) (X := X) u 1 b
    rw [mul_one] at h
    simpa [b] using h
  -- From 2 thin triangles `(u*a, u*b, b)` and `(u*a, b, a)`, `γuab i` is within `2*δ` of `γab`
  have hu_near_ab : ∃ j ≤ relDist H X a b, relDist H X u (γab j) ≤ 14 * δ + 8 := by
    have hsp1 := hthin (u * a) (u * b) b γuab γ_ub_b (fun t => γ_ua_b (relDist H X (u * a) b - t))
      hγuab hγ_ub_b (isGeod_rev hsurj hγ_ua_b) i hi
    rcases hsp1 with ⟨j1, hj1, hdj1⟩ | ⟨k1, hk1, hdk1⟩
    · exfalso
      have h1 := hγ_ub_b.2.2 0 j1 (Nat.zero_le _) hj1
      rw [hγ_ub_b.1] at h1
      have ht1 := relDist_triangle hsurj u (γuab i) (γ_ub_b j1)
      have ht2 := relDist_triangle hsurj u (γ_ub_b j1) (u * b)
      have hc := relDist_comm hsurj (γ_ub_b j1) (u * b)
      omega
    · have hsp2 := hthin (u * a) b a γ_ua_b (fun t => γab (relDist H X a b - t)) γ_a_ua
        hγ_ua_b (isGeod_rev hsurj hγab) hγ_a_ua (relDist H X (u * a) b - k1) (by omega)
      rcases hsp2 with ⟨j2, hj2, hdj2⟩ | ⟨k2, hk2, hdk2⟩
      · refine ⟨relDist H X a b - j2, by omega, ?_⟩
        have ht1 := relDist_triangle hsurj u (γuab i) (γ_ua_b (relDist H X (u * a) b - k1))
        have ht2 := relDist_triangle hsurj u (γ_ua_b (relDist H X (u * a) b - k1))
          (γab (relDist H X a b - j2))
        omega
      · exfalso
        have h1 := hγ_a_ua.2.2 k2 (relDist H X a (u * a)) hk2 le_rfl
        rw [hγ_a_ua.2.1] at h1
        have ht1 := relDist_triangle hsurj u (γuab i) (γ_ua_b (relDist H X (u * a) b - k1))
        have ht2 := relDist_triangle hsurj u (γ_ua_b (relDist H X (u * a) b - k1)) (γ_a_ua k2)
        have ht3 := relDist_triangle hsurj u (γ_a_ua k2) (u * a)
        omega
  obtain ⟨j, hj, huj⟩ := hu_near_ab
  -- Project each `x_t = a * g₁^t` (`0 ≤ t ≤ 2*n`) onto `γab`
  let x : ℕ → G := fun t => a * g₁ ^ t
  have hproj : ∀ t ≤ 2 * n, ∃ idx ≤ relDist H X a b, relDist H X (x t) (γab idx) ≤ 12 * δ + 8 := by
    intro t ht
    by_cases ht0 : t = 0
    · exact ⟨0, Nat.zero_le _, by simp [x, ht0, hγab.1, relDist_self]⟩
    by_cases htn : t = 2 * n
    · refine ⟨relDist H X a b, le_rfl, ?_⟩
      have hxb : x (2 * n) = b := by
        dsimp only [x, a, b]; rw [← zpow_natCast, ← zpow_add]; congr 1; omega
      simp [htn, hxb, hγab.2.1, relDist_self]
    have hax := axis_g2_bound hsurj hthin hmin hL (by omega : 1 ≤ t) (by omega : t < 2 * n)
    have hmul := g2_mul_left (H := H) (X := X) a 1 (g₁ ^ (2 * n)) (g₁ ^ t)
    rw [← hmul] at hax
    have he1 : a * 1 = a := mul_one _
    have he2 : a * g₁ ^ (2 * n) = b := by
      dsimp only [a, b]; rw [← zpow_natCast, ← zpow_add]; congr 1; omega
    rw [he1, he2] at hax
    exact near_geod_of_g2 hsurj hthin hγab hax
  let f : ℕ → ℕ := fun t =>
    if t = 0 then 0
    else if t = 2 * n then relDist H X a b
    else if ht : t ≤ 2 * n then Classical.choose (hproj t ht)
    else relDist H X a b
  have hf_le : ∀ t ≤ 2 * n, f t ≤ relDist H X a b := by
    intro t ht
    dsimp only [f]
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact le_rfl
    · exact (Classical.choose_spec (hproj t ht)).1
  have hf_dist : ∀ t ≤ 2 * n, relDist H X (x t) (γab (f t)) ≤ 12 * δ + 8 := by
    intro t ht
    dsimp only [f]
    split_ifs with h1 h2
    · simp [x, h1, hγab.1, relDist_self]
    · have hxb : x (2 * n) = b := by
        dsimp only [x, a, b]; rw [← zpow_natCast, ← zpow_add]; congr 1; omega
      simp [h2, hxb, hγab.2.1, relDist_self]
    · exact (Classical.choose_spec (hproj t ht)).2
  have hf_step : ∀ t < 2 * n,
      f t ≤ f (t + 1) + (L + 24 * δ + 16) ∧ f (t + 1) ≤ f t + (L + 24 * δ + 16) := by
    intro t ht
    have h1 := hf_dist t (by omega)
    have h2 := hf_dist (t + 1) (by omega)
    have hxstep : relDist H X (x t) (x (t + 1)) = L := by
      have := relDist_mul_left (H := H) (X := X) (x t) 1 g₁
      simpa [x, pow_succ, mul_assoc, L] using this
    have ht1 := relDist_triangle hsurj (γab (f t)) (x t) (x (t + 1))
    have ht2 := relDist_triangle hsurj (γab (f t)) (x (t + 1)) (γab (f (t + 1)))
    have hc1 := relDist_comm hsurj (γab (f t)) (x t)
    have hgeod_diff : relDist H X (γab (f t)) (γab (f (t + 1))) ≤ L + 24 * δ + 16 := by omega
    have hl1 := hf_le t (by omega)
    have hl2 := hf_le (t + 1) (by omega)
    rcases le_total (f t) (f (t + 1)) with hle | hle
    · have := hγab.2.2 (f t) (f (t + 1)) hle hl2; omega
    · rw [relDist_comm hsurj] at hgeod_diff
      have := hγab.2.2 (f (t + 1)) (f t) hle hl1; omega
  have hf2n : f (2 * n) = relDist H X a b := by
    dsimp only [f]
    have hne : 2 * n ≠ 0 := by omega
    simp [hne]
  obtain ⟨t, ht, hjt1, hjt2⟩ := discrete_ivt f (by simp [f]) hf_step (hf2n.symm ▸ hj)
  have hdx_t := hf_dist t ht
  have hdj_t : relDist H X (γab j) (γab (f t)) ≤ L + 24 * δ + 16 := by
    have hlt := hf_le t ht
    rcases le_total j (f t) with hle | hle
    · have := hγab.2.2 j (f t) hle hlt; omega
    · rw [relDist_comm hsurj]; have := hγab.2.2 (f t) j hle hj; omega
  have htri1 := relDist_triangle hsurj u (γab j) (γab (f t))
  have htri2 := relDist_triangle hsurj u (γab (f t)) (x t)
  have hc_x := relDist_comm hsurj (γab (f t)) (x t)
  refine ⟨(t : ℤ) - (n : ℤ), ?_⟩
  have heq : relDist H X 1 (g₁ ^ (-((t : ℤ) - (n : ℤ))) * u) = relDist H X (x t) u := by
    have hxt : x t = g₁ ^ ((t : ℤ) - (n : ℤ)) := by
      dsimp only [x, a]
      rw [← zpow_natCast, ← zpow_add, neg_add_eq_sub]
    rw [hxt]
    have h := relDist_mul_left (H := H) (X := X) (g₁ ^ ((t : ℤ) - (n : ℤ))) 1
      (g₁ ^ (-((t : ℤ) - (n : ℤ))) * u)
    rw [mul_one, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at h
    exact h.symm
  rw [heq, relDist_comm hsurj]
  change relDist H X u (x t) ≤ L + 50 * δ + 32
  omega

end HypGeom

/- Part 2: Acylindricity from cone-graph fineness -/

section Acylindricity
open scoped Classical
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ}

lemma relDist_le_coneWalk_length (X : Fin m → G) {g₁ g₂ : G} {W : List (ConeV G H)}
    (hch : W.IsChain (ConeAdj H X))
    (hhd : W.head? = some (Sum.inl g₁))
    (hlst : W.getLast? = some (Sum.inl g₂)) :
    relDist H X g₁ g₂ ≤ W.length := by
  rcases W with _ | ⟨w₀, rest⟩
  · simp at hhd
  have hw0 : w₀ = Sum.inl g₁ := by simpa using hhd
  subst w₀
  obtain ⟨Q, hQch, hQnd, hQlen, hQhd, hQlst, _⟩ := exists_simple_walk_from hch
  rw [hlst] at hQlst
  obtain ⟨l, hl_len, hl_ev, _, _⟩ :=
    exists_word_of_coneWalk X Q.length Q g₁ g₂ le_rfl hQch hQnd hQhd hQlst
  have heq : evalWord X l = g₁⁻¹ * g₂ := by
    rw [← hl_ev]; group
  have hle : relDist H X g₁ g₂ ≤ l.length := by
    unfold relDist
    rw [← heq]
    exact relLen_le_length l
  omega

lemma exists_coneWalk_of_relDist {X : Fin m → G}
    (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))
    (g₁ g₂ : G) :
    ∃ W : List (ConeV G H), W.IsChain (ConeAdj H X) ∧
      W.length ≤ 2 * relDist H X g₁ g₂ + 1 ∧
      W.head? = some (Sum.inl g₁) ∧ W.getLast? = some (Sum.inl g₂) := by
  obtain ⟨l, hlen, hev⟩ := relLen_spec hsurj (g₁⁻¹ * g₂)
  obtain ⟨W, hWch, hWlen, hWhd, hWlst⟩ := exists_coneWalk_of_word X g₁ l
  rw [hev, mul_inv_cancel_left] at hWlst
  exact ⟨W, hWch, by unfold relDist; omega, hWhd, hWlst⟩

lemma coneWalk_glue {V : Type*} {adj : V → V → Prop} {W₁ W₂ : List V} {a v b : V}
    (h1 : W₁.IsChain adj) (h2 : W₂.IsChain adj)
    (h1hd : W₁.head? = some a) (h1lst : W₁.getLast? = some v)
    (h2hd : W₂.head? = some v) (h2lst : W₂.getLast? = some b) :
    ∃ W : List V, W.IsChain adj ∧ W.length ≤ W₁.length + W₂.length ∧
      W.head? = some a ∧ W.getLast? = some b ∧ ∀ x ∈ W, x ∈ W₁ ∨ x ∈ W₂ := by
  rcases W₂ with _ | ⟨v₂, tl₂⟩
  · simp at h2hd
  have hv₂ : v₂ = v := by simpa using h2hd
  subst v₂
  cases tl₂ with
  | nil =>
    have hvb : v = b := by simpa using h2lst
    subst b
    exact ⟨W₁, h1, by omega, h1hd, h1lst, fun x hx => Or.inl hx⟩
  | cons u rest =>
    have ⟨hvu, htl⟩ := List.isChain_cons_cons.mp h2
    refine ⟨W₁ ++ (u :: rest), ?_, by simp, ?_, ?_, ?_⟩
    · refine h1.append htl (fun x hx y hy => ?_)
      have hx' : x = v := by rw [h1lst] at hx; exact Option.some.inj hx.symm
      have hy' : y = u := (by simpa using hy : u = y).symm
      rw [hx', hy']; exact hvu
    · rcases W₁ with _ | ⟨w₀, wtl⟩
      · simp at h1hd
      · simpa using h1hd
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simpa using h2lst
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

lemma coneWalk_map_act (X : Fin m → G) (u : G) {W : List (ConeV G H)}
    (hch : W.IsChain (ConeAdj H X)) :
    (W.map (coneAct u)).IsChain (ConeAdj H X) := by
  induction W with
  | nil => exact List.isChain_nil
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      rw [List.isChain_cons_cons] at hch
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨coneAdj_act u hch.1, ih hch.2⟩

lemma acylindricity_finite
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hRH : RHData G H m X R C)
    (b c : G) (Rad : ℕ) (hb : 4 * Rad + 5 ≤ relDist H X 1 b) :
    { u : G | relDist H X 1 u ≤ Rad ∧ relDist H X (u * c) b ≤ Rad }.Finite := by
  have hsurj := hRH.1
  obtain ⟨Q, hQch, _, hQhd, hQlst⟩ := exists_coneWalk_of_relDist hsurj 1 c
  let Q_G : Set G := { q : G | Sum.inl q ∈ Q }
  have hQG_fin : Q_G.Finite :=
    (Q.toFinset.finite_toSet.preimage (f := Sum.inl) (fun x _ y _ h => Sum.inl.inj h)).subset
      (fun q hq => by simpa [Q_G] using hq)
  let N : ℕ := (2 * Rad + 1) + Q.length + (2 * Rad + 1)
  have hS_fin : (SimplePaths (ConeAdj H X) (Sum.inl 1) (Sum.inl b) N).Finite :=
    cone_two_vertex_finite X R C hRH (Sum.inl 1) (Sum.inl b) N
  let V_G : Set G := ⋃ S ∈ SimplePaths (ConeAdj H X) (Sum.inl 1) (Sum.inl b) N,
    { g : G | Sum.inl g ∈ S }
  have hVG_fin : V_G.Finite := by
    refine hS_fin.biUnion fun S _ => ?_
    exact (S.toFinset.finite_toSet.preimage (f := Sum.inl) (fun x _ y _ h => Sum.inl.inj h)).subset
      (fun g hg => by simpa using hg)
  let T : Set G := (fun p : G × G => p.1 * p.2⁻¹) '' (V_G ×ˢ Q_G)
  have hT_fin : T.Finite := (hVG_fin.prod hQG_fin).image _
  refine hT_fin.subset ?_
  rintro u ⟨hu1, hu2⟩
  obtain ⟨P₁, hP1ch, hP1len, hP1hd, hP1lst⟩ := exists_coneWalk_of_relDist hsurj 1 u
  obtain ⟨P₂, hP2ch, hP2len, hP2hd, hP2lst⟩ := exists_coneWalk_of_relDist hsurj (u * c) b
  let uQ : List (ConeV G H) := Q.map (coneAct u)
  have huQch : uQ.IsChain (ConeAdj H X) := coneWalk_map_act X u hQch
  have huQhd : uQ.head? = some (Sum.inl u) := by
    simp only [uQ, List.head?_map, hQhd, Option.map_some, coneAct, mul_one]
  have huQlst : uQ.getLast? = some (Sum.inl (u * c)) := by
    simp only [uQ, List.getLast?_map, hQlst, Option.map_some, coneAct]
  obtain ⟨W₁, hW1ch, hW1len, hW1hd, hW1lst, hW1mem⟩ :=
    coneWalk_glue hP1ch huQch hP1hd hP1lst huQhd huQlst
  obtain ⟨W, hWch, hWlen, hWhd, hWlst, hWmem⟩ :=
    coneWalk_glue hW1ch hP2ch hW1hd hW1lst hP2hd hP2lst
  rcases W with _ | ⟨w₀, wtl⟩
  · simp at hWhd
  have hw0 : w₀ = Sum.inl 1 := by simpa using hWhd
  subst w₀
  obtain ⟨S, hSch, hSnd, hSlen, hShd, hSlst, hSsub⟩ := exists_simple_walk_from hWch
  rw [hWlst] at hSlst
  have hSN : S.length ≤ N := by
    have hqlen : uQ.length = Q.length := List.length_map _
    omega
  have hSmem : S ∈ SimplePaths (ConeAdj H X) (Sum.inl 1) (Sum.inl b) N :=
    ⟨hSN, hSch, hSnd, hShd, hSlst⟩
  have hS_in : ∀ v ∈ S, v ∈ P₁ ∨ v ∈ uQ ∨ v ∈ P₂ := by
    intro v hv
    rcases hWmem v (hSsub v hv) with h1 | h2
    · rcases hW1mem v h1 with ha | hb'
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb')
    · exact Or.inr (Or.inr h2)
  have hSne : S ≠ [] := by intro h; rw [h] at hShd; simp at hShd
  have hS0 : 0 < S.length := List.length_pos_of_ne_nil hSne
  have hS0_eq : S[0]'hS0 = Sum.inl 1 := by
    have := List.head?_eq_some_iff.mp hShd
    obtain ⟨tl, htl⟩ := this
    simp [htl]
  have hP1_has1 : Sum.inl (1 : G) ∈ P₁ := by
    obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hP1hd
    simp [htl]
  -- Helper: no vertex of P₁ can be within 2 steps of P₂
  have hP1_pref : ∀ v ∈ P₁, ∃ L : List (ConeV G H), L.IsChain (ConeAdj H X) ∧
      L.length ≤ P₁.length ∧ L.head? = some (Sum.inl 1) ∧ L.getLast? = some v := by
    intro v hv
    obtain ⟨a₁, a₂, heq⟩ := List.append_of_mem hv
    have h1 : (a₁ ++ [v]).IsChain (ConeAdj H X) := by
      have : P₁ = (a₁ ++ [v]) ++ a₂ := by simpa [List.append_assoc] using heq
      rw [this] at hP1ch
      exact (List.isChain_append.mp hP1ch).1
    refine ⟨a₁ ++ [v], h1, ?_, ?_, by simp⟩
    · rw [heq]; simp
    · rw [heq] at hP1hd
      cases a₁ with
      | nil => simpa using hP1hd
      | cons x xs => simpa using hP1hd
  have hP2_suff : ∀ v ∈ P₂, ∃ L : List (ConeV G H), L.IsChain (ConeAdj H X) ∧
      L.length ≤ P₂.length ∧ L.head? = some v ∧ L.getLast? = some (Sum.inl b) := by
    intro v hv
    obtain ⟨b₁, b₂, heq⟩ := List.append_of_mem hv
    rw [heq] at hP2ch hP2lst
    have h2 : (v :: b₂).IsChain (ConeAdj H X) := (List.isChain_append.mp hP2ch).2.1
    refine ⟨v :: b₂, h2, by rw [heq]; simp, rfl, ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hP2lst
    exact hP2lst
  have hnot_P1_b : Sum.inl b ∉ P₁ := by
    intro hmem
    obtain ⟨L, hLch, hLlen, hLhd, hLlst⟩ := hP1_pref (Sum.inl b) hmem
    have hd := relDist_le_coneWalk_length X hLch hLhd hLlst
    omega
  -- Choose the maximum index `i < S.length` with `S[i] ∈ P₁`
  let Idx : Finset ℕ := (Finset.range S.length).filter (fun j => ∃ hj : j < S.length, S[j]'hj ∈ P₁)
  have hIdx_ne : Idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hS0, hS0, hS0_eq ▸ hP1_has1⟩⟩
  let i : ℕ := Idx.max' hIdx_ne
  have hi_mem : i ∈ Idx := Finset.max'_mem Idx hIdx_ne
  have hi_lt : i < S.length := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
  have hi_P1 : S[i]'hi_lt ∈ P₁ := (Finset.mem_filter.mp hi_mem).2.choose_spec
  have hi_max : ∀ j (hj : j < S.length), i < j → S[j]'hj ∉ P₁ := by
    intro j hj hgt hmem
    have hj_in : j ∈ Idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hmem⟩
    have hle := Finset.le_max' Idx j hj_in
    omega
  have hlast_eq : S[S.length - 1]'(by omega) = Sum.inl b := by
    have h1 := List.getLast?_eq_some_getLast hSne
    rw [hSlst] at h1
    have h2 : S.getLast hSne = Sum.inl b := Option.some.inj h1.symm
    rw [List.getLast_eq_getElem] at h2
    exact h2
  have hi_lt1 : i + 1 < S.length := by
    by_contra hge
    have heq : i = S.length - 1 := by omega
    have : S[i]'hi_lt = Sum.inl b := by
      have h1 : S[i]'hi_lt = S[S.length - 1]'(by omega) := by congr 1
      rw [h1, hlast_eq]
    exact hnot_P1_b (this ▸ hi_P1)
  have hadj_i : ConeAdj H X (S[i]'hi_lt) (S[i + 1]'hi_lt1) :=
    (List.isChain_iff_getElem.mp hSch) i hi_lt1
  have hi1_not_P1 : S[i + 1]'hi_lt1 ∉ P₁ := hi_max (i + 1) hi_lt1 (by omega)
  have hi1_not_P2 : S[i + 1]'hi_lt1 ∉ P₂ := by
    intro hmem
    obtain ⟨L₁, hL1ch, hL1len, hL1hd, hL1lst⟩ := hP1_pref (S[i]'hi_lt) hi_P1
    obtain ⟨L₂, hL2ch, hL2len, hL2hd, hL2lst⟩ := hP2_suff (S[i + 1]'hi_lt1) hmem
    have hcat : (L₁ ++ L₂).IsChain (ConeAdj H X) := by
      refine hL1ch.append hL2ch (fun x hx y hy => ?_)
      have hx' : x = S[i]'hi_lt := by rw [hL1lst] at hx; exact Option.some.inj hx.symm
      have hy' : y = S[i + 1]'hi_lt1 := by rw [hL2hd] at hy; exact Option.some.inj hy.symm
      rw [hx', hy']; exact hadj_i
    have hcat_hd : (L₁ ++ L₂).head? = some (Sum.inl 1) := by
      rcases L₁ with _ | ⟨x, xs⟩
      · simp at hL1hd
      · simpa using hL1hd
    have hcat_lst : (L₁ ++ L₂).getLast? = some (Sum.inl b) := by
      have hL2ne : L₂ ≠ [] := by intro h; rw [h] at hL2hd; simp at hL2hd
      rw [List.getLast?_append_of_ne_nil _ hL2ne, hL2lst]
    have hd := relDist_le_coneWalk_length X hcat hcat_hd hcat_lst
    simp only [List.length_append] at hd
    omega
  -- Extract a `Sum.inl g` in `S ∩ uQ`
  have hex_inl : ∃ g : G, Sum.inl g ∈ S ∧ Sum.inl g ∈ uQ := by
    cases hv1 : S[i + 1]'hi_lt1 with
    | inl g =>
      have hmemS : Sum.inl g ∈ S := hv1 ▸ List.getElem_mem hi_lt1
      rcases hS_in (Sum.inl g) hmemS with h1 | h2 | h3
      · exact False.elim (hi1_not_P1 (hv1 ▸ h1))
      · exact ⟨g, hmemS, h2⟩
      · exact False.elim (hi1_not_P2 (hv1 ▸ h3))
    | inr c₀ =>
      have hi_lt2 : i + 2 < S.length := by
        by_contra hge
        have heq : i + 1 = S.length - 1 := by omega
        have : S[i + 1]'hi_lt1 = Sum.inl b := by
          have h1 : S[i + 1]'hi_lt1 = S[S.length - 1]'(by omega) := by congr 1
          rw [h1, hlast_eq]
        rw [hv1] at this
        cases this
      have hadj_i1 : ConeAdj H X (S[i + 1]'hi_lt1) (S[i + 2]'hi_lt2) :=
        (List.isChain_iff_getElem.mp hSch) (i + 1) hi_lt2
      cases hv2 : S[i + 2]'hi_lt2 with
      | inr c₁ =>
        rw [hv1, hv2] at hadj_i1
        exact False.elim hadj_i1
      | inl g =>
        have hmemS : Sum.inl g ∈ S := hv2 ▸ List.getElem_mem hi_lt2
        have hi2_not_P1 : S[i + 2]'hi_lt2 ∉ P₁ := hi_max (i + 2) hi_lt2 (by omega)
        have hi2_not_P2 : S[i + 2]'hi_lt2 ∉ P₂ := by
          intro hmem
          obtain ⟨L₁, hL1ch, hL1len, hL1hd, hL1lst⟩ := hP1_pref (S[i]'hi_lt) hi_P1
          obtain ⟨L₂, hL2ch, hL2len, hL2hd, hL2lst⟩ := hP2_suff (S[i + 2]'hi_lt2) hmem
          have hmid : (S[i + 1]'hi_lt1 :: L₂).IsChain (ConeAdj H X) := by
            rcases L₂ with _ | ⟨y, ys⟩
            · simp at hL2hd
            have hy : y = S[i + 2]'hi_lt2 := by simpa using hL2hd
            subst y
            exact List.isChain_cons_cons.mpr ⟨hadj_i1, hL2ch⟩
          have hcat : (L₁ ++ (S[i + 1]'hi_lt1 :: L₂)).IsChain (ConeAdj H X) := by
            refine hL1ch.append hmid (fun x hx y hy => ?_)
            have hx' : x = S[i]'hi_lt := by rw [hL1lst] at hx; exact Option.some.inj hx.symm
            have hy' : y = S[i + 1]'hi_lt1 := (by simpa using hy : S[i + 1]'hi_lt1 = y).symm
            rw [hx', hy']; exact hadj_i
          have hcat_hd : (L₁ ++ (S[i + 1]'hi_lt1 :: L₂)).head? = some (Sum.inl 1) := by
            rcases L₁ with _ | ⟨x, xs⟩
            · simp at hL1hd
            · simpa using hL1hd
          have hcat_lst : (L₁ ++ (S[i + 1]'hi_lt1 :: L₂)).getLast? = some (Sum.inl b) := by
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rcases L₂ with _ | ⟨y, ys⟩
            · simp at hL2hd
            · simpa using hL2lst
          have hd := relDist_le_coneWalk_length X hcat hcat_hd hcat_lst
          simp only [List.length_append, List.length_cons] at hd
          omega
        rcases hS_in (Sum.inl g) hmemS with h1 | h2 | h3
        · exact False.elim (hi2_not_P1 (hv2 ▸ h1))
        · exact ⟨g, hmemS, h2⟩
        · exact False.elim (hi2_not_P2 (hv2 ▸ h3))
  obtain ⟨g, hgS, hguQ⟩ := hex_inl
  obtain ⟨v, hvQ, hvu⟩ := List.mem_map.mp hguQ
  rcases v with q | cq
  · have hqeq : u * q = g := Sum.inl.inj hvu
    refine ⟨(g, q), ⟨Set.mem_biUnion hSmem hgS, hvQ⟩, ?_⟩
    rw [← hqeq]; group
  · simp [coneAct] at hvu

end Acylindricity

/- Part 3: Uniform bounded overlap of non-commensurable loxodromic axes -/

section UniformOverlap
open scoped Classical
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ}

lemma zpow_natAbs_eq_cond_pow (g : G) (k : ℤ) :
    g ^ k = (cond (decide (0 ≤ k)) g g⁻¹) ^ k.natAbs := by
  by_cases h : 0 ≤ k
  · simp only [decide_eq_true h, cond_true]
    rw [← zpow_natCast, Int.natAbs_of_nonneg h]
  · simp only [decide_eq_false h, cond_false]
    have hneg : -(k.natAbs : ℤ) = k := by omega
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, hneg]

lemma uniform_bounded_overlap
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hTF : TF G) (hRH : RHData G H m X R C)
    {U₀ V₀ : G} (hU1 : U₀ ≠ 1)
    (hnc : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsConj (U₀ ^ a) (V₀ ^ b))
    {C_U C_V : ℕ}
    (hlinU : ∀ s : ℤ, 2 * s.natAbs ≤ relDist H X 1 (U₀ ^ s) + C_U)
    (hlinV : ∀ s : ℤ, 2 * s.natAbs ≤ relDist H X 1 (V₀ ^ s) + C_V)
    (R_ov : ℕ) :
    ∃ K_max : ℕ, ∀ (v : G) (ε : Bool) (t : ℕ → ℤ),
      ¬ (∀ k ≤ K_max, relDist H X (v * (cond ε U₀ U₀⁻¹) ^ k) (V₀ ^ (t k)) ≤ R_ov) := by
  have hsurj := hRH.1
  let M : ℕ := (6 * R_ov + 10 + C_U) / 2 + 1
  let D_M : ℕ := relDist H X 1 (U₀ ^ M)
  have hDM_ge : 6 * R_ov + 10 ≤ D_M := by
    have h := hlinU (M : ℤ)
    simp only [zpow_natCast, Int.natAbs_natCast] at h
    dsimp only [D_M, M] at h ⊢
    omega
  have hDM_eq : ∀ ε : Bool, relDist H X 1 ((cond ε U₀ U₀⁻¹) ^ M) = D_M := by
    intro ε; cases ε
    · simp only [cond_false, inv_pow, relDist, inv_one, one_mul, relLen_inv hsurj, D_M]
    · simp only [cond_true, D_M]
  let S_max : ℕ := D_M + 2 * R_ov + C_V
  let S_fin : Finset ℤ := Finset.Icc (-(S_max : ℤ)) (S_max : ℤ)
  let U_all : Set G :=
    ⋃ (ε : Bool), ⋃ s ∈ S_fin.filter (fun s => 4 * R_ov + 5 ≤ relDist H X 1 (V₀ ^ s)),
      { u : G | relDist H X 1 u ≤ R_ov ∧
        relDist H X (u * (cond ε U₀ U₀⁻¹) ^ M) (V₀ ^ s) ≤ R_ov }
  have hU_fin : U_all.Finite := by
    refine Set.finite_iUnion fun ε => (S_fin.filter _).finite_toSet.biUnion fun s hs => ?_
    have hsb : 4 * R_ov + 5 ≤ relDist H X 1 (V₀ ^ s) := (Finset.mem_filter.mp hs).2
    exact acylindricity_finite X R C hRH (V₀ ^ s) ((cond ε U₀ U₀⁻¹) ^ M) R_ov hsb
  let U_fs : Finset G := hU_fin.toFinset
  refine ⟨M + U_fs.card, ?_⟩
  intro v ε t hall
  let U_ε : G := cond ε U₀ U₀⁻¹
  let u_fn : ℕ → G := fun k => V₀ ^ (-(t k)) * v * U_ε ^ k
  have hmaps : ∀ k ∈ Finset.range (U_fs.card + 1), u_fn k ∈ U_fs := by
    intro k hk
    have hk_lt : k < U_fs.card + 1 := Finset.mem_range.mp hk
    have hk1 : relDist H X (v * U_ε ^ k) (V₀ ^ (t k)) ≤ R_ov := hall k (by omega)
    have hk2 : relDist H X (v * U_ε ^ (k + M)) (V₀ ^ (t (k + M))) ≤ R_ov := hall (k + M) (by omega)
    let s : ℤ := t (k + M) - t k
    have hd1 : relDist H X 1 (u_fn k) ≤ R_ov := by
      have h := relDist_mul_left (H := H) (X := X) (V₀ ^ (t k)) 1 (u_fn k)
      rw [mul_one] at h
      have heq : V₀ ^ (t k) * u_fn k = v * U_ε ^ k := by
        dsimp only [u_fn]; rw [← mul_assoc, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      rw [heq] at h
      rw [← h, relDist_comm hsurj]
      exact hk1
    have hd2 : relDist H X (u_fn k * U_ε ^ M) (V₀ ^ s) ≤ R_ov := by
      have h := relDist_mul_left (H := H) (X := X) (V₀ ^ (t k)) (u_fn k * U_ε ^ M) (V₀ ^ s)
      have he1 : V₀ ^ (t k) * (u_fn k * U_ε ^ M) = v * U_ε ^ (k + M) := by
        dsimp only [u_fn]
        calc V₀ ^ (t k) * (V₀ ^ (-(t k)) * v * U_ε ^ k * U_ε ^ M)
            = (V₀ ^ (t k) * V₀ ^ (-(t k))) * v * (U_ε ^ k * U_ε ^ M) := by group
          _ = v * U_ε ^ (k + M) := by rw [← zpow_add, add_neg_cancel, zpow_zero, one_mul, ← pow_add]
      have he2 : V₀ ^ (t k) * V₀ ^ s = V₀ ^ (t (k + M)) := by
        dsimp only [s]; rw [← zpow_add, add_sub_cancel]
      rw [he1, he2] at h
      rw [← h]
      exact hk2
    have hdist_uM : relDist H X (u_fn k) (u_fn k * U_ε ^ M) = D_M := by
      have h := relDist_mul_left (H := H) (X := X) (u_fn k) 1 (U_ε ^ M)
      rw [mul_one, hDM_eq ε] at h
      exact h
    have htri1 := relDist_triangle hsurj (u_fn k) 1 (V₀ ^ s)
    have htri2 := relDist_triangle hsurj (u_fn k) (V₀ ^ s) (u_fn k * U_ε ^ M)
    have htri3 := relDist_triangle hsurj 1 (u_fn k) (u_fn k * U_ε ^ M)
    have htri4 := relDist_triangle hsurj 1 (u_fn k * U_ε ^ M) (V₀ ^ s)
    have hc1 := relDist_comm hsurj 1 (u_fn k)
    have hc2 := relDist_comm hsurj (u_fn k * U_ε ^ M) (V₀ ^ s)
    have hs_ge : 4 * R_ov + 5 ≤ relDist H X 1 (V₀ ^ s) := by omega
    have hs_le : relDist H X 1 (V₀ ^ s) ≤ D_M + 2 * R_ov := by omega
    have hs_abs : s.natAbs ≤ S_max := by
      have hl := hlinV s
      dsimp only [S_max]; omega
    have hs_mem : s ∈ S_fin.filter (fun s => 4 * R_ov + 5 ≤ relDist H X 1 (V₀ ^ s)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hs_ge⟩
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_iUnion.mpr ⟨ε, Set.mem_biUnion hs_mem ⟨hd1, hd2⟩⟩
  have hcard : U_fs.card < (Finset.range (U_fs.card + 1)).card := by simp
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hlt_or : k₁ < k₂ ∨ k₂ < k₁ := Nat.lt_or_gt_of_ne hne
  suffices hpair : ∀ a b : ℕ, a < b → u_fn a = u_fn b → False by
    rcases hlt_or with h | h
    · exact hpair k₁ k₂ h heq
    · exact hpair k₂ k₁ h heq.symm
  intro a b hab hu_eq
  have hconj_eq : v * U_ε ^ (b - a) * v⁻¹ = V₀ ^ (t b - t a) := by
    have h1 : V₀ ^ (t b) * u_fn a * (U_ε ^ a)⁻¹ = V₀ ^ (t b) * u_fn b * (U_ε ^ a)⁻¹ := by
      rw [hu_eq]
    dsimp only [u_fn] at h1
    have hL : V₀ ^ (t b) * (V₀ ^ (-(t a)) * v * U_ε ^ a) * (U_ε ^ a)⁻¹ = V₀ ^ (t b - t a) * v := by
      have : V₀ ^ (t b) * V₀ ^ (-(t a)) = V₀ ^ (t b - t a) := by rw [← zpow_add, sub_eq_add_neg]
      calc V₀ ^ (t b) * (V₀ ^ (-(t a)) * v * U_ε ^ a) * (U_ε ^ a)⁻¹
          = (V₀ ^ (t b) * V₀ ^ (-(t a))) * v * (U_ε ^ a * (U_ε ^ a)⁻¹) := by group
        _ = V₀ ^ (t b - t a) * v := by rw [this, mul_inv_cancel, mul_one]
    have hR : V₀ ^ (t b) * (V₀ ^ (-(t b)) * v * U_ε ^ b) * (U_ε ^ a)⁻¹ = v * U_ε ^ (b - a) := by
      have hba : U_ε ^ b * (U_ε ^ a)⁻¹ = U_ε ^ (b - a) := by
        have hadd : b = (b - a) + a := by omega
        conv_lhs => rw [hadd, pow_add]
        rw [mul_inv_cancel_right]
      calc V₀ ^ (t b) * (V₀ ^ (-(t b)) * v * U_ε ^ b) * (U_ε ^ a)⁻¹
          = (V₀ ^ (t b) * V₀ ^ (-(t b))) * v * (U_ε ^ b * (U_ε ^ a)⁻¹) := by group
        _ = v * U_ε ^ (b - a) := by rw [← zpow_add, add_neg_cancel, zpow_zero, one_mul, hba]
    rw [hL, hR] at h1
    calc v * U_ε ^ (b - a) * v⁻¹ = (V₀ ^ (t b - t a) * v) * v⁻¹ := by rw [h1]
      _ = V₀ ^ (t b - t a) := by group
  let mZ : ℤ := if ε then ((b - a : ℕ) : ℤ) else -((b - a : ℕ) : ℤ)
  have hmZ_ne : mZ ≠ 0 := by
    dsimp only [mZ]; cases ε <;> simp <;> omega
  have hUmZ : U_ε ^ (b - a) = U₀ ^ mZ := by
    dsimp only [U_ε, mZ]; cases ε
    · simp [inv_pow, ← zpow_natCast, zpow_neg]
    · simp [zpow_natCast]
  rw [hUmZ] at hconj_eq
  have hnZ_ne : t b - t a ≠ 0 := by
    intro h0
    rw [h0, zpow_zero] at hconj_eq
    have hU0 : U₀ ^ mZ = 1 := by
      have := congrArg (fun x => v⁻¹ * x * v) hconj_eq
      simpa [mul_assoc] using this
    have hUabs : U₀ ^ mZ.natAbs = 1 := by
      by_cases hpos : 0 ≤ mZ
      · rw [← zpow_natCast, Int.natAbs_of_nonneg hpos]; exact hU0
      · have hneg : (mZ.natAbs : ℤ) = -mZ := by omega
        rw [← zpow_natCast, hneg, zpow_neg, hU0, inv_one]
    exact hU1 (hTF U₀ mZ.natAbs (Int.natAbs_ne_zero.mpr hmZ_ne) hUabs)
  exact hnc mZ (t b - t a) hmZ_ne hnZ_ne (isConj_iff.mpr ⟨v, hconj_eq⟩)

end UniformOverlap

/- Part 4: General hyperbolic tools and alternating broken-geodesic ping-pong -/

section HyperbolicTools
open scoped Classical
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ} {X : Fin m → G}
variable (hsurj : Function.Surjective (Monoid.Coprod.lift (FreeGroup.lift X) H.subtype))

include hsurj in
lemma near_geod_of_g2_gen {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {a b x : G} {γab : ℕ → G} (hγab : IsGeod (relDist H X) a b γab)
    {C : ℕ} (hg2 : g2 H X a b x ≤ C) :
    ∃ i ≤ relDist H X a b, relDist H X x (γab i) ≤ C / 2 + 2 * δ + 1 := by
  set s := C / 2 + δ + 1
  by_cases ha : relDist H X a x ≤ s
  · exact ⟨0, Nat.zero_le _, by rw [hγab.1, relDist_comm hsurj]; omega⟩
  by_cases hb : relDist H X x b ≤ s
  · exact ⟨relDist H X a b, le_rfl, by rw [hγab.2.1]; omega⟩
  obtain ⟨γax, hγax⟩ := exists_geod hsurj a x
  obtain ⟨γxb, hγxb⟩ := exists_geod hsurj x b
  have hsp := hthin a x b γax γxb (fun i => γab (relDist H X a b - i))
    hγax hγxb (isGeod_rev hsurj hγab) (relDist H X a x - s) (by omega)
  rcases hsp with ⟨j, hj, hdj⟩ | ⟨k, hk, hdk⟩
  · exfalso
    have h1 := hγax.2.2 0 (relDist H X a x - s) (Nat.zero_le _) (by omega)
    rw [hγax.1] at h1
    have h2 := hγax.2.2 (relDist H X a x - s) (relDist H X a x) (by omega) le_rfl
    rw [hγax.2.1] at h2
    have h3 := hγxb.2.2 0 j (Nat.zero_le _) hj
    rw [hγxb.1] at h3
    have h4 := hγxb.2.2 j (relDist H X x b) hj le_rfl
    rw [hγxb.2.1] at h4
    have ht1 := relDist_triangle hsurj a (γax (relDist H X a x - s)) (γxb j)
    have ht2 := relDist_triangle hsurj a (γxb j) b
    have ht3 := relDist_triangle hsurj (γax (relDist H X a x - s)) (γxb j) x
    have hc1 := relDist_comm hsurj (γxb j) x
    have hc2 := relDist_comm hsurj b x
    unfold g2 at hg2
    have htri_abx := relDist_triangle hsurj a x b
    omega
  · refine ⟨relDist H X a b - k, by omega, ?_⟩
    have hpx := hγax.2.2 (relDist H X a x - s) (relDist H X a x) (by omega) le_rfl
    rw [hγax.2.1] at hpx
    have htri := relDist_triangle hsurj x (γax (relDist H X a x - s))
      (γab (relDist H X a b - k))
    have hc := relDist_comm hsurj x (γax (relDist H X a x - s))
    omega

include hsurj in
lemma g2_shift (x y w x' y' w' : G) :
    g2 H X x' y' w' ≤ g2 H X x y w +
      2 * relDist H X x x' + 2 * relDist H X y y' + 2 * relDist H X w w' := by
  unfold g2
  have h1 := relDist_triangle hsurj x' x w
  have h2 := relDist_triangle hsurj x' w w'
  have h3 := relDist_triangle hsurj y' y w
  have h4 := relDist_triangle hsurj y' w w'
  have h5 := relDist_triangle hsurj x x' y'
  have h6 := relDist_triangle hsurj x y' y
  have hc1 := relDist_comm hsurj x x'
  have hc2 := relDist_comm hsurj y y'
  omega

include hsurj in
lemma geod_sub {a b : G} {γ : ℕ → G} (hγ : IsGeod (relDist H X) a b γ)
    {i₁ i₂ : ℕ} (h1 : i₁ ≤ relDist H X a b) (h2 : i₂ ≤ relDist H X a b) :
    ∃ γ' : ℕ → G, IsGeod (relDist H X) (γ i₁) (γ i₂) γ' ∧
      ∀ t ≤ relDist H X (γ i₁) (γ i₂), ∃ j ≤ relDist H X a b, γ' t = γ j := by
  by_cases hle : i₁ ≤ i₂
  · have hd : relDist H X (γ i₁) (γ i₂) = i₂ - i₁ := hγ.2.2 i₁ i₂ hle h2
    refine ⟨fun t => γ (i₁ + t), ⟨by simp, by dsimp only; rw [hd, Nat.add_sub_of_le hle], ?_⟩, ?_⟩
    · intro r s hrs hs
      rw [hd] at hs
      have h := hγ.2.2 (i₁ + r) (i₁ + s) (by omega) (by omega)
      dsimp only; rw [h]; omega
    · intro t ht
      rw [hd] at ht
      exact ⟨i₁ + t, by omega, rfl⟩
  · have hge : i₂ ≤ i₁ := by omega
    have hd : relDist H X (γ i₁) (γ i₂) = i₁ - i₂ := by
      rw [relDist_comm hsurj]; exact hγ.2.2 i₂ i₁ hge h1
    refine ⟨fun t => γ (i₁ - t), ⟨by simp, by dsimp only; rw [hd, Nat.sub_sub_self hge], ?_⟩, ?_⟩
    · intro r s hrs hs
      rw [hd] at hs
      dsimp only
      rw [relDist_comm hsurj]
      have h := hγ.2.2 (i₁ - s) (i₁ - r) (by omega) (by omega)
      rw [h]; omega
    · intro t ht
      rw [hd] at ht
      exact ⟨i₁ - t, by omega, rfl⟩

include hsurj in
lemma quad_geod_near {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {a b c d : G} {γab γcd : ℕ → G}
    (hab : IsGeod (relDist H X) a b γab) (hcd : IsGeod (relDist H X) c d γcd)
    {D : ℕ} (hac : relDist H X a c ≤ D) (hbd : relDist H X b d ≤ D)
    {t : ℕ} (ht : t ≤ relDist H X a b) :
    ∃ j ≤ relDist H X c d, relDist H X (γab t) (γcd j) ≤ D + 2 * δ := by
  obtain ⟨γbd, hγbd⟩ := exists_geod hsurj b d
  obtain ⟨γda, hγda⟩ := exists_geod hsurj d a
  obtain ⟨γac, hγac⟩ := exists_geod hsurj a c
  have h1 := hthin a b d γab γbd γda hab hγbd hγda t ht
  rcases h1 with ⟨j, hj, hdj⟩ | ⟨k, hk, hdk⟩
  · refine ⟨relDist H X c d, le_rfl, ?_⟩
    rw [hcd.2.1]
    have hjd := hγbd.2.2 j (relDist H X b d) hj le_rfl
    rw [hγbd.2.1] at hjd
    have htri := relDist_triangle hsurj (γab t) (γbd j) d
    omega
  · have h2 := hthin d a c γda γac γcd hγda hγac hcd k hk
    rcases h2 with ⟨r, hr, hdr⟩ | ⟨s, hs, hds⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [hcd.1]
      have hrc := hγac.2.2 r (relDist H X a c) hr le_rfl
      rw [hγac.2.1] at hrc
      have htri1 := relDist_triangle hsurj (γab t) (γda k) (γac r)
      have htri2 := relDist_triangle hsurj (γab t) (γac r) c
      omega
    · refine ⟨s, hs, ?_⟩
      have htri := relDist_triangle hsurj (γab t) (γda k) (γcd s)
      omega

include hsurj in
lemma quad_geod_interior_near {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {a b c d : G} {γab γcd : ℕ → G}
    (hab : IsGeod (relDist H X) a b γab) (hcd : IsGeod (relDist H X) c d γcd)
    {D : ℕ} (hac : relDist H X a c ≤ D) (hbd : relDist H X b d ≤ D)
    {i : ℕ} (hi1 : D + 2 * δ + 1 ≤ i) (hi2 : i + D + 2 * δ + 1 ≤ relDist H X a b) :
    ∃ j ≤ relDist H X c d, relDist H X (γab i) (γcd j) ≤ 2 * δ := by
  have hi_le : i ≤ relDist H X a b := by omega
  obtain ⟨γbd, hγbd⟩ := exists_geod hsurj b d
  obtain ⟨γda, hγda⟩ := exists_geod hsurj d a
  obtain ⟨γac, hγac⟩ := exists_geod hsurj a c
  have h1 := hthin a b d γab γbd γda hab hγbd hγda i hi_le
  rcases h1 with ⟨j, hj, hdj⟩ | ⟨k, hk, hdk⟩
  · exfalso
    have hjb := hγbd.2.2 0 j (Nat.zero_le _) hj
    rw [hγbd.1] at hjb
    have hib := hab.2.2 i (relDist H X a b) hi_le le_rfl
    rw [hab.2.1] at hib
    have htri := relDist_triangle hsurj (γab i) (γbd j) b
    have hc := relDist_comm hsurj b (γbd j)
    omega
  · have h2 := hthin d a c γda γac γcd hγda hγac hcd k hk
    rcases h2 with ⟨r, hr, hdr⟩ | ⟨s, hs, hds⟩
    · exfalso
      have hra := hγac.2.2 0 r (Nat.zero_le _) hr
      rw [hγac.1] at hra
      have hia := hab.2.2 0 i (Nat.zero_le _) hi_le
      rw [hab.1] at hia
      have htri1 := relDist_triangle hsurj a (γac r) (γda k)
      have htri2 := relDist_triangle hsurj a (γda k) (γab i)
      have hc1 := relDist_comm hsurj (γda k) (γac r)
      have hc2 := relDist_comm hsurj (γab i) (γda k)
      omega
    · refine ⟨s, hs, ?_⟩
      have htri := relDist_triangle hsurj (γab i) (γda k) (γcd s)
      omega

include hsurj in
lemma broken_geod_fwd {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    (p : ℕ → G) (n C_c L_min : ℕ)
    (hL : C_c + 8 * δ + 6 ≤ L_min)
    (hstep : ∀ i < n, L_min ≤ relDist H X (p i) (p (i + 1)))
    (hcorner : ∀ i, 1 ≤ i → i < n → g2 H X (p (i - 1)) (p (i + 1)) (p i) ≤ C_c) :
    (∀ k, 1 ≤ k → k < n → g2 H X (p 0) (p (k + 1)) (p k) ≤ C_c + 8 * δ + 5) ∧
    (∀ k ≤ n, k ≤ relDist H X (p 0) (p k)) := by
  have hg2 : ∀ k, 1 ≤ k → k < n → g2 H X (p 0) (p (k + 1)) (p k) ≤ C_c + 8 * δ + 5 := by
    intro k hk hkn
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact (hcorner 1 le_rfl hkn).trans (by omega)
      · have ih' := ih (by omega) (by omega)
        have hsym := g2_add_symm hsurj (p 0) (p k) (p (k + 1))
        have hdstep := hstep k (by omega)
        have h4 := four_point hsurj hthin (p (k + 1)) (p k) (p 0) (p (k + 2))
        have hcorn : g2 H X (p k) (p (k + 2)) (p (k + 1)) ≤ C_c := by
          simpa using hcorner (k + 1) (by omega) hkn
        have hc1 := g2_comm hsurj (p k) (p 0) (p (k + 1))
        have hc2 := g2_comm hsurj (p 0) (p (k + 2)) (p (k + 1))
        change g2 H X (p 0) (p (k + 2)) (p (k + 1)) ≤ C_c + 8 * δ + 5
        omega
  refine ⟨hg2, ?_⟩
  intro k hk
  induction k with
  | zero => simp [relDist_self]
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have := hstep 0 (by omega)
      omega
    · have ih' := ih (by omega)
      have hgk := hg2 k (by omega) (by omega)
      have hdstep := hstep k (by omega)
      have hc := relDist_comm hsurj (p k) (p (k + 1))
      unfold g2 at hgk
      have htri := relDist_triangle hsurj (p 0) (p k) (p (k + 1))
      omega

include hsurj in
lemma broken_geod_interior {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    (p : ℕ → G) (n C_c L_min : ℕ)
    (hL : C_c + 16 * δ + 11 ≤ L_min)
    (hstep : ∀ i < n, L_min ≤ relDist H X (p i) (p (i + 1)))
    (hcorner : ∀ i, 1 ≤ i → i < n → g2 H X (p (i - 1)) (p (i + 1)) (p i) ≤ C_c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    g2 H X (p 0) (p n) (p k) ≤ C_c + 16 * δ + 10 := by
  have hfwd := (broken_geod_fwd hsurj hthin p n C_c L_min (by omega) hstep hcorner).1 k hk1 hkn
  let q : ℕ → G := fun i => p (n - i)
  have hq_step : ∀ i < n, L_min ≤ relDist H X (q i) (q (i + 1)) := by
    intro i hi
    dsimp only [q]
    rw [relDist_comm hsurj]
    have heq : n - i = (n - (i + 1)) + 1 := by omega
    rw [heq]
    exact hstep (n - (i + 1)) (by omega)
  have hq_corner : ∀ i, 1 ≤ i → i < n → g2 H X (q (i - 1)) (q (i + 1)) (q i) ≤ C_c := by
    intro i hi1 hin
    dsimp only [q]
    rw [g2_comm hsurj]
    have h1 : n - (i + 1) = (n - i) - 1 := by omega
    have h2 : n - (i - 1) = (n - i) + 1 := by omega
    rw [h1, h2]
    exact hcorner (n - i) (by omega) (by omega)
  have hbwd : g2 H X (p n) (p k) (p (k + 1)) ≤ C_c + 8 * δ + 5 := by
    by_cases h1 : n - k = 1
    · have hne : n = k + 1 := by omega
      subst hne
      unfold g2
      rw [relDist_self, relDist_comm hsurj (p (k + 1)) (p k)]
      omega
    · have hb := (broken_geod_fwd hsurj hthin q n C_c L_min (by omega) hq_step hq_corner).1
        (n - k - 1) (by omega) (by omega)
      dsimp only [q] at hb
      have h0 : n - 0 = n := by omega
      have h2 : n - (n - k - 1 + 1) = k := by omega
      have h3 : n - (n - k - 1) = k + 1 := by omega
      rw [h0, h2, h3] at hb
      exact hb
  have h4 := four_point hsurj hthin (p k) (p 0) (p n) (p (k + 1))
  have hsym := g2_add_symm hsurj (p n) (p k) (p (k + 1))
  have hdstep := hstep k hkn
  have hc := g2_comm hsurj (p n) (p (k + 1)) (p k)
  omega

lemma lox_axis_prep
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hTF : TF G) (hRH : RHData G H m X R C)
    {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    (g : G) (hglox : ∀ k : ℤ, k ≠ 0 → ∀ h ∈ H, ¬ IsConj (g ^ k) h) :
    ∃ (p : ℕ) (a : G), 1 ≤ p ∧
      (∀ v : G, relDist H X 1 (a⁻¹ * g ^ p * a) ≤ relDist H X v ((a⁻¹ * g ^ p * a) * v)) ∧
      24 * δ + 20 ≤ relDist H X 1 (a⁻¹ * g ^ p * a) := by
  have hsurj := hRH.1
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact hglox 1 one_ne_zero 1 (Subgroup.one_mem H) (by simpa using IsConj.refl (1 : G))
  set R₀ := 52 * δ + 41
  obtain ⟨Nstar, hNstar⟩ := subH1_centralizer_ball_bound X R C hTF hRH R₀ (3 * R₀ + 1)
  set K := Nstar + 1
  have hK1 : 1 ≤ K := by omega
  have hgK_large : ∀ v : G, 24 * δ + 20 ≤ relDist H X v (g ^ K * v) := by
    rcases circumcenter_dichotomy hsurj hthin g K hK1 with hall | ⟨c, hc⟩
    · exact hall
    · exfalso
      let g' : G := c⁻¹ * g * c
      have hg'1 : g' ≠ 1 := by
        intro h0; apply hg1
        have := congrArg (fun x => c * x * c⁻¹) h0
        simpa [g', mul_assoc] using this
      have hg'lox : ∀ h ∈ H, ¬ IsConj g' h := by
        intro h hh hconj
        apply hglox 1 one_ne_zero h hh
        simpa using (isConj_iff.mpr ⟨c⁻¹, by simp [g']⟩ : IsConj g g').trans hconj
      have hg'pow : ∀ k : ℕ, g' ^ k = c⁻¹ * g ^ k * c := by
        intro k
        have := conj_pow (a := c⁻¹) (b := g) (i := k)
        simpa [g', mul_assoc] using this
      have hg'dist : ∀ k ≤ K, relDist H X 1 (g' ^ k) ≤ R₀ := by
        intro k hk
        rw [hg'pow k]
        have heq : relDist H X 1 (c⁻¹ * g ^ k * c) = relDist H X c (g ^ k * c) := by
          have := relDist_mul_left (H := H) (X := X) c 1 (c⁻¹ * g ^ k * c)
          simpa [mul_assoc] using this.symm
        rw [heq]
        exact hc k hk
      have hunb := subH2_unbounded_orbit X R C hTF hRH g' hg'1 hg'lox (2 * R₀ + 1)
      let M := Nat.find hunb
      have hM : 2 * R₀ + 1 < relDist H X 1 (g' ^ M) := Nat.find_spec hunb
      have hMpos : 1 ≤ M := by
        by_contra h0
        have hM0 : M = 0 := by omega
        rw [hM0, pow_zero, relDist_self] at hM; omega
      have hMprev : relDist H X 1 (g' ^ (M - 1)) ≤ 2 * R₀ + 1 :=
        not_lt.mp (Nat.find_min hunb (show M - 1 < M by omega))
      have hMle : relDist H X 1 (g' ^ M) ≤ 3 * R₀ + 1 := by
        have hpow : g' ^ M = g' ^ (M - 1) * g' := by
          conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
        rw [hpow]
        have htri := relDist_triangle hsurj 1 (g' ^ (M - 1)) (g' ^ (M - 1) * g')
        have hstep : relDist H X (g' ^ (M - 1)) (g' ^ (M - 1) * g') = relDist H X 1 g' := by
          have := relDist_mul_left (H := H) (X := X) (g' ^ (M - 1)) 1 g'
          simpa using this
        have hg'1d : relDist H X 1 g' ≤ R₀ := by simpa using hg'dist 1 hK1
        omega
      obtain ⟨S, hScard, hSmem⟩ := hNstar g' hg'1 hg'lox ⟨M, hM, hMle⟩
      have hmaps : ∀ k ∈ Finset.range (K + 1), g' ^ k ∈ S := by
        intro k hk
        have hkle : k ≤ K := by have := Finset.mem_range.mp hk; omega
        exact hSmem (g' ^ k) (by rw [← pow_succ, ← pow_succ']) (hg'dist k hkle)
      have hcard_lt : S.card < (Finset.range (K + 1)).card := by
        rw [Finset.card_range]; omega
      obtain ⟨i, hi, j, hj, hne, hij⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : g' ^ (j - i) = 1 := by
          have hmul : g' ^ i * g' ^ (j - i) = g' ^ i * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]; exact hij.symm
          exact mul_left_cancel hmul
        exact hg'1 (hTF g' (j - i) (by omega) h1)
      · have h1 : g' ^ (i - j) = 1 := by
          have hmul : g' ^ j * g' ^ (i - j) = g' ^ j * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]; exact hij
          exact mul_left_cancel hmul
        exact hg'1 (hTF g' (i - j) (by omega) h1)
  have hne_d : {r : ℕ | ∃ v : G, relDist H X v (g ^ K * v) = r}.Nonempty :=
    ⟨relDist H X 1 (g ^ K * 1), 1, rfl⟩
  obtain ⟨a, ha⟩ := Nat.sInf_mem hne_d
  have hmin_a : ∀ v : G, relDist H X a (g ^ K * a) ≤ relDist H X v (g ^ K * v) :=
    fun v => ha ▸ Nat.sInf_le ⟨v, rfl⟩
  refine ⟨K, a, hK1, ?_, ?_⟩
  · intro v
    have h1 : relDist H X 1 (a⁻¹ * g ^ K * a) = relDist H X a (g ^ K * a) := by
      have := relDist_mul_left (H := H) (X := X) a 1 (a⁻¹ * g ^ K * a)
      simpa [mul_assoc] using this.symm
    have h2 : relDist H X v ((a⁻¹ * g ^ K * a) * v) = relDist H X (a * v) (g ^ K * (a * v)) := by
      have := relDist_mul_left (H := H) (X := X) a v ((a⁻¹ * g ^ K * a) * v)
      simpa [mul_assoc] using this.symm
    rw [h1, h2]
    exact hmin_a (a * v)
  · have h1 : relDist H X 1 (a⁻¹ * g ^ K * a) = relDist H X a (g ^ K * a) := by
      have := relDist_mul_left (H := H) (X := X) a 1 (a⁻¹ * g ^ K * a)
      simpa [mul_assoc] using this.symm
    rw [h1]
    exact hgK_large a

include hsurj in
lemma axis_pow_props {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {U₀ a : G}
    (hmin : ∀ v : G, relDist H X 1 (a⁻¹ * U₀ * a) ≤ relDist H X v ((a⁻¹ * U₀ * a) * v))
    (hL : 24 * δ + 20 ≤ relDist H X 1 (a⁻¹ * U₀ * a)) :
    let D₀ := relDist H X 1 a
    (∀ s : ℤ, 2 * s.natAbs ≤ relDist H X 1 (U₀ ^ s) + 2 * D₀) ∧
    (∀ (ε : Bool) (N k : ℕ), k ≤ N →
      g2 H X 1 ((cond ε U₀ U₀⁻¹) ^ N) ((cond ε U₀ U₀⁻¹) ^ k) ≤ 20 * δ + 13 + 6 * D₀) ∧
    (∀ (M : ℤ) (γ : ℕ → G), IsGeod (relDist H X) 1 (U₀ ^ M) γ →
      ∀ i ≤ relDist H X 1 (U₀ ^ M),
        ∃ t : ℤ, relDist H X (γ i) (U₀ ^ t) ≤
          relDist H X 1 U₀ + 2 * ((20 * δ + 13 + 6 * D₀) / 2 + 2 * δ + 1)) := by
  intro D₀
  let U₁ : G := a⁻¹ * U₀ * a
  have hmin_inv : ∀ v : G, relDist H X 1 U₁⁻¹ ≤ relDist H X v (U₁⁻¹ * v) := by
    intro v
    have h1 : relDist H X 1 U₁⁻¹ = relDist H X 1 U₁ := by
      unfold relDist; simp [relLen_inv hsurj]
    have h2 : relDist H X v (U₁⁻¹ * v) = relDist H X (U₁⁻¹ * v) (U₁ * (U₁⁻¹ * v)) := by
      rw [relDist_comm hsurj, mul_inv_cancel_left]
    rw [h1, h2]
    exact hmin (U₁⁻¹ * v)
  have hL_inv : 24 * δ + 20 ≤ relDist H X 1 U₁⁻¹ := by
    have h1 : relDist H X 1 U₁⁻¹ = relDist H X 1 U₁ := by
      unfold relDist; simp [relLen_inv hsurj]
    dsimp only [U₁] at h1 ⊢
    omega
  have hU₁_zpow : ∀ s : ℤ, U₁ ^ s = a⁻¹ * U₀ ^ s * a := by
    intro s
    simpa [U₁, mul_assoc] using conj_zpow (a := a⁻¹) (b := U₀) (i := s)
  have hlin : ∀ s : ℤ, 2 * s.natAbs ≤ relDist H X 1 (U₀ ^ s) + 2 * D₀ := by
    intro s
    have hU₁_s : 2 * s.natAbs ≤ relDist H X 1 (U₁ ^ s) := by
      rw [zpow_natAbs_eq_cond_pow U₁ s]
      by_cases h : 0 ≤ s
      · simp only [decide_eq_true h, cond_true]
        exact (pow_progress hsurj hthin hmin hL).2 s.natAbs
      · simp only [decide_eq_false h, cond_false]
        exact (pow_progress hsurj hthin hmin_inv hL_inv).2 s.natAbs
    rw [hU₁_zpow s] at hU₁_s
    have heq : relDist H X 1 (a⁻¹ * U₀ ^ s * a) = relDist H X a (U₀ ^ s * a) := by
      have := relDist_mul_left (H := H) (X := X) a 1 (a⁻¹ * U₀ ^ s * a)
      simpa [mul_assoc] using this.symm
    rw [heq] at hU₁_s
    have ht1 := relDist_triangle hsurj a 1 (U₀ ^ s)
    have ht2 := relDist_triangle hsurj a (U₀ ^ s) (U₀ ^ s * a)
    have hc := relDist_comm hsurj 1 a
    have hstep : relDist H X (U₀ ^ s) (U₀ ^ s * a) = D₀ := by
      have := relDist_mul_left (H := H) (X := X) (U₀ ^ s) 1 a
      simpa [D₀] using this
    omega
  have hg2_all : ∀ (ε : Bool) (N k : ℕ), k ≤ N →
      g2 H X 1 ((cond ε U₀ U₀⁻¹) ^ N) ((cond ε U₀ U₀⁻¹) ^ k) ≤ 20 * δ + 13 + 6 * D₀ := by
    intro ε N k hkN
    by_cases hk0 : k = 0
    · subst hk0; unfold g2; rw [pow_zero, relDist_self, relDist_comm hsurj _ 1]; omega
    by_cases hke : k = N
    · subst hke; unfold g2; rw [relDist_self]; omega
    have hax : g2 H X 1 ((cond ε U₁ U₁⁻¹) ^ N) ((cond ε U₁ U₁⁻¹) ^ k) ≤ 20 * δ + 13 := by
      cases ε
      · exact axis_g2_bound hsurj hthin hmin_inv hL_inv (by omega) (by omega)
      · exact axis_g2_bound hsurj hthin hmin hL (by omega) (by omega)
    have hconj_eps : ∀ r : ℕ, a * (cond ε U₁ U₁⁻¹) ^ r = (cond ε U₀ U₀⁻¹) ^ r * a := by
      intro r
      cases ε
      · have h1 := hU₁_zpow (-(r : ℤ))
        have hL1 : (U₁⁻¹) ^ r = U₁ ^ (-(r : ℤ)) := by rw [inv_pow, ← zpow_natCast, zpow_neg]
        have hR1 : (U₀⁻¹) ^ r = U₀ ^ (-(r : ℤ)) := by rw [inv_pow, ← zpow_natCast, zpow_neg]
        simp only [cond_false, hL1, hR1, h1]; group
      · have h1 := hU₁_zpow (r : ℤ)
        simp only [cond_true, ← zpow_natCast]
        rw [h1]; group
    have hmul := g2_mul_left (H := H) (X := X) a 1 ((cond ε U₁ U₁⁻¹) ^ N) ((cond ε U₁ U₁⁻¹) ^ k)
    rw [mul_one, hconj_eps N, hconj_eps k] at hmul
    rw [← hmul] at hax
    have hsh := g2_shift hsurj a ((cond ε U₀ U₀⁻¹) ^ N * a) ((cond ε U₀ U₀⁻¹) ^ k * a)
      1 ((cond ε U₀ U₀⁻¹) ^ N) ((cond ε U₀ U₀⁻¹) ^ k)
    have hd1 : relDist H X a 1 = D₀ := by rw [relDist_comm hsurj]
    have hd2 : relDist H X ((cond ε U₀ U₀⁻¹) ^ N * a) ((cond ε U₀ U₀⁻¹) ^ N) = D₀ := by
      have := relDist_mul_left (H := H) (X := X) ((cond ε U₀ U₀⁻¹) ^ N) a 1
      simpa [D₀, relDist_comm hsurj] using this
    have hd3 : relDist H X ((cond ε U₀ U₀⁻¹) ^ k * a) ((cond ε U₀ U₀⁻¹) ^ k) = D₀ := by
      have := relDist_mul_left (H := H) (X := X) ((cond ε U₀ U₀⁻¹) ^ k) a 1
      simpa [D₀, relDist_comm hsurj] using this
    omega
  refine ⟨hlin, hg2_all, ?_⟩
  intro M γ hγ i hi
  let ε : Bool := decide (0 ≤ M)
  let N : ℕ := M.natAbs
  let U_ε : G := cond ε U₀ U₀⁻¹
  have hM_eq : U₀ ^ M = U_ε ^ N := zpow_natAbs_eq_cond_pow U₀ M
  have hLU : relDist H X 1 U_ε = relDist H X 1 U₀ := by
    dsimp only [U_ε]; cases ε
    · simp [relDist, relLen_inv hsurj]
    · rfl
  let f : ℕ → ℕ := fun k => relDist H X 1 (U_ε ^ k)
  have hf0 : f 0 = 0 := by simp [f, relDist_self]
  have hfN : f N = relDist H X 1 (U₀ ^ M) := by simp [f, hM_eq]
  have hfstep : ∀ k < N, f k ≤ f (k + 1) + relDist H X 1 U₀ ∧ f (k + 1) ≤ f k + relDist H X 1 U₀ := by
    intro k _
    have hs : relDist H X (U_ε ^ k) (U_ε ^ (k + 1)) = relDist H X 1 U₀ := by
      have := relDist_mul_left (H := H) (X := X) (U_ε ^ k) 1 U_ε
      simpa [pow_succ, hLU] using this
    have ht1 := relDist_triangle hsurj 1 (U_ε ^ k) (U_ε ^ (k + 1))
    have ht2 := relDist_triangle hsurj 1 (U_ε ^ (k + 1)) (U_ε ^ k)
    have hc := relDist_comm hsurj (U_ε ^ k) (U_ε ^ (k + 1))
    dsimp only [f]; omega
  obtain ⟨k, hkN, hfk1, hfk2⟩ := discrete_ivt f hf0 hfstep (hfN ▸ hi)
  have hg2k : g2 H X 1 (U₀ ^ M) (U_ε ^ k) ≤ 20 * δ + 13 + 6 * D₀ := by
    rw [hM_eq]; exact hg2_all ε N k hkN
  obtain ⟨j, hj, hdj⟩ := near_geod_of_g2_gen hsurj hthin hγ hg2k
  have hj_dist : relDist H X 1 (γ j) = j := by
    have := hγ.2.2 0 j (Nat.zero_le _) hj
    simpa [hγ.1] using this
  have htri_j1 := relDist_triangle hsurj 1 (γ j) (U_ε ^ k)
  have htri_j2 := relDist_triangle hsurj 1 (U_ε ^ k) (γ j)
  have hcj := relDist_comm hsurj (U_ε ^ k) (γ j)
  have hij_dist : relDist H X (γ i) (γ j) ≤ relDist H X 1 U₀ + ((20 * δ + 13 + 6 * D₀) / 2 + 2 * δ + 1) := by
    by_cases hij : i ≤ j
    · have h := hγ.2.2 i j hij hj; dsimp only [f, D₀] at *; omega
    · rw [relDist_comm hsurj]
      have h := hγ.2.2 j i (by omega) hi; dsimp only [f, D₀] at *; omega
  have htri_end := relDist_triangle hsurj (γ i) (γ j) (U_ε ^ k)
  let t : ℤ := if ε then (k : ℤ) else -(k : ℤ)
  have ht_eq : U₀ ^ t = U_ε ^ k := by
    dsimp only [t, U_ε]; cases ε
    · simp [inv_pow, ← zpow_natCast, zpow_neg]
    · simp [zpow_natCast]
  refine ⟨t, ?_⟩
  rw [ht_eq]
  omega

lemma corner_g2_bound
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hTF : TF G) (hRH : RHData G H m X R C)
    {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {X₀ Y₀ a_x a_y : G} (hX1 : X₀ ≠ 1)
    (hnc : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsConj (X₀ ^ a) (Y₀ ^ b))
    (hminX : ∀ v : G, relDist H X 1 (a_x⁻¹ * X₀ * a_x) ≤ relDist H X v ((a_x⁻¹ * X₀ * a_x) * v))
    (hLX : 24 * δ + 20 ≤ relDist H X 1 (a_x⁻¹ * X₀ * a_x))
    (hminY : ∀ v : G, relDist H X 1 (a_y⁻¹ * Y₀ * a_y) ≤ relDist H X v ((a_y⁻¹ * Y₀ * a_y) * v))
    (hLY : 24 * δ + 20 ≤ relDist H X 1 (a_y⁻¹ * Y₀ * a_y)) :
    ∃ B₀ : ℕ, ∀ m n : ℤ, g2 H X (X₀ ^ m) (Y₀ ^ n) 1 ≤ B₀ := by
  have hsurj := hRH.1
  obtain ⟨hlinX, hg2X, _⟩ := axis_pow_props hsurj hthin hminX hLX
  obtain ⟨hlinY, _, hnearY⟩ := axis_pow_props hsurj hthin hminY hLY
  set DX := relDist H X 1 a_x
  set DY := relDist H X 1 a_y
  set RX := (20 * δ + 13 + 6 * DX) / 2 + 2 * δ + 1
  set RY_near := relDist H X 1 Y₀ + 2 * ((20 * δ + 13 + 6 * DY) / 2 + 2 * δ + 1)
  set R_c := RX + (4 * δ + 2) + RY_near
  obtain ⟨K_c, hKc⟩ := uniform_bounded_overlap X R C hTF hRH hX1 hnc hlinX hlinY R_c
  set LX' := relDist H X 1 X₀
  refine ⟨2 * (K_c * LX' + RX) + 1, ?_⟩
  intro mZ nZ
  by_contra hgt
  push Not at hgt
  set s := g2 H X (X₀ ^ mZ) (Y₀ ^ nZ) 1 / 2
  have hs_ge : K_c * LX' + RX ≤ s := by dsimp only [s]; omega
  obtain ⟨γx, hγx⟩ := exists_geod hsurj 1 (X₀ ^ mZ)
  obtain ⟨γy, hγy⟩ := exists_geod hsurj 1 (Y₀ ^ nZ)
  have hdx_ge : s ≤ relDist H X 1 (X₀ ^ mZ) := by
    have htri := relDist_triangle hsurj (Y₀ ^ nZ) (X₀ ^ mZ) 1
    have hc1 := relDist_comm hsurj 1 (X₀ ^ mZ)
    have hc2 := relDist_comm hsurj 1 (Y₀ ^ nZ)
    have hc3 := relDist_comm hsurj (X₀ ^ mZ) (Y₀ ^ nZ)
    dsimp only [s, g2]; omega
  have hdy_ge : s ≤ relDist H X 1 (Y₀ ^ nZ) := by
    have htri := relDist_triangle hsurj (X₀ ^ mZ) (Y₀ ^ nZ) 1
    have hc1 := relDist_comm hsurj 1 (X₀ ^ mZ)
    have hc2 := relDist_comm hsurj 1 (Y₀ ^ nZ)
    dsimp only [s, g2]; omega
  let ε : Bool := decide (0 ≤ mZ)
  let X_ε : G := cond ε X₀ X₀⁻¹
  have hmZ_eq : X₀ ^ mZ = X_ε ^ mZ.natAbs := zpow_natAbs_eq_cond_pow X₀ mZ
  have hLXε : relDist H X 1 X_ε = LX' := by
    dsimp only [X_ε, LX']; cases ε
    · simp [relDist, relLen_inv hsurj]
    · rfl
  have hpow_le : ∀ k : ℕ, relDist H X 1 (X_ε ^ k) ≤ k * LX' := by
    intro k; induction k with
    | zero => simp [relDist_self]
    | succ k ih =>
      have htri := relDist_triangle hsurj 1 (X_ε ^ k) (X_ε ^ (k + 1))
      have hst : relDist H X (X_ε ^ k) (X_ε ^ (k + 1)) = LX' := by
        have := relDist_mul_left (H := H) (X := X) (X_ε ^ k) 1 X_ε
        simpa [pow_succ, hLXε] using this
      nlinarith
  have hmZ_ge : K_c ≤ mZ.natAbs := by
    have hle := hpow_le mZ.natAbs
    rw [← hmZ_eq] at hle
    have hLX_pos : 1 ≤ LX' := by
      have h := hlinX 1
      have : relDist H X 1 X₀ = LX' := rfl
      -- Wait: if LX' = 0 then X₀ = 1, contradicting hX1!
      by_contra h0
      have h0' : LX' = 0 := by omega
      have : X₀ = 1 := (relLen_eq_zero_iff hsurj X₀).mp (by simpa [relDist, LX'] using h0')
      exact hX1 this
    nlinarith
  have hex_t : ∀ k ≤ K_c, ∃ t : ℤ, relDist H X (1 * X_ε ^ k) (Y₀ ^ t) ≤ R_c := by
    intro k hk
    rw [one_mul]
    have hg2k : g2 H X 1 (X₀ ^ mZ) (X_ε ^ k) ≤ 20 * δ + 13 + 6 * DX := by
      rw [hmZ_eq]; exact hg2X ε mZ.natAbs k (by omega)
    obtain ⟨i, hi, hdi⟩ := near_geod_of_g2_gen hsurj hthin hγx hg2k
    have hi_le_s : i ≤ s := by
      have hi_dist : relDist H X 1 (γx i) = i := by
        have := hγx.2.2 0 i (Nat.zero_le _) hi; simpa [hγx.1] using this
      have htri := relDist_triangle hsurj 1 (X_ε ^ k) (γx i)
      have hkle := hpow_le k
      have hkM : k * LX' ≤ K_c * LX' := Nat.mul_le_mul_right LX' hk
      omega
    have htp := thin_tripod hsurj hthin (isGeod_rev hsurj hγx) hγy (s := i)
      (by rw [relDist_comm hsurj]; omega) (by omega)
      (by
        have hc := g2_comm hsurj (X₀ ^ mZ) (Y₀ ^ nZ) 1
        dsimp only [s] at hi_le_s; omega)
    have hsub : relDist H X 1 (X₀ ^ mZ) - (relDist H X (X₀ ^ mZ) 1 - i) = i := by
      have hc := relDist_comm hsurj 1 (X₀ ^ mZ)
      omega
    rw [hsub] at htp
    obtain ⟨t, ht⟩ := hnearY nZ γy hγy i (by omega)
    have ht1 := relDist_triangle hsurj (X_ε ^ k) (γx i) (γy i)
    have ht2 := relDist_triangle hsurj (X_ε ^ k) (γy i) (Y₀ ^ t)
    exact ⟨t, by omega⟩
  exact hKc 1 ε (fun k => if h : k ≤ K_c then (hex_t k h).choose else 0)
    (fun k hk => by simp only [dif_pos hk]; exact (hex_t k hk).choose_spec)

end HyperbolicTools

/- Part 5: Centralizer separation from non-commensurability -/

section CentralizerSeparation
open scoped Classical
variable {G : Type} [Group G] {H : Subgroup G} {m : ℕ}

lemma commuting_with_lox_commensurable
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hTF : TF G) (hRH : RHData G H m X R C)
    {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {g w : G} (hg_lox : ∀ k : ℤ, k ≠ 0 → ∀ h ∈ H, ¬ IsConj (g ^ k) h)
    (hw1 : w ≠ 1) (hcomm : w * g = g * w) :
    ∃ r s : ℤ, r ≠ 0 ∧ s ≠ 0 ∧ w ^ r = g ^ s := by
  have hsurj := hRH.1
  obtain ⟨p, a, hp1, hmin, hL⟩ := lox_axis_prep X R C hTF hRH hthin g hg_lox
  let g₁ : G := a⁻¹ * g ^ p * a
  let w₁ : G := a⁻¹ * w * a
  have hcomm_all : ∀ k : ℕ, w * g ^ k = g ^ k * w := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]
  have hcomm_p : w * g ^ p = g ^ p * w := hcomm_all p
  have hcomm1 : w₁ * g₁ = g₁ * w₁ := by
    dsimp only [g₁, w₁]
    calc a⁻¹ * w * a * (a⁻¹ * g ^ p * a)
        = a⁻¹ * (w * g ^ p) * a := by group
      _ = a⁻¹ * (g ^ p * w) * a := by rw [hcomm_p]
      _ = a⁻¹ * g ^ p * a * (a⁻¹ * w * a) := by group
  have hg₁_ne : g₁ ≠ 1 := by
    intro h0
    have hgp : g ^ p = 1 := by
      have := congrArg (fun x => a * x * a⁻¹) h0
      simpa [g₁, mul_assoc] using this
    exact hg_lox (p : ℤ) (by omega) 1 (Subgroup.one_mem H)
      (by rw [zpow_natCast, hgp])
  have hg₁_lox : ∀ h ∈ H, ¬ IsConj g₁ h := by
    intro h hh hconj
    apply hg_lox (p : ℤ) (by omega) h hh
    rw [zpow_natCast]
    exact (isConj_iff.mpr ⟨a⁻¹, by simp [g₁, mul_assoc]⟩ : IsConj (g ^ p) g₁).trans hconj
  set Rb := relDist H X 1 g₁ + 50 * δ + 32
  have hprog := (pow_progress hsurj hthin hmin hL).2
  have hexM : ∃ k : ℕ, 2 * Rb + 1 < relDist H X 1 (g₁ ^ k) :=
    ⟨Rb + 1, by have := hprog (Rb + 1); dsimp only [g₁] at *; omega⟩
  let M := Nat.find hexM
  have hM : 2 * Rb + 1 < relDist H X 1 (g₁ ^ M) := Nat.find_spec hexM
  have hMpos : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, pow_zero, relDist_self] at hM; omega
  have hMprev : relDist H X 1 (g₁ ^ (M - 1)) ≤ 2 * Rb + 1 :=
    not_lt.mp (Nat.find_min hexM (show M - 1 < M by omega))
  have hMle : relDist H X 1 (g₁ ^ M) ≤ 2 * Rb + 1 + relDist H X 1 g₁ := by
    have hpow : g₁ ^ M = g₁ ^ (M - 1) * g₁ := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
    rw [hpow]
    have htri := relDist_triangle hsurj 1 (g₁ ^ (M - 1)) (g₁ ^ (M - 1) * g₁)
    have hst : relDist H X (g₁ ^ (M - 1)) (g₁ ^ (M - 1) * g₁) = relDist H X 1 g₁ := by
      have := relDist_mul_left (H := H) (X := X) (g₁ ^ (M - 1)) 1 g₁
      simpa using this
    omega
  obtain ⟨Ncent, hNcent⟩ := subH1_centralizer_ball_bound X R C hTF hRH Rb (2 * Rb + 1 + relDist H X 1 g₁)
  obtain ⟨S, _, hSmem⟩ := hNcent g₁ hg₁_ne hg₁_lox ⟨M, hM, hMle⟩
  have hcomm_k : ∀ k : ℕ, w₁ ^ k * g₁ = g₁ * w₁ ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hcomm1, ← mul_assoc, ih, mul_assoc]
  have hex_mk : ∀ k : ℕ, ∃ m_k : ℤ, relDist H X 1 (g₁ ^ (-m_k) * w₁ ^ k) ≤ Rb :=
    fun k => centralizer_near_axis hsurj hthin hmin hL (w₁ ^ k) (hcomm_k k)
  let mk : ℕ → ℤ := fun k => (hex_mk k).choose
  let v_fn : ℕ → G := fun k => g₁ ^ (-(mk k)) * w₁ ^ k
  have hmaps : ∀ k ∈ Finset.range (S.card + 1), v_fn k ∈ S := by
    intro k _
    refine hSmem (v_fn k) ?_ (hex_mk k).choose_spec
    dsimp only [v_fn]
    have hgz : g₁ ^ (-(mk k)) * g₁ = g₁ * g₁ ^ (-(mk k)) := by
      rw [← zpow_add_one, ← zpow_one_add, add_comm]
    calc g₁ ^ (-(mk k)) * w₁ ^ k * g₁
        = g₁ ^ (-(mk k)) * (w₁ ^ k * g₁) := by rw [mul_assoc]
      _ = g₁ ^ (-(mk k)) * (g₁ * w₁ ^ k) := by rw [hcomm_k k]
      _ = (g₁ ^ (-(mk k)) * g₁) * w₁ ^ k := by rw [← mul_assoc]
      _ = (g₁ * g₁ ^ (-(mk k))) * w₁ ^ k := by rw [hgz]
      _ = g₁ * (g₁ ^ (-(mk k)) * w₁ ^ k) := by rw [mul_assoc]
  have hcard : S.card < (Finset.range (S.card + 1)).card := by simp
  obtain ⟨k₁, _, k₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  suffices hpair : ∀ i j : ℕ, i < j → v_fn i = v_fn j →
      ∃ r s : ℤ, r ≠ 0 ∧ s ≠ 0 ∧ w ^ r = g ^ s by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hpair k₁ k₂ h heq
    · exact hpair k₂ k₁ h heq.symm
  intro i j hij hv_eq
  have hcomm_z : ∀ z : ℤ, w₁ ^ i * g₁ ^ z = g₁ ^ z * w₁ ^ i := by
    intro z
    have h1 : g₁ * w₁ ^ i = w₁ ^ i * g₁ := (hcomm_k i).symm
    have hnat : ∀ n : ℕ, w₁ ^ i * g₁ ^ n = g₁ ^ n * w₁ ^ i := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← h1, ← mul_assoc]
    cases z with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have h := hnat (n + 1)
      rw [zpow_negSucc]
      calc w₁ ^ i * (g₁ ^ (n + 1))⁻¹
          = (g₁ ^ (n + 1))⁻¹ * (g₁ ^ (n + 1) * w₁ ^ i) * (g₁ ^ (n + 1))⁻¹ := by group
        _ = (g₁ ^ (n + 1))⁻¹ * (w₁ ^ i * g₁ ^ (n + 1)) * (g₁ ^ (n + 1))⁻¹ := by rw [h]
        _ = (g₁ ^ (n + 1))⁻¹ * w₁ ^ i := by group
  have hw1_pow : w₁ ^ (j - i) = g₁ ^ (mk j - mk i) := by
    have h1 : g₁ ^ (mk j) * v_fn i * (w₁ ^ i)⁻¹ = g₁ ^ (mk j) * v_fn j * (w₁ ^ i)⁻¹ := by
      rw [hv_eq]
    dsimp only [v_fn] at h1
    have hL : g₁ ^ (mk j) * (g₁ ^ (-(mk i)) * w₁ ^ i) * (w₁ ^ i)⁻¹ = g₁ ^ (mk j - mk i) := by
      calc g₁ ^ (mk j) * (g₁ ^ (-(mk i)) * w₁ ^ i) * (w₁ ^ i)⁻¹
          = (g₁ ^ (mk j) * g₁ ^ (-(mk i))) * (w₁ ^ i * (w₁ ^ i)⁻¹) := by group
        _ = g₁ ^ (mk j - mk i) := by rw [← zpow_add, sub_eq_add_neg, mul_inv_cancel, mul_one]
    have hR : g₁ ^ (mk j) * (g₁ ^ (-(mk j)) * w₁ ^ j) * (w₁ ^ i)⁻¹ = w₁ ^ (j - i) := by
      have hji : w₁ ^ j * (w₁ ^ i)⁻¹ = w₁ ^ (j - i) := by
        have hadd : j = (j - i) + i := by omega
        conv_lhs => rw [hadd, pow_add]
        rw [mul_inv_cancel_right]
      calc g₁ ^ (mk j) * (g₁ ^ (-(mk j)) * w₁ ^ j) * (w₁ ^ i)⁻¹
          = (g₁ ^ (mk j) * g₁ ^ (-(mk j))) * (w₁ ^ j * (w₁ ^ i)⁻¹) := by group
        _ = w₁ ^ (j - i) := by rw [← zpow_add, add_neg_cancel, zpow_zero, one_mul, hji]
    rw [hL, hR] at h1
    exact h1.symm
  have hw_pow : w ^ ((j - i : ℕ) : ℤ) = g ^ ((p : ℤ) * (mk j - mk i)) := by
    have hconj := congrArg (fun x => a * x * a⁻¹) hw1_pow
    have hL : a * w₁ ^ (j - i) * a⁻¹ = w ^ (j - i) := by
      have h' : w₁ ^ (j - i) = a⁻¹ * w ^ (j - i) * a := by
        simpa [w₁, mul_assoc] using conj_pow (a := a⁻¹) (b := w) (i := j - i)
      rw [h']; group
    have hR : a * g₁ ^ (mk j - mk i) * a⁻¹ = (g ^ p) ^ (mk j - mk i) := by
      have h' : g₁ ^ (mk j - mk i) = a⁻¹ * (g ^ p) ^ (mk j - mk i) * a := by
        simpa [g₁, mul_assoc] using conj_zpow (a := a⁻¹) (b := g ^ p) (i := mk j - mk i)
      rw [h']; group
    rw [hL, hR] at hconj
    rw [zpow_natCast, hconj, ← zpow_natCast g p, ← zpow_mul]
  have hs_ne : (p : ℤ) * (mk j - mk i) ≠ 0 := by
    intro h0
    rw [h0, zpow_zero, zpow_natCast] at hw_pow
    exact hw1 (hTF w (j - i) (by omega) hw_pow)
  exact ⟨((j - i : ℕ) : ℤ), (p : ℤ) * (mk j - mk i), by omega, hs_ne, hw_pow⟩

lemma E_disjoint_of_noncomm
    (X : Fin m → G) (R : Set (Monoid.Coprod (FreeGroup (Fin m)) H)) (C : ℕ)
    (hTF : TF G) (hRH : RHData G H m X R C)
    {δ : ℕ} (hthin : ThinTriangles (relDist H X) δ)
    {x z : G}
    (hx_lox : ∀ k : ℤ, k ≠ 0 → ∀ h ∈ H, ¬ IsConj (x ^ k) h)
    (hz_lox : ∀ k : ℤ, k ≠ 0 → ∀ h ∈ H, ¬ IsConj (z ^ k) h)
    (hnc : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsConj (x ^ a) (z ^ b)) :
    ∀ u : G,
      (∃ n : ℕ, n ≠ 0 ∧ (u * x ^ n * u⁻¹ = x ^ n ∨ u * x ^ n * u⁻¹ = (x ^ n)⁻¹)) →
      (∃ n : ℕ, n ≠ 0 ∧ (u * z ^ n * u⁻¹ = z ^ n ∨ u * z ^ n * u⁻¹ = (z ^ n)⁻¹)) →
      u = 1 := by
  intro u ⟨nx, hnx, hux⟩ ⟨nz, hnz, huz⟩
  by_contra hu1
  have hu2_ne : u ^ 2 ≠ 1 := fun h => hu1 (hTF u 2 (by omega) h)
  have hcomm_sq : ∀ (g : G) (n : ℕ),
      (u * g ^ n * u⁻¹ = g ^ n ∨ u * g ^ n * u⁻¹ = (g ^ n)⁻¹) →
      u ^ 2 * g ^ n = g ^ n * u ^ 2 := by
    intro g n h
    have hconj2 : u ^ 2 * g ^ n * (u ^ 2)⁻¹ = g ^ n := by
      rcases h with h1 | h1
      · calc u ^ 2 * g ^ n * (u ^ 2)⁻¹
            = u * (u * g ^ n * u⁻¹) * u⁻¹ := by rw [pow_two]; group
          _ = u * g ^ n * u⁻¹ := by conv_lhs => rw [h1]
          _ = g ^ n := h1
      · calc u ^ 2 * g ^ n * (u ^ 2)⁻¹
            = u * (u * g ^ n * u⁻¹) * u⁻¹ := by rw [pow_two]; group
          _ = u * (g ^ n)⁻¹ * u⁻¹ := by rw [h1]
          _ = (u * g ^ n * u⁻¹)⁻¹ := by group
          _ = ((g ^ n)⁻¹)⁻¹ := by rw [h1]
          _ = g ^ n := inv_inv _
    calc u ^ 2 * g ^ n = (u ^ 2 * g ^ n * (u ^ 2)⁻¹) * u ^ 2 := by group
      _ = g ^ n * u ^ 2 := by rw [hconj2]
  have hcx := hcomm_sq x nx hux
  have hcz := hcomm_sq z nz huz
  have hxn_lox : ∀ k : ℤ, k ≠ 0 → ∀ h ∈ H, ¬ IsConj ((x ^ nx) ^ k) h := by
    intro k hk h hh
    rw [← zpow_natCast x nx, ← zpow_mul]
    exact hx_lox ((nx : ℤ) * k) (mul_ne_zero (by omega) hk) h hh
  have hzn_lox : ∀ k : ℤ, k ≠ 0 → ∀ h ∈ H, ¬ IsConj ((z ^ nz) ^ k) h := by
    intro k hk h hh
    rw [← zpow_natCast z nz, ← zpow_mul]
    exact hz_lox ((nz : ℤ) * k) (mul_ne_zero (by omega) hk) h hh
  obtain ⟨rx, sx, hrx, hsx, hwx⟩ :=
    commuting_with_lox_commensurable X R C hTF hRH hthin hxn_lox hu2_ne hcx
  obtain ⟨rz, sz, hrz, hsz, hwz⟩ :=
    commuting_with_lox_commensurable X R C hTF hRH hthin hzn_lox hu2_ne hcz
  have heq : x ^ ((nx : ℤ) * sx * rz) = z ^ ((nz : ℤ) * sz * rx) := by
    have h1 : (u ^ 2) ^ (rx * rz) = x ^ ((nx : ℤ) * sx * rz) := by
      rw [zpow_mul, hwx, ← zpow_natCast x nx, ← zpow_mul, ← zpow_mul, mul_assoc]
    have h2 : (u ^ 2) ^ (rx * rz) = z ^ ((nz : ℤ) * sz * rx) := by
      rw [mul_comm rx rz, zpow_mul, hwz, ← zpow_natCast z nz, ← zpow_mul, ← zpow_mul, mul_assoc]
    exact h1.symm.trans h2
  refine hnc ((nx : ℤ) * sx * rz) ((nz : ℤ) * sz * rx)
    (mul_ne_zero (mul_ne_zero (by omega) hsx) hrz)
    (mul_ne_zero (mul_ne_zero (by omega) hsz) hrx) ?_
  rw [heq]

end CentralizerSeparation

/- Part 6: Endgame Assembly for `H2` -/

theorem main_H2 : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H3_R1.H2 := by
  classical
  intro G instG H x y _hFG hTF hRH hxH hyH hxy _hExy
  obtain ⟨m, X, R, C, hsurj, hfin, hR, hdehn⟩ := hRH
  have hRHdata : RHData G H m X R C := ⟨hsurj, hfin, hR, hdehn⟩
  obtain ⟨δ, hthin⟩ := subH3_thinTriangles X R C hRHdata
  obtain ⟨px, ax, hpx1, hminX, hLX⟩ := lox_axis_prep X R C hTF hRHdata hthin x hxH
  obtain ⟨py, ay, hpy1, hminY, hLY⟩ := lox_axis_prep X R C hTF hRHdata hthin y hyH
  let X₀ : G := x ^ px
  let Y₀ : G := y ^ py
  have hX₀_ne : X₀ ≠ 1 := by
    intro h0
    dsimp only [X₀] at h0
    exact hxH (px : ℤ) (by omega) 1 (Subgroup.one_mem H) (by rw [zpow_natCast, h0])
  have hY₀_ne : Y₀ ≠ 1 := by
    intro h0
    dsimp only [Y₀] at h0
    exact hyH (py : ℤ) (by omega) 1 (Subgroup.one_mem H) (by rw [zpow_natCast, h0])
  have hncXY : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsConj (X₀ ^ a) (Y₀ ^ b) := by
    intro a b ha hb hc
    dsimp only [X₀, Y₀] at hc
    rw [← zpow_natCast x px, ← zpow_natCast y py, ← zpow_mul, ← zpow_mul] at hc
    exact hxy ((px : ℤ) * a) ((py : ℤ) * b) (mul_ne_zero (by omega) ha) (mul_ne_zero (by omega) hb) hc
  have hncYX : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsConj (Y₀ ^ a) (X₀ ^ b) :=
    fun a b ha hb hc => hncXY b a hb ha hc.symm
  obtain ⟨hlinX, hg2X, hnearX⟩ := axis_pow_props hsurj hthin hminX hLX
  obtain ⟨hlinY, hg2Y, hnearY⟩ := axis_pow_props hsurj hthin hminY hLY
  obtain ⟨B₀, hB₀⟩ := corner_g2_bound X R C hTF hRHdata hthin hX₀_ne hncXY hminX hLX hminY hLY
  set DX := relDist H X 1 ax
  set DY := relDist H X 1 ay
  set C_z := B₀ + 16 * δ + 10
  set D_z := C_z / 2 + 2 * δ + 1
  set RX_seg := (20 * δ + 13 + 6 * DX) / 2 + 2 * δ + 1
  set RY_seg := (20 * δ + 13 + 6 * DY) / 2 + 2 * δ + 1
  set RX_near := relDist H X 1 X₀ + 2 * RX_seg
  set RY_near := relDist H X 1 Y₀ + 2 * RY_seg
  set R_final_Y := RY_seg + (D_z + 2 * δ) + 2 * δ + RX_near
  set R_final_X := RX_seg + (D_z + 2 * δ) + 2 * δ + RY_near
  obtain ⟨K_ov_Y, hKovY⟩ := uniform_bounded_overlap X R C hTF hRHdata hY₀_ne hncYX hlinY hlinX R_final_Y
  obtain ⟨K_ov_X, hKovX⟩ := uniform_bounded_overlap X R C hTF hRHdata hX₀_ne hncXY hlinX hlinY R_final_X
  set L_min := B₀ + 16 * δ + 12
  let A : ℕ := max ((L_min + 2 * DX) / 2 + 1) (K_ov_X + 1)
  let B : ℕ := max ((L_min + 2 * DY) / 2 + 1) (K_ov_Y + 1)
  let U : G := X₀ ^ A
  let V : G := Y₀ ^ B
  let z : G := U * V
  have hDU : L_min ≤ relDist H X 1 U := by
    have h := hlinX (A : ℤ)
    simp only [zpow_natCast, Int.natAbs_natCast] at h
    have hA : (L_min + 2 * DX) / 2 + 1 ≤ A := le_max_left _ _
    dsimp only [U, X₀] at *
    omega
  have hDV : L_min ≤ relDist H X 1 V := by
    have h := hlinY (B : ℤ)
    simp only [zpow_natCast, Int.natAbs_natCast] at h
    have hB : (L_min + 2 * DY) / 2 + 1 ≤ B := le_max_left _ _
    dsimp only [V, Y₀] at *
    omega
  -- Broken geodesic sequence `p (2k) = z^k`, `p (2k+1) = z^k * U`
  let p : ℕ → G := fun i => if i % 2 = 0 then z ^ (i / 2) else z ^ (i / 2) * U
  have hp_even : ∀ k : ℕ, p (2 * k) = z ^ k := by
    intro k; simp [p]
  have hp_odd : ∀ k : ℕ, p (2 * k + 1) = z ^ k * U := by
    intro k
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [p, h1, h2]
  have hp_step : ∀ i : ℕ, L_min ≤ relDist H X (p i) (p (i + 1)) := by
    intro i
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : p (k + k) = z ^ k := by rw [← two_mul, hp_even]
      have hodd : p (k + k + 1) = z ^ k * U := by rw [← two_mul, hp_odd]
      rw [hev, hodd]
      have h := relDist_mul_left (H := H) (X := X) (z ^ k) 1 U
      rw [mul_one] at h; rw [h]; exact hDU
    · have hodd : p (2 * k + 1) = z ^ k * U := hp_odd k
      have hev : p (2 * k + 1 + 1) = z ^ k * U * V := by
        have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [this, hp_even, pow_succ, mul_assoc]
      rw [hodd, hev]
      have h := relDist_mul_left (H := H) (X := X) (z ^ k * U) 1 V
      rw [mul_one] at h; rw [h]; exact hDV
  have hp_corner : ∀ i : ℕ, 1 ≤ i → g2 H X (p (i - 1)) (p (i + 1)) (p i) ≤ B₀ := by
    intro i hi
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have h1 : p (k + k - 1) = z ^ (k - 1) * U := by
        have : k + k - 1 = 2 * (k - 1) + 1 := by omega
        rw [this, hp_odd]
      have h2 : p (k + k) = z ^ k := by rw [← two_mul, hp_even]
      have h3 : p (k + k + 1) = z ^ k * U := by rw [← two_mul, hp_odd]
      rw [h1, h2, h3]
      have hzk : z ^ (k - 1) * U = z ^ k * V⁻¹ := by
        have hadd : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hadd, pow_succ]
        dsimp only [z]; group
      rw [hzk]
      have hmul := g2_mul_left (H := H) (X := X) (z ^ k) V⁻¹ U 1
      rw [mul_one] at hmul; rw [hmul, g2_comm hsurj]
      have hVinv : V⁻¹ = Y₀ ^ (-(B : ℤ)) := by simp [V, zpow_neg, zpow_natCast]
      have hUeq : U = X₀ ^ (A : ℤ) := by simp [U, zpow_natCast]
      rw [hVinv, hUeq]
      exact hB₀ (A : ℤ) (-(B : ℤ))
    · have h1 : p (2 * k + 1 - 1) = z ^ k := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this, hp_even]
      have h2 : p (2 * k + 1) = z ^ k * U := hp_odd k
      have h3 : p (2 * k + 1 + 1) = z ^ k * U * V := by
        have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [this, hp_even, pow_succ, mul_assoc]
      rw [h1, h2, h3]
      have hmul := g2_mul_left (H := H) (X := X) (z ^ k * U) U⁻¹ V 1
      have ha1 : z ^ k * U * U⁻¹ = z ^ k := by group
      rw [ha1, mul_one] at hmul; rw [hmul]
      have hUinv : U⁻¹ = X₀ ^ (-(A : ℤ)) := by simp [U, zpow_neg, zpow_natCast]
      have hVeq : V = Y₀ ^ (B : ℤ) := by simp [V, zpow_natCast]
      rw [hUinv, hVeq]
      exact hB₀ (-(A : ℤ)) (B : ℤ)
  have hz_lin : ∀ N : ℕ, 2 * N ≤ relDist H X 1 (z ^ N) := by
    intro N
    have h := (broken_geod_fwd hsurj hthin p (2 * N) B₀ L_min (by omega)
      (fun i _ => hp_step i) (fun i hi _ => hp_corner i hi)).2 (2 * N) le_rfl
    have h0 : p 0 = 1 := by simp [p]
    rw [h0, hp_even] at h
    exact h
  have hz_g2 : ∀ (N k : ℕ), 1 ≤ k → k < 2 * N → g2 H X 1 (z ^ N) (p k) ≤ C_z := by
    intro N k hk1 hkn
    have h := broken_geod_interior hsurj hthin p (2 * N) B₀ L_min (by omega)
      (fun i _ => hp_step i) (fun i hi _ => hp_corner i hi) hk1 hkn
    have h0 : p 0 = 1 := by simp [p]
    rw [h0, hp_even] at h
    exact h
  -- Goal 1: `z` is loxodromic
  have hzH : ∀ k : ℤ, k ≠ 0 → ∀ h ∈ H, ¬ IsConj (z ^ k) h := by
    intro k hk h hh hc
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    have hpow : ∀ n : ℕ, relDist H X 1 (z ^ (k.natAbs * n)) ≤ 2 * relDist H X 1 g + 1 := by
      intro n
      have hzn : g * z ^ (k * (n : ℤ)) * g⁻¹ = h ^ n := by
        rw [zpow_mul, ← conj_zpow, hg, zpow_natCast]
      have hpos_or_neg : z ^ (k.natAbs * n) = g⁻¹ * h ^ n * g ∨
          z ^ (k.natAbs * n) = g⁻¹ * (h ^ n)⁻¹ * g := by
        by_cases h0 : 0 ≤ k
        · left
          have hk_eq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg h0
          have : z ^ (k * (n : ℤ)) = z ^ (k.natAbs * n) := by
            conv_lhs => rw [← hk_eq]
            rw [← Nat.cast_mul, zpow_natCast]
          rw [← this, ← hzn]; group
        · right
          have hk_eq : -(k.natAbs : ℤ) = k := by omega
          have : z ^ (k * (n : ℤ)) = (z ^ (k.natAbs * n))⁻¹ := by
            conv_lhs => rw [← hk_eq]
            rw [neg_mul, zpow_neg, ← Nat.cast_mul, zpow_natCast]
          rw [this] at hzn
          have hinv := congrArg Inv.inv hzn
          have : g * z ^ (k.natAbs * n) * g⁻¹ = (h ^ n)⁻¹ := by
            simpa [mul_inv_rev, mul_assoc] using hinv
          rw [← this]; group
      have hhn : ∀ h' ∈ H, relDist H X 1 (g⁻¹ * h' * g) ≤ 2 * relDist H X 1 g + 1 := by
        intro h' hh'
        have hlen_h' : relDist H X 1 h' ≤ 1 := by
          unfold relDist
          rw [inv_one, one_mul]
          have h1 := relLen_le_length (H := H) (X := X) [(Sum.inr ⟨h', hh'⟩, true)]
          simpa [evalWord, evalLetter] using h1
        have ht1 := relDist_triangle hsurj 1 g⁻¹ (g⁻¹ * h')
        have ht2 := relDist_triangle hsurj 1 (g⁻¹ * h') (g⁻¹ * h' * g)
        have hd1 : relDist H X 1 g⁻¹ = relDist H X 1 g := by
          unfold relDist; simp [relLen_inv hsurj]
        have hd2 : relDist H X g⁻¹ (g⁻¹ * h') = relDist H X 1 h' := by
          have := relDist_mul_left (H := H) (X := X) g⁻¹ 1 h'; simpa using this
        have hd3 : relDist H X (g⁻¹ * h') (g⁻¹ * h' * g) = relDist H X 1 g := by
          have := relDist_mul_left (H := H) (X := X) (g⁻¹ * h') 1 g; simpa using this
        omega
      rcases hpos_or_neg with he | he <;> rw [he]
      · exact hhn (h ^ n) (Subgroup.pow_mem H hh n)
      · exact hhn (h ^ n)⁻¹ (Subgroup.inv_mem H (Subgroup.pow_mem H hh n))
    have hkn : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    set n0 := relDist H X 1 g + 1
    have h1 := hz_lin (k.natAbs * n0)
    have h2 := hpow n0
    have h3 : n0 ≤ k.natAbs * n0 := Nat.le_mul_of_pos_left n0 hkn
    omega
  -- Helper: any point on `γ_seg` between `p a_idx` and `p (a_idx + 1)` is near `γ_z`
  have hseg_near_z : ∀ (N a_idx : ℕ) (γ_z γ_seg : ℕ → G),
      1 ≤ a_idx → a_idx + 1 < 2 * N →
      IsGeod (relDist H X) 1 (z ^ N) γ_z →
      IsGeod (relDist H X) (p a_idx) (p (a_idx + 1)) γ_seg →
      ∀ t ≤ relDist H X (p a_idx) (p (a_idx + 1)),
        ∃ i ≤ relDist H X 1 (z ^ N), relDist H X (γ_seg t) (γ_z i) ≤ D_z + 2 * δ := by
    intro N a_idx γ_z γ_seg ha1 ha2 hγz hγseg t ht
    obtain ⟨i₁, hi₁, hdi₁⟩ := near_geod_of_g2_gen hsurj hthin hγz (hz_g2 N a_idx ha1 (by omega))
    obtain ⟨i₂, hi₂, hdi₂⟩ := near_geod_of_g2_gen hsurj hthin hγz (hz_g2 N (a_idx + 1) (by omega) ha2)
    obtain ⟨γsub, hγsub, hsub_mem⟩ := geod_sub hsurj hγz hi₁ hi₂
    obtain ⟨r, hr, hdr⟩ := quad_geod_near hsurj hthin hγseg hγsub hdi₁ hdi₂ ht
    obtain ⟨i, hi, heq⟩ := hsub_mem r hr
    exact ⟨i, hi, heq ▸ hdr⟩
  -- Goal 2: `x` and `z` are non-commensurable
  have hxz : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsConj (x ^ a) (z ^ b) := by
    intro a b ha hb hc
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    -- Raise to `px` and normalize exponent of `z` to be positive
    have hconj_pos : ∃ (m0 : ℤ) (N0 : ℕ), 1 ≤ N0 ∧ u * X₀ ^ m0 * u⁻¹ = z ^ N0 := by
      have h1 : u * X₀ ^ a * u⁻¹ = z ^ ((px : ℤ) * b) := by
        dsimp only [X₀]
        rw [← zpow_natCast x px, ← zpow_mul, mul_comm (px : ℤ) a, zpow_mul, ← conj_zpow, hu, ← zpow_mul,
          mul_comm b (px : ℤ)]
      by_cases hpb : 0 ≤ (px : ℤ) * b
      · refine ⟨a, ((px : ℤ) * b).natAbs, ?_, ?_⟩
        · exact Int.natAbs_pos.mpr (mul_ne_zero (by omega) hb)
        · rw [← zpow_natCast, Int.natAbs_of_nonneg hpb]; exact h1
      · refine ⟨-a, ((px : ℤ) * b).natAbs, ?_, ?_⟩
        · exact Int.natAbs_pos.mpr (mul_ne_zero (by omega) hb)
        · have hneg : (((px : ℤ) * b).natAbs : ℤ) = -((px : ℤ) * b) := by omega
          calc u * X₀ ^ (-a) * u⁻¹
              = (u * X₀ ^ a * u⁻¹)⁻¹ := by rw [zpow_neg]; group
            _ = (z ^ ((px : ℤ) * b))⁻¹ := by rw [h1]
            _ = z ^ (-((px : ℤ) * b)) := (zpow_neg _ _).symm
            _ = z ^ (((px : ℤ) * b).natAbs : ℤ) := by rw [← hneg]
            _ = z ^ ((px : ℤ) * b).natAbs := zpow_natCast _ _
    obtain ⟨m0, N0, hN0, hconj0⟩ := hconj_pos
    set Du := relDist H X 1 u
    set MaxSeg := relDist H X 1 U + B * relDist H X 1 Y₀
    set k0 := Du + 2 * δ + RY_seg + (D_z + 2 * δ) + MaxSeg + 10
    set Kbig := 2 * k0 + 2
    set N := Kbig * N0
    have hN_ge : 2 * k0 + 2 ≤ N := by
      have : Kbig * 1 ≤ Kbig * N0 := Nat.mul_le_mul_left Kbig hN0
      omega
    have hconjN : u * X₀ ^ (m0 * (Kbig : ℤ)) = z ^ N * u := by
      have h1 : u * X₀ ^ (m0 * (Kbig : ℤ)) * u⁻¹ = z ^ N := by
        rw [zpow_mul, ← conj_zpow, hconj0, zpow_natCast, ← pow_mul, mul_comm N0 Kbig]
      calc u * X₀ ^ (m0 * (Kbig : ℤ))
          = (u * X₀ ^ (m0 * (Kbig : ℤ)) * u⁻¹) * u := by group
        _ = z ^ N * u := by rw [h1]
    obtain ⟨γz, hγz⟩ := exists_geod hsurj 1 (z ^ N)
    obtain ⟨γx0, hγx0⟩ := exists_geod hsurj 1 (X₀ ^ (m0 * (Kbig : ℤ)))
    have hγx : IsGeod (relDist H X) u (z ^ N * u) (fun t => u * γx0 t) := by
      have := isGeod_mul_left u hγx0
      simpa [hconjN] using this
    obtain ⟨γseg, hγseg⟩ := exists_geod hsurj (p (2 * k0 + 1)) (p (2 * k0 + 2))
    have hp1_eq : p (2 * k0 + 1) = z ^ k0 * U := hp_odd k0
    have hp2_eq : p (2 * k0 + 2) = z ^ k0 * U * V := by
      have : 2 * k0 + 2 = 2 * (k0 + 1) := by omega
      rw [this, hp_even, pow_succ, mul_assoc]
    have hex_t : ∀ j ≤ K_ov_Y, ∃ t : ℤ,
        relDist H X ((u⁻¹ * (z ^ k0 * U)) * (cond true Y₀ Y₀⁻¹) ^ j) (X₀ ^ t) ≤ R_final_Y := by
      intro j hj
      have hjB : j ≤ B := by
        have hB : K_ov_Y + 1 ≤ B := le_max_right _ _
        omega
      -- `z^k0 * U * Y₀^j` is within `RY_seg` of `γseg`
      have hg2j : g2 H X (p (2 * k0 + 1)) (p (2 * k0 + 2)) (z ^ k0 * U * Y₀ ^ j) ≤ 20 * δ + 13 + 6 * DY := by
        rw [hp1_eq, hp2_eq]
        have hmul := g2_mul_left (H := H) (X := X) (z ^ k0 * U) 1 (Y₀ ^ B) (Y₀ ^ j)
        rw [mul_one] at hmul
        rw [hmul]
        simpa using hg2Y true B j hjB
      obtain ⟨r, hr, hdr⟩ := near_geod_of_g2_gen hsurj hthin hγseg hg2j
      obtain ⟨i, hi, hdi⟩ := hseg_near_z N (2 * k0 + 1) γz γseg (by omega) (by omega) hγz hγseg r hr
      have hdist_pt_i : relDist H X (z ^ k0 * U * Y₀ ^ j) (γz i) ≤ RY_seg + (D_z + 2 * δ) := by
        have := relDist_triangle hsurj (z ^ k0 * U * Y₀ ^ j) (γseg r) (γz i)
        omega
      have hpowY_le : relDist H X 1 (Y₀ ^ j) ≤ j * relDist H X 1 Y₀ := by
        clear * - hsurj
        induction j with
        | zero => simp [relDist_self]
        | succ n ih =>
          have ht := relDist_triangle hsurj 1 (Y₀ ^ n) (Y₀ ^ (n + 1))
          have hs : relDist H X (Y₀ ^ n) (Y₀ ^ (n + 1)) = relDist H X 1 Y₀ := by
            have := relDist_mul_left (H := H) (X := X) (Y₀ ^ n) 1 Y₀
            simpa [pow_succ] using this
          nlinarith
      have hseg_len : relDist H X (z ^ k0) (z ^ k0 * U * Y₀ ^ j) ≤ MaxSeg := by
        have h1 : relDist H X (z ^ k0) (z ^ k0 * U * Y₀ ^ j) = relDist H X 1 (U * Y₀ ^ j) := by
          have := relDist_mul_left (H := H) (X := X) (z ^ k0) 1 (U * Y₀ ^ j)
          simpa [mul_assoc] using this
        rw [h1]
        have ht := relDist_triangle hsurj 1 U (U * Y₀ ^ j)
        have h2 : relDist H X U (U * Y₀ ^ j) = relDist H X 1 (Y₀ ^ j) := by
          have := relDist_mul_left (H := H) (X := X) U 1 (Y₀ ^ j); simpa using this
        have h3 : j * relDist H X 1 Y₀ ≤ B * relDist H X 1 Y₀ := Nat.mul_le_mul_right _ hjB
        dsimp only [MaxSeg]; omega
      have hi1 : Du + 2 * δ + 1 ≤ i := by
        have h1 : relDist H X 1 (γz i) = i := by
          have := hγz.2.2 0 i (Nat.zero_le _) hi; simpa [hγz.1] using this
        have hzk : 2 * k0 ≤ relDist H X 1 (z ^ k0) := hz_lin k0
        have ht1 := relDist_triangle hsurj 1 (γz i) (z ^ k0 * U * Y₀ ^ j)
        have ht2 := relDist_triangle hsurj 1 (z ^ k0 * U * Y₀ ^ j) (z ^ k0)
        have hc1 := relDist_comm hsurj (z ^ k0 * U * Y₀ ^ j) (γz i)
        have hc2 := relDist_comm hsurj (z ^ k0) (z ^ k0 * U * Y₀ ^ j)
        omega
      have hi2 : i + Du + 2 * δ + 1 ≤ relDist H X 1 (z ^ N) := by
        have h1 : relDist H X (γz i) (z ^ N) = relDist H X 1 (z ^ N) - i := by
          have := hγz.2.2 i (relDist H X 1 (z ^ N)) hi le_rfl; simpa [hγz.2.1] using this
        have hzkN : 2 * (N - k0) ≤ relDist H X (z ^ k0) (z ^ N) := by
          have hmul : relDist H X (z ^ k0) (z ^ N) = relDist H X 1 (z ^ (N - k0)) := by
            have := relDist_mul_left (H := H) (X := X) (z ^ k0) 1 (z ^ (N - k0))
            rw [mul_one, ← pow_add, Nat.add_sub_of_le (by omega)] at this
            exact this
          rw [hmul]; exact hz_lin (N - k0)
        have ht1 := relDist_triangle hsurj (z ^ k0) (z ^ k0 * U * Y₀ ^ j) (γz i)
        have ht2 := relDist_triangle hsurj (z ^ k0) (γz i) (z ^ N)
        omega
      have hzu_dist : relDist H X (z ^ N) (z ^ N * u) = Du := by
        have := relDist_mul_left (H := H) (X := X) (z ^ N) 1 u; simpa [Du] using this
      obtain ⟨j', hj', hdj'⟩ :=
        quad_geod_interior_near hsurj hthin hγz hγx (le_refl Du) (by rw [hzu_dist]) hi1 hi2
      have hj'0 : j' ≤ relDist H X 1 (X₀ ^ (m0 * (Kbig : ℤ))) := by
        have h1 : relDist H X u (z ^ N * u) = relDist H X 1 (X₀ ^ (m0 * (Kbig : ℤ))) := by
          rw [← hconjN]
          have := relDist_mul_left (H := H) (X := X) u 1 (X₀ ^ (m0 * (Kbig : ℤ)))
          simpa using this
        omega
      obtain ⟨t, ht⟩ := hnearX (m0 * (Kbig : ℤ)) γx0 hγx0 j' hj'0
      have hdu : relDist H X (u * γx0 j') (u * X₀ ^ t) ≤ RX_near := by
        rw [relDist_mul_left]; exact ht
      have htr1 := relDist_triangle hsurj (z ^ k0 * U * Y₀ ^ j) (γz i) (u * γx0 j')
      have htr2 := relDist_triangle hsurj (z ^ k0 * U * Y₀ ^ j) (u * γx0 j') (u * X₀ ^ t)
      refine ⟨t, ?_⟩
      have hshift := relDist_mul_left (H := H) (X := X) u ((u⁻¹ * (z ^ k0 * U)) * Y₀ ^ j) (X₀ ^ t)
      have heqL : u * ((u⁻¹ * (z ^ k0 * U)) * Y₀ ^ j) = z ^ k0 * U * Y₀ ^ j := by group
      rw [heqL] at hshift
      simp only [cond_true]
      rw [← hshift]
      omega
    exact hKovY (u⁻¹ * (z ^ k0 * U)) true
      (fun j => if h : j ≤ K_ov_Y then (hex_t j h).choose else 0)
      (fun j hj => by simp only [dif_pos hj]; exact (hex_t j hj).choose_spec)
  -- Goal 3: `y` and `z` are non-commensurable (symmetric, using the `X₀`-segment)
  have hyz : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ¬ IsConj (y ^ a) (z ^ b) := by
    intro a b ha hb hc
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    have hconj_pos : ∃ (m0 : ℤ) (N0 : ℕ), 1 ≤ N0 ∧ u * Y₀ ^ m0 * u⁻¹ = z ^ N0 := by
      have h1 : u * Y₀ ^ a * u⁻¹ = z ^ ((py : ℤ) * b) := by
        dsimp only [Y₀]
        rw [← zpow_natCast y py, ← zpow_mul, mul_comm (py : ℤ) a, zpow_mul, ← conj_zpow, hu, ← zpow_mul,
          mul_comm b (py : ℤ)]
      by_cases hpb : 0 ≤ (py : ℤ) * b
      · refine ⟨a, ((py : ℤ) * b).natAbs, ?_, ?_⟩
        · exact Int.natAbs_pos.mpr (mul_ne_zero (by omega) hb)
        · rw [← zpow_natCast, Int.natAbs_of_nonneg hpb]; exact h1
      · refine ⟨-a, ((py : ℤ) * b).natAbs, ?_, ?_⟩
        · exact Int.natAbs_pos.mpr (mul_ne_zero (by omega) hb)
        · have hneg : (((py : ℤ) * b).natAbs : ℤ) = -((py : ℤ) * b) := by omega
          calc u * Y₀ ^ (-a) * u⁻¹
              = (u * Y₀ ^ a * u⁻¹)⁻¹ := by rw [zpow_neg]; group
            _ = (z ^ ((py : ℤ) * b))⁻¹ := by rw [h1]
            _ = z ^ (-((py : ℤ) * b)) := (zpow_neg _ _).symm
            _ = z ^ (((py : ℤ) * b).natAbs : ℤ) := by rw [← hneg]
            _ = z ^ ((py : ℤ) * b).natAbs := zpow_natCast _ _
    obtain ⟨m0, N0, hN0, hconj0⟩ := hconj_pos
    set Du := relDist H X 1 u
    set MaxSeg := A * relDist H X 1 X₀
    set k0 := Du + 2 * δ + RX_seg + (D_z + 2 * δ) + MaxSeg + 10
    set Kbig := 2 * k0 + 2
    set N := Kbig * N0
    have hN_ge : 2 * k0 + 2 ≤ N := by
      have : Kbig * 1 ≤ Kbig * N0 := Nat.mul_le_mul_left Kbig hN0
      omega
    have hconjN : u * Y₀ ^ (m0 * (Kbig : ℤ)) = z ^ N * u := by
      have h1 : u * Y₀ ^ (m0 * (Kbig : ℤ)) * u⁻¹ = z ^ N := by
        rw [zpow_mul, ← conj_zpow, hconj0, zpow_natCast, ← pow_mul, mul_comm N0 Kbig]
      calc u * Y₀ ^ (m0 * (Kbig : ℤ))
          = (u * Y₀ ^ (m0 * (Kbig : ℤ)) * u⁻¹) * u := by group
        _ = z ^ N * u := by rw [h1]
    obtain ⟨γz, hγz⟩ := exists_geod hsurj 1 (z ^ N)
    obtain ⟨γy0, hγy0⟩ := exists_geod hsurj 1 (Y₀ ^ (m0 * (Kbig : ℤ)))
    have hγy : IsGeod (relDist H X) u (z ^ N * u) (fun t => u * γy0 t) := by
      have := isGeod_mul_left u hγy0
      simpa [hconjN] using this
    obtain ⟨γseg, hγseg⟩ := exists_geod hsurj (p (2 * k0)) (p (2 * k0 + 1))
    have hp0_eq : p (2 * k0) = z ^ k0 := hp_even k0
    have hp1_eq : p (2 * k0 + 1) = z ^ k0 * U := hp_odd k0
    have hex_t : ∀ j ≤ K_ov_X, ∃ t : ℤ,
        relDist H X ((u⁻¹ * z ^ k0) * (cond true X₀ X₀⁻¹) ^ j) (Y₀ ^ t) ≤ R_final_X := by
      intro j hj
      have hjA : j ≤ A := by
        have hA : K_ov_X + 1 ≤ A := le_max_right _ _
        omega
      have hg2j : g2 H X (p (2 * k0)) (p (2 * k0 + 1)) (z ^ k0 * X₀ ^ j) ≤ 20 * δ + 13 + 6 * DX := by
        rw [hp0_eq, hp1_eq]
        have hmul := g2_mul_left (H := H) (X := X) (z ^ k0) 1 (X₀ ^ A) (X₀ ^ j)
        rw [mul_one] at hmul
        rw [hmul]
        simpa using hg2X true A j hjA
      obtain ⟨r, hr, hdr⟩ := near_geod_of_g2_gen hsurj hthin hγseg hg2j
      obtain ⟨i, hi, hdi⟩ := hseg_near_z N (2 * k0) γz γseg (by omega) (by omega) hγz hγseg r hr
      have hdist_pt_i : relDist H X (z ^ k0 * X₀ ^ j) (γz i) ≤ RX_seg + (D_z + 2 * δ) := by
        have := relDist_triangle hsurj (z ^ k0 * X₀ ^ j) (γseg r) (γz i)
        omega
      have hpowX_le : relDist H X 1 (X₀ ^ j) ≤ j * relDist H X 1 X₀ := by
        clear * - hsurj
        induction j with
        | zero => simp [relDist_self]
        | succ n ih =>
          have ht := relDist_triangle hsurj 1 (X₀ ^ n) (X₀ ^ (n + 1))
          have hs : relDist H X (X₀ ^ n) (X₀ ^ (n + 1)) = relDist H X 1 X₀ := by
            have := relDist_mul_left (H := H) (X := X) (X₀ ^ n) 1 X₀
            simpa [pow_succ] using this
          nlinarith
      have hseg_len : relDist H X (z ^ k0) (z ^ k0 * X₀ ^ j) ≤ MaxSeg := by
        have h1 : relDist H X (z ^ k0) (z ^ k0 * X₀ ^ j) = relDist H X 1 (X₀ ^ j) := by
          have := relDist_mul_left (H := H) (X := X) (z ^ k0) 1 (X₀ ^ j); simpa using this
        rw [h1]
        have h3 : j * relDist H X 1 X₀ ≤ A * relDist H X 1 X₀ := Nat.mul_le_mul_right _ hjA
        dsimp only [MaxSeg]; omega
      have hi1 : Du + 2 * δ + 1 ≤ i := by
        have h1 : relDist H X 1 (γz i) = i := by
          have := hγz.2.2 0 i (Nat.zero_le _) hi; simpa [hγz.1] using this
        have hzk : 2 * k0 ≤ relDist H X 1 (z ^ k0) := hz_lin k0
        have ht1 := relDist_triangle hsurj 1 (γz i) (z ^ k0 * X₀ ^ j)
        have ht2 := relDist_triangle hsurj 1 (z ^ k0 * X₀ ^ j) (z ^ k0)
        have hc1 := relDist_comm hsurj (z ^ k0 * X₀ ^ j) (γz i)
        have hc2 := relDist_comm hsurj (z ^ k0) (z ^ k0 * X₀ ^ j)
        omega
      have hi2 : i + Du + 2 * δ + 1 ≤ relDist H X 1 (z ^ N) := by
        have h1 : relDist H X (γz i) (z ^ N) = relDist H X 1 (z ^ N) - i := by
          have := hγz.2.2 i (relDist H X 1 (z ^ N)) hi le_rfl; simpa [hγz.2.1] using this
        have hzkN : 2 * (N - k0) ≤ relDist H X (z ^ k0) (z ^ N) := by
          have hmul : relDist H X (z ^ k0) (z ^ N) = relDist H X 1 (z ^ (N - k0)) := by
            have := relDist_mul_left (H := H) (X := X) (z ^ k0) 1 (z ^ (N - k0))
            rw [mul_one, ← pow_add, Nat.add_sub_of_le (by omega)] at this
            exact this
          rw [hmul]; exact hz_lin (N - k0)
        have ht1 := relDist_triangle hsurj (z ^ k0) (z ^ k0 * X₀ ^ j) (γz i)
        have ht2 := relDist_triangle hsurj (z ^ k0) (γz i) (z ^ N)
        omega
      have hzu_dist : relDist H X (z ^ N) (z ^ N * u) = Du := by
        have := relDist_mul_left (H := H) (X := X) (z ^ N) 1 u; simpa [Du] using this
      obtain ⟨j', hj', hdj'⟩ :=
        quad_geod_interior_near hsurj hthin hγz hγy (le_refl Du) (by rw [hzu_dist]) hi1 hi2
      have hj'0 : j' ≤ relDist H X 1 (Y₀ ^ (m0 * (Kbig : ℤ))) := by
        have h1 : relDist H X u (z ^ N * u) = relDist H X 1 (Y₀ ^ (m0 * (Kbig : ℤ))) := by
          rw [← hconjN]
          have := relDist_mul_left (H := H) (X := X) u 1 (Y₀ ^ (m0 * (Kbig : ℤ)))
          simpa using this
        omega
      obtain ⟨t, ht⟩ := hnearY (m0 * (Kbig : ℤ)) γy0 hγy0 j' hj'0
      have hdu : relDist H X (u * γy0 j') (u * Y₀ ^ t) ≤ RY_near := by
        rw [relDist_mul_left]; exact ht
      have htr1 := relDist_triangle hsurj (z ^ k0 * X₀ ^ j) (γz i) (u * γy0 j')
      have htr2 := relDist_triangle hsurj (z ^ k0 * X₀ ^ j) (u * γy0 j') (u * Y₀ ^ t)
      refine ⟨t, ?_⟩
      have hshift := relDist_mul_left (H := H) (X := X) u ((u⁻¹ * z ^ k0) * X₀ ^ j) (Y₀ ^ t)
      have heqL : u * ((u⁻¹ * z ^ k0) * X₀ ^ j) = z ^ k0 * X₀ ^ j := by group
      rw [heqL] at hshift
      simp only [cond_true]
      rw [← hshift]
      omega
    exact hKovX (u⁻¹ * z ^ k0) true
      (fun j => if h : j ≤ K_ov_X then (hex_t j h).choose else 0)
      (fun j hj => by simp only [dif_pos hj]; exact (hex_t j hj).choose_spec)
  -- Goal 4: `E x u → E z u → u = 1`
  have hExz := E_disjoint_of_noncomm X R C hTF hRHdata hthin hxH hzH hxz
  exact ⟨z, hzH, hxz, hyz, hExz⟩

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H3_R1.H2 :=
  OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H3_R1_H2.main_H2
